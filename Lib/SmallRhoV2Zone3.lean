/-
  Formal Proofs for Conjecture 3.9 Door 3 v2 Zone 3 (`c ∈ [29/64, 1/2]` / `|μ| ≤ 24 ρ^2`)
  at ALL `0 < ρ ≤ 1/16`:
    1. Bulk closure on `(a, W) ∈ [0, 9/10] × [0, 1]` via `cert_zone3_bulk`
       (`smallRho_verifySplitTree2D_sound` + leaf bounds + `ρ`-monotonicity).
    2. Near-Dictator closure on `a ∈ [9/10, 1)` (`α = 1 - a ∈ (0, 1/10]`) via
       `cert_zone3_near_dictator`, `QStab.omega_sub_ge`, and `ω'' ≥ -1/5` on `[0, 1/16]`.
    3. Normalization & `|μ| ≤ 24 ρ^2` (`c ≥ 1/2 - 12 ρ^2`) boundary lemmas.
-/

import Lib.SmallRhoV2Bellman
import Lib.QStab.Analysis.DFun

namespace SmallRhoV2Zone3

open MflKernelCert MflRegimeCertSound SmallRhoV2Bellman

/-! ## 1. `QStab.omega` Second-Difference Lower Bound (`ω'' ≥ -1/5` on `[0, 1/16]`) -/

private lemma sgn_1_sub_t_pos {t : ℝ} (ht1 : t ≤ 1 / 16) : 0 < 1 - t := by linarith

private lemma omega_hasDerivAt (t : ℝ) (ht1 : t ≤ 1 / 16) :
    HasDerivAt QStab.omega (QStab.omegaDeriv t) t := by
  have h1mt : 0 < 1 - t := by linarith
  have hw : HasDerivAt (fun x => Real.sqrt (1 - x)) (-1 / (2 * Real.sqrt (1 - t))) t := by
    have hlin : HasDerivAt (fun x => 1 - x) (-1) t :=
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact (hlin.sqrt h1mt.ne').congr_deriv (by ring)
  have h1pw : 0 < 1 + Real.sqrt (1 - t) := by positivity
  have hsp : HasDerivAt QStab.omega
      ((-1 / (2 * Real.sqrt (1 - t))) / (2 * Real.sqrt (1 + Real.sqrt (1 - t)))) t := by
    unfold QStab.omega
    exact (hw.const_add 1).sqrt h1pw.ne'
  refine hsp.congr_deriv ?_
  unfold QStab.omegaDeriv
  ring

private lemma omegaDeriv_hasDerivAt (t : ℝ) (ht1 : t ≤ 1 / 16) :
    HasDerivAt QStab.omegaDeriv
      (-(2 + 3 * Real.sqrt (1 - t)) /
        (16 * (Real.sqrt (1 - t)) ^ 3 * (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3)) t := by
  have h1mt : 0 < 1 - t := by linarith
  have hw_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt
  have h1pw_pos : 0 < 1 + Real.sqrt (1 - t) := by positivity
  have hsp_pos : 0 < Real.sqrt (1 + Real.sqrt (1 - t)) := Real.sqrt_pos.mpr h1pw_pos
  have hw : HasDerivAt (fun x => Real.sqrt (1 - x)) (-1 / (2 * Real.sqrt (1 - t))) t := by
    have hlin : HasDerivAt (fun x => 1 - x) (-1) t :=
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact (hlin.sqrt h1mt.ne').congr_deriv (by ring)
  have hsp : HasDerivAt (fun x => Real.sqrt (1 + Real.sqrt (1 - x)))
      (-1 / (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t)))) t := by
    exact ((hw.const_add 1).sqrt h1pw_pos.ne').congr_deriv (by ring)
  have hden : HasDerivAt (fun x => 4 * Real.sqrt (1 - x) * Real.sqrt (1 + Real.sqrt (1 - x)))
      (4 * (-1 / (2 * Real.sqrt (1 - t))) * Real.sqrt (1 + Real.sqrt (1 - t)) +
        4 * Real.sqrt (1 - t) *
          (-1 / (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t))))) t :=
    (hw.const_mul 4).mul hsp
  have hden_ne : 4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t)) ≠ 0 := by positivity
  have hq : HasDerivAt QStab.omegaDeriv
      ((0 * (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t))) -
        (-1) * (4 * (-1 / (2 * Real.sqrt (1 - t))) * Real.sqrt (1 + Real.sqrt (1 - t)) +
          4 * Real.sqrt (1 - t) *
            (-1 / (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t)))))) /
        (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t))) ^ 2) t := by
    unfold QStab.omegaDeriv
    exact (hasDerivAt_const t (-1 : ℝ)).div hden hden_ne
  refine hq.congr_deriv ?_
  have hsp_sq : Real.sqrt (1 + Real.sqrt (1 - t)) ^ 2 = 1 + Real.sqrt (1 - t) :=
    Real.sq_sqrt h1pw_pos.le
  field_simp [hw_pos.ne', hsp_pos.ne']
  rw [hsp_sq]
  ring_nf

private lemma omegaDeriv2_ge_neg_fifth {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 16) :
    -(1 / 5 : ℝ) ≤
      -(2 + 3 * Real.sqrt (1 - t)) /
        (16 * (Real.sqrt (1 - t)) ^ 3 * (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3) := by
  have h1mt : 0 < 1 - t := by linarith
  have hw_lo : (15 / 16 : ℝ) ≤ Real.sqrt (1 - t) := by
    rw [Real.le_sqrt (by norm_num) h1mt.le]
    linarith
  have hw_hi : Real.sqrt (1 - t) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have hsp_lo : (13 / 10 : ℝ) ≤ Real.sqrt (1 + Real.sqrt (1 - t)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hw3 : (15 / 16 : ℝ) ^ 3 ≤ (Real.sqrt (1 - t)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hw_lo 3
  have hsp3 : (13 / 10 : ℝ) ^ 3 ≤ (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hsp_lo 3
  have hden_pos : 0 < 16 * (Real.sqrt (1 - t)) ^ 3 * (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3 := by
    positivity
  have hprod : (15 / 16 : ℝ) ^ 3 * (13 / 10 : ℝ) ^ 3 ≤
      (Real.sqrt (1 - t)) ^ 3 * (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3 :=
    mul_le_mul hw3 hsp3 (by positivity) (by positivity)
  have hnum : 2 + 3 * Real.sqrt (1 - t) ≤
      (1 / 5 : ℝ) * (16 * (Real.sqrt (1 - t)) ^ 3 * (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3) := by
    linarith
  rw [neg_div, le_neg, neg_neg, div_le_iff₀ hden_pos]
  linarith

/-- Second-difference lower bound for `QStab.omega` on `[0, 1/16]`:
    for `0 ≤ a`, `0 ≤ b`, `a + b ≤ 1/16`,
    `-(1/5) * a * b ≤ (ω(a + b) - ω(b)) + (√2 - ω(a))`. -/
theorem omega_second_diff_lb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1 / 16) :
    -(1 / 5 : ℝ) * a * b ≤ (QStab.omega (a + b) - QStab.omega b) + (Real.sqrt 2 - QStab.omega a) := by
  have h0_le : ∀ x ∈ Set.Icc (0 : ℝ) a,
      -(1 / 5 : ℝ) * b ≤ QStab.omegaDeriv (b + x) - QStab.omegaDeriv x := by
    intro x hx
    have hxb1 : x + b ≤ 1 / 16 := by linarith [hx.2, hab]
    have hmono : ∀ t ∈ Set.Icc x (x + b),
        -(1 / 5 : ℝ) ≤
          -(2 + 3 * Real.sqrt (1 - t)) /
            (16 * (Real.sqrt (1 - t)) ^ 3 * (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3) := by
      intro t ht
      exact omegaDeriv2_ge_neg_fifth (by linarith [hx.1, ht.1]) (by linarith [ht.2, hxb1])
    let φ : ℝ → ℝ := fun t => QStab.omegaDeriv t + (1 / 5 : ℝ) * t
    have hφ_deriv : ∀ t ∈ Set.Icc x (x + b), 0 ≤ deriv φ t := by
      intro t ht
      have hd1 := omegaDeriv_hasDerivAt t (by linarith [ht.2, hxb1])
      have hd2 := ((hasDerivAt_id' t).const_mul (1 / 5 : ℝ))
      have hd : HasDerivAt φ
          (-(2 + 3 * Real.sqrt (1 - t)) /
              (16 * (Real.sqrt (1 - t)) ^ 3 * (Real.sqrt (1 + Real.sqrt (1 - t))) ^ 3) +
            1 / 5 * 1) t := hd1.add hd2
      rw [hd.deriv]
      linarith [hmono t ht]
    have hφ_mono : MonotoneOn φ (Set.Icc x (x + b)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x (x + b))
      · intro t ht
        have hd1 := omegaDeriv_hasDerivAt t (by linarith [ht.2, hxb1])
        have hd2 := ((hasDerivAt_id' t).const_mul (1 / 5 : ℝ))
        exact (hd1.add hd2).continuousAt.continuousWithinAt
      · intro t ht
        have hti := interior_subset ht
        have hd1 := omegaDeriv_hasDerivAt t (by linarith [hti.2, hxb1])
        have hd2 := ((hasDerivAt_id' t).const_mul (1 / 5 : ℝ))
        exact (hd1.add hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        exact hφ_deriv t (interior_subset ht)
    have hle := hφ_mono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      (by linarith)
    dsimp [φ] at hle
    rw [add_comm b x]
    linarith
  let ψ : ℝ → ℝ := fun x => QStab.omega (b + x) - QStab.omega x + (1 / 5 : ℝ) * b * x
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) a)
    · intro x hx
      have hd1 : HasDerivAt (fun t => QStab.omega (b + t)) (QStab.omegaDeriv (b + x)) x := by
        have htr : HasDerivAt (fun t => b + t) 1 x := (hasDerivAt_id' x).const_add b
        exact ((omega_hasDerivAt (b + x) (by linarith [hx.2, hab])).comp x htr).congr_deriv (by ring)
      have hd2 := omega_hasDerivAt x (by linarith [hx.2, hab])
      have hd3 := (hasDerivAt_id' x).const_mul ((1 / 5 : ℝ) * b)
      exact ((hd1.sub hd2).add hd3).continuousAt.continuousWithinAt
    · intro x hx
      have hti := interior_subset hx
      have hd1 : HasDerivAt (fun t => QStab.omega (b + t)) (QStab.omegaDeriv (b + x)) x := by
        have htr : HasDerivAt (fun t => b + t) 1 x := (hasDerivAt_id' x).const_add b
        exact ((omega_hasDerivAt (b + x) (by linarith [hti.2, hab])).comp x htr).congr_deriv (by ring)
      have hd2 := omega_hasDerivAt x (by linarith [hti.2, hab])
      have hd3 := (hasDerivAt_id' x).const_mul ((1 / 5 : ℝ) * b)
      exact ((hd1.sub hd2).add hd3).differentiableAt.differentiableWithinAt
    · intro x hx
      have hti := interior_subset hx
      have hd1 : HasDerivAt (fun t => QStab.omega (b + t)) (QStab.omegaDeriv (b + x)) x := by
        have htr : HasDerivAt (fun t => b + t) 1 x := (hasDerivAt_id' x).const_add b
        exact ((omega_hasDerivAt (b + x) (by linarith [hti.2, hab])).comp x htr).congr_deriv (by ring)
      have hd2 := omega_hasDerivAt x (by linarith [hti.2, hab])
      have hd3 := (hasDerivAt_id' x).const_mul ((1 / 5 : ℝ) * b)
      have hd : HasDerivAt ψ (QStab.omegaDeriv (b + x) - QStab.omegaDeriv x + 1 / 5 * b * 1) x :=
        (hd1.sub hd2).add hd3
      rw [hd.deriv]
      linarith [h0_le x hti]
  have hle := hψ_mono (Set.left_mem_Icc.mpr ha) (Set.right_mem_Icc.mpr ha) ha
  dsimp [ψ] at hle
  have h0 : QStab.omega 0 = Real.sqrt 2 := by unfold QStab.omega; norm_num
  rw [add_zero, h0, mul_zero, add_zero, add_comm b a] at hle
  linarith

/-! ## 2. Zone 3 Near-Dictator Closure (`a ∈ [9/10, 1)`, `|μ| ≤ 24 ρ^2`, `0 < ρ ≤ 1/16`) -/

private lemma zone3_near_dictator_cert_ineq :
    ((24 / 5 : ℝ) + (27 / 100 : ℝ) *
      (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2)) *
      (1 / 16 : ℝ) ^ 2 <
      (1 / 8 : ℝ) * Real.sqrt 2 * (1 - (1 / 16 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10)) := by
  have hs2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt (3 / 10) < (548 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (1 / 8 : ℝ) * (1414 / 1000) * (1 - (1 / 16 : ℝ) ^ 2) * (19 / 10 - 548 / 1000) <
      (1 / 8 : ℝ) * Real.sqrt 2 * (1 - (1 / 16 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10)) := by
    nlinarith
  have h2 : ((24 / 5 : ℝ) + (27 / 100 : ℝ) *
      (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2)) *
      (1 / 16 : ℝ) ^ 2 <
      (1 / 8 : ℝ) * (1414 / 1000) * (1 - (1 / 16 : ℝ) ^ 2) * (19 / 10 - 548 / 1000) := by
    norm_num
  linarith

/-- Near-Dictator scalar closure for `α = 1 - a ∈ (0, 1/10]`, `0 < ρ ≤ 1/16`, `|μ| ≤ min (24 * ρ^2) α`. -/
theorem zone3_near_dictator_cert_sound {ρ α μ δ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (hμ_rho : |μ| ≤ 24 * ρ ^ 2) (hμ_α : |μ| ≤ α)
    (hδ : α * (2 - α - Real.sqrt (3 * α)) ≤ δ)
    (hm2_nn : 0 ≤ μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ) :
    let m2Ub := μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ
    let varU2 :=
      2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 +
        8 * ρ ^ 6 * α + 4 * ρ ^ 2 * μ ^ 2 + 4 * ρ ^ 4 * α
    (27 / 100 : ℝ) * varU2 <
      (QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) := by
  intro m2Ub varU2
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hρ2_le : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
  have hμ_bound : |μ| ≤ 3 / 32 := by nlinarith
  have hμ2_le_rho : μ ^ 2 ≤ 24 * ρ ^ 2 * α := by
    calc μ ^ 2 = |μ| ^ 2 := (sq_abs μ).symm
      _ = |μ| * |μ| := sq |μ|
      _ ≤ (24 * ρ ^ 2) * α := mul_le_mul hμ_rho hμ_α (abs_nonneg μ) (by positivity)
  have hμ2_le : μ ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg μ) hμ_bound 2
  have hm2_sum : μ ^ 2 + ρ ^ 2 ≤ 1 / 16 := by nlinarith
  have hm2Ub_le : m2Ub ≤ μ ^ 2 + ρ ^ 2 := by
    have h1mr2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hξ_nn : 0 ≤ 2 - α - Real.sqrt (3 * α) := by
      have h3a : Real.sqrt (3 * α) ≤ Real.sqrt (3 / 10) := Real.sqrt_le_sqrt (by linarith)
      have hs310 : Real.sqrt (3 / 10) < 6 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hδ0 : 0 ≤ δ := le_trans (mul_nonneg hα0.le hξ_nn) hδ
    have : 0 ≤ ρ ^ 2 * (1 - ρ ^ 2) * δ := by positivity
    dsimp [m2Ub]; linarith
  have hdiff1 : ρ ^ 2 * (1 - ρ ^ 2) * δ / (4 * Real.sqrt 2) ≤
      QStab.omega m2Ub - QStab.omega (μ ^ 2 + ρ ^ 2) := by
    have hsub := QStab.omega_sub_ge hm2_nn hm2Ub_le (by linarith)
    have heq : (μ ^ 2 + ρ ^ 2) - m2Ub = ρ ^ 2 * (1 - ρ ^ 2) * δ := by
      dsimp [m2Ub]; ring
    rwa [heq] at hsub
  have hdiff2 : -(1 / 5 : ℝ) * μ ^ 2 * ρ ^ 2 ≤
      (QStab.omega (μ ^ 2 + ρ ^ 2) - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) :=
    omega_second_diff_lb (sq_nonneg μ) hρ2_pos.le hm2_sum
  have hgain_lb :
      (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ - (1 / 5 : ℝ) * μ ^ 2 ≤
        ((QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2))) / ρ ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hfrac : (1 / 8 : ℝ) * Real.sqrt 2 = 1 / (4 * Real.sqrt 2) := by
      field_simp [hs2_pos.ne']; linarith
    have hcomb : ρ ^ 2 * (1 - ρ ^ 2) * δ / (4 * Real.sqrt 2) - (1 / 5 : ℝ) * μ ^ 2 * ρ ^ 2 ≤
        (QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) := by
      linarith
    rw [le_div_iff₀ hρ2_pos]
    calc ((1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ - (1 / 5 : ℝ) * μ ^ 2) * ρ ^ 2
        = ρ ^ 2 * (1 - ρ ^ 2) * δ / (4 * Real.sqrt 2) - (1 / 5 : ℝ) * μ ^ 2 * ρ ^ 2 := by
          rw [hfrac]; ring
      _ ≤ (QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) := hcomb
  -- Upper bound `varU2 / ρ^2 + (1/5) * μ^2 * ρ^2` by `α * ndLoss(1/16, 1/10)`
  have hmax_le : max 0 (α - μ ^ 2) ≤ α := max_le hα0.le (by linarith [sq_nonneg μ])
  have hsq_max_le : Real.sqrt (max 0 (α - μ ^ 2)) ≤ Real.sqrt α := Real.sqrt_le_sqrt hmax_le
  have hsq_term :
      2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 ≤
        (36 * α + 9216 * ρ ^ 2) * α * ρ ^ 4 := by
    have h1 : 3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2)) ≤
        3 * ρ ^ 2 * α + 48 * ρ ^ 3 * Real.sqrt α := by
      have ha_term : 3 * ρ ^ 2 * max 0 (α - μ ^ 2) ≤ 3 * ρ ^ 2 * α :=
        mul_le_mul_of_nonneg_left hmax_le (by positivity)
      have hb_term : 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2)) ≤ 48 * ρ ^ 3 * Real.sqrt α := by
        calc 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))
            ≤ 2 * (24 * ρ ^ 2) * ρ * Real.sqrt α := by
              refine mul_le_mul ?_ hsq_max_le (Real.sqrt_nonneg _) (by positivity)
              nlinarith
          _ = 48 * ρ ^ 3 * Real.sqrt α := by ring
      linarith
    have hsq_pos : 0 ≤ 3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2)) := by
      positivity
    have h2 : (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 ≤
        (3 * ρ ^ 2 * α + 48 * ρ ^ 3 * Real.sqrt α) ^ 2 :=
      pow_le_pow_left₀ hsq_pos h1 2
    have h3 : (3 * ρ ^ 2 * α + 48 * ρ ^ 3 * Real.sqrt α) ^ 2 ≤
        2 * (3 * ρ ^ 2 * α) ^ 2 + 2 * (48 * ρ ^ 3 * Real.sqrt α) ^ 2 := by
      nlinarith [sq_nonneg (3 * ρ ^ 2 * α - 48 * ρ ^ 3 * Real.sqrt α)]
    have hsqa : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
    calc 2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2
        ≤ 2 * (2 * (3 * ρ ^ 2 * α) ^ 2 + 2 * (48 * ρ ^ 3 * Real.sqrt α) ^ 2) := by linarith
      _ = (36 * α + 9216 * ρ ^ 2) * α * ρ ^ 4 := by
          have hsq48 : (48 * ρ ^ 3 * Real.sqrt α) ^ 2 = 2304 * ρ ^ 6 * α := by
            rw [mul_pow, mul_pow, hsqa]; ring
          rw [hsq48]; ring
  have hvar_ub : varU2 ≤
      α * ρ ^ 4 * (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2) := by
    have h4mu : 4 * ρ ^ 2 * μ ^ 2 ≤ 96 * α * ρ ^ 4 := by nlinarith
    have h8r6 : 8 * ρ ^ 6 * α ≤ 16 * (1 / 16 : ℝ) ^ 2 * α * ρ ^ 4 := by
      calc 8 * ρ ^ 6 * α = 8 * ρ ^ 2 * (α * ρ ^ 4) := by ring
        _ ≤ 8 * (1 / 16 : ℝ) ^ 2 * (α * ρ ^ 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 16 * (1 / 16 : ℝ) ^ 2 * α * ρ ^ 4 := by
            have : 0 ≤ α * ρ ^ 4 := by positivity
            linarith
    have hsq_term_ub : (36 * α + 9216 * ρ ^ 2) * α * ρ ^ 4 ≤
        (36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2) * α * ρ ^ 4 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hα0.le) (by positivity)
    have h4r4a : 4 * ρ ^ 4 * α = 4 * α * ρ ^ 4 := by ring
    have hsum_ub : varU2 ≤
        (36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2) * α * ρ ^ 4 +
          16 * (1 / 16 : ℝ) ^ 2 * α * ρ ^ 4 + 96 * α * ρ ^ 4 + 4 * α * ρ ^ 4 := by
      dsimp [varU2]
      linarith [hsq_term, hsq_term_ub, h8r6, h4mu]
    linarith
  have hmu_loss : (1 / 5 : ℝ) * μ ^ 2 ≤ (24 / 5 : ℝ) * α * ρ ^ 2 := by
    linarith [hμ2_le_rho, show (24 : ℝ) * ρ ^ 2 * α = 24 * α * ρ ^ 2 by ring]
  have hxi_lb : 19 / 10 - Real.sqrt (3 / 10) ≤ 2 - α - Real.sqrt (3 * α) := by
    have hsq : Real.sqrt (3 * α) ≤ Real.sqrt (3 / 10) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hcert := zone3_near_dictator_cert_ineq
  have hnd_gain_lb :
      α * ((1 / 8 : ℝ) * Real.sqrt 2 * (1 - (1 / 16 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10))) ≤
        (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ := by
    have h1r : 1 - (1 / 16 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by linarith
    have hxi_pos : 0 ≤ 19 / 10 - Real.sqrt (3 / 10) := by
      have : Real.sqrt (3 / 10) < 6 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hα_xi : α * (19 / 10 - Real.sqrt (3 / 10)) ≤ δ :=
      le_trans (mul_le_mul_of_nonneg_left hxi_lb hα0.le) hδ
    have hs2_pos : 0 ≤ (1 / 8 : ℝ) * Real.sqrt 2 := by positivity
    calc α * ((1 / 8 : ℝ) * Real.sqrt 2 * (1 - (1 / 16 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10)))
        = (1 / 8 : ℝ) * Real.sqrt 2 * (1 - (1 / 16 : ℝ) ^ 2) * (α * (19 / 10 - Real.sqrt (3 / 10))) := by ring
      _ ≤ (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ := by
          refine mul_le_mul ?_ hα_xi (mul_nonneg hα0.le hxi_pos) (by positivity)
          exact mul_le_mul_of_nonneg_left h1r hs2_pos
  have htotal :
      (27 / 100 : ℝ) * varU2 / ρ ^ 2 + (1 / 5 : ℝ) * μ ^ 2 <
        (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ := by
    have hvar_div : (27 / 100 : ℝ) * varU2 / ρ ^ 2 ≤
        α * ((27 / 100 : ℝ) *
          (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2)) * ρ ^ 2 := by
      rw [div_le_iff₀ hρ2_pos]
      calc (27 / 100 : ℝ) * varU2
          ≤ (27 / 100 : ℝ) * (α * ρ ^ 4 *
              (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hvar_ub (by norm_num)
        _ = α * ((27 / 100 : ℝ) *
              (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2)) *
              ρ ^ 2 * ρ ^ 2 := by ring
    have hr2_bound : α * ((24 / 5 : ℝ) + (27 / 100 : ℝ) *
          (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2)) * ρ ^ 2 ≤
        α * (((24 / 5 : ℝ) + (27 / 100 : ℝ) *
          (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2)) *
          (1 / 16 : ℝ) ^ 2) := by
      have hc_nn : 0 ≤ (24 / 5 : ℝ) + (27 / 100 : ℝ) *
          (100 + 36 * (1 / 10 : ℝ) + 9216 * (1 / 16 : ℝ) ^ 2 + 16 * (1 / 16 : ℝ) ^ 2) := by
        norm_num
      have : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := hρ2_le
      nlinarith
    have hlt := mul_lt_mul_of_pos_left hcert hα0
    linarith
  have hdiv_lt : (27 / 100 : ℝ) * varU2 / ρ ^ 2 <
      ((QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2))) / ρ ^ 2 := by
    linarith
  exact (div_lt_div_iff_of_pos_right hρ2_pos).mp hdiv_lt

/-! ## 3. Zone 3 Bulk Real Definitions & `Ball48` Bridge Helpers -/

noncomputable def zone3DeltaRem (W μ : ℝ) : ℝ :=
  max 0 (1 - μ ^ 2 - W)

noncomputable def zone3FknLb (a W : ℝ) : ℝ :=
  (1435 / 10000 : ℝ) * W * max 0 (W - a ^ 2)

noncomputable def zone3DeltaRemEff (a W μ : ℝ) : ℝ :=
  max (zone3DeltaRem W μ) (zone3FknLb a W)

noncomputable def zone3BulkGain (ρ a W μ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ((1 - (1 / 16 : ℝ) ^ 2) * zone3DeltaRemEff a W μ + ρ ^ 2 * μ ^ 2)

noncomputable def zone3BulkGainExact (ρ a W μ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ((1 - ρ ^ 2) * zone3DeltaRemEff a W μ + ρ ^ 2 * μ ^ 2)

noncomputable def zone3E2 (a W : ℝ) : ℝ :=
  max 0 (3 * W ^ 2 - 2 * a ^ 4)

noncomputable def zone3E3 (a W : ℝ) : ℝ :=
  max 0 (15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6)

noncomputable def zone3P2 (r a W μ : ℝ) : ℝ :=
  let del := zone3DeltaRem W μ
  let sqDel := Real.sqrt del
  let sqW := Real.sqrt W
  let ell2 := Real.sqrt (Real.sqrt 3) * sqW
  let rk2 := 3 * r * sqDel
  zone3E2 a W +
    4 * r ^ 2 * (Real.sqrt 6 * W * sqW * sqDel) +
    6 * ell2 ^ 2 * rk2 ^ 2 +
    4 * ell2 * rk2 ^ 3 +
    rk2 ^ 4

noncomputable def zone3P3 (r a W μ : ℝ) : ℝ :=
  let del := zone3DeltaRem W μ
  let sqDel := Real.sqrt del
  let sqW := Real.sqrt W
  let ell3 := (1571 / 1000 : ℝ) * sqW
  let rk3 := 5 * r * sqDel
  zone3E3 a W +
    6 * r ^ 2 * ((25 : ℝ) * W ^ 2 * sqW * sqDel) +
    15 * ell3 ^ 4 * rk3 ^ 2 +
    20 * ell3 ^ 3 * rk3 ^ 3 +
    15 * ell3 ^ 2 * rk3 ^ 4 +
    6 * ell3 * rk3 ^ 5 +
    rk3 ^ 6

noncomputable def zone3Eu2R2 (r W μ : ℝ) : ℝ :=
  W + r ^ 2 * zone3DeltaRem W μ

noncomputable def zone3Eu3R2 (r a W μ : ℝ) : ℝ :=
  let del := zone3DeltaRem W μ
  let sqDel := Real.sqrt del
  let sqW := Real.sqrt W
  3 * r ^ 2 * (Real.sqrt 2 * Real.sqrt (W ^ 2 - a ^ 4) * sqDel) +
    9 * Real.sqrt (Real.sqrt 3) * r ^ 3 * sqW * del +
    9 * r ^ 4 * (del * sqDel)

noncomputable def zone3Eu4R2 (r a W μ : ℝ) : ℝ :=
  r ^ 2 * zone3P2 r a W μ

noncomputable def zone3Eu6R2 (r a W μ : ℝ) : ℝ :=
  r ^ 4 * zone3P3 r a W μ

noncomputable def zone3Eu5R2 (r a W μ : ℝ) : ℝ :=
  r ^ 3 * Real.sqrt (zone3P2 r a W μ) * Real.sqrt (zone3P3 r a W μ)

noncomputable def zone3Eu4MR2 (r a W μ : ℝ) : ℝ :=
  6 * μ ^ 2 * zone3Eu2R2 r W μ + 4 * μ * zone3Eu3R2 r a W μ + zone3Eu4R2 r a W μ

noncomputable def zone3Eu6MR2 (r a W μ : ℝ) : ℝ :=
  15 * μ ^ 4 * zone3Eu2R2 r W μ +
    20 * μ ^ 3 * zone3Eu3R2 r a W μ +
    15 * μ ^ 2 * zone3Eu4R2 r a W μ +
    6 * μ * zone3Eu5R2 r a W μ +
    zone3Eu6R2 r a W μ

noncomputable def zone3Eu6R2Full (r a W μ : ℝ) : ℝ :=
  576 * μ ^ 4 * r ^ 2 + zone3Eu6MR2 r a W μ

noncomputable def zone3BulkLoss (r a W μ : ℝ) : ℝ :=
  (5 / 128 : ℝ) * zone3Eu4MR2 r a W μ +
    (21 / 1024 : ℝ) * zone3Eu6MR2 r a W μ +
    QStab.tau3 * zone3Eu6R2Full r a W μ

private lemma tau3_eq_cert_expr :
    QStab.tau3 = 1 - (1 / 2 : ℝ) * Real.sqrt 2 - 1 / 8 - 5 / 128 - 21 / 1024 := by
  rw [QStab.tau3_eq_sqrt_two]
  ring

private lemma zone3_bulk_loss_mono {r1 r2 a W μ : ℝ}
    (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2) (_ha : 0 ≤ a) (hW : a ^ 2 ≤ W) (hμ : 0 ≤ μ) :
    zone3BulkLoss r1 a W μ ≤ zone3BulkLoss r2 a W μ := by
  have hW0 : 0 ≤ W := le_trans (sq_nonneg a) hW
  have hdel : 0 ≤ zone3DeltaRem W μ := le_max_left _ _
  have hsqW : 0 ≤ Real.sqrt W := Real.sqrt_nonneg _
  have hsqD : 0 ≤ Real.sqrt (zone3DeltaRem W μ) := Real.sqrt_nonneg _
  have hE2 : 0 ≤ zone3E2 a W := le_max_left _ _
  have hE3 : 0 ≤ zone3E3 a W := le_max_left _ _
  have hr2_le : r1 ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ hr1 hr12 2
  have hr3_le : r1 ^ 3 ≤ r2 ^ 3 := pow_le_pow_left₀ hr1 hr12 3
  have hr4_le : r1 ^ 4 ≤ r2 ^ 4 := pow_le_pow_left₀ hr1 hr12 4
  have hr5_le : r1 ^ 5 ≤ r2 ^ 5 := pow_le_pow_left₀ hr1 hr12 5
  have hr6_le : r1 ^ 6 ≤ r2 ^ 6 := pow_le_pow_left₀ hr1 hr12 6
  have hP2_le : zone3P2 r1 a W μ ≤ zone3P2 r2 a W μ := by
    unfold zone3P2
    have hk2 : 3 * r1 * Real.sqrt (zone3DeltaRem W μ) ≤ 3 * r2 * Real.sqrt (zone3DeltaRem W μ) := by
      nlinarith
    have hk2_nn : 0 ≤ 3 * r1 * Real.sqrt (zone3DeltaRem W μ) := by positivity
    have hk2_2 := pow_le_pow_left₀ hk2_nn hk2 2
    have hk2_3 := pow_le_pow_left₀ hk2_nn hk2 3
    have hk2_4 := pow_le_pow_left₀ hk2_nn hk2 4
    have hcross : 4 * r1 ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) ≤
        4 * r2 ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 ≤
        6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hk2_2 (by positivity)
    have h4 : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 ≤
        4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hk2_3 (by positivity)
    linarith
  have hP3_le : zone3P3 r1 a W μ ≤ zone3P3 r2 a W μ := by
    unfold zone3P3
    have hk3 : 5 * r1 * Real.sqrt (zone3DeltaRem W μ) ≤ 5 * r2 * Real.sqrt (zone3DeltaRem W μ) := by
      nlinarith
    have hk3_nn : 0 ≤ 5 * r1 * Real.sqrt (zone3DeltaRem W μ) := by positivity
    have hk3_2 := pow_le_pow_left₀ hk3_nn hk3 2
    have hk3_3 := pow_le_pow_left₀ hk3_nn hk3 3
    have hk3_4 := pow_le_pow_left₀ hk3_nn hk3 4
    have hk3_5 := pow_le_pow_left₀ hk3_nn hk3 5
    have hk3_6 := pow_le_pow_left₀ hk3_nn hk3 6
    have hc1 : 6 * r1 ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) ≤
        6 * r2 ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hc2 : 15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 ≤
        15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hk3_2 (by positivity)
    have hc3 : 20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 ≤
        20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hk3_3 (by positivity)
    have hc4 : 15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 4 ≤
        15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 4 :=
      mul_le_mul_of_nonneg_left hk3_4 (by positivity)
    have hc5 : 6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 5 ≤
        6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 5 :=
      mul_le_mul_of_nonneg_left hk3_5 (by positivity)
    linarith
  have hP2_nn : 0 ≤ zone3P2 r1 a W μ := by unfold zone3P2; positivity
  have hP3_nn : 0 ≤ zone3P3 r1 a W μ := by unfold zone3P3; positivity
  have heu2 : zone3Eu2R2 r1 W μ ≤ zone3Eu2R2 r2 W μ := by
    unfold zone3Eu2R2; nlinarith
  have heu3 : zone3Eu3R2 r1 a W μ ≤ zone3Eu3R2 r2 a W μ := by
    unfold zone3Eu3R2
    have t1 : 3 * r1 ^ 2 * (Real.sqrt 2 * Real.sqrt (W ^ 2 - a ^ 4) * Real.sqrt (zone3DeltaRem W μ)) ≤
        3 * r2 ^ 2 * (Real.sqrt 2 * Real.sqrt (W ^ 2 - a ^ 4) * Real.sqrt (zone3DeltaRem W μ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have t2 : 9 * Real.sqrt (Real.sqrt 3) * r1 ^ 3 * Real.sqrt W * zone3DeltaRem W μ ≤
        9 * Real.sqrt (Real.sqrt 3) * r2 ^ 3 * Real.sqrt W * zone3DeltaRem W μ := by
      have : 9 * Real.sqrt (Real.sqrt 3) * r1 ^ 3 ≤ 9 * Real.sqrt (Real.sqrt 3) * r2 ^ 3 :=
        mul_le_mul_of_nonneg_left hr3_le (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hsqW) hdel
    have t3 : 9 * r1 ^ 4 * (zone3DeltaRem W μ * Real.sqrt (zone3DeltaRem W μ)) ≤
        9 * r2 ^ 4 * (zone3DeltaRem W μ * Real.sqrt (zone3DeltaRem W μ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have heu4 : zone3Eu4R2 r1 a W μ ≤ zone3Eu4R2 r2 a W μ := by
    unfold zone3Eu4R2
    exact mul_le_mul hr2_le hP2_le hP2_nn (sq_nonneg r2)
  have heu6 : zone3Eu6R2 r1 a W μ ≤ zone3Eu6R2 r2 a W μ := by
    unfold zone3Eu6R2
    exact mul_le_mul hr4_le hP3_le hP3_nn (pow_nonneg hr1 4 |>.trans hr4_le)
  have heu5 : zone3Eu5R2 r1 a W μ ≤ zone3Eu5R2 r2 a W μ := by
    unfold zone3Eu5R2
    have h1 : r1 ^ 3 * Real.sqrt (zone3P2 r1 a W μ) ≤ r2 ^ 3 * Real.sqrt (zone3P2 r2 a W μ) :=
      mul_le_mul hr3_le (Real.sqrt_le_sqrt hP2_le) (Real.sqrt_nonneg _) (pow_nonneg (hr1.trans hr12) 3)
    exact mul_le_mul h1 (Real.sqrt_le_sqrt hP3_le) (Real.sqrt_nonneg _)
      (mul_nonneg (pow_nonneg (hr1.trans hr12) 3) (Real.sqrt_nonneg _))
  have heu4m : zone3Eu4MR2 r1 a W μ ≤ zone3Eu4MR2 r2 a W μ := by
    unfold zone3Eu4MR2
    have a1 : 6 * μ ^ 2 * zone3Eu2R2 r1 W μ ≤ 6 * μ ^ 2 * zone3Eu2R2 r2 W μ :=
      mul_le_mul_of_nonneg_left heu2 (by positivity)
    have a2 : 4 * μ * zone3Eu3R2 r1 a W μ ≤ 4 * μ * zone3Eu3R2 r2 a W μ :=
      mul_le_mul_of_nonneg_left heu3 (by positivity)
    linarith
  have heu6m : zone3Eu6MR2 r1 a W μ ≤ zone3Eu6MR2 r2 a W μ := by
    unfold zone3Eu6MR2
    have a1 : 15 * μ ^ 4 * zone3Eu2R2 r1 W μ ≤ 15 * μ ^ 4 * zone3Eu2R2 r2 W μ :=
      mul_le_mul_of_nonneg_left heu2 (by positivity)
    have a2 : 20 * μ ^ 3 * zone3Eu3R2 r1 a W μ ≤ 20 * μ ^ 3 * zone3Eu3R2 r2 a W μ :=
      mul_le_mul_of_nonneg_left heu3 (by positivity)
    have a3 : 15 * μ ^ 2 * zone3Eu4R2 r1 a W μ ≤ 15 * μ ^ 2 * zone3Eu4R2 r2 a W μ :=
      mul_le_mul_of_nonneg_left heu4 (by positivity)
    have a4 : 6 * μ * zone3Eu5R2 r1 a W μ ≤ 6 * μ * zone3Eu5R2 r2 a W μ :=
      mul_le_mul_of_nonneg_left heu5 (by positivity)
    linarith
  have heu6f : zone3Eu6R2Full r1 a W μ ≤ zone3Eu6R2Full r2 a W μ := by
    unfold zone3Eu6R2Full
    have a1 : 576 * μ ^ 4 * r1 ^ 2 ≤ 576 * μ ^ 4 * r2 ^ 2 :=
      mul_le_mul_of_nonneg_left hr2_le (by positivity)
    linarith
  have htau : 0 ≤ QStab.tau3 := QStab.tau3_nonneg_le_tauU.1
  unfold zone3BulkLoss
  have b1 : (5 / 128 : ℝ) * zone3Eu4MR2 r1 a W μ ≤ (5 / 128 : ℝ) * zone3Eu4MR2 r2 a W μ :=
    mul_le_mul_of_nonneg_left heu4m (by norm_num)
  have b2 : (21 / 1024 : ℝ) * zone3Eu6MR2 r1 a W μ ≤ (21 / 1024 : ℝ) * zone3Eu6MR2 r2 a W μ :=
    mul_le_mul_of_nonneg_left heu6m (by norm_num)
  have b3 : QStab.tau3 * zone3Eu6R2Full r1 a W μ ≤ QStab.tau3 * zone3Eu6R2Full r2 a W μ :=
    mul_le_mul_of_nonneg_left heu6f htau
  linarith

/-! ## 4. Zone 3 Bulk Split-Tree Leaf Bounds & Soundness -/

private def treeZone3LeafBoundsOk
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat) :
    MflConj39SmallRhoV2Cert.SplitTree2D → Bool
  | .leaf =>
      (x0d != 0) && (x1d != 0) && (y0d != 0) && (y1d != 0) &&
      (x0n >= 0) && (y0n >= 0) &&
      (x0n * 40 <= 27 * (x0d : Int)) &&
      (y0n * (y1d : Int) * 8 + (y0d : Int) * (y1d : Int) <= y1n * (y0d : Int) * 8) &&
      ((y1d : Int) <= 2 * y1n) && (y1n <= (y1d : Int))
  | .splitX mn md l r =>
      (md != 0) &&
      treeZone3LeafBoundsOk x0n x0d mn md y0n y0d y1n y1d l &&
      treeZone3LeafBoundsOk mn md x1n x1d y0n y0d y1n y1d r
  | .splitY mn md l r =>
      (md != 0) &&
      treeZone3LeafBoundsOk x0n x0d x1n x1d y0n y0d mn md l &&
      treeZone3LeafBoundsOk x0n x0d x1n x1d mn md y1n y1d r

private lemma treeZone3Bulk_bounds_ok :
    treeZone3LeafBoundsOk 0 1 9 10 0 1 1 1 MflConj39SmallRhoV2Cert.treeZone3Bulk = true := by
  rfl

private lemma verifySplitTree2D_leaf_sound
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ x0n x0d x1n x1d y0n y0d y1n y1d,
      let bx := MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d
      let by_ := MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d
      x0d ≠ 0 → x1d ≠ 0 → y0d ≠ 0 → y1d ≠ 0 →
      0 ≤ x0n → 0 ≤ y0n →
      (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40 →
      (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ) →
      1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ) →
      (y1n : ℝ) / (y1d : ℝ) ≤ 1 →
      bx.ok = true → by_.ok = true → pred bx by_ = true →
      ∀ x y : ℝ,
        (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
        (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
        P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : MflConj39SmallRhoV2Cert.SplitTree2D)
    (hbnd : treeZone3LeafBoundsOk x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (ht : MflConj39SmallRhoV2Cert.verifySplitTree2D pred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    dsimp only at ht
    set bx := MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d
    set by_ := MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d
    split_ifs at ht with hbad
    have hok : bx.ok = true ∧ by_.ok = true := by
      simpa [Bool.not_eq_true'] using hbad
    unfold treeZone3LeafBoundsOk at hbnd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hbnd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx0d, hx1d⟩, hy0d⟩, hy1d⟩, hx0n⟩, hy0n⟩, hx27⟩, hygap⟩, hyhalf⟩, hyone⟩ := hbnd
    have hx0d_pos : (0 : ℝ) < (x0d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0d)
    have hy0d_pos : (0 : ℝ) < (y0d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy0d)
    have hy1d_pos : (0 : ℝ) < (y1d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy1d)
    have hx27r : (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40 := by
      rw [div_le_iff₀ hx0d_pos]
      have h : (x0n : ℝ) * 40 ≤ 27 * (x0d : ℝ) := by exact_mod_cast hx27
      linarith
    have hygapr : (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ) := by
      have h : (y0n : ℝ) * (y1d : ℝ) * 8 + (y0d : ℝ) * (y1d : ℝ) ≤ (y1n : ℝ) * (y0d : ℝ) * 8 := by
        exact_mod_cast hygap
      rw [div_add_div _ _ hy0d_pos.ne' (by norm_num), div_le_div_iff₀ (by positivity) hy1d_pos]
      linarith
    have hyhalfr : 1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ) := by
      rw [le_div_iff₀ hy1d_pos]
      have h : (y1d : ℝ) ≤ 2 * (y1n : ℝ) := by exact_mod_cast hyhalf
      linarith
    have hyoner : (y1n : ℝ) / (y1d : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hy1d_pos]
      have h : (y1n : ℝ) ≤ (y1d : ℝ) := by exact_mod_cast hyone
      linarith
    exact hpred x0n x0d x1n x1d y0n y0d y1n y1d hx0d hx1d hy0d hy1d hx0n hy0n
      hx27r hygapr hyhalfr hyoner hok.1 hok.2 ht
  | splitX mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    unfold treeZone3LeafBoundsOk at hbnd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hbnd
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d hbnd.1.2 hlr.1 x y hx0 hxm hy0 hy1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d hbnd.2 hlr.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
  | splitY mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    unfold treeZone3LeafBoundsOk at hbnd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hbnd
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md hbnd.1.2 hlr.1 x y hx0 hx1 hy0 hym
    · exact ihr x0n x0d x1n x1d mn md y1n y1d hbnd.2 hlr.2 x y hx0 hx1 (le_of_not_ge hym) hy1

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl
private lemma nat_min_eq (a b : Nat) : Nat.min a b = min a b := rfl

private lemma nat_sub_rad_le_of_nonneg {b : Ball48} {x : ℝ}
    (hb : b.contains x) (hx : 0 ≤ x) :
    ((Nat.sub b.mid b.rad : Nat) : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hO : (0 : ℝ) ≤ (O48 : ℝ) := by unfold O48; norm_num
  have hsc := (Ball48.contains_iff_scaled b x).mp hb
  rw [nat_sub_eq]
  by_cases hle : b.rad ≤ b.mid
  · rw [Nat.cast_sub hle]
    linarith [hsc.2.1]
  · have h0 : b.mid - b.rad = 0 := Nat.sub_eq_zero_of_le (Nat.lt_of_not_le hle).le
    rw [h0, Nat.cast_zero]
    positivity

private lemma zero_rad_ball_contains (m : Nat) (hok : Bool) (h : hok = true) :
    ({ mid := m, rad := 0, ok := hok } : Ball48).contains (((m : ℝ) - (O48 : ℝ)) / (S48 : ℝ)) := by
  rw [Ball48.contains_iff_scaled]
  have hS : (S48 : ℝ) ≠ 0 := by unfold S48; norm_num
  refine ⟨h, ?_, ?_⟩ <;> simp [div_mul_cancel₀ _ hS]

private lemma ofRat_nonneg_rad_le_one {num : Int} {den : Nat} (hn : 0 ≤ num)
    (hok : (Ball48.ofRat num den).ok = true) :
    O48 ≤ (Ball48.ofRat num den).mid ∧ (Ball48.ofRat num den).rad ≤ 1 := by
  unfold Ball48.ofRat at hok ⊢
  by_cases hden : (den == 0) = true
  · simp [hden] at hok
  · have hnum : num ≥ 0 := hn
    simp only [hden, Bool.false_eq_true, ↓reduceIte, hnum, nat_add_eq, Nat.le_add_right, true_and]
    split_ifs <;> omega

private lemma ofRat_rad_le_one (num : Int) (den : Nat) :
    (Ball48.ofRat num den).rad ≤ 1 := by
  unfold Ball48.ofRat
  by_cases hden : (den == 0) = true
  · simp [hden]
  · by_cases hnum : num ≥ 0
    · simp only [hden, Bool.false_eq_true, ↓reduceIte, hnum]
      split_ifs <;> simp
    · simp only [hden, Bool.false_eq_true, ↓reduceIte, hnum]
      split_ifs <;> simp

private lemma ballOfInterval_lo_ge' {x0n : Int} {x0d : Nat} {x1n : Int} {x1d : Nat}
    (hx0n : 0 ≤ x0n)
    (hok : (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).ok = true) :
    O48 ≤ (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).mid -
      (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).rad + 2 := by
  unfold MflConj39SmallRhoV2Cert.ballOfInterval at hok ⊢
  dsimp only at hok ⊢
  set bLo := Ball48.ofRat x0n x0d
  set bHi := Ball48.ofRat x1n x1d
  split_ifs at hok ⊢ with hbad
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, not_or, not_lt] at hbad
  have hLoOk : bLo.ok = true := by by_contra h; simp [h] at hbad
  have hMidLe : bLo.mid ≤ bHi.mid := hbad.2
  have hLoM : O48 ≤ bLo.mid := (ofRat_nonneg_rad_le_one hx0n hLoOk).1
  have hLoR : bLo.rad ≤ 1 := ofRat_rad_le_one x0n x0d
  have hHiR : bHi.rad ≤ 1 := ofRat_rad_le_one x1n x1d
  dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_max_eq]
  omega

private lemma ball48_sq_small_neg_contains_zero {b : Ball48}
    (hok : b.ok = true) (hrad : b.rad = 0) (hmid_lt : b.mid < O48) (hsmall : O48 - b.mid ≤ 2) :
    (Ball48.sq b).contains 0 := by
  unfold Ball48.sq
  have hnot : (!b.ok) = false := by simp [hok]
  have hnotge : ¬ (b.mid ≥ O48) := by omega
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, hnotge, hrad, nat_add_eq, nat_sub_eq,
    nat_mul_eq, nat_div_eq, nat_mod_eq, Nat.add_zero, Nat.zero_le, Nat.sub_zero]
  have hS : 4 < S48 := by unfold S48; norm_num
  have hsq_lt : (O48 - b.mid) * (O48 - b.mid) < S48 := by nlinarith
  have hdiv0 : (O48 - b.mid) * (O48 - b.mid) / S48 = 0 := Nat.div_eq_of_lt hsq_lt
  rw [Ball48.contains_iff_scaled]
  dsimp only
  rw [hdiv0]
  have hle_nat :
      (0 + (0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1)) / 2 ≤
      ((0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1) - 0 + 1) / 2 := by
    split_ifs <;> omega
  have hle_real :
      (((0 + (0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1)) / 2 : Nat) : ℝ) ≤
      ((((0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1) - 0 + 1) / 2 : Nat) : ℝ) :=
    by exact_mod_cast hle_nat
  refine ⟨rfl, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

private lemma ball48_sq_ok {b : Ball48} (hok : b.ok = true) : (Ball48.sq b).ok = true := by
  unfold Ball48.sq
  simp [hok]

private lemma ball48_sq_zero_rad_le_one {b : Ball48} (hok : b.ok = true) (hrad : b.rad = 0) :
    (Ball48.sq b).rad ≤ 1 := by
  unfold Ball48.sq
  have hnot : (!b.ok) = false := by simp [hok]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, hrad, nat_add_eq, nat_sub_eq,
    nat_mul_eq, nat_div_eq, nat_mod_eq, Nat.add_zero, Nat.zero_le, Nat.sub_zero]
  split_ifs <;> omega

private lemma one_sub_add_sq_nonneg (r : ℝ) : 0 ≤ 1 - r + r ^ 2 := by
  nlinarith [sq_nonneg (r - 1 / 2)]

private lemma cap1_interval_max {u v x : ℝ} (hux : u ≤ x) (hxv : x ≤ v) :
    1 - x + x ^ 2 ≤ max (1 - u + u ^ 2) (1 - v + v ^ 2) := by
  rcases eq_or_lt_of_le (le_trans hux hxv) with huv | huv
  · subst huv
    have : x = u := le_antisymm hxv hux
    subst this; exact le_max_left _ _
  · have hvu : 0 < v - u := sub_pos.mpr huv
    have hid : (v - x) * (1 - u + u ^ 2) + (x - u) * (1 - v + v ^ 2) - (v - u) * (1 - x + x ^ 2) =
        (v - u) * (x - u) * (v - x) := by ring
    have hrhs : 0 ≤ (v - u) * (x - u) * (v - x) :=
      mul_nonneg (mul_nonneg hvu.le (sub_nonneg.mpr hux)) (sub_nonneg.mpr hxv)
    have hM1 : 1 - u + u ^ 2 ≤ max (1 - u + u ^ 2) (1 - v + v ^ 2) := le_max_left _ _
    have hM2 : 1 - v + v ^ 2 ≤ max (1 - u + u ^ 2) (1 - v + v ^ 2) := le_max_right _ _
    have hcomb : (v - u) * (1 - x + x ^ 2) ≤
        (v - x) * max (1 - u + u ^ 2) (1 - v + v ^ 2) +
        (x - u) * max (1 - u + u ^ 2) (1 - v + v ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hM1 (sub_nonneg.mpr hxv)
      have h2 := mul_le_mul_of_nonneg_left hM2 (sub_nonneg.mpr hux)
      linarith
    have heq : (v - x) * max (1 - u + u ^ 2) (1 - v + v ^ 2) +
        (x - u) * max (1 - u + u ^ 2) (1 - v + v ^ 2) =
        (v - u) * max (1 - u + u ^ 2) (1 - v + v ^ 2) := by ring
    rw [heq] at hcomb
    exact le_of_mul_le_mul_left hcomb hvu

private lemma cap2_interval_max {u v x : ℝ} (hux : u ≤ x) (hxv : x ≤ v) (hv1 : v ≤ 1) :
    x ^ 2 + Real.sqrt 3 * (1 - x) * Real.sqrt (1 - x) ≤
      max (u ^ 2 + Real.sqrt 3 * (1 - u) * Real.sqrt (1 - u))
          (v ^ 2 + Real.sqrt 3 * (1 - v) * Real.sqrt (1 - v)) := by
  rcases eq_or_lt_of_le (le_trans hux hxv) with huv | huv
  · subst huv
    have : x = u := le_antisymm hxv hux
    subst this; exact le_max_left _ _
  · have hvu : 0 < v - u := sub_pos.mpr huv
    set t := (v - x) / (v - u)
    set s := (x - u) / (v - u)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxv) hvu.le
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hux) hvu.le
    have hts : t + s = 1 := by dsimp [t, s]; field_simp [hvu.ne']; ring
    have hx_eq : x = t * u + s * v := by dsimp [t, s]; field_simp [hvu.ne']; ring
    have h1mx_eq : 1 - x = t * (1 - u) + s * (1 - v) := by linarith
    have hx2_le : x ^ 2 ≤ t * u ^ 2 + s * v ^ 2 := by
      have : t * u ^ 2 + s * v ^ 2 - x ^ 2 = t * s * (u - v) ^ 2 := by
        rw [hx_eq]
        linear_combination -(t * u ^ 2 + s * v ^ 2) * hts
      linarith [mul_nonneg (mul_nonneg ht0 hs0) (sq_nonneg (u - v))]
    set α := Real.sqrt (1 - u)
    set γ := Real.sqrt (1 - v)
    set β := Real.sqrt (1 - x)
    have hα0 : 0 ≤ α := Real.sqrt_nonneg _
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    have hα2 : α ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    have hγ2 : γ ^ 2 = 1 - v := Real.sq_sqrt (by linarith)
    have hβ2 : β ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    have hβ3_le : (1 - x) * β ≤ t * ((1 - u) * α) + s * ((1 - v) * γ) := by
      rw [← hβ2, ← hα2, ← hγ2]
      have hsq : (t * α ^ 2 + s * γ ^ 2) ^ 3 ≤ (t * α ^ 3 + s * γ ^ 3) ^ 2 := by
        have hdiff : (t * α ^ 3 + s * γ ^ 3) ^ 2 - (t * α ^ 2 + s * γ ^ 2) ^ 3 =
            t * s * (t * (α ^ 3 * (α - γ) ^ 2 * (α + 2 * γ)) +
              s * (γ ^ 3 * (γ - α) ^ 2 * (γ + 2 * α))) := by
          linear_combination -(t ^ 2 * α ^ 6 + s ^ 2 * γ ^ 6 + 2 * t * s * α ^ 3 * γ ^ 3) * hts
        have hrhs : 0 ≤ t * s * (t * (α ^ 3 * (α - γ) ^ 2 * (α + 2 * γ)) +
            s * (γ ^ 3 * (γ - α) ^ 2 * (γ + 2 * α))) := by
          positivity
        linarith
      have hβ3_eq : (β ^ 2 * β) ^ 2 = (t * α ^ 2 + s * γ ^ 2) ^ 3 := by
        rw [show (β ^ 2 * β) ^ 2 = (β ^ 2) ^ 3 by ring, hβ2, h1mx_eq, hα2, hγ2]
      rw [← hβ3_eq] at hsq
      have hrhs_nn : 0 ≤ t * α ^ 3 + s * γ ^ 3 := by positivity
      have hle := le_of_sq_le_sq hsq hrhs_nn
      simpa [pow_succ, mul_assoc] using hle
    have hmul : Real.sqrt 3 * (1 - x) * β ≤
        t * (Real.sqrt 3 * (1 - u) * α) + s * (Real.sqrt 3 * (1 - v) * γ) := by
      have h := mul_le_mul_of_nonneg_left hβ3_le (Real.sqrt_nonneg 3)
      linarith
    have hcomb : x ^ 2 + Real.sqrt 3 * (1 - x) * β ≤
        t * (u ^ 2 + Real.sqrt 3 * (1 - u) * α) +
        s * (v ^ 2 + Real.sqrt 3 * (1 - v) * γ) := by linarith
    have hM : t * (u ^ 2 + Real.sqrt 3 * (1 - u) * α) +
        s * (v ^ 2 + Real.sqrt 3 * (1 - v) * γ) ≤
        max (u ^ 2 + Real.sqrt 3 * (1 - u) * α) (v ^ 2 + Real.sqrt 3 * (1 - v) * γ) := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (u ^ 2 + Real.sqrt 3 * (1 - u) * α)
        (v ^ 2 + Real.sqrt 3 * (1 - v) * γ)) ht0
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (u ^ 2 + Real.sqrt 3 * (1 - u) * α)
        (v ^ 2 + Real.sqrt 3 * (1 - v) * γ)) hs0
      calc t * (u ^ 2 + Real.sqrt 3 * (1 - u) * α) + s * (v ^ 2 + Real.sqrt 3 * (1 - v) * γ)
          ≤ t * max _ _ + s * max _ _ := add_le_add h1 h2
        _ = (t + s) * max _ _ := by ring
        _ = max _ _ := by rw [hts, one_mul]
    exact le_trans hcomb hM

/-! ## 5. `zone3_bulk_cert_sound` -/

private def zone3MuBall : Ball48 := MflConj39SmallRhoV2Cert.ballOfInterval 0 1 3 32

private def zone3RMaxBall : Ball48 := Ball48.ofRat 1 16

private def zone3DeltaRemBall (Wc : Ball48) : Ball48 :=
  MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0)
    (Ball48.sub (Ball48.sub (Ball48.ofInt 1) (Ball48.sq zone3MuBall)) Wc)

private def zone3BulkGainBall (a Wc : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  let cFkn := Ball48.ofRat 1435 10000
  let mu := zone3MuBall
  let mu2 := Ball48.sq mu
  let r := MflConj39SmallRhoV2Cert.ballOfInterval 0 1 1 16
  let r2 := Ball48.sq r
  let rMax := zone3RMaxBall
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall Wc
  let fknLb := Ball48.mul (Ball48.mul cFkn Wc)
    (MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0) (Ball48.sub Wc (Ball48.sq a)))
  let deltaRemEff := MflConj39SmallRhoV2Cert.ballMax deltaRem fknLb
  Ball48.mul (Ball48.ofRat 1 8)
    (Ball48.add (Ball48.mul (Ball48.sub one r2Max) deltaRemEff) (Ball48.mul r2 mu2))

private def zone3E2Ball (a Wc : Ball48) : Ball48 :=
  let w2 := Ball48.sq Wc
  let a4 := Ball48.sq (Ball48.sq a)
  MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0)
    (Ball48.sub (Ball48.mul (Ball48.ofInt 3) w2) (Ball48.mul (Ball48.ofInt 2) a4))

private def zone3E3Ball (a Wc : Ball48) : Ball48 :=
  let w2 := Ball48.sq Wc
  let w3 := Ball48.mul w2 Wc
  let a4 := Ball48.sq (Ball48.sq a)
  let a6 := Ball48.mul a4 (Ball48.sq a)
  MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0)
    (Ball48.add (Ball48.sub (Ball48.mul (Ball48.ofInt 15) w3)
      (Ball48.mul (Ball48.mul (Ball48.ofInt 30) Wc) a4)) (Ball48.mul (Ball48.ofInt 16) a6))

private def zone3P2Ball (a Wc : Ball48) : Ball48 :=
  let sq3 := Ball48.sqrt (Ball48.ofInt 3)
  let rMax := zone3RMaxBall
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall Wc
  let E2 := zone3E2Ball a Wc
  let sqDel := MflConj39SmallRhoV2Cert.ballSqrtUb deltaRem
  let sqW := MflConj39SmallRhoV2Cert.ballSqrtUb Wc
  let ell2 := Ball48.mul (Ball48.sqrt sq3) sqW
  let rk2 := Ball48.mul (Ball48.mul (Ball48.ofInt 3) rMax) sqDel
  Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add E2 (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2Max)
          (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 6)) Wc) sqW) sqDel)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq ell2)) (Ball48.sq rk2)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) ell2) (Ball48.mul (Ball48.sq rk2) rk2)))
    (Ball48.sq (Ball48.sq rk2))

private def zone3P3Ball (a Wc : Ball48) : Ball48 :=
  let rMax := zone3RMaxBall
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall Wc
  let w2 := Ball48.sq Wc
  let E3 := zone3E3Ball a Wc
  let sqDel := MflConj39SmallRhoV2Cert.ballSqrtUb deltaRem
  let sqW := MflConj39SmallRhoV2Cert.ballSqrtUb Wc
  let ell3 := Ball48.mul (Ball48.ofRat 1571 1000) sqW
  let rk3 := Ball48.mul (Ball48.mul (Ball48.ofInt 5) rMax) sqDel
  let e3_2 := Ball48.sq ell3
  let e3_3 := Ball48.mul e3_2 ell3
  let e3_4 := Ball48.sq e3_2
  let r3_2 := Ball48.sq rk3
  let r3_3 := Ball48.mul r3_2 rk3
  let r3_4 := Ball48.sq r3_2
  let r3_5 := Ball48.mul r3_4 rk3
  let r3_6 := Ball48.mul r3_4 r3_2
  Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add
          (Ball48.add
            (Ball48.add E3 (Ball48.mul (Ball48.mul (Ball48.ofInt 6) r2Max)
              (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 25) w2) sqW) sqDel)))
            (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_4) r3_2))
          (Ball48.mul (Ball48.mul (Ball48.ofInt 20) e3_3) r3_3))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_2) r3_4))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) ell3) r3_5))
    r3_6

private def zone3Eu2Ball (Wc : Ball48) : Ball48 :=
  Ball48.add Wc (Ball48.mul (Ball48.sq zone3RMaxBall) (zone3DeltaRemBall Wc))

private def zone3Eu3Ball (a Wc : Ball48) : Ball48 :=
  let sq3 := Ball48.sqrt (Ball48.ofInt 3)
  let rMax := zone3RMaxBall
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall Wc
  let w2 := Ball48.sq Wc
  let a4 := Ball48.sq (Ball48.sq a)
  let sqDel := MflConj39SmallRhoV2Cert.ballSqrtUb deltaRem
  let sqW := MflConj39SmallRhoV2Cert.ballSqrtUb Wc
  Ball48.add
    (Ball48.add
      (Ball48.mul (Ball48.mul (Ball48.ofInt 3) r2Max)
        (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 2))
          (MflConj39SmallRhoV2Cert.ballSqrtUb (Ball48.sub w2 a4))) sqDel))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sqrt sq3))
        (Ball48.mul r2Max rMax)) sqW) deltaRem))
    (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sq r2Max)) (Ball48.mul deltaRem sqDel))

private def zone3Eu4Ball (a Wc : Ball48) : Ball48 :=
  Ball48.mul (Ball48.sq zone3RMaxBall) (zone3P2Ball a Wc)

private def zone3Eu5Ball (a Wc : Ball48) : Ball48 :=
  let rMax := zone3RMaxBall
  let r2Max := Ball48.sq rMax
  Ball48.mul (Ball48.mul (Ball48.mul r2Max rMax)
    (MflConj39SmallRhoV2Cert.ballSqrtUb (zone3P2Ball a Wc)))
    (MflConj39SmallRhoV2Cert.ballSqrtUb (zone3P3Ball a Wc))

private def zone3Eu6Ball (a Wc : Ball48) : Ball48 :=
  Ball48.mul (Ball48.sq (Ball48.sq zone3RMaxBall)) (zone3P3Ball a Wc)

private def zone3Eu4MBall (a Wc : Ball48) : Ball48 :=
  let mu := zone3MuBall
  let mu2 := Ball48.sq mu
  Ball48.add (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 6) mu2) (zone3Eu2Ball Wc))
    (Ball48.mul (Ball48.mul (Ball48.ofInt 4) mu) (zone3Eu3Ball a Wc))) (zone3Eu4Ball a Wc)

private def zone3Eu6MBall (a Wc : Ball48) : Ball48 :=
  let mu := zone3MuBall
  let mu2 := Ball48.sq mu
  Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 15) (Ball48.sq mu2)) (zone3Eu2Ball Wc))
          (Ball48.mul (Ball48.mul (Ball48.ofInt 20) (Ball48.mul mu2 mu)) (zone3Eu3Ball a Wc)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 15) mu2) (zone3Eu4Ball a Wc)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) mu) (zone3Eu5Ball a Wc)))
    (zone3Eu6Ball a Wc)

private def zone3Eu6FullBall (a Wc : Ball48) : Ball48 :=
  let mu2 := Ball48.sq zone3MuBall
  let r2Max := Ball48.sq zone3RMaxBall
  Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 576) (Ball48.sq mu2)) r2Max) (zone3Eu6MBall a Wc)

private def zone3Tau3Ball : Ball48 :=
  let one := Ball48.ofInt 1
  let c2 := Ball48.ofRat 5 128
  let c3 := Ball48.ofRat 21 1024
  Ball48.sub (Ball48.sub (Ball48.sub (Ball48.sub one
    (Ball48.mul (Ball48.ofRat 1 2) (Ball48.sqrt (Ball48.ofInt 2))))
    (Ball48.ofRat 1 8)) c2) c3

private def zone3BulkLossBall (a Wc : Ball48) : Ball48 :=
  let c2 := Ball48.ofRat 5 128
  let c3 := Ball48.ofRat 21 1024
  Ball48.add (Ball48.add (Ball48.mul c2 (zone3Eu4MBall a Wc)) (Ball48.mul c3 (zone3Eu6MBall a Wc)))
    (Ball48.mul zone3Tau3Ball (zone3Eu6FullBall a Wc))

private lemma zone3_deltaRem_sound
    {Wc : Ball48} {y μ : ℝ}
    (cWc_y : Wc.contains y) (hy_le_one : y ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 3 / 32)
    (hdrOk : (zone3DeltaRemBall Wc).ok = true) :
    (zone3DeltaRemBall Wc).contains (zone3DeltaRem y μ) := by
  unfold zone3DeltaRemBall
  unfold zone3DeltaRemBall at hdrOk
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have hsubOk := (Ball48.ok_of_max hdrOk).2
  have h1mu2Ok := (Ball48.ok_of_sub hsubOk).1
  have hmu2Ok := (Ball48.ok_of_sub h1mu2Ok).2
  have hmuOk := Ball48.ok_of_sq hmu2Ok
  have cmu : zone3MuBall.contains μ :=
    smallRho_ballOfInterval_sound hmuOk (by norm_num; exact hμ0) (by norm_num; exact hμ1)
  have cmu2 : (Ball48.sq zone3MuBall).contains (μ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cmu hmu2Ok
  have c1 : (Ball48.ofInt 1).contains 1 := by
    simpa using Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mu2Ok).1
  have c0 : (Ball48.ofInt 0).contains 0 := by
    simpa using Ball48.ofInt_sound 0 (Ball48.ok_of_max hdrOk).1
  have cdel_raw : (Ball48.sub (Ball48.sub (Ball48.ofInt 1) (Ball48.sq zone3MuBall)) Wc).contains
      (1 - μ ^ 2 - y) :=
    Ball48.sub_sound (Ball48.sub_sound c1 cmu2 h1mu2Ok) cWc_y hsubOk
  have cdel_s : 0 ≤ (1 - μ ^ 2 - y) * (S48 : ℝ) + (O48 : ℝ) := by
    have hμ2 : μ ^ 2 ≤ 1 := by
      calc μ ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hμ0 hμ1 2
        _ ≤ 1 := by norm_num
    have hSO : (S48 : ℝ) ≤ (O48 : ℝ) := by unfold S48 O48; norm_num
    have hlb : -1 ≤ 1 - μ ^ 2 - y := by linarith
    have hmul : (-1 : ℝ) * (S48 : ℝ) ≤ (1 - μ ^ 2 - y) * (S48 : ℝ) :=
      mul_le_mul_of_nonneg_right hlb hS.le
    linarith
  exact smallRho_ballMax_sound c0 cdel_raw (Or.inr hzero_s) (Or.inr cdel_s) hdrOk

private lemma zone3_bulk_gain_sound
    {a Wc : Ball48} {x y ρ μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx2_le_y : x ^ 2 ≤ y) (hy_le_one : y ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 3 / 32)
    (hgainOk : (zone3BulkGainBall a Wc).ok = true) :
    (zone3BulkGainBall a Wc).contains (zone3BulkGain ρ x y μ) := by
  unfold zone3BulkGainBall zone3BulkGain
  unfold zone3BulkGainBall at hgainOk
  dsimp only at hgainOk ⊢
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have hy_nn : 0 ≤ y := le_trans (sq_nonneg x) hx2_le_y
  have hg1Ok := (Ball48.ok_of_mul hgainOk).1
  have hg2Ok := (Ball48.ok_of_mul hgainOk).2
  have hgdOk := (Ball48.ok_of_add hg2Ok).1
  have hgrOk := (Ball48.ok_of_add hg2Ok).2
  have h1mrOk := (Ball48.ok_of_mul hgdOk).1
  have hdeOk := (Ball48.ok_of_mul hgdOk).2
  have hdrOk := (Ball48.ok_of_max hdeOk).1
  have hfknOk := (Ball48.ok_of_max hdeOk).2
  have hr2Ok := (Ball48.ok_of_mul hgrOk).1
  have hmu2Ok := (Ball48.ok_of_mul hgrOk).2
  have hrOk := Ball48.ok_of_sq hr2Ok
  have hmuOk := Ball48.ok_of_sq hmu2Ok
  have hrMaxOk := Ball48.ok_of_sq (Ball48.ok_of_sub h1mrOk).2
  have hfkn1Ok := (Ball48.ok_of_mul hfknOk).1
  have hfknMaxOk := (Ball48.ok_of_mul hfknOk).2
  have hcFknOk := (Ball48.ok_of_mul hfkn1Ok).1
  have cmu : zone3MuBall.contains μ :=
    smallRho_ballOfInterval_sound hmuOk (by norm_num; exact hμ0) (by norm_num; exact hμ1)
  have cmu2 : (Ball48.sq zone3MuBall).contains (μ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cmu hmu2Ok
  have cr : (MflConj39SmallRhoV2Cert.ballOfInterval 0 1 1 16).contains ρ :=
    smallRho_ballOfInterval_sound hrOk (by norm_num; exact hρ0.le) (by norm_num; exact hρ1)
  have cr2 : (Ball48.sq (MflConj39SmallRhoV2Cert.ballOfInterval 0 1 1 16)).contains (ρ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cr hr2Ok
  have crMax : zone3RMaxBall.contains (1 / 16 : ℝ) := (Ball48.ofRat_sound 1 16 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall).contains ((1 / 16 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax (Ball48.ok_of_sub h1mrOk).2
  have c1 : (Ball48.ofInt 1).contains 1 := by
    simpa using Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mrOk).1
  have c0 : (Ball48.ofInt 0).contains 0 := by
    simpa using Ball48.ofInt_sound 0 (Ball48.ok_of_max hfknMaxOk).1
  have cdel := zone3_deltaRem_sound cWc_y hy_le_one hμ0 hμ1 hdrOk
  have hdel_nn : 0 ≤ zone3DeltaRem y μ := le_max_left _ _
  have ca2 : (Ball48.sq a).contains (x ^ 2) := by
    rw [sq]; exact Ball48.sq_sound ha_x (Ball48.ok_of_sub (Ball48.ok_of_max hfknMaxOk).2).2
  have cw_ma2 : (Ball48.sub Wc (Ball48.sq a)).contains (y - x ^ 2) :=
    Ball48.sub_sound cWc_y ca2 (Ball48.ok_of_max hfknMaxOk).2
  have cfkn_max_s : 0 ≤ (y - x ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
    have hyx2 : 0 ≤ y - x ^ 2 := sub_nonneg.mpr hx2_le_y
    positivity
  have cfkn_max : (MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0) (Ball48.sub Wc (Ball48.sq a))).contains
      (max 0 (y - x ^ 2)) :=
    smallRho_ballMax_sound c0 cw_ma2 (Or.inr hzero_s) (Or.inr cfkn_max_s) hfknMaxOk
  have cfkn : (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) Wc)
      (MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0) (Ball48.sub Wc (Ball48.sq a)))).contains
      (zone3FknLb x y) :=
    Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofRat_sound 1435 10000 hcFknOk).2 cWc_y hfkn1Ok)
      cfkn_max hfknOk
  have cfkn_nn : 0 ≤ zone3FknLb x y := by unfold zone3FknLb; positivity
  have cdel_eff : (MflConj39SmallRhoV2Cert.ballMax (zone3DeltaRemBall Wc) _).contains
      (zone3DeltaRemEff x y μ) :=
    smallRho_ballMax_sound cdel cfkn (Or.inr (by positivity)) (Or.inr (by positivity)) hdeOk
  exact Ball48.mul_sound (Ball48.ofRat_sound 1 8 hg1Ok).2
    (Ball48.add_sound
      (Ball48.mul_sound (Ball48.sub_sound c1 cr2Max h1mrOk) cdel_eff hgdOk)
      (Ball48.mul_sound cr2 cmu2 hgrOk) hg2Ok)
    hgainOk

private lemma zone3_E2_sound
    {a Wc : Ball48} {x y : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y) (hx2_le_y : x ^ 2 ≤ y)
    (hE2Ok : (zone3E2Ball a Wc).ok = true) :
    (zone3E2Ball a Wc).contains (zone3E2 x y) := by
  unfold zone3E2Ball
  unfold zone3E2Ball at hE2Ok
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have hsubOk := (Ball48.ok_of_max hE2Ok).2
  have hm3Ok := (Ball48.ok_of_sub hsubOk).1
  have hm2Ok := (Ball48.ok_of_sub hsubOk).2
  have hw2Ok := (Ball48.ok_of_mul hm3Ok).2
  have ha4Ok := (Ball48.ok_of_mul hm2Ok).2
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (x ^ 4) := by
    have h := Ball48.sq_sound (Ball48.sq_sound ha_x ha2Ok) ha4Ok
    convert h using 1; ring
  have cE2_raw : (Ball48.sub (Ball48.mul (Ball48.ofInt 3) (Ball48.sq Wc))
      (Ball48.mul (Ball48.ofInt 2) (Ball48.sq (Ball48.sq a)))).contains (3 * y ^ 2 - 2 * x ^ 4) :=
    Ball48.sub_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul hm3Ok).1) cw2 hm3Ok)
      (Ball48.mul_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_mul hm2Ok).1) ca4 hm2Ok)
      hsubOk
  exact smallRho_ballMax_sound (Ball48.ofInt_sound 0 (Ball48.ok_of_max hE2Ok).1) cE2_raw
    (Or.inr hzero_s)
    (Or.inr (by
      have h1 : 0 ≤ 3 * y ^ 2 - 2 * x ^ 4 := by
        have : x ^ 4 ≤ y ^ 2 := by nlinarith [sq_nonneg x, hx2_le_y]
        nlinarith
      positivity))
    hE2Ok

private lemma zone3_E3_sound
    {a Wc : Ball48} {x y : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (_hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y)
    (hE3Ok : (zone3E3Ball a Wc).ok = true) :
    (zone3E3Ball a Wc).contains (zone3E3 x y) := by
  unfold zone3E3Ball
  unfold zone3E3Ball at hE3Ok
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have haddOk := (Ball48.ok_of_max hE3Ok).2
  have hsubOk := (Ball48.ok_of_add haddOk).1
  have hm15Ok := (Ball48.ok_of_sub hsubOk).1
  have hm30Ok := (Ball48.ok_of_sub hsubOk).2
  have hm16Ok := (Ball48.ok_of_add haddOk).2
  have hw3Ok := (Ball48.ok_of_mul hm15Ok).2
  have hw2Ok := (Ball48.ok_of_mul hw3Ok).1
  have ha4Ok := (Ball48.ok_of_mul hm30Ok).2
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have ha6Ok := (Ball48.ok_of_mul hm16Ok).2
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have cw3 : (Ball48.mul (Ball48.sq Wc) Wc).contains (y ^ 3) := by
    convert Ball48.mul_sound cw2 cWc_y hw3Ok using 1; ring
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (x ^ 4) := by
    have h := Ball48.sq_sound (Ball48.sq_sound ha_x ha2Ok) ha4Ok
    convert h using 1; ring
  have ca6 : (Ball48.mul (Ball48.sq (Ball48.sq a)) (Ball48.sq a)).contains (x ^ 6) := by
    have h := Ball48.mul_sound ca4 (Ball48.sq_sound ha_x ha2Ok) ha6Ok
    convert h using 1; ring
  have cE3_raw : (Ball48.add (Ball48.sub (Ball48.mul (Ball48.ofInt 15) (Ball48.mul (Ball48.sq Wc) Wc))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 30) Wc) (Ball48.sq (Ball48.sq a))))
      (Ball48.mul (Ball48.ofInt 16) (Ball48.mul (Ball48.sq (Ball48.sq a)) (Ball48.sq a)))).contains
      (15 * y ^ 3 - 30 * y * x ^ 4 + 16 * x ^ 6) := by
    have h1 := Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul hm15Ok).1) cw3 hm15Ok
    have h2 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 30 (Ball48.ok_of_mul (Ball48.ok_of_mul hm30Ok).1).1)
        cWc_y (Ball48.ok_of_mul hm30Ok).1)
      ca4 hm30Ok
    have h3 := Ball48.mul_sound (Ball48.ofInt_sound 16 (Ball48.ok_of_mul hm16Ok).1) ca6 hm16Ok
    convert Ball48.add_sound (Ball48.sub_sound h1 h2 hsubOk) h3 haddOk using 1
  exact smallRho_ballMax_sound (Ball48.ofInt_sound 0 (Ball48.ok_of_max hE3Ok).1) cE3_raw
    (Or.inr hzero_s)
    (Or.inr (by
      have h1 : 0 ≤ 15 * y ^ 3 - 30 * y * x ^ 4 + 16 * x ^ 6 := by
        have hxy4 : x ^ 4 ≤ y ^ 2 := by nlinarith [sq_nonneg x, hx2_le_y]
        nlinarith [sq_nonneg (y - x ^ 2), sq_nonneg x]
      positivity))
    hE3Ok

private lemma zone3_P2_sound
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y) (hx2_le_y : x ^ 2 ≤ y)
    (cdel : (zone3DeltaRemBall Wc).contains (zone3DeltaRem y μ))
    (hP2Ok : (zone3P2Ball a Wc).ok = true) :
    ∃ P2R : ℝ, (zone3P2Ball a Wc).contains P2R ∧ zone3P2 (1 / 16) x y μ ≤ P2R := by
  unfold zone3P2Ball
  unfold zone3P2Ball at hP2Ok
  have hy_nn : 0 ≤ y := le_trans (sq_nonneg x) hx2_le_y
  have hP2_12Ok := (Ball48.ok_of_add hP2Ok).1
  have hP2_4Ok := (Ball48.ok_of_add hP2Ok).2
  have hP2_13Ok := (Ball48.ok_of_add hP2_12Ok).1
  have hP2_3Ok := (Ball48.ok_of_add hP2_12Ok).2
  have hP2_1Ok := (Ball48.ok_of_add hP2_13Ok).1
  have hP2_2Ok := (Ball48.ok_of_add hP2_13Ok).2
  have hE2Ok := (Ball48.ok_of_add hP2_1Ok).1
  have hP2cOk := (Ball48.ok_of_add hP2_1Ok).2
  have h4r2Ok := (Ball48.ok_of_mul hP2cOk).1
  have hr2MaxOk := (Ball48.ok_of_mul h4r2Ok).2
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have hP2c2Ok := (Ball48.ok_of_mul hP2cOk).2
  have hP2c3Ok := (Ball48.ok_of_mul hP2c2Ok).1
  have hsqDelOk := (Ball48.ok_of_mul hP2c2Ok).2
  have hP2c4Ok := (Ball48.ok_of_mul hP2c3Ok).1
  have hsqWOk := (Ball48.ok_of_mul hP2c3Ok).2
  have hsq6Ok := (Ball48.ok_of_mul hP2c4Ok).1
  have hell2Ok := Ball48.ok_of_sq (Ball48.ok_of_mul (Ball48.ok_of_mul hP2_2Ok).1).2
  have hsqsq3Ok := (Ball48.ok_of_mul hell2Ok).1
  have hsq3Ok := Ball48.ok_of_sqrt hsqsq3Ok
  have hrk2Ok := Ball48.ok_of_sq (Ball48.ok_of_mul hP2_2Ok).2
  obtain ⟨uDel, huDel0, hdel_uDel, hsqDel_le, cuDel⟩ := smallRho_ballSqrtUb_sound cdel hsqDelOk
  obtain ⟨uW, huW0, hy_uW, hsqW_le, cuW⟩ := smallRho_ballSqrtUb_sound cWc_y hsqWOk
  have cE2 := zone3_E2_sound ha_x cWc_y hx2_le_y hE2Ok
  have csq6 : (Ball48.sqrt (Ball48.ofInt 6)).contains (Real.sqrt 6) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_sqrt hsq6Ok)) hsq6Ok).2
  have csq3 : (Ball48.sqrt (Ball48.ofInt 3)).contains (Real.sqrt 3) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)) hsq3Ok).2
  have csqsq3 : (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))).contains (Real.sqrt (Real.sqrt 3)) :=
    (Ball48.sqrt_sound csq3 hsqsq3Ok).2
  have crMax : zone3RMaxBall.contains (1 / 16 : ℝ) := (Ball48.ofRat_sound 1 16 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall).contains ((1 / 16 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  set sD := Real.sqrt uDel
  set sW := Real.sqrt uW
  set ell2R := Real.sqrt (Real.sqrt 3) * sW
  set rk2R := 3 * (1 / 16 : ℝ) * sD
  set P2R := zone3E2 x y +
    4 * ((1 / 16 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD) +
    6 * ell2R ^ 2 * rk2R ^ 2 + 4 * ell2R * rk2R ^ 3 + rk2R ^ 4
  have cell2 : (Ball48.mul (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3)))
      (MflConj39SmallRhoV2Cert.ballSqrtUb Wc)).contains ell2R :=
    Ball48.mul_sound csqsq3 cuW hell2Ok
  have crk2 : (Ball48.mul (Ball48.mul (Ball48.ofInt 3) zone3RMaxBall)
      (MflConj39SmallRhoV2Cert.ballSqrtUb (zone3DeltaRemBall Wc))).contains rk2R :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 3
      (Ball48.ok_of_mul (Ball48.ok_of_mul hrk2Ok).1).1) crMax (Ball48.ok_of_mul hrk2Ok).1)
      cuDel hrk2Ok
  have hc1 : (Ball48.mul (Ball48.mul (Ball48.ofInt 4) (Ball48.sq zone3RMaxBall))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 6)) Wc)
        (MflConj39SmallRhoV2Cert.ballSqrtUb Wc))
        (MflConj39SmallRhoV2Cert.ballSqrtUb (zone3DeltaRemBall Wc)))).contains
      (4 * ((1 / 16 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD)) := by
    have ha := Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul h4r2Ok).1) cr2Max h4r2Ok
    have hb := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound csq6 cWc_y hP2c4Ok) cuW hP2c3Ok)
      cuDel hP2c2Ok
    exact Ball48.mul_sound ha hb hP2cOk
  have h6_1 := (Ball48.ok_of_mul hP2_2Ok).1
  have h6_2 := (Ball48.ok_of_mul hP2_2Ok).2
  have hc2 := Ball48.mul_sound
    (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6_1).1)
      (Ball48.sq_sound cell2 (Ball48.ok_of_mul h6_1).2) h6_1)
    (Ball48.sq_sound crk2 h6_2) hP2_2Ok
  have h4_1 := (Ball48.ok_of_mul hP2_3Ok).1
  have h4_2 := (Ball48.ok_of_mul hP2_3Ok).2
  have hc3 := Ball48.mul_sound
    (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul h4_1).1) cell2 h4_1)
    (Ball48.mul_sound (Ball48.sq_sound crk2 (Ball48.ok_of_mul h4_2).1) crk2 h4_2) hP2_3Ok
  have hc4 := Ball48.sq_sound (Ball48.sq_sound crk2 (Ball48.ok_of_sq hP2_4Ok)) hP2_4Ok
  have cP2 : (zone3P2Ball a Wc).contains P2R := by
    have h := Ball48.add_sound
      (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound cE2 hc1 hP2_1Ok) hc2 hP2_13Ok) hc3 hP2_12Ok)
      hc4 hP2Ok
    have hP2R_def : P2R = zone3E2 x y +
        4 * ((1 / 16 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD) +
        6 * ell2R ^ 2 * rk2R ^ 2 + 4 * ell2R * rk2R ^ 3 + rk2R ^ 4 := rfl
    rw [hP2R_def]
    convert h using 1
    norm_cast
    ring
  have hP2_le : zone3P2 (1 / 16) x y μ ≤ P2R := by
    unfold zone3P2
    dsimp only
    rw [show P2R = zone3E2 x y +
      4 * ((1 / 16 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD) +
      6 * ell2R ^ 2 * rk2R ^ 2 + 4 * ell2R * rk2R ^ 3 + rk2R ^ 4 from rfl]
    have h1 := Real.sqrt_le_sqrt hdel_uDel
    have h2 := Real.sqrt_le_sqrt hy_uW
    have h1nn : 0 ≤ Real.sqrt (zone3DeltaRem y μ) := Real.sqrt_nonneg _
    have hell : Real.sqrt (Real.sqrt 3) * Real.sqrt y ≤ ell2R :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    have hrk : 3 * (1 / 16 : ℝ) * Real.sqrt (zone3DeltaRem y μ) ≤ rk2R :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hell_nn : 0 ≤ Real.sqrt (Real.sqrt 3) * Real.sqrt y := by positivity
    have hrk_nn : 0 ≤ 3 * (1 / 16 : ℝ) * Real.sqrt (zone3DeltaRem y μ) := by positivity
    have hcross : Real.sqrt 6 * y * Real.sqrt y * Real.sqrt (zone3DeltaRem y μ) ≤
        Real.sqrt 6 * y * sW * sD := by
      have ha : Real.sqrt 6 * y * Real.sqrt y ≤ Real.sqrt 6 * y * sW :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul ha h1 h1nn (by positivity)
    have h6 : 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt y) ^ 2 *
          (3 * (1 / 16 : ℝ) * Real.sqrt (zone3DeltaRem y μ)) ^ 2 ≤
        6 * ell2R ^ 2 * rk2R ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 2) (by norm_num))
        (pow_le_pow_left₀ hrk_nn hrk 2) (by positivity) (by positivity)
    have h4 : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt y) *
          (3 * (1 / 16 : ℝ) * Real.sqrt (zone3DeltaRem y μ)) ^ 3 ≤
        4 * ell2R * rk2R ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hell (by norm_num))
        (pow_le_pow_left₀ hrk_nn hrk 3) (by positivity) (by positivity)
    have hr4 := pow_le_pow_left₀ hrk_nn hrk 4
    linarith [mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 4 * (1 / 16 : ℝ) ^ 2)]
  exact ⟨P2R, cP2, hP2_le⟩

private lemma zone3_P3_sound
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y)
    (cdel : (zone3DeltaRemBall Wc).contains (zone3DeltaRem y μ))
    (hP3Ok : (zone3P3Ball a Wc).ok = true) :
    ∃ P3R : ℝ, (zone3P3Ball a Wc).contains P3R ∧ zone3P3 (1 / 16) x y μ ≤ P3R := by
  unfold zone3P3Ball
  unfold zone3P3Ball at hP3Ok
  have hy_nn : 0 ≤ y := le_trans (sq_nonneg x) hx2_le_y
  have hP3_15Ok := (Ball48.ok_of_add hP3Ok).1
  have hP3_6Ok := (Ball48.ok_of_add hP3Ok).2
  have hP3_14Ok := (Ball48.ok_of_add hP3_15Ok).1
  have hP3_5Ok := (Ball48.ok_of_add hP3_15Ok).2
  have hP3_13Ok := (Ball48.ok_of_add hP3_14Ok).1
  have hP3_4Ok := (Ball48.ok_of_add hP3_14Ok).2
  have hP3_12Ok := (Ball48.ok_of_add hP3_13Ok).1
  have hP3_3Ok := (Ball48.ok_of_add hP3_13Ok).2
  have hP3_11Ok := (Ball48.ok_of_add hP3_12Ok).1
  have hP3_2Ok := (Ball48.ok_of_add hP3_12Ok).2
  have hE3Ok := (Ball48.ok_of_add hP3_11Ok).1
  have hP3cOk := (Ball48.ok_of_add hP3_11Ok).2
  have h6r2Ok := (Ball48.ok_of_mul hP3cOk).1
  have hr2MaxOk := (Ball48.ok_of_mul h6r2Ok).2
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have hP3c2Ok := (Ball48.ok_of_mul hP3cOk).2
  have hP3c3Ok := (Ball48.ok_of_mul hP3c2Ok).1
  have hsqDelOk := (Ball48.ok_of_mul hP3c2Ok).2
  have hP3c4Ok := (Ball48.ok_of_mul hP3c3Ok).1
  have hsqWOk := (Ball48.ok_of_mul hP3c3Ok).2
  have h25Ok := (Ball48.ok_of_mul hP3c4Ok).1
  have hw2Ok := (Ball48.ok_of_mul hP3c4Ok).2
  have hrk3Ok := Ball48.ok_of_sq (Ball48.ok_of_mul hP3_2Ok).2
  have hell3Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_5Ok).1).2
  obtain ⟨uDel, huDel0, hdel_uDel, hsqDel_le, cuDel⟩ := smallRho_ballSqrtUb_sound cdel hsqDelOk
  obtain ⟨uW, huW0, hy_uW, hsqW_le, cuW⟩ := smallRho_ballSqrtUb_sound cWc_y hsqWOk
  have cE3 := zone3_E3_sound ha_x cWc_y hx_nn hx2_le_y hE3Ok
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have c25 : (Ball48.ofInt 25).contains (25 : ℝ) :=
    Ball48.ofInt_sound 25 h25Ok
  have crMax : zone3RMaxBall.contains (1 / 16 : ℝ) := (Ball48.ofRat_sound 1 16 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall).contains ((1 / 16 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  set sD := Real.sqrt uDel
  set sW := Real.sqrt uW
  set ell3R := (1571 / 1000 : ℝ) * sW
  set rk3R := 5 * (1 / 16 : ℝ) * sD
  set P3R := zone3E3 x y +
    6 * ((1 / 16 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD) +
    15 * ell3R ^ 4 * rk3R ^ 2 + 20 * ell3R ^ 3 * rk3R ^ 3 +
    15 * ell3R ^ 2 * rk3R ^ 4 + 6 * ell3R * rk3R ^ 5 + rk3R ^ 6
  have cell3 : (Ball48.mul (Ball48.ofRat 1571 1000)
      (MflConj39SmallRhoV2Cert.ballSqrtUb Wc)).contains ell3R :=
    Ball48.mul_sound (Ball48.ofRat_sound 1571 1000 (Ball48.ok_of_mul hell3Ok).1).2 cuW hell3Ok
  have crk3 : (Ball48.mul (Ball48.mul (Ball48.ofInt 5) zone3RMaxBall)
      (MflConj39SmallRhoV2Cert.ballSqrtUb (zone3DeltaRemBall Wc))).contains rk3R :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 5
      (Ball48.ok_of_mul (Ball48.ok_of_mul hrk3Ok).1).1) crMax (Ball48.ok_of_mul hrk3Ok).1)
      cuDel hrk3Ok
  have ce3_2 := Ball48.sq_sound cell3 (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_4Ok).1).2
  have ce3_3 := Ball48.mul_sound ce3_2 cell3 (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_3Ok).1).2
  have ce3_4 := Ball48.sq_sound ce3_2 (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_2Ok).1).2
  have cr3_2 := Ball48.sq_sound crk3 (Ball48.ok_of_mul hP3_2Ok).2
  have cr3_3 := Ball48.mul_sound cr3_2 crk3 (Ball48.ok_of_mul hP3_3Ok).2
  have cr3_4 := Ball48.sq_sound cr3_2 (Ball48.ok_of_mul hP3_4Ok).2
  have cr3_5 := Ball48.mul_sound cr3_4 crk3 (Ball48.ok_of_mul hP3_5Ok).2
  have cr3_6 := Ball48.mul_sound cr3_4 cr3_2 hP3_6Ok
  have hc1 : (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq zone3RMaxBall))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 25) (Ball48.sq Wc))
        (MflConj39SmallRhoV2Cert.ballSqrtUb Wc))
        (MflConj39SmallRhoV2Cert.ballSqrtUb (zone3DeltaRemBall Wc)))).contains
      (6 * ((1 / 16 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD)) :=
    Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6r2Ok).1) cr2Max h6r2Ok)
      (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound c25 cw2 hP3c4Ok) cuW hP3c3Ok)
        cuDel hP3c2Ok)
      hP3cOk
  have h15_4_Ok := (Ball48.ok_of_mul hP3_2Ok).1
  have hc2 : _ :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul h15_4_Ok).1)
      ce3_4 h15_4_Ok) cr3_2 hP3_2Ok
  have h20_3_Ok := (Ball48.ok_of_mul hP3_3Ok).1
  have hc3 : _ :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 20 (Ball48.ok_of_mul h20_3_Ok).1)
      ce3_3 h20_3_Ok) cr3_3 hP3_3Ok
  have h15_2_Ok := (Ball48.ok_of_mul hP3_4Ok).1
  have hc4 : _ :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul h15_2_Ok).1)
      ce3_2 h15_2_Ok) cr3_4 hP3_4Ok
  have h6_1_Ok := (Ball48.ok_of_mul hP3_5Ok).1
  have hc5 : _ :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6_1_Ok).1)
      cell3 h6_1_Ok) cr3_5 hP3_5Ok
  have cP3 : (zone3P3Ball a Wc).contains P3R := by
    have h := Ball48.add_sound
      (Ball48.add_sound
        (Ball48.add_sound
          (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound cE3 hc1 hP3_11Ok) hc2 hP3_12Ok)
            hc3 hP3_13Ok) hc4 hP3_14Ok) hc5 hP3_15Ok) cr3_6 hP3Ok
    have hP3R_def : P3R = zone3E3 x y +
        6 * ((1 / 16 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD) +
        15 * ell3R ^ 4 * rk3R ^ 2 + 20 * ell3R ^ 3 * rk3R ^ 3 +
        15 * ell3R ^ 2 * rk3R ^ 4 + 6 * ell3R * rk3R ^ 5 + rk3R ^ 6 := rfl
    rw [hP3R_def]
    convert h using 1
    norm_cast
    ring
  have hP3_le : zone3P3 (1 / 16) x y μ ≤ P3R := by
    unfold zone3P3
    dsimp only
    rw [show P3R = zone3E3 x y +
      6 * ((1 / 16 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD) +
      15 * ell3R ^ 4 * rk3R ^ 2 + 20 * ell3R ^ 3 * rk3R ^ 3 +
      15 * ell3R ^ 2 * rk3R ^ 4 + 6 * ell3R * rk3R ^ 5 + rk3R ^ 6 from rfl]
    have h1 := Real.sqrt_le_sqrt hdel_uDel
    have h2 := Real.sqrt_le_sqrt hy_uW
    have h1nn : 0 ≤ Real.sqrt (zone3DeltaRem y μ) := Real.sqrt_nonneg _
    have hell : (1571 / 1000 : ℝ) * Real.sqrt y ≤ ell3R :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hrk : 5 * (1 / 16 : ℝ) * Real.sqrt (zone3DeltaRem y μ) ≤ rk3R :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hell_nn : 0 ≤ (1571 / 1000 : ℝ) * Real.sqrt y := by positivity
    have hrk_nn : 0 ≤ 5 * (1 / 16 : ℝ) * Real.sqrt (zone3DeltaRem y μ) := by positivity
    have hcross : (25 : ℝ) * y ^ 2 * Real.sqrt y * Real.sqrt (zone3DeltaRem y μ) ≤
        (25 : ℝ) * y ^ 2 * sW * sD := by
      have ha : (25 : ℝ) * y ^ 2 * Real.sqrt y ≤ (25 : ℝ) * y ^ 2 * sW :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul ha h1 h1nn (by positivity)
    have hc2' := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 4) (by norm_num : (0:ℝ) ≤ 15))
      (pow_le_pow_left₀ hrk_nn hrk 2) (by positivity) (by positivity)
    have hc3' := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 3) (by norm_num : (0:ℝ) ≤ 20))
      (pow_le_pow_left₀ hrk_nn hrk 3) (by positivity) (by positivity)
    have hc4' := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 2) (by norm_num : (0:ℝ) ≤ 15))
      (pow_le_pow_left₀ hrk_nn hrk 4) (by positivity) (by positivity)
    have hc5' := mul_le_mul (mul_le_mul_of_nonneg_left hell (by norm_num : (0:ℝ) ≤ 6))
      (pow_le_pow_left₀ hrk_nn hrk 5) (by positivity) (by positivity)
    have hc6' := pow_le_pow_left₀ hrk_nn hrk 6
    linarith [mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 6 * (1 / 16 : ℝ) ^ 2)]
  exact ⟨P3R, cP3, hP3_le⟩

private lemma zone3_eu3_sound
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (cdel : (zone3DeltaRemBall Wc).contains (zone3DeltaRem y μ))
    (heu3Ok : (zone3Eu3Ball a Wc).ok = true) :
    ∃ eu3R2R : ℝ, (zone3Eu3Ball a Wc).contains eu3R2R ∧ zone3Eu3R2 (1 / 16) x y μ ≤ eu3R2R := by
  unfold zone3Eu3Ball
  unfold zone3Eu3Ball at heu3Ok
  have hdel_nn : 0 ≤ zone3DeltaRem y μ := le_max_left _ _
  have heu3_12Ok := (Ball48.ok_of_add heu3Ok).1
  have heu3_3Ok := (Ball48.ok_of_add heu3_12Ok).1
  have heu3_3_1 := (Ball48.ok_of_mul heu3_3Ok).1
  have hr2MaxOk := (Ball48.ok_of_mul heu3_3_1).2
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have heu3_3cOk := (Ball48.ok_of_mul heu3_3Ok).2
  have heu3_3c1Ok := (Ball48.ok_of_mul heu3_3cOk).1
  have hsqDelOk := (Ball48.ok_of_mul heu3_3cOk).2
  have hsq2Ok := (Ball48.ok_of_mul heu3_3c1Ok).1
  have hsqWAOk := (Ball48.ok_of_mul heu3_3c1Ok).2
  have hwaOk := Ball48.ok_of_sqrtUb hsqWAOk
  have hw2Ok := (Ball48.ok_of_sub hwaOk).1
  have ha4Ok := (Ball48.ok_of_sub hwaOk).2
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have heu3_2 := (Ball48.ok_of_add heu3_12Ok).2
  have heu3_2a := (Ball48.ok_of_mul heu3_2).1
  have heu3_2b := (Ball48.ok_of_mul heu3_2a).1
  have heu3_2c := (Ball48.ok_of_mul heu3_2b).1
  have heu3_2e := (Ball48.ok_of_mul heu3_2b).2
  have hsqsq3Ok := (Ball48.ok_of_mul heu3_2c).2
  have hsq3Ok := Ball48.ok_of_sqrt hsqsq3Ok
  have hsqWOk := (Ball48.ok_of_mul heu3_2a).2
  have heu3_1 := (Ball48.ok_of_add heu3Ok).2
  have heu3_1a := (Ball48.ok_of_mul heu3_1).1
  have heu3_1b := (Ball48.ok_of_mul heu3_1).2
  obtain ⟨uDel, huDel0, hdel_uDel, hsqDel_le, cuDel⟩ := smallRho_ballSqrtUb_sound cdel hsqDelOk
  obtain ⟨uW, huW0, hy_uW, hsqW_le, cuW⟩ := smallRho_ballSqrtUb_sound cWc_y hsqWOk
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (x ^ 4) := by
    have h := Ball48.sq_sound (Ball48.sq_sound ha_x ha2Ok) ha4Ok
    convert h using 1; ring
  have cwa : (Ball48.sub (Ball48.sq Wc) (Ball48.sq (Ball48.sq a))).contains (y ^ 2 - x ^ 4) :=
    Ball48.sub_sound cw2 ca4 hwaOk
  obtain ⟨uWA, huWA0, hwa_uWA, hsqWA_le, cuWA⟩ := smallRho_ballSqrtUb_sound cwa hsqWAOk
  have csq2 : (Ball48.sqrt (Ball48.ofInt 2)).contains (Real.sqrt 2) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt hsq2Ok)) hsq2Ok).2
  have csq3 : (Ball48.sqrt (Ball48.ofInt 3)).contains (Real.sqrt 3) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)) hsq3Ok).2
  have csqsq3 : (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))).contains (Real.sqrt (Real.sqrt 3)) :=
    (Ball48.sqrt_sound csq3 hsqsq3Ok).2
  have crMax : zone3RMaxBall.contains (1 / 16 : ℝ) := (Ball48.ofRat_sound 1 16 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall).contains ((1 / 16 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  set sD := Real.sqrt uDel
  set sW := Real.sqrt uW
  set sWA := Real.sqrt uWA
  set eu3R2R := 3 * (1 / 16 : ℝ) ^ 2 * (Real.sqrt 2 * sWA * sD) +
    9 * Real.sqrt (Real.sqrt 3) * (1 / 16 : ℝ) ^ 3 * sW * zone3DeltaRem y μ +
    9 * ((1 / 16 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * sD)
  have h3r2 := Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul heu3_3_1).1) cr2Max heu3_3_1
  have ht1 := Ball48.mul_sound h3r2
    (Ball48.mul_sound (Ball48.mul_sound csq2 cuWA heu3_3c1Ok) cuDel heu3_3cOk) heu3_3Ok
  have ht2 := Ball48.mul_sound
    (Ball48.mul_sound
      (Ball48.mul_sound
        (Ball48.mul_sound (Ball48.ofInt_sound 9 (Ball48.ok_of_mul heu3_2c).1) csqsq3 heu3_2c)
        (Ball48.mul_sound cr2Max crMax heu3_2e) heu3_2c)
      cuW heu3_2a)
    cdel heu3_2
  have ht3 := Ball48.mul_sound
    (Ball48.mul_sound (Ball48.ofInt_sound 9 (Ball48.ok_of_mul heu3_1a).1)
      (Ball48.sq_sound cr2Max (Ball48.ok_of_mul heu3_1a).2) heu3_1a)
    (Ball48.mul_sound cdel cuDel heu3_1b) heu3_1
  have ceu3 : (zone3Eu3Ball a Wc).contains eu3R2R := by
    have heu3_def : eu3R2R = 3 * (1 / 16 : ℝ) ^ 2 * (Real.sqrt 2 * sWA * sD) +
        9 * Real.sqrt (Real.sqrt 3) * (1 / 16 : ℝ) ^ 3 * sW * zone3DeltaRem y μ +
        9 * ((1 / 16 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * sD) := rfl
    rw [heu3_def]
    convert Ball48.add_sound (Ball48.add_sound ht1 ht2 heu3_12Ok) ht3 heu3Ok using 1
    norm_cast
    ring
  have heu3_le : zone3Eu3R2 (1 / 16) x y μ ≤ eu3R2R := by
    unfold zone3Eu3R2
    extract_lets del sqDel sqW
    dsimp +zetaDelta only [eu3R2R, del, sqDel, sqW]
    have h1 := Real.sqrt_le_sqrt hdel_uDel
    have h2 := Real.sqrt_le_sqrt hy_uW
    have h3 := Real.sqrt_le_sqrt hwa_uWA
    have h1nn : 0 ≤ Real.sqrt (zone3DeltaRem y μ) := Real.sqrt_nonneg _
    have hst1 : Real.sqrt 2 * Real.sqrt (y ^ 2 - x ^ 4) * Real.sqrt (zone3DeltaRem y μ) ≤
        Real.sqrt 2 * sWA * sD := by
      have ha : Real.sqrt 2 * Real.sqrt (y ^ 2 - x ^ 4) ≤ Real.sqrt 2 * sWA :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      exact mul_le_mul ha h1 h1nn (by positivity)
    have hst2 : 9 * Real.sqrt (Real.sqrt 3) * (1 / 16 : ℝ) ^ 3 * Real.sqrt y * zone3DeltaRem y μ ≤
        9 * Real.sqrt (Real.sqrt 3) * (1 / 16 : ℝ) ^ 3 * sW * zone3DeltaRem y μ := by
      have ha : 9 * Real.sqrt (Real.sqrt 3) * (1 / 16 : ℝ) ^ 3 * Real.sqrt y ≤
          9 * Real.sqrt (Real.sqrt 3) * (1 / 16 : ℝ) ^ 3 * sW :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul_of_nonneg_right ha hdel_nn
    have hst3 : 9 * ((1 / 16 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * Real.sqrt (zone3DeltaRem y μ)) ≤
        9 * ((1 / 16 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * sD) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hdel_nn) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hst1 (by norm_num : (0 : ℝ) ≤ 3 * (1 / 16 : ℝ) ^ 2)]
  exact ⟨eu3R2R, ceu3, heu3_le⟩

private lemma zone3_tau3_sound (htau3Ok : zone3Tau3Ball.ok = true) :
    zone3Tau3Ball.contains QStab.tau3 := by
  unfold zone3Tau3Ball
  unfold zone3Tau3Ball at htau3Ok
  have h3Ok := (Ball48.ok_of_sub htau3Ok).1
  have h2Ok := (Ball48.ok_of_sub h3Ok).1
  have h1Ok := (Ball48.ok_of_sub h2Ok).1
  have hhs2Ok := (Ball48.ok_of_sub h1Ok).2
  have hc1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1Ok).1
  have csq2' := (Ball48.sqrt_sound
    (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt (Ball48.ok_of_mul hhs2Ok).2))
    (Ball48.ok_of_mul hhs2Ok).2).2
  have chs2 := Ball48.mul_sound (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hhs2Ok).1).2
    csq2' hhs2Ok
  have cc18 := (Ball48.ofRat_sound 1 8 (Ball48.ok_of_sub h2Ok).2).2
  have cc2' := (Ball48.ofRat_sound 5 128 (Ball48.ok_of_sub h3Ok).2).2
  have cc3' := (Ball48.ofRat_sound 21 1024 (Ball48.ok_of_sub htau3Ok).2).2
  have h := Ball48.sub_sound
    (Ball48.sub_sound (Ball48.sub_sound (Ball48.sub_sound hc1 chs2 h1Ok) cc18 h2Ok) cc2' h3Ok)
    cc3' htau3Ok
  rw [tau3_eq_cert_expr]
  convert h using 1
  norm_num

private lemma zone3_bulk_loss_sound
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y) (hy_le_one : y ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 3 / 32)
    (hlossOk : (zone3BulkLossBall a Wc).ok = true) :
    ∃ lossR : ℝ, (zone3BulkLossBall a Wc).contains lossR ∧ zone3BulkLoss (1 / 16) x y μ ≤ lossR := by
  unfold zone3BulkLossBall
  unfold zone3BulkLossBall at hlossOk
  have hloss12Ok := (Ball48.ok_of_add hlossOk).1
  have hloss3Ok := (Ball48.ok_of_add hlossOk).2
  have hc2TermOk := (Ball48.ok_of_add hloss12Ok).1
  have hc3TermOk := (Ball48.ok_of_add hloss12Ok).2
  have hc2Ok := (Ball48.ok_of_mul hc2TermOk).1
  have heu4MOk := (Ball48.ok_of_mul hc2TermOk).2
  have hc3Ok := (Ball48.ok_of_mul hc3TermOk).1
  have heu6MOk := (Ball48.ok_of_mul hc3TermOk).2
  have htau3Ok := (Ball48.ok_of_mul hloss3Ok).1
  have heu6FullOk := (Ball48.ok_of_mul hloss3Ok).2
  have heu4MOk' := heu4MOk
  unfold zone3Eu4MBall at heu4MOk'
  have heu4M12Ok := (Ball48.ok_of_add heu4MOk').1
  have heu4Ok := (Ball48.ok_of_add heu4MOk').2
  have h6mu2eu2Ok := (Ball48.ok_of_add heu4M12Ok).1
  have h4mueu3Ok := (Ball48.ok_of_add heu4M12Ok).2
  have heu2Ok := (Ball48.ok_of_mul h6mu2eu2Ok).2
  have heu3Ok := (Ball48.ok_of_mul h4mueu3Ok).2
  have heu2Ok' := heu2Ok
  unfold zone3Eu2Ball at heu2Ok'
  have hr2MaxOk := (Ball48.ok_of_mul (Ball48.ok_of_add heu2Ok').2).1
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have hdrOk := (Ball48.ok_of_mul (Ball48.ok_of_add heu2Ok').2).2
  have heu4Ok' := heu4Ok
  unfold zone3Eu4Ball at heu4Ok'
  have hP2Ok := (Ball48.ok_of_mul heu4Ok').2
  have heu6MOk' := heu6MOk
  unfold zone3Eu6MBall at heu6MOk'
  have heu6M14Ok := (Ball48.ok_of_add heu6MOk').1
  have heu6Ok := (Ball48.ok_of_add heu6MOk').2
  have heu6M13Ok := (Ball48.ok_of_add heu6M14Ok).1
  have h6mueu5Ok := (Ball48.ok_of_add heu6M14Ok).2
  have heu6M12Ok := (Ball48.ok_of_add heu6M13Ok).1
  have h15mu2eu4Ok := (Ball48.ok_of_add heu6M13Ok).2
  have h15mu4eu2Ok := (Ball48.ok_of_add heu6M12Ok).1
  have h20mu3eu3Ok := (Ball48.ok_of_add heu6M12Ok).2
  have heu5Ok := (Ball48.ok_of_mul h6mueu5Ok).2
  have heu5Ok' := heu5Ok
  unfold zone3Eu5Ball at heu5Ok'
  have heu5_1Ok := (Ball48.ok_of_mul heu5Ok').1
  have hsqP2Ok := (Ball48.ok_of_mul heu5_1Ok).2
  have hsqP3Ok := (Ball48.ok_of_mul heu5Ok').2
  have heu6Ok' := heu6Ok
  unfold zone3Eu6Ball at heu6Ok'
  have hP3Ok := (Ball48.ok_of_mul heu6Ok').2
  have hmu2Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul h6mu2eu2Ok).1).2
  have hmuOk := Ball48.ok_of_sq hmu2Ok
  have cmu : zone3MuBall.contains μ :=
    smallRho_ballOfInterval_sound hmuOk (by norm_num; exact hμ0) (by norm_num; exact hμ1)
  have cmu2 : (Ball48.sq zone3MuBall).contains (μ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cmu hmu2Ok
  have crMax : zone3RMaxBall.contains (1 / 16 : ℝ) := (Ball48.ofRat_sound 1 16 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall).contains ((1 / 16 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  have cdel := zone3_deltaRem_sound cWc_y hy_le_one hμ0 hμ1 hdrOk
  obtain ⟨P2R, cP2, hP2_le⟩ := zone3_P2_sound ha_x cWc_y hx2_le_y cdel hP2Ok
  obtain ⟨P3R, cP3, hP3_le⟩ := zone3_P3_sound ha_x cWc_y hx_nn hx2_le_y cdel hP3Ok
  obtain ⟨eu3R2R, ceu3, heu3_le⟩ := zone3_eu3_sound ha_x cWc_y cdel heu3Ok
  obtain ⟨uP2, huP20, hP2_uP2, hsqP2_le, cuP2⟩ := smallRho_ballSqrtUb_sound cP2 hsqP2Ok
  obtain ⟨uP3, huP30, hP3_uP3, hsqP3_le, cuP3⟩ := smallRho_ballSqrtUb_sound cP3 hsqP3Ok
  set eu2R2R := y + (1 / 16 : ℝ) ^ 2 * zone3DeltaRem y μ
  set eu4R2R := (1 / 16 : ℝ) ^ 2 * P2R
  set eu6R2R := ((1 / 16 : ℝ) ^ 2) ^ 2 * P3R
  set eu5R2R := (1 / 16 : ℝ) ^ 3 * Real.sqrt uP2 * Real.sqrt uP3
  set eu4MR2R := 6 * μ ^ 2 * eu2R2R + 4 * μ * eu3R2R + eu4R2R
  set eu6MR2R := 15 * μ ^ 4 * eu2R2R + 20 * μ ^ 3 * eu3R2R + 15 * μ ^ 2 * eu4R2R +
    6 * μ * eu5R2R + eu6R2R
  set eu6R2FullR := 576 * μ ^ 4 * (1 / 16 : ℝ) ^ 2 + eu6MR2R
  set lossR := (5 / 128 : ℝ) * eu4MR2R + (21 / 1024 : ℝ) * eu6MR2R + QStab.tau3 * eu6R2FullR
  have ceu2 : (zone3Eu2Ball Wc).contains eu2R2R := by
    unfold zone3Eu2Ball
    exact Ball48.add_sound cWc_y (Ball48.mul_sound cr2Max cdel (Ball48.ok_of_add heu2Ok').2) heu2Ok'
  have ceu4 : (zone3Eu4Ball a Wc).contains eu4R2R := by
    unfold zone3Eu4Ball; exact Ball48.mul_sound cr2Max cP2 heu4Ok'
  have ceu6 : (zone3Eu6Ball a Wc).contains eu6R2R := by
    unfold zone3Eu6Ball
    have h := Ball48.mul_sound (Ball48.sq_sound cr2Max (Ball48.ok_of_mul heu6Ok').1) cP3 heu6Ok'
    convert h using 1; ring
  have ceu5 : (zone3Eu5Ball a Wc).contains eu5R2R := by
    unfold zone3Eu5Ball
    have h1 := Ball48.mul_sound cr2Max crMax (Ball48.ok_of_mul heu5_1Ok).1
    have h2 := Ball48.mul_sound h1 cuP2 heu5_1Ok
    convert Ball48.mul_sound h2 cuP3 heu5Ok' using 1
    ring
  have ceu4M : (zone3Eu4MBall a Wc).contains eu4MR2R := by
    unfold zone3Eu4MBall
    have t1 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul (Ball48.ok_of_mul h6mu2eu2Ok).1).1)
        cmu2 (Ball48.ok_of_mul h6mu2eu2Ok).1)
      ceu2 h6mu2eu2Ok
    have t2 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul h4mueu3Ok).1).1)
        cmu (Ball48.ok_of_mul h4mueu3Ok).1)
      ceu3 h4mueu3Ok
    exact Ball48.add_sound (Ball48.add_sound t1 t2 heu4M12Ok) ceu4 heu4MOk'
  have ceu6M : (zone3Eu6MBall a Wc).contains eu6MR2R := by
    unfold zone3Eu6MBall
    have h15_4_Ok := (Ball48.ok_of_mul h15mu4eu2Ok).1
    have hmu4Ok := (Ball48.ok_of_mul h15_4_Ok).2
    have cmu4 : (Ball48.sq (Ball48.sq zone3MuBall)).contains (μ ^ 4) := by
      have h := Ball48.sq_sound cmu2 hmu4Ok; convert h using 1; ring
    have h20_3_Ok := (Ball48.ok_of_mul h20mu3eu3Ok).1
    have hmu3Ok := (Ball48.ok_of_mul h20_3_Ok).2
    have cmu3 : (Ball48.mul (Ball48.sq zone3MuBall) zone3MuBall).contains (μ ^ 3) := by
      have h := Ball48.mul_sound cmu2 cmu hmu3Ok; convert h using 1; ring
    have h15_2_Ok := (Ball48.ok_of_mul h15mu2eu4Ok).1
    have h6_1_Ok := (Ball48.ok_of_mul h6mueu5Ok).1
    have t1 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul h15_4_Ok).1) cmu4 h15_4_Ok)
      ceu2 h15mu4eu2Ok
    have t2 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 20 (Ball48.ok_of_mul h20_3_Ok).1) cmu3 h20_3_Ok)
      ceu3 h20mu3eu3Ok
    have t3 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul h15_2_Ok).1) cmu2 h15_2_Ok)
      ceu4 h15mu2eu4Ok
    have t4 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6_1_Ok).1) cmu h6_1_Ok)
      ceu5 h6mueu5Ok
    exact Ball48.add_sound
      (Ball48.add_sound
        (Ball48.add_sound (Ball48.add_sound t1 t2 heu6M12Ok) t3 heu6M13Ok) t4 heu6M14Ok)
      ceu6 heu6MOk'
  have ceu6Full : (zone3Eu6FullBall a Wc).contains eu6R2FullR := by
    unfold zone3Eu6FullBall
    unfold zone3Eu6FullBall at heu6FullOk
    have h576_Ok := (Ball48.ok_of_add heu6FullOk).1
    have h576a_Ok := (Ball48.ok_of_mul h576_Ok).1
    have cmu4 : (Ball48.sq (Ball48.sq zone3MuBall)).contains (μ ^ 4) := by
      have h := Ball48.sq_sound cmu2 (Ball48.ok_of_mul h576a_Ok).2
      convert h using 1; ring
    have h576 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 576 (Ball48.ok_of_mul h576a_Ok).1) cmu4 h576a_Ok)
      cr2Max h576_Ok
    exact Ball48.add_sound h576 ceu6M heu6FullOk
  have ctau3 := zone3_tau3_sound htau3Ok
  have closs : _ := Ball48.add_sound
    (Ball48.add_sound
      (Ball48.mul_sound (Ball48.ofRat_sound 5 128 hc2Ok).2 ceu4M hc2TermOk)
      (Ball48.mul_sound (Ball48.ofRat_sound 21 1024 hc3Ok).2 ceu6M hc3TermOk)
      hloss12Ok)
    (Ball48.mul_sound ctau3 ceu6Full hloss3Ok) hlossOk
  have heu4_le : zone3Eu4R2 (1 / 16) x y μ ≤ eu4R2R := by
    unfold zone3Eu4R2; exact mul_le_mul_of_nonneg_left hP2_le (by norm_num)
  have heu6_le : zone3Eu6R2 (1 / 16) x y μ ≤ eu6R2R := by
    unfold zone3Eu6R2
    dsimp only [eu6R2R]
    rw [show ((1 / 16 : ℝ) ^ 2) ^ 2 = (1 / 16 : ℝ) ^ 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hP3_le (by norm_num)
  have heu5_le : zone3Eu5R2 (1 / 16) x y μ ≤ eu5R2R := by
    unfold zone3Eu5R2
    have hP2_s : Real.sqrt (zone3P2 (1 / 16) x y μ) ≤ Real.sqrt uP2 :=
      Real.sqrt_le_sqrt (le_trans hP2_le hP2_uP2)
    have hP3_s : Real.sqrt (zone3P3 (1 / 16) x y μ) ≤ Real.sqrt uP3 :=
      Real.sqrt_le_sqrt (le_trans hP3_le hP3_uP3)
    have ha : (1 / 16 : ℝ) ^ 3 * Real.sqrt (zone3P2 (1 / 16) x y μ) ≤
        (1 / 16 : ℝ) ^ 3 * Real.sqrt uP2 :=
      mul_le_mul_of_nonneg_left hP2_s (by norm_num)
    exact mul_le_mul ha hP3_s (Real.sqrt_nonneg _) (by positivity)
  have heu4m_le : zone3Eu4MR2 (1 / 16) x y μ ≤ eu4MR2R := by
    unfold zone3Eu4MR2 zone3Eu2R2
    dsimp only [eu4MR2R, eu2R2R]
    have t1 := mul_le_mul_of_nonneg_left heu3_le (by positivity : (0 : ℝ) ≤ 4 * μ)
    linarith only [t1, heu4_le]
  have heu6m_le : zone3Eu6MR2 (1 / 16) x y μ ≤ eu6MR2R := by
    unfold zone3Eu6MR2 zone3Eu2R2
    dsimp only [eu6MR2R, eu2R2R]
    have t2 := mul_le_mul_of_nonneg_left heu3_le (by positivity : (0 : ℝ) ≤ 20 * μ ^ 3)
    have t3 := mul_le_mul_of_nonneg_left heu4_le (by positivity : (0 : ℝ) ≤ 15 * μ ^ 2)
    have t4 := mul_le_mul_of_nonneg_left heu5_le (by positivity : (0 : ℝ) ≤ 6 * μ)
    linarith only [t2, t3, t4, heu6_le]
  have heu6full_le : zone3Eu6R2Full (1 / 16) x y μ ≤ eu6R2FullR := by
    unfold zone3Eu6R2Full
    dsimp only [eu6R2FullR]
    linarith only [heu6m_le]
  have hloss_le : zone3BulkLoss (1 / 16) x y μ ≤ lossR := by
    unfold zone3BulkLoss
    dsimp only [lossR]
    have htau0 : 0 ≤ QStab.tau3 := QStab.tau3_nonneg_le_tauU.1
    have b1 := mul_le_mul_of_nonneg_left heu4m_le (by norm_num : (0 : ℝ) ≤ 5 / 128)
    have b2 := mul_le_mul_of_nonneg_left heu6m_le (by norm_num : (0 : ℝ) ≤ 21 / 1024)
    have b3 := mul_le_mul_of_nonneg_left heu6full_le htau0
    linarith only [b1, b2, b3]
  exact ⟨lossR, closs, hloss_le⟩

private lemma zone3_bulk_leaf_core
    {a Wc : Ball48} {x y : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y) (hy_le_one : y ≤ 1)
    (hpred : (Ball48.sub (zone3BulkGainBall a Wc) (zone3BulkLossBall a Wc)).isPos = true) :
    ∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → 0 ≤ μ → μ ≤ 3 / 32 →
      zone3BulkLoss (1 / 16) x y μ < zone3BulkGain ρ x y μ := by
  intro ρ μ hρ0 hρ1 hμ0 hμ1
  have hdiffOk := Ball48.ok_of_isPos hpred
  have hgainOk := (Ball48.ok_of_sub hdiffOk).1
  have hlossOk := (Ball48.ok_of_sub hdiffOk).2
  have cgain := zone3_bulk_gain_sound ha_x cWc_y hx2_le_y hy_le_one hρ0 hρ1 hμ0 hμ1 hgainOk
  obtain ⟨lossR, closs, hloss_le⟩ :=
    zone3_bulk_loss_sound ha_x cWc_y hx_nn hx2_le_y hy_le_one hμ0 hμ1 hlossOk
  have hgt := Ball48.isPos_sound hpred (Ball48.sub_sound cgain closs hdiffOk)
  linarith

private def zone3WcBall (wClipLo wClipHi : Ball48) : Ball48 :=
  { mid := Nat.div (Nat.add wClipLo.mid wClipHi.mid) 2
  , rad := Nat.add (Nat.div (Nat.add (Nat.sub wClipHi.mid wClipLo.mid) 1) 2)
                   (Nat.max wClipLo.rad wClipHi.rad)
  , ok := true }

private lemma zone3_bulk_pred_branch45 (a W : Ball48)
    (hb1 : (Ball48.sub (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
      { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }).isPos ≠ true)
    (hb2a : (Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
      (MflConj39SmallRhoV2Cert.ballMax
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }))
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })))).isPos ≠ true)
    (hb2b : (Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
      (MflConj39SmallRhoV2Cert.ballMax
        (Ball48.add (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
              (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })))))
        (Ball48.add (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })
              (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok }))))))).isPos ≠ true)
    (hb3 : ((Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })).isPos &&
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok })
        (Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
          (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })))
        (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok })).isPos) ≠ true)
    (hnotgt : ¬ ((MflConj39SmallRhoV2Cert.ballMax
        { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })).mid >
      (MflConj39SmallRhoV2Cert.ballMin
        { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } (Ball48.ofInt 1)).mid))
    (hpred : MflConj39SmallRhoV2Cert.predZone3Bulk a W = true) :
    let Wc := zone3WcBall
      (MflConj39SmallRhoV2Cert.ballMax
        { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }))
      (MflConj39SmallRhoV2Cert.ballMin
        { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } (Ball48.ofInt 1))
    (Ball48.sub (zone3BulkGainBall a Wc) (zone3BulkLossBall a Wc)).isPos = true := by
  unfold MflConj39SmallRhoV2Cert.predZone3Bulk at hpred
  extract_lets oneB aLoB aHiB wLoB wHiB cap1LoB cap1HiB omAloB omAhiB sq3B cap2LoB cap2HiB cFknB
    wClipLoB wClipHiB WcB muB mu2B rB r2B rMaxB r2MaxB deltaRemB fknLbB deltaRemEffB gainB
    w2B w3B a4B a6B E2B E3B sqDelB sqWB ell2B rk2B P2B ell3B rk3B
    e3_2B e3_3B e3_4B r3_2B r3_3B r3_4B r3_5B r3_6B P3B
    eu2R2B eu4R2B eu6R2B eu3R2B eu5R2B eu4MR2B eu6MR2B eu6R2FullB
    c2B c3B tau3B lossB at hpred
  rw [ite_eq_right] at hpred
  swap
  · exact hb1
  rw [ite_eq_right] at hpred
  swap
  · exact hb2a
  rw [ite_eq_right] at hpred
  swap
  · exact hb2b
  rw [ite_eq_right] at hpred
  swap
  · exact hb3
  rw [ite_eq_right] at hpred
  swap
  · exact hnotgt
  have honeB : oneB = Ball48.ofInt 1 := rfl
  have hcFknB : cFknB = Ball48.ofRat 1435 10000 := rfl
  have hsq3B : sq3B = Ball48.sqrt (Ball48.ofInt 3) := rfl
  have hWcB : WcB = zone3WcBall
      (MflConj39SmallRhoV2Cert.ballMax
        { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }))
      (MflConj39SmallRhoV2Cert.ballMin
        { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } (Ball48.ofInt 1)) := rfl
  have hmuB : muB = zone3MuBall := rfl
  have hmu2B : mu2B = Ball48.sq muB := rfl
  have hrB : rB = MflConj39SmallRhoV2Cert.ballOfInterval 0 1 1 16 := rfl
  have hr2B : r2B = Ball48.sq rB := rfl
  have hrMaxB : rMaxB = zone3RMaxBall := rfl
  have hr2MaxB : r2MaxB = Ball48.sq rMaxB := rfl
  have hdeltaRemB : deltaRemB = MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0)
      (Ball48.sub (Ball48.sub oneB mu2B) WcB) := rfl
  have hfknLbB : fknLbB = Ball48.mul (Ball48.mul cFknB WcB)
      (MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0) (Ball48.sub WcB (Ball48.sq a))) := rfl
  have hdeltaRemEffB : deltaRemEffB = MflConj39SmallRhoV2Cert.ballMax deltaRemB fknLbB := rfl
  have hgainB : gainB = Ball48.mul (Ball48.ofRat 1 8)
      (Ball48.add (Ball48.mul (Ball48.sub oneB r2MaxB) deltaRemEffB) (Ball48.mul r2B mu2B)) := rfl
  have hw2B : w2B = Ball48.sq WcB := rfl
  have hw3B : w3B = Ball48.mul w2B WcB := rfl
  have ha4B : a4B = Ball48.sq (Ball48.sq a) := rfl
  have ha6B : a6B = Ball48.mul a4B (Ball48.sq a) := rfl
  have hE2B : E2B = MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0)
      (Ball48.sub (Ball48.mul (Ball48.ofInt 3) w2B) (Ball48.mul (Ball48.ofInt 2) a4B)) := rfl
  have hE3B : E3B = MflConj39SmallRhoV2Cert.ballMax (Ball48.ofInt 0)
      (Ball48.add (Ball48.sub (Ball48.mul (Ball48.ofInt 15) w3B)
        (Ball48.mul (Ball48.mul (Ball48.ofInt 30) WcB) a4B)) (Ball48.mul (Ball48.ofInt 16) a6B)) := rfl
  have hsqDelB : sqDelB = MflConj39SmallRhoV2Cert.ballSqrtUb deltaRemB := rfl
  have hsqWB : sqWB = MflConj39SmallRhoV2Cert.ballSqrtUb WcB := rfl
  have hell2B : ell2B = Ball48.mul (Ball48.sqrt sq3B) sqWB := rfl
  have hrk2B : rk2B = Ball48.mul (Ball48.mul (Ball48.ofInt 3) rMaxB) sqDelB := rfl
  have hP2B : P2B = Ball48.add (Ball48.add (Ball48.add (Ball48.add E2B
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2MaxB)
        (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 6)) WcB) sqWB) sqDelB)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq ell2B)) (Ball48.sq rk2B)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) ell2B) (Ball48.mul (Ball48.sq rk2B) rk2B)))
      (Ball48.sq (Ball48.sq rk2B)) := rfl
  have hell3B : ell3B = Ball48.mul (Ball48.ofRat 1571 1000) sqWB := rfl
  have hrk3B : rk3B = Ball48.mul (Ball48.mul (Ball48.ofInt 5) rMaxB) sqDelB := rfl
  have he3_2B : e3_2B = Ball48.sq ell3B := rfl
  have he3_3B : e3_3B = Ball48.mul e3_2B ell3B := rfl
  have he3_4B : e3_4B = Ball48.sq e3_2B := rfl
  have hr3_2B : r3_2B = Ball48.sq rk3B := rfl
  have hr3_3B : r3_3B = Ball48.mul r3_2B rk3B := rfl
  have hr3_4B : r3_4B = Ball48.sq r3_2B := rfl
  have hr3_5B : r3_5B = Ball48.mul r3_4B rk3B := rfl
  have hr3_6B : r3_6B = Ball48.mul r3_4B r3_2B := rfl
  have hP3B : P3B = Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.add E3B
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) r2MaxB)
        (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 25) w2B) sqWB) sqDelB)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_4B) r3_2B))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 20) e3_3B) r3_3B))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_2B) r3_4B))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) ell3B) r3_5B)) r3_6B := rfl
  have heu2R2B : eu2R2B = Ball48.add WcB (Ball48.mul r2MaxB deltaRemB) := rfl
  have heu4R2B : eu4R2B = Ball48.mul r2MaxB P2B := rfl
  have heu6R2B : eu6R2B = Ball48.mul (Ball48.sq r2MaxB) P3B := rfl
  have heu3R2B : eu3R2B = Ball48.add (Ball48.add
      (Ball48.mul (Ball48.mul (Ball48.ofInt 3) r2MaxB)
        (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 2))
          (MflConj39SmallRhoV2Cert.ballSqrtUb (Ball48.sub w2B a4B))) sqDelB))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sqrt sq3B))
        (Ball48.mul r2MaxB rMaxB)) sqWB) deltaRemB))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sq r2MaxB)) (Ball48.mul deltaRemB sqDelB)) := rfl
  have heu5R2B : eu5R2B = Ball48.mul (Ball48.mul (Ball48.mul r2MaxB rMaxB)
      (MflConj39SmallRhoV2Cert.ballSqrtUb P2B)) (MflConj39SmallRhoV2Cert.ballSqrtUb P3B) := rfl
  have heu4MR2B : eu4MR2B = Ball48.add (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 6) mu2B) eu2R2B)
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) muB) eu3R2B)) eu4R2B := rfl
  have heu6MR2B : eu6MR2B = Ball48.add (Ball48.add (Ball48.add (Ball48.add
      (Ball48.mul (Ball48.mul (Ball48.ofInt 15) (Ball48.sq mu2B)) eu2R2B)
      (Ball48.mul (Ball48.mul (Ball48.ofInt 20) (Ball48.mul mu2B muB)) eu3R2B))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 15) mu2B) eu4R2B))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) muB) eu5R2B)) eu6R2B := rfl
  have heu6R2FullB : eu6R2FullB = Ball48.add
      (Ball48.mul (Ball48.mul (Ball48.ofInt 576) (Ball48.sq mu2B)) r2MaxB) eu6MR2B := rfl
  have hc2B : c2B = Ball48.ofRat 5 128 := rfl
  have hc3B : c3B = Ball48.ofRat 21 1024 := rfl
  have htau3B : tau3B = Ball48.sub (Ball48.sub (Ball48.sub (Ball48.sub oneB
      (Ball48.mul (Ball48.ofRat 1 2) (Ball48.sqrt (Ball48.ofInt 2))))
      (Ball48.ofRat 1 8)) c2B) c3B := rfl
  have hlossB : lossB = Ball48.add (Ball48.add (Ball48.mul c2B eu4MR2B) (Ball48.mul c3B eu6MR2B))
      (Ball48.mul tau3B eu6R2FullB) := rfl
  clear_value oneB aLoB aHiB wLoB wHiB cap1LoB cap1HiB omAloB omAhiB sq3B cap2LoB cap2HiB cFknB
    wClipLoB wClipHiB WcB muB mu2B rB r2B rMaxB r2MaxB deltaRemB fknLbB deltaRemEffB gainB
    w2B w3B a4B a6B E2B E3B sqDelB sqWB ell2B rk2B P2B ell3B rk3B
    e3_2B e3_3B e3_4B r3_2B r3_3B r3_4B r3_5B r3_6B P3B
    eu2R2B eu4R2B eu6R2B eu3R2B eu5R2B eu4MR2B eu6MR2B eu6R2FullB
    c2B c3B tau3B lossB
  set Wc := zone3WcBall
    (MflConj39SmallRhoV2Cert.ballMax
      { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
      (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }))
    (MflConj39SmallRhoV2Cert.ballMin
      { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } (Ball48.ofInt 1))
  change WcB = Wc at hWcB
  dsimp only
  have hdeltaRem_eq : deltaRemB = zone3DeltaRemBall Wc := by
    unfold zone3DeltaRemBall
    rw [← hWcB, ← honeB, ← hmuB, ← hmu2B, ← hdeltaRemB]
  have hgain_eq : gainB = zone3BulkGainBall a Wc := by
    unfold zone3BulkGainBall
    dsimp only
    rw [← hdeltaRem_eq, ← hWcB, ← honeB, ← hcFknB, ← hmuB, ← hmu2B, ← hrB, ← hr2B, ← hrMaxB, ← hr2MaxB,
      ← hfknLbB, ← hdeltaRemEffB, ← hgainB]
  have hE2_eq : E2B = zone3E2Ball a Wc := by
    unfold zone3E2Ball
    dsimp only
    rw [← hWcB, ← hw2B, ← ha4B, ← hE2B]
  have hE3_eq : E3B = zone3E3Ball a Wc := by
    unfold zone3E3Ball
    dsimp only
    rw [← hWcB, ← hw2B, ← hw3B, ← ha4B, ← ha6B, ← hE3B]
  have hP2_eq : P2B = zone3P2Ball a Wc := by
    unfold zone3P2Ball
    dsimp only
    rw [← hE2_eq, ← hdeltaRem_eq, ← hWcB, ← hsq3B, ← hrMaxB, ← hr2MaxB,
      ← hsqDelB, ← hsqWB, ← hell2B, ← hrk2B, ← hP2B]
  have hP3_eq : P3B = zone3P3Ball a Wc := by
    unfold zone3P3Ball
    dsimp only
    rw [← hE3_eq, ← hdeltaRem_eq, ← hWcB, ← hw2B, ← hrMaxB, ← hr2MaxB,
      ← hsqDelB, ← hsqWB, ← hell3B, ← hrk3B,
      ← he3_2B, ← he3_3B, ← he3_4B, ← hr3_2B, ← hr3_3B, ← hr3_4B, ← hr3_5B, ← hr3_6B,
      ← hP3B]
  have heu2_eq : eu2R2B = zone3Eu2Ball Wc := by
    unfold zone3Eu2Ball
    rw [← hdeltaRem_eq, ← hWcB, ← hrMaxB, ← hr2MaxB, ← heu2R2B]
  have heu4_eq : eu4R2B = zone3Eu4Ball a Wc := by
    unfold zone3Eu4Ball
    rw [← hP2_eq, ← hrMaxB, ← hr2MaxB, ← heu4R2B]
  have heu6_eq : eu6R2B = zone3Eu6Ball a Wc := by
    unfold zone3Eu6Ball
    rw [← hP3_eq, ← hrMaxB, ← hr2MaxB, ← heu6R2B]
  have heu3_eq : eu3R2B = zone3Eu3Ball a Wc := by
    unfold zone3Eu3Ball
    dsimp only
    rw [← hdeltaRem_eq, ← hWcB, ← hw2B, ← ha4B, ← hsq3B, ← hrMaxB, ← hr2MaxB,
      ← hsqDelB, ← hsqWB, ← heu3R2B]
  have heu5_eq : eu5R2B = zone3Eu5Ball a Wc := by
    unfold zone3Eu5Ball
    dsimp only
    rw [← hP2_eq, ← hP3_eq, ← hrMaxB, ← hr2MaxB, ← heu5R2B]
  have heu4M_eq : eu4MR2B = zone3Eu4MBall a Wc := by
    unfold zone3Eu4MBall
    dsimp only
    rw [← heu2_eq, ← heu3_eq, ← heu4_eq, ← hmuB, ← hmu2B, ← heu4MR2B]
  have heu6M_eq : eu6MR2B = zone3Eu6MBall a Wc := by
    unfold zone3Eu6MBall
    dsimp only
    rw [← heu2_eq, ← heu3_eq, ← heu4_eq, ← heu5_eq, ← heu6_eq, ← hmuB, ← hmu2B, ← heu6MR2B]
  have heu6Full_eq : eu6R2FullB = zone3Eu6FullBall a Wc := by
    unfold zone3Eu6FullBall
    dsimp only
    rw [← heu6M_eq, ← hmuB, ← hmu2B, ← hrMaxB, ← hr2MaxB, ← heu6R2FullB]
  have htau3_eq : tau3B = zone3Tau3Ball := by
    unfold zone3Tau3Ball
    dsimp only
    rw [← honeB, ← hc2B, ← hc3B, ← htau3B]
  have hloss_eq : lossB = zone3BulkLossBall a Wc := by
    unfold zone3BulkLossBall
    dsimp only
    rw [← heu4M_eq, ← heu6M_eq, ← heu6Full_eq, ← htau3_eq, ← hc2B, ← hc3B, ← hlossB]
  rw [hgain_eq, hloss_eq] at hpred
  exact hpred

private lemma zone3_bulk_branch1_sound
    {x0n : Int} {x0d : Nat} {x1n : Int} {x1d : Nat}
    {aLo wHi : Ball48} {x y aLoVal wHiVal : ℝ}
    (hx0n : 0 ≤ x0n) (hbxa : (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).ok = true)
    (haLo_mid : aLo.mid = Nat.sub (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).mid
      (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).rad)
    (haLo_val : aLoVal = ((aLo.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))
    (caLo : aLo.contains aLoVal) (cwHi : wHi.contains wHiVal)
    (haLo_le_x : aLoVal ≤ x) (hy_le_wHi : y ≤ wHiVal) (hyhalf : 1 / 2 ≤ wHiVal)
    (hb1 : (Ball48.sub (Ball48.sq aLo) wHi).isPos = true) :
    y < x ^ 2 := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hsubOk := Ball48.ok_of_isPos hb1
  have hsqOk := (Ball48.ok_of_sub hsubOk).1
  have hgt := Ball48.isPos_sound hb1 (Ball48.sub_sound (Ball48.sq_sound caLo hsqOk) cwHi hsubOk)
  have hwHi_lt : wHiVal < aLoVal ^ 2 := by linarith
  by_cases haLo0 : 0 ≤ aLoVal
  · have hsq : aLoVal ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ haLo0 haLo_le_x 2
    linarith
  · have haLo_neg : aLoVal < 0 := lt_of_not_ge haLo0
    have hmid_lt : aLo.mid < O48 := by
      have : (aLo.mid : ℝ) < (O48 : ℝ) := by
        by_contra h
        push Not at h
        have : 0 ≤ aLoVal := by rw [haLo_val]; exact div_nonneg (sub_nonneg.mpr h) hS.le
        linarith
      exact_mod_cast this
    have hlo2 : O48 ≤ aLo.mid + 2 := by
      rw [haLo_mid]; exact ballOfInterval_lo_ge' hx0n hbxa
    have haLo_lb : -(2 : ℝ) / (S48 : ℝ) ≤ aLoVal := by
      have h1 : (O48 : ℝ) - 2 ≤ (aLo.mid : ℝ) := by
        have : O48 - 2 ≤ aLo.mid := by omega
        have : ((O48 - 2 : Nat) : ℝ) ≤ (aLo.mid : ℝ) := by exact_mod_cast this
        have hO2 : 2 ≤ O48 := by unfold O48; norm_num
        rw [Nat.cast_sub hO2] at this
        push_cast at this
        linarith
      rw [haLo_val]
      exact div_le_div_of_nonneg_right (by linarith) hS.le
    have hsq_tiny : aLoVal ^ 2 ≤ 4 / (S48 : ℝ) ^ 2 := by
      have haLo_lb' : -(2 / (S48 : ℝ)) ≤ aLoVal := by
        linarith [haLo_lb, show -(2 / (S48 : ℝ)) = (-2 : ℝ) / (S48 : ℝ) by ring]
      have : |aLoVal| ≤ 2 / (S48 : ℝ) := abs_le.mpr ⟨haLo_lb', by linarith⟩
      rw [← sq_abs]
      calc |aLoVal| ^ 2 ≤ (2 / (S48 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = 4 / (S48 : ℝ) ^ 2 := by ring
    have hS_big : 4 / (S48 : ℝ) ^ 2 < 1 / 2 := by unfold S48; norm_num
    exfalso; linarith

private lemma zone3_bulk_branch2a_sound
    {aLo aHi wLo : Ball48} {x y aLoVal aHiVal wLoVal : ℝ}
    (caLo : aLo.contains aLoVal) (caHi : aHi.contains aHiVal) (cwLo : wLo.contains wLoVal)
    (haLo_le_x : aLoVal ≤ x) (hx_le_aHi : x ≤ aHiVal) (hwLo_le_y : wLoVal ≤ y)
    (hb2a : (Ball48.sub wLo (MflConj39SmallRhoV2Cert.ballMax
      (Ball48.add (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sq aLo))
      (Ball48.add (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sq aHi)))).isPos = true) :
    1 - x + x ^ 2 < y := by
  have hsubOk := Ball48.ok_of_isPos hb2a
  have hmaxOk := (Ball48.ok_of_sub hsubOk).2
  have hcap1LoOk := (Ball48.ok_of_max hmaxOk).1
  have hcap1HiOk := (Ball48.ok_of_max hmaxOk).2
  have h1mloOk := (Ball48.ok_of_add hcap1LoOk).1
  have hsqloOk := (Ball48.ok_of_add hcap1LoOk).2
  have h1mhiOk := (Ball48.ok_of_add hcap1HiOk).1
  have hsqhiOk := (Ball48.ok_of_add hcap1HiOk).2
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mloOk).1
  have cc1Lo := Ball48.add_sound (Ball48.sub_sound c1 caLo h1mloOk) (Ball48.sq_sound caLo hsqloOk) hcap1LoOk
  have cc1Hi := Ball48.add_sound (Ball48.sub_sound c1 caHi h1mhiOk) (Ball48.sq_sound caHi hsqhiOk) hcap1HiOk
  have cc1Lo' : (Ball48.add (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sq aLo)).contains
      (1 - aLoVal + aLoVal ^ 2) := by convert cc1Lo using 1; push_cast; ring
  have cc1Hi' : (Ball48.add (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sq aHi)).contains
      (1 - aHiVal + aHiVal ^ 2) := by convert cc1Hi using 1; push_cast; ring
  have hnn1 : 0 ≤ (1 - aLoVal + aLoVal ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
    have : (0 : ℝ) ≤ 1 - aLoVal + aLoVal ^ 2 := one_sub_add_sq_nonneg aLoVal
    positivity
  have hnn2 : 0 ≤ (1 - aHiVal + aHiVal ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
    have : (0 : ℝ) ≤ 1 - aHiVal + aHiVal ^ 2 := one_sub_add_sq_nonneg aHiVal
    positivity
  have cmax := smallRho_ballMax_sound cc1Lo' cc1Hi' (Or.inr hnn1) (Or.inr hnn2) hmaxOk
  have hgt := Ball48.isPos_sound hb2a (Ball48.sub_sound cwLo cmax hsubOk)
  have hcap1 := cap1_interval_max haLo_le_x hx_le_aHi
  linarith

private lemma zone3_bulk_branch2b_sound
    {aLo aHi wLo : Ball48} {x y aLoVal aHiVal wLoVal : ℝ}
    (caLo : aLo.contains aLoVal) (caHi : aHi.contains aHiVal) (cwLo : wLo.contains wLoVal)
    (haLo_le_x : aLoVal ≤ x) (hx_le_aHi : x ≤ aHiVal) (hwLo_le_y : wLoVal ≤ y)
    (hb2b : (Ball48.sub wLo (MflConj39SmallRhoV2Cert.ballMax
      (Ball48.add (Ball48.sq aLo) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
        (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aLo)))))
      (Ball48.add (Ball48.sq aHi) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
        (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aHi))))))).isPos = true) :
    x ^ 2 + Real.sqrt 3 * (1 - x) * Real.sqrt (1 - x) < y := by
  have hsubOk := Ball48.ok_of_isPos hb2b
  have hmaxOk := (Ball48.ok_of_sub hsubOk).2
  have hcap2LoOk := (Ball48.ok_of_max hmaxOk).1
  have hcap2HiOk := (Ball48.ok_of_max hmaxOk).2
  have hsqloOk := (Ball48.ok_of_add hcap2LoOk).1
  have hm1loOk := (Ball48.ok_of_add hcap2LoOk).2
  have hsq3Ok := (Ball48.ok_of_mul hm1loOk).1
  have hm2loOk := (Ball48.ok_of_mul hm1loOk).2
  have homloOk := (Ball48.ok_of_mul hm2loOk).1
  have hsqomloOk := (Ball48.ok_of_mul hm2loOk).2
  have hsqhiOk := (Ball48.ok_of_add hcap2HiOk).1
  have hm1hiOk := (Ball48.ok_of_add hcap2HiOk).2
  have hm2hiOk := (Ball48.ok_of_mul hm1hiOk).2
  have homhiOk := (Ball48.ok_of_mul hm2hiOk).1
  have hsqomhiOk := (Ball48.ok_of_mul hm2hiOk).2
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub homloOk).1
  have c3 := Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)
  have csq3 := (Ball48.sqrt_sound c3 hsq3Ok).2
  have comlo := Ball48.sub_sound c1 caLo homloOk
  have comhi := Ball48.sub_sound c1 caHi homhiOk
  have hsqomlo := Ball48.sqrt_sound comlo hsqomloOk
  have hsqomhi := Ball48.sqrt_sound comhi hsqomhiOk
  have cc2Lo := Ball48.add_sound (Ball48.sq_sound caLo hsqloOk)
    (Ball48.mul_sound csq3 (Ball48.mul_sound comlo hsqomlo.2 hm2loOk) hm1loOk) hcap2LoOk
  have cc2Hi := Ball48.add_sound (Ball48.sq_sound caHi hsqhiOk)
    (Ball48.mul_sound csq3 (Ball48.mul_sound comhi hsqomhi.2 hm2hiOk) hm1hiOk) hcap2HiOk
  have cc2Lo' : (Ball48.add (Ball48.sq aLo) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
      (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aLo))))).contains
      (aLoVal ^ 2 + Real.sqrt 3 * (1 - aLoVal) * Real.sqrt (1 - aLoVal)) := by
    convert cc2Lo using 1; push_cast; ring
  have cc2Hi' : (Ball48.add (Ball48.sq aHi) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
      (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aHi))))).contains
      (aHiVal ^ 2 + Real.sqrt 3 * (1 - aHiVal) * Real.sqrt (1 - aHiVal)) := by
    convert cc2Hi using 1; push_cast; ring
  have h1malo : 0 ≤ 1 - aLoVal := by have h := hsqomlo.1; push_cast at h; linarith
  have h1mahi : 0 ≤ 1 - aHiVal := by have h := hsqomhi.1; push_cast at h; linarith
  have hnn1 : 0 ≤ (aLoVal ^ 2 + Real.sqrt 3 * (1 - aLoVal) * Real.sqrt (1 - aLoVal)) * (S48 : ℝ) + (O48 : ℝ) := by
    have : 0 ≤ aLoVal ^ 2 + Real.sqrt 3 * (1 - aLoVal) * Real.sqrt (1 - aLoVal) := by positivity
    positivity
  have hnn2 : 0 ≤ (aHiVal ^ 2 + Real.sqrt 3 * (1 - aHiVal) * Real.sqrt (1 - aHiVal)) * (S48 : ℝ) + (O48 : ℝ) := by
    have : 0 ≤ aHiVal ^ 2 + Real.sqrt 3 * (1 - aHiVal) * Real.sqrt (1 - aHiVal) := by positivity
    positivity
  have cmax := smallRho_ballMax_sound cc2Lo' cc2Hi' (Or.inr hnn1) (Or.inr hnn2) hmaxOk
  have hgt := Ball48.isPos_sound hb2b (Ball48.sub_sound cwLo cmax hsubOk)
  have haHi_le1 : aHiVal ≤ 1 := by linarith [h1mahi]
  have hcap2 := cap2_interval_max haLo_le_x hx_le_aHi haHi_le1
  linarith

private lemma zone3_bulk_branch3_sound
    {aHi wLo : Ball48} {x y aHiVal wLoVal : ℝ}
    (caHi : aHi.contains aHiVal) (cwLo : wLo.contains wLoVal)
    (hx_nn : 0 ≤ x) (hx_le_aHi : x ≤ aHiVal) (hwLo_le_y : wLoVal ≤ y)
    (hb3 : ((Ball48.sub wLo (Ball48.sq aHi)).isPos &&
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) wLo) (Ball48.sub wLo (Ball48.sq aHi)))
        (Ball48.sub (Ball48.ofInt 1) wLo)).isPos) = true) :
    x ^ 2 < y ∧ 1 - y < (1435 / 10000 : ℝ) * y * (y - x ^ 2) := by
  have hb3' := (Bool.and_eq_true _ _).mp hb3
  have hsub1Ok := Ball48.ok_of_isPos hb3'.1
  have hsqaHiOk := (Ball48.ok_of_sub hsub1Ok).2
  have hgt1 := Ball48.isPos_sound hb3'.1 (Ball48.sub_sound cwLo (Ball48.sq_sound caHi hsqaHiOk) hsub1Ok)
  have hsub2Ok := Ball48.ok_of_isPos hb3'.2
  have hlhsOk := (Ball48.ok_of_sub hsub2Ok).1
  have hrhsOk := (Ball48.ok_of_sub hsub2Ok).2
  have hm1Ok := (Ball48.ok_of_mul hlhsOk).1
  have hfknOk := (Ball48.ok_of_mul hm1Ok).1
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub hrhsOk).1
  have cfkn := (Ball48.ofRat_sound 1435 10000 hfknOk).2
  have clhs := Ball48.mul_sound (Ball48.mul_sound cfkn cwLo hm1Ok)
    (Ball48.sub_sound cwLo (Ball48.sq_sound caHi hsqaHiOk) hsub1Ok) hlhsOk
  have crhs := Ball48.sub_sound c1 cwLo hrhsOk
  have hgt2 := Ball48.isPos_sound hb3'.2 (Ball48.sub_sound clhs crhs hsub2Ok)
  have ha_sq_le : x ^ 2 ≤ aHiVal ^ 2 := by
    have : |x| ≤ |aHiVal| := by
      rw [abs_of_nonneg hx_nn, abs_of_nonneg (le_trans hx_nn hx_le_aHi)]
      exact hx_le_aHi
    rw [← sq_abs x, ← sq_abs aHiVal]
    exact pow_le_pow_left₀ (abs_nonneg x) this 2
  have hwLo_pos : 0 < wLoVal := lt_of_le_of_lt (sq_nonneg aHiVal) (by linarith)
  have hgap_pos : 0 < wLoVal - aHiVal ^ 2 := by linarith
  have hgap_le : wLoVal - aHiVal ^ 2 ≤ y - x ^ 2 := by linarith
  have hprod_le : (1435 / 10000 : ℝ) * wLoVal * (wLoVal - aHiVal ^ 2) ≤
      (1435 / 10000 : ℝ) * y * (y - x ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hwLo_le_y (by norm_num)) hgap_le hgap_pos.le (by linarith)
  push_cast at hgt2
  exact ⟨by linarith, by linarith⟩

private lemma zone3WcBall_contains_of_bounds
    {wClipLo wClipHi : Ball48} {lo hi y : ℝ}
    (hmid_le : wClipLo.mid ≤ wClipHi.mid)
    (clo : wClipLo.contains lo) (chi : wClipHi.contains hi)
    (hlo_y : lo ≤ y) (hy_hi : y ≤ hi) :
    (zone3WcBall wClipLo wClipHi).contains y := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  rw [Ball48.contains_iff_scaled]
  have hlo_sc := (Ball48.contains_iff_scaled wClipLo lo).mp clo
  have hhi_sc := (Ball48.contains_iff_scaled wClipHi hi).mp chi
  have h1 : (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) -
      (((wClipHi.mid - wClipLo.mid + 1) / 2 : Nat) : ℝ) ≤ (wClipLo.mid : ℝ) := by
    have : (wClipLo.mid + wClipHi.mid) / 2 ≤ wClipLo.mid + (wClipHi.mid - wClipLo.mid + 1) / 2 := by omega
    have hcast : (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) ≤
        (wClipLo.mid : ℝ) + (((wClipHi.mid - wClipLo.mid + 1) / 2 : Nat) : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (wClipHi.mid : ℝ) ≤ (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) +
      (((wClipHi.mid - wClipLo.mid + 1) / 2 : Nat) : ℝ) := by
    have : wClipHi.mid ≤ (wClipLo.mid + wClipHi.mid) / 2 + (wClipHi.mid - wClipLo.mid + 1) / 2 := by omega
    exact_mod_cast this
  have hmaxLo : (wClipLo.rad : ℝ) ≤ max (wClipLo.rad : ℝ) (wClipHi.rad : ℝ) := le_max_left _ _
  have hmaxHi : (wClipHi.rad : ℝ) ≤ max (wClipLo.rad : ℝ) (wClipHi.rad : ℝ) := le_max_right _ _
  refine ⟨rfl, ?_, ?_⟩
  · dsimp [zone3WcBall]
    simp only [nat_div_eq, nat_max_eq]
    push_cast
    have : lo * (S48 : ℝ) ≤ y * (S48 : ℝ) := mul_le_mul_of_nonneg_right hlo_y hS.le
    linarith [h1, hmaxLo, hlo_sc.2.1]
  · dsimp [zone3WcBall]
    simp only [nat_div_eq, nat_max_eq]
    push_cast
    have : y * (S48 : ℝ) ≤ hi * (S48 : ℝ) := mul_le_mul_of_nonneg_right hy_hi hS.le
    linarith [h2, hmaxHi, hhi_sc.2.2]

private lemma wClipLo_props
    {wLo sqALo : Ball48} {wLoVal u_sq : ℝ}
    (hwLo_ok : wLo.ok = true) (hsq_ok : sqALo.ok = true)
    (hwLo_rad : wLo.rad = 0) (hsq_rad : sqALo.rad ≤ 1)
    (cwLo : wLo.contains wLoVal) (cu_sq : sqALo.contains u_sq)
    (hnn1 : 0 ≤ wLoVal * (S48 : ℝ) + (O48 : ℝ))
    (hnn2 : 0 ≤ u_sq * (S48 : ℝ) + (O48 : ℝ)) :
    let wClipLo := MflConj39SmallRhoV2Cert.ballMax wLo sqALo
    wClipLo.ok = true ∧ wClipLo.contains (max wLoVal u_sq) ∧ wClipLo.rad ≤ 1 := by
  set wClipLo := MflConj39SmallRhoV2Cert.ballMax wLo sqALo
  have hok : wClipLo.ok = true := by
    dsimp [wClipLo, MflConj39SmallRhoV2Cert.ballMax]
    simp only [hwLo_ok, hsq_ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hgt
    · exfalso
      simp only [nat_max_eq] at hgt
      have : max (wLo.mid - wLo.rad) (sqALo.mid - sqALo.rad) ≤
          max (wLo.mid + wLo.rad) (sqALo.mid + sqALo.rad) :=
        max_le_max (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
          (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
      omega
    · rfl
  have hc : wClipLo.contains (max wLoVal u_sq) :=
    smallRho_ballMax_sound cwLo cu_sq (Or.inr hnn1) (Or.inr hnn2) hok
  have hrad : wClipLo.rad ≤ 1 := by
    dsimp [wClipLo, MflConj39SmallRhoV2Cert.ballMax]
    simp only [hwLo_ok, hsq_ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact Nat.zero_le 1
    · simp only [nat_max_eq, nat_div_eq]
      omega
  exact ⟨hok, hc, hrad⟩

private lemma wClipHi_props
    {wHi : Ball48} {wHiVal : ℝ}
    (hwHi_ok : wHi.ok = true) (hwHi_rad : wHi.rad = 0)
    (cwHi : wHi.contains wHiVal)
    (hnn1 : 0 ≤ wHiVal * (S48 : ℝ) + (O48 : ℝ)) :
    let wClipHi := MflConj39SmallRhoV2Cert.ballMin wHi (Ball48.ofInt 1)
    wClipHi.ok = true ∧ wClipHi.contains (min wHiVal 1) ∧ wClipHi.rad = 0 := by
  set one := Ball48.ofInt 1
  set wClipHi := MflConj39SmallRhoV2Cert.ballMin wHi one
  have h1Ok : one.ok = true := rfl
  have h1Rad : one.rad = 0 := rfl
  have hok : wClipHi.ok = true := by
    dsimp [wClipHi, MflConj39SmallRhoV2Cert.ballMin]
    simp only [hwHi_ok, h1Ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hgt
    · exfalso
      simp only [nat_min_eq] at hgt
      have : min (wHi.mid - wHi.rad) (one.mid - one.rad) ≤
          min (wHi.mid + wHi.rad) (one.mid + one.rad) :=
        min_le_min (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
          (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
      omega
    · rfl
  have hnn2 : 0 ≤ (1 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; positivity
  have hc : wClipHi.contains (min wHiVal 1) :=
    smallRho_ballMin_sound cwHi (Ball48.ofInt_sound 1 rfl) (Or.inr hnn1) (Or.inr hnn2) hok
  have hrad : wClipHi.rad = 0 := by
    dsimp [wClipHi, MflConj39SmallRhoV2Cert.ballMin]
    simp only [hwHi_ok, h1Ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · rfl
    · simp only [nat_min_eq, nat_div_eq]
      omega
  exact ⟨hok, hc, hrad⟩

private lemma wClip_mid_le_of_props
    {wClipLo wClipHi : Ball48} {lo hi thresh : ℝ}
    (clo : wClipLo.contains lo) (chi : wClipHi.contains hi)
    (hrad1 : wClipLo.rad ≤ 1) (hrad0 : wClipHi.rad = 0)
    (hlo : lo ≤ thresh - 1 / 100) (hhi : thresh ≤ hi) :
    wClipLo.mid ≤ wClipHi.mid := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hlo_sc := (Ball48.contains_iff_scaled wClipLo lo).mp clo
  have hhi_sc := (Ball48.contains_iff_scaled wClipHi hi).mp chi
  have h_mul : lo * (S48 : ℝ) + (1 / 100 : ℝ) * (S48 : ℝ) ≤ hi * (S48 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show lo + 1 / 100 ≤ hi by linarith) hS.le
    linarith
  have hr0 : (wClipHi.rad : ℝ) = 0 := by exact_mod_cast hrad0
  have hr1 : (wClipLo.rad : ℝ) ≤ 1 := by exact_mod_cast hrad1
  have hS_100 : (1 : ℝ) < (1 / 100 : ℝ) * (S48 : ℝ) := by unfold S48; norm_num
  have hmid_lt_real : (wClipLo.mid : ℝ) < (wClipHi.mid : ℝ) := by
    linarith [hlo_sc.2.1, hhi_sc.2.2, hr0, hr1, hS_100, h_mul]
  exact Nat.le_of_lt (by exact_mod_cast hmid_lt_real)

private lemma zone3_bulk_wClip_core
    {a W : Ball48}
    {y0n : Int} {y0d : Nat} {y1n : Int} {y1d : Nat}
    (ha_ok : a.ok = true) (hW_ok : W.ok = true)
    (hygap : (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyhalf : 1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyone : (y1n : ℝ) / (y1d : ℝ) ≤ 1)
    {y wLoVal wHiVal u_sq : ℝ}
    (hu_sq0 : 0 ≤ u_sq) (hu_sq27 : u_sq ≤ (27 / 40 : ℝ) ^ 2) (hu_sq_le_y : u_sq ≤ y)
    (cu_sq : (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }).contains u_sq)
    (hsqaLo_rad1 : (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }).rad ≤ 1)
    (hwLo_le_y0 : wLoVal ≤ (y0n : ℝ) / (y0d : ℝ)) (hwLo_le_y : wLoVal ≤ y)
    (hy1_le_wHi : (y1n : ℝ) / (y1d : ℝ) ≤ wHiVal) (hy_le_wHi : y ≤ wHiVal)
    (hy1 : y ≤ (y1n : ℝ) / (y1d : ℝ))
    (cwLo : ({ mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok } : Ball48).contains wLoVal)
    (cwHi : ({ mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } : Ball48).contains wHiVal)
    (hwLo_val : wLoVal = ((Nat.sub W.mid W.rad : Nat) - (O48 : ℝ)) / (S48 : ℝ))
    (hwHi_val : wHiVal = ((Nat.add W.mid W.rad : Nat) - (O48 : ℝ)) / (S48 : ℝ)) :
    let aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
    let wLo : Ball48 := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
    let wHi : Ball48 := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }
    let wClipLo := MflConj39SmallRhoV2Cert.ballMax wLo (Ball48.sq aLo)
    let wClipHi := MflConj39SmallRhoV2Cert.ballMin wHi (Ball48.ofInt 1)
    ¬ (wClipLo.mid > wClipHi.mid) ∧ (zone3WcBall wClipLo wClipHi).contains y := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hsqOk : (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }).ok = true :=
    ball48_sq_ok ha_ok
  have hnn_lo : 0 ≤ wLoVal * (S48 : ℝ) + (O48 : ℝ) := by
    rw [hwLo_val, div_mul_cancel₀ _ hS.ne']
    linarith [show (0 : ℝ) ≤ ((Nat.sub W.mid W.rad : Nat) : ℝ) from Nat.cast_nonneg _]
  have hnn_usq : 0 ≤ u_sq * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; positivity
  have hnn_hi : 0 ≤ wHiVal * (S48 : ℝ) + (O48 : ℝ) := by
    rw [hwHi_val, div_mul_cancel₀ _ hS.ne']
    linarith [show (0 : ℝ) ≤ ((Nat.add W.mid W.rad : Nat) : ℝ) from Nat.cast_nonneg _]
  obtain ⟨_, cwClipLo, hwClipLo_rad1⟩ :=
    wClipLo_props (wLo := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok })
      hW_ok hsqOk rfl hsqaLo_rad1 cwLo cu_sq hnn_lo hnn_usq
  obtain ⟨_, cwClipHi, hwClipHi_rad0⟩ :=
    wClipHi_props (wHi := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok })
      hW_ok rfl cwHi hnn_hi
  have hu_lo_ub : max wLoVal u_sq ≤ (y1n : ℝ) / (y1d : ℝ) - 1 / 100 := by
    apply max_le
    · linarith [hwLo_le_y0, hygap]
    · linarith [hu_sq27, hyhalf]
  have hu_hi_lb : (y1n : ℝ) / (y1d : ℝ) ≤ min wHiVal 1 := le_min hy1_le_wHi hyone
  have hwClip_mid_le : (MflConj39SmallRhoV2Cert.ballMax
        { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })).mid ≤
      (MflConj39SmallRhoV2Cert.ballMin
        { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } (Ball48.ofInt 1)).mid :=
    wClip_mid_le_of_props cwClipLo cwClipHi hwClipLo_rad1 hwClipHi_rad0 hu_lo_ub hu_hi_lb
  exact ⟨Nat.not_lt.mpr hwClip_mid_le,
    zone3WcBall_contains_of_bounds hwClip_mid_le cwClipLo cwClipHi
      (max_le hwLo_le_y hu_sq_le_y) (le_min hy_le_wHi (le_trans hy1 hyone))⟩

private lemma zone3_bulk_wClip_sound
    {x0n : Int} {x0d : Nat} {x1n : Int} {x1d : Nat}
    {y0n : Int} {y0d : Nat} {y1n : Int} {y1d : Nat}
    (hx0n : 0 ≤ x0n)
    (hx27 : (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40)
    (hygap : (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyhalf : 1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyone : (y1n : ℝ) / (y1d : ℝ) ≤ 1)
    (hbxa : (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).ok = true)
    (hbya : (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).ok = true)
    {x y aLoVal wLoVal wHiVal : ℝ}
    (hx_le_aHi : x ≤ ((((MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).mid +
      (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).rad : Nat) : ℝ) - (O48 : ℝ)) / (S48 : ℝ))
    (haLo_le_x0 : aLoVal ≤ (x0n : ℝ) / (x0d : ℝ))
    (haLo_le_x : aLoVal ≤ x)
    (hwLo_le_y0 : wLoVal ≤ (y0n : ℝ) / (y0d : ℝ))
    (hwLo_le_y : wLoVal ≤ y)
    (hy1_le_wHi : (y1n : ℝ) / (y1d : ℝ) ≤ wHiVal)
    (hy_le_wHi : y ≤ wHiVal)
    (hy1 : y ≤ (y1n : ℝ) / (y1d : ℝ))
    (hx2_le_y : x ^ 2 ≤ y)
    (caLo : ({ mid := Nat.sub (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).mid
                  (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).rad, rad := 0,
                  ok := (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).ok } : Ball48).contains aLoVal)
    (cwLo : ({ mid := Nat.sub (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).mid
                  (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).rad, rad := 0,
                  ok := (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).ok } : Ball48).contains wLoVal)
    (cwHi : ({ mid := Nat.add (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).mid
                  (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).rad, rad := 0,
                  ok := (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).ok } : Ball48).contains wHiVal)
    (haLo_val : aLoVal = ((Nat.sub (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).mid
      (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).rad : Nat) - (O48 : ℝ)) / (S48 : ℝ))
    (hwLo_val : wLoVal = ((Nat.sub (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).mid
      (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).rad : Nat) - (O48 : ℝ)) / (S48 : ℝ))
    (hwHi_val : wHiVal = ((Nat.add (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).mid
      (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).rad : Nat) - (O48 : ℝ)) / (S48 : ℝ)) :
    let a := MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d
    let W := MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d
    let aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
    let wLo : Ball48 := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
    let wHi : Ball48 := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }
    let wClipLo := MflConj39SmallRhoV2Cert.ballMax wLo (Ball48.sq aLo)
    let wClipHi := MflConj39SmallRhoV2Cert.ballMin wHi (Ball48.ofInt 1)
    ¬ (wClipLo.mid > wClipHi.mid) ∧ (zone3WcBall wClipLo wClipHi).contains y := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  set a := MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d
  set W := MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d
  set aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
  have _ := hx_le_aHi
  have hsq_aLo_le : ∃ u_sq : ℝ, 0 ≤ u_sq ∧ u_sq ≤ (27 / 40 : ℝ) ^ 2 ∧
      u_sq ≤ x ^ 2 ∧ (Ball48.sq aLo).contains u_sq := by
    by_cases haLo0 : 0 ≤ aLoVal
    · refine ⟨aLoVal ^ 2, sq_nonneg _, ?_, ?_, ?_⟩
      · exact pow_le_pow_left₀ haLo0 (le_trans haLo_le_x0 hx27) 2
      · exact pow_le_pow_left₀ haLo0 haLo_le_x 2
      · rw [sq]
        exact Ball48.sq_sound caLo (ball48_sq_ok (show aLo.ok = true from hbxa))
    · have haLo_neg : aLoVal < 0 := lt_of_not_ge haLo0
      have hmid_lt : aLo.mid < O48 := by
        have : (aLo.mid : ℝ) < (O48 : ℝ) := by
          by_contra h
          push Not at h
          have : 0 ≤ aLoVal := by rw [haLo_val]; exact div_nonneg (sub_nonneg.mpr h) hS.le
          linarith
        exact_mod_cast this
      have hlo2 : O48 ≤ aLo.mid + 2 := ballOfInterval_lo_ge' hx0n hbxa
      refine ⟨0, le_rfl, by norm_num, sq_nonneg x,
        ball48_sq_small_neg_contains_zero hbxa rfl hmid_lt (by omega)⟩
  obtain ⟨u_sq, hu_sq0, hu_sq27, hu_sq_x2, cu_sq⟩ := hsq_aLo_le
  have hsqaLo_rad1 : (Ball48.sq aLo).rad ≤ 1 := ball48_sq_zero_rad_le_one hbxa rfl
  exact zone3_bulk_wClip_core hbxa hbya hygap hyhalf hyone hu_sq0 hu_sq27 (le_trans hu_sq_x2 hx2_le_y)
    cu_sq hsqaLo_rad1 hwLo_le_y0 hwLo_le_y hy1_le_wHi hy_le_wHi hy1 cwLo cwHi hwLo_val hwHi_val

private lemma zone3_bulk_leaf_sound
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (_hx0d : x0d ≠ 0) (_hx1d : x1d ≠ 0) (_hy0d : y0d ≠ 0) (_hy1d : y1d ≠ 0)
    (hx0n : 0 ≤ x0n) (hy0n : 0 ≤ y0n)
    (hx27 : (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40)
    (hygap : (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyhalf : 1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyone : (y1n : ℝ) / (y1d : ℝ) ≤ 1)
    (hbxa : (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).ok = true)
    (hbya : (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).ok = true)
    (hpred : MflConj39SmallRhoV2Cert.predZone3Bulk
      (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d)
      (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d) = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      y < x ^ 2 ∨
      1 - x + x ^ 2 < y ∨
      x ^ 2 + Real.sqrt 3 * (1 - x) * Real.sqrt (1 - x) < y ∨
      (x ^ 2 < y ∧ 1 - y < (1435 / 10000 : ℝ) * y * (y - x ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → 0 ≤ μ → μ ≤ 3 / 32 →
        zone3BulkLoss (1 / 16) x y μ < zone3BulkGain ρ x y μ) := by
  set a := MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d
  set W := MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d
  intro x y hx0 hx1 hy0 hy1
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hx0_nn : 0 ≤ (x0n : ℝ) / (x0d : ℝ) := div_nonneg (by exact_mod_cast hx0n) (Nat.cast_nonneg _)
  have hy0_nn : 0 ≤ (y0n : ℝ) / (y0d : ℝ) := div_nonneg (by exact_mod_cast hy0n) (Nat.cast_nonneg _)
  have hx_nn : 0 ≤ x := le_trans hx0_nn hx0
  have ha_x : a.contains x := smallRho_ballOfInterval_sound hbxa hx0 hx1
  have ha_x0 : a.contains ((x0n : ℝ) / (x0d : ℝ)) := smallRho_ballOfInterval_sound hbxa le_rfl (le_trans hx0 hx1)
  have hW_y0 : W.contains ((y0n : ℝ) / (y0d : ℝ)) := smallRho_ballOfInterval_sound hbya le_rfl (le_trans hy0 hy1)
  have hW_y1 : W.contains ((y1n : ℝ) / (y1d : ℝ)) := smallRho_ballOfInterval_sound hbya (le_trans hy0 hy1) le_rfl
  set aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
  set aHi : Ball48 := { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok }
  set wLo : Ball48 := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
  set wHi : Ball48 := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }
  set aLoVal : ℝ := ((aLo.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  set aHiVal : ℝ := ((aHi.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  set wLoVal : ℝ := ((wLo.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  set wHiVal : ℝ := ((wHi.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  have caLo : aLo.contains aLoVal := zero_rad_ball_contains aLo.mid a.ok hbxa
  have caHi : aHi.contains aHiVal := zero_rad_ball_contains aHi.mid a.ok hbxa
  have cwLo : wLo.contains wLoVal := zero_rad_ball_contains wLo.mid W.ok hbya
  have cwHi : wHi.contains wHiVal := zero_rad_ball_contains wHi.mid W.ok hbya
  have haLo_le_x0 : aLoVal ≤ (x0n : ℝ) / (x0d : ℝ) := by
    have h := nat_sub_rad_le_of_nonneg ha_x0 hx0_nn
    rw [div_le_iff₀ hS]; dsimp [aLoVal, aLo] at *; linarith
  have haLo_le_x : aLoVal ≤ x := le_trans haLo_le_x0 hx0
  have hx_le_aHi : x ≤ aHiVal := by
    have h := (Ball48.contains_iff_scaled a x).mp ha_x
    rw [le_div_iff₀ hS]; dsimp [aHi]; push_cast; linarith [h.2.2]
  have hwLo_le_y0 : wLoVal ≤ (y0n : ℝ) / (y0d : ℝ) := by
    have h := nat_sub_rad_le_of_nonneg hW_y0 hy0_nn
    rw [div_le_iff₀ hS]; dsimp [wLoVal, wLo] at *; linarith
  have hwLo_le_y : wLoVal ≤ y := le_trans hwLo_le_y0 hy0
  have hy1_le_wHi : (y1n : ℝ) / (y1d : ℝ) ≤ wHiVal := by
    have h := (Ball48.contains_iff_scaled W ((y1n : ℝ) / (y1d : ℝ))).mp hW_y1
    rw [le_div_iff₀ hS]; dsimp [wHi]; push_cast; linarith [h.2.2]
  have hy_le_wHi : y ≤ wHiVal := le_trans hy1 hy1_le_wHi
  by_cases hb1 : (Ball48.sub (Ball48.sq aLo) wHi).isPos = true
  · exact Or.inl (zone3_bulk_branch1_sound hx0n hbxa rfl rfl caLo cwHi haLo_le_x hy_le_wHi
      (le_trans hyhalf hy1_le_wHi) hb1)
  · by_cases hb2a : (Ball48.sub wLo (MflConj39SmallRhoV2Cert.ballMax
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sq aLo))
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sq aHi)))).isPos = true
    · exact Or.inr (Or.inl (zone3_bulk_branch2a_sound caLo caHi cwLo haLo_le_x hx_le_aHi hwLo_le_y hb2a))
    · by_cases hb2b : (Ball48.sub wLo (MflConj39SmallRhoV2Cert.ballMax
          (Ball48.add (Ball48.sq aLo) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aLo)))))
          (Ball48.add (Ball48.sq aHi) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aHi))))))).isPos = true
      · exact Or.inr (Or.inr (Or.inl (zone3_bulk_branch2b_sound caLo caHi cwLo haLo_le_x hx_le_aHi hwLo_le_y hb2b)))
      · by_cases hb3 : ((Ball48.sub wLo (Ball48.sq aHi)).isPos &&
            (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) wLo)
              (Ball48.sub wLo (Ball48.sq aHi))) (Ball48.sub (Ball48.ofInt 1) wLo)).isPos) = true
        · exact Or.inr (Or.inr (Or.inr (Or.inl (zone3_bulk_branch3_sound caHi cwLo hx_nn hx_le_aHi hwLo_le_y hb3))))
        · by_cases hy_lt_x2 : y < x ^ 2
          · exact Or.inl hy_lt_x2
          · have hx2_le_y : x ^ 2 ≤ y := le_of_not_gt hy_lt_x2
            obtain ⟨hnotgt, cWc_y⟩ := zone3_bulk_wClip_sound hx0n hx27 hygap hyhalf hyone hbxa hbya
              hx_le_aHi haLo_le_x0 haLo_le_x hwLo_le_y0 hwLo_le_y hy1_le_wHi hy_le_wHi hy1 hx2_le_y
              caLo cwLo cwHi rfl rfl rfl
            have hcore := zone3_bulk_pred_branch45 a W hb1 hb2a hb2b hb3 hnotgt hpred
            exact Or.inr (Or.inr (Or.inr (Or.inr
              (zone3_bulk_leaf_core ha_x cWc_y hx_nn hx2_le_y (le_trans hy1 hyone) hcore))))

theorem zone3_bulk_cert_sound :
    ∀ a W : ℝ, 0 ≤ a → a ≤ 9 / 10 → 0 ≤ W → W ≤ 1 →
      W < a ^ 2 ∨
      1 - a + a ^ 2 < W ∨
      a ^ 2 + Real.sqrt 3 * (1 - a) * Real.sqrt (1 - a) < W ∨
      (a ^ 2 < W ∧ 1 - W < (1435 / 10000 : ℝ) * W * (W - a ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → |μ| ≤ 24 * ρ ^ 2 →
        zone3BulkLoss (1 / 16) a W |μ| < zone3BulkGain ρ a W |μ|) := by
  have htree := verifySplitTree2D_leaf_sound MflConj39SmallRhoV2Cert.predZone3Bulk
    (fun a W =>
      W < a ^ 2 ∨
      1 - a + a ^ 2 < W ∨
      a ^ 2 + Real.sqrt 3 * (1 - a) * Real.sqrt (1 - a) < W ∨
      (a ^ 2 < W ∧ 1 - W < (1435 / 10000 : ℝ) * W * (W - a ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → 0 ≤ μ → μ ≤ 3 / 32 →
        zone3BulkLoss (1 / 16) a W μ < zone3BulkGain ρ a W μ))
    zone3_bulk_leaf_sound
    0 1 9 10 0 1 1 1 MflConj39SmallRhoV2Cert.treeZone3Bulk
    treeZone3Bulk_bounds_ok MflConj39SmallRhoV2Cert.cert_zone3_bulk
  intro a W ha0 ha1 hW0 hW1
  have h := htree a W (by norm_num; exact ha0) (by norm_num; exact ha1)
    (by norm_num; exact hW0) (by norm_num; exact hW1)
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · right; right; right; right
    intro ρ μ hρ0 hρ1 hμ
    have hμ_ub : |μ| ≤ 3 / 32 := by nlinarith
    exact h5 ρ |μ| hρ0 hρ1 (abs_nonneg μ) hμ_ub

/-- Full `ρ`-monotone Zone 3 Bulk scalar closure: combines `zone3_bulk_cert_sound` with
    `zone3BulkLoss ρ ≤ zone3BulkLoss (1/16)` and `μ^6 / ρ^2 ≤ 576 * μ^4 * ρ^2`. -/
theorem zone3_bulk_mono_closure :
    ∀ a W : ℝ, 0 ≤ a → a ≤ 9 / 10 → 0 ≤ W → W ≤ 1 →
      W < a ^ 2 ∨
      1 - a + a ^ 2 < W ∨
      a ^ 2 + Real.sqrt 3 * (1 - a) * Real.sqrt (1 - a) < W ∨
      (a ^ 2 < W ∧ 1 - W < (1435 / 10000 : ℝ) * W * (W - a ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → |μ| ≤ 24 * ρ ^ 2 →
        (5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
          (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
          QStab.tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) <
        zone3BulkGainExact ρ a W |μ|) := by
  intro a W ha0 ha1 hW0 hW1
  rcases zone3_bulk_cert_sound a W ha0 ha1 hW0 hW1 with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · by_cases hW_lt : W < a ^ 2
    · exact Or.inl hW_lt
    · have ha2_le_W : a ^ 2 ≤ W := le_of_not_gt hW_lt
      right; right; right; right
      intro ρ μ hρ0 hρ1 hμ
      have hcert := h5 ρ μ hρ0 hρ1 hμ
      have hloss_mono := zone3_bulk_loss_mono hρ0.le hρ1 ha0 ha2_le_W (abs_nonneg μ)
      have hmu6_le : μ ^ 6 / ρ ^ 2 ≤ 576 * |μ| ^ 4 * ρ ^ 2 := by
        have h1 : μ ^ 2 ≤ 576 * ρ ^ 4 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg μ]
        have h2 : μ ^ 6 = |μ| ^ 4 * μ ^ 2 := by
          calc μ ^ 6 = (μ ^ 2) ^ 2 * μ ^ 2 := by ring
            _ = (|μ| ^ 2) ^ 2 * μ ^ 2 := by rw [sq_abs]
            _ = |μ| ^ 4 * μ ^ 2 := by ring
        have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
        rw [div_le_iff₀ hρ2_pos, h2]
        calc |μ| ^ 4 * μ ^ 2 ≤ |μ| ^ 4 * (576 * ρ ^ 4) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 576 * |μ| ^ 4 * ρ ^ 2 * ρ ^ 2 := by ring
      have htau0 : 0 ≤ QStab.tau3 := QStab.tau3_nonneg_le_tauU.1
      have hloss_exact :
          (5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
            (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
            QStab.tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) ≤
          zone3BulkLoss ρ a W |μ| := by
        unfold zone3BulkLoss zone3Eu6R2Full
        nlinarith [mul_le_mul_of_nonneg_left hmu6_le htau0]
      have hgain_le : zone3BulkGain ρ a W |μ| ≤ zone3BulkGainExact ρ a W |μ| := by
        unfold zone3BulkGain zone3BulkGainExact
        have h1r : 1 - (1 / 16 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith
        have hdel0 : 0 ≤ zone3DeltaRemEff a W |μ| := by
          unfold zone3DeltaRemEff zone3DeltaRem; positivity
        nlinarith
      linarith

/-! ## 6. Normalization & `|μ| ≤ 24 ρ^2` (`c ≥ 1/2 - 12 ρ^2`) Helper Lemmas -/

/-- Exact bridge between `c ∈ [1/2 - 12 ρ^2, 1/2]` and `|2c - 1| ≤ 24 ρ^2` (and `≤ 3/32` for `ρ ≤ 1/16`),
    plus the complementary `c < 1/2 - 12 ρ^2 ↔ 24 ρ^2 < |2c - 1|` boundary. -/
theorem zone3_c_mu_collar {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hc0 : 29 / 64 ≤ c) (hc1 : c ≤ 1 / 2) :
    (|2 * c - 1| ≤ 24 * ρ ^ 2 ↔ 1 / 2 - 12 * ρ ^ 2 ≤ c) ∧
    (1 / 2 - 12 * ρ ^ 2 ≤ c → |2 * c - 1| ≤ 3 / 32) ∧
    (c < 1 / 2 - 12 * ρ ^ 2 → 24 * ρ ^ 2 < |2 * c - 1| ∧ |2 * c - 1| ≤ 3 / 32) := by
  have habs : |2 * c - 1| = 1 - 2 * c := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hmax : 1 - 2 * c ≤ 3 / 32 := by linarith
  have hrho : 24 * ρ ^ 2 ≤ 3 / 32 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [habs]; constructor <;> intro h <;> linarith
  · intro h; rw [habs]; linarith
  · intro h; rw [habs]; exact ⟨by linarith, hmax⟩

/-- Normalization identity between `s₁(p) = √p + √(1-p) - 1`, `QStab.Spec.D`, and `QStab.phi`. -/
theorem s1_eq_D_sub_one {t : ℝ} (ht : |t| ≤ 1) :
    Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) - 1 = QStab.Spec.D t - 1 := by
  rw [QStab.D_eq_add_sqrt ht]

theorem zone3_phi_deficit_eq_s1 {ρ t : ℝ} (_hρ : |ρ| ≤ 1) (_ht : |t| ≤ 1) :
    QStab.Spec.D t - QStab.Spec.D ρ =
      Real.sqrt 2 * (QStab.phi ρ - QStab.phi t) := by
  unfold QStab.phi
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2]
  ring

end SmallRhoV2Zone3
