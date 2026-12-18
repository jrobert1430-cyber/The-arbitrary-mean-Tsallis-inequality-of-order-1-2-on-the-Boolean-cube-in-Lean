import Lib.Conj39WeightedAnchor

/-!
# Conj39AdaptiveMargin

Adaptive test for `marginTest U m θ` for ALL 54 weighted strips
(`θ > 0`, `idx = 17..70`, partitioning `[1/2, 9/10]`) from `scratch/conj39_wolfram/all.json`
against the `b17c` raw Bellman profile `U = evalUBasis b17cBasis (5/8)`.

Strategy:
1. Define `b17cBasis` (exact copy of `MflConj39MidRhoBand_b17c_5_8_Base.bandBasis`)
   and `U := evalUBasis b17cBasis (5/8)`.
2. Prove via `Ball48` interval arithmetic (`decide +kernel`) that
   `g(m) := U ((1 - m)/2) + U ((1 + m)/2) - Spec.D m` has strictly positive
   derivative `g'(m) > 0` on all of `[1/2, 9/10]`, hence is `MonotoneOn` `[1/2, 9/10]`.
3. For each of the 54 weighted strips `(ℓ, h, θ)`, verify via `Ball48` at the left
   endpoint `ℓ` that `0 < g(ℓ) + (√2 - Spec.D (5/8)) * (1 - θ)` (`decide +kernel`),
   which by monotonicity of `g` immediately yields `marginTest U m θ`
   for every `m ∈ [ℓ, h]`.

The derivative test splits each of 64 starting intervals at most seven times.
-/

namespace Conj39AdaptiveMargin

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39MidRhoBase MflConj39MidRhoEval
open QStab

def marginTest (U : ℝ → ℝ) (m θ : ℝ) : Prop :=
  Spec.D m - (Real.sqrt 2 - Spec.D (5/8)) * (1-θ) < U ((1-m)/2) + U ((1+m)/2)

/-- Exact copy of `MflConj39MidRhoBand_b17c_5_8_Base.bandBasis`. -/
def b17cBasis : MidRhoBasis :=
  { powers := [(21, 5)]
    mMax := 6
    rhoLoN := 5
    rhoLoD := 8
    rhoHiN := 33
    rhoHiD := 50
    coefs := .lin
      [(1362774321, 1073741824), ((-125558855), 2147483648), ((-11685285), 536870912),
       ((-58276569), 4294967296), ((-28764531), 4294967296), ((-4994091), 2147483648),
       ((-1609567), 2147483648)]
      [(5018535499, 4294967296), ((-26126377), 536870912), ((-82121239), 4294967296),
       ((-57977483), 4294967296), ((-28764531), 4294967296), ((-2467573), 1073741824),
       ((-3611469), 4294967296)] }

/-- The raw `b17c` Bellman profile at `ρ = 5/8`. -/
noncomputable def U (c : ℝ) : ℝ := evalUBasis b17cBasis (5 / 8) c

/-- The paired profile excess `g(m) = U((1-m)/2) + U((1+m)/2) - Spec.D m`. -/
noncomputable def g (m : ℝ) : ℝ := U ((1 - m) / 2) + U ((1 + m) / 2) - Spec.D m

/-- Analytic derivative of `g(m)` on `(-1, 1)`. -/
noncomputable def gDeriv (m : ℝ) : ℝ :=
  (evalU' b17cBasis.powersQ b17cBasis.mMax (b17cBasis.thetaAt (5 / 8)) (hRho (5 / 8)) ((1 + m) / 2) -
   evalU' b17cBasis.powersQ b17cBasis.mMax (b17cBasis.thetaAt (5 / 8)) (hRho (5 / 8)) ((1 - m) / 2)) / 2 -
  (1 / (4 * Real.sqrt ((1 + m) / 2)) - 1 / (4 * Real.sqrt ((1 - m) / 2)))

/-! ### Precomputed `Ball48` enclosures at `ρ = 5/8` -/

def bRho58 : Ball48 := bOfRat 5 8
def bTh58 : List Ball48 := b17cBasis.bThetaOfBall bRho58
def bH58 : Ball48 := bHRho bRho58
def bt2_58 : Ball48 := bEvalUT2 b17cBasis.powers b17cBasis.mMax bTh58 bH58

def bD (bm : Ball48) : Ball48 :=
  bAdd (bSqrt (bDiv (bAdd b1 bm) b2)) (bSqrt (bDiv (bSub b1 bm) b2))

def bDelta58 : Ball48 := bSub (bSqrt b2) (bD bRho58)

private lemma bIsPos_ok {a : Ball48} (h : bIsPos a = true) : a.ok = true :=
  ((Bool.and_eq_true _ _).mp h).1

private theorem bRho58_ok : bRho58.ok = true := by decide +kernel
private theorem bTh58_ok : bTh58.all (·.ok) = true := by decide +kernel
private theorem bH58_ok : bH58.ok = true := by decide +kernel
private theorem bt2_58_ok : bt2_58.ok = true := by decide +kernel
private theorem bDelta58_ok : bDelta58.ok = true := by decide +kernel

private theorem bRho58_sound : bRho58.contains (5 / 8 : ℝ) := by
  have h := (bOfRat_sound 5 8 bRho58_ok).2
  simpa [bRho58] using h

private theorem bTh58_sound : List.Forall₂ Ball48.contains bTh58 (b17cBasis.thetaAt (5 / 8)) :=
  bThetaOfBall_sound b17cBasis bRho58_sound bTh58_ok

private theorem bH58_sound : bH58.contains (hRho (5 / 8)) :=
  bHRho_sound bRho58_sound (by norm_num) bH58_ok

private theorem bt2_58_sound :
    bt2_58.contains (evalUT2 b17cBasis.powersQ b17cBasis.mMax (b17cBasis.thetaAt (5 / 8)) (hRho (5 / 8))) :=
  bEvalUT2_sound b17cBasis.powers b17cBasis.mMax bTh58_sound bH58_sound bt2_58_ok

private theorem bD_sound {bm : Ball48} {m : ℝ} (hm : bm.contains m) (h1 : |m| ≤ 1)
    (hok : (bD bm).ok = true) : (bD bm).contains (Spec.D m) := by
  unfold bD at hok ⊢
  have ha := bAdd_ok_imp hok
  have hs1 := bSqrt_ok_imp ha.1
  have hs2 := bSqrt_ok_imp ha.2
  have hd1 := bDiv_ok_imp hs1
  have hd2 := bDiv_ok_imp hs2
  have hc1 := (bDiv_sound (bAdd_sound b1_sound hm hd1.1) b2_sound hs1).2
  have hc2 := (bDiv_sound (bSub_sound b1_sound hm hd2.1) b2_sound hs2).2
  have hsq1 := (bSqrt_sound hc1 ha.1).2
  have hsq2 := (bSqrt_sound hc2 ha.2).2
  rw [D_eq_add_sqrt h1]
  exact bAdd_sound hsq1 hsq2 hok

private theorem bDelta58_sound : bDelta58.contains (Real.sqrt 2 - Spec.D (5 / 8)) := by
  have hok := bDelta58_ok
  unfold bDelta58 at hok ⊢
  have hs := bSub_ok_imp hok
  have hsq2 := (bSqrt_sound b2_sound hs.1).2
  have hd58 := bD_sound bRho58_sound (by norm_num) hs.2
  exact bSub_sound hsq2 hd58 hok

/-! ### Step 1: Derivative and monotonicity of `g` on `[1/2, 9/10]` -/

private theorem hasDerivAt_g {m : ℝ} (hlo : -1 < m) (hhi : m < 1) :
    HasDerivAt g (gDeriv m) m := by
  have hp_pos : 0 < (1 + m) / 2 := by linarith
  have hm_pos : 0 < (1 - m) / 2 := by linarith
  have hlin_p : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) m := by
    have h := ((hasDerivAt_const m (1 : ℝ)).add (hasDerivAt_id m)).div_const (2 : ℝ)
    exact h.congr_deriv (by ring)
  have hlin_m : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-(1 / 2)) m := by
    have h := ((hasDerivAt_const m (1 : ℝ)).sub (hasDerivAt_id m)).div_const (2 : ℝ)
    exact h.congr_deriv (by ring)
  have hU_p : HasDerivAt (fun x : ℝ => U ((1 + x) / 2))
      (evalU' b17cBasis.powersQ b17cBasis.mMax (b17cBasis.thetaAt (5 / 8)) (hRho (5 / 8)) ((1 + m) / 2) * (1 / 2)) m :=
    (hasDerivAt_evalU b17cBasis.powersQ b17cBasis.mMax (b17cBasis.thetaAt (5 / 8)) (hRho (5 / 8)) hp_pos).comp m hlin_p
  have hU_m : HasDerivAt (fun x : ℝ => U ((1 - x) / 2))
      (evalU' b17cBasis.powersQ b17cBasis.mMax (b17cBasis.thetaAt (5 / 8)) (hRho (5 / 8)) ((1 - m) / 2) * (-(1 / 2))) m :=
    (hasDerivAt_evalU b17cBasis.powersQ b17cBasis.mMax (b17cBasis.thetaAt (5 / 8)) (hRho (5 / 8)) hm_pos).comp m hlin_m
  have hsq_p : HasDerivAt (fun x : ℝ => Real.sqrt ((1 + x) / 2))
      ((1 / (2 * Real.sqrt ((1 + m) / 2))) * (1 / 2)) m :=
    (Real.hasDerivAt_sqrt hp_pos.ne').comp m hlin_p
  have hsq_m : HasDerivAt (fun x : ℝ => Real.sqrt ((1 - x) / 2))
      ((1 / (2 * Real.sqrt ((1 - m) / 2))) * (-(1 / 2))) m :=
    (Real.hasDerivAt_sqrt hm_pos.ne').comp m hlin_m
  have hD_sum : HasDerivAt (fun x : ℝ => Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2))
      ((1 / (2 * Real.sqrt ((1 + m) / 2))) * (1 / 2) +
       (1 / (2 * Real.sqrt ((1 - m) / 2))) * (-(1 / 2))) m :=
    hsq_p.add hsq_m
  have hD_ev : Spec.D =ᶠ[nhds m] fun x : ℝ => Real.sqrt ((1 + x) / 2) + Real.sqrt ((1 - x) / 2) := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
    exact D_eq_add_sqrt (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
  have hD : HasDerivAt Spec.D
      ((1 / (2 * Real.sqrt ((1 + m) / 2))) * (1 / 2) +
       (1 / (2 * Real.sqrt ((1 - m) / 2))) * (-(1 / 2))) m :=
    hD_sum.congr_of_eventuallyEq hD_ev
  have hcomb := (hU_m.add hU_p).sub hD
  refine hcomb.congr_deriv ?_
  unfold gDeriv
  ring

def bGp (bm : Ball48) : Ball48 :=
  let bcp := bDiv (bAdd b1 bm) b2
  let bcm := bDiv (bSub b1 bm) b2
  let bu'p := bEvalU'OfT2 b17cBasis.powers b17cBasis.mMax bTh58 bt2_58 bcp
  let bu'm := bEvalU'OfT2 b17cBasis.powers b17cBasis.mMax bTh58 bt2_58 bcm
  let bDu := bDiv (bSub bu'p bu'm) b2
  let bDp := bSub (bDiv b1 (bMul b4 (bSqrt bcp))) (bDiv b1 (bMul b4 (bSqrt bcm)))
  bSub bDu bDp

private theorem bGp_pos_sound {bm : Ball48} {m : ℝ}
    (hm : bm.contains m) (hlo : -1 < m) (hhi : m < 1)
    (hpos : bIsPos (bGp bm) = true) : 0 < gDeriv m := by
  have hok : (bGp bm).ok = true := bIsPos_ok hpos
  unfold bGp at hok hpos
  dsimp only at hok hpos
  have hsub := bSub_ok_imp hok
  have hDu_div := bDiv_ok_imp hsub.1
  have hDu_sub := bSub_ok_imp hDu_div.1
  have hDp_sub := bSub_ok_imp hsub.2
  have hDp1_div := bDiv_ok_imp hDp_sub.1
  have hDp2_div := bDiv_ok_imp hDp_sub.2
  have hDp1_mul := bMul_ok_imp hDp1_div.2
  have hDp2_mul := bMul_ok_imp hDp2_div.2
  have hcp_ok : (bDiv (bAdd b1 bm) b2).ok = true := bSqrt_ok_imp hDp1_mul.2
  have hcm_ok : (bDiv (bSub b1 bm) b2).ok = true := bSqrt_ok_imp hDp2_mul.2
  have hcp := (bDiv_sound (bAdd_sound b1_sound hm (bDiv_ok_imp hcp_ok).1) b2_sound hcp_ok).2
  have hcm := (bDiv_sound (bSub_sound b1_sound hm (bDiv_ok_imp hcm_ok).1) b2_sound hcm_ok).2
  have hu'p := bEvalU'OfT2_sound b17cBasis.powers b17cBasis.mMax bTh58_sound bt2_58_sound
    hcp (by linarith) hDu_sub.1
  have hu'm := bEvalU'OfT2_sound b17cBasis.powers b17cBasis.mMax bTh58_sound bt2_58_sound
    hcm (by linarith) hDu_sub.2
  have hDu := (bDiv_sound (bSub_sound hu'p hu'm hDu_div.1) b2_sound hsub.1).2
  have hsqp := (bSqrt_sound hcp hDp1_mul.2).2
  have hsqm := (bSqrt_sound hcm hDp2_mul.2).2
  have hDp1 := (bDiv_sound b1_sound (bMul_sound b4_sound hsqp hDp1_div.2) hDp_sub.1).2
  have hDp2 := (bDiv_sound b1_sound (bMul_sound b4_sound hsqm hDp2_div.2) hDp_sub.2).2
  have hDp := bSub_sound hDp1 hDp2 hsub.2
  have hres := bSub_sound hDu hDp hok
  exact bIsPos_sound hpos hres

/-- A cell can stop as soon as the derivative enclosure has a positive lower endpoint. -/
def positiveCell (l h : ℚ) :=
  bIsPos (bGp (bOfInterval l.num l.den h.num h.den))

def positiveRange : ℕ → ℚ → ℚ → Bool
  | 0, l, h => positiveCell l h
  | n+1, l, h => positiveCell l h ||
    (positiveRange n l ((l+h)/2) && positiveRange n ((l+h)/2) h)

def DerivBound (l h : ℚ) : Prop :=
  ∀ m : ℝ, -1 < m → m < 1 → (l : ℝ) ≤ m → m ≤ (h : ℝ) → 0 < gDeriv m

theorem positiveCell_sound {l h : ℚ} (hc : positiveCell l h = true) :
    DerivBound l h := by
  intro m hlo hhi hml hmh
  unfold positiveCell at hc
  have ho := bIsPos_ok hc
  unfold bGp at ho
  dsimp only at ho
  have hadd := bSqrt_ok_imp (bMul_ok_imp (bDiv_ok_imp
    (bSub_ok_imp (bSub_ok_imp ho).2).1).2).2
  have hok := (bAdd_ok_imp (bDiv_ok_imp hadd).1).2
  rw [Rat.cast_def] at hml hmh
  exact bGp_pos_sound (bOfInterval_sound hok hml hmh) hlo hhi hc

theorem joinDeriv {l k h : ℚ} (p : DerivBound l k) (q : DerivBound k h) :
    DerivBound l h := by
  intro m hlo hhi hml hmh
  rcases le_total m (k : ℝ) with hm|hm
  · exact p m hlo hhi hml hm
  · exact q m hlo hhi hm hmh

theorem positiveRange_sound {n : ℕ} {l h : ℚ} (hc : positiveRange n l h = true) :
    DerivBound l h := by
  induction n generalizing l h with
  | zero => exact positiveCell_sound hc
  | succ n ih =>
    rw [positiveRange, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc|⟨hl,hh⟩
    · exact positiveCell_sound hc
    · exact joinDeriv (ih hl) (ih hh)

theorem monotone_of_deriv (h : DerivBound (1/2) (9/10)) :
    MonotoneOn g (Set.Icc (1 / 2 : ℝ) (9 / 10)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := gDeriv) (convex_Icc _ _) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_g (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_g (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (h x (by linarith [hx.1]) (by linarith [hx.2])
      (by push_cast; exact hx.1.le) (by push_cast; exact hx.2.le)).le

private theorem derivative_000 : positiveRange 7 (1/2) (81/160) = true := by decide +kernel
private theorem derivative_001 : positiveRange 7 (81/160) (41/80) = true := by decide +kernel
private theorem derivative_002 : positiveRange 7 (41/80) (83/160) = true := by decide +kernel
private theorem derivative_003 : positiveRange 7 (83/160) (21/40) = true := by decide +kernel
private theorem derivative_004 : positiveRange 7 (21/40) (17/32) = true := by decide +kernel
private theorem derivative_005 : positiveRange 7 (17/32) (43/80) = true := by decide +kernel
private theorem derivative_006 : positiveRange 7 (43/80) (87/160) = true := by decide +kernel
private theorem derivative_007 : positiveRange 7 (87/160) (11/20) = true := by decide +kernel
private theorem derivative_008 : positiveRange 7 (11/20) (89/160) = true := by decide +kernel
private theorem derivative_009 : positiveRange 7 (89/160) (9/16) = true := by decide +kernel
private theorem derivative_010 : positiveRange 7 (9/16) (91/160) = true := by decide +kernel
private theorem derivative_011 : positiveRange 7 (91/160) (23/40) = true := by decide +kernel
private theorem derivative_012 : positiveRange 7 (23/40) (93/160) = true := by decide +kernel
private theorem derivative_013 : positiveRange 7 (93/160) (47/80) = true := by decide +kernel
private theorem derivative_014 : positiveRange 7 (47/80) (19/32) = true := by decide +kernel
private theorem derivative_015 : positiveRange 7 (19/32) (3/5) = true := by decide +kernel
private theorem derivative_016 : positiveRange 7 (3/5) (97/160) = true := by decide +kernel
private theorem derivative_017 : positiveRange 7 (97/160) (49/80) = true := by decide +kernel
private theorem derivative_018 : positiveRange 7 (49/80) (99/160) = true := by decide +kernel
private theorem derivative_019 : positiveRange 7 (99/160) (5/8) = true := by decide +kernel
private theorem derivative_020 : positiveRange 7 (5/8) (101/160) = true := by decide +kernel
private theorem derivative_021 : positiveRange 7 (101/160) (51/80) = true := by decide +kernel
private theorem derivative_022 : positiveRange 7 (51/80) (103/160) = true := by decide +kernel
private theorem derivative_023 : positiveRange 7 (103/160) (13/20) = true := by decide +kernel
private theorem derivative_024 : positiveRange 7 (13/20) (21/32) = true := by decide +kernel
private theorem derivative_025 : positiveRange 7 (21/32) (53/80) = true := by decide +kernel
private theorem derivative_026 : positiveRange 7 (53/80) (107/160) = true := by decide +kernel
private theorem derivative_027 : positiveRange 7 (107/160) (27/40) = true := by decide +kernel
private theorem derivative_028 : positiveRange 7 (27/40) (109/160) = true := by decide +kernel
private theorem derivative_029 : positiveRange 7 (109/160) (11/16) = true := by decide +kernel
private theorem derivative_030 : positiveRange 7 (11/16) (111/160) = true := by decide +kernel
private theorem derivative_031 : positiveRange 7 (111/160) (7/10) = true := by decide +kernel
private theorem derivative_032 : positiveRange 7 (7/10) (113/160) = true := by decide +kernel
private theorem derivative_033 : positiveRange 7 (113/160) (57/80) = true := by decide +kernel
private theorem derivative_034 : positiveRange 7 (57/80) (23/32) = true := by decide +kernel
private theorem derivative_035 : positiveRange 7 (23/32) (29/40) = true := by decide +kernel
private theorem derivative_036 : positiveRange 7 (29/40) (117/160) = true := by decide +kernel
private theorem derivative_037 : positiveRange 7 (117/160) (59/80) = true := by decide +kernel
private theorem derivative_038 : positiveRange 7 (59/80) (119/160) = true := by decide +kernel
private theorem derivative_039 : positiveRange 7 (119/160) (3/4) = true := by decide +kernel
private theorem derivative_040 : positiveRange 7 (3/4) (121/160) = true := by decide +kernel
private theorem derivative_041 : positiveRange 7 (121/160) (61/80) = true := by decide +kernel
private theorem derivative_042 : positiveRange 7 (61/80) (123/160) = true := by decide +kernel
private theorem derivative_043 : positiveRange 7 (123/160) (31/40) = true := by decide +kernel
private theorem derivative_044 : positiveRange 7 (31/40) (25/32) = true := by decide +kernel
private theorem derivative_045 : positiveRange 7 (25/32) (63/80) = true := by decide +kernel
private theorem derivative_046 : positiveRange 7 (63/80) (127/160) = true := by decide +kernel
private theorem derivative_047 : positiveRange 7 (127/160) (4/5) = true := by decide +kernel
private theorem derivative_048 : positiveRange 7 (4/5) (129/160) = true := by decide +kernel
private theorem derivative_049 : positiveRange 7 (129/160) (13/16) = true := by decide +kernel
private theorem derivative_050 : positiveRange 7 (13/16) (131/160) = true := by decide +kernel
private theorem derivative_051 : positiveRange 7 (131/160) (33/40) = true := by decide +kernel
private theorem derivative_052 : positiveRange 7 (33/40) (133/160) = true := by decide +kernel
private theorem derivative_053 : positiveRange 7 (133/160) (67/80) = true := by decide +kernel
private theorem derivative_054 : positiveRange 7 (67/80) (27/32) = true := by decide +kernel
private theorem derivative_055 : positiveRange 7 (27/32) (17/20) = true := by decide +kernel
private theorem derivative_056 : positiveRange 7 (17/20) (137/160) = true := by decide +kernel
private theorem derivative_057 : positiveRange 7 (137/160) (69/80) = true := by decide +kernel
private theorem derivative_058 : positiveRange 7 (69/80) (139/160) = true := by decide +kernel
private theorem derivative_059 : positiveRange 7 (139/160) (7/8) = true := by decide +kernel
private theorem derivative_060 : positiveRange 7 (7/8) (141/160) = true := by decide +kernel
private theorem derivative_061 : positiveRange 7 (141/160) (71/80) = true := by decide +kernel
private theorem derivative_062 : positiveRange 7 (71/80) (143/160) = true := by decide +kernel
private theorem derivative_063 : positiveRange 7 (143/160) (9/10) = true := by decide +kernel

theorem g_monotoneOn : MonotoneOn g (Set.Icc (1 / 2 : ℝ) (9 / 10)) :=
  monotone_of_deriv
    (joinDeriv (joinDeriv (joinDeriv (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_000) (positiveRange_sound derivative_001)) (joinDeriv (positiveRange_sound derivative_002) (positiveRange_sound derivative_003))) (joinDeriv (joinDeriv (positiveRange_sound derivative_004) (positiveRange_sound derivative_005)) (joinDeriv (positiveRange_sound derivative_006) (positiveRange_sound derivative_007)))) (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_008) (positiveRange_sound derivative_009)) (joinDeriv (positiveRange_sound derivative_010) (positiveRange_sound derivative_011))) (joinDeriv (joinDeriv (positiveRange_sound derivative_012) (positiveRange_sound derivative_013)) (joinDeriv (positiveRange_sound derivative_014) (positiveRange_sound derivative_015))))) (joinDeriv (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_016) (positiveRange_sound derivative_017)) (joinDeriv (positiveRange_sound derivative_018) (positiveRange_sound derivative_019))) (joinDeriv (joinDeriv (positiveRange_sound derivative_020) (positiveRange_sound derivative_021)) (joinDeriv (positiveRange_sound derivative_022) (positiveRange_sound derivative_023)))) (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_024) (positiveRange_sound derivative_025)) (joinDeriv (positiveRange_sound derivative_026) (positiveRange_sound derivative_027))) (joinDeriv (joinDeriv (positiveRange_sound derivative_028) (positiveRange_sound derivative_029)) (joinDeriv (positiveRange_sound derivative_030) (positiveRange_sound derivative_031)))))) (joinDeriv (joinDeriv (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_032) (positiveRange_sound derivative_033)) (joinDeriv (positiveRange_sound derivative_034) (positiveRange_sound derivative_035))) (joinDeriv (joinDeriv (positiveRange_sound derivative_036) (positiveRange_sound derivative_037)) (joinDeriv (positiveRange_sound derivative_038) (positiveRange_sound derivative_039)))) (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_040) (positiveRange_sound derivative_041)) (joinDeriv (positiveRange_sound derivative_042) (positiveRange_sound derivative_043))) (joinDeriv (joinDeriv (positiveRange_sound derivative_044) (positiveRange_sound derivative_045)) (joinDeriv (positiveRange_sound derivative_046) (positiveRange_sound derivative_047))))) (joinDeriv (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_048) (positiveRange_sound derivative_049)) (joinDeriv (positiveRange_sound derivative_050) (positiveRange_sound derivative_051))) (joinDeriv (joinDeriv (positiveRange_sound derivative_052) (positiveRange_sound derivative_053)) (joinDeriv (positiveRange_sound derivative_054) (positiveRange_sound derivative_055)))) (joinDeriv (joinDeriv (joinDeriv (positiveRange_sound derivative_056) (positiveRange_sound derivative_057)) (joinDeriv (positiveRange_sound derivative_058) (positiveRange_sound derivative_059))) (joinDeriv (joinDeriv (positiveRange_sound derivative_060) (positiveRange_sound derivative_061)) (joinDeriv (positiveRange_sound derivative_062) (positiveRange_sound derivative_063)))))))

/-! ### Step 2: Single-point `Ball48` margin certificate at the left endpoint `ℓ` -/

def bMarginAt (bℓ bθ : Ball48) : Ball48 :=
  let bcm := bDiv (bSub b1 bℓ) b2
  let bcp := bDiv (bAdd b1 bℓ) b2
  let bum := bEvalUOfT2 b17cBasis.powers b17cBasis.mMax bTh58 bt2_58 bcm
  let bup := bEvalUOfT2 b17cBasis.powers b17cBasis.mMax bTh58 bt2_58 bcp
  let bg := bSub (bAdd bum bup) (bD bℓ)
  bAdd bg (bMul bDelta58 (bSub b1 bθ))

private theorem bMarginAt_pos_sound {bℓ bθ : Ball48} {ℓ θ : ℝ}
    (hℓ : bℓ.contains ℓ) (hθ : bθ.contains θ) (hℓ_lo : -1 ≤ ℓ) (hℓ_hi : ℓ ≤ 1)
    (hpos : bIsPos (bMarginAt bℓ bθ) = true) :
    0 < g ℓ + (Real.sqrt 2 - Spec.D (5 / 8)) * (1 - θ) := by
  have hok : (bMarginAt bℓ bθ).ok = true := bIsPos_ok hpos
  unfold bMarginAt at hok hpos
  dsimp only at hok hpos
  have ha := bAdd_ok_imp hok
  have hg_sub := bSub_ok_imp ha.1
  have hu_add := bAdd_ok_imp hg_sub.1
  have hmul := bMul_ok_imp ha.2
  have hd_ok := hg_sub.2
  have hd_add := bAdd_ok_imp hd_ok
  have hcp_ok := bSqrt_ok_imp hd_add.1
  have hcm_ok := bSqrt_ok_imp hd_add.2
  have hcm := (bDiv_sound (bSub_sound b1_sound hℓ (bDiv_ok_imp hcm_ok).1) b2_sound hcm_ok).2
  have hcp := (bDiv_sound (bAdd_sound b1_sound hℓ (bDiv_ok_imp hcp_ok).1) b2_sound hcp_ok).2
  have hum := bEvalUOfT2_sound b17cBasis.powers b17cBasis.mMax bTh58_sound bt2_58_sound
    hcm (by linarith) hu_add.1
  have hup := bEvalUOfT2_sound b17cBasis.powers b17cBasis.mMax bTh58_sound bt2_58_sound
    hcp (by linarith) hu_add.2
  have hDℓ := bD_sound hℓ (abs_le.mpr ⟨hℓ_lo, hℓ_hi⟩) hd_ok
  have hbg := bSub_sound (bAdd_sound hum hup hg_sub.1) hDℓ ha.1
  have hb1mθ := bSub_sound b1_sound hθ hmul.2
  have hbd := bMul_sound bDelta58_sound hb1mθ ha.2
  have hres := bAdd_sound hbg hbd hok
  exact bIsPos_sound hpos hres

def checkStrip (ℓ h θ : ℚ) : Bool :=
  decide ((1 / 2 : ℚ) ≤ ℓ ∧ ℓ ≤ h ∧ h ≤ 9 / 10) &&
    bIsPos (bMarginAt (bOfRat ℓ.num ℓ.den) (bOfRat θ.num θ.den))

theorem checkStrip_sound {ℓ h θ : ℚ} (hok : checkStrip ℓ h θ = true)
    {m : ℝ} (hml : (ℓ : ℝ) ≤ m) (hmh : m ≤ (h : ℝ)) :
    marginTest U m (θ : ℝ) := by
  unfold checkStrip at hok
  have hp := (Bool.and_eq_true _ _).mp hok
  have hq : (1 / 2 : ℚ) ≤ ℓ ∧ ℓ ≤ h ∧ h ≤ 9 / 10 := of_decide_eq_true hp.1
  have hℓ_lo : (1 / 2 : ℝ) ≤ (ℓ : ℝ) := by
    have hh : ((1/2 : ℚ) : ℝ) ≤ (ℓ : ℝ) := Rat.cast_le.mpr hq.1
    push_cast at hh
    exact hh
  have hℓ_le_h : (ℓ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hq.2.1
  have hh_hi : (h : ℝ) ≤ 9 / 10 := by
    have hh : (h : ℝ) ≤ ((9/10 : ℚ) : ℝ) := Rat.cast_le.mpr hq.2.2
    push_cast at hh
    exact hh
  have hpos := hp.2
  have hm_ok : (bMarginAt (bOfRat ℓ.num ℓ.den) (bOfRat θ.num θ.den)).ok = true := bIsPos_ok hpos
  have hℓ_ok : (bOfRat ℓ.num ℓ.den).ok = true := by
    unfold bMarginAt at hm_ok
    dsimp only at hm_ok
    have hd_add := bAdd_ok_imp (bSub_ok_imp (bAdd_ok_imp hm_ok).1).2
    exact (bAdd_ok_imp (bDiv_ok_imp (bSqrt_ok_imp hd_add.1)).1).2
  have hθ_ok : (bOfRat θ.num θ.den).ok = true := by
    unfold bMarginAt at hm_ok
    dsimp only at hm_ok
    exact (bSub_ok_imp (bMul_ok_imp (bAdd_ok_imp hm_ok).2).2).2
  have hℓ_c : (bOfRat ℓ.num ℓ.den).contains (ℓ : ℝ) := by
    rw [Rat.cast_def]
    exact (bOfRat_sound ℓ.num ℓ.den hℓ_ok).2
  have hθ_c : (bOfRat θ.num θ.den).contains (θ : ℝ) := by
    rw [Rat.cast_def]
    exact (bOfRat_sound θ.num θ.den hθ_ok).2
  have hpt : 0 < g (ℓ : ℝ) + (Real.sqrt 2 - Spec.D (5 / 8)) * (1 - (θ : ℝ)) :=
    bMarginAt_pos_sound hℓ_c hθ_c (by linarith) (by linarith) hpos
  have hmono : g (ℓ : ℝ) ≤ g m :=
    g_monotoneOn ⟨hℓ_lo, by linarith⟩ ⟨by linarith, by linarith⟩ hml
  unfold marginTest
  unfold g at hpt hmono
  linarith

/-! ### Step 3: All 54 weighted strips (`θ > 0`, `idx = 17..70`) from `all.json` -/

def weightedStrips : List (ℚ × ℚ × ℚ) := [
  ((1 : ℚ) / 2, (51 : ℚ) / 100, (301 : ℚ) / 100000), -- idx 17
  ((51 : ℚ) / 100, (259 : ℚ) / 500, (33 : ℚ) / 10000), -- idx 18
  ((259 : ℚ) / 500, (263 : ℚ) / 500, (89 : ℚ) / 25000), -- idx 19
  ((263 : ℚ) / 500, (267 : ℚ) / 500, (383 : ℚ) / 100000), -- idx 20
  ((267 : ℚ) / 500, (68 : ℚ) / 125, (413 : ℚ) / 100000), -- idx 21
  ((68 : ℚ) / 125, (277 : ℚ) / 500, (227 : ℚ) / 50000), -- idx 22
  ((277 : ℚ) / 500, (141 : ℚ) / 250, (1 : ℚ) / 200), -- idx 23
  ((141 : ℚ) / 250, (287 : ℚ) / 500, (11 : ℚ) / 2000), -- idx 24
  ((287 : ℚ) / 500, (293 : ℚ) / 500, (303 : ℚ) / 50000), -- idx 25
  ((293 : ℚ) / 500, (149 : ℚ) / 250, (681 : ℚ) / 100000), -- idx 26
  ((149 : ℚ) / 250, (303 : ℚ) / 500, (751 : ℚ) / 100000), -- idx 27
  ((303 : ℚ) / 500, (77 : ℚ) / 125, (207 : ℚ) / 25000), -- idx 28
  ((77 : ℚ) / 125, (313 : ℚ) / 500, (457 : ℚ) / 50000), -- idx 29
  ((313 : ℚ) / 500, (159 : ℚ) / 250, (1009 : ℚ) / 100000), -- idx 30
  ((159 : ℚ) / 250, (323 : ℚ) / 500, (557 : ℚ) / 50000), -- idx 31
  ((323 : ℚ) / 500, (82 : ℚ) / 125, (123 : ℚ) / 10000), -- idx 32
  ((82 : ℚ) / 125, (167 : ℚ) / 250, (679 : ℚ) / 50000), -- idx 33
  ((167 : ℚ) / 250, (17 : ℚ) / 25, (153 : ℚ) / 10000), -- idx 34
  ((17 : ℚ) / 25, (173 : ℚ) / 250, (431 : ℚ) / 25000), -- idx 35
  ((173 : ℚ) / 250, (88 : ℚ) / 125, (971 : ℚ) / 50000), -- idx 36
  ((88 : ℚ) / 125, (357 : ℚ) / 500, (547 : ℚ) / 25000), -- idx 37
  ((357 : ℚ) / 500, (181 : ℚ) / 250, (2417 : ℚ) / 100000), -- idx 38
  ((181 : ℚ) / 250, (367 : ℚ) / 500, (2669 : ℚ) / 100000), -- idx 39
  ((367 : ℚ) / 500, (371 : ℚ) / 500, (737 : ℚ) / 25000), -- idx 40
  ((371 : ℚ) / 500, (3 : ℚ) / 4, (3191 : ℚ) / 100000), -- idx 41
  ((3 : ℚ) / 4, (379 : ℚ) / 500, (1727 : ℚ) / 50000), -- idx 42
  ((379 : ℚ) / 500, (383 : ℚ) / 500, (3739 : ℚ) / 100000), -- idx 43
  ((383 : ℚ) / 500, (193 : ℚ) / 250, (4047 : ℚ) / 100000), -- idx 44
  ((193 : ℚ) / 250, (389 : ℚ) / 500, (859 : ℚ) / 20000), -- idx 45
  ((389 : ℚ) / 500, (98 : ℚ) / 125, (2279 : ℚ) / 50000), -- idx 46
  ((98 : ℚ) / 125, (79 : ℚ) / 100, (2419 : ℚ) / 50000), -- idx 47
  ((79 : ℚ) / 100, (199 : ℚ) / 250, (2567 : ℚ) / 50000), -- idx 48
  ((199 : ℚ) / 250, (401 : ℚ) / 500, (5449 : ℚ) / 100000), -- idx 49
  ((401 : ℚ) / 500, (81 : ℚ) / 100, (5783 : ℚ) / 100000), -- idx 50
  ((81 : ℚ) / 100, (409 : ℚ) / 500, (6261 : ℚ) / 100000), -- idx 51
  ((409 : ℚ) / 500, (413 : ℚ) / 500, (339 : ℚ) / 5000), -- idx 52
  ((413 : ℚ) / 500, (417 : ℚ) / 500, (7343 : ℚ) / 100000), -- idx 53
  ((417 : ℚ) / 500, (421 : ℚ) / 500, (1591 : ℚ) / 20000), -- idx 54
  ((421 : ℚ) / 500, (106 : ℚ) / 125, (431 : ℚ) / 5000), -- idx 55
  ((106 : ℚ) / 125, (427 : ℚ) / 500, (9157 : ℚ) / 100000), -- idx 56
  ((427 : ℚ) / 500, (43 : ℚ) / 50, (9729 : ℚ) / 100000), -- idx 57
  ((43 : ℚ) / 50, (433 : ℚ) / 500, (517 : ℚ) / 5000), -- idx 58
  ((433 : ℚ) / 500, (871 : ℚ) / 1000, (10993 : ℚ) / 100000), -- idx 59
  ((871 : ℚ) / 1000, (219 : ℚ) / 250, (11571 : ℚ) / 100000), -- idx 60
  ((219 : ℚ) / 250, (22 : ℚ) / 25, (12183 : ℚ) / 100000), -- idx 61
  ((22 : ℚ) / 25, (883 : ℚ) / 1000, (12699 : ℚ) / 100000), -- idx 62
  ((883 : ℚ) / 1000, (443 : ℚ) / 500, (6551 : ℚ) / 50000), -- idx 63
  ((443 : ℚ) / 500, (889 : ℚ) / 1000, (13519 : ℚ) / 100000), -- idx 64
  ((889 : ℚ) / 1000, (223 : ℚ) / 250, (13951 : ℚ) / 100000), -- idx 65
  ((223 : ℚ) / 250, (447 : ℚ) / 500, (14399 : ℚ) / 100000), -- idx 66
  ((447 : ℚ) / 500, (112 : ℚ) / 125, (3677 : ℚ) / 25000), -- idx 67
  ((112 : ℚ) / 125, (449 : ℚ) / 500, (15023 : ℚ) / 100000), -- idx 68
  ((449 : ℚ) / 500, (899 : ℚ) / 1000, (15347 : ℚ) / 100000), -- idx 69
  ((899 : ℚ) / 1000, (9 : ℚ) / 10, (1939 : ℚ) / 12500) -- idx 70
]

theorem weightedStrips_length : weightedStrips.length = 54 := rfl

theorem all_weighted_strips_ok :
    weightedStrips.all (fun s => checkStrip s.1 s.2.1 s.2.2) = true := by
  decide +kernel

/-- Master theorem: `marginTest U m θ` holds on every one of the 54 weighted strips. -/
theorem margin_of_mem_weightedStrips {ℓ h θ : ℚ}
    (hs : (ℓ, h, θ) ∈ weightedStrips) {m : ℝ}
    (hml : (ℓ : ℝ) ≤ m) (hmh : m ≤ (h : ℝ)) :
    marginTest U m (θ : ℝ) :=
  checkStrip_sound (List.all_eq_true.mp all_weighted_strips_ok (ℓ, h, θ) hs) hml hmh

/-- Indexed form: `marginTest U m θ` for strip `i : Fin 54`. -/
theorem margin_weightedStrip (i : Fin weightedStrips.length) {m : ℝ}
    (hml : ((weightedStrips[i]).1 : ℝ) ≤ m)
    (hmh : m ≤ ((weightedStrips[i]).2.1 : ℝ)) :
    marginTest U m ((weightedStrips[i]).2.2 : ℝ) :=
  margin_of_mem_weightedStrips (List.getElem_mem i.isLt) hml hmh

end Conj39AdaptiveMargin

#print axioms Conj39AdaptiveMargin.g_monotoneOn
#print axioms Conj39AdaptiveMargin.all_weighted_strips_ok
#print axioms Conj39AdaptiveMargin.margin_of_mem_weightedStrips
#print axioms Conj39AdaptiveMargin.margin_weightedStrip
