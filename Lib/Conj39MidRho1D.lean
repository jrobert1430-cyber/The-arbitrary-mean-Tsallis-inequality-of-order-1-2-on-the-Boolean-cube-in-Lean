/-
  Regime II (`0 < |ρ| < 1`) 512-Bin Concavity (`concav512_sound`),
  Uniform `evalU''` Interval Bounds, and Full 1D Soundness (`eval1D_sound`)
  (`Conj39MidRho1D`).

  Provides:
    1. `concav512_ok`, `concav512_deriv2_neg`, `concav512_sound`:
       512-bin `Ball48` concavity check (`bEvalU''FactoredOfT2` on bin 0 `[0, 1/512]`
       with `0 < q₀ < 1`, `bEvalU''OfT2` on bins `1..511`), proving:
       - `∀ ρ ∈ rBox, ∀ c ∈ (0, 1), evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c < 0`
       - `StrictConcaveOn ℝ (Set.Ioo 0 1) (evalUBasis B ρ)` (and on `Set.Icc 0 1` when `0 < q`)
       - `concav512_uniform_upper_bound`: uniform negative upper bound `M < 0` on `(0, 1)`
       - `evalU''_interval_sound` / `evalU''_interval_bounds`: uniform `evalU''` upper/lower
         bounds on arbitrary `[cLo, cHi]` subintervals for the diagonal collar.
    2. `eval1D_ok`, `eval1D_sound`:
       - `SplitTree2DFast` on `(c, ρ) ∈ [0, cCut] × [ρLo, ρHi]` checking
         `rhs_s1(c, ρ) < U(c) + U(1 - c) - 1` via `bEvalUMVTOfT2` / `bEvalUOfT2`.
       - `SplitTree2DFast` (`f2`) on `[cCut, 1/2] × [ρLo, ρHi]` checking
         `g''(c) = U''(c) + U''(1 - c) + (1/4) * (1/(c√c) + 1/((1-c)√(1-c))) > 0`
         via `bEvalU''OfT2`, which via `g(1/2) = 0` and `g'(1/2) = 0` proves `g(c) > 0` on `[cCut, 1/2)`.
       - By `c ↔ 1 - c` symmetry, yields full `hU_1d` on all `c ∈ (0, 1), c ≠ 1/2`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoDual

namespace MflConj39MidRho1D

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual

/-! ### 1. Local `Ball48` Interval & Centered-Form Helpers -/

section LocalBallHelpers

private lemma s48_pos : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
private lemma s48_ne_zero : (S48 : ℝ) ≠ 0 := ne_of_gt s48_pos

private lemma bClamp01_ok_imp {a : Ball48} (h : (bClamp01 a).ok = true) : a.ok = true := by
  unfold bClamp01 at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

private lemma bIsPos_ok_imp {a : Ball48} (h : bIsPos a = true) : a.ok = true := by
  unfold bIsPos at h
  exact ((Bool.and_eq_true _ _).mp h).1

private lemma bHRho_ok_imp {bρ : Ball48} (h : (bHRho bρ).ok = true) : bρ.ok = true := by
  unfold bHRho at h
  exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).1).2

private lemma bEvalUT2_ok_imp_bH {powers : List (Nat × Nat)} {mMax : Nat}
    {bTh : List Ball48} {bH : Ball48} (h : (bEvalUT2 powers mMax bTh bH).ok = true) :
    bH.ok = true := by
  unfold bEvalUT2 at h
  exact (bSub_ok_imp (bMul_ok_imp (bSub_ok_imp h).1).2).1

private lemma bEvalU''OfT2_ok_imp_bt2 {powers : List (Nat × Nat)} {mMax : Nat}
    {bTh : List Ball48} {bt2 bc : Ball48}
    (h : (bEvalU''OfT2 powers mMax bTh bt2 bc).ok = true) :
    bt2.ok = true := by
  unfold bEvalU''OfT2 at h
  exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).1).1).2

private lemma bEvalU''FactoredOfT2_ok_imp_bt2 {p0 : Nat × Nat} {prest : List (Nat × Nat)}
    {mMax : Nat} {bth0 : Ball48} {bthRest : List Ball48} {bt2 bc : Ball48}
    (h : (bEvalU''FactoredOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc).ok = true) :
    bt2.ok = true := by
  unfold bEvalU''FactoredOfT2 at h
  dsimp only at h
  exact (bMul_ok_imp (bAdd_ok_imp (bMul_ok_imp (bAdd_ok_imp h).2).2).1).2

noncomputable def ballLoR (b : Ball48) : ℝ :=
  ((b.mid : ℝ) - (O48 : ℝ) - (b.rad : ℝ)) / (S48 : ℝ)

noncomputable def ballHiR (b : Ball48) : ℝ :=
  ((b.mid : ℝ) - (O48 : ℝ) + (b.rad : ℝ)) / (S48 : ℝ)

private noncomputable def bCenterReal (b : Ball48) : ℝ :=
  ((b.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)

lemma ballLoR_le_and_le_ballHiR {b : Ball48} {x : ℝ} (hb : b.contains x) :
    ballLoR b ≤ x ∧ x ≤ ballHiR b := by
  rw [Ball48.contains_iff_scaled] at hb
  refine ⟨?_, ?_⟩
  · rw [ballLoR, div_le_iff₀ s48_pos]; exact hb.2.1
  · rw [ballHiR, le_div_iff₀ s48_pos]; exact hb.2.2

private lemma ballLoR_contains {b : Ball48} (hok : b.ok = true) :
    b.contains (ballLoR b) := by
  rw [Ball48.contains_iff_scaled]
  dsimp [ballLoR]
  rw [div_mul_cancel₀ _ s48_ne_zero]
  exact ⟨hok, le_rfl, by linarith⟩

private lemma ballHiR_contains {b : Ball48} (hok : b.ok = true) :
    b.contains (ballHiR b) := by
  rw [Ball48.contains_iff_scaled]
  dsimp [ballHiR]
  rw [div_mul_cancel₀ _ s48_ne_zero]
  exact ⟨hok, by linarith, le_rfl⟩

private lemma ballLoR_le_center_le_ballHiR (b : Ball48) :
    ballLoR b ≤ bCenterReal b ∧ bCenterReal b ≤ ballHiR b := by
  dsimp [ballLoR, bCenterReal, ballHiR]
  have hS := s48_pos
  have hr : (0 : ℝ) ≤ (b.rad : ℝ) := Nat.cast_nonneg _
  exact ⟨div_le_div_of_nonneg_right (by linarith) hS.le,
    div_le_div_of_nonneg_right (by linarith) hS.le⟩

private lemma bCenter_contains {b : Ball48} (hok : b.ok = true) :
    (bCenter b).contains (bCenterReal b) := by
  rw [Ball48.contains_iff_scaled]
  dsimp [bCenter, bCenterReal]
  refine ⟨hok, ?_, ?_⟩ <;>
    · rw [div_mul_cancel₀ _ s48_ne_zero]; linarith

private lemma bDelta_contains {b : Ball48} {x : ℝ} (hx : b.contains x) :
    (bDelta b).contains (x - bCenterReal b) := by
  rw [Ball48.contains_iff_scaled] at hx ⊢
  dsimp [bDelta, bCenterReal]
  have hmul : (x - ((b.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)) * (S48 : ℝ) =
      x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ)) := by
    rw [sub_mul, div_mul_cancel₀ _ s48_ne_zero]
  refine ⟨hx.1, ?_, ?_⟩ <;> · rw [hmul]; linarith [hx.2.1, hx.2.2]

private lemma ballLoR_pos_of_bIsPos {b : Ball48} (hpos : bIsPos b = true) :
    0 < ballLoR b := by
  unfold bIsPos at hpos
  have hp := (Bool.and_eq_true _ _).mp hpos
  have hlt : O48 + b.rad < b.mid := Nat.blt_eq.mp hp.2
  have hltR : (O48 : ℝ) + (b.rad : ℝ) < (b.mid : ℝ) := by exact_mod_cast hlt
  dsimp [ballLoR]
  exact div_pos (by linarith) s48_pos

end LocalBallHelpers

/-! ### 2. 512-Bin Concavity (`concav512_sound`) & Uniform `evalU''` Bounds -/

section Concav512

/-- Bin 0 (`[0, 1/512]`) factored `evalU''` negativity check with `0 < q₀ < 1`. -/
def concav512Bin0_ok (B : MidRhoBasis) (rBox : RatInterval) : Bool :=
  match B.powers, B.thetaBall rBox with
  | p0 :: prest, bth0 :: bthRest =>
    let bTh := bth0 :: bthRest
    if !(bTh.all (·.ok)) then false
    else
      let q0 := dyadicToRat p0
      if !(decide (0 < q0 ∧ q0 < 1)) then false
      else
        let bH := bHRho rBox.toBall
        let bt2 := bEvalUT2 (p0 :: prest) B.mMax bTh bH
        let bc0 := bOfInterval 0 1 1 512
        let bfac := bEvalU''FactoredOfT2 (p0 :: prest) B.mMax bTh bt2 bc0
        bIsPos (bNeg bfac)
  | _, _ => false

/-- Bins `1..511` (`[i/512, (i+1)/512]`) direct `evalU''` negativity check. -/
def concav512Rest_ok (B : MidRhoBasis) (rBox : RatInterval) : Bool :=
  let bTh := B.thetaBall rBox
  if !(bTh.all (·.ok)) then false
  else
    let bH := bHRho rBox.toBall
    let bt2 := bEvalUT2 B.powers B.mMax bTh bH
    (List.range 511).all fun k =>
      let i := k + 1
      let bc := bOfInterval (i : Int) 512 ((i + 1 : Nat) : Int) 512
      bIsPos (bNeg (bEvalU''OfT2 B.powers B.mMax bTh bt2 bc))

/-- Complete 512-bin concavity certificate check on `(B, rBox)`. -/
def concav512_ok (B : MidRhoBasis) (rBox : RatInterval) : Bool :=
  concav512Bin0_ok B rBox && concav512Rest_ok B rBox

private lemma bOfRat_nat_ok (n d : Nat) (hd : d ≠ 0) :
    (bOfRat (n : Int) d).ok = true ∧ (bOfRat (n : Int) d).mid = O48 + (n * S48) / d := by
  unfold bOfRat
  have hd_beq : Nat.beq d 0 = false :=
    Bool.eq_false_iff.mpr fun h => hd (Nat.eq_of_beq_eq_true h)
  have hge : decide ((n : Int) ≥ 0) = true := decide_eq_true (Int.natCast_nonneg n)
  rw [hd_beq, hge]
  dsimp only [Bool.casesOn]
  exact ⟨rfl, rfl⟩

private lemma bOfInterval_nat_ok (a b d : Nat) (hd : d ≠ 0) (hab : a ≤ b) :
    (bOfInterval (a : Int) d (b : Int) d).ok = true := by
  unfold bOfInterval
  dsimp only
  obtain ⟨ha_ok, ha_mid⟩ := bOfRat_nat_ok a d hd
  obtain ⟨hb_ok, hb_mid⟩ := bOfRat_nat_ok b d hd
  have hle_mid : (bOfRat (a : Int) d).mid ≤ (bOfRat (b : Int) d).mid := by
    rw [ha_mid, hb_mid]
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right S48 hab)) O48
  have hblt : Nat.blt (bOfRat (b : Int) d).mid (bOfRat (a : Int) d).mid = false :=
    Bool.eq_false_iff.mpr fun h => Nat.not_lt_of_ge hle_mid (Nat.blt_eq.mp h)
  rw [ha_ok, hb_ok, hblt]
  rfl

private lemma bOfInterval_zero_left_ok (b d : Nat) (hd : d ≠ 0) :
    (bOfInterval 0 1 (b : Int) d).ok = true := by
  unfold bOfInterval
  dsimp only
  obtain ⟨ha_ok, ha_mid⟩ := bOfRat_nat_ok 0 1 (by omega)
  obtain ⟨hb_ok, hb_mid⟩ := bOfRat_nat_ok b d hd
  rw [Nat.cast_zero] at ha_ok ha_mid
  have hle_mid : (bOfRat 0 1).mid ≤ (bOfRat (b : Int) d).mid := by
    rw [ha_mid, hb_mid]
    simp
  have hblt : Nat.blt (bOfRat (b : Int) d).mid (bOfRat 0 1).mid = false :=
    Bool.eq_false_iff.mpr fun h => Nat.not_lt_of_ge hle_mid (Nat.blt_eq.mp h)
  rw [ha_ok, hb_ok, hblt]
  rfl

private lemma forall₂_cons_left_elim {α β : Type*} {R : α → β → Prop}
    {a : α} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R (a :: l₁) l₂) :
    ∃ b l₂', l₂ = b :: l₂' ∧ R a b ∧ List.Forall₂ R l₁ l₂' := by
  cases h with
  | cons hab hl => exact ⟨_, _, rfl, hab, hl⟩

private lemma concav512Bin0_sound
    (B : MidRhoBasis) (rBox : RatInterval)
    (hok : concav512Bin0_ok B rBox = true) :
    ∃ M0 : ℝ, M0 < 0 ∧
      ∀ {ρ c : ℝ}, B.rhoLoR < B.rhoHiR → rBox.mem ρ → |ρ| ≤ 1 →
        0 < c → c ≤ 1 / 512 →
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c ≤ M0 := by
  unfold concav512Bin0_ok at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    cases hth : B.thetaBall rBox with
    | nil => simp [hpow, hth] at hok
    | cons bth0 bthRest =>
      simp only [hpow, hth] at hok
      cases hth_ok : (bth0 :: bthRest).all (·.ok)
      · simp [hth_ok] at hok
      · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        set q0 := dyadicToRat p0
        cases hq0_dec : decide (0 < q0 ∧ q0 < 1)
        · simp [hq0_dec] at hok
        · simp only [hq0_dec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          have hq0_rat : 0 < q0 ∧ q0 < 1 := of_decide_eq_true hq0_dec
          have hq0_lt1 : (q0 : ℝ) < 1 := by exact_mod_cast hq0_rat.2
          have hneg_ok := bIsPos_ok_imp hok
          have hfac_ok := bNeg_ok_imp hneg_ok
          have hbt2_ok := bEvalU''FactoredOfT2_ok_imp_bt2 hfac_ok
          have hbH_ok := bEvalUT2_ok_imp_bH hbt2_ok
          have hrBox_ok := bHRho_ok_imp hbH_ok
          have hbc0_ok : (bOfInterval 0 1 1 512).ok = true := by
            simpa using bOfInterval_zero_left_ok 1 512 (by omega)
          have hpos_neg := ballLoR_pos_of_bIsPos hok
          generalize hbH_def : bHRho rBox.toBall = bH at hbH_ok hbt2_ok hfac_ok hneg_ok hok hpos_neg
          generalize hbt2_def : bEvalUT2 (p0 :: prest) B.mMax (bth0 :: bthRest) bH = bt2
            at hbt2_ok hfac_ok hneg_ok hok hpos_neg
          generalize hbc0_def : bOfInterval 0 1 1 512 = bc0
            at hbc0_ok hfac_ok hneg_ok hok hpos_neg
          generalize hbfac_def : bEvalU''FactoredOfT2 (p0 :: prest) B.mMax (bth0 :: bthRest) bt2 bc0 = bfac
            at hfac_ok hneg_ok hok hpos_neg
          set M0 : ℝ := -ballLoR (bNeg bfac)
          have hM0_neg : M0 < 0 := by dsimp [M0]; linarith
          refine ⟨(1 / 512 : ℝ) ^ ((q0 : ℝ) - 2) * M0,
            mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num) _) hM0_neg, ?_⟩
          intro ρ c hband hρ_mem hρ_abs hc0 hc_le
          have hTh_all : List.Forall₂ Ball48.contains (B.thetaBall rBox) (B.thetaAt ρ) :=
            thetaEnclosure_sound B rBox hρ_mem hband (by rw [hth]; exact hth_ok)
          rw [hth] at hTh_all
          obtain ⟨rth0, rthRest, hTh_eq, hth0, hthRest⟩ := forall₂_cons_left_elim hTh_all
          have hH_c : bH.contains (hRho ρ) := by
            rw [← hbH_def]
            exact bHRho_sound (rBox.toBall_sound hρ_mem hrBox_ok) hρ_abs (by rw [hbH_def]; exact hbH_ok)
          have ht2_c : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (rth0 :: rthRest) (hRho ρ)) := by
            rw [← hbt2_def]
            exact bEvalUT2_sound (p0 :: prest) B.mMax (List.Forall₂.cons hth0 hthRest) hH_c
              (by rw [hbt2_def]; exact hbt2_ok)
          have hbc0_c : bc0.contains c := by
            rw [← hbc0_def]
            exact bOfInterval_sound (by rw [hbc0_def]; exact hbc0_ok)
              (by norm_num; exact hc0.le) (by norm_num; exact hc_le)
          have hfac_c : bfac.contains
              (evalU''Factored ((p0 :: prest).map dyadicToRat) B.mMax (rth0 :: rthRest) (hRho ρ) c) := by
            rw [← hbfac_def]
            exact bEvalU''FactoredOfT2_sound p0 prest B.mMax hth0 hthRest ht2_c hbc0_c hc0.le
              (by rw [hbfac_def]; exact hfac_ok)
          have hneg_c : (bNeg bfac).contains
              (-evalU''Factored ((p0 :: prest).map dyadicToRat) B.mMax (rth0 :: rthRest) (hRho ρ) c) :=
            bNeg_sound hfac_c hneg_ok
          have hlo_le := (ballLoR_le_and_le_ballHiR hneg_c).1
          have hfac_le : evalU''Factored ((p0 :: prest).map dyadicToRat) B.mMax (rth0 :: rthRest) (hRho ρ) c ≤ M0 := by
            dsimp [M0]; linarith
          have hpow_eq : ((p0 :: prest).map dyadicToRat) = B.powersQ := by
            unfold MidRhoBasis.powersQ; rw [hpow]
          have heq_fac : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c =
              c ^ ((q0 : ℝ) - 2) *
                evalU''Factored ((p0 :: prest).map dyadicToRat) B.mMax (rth0 :: rthRest) (hRho ρ) c := by
            rw [← hpow_eq, hTh_eq]
            dsimp only [q0]
            simpa only [List.map_cons] using
              evalU''_eq_factored (dyadicToRat p0) (prest.map dyadicToRat) B.mMax rth0 rthRest (hRho ρ) hc0
          rw [heq_fac]
          have hrpow_ge : (1 / 512 : ℝ) ^ ((q0 : ℝ) - 2) ≤ c ^ ((q0 : ℝ) - 2) :=
            Real.rpow_le_rpow_of_nonpos hc0 hc_le (by linarith)
          have hc_rpow_pos : 0 ≤ c ^ ((q0 : ℝ) - 2) := (Real.rpow_pos_of_pos hc0 _).le
          calc c ^ ((q0 : ℝ) - 2) *
                evalU''Factored ((p0 :: prest).map dyadicToRat) B.mMax (rth0 :: rthRest) (hRho ρ) c
              ≤ c ^ ((q0 : ℝ) - 2) * M0 := mul_le_mul_of_nonneg_left hfac_le hc_rpow_pos
            _ ≤ (1 / 512 : ℝ) ^ ((q0 : ℝ) - 2) * M0 := by
                have hnegM : 0 ≤ -M0 := by linarith
                have hmul : (1 / 512 : ℝ) ^ ((q0 : ℝ) - 2) * (-M0) ≤ c ^ ((q0 : ℝ) - 2) * (-M0) :=
                  mul_le_mul_of_nonneg_right hrpow_ge hnegM
                linarith

private lemma concav512Rest_sound
    (B : MidRhoBasis) (rBox : RatInterval)
    (hok : concav512Rest_ok B rBox = true) :
    ∃ M1 : ℝ, M1 < 0 ∧
      ∀ {ρ c : ℝ}, B.rhoLoR < B.rhoHiR → rBox.mem ρ → |ρ| ≤ 1 →
        1 / 512 < c → c < 1 →
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c ≤ M1 := by
  unfold concav512Rest_ok at hok
  dsimp only at hok
  set bTh := B.thetaBall rBox
  cases hth_ok : bTh.all (·.ok)
  · simp [hth_ok] at hok
  · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hbin_all : ∀ k ∈ List.range 511,
        bIsPos (bNeg (bEvalU''OfT2 B.powers B.mMax bTh
          (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall))
          (bOfInterval ((k + 1 : Nat) : Int) 512 ((k + 1 + 1 : Nat) : Int) 512))) = true := by
      have h := (List.all_eq_true).mp hok
      intro k hk
      simpa using h k hk
    have hbin0_pos := hbin_all 0 (List.mem_range.mpr (by omega))
    have hbin0_neg_ok := bIsPos_ok_imp hbin0_pos
    have hbin0_u2_ok := bNeg_ok_imp hbin0_neg_ok
    have hbt2_ok := bEvalU''OfT2_ok_imp_bt2 hbin0_u2_ok
    have hbH_ok := bEvalUT2_ok_imp_bH hbt2_ok
    have hrBox_ok := bHRho_ok_imp hbH_ok
    generalize hbH_def : bHRho rBox.toBall = bH at hbH_ok hbt2_ok hbin_all
    generalize hbt2_def : bEvalUT2 B.powers B.mMax bTh bH = bt2 at hbt2_ok hbin_all
    let marginOf : Nat → ℝ := fun k =>
      ballLoR (bNeg (bEvalU''OfT2 B.powers B.mMax bTh bt2
        (bOfInterval ((k + 1 : Nat) : Int) 512 ((k + 1 + 1 : Nat) : Int) 512)))
    have hmargin_pos : ∀ k < 511, 0 < marginOf k := fun k hk =>
      ballLoR_pos_of_bIsPos (hbin_all k (List.mem_range.mpr hk))
    have hex : ∃ m : ℝ, 0 < m ∧ ∀ k < 511, m ≤ marginOf k := by
      obtain ⟨k, hk, hm_le⟩ :=
        (Finset.range 511).exists_min_image marginOf ⟨0, Finset.mem_range.mpr (by omega)⟩
      exact ⟨marginOf k, hmargin_pos k (Finset.mem_range.mp hk),
        fun j hj => hm_le j (Finset.mem_range.mpr hj)⟩
    rcases hex with ⟨m, hm_pos, hm_le⟩
    refine ⟨-m, by linarith, ?_⟩
    intro ρ c hband hρ_mem hρ_abs hc_lo hc_hi
    have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
      thetaEnclosure_sound B rBox hρ_mem hband hth_ok
    have hH_c : bH.contains (hRho ρ) := by
      rw [← hbH_def]
      exact bHRho_sound (rBox.toBall_sound hρ_mem hrBox_ok) hρ_abs (by rw [hbH_def]; exact hbH_ok)
    have ht2_c : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
      rw [← hbt2_def]
      exact bEvalUT2_sound B.powers B.mMax hTh hH_c (by rw [hbt2_def]; exact hbt2_ok)
    set i : ℕ := Nat.floor (512 * c)
    have h512c_gt1 : 1 < 512 * c := by linarith
    have hi_ge1 : 1 ≤ i := Nat.le_floor (by norm_num; linarith)
    have hi_lt512 : i < 512 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
    set k : ℕ := i - 1
    have hk_lt : k < 511 := by omega
    have hk1_eq : k + 1 = i := by omega
    have hbin_k := hbin_all k (List.mem_range.mpr hk_lt)
    have hneg_k_ok := bIsPos_ok_imp hbin_k
    have hu2_k_ok := bNeg_ok_imp hneg_k_ok
    have hbc_ok : (bOfInterval ((k + 1 : Nat) : Int) 512 ((k + 1 + 1 : Nat) : Int) 512).ok = true :=
      bOfInterval_nat_ok (k + 1) (k + 1 + 1) 512 (by omega) (Nat.le_succ (k + 1))
    generalize hbc_def : bOfInterval ((k + 1 : Nat) : Int) 512 ((k + 1 + 1 : Nat) : Int) 512 = bc
      at hbc_ok hu2_k_ok hneg_k_ok hbin_k
    have hci_lo : (((k + 1 : Nat) : Int) : ℝ) / (512 : ℝ) ≤ c := by
      rw [Int.cast_natCast, hk1_eq]
      have hfl := Nat.floor_le (by linarith : (0 : ℝ) ≤ 512 * c)
      dsimp [i] at hfl ⊢
      linarith
    have hci_hi : c ≤ (((k + 1 + 1 : Nat) : Int) : ℝ) / (512 : ℝ) := by
      rw [Int.cast_natCast, show k + 1 + 1 = i + 1 from by omega]
      have hlt := Nat.lt_floor_add_one (512 * c)
      dsimp [i] at hlt ⊢
      push_cast
      linarith
    have hbc_c : bc.contains c := by
      rw [← hbc_def]
      exact bOfInterval_sound (by rw [hbc_def]; exact hbc_ok) hci_lo (by simpa using hci_hi)
    have hu2_c : (bEvalU''OfT2 B.powers B.mMax bTh bt2 bc).contains
        (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c) :=
      bEvalU''OfT2_sound B.powers B.mMax hTh ht2_c hbc_c (by linarith) hu2_k_ok
    have hneg_c : (bNeg (bEvalU''OfT2 B.powers B.mMax bTh bt2 bc)).contains
        (-evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c) :=
      bNeg_sound hu2_c hneg_k_ok
    have hlo_le := (ballLoR_le_and_le_ballHiR hneg_c).1
    have hm_k := hm_le k hk_lt
    dsimp [marginOf] at hm_k
    push_cast at hbc_def
    rw [hbc_def] at hm_k
    linarith

/-- Pointwise `evalU'' < 0` on `(0, 1)` from `concav512_ok`. -/
theorem concav512_deriv2_neg
    (B : MidRhoBasis) (rBox : RatInterval)
    (hok : concav512_ok B rBox = true)
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c < 0 := by
  unfold concav512_ok at hok
  have hp := (Bool.and_eq_true _ _).mp hok
  rcases le_or_gt c (1 / 512) with hle | hgt
  · obtain ⟨M0, hM0, h0⟩ := concav512Bin0_sound B rBox hp.1
    exact lt_of_le_of_lt (h0 hband hρ_mem hρ_abs hc0 hle) hM0
  · obtain ⟨M1, hM1, h1⟩ := concav512Rest_sound B rBox hp.2
    exact lt_of_le_of_lt (h1 hband hρ_mem hρ_abs hgt hc1) hM1

/-- Uniform negative upper bound on `evalU''` across all `(0, 1)` from `concav512_ok`. -/
theorem concav512_uniform_upper_bound
    (B : MidRhoBasis) (rBox : RatInterval)
    (hok : concav512_ok B rBox = true) :
    ∃ M : ℝ, M < 0 ∧
      ∀ {ρ c : ℝ}, B.rhoLoR < B.rhoHiR → rBox.mem ρ → |ρ| ≤ 1 →
        0 < c → c < 1 →
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c ≤ M := by
  unfold concav512_ok at hok
  have hp := (Bool.and_eq_true _ _).mp hok
  obtain ⟨M0, hM0_neg, h0⟩ := concav512Bin0_sound B rBox hp.1
  obtain ⟨M1, hM1_neg, h1⟩ := concav512Rest_sound B rBox hp.2
  refine ⟨max M0 M1, max_lt hM0_neg hM1_neg, ?_⟩
  intro ρ c hband hρ_mem hρ_abs hc0 hc1
  rcases le_or_gt c (1 / 512) with hle | hgt
  · exact le_trans (h0 hband hρ_mem hρ_abs hc0 hle) (le_max_left _ _)
  · exact le_trans (h1 hband hρ_mem hρ_abs hgt hc1) (le_max_right _ _)

/-- `StrictConcaveOn ℝ (Set.Ioo 0 1) (evalUBasis B ρ)` from `concav512_ok`. -/
theorem concav512_sound
    (B : MidRhoBasis) (rBox : RatInterval)
    (hok : concav512_ok B rBox = true)
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (evalUBasis B ρ) := by
  have hcont : ContinuousOn (evalUBasis B ρ) (Set.Ioo 0 1) := fun c hc =>
    (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).continuousAt.continuousWithinAt
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo 0 1) hcont ?_
  intro c hc
  rw [interior_Ioo] at hc
  have hderiv1 : deriv (evalUBasis B ρ) =ᶠ[nhds c] evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds c := isOpen_Ioi.mem_nhds hc.1
    filter_upwards [hmem] with y hy
    exact (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hy).deriv
  have hderiv2 : deriv (deriv (evalUBasis B ρ)) c =
      evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c := by
    rw [hderiv1.deriv_eq]
    exact (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).deriv
  change deriv (deriv (evalUBasis B ρ)) c < 0
  rw [hderiv2]
  exact concav512_deriv2_neg B rBox hok hband hρ_mem hρ_abs hc.1 hc.2

/-- `StrictConcaveOn ℝ (Set.Icc 0 1) (evalUBasis B ρ)` when all exponents in `B.powers` are positive. -/
theorem concav512_strictConcaveOn_Icc
    (B : MidRhoBasis) (rBox : RatInterval)
    (hok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {ρ : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (evalUBasis B ρ) := by
  have hcont : ContinuousOn (evalUBasis B ρ) (Set.Icc 0 1) := by
    apply continuousOn_evalU
    intro q hqm
    unfold MidRhoBasis.powersQ at hqm
    rw [List.mem_map] at hqm
    rcases hqm with ⟨p, hp, rfl⟩
    rw [dyadicToRat_cast]
    unfold dyadicToReal
    exact div_pos (by exact_mod_cast hq p hp) (by positivity)
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hcont ?_
  intro c hc
  rw [interior_Icc] at hc
  have hderiv1 : deriv (evalUBasis B ρ) =ᶠ[nhds c] evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds c := isOpen_Ioi.mem_nhds hc.1
    filter_upwards [hmem] with y hy
    exact (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hy).deriv
  have hderiv2 : deriv (deriv (evalUBasis B ρ)) c =
      evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c := by
    rw [hderiv1.deriv_eq]
    exact (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).deriv
  change deriv (deriv (evalUBasis B ρ)) c < 0
  rw [hderiv2]
  exact concav512_deriv2_neg B rBox hok hband hρ_mem hρ_abs hc.1 hc.2

/-- Uniform `evalU''` interval enclosure on `(rBox, cBox)` for diagonal collar bounds. -/
theorem evalU''_interval_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval)
    {ρ c : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c)
    (hth_ok : (B.thetaBall rBox).all (·.ok) = true)
    (hc_ok : cBox.toBall.ok = true)
    (hu2_ok : (bEvalU'' B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall) cBox.toBall).ok = true) :
    (bEvalU'' B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall) cBox.toBall).contains
      (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c) := by
  have hbH_ok : (bHRho rBox.toBall).ok = true := by
    unfold bEvalU'' at hu2_ok
    have hbt2_ok : (bEvalUT2 B.powers B.mMax (B.thetaBall rBox) (bHRho rBox.toBall)).ok = true := by
      unfold bEvalU''OfT2 at hu2_ok
      exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hu2_ok).1).1).2
    exact bEvalUT2_ok_imp_bH hbt2_ok
  have hr_ok : rBox.toBall.ok = true := bHRho_ok_imp hbH_ok
  have hTh := thetaEnclosure_sound B rBox hρ_mem hband hth_ok
  have hH := bHRho_sound (rBox.toBall_sound hρ_mem hr_ok) hρ_abs hbH_ok
  have hc := cBox.toBall_sound hc_mem hc_ok
  exact bEvalU''_sound B.powers B.mMax hTh hH hc hc_nn hu2_ok

/-- Checked rational lower/upper bound on `evalU''` across `(rBox, cBox)` (for diagonal collar). -/
def evalU''Bounds_ok (B : MidRhoBasis) (rBox cBox : RatInterval) (lo hi : ℚ) : Bool :=
  let bTh := B.thetaBall rBox
  if !(bTh.all (·.ok) && rBox.toBall.ok && cBox.toBall.ok) then false
  else
    let res := bEvalU'' B.powers B.mMax bTh (bHRho rBox.toBall) cBox.toBall
    bIsPos (bSub res (bOfRatQ lo)) && bIsPos (bSub (bOfRatQ hi) res)

theorem evalU''Bounds_sound
    (B : MidRhoBasis) (rBox cBox : RatInterval) (lo hi : ℚ)
    (hok : evalU''Bounds_ok B rBox cBox lo hi = true)
    {ρ c : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c) :
    (lo : ℝ) < evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c ∧
      evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c < (hi : ℝ) := by
  unfold evalU''Bounds_ok at hok
  dsimp only at hok
  set hdr := (B.thetaBall rBox).all (·.ok) && rBox.toBall.ok && cBox.toBall.ok
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd2 := (Bool.and_eq_true _ _).mp hhdr
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have hb_pair := (Bool.and_eq_true _ _).mp hok
    have hs1_ok := bIsPos_ok_imp hb_pair.1
    have hs2_ok := bIsPos_ok_imp hb_pair.2
    have hres_ok := (bSub_ok_imp hs1_ok).1
    have hlo_ok := (bSub_ok_imp hs1_ok).2
    have hhi_ok := (bSub_ok_imp hs2_ok).1
    have hres_c := evalU''_interval_sound B rBox cBox hband hρ_mem hρ_abs hc_mem hc_nn
      hd1.1 hd2.2 hres_ok
    have hpos1 := bIsPos_sound hb_pair.1 (bSub_sound hres_c (bOfRatQ_sound hlo_ok) hs1_ok)
    have hpos2 := bIsPos_sound hb_pair.2 (bSub_sound (bOfRatQ_sound hhi_ok) hres_c hs2_ok)
    exact ⟨by linarith, by linarith⟩

end Concav512

/-! ### 2b. Third-Derivative Evaluator (`evalU3`, `bEvalU3OfT2`) -/

section EvalU3

def chebTp3 : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, x => 6 * chebTpp (m + 1) x + 2 * x * chebTp3 (m + 1) x - chebTp3 m x

def chebTp4 : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, x => 8 * chebTp3 (m + 1) x + 2 * x * chebTp4 (m + 1) x - chebTp4 m x

lemma hasDerivAt_chebTpp (m : ℕ) (x : ℝ) : HasDerivAt (chebTpp m) (chebTp3 m x) x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact hasDerivAt_const x (0 : ℝ)
    | 1 => exact hasDerivAt_const x (0 : ℝ)
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk := ih k (by omega)
      have hfun : chebTpp (k + 2) = fun y => 4 * chebTp (k + 1) y + 2 * y * chebTpp (k + 1) y - chebTpp k y := by
        ext y; rfl
      rw [hfun]
      have hdTp := (hasDerivAt_chebTp (k + 1) x).const_mul 4
      have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have hmul := h2y.fun_mul hk1
      have hsub := (hdTp.fun_add hmul).fun_sub hk
      exact hsub.congr_deriv (by simp only [chebTp3]; ring)

lemma hasDerivAt_chebTp3 (m : ℕ) (x : ℝ) : HasDerivAt (chebTp3 m) (chebTp4 m x) x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact hasDerivAt_const x (0 : ℝ)
    | 1 => exact hasDerivAt_const x (0 : ℝ)
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk := ih k (by omega)
      have hfun : chebTp3 (k + 2) = fun y => 6 * chebTpp (k + 1) y + 2 * y * chebTp3 (k + 1) y - chebTp3 k y := by
        ext y; rfl
      rw [hfun]
      have hdTpp := (hasDerivAt_chebTpp (k + 1) x).const_mul 6
      have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have hmul := h2y.fun_mul hk1
      have hsub := (hdTpp.fun_add hmul).fun_sub hk
      exact hsub.congr_deriv (by simp only [chebTp4]; ring)

lemma hasDerivAt_chebTpp_comp (m : ℕ) (c : ℝ) :
    HasDerivAt (fun y => chebTpp m (1 - 2 * y)) (-2 * chebTp3 m (1 - 2 * c)) c := by
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)
  have hTpp : HasDerivAt (chebTpp m ∘ fun y => 1 - 2 * y) (chebTp3 m (1 - 2 * c) * -2) c :=
    HasDerivAt.comp c (hasDerivAt_chebTpp m (1 - 2 * c)) h12
  exact hTpp.congr_deriv (mul_comm (chebTp3 m (1 - 2 * c)) (-2))

lemma hasDerivAt_chebTp3_comp (m : ℕ) (c : ℝ) :
    HasDerivAt (fun y => chebTp3 m (1 - 2 * y)) (-2 * chebTp4 m (1 - 2 * c)) c := by
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)
  have hTp3 : HasDerivAt (chebTp3 m ∘ fun y => 1 - 2 * y) (chebTp4 m (1 - 2 * c) * -2) c :=
    HasDerivAt.comp c (hasDerivAt_chebTp3 m (1 - 2 * c)) h12
  exact hTp3.congr_deriv (mul_comm (chebTp4 m (1 - 2 * c)) (-2))

lemma hasDerivAt_chebTp_comp' (m : ℕ) (c : ℝ) :
    HasDerivAt (fun y => chebTp m (1 - 2 * y)) (-2 * chebTpp m (1 - 2 * c)) c := by
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)
  have hTp : HasDerivAt (chebTp m ∘ fun y => 1 - 2 * y) (chebTpp m (1 - 2 * c) * -2) c :=
    HasDerivAt.comp c (hasDerivAt_chebTp m (1 - 2 * c)) h12
  exact hTp.congr_deriv (mul_comm (chebTpp m (1 - 2 * c)) (-2))

lemma hasDerivAt_chebT_comp' (m : ℕ) (c : ℝ) :
    HasDerivAt (fun y => chebT m (1 - 2 * y)) (-2 * chebTp m (1 - 2 * c)) c := by
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)
  have hT : HasDerivAt (chebT m ∘ fun y => 1 - 2 * y) (chebTp m (1 - 2 * c) * -2) c :=
    HasDerivAt.comp c (hasDerivAt_chebT m (1 - 2 * c)) h12
  exact hT.congr_deriv (mul_comm (chebTp m (1 - 2 * c)) (-2))

lemma hasDerivAt_list_sum' {ι : Type*} (l : List ι) (f f' : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ a ∈ l, HasDerivAt (f a) (f' a x) x) :
    HasDerivAt (fun y => (l.map (fun a => f a y)).sum) ((l.map (fun a => f' a x)).sum) x := by
  induction l with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf hd (by simp)).add (ih (fun a ha => hf a (by simp [ha])))

noncomputable def evalU3 (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (c : ℝ) : ℝ :=
  let pwIdx := powers.zip theta
  let chIdx := ((List.range mMax).map (· + 1)).zip (theta.drop powers.length)
  (pwIdx.map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * c ^ ((p.1 : ℝ) - 3)))).sum +
    (chIdx.map (fun p => p.2 * (12 * chebTp p.1 (1 - 2 * c) +
      12 * (1 - 2 * c) * chebTpp p.1 (1 - 2 * c) -
      8 * (c * (1 - c)) * chebTp3 p.1 (1 - 2 * c)))).sum

lemma hasDerivAt_evalU'' (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ)
    {c : ℝ} (hc : 0 < c) :
    HasDerivAt (evalU'' powers mMax theta hVal) (evalU3 powers mMax theta c) c := by
  have hfun : evalU'' powers mMax theta hVal = fun y =>
      ((-2) * evalUT2 powers mMax theta hVal) +
      (((powers.zip theta).map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * y ^ ((p.1 : ℝ) - 2)))).sum +
       ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
         (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * y) -
           4 * (1 - 2 * y) * chebTp p.1 (1 - 2 * y) +
           4 * (y * (1 - y)) * chebTpp p.1 (1 - 2 * y)))).sum) := by
    ext y; unfold evalU''; ring
  rw [hfun]
  have hbase : HasDerivAt (fun _ : ℝ => (-2) * evalUT2 powers mMax theta hVal) 0 c :=
    hasDerivAt_const c _
  have hpw := hasDerivAt_list_sum' (powers.zip theta)
    (fun p y => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * y ^ ((p.1 : ℝ) - 2)))
    (fun p y => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * y ^ ((p.1 : ℝ) - 3))) c fun p _ => by
      have hr : HasDerivAt (fun y : ℝ => y ^ ((p.1 : ℝ) - 2))
          (((p.1 : ℝ) - 2) * c ^ (((p.1 : ℝ) - 2) - 1)) c :=
        Real.hasDerivAt_rpow_const (Or.inl hc.ne')
      have hs := (hr.const_mul ((p.1 : ℝ) * ((p.1 : ℝ) - 1))).const_mul p.2
      exact hs.congr_deriv (by
        have hexp : ((p.1 : ℝ) - 2) - 1 = (p.1 : ℝ) - 3 := by ring
        rw [hexp]; ring)
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c :=
    ((hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)).congr_deriv (by ring)
  have h4y : HasDerivAt (fun y : ℝ => 4 * (1 - 2 * y)) (-8) c :=
    (h12.const_mul 4).congr_deriv (by ring)
  have hphi4 : HasDerivAt (fun y : ℝ => 4 * (y * (1 - y))) (4 * (1 - 2 * c)) c := by
    have h := ((hasDerivAt_id' c).fun_mul ((hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c))).const_mul 4
    exact h.congr_deriv (by ring)
  have hch := hasDerivAt_list_sum' (((List.range mMax).map (· + 1)).zip (theta.drop powers.length))
    (fun p y => p.2 * (-2 * chebT p.1 (1 - 2 * y) - 4 * (1 - 2 * y) * chebTp p.1 (1 - 2 * y) +
      4 * (y * (1 - y)) * chebTpp p.1 (1 - 2 * y)))
    (fun p y => p.2 * (12 * chebTp p.1 (1 - 2 * y) + 12 * (1 - 2 * y) * chebTpp p.1 (1 - 2 * y) -
      8 * (y * (1 - y)) * chebTp3 p.1 (1 - 2 * y))) c fun p _ => by
      have hd0 := (hasDerivAt_chebT_comp' p.1 c).const_mul (-2)
      have hd1 := h4y.fun_mul (hasDerivAt_chebTp_comp' p.1 c)
      have hd2 := hphi4.fun_mul (hasDerivAt_chebTpp_comp p.1 c)
      have hall := ((hd0.fun_sub hd1).fun_add hd2).const_mul p.2
      exact hall.congr_deriv (by ring)
  have hall := hbase.fun_add (hpw.fun_add hch)
  exact hall.congr_deriv (by unfold evalU3; ring)

def bChebDeriv34Sum (b2x bc1 bc2 bc3 bc4 : Ball48) :
    List Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 →
    Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48
  | [], _t0, _t1, _p0, _p1, _pp0, _pp1, _p30, _p31, _p40, _p41, acc => acc
  | th :: rest, t0, t1, p0, p1, pp0, pp1, p30, p31, p40, p41, acc =>
    let comb := bAdd (bAdd (bMul bc1 p1) (bMul bc2 pp1)) (bAdd (bMul bc3 p31) (bMul bc4 p41))
    let term := bMul th comb
    let t2 := bSub (bMul b2x t1) t0
    let p2 := bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0
    let pp2 := bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0
    let p32 := bSub (bAdd (bMul (bOfRatQ 6) pp1) (bMul b2x p31)) p30
    let p42 := bSub (bAdd (bMul (bOfRatQ 8) p31) (bMul b2x p41)) p40
    bChebDeriv34Sum b2x bc1 bc2 bc3 bc4 rest t1 t2 p1 p2 pp1 pp2 p31 p32 p41 p42 (bAdd acc term)

lemma bChebDeriv34Sum_sound {b2x bc1 bc2 bc3 bc4 : Ball48} {x c1 c2 c3 c4 : ℝ}
    (hx : b2x.ok = true → b2x.contains (2 * x))
    (hc1 : bc1.ok = true → bc1.contains c1)
    (hc2 : bc2.ok = true → bc2.contains c2)
    (hc3 : bc3.ok = true → bc3.contains c3)
    (hc4 : bc4.ok = true → bc4.contains c4)
    (bTh : List Ball48) (rTh : List ℝ) (hTh : List.Forall₂ Ball48.contains bTh rTh)
    (m : Nat) (t0 t1 p0 p1 pp0 pp1 p30 p31 p40 p41 acc : Ball48) (racc : ℝ)
    (ht0 : t0.ok = true → t0.contains (chebT m x))
    (ht1 : t1.ok = true → t1.contains (chebT (m + 1) x))
    (hp0 : p0.ok = true → p0.contains (chebTp m x))
    (hp1 : p1.ok = true → p1.contains (chebTp (m + 1) x))
    (hpp0 : pp0.ok = true → pp0.contains (chebTpp m x))
    (hpp1 : pp1.ok = true → pp1.contains (chebTpp (m + 1) x))
    (hp30 : p30.ok = true → p30.contains (chebTp3 m x))
    (hp31 : p31.ok = true → p31.contains (chebTp3 (m + 1) x))
    (hp40 : p40.ok = true → p40.contains (chebTp4 m x))
    (hp41 : p41.ok = true → p41.contains (chebTp4 (m + 1) x))
    (hacc : acc.contains racc)
    (hok : (bChebDeriv34Sum b2x bc1 bc2 bc3 bc4 bTh t0 t1 p0 p1 pp0 pp1 p30 p31 p40 p41 acc).ok = true) :
    (bChebDeriv34Sum b2x bc1 bc2 bc3 bc4 bTh t0 t1 p0 p1 pp0 pp1 p30 p31 p40 p41 acc).contains
      (racc + (((List.range bTh.length).map (· + (m + 1))).zip rTh |>.map
        (fun p => p.2 * (c1 * chebTp p.1 x + c2 * chebTpp p.1 x +
          c3 * chebTp3 p.1 x + c4 * chebTp4 p.1 x))).sum) := by
  have hok_imp : ∀ (l : List Ball48) (t0' t1' p0' p1' pp0' pp1' p30' p31' p40' p41' z : Ball48),
      (bChebDeriv34Sum b2x bc1 bc2 bc3 bc4 l t0' t1' p0' p1' pp0' pp1' p30' p31' p40' p41' z).ok = true →
      z.ok = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ _ _ _ _ z hz; simpa [bChebDeriv34Sum] using hz
    | cons hd' tl iht =>
      intro _ _ _ _ _ _ _ _ _ _ z hz
      exact (bAdd_ok_imp (iht _ _ _ _ _ _ _ _ _ _ _ hz)).1
  have hok_next : ∀ (l : List Ball48) (t0' t1' p0' p1' pp0' pp1' p30' p31' p40' p41' z : Ball48), l ≠ [] →
      (bChebDeriv34Sum b2x bc1 bc2 bc3 bc4 l t0' t1' p0' p1' pp0' pp1' p30' p31' p40' p41' z).ok = true →
      p1'.ok = true ∧ pp1'.ok = true ∧ p31'.ok = true ∧ p41'.ok = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ _ _ _ _ _ hne; exact absurd rfl hne
    | cons hd' tl iht =>
      intro t0' t1' p0' p1' pp0' pp1' p30' p31' p40' p41' z _ hz
      cases tl with
      | nil =>
        have h1 := hok_imp [] t1' b0 p1' b0 pp1' b0 p31' b0 p41' b0 _ hz
        have hcomb := (bMul_ok_imp (bAdd_ok_imp h1).2).2
        have hadd := bAdd_ok_imp hcomb
        have h12 := bAdd_ok_imp hadd.1
        have h34 := bAdd_ok_imp hadd.2
        exact ⟨(bMul_ok_imp h12.1).2, (bMul_ok_imp h12.2).2,
          (bMul_ok_imp h34.1).2, (bMul_ok_imp h34.2).2⟩
      | cons hd2 tl2 =>
        have h1 := iht t1' _ p1' _ pp1' _ p31' _ p41' _ _ (by simp) hz
        have hpm := bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp h1.1).1).2
        have hppm := bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp h1.2.1).1).2
        have hp3m := bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp h1.2.2.1).1).2
        have hp4m := bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp h1.2.2.2).1).2
        exact ⟨hpm.2, hppm.2, hp3m.2, hp4m.2⟩
  induction bTh generalizing rTh m t0 t1 p0 p1 pp0 pp1 p30 p31 p40 p41 acc racc with
  | nil =>
    cases hTh
    simpa [bChebDeriv34Sum] using hacc
  | cons th rest ih =>
    match rTh, hTh with
    | rhd :: rtl, List.Forall₂.cons hth htl =>
      unfold bChebDeriv34Sum at hok ⊢
      have hadd_ok : (bAdd acc (bMul th (bAdd (bAdd (bMul bc1 p1) (bMul bc2 pp1))
          (bAdd (bMul bc3 p31) (bMul bc4 p41))))).ok = true :=
        hok_imp rest _ _ _ _ _ _ _ _ _ _ _ hok
      have ha_imp := bAdd_ok_imp hadd_ok
      have hm_th := bMul_ok_imp ha_imp.2
      have hcomb := bAdd_ok_imp hm_th.2
      have h12 := bAdd_ok_imp hcomb.1
      have h34 := bAdd_ok_imp hcomb.2
      have hm1 := bMul_ok_imp h12.1
      have hm2 := bMul_ok_imp h12.2
      have hm3 := bMul_ok_imp h34.1
      have hm4 := bMul_ok_imp h34.2
      have hp1_c := hp1 hm1.2
      have hpp1_c := hpp1 hm2.2
      have hp31_c := hp31 hm3.2
      have hp41_c := hp41 hm4.2
      have hterm := bMul_sound hth
        (bAdd_sound
          (bAdd_sound (bMul_sound (hc1 hm1.1) hp1_c h12.1) (bMul_sound (hc2 hm2.1) hpp1_c h12.2) hcomb.1)
          (bAdd_sound (bMul_sound (hc3 hm3.1) hp31_c h34.1) (bMul_sound (hc4 hm4.1) hp41_c h34.2) hcomb.2)
          hm_th.2)
        ha_imp.2
      have hacc' := bAdd_sound hacc hterm hadd_ok
      cases rest with
      | nil =>
        cases htl
        simpa [bChebDeriv34Sum, add_assoc] using hacc'
      | cons hd2 tl2 =>
        match rtl, htl with
        | rhd2 :: rtl2, List.Forall₂.cons hhd2 htl2 =>
          have hnext := hok_next _ _ _ _ _ _ _ _ _ _ _ _ (by simp) hok
          have hp2_ok := hnext.1
          have hpp2_ok := hnext.2.1
          have hp32_ok := hnext.2.2.1
          have hp42_ok := hnext.2.2.2
          have hp2_imp := bSub_ok_imp hp2_ok
          have hpa := bAdd_ok_imp hp2_imp.1
          have ht1_ok : t1.ok = true := (bMul_ok_imp hpa.1).2
          have ht1_c := ht1 ht1_ok
          have ht2 : ∀ ht2_ok : (bSub (bMul b2x t1) t0).ok = true,
              (bSub (bMul b2x t1) t0).contains (chebT (m + 2) x) := fun ht2_ok => by
            have ht2_imp := bSub_ok_imp ht2_ok
            have hmt_imp := bMul_ok_imp ht2_imp.1
            change (bSub (bMul b2x t1) t0).contains (2 * x * chebT (m + 1) x - chebT m x)
            exact bSub_sound (bMul_sound (hx hmt_imp.1) ht1_c ht2_imp.1) (ht0 ht2_imp.2) ht2_ok
          have hp2 : (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0).contains (chebTp (m + 2) x) := by
            have hmp_imp := bMul_ok_imp hpa.2
            change (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0).contains
              (2 * chebT (m + 1) x + 2 * x * chebTp (m + 1) x - chebTp m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound b2_sound ht1_c hpa.1) (bMul_sound (hx hmp_imp.1) hp1_c hpa.2) hp2_imp.1)
              (hp0 hp2_imp.2) hp2_ok
          have hpp2_imp := bSub_ok_imp hpp2_ok
          have hppa := bAdd_ok_imp hpp2_imp.1
          have hpp2 : (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0).contains (chebTpp (m + 2) x) := by
            have hmpp_imp := bMul_ok_imp hppa.2
            change (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0).contains
              (4 * chebTp (m + 1) x + 2 * x * chebTpp (m + 1) x - chebTpp m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound b4_sound hp1_c hppa.1) (bMul_sound (hx hmpp_imp.1) hpp1_c hppa.2) hpp2_imp.1)
              (hpp0 hpp2_imp.2) hpp2_ok
          have hp32_imp := bSub_ok_imp hp32_ok
          have hp3a := bAdd_ok_imp hp32_imp.1
          have hp32 : (bSub (bAdd (bMul (bOfRatQ 6) pp1) (bMul b2x p31)) p30).contains (chebTp3 (m + 2) x) := by
            have hmp31 := bMul_ok_imp hp3a.1
            have hmp32 := bMul_ok_imp hp3a.2
            have h6 : (bOfRatQ 6).contains (6 : ℝ) := by simpa using bOfRatQ_sound hmp31.1
            change (bSub (bAdd (bMul (bOfRatQ 6) pp1) (bMul b2x p31)) p30).contains
              (6 * chebTpp (m + 1) x + 2 * x * chebTp3 (m + 1) x - chebTp3 m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound h6 hpp1_c hp3a.1) (bMul_sound (hx hmp32.1) hp31_c hp3a.2) hp32_imp.1)
              (hp30 hp32_imp.2) hp32_ok
          have hp42_imp := bSub_ok_imp hp42_ok
          have hp4a := bAdd_ok_imp hp42_imp.1
          have hp42 : (bSub (bAdd (bMul (bOfRatQ 8) p31) (bMul b2x p41)) p40).contains (chebTp4 (m + 2) x) := by
            have hmp41 := bMul_ok_imp hp4a.1
            have hmp42 := bMul_ok_imp hp4a.2
            have h8 : (bOfRatQ 8).contains (8 : ℝ) := by simpa using bOfRatQ_sound hmp41.1
            change (bSub (bAdd (bMul (bOfRatQ 8) p31) (bMul b2x p41)) p40).contains
              (8 * chebTp3 (m + 1) x + 2 * x * chebTp4 (m + 1) x - chebTp4 m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound h8 hp31_c hp4a.1) (bMul_sound (hx hmp42.1) hp41_c hp4a.2) hp42_imp.1)
              (hp40 hp42_imp.2) hp42_ok
          have hacc'_eq :
              (bAdd acc (bMul th (bAdd (bAdd (bMul bc1 p1) (bMul bc2 pp1))
                (bAdd (bMul bc3 p31) (bMul bc4 p41))))).contains
                (racc + rhd * (c1 * chebTp (m + 1) x + c2 * chebTpp (m + 1) x +
                  c3 * chebTp3 (m + 1) x + c4 * chebTp4 (m + 1) x)) := by
            simpa only [add_assoc] using hacc'
          have ih' := ih (rhd2 :: rtl2) (List.Forall₂.cons hhd2 htl2) (m + 1) t1 (bSub (bMul b2x t1) t0)
            p1 (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0)
            pp1 (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0)
            p31 (bSub (bAdd (bMul (bOfRatQ 6) pp1) (bMul b2x p31)) p30)
            p41 (bSub (bAdd (bMul (bOfRatQ 8) p31) (bMul b2x p41)) p40)
            (bAdd acc (bMul th (bAdd (bAdd (bMul bc1 p1) (bMul bc2 pp1))
              (bAdd (bMul bc3 p31) (bMul bc4 p41)))))
            (racc + rhd * (c1 * chebTp (m + 1) x + c2 * chebTpp (m + 1) x +
              c3 * chebTp3 (m + 1) x + c4 * chebTp4 (m + 1) x))
            (fun _ => ht1_c) ht2 (fun _ => hp1_c) (fun _ => hp2)
            (fun _ => hpp1_c) (fun _ => hpp2) (fun _ => hp31_c) (fun _ => hp32)
            (fun _ => hp41_c) (fun _ => hp42) hacc'_eq hok
          have hrange : (List.range (hd2 :: tl2).length.succ).map (· + (m + 1)) =
              (m + 1) :: (List.range (hd2 :: tl2).length).map (· + (m + 2)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
            congr 1
            apply List.map_congr_left
            intro k _
            simp only [Function.comp_apply, Nat.succ_eq_add_one]
            omega
          have hsum_eq :
              racc + rhd * (c1 * chebTp (m + 1) x + c2 * chebTpp (m + 1) x +
                c3 * chebTp3 (m + 1) x + c4 * chebTp4 (m + 1) x) +
                (((List.range (hd2 :: tl2).length).map (· + (m + 2))).zip (rhd2 :: rtl2) |>.map
                  (fun p => p.2 * (c1 * chebTp p.1 x + c2 * chebTpp p.1 x +
                    c3 * chebTp3 p.1 x + c4 * chebTp4 p.1 x))).sum =
              racc + (((List.range (hd2 :: tl2).length.succ).map (· + (m + 1))).zip (rhd :: rhd2 :: rtl2) |>.map
                (fun p => p.2 * (c1 * chebTp p.1 x + c2 * chebTpp p.1 x +
                  c3 * chebTp3 p.1 x + c4 * chebTp4 p.1 x))).sum := by
            rw [hrange, List.zip_cons_cons, List.map_cons, List.sum_cons]
            ring
          simpa only [List.length_cons, Nat.succ_eq_add_one] using hsum_eq ▸ ih'

lemma bListSum_ok_forall' : ∀ (l : List Ball48),
    (bListSum l).ok = true → ∀ x ∈ l, x.ok = true := by
  intro l h x hx
  have aux : ∀ (xs : List Ball48) (z : Ball48),
      (xs.foldl bAdd z).ok = true → ∀ y ∈ xs, y.ok = true := by
    intro xs
    induction xs with
    | nil => intro z _ y hy; cases hy
    | cons hd tl ih =>
      intro z hz y hy
      have himp : ∀ (ys : List Ball48) (w : Ball48), (ys.foldl bAdd w).ok = true → w.ok = true := by
        intro ys
        induction ys with
        | nil => intro w hw; exact hw
        | cons a as iha => intro w hw; exact (bAdd_ok_imp (iha (bAdd w a) hw)).1
      rcases List.mem_cons.mp hy with hy_eq | htl
      · subst hy_eq
        exact (bAdd_ok_imp (himp tl (bAdd z _) hz)).2
      · exact ih (bAdd z hd) hz y htl
  exact aux l b0 h x hx

lemma forall₂_drop' {α β : Type*} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => by simp [h]
  | _ + 1, [], [], h => by simp [h]
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons _ h => forall₂_drop' n h

lemma forall₂_take' {α β : Type*} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.take n) (l₂.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], _ => by simp
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons h₁ h₂ => List.Forall₂.cons h₁ (forall₂_take' n h₂)

lemma zip_range_shift_take' {α : Type*} (n k : Nat) (l : List α) :
    ((List.range n).map (· + k)).zip l =
      ((List.range (l.take n).length).map (· + k)).zip (l.take n) := by
  induction n generalizing k l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons hd tl =>
      have hr : ∀ m : Nat, (List.range (m + 1)).map (· + k) = k :: (List.range m).map (· + (k + 1)) := by
        intro m
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
        congr 1
        apply List.map_congr_left
        intro x _
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        omega
      simp only [List.take_succ_cons, List.length_cons, hr, List.zip_cons_cons]
      congr 1
      exact ih (k + 1) tl

def bEvalU3OfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bc : Ball48) : Ball48 :=
  let bc1m := bSub b1 bc
  let bcc := bMul bc bc1m
  let b1m2c := bSub b1 (bMul b2 bc)
  let b2x := bMul b2 b1m2c
  let pwSum := bListSum ((powers.zip bTh).map fun pt =>
    let bq := bOfDyadic pt.1
    bMul pt.2 (bMul (bMul bq (bMul (bSub bq b1) (bSub bq b2))) (bPowDyadicDiff bc pt.1 (3, 0))))
  let chTh := (bTh.drop powers.length).take mMax
  let chSum := bChebDeriv34Sum b2x (bOfRatQ 12) (bMul (bOfRatQ 12) b1m2c)
    (bNeg (bMul (bOfRatQ 8) bcc)) b0 chTh b1 b1m2c b0 b1 b0 b0 b0 b0 b0 b0 b0
  bAdd pwSum chSum

lemma bEvalU3OfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU3OfT2 powers mMax bTh bc).ok = true) :
    (bEvalU3OfT2 powers mMax bTh bc).contains
      (evalU3 (powers.map dyadicToRat) mMax rTh c) := by
  unfold bEvalU3OfT2 at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have hpw_fa : List.Forall₂ Ball48.contains
      ((powers.zip bTh).map fun pt =>
        let bq := bOfDyadic pt.1
        bMul pt.2 (bMul (bMul bq (bMul (bSub bq b1) (bSub bq b2))) (bPowDyadicDiff bc pt.1 (3, 0))))
      ((powers.zip rTh).map fun pt =>
        pt.2 * ((dyadicToRat pt.1 : ℝ) * ((dyadicToRat pt.1 : ℝ) - 1) *
          ((dyadicToRat pt.1 : ℝ) - 2) * c ^ ((dyadicToRat pt.1 : ℝ) - 3))) := by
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
        have hpok : (bMul b (bMul (bMul (bOfDyadic p) (bMul (bSub (bOfDyadic p) b1)
            (bSub (bOfDyadic p) b2))) (bPowDyadicDiff bc p (3, 0)))).ok = true :=
          hall _ (by simp)
        have hm := bMul_ok_imp hpok
        have hm1 := bMul_ok_imp hm.2
        have hm2 := bMul_ok_imp hm1.1
        have hm3 := bMul_ok_imp hm2.2
        have hs1 := bSub_ok_imp hm3.1
        have hs2 := bSub_ok_imp hm3.2
        have hq := bOfDyadic_sound p hm2.1
        have hq1 := bSub_sound (bOfDyadic_sound p hs1.1) b1_sound hm3.1
        have hq2 := bSub_sound (bOfDyadic_sound p hs2.1) b2_sound hm3.2
        have hp := bPowDyadicDiff_sound p (3, 0) hc hc_nn hm1.2
        have hres := bMul_sound hbr (bMul_sound (bMul_sound hq (bMul_sound hq1 hq2 hm2.2) hm1.1) hp hm.2) hpok
        have hdy3 : dyadicToReal (3, 0) = (3 : ℝ) := by unfold dyadicToReal; norm_num
        simpa [dyadicToRat_cast, hdy3, mul_assoc] using hres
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
  have hbc1 : (bOfRatQ 12).ok = true → (bOfRatQ 12).contains (12 : ℝ) := fun hx => by
    simpa using bOfRatQ_sound hx
  have hbc2 : (bMul (bOfRatQ 12) (bSub b1 (bMul b2 bc))).ok = true →
      (bMul (bOfRatQ 12) (bSub b1 (bMul b2 bc))).contains (12 * (1 - 2 * c)) := fun hx =>
    bMul_sound (hbc1 (bMul_ok_imp hx).1) (h1m2c (bMul_ok_imp hx).2) hx
  have hbc3 : (bNeg (bMul (bOfRatQ 8) (bMul bc (bSub b1 bc)))).ok = true →
      (bNeg (bMul (bOfRatQ 8) (bMul bc (bSub b1 bc)))).contains (-(8 * (c * (1 - c)))) := fun hx => by
    have hn := bNeg_ok_imp hx
    have hm := bMul_ok_imp hn
    have h8 : (bOfRatQ 8).contains (8 : ℝ) := by simpa using bOfRatQ_sound hm.1
    exact bNeg_sound (bMul_sound h8 (bMul_sound hc (bSub_sound b1_sound hc (bMul_ok_imp hm.2).2) hm.2) hn) hx
  have hch := bChebDeriv34Sum_sound hb2x hbc1 hbc2 hbc3 (fun _ => b0_sound)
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
        (fun p => p.2 * (12 * chebTp p.1 (1 - 2 * c) +
          12 * (1 - 2 * c) * chebTpp p.1 (1 - 2 * c) +
          -(8 * (c * (1 - c))) * chebTp3 p.1 (1 - 2 * c) +
          0 * chebTp4 p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
        (fun p => p.2 * (12 * chebTp p.1 (1 - 2 * c) +
          12 * (1 - 2 * c) * chebTpp p.1 (1 - 2 * c) -
          8 * (c * (1 - c)) * chebTp3 p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take' mMax 1]
    simp only [zero_add, zero_mul, add_zero]
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [hch_eq] at hch
  have hpw_eq :
      ((powers.zip rTh).map fun pt =>
        pt.2 * ((dyadicToRat pt.1 : ℝ) * ((dyadicToRat pt.1 : ℝ) - 1) *
          ((dyadicToRat pt.1 : ℝ) - 2) * c ^ ((dyadicToRat pt.1 : ℝ) - 3))).sum =
      (((powers.map dyadicToRat).zip rTh).map fun p =>
        p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * ((p.1 : ℝ) - 2) * c ^ ((p.1 : ℝ) - 3))).sum := by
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

end EvalU3

/-! ### 3. 1D Gap Analysis & `eval1D_sound` (`hU_1d` on `(0, 1) \ {1/2}`) -/

section Eval1D

/-- 1D gap function `g(c) = (U c + U (1 - c) - 1) - (√c + √(1 - c) - √2 + (2 hRho ρ - 1))`. -/
noncomputable def gap1D (U : ℝ → ℝ) (ρ c : ℝ) : ℝ :=
  U c + U (1 - c) - Real.sqrt c - Real.sqrt (1 - c) + Real.sqrt 2 - 2 * hRho ρ

lemma gap1D_eq_sub (U : ℝ → ℝ) (ρ c : ℝ) :
    gap1D U ρ c =
      (U c + U (1 - c) - 1) - (Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho ρ - 1)) := by
  unfold gap1D; ring

lemma gap1D_symm (U : ℝ → ℝ) (ρ c : ℝ) :
    gap1D U ρ (1 - c) = gap1D U ρ c := by
  unfold gap1D
  have h1 : 1 - (1 - c) = c := by ring
  rw [h1]
  ring

lemma gap1D_half (B : MidRhoBasis) (ρ : ℝ) :
    gap1D (evalUBasis B ρ) ρ (1 / 2) = 0 := by
  unfold gap1D
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, evalUBasis_half]
  have hsq : Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
    have h2 : (2 * Real.sqrt (1 / 2 : ℝ)) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn1 : 0 ≤ 2 * Real.sqrt (1 / 2 : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith
  linarith

noncomputable def gap1D' (B : MidRhoBasis) (ρ c : ℝ) : ℝ :=
  evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c -
    evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - c) -
    1 / (2 * Real.sqrt c) +
    1 / (2 * Real.sqrt (1 - c))

noncomputable def gap1D'' (B : MidRhoBasis) (ρ c : ℝ) : ℝ :=
  evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c +
    evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - c) +
    (1 / 4) * (1 / (c * Real.sqrt c) + 1 / ((1 - c) * Real.sqrt (1 - c)))

lemma gap1D'_half (B : MidRhoBasis) (ρ : ℝ) :
    gap1D' B ρ (1 / 2) = 0 := by
  unfold gap1D'
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf]
  ring

private lemma hasDerivAt_inv_two_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => 1 / (2 * Real.sqrt y)) (-(1 / (4 * (x * Real.sqrt x)))) x := by
  have hsq := Real.hasDerivAt_sqrt hx.ne'
  have h2sq : HasDerivAt (fun y => 2 * Real.sqrt y) (1 / Real.sqrt x) x := by
    convert hsq.const_mul 2 using 1
    field_simp [Real.sqrt_ne_zero'.mpr hx]
  have hne : 2 * Real.sqrt x ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr hx)
  have hinv := h2sq.inv hne
  have hfun : (fun y => 2 * Real.sqrt y)⁻¹ = (fun y => 1 / (2 * Real.sqrt y)) := by
    ext y; simp [one_div]
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  field_simp [Real.sqrt_ne_zero'.mpr hx, hx.ne']
  rw [Real.sq_sqrt hx.le]
  ring

lemma hasDerivAt_gap1D (B : MidRhoBasis) (ρ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ c) c := by
  have h1mc : 0 < 1 - c := by linarith
  have hUc := hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc0
  have h1m_lin : HasDerivAt (fun y : ℝ => 1 - y) (-1) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c)
  have hU1mc := (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) h1mc).comp c h1m_lin
  have hsc := Real.hasDerivAt_sqrt hc0.ne'
  have hs1mc := (Real.hasDerivAt_sqrt h1mc.ne').comp c h1m_lin
  have hcomb := (((hUc.fun_add hU1mc).fun_sub hsc).fun_sub hs1mc).fun_add
    (hasDerivAt_const c (Real.sqrt 2 - 2 * hRho ρ))
  have hd : (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c +
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - c) * -1 -
      1 / (2 * Real.sqrt c) - 1 / (2 * Real.sqrt (1 - c)) * -1 + 0) = gap1D' B ρ c := by
    unfold gap1D'; ring
  convert hcomb.congr_deriv hd using 1
  ext y; unfold gap1D evalUBasis; dsimp [Function.comp_def]; ring

lemma hasDerivAt_gap1D' (B : MidRhoBasis) (ρ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (gap1D' B ρ) (gap1D'' B ρ c) c := by
  have h1mc : 0 < 1 - c := by linarith
  have hUc := hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc0
  have h1m_lin : HasDerivAt (fun y : ℝ => 1 - y) (-1) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c)
  have hU1mc := (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) h1mc).comp c h1m_lin
  have hsc := hasDerivAt_inv_two_sqrt hc0
  have hs1mc := (hasDerivAt_inv_two_sqrt h1mc).comp c h1m_lin
  have hcomb := ((hUc.fun_sub hU1mc).fun_sub hsc).fun_add hs1mc
  have hd : (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c -
      evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - c) * -1 -
      -(1 / (4 * (c * Real.sqrt c))) +
      -(1 / (4 * ((1 - c) * Real.sqrt (1 - c)))) * -1) = gap1D'' B ρ c := by
    unfold gap1D''
    field_simp [hc0.ne', h1mc.ne', Real.sqrt_ne_zero'.mpr hc0, Real.sqrt_ne_zero'.mpr h1mc]
    ring
  convert hcomb.congr_deriv hd using 1
  ext y; unfold gap1D'; dsimp [Function.comp_def]

noncomputable def gap1D''' (B : MidRhoBasis) (ρ c : ℝ) : ℝ :=
  evalU3 B.powersQ B.mMax (B.thetaAt ρ) c -
    evalU3 B.powersQ B.mMax (B.thetaAt ρ) (1 - c) -
    (3 / 8) * (1 / ((c * c) * Real.sqrt c) - 1 / (((1 - c) * (1 - c)) * Real.sqrt (1 - c)))

private lemma hasDerivAt_inv_x_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => 1 / (y * Real.sqrt y)) (-(3 / 2) / ((x * x) * Real.sqrt x)) x := by
  have hsq := Real.hasDerivAt_sqrt hx.ne'
  have hprod := (hasDerivAt_id' x).fun_mul hsq
  have hne : x * Real.sqrt x ≠ 0 := mul_ne_zero hx.ne' (Real.sqrt_ne_zero'.mpr hx)
  have hinv := hprod.inv hne
  have hfun : (fun y => y * Real.sqrt y)⁻¹ = (fun y => 1 / (y * Real.sqrt y)) := by
    ext y; simp [one_div]
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  field_simp [Real.sqrt_ne_zero'.mpr hx, hx.ne']
  rw [Real.sq_sqrt hx.le]
  ring

lemma hasDerivAt_gap1D'' (B : MidRhoBasis) (ρ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (gap1D'' B ρ) (gap1D''' B ρ c) c := by
  have h1mc : 0 < 1 - c := by linarith
  have hUc := hasDerivAt_evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc0
  have h1m_lin : HasDerivAt (fun y : ℝ => 1 - y) (-1) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c)
  have hU1mc := (hasDerivAt_evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) h1mc).comp c h1m_lin
  have hsc := hasDerivAt_inv_x_sqrt hc0
  have hs1mc := (hasDerivAt_inv_x_sqrt h1mc).comp c h1m_lin
  have hsqrtTerm := (hsc.fun_add hs1mc).const_mul (1 / 4 : ℝ)
  have hcomb := (hUc.fun_add hU1mc).fun_add hsqrtTerm
  have hd : (evalU3 B.powersQ B.mMax (B.thetaAt ρ) c +
      evalU3 B.powersQ B.mMax (B.thetaAt ρ) (1 - c) * -1 +
      (1 / 4 : ℝ) * (-(3 / 2) / ((c * c) * Real.sqrt c) +
        -(3 / 2) / (((1 - c) * (1 - c)) * Real.sqrt (1 - c)) * -1)) = gap1D''' B ρ c := by
    unfold gap1D'''; ring
  convert hcomb.congr_deriv hd using 1
  ext y; unfold gap1D''; dsimp [Function.comp_def]

/-- Direct `Ball48` predicate for `gap1D (evalUBasis B ρ) ρ c > 0` (safe at `c = 0`). -/
def eval1DDirectPred (B : MidRhoBasis) (bc bρ : Ball48) : Bool :=
  let bc' := bClamp01 bc
  let b1mc := bClamp01 (bSub b1 bc')
  let bTh := B.bThetaOfBall bρ
  if !(bTh.all (·.ok)) then false
  else
    let bH := bHRho bρ
    let bt2 := bEvalUT2 B.powers B.mMax bTh bH
    let buC := bEvalUOfT2 B.powers B.mMax bTh bt2 bc'
    let bu1mC := bEvalUOfT2 B.powers B.mMax bTh bt2 b1mc
    let sC := bSqrt bc'
    let s1mC := bSqrt b1mc
    let rhs := bAdd (bSub (bAdd sC s1mC) (bSqrt b2)) (bSub (bMul b2 bH) b1)
    let lhs := bSub (bAdd buC bu1mC) b1
    bIsPos (bSub lhs rhs)

/-- Centered-form MVT `Ball48` predicate for `gap1D (evalUBasis B ρ) ρ c > 0` on interior boxes,
    falling back to `eval1DDirectPred` if `c = 0` or `c = 1` touches the boundary. -/
def eval1DFastPred (B : MidRhoBasis) (bc bρ : Ball48) : Bool :=
  let bc' := bClamp01 bc
  let b1mc := bClamp01 (bSub b1 bc')
  if !(bIsPos bc' && bIsPos b1mc) then eval1DDirectPred B bc bρ
  else
    let bTh := B.bThetaOfBall bρ
    if !(bTh.all (·.ok)) then false
    else
      let bH := bHRho bρ
      let bt2 := bEvalUT2 B.powers B.mMax bTh bH
      let buC := bEvalUMVTOfT2 B.powers B.mMax bTh bt2 (bCenter bc') (bDelta bc') bc'
      let bu1mC := bEvalUMVTOfT2 B.powers B.mMax bTh bt2 (bCenter b1mc) (bDelta b1mc) b1mc
      let sC := bSqrt bc'
      let s1mC := bSqrt b1mc
      let rhs := bAdd (bSub (bAdd sC s1mC) (bSqrt b2)) (bSub (bMul b2 bH) b1)
      let lhs := bSub (bAdd buC bu1mC) b1
      let gapBall := bSub lhs rhs
      if bIsPos gapBall then true else eval1DDirectPred B bc bρ

/-- Second-derivative `f2` predicate `gap1D'' B ρ c > 0` on `[cCut, 1/2] × [ρLo, ρHi]`. -/
def eval1DF2Pred (B : MidRhoBasis) (bc bρ : Ball48) : Bool :=
  let bc' := bClamp01 bc
  let b1mc := bClamp01 (bSub b1 bc')
  if !(bIsPos bc' && bIsPos b1mc) then false
  else
    let bTh := B.bThetaOfBall bρ
    if !(bTh.all (·.ok)) then false
    else
      let bH := bHRho bρ
      let bt2 := bEvalUT2 B.powers B.mMax bTh bH
      let bu2C := bEvalU''OfT2 B.powers B.mMax bTh bt2 bc'
      let bu2_1mC := bEvalU''OfT2 B.powers B.mMax bTh bt2 b1mc
      let bs1 := bDiv b1 (bMul bc' (bSqrt bc'))
      let bs2 := bDiv b1 (bMul b1mc (bSqrt b1mc))
      let bsqrtTerm := bMul b1_4 (bAdd bs1 bs2)
      bIsPos (bAdd (bAdd bu2C bu2_1mC) bsqrtTerm)

private lemma eval1DDirectPred_sound
    (B : MidRhoBasis) {bc bρ : Ball48} {c ρ : ℝ}
    (hc : bc.contains c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hok : eval1DDirectPred B bc bρ = true) :
    0 < gap1D (evalUBasis B ρ) ρ c := by
  unfold eval1DDirectPred at hok
  dsimp only at hok
  set bc' := bClamp01 bc
  set b1mc := bClamp01 (bSub b1 bc')
  set bTh := B.bThetaOfBall bρ
  cases hth_ok : bTh.all (·.ok)
  · simp [hth_ok] at hok
  · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hgap_ok := bIsPos_ok_imp hok
    have hsub := bSub_ok_imp hgap_ok
    have hlhs_ok := hsub.1
    have hrhs_ok := hsub.2
    have hadd_u_ok := (bSub_ok_imp hlhs_ok).1
    have hbu_pair := bAdd_ok_imp hadd_u_ok
    have hbuC_ok := hbu_pair.1
    have hbu1m_ok := hbu_pair.2
    have hrhs_pair := bAdd_ok_imp hrhs_ok
    have hsub_s := bSub_ok_imp hrhs_pair.1
    have hadd_s := bAdd_ok_imp hsub_s.1
    have hsub_h := bSub_ok_imp hrhs_pair.2
    have hmul_2h := bMul_ok_imp hsub_h.1
    have hbH_ok : (bHRho bρ).ok = true := hmul_2h.2
    have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho bρ)).ok = true := by
      dsimp [bEvalUOfT2] at hbuC_ok
      exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hbuC_ok).1).2).1
    have hTh := bThetaOfBall_sound B hρ hth_ok
    have hH := bHRho_sound hρ hρ1 hbH_ok
    have ht2 := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
    have hbc' := bClamp01_sound hc hc0 hc1
    have h1mc_sub_ok : (bSub b1 bc').ok = true :=
      bClamp01_ok_imp (bSqrt_ok_imp hadd_s.2)
    have hb1mc := bClamp01_sound (bSub_sound b1_sound hbc' h1mc_sub_ok) (by linarith) (by linarith)
    have hbuC := bEvalUOfT2_sound B.powers B.mMax hTh ht2 hbc' hc0 hbuC_ok
    have hbu1m := bEvalUOfT2_sound B.powers B.mMax hTh ht2 hb1mc (by linarith) hbu1m_ok
    have hsC := (bSqrt_sound hbc' hadd_s.1).2
    have hs1m := (bSqrt_sound hb1mc hadd_s.2).2
    have hs2 := (bSqrt_sound b2_sound hsub_s.2).2
    have hlhs := bSub_sound (bAdd_sound hbuC hbu1m hadd_u_ok) b1_sound hlhs_ok
    have hrhs := bAdd_sound
      (bSub_sound (bAdd_sound hsC hs1m hsub_s.1) hs2 hrhs_pair.1)
      (bSub_sound (bMul_sound b2_sound hH hsub_h.1) b1_sound hrhs_pair.2) hrhs_ok
    have hpos := bIsPos_sound hok (bSub_sound hlhs hrhs hgap_ok)
    rw [gap1D_eq_sub]
    exact hpos

private lemma eval1DFastPred_sound
    (B : MidRhoBasis) {bc bρ : Ball48} {c ρ : ℝ}
    (hc : bc.contains c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hok : eval1DFastPred B bc bρ = true) :
    0 < gap1D (evalUBasis B ρ) ρ c := by
  unfold eval1DFastPred at hok
  dsimp only at hok
  set bc' := bClamp01 bc
  set b1mc := bClamp01 (bSub b1 bc')
  cases hpos_ends : (bIsPos bc' && bIsPos b1mc)
  · simp only [hpos_ends, Bool.not_false, ↓reduceIte] at hok
    exact eval1DDirectPred_sound B hc hc0 hc1 hρ hρ1 hok
  · simp only [hpos_ends, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hends := (Bool.and_eq_true _ _).mp hpos_ends
    set bTh := B.bThetaOfBall bρ
    cases hth_ok : bTh.all (·.ok)
    · simp [hth_ok] at hok
    · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      split_ifs at hok with hgap_pos
      · have hgap_ok := bIsPos_ok_imp hgap_pos
        have hsub := bSub_ok_imp hgap_ok
        have hlhs_ok := hsub.1
        have hrhs_ok := hsub.2
        have hadd_u_ok := (bSub_ok_imp hlhs_ok).1
        have hbu_pair := bAdd_ok_imp hadd_u_ok
        have hbuC_ok := hbu_pair.1
        have hbu1m_ok := hbu_pair.2
        have hrhs_pair := bAdd_ok_imp hrhs_ok
        have hsub_s := bSub_ok_imp hrhs_pair.1
        have hadd_s := bAdd_ok_imp hsub_s.1
        have hsub_h := bSub_ok_imp hrhs_pair.2
        have hmul_2h := bMul_ok_imp hsub_h.1
        have hbH_ok : (bHRho bρ).ok = true := hmul_2h.2
        have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho bρ)).ok = true := by
          dsimp [bEvalUMVTOfT2, bEvalUOfT2] at hbuC_ok
          exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp (bAdd_ok_imp hbuC_ok).1).1).2).1
        have hTh := bThetaOfBall_sound B hρ hth_ok
        have hH := bHRho_sound hρ hρ1 hbH_ok
        have ht2 := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
        have hbc' := bClamp01_sound hc hc0 hc1
        have hbc'_ok := bIsPos_ok_imp hends.1
        have hb1mc_ok := bIsPos_ok_imp hends.2
        have h1mc_sub_ok : (bSub b1 bc').ok = true := bClamp01_ok_imp hb1mc_ok
        have hb1mc := bClamp01_sound (bSub_sound b1_sound hbc' h1mc_sub_ok) (by linarith) (by linarith)
        have hbuC := bEvalUMVTOfT2_sound B.powers B.mMax hTh ht2
          (bCenter_contains hbc'_ok) (ballLoR_contains hbc'_ok) (ballHiR_contains hbc'_ok)
          (bDelta_contains hbc') (ballLoR_pos_of_bIsPos hends.1)
          (ballLoR_le_center_le_ballHiR bc') (ballLoR_le_and_le_ballHiR hbc') hbuC_ok
        have hbu1m := bEvalUMVTOfT2_sound B.powers B.mMax hTh ht2
          (bCenter_contains hb1mc_ok) (ballLoR_contains hb1mc_ok) (ballHiR_contains hb1mc_ok)
          (bDelta_contains hb1mc) (ballLoR_pos_of_bIsPos hends.2)
          (ballLoR_le_center_le_ballHiR b1mc) (ballLoR_le_and_le_ballHiR hb1mc) hbu1m_ok
        have hsC := (bSqrt_sound hbc' hadd_s.1).2
        have hs1m := (bSqrt_sound hb1mc hadd_s.2).2
        have hs2 := (bSqrt_sound b2_sound hsub_s.2).2
        have hlhs := bSub_sound (bAdd_sound hbuC hbu1m hadd_u_ok) b1_sound hlhs_ok
        have hrhs := bAdd_sound
          (bSub_sound (bAdd_sound hsC hs1m hsub_s.1) hs2 hrhs_pair.1)
          (bSub_sound (bMul_sound b2_sound hH hsub_h.1) b1_sound hrhs_pair.2) hrhs_ok
        have hpos := bIsPos_sound hgap_pos (bSub_sound hlhs hrhs hgap_ok)
        rw [gap1D_eq_sub]
        exact hpos
      · exact eval1DDirectPred_sound B hc hc0 hc1 hρ hρ1 hok

private lemma eval1DF2Pred_sound
    (B : MidRhoBasis) {bc bρ : Ball48} {c ρ : ℝ}
    (hc : bc.contains c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hok : eval1DF2Pred B bc bρ = true) :
    0 < gap1D'' B ρ c := by
  unfold eval1DF2Pred at hok
  dsimp only at hok
  set bc' := bClamp01 bc
  set b1mc := bClamp01 (bSub b1 bc')
  cases hpos_ends : (bIsPos bc' && bIsPos b1mc)
  · simp [hpos_ends] at hok
  · simp only [hpos_ends, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hends := (Bool.and_eq_true _ _).mp hpos_ends
    set bTh := B.bThetaOfBall bρ
    cases hth_ok : bTh.all (·.ok)
    · simp [hth_ok] at hok
    · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hres_ok := bIsPos_ok_imp hok
      have ha_top := bAdd_ok_imp hres_ok
      have ha_u2 := bAdd_ok_imp ha_top.1
      have hm_sq := bMul_ok_imp ha_top.2
      have ha_sq := bAdd_ok_imp hm_sq.2
      have hd1 := bDiv_ok_imp ha_sq.1
      have hd2 := bDiv_ok_imp ha_sq.2
      have hm1 := bMul_ok_imp hd1.2
      have hm2 := bMul_ok_imp hd2.2
      have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho bρ)).ok = true := by
        dsimp [bEvalU''OfT2] at ha_u2
        exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp ha_u2.1).1).1).2
      have hbH_ok : (bHRho bρ).ok = true := bEvalUT2_ok_imp_bH hbt2_ok
      have hTh := bThetaOfBall_sound B hρ hth_ok
      have hH := bHRho_sound hρ hρ1 hbH_ok
      have ht2 := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
      have hbc' := bClamp01_sound hc hc0 hc1
      have hb1mc_ok := bIsPos_ok_imp hends.2
      have h1mc_sub_ok : (bSub b1 bc').ok = true := bClamp01_ok_imp hb1mc_ok
      have hb1mc := bClamp01_sound (bSub_sound b1_sound hbc' h1mc_sub_ok) (by linarith) (by linarith)
      have hc_pos : 0 < c := bIsPos_sound hends.1 hbc'
      have h1mc_pos : 0 < 1 - c := bIsPos_sound hends.2 hb1mc
      have hu2C := bEvalU''OfT2_sound B.powers B.mMax hTh ht2 hbc' hc0 ha_u2.1
      have hu2_1m := bEvalU''OfT2_sound B.powers B.mMax hTh ht2 hb1mc (by linarith) ha_u2.2
      have hsq1 := (bSqrt_sound hbc' hm1.2).2
      have hsq2 := (bSqrt_sound hb1mc hm2.2).2
      have hbs1 := (bDiv_sound b1_sound (bMul_sound hbc' hsq1 hd1.2) ha_sq.1).2
      have hbs2 := (bDiv_sound b1_sound (bMul_sound hb1mc hsq2 hd2.2) ha_sq.2).2
      have hsqrtTerm := bMul_sound b1_4_sound (bAdd_sound hbs1 hbs2 hm_sq.2) ha_top.2
      have hpos := bIsPos_sound hok (bAdd_sound (bAdd_sound hu2C hu2_1m ha_top.1) hsqrtTerm hres_ok)
      exact hpos

/-- Complete 1D certificate check on `[0, cCut] × [ρLo, ρHi]` and `[cCut, 1/2] × [ρLo, ρHi]`. -/
def eval1D_ok (B : MidRhoBasis) (rBox : RatInterval) (cCut : ℚ)
    (tree1 tree2 : SplitTree2DFast) : Bool :=
  decide (0 < cCut ∧ cCut < 1 / 2) &&
    verifySplitTree2DFast (eval1DDirectPred B) (eval1DFastPred B)
      0 1 cCut.num cCut.den rBox.loN rBox.loD rBox.hiN rBox.hiD tree1 &&
    verifySplitTree2DFast (eval1DF2Pred B) (eval1DF2Pred B)
      cCut.num cCut.den 1 2 rBox.loN rBox.loD rBox.hiN rBox.hiD tree2

/-- Full 1D soundness (`hU_1d`) across all `c ∈ (0, 1), c ≠ 1/2` and `ρ ∈ rBox`. -/
theorem eval1D_sound
    (B : MidRhoBasis) (rBox : RatInterval) (cCut : ℚ)
    (tree1 tree2 : SplitTree2DFast)
    (hok : eval1D_ok B rBox cCut tree1 tree2 = true)
    {ρ : ℝ} (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc_half : c ≠ 1 / 2) :
    Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho ρ - 1) <
      evalUBasis B ρ c + evalUBasis B ρ (1 - c) - 1 := by
  unfold eval1D_ok at hok
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hcut_rat := of_decide_eq_true hp1.1
  have hcCut_pos : (0 : ℝ) < (cCut : ℝ) := by exact_mod_cast hcut_rat.1
  have hcCut_lt : (cCut : ℝ) < 1 / 2 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hcut_rat.2
  have hcCut_eq : (cCut.num : ℝ) / (cCut.den : ℝ) = (cCut : ℝ) := (Rat.cast_def cCut).symm
  have htree1 : ∀ x y : ℝ,
      (0 : ℝ) ≤ x → x ≤ (cCut : ℝ) →
      rBox.mem y → |y| ≤ 1 →
      0 < gap1D (evalUBasis B y) y x := by
    have hsound := verifySplitTree2DFast_sound (eval1DDirectPred B) (eval1DFastPred B)
      (fun x y => 0 ≤ x → x ≤ 1 → |y| ≤ 1 → 0 < gap1D (evalUBasis B y) y x)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DDirectPred_sound B hbx hx0 hx1 hby hy1 hp)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DFastPred_sound B hbx hx0 hx1 hby hy1 hp)
      0 1 cCut.num cCut.den rBox.loN rBox.loD rBox.hiN rBox.hiD tree1 hp1.2
    intro x y hx0 hxcut hy hy1
    have hx0' : ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) ≤ x := by norm_num; exact hx0
    have hxcut' : x ≤ (cCut.num : ℝ) / (cCut.den : ℝ) := by rw [hcCut_eq]; exact hxcut
    exact hsound x y hx0' hxcut' hy.1 hy.2 hx0 (le_trans hxcut hcCut_lt.le |>.trans (by norm_num)) hy1
  have htree2 : ∀ x y : ℝ,
      (cCut : ℝ) ≤ x → x ≤ 1 / 2 →
      rBox.mem y → |y| ≤ 1 →
      0 < gap1D'' B y x := by
    have hsound := verifySplitTree2DFast_sound (eval1DF2Pred B) (eval1DF2Pred B)
      (fun x y => 0 ≤ x → x ≤ 1 → |y| ≤ 1 → 0 < gap1D'' B y x)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DF2Pred_sound B hbx hx0 hx1 hby hy1 hp)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DF2Pred_sound B hbx hx0 hx1 hby hy1 hp)
      cCut.num cCut.den 1 2 rBox.loN rBox.loD rBox.hiN rBox.hiD tree2 hp2.2
    intro x y hxcut hx_half hy hy1
    have hxcut' : (cCut.num : ℝ) / (cCut.den : ℝ) ≤ x := by rw [hcCut_eq]; exact hxcut
    have hx_half' : x ≤ ((1 : Int) : ℝ) / ((2 : Nat) : ℝ) := by norm_num; exact hx_half
    exact hsound x y hxcut' hx_half' hy.1 hy.2 (le_trans hcCut_pos.le hxcut) (le_trans hx_half (by norm_num)) hy1
  have hgap_left : ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < gap1D (evalUBasis B ρ) ρ x := by
    intro x hx0 hx_half
    rcases le_or_gt x (cCut : ℝ) with hx_le | hx_gt
    · exact htree1 x ρ hx0.le hx_le hρ_mem hρ_abs
    · -- On `[cCut, 1/2)`, `gap1D'' > 0` on `[cCut, 1/2]` + `gap1D' (1/2) = 0` + `gap1D (1/2) = 0`
      have hderiv'_neg : ∀ z : ℝ, (cCut : ℝ) ≤ z → z < 1 / 2 → gap1D' B ρ z < 0 := by
        intro z hz_lo hz_hi
        have hcont : ContinuousOn (gap1D' B ρ) (Set.Icc z (1 / 2)) := fun w hw =>
          (hasDerivAt_gap1D' B ρ (lt_of_lt_of_le (lt_of_lt_of_le hcCut_pos hz_lo) hw.1)
            (lt_of_le_of_lt hw.2 (by norm_num))).continuousAt.continuousWithinAt
        have hderiv : ∀ w ∈ Set.Ioo z (1 / 2), HasDerivAt (gap1D' B ρ) (gap1D'' B ρ w) w := fun w hw =>
          hasDerivAt_gap1D' B ρ (lt_of_lt_of_le (lt_of_lt_of_le hcCut_pos hz_lo) hw.1.le)
            (lt_trans hw.2 (by norm_num))
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gap1D' B ρ) (gap1D'' B ρ) hz_hi hcont hderiv
        have hpos_d2 : 0 < gap1D'' B ρ ξ :=
          htree2 ξ ρ (le_trans hz_lo hξ.1.le) hξ.2.le hρ_mem hρ_abs
        have hden : 0 < (1 / 2 : ℝ) - z := sub_pos.mpr hz_hi
        rw [gap1D'_half] at hslope
        have hneg : 0 - gap1D' B ρ z = gap1D'' B ρ ξ * ((1 / 2 : ℝ) - z) := by
          rw [hslope, div_mul_cancel₀ _ hden.ne']
        nlinarith
      have hcont : ContinuousOn (gap1D (evalUBasis B ρ) ρ) (Set.Icc x (1 / 2)) := fun w hw =>
        (hasDerivAt_gap1D B ρ (lt_of_lt_of_le hx0 hw.1)
          (lt_of_le_of_lt hw.2 (by norm_num))).continuousAt.continuousWithinAt
      have hderiv : ∀ w ∈ Set.Ioo x (1 / 2),
          HasDerivAt (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ w) w := fun w hw =>
        hasDerivAt_gap1D B ρ (lt_trans hx0 hw.1) (lt_trans hw.2 (by norm_num))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ) hx_half hcont hderiv
      have hneg_d1 : gap1D' B ρ ξ < 0 := hderiv'_neg ξ (le_trans hx_gt.le hξ.1.le) hξ.2
      have hden : 0 < (1 / 2 : ℝ) - x := sub_pos.mpr hx_half
      rw [gap1D_half] at hslope
      have heq : 0 - gap1D (evalUBasis B ρ) ρ x = gap1D' B ρ ξ * ((1 / 2 : ℝ) - x) := by
        rw [hslope, div_mul_cancel₀ _ hden.ne']
      nlinarith
  have hgap_c : 0 < gap1D (evalUBasis B ρ) ρ c := by
    rcases lt_or_gt_of_ne hc_half with hlt | hgt
    · exact hgap_left c hc0 hlt
    · rw [← gap1D_symm]
      exact hgap_left (1 - c) (by linarith) (by linarith)
  rw [gap1D_eq_sub] at hgap_c
  linarith

/-- Box-list check for `gap1D > 0` (alternative to `SplitTree2DFast` for `1d_leaf_boxes`). -/
def eval1DBoxes_ok (B : MidRhoBasis) (boxes : List (RatInterval × RatInterval)) : Bool :=
  boxes.all fun br =>
    let bc := br.1.toBall
    let bρ := br.2.toBall
    bc.ok && bρ.ok && eval1DFastPred B bc bρ

lemma eval1DBox_sound
    (B : MidRhoBasis) (cBox rBox : RatInterval)
    (hok : (cBox.toBall.ok && rBox.toBall.ok && eval1DFastPred B cBox.toBall rBox.toBall) = true)
    {c ρ : ℝ} (hc_mem : cBox.mem c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1) :
    0 < gap1D (evalUBasis B ρ) ρ c := by
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  exact eval1DFastPred_sound B (cBox.toBall_sound hc_mem hp1.1) hc0 hc1
    (rBox.toBall_sound hρ_mem hp1.2) hρ_abs hp2.2

/-! ### 4. Combined 1D MVT + `ρ`-Endpoint Predicate (`eval1DCombinedMVTPred`) -/

private def bEndLo (b : Ball48) : Ball48 :=
  { mid := Nat.sub b.mid b.rad, rad := 0, ok := b.ok && Nat.ble b.rad b.mid }

private def bEndHi (b : Ball48) : Ball48 :=
  { mid := Nat.add b.mid b.rad, rad := 0, ok := b.ok }

private lemma bEndLo_ok_imp {b : Ball48} (h : (bEndLo b).ok = true) :
    b.ok = true ∧ b.rad ≤ b.mid := by
  unfold bEndLo at h
  dsimp only at h
  have hp := (Bool.and_eq_true _ _).mp h
  exact ⟨hp.1, Nat.ble_eq.mp hp.2⟩

private lemma bEndLo_contains {b : Ball48} (h : (bEndLo b).ok = true) :
    (bEndLo b).contains (ballLoR b) := by
  obtain ⟨hb_ok, hle⟩ := bEndLo_ok_imp h
  rw [Ball48.contains_iff_scaled]
  dsimp [bEndLo, ballLoR]
  rw [Nat.cast_sub hle, div_mul_cancel₀ _ s48_ne_zero]
  exact ⟨h, by push_cast; linarith, by push_cast; linarith⟩

private lemma bEndHi_ok_imp {b : Ball48} (h : (bEndHi b).ok = true) : b.ok = true := by
  simpa [bEndHi] using h

private lemma bEndHi_contains {b : Ball48} (h : (bEndHi b).ok = true) :
    (bEndHi b).contains (ballHiR b) := by
  rw [Ball48.contains_iff_scaled]
  dsimp [bEndHi, ballHiR]
  rw [div_mul_cancel₀ _ s48_ne_zero]
  exact ⟨h, by push_cast; linarith, by push_cast; linarith⟩

/-- Tail-recursive Chebyshev sag sum `acc + ∑ |d_j * ψ_j(c)|` for quadratic `ρ`-interpolation. -/
private def bChebQuadSagSum (b2x b2x1m bcc b8cc : Ball48) :
    List Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48
  | [], _t0, _t1, _u0, _u1, _z0, _z1, acc => acc
  | bd :: rest, t0, t1, u0, u1, z0, z1, acc =>
    let phiC := bMul bcc t1
    let phi1mC := bMul bcc u1
    let phiHalf := bMul b1_4 z1
    let psi := bSub (bAdd phiC phi1mC) (bMul b8cc phiHalf)
    let term := bAbsMax (bMul bd psi)
    let t2 := bSub (bMul b2x t1) t0
    let u2 := bSub (bMul b2x1m u1) u0
    let z2 := bNeg z0
    bChebQuadSagSum b2x b2x1m bcc b8cc rest t1 t2 u1 u2 z1 z2 (bAdd acc term)

private def eval1DBgMid (B : MidRhoBasis) (bThLo bThHi : List Ball48)
    (bLo bHi bcMid b1mcMid : Ball48) : Ball48 :=
  let bHLo := bHRho bLo
  let bt2Lo := bEvalUT2 B.powers B.mMax bThLo bHLo
  let buLoC := bEvalUOfT2 B.powers B.mMax bThLo bt2Lo bcMid
  let buLo1mC := bEvalUOfT2 B.powers B.mMax bThLo bt2Lo b1mcMid
  let bHHi := bHRho bHi
  let bt2Hi := bEvalUT2 B.powers B.mMax bThHi bHHi
  let buHiC := bEvalUOfT2 B.powers B.mMax bThHi bt2Hi bcMid
  let buHi1mC := bEvalUOfT2 B.powers B.mMax bThHi bt2Hi b1mcMid
  let bsC := bSqrt bcMid
  let bs1mC := bSqrt b1mcMid
  let bs2 := bSqrt b2
  let bgLo := bAdd (bSub (bSub (bAdd buLoC buLo1mC) bsC) bs1mC) (bSub bs2 (bMul b2 bHLo))
  let bgHi := bAdd (bSub (bSub (bAdd buHiC buHi1mC) bsC) bs1mC) (bSub bs2 (bMul b2 bHHi))
  bMin bgLo bgHi

private def eval1DSagHRho (bLo bHi bcMid : Ball48) : Ball48 :=
  let bDr := bSub bHi bLo
  let bpA := bDiv (bAdd b1 bLo) b2
  let bdB := bDiv (bSub b1 bHi) b2
  let bSagH := bMul (bDiv (bMul bDr bDr) (bOfRat 256 1))
    (bAdd (bDiv b1 (bMul bpA (bSqrt bpA))) (bDiv b1 (bMul bdB (bSqrt bdB))))
  let bom2m := bSub b1 (bMul b2 bcMid)
  bMul (bMul b2 (bMul bom2m bom2m)) bSagH

private def eval1DPwSagTerm (bcMid b1mcMid b8cc : Ball48) (pb : (Nat × Nat) × Ball48) : Ball48 :=
  let phiC := bSub (bPowDyadic bcMid pb.1.1 pb.1.2) bcMid
  let phi1mC := bSub (bPowDyadic b1mcMid pb.1.1 pb.1.2) b1mcMid
  let phiHalf := bSub (bPowDyadic b1_2 pb.1.1 pb.1.2) b1_2
  let psi := bSub (bAdd phiC phi1mC) (bMul b8cc phiHalf)
  bAbsMax (bMul pb.2 psi)

private def eval1DPwSag (powers : List (Nat × Nat)) (bcMid b1mcMid b8cc : Ball48)
    (bdList : List Ball48) : Ball48 :=
  bListSum ((powers.zip bdList).map (eval1DPwSagTerm bcMid b1mcMid b8cc))

private def eval1DChSag (mMax numPowers : Nat) (bcMid b1mcMid bcc b8cc : Ball48)
    (bdList : List Ball48) : Ball48 :=
  let bx := bSub b1 (bMul b2 bcMid)
  let bx1m := bSub b1 (bMul b2 b1mcMid)
  let bdCh := (bdList.drop numPowers).take mMax
  bChebQuadSagSum (bMul b2 bx) (bMul b2 bx1m) bcc b8cc bdCh
    b1 bx b1 bx1m b1 b0 b0

private def eval1DSagTheta (B : MidRhoBasis) (bLo bHi bcMid b1mcMid bBandW : Ball48) : Ball48 :=
  match B.coefs with
  | .lin _ _ => b0
  | .quad a b d =>
    let bDr := bSub bHi bLo
    let bcc := bMul bcMid b1mcMid
    let b8cc := bMul (bOfRat 8 1) bcc
    let bdList := ((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)
    let pwSag := eval1DPwSag B.powers bcMid b1mcMid b8cc bdList
    let chSag := eval1DChSag B.mMax B.powers.length bcMid b1mcMid bcc b8cc bdList
    let bRatio := bDiv bDr bBandW
    bMul (bMul bRatio bRatio) (bAdd pwSag chSag)

private def eval1DMvt (B : MidRhoBasis) (bTh : List Ball48) (bρ bc' b1mc : Ball48) : Ball48 :=
  let bH := bHRho bρ
  let bt2 := bEvalUT2 B.powers B.mMax bTh bH
  let bu'C := bEvalU'OfT2 B.powers B.mMax bTh bt2 bc'
  let bu'1mC := bEvalU'OfT2 B.powers B.mMax bTh bt2 b1mc
  let bs'C := bDiv b1 (bMul b2 (bSqrt bc'))
  let bs'1mC := bDiv b1 (bMul b2 (bSqrt b1mc))
  let bgap' := bAdd (bSub (bSub bu'C bu'1mC) bs'C) bs'1mC
  bMul bgap' (bDelta bc')

/-- Combined `O(dc^2 + dr^2)` 1D predicate using `ρ`-endpoint evaluation + `hRho`/`θ` sag +
    1D `c`-MVT remainder around `cMid`, falling back to `eval1DFastPred` on guard failure. -/
def eval1DCombinedMVTPred (B : MidRhoBasis) (bc bρ : Ball48) : Bool :=
  let bc' := bClamp01 bc
  let b1mc := bClamp01 (bSub b1 bc')
  let bcMid := bCenter bc'
  let b1mcMid := bSub b1 bcMid
  let bLo := bEndLo bρ
  let bHi := bEndHi bρ
  let bBandW := bSub (bOfRat B.rhoHiN B.rhoHiD) (bOfRat B.rhoLoN B.rhoLoD)
  if !(bIsPos bc' && bIsPos b1mc && bIsPos (bSub b1 bc') &&
       bIsPos (bAdd b1 bLo) && bIsPos (bSub b1 bHi) && bIsPos bBandW) then
    eval1DFastPred B bc bρ
  else
    let bThLo := B.bThetaOfBall bLo
    let bThHi := B.bThetaOfBall bHi
    let bTh := B.bThetaOfBall bρ
    let bQuadOk := match B.coefs with
      | .lin _ _ => true
      | .quad a b d => (((a.zip b).zip d).map fun p => bOfRat p.2.1 p.2.2).all (·.ok)
    if !(bThLo.all (·.ok) && bThHi.all (·.ok) && bTh.all (·.ok) && bQuadOk) then
      eval1DFastPred B bc bρ
    else
      let bgMid := eval1DBgMid B bThLo bThHi bLo bHi bcMid b1mcMid
      let bSagHRho := eval1DSagHRho bLo bHi bcMid
      let bSagTheta := eval1DSagTheta B bLo bHi bcMid b1mcMid bBandW
      let bMvt := eval1DMvt B bTh bρ bc' b1mc
      let bTotal := bAdd (bSub (bSub bgMid bSagHRho) bSagTheta) bMvt
      if bIsPos bTotal then true else eval1DFastPred B bc bρ

private noncomputable def psiPower (q : ℚ) (c : ℝ) : ℝ :=
  phiBasisPower q c + phiBasisPower q (1 - c) - 8 * (c * (1 - c)) * phiHalfPower q

private noncomputable def psiCheb (m : ℕ) (c : ℝ) : ℝ :=
  phiBasisCheb m c + phiBasisCheb m (1 - c) - 8 * (c * (1 - c)) * phiHalfCheb m

private lemma list_map_psi_sum {α : Type*} (l : List (α × ℝ)) (f1 f2 f3 : α → ℝ) (w : ℝ) :
    (l.map (fun p => p.2 * f1 p.1)).sum + (l.map (fun p => p.2 * f2 p.1)).sum -
      w * (l.map (fun p => p.2 * f3 p.1)).sum =
    (l.map (fun p => p.2 * (f1 p.1 + f2 p.1 - w * f3 p.1))).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih]

private lemma gap1D_decomp (B : MidRhoBasis) (r c : ℝ) :
    gap1D (evalUBasis B r) r c =
      (1 - 2 * c) ^ 2 - Real.sqrt c - Real.sqrt (1 - c) + Real.sqrt 2 -
        2 * (1 - 2 * c) ^ 2 * hRho r +
        ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * psiPower p.1 c)).sum +
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 * psiCheb p.1 c)).sum := by
  unfold gap1D evalUBasis
  rw [evalU_eq_evalUT2, evalU_eq_evalUT2]
  unfold evalUT2 psiPower psiCheb
  dsimp only
  have h1 :
      ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * phiBasisPower p.1 c)).sum +
        ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * phiBasisPower p.1 (1 - c))).sum -
        8 * (c * (1 - c)) *
          ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * phiHalfPower p.1)).sum =
      ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 *
        (phiBasisPower p.1 c + phiBasisPower p.1 (1 - c) -
          8 * (c * (1 - c)) * phiHalfPower p.1))).sum :=
    list_map_psi_sum (B.powersQ.zip (B.thetaAt r))
      (fun q => phiBasisPower q c) (fun q => phiBasisPower q (1 - c)) phiHalfPower (8 * (c * (1 - c)))
  have h2 :
      ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 * phiBasisCheb p.1 c)).sum +
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 * phiBasisCheb p.1 (1 - c))).sum -
        8 * (c * (1 - c)) *
          ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
            (fun p => p.2 * phiHalfCheb p.1)).sum =
      ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 *
            (phiBasisCheb p.1 c + phiBasisCheb p.1 (1 - c) -
              8 * (c * (1 - c)) * phiHalfCheb p.1))).sum :=
    list_map_psi_sum (((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length))
      (fun m => phiBasisCheb m c) (fun m => phiBasisCheb m (1 - c)) phiHalfCheb (8 * (c * (1 - c)))
  linarith

private lemma zip_sum_linear_1d {α : Type*} (l : List α) (g : α → ℝ) (a b : ℝ) :
    ∀ (th1 th2 : List ℝ), th1.length = th2.length →
      ((l.zip (List.zipWith (fun x y => a * x + b * y) th1 th2)).map (fun p => p.2 * g p.1)).sum =
        a * ((l.zip th1).map (fun p => p.2 * g p.1)).sum +
        b * ((l.zip th2).map (fun p => p.2 * g p.1)).sum := by
  induction l with
  | nil => intro th1 th2 _; simp
  | cons hd tl ih =>
    intro th1 th2 hlen
    cases th1 with
    | nil =>
      cases th2 with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons x1 xs1 =>
      cases th2 with
      | nil => simp at hlen
      | cons x2 xs2 =>
        have hlen' : xs1.length = xs2.length := by simpa using hlen
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
        rw [ih xs1 xs2 hlen']
        ring

private lemma list_drop_zipWith_1d (f : ℝ → ℝ → ℝ) :
    ∀ (n : ℕ) (l1 l2 : List ℝ),
      (List.zipWith f l1 l2).drop n = List.zipWith f (l1.drop n) (l2.drop n)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: xs, _ :: ys => by
    simpa [List.zipWith_cons_cons, List.drop_succ_cons] using list_drop_zipWith_1d f n xs ys

private lemma thetaAt_lin_eq_1d (B : MidRhoBasis) (thLo thHi : List (Int × Nat))
    (hcoef : B.coefs = .lin thLo thHi) (hband : B.rhoLoR < B.rhoHiR)
    {rLo rHi ρ t : ℝ} (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    B.thetaAt ρ = List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi) := by
  unfold MidRhoBasis.thetaAt
  rw [hcoef]
  clear hcoef
  have hden : B.rhoHiR - B.rhoLoR ≠ 0 := (sub_pos.mpr hband).ne'
  induction thLo generalizing thHi with
  | nil => simp
  | cons x xs ih =>
    cases thHi with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons]
      refine congrArg₂ List.cons ?_ (ih ys)
      unfold interpLin
      rw [hρ_eq]
      field_simp [hden]
      ring

private lemma thetaAt_quad_eq_1d (B : MidRhoBasis) (a b d : List (Int × Nat))
    (hcoef : B.coefs = .quad a b d) (hband : B.rhoLoR < B.rhoHiR)
    {rLo rHi ρ t : ℝ} (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    let hw := (B.rhoHiR - B.rhoLoR) / 2
    let mid := (B.rhoLoR + B.rhoHiR) / 2
    let sLo := (rLo - mid) / hw
    let sHi := (rHi - mid) / hw
    let α := t * (1 - t) * (sHi - sLo) ^ 2
    let dUsed := (((a.zip b).zip d).map (fun p => pairToReal p.2))
    B.thetaAt ρ =
      List.zipWith (fun x y => x - α * y)
        (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
        dUsed := by
  intro hw mid sLo sHi α dUsed
  unfold MidRhoBasis.thetaAt
  rw [hcoef]
  clear hcoef
  dsimp only [dUsed]
  have hhw : hw ≠ 0 := by dsimp [hw]; linarith
  have hs_id : ((ρ - mid) / hw) ^ 2 = (1 - t) * sLo ^ 2 + t * sHi ^ 2 - α := by
    dsimp [α, sLo, sHi]; rw [hρ_eq]; field_simp [hw]; ring
  have hs_lin : (ρ - mid) / hw = (1 - t) * sLo + t * sHi := by
    dsimp [sLo, sHi]; rw [hρ_eq]; field_simp [hw]; ring
  induction ((a.zip b).zip d) with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ ih
    unfold interpQuad
    dsimp only
    change pairToReal hd.1.1 + pairToReal hd.1.2 * ((ρ - mid) / hw) +
        pairToReal hd.2 * ((ρ - mid) / hw) ^ 2 =
      ((1 - t) * (pairToReal hd.1.1 + pairToReal hd.1.2 * sLo + pairToReal hd.2 * sLo ^ 2) +
        t * (pairToReal hd.1.1 + pairToReal hd.1.2 * sHi + pairToReal hd.2 * sHi ^ 2)) -
        α * pairToReal hd.2
    rw [hs_id, hs_lin]
    ring

private lemma thetaAt_length_eq_1d (B : MidRhoBasis) (r₁ r₂ : ℝ) :
    (B.thetaAt r₁).length = (B.thetaAt r₂).length := by
  unfold MidRhoBasis.thetaAt
  cases B.coefs <;> simp

private lemma bListSum_foldl_ok_imp_1d : ∀ (l : List Ball48) (z : Ball48),
    (l.foldl bAdd z).ok = true → z.ok = true
  | [], _, h => h
  | hd :: tl, z, h => (bAdd_ok_imp (bListSum_foldl_ok_imp_1d tl (bAdd z hd) h)).1

private lemma bListSum_foldl_abs_sound {α : Type*} (f : α → Ball48) (g : α → ℝ)
    (l : List α) (acc : Ball48) (racc : ℝ) (hacc : acc.contains racc)
    (hl : ∀ a ∈ l, (f a).ok = true → ∃ m : ℝ, (f a).contains m ∧ |g a| ≤ m)
    (hok : ((l.map f).foldl bAdd acc).ok = true) :
    ∃ M : ℝ, ((l.map f).foldl bAdd acc).contains (racc + M) ∧ |(l.map g).sum| ≤ M := by
  induction l generalizing acc racc with
  | nil => exact ⟨0, by simpa using hacc, by simp⟩
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons] at hok ⊢
    have hadd_ok : (bAdd acc (f hd)).ok = true :=
      bListSum_foldl_ok_imp_1d (tl.map f) (bAdd acc (f hd)) hok
    obtain ⟨m, hm_c, hm_ge⟩ := hl hd (by simp) (bAdd_ok_imp hadd_ok).2
    have hacc' := bAdd_sound hacc hm_c hadd_ok
    obtain ⟨M', hM'_c, hM'_ge⟩ := ih (bAdd acc (f hd)) (racc + m) hacc'
      (fun a ha => hl a (by simp [ha])) hok
    refine ⟨m + M', by rwa [← add_assoc], ?_⟩
    exact (abs_add_le _ _).trans (add_le_add hm_ge hM'_ge)

private lemma bListSum_abs_sound {α : Type*} (f : α → Ball48) (g : α → ℝ)
    (l : List α) (hl : ∀ a ∈ l, (f a).ok = true → ∃ m : ℝ, (f a).contains m ∧ |g a| ≤ m)
    (hok : (bListSum (l.map f)).ok = true) :
    ∃ M : ℝ, (bListSum (l.map f)).contains M ∧ |(l.map g).sum| ≤ M := by
  obtain ⟨M, hM_c, hM_ge⟩ := bListSum_foldl_abs_sound f g l b0 0 b0_sound hl hok
  rw [zero_add] at hM_c
  exact ⟨M, hM_c, hM_ge⟩

private lemma bAbsMax_ok_imp_1d {a : Ball48} (h : (bAbsMax a).ok = true) : a.ok = true := by
  unfold bAbsMax at h
  split_ifs at h with hbad
  have h1 : Bool.and a.ok (Nat.ble a.rad a.mid) = true := by simpa [Bool.not_eq_true'] using hbad
  exact ((Bool.and_eq_true _ _).mp h1).1

private lemma bChebQuadSagSum_sound {b2x b2x1m bcc b8cc : Ball48} {c x x1m : ℝ}
    (hx : b2x.ok = true → b2x.contains (2 * x))
    (hx1m : b2x1m.ok = true → b2x1m.contains (2 * x1m))
    (hcc : bcc.ok = true → bcc.contains (c * (1 - c)))
    (h8cc : b8cc.ok = true → b8cc.contains (8 * (c * (1 - c))))
    (hxm : x = 1 - 2 * c) (hx1mm : x1m = 1 - 2 * (1 - c))
    (bdCh : List Ball48) (rdCh : List ℝ) (hCh : List.Forall₂ Ball48.contains bdCh rdCh)
    (m : Nat) (t0 t1 u0 u1 z0 z1 acc : Ball48) (racc : ℝ)
    (ht0 : t0.ok = true → t0.contains (chebT m x))
    (ht1 : t1.ok = true → t1.contains (chebT (m + 1) x))
    (hu0 : u0.ok = true → u0.contains (chebT m x1m))
    (hu1 : u1.ok = true → u1.contains (chebT (m + 1) x1m))
    (hz0 : z0.ok = true → z0.contains (chebT m 0))
    (hz1 : z1.ok = true → z1.contains (chebT (m + 1) 0))
    (hacc : acc.contains racc)
    (hok : (bChebQuadSagSum b2x b2x1m bcc b8cc bdCh t0 t1 u0 u1 z0 z1 acc).ok = true) :
    ∃ M : ℝ,
      (bChebQuadSagSum b2x b2x1m bcc b8cc bdCh t0 t1 u0 u1 z0 z1 acc).contains (racc + M) ∧
      |(((List.range bdCh.length).map (· + (m + 1))).zip rdCh |>.map
        (fun p => p.2 * psiCheb p.1 c)).sum| ≤ M := by
  have hok_imp : ∀ (l : List Ball48) (t0' t1' u0' u1' z0' z1' z : Ball48),
      (bChebQuadSagSum b2x b2x1m bcc b8cc l t0' t1' u0' u1' z0' z1' z).ok = true →
      z.ok = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ z hz; simpa [bChebQuadSagSum] using hz
    | cons _ tl iht =>
      intro _ _ _ _ _ _ z hz
      exact (bAdd_ok_imp (iht _ _ _ _ _ _ _ hz)).1
  induction bdCh generalizing rdCh m t0 t1 u0 u1 z0 z1 acc racc with
  | nil =>
    cases hCh
    exact ⟨0, by simpa [bChebQuadSagSum] using hacc, by simp⟩
  | cons bd rest ih =>
    match rdCh, hCh with
    | rhd :: rtl, List.Forall₂.cons hbd htl =>
      unfold bChebQuadSagSum at hok ⊢
      have hadd_ok : (bAdd acc (bAbsMax (bMul bd
          (bSub (bAdd (bMul bcc t1) (bMul bcc u1)) (bMul b8cc (bMul b1_4 z1)))))).ok = true :=
        hok_imp rest _ _ _ _ _ _ _ hok
      have ha_imp := bAdd_ok_imp hadd_ok
      have habs_ok := ha_imp.2
      have hmul_ok := bAbsMax_ok_imp_1d habs_ok
      have hpsi_ok := (bMul_ok_imp hmul_ok).2
      have hsub_imp := bSub_ok_imp hpsi_ok
      have hadd_phi := bAdd_ok_imp hsub_imp.1
      have hmc := bMul_ok_imp hadd_phi.1
      have hm1mc := bMul_ok_imp hadd_phi.2
      have hm8 := bMul_ok_imp hsub_imp.2
      have hmh := bMul_ok_imp hm8.2
      have ht1_c := ht1 hmc.2
      have hu1_c := hu1 hm1mc.2
      have hz1_c := hz1 hmh.2
      have hphiC_c := bMul_sound (hcc hmc.1) ht1_c hadd_phi.1
      have hphi1mC_c := bMul_sound (hcc hm1mc.1) hu1_c hadd_phi.2
      have hphiHalf_c := bMul_sound b1_4_sound hz1_c hm8.2
      have hpsi_c : (bSub (bAdd (bMul bcc t1) (bMul bcc u1)) (bMul b8cc (bMul b1_4 z1))).contains
          (psiCheb (m + 1) c) := by
        have hs := bSub_sound (bAdd_sound hphiC_c hphi1mC_c hsub_imp.1)
          (bMul_sound (h8cc hm8.1) hphiHalf_c hsub_imp.2) hpsi_ok
        unfold psiCheb phiBasisCheb phiHalfCheb
        rw [← hxm, ← hx1mm]
        convert hs using 1
        ring
      obtain ⟨m_hd, hm_hd_c, hm_hd_ge⟩ := bAbsMax_sound (bMul_sound hbd hpsi_c hmul_ok) habs_ok
      have hacc' := bAdd_sound hacc hm_hd_c hadd_ok
      cases rest with
      | nil =>
        cases htl
        refine ⟨m_hd, ?_, ?_⟩
        · simpa [bChebQuadSagSum] using hacc'
        · simpa using hm_hd_ge
      | cons hd2 tl2 =>
        match rtl, htl with
        | rhd2 :: rtl2, List.Forall₂.cons hhd2 htl2 =>
          have hadd2_ok := hok_imp tl2 _ _ _ _ _ _ _ hok
          have habs2_ok := (bAdd_ok_imp hadd2_ok).2
          have hpsi2_ok := (bMul_ok_imp (bAbsMax_ok_imp_1d habs2_ok)).2
          have hsub2 := bSub_ok_imp hpsi2_ok
          have hadd2 := bAdd_ok_imp hsub2.1
          have ht2_ok : (bSub (bMul b2x t1) t0).ok = true := (bMul_ok_imp hadd2.1).2
          have hu2_ok : (bSub (bMul b2x1m u1) u0).ok = true := (bMul_ok_imp hadd2.2).2
          have hz2_ok : (bNeg z0).ok = true := (bMul_ok_imp (bMul_ok_imp hsub2.2).2).2
          have ht2_imp := bSub_ok_imp ht2_ok
          have ht2 : (bSub (bMul b2x t1) t0).contains (chebT (m + 2) x) := by
            change (bSub (bMul b2x t1) t0).contains (2 * x * chebT (m + 1) x - chebT m x)
            exact bSub_sound (bMul_sound (hx (bMul_ok_imp ht2_imp.1).1) ht1_c ht2_imp.1)
              (ht0 ht2_imp.2) ht2_ok
          have hu2_imp := bSub_ok_imp hu2_ok
          have hu2 : (bSub (bMul b2x1m u1) u0).contains (chebT (m + 2) x1m) := by
            change (bSub (bMul b2x1m u1) u0).contains (2 * x1m * chebT (m + 1) x1m - chebT m x1m)
            exact bSub_sound (bMul_sound (hx1m (bMul_ok_imp hu2_imp.1).1) hu1_c hu2_imp.1)
              (hu0 hu2_imp.2) hu2_ok
          have hz2 : (bNeg z0).contains (chebT (m + 2) 0) := by
            have h0 : chebT (m + 2) 0 = -chebT m 0 := by
              change 2 * 0 * chebT (m + 1) 0 - chebT m 0 = -chebT m 0; ring
            rw [h0]
            exact bNeg_sound (hz0 (bNeg_ok_imp hz2_ok)) hz2_ok
          obtain ⟨M_tl, hM_tl_c, hM_tl_ge⟩ := ih (rhd2 :: rtl2) (List.Forall₂.cons hhd2 htl2)
            (m + 1) t1 (bSub (bMul b2x t1) t0) u1 (bSub (bMul b2x1m u1) u0) z1 (bNeg z0)
            (bAdd acc (bAbsMax (bMul bd (bSub (bAdd (bMul bcc t1) (bMul bcc u1)) (bMul b8cc (bMul b1_4 z1))))))
            (racc + m_hd) (fun _ => ht1_c) (fun _ => ht2) (fun _ => hu1_c) (fun _ => hu2)
            (fun _ => hz1_c) (fun _ => hz2) hacc' hok
          refine ⟨m_hd + M_tl, ?_, ?_⟩
          · rw [← add_assoc]; exact hM_tl_c
          · have hsum_eq :
                (((List.range (hd2 :: tl2).length.succ).map (· + (m + 1))).zip (rhd :: rhd2 :: rtl2) |>.map
                  (fun p => p.2 * psiCheb p.1 c)).sum =
                rhd * psiCheb (m + 1) c +
                  (((List.range (hd2 :: tl2).length).map (· + (m + 2))).zip (rhd2 :: rtl2) |>.map
                    (fun p => p.2 * psiCheb p.1 c)).sum := by
              rw [range_shift_succ_1d, List.zip_cons_cons, List.map_cons, List.sum_cons]
            simp only [List.length_cons, Nat.succ_eq_add_one] at hsum_eq ⊢
            rw [hsum_eq]
            exact (abs_add_le _ _).trans (add_le_add hm_hd_ge hM_tl_ge)
where
  range_shift_succ_1d (n k : Nat) :
      (List.range (n + 1)).map (· + k) = k :: (List.range n).map (· + (k + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    omega

private lemma bMin_ok_imp_1d {a b : Ball48} (h : (bMin a b).ok = true) : a.ok = true ∧ b.ok = true := by
  unfold bMin at h
  split_ifs at h
  exact Ball48.ok_of_min h

private lemma forall₂_zip_map_1d (ps : List (Nat × Nat)) {l₁ : List Ball48} {l₂ : List ℝ}
    (h : List.Forall₂ Ball48.contains l₁ l₂) :
    List.Forall₂ (fun (pb : (Nat × Nat) × Ball48) (pd : ℚ × ℝ) =>
      dyadicToRat pb.1 = pd.1 ∧ pb.2.contains pd.2)
      (ps.zip l₁) ((ps.map dyadicToRat).zip l₂) := by
  induction ps generalizing l₁ l₂ with
  | nil => simp
  | cons p ps ih =>
    cases h with
    | nil => simp
    | cons hh ht => simp [ih ht, hh]

private lemma map_fst_zip_1d {α β γ : Type} (f : α → γ) (l₁ : List α) (l₂ : List β) (h : l₁.length = l₂.length) :
    l₁.map f = (l₁.zip l₂).map (fun p => f p.1) := by
  conv_lhs => rw [← List.map_fst_zip h.le, List.map_map]
  rfl

private lemma map_snd_zip_1d {α β γ : Type} (f : β → γ) (l₁ : List α) (l₂ : List β) (h : l₁.length = l₂.length) :
    l₂.map f = (l₁.zip l₂).map (fun p => f p.2) := by
  conv_lhs => rw [← List.map_snd_zip h.symm.le, List.map_map]
  rfl

private lemma forall₂_drop_1d {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => by simp [h]
  | _ + 1, [], [], h => by simp [h]
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons _ h => forall₂_drop_1d n h

private lemma forall₂_take_1d {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.take n) (l₂.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], _ => by simp
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons h₁ h₂ => List.Forall₂.cons h₁ (forall₂_take_1d n h₂)

private lemma zip_range_shift_take_1d {α : Type} (n k : Nat) (l : List α) :
    ((List.range n).map (· + k)).zip l =
      ((List.range (l.take n).length).map (· + k)).zip (l.take n) := by
  induction n generalizing k l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons hd tl =>
      simp only [List.take_succ_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map, Nat.zero_add, List.zip_cons_cons]
      congr 1
      have hmap (m : Nat) : ((List.range m).map ((fun x => x + k) ∘ Nat.succ)) =
          ((List.range m).map (· + (k + 1))) := by
        apply List.map_congr_left; intro x _; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega
      rw [hmap n, hmap (tl.take n).length]
      exact ih (k + 1) tl

private lemma eval1DBgMid_b1mcMid_ok (B : MidRhoBasis) (bThLo bThHi : List Ball48)
    (bLo bHi bcMid b1mcMid : Ball48)
    (hok : (eval1DBgMid B bThLo bThHi bLo bHi bcMid b1mcMid).ok = true) :
    b1mcMid.ok = true := by
  unfold eval1DBgMid at hok
  dsimp only at hok
  have hmin := bMin_ok_imp_1d hok
  have ha := bAdd_ok_imp hmin.1
  have hs1 := bSub_ok_imp ha.1
  exact bSqrt_ok_imp hs1.2

private lemma eval1DBgMid_sound (B : MidRhoBasis) (bThLo bThHi : List Ball48)
    (bLo bHi bcMid b1mcMid : Ball48) {rLo rHi cMid : ℝ}
    (hThLo : List.Forall₂ Ball48.contains bThLo (B.thetaAt rLo))
    (hThHi : List.Forall₂ Ball48.contains bThHi (B.thetaAt rHi))
    (hrLo_c : bLo.contains rLo) (hrLo_abs : |rLo| ≤ 1)
    (hrHi_c : bHi.contains rHi) (hrHi_abs : |rHi| ≤ 1)
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 ≤ cMid)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid)) (h1mcMid0 : 0 ≤ 1 - cMid)
    (hok : (eval1DBgMid B bThLo bThHi bLo bHi bcMid b1mcMid).ok = true) :
    (eval1DBgMid B bThLo bThHi bLo bHi bcMid b1mcMid).contains
      (Min.min (gap1D (evalUBasis B rLo) rLo cMid) (gap1D (evalUBasis B rHi) rHi cMid)) := by
  unfold eval1DBgMid at hok ⊢
  dsimp only at hok ⊢
  have hmin_imp := bMin_ok_imp_1d hok
  have hbgLo_ok := hmin_imp.1
  have hbgHi_ok := hmin_imp.2
  have ha_gLo := bAdd_ok_imp hbgLo_ok
  have hs_gLo1 := bSub_ok_imp ha_gLo.1
  have hs_gLo2 := bSub_ok_imp hs_gLo1.1
  have ha_uLo := bAdd_ok_imp hs_gLo2.1
  have hs_hLo := bSub_ok_imp ha_gLo.2
  have hbHLo_ok : (bHRho bLo).ok = true := (bMul_ok_imp hs_hLo.2).2
  have hbt2Lo_ok : (bEvalUT2 B.powers B.mMax bThLo (bHRho bLo)).ok = true := by
    dsimp [bEvalUOfT2] at ha_uLo
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp ha_uLo.1).1).2).1
  have ha_gHi := bAdd_ok_imp hbgHi_ok
  have hs_gHi1 := bSub_ok_imp ha_gHi.1
  have hs_gHi2 := bSub_ok_imp hs_gHi1.1
  have ha_uHi := bAdd_ok_imp hs_gHi2.1
  have hs_hHi := bSub_ok_imp ha_gHi.2
  have hbHHi_ok : (bHRho bHi).ok = true := (bMul_ok_imp hs_hHi.2).2
  have hbt2Hi_ok : (bEvalUT2 B.powers B.mMax bThHi (bHRho bHi)).ok = true := by
    dsimp [bEvalUOfT2] at ha_uHi
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp ha_uHi.1).1).2).1
  have hHLo := bHRho_sound hrLo_c hrLo_abs hbHLo_ok
  have ht2Lo := bEvalUT2_sound B.powers B.mMax hThLo hHLo hbt2Lo_ok
  have hbuLoC := bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hbcMid_c hcMid0 ha_uLo.1
  have hbuLo1m := bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hb1mcMid_c h1mcMid0 ha_uLo.2
  have hHHi := bHRho_sound hrHi_c hrHi_abs hbHHi_ok
  have ht2Hi := bEvalUT2_sound B.powers B.mMax hThHi hHHi hbt2Hi_ok
  have hbuHiC := bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hbcMid_c hcMid0 ha_uHi.1
  have hbuHi1m := bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hb1mcMid_c h1mcMid0 ha_uHi.2
  have hsC := (bSqrt_sound hbcMid_c hs_gLo2.2).2
  have hs1mC := (bSqrt_sound hb1mcMid_c hs_gLo1.2).2
  have hs2 := (bSqrt_sound b2_sound hs_hLo.1).2
  have hbgLo_c : (bAdd (bSub (bSub (bAdd (bEvalUOfT2 B.powers B.mMax bThLo (bEvalUT2 B.powers B.mMax bThLo (bHRho bLo)) bcMid)
      (bEvalUOfT2 B.powers B.mMax bThLo (bEvalUT2 B.powers B.mMax bThLo (bHRho bLo)) b1mcMid)) (bSqrt bcMid)) (bSqrt b1mcMid))
      (bSub (bSqrt b2) (bMul b2 (bHRho bLo)))).contains (gap1D (evalUBasis B rLo) rLo cMid) := by
    have hr := bAdd_sound
      (bSub_sound (bSub_sound (bAdd_sound hbuLoC hbuLo1m hs_gLo2.1) hsC hs_gLo1.1) hs1mC ha_gLo.1)
      (bSub_sound hs2 (bMul_sound b2_sound hHLo hs_hLo.2) ha_gLo.2) hbgLo_ok
    unfold gap1D evalUBasis MidRhoBasis.powersQ
    convert hr using 1; ring
  have hbgHi_c : (bAdd (bSub (bSub (bAdd (bEvalUOfT2 B.powers B.mMax bThHi (bEvalUT2 B.powers B.mMax bThHi (bHRho bHi)) bcMid)
      (bEvalUOfT2 B.powers B.mMax bThHi (bEvalUT2 B.powers B.mMax bThHi (bHRho bHi)) b1mcMid)) (bSqrt bcMid)) (bSqrt b1mcMid))
      (bSub (bSqrt b2) (bMul b2 (bHRho bHi)))).contains (gap1D (evalUBasis B rHi) rHi cMid) := by
    have hr := bAdd_sound
      (bSub_sound (bSub_sound (bAdd_sound hbuHiC hbuHi1m hs_gHi2.1) hsC hs_gHi1.1) hs1mC ha_gHi.1)
      (bSub_sound hs2 (bMul_sound b2_sound hHHi hs_hHi.2) ha_gHi.2) hbgHi_ok
    unfold gap1D evalUBasis MidRhoBasis.powersQ
    convert hr using 1; ring
  exact bMin_sound hbgLo_c hbgHi_c hok

private lemma eval1DSagHRho_sound (bLo bHi bcMid : Ball48) {rLo rHi cMid : ℝ}
    (hrLo_c : bLo.contains rLo) (hrHi_c : bHi.contains rHi) (hbcMid_c : bcMid.contains cMid)
    (hok : (eval1DSagHRho bLo bHi bcMid).ok = true) :
    (eval1DSagHRho bLo bHi bcMid).contains
      (2 * (1 - 2 * cMid) ^ 2 *
        (((rHi - rLo) ^ 2 / 256) *
          (1 / (((1 + rLo) / 2) * Real.sqrt ((1 + rLo) / 2)) +
            1 / (((1 - rHi) / 2) * Real.sqrt ((1 - rHi) / 2))))) := by
  unfold eval1DSagHRho at hok ⊢
  dsimp only at hok ⊢
  set pA : ℝ := (1 + rLo) / 2
  set dB : ℝ := (1 - rHi) / 2
  set sagH : ℝ := ((rHi - rLo) ^ 2 / 256) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB))
  have hm_sagH := bMul_ok_imp hok
  have h2om_ok := hm_sagH.1
  have hSagH_ok := hm_sagH.2
  have hSagH_mul := bMul_ok_imp hSagH_ok
  have hSagH_div := bDiv_ok_imp hSagH_mul.1
  have hSagH_add := bAdd_ok_imp hSagH_mul.2
  have hpA_div := bDiv_ok_imp hSagH_add.1
  have hdB_div := bDiv_ok_imp hSagH_add.2
  have hpA_mul := bMul_ok_imp hpA_div.2
  have hdB_mul := bMul_ok_imp hdB_div.2
  have hDr_c : (bSub bHi bLo).contains (rHi - rLo) :=
    bSub_sound hrHi_c hrLo_c (bMul_ok_imp hSagH_div.1).1
  have hpA_c : (bDiv (bAdd b1 bLo) b2).contains pA :=
    (bDiv_sound (bAdd_sound b1_sound hrLo_c (bDiv_ok_imp hpA_mul.1).1) b2_sound hpA_mul.1).2
  have hdB_c : (bDiv (bSub b1 bHi) b2).contains dB :=
    (bDiv_sound (bSub_sound b1_sound hrHi_c (bDiv_ok_imp hdB_mul.1).1) b2_sound hdB_mul.1).2
  have h256_c : (bOfRat 256 1).contains (256 : ℝ) := by
    simpa using (bOfRat_sound 256 1 hSagH_div.2).2
  have hSagH_eq : ((rHi - rLo) * (rHi - rLo) / 256) *
      (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB)) = sagH := by
    dsimp [sagH]; ring
  have hSagH_c : (bMul (bDiv (bMul (bSub bHi bLo) (bSub bHi bLo)) (bOfRat 256 1))
      (bAdd (bDiv b1 (bMul (bDiv (bAdd b1 bLo) b2) (bSqrt (bDiv (bAdd b1 bLo) b2))))
            (bDiv b1 (bMul (bDiv (bSub b1 bHi) b2) (bSqrt (bDiv (bSub b1 bHi) b2)))))).contains sagH := by
    rw [← hSagH_eq]
    exact bMul_sound
      (bDiv_sound (bMul_sound hDr_c hDr_c hSagH_div.1) h256_c hSagH_mul.1).2
      (bAdd_sound
        (bDiv_sound b1_sound (bMul_sound hpA_c (bSqrt_sound hpA_c hpA_mul.2).2 hpA_div.2) hSagH_add.1).2
        (bDiv_sound b1_sound (bMul_sound hdB_c (bSqrt_sound hdB_c hdB_mul.2).2 hdB_div.2) hSagH_add.2).2
        hSagH_mul.2)
      hSagH_ok
  have h2om_mul := bMul_ok_imp h2om_ok
  have hom_sq_ok := h2om_mul.2
  have hom_c : (bSub b1 (bMul b2 bcMid)).contains (1 - 2 * cMid) :=
    bSub_sound b1_sound (bMul_sound b2_sound hbcMid_c (bSub_ok_imp (bMul_ok_imp hom_sq_ok).1).2)
      (bMul_ok_imp hom_sq_ok).1
  have hSagHRho_c := bMul_sound (bMul_sound b2_sound (bMul_sound hom_c hom_c hom_sq_ok) h2om_ok) hSagH_c hok
  have hSagHRho_eq : 2 * ((1 - 2 * cMid) * (1 - 2 * cMid)) * sagH = 2 * (1 - 2 * cMid) ^ 2 * sagH := by ring
  rw [hSagHRho_eq] at hSagHRho_c
  exact hSagHRho_c

set_option maxRecDepth 8192 in
private lemma eval1DPwSag_term_sound (bcMid b1mcMid b8cc : Ball48) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (h8cc_c : b8cc.ok = true → b8cc.contains (8 * (cMid * (1 - cMid))))
    (p1 : Nat × Nat) (b : Ball48) (q : ℚ) (d : ℝ)
    (hq_eq : dyadicToRat p1 = q) (hbd_c : b.contains d)
    (habs_ok : (eval1DPwSagTerm bcMid b1mcMid b8cc (p1, b)).ok = true) :
    ∃ M : ℝ, (eval1DPwSagTerm bcMid b1mcMid b8cc (p1, b)).contains M ∧
      |d * psiPower q cMid| ≤ M := by
  unfold eval1DPwSagTerm at habs_ok ⊢
  dsimp only at habs_ok ⊢
  have hmul_ok := bAbsMax_ok_imp_1d habs_ok
  have hpsi_ok := (bMul_ok_imp hmul_ok).2
  have hs_psi := bSub_ok_imp hpsi_ok
  have ha_phi := bAdd_ok_imp hs_psi.1
  have hs_c := bSub_ok_imp ha_phi.1
  have hs_1mc := bSub_ok_imp ha_phi.2
  have hm_8 := bMul_ok_imp hs_psi.2
  have hs_h := bSub_ok_imp hm_8.2
  have hphiC := bSub_sound (bPowDyadic_sound _ _ hbcMid_c hcMid0.le hs_c.1) hbcMid_c ha_phi.1
  have hphi1m := bSub_sound (bPowDyadic_sound _ _ hb1mcMid_c (by linarith only [hcMid1]) hs_1mc.1)
    hb1mcMid_c ha_phi.2
  have hphiH := bSub_sound (bPowDyadic_sound _ _ b1_2_sound (by norm_num) hs_h.1)
    b1_2_sound hm_8.2
  have hpsi_c := bSub_sound (bAdd_sound hphiC hphi1m hs_psi.1)
    (bMul_sound (h8cc_c hm_8.1) hphiH hs_psi.2) hpsi_ok
  have hpsi_eq :
      (cMid ^ ((p1.1 : ℝ) / (2 : ℝ) ^ p1.2) - cMid +
        ((1 - cMid) ^ ((p1.1 : ℝ) / (2 : ℝ) ^ p1.2) - (1 - cMid)) -
        8 * (cMid * (1 - cMid)) * ((1 / 2 : ℝ) ^ ((p1.1 : ℝ) / (2 : ℝ) ^ p1.2) - 1 / 2)) =
      psiPower q cMid := by
    unfold psiPower phiBasisPower phiHalfPower
    rw [← hq_eq, dyadicToRat_cast]
    unfold dyadicToReal
    push_cast
    rfl
  rw [hpsi_eq] at hpsi_c
  exact bAbsMax_sound (bMul_sound hbd_c hpsi_c hmul_ok) habs_ok

private lemma eval1DPwSag_foldl_sound (powers : List (Nat × Nat)) (bcMid b1mcMid b8cc : Ball48)
    (bdList : List Ball48) (dReal : List ℝ) (acc : Ball48) (racc : ℝ) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (h8cc_c : b8cc.ok = true → b8cc.contains (8 * (cMid * (1 - cMid))))
    (hacc : acc.contains racc)
    (hD_f2 : List.Forall₂ Ball48.contains bdList dReal)
    (hok : (((powers.zip bdList).map (eval1DPwSagTerm bcMid b1mcMid b8cc)).foldl bAdd acc).ok = true) :
    ∃ M : ℝ, (((powers.zip bdList).map (eval1DPwSagTerm bcMid b1mcMid b8cc)).foldl bAdd acc).contains (racc + M) ∧
      |((powers.map dyadicToRat).zip dReal |>.map (fun p => p.2 * psiPower p.1 cMid)).sum| ≤ M := by
  induction powers generalizing bdList dReal acc racc with
  | nil => exact ⟨0, by simpa using hacc, by simp⟩
  | cons p ps ih =>
    cases hD_f2 with
    | nil => exact ⟨0, by simpa using hacc, by simp⟩
    | cons hbd htl =>
      simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons, List.sum_cons] at hok ⊢
      have hadd_ok : (bAdd acc (eval1DPwSagTerm bcMid b1mcMid b8cc (p, _))).ok = true :=
        bListSum_foldl_ok_imp_1d _ _ hok
      obtain ⟨m, hm_c, hm_ge⟩ := eval1DPwSag_term_sound bcMid b1mcMid b8cc
        hbcMid_c hcMid0 hcMid1 hb1mcMid_c h8cc_c p _ (dyadicToRat p) _ rfl hbd (bAdd_ok_imp hadd_ok).2
      have hacc' := bAdd_sound hacc hm_c hadd_ok
      obtain ⟨M', hM'_c, hM'_ge⟩ := ih _ _ (bAdd acc _) (racc + m) hacc' htl hok
      refine ⟨m + M', by rwa [← add_assoc], ?_⟩
      exact (abs_add_le _ _).trans (add_le_add hm_ge hM'_ge)

private lemma eval1DPwSag_sound (powers : List (Nat × Nat)) (bcMid b1mcMid b8cc : Ball48)
    (bdList : List Ball48) (dReal : List ℝ) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (h8cc_c : b8cc.ok = true → b8cc.contains (8 * (cMid * (1 - cMid))))
    (hD_f2 : List.Forall₂ Ball48.contains bdList dReal)
    (hok : (eval1DPwSag powers bcMid b1mcMid b8cc bdList).ok = true) :
    ∃ M_pw : ℝ, (eval1DPwSag powers bcMid b1mcMid b8cc bdList).contains M_pw ∧
      |((powers.map dyadicToRat).zip dReal |>.map (fun p => p.2 * psiPower p.1 cMid)).sum| ≤ M_pw := by
  unfold eval1DPwSag bListSum at hok ⊢
  obtain ⟨M, hM_c, hM_ge⟩ := eval1DPwSag_foldl_sound powers bcMid b1mcMid b8cc bdList dReal
    b0 0 hbcMid_c hcMid0 hcMid1 hb1mcMid_c h8cc_c b0_sound hD_f2 hok
  rw [zero_add] at hM_c
  exact ⟨M, hM_c, hM_ge⟩

private lemma eval1DChSag_sound (mMax numPowers : Nat) (bcMid b1mcMid bcc b8cc : Ball48)
    (bdList : List Ball48) (dReal : List ℝ) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (hbcc_c : bcc.ok = true → bcc.contains (cMid * (1 - cMid)))
    (h8cc_c : b8cc.ok = true → b8cc.contains (8 * (cMid * (1 - cMid))))
    (hD_f2 : List.Forall₂ Ball48.contains bdList dReal)
    (hok : (eval1DChSag mMax numPowers bcMid b1mcMid bcc b8cc bdList).ok = true) :
    ∃ M_ch : ℝ, (eval1DChSag mMax numPowers bcMid b1mcMid bcc b8cc bdList).contains M_ch ∧
      |((((List.range mMax).map (· + 1)).zip (dReal.drop numPowers)).map
        (fun p => p.2 * psiCheb p.1 cMid)).sum| ≤ M_ch := by
  unfold eval1DChSag at hok ⊢
  dsimp only at hok ⊢
  have hch_fa : List.Forall₂ Ball48.contains
      ((bdList.drop numPowers).take mMax) ((dReal.drop numPowers).take mMax) :=
    forall₂_take_1d mMax (forall₂_drop_1d numPowers hD_f2)
  set bx := bSub b1 (bMul b2 bcMid)
  set bx1m := bSub b1 (bMul b2 b1mcMid)
  have hbx_c : bx.ok = true → bx.contains (1 - 2 * cMid) := fun h =>
    bSub_sound b1_sound (bMul_sound b2_sound hbcMid_c (bSub_ok_imp h).2) h
  have hb2x_c : (bMul b2 bx).ok = true → (bMul b2 bx).contains (2 * (1 - 2 * cMid)) := fun h =>
    bMul_sound b2_sound (hbx_c (bMul_ok_imp h).2) h
  have hbx1m_c : bx1m.ok = true → bx1m.contains (1 - 2 * (1 - cMid)) := fun h =>
    bSub_sound b1_sound (bMul_sound b2_sound hb1mcMid_c (bSub_ok_imp h).2) h
  have hb2x1m_c : (bMul b2 bx1m).ok = true → (bMul b2 bx1m).contains (2 * (1 - 2 * (1 - cMid))) := fun h =>
    bMul_sound b2_sound (hbx1m_c (bMul_ok_imp h).2) h
  obtain ⟨M_ch, hM_ch_c, hM_ch_ge⟩ := bChebQuadSagSum_sound
    hb2x_c hb2x1m_c hbcc_c h8cc_c rfl rfl
    ((bdList.drop numPowers).take mMax)
    ((dReal.drop numPowers).take mMax)
    hch_fa 0 b1 bx b1 bx1m b1 b0 b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun h => by simpa [chebT] using hbx_c h)
    (fun _ => by simpa [chebT] using b1_sound)
    (fun h => by simpa [chebT] using hbx1m_c h)
    (fun _ => by simpa [chebT] using b1_sound)
    (fun _ => by simpa [chebT] using b0_sound)
    b0_sound hok
  rw [zero_add] at hM_ch_c
  have hch_eq :
      (((List.range ((bdList.drop numPowers).take mMax).length).map (· + 1)).zip
        ((dReal.drop numPowers).take mMax) |>.map
        (fun p => p.2 * psiCheb p.1 cMid)).sum =
      ((((List.range mMax).map (· + 1)).zip (dReal.drop numPowers)).map
        (fun p => p.2 * psiCheb p.1 cMid)).sum := by
    rw [hch_fa.length_eq, ← zip_range_shift_take_1d mMax 1]
  rw [hch_eq] at hM_ch_ge
  exact ⟨M_ch, hM_ch_c, hM_ch_ge⟩

set_option maxRecDepth 16384 in
private lemma eval1DSagTheta_sound (B : MidRhoBasis) (bLo bHi bcMid b1mcMid bBandW : Ball48)
    {rLo rHi ρ t cMid sagH : ℝ}
    (hrLo_c : bLo.contains rLo) (hrHi_c : bHi.contains rHi)
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (hband : B.rhoLoR < B.rhoHiR)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hρ_eq : ρ = (1 - t) * rLo + t * rHi)
    (hquad_ok : (match B.coefs with
      | .lin _ _ => true
      | .quad a b d =>
        (((a.zip b).zip d).map fun (p : ((Int × Nat) × (Int × Nat)) × (Int × Nat)) =>
          bOfRat p.2.1 p.2.2).all (·.ok)) = true)
    (hok : (eval1DSagTheta B bLo bHi bcMid b1mcMid bBandW).ok = true)
    (hbBandW_def : bBandW = bSub (bOfRat B.rhoHiN B.rhoHiD) (bOfRat B.rhoLoN B.rhoLoD))
    (hρ_sag_ineq :
      (1 - t) * gap1D (evalUBasis B rLo) rLo cMid + t * gap1D (evalUBasis B rHi) rHi cMid -
        2 * (1 - 2 * cMid) ^ 2 * sagH +
        ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
          (fun p => p.2 * psiCheb p.1 cMid)).sum -
        ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
          t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psiPower p.1 cMid)).sum) -
        ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rLo).drop B.powersQ.length)).map
            (fun p => p.2 * psiCheb p.1 cMid)).sum +
          t * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rHi).drop B.powersQ.length)).map
            (fun p => p.2 * psiCheb p.1 cMid)).sum) ≤
      gap1D (evalUBasis B ρ) ρ cMid) :
    ∃ S_th : ℝ, (eval1DSagTheta B bLo bHi bcMid b1mcMid bBandW).contains S_th ∧
      ((1 - t) * gap1D (evalUBasis B rLo) rLo cMid + t * gap1D (evalUBasis B rHi) rHi cMid -
        2 * (1 - 2 * cMid) ^ 2 * sagH - S_th ≤ gap1D (evalUBasis B ρ) ρ cMid) := by
  unfold eval1DSagTheta at hok ⊢
  cases hcoef : B.coefs with
  | lin thLo thHi =>
    simp only [hcoef] at hok ⊢
    refine ⟨0, b0_sound, ?_⟩
    have hth := thetaAt_lin_eq_1d B thLo thHi hcoef hband hρ_eq
    have hlen := thetaAt_length_eq_1d B rLo rHi
    have hlen_drop : ((B.thetaAt rLo).drop B.powersQ.length).length =
        ((B.thetaAt rHi).drop B.powersQ.length).length := by simp [hlen]
    have hp := zip_sum_linear_1d B.powersQ (fun q => psiPower q cMid) (1 - t) t
      (B.thetaAt rLo) (B.thetaAt rHi) hlen
    have hc_sum := zip_sum_linear_1d ((List.range B.mMax).map (· + 1)) (fun m => psiCheb m cMid)
      (1 - t) t ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length)
      hlen_drop
    rw [hth, ← hp, list_drop_zipWith_1d, ← hc_sum] at hρ_sag_ineq
    linarith only [hρ_sag_ineq]
  | quad a b d =>
    simp only [hcoef] at hok hquad_ok ⊢
    have hD_all : (((a.zip b).zip d).map fun p => bOfRat p.2.1 p.2.2).all (·.ok) = true := hquad_ok
    have hD_f2_aux : List.Forall₂ Ball48.contains
        (((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2))
        (((a.zip b).zip d).map (fun p => pairToReal p.2)) := by
      generalize ((a.zip b).zip d) = xs at hD_all ⊢
      induction xs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.all_cons, Bool.and_eq_true, List.forall₂_cons] at hD_all ⊢
        exact ⟨(bOfRat_sound hd.2.1 hd.2.2 hD_all.1).2, ih hD_all.2⟩
    set bdList := ((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)
    set dReal := (((a.zip b).zip d).map (fun p => pairToReal p.2))
    have hD_f2 : List.Forall₂ Ball48.contains bdList dReal := hD_f2_aux
    have hm_th := bMul_ok_imp hok
    have hm_rr := bMul_ok_imp hm_th.1
    have ha_sag := bAdd_ok_imp hm_th.2
    have hpw_ok := ha_sag.1
    have hch_ok := ha_sag.2
    have hdiv_r := bDiv_ok_imp hm_rr.1
    have hbw_ok : bBandW.ok = true := hdiv_r.2
    have hbw_c : bBandW.contains (B.rhoHiR - B.rhoLoR) := by
      rw [hbBandW_def] at hbw_ok ⊢
      have hbw_sub := bSub_ok_imp hbw_ok
      exact bSub_sound (bOfRat_sound B.rhoHiN B.rhoHiD hbw_sub.1).2
        (bOfRat_sound B.rhoLoN B.rhoLoD hbw_sub.2).2 hbw_ok
    have hdr_c2 : (bSub bHi bLo).contains (rHi - rLo) :=
      bSub_sound hrHi_c hrLo_c hdiv_r.1
    set ratioR : ℝ := (rHi - rLo) / (B.rhoHiR - B.rhoLoR)
    have hratio_c : (bDiv (bSub bHi bLo) bBandW).contains ratioR :=
      (bDiv_sound hdr_c2 hbw_c hm_rr.1).2
    have hratio2_c : (bMul (bDiv (bSub bHi bLo) bBandW) (bDiv (bSub bHi bLo) bBandW)).contains
        (ratioR * ratioR) :=
      bMul_sound hratio_c hratio_c hm_th.1
    set bcc := bMul bcMid b1mcMid
    set b8cc := bMul (bOfRat 8 1) bcc
    have hbcc_c : bcc.ok = true → bcc.contains (cMid * (1 - cMid)) := fun h =>
      bMul_sound hbcMid_c hb1mcMid_c h
    have h8cc_c : b8cc.ok = true → b8cc.contains (8 * (cMid * (1 - cMid))) := fun h =>
      let hm := bMul_ok_imp h
      have h8 : (bOfRat 8 1).contains (8 : ℝ) := by simpa using (bOfRat_sound 8 1 hm.1).2
      bMul_sound h8 (hbcc_c hm.2) h
    have hpw_ex : ∃ M_pw : ℝ,
        (eval1DPwSag B.powers bcMid b1mcMid b8cc bdList).contains M_pw ∧
        |((B.powersQ.zip dReal).map (fun p => p.2 * psiPower p.1 cMid)).sum| ≤ M_pw := by
      unfold MidRhoBasis.powersQ
      exact eval1DPwSag_sound B.powers bcMid b1mcMid b8cc bdList dReal
        hbcMid_c hcMid0 hcMid1 hb1mcMid_c h8cc_c hD_f2 hpw_ok
    have hch_ex : ∃ M_ch : ℝ,
        (eval1DChSag B.mMax B.powers.length bcMid b1mcMid bcc b8cc bdList).contains M_ch ∧
        |((((List.range B.mMax).map (· + 1)).zip (dReal.drop B.powersQ.length)).map
          (fun p => p.2 * psiCheb p.1 cMid)).sum| ≤ M_ch := by
      unfold MidRhoBasis.powersQ
      rw [List.length_map]
      exact eval1DChSag_sound B.mMax B.powers.length bcMid b1mcMid bcc b8cc bdList dReal
        hbcMid_c hb1mcMid_c hbcc_c h8cc_c hD_f2 hch_ok
    obtain ⟨M_ch, hM_ch_c, hM_ch_ge⟩ := hch_ex
    obtain ⟨M_pw, hM_pw_c, hM_pw_ge⟩ := hpw_ex
    refine ⟨ratioR * ratioR * (M_pw + M_ch),
      bMul_sound hratio2_c (bAdd_sound hM_pw_c hM_ch_c hm_th.2) hok, ?_⟩
    set hw := (B.rhoHiR - B.rhoLoR) / 2
    set mid := (B.rhoLoR + B.rhoHiR) / 2
    set sLo := (rLo - mid) / hw
    set sHi := (rHi - mid) / hw
    set α := t * (1 - t) * (sHi - sLo) ^ 2
    have hth_q := thetaAt_quad_eq_1d B a b d hcoef hband hρ_eq
    dsimp only at hth_q
    have hlen := thetaAt_length_eq_1d B rLo rHi
    have hlen_d : (List.zipWith (fun x y => (1 - t) * x + t * y)
        (B.thetaAt rLo) (B.thetaAt rHi)).length = dReal.length := by
      unfold MidRhoBasis.thetaAt; rw [hcoef]; simp [dReal]
    have hlen_drop : ((B.thetaAt rLo).drop B.powersQ.length).length =
        ((B.thetaAt rHi).drop B.powersQ.length).length := by simp [hlen]
    have hlen_lo_d : (B.thetaAt rLo).length = dReal.length := by
      simpa [List.length_zipWith, hlen] using hlen_d
    have hlen_drop_d : (List.zipWith (fun x y => (1 - t) * x + t * y)
        ((B.thetaAt rLo).drop B.powersQ.length)
        ((B.thetaAt rHi).drop B.powersQ.length)).length =
        (dReal.drop B.powersQ.length).length := by
      simp only [List.length_zipWith, List.length_drop, ← hlen, hlen_lo_d, min_self]
    have hp_q := zip_sum_linear_1d B.powersQ (fun q => psiPower q cMid) 1 (-α)
      (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
      dReal hlen_d
    have hp_lin := zip_sum_linear_1d B.powersQ (fun q => psiPower q cMid) (1 - t) t
      (B.thetaAt rLo) (B.thetaAt rHi) hlen
    have hc_q := zip_sum_linear_1d ((List.range B.mMax).map (· + 1)) (fun m => psiCheb m cMid)
      1 (-α)
      (List.zipWith (fun x y => (1 - t) * x + t * y)
        ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length))
      (dReal.drop B.powersQ.length) hlen_drop_d
    have hc_lin := zip_sum_linear_1d ((List.range B.mMax).map (· + 1)) (fun m => psiCheb m cMid)
      (1 - t) t
      ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length) hlen_drop
    have hz1 : List.zipWith (fun x y => x - α * y)
        (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
        dReal =
        List.zipWith (fun x y => 1 * x + (-α) * y)
          (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
          dReal := by
      refine congrArg (fun f => List.zipWith f _ dReal) (funext fun x => funext fun y => by ring)
    have hz2 : List.zipWith (fun x y => x - α * y)
        (List.zipWith (fun x y => (1 - t) * x + t * y)
          ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length))
        (dReal.drop B.powersQ.length) =
        List.zipWith (fun x y => 1 * x + (-α) * y)
          (List.zipWith (fun x y => (1 - t) * x + t * y)
            ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length))
          (dReal.drop B.powersQ.length) := by
      refine congrArg (fun f => List.zipWith f _ (dReal.drop B.powersQ.length))
        (funext fun x => funext fun y => by ring)
    have hsum_pw :
        ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psiPower p.1 cMid)).sum =
        (1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
          t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psiPower p.1 cMid)).sum -
          α * ((B.powersQ.zip dReal).map (fun p => p.2 * psiPower p.1 cMid)).sum := by
      rw [hth_q, hz1, hp_q, hp_lin]; ring
    have hsum_ch :
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
          (fun p => p.2 * psiCheb p.1 cMid)).sum =
        (1 - t) * ((((List.range B.mMax).map (· + 1)).zip
            ((B.thetaAt rLo).drop B.powersQ.length)).map (fun p => p.2 * psiCheb p.1 cMid)).sum +
          t * ((((List.range B.mMax).map (· + 1)).zip
            ((B.thetaAt rHi).drop B.powersQ.length)).map (fun p => p.2 * psiCheb p.1 cMid)).sum -
          α * ((((List.range B.mMax).map (· + 1)).zip (dReal.drop B.powersQ.length)).map
            (fun p => p.2 * psiCheb p.1 cMid)).sum := by
      rw [hth_q, list_drop_zipWith_1d, list_drop_zipWith_1d, hz2, hc_q, hc_lin]; ring
    have hhw_ne : B.rhoHiR - B.rhoLoR ≠ 0 := (sub_pos.mpr hband).ne'
    have hα_eq : α = 4 * (t * (1 - t)) * (ratioR * ratioR) := by
      dsimp [α, sLo, sHi, hw, ratioR]
      field_simp [hhw_ne]
      ring
    have hα_nn : 0 ≤ α := by
      rw [hα_eq]
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht0 (sub_nonneg.mpr ht1)))
        (mul_self_nonneg _)
    have hα_le : α ≤ ratioR * ratioR := by
      rw [hα_eq]
      have ht1t_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2)]
      have h4 : 4 * (t * (1 - t)) ≤ 1 := by linarith only [ht1t_le]
      exact (mul_le_mul_of_nonneg_right h4 (mul_self_nonneg _)).trans_eq (one_mul _)
    set S_pw := ((B.powersQ.zip dReal).map (fun p => p.2 * psiPower p.1 cMid)).sum
    set S_ch := ((((List.range B.mMax).map (· + 1)).zip (dReal.drop B.powersQ.length)).map
      (fun p => p.2 * psiCheb p.1 cMid)).sum
    have hα_bound : α * (S_pw + S_ch) ≤ ratioR * ratioR * (M_pw + M_ch) := by
      have h1 : α * (S_pw + S_ch) ≤ α * (M_pw + M_ch) :=
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((abs_add_le S_pw S_ch).trans (add_le_add hM_pw_ge hM_ch_ge)))
          hα_nn
      have hM_nn : 0 ≤ M_pw + M_ch :=
        (add_nonneg (abs_nonneg S_pw) (abs_nonneg S_ch)).trans (add_le_add hM_pw_ge hM_ch_ge)
      exact h1.trans (mul_le_mul_of_nonneg_right hα_le hM_nn)
    rw [hsum_pw, hsum_ch] at hρ_sag_ineq
    have hS_eq :
        (1 - t) * gap1D (evalUBasis B rLo) rLo cMid + t * gap1D (evalUBasis B rHi) rHi cMid -
          2 * (1 - 2 * cMid) ^ 2 * sagH +
          ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
            t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psiPower p.1 cMid)).sum -
            α * S_pw) +
          ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rLo).drop B.powersQ.length)).map (fun p => p.2 * psiCheb p.1 cMid)).sum +
            t * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rHi).drop B.powersQ.length)).map (fun p => p.2 * psiCheb p.1 cMid)).sum -
            α * S_ch) -
          ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
            t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psiPower p.1 cMid)).sum) -
          ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rLo).drop B.powersQ.length)).map (fun p => p.2 * psiCheb p.1 cMid)).sum +
            t * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rHi).drop B.powersQ.length)).map (fun p => p.2 * psiCheb p.1 cMid)).sum) =
        (1 - t) * gap1D (evalUBasis B rLo) rLo cMid + t * gap1D (evalUBasis B rHi) rHi cMid -
          2 * (1 - 2 * cMid) ^ 2 * sagH - α * (S_pw + S_ch) := by
      dsimp [S_pw, S_ch]; ring
    rw [hS_eq] at hρ_sag_ineq
    linarith only [hρ_sag_ineq, hα_bound]

private lemma eval1DMvt_sound (B : MidRhoBasis) (bTh : List Ball48) (bρ bc' b1mc : Ball48)
    {ρ c cMid : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hbc' : bc'.contains c) (hbc'_ok : bc'.ok = true)
    (hc_lo_pos : 0 < ballLoR bc') (hc_hi_lt1 : ballHiR bc' < 1)
    (hcMid_bds : ballLoR bc' ≤ cMid ∧ cMid ≤ ballHiR bc')
    (h1mc_sub_ok : (bSub b1 bc').ok = true)
    (hb1mc_eq : b1mc = bClamp01 (bSub b1 bc'))
    (hcMid_eq : cMid = bCenterReal bc')
    (hok : (eval1DMvt B bTh bρ bc' b1mc).ok = true) :
    (eval1DMvt B bTh bρ bc' b1mc).contains
      (gap1D (evalUBasis B ρ) ρ c - gap1D (evalUBasis B ρ) ρ cMid) := by
  unfold eval1DMvt at hok ⊢
  dsimp only at hok ⊢
  have hm_mvt := bMul_ok_imp hok
  have ha_gp := bAdd_ok_imp hm_mvt.1
  have hs_gp1 := bSub_ok_imp ha_gp.1
  have hs_gp2 := bSub_ok_imp hs_gp1.1
  have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho bρ)).ok = true := by
    dsimp [bEvalU'OfT2] at hs_gp2
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hs_gp2.1).1).2).1
  have hbH_ok : (bHRho bρ).ok = true := bEvalUT2_ok_imp_bH hbt2_ok
  have hH := bHRho_sound hρ hρ1 hbH_ok
  have ht2 := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
  have hf' : ∀ ξ, ballLoR bc' ≤ ξ → ξ ≤ ballHiR bc' →
      (bAdd (bSub (bSub (bEvalU'OfT2 B.powers B.mMax bTh (bEvalUT2 B.powers B.mMax bTh (bHRho bρ)) bc')
        (bEvalU'OfT2 B.powers B.mMax bTh (bEvalUT2 B.powers B.mMax bTh (bHRho bρ)) b1mc))
        (bDiv b1 (bMul b2 (bSqrt bc'))))
        (bDiv b1 (bMul b2 (bSqrt b1mc)))).contains (gap1D' B ρ ξ) := by
    intro ξ hξ_lo hξ_hi
    have hξ0 : 0 < ξ := lt_of_lt_of_le hc_lo_pos hξ_lo
    have hξ1 : ξ < 1 := lt_of_le_of_lt hξ_hi hc_hi_lt1
    have hξ_b : bc'.contains ξ :=
      Ball48.contains_of_between (ballLoR_contains hbc'_ok) (ballHiR_contains hbc'_ok) hξ_lo hξ_hi
    have h1mξ_b : b1mc.contains (1 - ξ) := by
      rw [hb1mc_eq]
      exact bClamp01_sound (bSub_sound b1_sound hξ_b h1mc_sub_ok) (by linarith only [hξ1]) (by linarith only [hξ0])
    have hu'1 := bEvalU'OfT2_sound B.powers B.mMax hTh ht2 hξ_b hξ0.le hs_gp2.1
    have hu'2 := bEvalU'OfT2_sound B.powers B.mMax hTh ht2 h1mξ_b (by linarith only [hξ1]) hs_gp2.2
    have hs1 := (bDiv_sound b1_sound
      (bMul_sound b2_sound (bSqrt_sound hξ_b (bMul_ok_imp (bDiv_ok_imp hs_gp1.2).2).2).2
        (bDiv_ok_imp hs_gp1.2).2) hs_gp1.2).2
    have hs2' := (bDiv_sound b1_sound
      (bMul_sound b2_sound (bSqrt_sound h1mξ_b (bMul_ok_imp (bDiv_ok_imp ha_gp.2).2).2).2
        (bDiv_ok_imp ha_gp.2).2) ha_gp.2).2
    have hr := bAdd_sound (bSub_sound (bSub_sound hu'1 hu'2 hs_gp1.1) hs1 ha_gp.1) hs2' hm_mvt.1
    unfold gap1D' MidRhoBasis.powersQ
    convert hr using 1
  have hc_bds : ballLoR bc' ≤ c ∧ c ≤ ballHiR bc' := ballLoR_le_and_le_ballHiR hbc'
  have hd_gap : ∀ ξ, ballLoR bc' ≤ ξ → ξ ≤ ballHiR bc' →
      HasDerivAt (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ ξ) ξ := fun ξ h1 h2 =>
    hasDerivAt_gap1D B ρ (lt_of_lt_of_le hc_lo_pos h1) (lt_of_le_of_lt h2 hc_hi_lt1)
  have hΔc : (bDelta bc').contains (c - cMid) := hcMid_eq ▸ bDelta_contains hbc'
  rcases lt_trichotomy cMid c with hlt | heq | hgt
  · have hcont : ContinuousOn (gap1D (evalUBasis B ρ) ρ) (Set.Icc cMid c) := fun y hy =>
      (hd_gap y (le_trans hcMid_bds.1 hy.1) (le_trans hy.2 hc_bds.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo cMid c, HasDerivAt (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ y) y :=
      fun y hy => hd_gap y (le_trans hcMid_bds.1 hy.1.le) (le_trans hy.2.le hc_bds.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ)
      hlt hcont hderiv
    have hval : gap1D (evalUBasis B ρ) ρ c - gap1D (evalUBasis B ρ) ρ cMid =
        gap1D' B ρ ξ * (c - cMid) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [hval]
    exact bMul_sound (hf' ξ (le_trans hcMid_bds.1 hξ.1.le) (le_trans hξ.2.le hc_bds.2)) hΔc hok
  · subst heq
    have hval : gap1D (evalUBasis B ρ) ρ cMid - gap1D (evalUBasis B ρ) ρ cMid =
        gap1D' B ρ cMid * (cMid - cMid) := by ring
    rw [hval]
    exact bMul_sound (hf' cMid hcMid_bds.1 hcMid_bds.2) hΔc hok
  · have hcont : ContinuousOn (gap1D (evalUBasis B ρ) ρ) (Set.Icc c cMid) := fun y hy =>
      (hd_gap y (le_trans hc_bds.1 hy.1) (le_trans hy.2 hcMid_bds.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo c cMid, HasDerivAt (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ y) y :=
      fun y hy => hd_gap y (le_trans hc_bds.1 hy.1.le) (le_trans hy.2.le hcMid_bds.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ)
      hgt hcont hderiv
    have hval : gap1D (evalUBasis B ρ) ρ c - gap1D (evalUBasis B ρ) ρ cMid =
        gap1D' B ρ ξ * (c - cMid) := by
      have hmul : gap1D' B ρ ξ * (cMid - c) =
          gap1D (evalUBasis B ρ) ρ cMid - gap1D (evalUBasis B ρ) ρ c := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      linarith only [hmul]
    rw [hval]
    exact bMul_sound (hf' ξ (le_trans hc_bds.1 hξ.1.le) (le_trans hξ.2.le hcMid_bds.2)) hΔc hok

set_option maxRecDepth 8192 in
/-- Soundness of `eval1DCombinedMVTPred` (`0 < gap1D (evalUBasis B ρ) ρ c`). -/
theorem eval1DCombinedMVTPred_sound
    (B : MidRhoBasis) {bc bρ : Ball48} {c ρ : ℝ}
    (hc : bc.contains c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hok : eval1DCombinedMVTPred B bc bρ = true) :
    0 < gap1D (evalUBasis B ρ) ρ c := by
  unfold eval1DCombinedMVTPred at hok
  dsimp only at hok
  set bc' := bClamp01 bc
  set b1mc := bClamp01 (bSub b1 bc')
  set bcMid := bCenter bc'
  set b1mcMid := bSub b1 bcMid
  set bLo := bEndLo bρ
  set bHi := bEndHi bρ
  set bBandW := bSub (bOfRat B.rhoHiN B.rhoHiD) (bOfRat B.rhoLoN B.rhoLoD)
  cases hguards : (bIsPos bc' && bIsPos b1mc && bIsPos (bSub b1 bc') &&
      bIsPos (bAdd b1 bLo) && bIsPos (bSub b1 bHi) && bIsPos bBandW)
  · simp only [hguards, Bool.not_false, ↓reduceIte] at hok
    exact eval1DFastPred_sound B hc hc0 hc1 hρ hρ1 hok
  · simp only [hguards, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hg5 := (Bool.and_eq_true _ _).mp hguards
    have hg4 := (Bool.and_eq_true _ _).mp hg5.1
    have hg3 := (Bool.and_eq_true _ _).mp hg4.1
    have hg2 := (Bool.and_eq_true _ _).mp hg3.1
    have hg1 := (Bool.and_eq_true _ _).mp hg2.1
    set bThLo := B.bThetaOfBall bLo
    set bThHi := B.bThetaOfBall bHi
    set bTh := B.bThetaOfBall bρ
    set bQuadOk : Bool := match B.coefs with
      | .lin _ _ => true
      | .quad a b d =>
        (((a.zip b).zip d).map fun (p : ((Int × Nat) × (Int × Nat)) × (Int × Nat)) =>
          bOfRat p.2.1 p.2.2).all (·.ok)
    cases hth_ok : (bThLo.all (·.ok) && bThHi.all (·.ok) && bTh.all (·.ok) && bQuadOk)
    · simp only [hth_ok, Bool.not_false, ↓reduceIte] at hok
      exact eval1DFastPred_sound B hc hc0 hc1 hρ hρ1 hok
    · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      split_ifs at hok with htot_pos
      · have hth3 := (Bool.and_eq_true _ _).mp hth_ok
        have hth2 := (Bool.and_eq_true _ _).mp hth3.1
        have hth1 := (Bool.and_eq_true _ _).mp hth2.1
        have htot_ok := bIsPos_ok_imp htot_pos
        have ha_tot := bAdd_ok_imp htot_ok
        have hs_theta := bSub_ok_imp ha_tot.1
        have hs_rho := bSub_ok_imp hs_theta.1
        have hbgMid_ok := hs_rho.1
        have hSagHRho_ok := hs_rho.2
        have hSagTheta_ok := hs_theta.2
        have hbMvt_ok := ha_tot.2
        have hbc' := bClamp01_sound hc hc0 hc1
        have hbc'_ok := bIsPos_ok_imp hg1.1
        have hb1mc_ok := bIsPos_ok_imp hg1.2
        have h1mc_sub_ok : (bSub b1 bc').ok = true := bClamp01_ok_imp hb1mc_ok
        have hc_lo_pos : 0 < ballLoR bc' := ballLoR_pos_of_bIsPos hg1.1
        have hc_hi_lt1 : ballHiR bc' < 1 := by
          have hs := bSub_sound b1_sound (ballHiR_contains hbc'_ok) (bIsPos_ok_imp hg2.2)
          have hpos := bIsPos_sound hg2.2 hs
          linarith
        set cMid : ℝ := bCenterReal bc'
        have hcMid_bds : ballLoR bc' ≤ cMid ∧ cMid ≤ ballHiR bc' :=
          ballLoR_le_center_le_ballHiR bc'
        have hcMid0 : 0 < cMid := lt_of_lt_of_le hc_lo_pos hcMid_bds.1
        have hcMid1 : cMid < 1 := lt_of_le_of_lt hcMid_bds.2 hc_hi_lt1
        have hbcMid_c : bcMid.contains cMid := bCenter_contains hbc'_ok
        have hb1mcMid_ok : b1mcMid.ok = true := eval1DBgMid_b1mcMid_ok B bThLo bThHi bLo bHi bcMid b1mcMid hbgMid_ok
        have hb1mcMid_c : b1mcMid.contains (1 - cMid) :=
          bSub_sound b1_sound hbcMid_c hb1mcMid_ok
        have hbLo_ok : bLo.ok = true := (bAdd_ok_imp (bIsPos_ok_imp hg3.2)).2
        have hbHi_ok : bHi.ok = true := (bSub_ok_imp (bIsPos_ok_imp hg4.2)).2
        set rLo : ℝ := ballLoR bρ
        set rHi : ℝ := ballHiR bρ
        have hrLo_c : bLo.contains rLo := bEndLo_contains hbLo_ok
        have hrHi_c : bHi.contains rHi := bEndHi_contains hbHi_ok
        have hrLo_gt_m1 : -1 < rLo := by
          have hpos := bIsPos_sound hg3.2 (bAdd_sound b1_sound hrLo_c (bIsPos_ok_imp hg3.2))
          linarith
        have hrHi_lt_1 : rHi < 1 := by
          have hpos := bIsPos_sound hg4.2 (bSub_sound b1_sound hrHi_c (bIsPos_ok_imp hg4.2))
          linarith
        have hr_bds : rLo ≤ ρ ∧ ρ ≤ rHi := ballLoR_le_and_le_ballHiR hρ
        have hrLo_le_hi : rLo ≤ rHi := le_trans hr_bds.1 hr_bds.2
        have hrLo_abs : |rLo| ≤ 1 := abs_le.mpr ⟨hrLo_gt_m1.le, by linarith⟩
        have hrHi_abs : |rHi| ≤ 1 := abs_le.mpr ⟨by linarith, hrHi_lt_1.le⟩
        have hband : B.rhoLoR < B.rhoHiR := by
          have hbw_ok := bIsPos_ok_imp hg5.2
          have hbw_sub := bSub_ok_imp hbw_ok
          have hlo := (bOfRat_sound B.rhoLoN B.rhoLoD hbw_sub.2).2
          have hhi := (bOfRat_sound B.rhoHiN B.rhoHiD hbw_sub.1).2
          have hpos := bIsPos_sound hg5.2 (bSub_sound hhi hlo hbw_ok)
          unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
          linarith
        have hThLo := bThetaOfBall_sound B hrLo_c hth1.1
        have hThHi := bThetaOfBall_sound B hrHi_c hth1.2
        have hbgMid_c := eval1DBgMid_sound B bThLo bThHi bLo bHi bcMid b1mcMid
          hThLo hThHi hrLo_c hrLo_abs hrHi_c hrHi_abs hbcMid_c hcMid0.le hb1mcMid_c (by linarith) hbgMid_ok
        set pA : ℝ := (1 + rLo) / 2
        set dB : ℝ := (1 - rHi) / 2
        set sagH : ℝ := ((rHi - rLo) ^ 2 / 256) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB))
        have hSagHRho_c := eval1DSagHRho_sound bLo bHi bcMid hrLo_c hrHi_c hbcMid_c hSagHRho_ok
        set t : ℝ := if rLo = rHi then 0 else (ρ - rLo) / (rHi - rLo)
        have ht0 : 0 ≤ t := by
          by_cases heq : rLo = rHi
          · simp [t, heq]
          · simp only [t, heq, ↓reduceIte]
            exact div_nonneg (sub_nonneg.mpr hr_bds.1) (sub_pos.mpr (lt_of_le_of_ne hrLo_le_hi heq)).le
        have ht1 : t ≤ 1 := by
          by_cases heq : rLo = rHi
          · simp [t, heq]
          · simp only [t, heq, ↓reduceIte]
            exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hrLo_le_hi heq))).mpr (by linarith [hr_bds.2])
        have hρ_eq : ρ = (1 - t) * rLo + t * rHi := by
          by_cases heq : rLo = rHi
          · have hρeq : ρ = rLo := le_antisymm (heq ▸ hr_bds.2) hr_bds.1
            simp [t, heq, hρeq]
          · have hden : rHi - rLo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
            simp only [t, heq, ↓reduceIte]
            field_simp [hden]; ring
        have hmin_le : Min.min (gap1D (evalUBasis B rLo) rLo cMid) (gap1D (evalUBasis B rHi) rHi cMid) ≤
            (1 - t) * gap1D (evalUBasis B rLo) rLo cMid + t * gap1D (evalUBasis B rHi) rHi cMid := by
          have h1 : Min.min (gap1D (evalUBasis B rLo) rLo cMid) (gap1D (evalUBasis B rHi) rHi cMid) ≤
              gap1D (evalUBasis B rLo) rLo cMid := min_le_left _ _
          have h2 : Min.min (gap1D (evalUBasis B rLo) rLo cMid) (gap1D (evalUBasis B rHi) rHi cMid) ≤
              gap1D (evalUBasis B rHi) rHi cMid := min_le_right _ _
          nlinarith only [h1, h2, ht0, ht1]
        have hsagH_bds := hRho_sag_bound hrLo_gt_m1 hr_bds.1 hr_bds.2 hrHi_lt_1
        have hΔh_le : hRho ρ - ((1 - t) * hRho rLo + t * hRho rHi) ≤ sagH := by
          simpa [t, pA, dB, sagH] using hsagH_bds.2
        have hρ_sag_ineq :
            (1 - t) * gap1D (evalUBasis B rLo) rLo cMid + t * gap1D (evalUBasis B rHi) rHi cMid -
              2 * (1 - 2 * cMid) ^ 2 * sagH +
              ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
              ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
                (fun p => p.2 * psiCheb p.1 cMid)).sum -
              ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
                t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psiPower p.1 cMid)).sum) -
              ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rLo).drop B.powersQ.length)).map
                  (fun p => p.2 * psiCheb p.1 cMid)).sum +
                t * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rHi).drop B.powersQ.length)).map
                  (fun p => p.2 * psiCheb p.1 cMid)).sum) ≤
            gap1D (evalUBasis B ρ) ρ cMid := by
          have h0 : 0 ≤ 2 * (1 - 2 * cMid) ^ 2 := by positivity
          have hmul : 2 * (1 - 2 * cMid) ^ 2 * (hRho ρ - ((1 - t) * hRho rLo + t * hRho rHi)) ≤
              2 * (1 - 2 * cMid) ^ 2 * sagH :=
            mul_le_mul_of_nonneg_left hΔh_le h0
          have hdiff :
              gap1D (evalUBasis B ρ) ρ cMid -
                ((1 - t) * gap1D (evalUBasis B rLo) rLo cMid + t * gap1D (evalUBasis B rHi) rHi cMid -
                  2 * (1 - 2 * cMid) ^ 2 * sagH +
                  ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
                  ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
                    (fun p => p.2 * psiCheb p.1 cMid)).sum -
                  ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psiPower p.1 cMid)).sum +
                    t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psiPower p.1 cMid)).sum) -
                  ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rLo).drop B.powersQ.length)).map
                      (fun p => p.2 * psiCheb p.1 cMid)).sum +
                    t * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rHi).drop B.powersQ.length)).map
                      (fun p => p.2 * psiCheb p.1 cMid)).sum)) =
              2 * (1 - 2 * cMid) ^ 2 * sagH -
                2 * (1 - 2 * cMid) ^ 2 * (hRho ρ - ((1 - t) * hRho rLo + t * hRho rHi)) := by
            rw [gap1D_decomp B ρ cMid, gap1D_decomp B rLo cMid, gap1D_decomp B rHi cMid]
            ring
          linarith only [hmul, hdiff]
        obtain ⟨S_th, hSagTheta_c, hSagTheta_le⟩ := eval1DSagTheta_sound B bLo bHi bcMid b1mcMid bBandW
          hrLo_c hrHi_c hbcMid_c hcMid0 hcMid1 hb1mcMid_c hband ht0 ht1 hρ_eq
          hth3.2 hSagTheta_ok rfl hρ_sag_ineq
        have hTh := bThetaOfBall_sound B hρ hth2.2
        have hbBase_c := bSub_sound (bSub_sound hbgMid_c hSagHRho_c hs_theta.1) hSagTheta_c ha_tot.1
        have hbase_le : Min.min (gap1D (evalUBasis B rLo) rLo cMid) (gap1D (evalUBasis B rHi) rHi cMid) -
            2 * (1 - 2 * cMid) ^ 2 * sagH - S_th ≤ gap1D (evalUBasis B ρ) ρ cMid := by
          linarith only [hmin_le, hSagTheta_le]
        have hΔgap_c := eval1DMvt_sound B bTh bρ bc' b1mc hTh hρ hρ1 hbc' hbc'_ok
          hc_lo_pos hc_hi_lt1 hcMid_bds h1mc_sub_ok rfl rfl hbMvt_ok
        have hmvt_c := bAdd_sound hbBase_c hΔgap_c htot_ok
        have hpos := bIsPos_sound htot_pos hmvt_c
        dsimp [sagH, pA, dB] at hbase_le
        linarith only [hbase_le, hpos]
      · exact eval1DFastPred_sound B hc hc0 hc1 hρ hρ1 hok

/-! ### 5. Combined `f2` 1D MVT + `ρ`-Endpoint Predicate (`eval1DF2CombinedPred`) -/

private def bChebF2QuadSagSum (b2x b2x1m bc_p bc_q bc_pp : Ball48) :
    List Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 →
    Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 →
    Ball48 → Ball48 → Ball48 → Ball48
  | [], _t0, _t1, _p0, _p1, _pp0, _pp1, _u0, _u1, _q0, _q1, _qq0, _qq1, _z0, _z1, acc => acc
  | bd :: rest, t0, t1, p0, p1, pp0, pp1, u0, u1, q0, q1, qq0, qq1, z0, z1, acc =>
    let phi2C := bAdd (bAdd (bMul (bNeg b2) t1) (bMul bc_p p1)) (bMul bc_pp pp1)
    let phi2_1mC := bAdd (bAdd (bMul (bNeg b2) u1) (bMul bc_q q1)) (bMul bc_pp qq1)
    let phiHalf16 := bMul b4 z1
    let psi2 := bAdd (bAdd phi2C phi2_1mC) phiHalf16
    let term := bAbsMax (bMul bd psi2)
    let t2 := bSub (bMul b2x t1) t0
    let p2 := bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0
    let pp2 := bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0
    let u2 := bSub (bMul b2x1m u1) u0
    let q2 := bSub (bAdd (bMul b2 u1) (bMul b2x1m q1)) q0
    let qq2 := bSub (bAdd (bMul b4 q1) (bMul b2x1m qq1)) qq0
    let z2 := bNeg z0
    bChebF2QuadSagSum b2x b2x1m bc_p bc_q bc_pp rest
      t1 t2 p1 p2 pp1 pp2 u1 u2 q1 q2 qq1 qq2 z1 z2 (bAdd acc term)

private def eval1DF2BgMid (B : MidRhoBasis) (bThLo bThHi : List Ball48)
    (bLo bHi bcMid b1mcMid : Ball48) : Ball48 :=
  let bHLo := bHRho bLo
  let bt2Lo := bEvalUT2 B.powers B.mMax bThLo bHLo
  let bu2LoC := bEvalU''OfT2 B.powers B.mMax bThLo bt2Lo bcMid
  let bu2Lo1mC := bEvalU''OfT2 B.powers B.mMax bThLo bt2Lo b1mcMid
  let bHHi := bHRho bHi
  let bt2Hi := bEvalUT2 B.powers B.mMax bThHi bHHi
  let bu2HiC := bEvalU''OfT2 B.powers B.mMax bThHi bt2Hi bcMid
  let bu2Hi1mC := bEvalU''OfT2 B.powers B.mMax bThHi bt2Hi b1mcMid
  let bs1 := bDiv b1 (bMul bcMid (bSqrt bcMid))
  let bs2 := bDiv b1 (bMul b1mcMid (bSqrt b1mcMid))
  let bsqrtTerm := bMul b1_4 (bAdd bs1 bs2)
  let bg2Lo := bAdd (bAdd bu2LoC bu2Lo1mC) bsqrtTerm
  let bg2Hi := bAdd (bAdd bu2HiC bu2Hi1mC) bsqrtTerm
  bMin bg2Lo bg2Hi

private def eval1DF2SagHRho (bLo bHi : Ball48) : Ball48 :=
  let bDr := bSub bHi bLo
  let bpA := bDiv (bAdd b1 bLo) b2
  let bdB := bDiv (bSub b1 bHi) b2
  bMul (bDiv (bMul bDr bDr) (bOfRat 16 1))
    (bAdd (bDiv b1 (bMul bpA (bSqrt bpA))) (bDiv b1 (bMul bdB (bSqrt bdB))))

private def eval1DF2PwSagTerm (bcMid b1mcMid : Ball48) (pb : (Nat × Nat) × Ball48) : Ball48 :=
  let bq := bOfDyadic pb.1
  let bqq1 := bMul bq (bSub bq b1)
  let phi2C := bMul bqq1 (bPowDyadicDiff bcMid pb.1 (2, 0))
  let phi2_1mC := bMul bqq1 (bPowDyadicDiff b1mcMid pb.1 (2, 0))
  let phiHalf := bSub (bPowDyadic b1_2 pb.1.1 pb.1.2) b1_2
  let psi2 := bAdd (bAdd phi2C phi2_1mC) (bMul (bOfRat 16 1) phiHalf)
  bAbsMax (bMul pb.2 psi2)

private def eval1DF2PwSag (powers : List (Nat × Nat)) (bcMid b1mcMid : Ball48)
    (bdList : List Ball48) : Ball48 :=
  bListSum ((powers.zip bdList).map (eval1DF2PwSagTerm bcMid b1mcMid))

private def eval1DF2ChSag (mMax numPowers : Nat) (bcMid b1mcMid : Ball48)
    (bdList : List Ball48) : Ball48 :=
  let bx := bSub b1 (bMul b2 bcMid)
  let bx1m := bSub b1 (bMul b2 b1mcMid)
  let bcc := bMul bcMid b1mcMid
  let b2x := bMul b2 bx
  let b2x1m := bMul b2 bx1m
  let bc_p := bNeg (bMul b4 bx)
  let bc_q := bNeg (bMul b4 bx1m)
  let bc_pp := bMul b4 bcc
  let bdCh := (bdList.drop numPowers).take mMax
  bChebF2QuadSagSum b2x b2x1m bc_p bc_q bc_pp bdCh
    b1 bx b0 b1 b0 b0 b1 bx1m b0 b1 b0 b0 b1 b0 b0

private def eval1DF2SagTheta (B : MidRhoBasis) (bLo bHi bcMid b1mcMid bBandW : Ball48) : Ball48 :=
  match B.coefs with
  | .lin _ _ => b0
  | .quad a b d =>
    let bDr := bSub bHi bLo
    let bdList := ((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)
    let pwSag := eval1DF2PwSag B.powers bcMid b1mcMid bdList
    let chSag := eval1DF2ChSag B.mMax B.powers.length bcMid b1mcMid bdList
    let bRatio := bDiv bDr bBandW
    bMul (bMul bRatio bRatio) (bAdd pwSag chSag)

private def eval1DF2Mvt (B : MidRhoBasis) (bTh : List Ball48) (bc' b1mc : Ball48) : Ball48 :=
  let bu3C := bEvalU3OfT2 B.powers B.mMax bTh bc'
  let bu3_1mC := bEvalU3OfT2 B.powers B.mMax bTh b1mc
  let bt1 := bDiv b1 (bMul (bMul bc' bc') (bSqrt bc'))
  let bt2 := bDiv b1 (bMul (bMul b1mc b1mc) (bSqrt b1mc))
  let bgap''' := bSub (bSub bu3C bu3_1mC) (bMul (bOfRat 3 8) (bSub bt1 bt2))
  bMul bgap''' (bDelta bc')

/-- Combined `O(dc + dr^2)` 1D second-derivative `f2` predicate using `ρ`-endpoint evaluation
    + `hRho`/`θ` sag + 1D `c`-MVT remainder around `cMid` via `f3 = gap1D'''`, falling back to
    `eval1DF2Pred` on guard failure. -/
def eval1DF2CombinedPred (B : MidRhoBasis) (bc bρ : Ball48) : Bool :=
  let bc' := bClamp01 bc
  let b1mc := bClamp01 (bSub b1 bc')
  let bcMid := bCenter bc'
  let b1mcMid := bSub b1 bcMid
  let bLo := bEndLo bρ
  let bHi := bEndHi bρ
  let bBandW := bSub (bOfRat B.rhoHiN B.rhoHiD) (bOfRat B.rhoLoN B.rhoLoD)
  if !(bIsPos bc' && bIsPos b1mc && bIsPos (bSub b1 bc') &&
       bIsPos (bAdd b1 bLo) && bIsPos (bSub b1 bHi) && bIsPos bBandW) then
    eval1DF2Pred B bc bρ
  else
    let bThLo := B.bThetaOfBall bLo
    let bThHi := B.bThetaOfBall bHi
    let bTh := B.bThetaOfBall bρ
    let bQuadOk := match B.coefs with
      | .lin _ _ => true
      | .quad a b d => (((a.zip b).zip d).map fun p => bOfRat p.2.1 p.2.2).all (·.ok)
    if !(bThLo.all (·.ok) && bThHi.all (·.ok) && bTh.all (·.ok) && bQuadOk) then
      eval1DF2Pred B bc bρ
    else
      let bg2Mid := eval1DF2BgMid B bThLo bThHi bLo bHi bcMid b1mcMid
      let bSagHRho := eval1DF2SagHRho bLo bHi
      let bSagTheta := eval1DF2SagTheta B bLo bHi bcMid b1mcMid bBandW
      let bMvt := eval1DF2Mvt B bTh bc' b1mc
      let bTotal := bAdd (bSub (bSub bg2Mid bSagHRho) bSagTheta) bMvt
      if bIsPos bTotal then true else eval1DF2Pred B bc bρ

private noncomputable def phi2Power (q : ℚ) (c : ℝ) : ℝ :=
  (q : ℝ) * ((q : ℝ) - 1) * c ^ ((q : ℝ) - 2)

private noncomputable def phi2Cheb (m : ℕ) (c : ℝ) : ℝ :=
  -2 * chebT m (1 - 2 * c) - 4 * (1 - 2 * c) * chebTp m (1 - 2 * c) +
    4 * (c * (1 - c)) * chebTpp m (1 - 2 * c)

private noncomputable def psi2Power (q : ℚ) (c : ℝ) : ℝ :=
  phi2Power q c + phi2Power q (1 - c) + 16 * phiHalfPower q

private noncomputable def psi2Cheb (m : ℕ) (c : ℝ) : ℝ :=
  phi2Cheb m c + phi2Cheb m (1 - c) + 16 * phiHalfCheb m

private lemma gap1D''_decomp (B : MidRhoBasis) (r c : ℝ) :
    gap1D'' B r c =
      8 - 16 * hRho r +
        (1 / 4) * (1 / (c * Real.sqrt c) + 1 / ((1 - c) * Real.sqrt (1 - c))) +
        ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * psi2Power p.1 c)).sum +
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 * psi2Cheb p.1 c)).sum := by
  unfold gap1D'' evalU'' evalUT2 psi2Power psi2Cheb phi2Power phi2Cheb
  dsimp only
  have h1 :
      ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - 2)))).sum +
        ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * (1 - c) ^ ((p.1 : ℝ) - 2)))).sum -
        (-16) * ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 * phiHalfPower p.1)).sum =
      ((B.powersQ.zip (B.thetaAt r)).map (fun p => p.2 *
        ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - 2) +
          (p.1 : ℝ) * ((p.1 : ℝ) - 1) * (1 - c) ^ ((p.1 : ℝ) - 2) +
          16 * phiHalfPower p.1))).sum := by
    have h := list_map_psi_sum (B.powersQ.zip (B.thetaAt r))
      (fun q => (q : ℝ) * ((q : ℝ) - 1) * c ^ ((q : ℝ) - 2))
      (fun q => (q : ℝ) * ((q : ℝ) - 1) * (1 - c) ^ ((q : ℝ) - 2))
      phiHalfPower (-16)
    simpa [sub_neg_eq_add, neg_mul] using h
  have h2 :
      ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) - 4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
            4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum +
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * (1 - c)) - 4 * (1 - 2 * (1 - c)) * chebTp p.1 (1 - 2 * (1 - c)) +
            4 * ((1 - c) * (1 - (1 - c))) * chebTpp p.1 (1 - 2 * (1 - c))))).sum -
        (-16) * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
            (fun p => p.2 * phiHalfCheb p.1)).sum =
      ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length)).map
          (fun p => p.2 *
            ((-2 * chebT p.1 (1 - 2 * c) - 4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
              4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)) +
              (-2 * chebT p.1 (1 - 2 * (1 - c)) - 4 * (1 - 2 * (1 - c)) * chebTp p.1 (1 - 2 * (1 - c)) +
              4 * ((1 - c) * (1 - (1 - c))) * chebTpp p.1 (1 - 2 * (1 - c))) +
              16 * phiHalfCheb p.1))).sum := by
    have h := list_map_psi_sum (((List.range B.mMax).map (· + 1)).zip ((B.thetaAt r).drop B.powersQ.length))
      (fun m => -2 * chebT m (1 - 2 * c) - 4 * (1 - 2 * c) * chebTp m (1 - 2 * c) +
        4 * (c * (1 - c)) * chebTpp m (1 - 2 * c))
      (fun m => -2 * chebT m (1 - 2 * (1 - c)) - 4 * (1 - 2 * (1 - c)) * chebTp m (1 - 2 * (1 - c)) +
        4 * ((1 - c) * (1 - (1 - c))) * chebTpp m (1 - 2 * (1 - c)))
      phiHalfCheb (-16)
    simpa [sub_neg_eq_add, neg_mul] using h
  linarith

private lemma eval1DF2BgMid_b1mcMid_ok (B : MidRhoBasis) (bThLo bThHi : List Ball48)
    (bLo bHi bcMid b1mcMid : Ball48)
    (hok : (eval1DF2BgMid B bThLo bThHi bLo bHi bcMid b1mcMid).ok = true) :
    b1mcMid.ok = true := by
  unfold eval1DF2BgMid at hok
  dsimp only at hok
  have hmin := bMin_ok_imp_1d hok
  have ha := bAdd_ok_imp hmin.1
  have hm := bMul_ok_imp ha.2
  have ha_sq := bAdd_ok_imp hm.2
  have hd2 := bDiv_ok_imp ha_sq.2
  have hm2 := bMul_ok_imp hd2.2
  exact hm2.1

private lemma eval1DF2BgMid_sound (B : MidRhoBasis) (bThLo bThHi : List Ball48)
    (bLo bHi bcMid b1mcMid : Ball48) {rLo rHi cMid : ℝ}
    (hThLo : List.Forall₂ Ball48.contains bThLo (B.thetaAt rLo))
    (hThHi : List.Forall₂ Ball48.contains bThHi (B.thetaAt rHi))
    (hrLo_c : bLo.contains rLo) (hrLo_abs : |rLo| ≤ 1)
    (hrHi_c : bHi.contains rHi) (hrHi_abs : |rHi| ≤ 1)
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 ≤ cMid)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid)) (h1mcMid0 : 0 ≤ 1 - cMid)
    (hok : (eval1DF2BgMid B bThLo bThHi bLo bHi bcMid b1mcMid).ok = true) :
    (eval1DF2BgMid B bThLo bThHi bLo bHi bcMid b1mcMid).contains
      (Min.min (gap1D'' B rLo cMid) (gap1D'' B rHi cMid)) := by
  unfold eval1DF2BgMid at hok ⊢
  dsimp only at hok ⊢
  have hmin_imp := bMin_ok_imp_1d hok
  have hbgLo_ok := hmin_imp.1
  have hbgHi_ok := hmin_imp.2
  have ha_gLo := bAdd_ok_imp hbgLo_ok
  have ha_uLo := bAdd_ok_imp ha_gLo.1
  have hm_sq := bMul_ok_imp ha_gLo.2
  have ha_sq := bAdd_ok_imp hm_sq.2
  have hd1 := bDiv_ok_imp ha_sq.1
  have hd2 := bDiv_ok_imp ha_sq.2
  have hm1 := bMul_ok_imp hd1.2
  have hm2 := bMul_ok_imp hd2.2
  have hbt2Lo_ok : (bEvalUT2 B.powers B.mMax bThLo (bHRho bLo)).ok = true := by
    dsimp [bEvalU''OfT2] at ha_uLo
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp ha_uLo.1).1).1).2
  have hbHLo_ok : (bHRho bLo).ok = true := bEvalUT2_ok_imp_bH hbt2Lo_ok
  have ha_gHi := bAdd_ok_imp hbgHi_ok
  have ha_uHi := bAdd_ok_imp ha_gHi.1
  have hbt2Hi_ok : (bEvalUT2 B.powers B.mMax bThHi (bHRho bHi)).ok = true := by
    dsimp [bEvalU''OfT2] at ha_uHi
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp ha_uHi.1).1).1).2
  have hbHHi_ok : (bHRho bHi).ok = true := bEvalUT2_ok_imp_bH hbt2Hi_ok
  have hHLo := bHRho_sound hrLo_c hrLo_abs hbHLo_ok
  have ht2Lo := bEvalUT2_sound B.powers B.mMax hThLo hHLo hbt2Lo_ok
  have hbu2LoC := bEvalU''OfT2_sound B.powers B.mMax hThLo ht2Lo hbcMid_c hcMid0 ha_uLo.1
  have hbu2Lo1m := bEvalU''OfT2_sound B.powers B.mMax hThLo ht2Lo hb1mcMid_c h1mcMid0 ha_uLo.2
  have hHHi := bHRho_sound hrHi_c hrHi_abs hbHHi_ok
  have ht2Hi := bEvalUT2_sound B.powers B.mMax hThHi hHHi hbt2Hi_ok
  have hbu2HiC := bEvalU''OfT2_sound B.powers B.mMax hThHi ht2Hi hbcMid_c hcMid0 ha_uHi.1
  have hbu2Hi1m := bEvalU''OfT2_sound B.powers B.mMax hThHi ht2Hi hb1mcMid_c h1mcMid0 ha_uHi.2
  have hsq1 := (bSqrt_sound hbcMid_c hm1.2).2
  have hsq2 := (bSqrt_sound hb1mcMid_c hm2.2).2
  have hbs1 := (bDiv_sound b1_sound (bMul_sound hbcMid_c hsq1 hd1.2) ha_sq.1).2
  have hbs2 := (bDiv_sound b1_sound (bMul_sound hb1mcMid_c hsq2 hd2.2) ha_sq.2).2
  have hsqrtTerm := bMul_sound b1_4_sound (bAdd_sound hbs1 hbs2 hm_sq.2) ha_gLo.2
  have hbg2Lo_c : (bAdd (bAdd (bEvalU''OfT2 B.powers B.mMax bThLo (bEvalUT2 B.powers B.mMax bThLo (bHRho bLo)) bcMid)
      (bEvalU''OfT2 B.powers B.mMax bThLo (bEvalUT2 B.powers B.mMax bThLo (bHRho bLo)) b1mcMid))
      (bMul b1_4 (bAdd (bDiv b1 (bMul bcMid (bSqrt bcMid)))
        (bDiv b1 (bMul b1mcMid (bSqrt b1mcMid)))))).contains (gap1D'' B rLo cMid) := by
    have hr := bAdd_sound (bAdd_sound hbu2LoC hbu2Lo1m ha_gLo.1) hsqrtTerm hbgLo_ok
    unfold gap1D'' MidRhoBasis.powersQ
    exact hr
  have hbg2Hi_c : (bAdd (bAdd (bEvalU''OfT2 B.powers B.mMax bThHi (bEvalUT2 B.powers B.mMax bThHi (bHRho bHi)) bcMid)
      (bEvalU''OfT2 B.powers B.mMax bThHi (bEvalUT2 B.powers B.mMax bThHi (bHRho bHi)) b1mcMid))
      (bMul b1_4 (bAdd (bDiv b1 (bMul bcMid (bSqrt bcMid)))
        (bDiv b1 (bMul b1mcMid (bSqrt b1mcMid)))))).contains (gap1D'' B rHi cMid) := by
    have hr := bAdd_sound (bAdd_sound hbu2HiC hbu2Hi1m ha_gHi.1) hsqrtTerm hbgHi_ok
    unfold gap1D'' MidRhoBasis.powersQ
    exact hr
  exact bMin_sound hbg2Lo_c hbg2Hi_c hok

private lemma eval1DF2SagHRho_sound (bLo bHi : Ball48) {rLo rHi : ℝ}
    (hrLo_c : bLo.contains rLo) (hrHi_c : bHi.contains rHi)
    (hok : (eval1DF2SagHRho bLo bHi).ok = true) :
    (eval1DF2SagHRho bLo bHi).contains
      (16 * (((rHi - rLo) ^ 2 / 256) *
        (1 / (((1 + rLo) / 2) * Real.sqrt ((1 + rLo) / 2)) +
          1 / (((1 - rHi) / 2) * Real.sqrt ((1 - rHi) / 2))))) := by
  unfold eval1DF2SagHRho at hok ⊢
  dsimp only at hok ⊢
  set pA : ℝ := (1 + rLo) / 2
  set dB : ℝ := (1 - rHi) / 2
  set sagH : ℝ := ((rHi - rLo) ^ 2 / 256) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB))
  have hSagH_mul := bMul_ok_imp hok
  have hSagH_div := bDiv_ok_imp hSagH_mul.1
  have hSagH_add := bAdd_ok_imp hSagH_mul.2
  have hpA_div := bDiv_ok_imp hSagH_add.1
  have hdB_div := bDiv_ok_imp hSagH_add.2
  have hpA_mul := bMul_ok_imp hpA_div.2
  have hdB_mul := bMul_ok_imp hdB_div.2
  have hDr_c : (bSub bHi bLo).contains (rHi - rLo) :=
    bSub_sound hrHi_c hrLo_c (bMul_ok_imp hSagH_div.1).1
  have hpA_c : (bDiv (bAdd b1 bLo) b2).contains pA :=
    (bDiv_sound (bAdd_sound b1_sound hrLo_c (bDiv_ok_imp hpA_mul.1).1) b2_sound hpA_mul.1).2
  have hdB_c : (bDiv (bSub b1 bHi) b2).contains dB :=
    (bDiv_sound (bSub_sound b1_sound hrHi_c (bDiv_ok_imp hdB_mul.1).1) b2_sound hdB_mul.1).2
  have h16_c : (bOfRat 16 1).contains (16 : ℝ) := by
    simpa using (bOfRat_sound 16 1 hSagH_div.2).2
  have hSagH_eq : ((rHi - rLo) * (rHi - rLo) / 16) *
      (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB)) = 16 * sagH := by
    dsimp [sagH]; ring
  have hres := bMul_sound
    (bDiv_sound (bMul_sound hDr_c hDr_c hSagH_div.1) h16_c hSagH_mul.1).2
    (bAdd_sound
      (bDiv_sound b1_sound (bMul_sound hpA_c (bSqrt_sound hpA_c hpA_mul.2).2 hpA_div.2) hSagH_add.1).2
      (bDiv_sound b1_sound (bMul_sound hdB_c (bSqrt_sound hdB_c hdB_mul.2).2 hdB_div.2) hSagH_add.2).2
      hSagH_mul.2)
    hok
  rwa [hSagH_eq] at hres

set_option maxRecDepth 8192 in
private lemma eval1DF2PwSag_term_sound (bcMid b1mcMid : Ball48) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (p1 : Nat × Nat) (b : Ball48) (q : ℚ) (d : ℝ)
    (hq_eq : dyadicToRat p1 = q) (hbd_c : b.contains d)
    (habs_ok : (eval1DF2PwSagTerm bcMid b1mcMid (p1, b)).ok = true) :
    ∃ M : ℝ, (eval1DF2PwSagTerm bcMid b1mcMid (p1, b)).contains M ∧
      |d * psi2Power q cMid| ≤ M := by
  unfold eval1DF2PwSagTerm at habs_ok ⊢
  dsimp only at habs_ok ⊢
  have hmul_ok := bAbsMax_ok_imp_1d habs_ok
  have hpsi_ok := (bMul_ok_imp hmul_ok).2
  have ha_psi := bAdd_ok_imp hpsi_ok
  have ha_phi := bAdd_ok_imp ha_psi.1
  have hm_c := bMul_ok_imp ha_phi.1
  have hm_1mc := bMul_ok_imp ha_phi.2
  have hm_16 := bMul_ok_imp ha_psi.2
  have hs_h := bSub_ok_imp hm_16.2
  have hqq1_c : (bMul (bOfDyadic p1) (bSub (bOfDyadic p1) b1)).contains
      ((q : ℝ) * ((q : ℝ) - 1)) := by
    have hm_q := bMul_ok_imp hm_c.1
    have hq := bOfDyadic_sound p1 hm_q.1
    have hq1 := bSub_sound (bOfDyadic_sound p1 (bSub_ok_imp hm_q.2).1) b1_sound hm_q.2
    have hr := bMul_sound hq hq1 hm_c.1
    rw [← hq_eq, dyadicToRat_cast]
    exact hr
  have hdy2 : dyadicToReal (2, 0) = (2 : ℝ) := by unfold dyadicToReal; norm_num
  have hphi2C : (bMul (bMul (bOfDyadic p1) (bSub (bOfDyadic p1) b1))
      (bPowDyadicDiff bcMid p1 (2, 0))).contains (phi2Power q cMid) := by
    have hp := bPowDyadicDiff_sound p1 (2, 0) hbcMid_c hcMid0.le hm_c.2
    have hr := bMul_sound hqq1_c hp ha_phi.1
    unfold phi2Power
    rwa [hdy2, ← dyadicToRat_cast, hq_eq] at hr
  have hphi2_1mC : (bMul (bMul (bOfDyadic p1) (bSub (bOfDyadic p1) b1))
      (bPowDyadicDiff b1mcMid p1 (2, 0))).contains (phi2Power q (1 - cMid)) := by
    have hp := bPowDyadicDiff_sound p1 (2, 0) hb1mcMid_c (by linarith only [hcMid1]) hm_1mc.2
    have hr := bMul_sound hqq1_c hp ha_phi.2
    unfold phi2Power
    rwa [hdy2, ← dyadicToRat_cast, hq_eq] at hr
  have hphiH := bSub_sound (bPowDyadic_sound _ _ b1_2_sound (by norm_num) hs_h.1)
    b1_2_sound hm_16.2
  have h16 : (bOfRat 16 1).contains (16 : ℝ) := by
    simpa using (bOfRat_sound 16 1 hm_16.1).2
  have hpsi_c := bAdd_sound (bAdd_sound hphi2C hphi2_1mC ha_psi.1)
    (bMul_sound h16 hphiH ha_psi.2) hpsi_ok
  have hpsi_eq :
      phi2Power q cMid + phi2Power q (1 - cMid) +
        16 * ((1 / 2 : ℝ) ^ ((p1.1 : ℝ) / (2 : ℝ) ^ p1.2) - 1 / 2) =
      psi2Power q cMid := by
    unfold psi2Power phiHalfPower
    rw [← hq_eq, dyadicToRat_cast]
    unfold dyadicToReal
    push_cast
    rfl
  rw [hpsi_eq] at hpsi_c
  exact bAbsMax_sound (bMul_sound hbd_c hpsi_c hmul_ok) habs_ok

private lemma eval1DF2PwSag_foldl_sound (powers : List (Nat × Nat)) (bcMid b1mcMid : Ball48)
    (bdList : List Ball48) (dReal : List ℝ) (acc : Ball48) (racc : ℝ) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (hacc : acc.contains racc)
    (hD_f2 : List.Forall₂ Ball48.contains bdList dReal)
    (hok : (((powers.zip bdList).map (eval1DF2PwSagTerm bcMid b1mcMid)).foldl bAdd acc).ok = true) :
    ∃ M : ℝ, (((powers.zip bdList).map (eval1DF2PwSagTerm bcMid b1mcMid)).foldl bAdd acc).contains (racc + M) ∧
      |((powers.map dyadicToRat).zip dReal |>.map (fun p => p.2 * psi2Power p.1 cMid)).sum| ≤ M := by
  induction powers generalizing bdList dReal acc racc with
  | nil => exact ⟨0, by simpa using hacc, by simp⟩
  | cons p ps ih =>
    cases hD_f2 with
    | nil => exact ⟨0, by simpa using hacc, by simp⟩
    | cons hbd htl =>
      simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons, List.sum_cons] at hok ⊢
      have hadd_ok : (bAdd acc (eval1DF2PwSagTerm bcMid b1mcMid (p, _))).ok = true :=
        bListSum_foldl_ok_imp_1d _ _ hok
      obtain ⟨m, hm_c, hm_ge⟩ := eval1DF2PwSag_term_sound bcMid b1mcMid
        hbcMid_c hcMid0 hcMid1 hb1mcMid_c p _ (dyadicToRat p) _ rfl hbd (bAdd_ok_imp hadd_ok).2
      have hacc' := bAdd_sound hacc hm_c hadd_ok
      obtain ⟨M', hM'_c, hM'_ge⟩ := ih _ _ (bAdd acc _) (racc + m) hacc' htl hok
      refine ⟨m + M', by rwa [← add_assoc], ?_⟩
      exact (abs_add_le _ _).trans (add_le_add hm_ge hM'_ge)

private lemma eval1DF2PwSag_sound (powers : List (Nat × Nat)) (bcMid b1mcMid : Ball48)
    (bdList : List Ball48) (dReal : List ℝ) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (hD_f2 : List.Forall₂ Ball48.contains bdList dReal)
    (hok : (eval1DF2PwSag powers bcMid b1mcMid bdList).ok = true) :
    ∃ M_pw : ℝ, (eval1DF2PwSag powers bcMid b1mcMid bdList).contains M_pw ∧
      |((powers.map dyadicToRat).zip dReal |>.map (fun p => p.2 * psi2Power p.1 cMid)).sum| ≤ M_pw := by
  unfold eval1DF2PwSag bListSum at hok ⊢
  obtain ⟨M, hM_c, hM_ge⟩ := eval1DF2PwSag_foldl_sound powers bcMid b1mcMid bdList dReal
    b0 0 hbcMid_c hcMid0 hcMid1 hb1mcMid_c b0_sound hD_f2 hok
  rw [zero_add] at hM_c
  exact ⟨M, hM_c, hM_ge⟩

set_option maxRecDepth 16384 in
private lemma bChebF2QuadSagSum_sound {b2x b2x1m bc_p bc_q bc_pp : Ball48} {c x x1m : ℝ}
    (hx : b2x.ok = true → b2x.contains (2 * x))
    (hx1m : b2x1m.ok = true → b2x1m.contains (2 * x1m))
    (hcp : bc_p.ok = true → bc_p.contains (-4 * x))
    (hcq : bc_q.ok = true → bc_q.contains (-4 * x1m))
    (hcpp : bc_pp.ok = true → bc_pp.contains (4 * (c * (1 - c))))
    (hxm : x = 1 - 2 * c) (hx1mm : x1m = 1 - 2 * (1 - c))
    (bdCh : List Ball48) (rdCh : List ℝ) (hCh : List.Forall₂ Ball48.contains bdCh rdCh)
    (m : Nat) (t0 t1 p0 p1 pp0 pp1 u0 u1 q0 q1 qq0 qq1 z0 z1 acc : Ball48) (racc : ℝ)
    (ht0 : t0.ok = true → t0.contains (chebT m x))
    (ht1 : t1.ok = true → t1.contains (chebT (m + 1) x))
    (hp0 : p0.ok = true → p0.contains (chebTp m x))
    (hp1 : p1.ok = true → p1.contains (chebTp (m + 1) x))
    (hpp0 : pp0.ok = true → pp0.contains (chebTpp m x))
    (hpp1 : pp1.ok = true → pp1.contains (chebTpp (m + 1) x))
    (hu0 : u0.ok = true → u0.contains (chebT m x1m))
    (hu1 : u1.ok = true → u1.contains (chebT (m + 1) x1m))
    (hq0 : q0.ok = true → q0.contains (chebTp m x1m))
    (hq1 : q1.ok = true → q1.contains (chebTp (m + 1) x1m))
    (hqq0 : qq0.ok = true → qq0.contains (chebTpp m x1m))
    (hqq1 : qq1.ok = true → qq1.contains (chebTpp (m + 1) x1m))
    (hz0 : z0.ok = true → z0.contains (chebT m 0))
    (hz1 : z1.ok = true → z1.contains (chebT (m + 1) 0))
    (hacc : acc.contains racc)
    (hok : (bChebF2QuadSagSum b2x b2x1m bc_p bc_q bc_pp bdCh
      t0 t1 p0 p1 pp0 pp1 u0 u1 q0 q1 qq0 qq1 z0 z1 acc).ok = true) :
    ∃ M : ℝ,
      (bChebF2QuadSagSum b2x b2x1m bc_p bc_q bc_pp bdCh
        t0 t1 p0 p1 pp0 pp1 u0 u1 q0 q1 qq0 qq1 z0 z1 acc).contains (racc + M) ∧
      |(((List.range bdCh.length).map (· + (m + 1))).zip rdCh |>.map
        (fun p => p.2 * psi2Cheb p.1 c)).sum| ≤ M := by
  have hok_imp : ∀ (l : List Ball48) (t0' t1' p0' p1' pp0' pp1' u0' u1' q0' q1' qq0' qq1' z0' z1' z : Ball48),
      (bChebF2QuadSagSum b2x b2x1m bc_p bc_q bc_pp l
        t0' t1' p0' p1' pp0' pp1' u0' u1' q0' q1' qq0' qq1' z0' z1' z).ok = true →
      z.ok = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ z hz; simpa [bChebF2QuadSagSum] using hz
    | cons _ tl iht =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ z hz
      exact (bAdd_ok_imp (iht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz)).1
  induction bdCh generalizing rdCh m t0 t1 p0 p1 pp0 pp1 u0 u1 q0 q1 qq0 qq1 z0 z1 acc racc with
  | nil =>
    cases hCh
    exact ⟨0, by simpa [bChebF2QuadSagSum] using hacc, by simp⟩
  | cons bd rest ih =>
    match rdCh, hCh with
    | rhd :: rtl, List.Forall₂.cons hbd htl =>
      unfold bChebF2QuadSagSum at hok ⊢
      have hadd_ok : (bAdd acc (bAbsMax (bMul bd
          (bAdd (bAdd (bAdd (bAdd (bMul (bNeg b2) t1) (bMul bc_p p1)) (bMul bc_pp pp1))
            (bAdd (bAdd (bMul (bNeg b2) u1) (bMul bc_q q1)) (bMul bc_pp qq1)))
            (bMul b4 z1))))).ok = true :=
        hok_imp rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
      have ha_imp := bAdd_ok_imp hadd_ok
      have habs_ok := ha_imp.2
      have hmul_ok := bAbsMax_ok_imp_1d habs_ok
      have hpsi_ok := (bMul_ok_imp hmul_ok).2
      have ha_psi := bAdd_ok_imp hpsi_ok
      have ha_phi := bAdd_ok_imp ha_psi.1
      have ha_phiC := bAdd_ok_imp ha_phi.1
      have ha_phiC1 := bAdd_ok_imp ha_phiC.1
      have ha_phi1m := bAdd_ok_imp ha_phi.2
      have ha_phi1m1 := bAdd_ok_imp ha_phi1m.1
      have hm_t1 := bMul_ok_imp ha_phiC1.1
      have hm_p1 := bMul_ok_imp ha_phiC1.2
      have hm_pp1 := bMul_ok_imp ha_phiC.2
      have hm_u1 := bMul_ok_imp ha_phi1m1.1
      have hm_q1 := bMul_ok_imp ha_phi1m1.2
      have hm_qq1 := bMul_ok_imp ha_phi1m.2
      have hm_z1 := bMul_ok_imp ha_psi.2
      have ht1_c := ht1 hm_t1.2
      have hp1_c := hp1 hm_p1.2
      have hpp1_c := hpp1 hm_pp1.2
      have hu1_c := hu1 hm_u1.2
      have hq1_c := hq1 hm_q1.2
      have hqq1_c := hqq1 hm_qq1.2
      have hz1_c := hz1 hm_z1.2
      have hphi2C_c := bAdd_sound
        (bAdd_sound (bMul_sound (bNeg_sound b2_sound hm_t1.1) ht1_c ha_phiC1.1)
          (bMul_sound (hcp hm_p1.1) hp1_c ha_phiC1.2) ha_phiC.1)
        (bMul_sound (hcpp hm_pp1.1) hpp1_c ha_phiC.2) ha_phi.1
      have hphi2_1mC_c := bAdd_sound
        (bAdd_sound (bMul_sound (bNeg_sound b2_sound hm_u1.1) hu1_c ha_phi1m1.1)
          (bMul_sound (hcq hm_q1.1) hq1_c ha_phi1m1.2) ha_phi1m.1)
        (bMul_sound (hcpp hm_qq1.1) hqq1_c ha_phi1m.2) ha_phi.2
      have hphiH16_c := bMul_sound b4_sound hz1_c ha_psi.2
      have hpsi_c : (bAdd (bAdd
          (bAdd (bAdd (bMul (bNeg b2) t1) (bMul bc_p p1)) (bMul bc_pp pp1))
          (bAdd (bAdd (bMul (bNeg b2) u1) (bMul bc_q q1)) (bMul bc_pp qq1)))
          (bMul b4 z1)).contains (psi2Cheb (m + 1) c) := by
        have hs := bAdd_sound (bAdd_sound hphi2C_c hphi2_1mC_c ha_psi.1) hphiH16_c hpsi_ok
        unfold psi2Cheb phi2Cheb phiHalfCheb
        rw [← hxm, ← hx1mm]
        have hcc_sym : (1 - c) * (1 - (1 - c)) = c * (1 - c) := by ring
        rw [hcc_sym]
        convert hs using 1
        ring
      obtain ⟨m_hd, hm_hd_c, hm_hd_ge⟩ := bAbsMax_sound (bMul_sound hbd hpsi_c hmul_ok) habs_ok
      have hacc' := bAdd_sound hacc hm_hd_c hadd_ok
      cases rest with
      | nil =>
        cases htl
        refine ⟨m_hd, ?_, ?_⟩
        · simpa [bChebF2QuadSagSum] using hacc'
        · simpa using hm_hd_ge
      | cons hd2 tl2 =>
        match rtl, htl with
        | rhd2 :: rtl2, List.Forall₂.cons hhd2 htl2 =>
          have hadd2_ok := hok_imp tl2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
          have habs2_ok := (bAdd_ok_imp hadd2_ok).2
          have hpsi2_ok := (bMul_ok_imp (bAbsMax_ok_imp_1d habs2_ok)).2
          have ha2_psi := bAdd_ok_imp hpsi2_ok
          have ha2_phi := bAdd_ok_imp ha2_psi.1
          have ha2_phiC := bAdd_ok_imp ha2_phi.1
          have ha2_phiC1 := bAdd_ok_imp ha2_phiC.1
          have ha2_phi1m := bAdd_ok_imp ha2_phi.2
          have ha2_phi1m1 := bAdd_ok_imp ha2_phi1m.1
          have ht2_ok : (bSub (bMul b2x t1) t0).ok = true := (bMul_ok_imp ha2_phiC1.1).2
          have hp2_ok : (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0).ok = true := (bMul_ok_imp ha2_phiC1.2).2
          have hpp2_ok : (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0).ok = true := (bMul_ok_imp ha2_phiC.2).2
          have hu2_ok : (bSub (bMul b2x1m u1) u0).ok = true := (bMul_ok_imp ha2_phi1m1.1).2
          have hq2_ok : (bSub (bAdd (bMul b2 u1) (bMul b2x1m q1)) q0).ok = true := (bMul_ok_imp ha2_phi1m1.2).2
          have hqq2_ok : (bSub (bAdd (bMul b4 q1) (bMul b2x1m qq1)) qq0).ok = true := (bMul_ok_imp ha2_phi1m.2).2
          have hz2_ok : (bNeg z0).ok = true := (bMul_ok_imp ha2_psi.2).2
          have ht2_imp := bSub_ok_imp ht2_ok
          have ht2 : (bSub (bMul b2x t1) t0).contains (chebT (m + 2) x) := by
            change (bSub (bMul b2x t1) t0).contains (2 * x * chebT (m + 1) x - chebT m x)
            exact bSub_sound (bMul_sound (hx (bMul_ok_imp ht2_imp.1).1) ht1_c ht2_imp.1)
              (ht0 ht2_imp.2) ht2_ok
          have hp2_imp := bSub_ok_imp hp2_ok
          have hp2_a := bAdd_ok_imp hp2_imp.1
          have hp2 : (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0).contains (chebTp (m + 2) x) := by
            change (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0).contains
              (2 * chebT (m + 1) x + 2 * x * chebTp (m + 1) x - chebTp m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound b2_sound ht1_c hp2_a.1)
                (bMul_sound (hx (bMul_ok_imp hp2_a.2).1) hp1_c hp2_a.2) hp2_imp.1)
              (hp0 hp2_imp.2) hp2_ok
          have hpp2_imp := bSub_ok_imp hpp2_ok
          have hpp2_a := bAdd_ok_imp hpp2_imp.1
          have hpp2 : (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0).contains (chebTpp (m + 2) x) := by
            change (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0).contains
              (4 * chebTp (m + 1) x + 2 * x * chebTpp (m + 1) x - chebTpp m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound b4_sound hp1_c hpp2_a.1)
                (bMul_sound (hx (bMul_ok_imp hpp2_a.2).1) hpp1_c hpp2_a.2) hpp2_imp.1)
              (hpp0 hpp2_imp.2) hpp2_ok
          have hu2_imp := bSub_ok_imp hu2_ok
          have hu2 : (bSub (bMul b2x1m u1) u0).contains (chebT (m + 2) x1m) := by
            change (bSub (bMul b2x1m u1) u0).contains (2 * x1m * chebT (m + 1) x1m - chebT m x1m)
            exact bSub_sound (bMul_sound (hx1m (bMul_ok_imp hu2_imp.1).1) hu1_c hu2_imp.1)
              (hu0 hu2_imp.2) hu2_ok
          have hq2_imp := bSub_ok_imp hq2_ok
          have hq2_a := bAdd_ok_imp hq2_imp.1
          have hq2 : (bSub (bAdd (bMul b2 u1) (bMul b2x1m q1)) q0).contains (chebTp (m + 2) x1m) := by
            change (bSub (bAdd (bMul b2 u1) (bMul b2x1m q1)) q0).contains
              (2 * chebT (m + 1) x1m + 2 * x1m * chebTp (m + 1) x1m - chebTp m x1m)
            exact bSub_sound
              (bAdd_sound (bMul_sound b2_sound hu1_c hq2_a.1)
                (bMul_sound (hx1m (bMul_ok_imp hq2_a.2).1) hq1_c hq2_a.2) hq2_imp.1)
              (hq0 hq2_imp.2) hq2_ok
          have hqq2_imp := bSub_ok_imp hqq2_ok
          have hqq2_a := bAdd_ok_imp hqq2_imp.1
          have hqq2 : (bSub (bAdd (bMul b4 q1) (bMul b2x1m qq1)) qq0).contains (chebTpp (m + 2) x1m) := by
            change (bSub (bAdd (bMul b4 q1) (bMul b2x1m qq1)) qq0).contains
              (4 * chebTp (m + 1) x1m + 2 * x1m * chebTpp (m + 1) x1m - chebTpp m x1m)
            exact bSub_sound
              (bAdd_sound (bMul_sound b4_sound hq1_c hqq2_a.1)
                (bMul_sound (hx1m (bMul_ok_imp hqq2_a.2).1) hqq1_c hqq2_a.2) hqq2_imp.1)
              (hqq0 hqq2_imp.2) hqq2_ok
          have hz2 : (bNeg z0).contains (chebT (m + 2) 0) := by
            have h0 : chebT (m + 2) 0 = -chebT m 0 := by
              change 2 * 0 * chebT (m + 1) 0 - chebT m 0 = -chebT m 0; ring
            rw [h0]
            exact bNeg_sound (hz0 (bNeg_ok_imp hz2_ok)) hz2_ok
          obtain ⟨M_tl, hM_tl_c, hM_tl_ge⟩ := ih (rhd2 :: rtl2) (List.Forall₂.cons hhd2 htl2)
            (m + 1) t1 (bSub (bMul b2x t1) t0) p1 (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0)
            pp1 (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0)
            u1 (bSub (bMul b2x1m u1) u0) q1 (bSub (bAdd (bMul b2 u1) (bMul b2x1m q1)) q0)
            qq1 (bSub (bAdd (bMul b4 q1) (bMul b2x1m qq1)) qq0)
            z1 (bNeg z0)
            (bAdd acc (bAbsMax (bMul bd
              (bAdd (bAdd (bAdd (bAdd (bMul (bNeg b2) t1) (bMul bc_p p1)) (bMul bc_pp pp1))
                (bAdd (bAdd (bMul (bNeg b2) u1) (bMul bc_q q1)) (bMul bc_pp qq1)))
                (bMul b4 z1)))))
            (racc + m_hd) (fun _ => ht1_c) (fun _ => ht2) (fun _ => hp1_c) (fun _ => hp2)
            (fun _ => hpp1_c) (fun _ => hpp2) (fun _ => hu1_c) (fun _ => hu2)
            (fun _ => hq1_c) (fun _ => hq2) (fun _ => hqq1_c) (fun _ => hqq2)
            (fun _ => hz1_c) (fun _ => hz2) hacc' hok
          refine ⟨m_hd + M_tl, ?_, ?_⟩
          · rw [← add_assoc]; exact hM_tl_c
          · have hsum_eq :
                (((List.range (hd2 :: tl2).length.succ).map (· + (m + 1))).zip (rhd :: rhd2 :: rtl2) |>.map
                  (fun p => p.2 * psi2Cheb p.1 c)).sum =
                rhd * psi2Cheb (m + 1) c +
                  (((List.range (hd2 :: tl2).length).map (· + (m + 2))).zip (rhd2 :: rtl2) |>.map
                    (fun p => p.2 * psi2Cheb p.1 c)).sum := by
              rw [range_shift_succ_1d, List.zip_cons_cons, List.map_cons, List.sum_cons]
            simp only [List.length_cons, Nat.succ_eq_add_one] at hsum_eq ⊢
            rw [hsum_eq]
            exact (abs_add_le _ _).trans (add_le_add hm_hd_ge hM_tl_ge)
where
  range_shift_succ_1d (n k : Nat) :
      (List.range (n + 1)).map (· + k) = k :: (List.range n).map (· + (k + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    omega

private lemma eval1DF2ChSag_sound (mMax numPowers : Nat) (bcMid b1mcMid : Ball48)
    (bdList : List Ball48) (dReal : List ℝ) {cMid : ℝ}
    (hbcMid_c : bcMid.contains cMid) (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (hD_f2 : List.Forall₂ Ball48.contains bdList dReal)
    (hok : (eval1DF2ChSag mMax numPowers bcMid b1mcMid bdList).ok = true) :
    ∃ M_ch : ℝ, (eval1DF2ChSag mMax numPowers bcMid b1mcMid bdList).contains M_ch ∧
      |((((List.range mMax).map (· + 1)).zip (dReal.drop numPowers)).map
        (fun p => p.2 * psi2Cheb p.1 cMid)).sum| ≤ M_ch := by
  unfold eval1DF2ChSag at hok ⊢
  dsimp only at hok ⊢
  have hch_fa : List.Forall₂ Ball48.contains
      ((bdList.drop numPowers).take mMax) ((dReal.drop numPowers).take mMax) :=
    forall₂_take_1d mMax (forall₂_drop_1d numPowers hD_f2)
  set bx := bSub b1 (bMul b2 bcMid)
  set bx1m := bSub b1 (bMul b2 b1mcMid)
  set bcc := bMul bcMid b1mcMid
  have hbx_c : bx.ok = true → bx.contains (1 - 2 * cMid) := fun h =>
    bSub_sound b1_sound (bMul_sound b2_sound hbcMid_c (bSub_ok_imp h).2) h
  have hb2x_c : (bMul b2 bx).ok = true → (bMul b2 bx).contains (2 * (1 - 2 * cMid)) := fun h =>
    bMul_sound b2_sound (hbx_c (bMul_ok_imp h).2) h
  have hbx1m_c : bx1m.ok = true → bx1m.contains (1 - 2 * (1 - cMid)) := fun h =>
    bSub_sound b1_sound (bMul_sound b2_sound hb1mcMid_c (bSub_ok_imp h).2) h
  have hb2x1m_c : (bMul b2 bx1m).ok = true → (bMul b2 bx1m).contains (2 * (1 - 2 * (1 - cMid))) := fun h =>
    bMul_sound b2_sound (hbx1m_c (bMul_ok_imp h).2) h
  have hcp_c : (bNeg (bMul b4 bx)).ok = true → (bNeg (bMul b4 bx)).contains (-4 * (1 - 2 * cMid)) := fun h => by
    have hn := bNeg_ok_imp h
    have hr := bNeg_sound (bMul_sound b4_sound (hbx_c (bMul_ok_imp hn).2) hn) h
    convert hr using 1; ring
  have hcq_c : (bNeg (bMul b4 bx1m)).ok = true → (bNeg (bMul b4 bx1m)).contains (-4 * (1 - 2 * (1 - cMid))) := fun h => by
    have hn := bNeg_ok_imp h
    have hr := bNeg_sound (bMul_sound b4_sound (hbx1m_c (bMul_ok_imp hn).2) hn) h
    convert hr using 1; ring
  have hcpp_c : (bMul b4 bcc).ok = true → (bMul b4 bcc).contains (4 * (cMid * (1 - cMid))) := fun h =>
    bMul_sound b4_sound (bMul_sound hbcMid_c hb1mcMid_c (bMul_ok_imp h).2) h
  obtain ⟨M_ch, hM_ch_c, hM_ch_ge⟩ := bChebF2QuadSagSum_sound
    hb2x_c hb2x1m_c hcp_c hcq_c hcpp_c rfl rfl
    ((bdList.drop numPowers).take mMax)
    ((dReal.drop numPowers).take mMax)
    hch_fa 0 b1 bx b0 b1 b0 b0 b1 bx1m b0 b1 b0 b0 b1 b0 b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun h => by simpa [chebT] using hbx_c h)
    (fun _ => by simpa [chebTp] using b0_sound)
    (fun _ => by simpa [chebTp] using b1_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebT] using b1_sound)
    (fun h => by simpa [chebT] using hbx1m_c h)
    (fun _ => by simpa [chebTp] using b0_sound)
    (fun _ => by simpa [chebTp] using b1_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebT] using b1_sound)
    (fun _ => by simpa [chebT] using b0_sound)
    b0_sound hok
  rw [zero_add] at hM_ch_c
  have hch_eq :
      (((List.range ((bdList.drop numPowers).take mMax).length).map (· + 1)).zip
        ((dReal.drop numPowers).take mMax) |>.map
        (fun p => p.2 * psi2Cheb p.1 cMid)).sum =
      ((((List.range mMax).map (· + 1)).zip (dReal.drop numPowers)).map
        (fun p => p.2 * psi2Cheb p.1 cMid)).sum := by
    rw [hch_fa.length_eq, ← zip_range_shift_take_1d mMax 1]
  rw [hch_eq] at hM_ch_ge
  exact ⟨M_ch, hM_ch_c, hM_ch_ge⟩

set_option maxRecDepth 16384 in
private lemma eval1DF2SagTheta_sound (B : MidRhoBasis) (bLo bHi bcMid b1mcMid bBandW : Ball48)
    {rLo rHi ρ t cMid sagH : ℝ}
    (hrLo_c : bLo.contains rLo) (hrHi_c : bHi.contains rHi)
    (hbcMid_c : bcMid.contains cMid) (hcMid0 : 0 < cMid) (hcMid1 : cMid < 1)
    (hb1mcMid_c : b1mcMid.contains (1 - cMid))
    (hband : B.rhoLoR < B.rhoHiR)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hρ_eq : ρ = (1 - t) * rLo + t * rHi)
    (hquad_ok : (match B.coefs with
      | .lin _ _ => true
      | .quad a b d =>
        (((a.zip b).zip d).map fun (p : ((Int × Nat) × (Int × Nat)) × (Int × Nat)) =>
          bOfRat p.2.1 p.2.2).all (·.ok)) = true)
    (hok : (eval1DF2SagTheta B bLo bHi bcMid b1mcMid bBandW).ok = true)
    (hbBandW_def : bBandW = bSub (bOfRat B.rhoHiN B.rhoHiD) (bOfRat B.rhoLoN B.rhoLoD))
    (hρ_sag_ineq :
      (1 - t) * gap1D'' B rLo cMid + t * gap1D'' B rHi cMid -
        16 * sagH +
        ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
          (fun p => p.2 * psi2Cheb p.1 cMid)).sum -
        ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
          t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psi2Power p.1 cMid)).sum) -
        ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rLo).drop B.powersQ.length)).map
            (fun p => p.2 * psi2Cheb p.1 cMid)).sum +
          t * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rHi).drop B.powersQ.length)).map
            (fun p => p.2 * psi2Cheb p.1 cMid)).sum) ≤
      gap1D'' B ρ cMid) :
    ∃ S_th : ℝ, (eval1DF2SagTheta B bLo bHi bcMid b1mcMid bBandW).contains S_th ∧
      ((1 - t) * gap1D'' B rLo cMid + t * gap1D'' B rHi cMid -
        16 * sagH - S_th ≤ gap1D'' B ρ cMid) := by
  unfold eval1DF2SagTheta at hok ⊢
  cases hcoef : B.coefs with
  | lin thLo thHi =>
    simp only [hcoef] at hok ⊢
    refine ⟨0, b0_sound, ?_⟩
    have hth := thetaAt_lin_eq_1d B thLo thHi hcoef hband hρ_eq
    have hlen := thetaAt_length_eq_1d B rLo rHi
    have hlen_drop : ((B.thetaAt rLo).drop B.powersQ.length).length =
        ((B.thetaAt rHi).drop B.powersQ.length).length := by simp [hlen]
    have hp := zip_sum_linear_1d B.powersQ (fun q => psi2Power q cMid) (1 - t) t
      (B.thetaAt rLo) (B.thetaAt rHi) hlen
    have hc_sum := zip_sum_linear_1d ((List.range B.mMax).map (· + 1)) (fun m => psi2Cheb m cMid)
      (1 - t) t ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length)
      hlen_drop
    rw [hth, ← hp, list_drop_zipWith_1d, ← hc_sum] at hρ_sag_ineq
    linarith only [hρ_sag_ineq]
  | quad a b d =>
    simp only [hcoef] at hok hquad_ok ⊢
    have hD_all : (((a.zip b).zip d).map fun p => bOfRat p.2.1 p.2.2).all (·.ok) = true := hquad_ok
    have hD_f2_aux : List.Forall₂ Ball48.contains
        (((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2))
        (((a.zip b).zip d).map (fun p => pairToReal p.2)) := by
      generalize ((a.zip b).zip d) = xs at hD_all ⊢
      induction xs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.all_cons, Bool.and_eq_true, List.forall₂_cons] at hD_all ⊢
        exact ⟨(bOfRat_sound hd.2.1 hd.2.2 hD_all.1).2, ih hD_all.2⟩
    set bdList := ((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)
    set dReal := (((a.zip b).zip d).map (fun p => pairToReal p.2))
    have hD_f2 : List.Forall₂ Ball48.contains bdList dReal := hD_f2_aux
    have hm_th := bMul_ok_imp hok
    have hm_rr := bMul_ok_imp hm_th.1
    have ha_sag := bAdd_ok_imp hm_th.2
    have hpw_ok := ha_sag.1
    have hch_ok := ha_sag.2
    have hdiv_r := bDiv_ok_imp hm_rr.1
    have hbw_ok : bBandW.ok = true := hdiv_r.2
    have hbw_c : bBandW.contains (B.rhoHiR - B.rhoLoR) := by
      rw [hbBandW_def] at hbw_ok ⊢
      have hbw_sub := bSub_ok_imp hbw_ok
      exact bSub_sound (bOfRat_sound B.rhoHiN B.rhoHiD hbw_sub.1).2
        (bOfRat_sound B.rhoLoN B.rhoLoD hbw_sub.2).2 hbw_ok
    have hdr_c2 : (bSub bHi bLo).contains (rHi - rLo) :=
      bSub_sound hrHi_c hrLo_c hdiv_r.1
    set ratioR : ℝ := (rHi - rLo) / (B.rhoHiR - B.rhoLoR)
    have hratio_c : (bDiv (bSub bHi bLo) bBandW).contains ratioR :=
      (bDiv_sound hdr_c2 hbw_c hm_rr.1).2
    have hratio2_c : (bMul (bDiv (bSub bHi bLo) bBandW) (bDiv (bSub bHi bLo) bBandW)).contains
        (ratioR * ratioR) :=
      bMul_sound hratio_c hratio_c hm_th.1
    have hpw_ex : ∃ M_pw : ℝ,
        (eval1DF2PwSag B.powers bcMid b1mcMid bdList).contains M_pw ∧
        |((B.powersQ.zip dReal).map (fun p => p.2 * psi2Power p.1 cMid)).sum| ≤ M_pw := by
      unfold MidRhoBasis.powersQ
      exact eval1DF2PwSag_sound B.powers bcMid b1mcMid bdList dReal
        hbcMid_c hcMid0 hcMid1 hb1mcMid_c hD_f2 hpw_ok
    have hch_ex : ∃ M_ch : ℝ,
        (eval1DF2ChSag B.mMax B.powers.length bcMid b1mcMid bdList).contains M_ch ∧
        |((((List.range B.mMax).map (· + 1)).zip (dReal.drop B.powersQ.length)).map
          (fun p => p.2 * psi2Cheb p.1 cMid)).sum| ≤ M_ch := by
      unfold MidRhoBasis.powersQ
      rw [List.length_map]
      exact eval1DF2ChSag_sound B.mMax B.powers.length bcMid b1mcMid bdList dReal
        hbcMid_c hb1mcMid_c hD_f2 hch_ok
    obtain ⟨M_ch, hM_ch_c, hM_ch_ge⟩ := hch_ex
    obtain ⟨M_pw, hM_pw_c, hM_pw_ge⟩ := hpw_ex
    refine ⟨ratioR * ratioR * (M_pw + M_ch),
      bMul_sound hratio2_c (bAdd_sound hM_pw_c hM_ch_c hm_th.2) hok, ?_⟩
    set hw := (B.rhoHiR - B.rhoLoR) / 2
    set mid := (B.rhoLoR + B.rhoHiR) / 2
    set sLo := (rLo - mid) / hw
    set sHi := (rHi - mid) / hw
    set α := t * (1 - t) * (sHi - sLo) ^ 2
    have hth_q := thetaAt_quad_eq_1d B a b d hcoef hband hρ_eq
    dsimp only at hth_q
    have hlen := thetaAt_length_eq_1d B rLo rHi
    have hlen_d : (List.zipWith (fun x y => (1 - t) * x + t * y)
        (B.thetaAt rLo) (B.thetaAt rHi)).length = dReal.length := by
      unfold MidRhoBasis.thetaAt; rw [hcoef]; simp [dReal]
    have hlen_drop : ((B.thetaAt rLo).drop B.powersQ.length).length =
        ((B.thetaAt rHi).drop B.powersQ.length).length := by simp [hlen]
    have hlen_lo_d : (B.thetaAt rLo).length = dReal.length := by
      simpa [List.length_zipWith, hlen] using hlen_d
    have hlen_drop_d : (List.zipWith (fun x y => (1 - t) * x + t * y)
        ((B.thetaAt rLo).drop B.powersQ.length)
        ((B.thetaAt rHi).drop B.powersQ.length)).length =
        (dReal.drop B.powersQ.length).length := by
      simp only [List.length_zipWith, List.length_drop, ← hlen, hlen_lo_d, min_self]
    have hp_q := zip_sum_linear_1d B.powersQ (fun q => psi2Power q cMid) 1 (-α)
      (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
      dReal hlen_d
    have hp_lin := zip_sum_linear_1d B.powersQ (fun q => psi2Power q cMid) (1 - t) t
      (B.thetaAt rLo) (B.thetaAt rHi) hlen
    have hc_q := zip_sum_linear_1d ((List.range B.mMax).map (· + 1)) (fun m => psi2Cheb m cMid)
      1 (-α)
      (List.zipWith (fun x y => (1 - t) * x + t * y)
        ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length))
      (dReal.drop B.powersQ.length) hlen_drop_d
    have hc_lin := zip_sum_linear_1d ((List.range B.mMax).map (· + 1)) (fun m => psi2Cheb m cMid)
      (1 - t) t
      ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length) hlen_drop
    have hz1 : List.zipWith (fun x y => x - α * y)
        (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
        dReal =
        List.zipWith (fun x y => 1 * x + (-α) * y)
          (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
          dReal := by
      refine congrArg (fun f => List.zipWith f _ dReal) (funext fun x => funext fun y => by ring)
    have hz2 : List.zipWith (fun x y => x - α * y)
        (List.zipWith (fun x y => (1 - t) * x + t * y)
          ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length))
        (dReal.drop B.powersQ.length) =
        List.zipWith (fun x y => 1 * x + (-α) * y)
          (List.zipWith (fun x y => (1 - t) * x + t * y)
            ((B.thetaAt rLo).drop B.powersQ.length) ((B.thetaAt rHi).drop B.powersQ.length))
          (dReal.drop B.powersQ.length) := by
      refine congrArg (fun f => List.zipWith f _ (dReal.drop B.powersQ.length))
        (funext fun x => funext fun y => by ring)
    have hsum_pw :
        ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psi2Power p.1 cMid)).sum =
        (1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
          t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psi2Power p.1 cMid)).sum -
          α * ((B.powersQ.zip dReal).map (fun p => p.2 * psi2Power p.1 cMid)).sum := by
      rw [hth_q, hz1, hp_q, hp_lin]; ring
    have hsum_ch :
        ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
          (fun p => p.2 * psi2Cheb p.1 cMid)).sum =
        (1 - t) * ((((List.range B.mMax).map (· + 1)).zip
            ((B.thetaAt rLo).drop B.powersQ.length)).map (fun p => p.2 * psi2Cheb p.1 cMid)).sum +
          t * ((((List.range B.mMax).map (· + 1)).zip
            ((B.thetaAt rHi).drop B.powersQ.length)).map (fun p => p.2 * psi2Cheb p.1 cMid)).sum -
          α * ((((List.range B.mMax).map (· + 1)).zip (dReal.drop B.powersQ.length)).map
            (fun p => p.2 * psi2Cheb p.1 cMid)).sum := by
      rw [hth_q, list_drop_zipWith_1d, list_drop_zipWith_1d, hz2, hc_q, hc_lin]; ring
    have hhw_ne : B.rhoHiR - B.rhoLoR ≠ 0 := (sub_pos.mpr hband).ne'
    have hα_eq : α = 4 * (t * (1 - t)) * (ratioR * ratioR) := by
      dsimp [α, sLo, sHi, hw, ratioR]
      field_simp [hhw_ne]
      ring
    have hα_nn : 0 ≤ α := by
      rw [hα_eq]
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht0 (sub_nonneg.mpr ht1)))
        (mul_self_nonneg _)
    have hα_le : α ≤ ratioR * ratioR := by
      rw [hα_eq]
      have ht1t_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2)]
      have h4 : 4 * (t * (1 - t)) ≤ 1 := by linarith only [ht1t_le]
      exact (mul_le_mul_of_nonneg_right h4 (mul_self_nonneg _)).trans_eq (one_mul _)
    set S_pw := ((B.powersQ.zip dReal).map (fun p => p.2 * psi2Power p.1 cMid)).sum
    set S_ch := ((((List.range B.mMax).map (· + 1)).zip (dReal.drop B.powersQ.length)).map
      (fun p => p.2 * psi2Cheb p.1 cMid)).sum
    have hα_bound : α * (S_pw + S_ch) ≤ ratioR * ratioR * (M_pw + M_ch) := by
      have h1 : α * (S_pw + S_ch) ≤ α * (M_pw + M_ch) :=
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((abs_add_le S_pw S_ch).trans (add_le_add hM_pw_ge hM_ch_ge)))
          hα_nn
      have hM_nn : 0 ≤ M_pw + M_ch :=
        (add_nonneg (abs_nonneg S_pw) (abs_nonneg S_ch)).trans (add_le_add hM_pw_ge hM_ch_ge)
      exact h1.trans (mul_le_mul_of_nonneg_right hα_le hM_nn)
    rw [hsum_pw, hsum_ch] at hρ_sag_ineq
    have hS_eq :
        (1 - t) * gap1D'' B rLo cMid + t * gap1D'' B rHi cMid -
          16 * sagH +
          ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
            t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psi2Power p.1 cMid)).sum -
            α * S_pw) +
          ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rLo).drop B.powersQ.length)).map (fun p => p.2 * psi2Cheb p.1 cMid)).sum +
            t * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rHi).drop B.powersQ.length)).map (fun p => p.2 * psi2Cheb p.1 cMid)).sum -
            α * S_ch) -
          ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
            t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psi2Power p.1 cMid)).sum) -
          ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rLo).drop B.powersQ.length)).map (fun p => p.2 * psi2Cheb p.1 cMid)).sum +
            t * ((((List.range B.mMax).map (· + 1)).zip
              ((B.thetaAt rHi).drop B.powersQ.length)).map (fun p => p.2 * psi2Cheb p.1 cMid)).sum) =
        (1 - t) * gap1D'' B rLo cMid + t * gap1D'' B rHi cMid -
          16 * sagH - α * (S_pw + S_ch) := by
      dsimp [S_pw, S_ch]; ring
    rw [hS_eq] at hρ_sag_ineq
    linarith only [hρ_sag_ineq, hα_bound]

private lemma eval1DF2Mvt_sound (B : MidRhoBasis) (bTh : List Ball48) (bc' b1mc : Ball48)
    {ρ c cMid : ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (hbc' : bc'.contains c) (hbc'_ok : bc'.ok = true)
    (hc_lo_pos : 0 < ballLoR bc') (hc_hi_lt1 : ballHiR bc' < 1)
    (hcMid_bds : ballLoR bc' ≤ cMid ∧ cMid ≤ ballHiR bc')
    (h1mc_sub_ok : (bSub b1 bc').ok = true)
    (hb1mc_eq : b1mc = bClamp01 (bSub b1 bc'))
    (hcMid_eq : cMid = bCenterReal bc')
    (hok : (eval1DF2Mvt B bTh bc' b1mc).ok = true) :
    (eval1DF2Mvt B bTh bc' b1mc).contains (gap1D'' B ρ c - gap1D'' B ρ cMid) := by
  unfold eval1DF2Mvt at hok ⊢
  dsimp only at hok ⊢
  have hm_mvt := bMul_ok_imp hok
  have hs_gp := bSub_ok_imp hm_mvt.1
  have hs_u3 := bSub_ok_imp hs_gp.1
  have hm_38 := bMul_ok_imp hs_gp.2
  have hs_t := bSub_ok_imp hm_38.2
  have hd_t1 := bDiv_ok_imp hs_t.1
  have hm_t1 := bMul_ok_imp hd_t1.2
  have hd_t2 := bDiv_ok_imp hs_t.2
  have hm_t2 := bMul_ok_imp hd_t2.2
  have hf3 : ∀ ξ, ballLoR bc' ≤ ξ → ξ ≤ ballHiR bc' →
      (bSub (bSub (bEvalU3OfT2 B.powers B.mMax bTh bc') (bEvalU3OfT2 B.powers B.mMax bTh b1mc))
        (bMul (bOfRat 3 8)
          (bSub (bDiv b1 (bMul (bMul bc' bc') (bSqrt bc')))
                (bDiv b1 (bMul (bMul b1mc b1mc) (bSqrt b1mc)))))).contains (gap1D''' B ρ ξ) := by
    intro ξ hξ_lo hξ_hi
    have hξ0 : 0 < ξ := lt_of_lt_of_le hc_lo_pos hξ_lo
    have hξ1 : ξ < 1 := lt_of_le_of_lt hξ_hi hc_hi_lt1
    have hξ_b : bc'.contains ξ :=
      Ball48.contains_of_between (ballLoR_contains hbc'_ok) (ballHiR_contains hbc'_ok) hξ_lo hξ_hi
    have h1mξ_b : b1mc.contains (1 - ξ) := by
      rw [hb1mc_eq]
      exact bClamp01_sound (bSub_sound b1_sound hξ_b h1mc_sub_ok) (by linarith only [hξ1]) (by linarith only [hξ0])
    have hu3_1 := bEvalU3OfT2_sound B.powers B.mMax hTh hξ_b hξ0.le hs_u3.1
    have hu3_2 := bEvalU3OfT2_sound B.powers B.mMax hTh h1mξ_b (by linarith only [hξ1]) hs_u3.2
    have hbt1 := (bDiv_sound b1_sound
      (bMul_sound (bMul_sound hξ_b hξ_b hm_t1.1) (bSqrt_sound hξ_b hm_t1.2).2 hd_t1.2) hs_t.1).2
    have hbt2 := (bDiv_sound b1_sound
      (bMul_sound (bMul_sound h1mξ_b h1mξ_b hm_t2.1) (bSqrt_sound h1mξ_b hm_t2.2).2 hd_t2.2) hs_t.2).2
    have h38 : (bOfRat 3 8).contains ((3 : ℝ) / 8) := by
      simpa using (bOfRat_sound 3 8 hm_38.1).2
    have hr := bSub_sound (bSub_sound hu3_1 hu3_2 hs_gp.1)
      (bMul_sound h38 (bSub_sound hbt1 hbt2 hm_38.2) hs_gp.2) hm_mvt.1
    unfold gap1D''' MidRhoBasis.powersQ
    convert hr using 1
  have hc_bds : ballLoR bc' ≤ c ∧ c ≤ ballHiR bc' := ballLoR_le_and_le_ballHiR hbc'
  have hd_gap2 : ∀ ξ, ballLoR bc' ≤ ξ → ξ ≤ ballHiR bc' →
      HasDerivAt (gap1D'' B ρ) (gap1D''' B ρ ξ) ξ := fun ξ h1 h2 =>
    hasDerivAt_gap1D'' B ρ (lt_of_lt_of_le hc_lo_pos h1) (lt_of_le_of_lt h2 hc_hi_lt1)
  have hΔc : (bDelta bc').contains (c - cMid) := hcMid_eq ▸ bDelta_contains hbc'
  rcases lt_trichotomy cMid c with hlt | heq | hgt
  · have hcont : ContinuousOn (gap1D'' B ρ) (Set.Icc cMid c) := fun y hy =>
      (hd_gap2 y (le_trans hcMid_bds.1 hy.1) (le_trans hy.2 hc_bds.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo cMid c, HasDerivAt (gap1D'' B ρ) (gap1D''' B ρ y) y :=
      fun y hy => hd_gap2 y (le_trans hcMid_bds.1 hy.1.le) (le_trans hy.2.le hc_bds.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gap1D'' B ρ) (gap1D''' B ρ)
      hlt hcont hderiv
    have hval : gap1D'' B ρ c - gap1D'' B ρ cMid = gap1D''' B ρ ξ * (c - cMid) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [hval]
    exact bMul_sound (hf3 ξ (le_trans hcMid_bds.1 hξ.1.le) (le_trans hξ.2.le hc_bds.2)) hΔc hok
  · subst heq
    have hval : gap1D'' B ρ cMid - gap1D'' B ρ cMid = gap1D''' B ρ cMid * (cMid - cMid) := by ring
    rw [hval]
    exact bMul_sound (hf3 cMid hcMid_bds.1 hcMid_bds.2) hΔc hok
  · have hcont : ContinuousOn (gap1D'' B ρ) (Set.Icc c cMid) := fun y hy =>
      (hd_gap2 y (le_trans hc_bds.1 hy.1) (le_trans hy.2 hcMid_bds.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo c cMid, HasDerivAt (gap1D'' B ρ) (gap1D''' B ρ y) y :=
      fun y hy => hd_gap2 y (le_trans hc_bds.1 hy.1.le) (le_trans hy.2.le hcMid_bds.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gap1D'' B ρ) (gap1D''' B ρ)
      hgt hcont hderiv
    have hval : gap1D'' B ρ c - gap1D'' B ρ cMid = gap1D''' B ρ ξ * (c - cMid) := by
      have hmul : gap1D''' B ρ ξ * (cMid - c) = gap1D'' B ρ cMid - gap1D'' B ρ c := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      linarith only [hmul]
    rw [hval]
    exact bMul_sound (hf3 ξ (le_trans hc_bds.1 hξ.1.le) (le_trans hξ.2.le hcMid_bds.2)) hΔc hok

set_option maxRecDepth 8192 in
/-- Soundness of `eval1DF2CombinedPred` (`0 < gap1D'' B ρ c`). -/
theorem eval1DF2CombinedPred_sound
    (B : MidRhoBasis) {bc bρ : Ball48} {c ρ : ℝ}
    (hc : bc.contains c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hok : eval1DF2CombinedPred B bc bρ = true) :
    0 < gap1D'' B ρ c := by
  unfold eval1DF2CombinedPred at hok
  dsimp only at hok
  set bc' := bClamp01 bc
  set b1mc := bClamp01 (bSub b1 bc')
  set bcMid := bCenter bc'
  set b1mcMid := bSub b1 bcMid
  set bLo := bEndLo bρ
  set bHi := bEndHi bρ
  set bBandW := bSub (bOfRat B.rhoHiN B.rhoHiD) (bOfRat B.rhoLoN B.rhoLoD)
  cases hguards : (bIsPos bc' && bIsPos b1mc && bIsPos (bSub b1 bc') &&
      bIsPos (bAdd b1 bLo) && bIsPos (bSub b1 bHi) && bIsPos bBandW)
  · simp only [hguards, Bool.not_false, ↓reduceIte] at hok
    exact eval1DF2Pred_sound B hc hc0 hc1 hρ hρ1 hok
  · simp only [hguards, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hg5 := (Bool.and_eq_true _ _).mp hguards
    have hg4 := (Bool.and_eq_true _ _).mp hg5.1
    have hg3 := (Bool.and_eq_true _ _).mp hg4.1
    have hg2 := (Bool.and_eq_true _ _).mp hg3.1
    have hg1 := (Bool.and_eq_true _ _).mp hg2.1
    set bThLo := B.bThetaOfBall bLo
    set bThHi := B.bThetaOfBall bHi
    set bTh := B.bThetaOfBall bρ
    set bQuadOk : Bool := match B.coefs with
      | .lin _ _ => true
      | .quad a b d =>
        (((a.zip b).zip d).map fun (p : ((Int × Nat) × (Int × Nat)) × (Int × Nat)) =>
          bOfRat p.2.1 p.2.2).all (·.ok)
    cases hth_ok : (bThLo.all (·.ok) && bThHi.all (·.ok) && bTh.all (·.ok) && bQuadOk)
    · simp only [hth_ok, Bool.not_false, ↓reduceIte] at hok
      exact eval1DF2Pred_sound B hc hc0 hc1 hρ hρ1 hok
    · simp only [hth_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      split_ifs at hok with htot_pos
      · have hth3 := (Bool.and_eq_true _ _).mp hth_ok
        have hth2 := (Bool.and_eq_true _ _).mp hth3.1
        have hth1 := (Bool.and_eq_true _ _).mp hth2.1
        have htot_ok := bIsPos_ok_imp htot_pos
        have ha_tot := bAdd_ok_imp htot_ok
        have hs_theta := bSub_ok_imp ha_tot.1
        have hs_rho := bSub_ok_imp hs_theta.1
        have hbg2Mid_ok := hs_rho.1
        have hSagHRho_ok := hs_rho.2
        have hSagTheta_ok := hs_theta.2
        have hbMvt_ok := ha_tot.2
        have hbc' := bClamp01_sound hc hc0 hc1
        have hbc'_ok := bIsPos_ok_imp hg1.1
        have hb1mc_ok := bIsPos_ok_imp hg1.2
        have h1mc_sub_ok : (bSub b1 bc').ok = true := bClamp01_ok_imp hb1mc_ok
        have hc_lo_pos : 0 < ballLoR bc' := ballLoR_pos_of_bIsPos hg1.1
        have hc_hi_lt1 : ballHiR bc' < 1 := by
          have hs := bSub_sound b1_sound (ballHiR_contains hbc'_ok) (bIsPos_ok_imp hg2.2)
          have hpos := bIsPos_sound hg2.2 hs
          linarith
        set cMid : ℝ := bCenterReal bc'
        have hcMid_bds : ballLoR bc' ≤ cMid ∧ cMid ≤ ballHiR bc' :=
          ballLoR_le_center_le_ballHiR bc'
        have hcMid0 : 0 < cMid := lt_of_lt_of_le hc_lo_pos hcMid_bds.1
        have hcMid1 : cMid < 1 := lt_of_le_of_lt hcMid_bds.2 hc_hi_lt1
        have hbcMid_c : bcMid.contains cMid := bCenter_contains hbc'_ok
        have hb1mcMid_ok : b1mcMid.ok = true :=
          eval1DF2BgMid_b1mcMid_ok B bThLo bThHi bLo bHi bcMid b1mcMid hbg2Mid_ok
        have hb1mcMid_c : b1mcMid.contains (1 - cMid) :=
          bSub_sound b1_sound hbcMid_c hb1mcMid_ok
        have hbLo_ok : bLo.ok = true := (bAdd_ok_imp (bIsPos_ok_imp hg3.2)).2
        have hbHi_ok : bHi.ok = true := (bSub_ok_imp (bIsPos_ok_imp hg4.2)).2
        set rLo : ℝ := ballLoR bρ
        set rHi : ℝ := ballHiR bρ
        have hrLo_c : bLo.contains rLo := bEndLo_contains hbLo_ok
        have hrHi_c : bHi.contains rHi := bEndHi_contains hbHi_ok
        have hrLo_gt_m1 : -1 < rLo := by
          have hpos := bIsPos_sound hg3.2 (bAdd_sound b1_sound hrLo_c (bIsPos_ok_imp hg3.2))
          linarith
        have hrHi_lt_1 : rHi < 1 := by
          have hpos := bIsPos_sound hg4.2 (bSub_sound b1_sound hrHi_c (bIsPos_ok_imp hg4.2))
          linarith
        have hr_bds : rLo ≤ ρ ∧ ρ ≤ rHi := ballLoR_le_and_le_ballHiR hρ
        have hrLo_le_hi : rLo ≤ rHi := le_trans hr_bds.1 hr_bds.2
        have hrLo_abs : |rLo| ≤ 1 := abs_le.mpr ⟨hrLo_gt_m1.le, by linarith⟩
        have hrHi_abs : |rHi| ≤ 1 := abs_le.mpr ⟨by linarith, hrHi_lt_1.le⟩
        have hband : B.rhoLoR < B.rhoHiR := by
          have hbw_ok := bIsPos_ok_imp hg5.2
          have hbw_sub := bSub_ok_imp hbw_ok
          have hlo := (bOfRat_sound B.rhoLoN B.rhoLoD hbw_sub.2).2
          have hhi := (bOfRat_sound B.rhoHiN B.rhoHiD hbw_sub.1).2
          have hpos := bIsPos_sound hg5.2 (bSub_sound hhi hlo hbw_ok)
          unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
          linarith
        have hThLo := bThetaOfBall_sound B hrLo_c hth1.1
        have hThHi := bThetaOfBall_sound B hrHi_c hth1.2
        have hbg2Mid_c := eval1DF2BgMid_sound B bThLo bThHi bLo bHi bcMid b1mcMid
          hThLo hThHi hrLo_c hrLo_abs hrHi_c hrHi_abs hbcMid_c hcMid0.le hb1mcMid_c (by linarith) hbg2Mid_ok
        set pA : ℝ := (1 + rLo) / 2
        set dB : ℝ := (1 - rHi) / 2
        set sagH : ℝ := ((rHi - rLo) ^ 2 / 256) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB))
        have hSagHRho_c := eval1DF2SagHRho_sound bLo bHi hrLo_c hrHi_c hSagHRho_ok
        set t : ℝ := if rLo = rHi then 0 else (ρ - rLo) / (rHi - rLo)
        have ht0 : 0 ≤ t := by
          by_cases heq : rLo = rHi
          · simp [t, heq]
          · simp only [t, heq, ↓reduceIte]
            exact div_nonneg (sub_nonneg.mpr hr_bds.1) (sub_pos.mpr (lt_of_le_of_ne hrLo_le_hi heq)).le
        have ht1 : t ≤ 1 := by
          by_cases heq : rLo = rHi
          · simp [t, heq]
          · simp only [t, heq, ↓reduceIte]
            exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hrLo_le_hi heq))).mpr (by linarith [hr_bds.2])
        have hρ_eq : ρ = (1 - t) * rLo + t * rHi := by
          by_cases heq : rLo = rHi
          · have hρeq : ρ = rLo := le_antisymm (heq ▸ hr_bds.2) hr_bds.1
            simp [t, heq, hρeq]
          · have hden : rHi - rLo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
            simp only [t, heq, ↓reduceIte]
            field_simp [hden]; ring
        have hmin_le : Min.min (gap1D'' B rLo cMid) (gap1D'' B rHi cMid) ≤
            (1 - t) * gap1D'' B rLo cMid + t * gap1D'' B rHi cMid := by
          have h1 : Min.min (gap1D'' B rLo cMid) (gap1D'' B rHi cMid) ≤ gap1D'' B rLo cMid := min_le_left _ _
          have h2 : Min.min (gap1D'' B rLo cMid) (gap1D'' B rHi cMid) ≤ gap1D'' B rHi cMid := min_le_right _ _
          nlinarith only [h1, h2, ht0, ht1]
        have hsagH_bds := hRho_sag_bound hrLo_gt_m1 hr_bds.1 hr_bds.2 hrHi_lt_1
        have hΔh_le : hRho ρ - ((1 - t) * hRho rLo + t * hRho rHi) ≤ sagH := by
          simpa [t, pA, dB, sagH] using hsagH_bds.2
        have hρ_sag_ineq :
            (1 - t) * gap1D'' B rLo cMid + t * gap1D'' B rHi cMid -
              16 * sagH +
              ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
              ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
                (fun p => p.2 * psi2Cheb p.1 cMid)).sum -
              ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
                t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psi2Power p.1 cMid)).sum) -
              ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rLo).drop B.powersQ.length)).map
                  (fun p => p.2 * psi2Cheb p.1 cMid)).sum +
                t * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rHi).drop B.powersQ.length)).map
                  (fun p => p.2 * psi2Cheb p.1 cMid)).sum) ≤
            gap1D'' B ρ cMid := by
          have hmul : 16 * (hRho ρ - ((1 - t) * hRho rLo + t * hRho rHi)) ≤ 16 * sagH := by
            linarith only [hΔh_le]
          have hdiff :
              gap1D'' B ρ cMid -
                ((1 - t) * gap1D'' B rLo cMid + t * gap1D'' B rHi cMid -
                  16 * sagH +
                  ((B.powersQ.zip (B.thetaAt ρ)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
                  ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt ρ).drop B.powersQ.length)).map
                    (fun p => p.2 * psi2Cheb p.1 cMid)).sum -
                  ((1 - t) * ((B.powersQ.zip (B.thetaAt rLo)).map (fun p => p.2 * psi2Power p.1 cMid)).sum +
                    t * ((B.powersQ.zip (B.thetaAt rHi)).map (fun p => p.2 * psi2Power p.1 cMid)).sum) -
                  ((1 - t) * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rLo).drop B.powersQ.length)).map
                      (fun p => p.2 * psi2Cheb p.1 cMid)).sum +
                    t * ((((List.range B.mMax).map (· + 1)).zip ((B.thetaAt rHi).drop B.powersQ.length)).map
                      (fun p => p.2 * psi2Cheb p.1 cMid)).sum)) =
              16 * sagH - 16 * (hRho ρ - ((1 - t) * hRho rLo + t * hRho rHi)) := by
            rw [gap1D''_decomp B ρ cMid, gap1D''_decomp B rLo cMid, gap1D''_decomp B rHi cMid]
            ring
          linarith only [hmul, hdiff]
        obtain ⟨S_th, hSagTheta_c, hSagTheta_le⟩ := eval1DF2SagTheta_sound B bLo bHi bcMid b1mcMid bBandW
          hrLo_c hrHi_c hbcMid_c hcMid0 hcMid1 hb1mcMid_c hband ht0 ht1 hρ_eq
          hth3.2 hSagTheta_ok rfl hρ_sag_ineq
        have hTh := bThetaOfBall_sound B hρ hth2.2
        have hbBase_c := bSub_sound (bSub_sound hbg2Mid_c hSagHRho_c hs_theta.1) hSagTheta_c ha_tot.1
        have hbase_le : Min.min (gap1D'' B rLo cMid) (gap1D'' B rHi cMid) - 16 * sagH - S_th ≤
            gap1D'' B ρ cMid := by
          linarith only [hmin_le, hSagTheta_le]
        have hΔgap_c := eval1DF2Mvt_sound B bTh bc' b1mc hTh hbc' hbc'_ok
          hc_lo_pos hc_hi_lt1 hcMid_bds h1mc_sub_ok rfl rfl hbMvt_ok
        have hmvt_c := bAdd_sound hbBase_c hΔgap_c htot_ok
        have hpos := bIsPos_sound htot_pos hmvt_c
        dsimp [sagH, pA, dB] at hbase_le
        linarith only [hbase_le, hpos]
      · exact eval1DF2Pred_sound B hc hc0 hc1 hρ hρ1 hok

/-- Complete 1D certificate check on `[0, cCut] × [ρLo, ρHi]` and `[cCut, 1/2] × [ρLo, ρHi]`
    using `eval1DCombinedMVTPred` on `tree1` and `eval1DF2CombinedPred` on `tree2`. -/
def eval1DCombined_ok (B : MidRhoBasis) (rBox : RatInterval) (cCut : ℚ)
    (tree1 tree2 : SplitTree2DFast) : Bool :=
  decide (0 < cCut ∧ cCut < 1 / 2) &&
    verifySplitTree2DFast (eval1DDirectPred B) (eval1DCombinedMVTPred B)
      0 1 cCut.num cCut.den rBox.loN rBox.loD rBox.hiN rBox.hiD tree1 &&
    verifySplitTree2DFast (eval1DF2Pred B) (eval1DF2CombinedPred B)
      cCut.num cCut.den 1 2 rBox.loN rBox.loD rBox.hiN rBox.hiD tree2

/-- Full 1D soundness (`hU_1d`) across all `c ∈ (0, 1), c ≠ 1/2` and `ρ ∈ rBox`
    from `eval1DCombined_ok`. -/
theorem eval1DCombined_sound
    (B : MidRhoBasis) (rBox : RatInterval) (cCut : ℚ)
    (tree1 tree2 : SplitTree2DFast)
    (hok : eval1DCombined_ok B rBox cCut tree1 tree2 = true)
    {ρ : ℝ} (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc_half : c ≠ 1 / 2) :
    Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho ρ - 1) <
      evalUBasis B ρ c + evalUBasis B ρ (1 - c) - 1 := by
  unfold eval1DCombined_ok at hok
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hcut_rat := of_decide_eq_true hp1.1
  have hcCut_pos : (0 : ℝ) < (cCut : ℝ) := by exact_mod_cast hcut_rat.1
  have hcCut_lt : (cCut : ℝ) < 1 / 2 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hcut_rat.2
  have hcCut_eq : (cCut.num : ℝ) / (cCut.den : ℝ) = (cCut : ℝ) := (Rat.cast_def cCut).symm
  have htree1 : ∀ x y : ℝ,
      (0 : ℝ) ≤ x → x ≤ (cCut : ℝ) →
      rBox.mem y → |y| ≤ 1 →
      0 < gap1D (evalUBasis B y) y x := by
    have hsound := verifySplitTree2DFast_sound (eval1DDirectPred B) (eval1DCombinedMVTPred B)
      (fun x y => 0 ≤ x → x ≤ 1 → |y| ≤ 1 → 0 < gap1D (evalUBasis B y) y x)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DDirectPred_sound B hbx hx0 hx1 hby hy1 hp)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DCombinedMVTPred_sound B hbx hx0 hx1 hby hy1 hp)
      0 1 cCut.num cCut.den rBox.loN rBox.loD rBox.hiN rBox.hiD tree1 hp1.2
    intro x y hx0 hxcut hy hy1
    have hx0' : ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) ≤ x := by norm_num; exact hx0
    have hxcut' : x ≤ (cCut.num : ℝ) / (cCut.den : ℝ) := by rw [hcCut_eq]; exact hxcut
    exact hsound x y hx0' hxcut' hy.1 hy.2 hx0 (le_trans hxcut hcCut_lt.le |>.trans (by norm_num)) hy1
  have htree2 : ∀ x y : ℝ,
      (cCut : ℝ) ≤ x → x ≤ 1 / 2 →
      rBox.mem y → |y| ≤ 1 →
      0 < gap1D'' B y x := by
    have hsound := verifySplitTree2DFast_sound (eval1DF2Pred B) (eval1DF2CombinedPred B)
      (fun x y => 0 ≤ x → x ≤ 1 → |y| ≤ 1 → 0 < gap1D'' B y x)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DF2Pred_sound B hbx hx0 hx1 hby hy1 hp)
      (fun _ _ hp x y hbx hby hx0 hx1 hy1 => eval1DF2CombinedPred_sound B hbx hx0 hx1 hby hy1 hp)
      cCut.num cCut.den 1 2 rBox.loN rBox.loD rBox.hiN rBox.hiD tree2 hp2.2
    intro x y hxcut hx_half hy hy1
    have hxcut' : (cCut.num : ℝ) / (cCut.den : ℝ) ≤ x := by rw [hcCut_eq]; exact hxcut
    have hx_half' : x ≤ ((1 : Int) : ℝ) / ((2 : Nat) : ℝ) := by norm_num; exact hx_half
    exact hsound x y hxcut' hx_half' hy.1 hy.2 (le_trans hcCut_pos.le hxcut) (le_trans hx_half (by norm_num)) hy1
  have hgap_left : ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < gap1D (evalUBasis B ρ) ρ x := by
    intro x hx0 hx_half
    rcases le_or_gt x (cCut : ℝ) with hx_le | hx_gt
    · exact htree1 x ρ hx0.le hx_le hρ_mem hρ_abs
    · have hderiv'_neg : ∀ z : ℝ, (cCut : ℝ) ≤ z → z < 1 / 2 → gap1D' B ρ z < 0 := by
        intro z hz_lo hz_hi
        have hcont : ContinuousOn (gap1D' B ρ) (Set.Icc z (1 / 2)) := fun w hw =>
          (hasDerivAt_gap1D' B ρ (lt_of_lt_of_le (lt_of_lt_of_le hcCut_pos hz_lo) hw.1)
            (lt_of_le_of_lt hw.2 (by norm_num))).continuousAt.continuousWithinAt
        have hderiv : ∀ w ∈ Set.Ioo z (1 / 2), HasDerivAt (gap1D' B ρ) (gap1D'' B ρ w) w := fun w hw =>
          hasDerivAt_gap1D' B ρ (lt_of_lt_of_le (lt_of_lt_of_le hcCut_pos hz_lo) hw.1.le)
            (lt_trans hw.2 (by norm_num))
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gap1D' B ρ) (gap1D'' B ρ) hz_hi hcont hderiv
        have hpos_d2 : 0 < gap1D'' B ρ ξ :=
          htree2 ξ ρ (le_trans hz_lo hξ.1.le) hξ.2.le hρ_mem hρ_abs
        have hden : 0 < (1 / 2 : ℝ) - z := sub_pos.mpr hz_hi
        rw [gap1D'_half] at hslope
        have hneg : 0 - gap1D' B ρ z = gap1D'' B ρ ξ * ((1 / 2 : ℝ) - z) := by
          rw [hslope, div_mul_cancel₀ _ hden.ne']
        nlinarith
      have hcont : ContinuousOn (gap1D (evalUBasis B ρ) ρ) (Set.Icc x (1 / 2)) := fun w hw =>
        (hasDerivAt_gap1D B ρ (lt_of_lt_of_le hx0 hw.1)
          (lt_of_le_of_lt hw.2 (by norm_num))).continuousAt.continuousWithinAt
      have hderiv : ∀ w ∈ Set.Ioo x (1 / 2),
          HasDerivAt (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ w) w := fun w hw =>
        hasDerivAt_gap1D B ρ (lt_trans hx0 hw.1) (lt_trans hw.2 (by norm_num))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (gap1D (evalUBasis B ρ) ρ) (gap1D' B ρ) hx_half hcont hderiv
      have hneg_d1 : gap1D' B ρ ξ < 0 := hderiv'_neg ξ (le_trans hx_gt.le hξ.1.le) hξ.2
      have hden : 0 < (1 / 2 : ℝ) - x := sub_pos.mpr hx_half
      rw [gap1D_half] at hslope
      have heq : 0 - gap1D (evalUBasis B ρ) ρ x = gap1D' B ρ ξ * ((1 / 2 : ℝ) - x) := by
        rw [hslope, div_mul_cancel₀ _ hden.ne']
      nlinarith
  have hgap_c : 0 < gap1D (evalUBasis B ρ) ρ c := by
    rcases lt_or_gt_of_ne hc_half with hlt | hgt
    · exact hgap_left c hc0 hlt
    · rw [← gap1D_symm]
      exact hgap_left (1 - c) (by linarith) (by linarith)
  rw [gap1D_eq_sub] at hgap_c
  linarith

end Eval1D

end MflConj39MidRho1D
