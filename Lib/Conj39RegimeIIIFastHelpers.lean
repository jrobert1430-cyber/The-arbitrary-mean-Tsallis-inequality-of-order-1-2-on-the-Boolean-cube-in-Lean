/-
  Conjecture 3.9 Regime III — Shared Fast MVF & SplitTree Min-Radius Helpers.

  Contains:
    1. `mvf3_rad_le_mid_of_center_ub`, `mvf3_rad_le_mid_of_valC_ub`,
       `mvf2_rad_le_mid_of_center_ub`, and `mvf2_rad_le_mid_of_valC_ub`:
       automatic discharge of the `valAd.d*.rad ≤ valAd.d*.mid` disjuncts in
       `mvf3_box_sound` / `mvf2_box_sound` from a center-value upper bound (either
       real `fc ≤ Bv` or computable `valC.mid ≤ O48 + Bv * S48`) and a leaf
       box-radius floor (eliminating `A3Bound` / `T3A3Packed` / `T4A3Packed`).
    2. `treeLeafCheck2D` / `verifySplitTree2DFast_sound_with`,
       `treeLeafCheck3D` / `verifySplitTree3DFast_sound_with`,
       `treeHasMinRad2D` / `verifySplitTree2DFast_sound_minRad`,
       `treeHasMinRad3D` / `verifySplitTree3DFast_sound_minRad`, and
       `treeHasMinRadBox2D` / `verifySplitTree2DFast_sound_minRad_box`:
       computable leaf-predicate and min-radius certification for
       `SplitTree2DFast` / `SplitTree3DFast`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIADSound

namespace MflConj39RegimeIIIFastHelpers

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39RegimeIIIADSound

/-! ### 1. Automatic `rad ≤ mid` Discharge for `mvf3` / `mvf2` -/

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl

private lemma bAbs_mid_ge_O48 (a : Ball48) (hok : (bAbs a).ok = true) : O48 ≤ (bAbs a).mid := by
  rw [bAbs_eq_abs] at hok ⊢
  unfold Ball48.abs at hok ⊢
  dsimp only at hok ⊢
  simp only [nat_add_eq, nat_sub_eq, nat_div_eq] at hok ⊢
  cases haok : a.ok
  · simp [haok] at hok
  · simp only [haok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hlo : a.mid - a.rad ≥ O48
    · simp only [hlo, ↓reduceIte]
      omega
    · simp only [hlo, ↓reduceIte] at hok ⊢
      by_cases hhi : a.mid + a.rad ≤ O48
      · simp only [hhi, ↓reduceIte] at hok ⊢
        unfold Ball48.neg at hok ⊢
        dsimp only at hok ⊢
        simp only [nat_add_eq, nat_sub_eq] at hok ⊢
        by_cases h2 : a.mid ≤ O48 + O48
        · simp only [h2, ↓reduceIte]
          omega
        · simp [h2] at hok
      · simp only [hhi, ↓reduceIte]
        omega

private lemma bAbs_mid_ge_of_rad_gt_mid (a : Ball48) (hok : (bAbs a).ok = true)
    (hgt : a.mid < a.rad) : O48 + O48 / 2 ≤ (bAbs a).mid := by
  have hO48 : 0 < O48 := by unfold O48; omega
  have hO48_even : O48 = 2 * (O48 / 2) := by unfold O48; omega
  rw [bAbs_eq_abs] at hok ⊢
  unfold Ball48.abs at hok ⊢
  dsimp only at hok ⊢
  simp only [nat_add_eq, nat_sub_eq, nat_div_eq] at hok ⊢
  cases haok : a.ok
  · simp [haok] at hok
  · simp only [haok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hlo : a.mid - a.rad ≥ O48
    · simp only [hlo, ↓reduceIte]
      omega
    · simp only [hlo, ↓reduceIte] at hok ⊢
      by_cases hhi : a.mid + a.rad ≤ O48
      · simp only [hhi, ↓reduceIte] at hok ⊢
        unfold Ball48.neg at hok ⊢
        dsimp only at hok ⊢
        simp only [nat_add_eq, nat_sub_eq] at hok ⊢
        by_cases h2 : a.mid ≤ O48 + O48
        · simp only [h2, ↓reduceIte]
          omega
        · simp [h2] at hok
      · simp only [hhi, ↓reduceIte]
        have hsub : a.mid - a.rad = 0 := by omega
        have hmax : O48 ≤ Nat.max (O48 - (a.mid - a.rad)) (a.mid + a.rad - O48) := by
          rw [hsub, Nat.sub_zero]
          exact le_max_left _ _
        have hdiv : O48 / 2 ≤ Nat.max (O48 - (a.mid - a.rad)) (a.mid + a.rad - O48) / 2 :=
          Nat.div_le_div_right hmax
        omega

private lemma bMul_bAbs_bRad_mid (a : Ball48) (r : Nat) (hok : (bAbs a).ok = true) :
    (bMul (bAbs a) (bRad r)).mid = O48 + (((bAbs a).mid - O48) * r) / S48 := by
  have ha_ge : O48 ≤ (bAbs a).mid := bAbs_mid_ge_O48 a hok
  rw [bMul_eq_mul]
  unfold Ball48.mul bRad
  dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
  have ht : (decide True).beq (decide True) = true := rfl
  simp only [ha_ge, Nat.le_add_right O48 r, ht, ↓reduceIte, Nat.add_sub_cancel_left]

private lemma bAdd_mid_ge (u v : Ball48) (hu : O48 ≤ u.mid) (hv : O48 ≤ v.mid)
    (hok : (bAdd u v).ok = true) :
    u.mid ≤ (bAdd u v).mid ∧ v.mid ≤ (bAdd u v).mid ∧ O48 ≤ (bAdd u v).mid := by
  rw [bAdd_eq_add] at hok ⊢
  unfold Ball48.add at hok ⊢
  dsimp only at hok ⊢
  simp only [nat_add_eq, nat_sub_eq] at hok ⊢
  by_cases hsum : u.mid + v.mid ≥ O48
  · simp only [hsum, ↓reduceIte] at hok ⊢
    exact ⟨by omega, by omega, by omega⟩
  · simp [hsum] at hok

private lemma err_mid_lt_valC_mid_of_bIsPos_bSub {valC err : Ball48}
    (hpos : bIsPos (bSub valC err) = true) :
    err.mid + valC.rad < valC.mid := by
  rw [bIsPos_eq_isPos, bSub_eq_sub] at hpos
  unfold Ball48.isPos Ball48.sub Ball48.add Ball48.neg at hpos
  dsimp only at hpos
  simp only [nat_add_eq, nat_sub_eq] at hpos
  by_cases h1 : err.mid ≤ O48 + O48
  · simp only [h1, ↓reduceIte] at hpos
    by_cases h2 : valC.mid + (O48 + O48 - err.mid) ≥ O48
    · simp only [h2, ↓reduceIte] at hpos
      have hpos' := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hpos).2
      omega
    · simp [h2] at hpos
  · by_cases h3 : O48 ≤ valC.mid <;> simp [h1, h3] at hpos

private lemma err_mid_lt_of_bIsPos_bSub {valC err : Ball48} {fc : ℝ} {Bv : Nat}
    (hpos : bIsPos (bSub valC err) = true)
    (hC : valC.contains fc) (hfc : fc ≤ (Bv : ℝ))
    (herr_ge : O48 ≤ err.mid) :
    err.mid - O48 < Bv * S48 := by
  have hlt_nat := err_mid_lt_valC_mid_of_bIsPos_bSub hpos
  have hlt_r : ((err.mid - O48 : Nat) : ℝ) + (O48 : ℝ) + (valC.rad : ℝ) < (valC.mid : ℝ) := by
    have : err.mid - O48 + O48 + valC.rad < valC.mid := by omega
    exact_mod_cast this
  have hC' := (Ball48.contains_iff_scaled valC fc).mp hC
  have hfcS : fc * (S48 : ℝ) ≤ (Bv : ℝ) * (S48 : ℝ) :=
    mul_le_mul_of_nonneg_right hfc (Nat.cast_nonneg _)
  have hlt_prod : ((err.mid - O48 : Nat) : ℝ) < ((Bv * S48 : Nat) : ℝ) := by
    push_cast
    linarith [hC'.2.1]
  exact_mod_cast hlt_prod

private lemma rad_le_mid_of_err_lt {err d : Ball48} {r Bv : Nat}
    (herr_lt : err.mid - O48 < Bv * S48)
    (herr_ge : O48 ≤ err.mid)
    (hle : (bMul (bAbs d) (bRad r)).mid ≤ err.mid)
    (hd_ok : (bAbs d).ok = true)
    (hr : r = 0 ∨ Bv * S48 ≤ ((O48 / 2) * r) / S48) :
    bRad r = b0 ∨ d.rad ≤ d.mid := by
  rcases hr with rfl | hr_lb
  · exact Or.inl rfl
  · right
    by_contra hgt
    have hlt : d.mid < d.rad := Nat.lt_of_not_le hgt
    have habs_ge := bAbs_mid_ge_of_rad_gt_mid d hd_ok hlt
    have hmul_eq := bMul_bAbs_bRad_mid d r hd_ok
    have hdiv_mono : ((O48 / 2) * r) / S48 ≤ (((bAbs d).mid - O48) * r) / S48 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right r (by omega))
    rw [hmul_eq] at hle
    omega

private lemma mvf3_rad_le_mid_of_err_ub
    {bx by_ bz valC : Ball48} {valAd : A3} {Bv : Nat}
    (hmvf : mvf3 valC valAd (bRad bx.rad) (bRad by_.rad) (bRad bz.rad) = true)
    (herr_ub : ∀ err : Ball48, bIsPos (bSub valC err) = true → O48 ≤ err.mid → err.mid - O48 < Bv * S48)
    (hrx : bx.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bx.rad) / S48)
    (hry : by_.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * by_.rad) / S48)
    (hrz : bz.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bz.rad) / S48) :
    (bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid) ∧
    (bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid) ∧
    (bRad bz.rad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid) := by
  unfold mvf3 at hmvf
  cases hposC : bIsPos valC
  · simp [hposC] at hmvf
  · simp only [hposC] at hmvf
    set errX := bMul (bAbs valAd.dx) (bRad bx.rad)
    set errY := bMul (bAbs valAd.dy) (bRad by_.rad)
    set errZ := bMul (bAbs valAd.dz) (bRad bz.rad)
    set errXY := bAdd errX errY
    set err := bAdd errXY errZ
    have herr_ok : err.ok = true := (bSub_ok (bIsPos_ok hmvf)).2
    have herrXYZ_ok := bAdd_ok herr_ok
    have herrXY_ok := bAdd_ok herrXYZ_ok.1
    have hx_abs_ok : (bAbs valAd.dx).ok = true := (bMul_ok herrXY_ok.1).1
    have hy_abs_ok : (bAbs valAd.dy).ok = true := (bMul_ok herrXY_ok.2).1
    have hz_abs_ok : (bAbs valAd.dz).ok = true := (bMul_ok herrXYZ_ok.2).1
    have hx_ge : O48 ≤ errX.mid := by rw [bMul_bAbs_bRad_mid _ _ hx_abs_ok]; exact Nat.le_add_right O48 _
    have hy_ge : O48 ≤ errY.mid := by rw [bMul_bAbs_bRad_mid _ _ hy_abs_ok]; exact Nat.le_add_right O48 _
    have hz_ge : O48 ≤ errZ.mid := by rw [bMul_bAbs_bRad_mid _ _ hz_abs_ok]; exact Nat.le_add_right O48 _
    have hxy_ge := bAdd_mid_ge errX errY hx_ge hy_ge herrXYZ_ok.1
    have herr_ge := bAdd_mid_ge errXY errZ hxy_ge.2.2 hz_ge herr_ok
    have herr_lt := herr_ub err hmvf herr_ge.2.2
    refine ⟨?_, ?_, ?_⟩
    · exact rad_le_mid_of_err_lt herr_lt herr_ge.2.2 (le_trans hxy_ge.1 herr_ge.1) hx_abs_ok hrx
    · exact rad_le_mid_of_err_lt herr_lt herr_ge.2.2 (le_trans hxy_ge.2.1 herr_ge.1) hy_abs_ok hry
    · exact rad_le_mid_of_err_lt herr_lt herr_ge.2.2 herr_ge.2.1 hz_abs_ok hrz

/-- Automatically discharge the `valAd.d*.rad ≤ valAd.d*.mid` disjuncts of `mvf3_box_sound`
    from a center-value upper bound `fc ≤ Bv` and leaf radius bounds. -/
theorem mvf3_rad_le_mid_of_center_ub
    {bx by_ bz valC : Ball48} {valAd : A3} {fc : ℝ} {Bv : Nat}
    (hmvf : mvf3 valC valAd (bRad bx.rad) (bRad by_.rad) (bRad bz.rad) = true)
    (hC : valC.contains fc) (hfc : fc ≤ (Bv : ℝ))
    (hrx : bx.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bx.rad) / S48)
    (hry : by_.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * by_.rad) / S48)
    (hrz : bz.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bz.rad) / S48) :
    (bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid) ∧
    (bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid) ∧
    (bRad bz.rad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid) :=
  mvf3_rad_le_mid_of_err_ub hmvf
    (fun _ hpos herr_ge => err_mid_lt_of_bIsPos_bSub hpos hC hfc herr_ge) hrx hry hrz

/-- Automatically discharge the `valAd.d*.rad ≤ valAd.d*.mid` disjuncts of `mvf3_box_sound`
    directly from the computable center-ball cap `valC.mid ≤ O48 + Bv * S48` and leaf radius
    bounds, with zero real-value bounding required. -/
theorem mvf3_rad_le_mid_of_valC_ub
    {bx by_ bz valC : Ball48} {valAd : A3} {Bv : Nat}
    (hmvf : mvf3 valC valAd (bRad bx.rad) (bRad by_.rad) (bRad bz.rad) = true)
    (hvalC : valC.mid ≤ O48 + Bv * S48)
    (hrx : bx.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bx.rad) / S48)
    (hry : by_.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * by_.rad) / S48)
    (hrz : bz.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bz.rad) / S48) :
    (bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid) ∧
    (bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid) ∧
    (bRad bz.rad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid) :=
  mvf3_rad_le_mid_of_err_ub hmvf
    (fun _ hpos _herr_ge => by
      have hlt := err_mid_lt_valC_mid_of_bIsPos_bSub hpos
      omega)
    hrx hry hrz

private lemma mvf2_rad_le_mid_of_err_ub
    {bx by_ valC : Ball48} {valAd : A2} {Bv : Nat}
    (hmvf : mvf2 valC valAd (bRad bx.rad) (bRad by_.rad) = true)
    (herr_ub : ∀ err : Ball48, bIsPos (bSub valC err) = true → O48 ≤ err.mid → err.mid - O48 < Bv * S48)
    (hrx : bx.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bx.rad) / S48)
    (hry : by_.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * by_.rad) / S48) :
    (bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid) ∧
    (bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid) := by
  unfold mvf2 at hmvf
  cases hposC : bIsPos valC
  · simp [hposC] at hmvf
  · simp only [hposC] at hmvf
    set errX := bMul (bAbs valAd.dx) (bRad bx.rad)
    set errY := bMul (bAbs valAd.dy) (bRad by_.rad)
    set err := bAdd errX errY
    have herr_ok : err.ok = true := (bSub_ok (bIsPos_ok hmvf)).2
    have herrXY_ok := bAdd_ok herr_ok
    have hx_abs_ok : (bAbs valAd.dx).ok = true := (bMul_ok herrXY_ok.1).1
    have hy_abs_ok : (bAbs valAd.dy).ok = true := (bMul_ok herrXY_ok.2).1
    have hx_ge : O48 ≤ errX.mid := by rw [bMul_bAbs_bRad_mid _ _ hx_abs_ok]; exact Nat.le_add_right O48 _
    have hy_ge : O48 ≤ errY.mid := by rw [bMul_bAbs_bRad_mid _ _ hy_abs_ok]; exact Nat.le_add_right O48 _
    have herr_ge := bAdd_mid_ge errX errY hx_ge hy_ge herr_ok
    have herr_lt := herr_ub err hmvf herr_ge.2.2
    refine ⟨?_, ?_⟩
    · exact rad_le_mid_of_err_lt herr_lt herr_ge.2.2 herr_ge.1 hx_abs_ok hrx
    · exact rad_le_mid_of_err_lt herr_lt herr_ge.2.2 herr_ge.2.1 hy_abs_ok hry

/-- Automatically discharge the `valAd.d*.rad ≤ valAd.d*.mid` disjuncts of `mvf2_box_sound`
    from a center-value upper bound `fc ≤ Bv` and leaf radius bounds. -/
theorem mvf2_rad_le_mid_of_center_ub
    {bx by_ valC : Ball48} {valAd : A2} {fc : ℝ} {Bv : Nat}
    (hmvf : mvf2 valC valAd (bRad bx.rad) (bRad by_.rad) = true)
    (hC : valC.contains fc) (hfc : fc ≤ (Bv : ℝ))
    (hrx : bx.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bx.rad) / S48)
    (hry : by_.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * by_.rad) / S48) :
    (bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid) ∧
    (bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid) :=
  mvf2_rad_le_mid_of_err_ub hmvf
    (fun _ hpos herr_ge => err_mid_lt_of_bIsPos_bSub hpos hC hfc herr_ge) hrx hry

/-- Automatically discharge the `valAd.d*.rad ≤ valAd.d*.mid` disjuncts of `mvf2_box_sound`
    directly from the computable center-ball cap `valC.mid ≤ O48 + Bv * S48` and leaf radius
    bounds, with zero real-value bounding required. -/
theorem mvf2_rad_le_mid_of_valC_ub
    {bx by_ valC : Ball48} {valAd : A2} {Bv : Nat}
    (hmvf : mvf2 valC valAd (bRad bx.rad) (bRad by_.rad) = true)
    (hvalC : valC.mid ≤ O48 + Bv * S48)
    (hrx : bx.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * bx.rad) / S48)
    (hry : by_.rad = 0 ∨ Bv * S48 ≤ ((O48 / 2) * by_.rad) / S48) :
    (bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid) ∧
    (bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid) :=
  mvf2_rad_le_mid_of_err_ub hmvf
    (fun _ hpos _herr_ge => by
      have hlt := err_mid_lt_valC_mid_of_bIsPos_bSub hpos
      omega)
    hrx hry

/-! ### 2. Computable Leaf-Predicate & Min-Radius Checkers for `SplitTree2DFast` / `SplitTree3DFast` -/

/-- Decidable check that every `leaf false` node of `SplitTree2DFast` satisfies `leafPred bx by_`. -/
def treeLeafCheck2D (leafPred : Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat) : SplitTree2DFast → Bool
  | SplitTree2DFast.leaf direct =>
      Bool.casesOn direct
        (let bx := bOfInterval x0n x0d x1n x1d
         let by_ := bOfInterval y0n y0d y1n y1d
         leafPred bx by_)
        true
  | SplitTree2DFast.splitX mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (treeLeafCheck2D leafPred x0n x0d mn md y0n y0d y1n y1d l)
                  (treeLeafCheck2D leafPred mn md x1n x1d y0n y0d y1n y1d r))
        false
  | SplitTree2DFast.splitY mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (treeLeafCheck2D leafPred x0n x0d x1n x1d y0n y0d mn md l)
                  (treeLeafCheck2D leafPred x0n x0d x1n x1d mn md y1n y1d r))
        false

theorem verifySplitTree2DFast_sound_with
    (predDirect predFast leafPred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hDirect : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      predDirect bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (hFast : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      leafPred bx by_ = true →
      predFast bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : SplitTree2DFast)
    (ht : verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (hleaf : treeLeafCheck2D leafPred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf direct =>
    unfold verifySplitTree2DFast at ht
    unfold treeLeafCheck2D at hleaf
    dsimp only at ht hleaf
    set bx := bOfInterval x0n x0d x1n x1d
    set by_ := bOfInterval y0n y0d y1n y1d
    cases hok : Bool.and bx.ok by_.ok
    · simp [hok] at ht
    · simp only [hok] at ht
      have hok' := Bool.and_eq_true_iff.mp hok
      intro x y hx0 hx1 hy0 hy1
      have hbx := bOfInterval_sound hok'.1 hx0 hx1
      have hby := bOfInterval_sound hok'.2 hy0 hy1
      cases direct
      · simp only at ht hleaf
        exact hFast bx by_ hok'.1 hok'.2 hleaf ht x y hbx hby
      · simp only at ht
        exact hDirect bx by_ hok'.1 hok'.2 ht x y hbx hby
  | splitX mn md l r ihl ihr =>
    unfold verifySplitTree2DFast at ht
    unfold treeLeafCheck2D at hleaf
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht hleaf
      have hlr := Bool.and_eq_true_iff.mp ht
      have hl_lr := Bool.and_eq_true_iff.mp hleaf
      intro x y hx0 hx1 hy0 hy1
      by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d mn md y0n y0d y1n y1d hlr.1 hl_lr.1 x y hx0 hxm hy0 hy1
      · exact ihr mn md x1n x1d y0n y0d y1n y1d hlr.2 hl_lr.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
    · simp [hmd] at ht
  | splitY mn md l r ihl ihr =>
    unfold verifySplitTree2DFast at ht
    unfold treeLeafCheck2D at hleaf
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht hleaf
      have hlr := Bool.and_eq_true_iff.mp ht
      have hl_lr := Bool.and_eq_true_iff.mp hleaf
      intro x y hx0 hx1 hy0 hy1
      by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d x1n x1d y0n y0d mn md hlr.1 hl_lr.1 x y hx0 hx1 hy0 hym
      · exact ihr x0n x0d x1n x1d mn md y1n y1d hlr.2 hl_lr.2 x y hx0 hx1 (le_of_not_ge hym) hy1
    · simp [hmd] at ht

/-- Decidable check that every `leaf false` node of `SplitTree2DFast` has `minR ≤ bx.rad` and `minR ≤ by_.rad`. -/
def treeHasMinRad2D (minR : Nat)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat) : SplitTree2DFast → Bool :=
  treeLeafCheck2D (fun bx by_ => Bool.and (Nat.ble minR bx.rad) (Nat.ble minR by_.rad))
    x0n x0d x1n x1d y0n y0d y1n y1d

theorem verifySplitTree2DFast_sound_minRad
    (predDirect predFast : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (minR : Nat)
    (hDirect : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      predDirect bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (hFast : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      minR ≤ bx.rad → minR ≤ by_.rad →
      predFast bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : SplitTree2DFast)
    (ht : verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (hrad : treeHasMinRad2D minR x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y :=
  verifySplitTree2DFast_sound_with predDirect predFast
    (fun bx by_ => Bool.and (Nat.ble minR bx.rad) (Nat.ble minR by_.rad)) P
    hDirect
    (fun bx by_ hxok hyok hleaf hp x y hbx hby =>
      let hrad' := Bool.and_eq_true_iff.mp hleaf
      hFast bx by_ hxok hyok (Nat.le_of_ble_eq_true hrad'.1) (Nat.le_of_ble_eq_true hrad'.2) hp x y hbx hby)
    x0n x0d x1n x1d y0n y0d y1n y1d t ht hrad

/-- Decidable check that every `leaf false` node of `SplitTree3DFast` satisfies `leafPred bx by_ bz`. -/
def treeLeafCheck3D (leafPred : Ball48 → Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat) : SplitTree3DFast → Bool
  | SplitTree3DFast.leaf direct =>
      Bool.casesOn direct
        (let bx := bOfInterval x0n x0d x1n x1d
         let by_ := bOfInterval y0n y0d y1n y1d
         let bz := bOfInterval z0n z0d z1n z1d
         leafPred bx by_ bz)
        true
  | SplitTree3DFast.splitX mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (treeLeafCheck3D leafPred x0n x0d mn md y0n y0d y1n y1d z0n z0d z1n z1d l)
                  (treeLeafCheck3D leafPred mn md x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d r))
        false
  | SplitTree3DFast.splitY mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (treeLeafCheck3D leafPred x0n x0d x1n x1d y0n y0d mn md z0n z0d z1n z1d l)
                  (treeLeafCheck3D leafPred x0n x0d x1n x1d mn md y1n y1d z0n z0d z1n z1d r))
        false
  | SplitTree3DFast.splitZ mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (treeLeafCheck3D leafPred x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d mn md l)
                  (treeLeafCheck3D leafPred x0n x0d x1n x1d y0n y0d y1n y1d mn md z1n z1d r))
        false

theorem verifySplitTree3DFast_sound_with
    (predDirect predFast leafPred : Ball48 → Ball48 → Ball48 → Bool) (P : ℝ → ℝ → ℝ → Prop)
    (hDirect : ∀ bx by_ bz : Ball48, bx.ok = true → by_.ok = true → bz.ok = true →
      predDirect bx by_ bz = true → ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → P x y z)
    (hFast : ∀ bx by_ bz : Ball48, bx.ok = true → by_.ok = true → bz.ok = true →
      leafPred bx by_ bz = true →
      predFast bx by_ bz = true → ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → P x y z)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (t : SplitTree3DFast)
    (ht : verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true)
    (hleaf : treeLeafCheck3D leafPred x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true) :
    ∀ x y z : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      (z0n : ℝ) / (z0d : ℝ) ≤ z → z ≤ (z1n : ℝ) / (z1d : ℝ) →
      P x y z := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d with
  | leaf direct =>
    unfold verifySplitTree3DFast at ht
    unfold treeLeafCheck3D at hleaf
    dsimp only at ht hleaf
    set bx := bOfInterval x0n x0d x1n x1d
    set by_ := bOfInterval y0n y0d y1n y1d
    set bz := bOfInterval z0n z0d z1n z1d
    cases hok : Bool.and bx.ok (Bool.and by_.ok bz.ok)
    · simp [hok] at ht
    · simp only [hok] at ht
      have hok1 := Bool.and_eq_true_iff.mp hok
      have hok2 := Bool.and_eq_true_iff.mp hok1.2
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      have hbx := bOfInterval_sound hok1.1 hx0 hx1
      have hby := bOfInterval_sound hok2.1 hy0 hy1
      have hbz := bOfInterval_sound hok2.2 hz0 hz1
      cases direct
      · simp only at ht hleaf
        exact hFast bx by_ bz hok1.1 hok2.1 hok2.2 hleaf ht x y z hbx hby hbz
      · simp only at ht
        exact hDirect bx by_ bz hok1.1 hok2.1 hok2.2 ht x y z hbx hby hbz
  | splitX mn md l r ihl ihr =>
    unfold verifySplitTree3DFast at ht
    unfold treeLeafCheck3D at hleaf
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht hleaf
      have hlr := Bool.and_eq_true_iff.mp ht
      have hl_lr := Bool.and_eq_true_iff.mp hleaf
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d mn md y0n y0d y1n y1d z0n z0d z1n z1d hlr.1 hl_lr.1 x y z hx0 hxm hy0 hy1 hz0 hz1
      · exact ihr mn md x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d hlr.2 hl_lr.2 x y z (le_of_not_ge hxm) hx1 hy0 hy1 hz0 hz1
    · simp [hmd] at ht
  | splitY mn md l r ihl ihr =>
    unfold verifySplitTree3DFast at ht
    unfold treeLeafCheck3D at hleaf
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht hleaf
      have hlr := Bool.and_eq_true_iff.mp ht
      have hl_lr := Bool.and_eq_true_iff.mp hleaf
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d x1n x1d y0n y0d mn md z0n z0d z1n z1d hlr.1 hl_lr.1 x y z hx0 hx1 hy0 hym hz0 hz1
      · exact ihr x0n x0d x1n x1d mn md y1n y1d z0n z0d z1n z1d hlr.2 hl_lr.2 x y z hx0 hx1 (le_of_not_ge hym) hy1 hz0 hz1
    · simp [hmd] at ht
  | splitZ mn md l r ihl ihr =>
    unfold verifySplitTree3DFast at ht
    unfold treeLeafCheck3D at hleaf
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht hleaf
      have hlr := Bool.and_eq_true_iff.mp ht
      have hl_lr := Bool.and_eq_true_iff.mp hleaf
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      by_cases hzm : z ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d mn md hlr.1 hl_lr.1 x y z hx0 hx1 hy0 hy1 hz0 hzm
      · exact ihr x0n x0d x1n x1d y0n y0d y1n y1d mn md z1n z1d hlr.2 hl_lr.2 x y z hx0 hx1 hy0 hy1 (le_of_not_ge hzm) hz1
    · simp [hmd] at ht

/-- Decidable check that every `leaf false` node of `SplitTree3DFast` has `minR ≤ bx.rad, by_.rad, bz.rad`. -/
def treeHasMinRad3D (minR : Nat)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat) : SplitTree3DFast → Bool :=
  treeLeafCheck3D
    (fun bx by_ bz => Bool.and (Nat.ble minR bx.rad) (Bool.and (Nat.ble minR by_.rad) (Nat.ble minR bz.rad)))
    x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d

theorem verifySplitTree3DFast_sound_minRad
    (predDirect predFast : Ball48 → Ball48 → Ball48 → Bool) (P : ℝ → ℝ → ℝ → Prop)
    (minR : Nat)
    (hDirect : ∀ bx by_ bz : Ball48, bx.ok = true → by_.ok = true → bz.ok = true →
      predDirect bx by_ bz = true → ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → P x y z)
    (hFast : ∀ bx by_ bz : Ball48, bx.ok = true → by_.ok = true → bz.ok = true →
      minR ≤ bx.rad → minR ≤ by_.rad → minR ≤ bz.rad →
      predFast bx by_ bz = true → ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → P x y z)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (t : SplitTree3DFast)
    (ht : verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true)
    (hrad : treeHasMinRad3D minR x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true) :
    ∀ x y z : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      (z0n : ℝ) / (z0d : ℝ) ≤ z → z ≤ (z1n : ℝ) / (z1d : ℝ) →
      P x y z :=
  verifySplitTree3DFast_sound_with predDirect predFast
    (fun bx by_ bz => Bool.and (Nat.ble minR bx.rad) (Bool.and (Nat.ble minR by_.rad) (Nat.ble minR bz.rad))) P
    hDirect
    (fun bx by_ bz hxok hyok hzok hleaf hp x y z hbx hby hbz =>
      let hr1 := Bool.and_eq_true_iff.mp hleaf
      let hr2 := Bool.and_eq_true_iff.mp hr1.2
      hFast bx by_ bz hxok hyok hzok
        (Nat.le_of_ble_eq_true hr1.1) (Nat.le_of_ble_eq_true hr2.1) (Nat.le_of_ble_eq_true hr2.2)
        hp x y z hbx hby hbz)
    x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t ht hrad

private lemma ite_zero_one_le_one (p : Prop) [Decidable p] : (if p then 0 else 1) ≤ 1 := by
  by_cases h : p <;> simp [h]

private lemma ofRat_rad_le_one (num : Int) (den : Nat) : (Ball48.ofRat num den).rad ≤ 1 := by
  unfold Ball48.ofRat
  dsimp only
  simp only [nat_mul_eq, nat_div_eq]
  by_cases hden : den == 0
  · simp [hden]
  · simp only [hden]
    by_cases hn : num ≥ 0
    · simp only [hn, ↓reduceIte]
      exact ite_zero_one_le_one _
    · simp only [hn, ↓reduceIte]
      by_cases hq : (-num).toNat * S48 / den ≤ O48
      · simp only [hq, ↓reduceIte]
        exact ite_zero_one_le_one _
      · simp [hq]

/-- For any valid interval ball `bOfInterval loNum loDen hiNum hiDen`, its `centerVal` lies in
    `[lo - 1/S48, hi + 1/S48]`. -/
theorem bOfInterval_centerVal_mem {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    (hok : (bOfInterval loNum loDen hiNum hiDen).ok = true) :
    (loNum : ℝ) / (loDen : ℝ) - 1 / (S48 : ℝ) ≤ (bOfInterval loNum loDen hiNum hiDen).centerVal ∧
    (bOfInterval loNum loDen hiNum hiDen).centerVal ≤ (hiNum : ℝ) / (hiDen : ℝ) + 1 / (S48 : ℝ) := by
  rw [bOfInterval_eq_ofInterval] at hok ⊢
  unfold Ball48.ofInterval at hok ⊢
  dsimp only at hok ⊢
  set bLo : Ball48 := Ball48.ofRat loNum loDen
  set bHi : Ball48 := Ball48.ofRat hiNum hiDen
  split_ifs at hok with hbad
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, not_or, not_lt] at hbad
  have hLoOk : bLo.ok = true := by by_contra h; simp [h] at hbad
  have hHiOk : bHi.ok = true := by by_contra h; simp [h] at hbad
  have hMidLe : bLo.mid ≤ bHi.mid := hbad.2
  have hbad' : (!(Bool.and bLo.ok bHi.ok) || decide (bLo.mid > bHi.mid)) = false := by
    simp [hLoOk, hHiOk, Nat.not_lt.mpr hMidLe]
  simp only [hbad', Bool.false_eq_true, ↓reduceIte]
  have hLo := (Ball48.contains_iff_scaled bLo _).mp (Ball48.ofRat_sound loNum loDen hLoOk).2
  have hHi := (Ball48.contains_iff_scaled bHi _).mp (Ball48.ofRat_sound hiNum hiDen hHiOk).2
  have hLoRad : (bLo.rad : ℝ) ≤ 1 := by exact_mod_cast ofRat_rad_le_one loNum loDen
  have hHiRad : (bHi.rad : ℝ) ≤ 1 := by exact_mod_cast ofRat_rad_le_one hiNum hiDen
  have hmid_lo : bLo.mid ≤ Nat.div (Nat.add bLo.mid bHi.mid) 2 := by
    rw [nat_div_eq, nat_add_eq]; omega
  have hmid_hi : Nat.div (Nat.add bLo.mid bHi.mid) 2 ≤ bHi.mid := by
    rw [nat_div_eq, nat_add_eq]; omega
  have hmid_loR : (bLo.mid : ℝ) ≤ ((Nat.div (Nat.add bLo.mid bHi.mid) 2 : Nat) : ℝ) := by
    exact_mod_cast hmid_lo
  have hmid_hiR : ((Nat.div (Nat.add bLo.mid bHi.mid) 2 : Nat) : ℝ) ≤ (bHi.mid : ℝ) := by
    exact_mod_cast hmid_hi
  unfold Ball48.centerVal
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; positivity
  have hSne : (S48 : ℝ) ≠ 0 := ne_of_gt hS
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hS, sub_mul, one_div, inv_mul_cancel₀ hSne]
    linarith [hLo.2.2, hLoRad, hmid_loR]
  · rw [div_le_iff₀ hS, add_mul, one_div, inv_mul_cancel₀ hSne]
    linarith [hHi.2.1, hHiRad, hmid_hiR]

private def ratLe (an : Int) (ad : Nat) (bn : Int) (bd : Nat) : Bool :=
  Bool.and (Nat.ble 1 ad) (Bool.and (Nat.ble 1 bd) (decide (an * (bd : Int) ≤ bn * (ad : Int))))

private lemma ratLe_sound {an : Int} {ad : Nat} {bn : Int} {bd : Nat}
    (h : ratLe an ad bn bd = true) :
    0 < ad ∧ 0 < bd ∧ (an : ℝ) / (ad : ℝ) ≤ (bn : ℝ) / (bd : ℝ) := by
  unfold ratLe at h
  rcases Bool.and_eq_true_iff.mp h with ⟨had_b, hrest⟩
  rcases Bool.and_eq_true_iff.mp hrest with ⟨hbd_b, hle_b⟩
  have had : 0 < ad := Nat.le_of_ble_eq_true had_b
  have hbd : 0 < bd := Nat.le_of_ble_eq_true hbd_b
  have hleZ : an * (bd : Int) ≤ bn * (ad : Int) := decide_eq_true_eq.mp hle_b
  have hadR : (0 : ℝ) < (ad : ℝ) := Nat.cast_pos.mpr had
  have hbdR : (0 : ℝ) < (bd : ℝ) := Nat.cast_pos.mpr hbd
  have hleR : (an : ℝ) * (bd : ℝ) ≤ (bn : ℝ) * (ad : ℝ) := by exact_mod_cast hleZ
  refine ⟨had, hbd, ?_⟩
  rw [div_le_div_iff₀ hadR hbdR]
  exact hleR

/-- Decidable check that every `leaf false` node of `SplitTree2DFast` has `minR ≤ bx.rad, by_.rad`
    and every internal split lies inside the current sub-interval. -/
def treeHasMinRadBox2D (minR : Nat)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat) : SplitTree2DFast → Bool
  | SplitTree2DFast.leaf direct =>
      Bool.casesOn direct
        (let bx := bOfInterval x0n x0d x1n x1d
         let by_ := bOfInterval y0n y0d y1n y1d
         Bool.and (Nat.ble minR bx.rad) (Nat.ble minR by_.rad))
        true
  | SplitTree2DFast.splitX mn md l r =>
      Bool.and (Bool.not (Nat.beq md 0))
        (Bool.and (ratLe x0n x0d mn md)
          (Bool.and (ratLe mn md x1n x1d)
            (Bool.and (treeHasMinRadBox2D minR x0n x0d mn md y0n y0d y1n y1d l)
                      (treeHasMinRadBox2D minR mn md x1n x1d y0n y0d y1n y1d r))))
  | SplitTree2DFast.splitY mn md l r =>
      Bool.and (Bool.not (Nat.beq md 0))
        (Bool.and (ratLe y0n y0d mn md)
          (Bool.and (ratLe mn md y1n y1d)
            (Bool.and (treeHasMinRadBox2D minR x0n x0d x1n x1d y0n y0d mn md l)
                      (treeHasMinRadBox2D minR x0n x0d x1n x1d mn md y1n y1d r))))

private theorem verifySplitTree2DFast_sound_minRad_box_aux
    (predDirect predFast : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (minR : Nat) (loX hiX loY hiY : ℝ)
    (hDirect : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      predDirect bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (hFast : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      minR ≤ bx.rad → minR ≤ by_.rad →
      loX - 1 / (S48 : ℝ) ≤ bx.centerVal → bx.centerVal ≤ hiX + 1 / (S48 : ℝ) →
      loY - 1 / (S48 : ℝ) ≤ by_.centerVal → by_.centerVal ≤ hiY + 1 / (S48 : ℝ) →
      predFast bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (hxlo : loX ≤ (x0n : ℝ) / (x0d : ℝ)) (hxhi : (x1n : ℝ) / (x1d : ℝ) ≤ hiX)
    (hylo : loY ≤ (y0n : ℝ) / (y0d : ℝ)) (hyhi : (y1n : ℝ) / (y1d : ℝ) ≤ hiY)
    (t : SplitTree2DFast)
    (ht : verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (hrad : treeHasMinRadBox2D minR x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf direct =>
    unfold verifySplitTree2DFast at ht
    unfold treeHasMinRadBox2D at hrad
    dsimp only at ht hrad
    set bx := bOfInterval x0n x0d x1n x1d
    set by_ := bOfInterval y0n y0d y1n y1d
    cases hok : Bool.and bx.ok by_.ok
    · simp [hok] at ht
    · simp only [hok] at ht
      have hok' := Bool.and_eq_true_iff.mp hok
      intro x y hx0 hx1 hy0 hy1
      have hbx := bOfInterval_sound hok'.1 hx0 hx1
      have hby := bOfInterval_sound hok'.2 hy0 hy1
      cases direct
      · simp only at ht hrad
        have hrad' := Bool.and_eq_true_iff.mp hrad
        have hcx := bOfInterval_centerVal_mem hok'.1
        have hcy := bOfInterval_centerVal_mem hok'.2
        exact hFast bx by_ hok'.1 hok'.2 (Nat.le_of_ble_eq_true hrad'.1)
          (Nat.le_of_ble_eq_true hrad'.2)
          (by linarith [hcx.1]) (by linarith [hcx.2])
          (by linarith [hcy.1]) (by linarith [hcy.2])
          ht x y hbx hby
      · simp only at ht
        exact hDirect bx by_ hok'.1 hok'.2 ht x y hbx hby
  | splitX mn md l r ihl ihr =>
    unfold verifySplitTree2DFast at ht
    unfold treeHasMinRadBox2D at hrad
    rcases Bool.and_eq_true_iff.mp hrad with ⟨hmd_ne, hrest⟩
    rcases Bool.and_eq_true_iff.mp hrest with ⟨hlo_m, hrest2⟩
    rcases Bool.and_eq_true_iff.mp hrest2 with ⟨hm_hi, hr_lr⟩
    have hmd : Nat.beq md 0 = false := Bool.not_eq_true _ ▸ by
      cases h : Nat.beq md 0 <;> simp_all
    simp only [hmd] at ht
    have hlr := Bool.and_eq_true_iff.mp ht
    have hr_lr' := Bool.and_eq_true_iff.mp hr_lr
    have hlo_mR := (ratLe_sound hlo_m).2.2
    have hm_hiR := (ratLe_sound hm_hi).2.2
    intro x y hx0 hx1 hy0 hy1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d hxlo (le_trans hm_hiR hxhi) hylo hyhi
        hlr.1 hr_lr'.1 x y hx0 hxm hy0 hy1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d (le_trans hxlo hlo_mR) hxhi hylo hyhi
        hlr.2 hr_lr'.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
  | splitY mn md l r ihl ihr =>
    unfold verifySplitTree2DFast at ht
    unfold treeHasMinRadBox2D at hrad
    rcases Bool.and_eq_true_iff.mp hrad with ⟨hmd_ne, hrest⟩
    rcases Bool.and_eq_true_iff.mp hrest with ⟨hlo_m, hrest2⟩
    rcases Bool.and_eq_true_iff.mp hrest2 with ⟨hm_hi, hr_lr⟩
    have hmd : Nat.beq md 0 = false := Bool.not_eq_true _ ▸ by
      cases h : Nat.beq md 0 <;> simp_all
    simp only [hmd] at ht
    have hlr := Bool.and_eq_true_iff.mp ht
    have hr_lr' := Bool.and_eq_true_iff.mp hr_lr
    have hlo_mR := (ratLe_sound hlo_m).2.2
    have hm_hiR := (ratLe_sound hm_hi).2.2
    intro x y hx0 hx1 hy0 hy1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md hxlo hxhi hylo (le_trans hm_hiR hyhi)
        hlr.1 hr_lr'.1 x y hx0 hx1 hy0 hym
    · exact ihr x0n x0d x1n x1d mn md y1n y1d hxlo hxhi (le_trans hylo hlo_mR) hyhi
        hlr.2 hr_lr'.2 x y hx0 hx1 (le_of_not_ge hym) hy1

theorem verifySplitTree2DFast_sound_minRad_box
    (predDirect predFast : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (minR : Nat)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (hDirect : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      predDirect bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (hFast : ∀ bx by_ : Ball48, bx.ok = true → by_.ok = true →
      minR ≤ bx.rad → minR ≤ by_.rad →
      (x0n : ℝ) / (x0d : ℝ) - 1 / (S48 : ℝ) ≤ bx.centerVal →
      bx.centerVal ≤ (x1n : ℝ) / (x1d : ℝ) + 1 / (S48 : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) - 1 / (S48 : ℝ) ≤ by_.centerVal →
      by_.centerVal ≤ (y1n : ℝ) / (y1d : ℝ) + 1 / (S48 : ℝ) →
      predFast bx by_ = true → ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (t : SplitTree2DFast)
    (ht : verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (hrad : treeHasMinRadBox2D minR x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y :=
  verifySplitTree2DFast_sound_minRad_box_aux predDirect predFast P minR
    ((x0n : ℝ) / (x0d : ℝ)) ((x1n : ℝ) / (x1d : ℝ))
    ((y0n : ℝ) / (y0d : ℝ)) ((y1n : ℝ) / (y1d : ℝ))
    hDirect hFast x0n x0d x1n x1d y0n y0d y1n y1d le_rfl le_rfl le_rfl le_rfl t ht hrad

end MflConj39RegimeIIIFastHelpers
