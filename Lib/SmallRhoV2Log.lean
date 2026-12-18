import Lib.RegimeCertSound
import Lib.Conj39SmallRhoV2Cert
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace SmallRhoV2Log

open MflKernelCert MflRegimeCertSound

/-! ## Ball48 Center, Nonnegative Radius, and Horner Helpers -/

lemma ballCenter_eq : MflConj39SmallRhoV2Cert.ballCenter = Ball48.center := rfl

lemma ballNonnegRad_eq : MflConj39SmallRhoV2Cert.ballNonnegRad = Ball48.radNonneg := rfl

theorem ballCenter_sound {b : Ball48} (hok : b.ok = true) :
    (MflConj39SmallRhoV2Cert.ballCenter b).contains b.centerVal :=
  Ball48.center_contains hok

theorem ballCenter_dist {b : Ball48} {x : ℝ} (hb : b.contains x) :
    |x - b.centerVal| ≤ b.radVal :=
  Ball48.contains_center_dist hb

theorem ballNonnegRad_sound (r : Nat) :
    (MflConj39SmallRhoV2Cert.ballNonnegRad r).contains ((r : ℝ) / (S48 : ℝ)) :=
  Ball48.radNonneg_contains r

def evalHornerReal (coeffs : List Int) (x : ℝ) : ℝ :=
  match coeffs with
  | [] => 0
  | c0 :: rest => rest.foldl (fun acc c => acc * x + (c : ℝ)) (c0 : ℝ)

private lemma foldl_evalHorner_ok (rest : List Int) (acc u : Ball48)
    (hok : (rest.foldl (fun a c => Ball48.add (Ball48.mul a u) (Ball48.ofInt c)) acc).ok = true) :
    acc.ok = true := by
  induction rest generalizing acc with
  | nil => exact hok
  | cons c cs ih =>
    have hstep := ih _ hok
    exact (Ball48.ok_of_mul (Ball48.ok_of_add hstep).1).1

private lemma foldl_evalHorner_sound (rest : List Int) (acc : Ball48) (accR : ℝ) (u : Ball48) (x : ℝ)
    (hacc : acc.contains accR) (hu : u.contains x)
    (hok : (rest.foldl (fun a c => Ball48.add (Ball48.mul a u) (Ball48.ofInt c)) acc).ok = true) :
    (rest.foldl (fun a c => Ball48.add (Ball48.mul a u) (Ball48.ofInt c)) acc).contains
      (rest.foldl (fun a c => a * x + (c : ℝ)) accR) := by
  induction rest generalizing acc accR with
  | nil => exact hacc
  | cons c cs ih =>
    dsimp [List.foldl] at hok ⊢
    have hstepOk : (Ball48.add (Ball48.mul acc u) (Ball48.ofInt c)).ok = true :=
      foldl_evalHorner_ok cs _ u hok
    have haddOk := Ball48.ok_of_add hstepOk
    have hmul : (Ball48.mul acc u).contains (accR * x) :=
      Ball48.mul_sound hacc hu haddOk.1
    have hofInt : (Ball48.ofInt c).contains (c : ℝ) :=
      Ball48.ofInt_sound c haddOk.2
    have hstep : (Ball48.add (Ball48.mul acc u) (Ball48.ofInt c)).contains (accR * x + (c : ℝ)) :=
      Ball48.add_sound hmul hofInt hstepOk
    exact ih _ (accR * x + (c : ℝ)) hstep hok

theorem evalHorner_sound (coeffs : List Int) {u : Ball48} {x : ℝ}
    (hu : u.contains x)
    (hok : (MflConj39SmallRhoV2Cert.evalHorner coeffs u).ok = true) :
    (MflConj39SmallRhoV2Cert.evalHorner coeffs u).contains (evalHornerReal coeffs x) := by
  cases coeffs with
  | nil =>
    simpa [MflConj39SmallRhoV2Cert.evalHorner, evalHornerReal] using Ball48.ofInt_sound 0 hok
  | cons c0 rest =>
    dsimp [MflConj39SmallRhoV2Cert.evalHorner, evalHornerReal] at hok ⊢
    have h0ok : (Ball48.ofInt c0).ok = true := foldl_evalHorner_ok rest (Ball48.ofInt c0) u hok
    have h0 : (Ball48.ofInt c0).contains (c0 : ℝ) := Ball48.ofInt_sound c0 h0ok
    exact foldl_evalHorner_sound rest (Ball48.ofInt c0) (c0 : ℝ) u x h0 hu hok

/-! ## `verifySplitTree2D_sound_unit` -/

private lemma s48_nat_pos : 0 < S48 := by decide

private lemma s48_real_pos : (0 : ℝ) < (S48 : ℝ) := by
  exact Nat.cast_pos.mpr s48_nat_pos

private lemma centerVal_bounds_of_mid {b : Ball48} (hlo : O48 ≤ b.mid) (hhi : b.mid ≤ O48 + S48) :
    0 ≤ b.centerVal ∧ b.centerVal ≤ 1 := by
  unfold Ball48.centerVal
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_real_pos
  have hloR : (O48 : ℝ) ≤ (b.mid : ℝ) := by exact_mod_cast hlo
  have hhiR : (b.mid : ℝ) ≤ (O48 : ℝ) + (S48 : ℝ) := by exact_mod_cast hhi
  constructor
  · exact div_nonneg (sub_nonneg.mpr hloR) (le_of_lt hS)
  · rw [div_le_one hS]
    linarith

private lemma ofRat_mid_ge_O48 {n : Int} {d : Nat} (hn : 0 ≤ n) (hok : (Ball48.ofRat n d).ok = true) :
    O48 ≤ (Ball48.ofRat n d).mid := by
  unfold Ball48.ofRat at hok ⊢
  by_cases hd : (d == 0) = true
  · simp [hd] at hok
  · by_cases hnn : n ≥ 0
    · simp only [hd, ↓reduceIte, hnn]
      exact Nat.le_add_right O48 _
    · exact absurd hn hnn

private lemma ofRat_mid_le_O48_add_S48 {n : Int} {d : Nat} (hnd : n ≤ (d : Int))
    (hok : (Ball48.ofRat n d).ok = true) :
    (Ball48.ofRat n d).mid ≤ O48 + S48 := by
  unfold Ball48.ofRat at hok ⊢
  by_cases hd : (d == 0) = true
  · simp [hd] at hok
  · by_cases hnn : n ≥ 0
    · simp only [hd, ↓reduceIte, hnn]
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by simpa using hd)
      have hnat : n.toNat ≤ d := by omega
      have hmul : n.toNat * S48 ≤ d * S48 := Nat.mul_le_mul_right S48 hnat
      have hdiv : (n.toNat * S48) / d ≤ S48 := by
        rw [Nat.div_le_iff_le_mul_add_pred hd0]
        omega
      exact Nat.add_le_add_left hdiv O48
    · simp only [hd, ↓reduceIte, hnn]
      by_cases hq : ((-n).toNat.mul S48).div d ≤ O48
      · simp only [hq, ↓reduceIte]
        exact Nat.le_trans (Nat.sub_le O48 _) (Nat.le_add_right O48 S48)
      · simp only [hq, ↓reduceIte]
        exact Nat.zero_le _

private lemma verifySplitTree2D_endpoints_mono
    (pred : Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : MflConj39SmallRhoV2Cert.SplitTree2D)
    (ht : MflConj39SmallRhoV2Cert.verifySplitTree2D pred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    (Ball48.ofRat x0n x0d).mid ≤ (Ball48.ofRat x1n x1d).mid ∧
      (Ball48.ofRat y0n y0d).mid ≤ (Ball48.ofRat y1n y1d).mid := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    dsimp only at ht
    split_ifs at ht with hbad
    have hok : (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).ok = true ∧
        (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).ok = true := by
      simpa [Bool.not_eq_true'] using hbad
    have hx := hok.1
    have hy := hok.2
    unfold MflConj39SmallRhoV2Cert.ballOfInterval at hx hy
    dsimp only at hx hy
    split_ifs at hx with hxbad
    split_ifs at hy with hybad
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, not_or, not_lt] at hxbad hybad
    exact ⟨hxbad.2, hybad.2⟩
  | splitX mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    have hl := ihl x0n x0d mn md y0n y0d y1n y1d hlr.1
    have hr := ihr mn md x1n x1d y0n y0d y1n y1d hlr.2
    exact ⟨Nat.le_trans hl.1 hr.1, hl.2⟩
  | splitY mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    have hl := ihl x0n x0d x1n x1d y0n y0d mn md hlr.1
    have hr := ihr x0n x0d x1n x1d mn md y1n y1d hlr.2
    exact ⟨hl.1, Nat.le_trans hl.2 hr.2⟩

private lemma verifySplitTree2D_sound_mid_bounds
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ bx by_ : Ball48, pred bx by_ = true →
      O48 ≤ bx.mid → bx.mid ≤ O48 + S48 →
      O48 ≤ by_.mid → by_.mid ≤ O48 + S48 →
      0 ≤ bx.centerVal → bx.centerVal ≤ 1 →
      0 ≤ by_.centerVal → by_.centerVal ≤ 1 →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (hxLo : O48 ≤ (Ball48.ofRat x0n x0d).mid)
    (hxHi : (Ball48.ofRat x1n x1d).mid ≤ O48 + S48)
    (hyLo : O48 ≤ (Ball48.ofRat y0n y0d).mid)
    (hyHi : (Ball48.ofRat y1n y1d).mid ≤ O48 + S48)
    (t : MflConj39SmallRhoV2Cert.SplitTree2D)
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
    have hbxMid : O48 ≤ bx.mid ∧ bx.mid ≤ O48 + S48 := by
      have h := hok.1
      dsimp [bx] at h ⊢
      unfold MflConj39SmallRhoV2Cert.ballOfInterval at h ⊢
      dsimp only at h ⊢
      split_ifs at h ⊢ with hxbad
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, not_or, not_lt] at hxbad
      change O48 ≤ ((Ball48.ofRat x0n x0d).mid + (Ball48.ofRat x1n x1d).mid) / 2 ∧
        ((Ball48.ofRat x0n x0d).mid + (Ball48.ofRat x1n x1d).mid) / 2 ≤ O48 + S48
      omega
    have hbyMid : O48 ≤ by_.mid ∧ by_.mid ≤ O48 + S48 := by
      have h := hok.2
      dsimp [by_] at h ⊢
      unfold MflConj39SmallRhoV2Cert.ballOfInterval at h ⊢
      dsimp only at h ⊢
      split_ifs at h ⊢ with hybad
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, not_or, not_lt] at hybad
      change O48 ≤ ((Ball48.ofRat y0n y0d).mid + (Ball48.ofRat y1n y1d).mid) / 2 ∧
        ((Ball48.ofRat y0n y0d).mid + (Ball48.ofRat y1n y1d).mid) / 2 ≤ O48 + S48
      omega
    have hbxC := centerVal_bounds_of_mid hbxMid.1 hbxMid.2
    have hbyC := centerVal_bounds_of_mid hbyMid.1 hbyMid.2
    intro x y hx0 hx1 hy0 hy1
    exact hpred bx by_ ht hbxMid.1 hbxMid.2 hbyMid.1 hbyMid.2
      hbxC.1 hbxC.2 hbyC.1 hbyC.2 x y
      (smallRho_ballOfInterval_sound hok.1 hx0 hx1)
      (smallRho_ballOfInterval_sound hok.2 hy0 hy1)
  | splitX mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    have hml := (verifySplitTree2D_endpoints_mono pred x0n x0d mn md y0n y0d y1n y1d l hlr.1).1
    have hmr := (verifySplitTree2D_endpoints_mono pred mn md x1n x1d y0n y0d y1n y1d r hlr.2).1
    intro x y hx0 hx1 hy0 hy1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d hxLo (Nat.le_trans hmr hxHi) hyLo hyHi hlr.1
        x y hx0 hxm hy0 hy1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d (Nat.le_trans hxLo hml) hxHi hyLo hyHi hlr.2
        x y (le_of_not_ge hxm) hx1 hy0 hy1
  | splitY mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    have hml := (verifySplitTree2D_endpoints_mono pred x0n x0d x1n x1d y0n y0d mn md l hlr.1).2
    have hmr := (verifySplitTree2D_endpoints_mono pred x0n x0d x1n x1d mn md y1n y1d r hlr.2).2
    intro x y hx0 hx1 hy0 hy1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md hxLo hxHi hyLo (Nat.le_trans hmr hyHi) hlr.1
        x y hx0 hx1 hy0 hym
    · exact ihr x0n x0d x1n x1d mn md y1n y1d hxLo hxHi (Nat.le_trans hyLo hml) hyHi hlr.2
        x y hx0 hx1 (le_of_not_ge hym) hy1

private lemma verifySplitTree2D_endpoints_ok
    (pred : Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : MflConj39SmallRhoV2Cert.SplitTree2D)
    (ht : MflConj39SmallRhoV2Cert.verifySplitTree2D pred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    (Ball48.ofRat x0n x0d).ok = true ∧ (Ball48.ofRat x1n x1d).ok = true ∧
      (Ball48.ofRat y0n y0d).ok = true ∧ (Ball48.ofRat y1n y1d).ok = true := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    dsimp only at ht
    split_ifs at ht with hbad
    have hok : (MflConj39SmallRhoV2Cert.ballOfInterval x0n x0d x1n x1d).ok = true ∧
        (MflConj39SmallRhoV2Cert.ballOfInterval y0n y0d y1n y1d).ok = true := by
      simpa [Bool.not_eq_true'] using hbad
    have hx := hok.1
    have hy := hok.2
    unfold MflConj39SmallRhoV2Cert.ballOfInterval at hx hy
    dsimp only at hx hy
    split_ifs at hx with hxbad
    split_ifs at hy with hybad
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, not_or, not_lt] at hxbad hybad
    have hx0ok : (Ball48.ofRat x0n x0d).ok = true := by by_contra h; simp [h] at hxbad
    have hx1ok : (Ball48.ofRat x1n x1d).ok = true := by by_contra h; simp [h] at hxbad
    have hy0ok : (Ball48.ofRat y0n y0d).ok = true := by by_contra h; simp [h] at hybad
    have hy1ok : (Ball48.ofRat y1n y1d).ok = true := by by_contra h; simp [h] at hybad
    exact ⟨hx0ok, hx1ok, hy0ok, hy1ok⟩
  | splitX mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    have hl := ihl x0n x0d mn md y0n y0d y1n y1d hlr.1
    have hr := ihr mn md x1n x1d y0n y0d y1n y1d hlr.2
    exact ⟨hl.1, hr.2.1, hl.2.2.1, hl.2.2.2⟩
  | splitY mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    have hl := ihl x0n x0d x1n x1d y0n y0d mn md hlr.1
    have hr := ihr x0n x0d x1n x1d mn md y1n y1d hlr.2
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hr.2.2.2⟩

theorem verifySplitTree2D_sound_unit_box
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ bx by_ : Ball48, pred bx by_ = true →
      O48 ≤ bx.mid → bx.mid ≤ O48 + S48 →
      O48 ≤ by_.mid → by_.mid ≤ O48 + S48 →
      0 ≤ bx.centerVal → bx.centerVal ≤ 1 →
      0 ≤ by_.centerVal → by_.centerVal ≤ 1 →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (hx0 : 0 ≤ x0n) (hx1 : x1n ≤ (x1d : Int))
    (hy0 : 0 ≤ y0n) (hy1 : y1n ≤ (y1d : Int))
    (t : MflConj39SmallRhoV2Cert.SplitTree2D)
    (ht : MflConj39SmallRhoV2Cert.verifySplitTree2D pred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  have hoks := verifySplitTree2D_endpoints_ok pred x0n x0d x1n x1d y0n y0d y1n y1d t ht
  exact verifySplitTree2D_sound_mid_bounds pred P hpred x0n x0d x1n x1d y0n y0d y1n y1d
    (ofRat_mid_ge_O48 hx0 hoks.1) (ofRat_mid_le_O48_add_S48 hx1 hoks.2.1)
    (ofRat_mid_ge_O48 hy0 hoks.2.2.1) (ofRat_mid_le_O48_add_S48 hy1 hoks.2.2.2) t ht

theorem verifySplitTree2D_sound_unit
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ bx by_ : Ball48, pred bx by_ = true →
      O48 ≤ bx.mid → bx.mid ≤ O48 + S48 →
      O48 ≤ by_.mid → by_.mid ≤ O48 + S48 →
      0 ≤ bx.centerVal → bx.centerVal ≤ 1 →
      0 ≤ by_.centerVal → by_.centerVal ≤ 1 →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (t : MflConj39SmallRhoV2Cert.SplitTree2D)
    (ht : MflConj39SmallRhoV2Cert.verifySplitTree2D pred 0 1 1 1 0 1 1 1 t = true) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → P x y := by
  intro x y hx0 hx1 hy0 hy1
  have h := verifySplitTree2D_sound_unit_box pred P hpred 0 1 1 1 0 1 1 1
    (le_refl 0) (le_refl 1) (le_refl 0) (le_refl 1) t ht x y
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_one, div_one] at h
  exact h hx0 hx1 hy0 hy1

/-! ## Certified `Real.log` Bounds -/

noncomputable def logSeriesDiff (N : ℕ) (t : ℝ) : ℝ :=
  Real.log ((1 + t) / (1 - t)) -
    2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private lemma logSeriesDiff_zero (N : ℕ) : logSeriesDiff N 0 = 0 := by
  unfold logSeriesDiff
  simp [Finset.sum_eq_zero]

private lemma hasDerivAt_logSeriesDiff (N : ℕ) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (logSeriesDiff N) (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hdiv : HasDerivAt (fun x => (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1mt.ne'
  have hlog : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
      (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
    hdiv.log (div_pos h1pt h1mt).ne'
  have hlog_simp : (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) =
      2 / (1 - t ^ 2) := by
    field_simp [h1mt.ne', h1pt.ne']
    ring
  rw [hlog_simp] at hlog
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun x => x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (t ^ (2 * k)) t := by
    intro k _
    have hk : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd := (hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)
    simp only [Nat.add_one_sub_one] at hd
    convert hd using 1
    field_simp [hk]
  have hsum : HasDerivAt
      (fun x => 2 * ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (2 * ∑ k ∈ Finset.range N, t ^ (2 * k)) t :=
    (HasDerivAt.fun_sum hterm).const_mul 2
  have hfull := hlog.sub hsum
  have hgeom : (∑ k ∈ Finset.range N, t ^ (2 * k)) * (1 - t ^ 2) = 1 - t ^ (2 * N) := by
    have hpow : ∀ k, t ^ (2 * k) = (t ^ 2) ^ k := fun k => by rw [pow_mul]
    simp_rw [hpow]
    exact geom_sum_mul_neg (t ^ 2) N
  have hderiv_eq : 2 / (1 - t ^ 2) - 2 * ∑ k ∈ Finset.range N, t ^ (2 * k) =
      2 * t ^ (2 * N) / (1 - t ^ 2) := by
    field_simp [h1mt2]
    linarith [hgeom]
  rw [hderiv_eq] at hfull
  exact hfull

private lemma nonneg_at_of_nonneg_deriv {f f' : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) y, 0 ≤ f' t) :
    0 ≤ f y := by
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hnonneg t (interior_subset ht)
  have h0y := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  linarith

theorem logSeriesDiff_bounds (N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 ≤ logSeriesDiff N y ∧
      logSeriesDiff N y ≤ 2 * y ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt (logSeriesDiff N) (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    exact hasDerivAt_logSeriesDiff N (by linarith [ht.1]) (lt_of_le_of_lt ht.2 hy1)
  constructor
  · apply nonneg_at_of_nonneg_deriv hy0 (logSeriesDiff_zero N) hd
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hy1
    have hden : 0 < 1 - t ^ 2 := by nlinarith
    positivity
  · let g : ℝ → ℝ := fun t =>
      2 * t ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)) - logSeriesDiff N t
    have hg0 : g 0 = 0 := by
      simp [g, logSeriesDiff_zero]
    have hgd : ∀ t ∈ Set.Icc (0 : ℝ) y,
        HasDerivAt g (2 * t ^ (2 * N) / (1 - y ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ht
      have hN : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x => 2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)))
          (2 * t ^ (2 * N) / (1 - y ^ 2)) t := by
        have hp := ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2))
        simp only [Nat.add_one_sub_one] at hp
        convert hp using 1
        field_simp [hN, hy2.ne']
      exact h1.sub (hd t ht)
    have hg_nonneg : 0 ≤ g y := by
      apply nonneg_at_of_nonneg_deriv hy0 hg0 hgd
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hty : t ≤ y := ht.2
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith
      have hle : 1 - y ^ 2 ≤ 1 - t ^ 2 := by nlinarith
      have hnum : 0 ≤ 2 * t ^ (2 * N) := by positivity
      have hdiv : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - y ^ 2) :=
        div_le_div_of_nonneg_left hnum hy2 hle
      linarith
    dsimp [g] at hg_nonneg
    linarith

private lemma widen_contains {val err : Ball48} {x errBound y : ℝ}
    (hval : val.contains x)
    (herr : err.contains errBound)
    (herrMid : O48 ≤ err.mid)
    (hdist : |y - x| ≤ errBound) :
    ({ mid := val.mid, rad := val.rad + (err.mid - O48 + err.rad),
       ok := val.ok } : Ball48).contains y := by
  rw [Ball48.contains_iff_abs] at hval ⊢
  rw [Ball48.contains_iff_scaled] at herr
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_real_pos
  have herrSub : ((err.mid - O48 : ℕ) : ℝ) = (err.mid : ℝ) - (O48 : ℝ) := by
    exact Nat.cast_sub herrMid
  have hbound : errBound * (S48 : ℝ) ≤ ((err.mid - O48 + err.rad : ℕ) : ℝ) := by
    push_cast
    linarith [herr.2.2, herrSub]
  refine ⟨hval.1, ?_⟩
  have heq : y * (S48 : ℝ) - ((val.mid : ℝ) - (O48 : ℝ)) =
      (y - x) * (S48 : ℝ) + (x * (S48 : ℝ) - ((val.mid : ℝ) - (O48 : ℝ))) := by ring
  rw [heq]
  have h1 : |(y - x) * (S48 : ℝ) + (x * (S48 : ℝ) - ((val.mid : ℝ) - (O48 : ℝ)))| ≤
      |(y - x) * (S48 : ℝ)| + |x * (S48 : ℝ) - ((val.mid : ℝ) - (O48 : ℝ))| := abs_add_le _ _
  have h2 : |(y - x) * (S48 : ℝ)| ≤ errBound * (S48 : ℝ) := by
    rw [abs_mul, abs_of_pos hS]
    exact mul_le_mul_of_nonneg_right hdist (le_of_lt hS)
  push_cast
  linarith [hval.2, h1, h2, hbound]

theorem ln2Box_contains : MflConj39SmallRhoV2Cert.ln2Box.contains (Real.log 2) := by
  have hs8ok : (Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.add
      (Ball48.add (Ball48.add (Ball48.add (Ball48.ofRat 2 3) (Ball48.ofRat 2 81))
      (Ball48.ofRat 2 1215)) (Ball48.ofRat 2 15309)) (Ball48.ofRat 2 177147))
      (Ball48.ofRat 2 1948617)) (Ball48.ofRat 2 20726199)) (Ball48.ofRat 2 215233605))
      (Ball48.ofRat 2 2195382771)).ok = true := by decide
  have hs7ok := (Ball48.ok_of_add hs8ok).1
  have hs6ok := (Ball48.ok_of_add hs7ok).1
  have hs5ok := (Ball48.ok_of_add hs6ok).1
  have hs4ok := (Ball48.ok_of_add hs5ok).1
  have hs3ok := (Ball48.ok_of_add hs4ok).1
  have hs2ok := (Ball48.ok_of_add hs3ok).1
  have hs1ok := (Ball48.ok_of_add hs2ok).1
  have hs0ok := (Ball48.ok_of_add hs1ok).1
  have h0 := (Ball48.ofRat_sound 2 3 hs0ok).2
  have h1 := Ball48.add_sound h0 (Ball48.ofRat_sound 2 81 (Ball48.ok_of_add hs1ok).2).2 hs1ok
  have h2 := Ball48.add_sound h1 (Ball48.ofRat_sound 2 1215 (Ball48.ok_of_add hs2ok).2).2 hs2ok
  have h3 := Ball48.add_sound h2 (Ball48.ofRat_sound 2 15309 (Ball48.ok_of_add hs3ok).2).2 hs3ok
  have h4 := Ball48.add_sound h3 (Ball48.ofRat_sound 2 177147 (Ball48.ok_of_add hs4ok).2).2 hs4ok
  have h5 := Ball48.add_sound h4 (Ball48.ofRat_sound 2 1948617 (Ball48.ok_of_add hs5ok).2).2 hs5ok
  have h6 := Ball48.add_sound h5 (Ball48.ofRat_sound 2 20726199 (Ball48.ok_of_add hs6ok).2).2 hs6ok
  have h7 := Ball48.add_sound h6 (Ball48.ofRat_sound 2 215233605 (Ball48.ok_of_add hs7ok).2).2 hs7ok
  have h8 := Ball48.add_sound h7 (Ball48.ofRat_sound 2 2195382771 (Ball48.ok_of_add hs8ok).2).2 hs8ok
  have herrOk : (Ball48.ofRat 1 100000000).ok = true := by decide
  have herrMid : O48 ≤ (Ball48.ofRat 1 100000000).mid := by decide
  have herr := (Ball48.ofRat_sound 1 100000000 herrOk).2
  have hb := logSeriesDiff_bounds 9 (y := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have harg : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  have hsum : 2 * ∑ k ∈ Finset.range 9, ((1 : ℝ) / 3) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      ((((((((((2 : ℝ) / 3 + (2 : ℝ) / 81) + (2 : ℝ) / 1215) + (2 : ℝ) / 15309) +
        (2 : ℝ) / 177147) + (2 : ℝ) / 1948617) + (2 : ℝ) / 20726199) +
        (2 : ℝ) / 215233605) + (2 : ℝ) / 2195382771)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hdiff_nonneg : 0 ≤ Real.log 2 -
      ((((((((((2 : ℝ) / 3 + (2 : ℝ) / 81) + (2 : ℝ) / 1215) + (2 : ℝ) / 15309) +
        (2 : ℝ) / 177147) + (2 : ℝ) / 1948617) + (2 : ℝ) / 20726199) +
        (2 : ℝ) / 215233605) + (2 : ℝ) / 2195382771)) := by
    have h1 := hb.1
    unfold logSeriesDiff at h1
    rw [harg, hsum] at h1
    exact h1
  have hdiff_ub : Real.log 2 -
      ((((((((((2 : ℝ) / 3 + (2 : ℝ) / 81) + (2 : ℝ) / 1215) + (2 : ℝ) / 15309) +
        (2 : ℝ) / 177147) + (2 : ℝ) / 1948617) + (2 : ℝ) / 20726199) +
        (2 : ℝ) / 215233605) + (2 : ℝ) / 2195382771)) ≤ (1 : ℝ) / 100000000 := by
    have h1 := hb.2
    rw [logSeriesDiff, harg, hsum] at h1
    have h2 : 2 * ((1 : ℝ) / 3) ^ (2 * 9 + 1) / (((2 * 9 + 1 : ℕ) : ℝ) * (1 - ((1 : ℝ) / 3) ^ 2)) ≤
        (1 : ℝ) / 100000000 := by norm_num
    exact le_trans h1 h2
  have hdist : |Real.log 2 -
      ((((((((((2 : ℝ) / 3 + (2 : ℝ) / 81) + (2 : ℝ) / 1215) + (2 : ℝ) / 15309) +
        (2 : ℝ) / 177147) + (2 : ℝ) / 1948617) + (2 : ℝ) / 20726199) +
        (2 : ℝ) / 215233605) + (2 : ℝ) / 2195382771))| ≤ (1 : ℝ) / 100000000 := by
    rw [abs_of_nonneg hdiff_nonneg]
    exact hdiff_ub
  unfold MflConj39SmallRhoV2Cert.ln2Box
  simpa using widen_contains h8 herr herrMid hdist

theorem lnNear1_sound (num den : ℕ) (hnum : 0 < num) (hle : num ≤ den)
    (hok : (MflConj39SmallRhoV2Cert.lnNear1 num den).ok = true)
    (hrem : 2 * (((den : ℝ) - (num : ℝ)) / ((den : ℝ) + (num : ℝ))) ^ 11 /
      (11 * (1 - (((den : ℝ) - (num : ℝ)) / ((den : ℝ) + (num : ℝ))) ^ 2)) ≤ (1 : ℝ) / 10000000) :
    (MflConj39SmallRhoV2Cert.lnNear1 num den).contains (Real.log ((den : ℝ) / (num : ℝ))) := by
  unfold MflConj39SmallRhoV2Cert.lnNear1 at hok ⊢
  dsimp only at hok ⊢
  set y := Ball48.ofRat (Int.ofNat (Nat.sub den num)) (Nat.add den num)
  set y2 := Ball48.sq y
  set y3 := Ball48.mul y y2
  set y5 := Ball48.mul y3 y2
  set y7 := Ball48.mul y5 y2
  set y9 := Ball48.mul y7 y2
  set acc := Ball48.add
    (Ball48.add (Ball48.add (Ball48.add y (Ball48.mul (Ball48.ofRat 1 3) y3))
                            (Ball48.mul (Ball48.ofRat 1 5) y5))
                (Ball48.mul (Ball48.ofRat 1 7) y7))
    (Ball48.mul (Ball48.ofRat 1 9) y9)
  set val := Ball48.mul (Ball48.ofInt 2) acc
  have hvalOk : val.ok = true := hok
  have h2Ok := (Ball48.ok_of_mul hvalOk).1
  have haccOk := (Ball48.ok_of_mul hvalOk).2
  have hacc3Ok := (Ball48.ok_of_add haccOk).1
  have hterm9Ok := (Ball48.ok_of_add haccOk).2
  have hacc2Ok := (Ball48.ok_of_add hacc3Ok).1
  have hterm7Ok := (Ball48.ok_of_add hacc3Ok).2
  have hacc1Ok := (Ball48.ok_of_add hacc2Ok).1
  have hterm5Ok := (Ball48.ok_of_add hacc2Ok).2
  have hyOk := (Ball48.ok_of_add hacc1Ok).1
  have hterm3Ok := (Ball48.ok_of_add hacc1Ok).2
  have hy9Ok := (Ball48.ok_of_mul hterm9Ok).2
  have hy7Ok := (Ball48.ok_of_mul hterm7Ok).2
  have hy5Ok := (Ball48.ok_of_mul hterm5Ok).2
  have hy3Ok := (Ball48.ok_of_mul hterm3Ok).2
  have hy2Ok := (Ball48.ok_of_mul hy3Ok).2
  let yR : ℝ := ((den : ℝ) - (num : ℝ)) / ((den : ℝ) + (num : ℝ))
  have hyRat : y.contains yR := by
    have hsub : ((Int.ofNat (Nat.sub den num) : Int) : ℝ) = (den : ℝ) - (num : ℝ) := by
      simp [Nat.cast_sub hle]
    have hadd : ((Nat.add den num : Nat) : ℝ) = (den : ℝ) + (num : ℝ) := by
      change ((den + num : ℕ) : ℝ) = (den : ℝ) + (num : ℝ)
      push_cast
      rfl
    have hy' := (Ball48.ofRat_sound (Int.ofNat (Nat.sub den num)) (Nat.add den num) hyOk).2
    rwa [hsub, hadd] at hy'
  have hy2 : y2.contains (yR ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hyRat hy2Ok
  have hy3 : y3.contains (yR ^ 3) := by
    simpa [pow_succ'] using Ball48.mul_sound hyRat hy2 hy3Ok
  have hy5 : y5.contains (yR ^ 5) := by
    simpa [show yR ^ 3 * yR ^ 2 = yR ^ 5 by ring] using Ball48.mul_sound hy3 hy2 hy5Ok
  have hy7 : y7.contains (yR ^ 7) := by
    simpa [show yR ^ 5 * yR ^ 2 = yR ^ 7 by ring] using Ball48.mul_sound hy5 hy2 hy7Ok
  have hy9 : y9.contains (yR ^ 9) := by
    simpa [show yR ^ 7 * yR ^ 2 = yR ^ 9 by ring] using Ball48.mul_sound hy7 hy2 hy9Ok
  have hc3 := (Ball48.ofRat_sound 1 3 (Ball48.ok_of_mul hterm3Ok).1).2
  have hc5 := (Ball48.ofRat_sound 1 5 (Ball48.ok_of_mul hterm5Ok).1).2
  have hc7 := (Ball48.ofRat_sound 1 7 (Ball48.ok_of_mul hterm7Ok).1).2
  have hc9 := (Ball48.ofRat_sound 1 9 (Ball48.ok_of_mul hterm9Ok).1).2
  have ht3 := Ball48.mul_sound hc3 hy3 hterm3Ok
  have ht5 := Ball48.mul_sound hc5 hy5 hterm5Ok
  have ht7 := Ball48.mul_sound hc7 hy7 hterm7Ok
  have ht9 := Ball48.mul_sound hc9 hy9 hterm9Ok
  have hacc : acc.contains
      ((((yR + (1 : ℝ) / 3 * yR ^ 3) + (1 : ℝ) / 5 * yR ^ 5) + (1 : ℝ) / 7 * yR ^ 7) +
        (1 : ℝ) / 9 * yR ^ 9) :=
    Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound hyRat ht3 hacc1Ok)
      ht5 hacc2Ok) ht7 hacc3Ok) ht9 haccOk
  have hval : val.contains
      (2 * ((((yR + (1 : ℝ) / 3 * yR ^ 3) + (1 : ℝ) / 5 * yR ^ 5) + (1 : ℝ) / 7 * yR ^ 7) +
        (1 : ℝ) / 9 * yR ^ 9)) :=
    Ball48.mul_sound (Ball48.ofInt_sound 2 h2Ok) hacc hvalOk
  have herrOk : (Ball48.ofRat 1 10000000).ok = true := by decide
  have herrMid : O48 ≤ (Ball48.ofRat 1 10000000).mid := by decide
  have herr := (Ball48.ofRat_sound 1 10000000 herrOk).2
  have hnumR : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hleR : (num : ℝ) ≤ (den : ℝ) := Nat.cast_le.mpr hle
  have hden_pos : (0 : ℝ) < (den : ℝ) + (num : ℝ) := by linarith
  have hyR0 : 0 ≤ yR := div_nonneg (sub_nonneg.mpr hleR) hden_pos.le
  have hyR1 : yR < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have harg : (1 + yR) / (1 - yR) = (den : ℝ) / (num : ℝ) := by
    dsimp [yR]
    field_simp [hden_pos.ne', hnumR.ne']
    ring
  have hsum : 2 * ∑ k ∈ Finset.range 5, yR ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
      2 * ((((yR + (1 : ℝ) / 3 * yR ^ 3) + (1 : ℝ) / 5 * yR ^ 5) + (1 : ℝ) / 7 * yR ^ 7) +
        (1 : ℝ) / 9 * yR ^ 9) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    ring
  have hb := logSeriesDiff_bounds 5 hyR0 hyR1
  have hdiff_nonneg : 0 ≤ Real.log ((den : ℝ) / (num : ℝ)) -
      2 * ((((yR + (1 : ℝ) / 3 * yR ^ 3) + (1 : ℝ) / 5 * yR ^ 5) + (1 : ℝ) / 7 * yR ^ 7) +
        (1 : ℝ) / 9 * yR ^ 9) := by
    have h1 := hb.1
    unfold logSeriesDiff at h1
    rw [harg, hsum] at h1
    exact h1
  have hdiff_ub : Real.log ((den : ℝ) / (num : ℝ)) -
      2 * ((((yR + (1 : ℝ) / 3 * yR ^ 3) + (1 : ℝ) / 5 * yR ^ 5) + (1 : ℝ) / 7 * yR ^ 7) +
        (1 : ℝ) / 9 * yR ^ 9) ≤ (1 : ℝ) / 10000000 := by
    have h1 := hb.2
    unfold logSeriesDiff at h1
    rw [harg, hsum] at h1
    have hpow : (2 * 5 + 1 : ℕ) = 11 := rfl
    have hcast : ((2 * 5 + 1 : ℕ) : ℝ) = 11 := by norm_num
    rw [hpow, hcast] at h1
    exact le_trans h1 hrem
  have hdist : |Real.log ((den : ℝ) / (num : ℝ)) -
      2 * ((((yR + (1 : ℝ) / 3 * yR ^ 3) + (1 : ℝ) / 5 * yR ^ 5) + (1 : ℝ) / 7 * yR ^ 7) +
        (1 : ℝ) / 9 * yR ^ 9)| ≤ (1 : ℝ) / 10000000 := by
    rw [abs_of_nonneg hdiff_nonneg]
    exact hdiff_ub
  exact widen_contains hval herr herrMid hdist

theorem real_log_1000_52_lt : Real.log (1000 / 52) < 2956512 / 1000000 := by
  have hpos := MflConj39SmallRhoV2Cert.cert_ln_52_ub
  have hsubOk := Ball48.ok_of_isPos hpos
  have hlhsOk := (Ball48.ok_of_sub hsubOk).1
  have hrhsOk := (Ball48.ok_of_sub hsubOk).2
  have h4ln2Ok := (Ball48.ok_of_add hrhsOk).1
  have hnearOk := (Ball48.ok_of_add hrhsOk).2
  have hlhs : (Ball48.ofRat 2956512 1000000).contains ((2956512 : ℝ) / 1000000) := by
    simpa using (Ball48.ofRat_sound 2956512 1000000 hlhsOk).2
  have h4ln2 : (Ball48.mul (Ball48.ofInt 4) MflConj39SmallRhoV2Cert.ln2Box).contains (4 * Real.log 2) := by
    have h4 := Ball48.ofInt_sound 4 (Ball48.ok_of_mul h4ln2Ok).1
    simpa using Ball48.mul_sound h4 ln2Box_contains h4ln2Ok
  have hnear : (MflConj39SmallRhoV2Cert.lnNear1 832 1000).contains (Real.log (1000 / 832)) := by
    have h := lnNear1_sound 832 1000 (by decide) (by decide) hnearOk (by norm_num)
    simpa using h
  have hrhs := Ball48.add_sound h4ln2 hnear hrhsOk
  have hdiff := Ball48.sub_sound hlhs hrhs hsubOk
  have hlt := Ball48.isPos_sound hpos hdiff
  have hsplit : Real.log ((1000 : ℝ) / 52) = 4 * Real.log 2 + Real.log (1000 / 832) := by
    have hmul : (1000 : ℝ) / 52 = (2 : ℝ) ^ 4 * (1000 / 832) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  linarith

theorem real_log_10000_533_gt : (2931818 : ℝ) / 1000000 < Real.log (10000 / 533) := by
  have hpos := MflConj39SmallRhoV2Cert.cert_ln_533_lb
  have hsubOk := Ball48.ok_of_isPos hpos
  have hlhsOk := (Ball48.ok_of_sub hsubOk).1
  have hrhsOk := (Ball48.ok_of_sub hsubOk).2
  have h4ln2Ok := (Ball48.ok_of_add hlhsOk).1
  have hnearOk := (Ball48.ok_of_add hlhsOk).2
  have hrhs : (Ball48.ofRat 2931818 1000000).contains ((2931818 : ℝ) / 1000000) := by
    simpa using (Ball48.ofRat_sound 2931818 1000000 hrhsOk).2
  have h4ln2 : (Ball48.mul (Ball48.ofInt 4) MflConj39SmallRhoV2Cert.ln2Box).contains (4 * Real.log 2) := by
    have h4 := Ball48.ofInt_sound 4 (Ball48.ok_of_mul h4ln2Ok).1
    simpa using Ball48.mul_sound h4 ln2Box_contains h4ln2Ok
  have hnear : (MflConj39SmallRhoV2Cert.lnNear1 8528 10000).contains (Real.log (10000 / 8528)) := by
    have h := lnNear1_sound 8528 10000 (by decide) (by decide) hnearOk (by norm_num)
    simpa using h
  have hlhs := Ball48.add_sound h4ln2 hnear hlhsOk
  have hdiff := Ball48.sub_sound hlhs hrhs hsubOk
  have hgt := Ball48.isPos_sound hpos hdiff
  have hsplit : Real.log ((10000 : ℝ) / 533) = 4 * Real.log 2 + Real.log (10000 / 8528) := by
    have hmul : (10000 : ℝ) / 533 = (2 : ℝ) ^ 4 * (10000 / 8528) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  linarith

end SmallRhoV2Log
