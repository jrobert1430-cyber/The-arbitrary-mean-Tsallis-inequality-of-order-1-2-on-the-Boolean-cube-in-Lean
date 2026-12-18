/-
  Soundness Bridge for `MflConj39SmallRhoV2Cert` and `MflConj39RegimeIII`
  (`Lib.Conj39SmallRhoV2Cert`, `Lib.Conj39RegimeIIIBase`) against `ℝ`.

  Imports existing pre-built `.olean`s without modifying cert files:
    - `MflConj39SmallRhoV2Cert`: `ballOfInterval`, `ballMin`, `ballMax`, `ballAbs`,
      `ballSqrtUb`, `verifySplitTree2D`
    - `MflConj39RegimeIII`: `ballOfInterval`, `ballInv`, `ballDiv`, `ballAbs`,
      `verifySplitTree2D`, `verifySplitTree3D`, and the `Fast` stack
      (`bOfRat`, `bOfInterval`, `bAdd`, `bNeg`, `bSub`, `bMul`, `bSq`, `bSqrt`,
       `bInv`, `bDiv`, `bAbs`, `bIsPos`, `verifySplitTree1DFast`,
       `verifySplitTree2DFast`, `verifySplitTree3DFast`)
-/

import Lib.KernelCertSound
import Lib.Conj39SmallRhoV2Cert
import Lib.Conj39RegimeIIIBase

namespace MflRegimeCertSound

open MflKernelCert

/-! ### 1. `MflConj39SmallRhoV2Cert` Soundness Bridges -/

section SmallRhoV2

lemma smallRho_ballOfInterval_eq :
    MflConj39SmallRhoV2Cert.ballOfInterval = Ball48.ofInterval := rfl

lemma smallRho_ballMin_eq :
    MflConj39SmallRhoV2Cert.ballMin = Ball48.min := rfl

lemma smallRho_ballMax_eq :
    MflConj39SmallRhoV2Cert.ballMax = Ball48.max := rfl

lemma smallRho_ballAbs_eq :
    MflConj39SmallRhoV2Cert.ballAbs = Ball48.abs := rfl

lemma smallRho_ballSqrtUb_eq :
    MflConj39SmallRhoV2Cert.ballSqrtUb = Ball48.sqrtUb := rfl

theorem smallRho_ballOfInterval_sound {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {x : ℝ} (hok : (MflConj39SmallRhoV2Cert.ballOfInterval loNum loDen hiNum hiDen).ok = true)
    (hxlo : (loNum : ℝ) / (loDen : ℝ) ≤ x) (hxhi : x ≤ (hiNum : ℝ) / (hiDen : ℝ)) :
    (MflConj39SmallRhoV2Cert.ballOfInterval loNum loDen hiNum hiDen).contains x :=
  Ball48.ofInterval_sound hok hxlo hxhi

theorem smallRho_ballMin_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hyb : b.rad ≤ b.mid ∨ 0 ≤ y * (S48 : ℝ) + (O48 : ℝ))
    (hok : (MflConj39SmallRhoV2Cert.ballMin a b).ok = true) :
    (MflConj39SmallRhoV2Cert.ballMin a b).contains (Min.min x y) :=
  Ball48.min_sound ha hb hxa hyb hok

theorem smallRho_ballMax_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hyb : b.rad ≤ b.mid ∨ 0 ≤ y * (S48 : ℝ) + (O48 : ℝ))
    (hok : (MflConj39SmallRhoV2Cert.ballMax a b).ok = true) :
    (MflConj39SmallRhoV2Cert.ballMax a b).contains (Max.max x y) :=
  Ball48.max_sound ha hb hxa hyb hok

theorem smallRho_ballAbs_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hok : (MflConj39SmallRhoV2Cert.ballAbs a).ok = true) :
    (MflConj39SmallRhoV2Cert.ballAbs a).contains |x| :=
  Ball48.abs_sound ha hxa hok

theorem smallRho_ballSqrtUb_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (MflConj39SmallRhoV2Cert.ballSqrtUb a).ok = true) :
    ∃ u : ℝ, 0 ≤ u ∧ x ≤ u ∧ Real.sqrt x ≤ Real.sqrt u ∧
      (MflConj39SmallRhoV2Cert.ballSqrtUb a).contains (Real.sqrt u) :=
  Ball48.sqrtUb_sound ha hok

theorem smallRho_verifySplitTree2D_sound
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ bx by_ : Ball48, pred bx by_ = true →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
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
    intro x y hx0 hx1 hy0 hy1
    exact hpred bx by_ ht x y
      (smallRho_ballOfInterval_sound hok.1 hx0 hx1)
      (smallRho_ballOfInterval_sound hok.2 hy0 hy1)
  | splitX mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d hlr.1 x y hx0 hxm hy0 hy1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d hlr.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
  | splitY mn md l r ihl ihr =>
    unfold MflConj39SmallRhoV2Cert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md hlr.1 x y hx0 hx1 hy0 hym
    · exact ihr x0n x0d x1n x1d mn md y1n y1d hlr.2 x y hx0 hx1 (le_of_not_ge hym) hy1

end SmallRhoV2

/-! ### 2. `MflConj39RegimeIII` Standard & Fast Soundness Bridges -/

section RegimeIII

lemma regimeIII_ballOfInterval_eq :
    MflConj39RegimeIII.ballOfInterval = Ball48.ofInterval := rfl

lemma regimeIII_ballInv_eq :
    MflConj39RegimeIII.ballInv = Ball48.inv := rfl

lemma regimeIII_ballDiv_eq :
    MflConj39RegimeIII.ballDiv = Ball48.div := rfl

lemma regimeIII_ballAbs_eq :
    MflConj39RegimeIII.ballAbs = Ball48.abs := rfl

theorem regimeIII_ballOfInterval_sound {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {x : ℝ} (hok : (MflConj39RegimeIII.ballOfInterval loNum loDen hiNum hiDen).ok = true)
    (hxlo : (loNum : ℝ) / (loDen : ℝ) ≤ x) (hxhi : x ≤ (hiNum : ℝ) / (hiDen : ℝ)) :
    (MflConj39RegimeIII.ballOfInterval loNum loDen hiNum hiDen).contains x :=
  Ball48.ofInterval_sound hok hxlo hxhi

theorem regimeIII_ballInv_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (MflConj39RegimeIII.ballInv a).ok = true) :
    x ≠ 0 ∧ (MflConj39RegimeIII.ballInv a).contains x⁻¹ :=
  Ball48.inv_sound ha hok

theorem regimeIII_ballDiv_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (MflConj39RegimeIII.ballDiv a b).ok = true) :
    y ≠ 0 ∧ (MflConj39RegimeIII.ballDiv a b).contains (x / y) :=
  Ball48.div_sound ha hb hok

theorem regimeIII_ballAbs_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hok : (MflConj39RegimeIII.ballAbs a).ok = true) :
    (MflConj39RegimeIII.ballAbs a).contains |x| :=
  Ball48.abs_sound ha hxa hok

theorem regimeIII_verifySplitTree2D_sound
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ bx by_ : Ball48, pred bx by_ = true →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : MflConj39RegimeIII.SplitTree2D)
    (ht : MflConj39RegimeIII.verifySplitTree2D pred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf =>
    unfold MflConj39RegimeIII.verifySplitTree2D at ht
    dsimp only at ht
    set bx := MflConj39RegimeIII.ballOfInterval x0n x0d x1n x1d
    set by_ := MflConj39RegimeIII.ballOfInterval y0n y0d y1n y1d
    split_ifs at ht with hbad
    have hok : bx.ok = true ∧ by_.ok = true := by
      simpa [Bool.not_eq_true'] using hbad
    intro x y hx0 hx1 hy0 hy1
    exact hpred bx by_ ht x y
      (regimeIII_ballOfInterval_sound hok.1 hx0 hx1)
      (regimeIII_ballOfInterval_sound hok.2 hy0 hy1)
  | splitX mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d hlr.1 x y hx0 hxm hy0 hy1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d hlr.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
  | splitY mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md hlr.1 x y hx0 hx1 hy0 hym
    · exact ihr x0n x0d x1n x1d mn md y1n y1d hlr.2 x y hx0 hx1 (le_of_not_ge hym) hy1

theorem regimeIII_verifySplitTree3D_sound
    (pred : Ball48 → Ball48 → Ball48 → Bool) (P : ℝ → ℝ → ℝ → Prop)
    (hpred : ∀ bx by_ bz : Ball48, pred bx by_ bz = true →
      ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → P x y z)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (t : MflConj39RegimeIII.SplitTree3D)
    (ht : MflConj39RegimeIII.verifySplitTree3D pred x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true) :
    ∀ x y z : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      (z0n : ℝ) / (z0d : ℝ) ≤ z → z ≤ (z1n : ℝ) / (z1d : ℝ) →
      P x y z := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d with
  | leaf =>
    unfold MflConj39RegimeIII.verifySplitTree3D at ht
    dsimp only at ht
    set bx := MflConj39RegimeIII.ballOfInterval x0n x0d x1n x1d
    set by_ := MflConj39RegimeIII.ballOfInterval y0n y0d y1n y1d
    set bz := MflConj39RegimeIII.ballOfInterval z0n z0d z1n z1d
    split_ifs at ht with hbad
    have hok : bx.ok = true ∧ by_.ok = true ∧ bz.ok = true := by
      simpa [Bool.not_eq_true'] using hbad
    intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    exact hpred bx by_ bz ht x y z
      (regimeIII_ballOfInterval_sound hok.1 hx0 hx1)
      (regimeIII_ballOfInterval_sound hok.2.1 hy0 hy1)
      (regimeIII_ballOfInterval_sound hok.2.2 hz0 hz1)
  | splitX mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree3D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d z0n z0d z1n z1d hlr.1 x y z hx0 hxm hy0 hy1 hz0 hz1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d hlr.2 x y z (le_of_not_ge hxm) hx1 hy0 hy1 hz0 hz1
  | splitY mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree3D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md z0n z0d z1n z1d hlr.1 x y z hx0 hx1 hy0 hym hz0 hz1
    · exact ihr x0n x0d x1n x1d mn md y1n y1d z0n z0d z1n z1d hlr.2 x y z hx0 hx1 (le_of_not_ge hym) hy1 hz0 hz1
  | splitZ mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree3D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    by_cases hzm : z ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d mn md hlr.1 x y z hx0 hx1 hy0 hy1 hz0 hzm
    · exact ihr x0n x0d x1n x1d y0n y0d y1n y1d mn md z1n z1d hlr.2 x y z hx0 hx1 hy0 hy1 (le_of_not_ge hzm) hz1

/-! ### 3. Bitwise `Fast` Primitive Bridges (`b*` = `Ball48.*`) -/

private lemma shiftRight_48_eq_div (n : Nat) : Nat.shiftRight n 48 = Nat.div n S48 := by
  change n >>> 48 = n / 2 ^ 48
  rw [Nat.shiftRight_eq_div_pow]

private lemma shiftRight_1_eq_div (n : Nat) : Nat.shiftRight n 1 = Nat.div n 2 := by
  change n >>> 1 = n / 2 ^ 1
  rw [Nat.shiftRight_eq_div_pow]

private lemma shiftLeft_48_eq_mul (n : Nat) : Nat.shiftLeft n 48 = Nat.mul n S48 := by
  change n <<< 48 = n * 2 ^ 48
  rw [Nat.shiftLeft_eq]

private lemma land_M48_eq_mod (n : Nat) : Nat.land n MflConj39RegimeIII.M48 = Nat.mod n S48 := by
  change n &&& (2 ^ 48 - 1) = n % 2 ^ 48
  exact Nat.and_two_pow_sub_one_eq_mod n 48

private lemma bool_casesOn_eq_ite {α : Type*} (b : Bool) (f t : α) :
    Bool.casesOn b f t = if b = true then t else f := by
  cases b <;> rfl

private lemma bool_rec_eq_ite {α : Type*} (b : Bool) (f t : α) :
    Bool.rec f t b = if b = true then t else f := by
  cases b <;> rfl

private lemma nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp only [Nat.ble_eq.mpr h, decide_eq_true h]
  · cases hb : Nat.ble a b
    · simp only [decide_eq_false h]
    · exact absurd (Nat.ble_eq.mp hb) h

private lemma nat_ble_eq_decide_ge (a b : Nat) : Nat.ble b a = decide (a ≥ b) :=
  nat_ble_eq_decide b a

private lemma nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · simp only [Nat.blt_eq.mpr h, decide_eq_true h]
  · cases hb : Nat.blt a b
    · simp only [decide_eq_false h]
    · exact absurd (Nat.blt_eq.mp hb) h

private lemma bool_casesOn_ble_eq_ite {α : Type*} (a b : Nat) (f t : α) :
    Bool.casesOn (Nat.ble a b) f t = if a ≤ b then t else f := by
  by_cases h : a ≤ b
  · simp only [Nat.ble_eq.mpr h, h, ↓reduceIte]
  · cases hb : Nat.ble a b
    · simp only [h, ↓reduceIte]
    · exact absurd (Nat.ble_eq.mp hb) h

private lemma bool_rec_ble_ite {α : Type*} (a b : Nat) (f t : α) :
    Bool.rec f t (Nat.ble a b) = if a ≤ b then t else f :=
  bool_casesOn_ble_eq_ite a b f t

private lemma bool_rec_blt_ite {α : Type*} (a b : Nat) (f t : α) :
    Bool.rec f t (Nat.blt a b) = if a < b then t else f := by
  by_cases h : a < b
  · simp only [Nat.blt_eq.mpr h, h, ↓reduceIte]
  · cases hb : Nat.blt a b
    · simp only [h, ↓reduceIte]
    · exact absurd (Nat.blt_eq.mp hb) h

private lemma bool_rec_beq0_ite {α : Type*} (a : Nat) (f t : α) :
    Bool.rec f t (Nat.beq a 0) = if (a == 0) = true then t else f := by
  cases h : Nat.beq a 0
  · have h' : (a == 0) = false := h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
  · have h' : (a == 0) = true := h
    simp only [h', ↓reduceIte]

private lemma bool_rec_beq0_zero_one (m : Nat) :
    Bool.rec 1 0 (Nat.beq m 0) = if (m == 0) = true then 0 else 1 := by
  cases h : Nat.beq m 0
  · have h' : (m == 0) = false := h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
  · have h' : (m == 0) = true := h
    simp only [h', ↓reduceIte]

private lemma bool_or_not_blt_eq (b1 b2 : Bool) (m1 m2 : Nat) :
    Bool.or (Bool.not (Bool.and b1 b2)) (Nat.blt m2 m1) =
      (!(Bool.and b1 b2) || decide (m1 > m2)) := by
  have h : Nat.blt m2 m1 = decide (m1 > m2) := nat_blt_eq_decide m2 m1
  rw [h]

private lemma mul_err_eq (x y r s : Nat) :
    (x + r) * (y + s) - x * y = x * s + y * r + r * s := by
  have h : (x + r) * (y + s) = x * y + (x * s + y * r + r * s) := by ring
  omega

private lemma bOfRat_core (num : Int) (den s o : Nat) :
    Bool.casesOn (Nat.beq den 0)
      (@Bool.casesOn (fun _ => Ball48) (decide (num >= 0))
        (let scaled := Nat.mul (-num).toNat s
         let q := Nat.div scaled den
         let r := Bool.casesOn (Nat.beq (Nat.mod scaled den) 0) 1 0
         Bool.casesOn (Nat.ble q o)
           ({ mid := 0, rad := 0, ok := false } : Ball48)
           { mid := Nat.sub o q, rad := r, ok := true })
        (let scaled := Nat.mul num.toNat s
         let q := Nat.div scaled den
         let r := Bool.casesOn (Nat.beq (Nat.mod scaled den) 0) 1 0
         { mid := Nat.add o q, rad := r, ok := true }))
      ({ mid := 0, rad := 0, ok := false } : Ball48) =
    (if den == 0 then
      ({ mid := 0, rad := 0, ok := false } : Ball48)
    else if num >= 0 then
      let scaled := Nat.mul num.toNat s
      let q := Nat.div scaled den
      let rem := Nat.mod scaled den
      let r := if rem == 0 then 0 else 1
      { mid := Nat.add o q, rad := r, ok := true }
    else
      let scaled := Nat.mul (-num).toNat s
      let q := Nat.div scaled den
      let rem := Nat.mod scaled den
      let r := if rem == 0 then 0 else 1
      if q <= o then
        { mid := Nat.sub o q, rad := r, ok := true }
      else
        { mid := 0, rad := 0, ok := false }) := by
  dsimp only
  cases hden : Nat.beq den 0
  · have hden' : (den == 0) = false := hden
    simp only [hden', Bool.false_eq_true, ↓reduceIte]
    by_cases hnum : num ≥ 0
    · rw [decide_eq_true hnum]
      simp only [hnum, ↓reduceIte, bool_rec_beq0_zero_one]
    · rw [decide_eq_false hnum]
      simp only [hnum, ↓reduceIte, bool_rec_beq0_zero_one, bool_rec_ble_ite]
  · have hden' : (den == 0) = true := hden
    simp only [hden', ↓reduceIte]

lemma bOfRat_eq_ofRat (num : Int) (den : Nat) :
    MflConj39RegimeIII.bOfRat num den = Ball48.ofRat num den :=
  bOfRat_core num den S48 O48

lemma bOfInterval_eq_ofInterval (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) :
    MflConj39RegimeIII.bOfInterval loNum loDen hiNum hiDen =
      Ball48.ofInterval loNum loDen hiNum hiDen := by
  unfold MflConj39RegimeIII.bOfInterval Ball48.ofInterval
  rw [bOfRat_eq_ofRat, bOfRat_eq_ofRat]
  simp only [bool_or_not_blt_eq, bool_casesOn_eq_ite, shiftRight_1_eq_div]

lemma bAdd_eq_add (a b : Ball48) : MflConj39RegimeIII.bAdd a b = Ball48.add a b := by
  unfold MflConj39RegimeIII.bAdd Ball48.add
  simp only [bool_casesOn_ble_eq_ite]

lemma bNeg_eq_neg (a : Ball48) : MflConj39RegimeIII.bNeg a = Ball48.neg a := by
  unfold MflConj39RegimeIII.bNeg Ball48.neg
  have h2O : MflConj39RegimeIII.TwoO48 = Nat.add O48 O48 := rfl
  rw [h2O]
  simp only [bool_casesOn_ble_eq_ite]

lemma bSub_eq_sub (a b : Ball48) : MflConj39RegimeIII.bSub a b = Ball48.sub a b := by
  unfold MflConj39RegimeIII.bSub Ball48.sub
  rw [bAdd_eq_add, bNeg_eq_neg]

private lemma bMul_core (aPos bPos : Bool) (aAbs bAbs ar br o : Nat) (aOk bOk : Bool) :
    (let prod := Nat.mul aAbs bAbs
     let q := Nat.shiftRight prod 48
     let roundErr := Bool.casesOn (Nat.beq (Nat.land prod MflConj39RegimeIII.M48) 0) 1 0
     let hiProd := Nat.mul (Nat.add aAbs ar) (Nat.add bAbs br)
     let errNum := Nat.sub hiProd prod
     let errQ := Nat.shiftRight errNum 48
     let errR := Bool.casesOn (Nat.beq (Nat.land errNum MflConj39RegimeIII.M48) 0) 1 0
     let radOut := Nat.add (Nat.add errQ errR) roundErr
     @Bool.casesOn (fun _ => Ball48) (Bool.beq aPos bPos)
       (Bool.casesOn (Nat.ble q o)
         ({ mid := 0, rad := 0, ok := false } : Ball48)
         { mid := Nat.sub o q, rad := radOut, ok := Bool.and aOk bOk })
       { mid := Nat.add o q, rad := radOut, ok := Bool.and aOk bOk }) =
    (let prod := Nat.mul aAbs bAbs
     let q := Nat.div prod S48
     let rem := Nat.mod prod S48
     let roundErr := if rem == 0 then 0 else 1
     let errNum := Nat.add (Nat.add (Nat.mul aAbs br) (Nat.mul bAbs ar)) (Nat.mul ar br)
     let errQ := Nat.div errNum S48
     let errR := if Nat.mod errNum S48 == 0 then 0 else 1
     let radOut := Nat.add (Nat.add errQ errR) roundErr
     let sameSign := Bool.beq aPos bPos
     if sameSign then
       ({ mid := Nat.add o q, rad := radOut, ok := Bool.and aOk bOk } : Ball48)
     else if q <= o then
       { mid := Nat.sub o q, rad := radOut, ok := Bool.and aOk bOk }
     else
       { mid := 0, rad := 0, ok := false }) := by
  dsimp only
  rw [shiftRight_48_eq_div, shiftRight_48_eq_div, land_M48_eq_mod, land_M48_eq_mod,
    bool_rec_beq0_zero_one, bool_rec_beq0_zero_one, bool_rec_ble_ite, bool_rec_eq_ite]
  rw [show Nat.sub (Nat.mul (Nat.add aAbs ar) (Nat.add bAbs br)) (Nat.mul aAbs bAbs) =
    Nat.add (Nat.add (Nat.mul aAbs br) (Nat.mul bAbs ar)) (Nat.mul ar br) from
    mul_err_eq aAbs bAbs ar br]

lemma bMul_eq_mul (a b : Ball48) : MflConj39RegimeIII.bMul a b = Ball48.mul a b := by
  unfold MflConj39RegimeIII.bMul Ball48.mul
  dsimp only
  rw [nat_ble_eq_decide_ge a.mid O48, nat_ble_eq_decide_ge b.mid O48]
  rw [bool_rec_eq_ite (decide (a.mid ≥ O48)), bool_rec_eq_ite (decide (b.mid ≥ O48))]
  simp only [decide_eq_true_eq]
  exact bMul_core (decide (a.mid ≥ O48)) (decide (b.mid ≥ O48))
    (if a.mid ≥ O48 then a.mid.sub O48 else O48.sub a.mid)
    (if b.mid ≥ O48 then b.mid.sub O48 else O48.sub b.mid)
    a.rad b.rad O48 a.ok b.ok

private lemma bSq_core (aAbs rad o : Nat) :
    (let hiAbs := Nat.add aAbs rad
     let loAbs := Bool.casesOn (Nat.ble rad aAbs) 0 (Nat.sub aAbs rad)
     let loSq := Nat.shiftRight (Nat.mul loAbs loAbs) 48
     let hiProd := Nat.mul hiAbs hiAbs
     let hiSq := Nat.add (Nat.shiftRight hiProd 48)
       (Bool.casesOn (Nat.beq (Nat.land hiProd MflConj39RegimeIII.M48) 0) 1 0)
     let midSq := Nat.shiftRight (Nat.add loSq hiSq) 1
     let radSq := Nat.shiftRight (Nat.add (Nat.sub hiSq loSq) 1) 1
     ({ mid := Nat.add o midSq, rad := radSq, ok := true } : Ball48)) =
    (let hiAbs := Nat.add aAbs rad
     let loAbs := if aAbs >= rad then Nat.sub aAbs rad else 0
     let loSq := Nat.div (Nat.mul loAbs loAbs) S48
     let hiProd := Nat.mul hiAbs hiAbs
     let hiSq := Nat.add (Nat.div hiProd S48) (if Nat.mod hiProd S48 == 0 then 0 else 1)
     let midSq := Nat.div (Nat.add loSq hiSq) 2
     let radSq := Nat.div (Nat.add (Nat.sub hiSq loSq) 1) 2
     { mid := Nat.add o midSq, rad := radSq, ok := true }) := by
  dsimp only
  rw [bool_rec_ble_ite, shiftRight_48_eq_div, shiftRight_48_eq_div,
    shiftRight_1_eq_div, shiftRight_1_eq_div, land_M48_eq_mod, bool_rec_beq0_zero_one]

lemma bSq_eq_sq (a : Ball48) : MflConj39RegimeIII.bSq a = Ball48.sq a := by
  unfold MflConj39RegimeIII.bSq Ball48.sq
  dsimp only
  cases haok : a.ok
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [nat_ble_eq_decide_ge a.mid O48, bool_rec_eq_ite (decide (a.mid ≥ O48))]
    simp only [decide_eq_true_eq]
    exact bSq_core (if a.mid ≥ O48 then a.mid.sub O48 else O48.sub a.mid) a.rad O48

private lemma bInv_core (am ar o sSq : Nat) (ok : Bool) :
    @Bool.casesOn (fun _ => Ball48) ok ({ mid := 0, rad := 0, ok := false } : Ball48)
      (Bool.casesOn (Nat.blt (Nat.add o ar) am)
        (Bool.casesOn (Nat.blt (Nat.add am ar) o)
          ({ mid := 0, rad := 0, ok := false } : Ball48)
          (let x := Nat.sub o am
           let lo := Nat.sub x ar
           let hi := Nat.add x ar
           let loInv := Nat.div sSq hi
           let hiInv := Nat.div (Nat.sub (Nat.add sSq lo) 1) lo
           let midInv := Nat.shiftRight (Nat.add loInv hiInv) 1
           let radInv := Nat.shiftRight (Nat.add (Nat.sub hiInv loInv) 1) 1
           Bool.casesOn (Nat.ble midInv o)
             ({ mid := 0, rad := 0, ok := false } : Ball48)
             { mid := Nat.sub o midInv, rad := radInv, ok := true }))
        (let x := Nat.sub am o
         let lo := Nat.sub x ar
         let hi := Nat.add x ar
         let loInv := Nat.div sSq hi
         let hiInv := Nat.div (Nat.sub (Nat.add sSq lo) 1) lo
         let midInv := Nat.shiftRight (Nat.add loInv hiInv) 1
         let radInv := Nat.shiftRight (Nat.add (Nat.sub hiInv loInv) 1) 1
         { mid := Nat.add o midInv, rad := radInv, ok := true })) =
    (if !ok then ({ mid := 0, rad := 0, ok := false } : Ball48)
     else if am > Nat.add o ar then
       let x := Nat.sub am o
       let lo := Nat.sub x ar
       let hi := Nat.add x ar
       let loInv := Nat.div sSq hi
       let hiInv := Nat.div (Nat.sub (Nat.add sSq lo) 1) lo
       let midInv := Nat.div (Nat.add loInv hiInv) 2
       let radInv := Nat.div (Nat.add (Nat.sub hiInv loInv) 1) 2
       { mid := Nat.add o midInv, rad := radInv, ok := true }
     else if Nat.add am ar < o then
       let x := Nat.sub o am
       let lo := Nat.sub x ar
       let hi := Nat.add x ar
       let loInv := Nat.div sSq hi
       let hiInv := Nat.div (Nat.sub (Nat.add sSq lo) 1) lo
       let midInv := Nat.div (Nat.add loInv hiInv) 2
       let radInv := Nat.div (Nat.add (Nat.sub hiInv loInv) 1) 2
       if midInv <= o then
         { mid := Nat.sub o midInv, rad := radInv, ok := true }
       else
         { mid := 0, rad := 0, ok := false }
     else
       { mid := 0, rad := 0, ok := false }) := by
  dsimp only
  cases ok
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bool_rec_blt_ite, bool_rec_blt_ite, bool_rec_ble_ite,
      shiftRight_1_eq_div, shiftRight_1_eq_div, shiftRight_1_eq_div, shiftRight_1_eq_div]

lemma bInv_eq_inv (a : Ball48) : MflConj39RegimeIII.bInv a = Ball48.inv a := by
  unfold MflConj39RegimeIII.bInv Ball48.inv
  have hS48Sq : MflConj39RegimeIII.S48Sq = S48Sq := rfl
  rw [hS48Sq]
  exact bInv_core a.mid a.rad O48 S48Sq a.ok

lemma bDiv_eq_div (a b : Ball48) : MflConj39RegimeIII.bDiv a b = Ball48.div a b := by
  unfold MflConj39RegimeIII.bDiv Ball48.div
  rw [bMul_eq_mul, bInv_eq_inv]

lemma bAbs_eq_abs (a : Ball48) : MflConj39RegimeIII.bAbs a = Ball48.abs a := by
  unfold MflConj39RegimeIII.bAbs Ball48.abs
  dsimp only
  cases haok : a.ok
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bool_rec_ble_ite, bool_rec_ble_ite, shiftRight_1_eq_div, shiftRight_1_eq_div, bNeg_eq_neg]

lemma bIsPos_eq_isPos (a : Ball48) : MflConj39RegimeIII.bIsPos a = Ball48.isPos a := by
  unfold MflConj39RegimeIII.bIsPos Ball48.isPos
  rw [nat_blt_eq_decide]

private lemma bSqrt_body_eq (loScaled hiScaled sLo sHi : Nat) :
    (let loN := Nat.shiftLeft loScaled 48
     let hiN := Nat.shiftLeft hiScaled 48
     let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
     let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
       (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
       sHi
     let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
     let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
     ({ mid := Nat.add O48 midOut, rad := radOut, ok := true } : Ball48)) =
    (let loN := Nat.mul loScaled S48
     let hiN := Nat.mul hiScaled S48
     let loOut := if Nat.mul sLo sLo <= loN then sLo else Nat.div loN sLo
     let hiOut := if hiN <= Nat.mul sHi sHi then sHi else if sHi == 0 then Nat.add hiN 1 else Nat.add (Nat.div hiN sHi) 1
     let midOut := Nat.div (Nat.add loOut hiOut) 2
     let radOut := Nat.div (Nat.add (Nat.sub hiOut loOut) 1) 2
     { mid := Nat.add O48 midOut, rad := radOut, ok := true }) := by
  dsimp only
  rw [shiftLeft_48_eq_mul, shiftLeft_48_eq_mul, shiftRight_1_eq_div, shiftRight_1_eq_div,
    bool_rec_ble_ite, bool_rec_ble_ite, bool_rec_beq0_ite]

private lemma bSqrt_sound_core {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hcond : a.ok = true ∧ O48 + a.rad ≤ a.mid)
    (sLo sHi : Nat) :
    let loScaled := Nat.sub (Nat.sub a.mid O48) a.rad
    let hiScaled := Nat.add (Nat.sub a.mid O48) a.rad
    let loN := Nat.shiftLeft loScaled 48
    let hiN := Nat.shiftLeft hiScaled 48
    let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
    let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
      (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
      sHi
    let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
    let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
    0 ≤ x ∧ ({ mid := Nat.add O48 midOut, rad := radOut, ok := true } : Ball48).contains (Real.sqrt x) := by
  have heq := bSqrt_body_eq (Nat.sub (Nat.sub a.mid O48) a.rad)
    (Nat.add (Nat.sub a.mid O48) a.rad) sLo sHi
  have h := Ball48.sqrt_aposteriori_sound ha hcond sLo sHi
  rw [congrArg (fun b : Ball48 => 0 ≤ x ∧ b.contains (Real.sqrt x)) heq]
  exact h

private lemma bSqrt_eq_mul (a : Ball48)
    (hcondB : Bool.and a.ok (Nat.ble (Nat.add O48 a.rad) a.mid) = true) :
    MflConj39RegimeIII.bSqrt a =
      (let xScaled := Nat.sub a.mid O48
       let loScaled := Nat.sub xScaled a.rad
       let hiScaled := Nat.add xScaled a.rad
       let loN := Nat.mul loScaled S48
       let hiN := Nat.mul hiScaled S48
       let sLo := MflConj39RegimeIII.hGuess loN
       let sHi := Bool.casesOn (Nat.beq loN hiN) (MflConj39RegimeIII.hGuess hiN) sLo
       let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
       let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
         (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
         sHi
       let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
       let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
       { mid := Nat.add O48 midOut, rad := radOut, ok := true }) := by
  unfold MflConj39RegimeIII.bSqrt
  rw [hcondB]
  simp (config := { zeta := false }) only [shiftLeft_48_eq_mul]

private lemma bSqrt_lift
    (a : Ball48) (P : Ball48 → Prop) (g : Nat → Nat)
    (h : ∀ loScaled hiScaled loN hiN sLo sHi : Nat,
      loScaled = Nat.sub (Nat.sub a.mid O48) a.rad →
      hiScaled = Nat.add (Nat.sub a.mid O48) a.rad →
      loN = Nat.mul loScaled S48 →
      hiN = Nat.mul hiScaled S48 →
      P (let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
         let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
           (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
           sHi
         let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
         let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
         { mid := Nat.add O48 midOut, rad := radOut, ok := true })) :
    P (let xScaled := Nat.sub a.mid O48
       let loScaled := Nat.sub xScaled a.rad
       let hiScaled := Nat.add xScaled a.rad
       let loN := Nat.mul loScaled S48
       let hiN := Nat.mul hiScaled S48
       let sLo := g loN
       let sHi := Bool.casesOn (Nat.beq loN hiN) (g hiN) sLo
       let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
       let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
         (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
         sHi
       let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
       let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
       { mid := Nat.add O48 midOut, rad := radOut, ok := true }) :=
  h _ _ _ _ _ _ rfl rfl rfl rfl

private lemma bSqrt_apply_mul (a : Ball48)
    (hcondB : Bool.and a.ok (Nat.ble (Nat.add O48 a.rad) a.mid) = true)
    (P : Ball48 → Prop)
    (h : ∀ loScaled hiScaled loN hiN sLo sHi : Nat,
      loScaled = Nat.sub (Nat.sub a.mid O48) a.rad →
      hiScaled = Nat.add (Nat.sub a.mid O48) a.rad →
      loN = Nat.mul loScaled S48 →
      hiN = Nat.mul hiScaled S48 →
      P (let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
         let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
           (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
           sHi
         let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
         let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
         { mid := Nat.add O48 midOut, rad := radOut, ok := true })) :
    P (MflConj39RegimeIII.bSqrt a) := by
  rw [bSqrt_eq_mul a hcondB]
  exact bSqrt_lift a P MflConj39RegimeIII.hGuess h

private lemma bSqrt_body_abs_eq (loN hiN sLo sHi : Nat) :
    (let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
     let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
       (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
       sHi
     let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
     let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
     ({ mid := Nat.add O48 midOut, rad := radOut, ok := true } : Ball48)) =
    (let loOut := if Nat.mul sLo sLo <= loN then sLo else Nat.div loN sLo
     let hiOut := if hiN <= Nat.mul sHi sHi then sHi else if sHi == 0 then Nat.add hiN 1 else Nat.add (Nat.div hiN sHi) 1
     let midOut := Nat.div (Nat.add loOut hiOut) 2
     let radOut := Nat.div (Nat.add (Nat.sub hiOut loOut) 1) 2
     { mid := Nat.add O48 midOut, rad := radOut, ok := true }) := by
  dsimp only
  rw [shiftRight_1_eq_div, shiftRight_1_eq_div,
    bool_rec_ble_ite, bool_rec_ble_ite, bool_rec_beq0_ite]

private lemma bSqrt_sound_core_mul {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hcond : a.ok = true ∧ O48 + a.rad ≤ a.mid)
    (loN hiN sLo sHi : Nat)
    (hloN : loN = Nat.mul (Nat.sub (Nat.sub a.mid O48) a.rad) S48)
    (hhiN : hiN = Nat.mul (Nat.add (Nat.sub a.mid O48) a.rad) S48) :
    0 ≤ x ∧
      (let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
       let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
         (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
         sHi
       let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
       let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
       ({ mid := Nat.add O48 midOut, rad := radOut, ok := true } : Ball48)).contains (Real.sqrt x) := by
  rw [bSqrt_body_abs_eq loN hiN sLo sHi, hloN, hhiN]
  exact Ball48.sqrt_aposteriori_sound ha hcond sLo sHi

theorem bSqrt_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (MflConj39RegimeIII.bSqrt a).ok = true) :
    0 ≤ x ∧ (MflConj39RegimeIII.bSqrt a).contains (Real.sqrt x) := by
  cases hcondB : Bool.and a.ok (Nat.ble (Nat.add O48 a.rad) a.mid)
  · unfold MflConj39RegimeIII.bSqrt at hok
    rw [hcondB] at hok
    cases hok
  · have hcond : a.ok = true ∧ O48 + a.rad ≤ a.mid := by
      have hp := (Bool.and_eq_true _ _).mp hcondB
      exact ⟨hp.1, Nat.ble_eq.mp hp.2⟩
    refine bSqrt_apply_mul a hcondB (fun b => 0 ≤ x ∧ b.contains (Real.sqrt x))
      (fun loScaled hiScaled loN hiN sLo sHi hloS hhiS hloN hhiN => ?_)
    subst hloS hhiS
    exact bSqrt_sound_core_mul ha hcond loN hiN sLo sHi hloN hhiN

theorem bOfRat_sound (num : Int) (den : Nat) (hok : (MflConj39RegimeIII.bOfRat num den).ok = true) :
    den ≠ 0 ∧ (MflConj39RegimeIII.bOfRat num den).contains ((num : ℝ) / (den : ℝ)) := by
  rw [bOfRat_eq_ofRat] at hok ⊢
  exact Ball48.ofRat_sound num den hok

theorem bOfInterval_sound {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {x : ℝ} (hok : (MflConj39RegimeIII.bOfInterval loNum loDen hiNum hiDen).ok = true)
    (hxlo : (loNum : ℝ) / (loDen : ℝ) ≤ x) (hxhi : x ≤ (hiNum : ℝ) / (hiDen : ℝ)) :
    (MflConj39RegimeIII.bOfInterval loNum loDen hiNum hiDen).contains x := by
  rw [bOfInterval_eq_ofInterval] at hok ⊢
  exact Ball48.ofInterval_sound hok hxlo hxhi

theorem bAdd_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (MflConj39RegimeIII.bAdd a b).ok = true) :
    (MflConj39RegimeIII.bAdd a b).contains (x + y) := by
  rw [bAdd_eq_add] at hok ⊢; exact Ball48.add_sound ha hb hok

theorem bNeg_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (MflConj39RegimeIII.bNeg a).ok = true) :
    (MflConj39RegimeIII.bNeg a).contains (-x) := by
  rw [bNeg_eq_neg] at hok ⊢; exact Ball48.neg_sound ha hok

theorem bSub_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (MflConj39RegimeIII.bSub a b).ok = true) :
    (MflConj39RegimeIII.bSub a b).contains (x - y) := by
  rw [bSub_eq_sub] at hok ⊢; exact Ball48.sub_sound ha hb hok

theorem bMul_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (MflConj39RegimeIII.bMul a b).ok = true) :
    (MflConj39RegimeIII.bMul a b).contains (x * y) := by
  rw [bMul_eq_mul] at hok ⊢; exact Ball48.mul_sound ha hb hok

theorem bSq_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (MflConj39RegimeIII.bSq a).ok = true) :
    (MflConj39RegimeIII.bSq a).contains (x * x) := by
  rw [bSq_eq_sq] at hok ⊢; exact Ball48.sq_sound ha hok

theorem bInv_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (MflConj39RegimeIII.bInv a).ok = true) :
    x ≠ 0 ∧ (MflConj39RegimeIII.bInv a).contains x⁻¹ := by
  rw [bInv_eq_inv] at hok ⊢; exact Ball48.inv_sound ha hok

theorem bDiv_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (MflConj39RegimeIII.bDiv a b).ok = true) :
    y ≠ 0 ∧ (MflConj39RegimeIII.bDiv a b).contains (x / y) := by
  rw [bDiv_eq_div] at hok ⊢; exact Ball48.div_sound ha hb hok

theorem bAbs_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hok : (MflConj39RegimeIII.bAbs a).ok = true) :
    (MflConj39RegimeIII.bAbs a).contains |x| := by
  rw [bAbs_eq_abs] at hok ⊢; exact Ball48.abs_sound ha hxa hok

theorem bIsPos_sound {a : Ball48} {x : ℝ}
    (hpos : MflConj39RegimeIII.bIsPos a = true) (ha : a.contains x) : 0 < x := by
  rw [bIsPos_eq_isPos] at hpos; exact Ball48.isPos_sound hpos ha

theorem verifySplitTree1DFast_sound
    (pred : Ball48 → Bool) (P : ℝ → Prop)
    (hpred : ∀ bx : Ball48, pred bx = true → ∀ x : ℝ, bx.contains x → P x)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) (t : SplitTree1D)
    (ht : MflConj39RegimeIII.verifySplitTree1DFast pred loNum loDen hiNum hiDen t = true) :
    ∀ x : ℝ, (loNum : ℝ) / (loDen : ℝ) ≤ x → x ≤ (hiNum : ℝ) / (hiDen : ℝ) → P x := by
  induction t generalizing loNum loDen hiNum hiDen with
  | leaf =>
    unfold MflConj39RegimeIII.verifySplitTree1DFast at ht
    dsimp only at ht
    set bx := MflConj39RegimeIII.bOfInterval loNum loDen hiNum hiDen
    cases hok : bx.ok
    · simp [hok] at ht
    · simp only [hok] at ht
      intro x hxlo hxhi
      exact hpred bx ht x (bOfInterval_sound hok hxlo hxhi)
  | split mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree1DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      have hlr := (Bool.and_eq_true _ _).mp ht
      intro x hxlo hxhi
      by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl loNum loDen mn md hlr.1 x hxlo hxm
      · exact ihr mn md hiNum hiDen hlr.2 x (le_of_not_ge hxm) hxhi
    · simp [hmd] at ht

theorem verifySplitTree2DFast_sound
    (predDirect predFast : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hdirect : ∀ bx by_ : Ball48, predDirect bx by_ = true →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (hfast : ∀ bx by_ : Ball48, predFast bx by_ = true →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : MflConj39RegimeIII.SplitTree2DFast)
    (ht : MflConj39RegimeIII.verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf direct =>
    unfold MflConj39RegimeIII.verifySplitTree2DFast at ht
    dsimp only at ht
    set bx := MflConj39RegimeIII.bOfInterval x0n x0d x1n x1d
    set by_ := MflConj39RegimeIII.bOfInterval y0n y0d y1n y1d
    cases hok : Bool.and bx.ok by_.ok
    · simp [hok] at ht
    · have ⟨hxok, hyok⟩ := (Bool.and_eq_true _ _).mp hok
      simp only [hok] at ht
      intro x y hx0 hx1 hy0 hy1
      have hbx := bOfInterval_sound hxok hx0 hx1
      have hby := bOfInterval_sound hyok hy0 hy1
      cases direct
      · exact hfast bx by_ ht x y hbx hby
      · exact hdirect bx by_ ht x y hbx hby
  | splitX mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree2DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      have hlr := (Bool.and_eq_true _ _).mp ht
      intro x y hx0 hx1 hy0 hy1
      by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d mn md y0n y0d y1n y1d hlr.1 x y hx0 hxm hy0 hy1
      · exact ihr mn md x1n x1d y0n y0d y1n y1d hlr.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
    · simp [hmd] at ht
  | splitY mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree2DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      have hlr := (Bool.and_eq_true _ _).mp ht
      intro x y hx0 hx1 hy0 hy1
      by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d x1n x1d y0n y0d mn md hlr.1 x y hx0 hx1 hy0 hym
      · exact ihr x0n x0d x1n x1d mn md y1n y1d hlr.2 x y hx0 hx1 (le_of_not_ge hym) hy1
    · simp [hmd] at ht

theorem verifySplitTree3DFast_sound
    (predDirect predFast : Ball48 → Ball48 → Ball48 → Bool) (P : ℝ → ℝ → ℝ → Prop)
    (hdirect : ∀ bx by_ bz : Ball48, predDirect bx by_ bz = true →
      ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → P x y z)
    (hfast : ∀ bx by_ bz : Ball48, predFast bx by_ bz = true →
      ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → P x y z)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (t : MflConj39RegimeIII.SplitTree3DFast)
    (ht : MflConj39RegimeIII.verifySplitTree3DFast predDirect predFast
      x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true) :
    ∀ x y z : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      (z0n : ℝ) / (z0d : ℝ) ≤ z → z ≤ (z1n : ℝ) / (z1d : ℝ) →
      P x y z := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d with
  | leaf direct =>
    unfold MflConj39RegimeIII.verifySplitTree3DFast at ht
    dsimp only at ht
    set bx := MflConj39RegimeIII.bOfInterval x0n x0d x1n x1d
    set by_ := MflConj39RegimeIII.bOfInterval y0n y0d y1n y1d
    set bz := MflConj39RegimeIII.bOfInterval z0n z0d z1n z1d
    cases hok : Bool.and bx.ok (Bool.and by_.ok bz.ok)
    · simp [hok] at ht
    · have ⟨hxok, hyzok⟩ := (Bool.and_eq_true _ _).mp hok
      have ⟨hyok, hzok⟩ := (Bool.and_eq_true _ _).mp hyzok
      simp only [hok] at ht
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      have hbx := bOfInterval_sound hxok hx0 hx1
      have hby := bOfInterval_sound hyok hy0 hy1
      have hbz := bOfInterval_sound hzok hz0 hz1
      cases direct
      · exact hfast bx by_ bz ht x y z hbx hby hbz
      · exact hdirect bx by_ bz ht x y z hbx hby hbz
  | splitX mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree3DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      have hlr := (Bool.and_eq_true _ _).mp ht
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d mn md y0n y0d y1n y1d z0n z0d z1n z1d hlr.1 x y z hx0 hxm hy0 hy1 hz0 hz1
      · exact ihr mn md x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d hlr.2 x y z (le_of_not_ge hxm) hx1 hy0 hy1 hz0 hz1
    · simp [hmd] at ht
  | splitY mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree3DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      have hlr := (Bool.and_eq_true _ _).mp ht
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d x1n x1d y0n y0d mn md z0n z0d z1n z1d hlr.1 x y z hx0 hx1 hy0 hym hz0 hz1
      · exact ihr x0n x0d x1n x1d mn md y1n y1d z0n z0d z1n z1d hlr.2 x y z hx0 hx1 (le_of_not_ge hym) hy1 hz0 hz1
    · simp [hmd] at ht
  | splitZ mn md l r ihl ihr =>
    unfold MflConj39RegimeIII.verifySplitTree3DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      have hlr := (Bool.and_eq_true _ _).mp ht
      intro x y z hx0 hx1 hy0 hy1 hz0 hz1
      by_cases hzm : z ≤ (mn : ℝ) / (md : ℝ)
      · exact ihl x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d mn md hlr.1 x y z hx0 hx1 hy0 hy1 hz0 hzm
      · exact ihr x0n x0d x1n x1d y0n y0d y1n y1d mn md z1n z1d hlr.2 x y z hx0 hx1 hy0 hy1 (le_of_not_ge hzm) hz1
    · simp [hmd] at ht

end RegimeIII

end MflRegimeCertSound
