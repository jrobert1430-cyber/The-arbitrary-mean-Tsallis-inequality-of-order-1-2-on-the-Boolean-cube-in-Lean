/-
  Forward-Mode AD (`A2`, `A3`, `AD3`, `mvf2`, `mvf3`, `mvf3Pos`) and
  Divided-Difference (`T3*`, `T4*`, `BT3*`, `BT7*`) Soundness Layer
  for Conjecture 3.9 Regime III (`Lib.Conj39RegimeIIIBase`) against `ℝ`.

  Zero `sorry`, zero `native_decide`, standard axioms only
  (`{propext, Classical.choice, Quot.sound}`).
-/

import Lib.RegimeCertSound

namespace MflConj39RegimeIIIADSound

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound

/-! ### 1. `Ball48` Constants, Center/Radius Helpers, and `.ok` Extraction -/

section BallHelpers

lemma b0_contains : b0.contains 0 := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> simp [b0]

lemma b0_contains_iff {x : ℝ} : b0.contains x ↔ x = 0 := by
  rw [Ball48.contains_iff_scaled]
  constructor
  · intro ⟨_, hlo, hhi⟩
    have h0 : x * (S48 : ℝ) = 0 := by
      have h1 : ((b0.mid : ℝ) - (O48 : ℝ) - (b0.rad : ℝ)) = 0 := by simp [b0]
      have h2 : ((b0.mid : ℝ) - (O48 : ℝ) + (b0.rad : ℝ)) = 0 := by simp [b0]
      linarith
    exact (mul_eq_zero.mp h0).resolve_right (by unfold S48; norm_num)
  · intro hx; subst hx; exact (Ball48.contains_iff_scaled b0 0).mp b0_contains

lemma b1_contains : b1.contains 1 := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> simp [b1]

lemma b2_contains : b2.contains 2 := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> { unfold b2 O48 S48; norm_num }

lemma b4_contains : b4.contains 4 := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> { unfold b4 O48 S48; norm_num }

lemma b8_contains : b8.contains 8 := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> { unfold b8 O48 S48; norm_num }

lemma bm2_contains : bm2.contains (-2) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> { unfold bm2 O48 S48; norm_num }

lemma bm4_contains : bm4.contains (-4) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> { unfold bm4 O48 S48; norm_num }

lemma b1_2_contains : b1_2.contains (1 / 2 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> { unfold b1_2 O48 S48; norm_num }

lemma b1_8_contains : b1_8.contains (1 / 8 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩ <;> { unfold b1_8 O48 S48; norm_num }

lemma bm1_8_contains : bm1_8.contains (-1 / 8 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  have hmid : bm1_8.mid = 79228162514264302409171861504 := by unfold bm1_8 O48 S48; decide
  refine ⟨rfl, ?_, ?_⟩ <;> {
    change _ ≤ _
    unfold bm1_8
    dsimp only
    rw [show O48.sub (S48.div 8) = bm1_8.mid from rfl, hmid]
    unfold O48 S48
    norm_num
  }

lemma bCenter_eq_center (b : Ball48) : bCenter b = Ball48.center b := rfl
lemma ballCenter_eq_center (b : Ball48) : ballCenter b = Ball48.center b := rfl
lemma bRad_eq_radNonneg (r : Nat) : bRad r = Ball48.radNonneg r := rfl
lemma ballRadNonneg_eq_radNonneg (r : Nat) : ballRadNonneg r = Ball48.radNonneg r := rfl

lemma bCenter_contains {b : Ball48} (hok : b.ok = true) :
    (bCenter b).contains b.centerVal :=
  Ball48.center_contains hok

lemma ballCenter_contains {b : Ball48} (hok : b.ok = true) :
    (ballCenter b).contains b.centerVal :=
  Ball48.center_contains hok

lemma contains_centerVal {b : Ball48} {x : ℝ} (hb : b.contains x) :
    b.contains b.centerVal := by
  rw [Ball48.contains_iff_abs]
  refine ⟨hb.1, ?_⟩
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hEq : b.centerVal * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ)) = 0 := by
    unfold Ball48.centerVal
    field_simp [ne_of_gt hS]
    ring
  rw [hEq, abs_zero]
  exact Nat.cast_nonneg _

lemma bRad_contains (b : Ball48) : (bRad b.rad).contains b.radVal :=
  Ball48.radNonneg_contains b.rad

lemma ballRadNonneg_contains (b : Ball48) : (ballRadNonneg b.rad).contains b.radVal :=
  Ball48.radNonneg_contains b.rad

lemma contains_center_dist {b : Ball48} {x : ℝ} (hb : b.contains x) :
    |x - b.centerVal| ≤ b.radVal :=
  Ball48.contains_center_dist hb

lemma centerVal_ge_neg_offset (b : Ball48) :
    0 ≤ b.centerVal * (S48 : ℝ) + (O48 : ℝ) := by
  have hS : (S48 : ℝ) ≠ 0 := by unfold S48; norm_num
  unfold Ball48.centerVal
  rw [div_mul_cancel₀ _ hS]
  linarith [show (0 : ℝ) ≤ (b.mid : ℝ) from Nat.cast_nonneg _]

lemma bIsPos_ok {a : Ball48} (h : bIsPos a = true) : a.ok = true := by
  unfold bIsPos at h
  exact ((Bool.and_eq_true _ _).mp h).1

lemma bAdd_ok {a b : Ball48} (h : (bAdd a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [bAdd_eq_add] at h
  exact Ball48.ok_of_add h

lemma bNeg_ok {a : Ball48} (h : (bNeg a).ok = true) : a.ok = true := by
  rw [bNeg_eq_neg] at h
  exact Ball48.ok_of_neg h

lemma bSub_ok {a b : Ball48} (h : (bSub a b).ok = true) : a.ok = true ∧ b.ok = true := by
  unfold bSub at h
  have ⟨ha, hb⟩ := bAdd_ok h
  exact ⟨ha, bNeg_ok hb⟩

lemma bMul_ok {a b : Ball48} (h : (bMul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [bMul_eq_mul] at h
  exact Ball48.ok_of_mul h

lemma bSq_ok {a : Ball48} (h : (bSq a).ok = true) : a.ok = true := by
  unfold bSq at h
  dsimp only at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

lemma bInv_ok {a : Ball48} (h : (bInv a).ok = true) : a.ok = true := by
  unfold bInv at h
  dsimp only at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

lemma bDiv_ok {a b : Ball48} (h : (bDiv a b).ok = true) :
    a.ok = true ∧ (bInv b).ok = true ∧ b.ok = true := by
  unfold bDiv at h
  have ⟨ha, hi⟩ := bMul_ok h
  exact ⟨ha, hi, bInv_ok hi⟩

lemma bSqrt_ok {a : Ball48} (h : (bSqrt a).ok = true) : a.ok = true := by
  unfold bSqrt at h
  cases hcond : Bool.and a.ok (Nat.ble (Nat.add O48 a.rad) a.mid)
  · rw [hcond] at h; contradiction
  · exact ((Bool.and_eq_true _ _).mp hcond).1

lemma bAbs_ok {a : Ball48} (h : (bAbs a).ok = true) : a.ok = true := by
  rw [bAbs_eq_abs] at h
  exact Ball48.ok_of_abs h

lemma ballInv_ok {a : Ball48} (h : (ballInv a).ok = true) : a.ok = true := by
  rw [regimeIII_ballInv_eq] at h
  exact Ball48.ok_of_inv h

lemma ballDiv_ok {a b : Ball48} (h : (ballDiv a b).ok = true) :
    a.ok = true ∧ (ballInv b).ok = true ∧ b.ok = true := by
  rw [regimeIII_ballDiv_eq, ← bDiv_eq_div] at h
  have ⟨ha, hi, hb⟩ := bDiv_ok h
  rw [bInv_eq_inv, ← regimeIII_ballInv_eq] at hi
  exact ⟨ha, hi, hb⟩

lemma ballAbs_ok {a : Ball48} (h : (ballAbs a).ok = true) : a.ok = true := by
  rw [regimeIII_ballAbs_eq] at h
  exact Ball48.ok_of_abs h

lemma ballSqrt_ok {a : Ball48} (h : (Ball48.sqrt a).ok = true) : a.ok = true :=
  Ball48.ok_of_sqrt h

lemma ballAdd_ok {a b : Ball48} (h : (Ball48.add a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [← bAdd_eq_add] at h; exact bAdd_ok h

lemma ballSub_ok {a b : Ball48} (h : (Ball48.sub a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [← bSub_eq_sub] at h; exact bSub_ok h

lemma ballNeg_ok {a : Ball48} (h : (Ball48.neg a).ok = true) : a.ok = true :=
  Ball48.ok_of_neg h

lemma ballMul_ok {a b : Ball48} (h : (Ball48.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [← bMul_eq_mul] at h; exact bMul_ok h

lemma ballSq_ok {a : Ball48} (h : (Ball48.sq a).ok = true) : a.ok = true := by
  rw [← bSq_eq_sq] at h; exact bSq_ok h

lemma box1D_seg {b : Ball48} {x : ℝ} (hb : b.contains x) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, b.contains (b.centerVal + t * (x - b.centerVal)) := by
  intro t ht
  rw [Ball48.contains_iff_abs]
  refine ⟨hb.1, ?_⟩
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hdist := contains_center_dist hb
  have hrad := (Ball48.contains_iff_abs b x).mp hb |>.2
  have hEq : (b.centerVal + t * (x - b.centerVal)) * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ)) =
      t * (x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ))) := by
    unfold Ball48.centerVal
    field_simp [ne_of_gt hS]
    ring
  rw [hEq, abs_mul, abs_of_nonneg ht.1]
  calc t * |x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ))|
      ≤ 1 * |x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ))| :=
        mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    _ = |x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ))| := one_mul _
    _ ≤ (b.rad : ℝ) := hrad

end BallHelpers

/-! ### 2. 2D Forward-Mode AD (`A2Sound`) and `mvf2` Soundness -/

section A2Section

/-- Linear segment parameterization in `ℝ × ℝ`. -/
def seg2 (p0 p1 : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  (p0.1 + s * (p1.1 - p0.1), p0.2 + s * (p1.2 - p0.2))

/-- Soundness invariant for a 2D forward-mode AD value `a : A2` over domain `B ⊆ ℝ × ℝ`.
    Value enclosure is guarded by `a.v.ok = true` so outer linear operations (`A2.add`, `A2.sub`, etc.)
    used directly in `mvf2` do not require `a.v.ok = true` when only derivatives are inspected. -/
structure A2Sound (a : A2) (B : ℝ × ℝ → Prop) (f fx fy : ℝ × ℝ → ℝ) : Prop where
  dxOk  : a.dx.ok = true
  dyOk  : a.dy.ok = true
  val   : a.v.ok = true → ∀ p, B p → a.v.contains (f p)
  dx    : ∀ p, B p → a.dx.contains (fx p)
  dy    : ∀ p, B p → a.dy.contains (fy p)
  cont  : ∀ p0 p1 : ℝ × ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg2 p0 p1 s)) →
    ContinuousOn (fun s => f (seg2 p0 p1 s)) (Set.Icc 0 1)
  deriv : ∀ p0 p1 : ℝ × ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg2 p0 p1 s)) →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => f (seg2 p0 p1 s))
        (fx (seg2 p0 p1 t) * (p1.1 - p0.1) + fy (seg2 p0 p1 t) * (p1.2 - p0.2)) t

lemma A2Sound.mono {a : A2} {B B' : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B' f fx fy) (hsub : ∀ p, B p → B' p) :
    A2Sound a B f fx fy where
  dxOk  := ha.dxOk
  dyOk  := ha.dyOk
  val   := fun hv p hp => ha.val hv p (hsub p hp)
  dx    := fun p hp => ha.dx p (hsub p hp)
  dy    := fun p hp => ha.dy p (hsub p hp)
  cont  := fun p0 p1 hseg => ha.cont p0 p1 (fun s hs => hsub _ (hseg s hs))
  deriv := fun p0 p1 hseg t ht => ha.deriv p0 p1 (fun s hs => hsub _ (hseg s hs)) t ht

lemma A2Sound.congr {a : A2} {B : ℝ × ℝ → Prop} {f f' fx fx' fy fy' : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy)
    (hf : ∀ p, B p → f p = f' p)
    (hfx : ∀ p, B p → fx p = fx' p)
    (hfy : ∀ p, B p → fy p = fy' p) :
    A2Sound a B f' fx' fy' where
  dxOk := ha.dxOk
  dyOk := ha.dyOk
  val  := fun hv p hp => hf p hp ▸ ha.val hv p hp
  dx   := fun p hp => hfx p hp ▸ ha.dx p hp
  dy   := fun p hp => hfy p hp ▸ ha.dy p hp
  cont := fun p0 p1 hseg =>
    (ha.cont p0 p1 hseg).congr (fun s hs => (hf _ (hseg s hs)).symm)
  deriv := fun p0 p1 hseg t ht => by
    have hd := ha.deriv p0 p1 hseg t ht
    have hEv : (fun s => f' (seg2 p0 p1 s)) =ᶠ[nhds t] (fun s => f (seg2 p0 p1 s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hf _ (hseg s (Set.Ioo_subset_Icc_self hs))).symm
    have hq := hseg t (Set.Ioo_subset_Icc_self ht)
    have hd' := hd.congr_of_eventuallyEq hEv
    refine hd'.congr_deriv ?_
    rw [hfx _ hq, hfy _ hq]

lemma A2Sound.fx_eq_of_hasDerivAt {a : A2} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy) {p : ℝ × ℝ} {dfx ε : ℝ}
    (hε : 0 < ε) (hB : ∀ x : ℝ, |x - p.1| ≤ ε → B (x, p.2))
    (hd : HasDerivAt (fun x => f (x, p.2)) dfx p.1) :
    fx p = dfx := by
  let p0 : ℝ × ℝ := (p.1 - ε, p.2)
  let p1 : ℝ × ℝ := (p.1 + ε, p.2)
  have hseg_eq : ∀ s : ℝ, seg2 p0 p1 s = (p.1 - ε + s * (2 * ε), p.2) := fun s =>
    Prod.ext (by dsimp only [seg2, p0, p1]; ring) (by dsimp only [seg2, p0, p1]; ring)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg2 p0 p1 s) := fun s hs => by
    rw [hseg_eq s]
    apply hB
    rw [show p.1 - ε + s * (2 * ε) - p.1 = (2 * s - 1) * ε by ring, abs_mul, abs_of_pos hε]
    have h1 : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith
  have h1 := ha.deriv p0 p1 hseg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hseg_half : seg2 p0 p1 (1 / 2) = p := by
    rw [hseg_eq]
    exact Prod.ext (by ring) rfl
  rw [hseg_half] at h1
  have h1' : HasDerivAt (fun s => f (seg2 p0 p1 s)) (fx p * (2 * ε)) (1 / 2) :=
    h1.congr_deriv (by dsimp only [p0, p1]; ring)
  have h2 : HasDerivAt (fun s => f (seg2 p0 p1 s)) (dfx * (2 * ε)) (1 / 2) := by
    have hcomp : ∀ t : ℝ, p.1 - ε + t * (2 * ε) = p.1 →
        HasDerivAt (fun s => f (p.1 - ε + s * (2 * ε), p.2)) (dfx * (2 * ε)) t := by
      intro t ht
      have hline : HasDerivAt (fun s => p.1 - ε + s * (2 * ε)) (1 * (2 * ε)) t :=
        ((hasDerivAt_id t).mul_const (2 * ε)).const_add (p.1 - ε)
      have hd' : HasDerivAt (fun x => f (x, p.2)) dfx (p.1 - ε + t * (2 * ε)) := ht.symm ▸ hd
      have hc : HasDerivAt ((fun x => f (x, p.2)) ∘ (fun s => p.1 - ε + s * (2 * ε)))
          (dfx * (2 * ε)) t :=
        (hd'.comp t hline).congr_deriv (by ring)
      exact hc
    refine (hcomp (1 / 2) (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only; rw [hseg_eq s]
  exact mul_right_cancel₀ (by linarith) (h1'.unique h2)

lemma A2Sound.fy_eq_of_hasDerivAt {a : A2} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy) {p : ℝ × ℝ} {dfy ε : ℝ}
    (hε : 0 < ε) (hB : ∀ y : ℝ, |y - p.2| ≤ ε → B (p.1, y))
    (hd : HasDerivAt (fun y => f (p.1, y)) dfy p.2) :
    fy p = dfy := by
  let p0 : ℝ × ℝ := (p.1, p.2 - ε)
  let p1 : ℝ × ℝ := (p.1, p.2 + ε)
  have hseg_eq : ∀ s : ℝ, seg2 p0 p1 s = (p.1, p.2 - ε + s * (2 * ε)) := fun s =>
    Prod.ext (by dsimp only [seg2, p0, p1]; ring) (by dsimp only [seg2, p0, p1]; ring)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg2 p0 p1 s) := fun s hs => by
    rw [hseg_eq s]
    apply hB
    rw [show p.2 - ε + s * (2 * ε) - p.2 = (2 * s - 1) * ε by ring, abs_mul, abs_of_pos hε]
    have h1 : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith
  have h1 := ha.deriv p0 p1 hseg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hseg_half : seg2 p0 p1 (1 / 2) = p := by
    rw [hseg_eq]
    exact Prod.ext rfl (by ring)
  rw [hseg_half] at h1
  have h1' : HasDerivAt (fun s => f (seg2 p0 p1 s)) (fy p * (2 * ε)) (1 / 2) :=
    h1.congr_deriv (by dsimp only [p0, p1]; ring)
  have h2 : HasDerivAt (fun s => f (seg2 p0 p1 s)) (dfy * (2 * ε)) (1 / 2) := by
    have hcomp : ∀ t : ℝ, p.2 - ε + t * (2 * ε) = p.2 →
        HasDerivAt (fun s => f (p.1, p.2 - ε + s * (2 * ε))) (dfy * (2 * ε)) t := by
      intro t ht
      have hline : HasDerivAt (fun s => p.2 - ε + s * (2 * ε)) (1 * (2 * ε)) t :=
        ((hasDerivAt_id t).mul_const (2 * ε)).const_add (p.2 - ε)
      have hd' : HasDerivAt (fun y => f (p.1, y)) dfy (p.2 - ε + t * (2 * ε)) := ht.symm ▸ hd
      have hc : HasDerivAt ((fun y => f (p.1, y)) ∘ (fun s => p.2 - ε + s * (2 * ε)))
          (dfy * (2 * ε)) t :=
        (hd'.comp t hline).congr_deriv (by ring)
      exact hc
    refine (hcomp (1 / 2) (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only; rw [hseg_eq s]
  exact mul_right_cancel₀ (by linarith) (h1'.unique h2)

lemma A2Sound.const {c : Ball48} {B : ℝ × ℝ → Prop} {k : ℝ}
    (hc : c.contains k) :
    A2Sound (A2.const c) B (fun _ => k) (fun _ => 0) (fun _ => 0) where
  dxOk  := rfl
  dyOk  := rfl
  val   := fun _ _ _ => hc
  dx    := fun _ _ => b0_contains
  dy    := fun _ _ => b0_contains
  cont  := fun _ _ _ => continuousOn_const
  deriv := fun p0 p1 _ t _ => by
    simpa using hasDerivAt_const t k

lemma A2Sound.varX {bx : Ball48} :
    A2Sound (A2.varX bx) (fun p => bx.contains p.1) Prod.fst (fun _ => 1) (fun _ => 0) where
  dxOk  := rfl
  dyOk  := rfl
  val   := fun _ p hp => hp
  dx    := fun _ _ => b1_contains
  dy    := fun _ _ => b0_contains
  cont  := fun p0 p1 _ => by
    dsimp [seg2]
    fun_prop
  deriv := fun p0 p1 _ t _ => by
    dsimp [seg2]
    have hd : HasDerivAt (fun s => p0.1 + s * (p1.1 - p0.1)) (0 + 1 * (p1.1 - p0.1)) t :=
      (hasDerivAt_const t p0.1).add ((hasDerivAt_id t).mul_const (p1.1 - p0.1))
    refine hd.congr_deriv (by ring)

lemma A2Sound.varY {by_ : Ball48} :
    A2Sound (A2.varY by_) (fun p => by_.contains p.2) Prod.snd (fun _ => 0) (fun _ => 1) where
  dxOk  := rfl
  dyOk  := rfl
  val   := fun _ p hp => hp
  dx    := fun _ _ => b0_contains
  dy    := fun _ _ => b1_contains
  cont  := fun p0 p1 _ => by
    dsimp [seg2]
    fun_prop
  deriv := fun p0 p1 _ t _ => by
    dsimp [seg2]
    have hd : HasDerivAt (fun s => p0.2 + s * (p1.2 - p0.2)) (0 + 1 * (p1.2 - p0.2)) t :=
      (hasDerivAt_const t p0.2).add ((hasDerivAt_id t).mul_const (p1.2 - p0.2))
    refine hd.congr_deriv (by ring)

lemma A2Sound.add {a b : A2} {B : ℝ × ℝ → Prop} {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy) (hb : A2Sound b B g gx gy)
    (hdx : (A2.add a b).dx.ok = true) (hdy : (A2.add a b).dy.ok = true) :
    A2Sound (A2.add a b) B (fun p => f p + g p) (fun p => fx p + gx p) (fun p => fy p + gy p) where
  dxOk := hdx
  dyOk := hdy
  val  := fun hv p hp =>
    have hvo := bAdd_ok hv
    bAdd_sound (ha.val hvo.1 p hp) (hb.val hvo.2 p hp) hv
  dx   := fun p hp => bAdd_sound (ha.dx p hp) (hb.dx p hp) hdx
  dy   := fun p hp => bAdd_sound (ha.dy p hp) (hb.dy p hp) hdy
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).add (hb.cont p0 p1 hseg)
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).add (hb.deriv p0 p1 hseg t ht)).congr_deriv (by ring)

lemma A2Sound.sub {a b : A2} {B : ℝ × ℝ → Prop} {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy) (hb : A2Sound b B g gx gy)
    (hdx : (A2.sub a b).dx.ok = true) (hdy : (A2.sub a b).dy.ok = true) :
    A2Sound (A2.sub a b) B (fun p => f p - g p) (fun p => fx p - gx p) (fun p => fy p - gy p) where
  dxOk := hdx
  dyOk := hdy
  val  := fun hv p hp =>
    have hvo := bSub_ok hv
    bSub_sound (ha.val hvo.1 p hp) (hb.val hvo.2 p hp) hv
  dx   := fun p hp => bSub_sound (ha.dx p hp) (hb.dx p hp) hdx
  dy   := fun p hp => bSub_sound (ha.dy p hp) (hb.dy p hp) hdy
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).sub (hb.cont p0 p1 hseg)
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).sub (hb.deriv p0 p1 hseg t ht)).congr_deriv (by ring)

lemma A2Sound.neg {a : A2} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy)
    (hdx : (A2.neg a).dx.ok = true) (hdy : (A2.neg a).dy.ok = true) :
    A2Sound (A2.neg a) B (fun p => -f p) (fun p => -fx p) (fun p => -fy p) where
  dxOk := hdx
  dyOk := hdy
  val  := fun hv p hp => bNeg_sound (ha.val (bNeg_ok hv) p hp) hv
  dx   := fun p hp => bNeg_sound (ha.dx p hp) hdx
  dy   := fun p hp => bNeg_sound (ha.dy p hp) hdy
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).neg
  deriv := fun p0 p1 hseg t ht =>
    (ha.deriv p0 p1 hseg t ht).neg.congr_deriv (by ring)

lemma A2Sound.addBall {a : A2} {c : Ball48} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A2Sound a B f fx fy) (hc : c.contains k) :
    A2Sound (A2.addBall a c) B (fun p => f p + k) fx fy where
  dxOk := ha.dxOk
  dyOk := ha.dyOk
  val  := fun hv p hp => bAdd_sound (ha.val (bAdd_ok hv).1 p hp) hc hv
  dx   := ha.dx
  dy   := ha.dy
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).add continuousOn_const
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).add (hasDerivAt_const t k)).congr_deriv (by ring)

lemma A2Sound.subBall {c : Ball48} {a : A2} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ} {k : ℝ}
    (hc : c.contains k) (ha : A2Sound a B f fx fy)
    (hdx : (A2.subBall c a).dx.ok = true) (hdy : (A2.subBall c a).dy.ok = true) :
    A2Sound (A2.subBall c a) B (fun p => k - f p) (fun p => -fx p) (fun p => -fy p) where
  dxOk := hdx
  dyOk := hdy
  val  := fun hv p hp => bSub_sound hc (ha.val (bSub_ok hv).2 p hp) hv
  dx   := fun p hp => bNeg_sound (ha.dx p hp) hdx
  dy   := fun p hp => bNeg_sound (ha.dy p hp) hdy
  cont := fun p0 p1 hseg => continuousOn_const.sub (ha.cont p0 p1 hseg)
  deriv := fun p0 p1 hseg t ht =>
    ((hasDerivAt_const t k).sub (ha.deriv p0 p1 hseg t ht)).congr_deriv (by ring)

lemma A2Sound.scaleBall {a : A2} {c : Ball48} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A2Sound a B f fx fy) (hc : c.contains k)
    (hdx : (A2.scaleBall a c).dx.ok = true) (hdy : (A2.scaleBall a c).dy.ok = true) :
    A2Sound (A2.scaleBall a c) B (fun p => f p * k) (fun p => fx p * k) (fun p => fy p * k) where
  dxOk := hdx
  dyOk := hdy
  val  := fun hv p hp => bMul_sound (ha.val (bMul_ok hv).1 p hp) hc hv
  dx   := fun p hp => bMul_sound (ha.dx p hp) hc hdx
  dy   := fun p hp => bMul_sound (ha.dy p hp) hc hdy
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).mul continuousOn_const
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).mul_const k).congr_deriv (by ring)

lemma A2Sound.mul {a b : A2} {B : ℝ × ℝ → Prop} {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy) (hb : A2Sound b B g gx gy)
    (hdx : (A2.mul a b).dx.ok = true) (hdy : (A2.mul a b).dy.ok = true) :
    A2Sound (A2.mul a b) B
      (fun p => f p * g p)
      (fun p => fx p * g p + f p * gx p)
      (fun p => fy p * g p + f p * gy p) := by
  have hdx' := bAdd_ok hdx
  have h1 := bMul_ok hdx'.1
  have h2 := bMul_ok hdx'.2
  have hdy' := bAdd_ok hdy
  refine {
    dxOk  := hdx
    dyOk  := hdy
    val   := fun hv p hp => bMul_sound (ha.val h2.1 p hp) (hb.val h1.2 p hp) hv
    dx    := fun p hp =>
      bAdd_sound
        (bMul_sound (ha.dx p hp) (hb.val h1.2 p hp) hdx'.1)
        (bMul_sound (ha.val h2.1 p hp) (hb.dx p hp) hdx'.2)
        hdx
    dy    := fun p hp =>
      bAdd_sound
        (bMul_sound (ha.dy p hp) (hb.val h1.2 p hp) hdy'.1)
        (bMul_sound (ha.val h2.1 p hp) (hb.dy p hp) hdy'.2)
        hdy
    cont  := fun p0 p1 hseg => (ha.cont p0 p1 hseg).mul (hb.cont p0 p1 hseg)
    deriv := fun p0 p1 hseg t ht =>
      ((ha.deriv p0 p1 hseg t ht).mul (hb.deriv p0 p1 hseg t ht)).congr_deriv (by ring)
  }

lemma A2Sound.sq {a : A2} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy)
    (hdx : (A2.sq a).dx.ok = true) (hdy : (A2.sq a).dy.ok = true) :
    A2Sound (A2.sq a) B
      (fun p => f p * f p)
      (fun p => 2 * f p * fx p)
      (fun p => 2 * f p * fy p) := by
  have hdx' := bMul_ok hdx
  have h2v := bMul_ok hdx'.1
  refine {
    dxOk  := hdx
    dyOk  := hdy
    val   := fun hv p hp => bSq_sound (ha.val h2v.2 p hp) hv
    dx    := fun p hp =>
      bMul_sound (bMul_sound b2_contains (ha.val h2v.2 p hp) hdx'.1) (ha.dx p hp) hdx
    dy    := fun p hp =>
      bMul_sound (bMul_sound b2_contains (ha.val h2v.2 p hp) hdx'.1) (ha.dy p hp) hdy
    cont  := fun p0 p1 hseg => (ha.cont p0 p1 hseg).mul (ha.cont p0 p1 hseg)
    deriv := fun p0 p1 hseg t ht =>
      ((ha.deriv p0 p1 hseg t ht).mul (ha.deriv p0 p1 hseg t ht)).congr_deriv (by ring)
  }

lemma A2Sound.inv {a : A2} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy)
    (hdx : (A2.inv a).dx.ok = true) (hdy : (A2.inv a).dy.ok = true) :
    A2Sound (A2.inv a) B
      (fun p => (f p)⁻¹)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fx p)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fy p) := by
  have hdx' := bMul_ok hdx
  have hinv := bSq_ok (bNeg_ok hdx'.1)
  have hav := bInv_ok hinv
  have hne : ∀ p, B p → f p ≠ 0 := fun p hp => (bInv_sound (ha.val hav p hp) hinv).1
  refine {
    dxOk  := hdx
    dyOk  := hdy
    val   := fun hv p hp => (bInv_sound (ha.val hav p hp) hv).2
    dx    := fun p hp =>
      have hiv := (bInv_sound (ha.val hav p hp) hinv).2
      bMul_sound (bNeg_sound (bSq_sound hiv (bNeg_ok hdx'.1)) hdx'.1) (ha.dx p hp) hdx
    dy    := fun p hp =>
      have hiv := (bInv_sound (ha.val hav p hp) hinv).2
      bMul_sound (bNeg_sound (bSq_sound hiv (bNeg_ok hdx'.1)) hdx'.1) (ha.dy p hp) hdy
    cont  := fun p0 p1 hseg =>
      (ha.cont p0 p1 hseg).inv₀ (fun s hs => hne _ (hseg s hs))
    deriv := fun p0 p1 hseg t ht => by
      have hqt := hseg t (Set.Ioo_subset_Icc_self ht)
      have hne_t := hne _ hqt
      refine ((ha.deriv p0 p1 hseg t ht).inv hne_t).congr_deriv ?_
      field_simp [hne_t]
      ring
  }

lemma A2Sound.div {a b : A2} {B : ℝ × ℝ → Prop} {f fx fy g gx gy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy) (hb : A2Sound b B g gx gy)
    (hdx : (A2.div a b).dx.ok = true) (hdy : (A2.div a b).dy.ok = true) :
    A2Sound (A2.div a b) B
      (fun p => f p / g p)
      (fun p => fx p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gx p))
      (fun p => fy p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gy p)) := by
  have hdx' := bAdd_ok hdx
  have h1 := bMul_ok hdx'.1
  have h2 := bMul_ok hdx'.2
  have hdy' := bAdd_ok hdy
  have h3 := bMul_ok hdy'.2
  have hib := A2Sound.inv hb h2.2 h3.2
  have hmul := A2Sound.mul ha hib hdx hdy
  exact hmul.congr (fun _ _ => div_eq_mul_inv _ _) (fun _ _ => rfl) (fun _ _ => rfl)

lemma A2Sound.sqrt {a : A2} {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    (ha : A2Sound a B f fx fy)
    (hdx : (A2.sqrt a).dx.ok = true) (hdy : (A2.sqrt a).dy.ok = true) :
    A2Sound (A2.sqrt a) B
      (fun p => Real.sqrt (f p))
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fx p)
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fy p) := by
  have hdx' := bMul_ok hdx
  have hinv := hdx'.1
  have h2s := bInv_ok hinv
  have hsv := (bMul_ok h2s).2
  have hav := bSqrt_ok hsv
  have hne : ∀ p, B p → f p ≠ 0 := by
    intro p hp
    have hs := bSqrt_sound (ha.val hav p hp) hsv
    have h2sc := bMul_sound b2_contains hs.2 h2s
    have h2ne := (bInv_sound h2sc hinv).1
    intro h0
    apply h2ne
    simp [h0]
  refine {
    dxOk  := hdx
    dyOk  := hdy
    val   := fun hv p hp => (bSqrt_sound (ha.val hav p hp) hv).2
    dx    := fun p hp =>
      have hs := (bSqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := bMul_sound b2_contains hs h2s
      bMul_sound (bInv_sound h2sc hinv).2 (ha.dx p hp) hdx
    dy    := fun p hp =>
      have hs := (bSqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := bMul_sound b2_contains hs h2s
      bMul_sound (bInv_sound h2sc hinv).2 (ha.dy p hp) hdy
    cont  := fun p0 p1 hseg => (ha.cont p0 p1 hseg).sqrt
    deriv := fun p0 p1 hseg t ht => by
      have hqt := hseg t (Set.Ioo_subset_Icc_self ht)
      have hne_t := hne _ hqt
      refine ((Real.hasDerivAt_sqrt hne_t).comp t (ha.deriv p0 p1 hseg t ht)).congr_deriv ?_
      ring
  }

/-- Mean-value theorem soundness for `mvf2` over any segment-closed domain `B ⊆ ℝ × ℝ`. -/
theorem mvf2_sound
    {valC dxRad dyRad : Ball48} {valAd : A2}
    {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    {xc yc rx ry : ℝ}
    (had : A2Sound valAd B f fx fy)
    (hmvf : mvf2 valC valAd dxRad dyRad = true)
    (hC : valC.contains (f (xc, yc)))
    (hrx : dxRad.contains rx)
    (hry : dyRad.contains ry)
    (hB_seg : ∀ p, B p → ∀ t ∈ Set.Icc (0 : ℝ) 1, B (seg2 (xc, yc) p t))
    (hdist : ∀ p, B p → |p.1 - xc| ≤ rx ∧ |p.2 - yc| ≤ ry)
    (habsX : dxRad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, B p → 0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : dyRad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, B p → 0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ p, B p → 0 < f p := by
  unfold mvf2 at hmvf
  cases hposC : bIsPos valC
  · simp [hposC] at hmvf
  · simp only [hposC] at hmvf
    set errX := bMul (bAbs valAd.dx) dxRad
    set errY := bMul (bAbs valAd.dy) dyRad
    set err := bAdd errX errY
    have hsub_ok : (bSub valC err).ok = true := bIsPos_ok hmvf
    have herr_ok : err.ok = true := (bSub_ok hsub_ok).2
    have herrXY_ok := bAdd_ok herr_ok
    have herrX_abs_ok : (bAbs valAd.dx).ok = true := (bMul_ok herrXY_ok.1).1
    have herrY_abs_ok : (bAbs valAd.dy).ok = true := (bMul_ok herrXY_ok.2).1
    intro p hp
    have hcont := had.cont (xc, yc) p (hB_seg p hp)
    have hderiv := had.deriv (xc, yc) p (hB_seg p hp)
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s => f (seg2 (xc, yc) p s))
      (fun s => fx (seg2 (xc, yc) p s) * (p.1 - xc) + fy (seg2 (xc, yc) p s) * (p.2 - yc))
      (by norm_num : (0 : ℝ) < 1) hcont hderiv
    have hseg0 : seg2 (xc, yc) p 0 = (xc, yc) := by ext <;> simp [seg2]
    have hseg1 : seg2 (xc, yc) p 1 = p := by ext <;> simp [seg2]
    rw [hseg0, hseg1, sub_zero, div_one] at hslope
    set q := seg2 (xc, yc) p t
    have hBq : B q := hB_seg p hp t (Set.Ioo_subset_Icc_self ht)
    have hdx_dist := (hdist p hp).1
    have hdy_dist := (hdist p hp).2
    have hbx : ∃ ex : ℝ, |fx q * (p.1 - xc)| ≤ ex ∧ errX.contains ex := by
      rcases habsX with rfl | hrad | hfx_off
      · have hrx0 : rx = 0 := b0_contains_iff.mp hrx
        have hpx : p.1 - xc = 0 := by have := abs_le.mp hdx_dist; linarith
        have hcc := contains_centerVal (had.dx q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dx)) herrX_abs_ok
        refine ⟨0, by simp [hpx], ?_⟩
        simpa [hrx0] using bMul_sound habs_c hrx herrXY_ok.1
      · have habs_c := bAbs_sound (had.dx q hBq) (Or.inl hrad) herrX_abs_ok
        refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
      · have habs_c := bAbs_sound (had.dx q hBq) (Or.inr (hfx_off q hBq)) herrX_abs_ok
        refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
    have hby : ∃ ey : ℝ, |fy q * (p.2 - yc)| ≤ ey ∧ errY.contains ey := by
      rcases habsY with rfl | hrad | hfy_off
      · have hry0 : ry = 0 := b0_contains_iff.mp hry
        have hpy : p.2 - yc = 0 := by have := abs_le.mp hdy_dist; linarith
        have hcc := contains_centerVal (had.dy q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dy)) herrY_abs_ok
        refine ⟨0, by simp [hpy], ?_⟩
        simpa [hry0] using bMul_sound habs_c hry herrXY_ok.2
      · have habs_c := bAbs_sound (had.dy q hBq) (Or.inl hrad) herrY_abs_ok
        refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
      · have habs_c := bAbs_sound (had.dy q hBq) (Or.inr (hfy_off q hBq)) herrY_abs_ok
        refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
    obtain ⟨ex, hex_le, hex_c⟩ := hbx
    obtain ⟨ey, hey_le, hey_c⟩ := hby
    have herr_c := bAdd_sound hex_c hey_c herr_ok
    have hsub_c := bSub_sound hC herr_c hsub_ok
    have hpos_val := bIsPos_sound hmvf hsub_c
    have hx1 := (abs_le.mp hex_le).1
    have hy1 := (abs_le.mp hey_le).1
    linarith

/-- Box-specialized MVT soundness for `mvf2` over `bx × by_`. -/
theorem mvf2_box_sound
    {bx by_ valC : Ball48} {valAd : A2}
    {f fx fy : ℝ × ℝ → ℝ}
    (had : A2Sound valAd (fun p => bx.contains p.1 ∧ by_.contains p.2) f fx fy)
    (hmvf : mvf2 valC valAd (bRad bx.rad) (bRad by_.rad) = true)
    (hC : valC.contains (f (bx.centerVal, by_.centerVal)))
    (habsX : bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2 → 0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2 → 0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ x y : ℝ, bx.contains x → by_.contains y → 0 < f (x, y) := by
  intro x y hx hy
  refine mvf2_sound had hmvf hC (bRad_contains bx) (bRad_contains by_)
    (fun p hp t ht => ⟨box1D_seg hp.1 t ht, box1D_seg hp.2 t ht⟩)
    (fun p hp => ⟨contains_center_dist hp.1, contains_center_dist hp.2⟩)
    (by rcases habsX with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp => h p hp.1 hp.2))
    (by rcases habsY with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp => h p hp.1 hp.2))
    (x, y) ⟨hx, hy⟩

/-- Mean-value theorem soundness for `mvf2` over `B`, requiring derivative bounds only on segment-interior points. -/
theorem mvf2_sound_interior
    {valC dxRad dyRad : Ball48} {valAd : A2}
    {B : ℝ × ℝ → Prop} {f fx fy : ℝ × ℝ → ℝ}
    {xc yc rx ry : ℝ}
    (had : A2Sound valAd B f fx fy)
    (hmvf : mvf2 valC valAd dxRad dyRad = true)
    (hC : valC.contains (f (xc, yc)))
    (hrx : dxRad.contains rx)
    (hry : dyRad.contains ry)
    (hB_seg : ∀ p, B p → ∀ t ∈ Set.Icc (0 : ℝ) 1, B (seg2 (xc, yc) p t))
    (hdist : ∀ p, B p → |p.1 - xc| ≤ rx ∧ |p.2 - yc| ≤ ry)
    (habsX : dxRad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, B p → |p.1 - xc| < rx → 0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : dyRad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, B p → |p.2 - yc| < ry → 0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ p, B p → 0 < f p := by
  unfold mvf2 at hmvf
  cases hposC : bIsPos valC
  · simp [hposC] at hmvf
  · simp only [hposC] at hmvf
    set errX := bMul (bAbs valAd.dx) dxRad
    set errY := bMul (bAbs valAd.dy) dyRad
    set err := bAdd errX errY
    have hsub_ok : (bSub valC err).ok = true := bIsPos_ok hmvf
    have herr_ok : err.ok = true := (bSub_ok hsub_ok).2
    have herrXY_ok := bAdd_ok herr_ok
    have herrX_abs_ok : (bAbs valAd.dx).ok = true := (bMul_ok herrXY_ok.1).1
    have herrY_abs_ok : (bAbs valAd.dy).ok = true := (bMul_ok herrXY_ok.2).1
    intro p hp
    have hcont := had.cont (xc, yc) p (hB_seg p hp)
    have hderiv := had.deriv (xc, yc) p (hB_seg p hp)
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s => f (seg2 (xc, yc) p s))
      (fun s => fx (seg2 (xc, yc) p s) * (p.1 - xc) + fy (seg2 (xc, yc) p s) * (p.2 - yc))
      (by norm_num : (0 : ℝ) < 1) hcont hderiv
    have hseg0 : seg2 (xc, yc) p 0 = (xc, yc) := by ext <;> simp [seg2]
    have hseg1 : seg2 (xc, yc) p 1 = p := by ext <;> simp [seg2]
    rw [hseg0, hseg1, sub_zero, div_one] at hslope
    set q := seg2 (xc, yc) p t
    have hBq : B q := hB_seg p hp t (Set.Ioo_subset_Icc_self ht)
    have hdx_dist := (hdist p hp).1
    have hdy_dist := (hdist p hp).2
    have hbx : ∃ ex : ℝ, |fx q * (p.1 - xc)| ≤ ex ∧ errX.contains ex := by
      rcases habsX with rfl | hrad | hfx_off
      · have hrx0 : rx = 0 := b0_contains_iff.mp hrx
        have hpx : p.1 - xc = 0 := by have := abs_le.mp hdx_dist; linarith
        have hcc := contains_centerVal (had.dx q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dx)) herrX_abs_ok
        refine ⟨0, by simp [hpx], ?_⟩
        simpa [hrx0] using bMul_sound habs_c hrx herrXY_ok.1
      · have habs_c := bAbs_sound (had.dx q hBq) (Or.inl hrad) herrX_abs_ok
        refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
      · by_cases hrx0 : rx = 0
        · have hpx : p.1 - xc = 0 := by have := abs_le.mp hdx_dist; linarith
          have hcc := contains_centerVal (had.dx q hBq)
          have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dx)) herrX_abs_ok
          refine ⟨0, by simp [hpx], ?_⟩
          simpa [hrx0] using bMul_sound habs_c hrx herrXY_ok.1
        · have hrx_pos : 0 < rx := lt_of_le_of_ne (le_trans (abs_nonneg _) hdx_dist) (Ne.symm hrx0)
          have hq_lt : |q.1 - xc| < rx := by
            have hq_eq : q.1 - xc = t * (p.1 - xc) := by simp [q, seg2]
            rw [hq_eq, abs_mul, abs_of_pos ht.1]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdx_dist ht.1.le) (by nlinarith [ht.2])
          have habs_c := bAbs_sound (had.dx q hBq) (Or.inr (hfx_off q hBq hq_lt)) herrX_abs_ok
          refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
    have hby : ∃ ey : ℝ, |fy q * (p.2 - yc)| ≤ ey ∧ errY.contains ey := by
      rcases habsY with rfl | hrad | hfy_off
      · have hry0 : ry = 0 := b0_contains_iff.mp hry
        have hpy : p.2 - yc = 0 := by have := abs_le.mp hdy_dist; linarith
        have hcc := contains_centerVal (had.dy q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dy)) herrY_abs_ok
        refine ⟨0, by simp [hpy], ?_⟩
        simpa [hry0] using bMul_sound habs_c hry herrXY_ok.2
      · have habs_c := bAbs_sound (had.dy q hBq) (Or.inl hrad) herrY_abs_ok
        refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
      · by_cases hry0 : ry = 0
        · have hpy : p.2 - yc = 0 := by have := abs_le.mp hdy_dist; linarith
          have hcc := contains_centerVal (had.dy q hBq)
          have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dy)) herrY_abs_ok
          refine ⟨0, by simp [hpy], ?_⟩
          simpa [hry0] using bMul_sound habs_c hry herrXY_ok.2
        · have hry_pos : 0 < ry := lt_of_le_of_ne (le_trans (abs_nonneg _) hdy_dist) (Ne.symm hry0)
          have hq_lt : |q.2 - yc| < ry := by
            have hq_eq : q.2 - yc = t * (p.2 - yc) := by simp [q, seg2]
            rw [hq_eq, abs_mul, abs_of_pos ht.1]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdy_dist ht.1.le) (by nlinarith [ht.2])
          have habs_c := bAbs_sound (had.dy q hBq) (Or.inr (hfy_off q hBq hq_lt)) herrY_abs_ok
          refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
    obtain ⟨ex, hex_le, hex_c⟩ := hbx
    obtain ⟨ey, hey_le, hey_c⟩ := hby
    have herr_c := bAdd_sound hex_c hey_c herr_ok
    have hsub_c := bSub_sound hC herr_c hsub_ok
    have hpos_val := bIsPos_sound hmvf hsub_c
    have hx1 := (abs_le.mp hex_le).1
    have hy1 := (abs_le.mp hey_le).1
    linarith

/-- Box-specialized interior MVT soundness for `mvf2` over `bx × by_`. -/
theorem mvf2_box_sound_interior
    {bx by_ valC : Ball48} {valAd : A2}
    {f fx fy : ℝ × ℝ → ℝ}
    (had : A2Sound valAd (fun p => bx.contains p.1 ∧ by_.contains p.2) f fx fy)
    (hmvf : mvf2 valC valAd (bRad bx.rad) (bRad by_.rad) = true)
    (hC : valC.contains (f (bx.centerVal, by_.centerVal)))
    (habsX : bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2 →
        |p.1 - bx.centerVal| < bx.radVal →
        0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2 →
        |p.2 - by_.centerVal| < by_.radVal →
        0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ x y : ℝ, bx.contains x → by_.contains y → 0 < f (x, y) := by
  intro x y hx hy
  refine mvf2_sound_interior had hmvf hC (bRad_contains bx) (bRad_contains by_)
    (fun p hp t ht => ⟨box1D_seg hp.1 t ht, box1D_seg hp.2 t ht⟩)
    (fun p hp => ⟨contains_center_dist hp.1, contains_center_dist hp.2⟩)
    (by rcases habsX with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp hlt => h p hp.1 hp.2 hlt))
    (by rcases habsY with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp hlt => h p hp.1 hp.2 hlt))
    (x, y) ⟨hx, hy⟩

end A2Section

/-! ### 3. 3D Forward-Mode AD (`A3Sound` and `mvf3` Soundness) -/

section A3Section

/-- Linear segment parameterization in `ℝ × ℝ × ℝ`. -/
def seg3 (p0 p1 : ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (p0.1 + s * (p1.1 - p0.1), p0.2.1 + s * (p1.2.1 - p0.2.1), p0.2.2 + s * (p1.2.2 - p0.2.2))

/-- Soundness invariant for a 3D forward-mode AD value `a : A3` over domain `B ⊆ ℝ × ℝ × ℝ`. -/
structure A3Sound (a : A3) (B : ℝ × ℝ × ℝ → Prop) (f fx fy fz : ℝ × ℝ × ℝ → ℝ) : Prop where
  dxOk  : a.dx.ok = true
  dyOk  : a.dy.ok = true
  dzOk  : a.dz.ok = true
  val   : a.v.ok = true → ∀ p, B p → a.v.contains (f p)
  dx    : ∀ p, B p → a.dx.contains (fx p)
  dy    : ∀ p, B p → a.dy.contains (fy p)
  dz    : ∀ p, B p → a.dz.contains (fz p)
  cont  : ∀ p0 p1 : ℝ × ℝ × ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg3 p0 p1 s)) →
    ContinuousOn (fun s => f (seg3 p0 p1 s)) (Set.Icc 0 1)
  deriv : ∀ p0 p1 : ℝ × ℝ × ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg3 p0 p1 s)) →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => f (seg3 p0 p1 s))
        (fx (seg3 p0 p1 t) * (p1.1 - p0.1) +
         fy (seg3 p0 p1 t) * (p1.2.1 - p0.2.1) +
         fz (seg3 p0 p1 t) * (p1.2.2 - p0.2.2)) t

lemma A3Sound.mono {a : A3} {B B' : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B' f fx fy fz) (hsub : ∀ p, B p → B' p) :
    A3Sound a B f fx fy fz where
  dxOk  := ha.dxOk
  dyOk  := ha.dyOk
  dzOk  := ha.dzOk
  val   := fun hv p hp => ha.val hv p (hsub p hp)
  dx    := fun p hp => ha.dx p (hsub p hp)
  dy    := fun p hp => ha.dy p (hsub p hp)
  dz    := fun p hp => ha.dz p (hsub p hp)
  cont  := fun p0 p1 hseg => ha.cont p0 p1 (fun s hs => hsub _ (hseg s hs))
  deriv := fun p0 p1 hseg t ht => ha.deriv p0 p1 (fun s hs => hsub _ (hseg s hs)) t ht

lemma A3Sound.congr {a : A3} {B : ℝ × ℝ × ℝ → Prop}
    {f f' fx fx' fy fy' fz fz' : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz)
    (hf : ∀ p, B p → f p = f' p)
    (hfx : ∀ p, B p → fx p = fx' p)
    (hfy : ∀ p, B p → fy p = fy' p)
    (hfz : ∀ p, B p → fz p = fz' p) :
    A3Sound a B f' fx' fy' fz' where
  dxOk := ha.dxOk
  dyOk := ha.dyOk
  dzOk := ha.dzOk
  val  := fun hv p hp => hf p hp ▸ ha.val hv p hp
  dx   := fun p hp => hfx p hp ▸ ha.dx p hp
  dy   := fun p hp => hfy p hp ▸ ha.dy p hp
  dz   := fun p hp => hfz p hp ▸ ha.dz p hp
  cont := fun p0 p1 hseg =>
    (ha.cont p0 p1 hseg).congr (fun s hs => (hf _ (hseg s hs)).symm)
  deriv := fun p0 p1 hseg t ht => by
    have hd := ha.deriv p0 p1 hseg t ht
    have hEv : (fun s => f' (seg3 p0 p1 s)) =ᶠ[nhds t] (fun s => f (seg3 p0 p1 s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hf _ (hseg s (Set.Ioo_subset_Icc_self hs))).symm
    have hq := hseg t (Set.Ioo_subset_Icc_self ht)
    refine (hd.congr_of_eventuallyEq hEv).congr_deriv ?_
    rw [hfx _ hq, hfy _ hq, hfz _ hq]

lemma A3Sound.fx_eq_of_hasDerivAt {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) {p : ℝ × ℝ × ℝ} {dfx ε : ℝ}
    (hε : 0 < ε) (hB : ∀ x : ℝ, |x - p.1| ≤ ε → B (x, p.2.1, p.2.2))
    (hd : HasDerivAt (fun x => f (x, p.2.1, p.2.2)) dfx p.1) :
    fx p = dfx := by
  let p0 : ℝ × ℝ × ℝ := (p.1 - ε, p.2.1, p.2.2)
  let p1 : ℝ × ℝ × ℝ := (p.1 + ε, p.2.1, p.2.2)
  have hseg_eq : ∀ s : ℝ, seg3 p0 p1 s = (p.1 - ε + s * (2 * ε), p.2.1, p.2.2) := fun s =>
    Prod.ext (by dsimp only [seg3, p0, p1]; ring)
      (Prod.ext (by dsimp only [seg3, p0, p1]; ring) (by dsimp only [seg3, p0, p1]; ring))
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg3 p0 p1 s) := fun s hs => by
    rw [hseg_eq s]
    apply hB
    rw [show p.1 - ε + s * (2 * ε) - p.1 = (2 * s - 1) * ε by ring, abs_mul, abs_of_pos hε]
    have h1 : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith
  have h1 := ha.deriv p0 p1 hseg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hseg_half : seg3 p0 p1 (1 / 2) = p := by
    rw [hseg_eq]
    exact Prod.ext (by ring) (Prod.ext rfl rfl)
  rw [hseg_half] at h1
  have h1' : HasDerivAt (fun s => f (seg3 p0 p1 s)) (fx p * (2 * ε)) (1 / 2) :=
    h1.congr_deriv (by dsimp only [p0, p1]; ring)
  have h2 : HasDerivAt (fun s => f (seg3 p0 p1 s)) (dfx * (2 * ε)) (1 / 2) := by
    have hcomp : ∀ t : ℝ, p.1 - ε + t * (2 * ε) = p.1 →
        HasDerivAt (fun s => f (p.1 - ε + s * (2 * ε), p.2.1, p.2.2)) (dfx * (2 * ε)) t := by
      intro t ht
      have hline : HasDerivAt (fun s => p.1 - ε + s * (2 * ε)) (1 * (2 * ε)) t :=
        ((hasDerivAt_id t).mul_const (2 * ε)).const_add (p.1 - ε)
      have hd' : HasDerivAt (fun x => f (x, p.2.1, p.2.2)) dfx (p.1 - ε + t * (2 * ε)) := ht.symm ▸ hd
      have hc : HasDerivAt ((fun x => f (x, p.2.1, p.2.2)) ∘ (fun s => p.1 - ε + s * (2 * ε)))
          (dfx * (2 * ε)) t :=
        (hd'.comp t hline).congr_deriv (by ring)
      exact hc
    refine (hcomp (1 / 2) (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only; rw [hseg_eq s]
  exact mul_right_cancel₀ (by linarith) (h1'.unique h2)

lemma A3Sound.fy_eq_of_hasDerivAt {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) {p : ℝ × ℝ × ℝ} {dfy ε : ℝ}
    (hε : 0 < ε) (hB : ∀ y : ℝ, |y - p.2.1| ≤ ε → B (p.1, y, p.2.2))
    (hd : HasDerivAt (fun y => f (p.1, y, p.2.2)) dfy p.2.1) :
    fy p = dfy := by
  let p0 : ℝ × ℝ × ℝ := (p.1, p.2.1 - ε, p.2.2)
  let p1 : ℝ × ℝ × ℝ := (p.1, p.2.1 + ε, p.2.2)
  have hseg_eq : ∀ s : ℝ, seg3 p0 p1 s = (p.1, p.2.1 - ε + s * (2 * ε), p.2.2) := fun s =>
    Prod.ext (by dsimp only [seg3, p0, p1]; ring)
      (Prod.ext (by dsimp only [seg3, p0, p1]; ring) (by dsimp only [seg3, p0, p1]; ring))
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg3 p0 p1 s) := fun s hs => by
    rw [hseg_eq s]
    apply hB
    rw [show p.2.1 - ε + s * (2 * ε) - p.2.1 = (2 * s - 1) * ε by ring, abs_mul, abs_of_pos hε]
    have h1 : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith
  have h1 := ha.deriv p0 p1 hseg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hseg_half : seg3 p0 p1 (1 / 2) = p := by
    rw [hseg_eq]
    exact Prod.ext rfl (Prod.ext (by ring) rfl)
  rw [hseg_half] at h1
  have h1' : HasDerivAt (fun s => f (seg3 p0 p1 s)) (fy p * (2 * ε)) (1 / 2) :=
    h1.congr_deriv (by dsimp only [p0, p1]; ring)
  have h2 : HasDerivAt (fun s => f (seg3 p0 p1 s)) (dfy * (2 * ε)) (1 / 2) := by
    have hcomp : ∀ t : ℝ, p.2.1 - ε + t * (2 * ε) = p.2.1 →
        HasDerivAt (fun s => f (p.1, p.2.1 - ε + s * (2 * ε), p.2.2)) (dfy * (2 * ε)) t := by
      intro t ht
      have hline : HasDerivAt (fun s => p.2.1 - ε + s * (2 * ε)) (1 * (2 * ε)) t :=
        ((hasDerivAt_id t).mul_const (2 * ε)).const_add (p.2.1 - ε)
      have hd' : HasDerivAt (fun y => f (p.1, y, p.2.2)) dfy (p.2.1 - ε + t * (2 * ε)) := ht.symm ▸ hd
      have hc : HasDerivAt ((fun y => f (p.1, y, p.2.2)) ∘ (fun s => p.2.1 - ε + s * (2 * ε)))
          (dfy * (2 * ε)) t :=
        (hd'.comp t hline).congr_deriv (by ring)
      exact hc
    refine (hcomp (1 / 2) (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only; rw [hseg_eq s]
  exact mul_right_cancel₀ (by linarith) (h1'.unique h2)

lemma A3Sound.fz_eq_of_hasDerivAt {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) {p : ℝ × ℝ × ℝ} {dfz ε : ℝ}
    (hε : 0 < ε) (hB : ∀ z : ℝ, |z - p.2.2| ≤ ε → B (p.1, p.2.1, z))
    (hd : HasDerivAt (fun z => f (p.1, p.2.1, z)) dfz p.2.2) :
    fz p = dfz := by
  let p0 : ℝ × ℝ × ℝ := (p.1, p.2.1, p.2.2 - ε)
  let p1 : ℝ × ℝ × ℝ := (p.1, p.2.1, p.2.2 + ε)
  have hseg_eq : ∀ s : ℝ, seg3 p0 p1 s = (p.1, p.2.1, p.2.2 - ε + s * (2 * ε)) := fun s =>
    Prod.ext (by dsimp only [seg3, p0, p1]; ring)
      (Prod.ext (by dsimp only [seg3, p0, p1]; ring) (by dsimp only [seg3, p0, p1]; ring))
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, B (seg3 p0 p1 s) := fun s hs => by
    rw [hseg_eq s]
    apply hB
    rw [show p.2.2 - ε + s * (2 * ε) - p.2.2 = (2 * s - 1) * ε by ring, abs_mul, abs_of_pos hε]
    have h1 : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith
  have h1 := ha.deriv p0 p1 hseg (1 / 2) ⟨by norm_num, by norm_num⟩
  have hseg_half : seg3 p0 p1 (1 / 2) = p := by
    rw [hseg_eq]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  rw [hseg_half] at h1
  have h1' : HasDerivAt (fun s => f (seg3 p0 p1 s)) (fz p * (2 * ε)) (1 / 2) :=
    h1.congr_deriv (by dsimp only [p0, p1]; ring)
  have h2 : HasDerivAt (fun s => f (seg3 p0 p1 s)) (dfz * (2 * ε)) (1 / 2) := by
    have hcomp : ∀ t : ℝ, p.2.2 - ε + t * (2 * ε) = p.2.2 →
        HasDerivAt (fun s => f (p.1, p.2.1, p.2.2 - ε + s * (2 * ε))) (dfz * (2 * ε)) t := by
      intro t ht
      have hline : HasDerivAt (fun s => p.2.2 - ε + s * (2 * ε)) (1 * (2 * ε)) t :=
        ((hasDerivAt_id t).mul_const (2 * ε)).const_add (p.2.2 - ε)
      have hd' : HasDerivAt (fun z => f (p.1, p.2.1, z)) dfz (p.2.2 - ε + t * (2 * ε)) := ht.symm ▸ hd
      have hc : HasDerivAt ((fun z => f (p.1, p.2.1, z)) ∘ (fun s => p.2.2 - ε + s * (2 * ε)))
          (dfz * (2 * ε)) t :=
        (hd'.comp t hline).congr_deriv (by ring)
      exact hc
    refine (hcomp (1 / 2) (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only; rw [hseg_eq s]
  exact mul_right_cancel₀ (by linarith) (h1'.unique h2)

lemma A3Sound.const {c : Ball48} {B : ℝ × ℝ × ℝ → Prop} {k : ℝ}
    (hc : c.contains k) :
    A3Sound (A3.const c) B (fun _ => k) (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  dxOk  := rfl
  dyOk  := rfl
  dzOk  := rfl
  val   := fun _ _ _ => hc
  dx    := fun _ _ => b0_contains
  dy    := fun _ _ => b0_contains
  dz    := fun _ _ => b0_contains
  cont  := fun _ _ _ => continuousOn_const
  deriv := fun _ _ _ t _ => by simpa using hasDerivAt_const t k

lemma A3Sound.varX {bx : Ball48} :
    A3Sound (A3.varX bx) (fun p => bx.contains p.1)
      (fun p => p.1) (fun _ => 1) (fun _ => 0) (fun _ => 0) where
  dxOk  := rfl
  dyOk  := rfl
  dzOk  := rfl
  val   := fun _ p hp => hp
  dx    := fun _ _ => b1_contains
  dy    := fun _ _ => b0_contains
  dz    := fun _ _ => b0_contains
  cont  := fun _ _ _ => by dsimp [seg3]; fun_prop
  deriv := fun p0 p1 _ t _ => by
    dsimp [seg3]
    exact ((hasDerivAt_const t p0.1).add ((hasDerivAt_id t).mul_const (p1.1 - p0.1))).congr_deriv
      (by ring)

lemma A3Sound.varY {by_ : Ball48} :
    A3Sound (A3.varY by_) (fun p => by_.contains p.2.1)
      (fun p => p.2.1) (fun _ => 0) (fun _ => 1) (fun _ => 0) where
  dxOk  := rfl
  dyOk  := rfl
  dzOk  := rfl
  val   := fun _ p hp => hp
  dx    := fun _ _ => b0_contains
  dy    := fun _ _ => b1_contains
  dz    := fun _ _ => b0_contains
  cont  := fun _ _ _ => by dsimp [seg3]; fun_prop
  deriv := fun p0 p1 _ t _ => by
    dsimp [seg3]
    exact ((hasDerivAt_const t p0.2.1).add ((hasDerivAt_id t).mul_const (p1.2.1 - p0.2.1))).congr_deriv
      (by ring)

lemma A3Sound.varZ {bz : Ball48} :
    A3Sound (A3.varZ bz) (fun p => bz.contains p.2.2)
      (fun p => p.2.2) (fun _ => 0) (fun _ => 0) (fun _ => 1) where
  dxOk  := rfl
  dyOk  := rfl
  dzOk  := rfl
  val   := fun _ p hp => hp
  dx    := fun _ _ => b0_contains
  dy    := fun _ _ => b0_contains
  dz    := fun _ _ => b1_contains
  cont  := fun _ _ _ => by dsimp [seg3]; fun_prop
  deriv := fun p0 p1 _ t _ => by
    dsimp [seg3]
    exact ((hasDerivAt_const t p0.2.2).add ((hasDerivAt_id t).mul_const (p1.2.2 - p0.2.2))).congr_deriv
      (by ring)

lemma A3Sound.add {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) (hb : A3Sound b B g gx gy gz)
    (hdx : (A3.add a b).dx.ok = true) (hdy : (A3.add a b).dy.ok = true)
    (hdz : (A3.add a b).dz.ok = true) :
    A3Sound (A3.add a b) B
      (fun p => f p + g p) (fun p => fx p + gx p) (fun p => fy p + gy p) (fun p => fz p + gz p) where
  dxOk := hdx
  dyOk := hdy
  dzOk := hdz
  val  := fun hv p hp =>
    have hvo := bAdd_ok hv
    bAdd_sound (ha.val hvo.1 p hp) (hb.val hvo.2 p hp) hv
  dx   := fun p hp => bAdd_sound (ha.dx p hp) (hb.dx p hp) hdx
  dy   := fun p hp => bAdd_sound (ha.dy p hp) (hb.dy p hp) hdy
  dz   := fun p hp => bAdd_sound (ha.dz p hp) (hb.dz p hp) hdz
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).add (hb.cont p0 p1 hseg)
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).add (hb.deriv p0 p1 hseg t ht)).congr_deriv (by ring)

lemma A3Sound.sub {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) (hb : A3Sound b B g gx gy gz)
    (hdx : (A3.sub a b).dx.ok = true) (hdy : (A3.sub a b).dy.ok = true)
    (hdz : (A3.sub a b).dz.ok = true) :
    A3Sound (A3.sub a b) B
      (fun p => f p - g p) (fun p => fx p - gx p) (fun p => fy p - gy p) (fun p => fz p - gz p) where
  dxOk := hdx
  dyOk := hdy
  dzOk := hdz
  val  := fun hv p hp =>
    have hvo := bSub_ok hv
    bSub_sound (ha.val hvo.1 p hp) (hb.val hvo.2 p hp) hv
  dx   := fun p hp => bSub_sound (ha.dx p hp) (hb.dx p hp) hdx
  dy   := fun p hp => bSub_sound (ha.dy p hp) (hb.dy p hp) hdy
  dz   := fun p hp => bSub_sound (ha.dz p hp) (hb.dz p hp) hdz
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).sub (hb.cont p0 p1 hseg)
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).sub (hb.deriv p0 p1 hseg t ht)).congr_deriv (by ring)

lemma A3Sound.neg {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz)
    (hdx : (A3.neg a).dx.ok = true) (hdy : (A3.neg a).dy.ok = true)
    (hdz : (A3.neg a).dz.ok = true) :
    A3Sound (A3.neg a) B
      (fun p => -f p) (fun p => -fx p) (fun p => -fy p) (fun p => -fz p) where
  dxOk := hdx
  dyOk := hdy
  dzOk := hdz
  val  := fun hv p hp => bNeg_sound (ha.val (bNeg_ok hv) p hp) hv
  dx   := fun p hp => bNeg_sound (ha.dx p hp) hdx
  dy   := fun p hp => bNeg_sound (ha.dy p hp) hdy
  dz   := fun p hp => bNeg_sound (ha.dz p hp) hdz
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).neg
  deriv := fun p0 p1 hseg t ht =>
    (ha.deriv p0 p1 hseg t ht).neg.congr_deriv (by ring)

lemma A3Sound.addBall {a : A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {f fx fy fz : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A3Sound a B f fx fy fz) (hc : c.contains k) :
    A3Sound (A3.addBall a c) B (fun p => f p + k) fx fy fz where
  dxOk := ha.dxOk
  dyOk := ha.dyOk
  dzOk := ha.dzOk
  val  := fun hv p hp => bAdd_sound (ha.val (bAdd_ok hv).1 p hp) hc hv
  dx   := ha.dx
  dy   := ha.dy
  dz   := ha.dz
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).add continuousOn_const
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).add (hasDerivAt_const t k)).congr_deriv (by ring)

lemma A3Sound.subBall {c : Ball48} {a : A3} {B : ℝ × ℝ × ℝ → Prop}
    {f fx fy fz : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (hc : c.contains k) (ha : A3Sound a B f fx fy fz)
    (hdx : (A3.subBall c a).dx.ok = true) (hdy : (A3.subBall c a).dy.ok = true)
    (hdz : (A3.subBall c a).dz.ok = true) :
    A3Sound (A3.subBall c a) B (fun p => k - f p) (fun p => -fx p) (fun p => -fy p) (fun p => -fz p) where
  dxOk := hdx
  dyOk := hdy
  dzOk := hdz
  val  := fun hv p hp => bSub_sound hc (ha.val (bSub_ok hv).2 p hp) hv
  dx   := fun p hp => bNeg_sound (ha.dx p hp) hdx
  dy   := fun p hp => bNeg_sound (ha.dy p hp) hdy
  dz   := fun p hp => bNeg_sound (ha.dz p hp) hdz
  cont := fun p0 p1 hseg => continuousOn_const.sub (ha.cont p0 p1 hseg)
  deriv := fun p0 p1 hseg t ht =>
    ((hasDerivAt_const t k).sub (ha.deriv p0 p1 hseg t ht)).congr_deriv (by ring)

lemma A3Sound.scaleBall {a : A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {f fx fy fz : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A3Sound a B f fx fy fz) (hc : c.contains k)
    (hdx : (A3.scaleBall a c).dx.ok = true) (hdy : (A3.scaleBall a c).dy.ok = true)
    (hdz : (A3.scaleBall a c).dz.ok = true) :
    A3Sound (A3.scaleBall a c) B
      (fun p => f p * k) (fun p => fx p * k) (fun p => fy p * k) (fun p => fz p * k) where
  dxOk := hdx
  dyOk := hdy
  dzOk := hdz
  val  := fun hv p hp => bMul_sound (ha.val (bMul_ok hv).1 p hp) hc hv
  dx   := fun p hp => bMul_sound (ha.dx p hp) hc hdx
  dy   := fun p hp => bMul_sound (ha.dy p hp) hc hdy
  dz   := fun p hp => bMul_sound (ha.dz p hp) hc hdz
  cont := fun p0 p1 hseg => (ha.cont p0 p1 hseg).mul continuousOn_const
  deriv := fun p0 p1 hseg t ht =>
    ((ha.deriv p0 p1 hseg t ht).mul_const k).congr_deriv (by ring)

lemma A3Sound.mul {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) (hb : A3Sound b B g gx gy gz)
    (hdx : (A3.mul a b).dx.ok = true) (hdy : (A3.mul a b).dy.ok = true)
    (hdz : (A3.mul a b).dz.ok = true) :
    A3Sound (A3.mul a b) B
      (fun p => f p * g p)
      (fun p => fx p * g p + f p * gx p)
      (fun p => fy p * g p + f p * gy p)
      (fun p => fz p * g p + f p * gz p) := by
  have hdx' := bAdd_ok hdx
  have h1 := bMul_ok hdx'.1
  have h2 := bMul_ok hdx'.2
  have hdy' := bAdd_ok hdy
  have hdz' := bAdd_ok hdz
  refine {
    dxOk  := hdx
    dyOk  := hdy
    dzOk  := hdz
    val   := fun hv p hp => bMul_sound (ha.val h2.1 p hp) (hb.val h1.2 p hp) hv
    dx    := fun p hp =>
      bAdd_sound
        (bMul_sound (ha.dx p hp) (hb.val h1.2 p hp) hdx'.1)
        (bMul_sound (ha.val h2.1 p hp) (hb.dx p hp) hdx'.2)
        hdx
    dy    := fun p hp =>
      bAdd_sound
        (bMul_sound (ha.dy p hp) (hb.val h1.2 p hp) hdy'.1)
        (bMul_sound (ha.val h2.1 p hp) (hb.dy p hp) hdy'.2)
        hdy
    dz    := fun p hp =>
      bAdd_sound
        (bMul_sound (ha.dz p hp) (hb.val h1.2 p hp) hdz'.1)
        (bMul_sound (ha.val h2.1 p hp) (hb.dz p hp) hdz'.2)
        hdz
    cont  := fun p0 p1 hseg => (ha.cont p0 p1 hseg).mul (hb.cont p0 p1 hseg)
    deriv := fun p0 p1 hseg t ht =>
      ((ha.deriv p0 p1 hseg t ht).mul (hb.deriv p0 p1 hseg t ht)).congr_deriv (by ring)
  }

lemma A3Sound.sq {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz)
    (hdx : (A3.sq a).dx.ok = true) (hdy : (A3.sq a).dy.ok = true)
    (hdz : (A3.sq a).dz.ok = true) :
    A3Sound (A3.sq a) B
      (fun p => f p * f p)
      (fun p => 2 * f p * fx p)
      (fun p => 2 * f p * fy p)
      (fun p => 2 * f p * fz p) := by
  have hdx' := bMul_ok hdx
  have h2v := bMul_ok hdx'.1
  refine {
    dxOk  := hdx
    dyOk  := hdy
    dzOk  := hdz
    val   := fun hv p hp => bSq_sound (ha.val h2v.2 p hp) hv
    dx    := fun p hp =>
      bMul_sound (bMul_sound b2_contains (ha.val h2v.2 p hp) hdx'.1) (ha.dx p hp) hdx
    dy    := fun p hp =>
      bMul_sound (bMul_sound b2_contains (ha.val h2v.2 p hp) hdx'.1) (ha.dy p hp) hdy
    dz    := fun p hp =>
      bMul_sound (bMul_sound b2_contains (ha.val h2v.2 p hp) hdx'.1) (ha.dz p hp) hdz
    cont  := fun p0 p1 hseg => (ha.cont p0 p1 hseg).mul (ha.cont p0 p1 hseg)
    deriv := fun p0 p1 hseg t ht =>
      ((ha.deriv p0 p1 hseg t ht).mul (ha.deriv p0 p1 hseg t ht)).congr_deriv (by ring)
  }

lemma A3Sound.inv {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz)
    (hdx : (A3.inv a).dx.ok = true) (hdy : (A3.inv a).dy.ok = true)
    (hdz : (A3.inv a).dz.ok = true) :
    A3Sound (A3.inv a) B
      (fun p => (f p)⁻¹)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fx p)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fy p)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fz p) := by
  have hdx' := bMul_ok hdx
  have hinv := bSq_ok (bNeg_ok hdx'.1)
  have hav := bInv_ok hinv
  have hne : ∀ p, B p → f p ≠ 0 := fun p hp => (bInv_sound (ha.val hav p hp) hinv).1
  refine {
    dxOk  := hdx
    dyOk  := hdy
    dzOk  := hdz
    val   := fun hv p hp => (bInv_sound (ha.val hav p hp) hv).2
    dx    := fun p hp =>
      have hiv := (bInv_sound (ha.val hav p hp) hinv).2
      bMul_sound (bNeg_sound (bSq_sound hiv (bNeg_ok hdx'.1)) hdx'.1) (ha.dx p hp) hdx
    dy    := fun p hp =>
      have hiv := (bInv_sound (ha.val hav p hp) hinv).2
      bMul_sound (bNeg_sound (bSq_sound hiv (bNeg_ok hdx'.1)) hdx'.1) (ha.dy p hp) hdy
    dz    := fun p hp =>
      have hiv := (bInv_sound (ha.val hav p hp) hinv).2
      bMul_sound (bNeg_sound (bSq_sound hiv (bNeg_ok hdx'.1)) hdx'.1) (ha.dz p hp) hdz
    cont  := fun p0 p1 hseg =>
      (ha.cont p0 p1 hseg).inv₀ (fun s hs => hne _ (hseg s hs))
    deriv := fun p0 p1 hseg t ht => by
      have hqt := hseg t (Set.Ioo_subset_Icc_self ht)
      have hne_t := hne _ hqt
      refine ((ha.deriv p0 p1 hseg t ht).inv hne_t).congr_deriv ?_
      field_simp [hne_t]
      ring
  }

lemma A3Sound.div {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) (hb : A3Sound b B g gx gy gz)
    (hdx : (A3.div a b).dx.ok = true) (hdy : (A3.div a b).dy.ok = true)
    (hdz : (A3.div a b).dz.ok = true) :
    A3Sound (A3.div a b) B
      (fun p => f p / g p)
      (fun p => fx p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gx p))
      (fun p => fy p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gy p))
      (fun p => fz p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gz p)) := by
  have hdx' := bAdd_ok hdx
  have h1 := bMul_ok hdx'.1
  have h2 := bMul_ok hdx'.2
  have hdy' := bAdd_ok hdy
  have h3 := bMul_ok hdy'.2
  have hdz' := bAdd_ok hdz
  have h4 := bMul_ok hdz'.2
  have hib := A3Sound.inv hb h2.2 h3.2 h4.2
  have hmul := A3Sound.mul ha hib hdx hdy hdz
  exact hmul.congr (fun _ _ => div_eq_mul_inv _ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma A3Sound.sqrt {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz)
    (hdx : (A3.sqrt a).dx.ok = true) (hdy : (A3.sqrt a).dy.ok = true)
    (hdz : (A3.sqrt a).dz.ok = true) :
    A3Sound (A3.sqrt a) B
      (fun p => Real.sqrt (f p))
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fx p)
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fy p)
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fz p) := by
  have hdx' := bMul_ok hdx
  have hinv := hdx'.1
  have h2s := bInv_ok hinv
  have hsv := (bMul_ok h2s).2
  have hav := bSqrt_ok hsv
  have hne : ∀ p, B p → f p ≠ 0 := by
    intro p hp
    have hs := bSqrt_sound (ha.val hav p hp) hsv
    have h2sc := bMul_sound b2_contains hs.2 h2s
    have h2ne := (bInv_sound h2sc hinv).1
    intro h0
    apply h2ne
    simp [h0]
  refine {
    dxOk  := hdx
    dyOk  := hdy
    dzOk  := hdz
    val   := fun hv p hp => (bSqrt_sound (ha.val hav p hp) hv).2
    dx    := fun p hp =>
      have hs := (bSqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := bMul_sound b2_contains hs h2s
      bMul_sound (bInv_sound h2sc hinv).2 (ha.dx p hp) hdx
    dy    := fun p hp =>
      have hs := (bSqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := bMul_sound b2_contains hs h2s
      bMul_sound (bInv_sound h2sc hinv).2 (ha.dy p hp) hdy
    dz    := fun p hp =>
      have hs := (bSqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := bMul_sound b2_contains hs h2s
      bMul_sound (bInv_sound h2sc hinv).2 (ha.dz p hp) hdz
    cont  := fun p0 p1 hseg => (ha.cont p0 p1 hseg).sqrt
    deriv := fun p0 p1 hseg t ht => by
      have hqt := hseg t (Set.Ioo_subset_Icc_self ht)
      have hne_t := hne _ hqt
      refine ((Real.hasDerivAt_sqrt hne_t).comp t (ha.deriv p0 p1 hseg t ht)).congr_deriv ?_
      ring
  }

/-- Mean-value theorem soundness for `mvf3` over any segment-closed domain `B ⊆ ℝ × ℝ × ℝ`. -/
theorem mvf3_sound
    {valC dxRad dyRad dzRad : Ball48} {valAd : A3}
    {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    {xc yc zc rx ry rz : ℝ}
    (had : A3Sound valAd B f fx fy fz)
    (hmvf : mvf3 valC valAd dxRad dyRad dzRad = true)
    (hC : valC.contains (f (xc, yc, zc)))
    (hrx : dxRad.contains rx)
    (hry : dyRad.contains ry)
    (hrz : dzRad.contains rz)
    (hB_seg : ∀ p, B p → ∀ t ∈ Set.Icc (0 : ℝ) 1, B (seg3 (xc, yc, zc) p t))
    (hdist : ∀ p, B p → |p.1 - xc| ≤ rx ∧ |p.2.1 - yc| ≤ ry ∧ |p.2.2 - zc| ≤ rz)
    (habsX : dxRad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, B p → 0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : dyRad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, B p → 0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ))
    (habsZ : dzRad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid ∨
      ∀ p, B p → 0 ≤ fz p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ p, B p → 0 < f p := by
  unfold mvf3 at hmvf
  cases hposC : bIsPos valC
  · simp [hposC] at hmvf
  · simp only [hposC] at hmvf
    set errX := bMul (bAbs valAd.dx) dxRad
    set errY := bMul (bAbs valAd.dy) dyRad
    set errZ := bMul (bAbs valAd.dz) dzRad
    set errXY := bAdd errX errY
    set err := bAdd errXY errZ
    have hsub_ok : (bSub valC err).ok = true := bIsPos_ok hmvf
    have herr_ok : err.ok = true := (bSub_ok hsub_ok).2
    have herrXYZ_ok := bAdd_ok herr_ok
    have herrXY_ok := bAdd_ok herrXYZ_ok.1
    have herrX_abs_ok : (bAbs valAd.dx).ok = true := (bMul_ok herrXY_ok.1).1
    have herrY_abs_ok : (bAbs valAd.dy).ok = true := (bMul_ok herrXY_ok.2).1
    have herrZ_abs_ok : (bAbs valAd.dz).ok = true := (bMul_ok herrXYZ_ok.2).1
    intro p hp
    have hcont := had.cont (xc, yc, zc) p (hB_seg p hp)
    have hderiv := had.deriv (xc, yc, zc) p (hB_seg p hp)
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s => f (seg3 (xc, yc, zc) p s))
      (fun s => fx (seg3 (xc, yc, zc) p s) * (p.1 - xc) +
                 fy (seg3 (xc, yc, zc) p s) * (p.2.1 - yc) +
                 fz (seg3 (xc, yc, zc) p s) * (p.2.2 - zc))
      (by norm_num : (0 : ℝ) < 1) hcont hderiv
    have hseg0 : seg3 (xc, yc, zc) p 0 = (xc, yc, zc) := by ext <;> simp [seg3]
    have hseg1 : seg3 (xc, yc, zc) p 1 = p := by ext <;> simp [seg3]
    rw [hseg0, hseg1, sub_zero, div_one] at hslope
    set q := seg3 (xc, yc, zc) p t
    have hBq : B q := hB_seg p hp t (Set.Ioo_subset_Icc_self ht)
    have hdx_dist := (hdist p hp).1
    have hdy_dist := (hdist p hp).2.1
    have hdz_dist := (hdist p hp).2.2
    have hbx : ∃ ex : ℝ, |fx q * (p.1 - xc)| ≤ ex ∧ errX.contains ex := by
      rcases habsX with rfl | hrad | hfx_off
      · have hrx0 : rx = 0 := b0_contains_iff.mp hrx
        have hpx : p.1 - xc = 0 := by have := abs_le.mp hdx_dist; linarith
        have hcc := contains_centerVal (had.dx q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dx)) herrX_abs_ok
        refine ⟨0, by simp [hpx], ?_⟩
        simpa [hrx0] using bMul_sound habs_c hrx herrXY_ok.1
      · have habs_c := bAbs_sound (had.dx q hBq) (Or.inl hrad) herrX_abs_ok
        refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
      · have habs_c := bAbs_sound (had.dx q hBq) (Or.inr (hfx_off q hBq)) herrX_abs_ok
        refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
    have hby : ∃ ey : ℝ, |fy q * (p.2.1 - yc)| ≤ ey ∧ errY.contains ey := by
      rcases habsY with rfl | hrad | hfy_off
      · have hry0 : ry = 0 := b0_contains_iff.mp hry
        have hpy : p.2.1 - yc = 0 := by have := abs_le.mp hdy_dist; linarith
        have hcc := contains_centerVal (had.dy q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dy)) herrY_abs_ok
        refine ⟨0, by simp [hpy], ?_⟩
        simpa [hry0] using bMul_sound habs_c hry herrXY_ok.2
      · have habs_c := bAbs_sound (had.dy q hBq) (Or.inl hrad) herrY_abs_ok
        refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
      · have habs_c := bAbs_sound (had.dy q hBq) (Or.inr (hfy_off q hBq)) herrY_abs_ok
        refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
    have hbz : ∃ ez : ℝ, |fz q * (p.2.2 - zc)| ≤ ez ∧ errZ.contains ez := by
      rcases habsZ with rfl | hrad | hfz_off
      · have hrz0 : rz = 0 := b0_contains_iff.mp hrz
        have hpz : p.2.2 - zc = 0 := by have := abs_le.mp hdz_dist; linarith
        have hcc := contains_centerVal (had.dz q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dz)) herrZ_abs_ok
        refine ⟨0, by simp [hpz], ?_⟩
        simpa [hrz0] using bMul_sound habs_c hrz herrXYZ_ok.2
      · have habs_c := bAbs_sound (had.dz q hBq) (Or.inl hrad) herrZ_abs_ok
        refine ⟨|fz q| * rz, ?_, bMul_sound habs_c hrz herrXYZ_ok.2⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdz_dist (abs_nonneg _)
      · have habs_c := bAbs_sound (had.dz q hBq) (Or.inr (hfz_off q hBq)) herrZ_abs_ok
        refine ⟨|fz q| * rz, ?_, bMul_sound habs_c hrz herrXYZ_ok.2⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdz_dist (abs_nonneg _)
    obtain ⟨ex, hex_le, hex_c⟩ := hbx
    obtain ⟨ey, hey_le, hey_c⟩ := hby
    obtain ⟨ez, hez_le, hez_c⟩ := hbz
    have herr_c := bAdd_sound (bAdd_sound hex_c hey_c herrXYZ_ok.1) hez_c herr_ok
    have hsub_c := bSub_sound hC herr_c hsub_ok
    have hpos_val := bIsPos_sound hmvf hsub_c
    have hx1 := (abs_le.mp hex_le).1
    have hy1 := (abs_le.mp hey_le).1
    have hz1 := (abs_le.mp hez_le).1
    linarith

/-- Box-specialized MVT soundness for `mvf3` over `bx × by_ × bz`. -/
theorem mvf3_box_sound
    {bx by_ bz valC : Ball48} {valAd : A3}
    {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (had : A3Sound valAd (fun p => bx.contains p.1 ∧ by_.contains p.2.1 ∧ bz.contains p.2.2)
      f fx fy fz)
    (hmvf : mvf3 valC valAd (bRad bx.rad) (bRad by_.rad) (bRad bz.rad) = true)
    (hC : valC.contains (f (bx.centerVal, by_.centerVal, bz.centerVal)))
    (habsX : bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2.1 → bz.contains p.2.2 →
        0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2.1 → bz.contains p.2.2 →
        0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ))
    (habsZ : bRad bz.rad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2.1 → bz.contains p.2.2 →
        0 ≤ fz p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → 0 < f (x, y, z) := by
  intro x y z hx hy hz
  refine mvf3_sound had hmvf hC (bRad_contains bx) (bRad_contains by_) (bRad_contains bz)
    (fun p hp t ht => ⟨box1D_seg hp.1 t ht, box1D_seg hp.2.1 t ht, box1D_seg hp.2.2 t ht⟩)
    (fun p hp => ⟨contains_center_dist hp.1, contains_center_dist hp.2.1, contains_center_dist hp.2.2⟩)
    (by rcases habsX with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp => h p hp.1 hp.2.1 hp.2.2))
    (by rcases habsY with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp => h p hp.1 hp.2.1 hp.2.2))
    (by rcases habsZ with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp => h p hp.1 hp.2.1 hp.2.2))
    (x, y, z) ⟨hx, hy, hz⟩

/-- Mean-value theorem soundness for `mvf3` over `B`, requiring derivative bounds only on segment-interior points. -/
theorem mvf3_sound_interior
    {valC dxRad dyRad dzRad : Ball48} {valAd : A3}
    {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    {xc yc zc rx ry rz : ℝ}
    (had : A3Sound valAd B f fx fy fz)
    (hmvf : mvf3 valC valAd dxRad dyRad dzRad = true)
    (hC : valC.contains (f (xc, yc, zc)))
    (hrx : dxRad.contains rx)
    (hry : dyRad.contains ry)
    (hrz : dzRad.contains rz)
    (hB_seg : ∀ p, B p → ∀ t ∈ Set.Icc (0 : ℝ) 1, B (seg3 (xc, yc, zc) p t))
    (hdist : ∀ p, B p → |p.1 - xc| ≤ rx ∧ |p.2.1 - yc| ≤ ry ∧ |p.2.2 - zc| ≤ rz)
    (habsX : dxRad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, B p → |p.1 - xc| < rx → 0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : dyRad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, B p → |p.2.1 - yc| < ry → 0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ))
    (habsZ : dzRad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid ∨
      ∀ p, B p → |p.2.2 - zc| < rz → 0 ≤ fz p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ p, B p → 0 < f p := by
  unfold mvf3 at hmvf
  cases hposC : bIsPos valC
  · simp [hposC] at hmvf
  · simp only [hposC] at hmvf
    set errX := bMul (bAbs valAd.dx) dxRad
    set errY := bMul (bAbs valAd.dy) dyRad
    set errZ := bMul (bAbs valAd.dz) dzRad
    set errXY := bAdd errX errY
    set err := bAdd errXY errZ
    have hsub_ok : (bSub valC err).ok = true := bIsPos_ok hmvf
    have herr_ok : err.ok = true := (bSub_ok hsub_ok).2
    have herrXYZ_ok := bAdd_ok herr_ok
    have herrXY_ok := bAdd_ok herrXYZ_ok.1
    have herrX_abs_ok : (bAbs valAd.dx).ok = true := (bMul_ok herrXY_ok.1).1
    have herrY_abs_ok : (bAbs valAd.dy).ok = true := (bMul_ok herrXY_ok.2).1
    have herrZ_abs_ok : (bAbs valAd.dz).ok = true := (bMul_ok herrXYZ_ok.2).1
    intro p hp
    have hcont := had.cont (xc, yc, zc) p (hB_seg p hp)
    have hderiv := had.deriv (xc, yc, zc) p (hB_seg p hp)
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s => f (seg3 (xc, yc, zc) p s))
      (fun s => fx (seg3 (xc, yc, zc) p s) * (p.1 - xc) +
                 fy (seg3 (xc, yc, zc) p s) * (p.2.1 - yc) +
                 fz (seg3 (xc, yc, zc) p s) * (p.2.2 - zc))
      (by norm_num : (0 : ℝ) < 1) hcont hderiv
    have hseg0 : seg3 (xc, yc, zc) p 0 = (xc, yc, zc) := by ext <;> simp [seg3]
    have hseg1 : seg3 (xc, yc, zc) p 1 = p := by ext <;> simp [seg3]
    rw [hseg0, hseg1, sub_zero, div_one] at hslope
    set q := seg3 (xc, yc, zc) p t
    have hBq : B q := hB_seg p hp t (Set.Ioo_subset_Icc_self ht)
    have hdx_dist := (hdist p hp).1
    have hdy_dist := (hdist p hp).2.1
    have hdz_dist := (hdist p hp).2.2
    have hbx : ∃ ex : ℝ, |fx q * (p.1 - xc)| ≤ ex ∧ errX.contains ex := by
      rcases habsX with rfl | hrad | hfx_off
      · have hrx0 : rx = 0 := b0_contains_iff.mp hrx
        have hpx : p.1 - xc = 0 := by have := abs_le.mp hdx_dist; linarith
        have hcc := contains_centerVal (had.dx q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dx)) herrX_abs_ok
        refine ⟨0, by simp [hpx], ?_⟩
        simpa [hrx0] using bMul_sound habs_c hrx herrXY_ok.1
      · have habs_c := bAbs_sound (had.dx q hBq) (Or.inl hrad) herrX_abs_ok
        refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
      · by_cases hrx0 : rx = 0
        · have hpx : p.1 - xc = 0 := by have := abs_le.mp hdx_dist; linarith
          have hcc := contains_centerVal (had.dx q hBq)
          have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dx)) herrX_abs_ok
          refine ⟨0, by simp [hpx], ?_⟩
          simpa [hrx0] using bMul_sound habs_c hrx herrXY_ok.1
        · have hrx_pos : 0 < rx := lt_of_le_of_ne (le_trans (abs_nonneg _) hdx_dist) (Ne.symm hrx0)
          have hq_lt : |q.1 - xc| < rx := by
            have hq_eq : q.1 - xc = t * (p.1 - xc) := by simp [q, seg3]
            rw [hq_eq, abs_mul, abs_of_pos ht.1]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdx_dist ht.1.le) (by nlinarith [ht.2])
          have habs_c := bAbs_sound (had.dx q hBq) (Or.inr (hfx_off q hBq hq_lt)) herrX_abs_ok
          refine ⟨|fx q| * rx, ?_, bMul_sound habs_c hrx herrXY_ok.1⟩
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx_dist (abs_nonneg _)
    have hby : ∃ ey : ℝ, |fy q * (p.2.1 - yc)| ≤ ey ∧ errY.contains ey := by
      rcases habsY with rfl | hrad | hfy_off
      · have hry0 : ry = 0 := b0_contains_iff.mp hry
        have hpy : p.2.1 - yc = 0 := by have := abs_le.mp hdy_dist; linarith
        have hcc := contains_centerVal (had.dy q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dy)) herrY_abs_ok
        refine ⟨0, by simp [hpy], ?_⟩
        simpa [hry0] using bMul_sound habs_c hry herrXY_ok.2
      · have habs_c := bAbs_sound (had.dy q hBq) (Or.inl hrad) herrY_abs_ok
        refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
      · by_cases hry0 : ry = 0
        · have hpy : p.2.1 - yc = 0 := by have := abs_le.mp hdy_dist; linarith
          have hcc := contains_centerVal (had.dy q hBq)
          have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dy)) herrY_abs_ok
          refine ⟨0, by simp [hpy], ?_⟩
          simpa [hry0] using bMul_sound habs_c hry herrXY_ok.2
        · have hry_pos : 0 < ry := lt_of_le_of_ne (le_trans (abs_nonneg _) hdy_dist) (Ne.symm hry0)
          have hq_lt : |q.2.1 - yc| < ry := by
            have hq_eq : q.2.1 - yc = t * (p.2.1 - yc) := by simp [q, seg3]
            rw [hq_eq, abs_mul, abs_of_pos ht.1]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdy_dist ht.1.le) (by nlinarith [ht.2])
          have habs_c := bAbs_sound (had.dy q hBq) (Or.inr (hfy_off q hBq hq_lt)) herrY_abs_ok
          refine ⟨|fy q| * ry, ?_, bMul_sound habs_c hry herrXY_ok.2⟩
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy_dist (abs_nonneg _)
    have hbz : ∃ ez : ℝ, |fz q * (p.2.2 - zc)| ≤ ez ∧ errZ.contains ez := by
      rcases habsZ with rfl | hrad | hfz_off
      · have hrz0 : rz = 0 := b0_contains_iff.mp hrz
        have hpz : p.2.2 - zc = 0 := by have := abs_le.mp hdz_dist; linarith
        have hcc := contains_centerVal (had.dz q hBq)
        have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dz)) herrZ_abs_ok
        refine ⟨0, by simp [hpz], ?_⟩
        simpa [hrz0] using bMul_sound habs_c hrz herrXYZ_ok.2
      · have habs_c := bAbs_sound (had.dz q hBq) (Or.inl hrad) herrZ_abs_ok
        refine ⟨|fz q| * rz, ?_, bMul_sound habs_c hrz herrXYZ_ok.2⟩
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdz_dist (abs_nonneg _)
      · by_cases hrz0 : rz = 0
        · have hpz : p.2.2 - zc = 0 := by have := abs_le.mp hdz_dist; linarith
          have hcc := contains_centerVal (had.dz q hBq)
          have habs_c := bAbs_sound hcc (Or.inr (centerVal_ge_neg_offset valAd.dz)) herrZ_abs_ok
          refine ⟨0, by simp [hpz], ?_⟩
          simpa [hrz0] using bMul_sound habs_c hrz herrXYZ_ok.2
        · have hrz_pos : 0 < rz := lt_of_le_of_ne (le_trans (abs_nonneg _) hdz_dist) (Ne.symm hrz0)
          have hq_lt : |q.2.2 - zc| < rz := by
            have hq_eq : q.2.2 - zc = t * (p.2.2 - zc) := by simp [q, seg3]
            rw [hq_eq, abs_mul, abs_of_pos ht.1]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdz_dist ht.1.le) (by nlinarith [ht.2])
          have habs_c := bAbs_sound (had.dz q hBq) (Or.inr (hfz_off q hBq hq_lt)) herrZ_abs_ok
          refine ⟨|fz q| * rz, ?_, bMul_sound habs_c hrz herrXYZ_ok.2⟩
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdz_dist (abs_nonneg _)
    obtain ⟨ex, hex_le, hex_c⟩ := hbx
    obtain ⟨ey, hey_le, hey_c⟩ := hby
    obtain ⟨ez, hez_le, hez_c⟩ := hbz
    have herr_c := bAdd_sound (bAdd_sound hex_c hey_c herrXYZ_ok.1) hez_c herr_ok
    have hsub_c := bSub_sound hC herr_c hsub_ok
    have hpos_val := bIsPos_sound hmvf hsub_c
    have hx1 := (abs_le.mp hex_le).1
    have hy1 := (abs_le.mp hey_le).1
    have hz1 := (abs_le.mp hez_le).1
    linarith

/-- Box-specialized interior MVT soundness for `mvf3` over `bx × by_ × bz`. -/
theorem mvf3_box_sound_interior
    {bx by_ bz valC : Ball48} {valAd : A3}
    {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (had : A3Sound valAd (fun p => bx.contains p.1 ∧ by_.contains p.2.1 ∧ bz.contains p.2.2)
      f fx fy fz)
    (hmvf : mvf3 valC valAd (bRad bx.rad) (bRad by_.rad) (bRad bz.rad) = true)
    (hC : valC.contains (f (bx.centerVal, by_.centerVal, bz.centerVal)))
    (habsX : bRad bx.rad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2.1 → bz.contains p.2.2 →
        |p.1 - bx.centerVal| < bx.radVal →
        0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : bRad by_.rad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2.1 → bz.contains p.2.2 →
        |p.2.1 - by_.centerVal| < by_.radVal →
        0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ))
    (habsZ : bRad bz.rad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid ∨
      ∀ p, bx.contains p.1 → by_.contains p.2.1 → bz.contains p.2.2 →
        |p.2.2 - bz.centerVal| < bz.radVal →
        0 ≤ fz p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ x y z : ℝ, bx.contains x → by_.contains y → bz.contains z → 0 < f (x, y, z) := by
  intro x y z hx hy hz
  refine mvf3_sound_interior had hmvf hC (bRad_contains bx) (bRad_contains by_) (bRad_contains bz)
    (fun p hp t ht => ⟨box1D_seg hp.1 t ht, box1D_seg hp.2.1 t ht, box1D_seg hp.2.2 t ht⟩)
    (fun p hp => ⟨contains_center_dist hp.1, contains_center_dist hp.2.1, contains_center_dist hp.2.2⟩)
    (by rcases habsX with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp hlt => h p hp.1 hp.2.1 hp.2.2 hlt))
    (by rcases habsY with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp hlt => h p hp.1 hp.2.1 hp.2.2 hlt))
    (by rcases habsZ with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun p hp hlt => h p hp.1 hp.2.1 hp.2.2 hlt))
    (x, y, z) ⟨hx, hy, hz⟩

end A3Section

/-! ### 4. `AD3Sound` and `mvf3Pos` Soundness -/

section AD3Section

/-- Bridge `AD3` to `A3` for shared algebraic operations. -/
def _root_.MflConj39RegimeIII.AD3.toA3 (a : AD3) : A3 := { v := a.v, dx := a.dx, dy := a.dy, dz := a.dz }

lemma mvf3Pos_eq_mvf3 (valC : Ball48) (valAd : AD3) (dxRad dyRad dzRad : Ball48) :
    mvf3Pos valC valAd dxRad dyRad dzRad = mvf3 valC valAd.toA3 dxRad dyRad dzRad := by
  unfold mvf3Pos mvf3 AD3.toA3
  dsimp only
  simp only [bIsPos_eq_isPos, bAdd_eq_add, bMul_eq_mul, bSub_eq_sub, bAbs_eq_abs, regimeIII_ballAbs_eq]
  cases valC.isPos <;> rfl

/-- Soundness invariant for a legacy `AD3` value over domain `B ⊆ ℝ × ℝ × ℝ`. -/
abbrev AD3Sound (a : AD3) (B : ℝ × ℝ × ℝ → Prop) (f fx fy fz : ℝ × ℝ × ℝ → ℝ) : Prop :=
  A3Sound a.toA3 B f fx fy fz

lemma AD3Sound.mono {a : AD3} {B B' : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B' f fx fy fz) (hsub : ∀ p, B p → B' p) :
    AD3Sound a B f fx fy fz :=
  A3Sound.mono ha hsub

lemma AD3Sound.congr {a : AD3} {B : ℝ × ℝ × ℝ → Prop}
    {f f' fx fx' fy fy' fz fz' : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz)
    (hf : ∀ p, B p → f p = f' p)
    (hfx : ∀ p, B p → fx p = fx' p)
    (hfy : ∀ p, B p → fy p = fy' p)
    (hfz : ∀ p, B p → fz p = fz' p) :
    AD3Sound a B f' fx' fy' fz' :=
  A3Sound.congr ha hf hfx hfy hfz

private lemma AD3_const_toA3 (c : Ball48) : (AD3.const c).toA3 = A3.const c := by
  have hz : Ball48.ofInt 0 = b0 := rfl
  simp [AD3.const, A3.const, AD3.toA3, hz]

private lemma AD3_varX_toA3 (x : Ball48) : (AD3.varX x).toA3 = A3.varX x := by
  have hz : Ball48.ofInt 0 = b0 := rfl
  have ho : Ball48.ofInt 1 = b1 := rfl
  simp [AD3.varX, A3.varX, AD3.toA3, hz, ho]

private lemma AD3_varY_toA3 (y : Ball48) : (AD3.varY y).toA3 = A3.varY y := by
  have hz : Ball48.ofInt 0 = b0 := rfl
  have ho : Ball48.ofInt 1 = b1 := rfl
  simp [AD3.varY, A3.varY, AD3.toA3, hz, ho]

private lemma AD3_varZ_toA3 (w : Ball48) : (AD3.varZ w).toA3 = A3.varZ w := by
  have hz : Ball48.ofInt 0 = b0 := rfl
  have ho : Ball48.ofInt 1 = b1 := rfl
  simp [AD3.varZ, A3.varZ, AD3.toA3, hz, ho]

private lemma AD3_add_toA3 (a b : AD3) : (AD3.add a b).toA3 = A3.add a.toA3 b.toA3 := by
  simp [AD3.add, A3.add, AD3.toA3, bAdd_eq_add]

private lemma AD3_sub_toA3 (a b : AD3) : (AD3.sub a b).toA3 = A3.sub a.toA3 b.toA3 := by
  simp [AD3.sub, A3.sub, AD3.toA3, bSub_eq_sub]

private lemma AD3_neg_toA3 (a : AD3) : (AD3.neg a).toA3 = A3.neg a.toA3 := by
  simp [AD3.neg, A3.neg, AD3.toA3, bNeg_eq_neg]

private lemma AD3_mul_toA3 (a b : AD3) : (AD3.mul a b).toA3 = A3.mul a.toA3 b.toA3 := by
  simp [AD3.mul, A3.mul, AD3.toA3, bAdd_eq_add, bMul_eq_mul]

private lemma AD3_sq_toA3 (a : AD3) : (AD3.sq a).toA3 = A3.sq a.toA3 := by
  have h2 : Ball48.ofInt 2 = b2 := by unfold Ball48.ofInt b2; simp
  simp [AD3.sq, A3.sq, AD3.toA3, bSq_eq_sq, bMul_eq_mul, h2]

private lemma AD3_inv_toA3 (a : AD3) : (AD3.inv a).toA3 = A3.inv a.toA3 := by
  simp [AD3.inv, A3.inv, AD3.toA3, regimeIII_ballInv_eq, bInv_eq_inv, bNeg_eq_neg, bSq_eq_sq, bMul_eq_mul]

private lemma AD3_div_toA3 (a b : AD3) : (AD3.div a b).toA3 = A3.div a.toA3 b.toA3 := by
  unfold AD3.div A3.div
  rw [AD3_mul_toA3, AD3_inv_toA3]

lemma AD3Sound.const {c : Ball48} {B : ℝ × ℝ × ℝ → Prop} {k : ℝ} (hc : c.contains k) :
    AD3Sound (AD3.const c) B (fun _ => k) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  simpa [AD3Sound, AD3_const_toA3] using A3Sound.const hc

lemma AD3Sound.varX {bx : Ball48} :
    AD3Sound (AD3.varX bx) (fun p => bx.contains p.1)
      (fun p => p.1) (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  simpa [AD3Sound, AD3_varX_toA3] using A3Sound.varX

lemma AD3Sound.varY {by_ : Ball48} :
    AD3Sound (AD3.varY by_) (fun p => by_.contains p.2.1)
      (fun p => p.2.1) (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
  simpa [AD3Sound, AD3_varY_toA3] using A3Sound.varY

lemma AD3Sound.varZ {bz : Ball48} :
    AD3Sound (AD3.varZ bz) (fun p => bz.contains p.2.2)
      (fun p => p.2.2) (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  simpa [AD3Sound, AD3_varZ_toA3] using A3Sound.varZ

lemma AD3Sound.add {a b : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz) (hb : AD3Sound b B g gx gy gz)
    (hdx : (AD3.add a b).dx.ok = true) (hdy : (AD3.add a b).dy.ok = true)
    (hdz : (AD3.add a b).dz.ok = true) :
    AD3Sound (AD3.add a b) B
      (fun p => f p + g p) (fun p => fx p + gx p) (fun p => fy p + gy p) (fun p => fz p + gz p) := by
  unfold AD3Sound
  rw [AD3_add_toA3]
  exact A3Sound.add ha hb (by rw [← AD3_add_toA3]; exact hdx)
    (by rw [← AD3_add_toA3]; exact hdy) (by rw [← AD3_add_toA3]; exact hdz)

lemma AD3Sound.sub {a b : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz) (hb : AD3Sound b B g gx gy gz)
    (hdx : (AD3.sub a b).dx.ok = true) (hdy : (AD3.sub a b).dy.ok = true)
    (hdz : (AD3.sub a b).dz.ok = true) :
    AD3Sound (AD3.sub a b) B
      (fun p => f p - g p) (fun p => fx p - gx p) (fun p => fy p - gy p) (fun p => fz p - gz p) := by
  unfold AD3Sound
  rw [AD3_sub_toA3]
  exact A3Sound.sub ha hb (by rw [← AD3_sub_toA3]; exact hdx)
    (by rw [← AD3_sub_toA3]; exact hdy) (by rw [← AD3_sub_toA3]; exact hdz)

lemma AD3Sound.neg {a : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz)
    (hdx : (AD3.neg a).dx.ok = true) (hdy : (AD3.neg a).dy.ok = true)
    (hdz : (AD3.neg a).dz.ok = true) :
    AD3Sound (AD3.neg a) B
      (fun p => -f p) (fun p => -fx p) (fun p => -fy p) (fun p => -fz p) := by
  unfold AD3Sound
  rw [AD3_neg_toA3]
  exact A3Sound.neg ha (by rw [← AD3_neg_toA3]; exact hdx)
    (by rw [← AD3_neg_toA3]; exact hdy) (by rw [← AD3_neg_toA3]; exact hdz)

lemma AD3Sound.mul {a b : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz) (hb : AD3Sound b B g gx gy gz)
    (hdx : (AD3.mul a b).dx.ok = true) (hdy : (AD3.mul a b).dy.ok = true)
    (hdz : (AD3.mul a b).dz.ok = true) :
    AD3Sound (AD3.mul a b) B
      (fun p => f p * g p)
      (fun p => fx p * g p + f p * gx p)
      (fun p => fy p * g p + f p * gy p)
      (fun p => fz p * g p + f p * gz p) := by
  unfold AD3Sound
  rw [AD3_mul_toA3]
  exact A3Sound.mul ha hb (by rw [← AD3_mul_toA3]; exact hdx)
    (by rw [← AD3_mul_toA3]; exact hdy) (by rw [← AD3_mul_toA3]; exact hdz)

lemma AD3Sound.sq {a : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz)
    (hdx : (AD3.sq a).dx.ok = true) (hdy : (AD3.sq a).dy.ok = true)
    (hdz : (AD3.sq a).dz.ok = true) :
    AD3Sound (AD3.sq a) B
      (fun p => f p * f p)
      (fun p => 2 * f p * fx p)
      (fun p => 2 * f p * fy p)
      (fun p => 2 * f p * fz p) := by
  unfold AD3Sound
  rw [AD3_sq_toA3]
  exact A3Sound.sq ha (by rw [← AD3_sq_toA3]; exact hdx)
    (by rw [← AD3_sq_toA3]; exact hdy) (by rw [← AD3_sq_toA3]; exact hdz)

lemma AD3Sound.inv {a : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz)
    (hdx : (AD3.inv a).dx.ok = true) (hdy : (AD3.inv a).dy.ok = true)
    (hdz : (AD3.inv a).dz.ok = true) :
    AD3Sound (AD3.inv a) B
      (fun p => (f p)⁻¹)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fx p)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fy p)
      (fun p => -((f p)⁻¹ * (f p)⁻¹) * fz p) := by
  unfold AD3Sound
  rw [AD3_inv_toA3]
  exact A3Sound.inv ha (by rw [← AD3_inv_toA3]; exact hdx)
    (by rw [← AD3_inv_toA3]; exact hdy) (by rw [← AD3_inv_toA3]; exact hdz)

lemma AD3Sound.div {a b : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz g gx gy gz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz) (hb : AD3Sound b B g gx gy gz)
    (hdx : (AD3.div a b).dx.ok = true) (hdy : (AD3.div a b).dy.ok = true)
    (hdz : (AD3.div a b).dz.ok = true) :
    AD3Sound (AD3.div a b) B
      (fun p => f p / g p)
      (fun p => fx p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gx p))
      (fun p => fy p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gy p))
      (fun p => fz p * (g p)⁻¹ + f p * (-((g p)⁻¹ * (g p)⁻¹) * gz p)) := by
  unfold AD3Sound
  rw [AD3_div_toA3]
  exact A3Sound.div ha hb (by rw [← AD3_div_toA3]; exact hdx)
    (by rw [← AD3_div_toA3]; exact hdy) (by rw [← AD3_div_toA3]; exact hdz)

lemma AD3Sound.sqrt {a : AD3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : AD3Sound a B f fx fy fz)
    (hdx : (AD3.sqrt a).dx.ok = true) (hdy : (AD3.sqrt a).dy.ok = true)
    (hdz : (AD3.sqrt a).dz.ok = true) :
    AD3Sound (AD3.sqrt a) B
      (fun p => Real.sqrt (f p))
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fx p)
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fy p)
      (fun p => (2 * Real.sqrt (f p))⁻¹ * fz p) := by
  have hdx' := ballMul_ok hdx
  have hinv := hdx'.1
  have h2s := ballInv_ok hinv
  have hsv := (ballMul_ok h2s).2
  have hav := ballSqrt_ok hsv
  have h2c : (Ball48.ofInt 2).contains (2 : ℝ) := by
    have h2 : Ball48.ofInt 2 = b2 := by unfold Ball48.ofInt b2; simp
    rw [h2]; exact b2_contains
  have hne : ∀ p, B p → f p ≠ 0 := by
    intro p hp
    have hs := Ball48.sqrt_sound (ha.val hav p hp) hsv
    have h2sc := Ball48.mul_sound h2c hs.2 h2s
    have h2ne := (regimeIII_ballInv_sound h2sc hinv).1
    intro h0
    apply h2ne
    simp [h0]
  refine {
    dxOk  := hdx
    dyOk  := hdy
    dzOk  := hdz
    val   := fun hv p hp => (Ball48.sqrt_sound (ha.val hav p hp) hv).2
    dx    := fun p hp =>
      have hs := (Ball48.sqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := Ball48.mul_sound h2c hs h2s
      Ball48.mul_sound (regimeIII_ballInv_sound h2sc hinv).2 (ha.dx p hp) hdx
    dy    := fun p hp =>
      have hs := (Ball48.sqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := Ball48.mul_sound h2c hs h2s
      Ball48.mul_sound (regimeIII_ballInv_sound h2sc hinv).2 (ha.dy p hp) hdy
    dz    := fun p hp =>
      have hs := (Ball48.sqrt_sound (ha.val hav p hp) hsv).2
      have h2sc := Ball48.mul_sound h2c hs h2s
      Ball48.mul_sound (regimeIII_ballInv_sound h2sc hinv).2 (ha.dz p hp) hdz
    cont  := fun p0 p1 hseg => (ha.cont p0 p1 hseg).sqrt
    deriv := fun p0 p1 hseg t ht => by
      have hqt := hseg t (Set.Ioo_subset_Icc_self ht)
      have hne_t := hne _ hqt
      refine ((Real.hasDerivAt_sqrt hne_t).comp t (ha.deriv p0 p1 hseg t ht)).congr_deriv ?_
      ring
  }

theorem mvf3Pos_sound
    {valC dxRad dyRad dzRad : Ball48} {valAd : AD3}
    {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    {xc yc zc rx ry rz : ℝ}
    (had : AD3Sound valAd B f fx fy fz)
    (hmvf : mvf3Pos valC valAd dxRad dyRad dzRad = true)
    (hC : valC.contains (f (xc, yc, zc)))
    (hrx : dxRad.contains rx)
    (hry : dyRad.contains ry)
    (hrz : dzRad.contains rz)
    (hB_seg : ∀ p, B p → ∀ t ∈ Set.Icc (0 : ℝ) 1, B (seg3 (xc, yc, zc) p t))
    (hdist : ∀ p, B p → |p.1 - xc| ≤ rx ∧ |p.2.1 - yc| ≤ ry ∧ |p.2.2 - zc| ≤ rz)
    (habsX : dxRad = b0 ∨ valAd.dx.rad ≤ valAd.dx.mid ∨
      ∀ p, B p → 0 ≤ fx p * (S48 : ℝ) + (O48 : ℝ))
    (habsY : dyRad = b0 ∨ valAd.dy.rad ≤ valAd.dy.mid ∨
      ∀ p, B p → 0 ≤ fy p * (S48 : ℝ) + (O48 : ℝ))
    (habsZ : dzRad = b0 ∨ valAd.dz.rad ≤ valAd.dz.mid ∨
      ∀ p, B p → 0 ≤ fz p * (S48 : ℝ) + (O48 : ℝ)) :
    ∀ p, B p → 0 < f p := by
  rw [mvf3Pos_eq_mvf3] at hmvf
  exact mvf3_sound had hmvf hC hrx hry hrz hB_seg hdist habsX habsY habsZ

end AD3Section

/-! ### 5. Divided-Difference Algebras: `T3*`, `T4*`, `BT3*`, `BT7*` -/

section DividedDiffSection

/-! #### 5a. Scalar `T3B` and `T4B` -/

/-- Soundness invariant for `T3B`: 2-node divided-difference enclosure with `f2 - f0 = f02 * Δ02`. -/
structure T3BSound (a : T3B) (Δ02 f0 f2 f02 : ℝ) : Prop where
  c0  : a.c0.contains f0
  c2  : a.c2.contains f2
  c02 : a.c02.contains f02
  rel : f2 - f0 = f02 * Δ02

/-- Soundness invariant for `T4B`: 3-node divided-difference enclosure relative to `(Δ01, Δ12, Δ02, f0, f2)`. -/
structure T4BSound (a : T4B) (Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ) : Prop where
  c1   : a.c1.contains f1
  c01  : a.c01.contains f01
  c12  : a.c12.contains f12
  c012 : a.c012.contains f012
  r01  : f1 - f0 = f01 * Δ01
  r12  : f2 - f1 = f12 * Δ12
  r012 : f12 - f01 = f012 * Δ02

lemma T3BSound.addConst {a : T3B} {c : Ball48} {Δ02 f0 f2 f02 k : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02) (hc : c.contains k)
    (hok0 : (a.addConst c).c0.ok = true) (hok2 : (a.addConst c).c2.ok = true) :
    T3BSound (a.addConst c) Δ02 (f0 + k) (f2 + k) f02 where
  c0  := bAdd_sound ha.c0 hc hok0
  c2  := bAdd_sound ha.c2 hc hok2
  c02 := ha.c02
  rel := by linarith [ha.rel]

lemma T3BSound.oneSub {a : T3B} {Δ02 f0 f2 f02 : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02)
    (hok0 : a.oneSub.c0.ok = true) (hok2 : a.oneSub.c2.ok = true) (hok02 : a.oneSub.c02.ok = true) :
    T3BSound a.oneSub Δ02 (1 - f0) (1 - f2) (-f02) where
  c0  := bSub_sound b1_contains ha.c0 hok0
  c2  := bSub_sound b1_contains ha.c2 hok2
  c02 := bNeg_sound ha.c02 hok02
  rel := by linarith [ha.rel]

lemma T3BSound.add {a b : T3B} {Δ02 f0 f2 f02 g0 g2 g02 : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02) (hb : T3BSound b Δ02 g0 g2 g02)
    (hok0 : (a.add b).c0.ok = true) (hok2 : (a.add b).c2.ok = true) (hok02 : (a.add b).c02.ok = true) :
    T3BSound (a.add b) Δ02 (f0 + g0) (f2 + g2) (f02 + g02) where
  c0  := bAdd_sound ha.c0 hb.c0 hok0
  c2  := bAdd_sound ha.c2 hb.c2 hok2
  c02 := bAdd_sound ha.c02 hb.c02 hok02
  rel := by linear_combination ha.rel + hb.rel

lemma T3BSound.scale {a : T3B} {c : Ball48} {Δ02 f0 f2 f02 k : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02) (hc : c.contains k)
    (hok0 : (a.scale c).c0.ok = true) (hok2 : (a.scale c).c2.ok = true) (hok02 : (a.scale c).c02.ok = true) :
    T3BSound (a.scale c) Δ02 (f0 * k) (f2 * k) (f02 * k) where
  c0  := bMul_sound ha.c0 hc hok0
  c2  := bMul_sound ha.c2 hc hok2
  c02 := bMul_sound ha.c02 hc hok02
  rel := by linear_combination k * ha.rel

lemma T3BSound.mul {a b : T3B} {Δ02 f0 f2 f02 g0 g2 g02 : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02) (hb : T3BSound b Δ02 g0 g2 g02)
    (hok0 : (a.mul b).c0.ok = true) (hok2 : (a.mul b).c2.ok = true) (hok02 : (a.mul b).c02.ok = true) :
    T3BSound (a.mul b) Δ02 (f0 * g0) (f2 * g2) (f0 * g02 + f02 * g2) where
  c0  := bMul_sound ha.c0 hb.c0 hok0
  c2  := bMul_sound ha.c2 hb.c2 hok2
  c02 :=
    have h := bAdd_ok hok02
    bAdd_sound (bMul_sound ha.c0 hb.c02 h.1) (bMul_sound ha.c02 hb.c2 h.2) hok02
  rel := by linear_combination f0 * hb.rel + g2 * ha.rel

lemma T3BSound.sq {a : T3B} {Δ02 f0 f2 f02 : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02)
    (hok0 : a.sq.c0.ok = true) (hok2 : a.sq.c2.ok = true) (hok02 : a.sq.c02.ok = true) :
    T3BSound a.sq Δ02 (f0 * f0) (f2 * f2) ((f0 + f2) * f02) where
  c0  := bSq_sound ha.c0 hok0
  c2  := bSq_sound ha.c2 hok2
  c02 :=
    have h := bMul_ok hok02
    bMul_sound (bAdd_sound ha.c0 ha.c2 h.1) ha.c02 hok02
  rel := by linear_combination (f0 + f2) * ha.rel

lemma T3BSound.inv {a : T3B} {Δ02 f0 f2 f02 : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02)
    (hok0 : a.inv.c0.ok = true) (hok2 : a.inv.c2.ok = true) (hok02 : a.inv.c02.ok = true) :
    f0 ≠ 0 ∧ f2 ≠ 0 ∧ T3BSound a.inv Δ02 f0⁻¹ f2⁻¹ (-f02 * f0⁻¹ * f2⁻¹) := by
  have hi0 := bInv_sound ha.c0 hok0
  have hi2 := bInv_sound ha.c2 hok2
  refine ⟨hi0.1, hi2.1, {
    c0  := hi0.2
    c2  := hi2.2
    c02 := by
      have h1 := bMul_ok hok02
      have h2 := bMul_ok h1.1
      exact bMul_sound (bMul_sound (bNeg_sound ha.c02 h2.1) hi0.2 h1.1) hi2.2 hok02
    rel := by
      have h := ha.rel
      field_simp [hi0.1, hi2.1]
      linear_combination -h
  }⟩

lemma T3BSound.sqrt {a : T3B} {Δ02 f0 f2 f02 : ℝ}
    (ha : T3BSound a Δ02 f0 f2 f02)
    (hok02 : a.sqrt.1.c02.ok = true) :
    0 ≤ f0 ∧ 0 ≤ f2 ∧ Real.sqrt f0 + Real.sqrt f2 ≠ 0 ∧
    T3BSound a.sqrt.1 Δ02 (Real.sqrt f0) (Real.sqrt f2) (f02 * (Real.sqrt f0 + Real.sqrt f2)⁻¹) ∧
    a.sqrt.2.contains (Real.sqrt f0 + Real.sqrt f2)⁻¹ := by
  have h1 := bMul_ok hok02
  have hinv := h1.2
  have hsum := bInv_ok hinv
  have hsum_ok := bAdd_ok hsum
  have hs0 := bSqrt_sound ha.c0 hsum_ok.1
  have hs2 := bSqrt_sound ha.c2 hsum_ok.2
  have hinv_s := bInv_sound (bAdd_sound hs0.2 hs2.2 hsum) hinv
  refine ⟨hs0.1, hs2.1, hinv_s.1, {
    c0  := hs0.2
    c2  := hs2.2
    c02 := bMul_sound ha.c02 hinv_s.2 hok02
    rel := by
      have h := ha.rel
      have hsq0 : Real.sqrt f0 * Real.sqrt f0 = f0 := Real.mul_self_sqrt hs0.1
      have hsq2 : Real.sqrt f2 * Real.sqrt f2 = f2 := Real.mul_self_sqrt hs2.1
      field_simp [hinv_s.1]
      linarith
  }, hinv_s.2⟩

lemma T4BSound.addConst {a4 : T4B} {c : Ball48} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 k : ℝ}
    (ha : T4BSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) (hc : c.contains k)
    (hok1 : (a4.addConst c).c1.ok = true) :
    T4BSound (a4.addConst c) Δ01 Δ12 Δ02 (f0 + k) (f2 + k) (f1 + k) f01 f12 f012 where
  c1   := bAdd_sound ha.c1 hc hok1
  c01  := ha.c01
  c12  := ha.c12
  c012 := ha.c012
  r01  := by linarith [ha.r01]
  r12  := by linarith [ha.r12]
  r012 := ha.r012

lemma T4BSound.oneSub {a4 : T4B} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ}
    (ha : T4BSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hok1 : a4.oneSub.c1.ok = true) (hok01 : a4.oneSub.c01.ok = true)
    (hok12 : a4.oneSub.c12.ok = true) (hok012 : a4.oneSub.c012.ok = true) :
    T4BSound a4.oneSub Δ01 Δ12 Δ02 (1 - f0) (1 - f2) (1 - f1) (-f01) (-f12) (-f012) where
  c1   := bSub_sound b1_contains ha.c1 hok1
  c01  := bNeg_sound ha.c01 hok01
  c12  := bNeg_sound ha.c12 hok12
  c012 := bNeg_sound ha.c012 hok012
  r01  := by linarith [ha.r01]
  r12  := by linarith [ha.r12]
  r012 := by linarith [ha.r012]

lemma T4BSound.add {a4 b4 : T4B} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 g0 g2 g1 g01 g12 g012 : ℝ}
    (ha : T4BSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb : T4BSound b4 Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012)
    (hok1 : (a4.add b4).c1.ok = true) (hok01 : (a4.add b4).c01.ok = true)
    (hok12 : (a4.add b4).c12.ok = true) (hok012 : (a4.add b4).c012.ok = true) :
    T4BSound (a4.add b4) Δ01 Δ12 Δ02 (f0 + g0) (f2 + g2) (f1 + g1)
      (f01 + g01) (f12 + g12) (f012 + g012) where
  c1   := bAdd_sound ha.c1 hb.c1 hok1
  c01  := bAdd_sound ha.c01 hb.c01 hok01
  c12  := bAdd_sound ha.c12 hb.c12 hok12
  c012 := bAdd_sound ha.c012 hb.c012 hok012
  r01  := by linear_combination ha.r01 + hb.r01
  r12  := by linear_combination ha.r12 + hb.r12
  r012 := by linear_combination ha.r012 + hb.r012

lemma T4BSound.scale {a4 : T4B} {c : Ball48} {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 k : ℝ}
    (ha : T4BSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) (hc : c.contains k)
    (hok1 : (a4.scale c).c1.ok = true) (hok01 : (a4.scale c).c01.ok = true)
    (hok12 : (a4.scale c).c12.ok = true) (hok012 : (a4.scale c).c012.ok = true) :
    T4BSound (a4.scale c) Δ01 Δ12 Δ02 (f0 * k) (f2 * k) (f1 * k)
      (f01 * k) (f12 * k) (f012 * k) where
  c1   := bMul_sound ha.c1 hc hok1
  c01  := bMul_sound ha.c01 hc hok01
  c12  := bMul_sound ha.c12 hc hok12
  c012 := bMul_sound ha.c012 hc hok012
  r01  := by linear_combination k * ha.r01
  r12  := by linear_combination k * ha.r12
  r012 := by linear_combination k * ha.r012

lemma T4BSound.mul {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 g0 g2 g02 g1 g01 g12 g012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (ha3 : T3BSound a3 Δ02 f0 f2 f02)
    (ha4 : T4BSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb3 : T3BSound b3 Δ02 g0 g2 g02)
    (hb4 : T4BSound b4 Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012)
    (hok1 : (T4B.mul a3 a4 b3 b4).c1.ok = true)
    (hok01 : (T4B.mul a3 a4 b3 b4).c01.ok = true)
    (hok12 : (T4B.mul a3 a4 b3 b4).c12.ok = true)
    (hok012 : (T4B.mul a3 a4 b3 b4).c012.ok = true) :
    T4BSound (T4B.mul a3 a4 b3 b4) Δ01 Δ12 Δ02 (f0 * g0) (f2 * g2) (f1 * g1)
      (f0 * g01 + f01 * g1)
      (f1 * g12 + f12 * g2)
      (f0 * g012 + f01 * g12 + f012 * g2) := by
  have h01 := bAdd_ok hok01
  have h12 := bAdd_ok hok12
  have h012 := bAdd_ok hok012
  have h012a := bAdd_ok h012.1
  refine {
    c1   := bMul_sound ha4.c1 hb4.c1 hok1
    c01  := bAdd_sound (bMul_sound ha3.c0 hb4.c01 h01.1) (bMul_sound ha4.c01 hb4.c1 h01.2) hok01
    c12  := bAdd_sound (bMul_sound ha4.c1 hb4.c12 h12.1) (bMul_sound ha4.c12 hb3.c2 h12.2) hok12
    c012 := bAdd_sound
      (bAdd_sound (bMul_sound ha3.c0 hb4.c012 h012a.1) (bMul_sound ha4.c01 hb4.c12 h012a.2) h012.1)
      (bMul_sound ha4.c012 hb3.c2 h012.2) hok012
    r01  := by linear_combination f0 * hb4.r01 + g1 * ha4.r01
    r12  := by linear_combination f1 * hb4.r12 + g2 * ha4.r12
    r012 := by
      have ha1 := ha4.r01; have ha2 := ha4.r12; have ha3' := ha4.r012
      have hb1 := hb4.r01; have hb2 := hb4.r12; have hb3' := hb4.r012
      subst hΔ
      linear_combination f0 * hb3' + g2 * ha3' + g12 * ha1 + f01 * hb2
  }

lemma T4BSound.sq {a3 : T3B} {a4 : T4B}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (ha3 : T3BSound a3 Δ02 f0 f2 f02)
    (ha4 : T4BSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hok1 : (T4B.sq a3 a4).c1.ok = true)
    (hok01 : (T4B.sq a3 a4).c01.ok = true)
    (hok12 : (T4B.sq a3 a4).c12.ok = true)
    (hok012 : (T4B.sq a3 a4).c012.ok = true) :
    T4BSound (T4B.sq a3 a4) Δ01 Δ12 Δ02 (f0 * f0) (f2 * f2) (f1 * f1)
      ((f0 + f1) * f01)
      ((f1 + f2) * f12)
      ((f0 + f2) * f012 + f01 * f12) := by
  have h01 := bMul_ok hok01
  have h12 := bMul_ok hok12
  have h012 := bAdd_ok hok012
  have h012a := bMul_ok h012.1
  refine {
    c1   := bSq_sound ha4.c1 hok1
    c01  := bMul_sound (bAdd_sound ha3.c0 ha4.c1 h01.1) ha4.c01 hok01
    c12  := bMul_sound (bAdd_sound ha4.c1 ha3.c2 h12.1) ha4.c12 hok12
    c012 := bAdd_sound
      (bMul_sound (bAdd_sound ha3.c0 ha3.c2 h012a.1) ha4.c012 h012.1)
      (bMul_sound ha4.c01 ha4.c12 h012.2) hok012
    r01  := by linear_combination (f0 + f1) * ha4.r01
    r12  := by linear_combination (f1 + f2) * ha4.r12
    r012 := by
      have h1 := ha4.r01; have h2 := ha4.r12; have h3 := ha4.r012
      subst hΔ
      linear_combination (f0 + f2) * h3 + f12 * h1 + f01 * h2
  }

lemma T4BSound.inv {c4 : T4B} {i3 : T3B}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (hi3 : T3BSound i3 Δ02 f0⁻¹ f2⁻¹ (-f02 * f0⁻¹ * f2⁻¹))
    (hc4 : T4BSound c4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hf0 : f0 ≠ 0) (hf2 : f2 ≠ 0)
    (hok1 : (T4B.inv c4 i3).c1.ok = true)
    (hok01 : (T4B.inv c4 i3).c01.ok = true)
    (hok12 : (T4B.inv c4 i3).c12.ok = true)
    (hok012 : (T4B.inv c4 i3).c012.ok = true) :
    f1 ≠ 0 ∧
    T4BSound (T4B.inv c4 i3) Δ01 Δ12 Δ02 f0⁻¹ f2⁻¹ f1⁻¹
      (-f01 * f0⁻¹ * f1⁻¹)
      (-f12 * f1⁻¹ * f2⁻¹)
      (-f0⁻¹ * (f01 * (-f12 * f1⁻¹ * f2⁻¹) + f012 * f2⁻¹)) := by
  have hi1 := bInv_sound hc4.c1 hok1
  have h01 := bMul_ok hok01
  have h01a := bMul_ok h01.1
  have h12 := bMul_ok hok12
  have h12a := bMul_ok h12.1
  have h012 := bMul_ok hok012
  have h012b := bAdd_ok h012.2
  refine ⟨hi1.1, {
    c1   := hi1.2
    c01  := bMul_sound (bMul_sound (bNeg_sound hc4.c01 h01a.1) hi3.c0 h01.1) hi1.2 hok01
    c12  := bMul_sound (bMul_sound (bNeg_sound hc4.c12 h12a.1) hi1.2 h12.1) hi3.c2 hok12
    c012 := bMul_sound (bNeg_sound hi3.c0 h012.1)
      (bAdd_sound
        (bMul_sound hc4.c01
          (bMul_sound (bMul_sound (bNeg_sound hc4.c12 h12a.1) hi1.2 h12.1) hi3.c2 hok12)
          h012b.1)
        (bMul_sound hc4.c012 hi3.c2 h012b.2)
        h012.2)
      hok012
    r01  := by
      have h := hc4.r01
      field_simp [hf0, hi1.1]
      linear_combination -h
    r12  := by
      have h := hc4.r12
      field_simp [hi1.1, hf2]
      linear_combination -h
    r012 := by
      have h1 := hc4.r01; have h2 := hc4.r12; have h3 := hc4.r012
      subst hΔ
      field_simp [hf0, hi1.1, hf2]
      linear_combination f12 * h1 + f01 * h2 - f1 * h3
  }⟩

lemma T4BSound.sqrt {c4 : T4B} {s3 : T3B} {inv02 : Ball48}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (hs3 : T3BSound s3 Δ02 (Real.sqrt f0) (Real.sqrt f2) (f02 * (Real.sqrt f0 + Real.sqrt f2)⁻¹))
    (hinv02 : inv02.contains (Real.sqrt f0 + Real.sqrt f2)⁻¹)
    (hc4 : T4BSound c4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hf0 : 0 ≤ f0) (hf2 : 0 ≤ f2) (hs02 : Real.sqrt f0 + Real.sqrt f2 ≠ 0)
    (hok1 : (T4B.sqrt c4 s3 inv02).c1.ok = true)
    (hok01 : (T4B.sqrt c4 s3 inv02).c01.ok = true)
    (hok12 : (T4B.sqrt c4 s3 inv02).c12.ok = true)
    (hok012 : (T4B.sqrt c4 s3 inv02).c012.ok = true) :
    0 ≤ f1 ∧ Real.sqrt f0 + Real.sqrt f1 ≠ 0 ∧ Real.sqrt f1 + Real.sqrt f2 ≠ 0 ∧
    T4BSound (T4B.sqrt c4 s3 inv02) Δ01 Δ12 Δ02 (Real.sqrt f0) (Real.sqrt f2) (Real.sqrt f1)
      (f01 / (Real.sqrt f0 + Real.sqrt f1))
      (f12 / (Real.sqrt f1 + Real.sqrt f2))
      ((f012 - (f01 / (Real.sqrt f0 + Real.sqrt f1)) * (f12 / (Real.sqrt f1 + Real.sqrt f2))) *
        (Real.sqrt f0 + Real.sqrt f2)⁻¹) := by
  have hs1 := bSqrt_sound hc4.c1 hok1
  have h01d := bDiv_ok hok01
  have hs01 := bDiv_sound hc4.c01 (bAdd_sound hs3.c0 hs1.2 (bInv_ok h01d.2.1)) hok01
  have h12d := bDiv_ok hok12
  have hs12 := bDiv_sound hc4.c12 (bAdd_sound hs1.2 hs3.c2 (bInv_ok h12d.2.1)) hok12
  have h012m := bMul_ok hok012
  have h012s := bSub_ok h012m.1
  have hs012 := bMul_sound
    (bSub_sound hc4.c012 (bMul_sound hs01.2 hs12.2 h012s.2) h012m.1)
    hinv02 hok012
  refine ⟨hs1.1, hs01.1, hs12.1, {
    c1   := hs1.2
    c01  := hs01.2
    c12  := hs12.2
    c012 := hs012
    r01  := by
      have h := hc4.r01
      have hq0 : Real.sqrt f0 * Real.sqrt f0 = f0 := Real.mul_self_sqrt hf0
      have hq1 : Real.sqrt f1 * Real.sqrt f1 = f1 := Real.mul_self_sqrt hs1.1
      field_simp [hs01.1]
      linarith
    r12  := by
      have h := hc4.r12
      have hq1 : Real.sqrt f1 * Real.sqrt f1 = f1 := Real.mul_self_sqrt hs1.1
      have hq2 : Real.sqrt f2 * Real.sqrt f2 = f2 := Real.mul_self_sqrt hf2
      field_simp [hs12.1]
      linarith
    r012 := by
      have h1 := hc4.r01
      have h2 := hc4.r12
      have h3 := hc4.r012
      have hq0 : Real.sqrt f0 ^ 2 = f0 := Real.sq_sqrt hf0
      have hq1 : Real.sqrt f1 ^ 2 = f1 := Real.sq_sqrt hs1.1
      have hq2 : Real.sqrt f2 ^ 2 = f2 := Real.sq_sqrt hf2
      rw [← hq0] at h1
      rw [← hq1] at h1 h2
      rw [← hq2] at h2
      subst hΔ
      field_simp [hs01.1, hs12.1, hs02]
      linear_combination (Real.sqrt f0 + Real.sqrt f1) * (Real.sqrt f1 + Real.sqrt f2) * h3
        - f12 * h1 - f01 * h2
  }⟩

lemma T4B.mulBot2_sound {a3 : T3B} {a4 : T4B} {b3 : T3B} {b4 : T4B}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 g0 g2 g02 g1 g01 g12 g012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (ha3 : T3BSound a3 Δ02 f0 f2 f02)
    (ha4 : T4BSound a4 Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb3 : T3BSound b3 Δ02 g0 g2 g02)
    (hb4 : T4BSound b4 Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012)
    (hok12 : (T4B.mulBot2 a3 a4 b3 b4).1.ok = true)
    (hok012 : (T4B.mulBot2 a3 a4 b3 b4).2.ok = true) :
    (T4B.mulBot2 a3 a4 b3 b4).1.contains (f1 * g12 + f12 * g2) ∧
    (T4B.mulBot2 a3 a4 b3 b4).2.contains (f0 * g012 + f01 * g12 + f012 * g2) ∧
    f2 * g2 - f1 * g1 = (f1 * g12 + f12 * g2) * Δ12 ∧
    (f1 * g12 + f12 * g2) - (f0 * g01 + f01 * g1) = (f0 * g012 + f01 * g12 + f012 * g2) * Δ02 := by
  have h12 := bAdd_ok hok12
  have h012 := bAdd_ok hok012
  have h012a := bAdd_ok h012.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bAdd_sound (bMul_sound ha4.c1 hb4.c12 h12.1) (bMul_sound ha4.c12 hb3.c2 h12.2) hok12
  · exact bAdd_sound
      (bAdd_sound (bMul_sound ha3.c0 hb4.c012 h012a.1) (bMul_sound ha4.c01 hb4.c12 h012a.2) h012.1)
      (bMul_sound ha4.c012 hb3.c2 h012.2) hok012
  · linear_combination f1 * hb4.r12 + g2 * ha4.r12
  · have ha1 := ha4.r01; have ha2 := ha4.r12; have ha3' := ha4.r012
    have hb1 := hb4.r01; have hb2 := hb4.r12; have hb3' := hb4.r012
    subst hΔ
    linear_combination f0 * hb3' + g2 * ha3' + g12 * ha1 + f01 * hb2

/-! #### 5b. `T3A2` and `T4A2` (2D AD Divided Differences) -/

/-- Soundness invariant for `T3A2` over `B ⊆ ℝ × ℝ`. -/
structure T3A2Sound (a : T3A2) (B : ℝ × ℝ → Prop) (Δ02 : ℝ × ℝ → ℝ)
    (f0 f2 f02 f0x f0y f2x f2y f02x f02y : ℝ × ℝ → ℝ) : Prop where
  c0  : A2Sound a.c0 B f0 f0x f0y
  c2  : A2Sound a.c2 B f2 f2x f2y
  c02 : A2Sound a.c02 B f02 f02x f02y
  rel : ∀ p, B p → f2 p - f0 p = f02 p * Δ02 p

/-- Soundness invariant for `T4A2` over `B ⊆ ℝ × ℝ`. -/
structure T4A2Sound (a : T4A2) (B : ℝ × ℝ → Prop) (Δ01 Δ12 Δ02 f0 f2 : ℝ × ℝ → ℝ)
    (f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ) : Prop where
  c1   : A2Sound a.c1 B f1 f1x f1y
  c01  : A2Sound a.c01 B f01 f01x f01y
  c12  : A2Sound a.c12 B f12 f12x f12y
  c012 : A2Sound a.c012 B f012 f012x f012y
  r01  : ∀ p, B p → f1 p - f0 p = f01 p * Δ01 p
  r12  : ∀ p, B p → f2 p - f1 p = f12 p * Δ12 p
  r012 : ∀ p, B p → f12 p - f01 p = f012 p * Δ02 p

lemma T3A2Sound.addConst {a : T3A2} {c : Ball48} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y : ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y) (hc : c.contains k) :
    T3A2Sound (a.addConst c) B Δ02
      (fun p => f0 p + k) (fun p => f2 p + k) f02 f0x f0y f2x f2y f02x f02y where
  c0  := ha.c0.addBall hc
  c2  := ha.c2.addBall hc
  c02 := ha.c02
  rel := fun p hp => by linarith [ha.rel p hp]

lemma T3A2Sound.oneSub {a : T3A2} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y : ℝ × ℝ → ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (hx0 : a.oneSub.c0.dx.ok = true) (hy0 : a.oneSub.c0.dy.ok = true)
    (hx2 : a.oneSub.c2.dx.ok = true) (hy2 : a.oneSub.c2.dy.ok = true)
    (hx02 : a.oneSub.c02.dx.ok = true) (hy02 : a.oneSub.c02.dy.ok = true) :
    T3A2Sound a.oneSub B Δ02
      (fun p => 1 - f0 p) (fun p => 1 - f2 p) (fun p => -f02 p)
      (fun p => -f0x p) (fun p => -f0y p)
      (fun p => -f2x p) (fun p => -f2y p)
      (fun p => -f02x p) (fun p => -f02y p) where
  c0  := A2Sound.subBall b1_contains ha.c0 hx0 hy0
  c2  := A2Sound.subBall b1_contains ha.c2 hx2 hy2
  c02 := ha.c02.neg hx02 hy02
  rel := fun p hp => by linarith [ha.rel p hp]

lemma T3A2Sound.add {a b : T3A2} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y g0 g2 g02 g0x g0y g2x g2y g02x g02y : ℝ × ℝ → ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (hb : T3A2Sound b B Δ02 g0 g2 g02 g0x g0y g2x g2y g02x g02y)
    (hx0 : (a.add b).c0.dx.ok = true) (hy0 : (a.add b).c0.dy.ok = true)
    (hx2 : (a.add b).c2.dx.ok = true) (hy2 : (a.add b).c2.dy.ok = true)
    (hx02 : (a.add b).c02.dx.ok = true) (hy02 : (a.add b).c02.dy.ok = true) :
    T3A2Sound (a.add b) B Δ02
      (fun p => f0 p + g0 p) (fun p => f2 p + g2 p) (fun p => f02 p + g02 p)
      (fun p => f0x p + g0x p) (fun p => f0y p + g0y p)
      (fun p => f2x p + g2x p) (fun p => f2y p + g2y p)
      (fun p => f02x p + g02x p) (fun p => f02y p + g02y p) where
  c0  := ha.c0.add hb.c0 hx0 hy0
  c2  := ha.c2.add hb.c2 hx2 hy2
  c02 := ha.c02.add hb.c02 hx02 hy02
  rel := fun p hp => by linear_combination ha.rel p hp + hb.rel p hp

lemma T3A2Sound.scaleBall {a : T3A2} {c : Ball48} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y : ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y) (hc : c.contains k)
    (hx0 : (a.scaleBall c).c0.dx.ok = true) (hy0 : (a.scaleBall c).c0.dy.ok = true)
    (hx2 : (a.scaleBall c).c2.dx.ok = true) (hy2 : (a.scaleBall c).c2.dy.ok = true)
    (hx02 : (a.scaleBall c).c02.dx.ok = true) (hy02 : (a.scaleBall c).c02.dy.ok = true) :
    T3A2Sound (a.scaleBall c) B Δ02
      (fun p => f0 p * k) (fun p => f2 p * k) (fun p => f02 p * k)
      (fun p => f0x p * k) (fun p => f0y p * k)
      (fun p => f2x p * k) (fun p => f2y p * k)
      (fun p => f02x p * k) (fun p => f02y p * k) where
  c0  := ha.c0.scaleBall hc hx0 hy0
  c2  := ha.c2.scaleBall hc hx2 hy2
  c02 := ha.c02.scaleBall hc hx02 hy02
  rel := fun p hp => by linear_combination k * ha.rel p hp

lemma T3A2Sound.mul {a b : T3A2} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y g0 g2 g02 g0x g0y g2x g2y g02x g02y : ℝ × ℝ → ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (hb : T3A2Sound b B Δ02 g0 g2 g02 g0x g0y g2x g2y g02x g02y)
    (hx0 : (a.mul b).c0.dx.ok = true) (hy0 : (a.mul b).c0.dy.ok = true)
    (hx2 : (a.mul b).c2.dx.ok = true) (hy2 : (a.mul b).c2.dy.ok = true)
    (hx02 : (a.mul b).c02.dx.ok = true) (hy02 : (a.mul b).c02.dy.ok = true) :
    T3A2Sound (a.mul b) B Δ02
      (fun p => f0 p * g0 p) (fun p => f2 p * g2 p) (fun p => f0 p * g02 p + f02 p * g2 p)
      (fun p => f0x p * g0 p + f0 p * g0x p) (fun p => f0y p * g0 p + f0 p * g0y p)
      (fun p => f2x p * g2 p + f2 p * g2x p) (fun p => f2y p * g2 p + f2 p * g2y p)
      (fun p => (f0x p * g02 p + f0 p * g02x p) + (f02x p * g2 p + f02 p * g2x p))
      (fun p => (f0y p * g02 p + f0 p * g02y p) + (f02y p * g2 p + f02 p * g2y p)) := by
  have hx02' := bAdd_ok hx02
  have hy02' := bAdd_ok hy02
  refine {
    c0  := ha.c0.mul hb.c0 hx0 hy0
    c2  := ha.c2.mul hb.c2 hx2 hy2
    c02 := (ha.c0.mul hb.c02 hx02'.1 hy02'.1).add (ha.c02.mul hb.c2 hx02'.2 hy02'.2) hx02 hy02
    rel := fun p hp => by linear_combination f0 p * hb.rel p hp + g2 p * ha.rel p hp
  }

lemma T3A2Sound.sq {a : T3A2} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y : ℝ × ℝ → ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (hx0 : a.sq.c0.dx.ok = true) (hy0 : a.sq.c0.dy.ok = true)
    (hx2 : a.sq.c2.dx.ok = true) (hy2 : a.sq.c2.dy.ok = true)
    (hx02 : a.sq.c02.dx.ok = true) (hy02 : a.sq.c02.dy.ok = true) :
    T3A2Sound a.sq B Δ02
      (fun p => f0 p * f0 p) (fun p => f2 p * f2 p) (fun p => (f0 p + f2 p) * f02 p)
      (fun p => 2 * f0 p * f0x p) (fun p => 2 * f0 p * f0y p)
      (fun p => 2 * f2 p * f2x p) (fun p => 2 * f2 p * f2y p)
      (fun p => (f0x p + f2x p) * f02 p + (f0 p + f2 p) * f02x p)
      (fun p => (f0y p + f2y p) * f02 p + (f0 p + f2 p) * f02y p) := by
  have hx02' := bAdd_ok hx02
  have hmx := bMul_ok hx02'.1
  have hy02' := bAdd_ok hy02
  have hmy := bMul_ok hy02'.1
  refine {
    c0  := ha.c0.sq hx0 hy0
    c2  := ha.c2.sq hx2 hy2
    c02 := (ha.c0.add ha.c2 hmx.1 hmy.1).mul ha.c02 hx02 hy02
    rel := fun p hp => by linear_combination (f0 p + f2 p) * ha.rel p hp
  }

lemma T3A2Sound.inv {a : T3A2} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y : ℝ × ℝ → ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (hx0 : a.inv.c0.dx.ok = true) (hy0 : a.inv.c0.dy.ok = true)
    (hx2 : a.inv.c2.dx.ok = true) (hy2 : a.inv.c2.dy.ok = true)
    (hx02 : a.inv.c02.dx.ok = true) (hy02 : a.inv.c02.dy.ok = true) :
    (∀ p, B p → f0 p ≠ 0 ∧ f2 p ≠ 0) ∧
    T3A2Sound a.inv B Δ02
      (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹) (fun p => -f02 p * (f0 p)⁻¹ * (f2 p)⁻¹)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p)
      (fun p => (-f02x p * (f0 p)⁻¹ + -f02 p * (-((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p)) * (f2 p)⁻¹ +
        (-f02 p * (f0 p)⁻¹) * (-((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p))
      (fun p => (-f02y p * (f0 p)⁻¹ + -f02 p * (-((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)) * (f2 p)⁻¹ +
        (-f02 p * (f0 p)⁻¹) * (-((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p)) := by
  have hx02' := bAdd_ok hx02
  have hx02a := bMul_ok hx02'.1
  have hx02a' := bAdd_ok hx02a.1
  have hx02b := bMul_ok hx02'.2
  have hy02' := bAdd_ok hy02
  have hy02a := bMul_ok hy02'.1
  have hy02a' := bAdd_ok hy02a.1
  have hy02b := bMul_ok hy02'.2
  have hi0 := ha.c0.inv hx0 hy0
  have hi2 := ha.c2.inv hx2 hy2
  have hneg := ha.c02.neg (bMul_ok hx02a'.1).1 (bMul_ok hy02a'.1).1
  have hm1 := hneg.mul hi0 hx02a.1 hy02a.1
  have hm2 := hm1.mul hi2 hx02 hy02
  have hinv0 := bSq_ok (bNeg_ok (bMul_ok hx0).1)
  have hinv2 := bSq_ok (bNeg_ok (bMul_ok hx2).1)
  have hav0 := bInv_ok hinv0
  have hav2 := bInv_ok hinv2
  have hne : ∀ p, B p → f0 p ≠ 0 ∧ f2 p ≠ 0 := fun p hp =>
    ⟨(bInv_sound (ha.c0.val hav0 p hp) hinv0).1, (bInv_sound (ha.c2.val hav2 p hp) hinv2).1⟩
  refine ⟨hne, {
    c0  := hi0
    c2  := hi2
    c02 := hm2
    rel := fun p hp => by
      have h := ha.rel p hp
      have h0 := (hne p hp).1
      have h2 := (hne p hp).2
      field_simp [h0, h2]
      linear_combination -h
  }⟩

lemma T3A2Sound.sqrt {a : T3A2} {B : ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y : ℝ × ℝ → ℝ}
    (ha : T3A2Sound a B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (hx0 : a.sqrt.1.c0.dx.ok = true) (hy0 : a.sqrt.1.c0.dy.ok = true)
    (hx2 : a.sqrt.1.c2.dx.ok = true) (hy2 : a.sqrt.1.c2.dy.ok = true)
    (hx02 : a.sqrt.1.c02.dx.ok = true) (hy02 : a.sqrt.1.c02.dy.ok = true) :
    (∀ p, B p → 0 ≤ f0 p ∧ 0 ≤ f2 p ∧ Real.sqrt (f0 p) + Real.sqrt (f2 p) ≠ 0) ∧
    let s0 := fun p => Real.sqrt (f0 p)
    let s2 := fun p => Real.sqrt (f2 p)
    let s0x := fun p => (2 * s0 p)⁻¹ * f0x p
    let s0y := fun p => (2 * s0 p)⁻¹ * f0y p
    let s2x := fun p => (2 * s2 p)⁻¹ * f2x p
    let s2y := fun p => (2 * s2 p)⁻¹ * f2y p
    let inv02 := fun p => (s0 p + s2 p)⁻¹
    let inv02x := fun p => -((inv02 p) * (inv02 p)) * (s0x p + s2x p)
    let inv02y := fun p => -((inv02 p) * (inv02 p)) * (s0y p + s2y p)
    T3A2Sound a.sqrt.1 B Δ02 s0 s2 (fun p => f02 p * inv02 p)
      s0x s0y s2x s2y
      (fun p => f02x p * inv02 p + f02 p * inv02x p)
      (fun p => f02y p * inv02 p + f02 p * inv02y p) ∧
    A2Sound a.sqrt.2 B inv02 inv02x inv02y := by
  have hx02' := bAdd_ok hx02
  have hxinv := (bMul_ok hx02'.2).2
  have hy02' := bAdd_ok hy02
  have hyinv := (bMul_ok hy02'.2).2
  have hs0 := ha.c0.sqrt hx0 hy0
  have hs2 := ha.c2.sqrt hx2 hy2
  have hsum_add_x := (bMul_ok hxinv).2
  have hsum_add_y := (bMul_ok hyinv).2
  have hsum := hs0.add hs2 hsum_add_x hsum_add_y
  have hinv02 := hsum.inv hxinv hyinv
  have hm02 := ha.c02.mul hinv02 hx02 hy02
  have hav0 := bSqrt_ok (bMul_ok (bInv_ok (bMul_ok hx0).1)).2
  have hav2 := bSqrt_ok (bMul_ok (bInv_ok (bMul_ok hx2).1)).2
  have hinv_v := bSq_ok (bNeg_ok (bMul_ok hxinv).1)
  have hav_sum := bInv_ok hinv_v
  have hav_sum' := bAdd_ok hav_sum
  have hdom : ∀ p, B p → 0 ≤ f0 p ∧ 0 ≤ f2 p ∧ Real.sqrt (f0 p) + Real.sqrt (f2 p) ≠ 0 := by
    intro p hp
    have h0 := bSqrt_sound (ha.c0.val hav0 p hp) hav_sum'.1
    have h2 := bSqrt_sound (ha.c2.val hav2 p hp) hav_sum'.2
    have hne := (bInv_sound (bAdd_sound h0.2 h2.2 hav_sum) hinv_v).1
    exact ⟨h0.1, h2.1, hne⟩
  refine ⟨hdom, {
    c0  := hs0
    c2  := hs2
    c02 := hm02
    rel := fun p hp => by
      have ⟨h0, h2, hne⟩ := hdom p hp
      have h := ha.rel p hp
      have hq0 : Real.sqrt (f0 p) * Real.sqrt (f0 p) = f0 p := Real.mul_self_sqrt h0
      have hq2 : Real.sqrt (f2 p) * Real.sqrt (f2 p) = f2 p := Real.mul_self_sqrt h2
      field_simp [hne]
      linarith
  }, hinv02⟩

lemma T4A2Sound.addConst {a4 : T4A2} {c : Ball48} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ}
    {k : ℝ}
    (ha : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hc : c.contains k) :
    T4A2Sound (a4.addConst c) B Δ01 Δ12 Δ02
      (fun p => f0 p + k) (fun p => f2 p + k) (fun p => f1 p + k)
      f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y where
  c1   := ha.c1.addBall hc
  c01  := ha.c01
  c12  := ha.c12
  c012 := ha.c012
  r01  := fun p hp => by linarith [ha.r01 p hp]
  r12  := fun p hp => by linarith [ha.r12 p hp]
  r012 := ha.r012

lemma T4A2Sound.oneSub {a4 : T4A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ}
    (ha : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hx1 : a4.oneSub.c1.dx.ok = true) (hy1 : a4.oneSub.c1.dy.ok = true)
    (hx01 : a4.oneSub.c01.dx.ok = true) (hy01 : a4.oneSub.c01.dy.ok = true)
    (hx12 : a4.oneSub.c12.dx.ok = true) (hy12 : a4.oneSub.c12.dy.ok = true)
    (hx012 : a4.oneSub.c012.dx.ok = true) (hy012 : a4.oneSub.c012.dy.ok = true) :
    T4A2Sound a4.oneSub B Δ01 Δ12 Δ02
      (fun p => 1 - f0 p) (fun p => 1 - f2 p) (fun p => 1 - f1 p)
      (fun p => -f01 p) (fun p => -f12 p) (fun p => -f012 p)
      (fun p => -f1x p) (fun p => -f1y p)
      (fun p => -f01x p) (fun p => -f01y p)
      (fun p => -f12x p) (fun p => -f12y p)
      (fun p => -f012x p) (fun p => -f012y p) where
  c1   := A2Sound.subBall b1_contains ha.c1 hx1 hy1
  c01  := ha.c01.neg hx01 hy01
  c12  := ha.c12.neg hx12 hy12
  c012 := ha.c012.neg hx012 hy012
  r01  := fun p hp => by linarith [ha.r01 p hp]
  r12  := fun p hp => by linarith [ha.r12 p hp]
  r012 := fun p hp => by linarith [ha.r012 p hp]

lemma T4A2Sound.add {a4 b4 : T4A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y
      g0 g2 g1 g01 g12 g012 g1x g1y g01x g01y g12x g12y g012x g012y : ℝ × ℝ → ℝ}
    (ha : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hb : T4A2Sound b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012 g1x g1y g01x g01y g12x g12y g012x g012y)
    (hx1 : (a4.add b4).c1.dx.ok = true) (hy1 : (a4.add b4).c1.dy.ok = true)
    (hx01 : (a4.add b4).c01.dx.ok = true) (hy01 : (a4.add b4).c01.dy.ok = true)
    (hx12 : (a4.add b4).c12.dx.ok = true) (hy12 : (a4.add b4).c12.dy.ok = true)
    (hx012 : (a4.add b4).c012.dx.ok = true) (hy012 : (a4.add b4).c012.dy.ok = true) :
    T4A2Sound (a4.add b4) B Δ01 Δ12 Δ02
      (fun p => f0 p + g0 p) (fun p => f2 p + g2 p) (fun p => f1 p + g1 p)
      (fun p => f01 p + g01 p) (fun p => f12 p + g12 p) (fun p => f012 p + g012 p)
      (fun p => f1x p + g1x p) (fun p => f1y p + g1y p)
      (fun p => f01x p + g01x p) (fun p => f01y p + g01y p)
      (fun p => f12x p + g12x p) (fun p => f12y p + g12y p)
      (fun p => f012x p + g012x p) (fun p => f012y p + g012y p) where
  c1   := ha.c1.add hb.c1 hx1 hy1
  c01  := ha.c01.add hb.c01 hx01 hy01
  c12  := ha.c12.add hb.c12 hx12 hy12
  c012 := ha.c012.add hb.c012 hx012 hy012
  r01  := fun p hp => by linear_combination ha.r01 p hp + hb.r01 p hp
  r12  := fun p hp => by linear_combination ha.r12 p hp + hb.r12 p hp
  r012 := fun p hp => by linear_combination ha.r012 p hp + hb.r012 p hp

lemma T4A2Sound.scaleBall {a4 : T4A2} {c : Ball48} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ}
    {k : ℝ}
    (ha : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hc : c.contains k)
    (hx1 : (a4.scaleBall c).c1.dx.ok = true) (hy1 : (a4.scaleBall c).c1.dy.ok = true)
    (hx01 : (a4.scaleBall c).c01.dx.ok = true) (hy01 : (a4.scaleBall c).c01.dy.ok = true)
    (hx12 : (a4.scaleBall c).c12.dx.ok = true) (hy12 : (a4.scaleBall c).c12.dy.ok = true)
    (hx012 : (a4.scaleBall c).c012.dx.ok = true) (hy012 : (a4.scaleBall c).c012.dy.ok = true) :
    T4A2Sound (a4.scaleBall c) B Δ01 Δ12 Δ02
      (fun p => f0 p * k) (fun p => f2 p * k) (fun p => f1 p * k)
      (fun p => f01 p * k) (fun p => f12 p * k) (fun p => f012 p * k)
      (fun p => f1x p * k) (fun p => f1y p * k)
      (fun p => f01x p * k) (fun p => f01y p * k)
      (fun p => f12x p * k) (fun p => f12y p * k)
      (fun p => f012x p * k) (fun p => f012y p * k) where
  c1   := ha.c1.scaleBall hc hx1 hy1
  c01  := ha.c01.scaleBall hc hx01 hy01
  c12  := ha.c12.scaleBall hc hx12 hy12
  c012 := ha.c012.scaleBall hc hx012 hy012
  r01  := fun p hp => by linear_combination k * ha.r01 p hp
  r12  := fun p hp => by linear_combination k * ha.r12 p hp
  r012 := fun p hp => by linear_combination k * ha.r012 p hp

lemma T4A2Sound.mul {a3 : T3A2} {a4 : T4A2} {b3 : T3A2} {b4 : T4A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y
      g0 g2 g02 g0x g0y g2x g2y g02x g02y g1 g01 g12 g012 g1x g1y g01x g01y g12x g12y g012x g012y :
      ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A2Sound a3 B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (ha4 : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hb3 : T3A2Sound b3 B Δ02 g0 g2 g02 g0x g0y g2x g2y g02x g02y)
    (hb4 : T4A2Sound b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012 g1x g1y g01x g01y g12x g12y g012x g012y)
    (hx1 : (T4A2.mul a3 a4 b3 b4).c1.dx.ok = true) (hy1 : (T4A2.mul a3 a4 b3 b4).c1.dy.ok = true)
    (hx01 : (T4A2.mul a3 a4 b3 b4).c01.dx.ok = true) (hy01 : (T4A2.mul a3 a4 b3 b4).c01.dy.ok = true)
    (hx12 : (T4A2.mul a3 a4 b3 b4).c12.dx.ok = true) (hy12 : (T4A2.mul a3 a4 b3 b4).c12.dy.ok = true)
    (hx012 : (T4A2.mul a3 a4 b3 b4).c012.dx.ok = true) (hy012 : (T4A2.mul a3 a4 b3 b4).c012.dy.ok = true) :
    T4A2Sound (T4A2.mul a3 a4 b3 b4) B Δ01 Δ12 Δ02
      (fun p => f0 p * g0 p) (fun p => f2 p * g2 p) (fun p => f1 p * g1 p)
      (fun p => f0 p * g01 p + f01 p * g1 p)
      (fun p => f1 p * g12 p + f12 p * g2 p)
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p)
      (fun p => f1x p * g1 p + f1 p * g1x p)
      (fun p => f1y p * g1 p + f1 p * g1y p)
      (fun p => (f0x p * g01 p + f0 p * g01x p) + (f01x p * g1 p + f01 p * g1x p))
      (fun p => (f0y p * g01 p + f0 p * g01y p) + (f01y p * g1 p + f01 p * g1y p))
      (fun p => (f1x p * g12 p + f1 p * g12x p) + (f12x p * g2 p + f12 p * g2x p))
      (fun p => (f1y p * g12 p + f1 p * g12y p) + (f12y p * g2 p + f12 p * g2y p))
      (fun p => ((f0x p * g012 p + f0 p * g012x p) + (f01x p * g12 p + f01 p * g12x p)) +
        (f012x p * g2 p + f012 p * g2x p))
      (fun p => ((f0y p * g012 p + f0 p * g012y p) + (f01y p * g12 p + f01 p * g12y p)) +
        (f012y p * g2 p + f012 p * g2y p)) := by
  have hx01' := bAdd_ok hx01; have hy01' := bAdd_ok hy01
  have hx12' := bAdd_ok hx12; have hy12' := bAdd_ok hy12
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1
  refine {
    c1   := ha4.c1.mul hb4.c1 hx1 hy1
    c01  := (ha3.c0.mul hb4.c01 hx01'.1 hy01'.1).add (ha4.c01.mul hb4.c1 hx01'.2 hy01'.2) hx01 hy01
    c12  := (ha4.c1.mul hb4.c12 hx12'.1 hy12'.1).add (ha4.c12.mul hb3.c2 hx12'.2 hy12'.2) hx12 hy12
    c012 := ((ha3.c0.mul hb4.c012 hx012a.1 hy012a.1).add
        (ha4.c01.mul hb4.c12 hx012a.2 hy012a.2) hx012'.1 hy012'.1).add
        (ha4.c012.mul hb3.c2 hx012'.2 hy012'.2) hx012 hy012
    r01  := fun p hp => by linear_combination f0 p * hb4.r01 p hp + g1 p * ha4.r01 p hp
    r12  := fun p hp => by linear_combination f1 p * hb4.r12 p hp + g2 p * ha4.r12 p hp
    r012 := fun p hp => by
      have hΔp := hΔ p hp
      have ha1 := ha4.r01 p hp; have ha2 := ha4.r12 p hp; have ha3' := ha4.r012 p hp
      have hb1 := hb4.r01 p hp; have hb2 := hb4.r12 p hp; have hb3' := hb4.r012 p hp
      rw [hΔp] at ha3' hb3' ⊢
      linear_combination f0 p * hb3' + g2 p * ha3' + g12 p * ha1 + f01 p * hb2
  }

lemma T4A2Sound.sq {a3 : T3A2} {a4 : T4A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y
      f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A2Sound a3 B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (ha4 : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hx1 : (T4A2.sq a3 a4).c1.dx.ok = true) (hy1 : (T4A2.sq a3 a4).c1.dy.ok = true)
    (hx01 : (T4A2.sq a3 a4).c01.dx.ok = true) (hy01 : (T4A2.sq a3 a4).c01.dy.ok = true)
    (hx12 : (T4A2.sq a3 a4).c12.dx.ok = true) (hy12 : (T4A2.sq a3 a4).c12.dy.ok = true)
    (hx012 : (T4A2.sq a3 a4).c012.dx.ok = true) (hy012 : (T4A2.sq a3 a4).c012.dy.ok = true) :
    T4A2Sound (T4A2.sq a3 a4) B Δ01 Δ12 Δ02
      (fun p => f0 p * f0 p) (fun p => f2 p * f2 p) (fun p => f1 p * f1 p)
      (fun p => (f0 p + f1 p) * f01 p)
      (fun p => (f1 p + f2 p) * f12 p)
      (fun p => (f0 p + f2 p) * f012 p + f01 p * f12 p)
      (fun p => 2 * f1 p * f1x p) (fun p => 2 * f1 p * f1y p)
      (fun p => (f0x p + f1x p) * f01 p + (f0 p + f1 p) * f01x p)
      (fun p => (f0y p + f1y p) * f01 p + (f0 p + f1 p) * f01y p)
      (fun p => (f1x p + f2x p) * f12 p + (f1 p + f2 p) * f12x p)
      (fun p => (f1y p + f2y p) * f12 p + (f1 p + f2 p) * f12y p)
      (fun p => ((f0x p + f2x p) * f012 p + (f0 p + f2 p) * f012x p) +
        (f01x p * f12 p + f01 p * f12x p))
      (fun p => ((f0y p + f2y p) * f012 p + (f0 p + f2 p) * f012y p) +
        (f01y p * f12 p + f01 p * f12y p)) := by
  have hx01' := bAdd_ok hx01; have hx01m := bMul_ok hx01'.1
  have hy01' := bAdd_ok hy01; have hy01m := bMul_ok hy01'.1
  have hx12' := bAdd_ok hx12; have hx12m := bMul_ok hx12'.1
  have hy12' := bAdd_ok hy12; have hy12m := bMul_ok hy12'.1
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1; have hx012am := bMul_ok hx012a.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1; have hy012am := bMul_ok hy012a.1
  refine {
    c1   := ha4.c1.sq hx1 hy1
    c01  := (ha3.c0.add ha4.c1 hx01m.1 hy01m.1).mul ha4.c01 hx01 hy01
    c12  := (ha4.c1.add ha3.c2 hx12m.1 hy12m.1).mul ha4.c12 hx12 hy12
    c012 := ((ha3.c0.add ha3.c2 hx012am.1 hy012am.1).mul ha4.c012 hx012'.1 hy012'.1).add
              (ha4.c01.mul ha4.c12 hx012'.2 hy012'.2) hx012 hy012
    r01  := fun p hp => by linear_combination (f0 p + f1 p) * ha4.r01 p hp
    r12  := fun p hp => by linear_combination (f1 p + f2 p) * ha4.r12 p hp
    r012 := fun p hp => by
      have hΔp := hΔ p hp
      have h1 := ha4.r01 p hp; have h2 := ha4.r12 p hp; have h3 := ha4.r012 p hp
      rw [hΔp] at h3 ⊢
      linear_combination (f0 p + f2 p) * h3 + f12 p * h1 + f01 p * h2
  }

lemma T4A2Sound.inv {c4 : T4A2} {i3 : T3A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y
      f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (hi3 : T3A2Sound i3 B Δ02 (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹)
      (fun p => -f02 p * (f0 p)⁻¹ * (f2 p)⁻¹)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p) (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p) (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p)
      f02x f02y)
    (hc4 : T4A2Sound c4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hf0 : ∀ p, B p → f0 p ≠ 0) (hf2 : ∀ p, B p → f2 p ≠ 0)
    (hx1 : (T4A2.inv c4 i3).c1.dx.ok = true) (hy1 : (T4A2.inv c4 i3).c1.dy.ok = true)
    (hx01 : (T4A2.inv c4 i3).c01.dx.ok = true) (hy01 : (T4A2.inv c4 i3).c01.dy.ok = true)
    (hx12 : (T4A2.inv c4 i3).c12.dx.ok = true) (hy12 : (T4A2.inv c4 i3).c12.dy.ok = true)
    (hx012 : (T4A2.inv c4 i3).c012.dx.ok = true) (hy012 : (T4A2.inv c4 i3).c012.dy.ok = true) :
    (∀ p, B p → f1 p ≠ 0) ∧
    let i1 := fun p => (f1 p)⁻¹
    let i1x := fun p => -(i1 p * i1 p) * f1x p
    let i1y := fun p => -(i1 p * i1 p) * f1y p
    let i0x := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p
    let i0y := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p
    let i2x := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p
    let i2y := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p
    let i01 := fun p => (-f01 p * (f0 p)⁻¹) * i1 p
    let i01x := fun p => (-f01x p * (f0 p)⁻¹ + -f01 p * i0x p) * i1 p + (-f01 p * (f0 p)⁻¹) * i1x p
    let i01y := fun p => (-f01y p * (f0 p)⁻¹ + -f01 p * i0y p) * i1 p + (-f01 p * (f0 p)⁻¹) * i1y p
    let i12 := fun p => (-f12 p * i1 p) * (f2 p)⁻¹
    let i12x := fun p => (-f12x p * i1 p + -f12 p * i1x p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2x p
    let i12y := fun p => (-f12y p * i1 p + -f12 p * i1y p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2y p
    let i012 := fun p => -(f0 p)⁻¹ * (f01 p * i12 p + f012 p * (f2 p)⁻¹)
    let i012x := fun p => -i0x p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01x p * i12 p + f01 p * i12x p) + (f012x p * (f2 p)⁻¹ + f012 p * i2x p))
    let i012y := fun p => -i0y p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01y p * i12 p + f01 p * i12y p) + (f012y p * (f2 p)⁻¹ + f012 p * i2y p))
    T4A2Sound (T4A2.inv c4 i3) B Δ01 Δ12 Δ02 (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹)
      i1 i01 i12 i012 i1x i1y i01x i01y i12x i12y i012x i012y := by
  have hx01' := bAdd_ok hx01; have hx01a := bAdd_ok (bMul_ok hx01'.1).1
  have hy01' := bAdd_ok hy01; have hy01a := bAdd_ok (bMul_ok hy01'.1).1
  have hx12' := bAdd_ok hx12; have hx12a := bAdd_ok (bMul_ok hx12'.1).1
  have hy12' := bAdd_ok hy12; have hy12a := bAdd_ok (bMul_ok hy12'.1).1
  have hx012' := bAdd_ok hx012
  have hx012b := bAdd_ok (bMul_ok hx012'.2).2
  have hx012ba := bAdd_ok hx012b.1; have hx012bb := bAdd_ok hx012b.2
  have hy012' := bAdd_ok hy012
  have hy012b := bAdd_ok (bMul_ok hy012'.2).2
  have hy012ba := bAdd_ok hy012b.1; have hy012bb := bAdd_ok hy012b.2
  have hi1 := hc4.c1.inv hx1 hy1
  have hinv1 := bSq_ok (bNeg_ok (bMul_ok hx1).1)
  have hav1 := bInv_ok hinv1
  have hf1 : ∀ p, B p → f1 p ≠ 0 := fun p hp => (bInv_sound (hc4.c1.val hav1 p hp) hinv1).1
  have hneg01 := hc4.c01.neg (bMul_ok hx01a.1).1 (bMul_ok hy01a.1).1
  have hneg12 := hc4.c12.neg (bMul_ok hx12a.1).1 (bMul_ok hy12a.1).1
  have hnegi0 := hi3.c0.neg (bMul_ok hx012'.1).1 (bMul_ok (bAdd_ok hy012).1).1
  have hi01 := (hneg01.mul hi3.c0 (bMul_ok hx01'.1).1 (bMul_ok hy01'.1).1).mul hi1 hx01 hy01
  have hi12 := (hneg12.mul hi1 (bMul_ok hx12'.1).1 (bMul_ok hy12'.1).1).mul hi3.c2 hx12 hy12
  have hi012 := hnegi0.mul
    ((hc4.c01.mul hi12 hx012b.1 hy012b.1).add (hc4.c012.mul hi3.c2 hx012b.2 hy012b.2)
      (bMul_ok hx012'.2).2 (bMul_ok hy012'.2).2)
    hx012 hy012
  refine ⟨hf1, {
    c1   := hi1
    c01  := hi01
    c12  := hi12
    c012 := hi012
    r01  := fun p hp => by
      have h := hc4.r01 p hp
      field_simp [hf0 p hp, hf1 p hp]
      linear_combination -h
    r12  := fun p hp => by
      have h := hc4.r12 p hp
      field_simp [hf1 p hp, hf2 p hp]
      linear_combination -h
    r012 := fun p hp => by
      have hΔp := hΔ p hp
      have h1 := hc4.r01 p hp; have h2 := hc4.r12 p hp; have h3 := hc4.r012 p hp
      rw [hΔp] at h3 ⊢
      field_simp [hf0 p hp, hf1 p hp, hf2 p hp]
      linear_combination f12 p * h1 + f01 p * h2 - f1 p * h3
  }⟩

lemma T4A2Sound.sqrt {c4 : T4A2} {s3 : T3A2} {inv02 : A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y
      f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (hs3 : T3A2Sound s3 B Δ02 (fun p => Real.sqrt (f0 p)) (fun p => Real.sqrt (f2 p))
      (fun p => f02 p * (Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)
      (fun p => (2 * Real.sqrt (f0 p))⁻¹ * f0x p) (fun p => (2 * Real.sqrt (f0 p))⁻¹ * f0y p)
      (fun p => (2 * Real.sqrt (f2 p))⁻¹ * f2x p) (fun p => (2 * Real.sqrt (f2 p))⁻¹ * f2y p)
      f02x f02y)
    (hinv02 : A2Sound inv02 B (fun p => (Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)
      (fun p => -(((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹) *
        ((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)) *
        ((2 * Real.sqrt (f0 p))⁻¹ * f0x p + (2 * Real.sqrt (f2 p))⁻¹ * f2x p))
      (fun p => -(((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹) *
        ((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)) *
        ((2 * Real.sqrt (f0 p))⁻¹ * f0y p + (2 * Real.sqrt (f2 p))⁻¹ * f2y p)))
    (hc4 : T4A2Sound c4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hf0 : ∀ p, B p → 0 ≤ f0 p) (hf2 : ∀ p, B p → 0 ≤ f2 p)
    (hs02 : ∀ p, B p → Real.sqrt (f0 p) + Real.sqrt (f2 p) ≠ 0)
    (hx1 : (T4A2.sqrt c4 s3 inv02).c1.dx.ok = true) (hy1 : (T4A2.sqrt c4 s3 inv02).c1.dy.ok = true)
    (hx01 : (T4A2.sqrt c4 s3 inv02).c01.dx.ok = true) (hy01 : (T4A2.sqrt c4 s3 inv02).c01.dy.ok = true)
    (hx12 : (T4A2.sqrt c4 s3 inv02).c12.dx.ok = true) (hy12 : (T4A2.sqrt c4 s3 inv02).c12.dy.ok = true)
    (hx012 : (T4A2.sqrt c4 s3 inv02).c012.dx.ok = true) (hy012 : (T4A2.sqrt c4 s3 inv02).c012.dy.ok = true) :
    (∀ p, B p → 0 ≤ f1 p ∧ Real.sqrt (f0 p) + Real.sqrt (f1 p) ≠ 0 ∧
      Real.sqrt (f1 p) + Real.sqrt (f2 p) ≠ 0) ∧
    let s0 := fun p => Real.sqrt (f0 p)
    let s1 := fun p => Real.sqrt (f1 p)
    let s2 := fun p => Real.sqrt (f2 p)
    let s0x := fun p => (2 * s0 p)⁻¹ * f0x p
    let s0y := fun p => (2 * s0 p)⁻¹ * f0y p
    let s1x := fun p => (2 * s1 p)⁻¹ * f1x p
    let s1y := fun p => (2 * s1 p)⁻¹ * f1y p
    let s2x := fun p => (2 * s2 p)⁻¹ * f2x p
    let s2y := fun p => (2 * s2 p)⁻¹ * f2y p
    let sum01 := fun p => s0 p + s1 p
    let sum12 := fun p => s1 p + s2 p
    let inv02f := fun p => (s0 p + s2 p)⁻¹
    let inv02x := fun p => -(inv02f p * inv02f p) * (s0x p + s2x p)
    let inv02y := fun p => -(inv02f p * inv02f p) * (s0y p + s2y p)
    let s01 := fun p => f01 p / sum01 p
    let s01x := fun p => f01x p * (sum01 p)⁻¹ + f01 p * (-((sum01 p)⁻¹ * (sum01 p)⁻¹) * (s0x p + s1x p))
    let s01y := fun p => f01y p * (sum01 p)⁻¹ + f01 p * (-((sum01 p)⁻¹ * (sum01 p)⁻¹) * (s0y p + s1y p))
    let s12 := fun p => f12 p / sum12 p
    let s12x := fun p => f12x p * (sum12 p)⁻¹ + f12 p * (-((sum12 p)⁻¹ * (sum12 p)⁻¹) * (s1x p + s2x p))
    let s12y := fun p => f12y p * (sum12 p)⁻¹ + f12 p * (-((sum12 p)⁻¹ * (sum12 p)⁻¹) * (s1y p + s2y p))
    let s012 := fun p => (f012 p - s01 p * s12 p) * inv02f p
    let s012x := fun p => (f012x p - (s01x p * s12 p + s01 p * s12x p)) * inv02f p +
      (f012 p - s01 p * s12 p) * inv02x p
    let s012y := fun p => (f012y p - (s01y p * s12 p + s01 p * s12y p)) * inv02f p +
      (f012 p - s01 p * s12 p) * inv02y p
    T4A2Sound (T4A2.sqrt c4 s3 inv02) B Δ01 Δ12 Δ02 s0 s2 s1 s01 s12 s012
      s1x s1y s01x s01y s12x s12y s012x s012y := by
  have hx01' := bAdd_ok hx01; have hx01sum := (bMul_ok (bMul_ok hx01'.2).2).2
  have hy01' := bAdd_ok hy01; have hy01sum := (bMul_ok (bMul_ok hy01'.2).2).2
  have hx12' := bAdd_ok hx12; have hx12sum := (bMul_ok (bMul_ok hx12'.2).2).2
  have hy12' := bAdd_ok hy12; have hy12sum := (bMul_ok (bMul_ok hy12'.2).2).2
  have hx012' := bAdd_ok hx012; have hx012s := bSub_ok (bMul_ok hx012'.1).1
  have hy012' := bAdd_ok hy012; have hy012s := bSub_ok (bMul_ok hy012'.1).1
  have hs1 := hc4.c1.sqrt hx1 hy1
  have hs01 := hc4.c01.div (hs3.c0.add hs1 hx01sum hy01sum) hx01 hy01
  have hs12 := hc4.c12.div (hs1.add hs3.c2 hx12sum hy12sum) hx12 hy12
  have hprod := hs01.mul hs12 hx012s.2 hy012s.2
  have hdiff := hc4.c012.sub hprod (bMul_ok hx012'.1).1 (bMul_ok hy012'.1).1
  have hs012 := hdiff.mul hinv02 hx012 hy012
  have hav1 := (bMul_ok (bInv_ok (bMul_ok hx1).1)).2
  have hinv01 := bSq_ok (bNeg_ok (bMul_ok (bMul_ok hx01'.2).2).1)
  have hinv12 := bSq_ok (bNeg_ok (bMul_ok (bMul_ok hx12'.2).2).1)
  have hsum01_v := bInv_ok hinv01
  have hsum12_v := bInv_ok hinv12
  have hdom : ∀ p, B p → 0 ≤ f1 p ∧ Real.sqrt (f0 p) + Real.sqrt (f1 p) ≠ 0 ∧
      Real.sqrt (f1 p) + Real.sqrt (f2 p) ≠ 0 := by
    intro p hp
    have h1 := bSqrt_sound (hc4.c1.val (bSqrt_ok hav1) p hp) hav1
    have hne01 := (bInv_sound (bAdd_sound (hs3.c0.val (bAdd_ok hsum01_v).1 p hp) h1.2 hsum01_v) hinv01).1
    have hne12 := (bInv_sound (bAdd_sound h1.2 (hs3.c2.val (bAdd_ok hsum12_v).2 p hp) hsum12_v) hinv12).1
    exact ⟨h1.1, hne01, hne12⟩
  refine ⟨hdom, {
    c1   := hs1
    c01  := hs01
    c12  := hs12
    c012 := hs012
    r01  := fun p hp => by
      have ⟨h1, hne01, _⟩ := hdom p hp
      have h := hc4.r01 p hp
      have hq0 : Real.sqrt (f0 p) * Real.sqrt (f0 p) = f0 p := Real.mul_self_sqrt (hf0 p hp)
      have hq1 : Real.sqrt (f1 p) * Real.sqrt (f1 p) = f1 p := Real.mul_self_sqrt h1
      field_simp [hne01]
      linarith
    r12  := fun p hp => by
      have ⟨h1, _, hne12⟩ := hdom p hp
      have h := hc4.r12 p hp
      have hq1 : Real.sqrt (f1 p) * Real.sqrt (f1 p) = f1 p := Real.mul_self_sqrt h1
      have hq2 : Real.sqrt (f2 p) * Real.sqrt (f2 p) = f2 p := Real.mul_self_sqrt (hf2 p hp)
      field_simp [hne12]
      linarith
    r012 := fun p hp => by
      have ⟨h1, hne01, hne12⟩ := hdom p hp
      have hne02 := hs02 p hp
      have hΔp := hΔ p hp
      have hr1 := hc4.r01 p hp; have hr2 := hc4.r12 p hp; have hr3 := hc4.r012 p hp
      have hq0 : Real.sqrt (f0 p) ^ 2 = f0 p := Real.sq_sqrt (hf0 p hp)
      have hq1 : Real.sqrt (f1 p) ^ 2 = f1 p := Real.sq_sqrt h1
      have hq2 : Real.sqrt (f2 p) ^ 2 = f2 p := Real.sq_sqrt (hf2 p hp)
      rw [← hq0] at hr1
      rw [← hq1] at hr1 hr2
      rw [← hq2] at hr2
      rw [hΔp] at hr3 ⊢
      field_simp [hne01, hne12, hne02]
      linear_combination (Real.sqrt (f0 p) + Real.sqrt (f1 p)) *
          (Real.sqrt (f1 p) + Real.sqrt (f2 p)) * hr3
        - f12 p * hr1 - f01 p * hr2
  }⟩

lemma T4A2.mulBot2_sound {a3 : T3A2} {a4 : T4A2} {b3 : T3A2} {b4 : T4A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y
      g0 g2 g02 g0x g0y g2x g2y g02x g02y g1 g01 g12 g012 g1x g1y g01x g01y g12x g12y g012x g012y :
      ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A2Sound a3 B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (ha4 : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hb3 : T3A2Sound b3 B Δ02 g0 g2 g02 g0x g0y g2x g2y g02x g02y)
    (hb4 : T4A2Sound b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012 g1x g1y g01x g01y g12x g12y g012x g012y)
    (hx12 : (T4A2.mulBot2 a3 a4 b3 b4).1.dx.ok = true)
    (hy12 : (T4A2.mulBot2 a3 a4 b3 b4).1.dy.ok = true)
    (hx012 : (T4A2.mulBot2 a3 a4 b3 b4).2.dx.ok = true)
    (hy012 : (T4A2.mulBot2 a3 a4 b3 b4).2.dy.ok = true) :
    A2Sound (T4A2.mulBot2 a3 a4 b3 b4).1 B
      (fun p => f1 p * g12 p + f12 p * g2 p)
      (fun p => (f1x p * g12 p + f1 p * g12x p) + (f12x p * g2 p + f12 p * g2x p))
      (fun p => (f1y p * g12 p + f1 p * g12y p) + (f12y p * g2 p + f12 p * g2y p)) ∧
    A2Sound (T4A2.mulBot2 a3 a4 b3 b4).2 B
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p)
      (fun p => ((f0x p * g012 p + f0 p * g012x p) + (f01x p * g12 p + f01 p * g12x p)) +
        (f012x p * g2 p + f012 p * g2x p))
      (fun p => ((f0y p * g012 p + f0 p * g012y p) + (f01y p * g12 p + f01 p * g12y p)) +
        (f012y p * g2 p + f012 p * g2y p)) ∧
    (∀ p, B p → f2 p * g2 p - f1 p * g1 p = (f1 p * g12 p + f12 p * g2 p) * Δ12 p) ∧
    (∀ p, B p → (f1 p * g12 p + f12 p * g2 p) - (f0 p * g01 p + f01 p * g1 p) =
      ((f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) * Δ02 p) := by
  have hx12' := bAdd_ok hx12; have hy12' := bAdd_ok hy12
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1
  refine ⟨
    (ha4.c1.mul hb4.c12 hx12'.1 hy12'.1).add (ha4.c12.mul hb3.c2 hx12'.2 hy12'.2) hx12 hy12,
    ((ha3.c0.mul hb4.c012 hx012a.1 hy012a.1).add
        (ha4.c01.mul hb4.c12 hx012a.2 hy012a.2) hx012'.1 hy012'.1).add
      (ha4.c012.mul hb3.c2 hx012'.2 hy012'.2) hx012 hy012,
    fun p hp => by linear_combination f1 p * hb4.r12 p hp + g2 p * ha4.r12 p hp,
    fun p hp => by
      have hΔp := hΔ p hp
      have ha1 := ha4.r01 p hp; have ha2 := ha4.r12 p hp; have ha3' := ha4.r012 p hp
      have hb1 := hb4.r01 p hp; have hb2 := hb4.r12 p hp; have hb3' := hb4.r012 p hp
      rw [hΔp] at ha3' hb3' ⊢
      linear_combination f0 p * hb3' + g2 p * ha3' + g12 p * ha1 + f01 p * hb2⟩

lemma T4A2.mulBot2C_sound {a3 : T3A2} {a4 : T4A2} {b3c2 b4c12 b4c012 : A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 : ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f2x f2y f02x f02y f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y
      g0 g1 g01 g2 g12 g012 g2x g2y g12x g12y g012x g012y : ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A2Sound a3 B Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y)
    (ha4 : T4A2Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hb3c2 : A2Sound b3c2 B g2 g2x g2y)
    (hb4c12 : A2Sound b4c12 B g12 g12x g12y)
    (hb4c012 : A2Sound b4c012 B g012 g012x g012y)
    (hg01 : ∀ p, B p → g1 p - g0 p = g01 p * Δ01 p)
    (hg12 : ∀ p, B p → g2 p - g1 p = g12 p * Δ12 p)
    (hg012 : ∀ p, B p → g12 p - g01 p = g012 p * Δ02 p)
    (hx12 : (T4A2.mulBot2C a3 a4 b3c2 b4c12 b4c012).1.dx.ok = true)
    (hy12 : (T4A2.mulBot2C a3 a4 b3c2 b4c12 b4c012).1.dy.ok = true)
    (hx012 : (T4A2.mulBot2C a3 a4 b3c2 b4c12 b4c012).2.dx.ok = true)
    (hy012 : (T4A2.mulBot2C a3 a4 b3c2 b4c12 b4c012).2.dy.ok = true) :
    A2Sound (T4A2.mulBot2C a3 a4 b3c2 b4c12 b4c012).1 B
      (fun p => f1 p * g12 p + f12 p * g2 p)
      (fun p => (f1x p * g12 p + f1 p * g12x p) + (f12x p * g2 p + f12 p * g2x p))
      (fun p => (f1y p * g12 p + f1 p * g12y p) + (f12y p * g2 p + f12 p * g2y p)) ∧
    A2Sound (T4A2.mulBot2C a3 a4 b3c2 b4c12 b4c012).2 B
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p)
      (fun p => ((f0x p * g012 p + f0 p * g012x p) + (f01x p * g12 p + f01 p * g12x p)) +
        (f012x p * g2 p + f012 p * g2x p))
      (fun p => ((f0y p * g012 p + f0 p * g012y p) + (f01y p * g12 p + f01 p * g12y p)) +
        (f012y p * g2 p + f012 p * g2y p)) ∧
    (∀ p, B p → f2 p * g2 p - f1 p * g1 p = (f1 p * g12 p + f12 p * g2 p) * Δ12 p) ∧
    (∀ p, B p → (f1 p * g12 p + f12 p * g2 p) - (f0 p * g01 p + f01 p * g1 p) =
      ((f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) * Δ02 p) := by
  have hx12' := bAdd_ok hx12; have hy12' := bAdd_ok hy12
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1
  refine ⟨
    (ha4.c1.mul hb4c12 hx12'.1 hy12'.1).add (ha4.c12.mul hb3c2 hx12'.2 hy12'.2) hx12 hy12,
    ((ha3.c0.mul hb4c012 hx012a.1 hy012a.1).add
        (ha4.c01.mul hb4c12 hx012a.2 hy012a.2) hx012'.1 hy012'.1).add
      (ha4.c012.mul hb3c2 hx012'.2 hy012'.2) hx012 hy012,
    fun p hp => by linear_combination f1 p * hg12 p hp + g2 p * ha4.r12 p hp,
    fun p hp => by
      have hΔp := hΔ p hp
      have ha1 := ha4.r01 p hp; have ha2 := ha4.r12 p hp; have ha3' := ha4.r012 p hp
      have hb2 := hg12 p hp; have hb3' := hg012 p hp
      rw [hΔp] at ha3' hb3' ⊢
      linear_combination f0 p * hb3' + g2 p * ha3' + g12 p * ha1 + f01 p * hb2⟩

lemma T4A2.invBot2_sound {c4 : T4A2} {i3 : T3A2} {B : ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f2x f2y f02x f02y
      f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y : ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (hi3 : T3A2Sound i3 B Δ02 (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹)
      (fun p => -f02 p * (f0 p)⁻¹ * (f2 p)⁻¹)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p) (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p) (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p)
      f02x f02y)
    (hc4 : T4A2Sound c4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f01x f01y f12x f12y f012x f012y)
    (hf0 : ∀ p, B p → f0 p ≠ 0) (hf2 : ∀ p, B p → f2 p ≠ 0)
    (hx12 : (T4A2.invBot2 c4 i3).1.dx.ok = true)
    (hy12 : (T4A2.invBot2 c4 i3).1.dy.ok = true)
    (hx012 : (T4A2.invBot2 c4 i3).2.dx.ok = true)
    (hy012 : (T4A2.invBot2 c4 i3).2.dy.ok = true) :
    (∀ p, B p → f1 p ≠ 0) ∧
    let i1 := fun p => (f1 p)⁻¹
    let i1x := fun p => -(i1 p * i1 p) * f1x p
    let i1y := fun p => -(i1 p * i1 p) * f1y p
    let i0x := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p
    let i0y := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p
    let i2x := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p
    let i2y := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p
    let i12 := fun p => (-f12 p * i1 p) * (f2 p)⁻¹
    let i12x := fun p => (-f12x p * i1 p + -f12 p * i1x p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2x p
    let i12y := fun p => (-f12y p * i1 p + -f12 p * i1y p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2y p
    let i012 := fun p => -(f0 p)⁻¹ * (f01 p * i12 p + f012 p * (f2 p)⁻¹)
    let i012x := fun p => -i0x p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01x p * i12 p + f01 p * i12x p) + (f012x p * (f2 p)⁻¹ + f012 p * i2x p))
    let i012y := fun p => -i0y p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01y p * i12 p + f01 p * i12y p) + (f012y p * (f2 p)⁻¹ + f012 p * i2y p))
    A2Sound (T4A2.invBot2 c4 i3).1 B i12 i12x i12y ∧
    A2Sound (T4A2.invBot2 c4 i3).2 B i012 i012x i012y ∧
    (∀ p, B p → (f2 p)⁻¹ - i1 p = i12 p * Δ12 p) ∧
    (∀ p, B p → i12 p - (-f01 p * (f0 p)⁻¹ * i1 p) = i012 p * Δ02 p) := by
  have hx12' := bAdd_ok hx12; have hx12a := bAdd_ok (bMul_ok hx12'.1).1
  have hy12' := bAdd_ok hy12; have hy12a := bAdd_ok (bMul_ok hy12'.1).1
  have hx012' := bAdd_ok hx012
  have hx012b := bAdd_ok (bMul_ok hx012'.2).2
  have hx012ba := bAdd_ok hx012b.1; have hx012bb := bAdd_ok hx012b.2
  have hx1_1 : (A2.inv c4.c1).dx.ok = true := (bMul_ok hx12a.2).2
  have hy1_1 : (A2.inv c4.c1).dy.ok = true := (bMul_ok hy12a.2).2
  have hi1 := hc4.c1.inv hx1_1 hy1_1
  have hinv1 := bSq_ok (bNeg_ok (bMul_ok hx1_1).1)
  have hav1 := bInv_ok hinv1
  have hf1 : ∀ p, B p → f1 p ≠ 0 := fun p hp => (bInv_sound (hc4.c1.val hav1 p hp) hinv1).1
  have hneg12 := hc4.c12.neg (bMul_ok hx12a.1).1 (bMul_ok hy12a.1).1
  have hnegi0 := hi3.c0.neg (bMul_ok hx012'.1).1 (bMul_ok (bAdd_ok hy012).1).1
  have hi12 := (hneg12.mul hi1 (bMul_ok hx12'.1).1 (bMul_ok hy12'.1).1).mul hi3.c2 hx12 hy12
  have hi012 := hnegi0.mul
    ((hc4.c01.mul hi12 hx012b.1 (bAdd_ok (bMul_ok (bAdd_ok hy012).2).2).1).add
      (hc4.c012.mul hi3.c2 hx012b.2 (bAdd_ok (bMul_ok (bAdd_ok hy012).2).2).2)
      (bMul_ok hx012'.2).2 (bMul_ok (bAdd_ok hy012).2).2)
    hx012 hy012
  refine ⟨hf1, hi12, hi012, ?_, ?_⟩
  · intro p hp
    have h := hc4.r12 p hp
    field_simp [hf1 p hp, hf2 p hp]
    linear_combination -h
  · intro p hp
    have hΔp := hΔ p hp
    have h1 := hc4.r01 p hp; have h2 := hc4.r12 p hp; have h3 := hc4.r012 p hp
    rw [hΔp] at h3 ⊢
    field_simp [hf0 p hp, hf1 p hp, hf2 p hp]
    linear_combination f12 p * h1 + f01 p * h2 - f1 p * h3

/-! #### 5c. `T3A3` and `T4A3` (3D AD Divided Differences) -/

/-- Soundness invariant for `T3A3` over `B ⊆ ℝ × ℝ × ℝ`. -/
structure T3A3Sound (a : T3A3) (B : ℝ × ℝ × ℝ → Prop) (Δ02 : ℝ × ℝ × ℝ → ℝ)
    (f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z : ℝ × ℝ × ℝ → ℝ) : Prop where
  c0  : A3Sound a.c0 B f0 f0x f0y f0z
  c2  : A3Sound a.c2 B f2 f2x f2y f2z
  c02 : A3Sound a.c02 B f02 f02x f02y f02z
  rel : ∀ p, B p → f2 p - f0 p = f02 p * Δ02 p

/-- Soundness invariant for `T4A3` over `B ⊆ ℝ × ℝ × ℝ`. -/
structure T4A3Sound (a : T4A3) (B : ℝ × ℝ × ℝ → Prop) (Δ01 Δ12 Δ02 f0 f2 : ℝ × ℝ × ℝ → ℝ)
    (f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ) : Prop where
  c1   : A3Sound a.c1 B f1 f1x f1y f1z
  c01  : A3Sound a.c01 B f01 f01x f01y f01z
  c12  : A3Sound a.c12 B f12 f12x f12y f12z
  c012 : A3Sound a.c012 B f012 f012x f012y f012z
  r01  : ∀ p, B p → f1 p - f0 p = f01 p * Δ01 p
  r12  : ∀ p, B p → f2 p - f1 p = f12 p * Δ12 p
  r012 : ∀ p, B p → f12 p - f01 p = f012 p * Δ02 p

lemma T3A3Sound.addConst {a : T3A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hc : c.contains k) :
    T3A3Sound (a.addConst c) B Δ02
      (fun p => f0 p + k) (fun p => f2 p + k) f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z where
  c0  := ha.c0.addBall hc
  c2  := ha.c2.addBall hc
  c02 := ha.c02
  rel := fun p hp => by linarith [ha.rel p hp]

lemma T3A3Sound.oneSub {a : T3A3} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hx0 : a.oneSub.c0.dx.ok = true) (hy0 : a.oneSub.c0.dy.ok = true) (hz0 : a.oneSub.c0.dz.ok = true)
    (hx2 : a.oneSub.c2.dx.ok = true) (hy2 : a.oneSub.c2.dy.ok = true) (hz2 : a.oneSub.c2.dz.ok = true)
    (hx02 : a.oneSub.c02.dx.ok = true) (hy02 : a.oneSub.c02.dy.ok = true) (hz02 : a.oneSub.c02.dz.ok = true) :
    T3A3Sound a.oneSub B Δ02
      (fun p => 1 - f0 p) (fun p => 1 - f2 p) (fun p => -f02 p)
      (fun p => -f0x p) (fun p => -f0y p) (fun p => -f0z p)
      (fun p => -f2x p) (fun p => -f2y p) (fun p => -f2z p)
      (fun p => -f02x p) (fun p => -f02y p) (fun p => -f02z p) where
  c0  := A3Sound.subBall b1_contains ha.c0 hx0 hy0 hz0
  c2  := A3Sound.subBall b1_contains ha.c2 hx2 hy2 hz2
  c02 := ha.c02.neg hx02 hy02 hz02
  rel := fun p hp => by linarith [ha.rel p hp]

lemma T3A3Sound.add {a b : T3A3} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hb : T3A3Sound b B Δ02 g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z)
    (hx0 : (a.add b).c0.dx.ok = true) (hy0 : (a.add b).c0.dy.ok = true) (hz0 : (a.add b).c0.dz.ok = true)
    (hx2 : (a.add b).c2.dx.ok = true) (hy2 : (a.add b).c2.dy.ok = true) (hz2 : (a.add b).c2.dz.ok = true)
    (hx02 : (a.add b).c02.dx.ok = true) (hy02 : (a.add b).c02.dy.ok = true) (hz02 : (a.add b).c02.dz.ok = true) :
    T3A3Sound (a.add b) B Δ02
      (fun p => f0 p + g0 p) (fun p => f2 p + g2 p) (fun p => f02 p + g02 p)
      (fun p => f0x p + g0x p) (fun p => f0y p + g0y p) (fun p => f0z p + g0z p)
      (fun p => f2x p + g2x p) (fun p => f2y p + g2y p) (fun p => f2z p + g2z p)
      (fun p => f02x p + g02x p) (fun p => f02y p + g02y p) (fun p => f02z p + g02z p) where
  c0  := ha.c0.add hb.c0 hx0 hy0 hz0
  c2  := ha.c2.add hb.c2 hx2 hy2 hz2
  c02 := ha.c02.add hb.c02 hx02 hy02 hz02
  rel := fun p hp => by linear_combination ha.rel p hp + hb.rel p hp

lemma T3A3Sound.scaleBall {a : T3A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hc : c.contains k)
    (hx0 : (a.scaleBall c).c0.dx.ok = true) (hy0 : (a.scaleBall c).c0.dy.ok = true) (hz0 : (a.scaleBall c).c0.dz.ok = true)
    (hx2 : (a.scaleBall c).c2.dx.ok = true) (hy2 : (a.scaleBall c).c2.dy.ok = true) (hz2 : (a.scaleBall c).c2.dz.ok = true)
    (hx02 : (a.scaleBall c).c02.dx.ok = true) (hy02 : (a.scaleBall c).c02.dy.ok = true) (hz02 : (a.scaleBall c).c02.dz.ok = true) :
    T3A3Sound (a.scaleBall c) B Δ02
      (fun p => f0 p * k) (fun p => f2 p * k) (fun p => f02 p * k)
      (fun p => f0x p * k) (fun p => f0y p * k) (fun p => f0z p * k)
      (fun p => f2x p * k) (fun p => f2y p * k) (fun p => f2z p * k)
      (fun p => f02x p * k) (fun p => f02y p * k) (fun p => f02z p * k) where
  c0  := ha.c0.scaleBall hc hx0 hy0 hz0
  c2  := ha.c2.scaleBall hc hx2 hy2 hz2
  c02 := ha.c02.scaleBall hc hx02 hy02 hz02
  rel := fun p hp => by linear_combination k * ha.rel p hp

lemma T3A3Sound.mul {a b : T3A3} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hb : T3A3Sound b B Δ02 g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z)
    (hx0 : (a.mul b).c0.dx.ok = true) (hy0 : (a.mul b).c0.dy.ok = true) (hz0 : (a.mul b).c0.dz.ok = true)
    (hx2 : (a.mul b).c2.dx.ok = true) (hy2 : (a.mul b).c2.dy.ok = true) (hz2 : (a.mul b).c2.dz.ok = true)
    (hx02 : (a.mul b).c02.dx.ok = true) (hy02 : (a.mul b).c02.dy.ok = true) (hz02 : (a.mul b).c02.dz.ok = true) :
    T3A3Sound (a.mul b) B Δ02
      (fun p => f0 p * g0 p) (fun p => f2 p * g2 p) (fun p => f0 p * g02 p + f02 p * g2 p)
      (fun p => f0x p * g0 p + f0 p * g0x p)
      (fun p => f0y p * g0 p + f0 p * g0y p)
      (fun p => f0z p * g0 p + f0 p * g0z p)
      (fun p => f2x p * g2 p + f2 p * g2x p)
      (fun p => f2y p * g2 p + f2 p * g2y p)
      (fun p => f2z p * g2 p + f2 p * g2z p)
      (fun p => (f0x p * g02 p + f0 p * g02x p) + (f02x p * g2 p + f02 p * g2x p))
      (fun p => (f0y p * g02 p + f0 p * g02y p) + (f02y p * g2 p + f02 p * g2y p))
      (fun p => (f0z p * g02 p + f0 p * g02z p) + (f02z p * g2 p + f02 p * g2z p)) := by
  have hx02' := bAdd_ok hx02
  have hy02' := bAdd_ok hy02
  have hz02' := bAdd_ok hz02
  refine {
    c0  := ha.c0.mul hb.c0 hx0 hy0 hz0
    c2  := ha.c2.mul hb.c2 hx2 hy2 hz2
    c02 := (ha.c0.mul hb.c02 hx02'.1 hy02'.1 hz02'.1).add
      (ha.c02.mul hb.c2 hx02'.2 hy02'.2 hz02'.2) hx02 hy02 hz02
    rel := fun p hp => by linear_combination f0 p * hb.rel p hp + g2 p * ha.rel p hp
  }

lemma T3A3Sound.sq {a : T3A3} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hx0 : a.sq.c0.dx.ok = true) (hy0 : a.sq.c0.dy.ok = true) (hz0 : a.sq.c0.dz.ok = true)
    (hx2 : a.sq.c2.dx.ok = true) (hy2 : a.sq.c2.dy.ok = true) (hz2 : a.sq.c2.dz.ok = true)
    (hx02 : a.sq.c02.dx.ok = true) (hy02 : a.sq.c02.dy.ok = true) (hz02 : a.sq.c02.dz.ok = true) :
    T3A3Sound a.sq B Δ02
      (fun p => f0 p * f0 p) (fun p => f2 p * f2 p) (fun p => (f0 p + f2 p) * f02 p)
      (fun p => 2 * f0 p * f0x p) (fun p => 2 * f0 p * f0y p) (fun p => 2 * f0 p * f0z p)
      (fun p => 2 * f2 p * f2x p) (fun p => 2 * f2 p * f2y p) (fun p => 2 * f2 p * f2z p)
      (fun p => (f0x p + f2x p) * f02 p + (f0 p + f2 p) * f02x p)
      (fun p => (f0y p + f2y p) * f02 p + (f0 p + f2 p) * f02y p)
      (fun p => (f0z p + f2z p) * f02 p + (f0 p + f2 p) * f02z p) := by
  have hx02' := bAdd_ok hx02; have hmx := bMul_ok hx02'.1
  have hy02' := bAdd_ok hy02; have hmy := bMul_ok hy02'.1
  have hz02' := bAdd_ok hz02; have hmz := bMul_ok hz02'.1
  refine {
    c0  := ha.c0.sq hx0 hy0 hz0
    c2  := ha.c2.sq hx2 hy2 hz2
    c02 := (ha.c0.add ha.c2 hmx.1 hmy.1 hmz.1).mul ha.c02 hx02 hy02 hz02
    rel := fun p hp => by linear_combination (f0 p + f2 p) * ha.rel p hp
  }

lemma T3A3Sound.inv {a : T3A3} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hx0 : a.inv.c0.dx.ok = true) (hy0 : a.inv.c0.dy.ok = true) (hz0 : a.inv.c0.dz.ok = true)
    (hx2 : a.inv.c2.dx.ok = true) (hy2 : a.inv.c2.dy.ok = true) (hz2 : a.inv.c2.dz.ok = true)
    (hx02 : a.inv.c02.dx.ok = true) (hy02 : a.inv.c02.dy.ok = true) (hz02 : a.inv.c02.dz.ok = true) :
    (∀ p, B p → f0 p ≠ 0 ∧ f2 p ≠ 0) ∧
    T3A3Sound a.inv B Δ02
      (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹) (fun p => -f02 p * (f0 p)⁻¹ * (f2 p)⁻¹)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0z p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2z p)
      (fun p => (-f02x p * (f0 p)⁻¹ + -f02 p * (-((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p)) * (f2 p)⁻¹ +
        (-f02 p * (f0 p)⁻¹) * (-((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p))
      (fun p => (-f02y p * (f0 p)⁻¹ + -f02 p * (-((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)) * (f2 p)⁻¹ +
        (-f02 p * (f0 p)⁻¹) * (-((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p))
      (fun p => (-f02z p * (f0 p)⁻¹ + -f02 p * (-((f0 p)⁻¹ * (f0 p)⁻¹) * f0z p)) * (f2 p)⁻¹ +
        (-f02 p * (f0 p)⁻¹) * (-((f2 p)⁻¹ * (f2 p)⁻¹) * f2z p)) := by
  have hx02' := bAdd_ok hx02; have hx02a := bMul_ok hx02'.1; have hx02a' := bAdd_ok hx02a.1
  have hy02' := bAdd_ok hy02; have hy02a := bMul_ok hy02'.1; have hy02a' := bAdd_ok hy02a.1
  have hz02' := bAdd_ok hz02; have hz02a := bMul_ok hz02'.1; have hz02a' := bAdd_ok hz02a.1
  have hi0 := ha.c0.inv hx0 hy0 hz0
  have hi2 := ha.c2.inv hx2 hy2 hz2
  have hneg := ha.c02.neg (bMul_ok hx02a'.1).1 (bMul_ok hy02a'.1).1 (bMul_ok hz02a'.1).1
  have hm1 := hneg.mul hi0 hx02a.1 hy02a.1 hz02a.1
  have hm2 := hm1.mul hi2 hx02 hy02 hz02
  have hinv0 := bSq_ok (bNeg_ok (bMul_ok hx0).1)
  have hinv2 := bSq_ok (bNeg_ok (bMul_ok hx2).1)
  have hav0 := bInv_ok hinv0
  have hav2 := bInv_ok hinv2
  have hne : ∀ p, B p → f0 p ≠ 0 ∧ f2 p ≠ 0 := fun p hp =>
    ⟨(bInv_sound (ha.c0.val hav0 p hp) hinv0).1, (bInv_sound (ha.c2.val hav2 p hp) hinv2).1⟩
  refine ⟨hne, {
    c0  := hi0
    c2  := hi2
    c02 := hm2
    rel := fun p hp => by
      have h := ha.rel p hp
      have h0 := (hne p hp).1
      have h2 := (hne p hp).2
      field_simp [h0, h2]
      linear_combination -h
  }⟩

lemma T3A3Sound.sqrt {a : T3A3} {B : ℝ × ℝ × ℝ → Prop} {Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (hx0 : a.sqrt.1.c0.dx.ok = true) (hy0 : a.sqrt.1.c0.dy.ok = true) (hz0 : a.sqrt.1.c0.dz.ok = true)
    (hx2 : a.sqrt.1.c2.dx.ok = true) (hy2 : a.sqrt.1.c2.dy.ok = true) (hz2 : a.sqrt.1.c2.dz.ok = true)
    (hx02 : a.sqrt.1.c02.dx.ok = true) (hy02 : a.sqrt.1.c02.dy.ok = true) (hz02 : a.sqrt.1.c02.dz.ok = true) :
    (∀ p, B p → 0 ≤ f0 p ∧ 0 ≤ f2 p ∧ Real.sqrt (f0 p) + Real.sqrt (f2 p) ≠ 0) ∧
    let s0 := fun p => Real.sqrt (f0 p)
    let s2 := fun p => Real.sqrt (f2 p)
    let s0x := fun p => (2 * s0 p)⁻¹ * f0x p
    let s0y := fun p => (2 * s0 p)⁻¹ * f0y p
    let s0z := fun p => (2 * s0 p)⁻¹ * f0z p
    let s2x := fun p => (2 * s2 p)⁻¹ * f2x p
    let s2y := fun p => (2 * s2 p)⁻¹ * f2y p
    let s2z := fun p => (2 * s2 p)⁻¹ * f2z p
    let inv02 := fun p => (s0 p + s2 p)⁻¹
    let inv02x := fun p => -((inv02 p) * (inv02 p)) * (s0x p + s2x p)
    let inv02y := fun p => -((inv02 p) * (inv02 p)) * (s0y p + s2y p)
    let inv02z := fun p => -((inv02 p) * (inv02 p)) * (s0z p + s2z p)
    T3A3Sound a.sqrt.1 B Δ02 s0 s2 (fun p => f02 p * inv02 p)
      s0x s0y s0z s2x s2y s2z
      (fun p => f02x p * inv02 p + f02 p * inv02x p)
      (fun p => f02y p * inv02 p + f02 p * inv02y p)
      (fun p => f02z p * inv02 p + f02 p * inv02z p) ∧
    A3Sound a.sqrt.2 B inv02 inv02x inv02y inv02z := by
  have hx02' := bAdd_ok hx02; have hxinv := (bMul_ok hx02'.2).2
  have hy02' := bAdd_ok hy02; have hyinv := (bMul_ok hy02'.2).2
  have hz02' := bAdd_ok hz02; have hzinv := (bMul_ok hz02'.2).2
  have hs0 := ha.c0.sqrt hx0 hy0 hz0
  have hs2 := ha.c2.sqrt hx2 hy2 hz2
  have hsum := hs0.add hs2
    (bMul_ok hxinv).2 (bMul_ok hyinv).2 (bMul_ok hzinv).2
  have hinv02 := hsum.inv hxinv hyinv hzinv
  have hm02 := ha.c02.mul hinv02 hx02 hy02 hz02
  have hav0 := bSqrt_ok (bMul_ok (bInv_ok (bMul_ok hx0).1)).2
  have hav2 := bSqrt_ok (bMul_ok (bInv_ok (bMul_ok hx2).1)).2
  have hinv_v := bSq_ok (bNeg_ok (bMul_ok hxinv).1)
  have hav_sum := bInv_ok hinv_v
  have hav_sum' := bAdd_ok hav_sum
  have hdom : ∀ p, B p → 0 ≤ f0 p ∧ 0 ≤ f2 p ∧ Real.sqrt (f0 p) + Real.sqrt (f2 p) ≠ 0 := by
    intro p hp
    have h0 := bSqrt_sound (ha.c0.val hav0 p hp) hav_sum'.1
    have h2 := bSqrt_sound (ha.c2.val hav2 p hp) hav_sum'.2
    have hne := (bInv_sound (bAdd_sound h0.2 h2.2 hav_sum) hinv_v).1
    exact ⟨h0.1, h2.1, hne⟩
  refine ⟨hdom, {
    c0  := hs0
    c2  := hs2
    c02 := hm02
    rel := fun p hp => by
      have ⟨h0, h2, hne⟩ := hdom p hp
      have h := ha.rel p hp
      have hq0 : Real.sqrt (f0 p) * Real.sqrt (f0 p) = f0 p := Real.mul_self_sqrt h0
      have hq2 : Real.sqrt (f2 p) * Real.sqrt (f2 p) = f2 p := Real.mul_self_sqrt h2
      field_simp [hne]
      linarith
  }, hinv02⟩

lemma T4A3Sound.addConst {a4 : T4A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ}
    {k : ℝ}
    (ha : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hc : c.contains k) :
    T4A3Sound (a4.addConst c) B Δ01 Δ12 Δ02
      (fun p => f0 p + k) (fun p => f2 p + k) (fun p => f1 p + k)
      f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z where
  c1   := ha.c1.addBall hc
  c01  := ha.c01
  c12  := ha.c12
  c012 := ha.c012
  r01  := fun p hp => by linarith [ha.r01 p hp]
  r12  := fun p hp => by linarith [ha.r12 p hp]
  r012 := ha.r012

lemma T4A3Sound.oneSub {a4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ}
    (ha : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hx1 : a4.oneSub.c1.dx.ok = true) (hy1 : a4.oneSub.c1.dy.ok = true) (hz1 : a4.oneSub.c1.dz.ok = true)
    (hx01 : a4.oneSub.c01.dx.ok = true) (hy01 : a4.oneSub.c01.dy.ok = true) (hz01 : a4.oneSub.c01.dz.ok = true)
    (hx12 : a4.oneSub.c12.dx.ok = true) (hy12 : a4.oneSub.c12.dy.ok = true) (hz12 : a4.oneSub.c12.dz.ok = true)
    (hx012 : a4.oneSub.c012.dx.ok = true) (hy012 : a4.oneSub.c012.dy.ok = true) (hz012 : a4.oneSub.c012.dz.ok = true) :
    T4A3Sound a4.oneSub B Δ01 Δ12 Δ02
      (fun p => 1 - f0 p) (fun p => 1 - f2 p) (fun p => 1 - f1 p)
      (fun p => -f01 p) (fun p => -f12 p) (fun p => -f012 p)
      (fun p => -f1x p) (fun p => -f1y p) (fun p => -f1z p)
      (fun p => -f01x p) (fun p => -f01y p) (fun p => -f01z p)
      (fun p => -f12x p) (fun p => -f12y p) (fun p => -f12z p)
      (fun p => -f012x p) (fun p => -f012y p) (fun p => -f012z p) where
  c1   := A3Sound.subBall b1_contains ha.c1 hx1 hy1 hz1
  c01  := ha.c01.neg hx01 hy01 hz01
  c12  := ha.c12.neg hx12 hy12 hz12
  c012 := ha.c012.neg hx012 hy012 hz012
  r01  := fun p hp => by linarith [ha.r01 p hp]
  r12  := fun p hp => by linarith [ha.r12 p hp]
  r012 := fun p hp => by linarith [ha.r012 p hp]

lemma T4A3Sound.add {a4 b4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z
      g0 g2 g1 g01 g12 g012 g1x g1y g1z g01x g01y g01z g12x g12y g12z g012x g012y g012z :
      ℝ × ℝ × ℝ → ℝ}
    (ha : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hb : T4A3Sound b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012
      g1x g1y g1z g01x g01y g01z g12x g12y g12z g012x g012y g012z)
    (hx1 : (a4.add b4).c1.dx.ok = true) (hy1 : (a4.add b4).c1.dy.ok = true) (hz1 : (a4.add b4).c1.dz.ok = true)
    (hx01 : (a4.add b4).c01.dx.ok = true) (hy01 : (a4.add b4).c01.dy.ok = true) (hz01 : (a4.add b4).c01.dz.ok = true)
    (hx12 : (a4.add b4).c12.dx.ok = true) (hy12 : (a4.add b4).c12.dy.ok = true) (hz12 : (a4.add b4).c12.dz.ok = true)
    (hx012 : (a4.add b4).c012.dx.ok = true) (hy012 : (a4.add b4).c012.dy.ok = true) (hz012 : (a4.add b4).c012.dz.ok = true) :
    T4A3Sound (a4.add b4) B Δ01 Δ12 Δ02
      (fun p => f0 p + g0 p) (fun p => f2 p + g2 p) (fun p => f1 p + g1 p)
      (fun p => f01 p + g01 p) (fun p => f12 p + g12 p) (fun p => f012 p + g012 p)
      (fun p => f1x p + g1x p) (fun p => f1y p + g1y p) (fun p => f1z p + g1z p)
      (fun p => f01x p + g01x p) (fun p => f01y p + g01y p) (fun p => f01z p + g01z p)
      (fun p => f12x p + g12x p) (fun p => f12y p + g12y p) (fun p => f12z p + g12z p)
      (fun p => f012x p + g012x p) (fun p => f012y p + g012y p) (fun p => f012z p + g012z p) where
  c1   := ha.c1.add hb.c1 hx1 hy1 hz1
  c01  := ha.c01.add hb.c01 hx01 hy01 hz01
  c12  := ha.c12.add hb.c12 hx12 hy12 hz12
  c012 := ha.c012.add hb.c012 hx012 hy012 hz012
  r01  := fun p hp => by linear_combination ha.r01 p hp + hb.r01 p hp
  r12  := fun p hp => by linear_combination ha.r12 p hp + hb.r12 p hp
  r012 := fun p hp => by linear_combination ha.r012 p hp + hb.r012 p hp

lemma T4A3Sound.scaleBall {a4 : T4A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ}
    {k : ℝ}
    (ha : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hc : c.contains k)
    (hx1 : (a4.scaleBall c).c1.dx.ok = true) (hy1 : (a4.scaleBall c).c1.dy.ok = true) (hz1 : (a4.scaleBall c).c1.dz.ok = true)
    (hx01 : (a4.scaleBall c).c01.dx.ok = true) (hy01 : (a4.scaleBall c).c01.dy.ok = true) (hz01 : (a4.scaleBall c).c01.dz.ok = true)
    (hx12 : (a4.scaleBall c).c12.dx.ok = true) (hy12 : (a4.scaleBall c).c12.dy.ok = true) (hz12 : (a4.scaleBall c).c12.dz.ok = true)
    (hx012 : (a4.scaleBall c).c012.dx.ok = true) (hy012 : (a4.scaleBall c).c012.dy.ok = true) (hz012 : (a4.scaleBall c).c012.dz.ok = true) :
    T4A3Sound (a4.scaleBall c) B Δ01 Δ12 Δ02
      (fun p => f0 p * k) (fun p => f2 p * k) (fun p => f1 p * k)
      (fun p => f01 p * k) (fun p => f12 p * k) (fun p => f012 p * k)
      (fun p => f1x p * k) (fun p => f1y p * k) (fun p => f1z p * k)
      (fun p => f01x p * k) (fun p => f01y p * k) (fun p => f01z p * k)
      (fun p => f12x p * k) (fun p => f12y p * k) (fun p => f12z p * k)
      (fun p => f012x p * k) (fun p => f012y p * k) (fun p => f012z p * k) where
  c1   := ha.c1.scaleBall hc hx1 hy1 hz1
  c01  := ha.c01.scaleBall hc hx01 hy01 hz01
  c12  := ha.c12.scaleBall hc hx12 hy12 hz12
  c012 := ha.c012.scaleBall hc hx012 hy012 hz012
  r01  := fun p hp => by linear_combination k * ha.r01 p hp
  r12  := fun p hp => by linear_combination k * ha.r12 p hp
  r012 := fun p hp => by linear_combination k * ha.r012 p hp

lemma T4A3Sound.mul {a3 : T3A3} {a4 : T4A3} {b3 : T3A3} {b4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z
      g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z
      g1 g01 g12 g012 g1x g1y g1z g01x g01y g01z g12x g12y g12z g012x g012y g012z :
      ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Sound a3 B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (ha4 : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hb3 : T3A3Sound b3 B Δ02 g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z)
    (hb4 : T4A3Sound b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012
      g1x g1y g1z g01x g01y g01z g12x g12y g12z g012x g012y g012z)
    (hx1 : (T4A3.mul a3 a4 b3 b4).c1.dx.ok = true) (hy1 : (T4A3.mul a3 a4 b3 b4).c1.dy.ok = true)
    (hz1 : (T4A3.mul a3 a4 b3 b4).c1.dz.ok = true)
    (hx01 : (T4A3.mul a3 a4 b3 b4).c01.dx.ok = true) (hy01 : (T4A3.mul a3 a4 b3 b4).c01.dy.ok = true)
    (hz01 : (T4A3.mul a3 a4 b3 b4).c01.dz.ok = true)
    (hx12 : (T4A3.mul a3 a4 b3 b4).c12.dx.ok = true) (hy12 : (T4A3.mul a3 a4 b3 b4).c12.dy.ok = true)
    (hz12 : (T4A3.mul a3 a4 b3 b4).c12.dz.ok = true)
    (hx012 : (T4A3.mul a3 a4 b3 b4).c012.dx.ok = true) (hy012 : (T4A3.mul a3 a4 b3 b4).c012.dy.ok = true)
    (hz012 : (T4A3.mul a3 a4 b3 b4).c012.dz.ok = true) :
    T4A3Sound (T4A3.mul a3 a4 b3 b4) B Δ01 Δ12 Δ02
      (fun p => f0 p * g0 p) (fun p => f2 p * g2 p) (fun p => f1 p * g1 p)
      (fun p => f0 p * g01 p + f01 p * g1 p)
      (fun p => f1 p * g12 p + f12 p * g2 p)
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p)
      (fun p => f1x p * g1 p + f1 p * g1x p)
      (fun p => f1y p * g1 p + f1 p * g1y p)
      (fun p => f1z p * g1 p + f1 p * g1z p)
      (fun p => (f0x p * g01 p + f0 p * g01x p) + (f01x p * g1 p + f01 p * g1x p))
      (fun p => (f0y p * g01 p + f0 p * g01y p) + (f01y p * g1 p + f01 p * g1y p))
      (fun p => (f0z p * g01 p + f0 p * g01z p) + (f01z p * g1 p + f01 p * g1z p))
      (fun p => (f1x p * g12 p + f1 p * g12x p) + (f12x p * g2 p + f12 p * g2x p))
      (fun p => (f1y p * g12 p + f1 p * g12y p) + (f12y p * g2 p + f12 p * g2y p))
      (fun p => (f1z p * g12 p + f1 p * g12z p) + (f12z p * g2 p + f12 p * g2z p))
      (fun p => ((f0x p * g012 p + f0 p * g012x p) + (f01x p * g12 p + f01 p * g12x p)) +
        (f012x p * g2 p + f012 p * g2x p))
      (fun p => ((f0y p * g012 p + f0 p * g012y p) + (f01y p * g12 p + f01 p * g12y p)) +
        (f012y p * g2 p + f012 p * g2y p))
      (fun p => ((f0z p * g012 p + f0 p * g012z p) + (f01z p * g12 p + f01 p * g12z p)) +
        (f012z p * g2 p + f012 p * g2z p)) := by
  have hx01' := bAdd_ok hx01; have hy01' := bAdd_ok hy01; have hz01' := bAdd_ok hz01
  have hx12' := bAdd_ok hx12; have hy12' := bAdd_ok hy12; have hz12' := bAdd_ok hz12
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1
  have hz012' := bAdd_ok hz012; have hz012a := bAdd_ok hz012'.1
  refine {
    c1   := ha4.c1.mul hb4.c1 hx1 hy1 hz1
    c01  := (ha3.c0.mul hb4.c01 hx01'.1 hy01'.1 hz01'.1).add
              (ha4.c01.mul hb4.c1 hx01'.2 hy01'.2 hz01'.2) hx01 hy01 hz01
    c12  := (ha4.c1.mul hb4.c12 hx12'.1 hy12'.1 hz12'.1).add
              (ha4.c12.mul hb3.c2 hx12'.2 hy12'.2 hz12'.2) hx12 hy12 hz12
    c012 := ((ha3.c0.mul hb4.c012 hx012a.1 hy012a.1 hz012a.1).add
        (ha4.c01.mul hb4.c12 hx012a.2 hy012a.2 hz012a.2) hx012'.1 hy012'.1 hz012'.1).add
        (ha4.c012.mul hb3.c2 hx012'.2 hy012'.2 hz012'.2) hx012 hy012 hz012
    r01  := fun p hp => by linear_combination f0 p * hb4.r01 p hp + g1 p * ha4.r01 p hp
    r12  := fun p hp => by linear_combination f1 p * hb4.r12 p hp + g2 p * ha4.r12 p hp
    r012 := fun p hp => by
      have hΔp := hΔ p hp
      have ha1 := ha4.r01 p hp; have ha2 := ha4.r12 p hp; have ha3' := ha4.r012 p hp
      have hb1 := hb4.r01 p hp; have hb2 := hb4.r12 p hp; have hb3' := hb4.r012 p hp
      rw [hΔp] at ha3' hb3' ⊢
      linear_combination f0 p * hb3' + g2 p * ha3' + g12 p * ha1 + f01 p * hb2
  }

lemma T4A3Sound.sq {a3 : T3A3} {a4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Sound a3 B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (ha4 : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hx1 : (T4A3.sq a3 a4).c1.dx.ok = true) (hy1 : (T4A3.sq a3 a4).c1.dy.ok = true)
    (hz1 : (T4A3.sq a3 a4).c1.dz.ok = true)
    (hx01 : (T4A3.sq a3 a4).c01.dx.ok = true) (hy01 : (T4A3.sq a3 a4).c01.dy.ok = true)
    (hz01 : (T4A3.sq a3 a4).c01.dz.ok = true)
    (hx12 : (T4A3.sq a3 a4).c12.dx.ok = true) (hy12 : (T4A3.sq a3 a4).c12.dy.ok = true)
    (hz12 : (T4A3.sq a3 a4).c12.dz.ok = true)
    (hx012 : (T4A3.sq a3 a4).c012.dx.ok = true) (hy012 : (T4A3.sq a3 a4).c012.dy.ok = true)
    (hz012 : (T4A3.sq a3 a4).c012.dz.ok = true) :
    T4A3Sound (T4A3.sq a3 a4) B Δ01 Δ12 Δ02
      (fun p => f0 p * f0 p) (fun p => f2 p * f2 p) (fun p => f1 p * f1 p)
      (fun p => (f0 p + f1 p) * f01 p)
      (fun p => (f1 p + f2 p) * f12 p)
      (fun p => (f0 p + f2 p) * f012 p + f01 p * f12 p)
      (fun p => 2 * f1 p * f1x p) (fun p => 2 * f1 p * f1y p) (fun p => 2 * f1 p * f1z p)
      (fun p => (f0x p + f1x p) * f01 p + (f0 p + f1 p) * f01x p)
      (fun p => (f0y p + f1y p) * f01 p + (f0 p + f1 p) * f01y p)
      (fun p => (f0z p + f1z p) * f01 p + (f0 p + f1 p) * f01z p)
      (fun p => (f1x p + f2x p) * f12 p + (f1 p + f2 p) * f12x p)
      (fun p => (f1y p + f2y p) * f12 p + (f1 p + f2 p) * f12y p)
      (fun p => (f1z p + f2z p) * f12 p + (f1 p + f2 p) * f12z p)
      (fun p => ((f0x p + f2x p) * f012 p + (f0 p + f2 p) * f012x p) +
        (f01x p * f12 p + f01 p * f12x p))
      (fun p => ((f0y p + f2y p) * f012 p + (f0 p + f2 p) * f012y p) +
        (f01y p * f12 p + f01 p * f12y p))
      (fun p => ((f0z p + f2z p) * f012 p + (f0 p + f2 p) * f012z p) +
        (f01z p * f12 p + f01 p * f12z p)) := by
  have hx01' := bAdd_ok hx01; have hx01m := bMul_ok hx01'.1
  have hy01' := bAdd_ok hy01; have hy01m := bMul_ok hy01'.1
  have hz01' := bAdd_ok hz01; have hz01m := bMul_ok hz01'.1
  have hx12' := bAdd_ok hx12; have hx12m := bMul_ok hx12'.1
  have hy12' := bAdd_ok hy12; have hy12m := bMul_ok hy12'.1
  have hz12' := bAdd_ok hz12; have hz12m := bMul_ok hz12'.1
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1; have hx012am := bMul_ok hx012a.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1; have hy012am := bMul_ok hy012a.1
  have hz012' := bAdd_ok hz012; have hz012a := bAdd_ok hz012'.1; have hz012am := bMul_ok hz012a.1
  refine {
    c1   := ha4.c1.sq hx1 hy1 hz1
    c01  := (ha3.c0.add ha4.c1 hx01m.1 hy01m.1 hz01m.1).mul ha4.c01 hx01 hy01 hz01
    c12  := (ha4.c1.add ha3.c2 hx12m.1 hy12m.1 hz12m.1).mul ha4.c12 hx12 hy12 hz12
    c012 := ((ha3.c0.add ha3.c2 hx012am.1 hy012am.1 hz012am.1).mul
        ha4.c012 hx012'.1 hy012'.1 hz012'.1).add
      (ha4.c01.mul ha4.c12 hx012'.2 hy012'.2 hz012'.2) hx012 hy012 hz012
    r01  := fun p hp => by linear_combination (f0 p + f1 p) * ha4.r01 p hp
    r12  := fun p hp => by linear_combination (f1 p + f2 p) * ha4.r12 p hp
    r012 := fun p hp => by
      have hΔp := hΔ p hp
      have h1 := ha4.r01 p hp; have h2 := ha4.r12 p hp; have h3 := ha4.r012 p hp
      rw [hΔp] at h3 ⊢
      linear_combination (f0 p + f2 p) * h3 + f12 p * h1 + f01 p * h2
  }

lemma T4A3Sound.inv {c4 : T4A3} {i3 : T3A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (hi3 : T3A3Sound i3 B Δ02 (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹)
      (fun p => -f02 p * (f0 p)⁻¹ * (f2 p)⁻¹)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0z p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2z p)
      f02x f02y f02z)
    (hc4 : T4A3Sound c4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hf0 : ∀ p, B p → f0 p ≠ 0) (hf2 : ∀ p, B p → f2 p ≠ 0)
    (hx1 : (T4A3.inv c4 i3).c1.dx.ok = true) (hy1 : (T4A3.inv c4 i3).c1.dy.ok = true)
    (hz1 : (T4A3.inv c4 i3).c1.dz.ok = true)
    (hx01 : (T4A3.inv c4 i3).c01.dx.ok = true) (hy01 : (T4A3.inv c4 i3).c01.dy.ok = true)
    (hz01 : (T4A3.inv c4 i3).c01.dz.ok = true)
    (hx12 : (T4A3.inv c4 i3).c12.dx.ok = true) (hy12 : (T4A3.inv c4 i3).c12.dy.ok = true)
    (hz12 : (T4A3.inv c4 i3).c12.dz.ok = true)
    (hx012 : (T4A3.inv c4 i3).c012.dx.ok = true) (hy012 : (T4A3.inv c4 i3).c012.dy.ok = true)
    (hz012 : (T4A3.inv c4 i3).c012.dz.ok = true) :
    (∀ p, B p → f1 p ≠ 0) ∧
    let i1 := fun p => (f1 p)⁻¹
    let i1x := fun p => -(i1 p * i1 p) * f1x p
    let i1y := fun p => -(i1 p * i1 p) * f1y p
    let i1z := fun p => -(i1 p * i1 p) * f1z p
    let i0x := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p
    let i0y := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p
    let i0z := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0z p
    let i2x := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p
    let i2y := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p
    let i2z := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2z p
    let i01 := fun p => (-f01 p * (f0 p)⁻¹) * i1 p
    let i01x := fun p => (-f01x p * (f0 p)⁻¹ + -f01 p * i0x p) * i1 p + (-f01 p * (f0 p)⁻¹) * i1x p
    let i01y := fun p => (-f01y p * (f0 p)⁻¹ + -f01 p * i0y p) * i1 p + (-f01 p * (f0 p)⁻¹) * i1y p
    let i01z := fun p => (-f01z p * (f0 p)⁻¹ + -f01 p * i0z p) * i1 p + (-f01 p * (f0 p)⁻¹) * i1z p
    let i12 := fun p => (-f12 p * i1 p) * (f2 p)⁻¹
    let i12x := fun p => (-f12x p * i1 p + -f12 p * i1x p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2x p
    let i12y := fun p => (-f12y p * i1 p + -f12 p * i1y p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2y p
    let i12z := fun p => (-f12z p * i1 p + -f12 p * i1z p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2z p
    let i012 := fun p => -(f0 p)⁻¹ * (f01 p * i12 p + f012 p * (f2 p)⁻¹)
    let i012x := fun p => -i0x p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01x p * i12 p + f01 p * i12x p) + (f012x p * (f2 p)⁻¹ + f012 p * i2x p))
    let i012y := fun p => -i0y p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01y p * i12 p + f01 p * i12y p) + (f012y p * (f2 p)⁻¹ + f012 p * i2y p))
    let i012z := fun p => -i0z p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01z p * i12 p + f01 p * i12z p) + (f012z p * (f2 p)⁻¹ + f012 p * i2z p))
    T4A3Sound (T4A3.inv c4 i3) B Δ01 Δ12 Δ02 (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹)
      i1 i01 i12 i012 i1x i1y i1z i01x i01y i01z i12x i12y i12z i012x i012y i012z := by
  have hx01' := bAdd_ok hx01; have hx01a := bAdd_ok (bMul_ok hx01'.1).1
  have hy01' := bAdd_ok hy01; have hy01a := bAdd_ok (bMul_ok hy01'.1).1
  have hz01' := bAdd_ok hz01; have hz01a := bAdd_ok (bMul_ok hz01'.1).1
  have hx12' := bAdd_ok hx12; have hx12a := bAdd_ok (bMul_ok hx12'.1).1
  have hy12' := bAdd_ok hy12; have hy12a := bAdd_ok (bMul_ok hy12'.1).1
  have hz12' := bAdd_ok hz12; have hz12a := bAdd_ok (bMul_ok hz12'.1).1
  have hx012' := bAdd_ok hx012; have hx012b := bAdd_ok (bMul_ok hx012'.2).2
  have hy012' := bAdd_ok hy012; have hy012b := bAdd_ok (bMul_ok hy012'.2).2
  have hz012' := bAdd_ok hz012; have hz012b := bAdd_ok (bMul_ok hz012'.2).2
  have hi1 := hc4.c1.inv hx1 hy1 hz1
  have hinv1 := bSq_ok (bNeg_ok (bMul_ok hx1).1)
  have hav1 := bInv_ok hinv1
  have hf1 : ∀ p, B p → f1 p ≠ 0 := fun p hp => (bInv_sound (hc4.c1.val hav1 p hp) hinv1).1
  have hneg01 := hc4.c01.neg (bMul_ok hx01a.1).1 (bMul_ok hy01a.1).1 (bMul_ok hz01a.1).1
  have hneg12 := hc4.c12.neg (bMul_ok hx12a.1).1 (bMul_ok hy12a.1).1 (bMul_ok hz12a.1).1
  have hnegi0 := hi3.c0.neg (bMul_ok hx012'.1).1 (bMul_ok (bAdd_ok hy012).1).1 (bMul_ok hz012'.1).1
  have hi01 := (hneg01.mul hi3.c0 (bMul_ok hx01'.1).1 (bMul_ok hy01'.1).1 (bMul_ok hz01'.1).1).mul
    hi1 hx01 hy01 hz01
  have hi12 := (hneg12.mul hi1 (bMul_ok hx12'.1).1 (bMul_ok hy12'.1).1 (bMul_ok hz12'.1).1).mul
    hi3.c2 hx12 hy12 hz12
  have hi012 := hnegi0.mul
    ((hc4.c01.mul hi12 hx012b.1 hy012b.1 hz012b.1).add
      (hc4.c012.mul hi3.c2 hx012b.2 hy012b.2 hz012b.2)
      (bMul_ok hx012'.2).2 (bMul_ok hy012'.2).2 (bMul_ok hz012'.2).2)
    hx012 hy012 hz012
  refine ⟨hf1, {
    c1   := hi1
    c01  := hi01
    c12  := hi12
    c012 := hi012
    r01  := fun p hp => by
      have h := hc4.r01 p hp
      field_simp [hf0 p hp, hf1 p hp]
      linear_combination -h
    r12  := fun p hp => by
      have h := hc4.r12 p hp
      field_simp [hf1 p hp, hf2 p hp]
      linear_combination -h
    r012 := fun p hp => by
      have hΔp := hΔ p hp
      have h1 := hc4.r01 p hp; have h2 := hc4.r12 p hp; have h3 := hc4.r012 p hp
      rw [hΔp] at h3 ⊢
      field_simp [hf0 p hp, hf1 p hp, hf2 p hp]
      linear_combination f12 p * h1 + f01 p * h2 - f1 p * h3
  }⟩

lemma T4A3Sound.sqrt {c4 : T4A3} {s3 : T3A3} {inv02 : A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (hs3 : T3A3Sound s3 B Δ02 (fun p => Real.sqrt (f0 p)) (fun p => Real.sqrt (f2 p))
      (fun p => f02 p * (Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)
      (fun p => (2 * Real.sqrt (f0 p))⁻¹ * f0x p)
      (fun p => (2 * Real.sqrt (f0 p))⁻¹ * f0y p)
      (fun p => (2 * Real.sqrt (f0 p))⁻¹ * f0z p)
      (fun p => (2 * Real.sqrt (f2 p))⁻¹ * f2x p)
      (fun p => (2 * Real.sqrt (f2 p))⁻¹ * f2y p)
      (fun p => (2 * Real.sqrt (f2 p))⁻¹ * f2z p)
      f02x f02y f02z)
    (hinv02 : A3Sound inv02 B (fun p => (Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)
      (fun p => -(((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹) *
        ((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)) *
        ((2 * Real.sqrt (f0 p))⁻¹ * f0x p + (2 * Real.sqrt (f2 p))⁻¹ * f2x p))
      (fun p => -(((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹) *
        ((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)) *
        ((2 * Real.sqrt (f0 p))⁻¹ * f0y p + (2 * Real.sqrt (f2 p))⁻¹ * f2y p))
      (fun p => -(((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹) *
        ((Real.sqrt (f0 p) + Real.sqrt (f2 p))⁻¹)) *
        ((2 * Real.sqrt (f0 p))⁻¹ * f0z p + (2 * Real.sqrt (f2 p))⁻¹ * f2z p)))
    (hc4 : T4A3Sound c4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hf0 : ∀ p, B p → 0 ≤ f0 p) (hf2 : ∀ p, B p → 0 ≤ f2 p)
    (hs02 : ∀ p, B p → Real.sqrt (f0 p) + Real.sqrt (f2 p) ≠ 0)
    (hx1 : (T4A3.sqrt c4 s3 inv02).c1.dx.ok = true) (hy1 : (T4A3.sqrt c4 s3 inv02).c1.dy.ok = true)
    (hz1 : (T4A3.sqrt c4 s3 inv02).c1.dz.ok = true)
    (hx01 : (T4A3.sqrt c4 s3 inv02).c01.dx.ok = true) (hy01 : (T4A3.sqrt c4 s3 inv02).c01.dy.ok = true)
    (hz01 : (T4A3.sqrt c4 s3 inv02).c01.dz.ok = true)
    (hx12 : (T4A3.sqrt c4 s3 inv02).c12.dx.ok = true) (hy12 : (T4A3.sqrt c4 s3 inv02).c12.dy.ok = true)
    (hz12 : (T4A3.sqrt c4 s3 inv02).c12.dz.ok = true)
    (hx012 : (T4A3.sqrt c4 s3 inv02).c012.dx.ok = true) (hy012 : (T4A3.sqrt c4 s3 inv02).c012.dy.ok = true)
    (hz012 : (T4A3.sqrt c4 s3 inv02).c012.dz.ok = true) :
    (∀ p, B p → 0 ≤ f1 p ∧ Real.sqrt (f0 p) + Real.sqrt (f1 p) ≠ 0 ∧
      Real.sqrt (f1 p) + Real.sqrt (f2 p) ≠ 0) ∧
    let s0 := fun p => Real.sqrt (f0 p)
    let s1 := fun p => Real.sqrt (f1 p)
    let s2 := fun p => Real.sqrt (f2 p)
    let s0x := fun p => (2 * s0 p)⁻¹ * f0x p
    let s0y := fun p => (2 * s0 p)⁻¹ * f0y p
    let s0z := fun p => (2 * s0 p)⁻¹ * f0z p
    let s1x := fun p => (2 * s1 p)⁻¹ * f1x p
    let s1y := fun p => (2 * s1 p)⁻¹ * f1y p
    let s1z := fun p => (2 * s1 p)⁻¹ * f1z p
    let s2x := fun p => (2 * s2 p)⁻¹ * f2x p
    let s2y := fun p => (2 * s2 p)⁻¹ * f2y p
    let s2z := fun p => (2 * s2 p)⁻¹ * f2z p
    let sum01 := fun p => s0 p + s1 p
    let sum12 := fun p => s1 p + s2 p
    let inv02f := fun p => (s0 p + s2 p)⁻¹
    let inv02x := fun p => -(inv02f p * inv02f p) * (s0x p + s2x p)
    let inv02y := fun p => -(inv02f p * inv02f p) * (s0y p + s2y p)
    let inv02z := fun p => -(inv02f p * inv02f p) * (s0z p + s2z p)
    let s01 := fun p => f01 p / sum01 p
    let s01x := fun p => f01x p * (sum01 p)⁻¹ + f01 p * (-((sum01 p)⁻¹ * (sum01 p)⁻¹) * (s0x p + s1x p))
    let s01y := fun p => f01y p * (sum01 p)⁻¹ + f01 p * (-((sum01 p)⁻¹ * (sum01 p)⁻¹) * (s0y p + s1y p))
    let s01z := fun p => f01z p * (sum01 p)⁻¹ + f01 p * (-((sum01 p)⁻¹ * (sum01 p)⁻¹) * (s0z p + s1z p))
    let s12 := fun p => f12 p / sum12 p
    let s12x := fun p => f12x p * (sum12 p)⁻¹ + f12 p * (-((sum12 p)⁻¹ * (sum12 p)⁻¹) * (s1x p + s2x p))
    let s12y := fun p => f12y p * (sum12 p)⁻¹ + f12 p * (-((sum12 p)⁻¹ * (sum12 p)⁻¹) * (s1y p + s2y p))
    let s12z := fun p => f12z p * (sum12 p)⁻¹ + f12 p * (-((sum12 p)⁻¹ * (sum12 p)⁻¹) * (s1z p + s2z p))
    let s012 := fun p => (f012 p - s01 p * s12 p) * inv02f p
    let s012x := fun p => (f012x p - (s01x p * s12 p + s01 p * s12x p)) * inv02f p +
      (f012 p - s01 p * s12 p) * inv02x p
    let s012y := fun p => (f012y p - (s01y p * s12 p + s01 p * s12y p)) * inv02f p +
      (f012 p - s01 p * s12 p) * inv02y p
    let s012z := fun p => (f012z p - (s01z p * s12 p + s01 p * s12z p)) * inv02f p +
      (f012 p - s01 p * s12 p) * inv02z p
    T4A3Sound (T4A3.sqrt c4 s3 inv02) B Δ01 Δ12 Δ02 s0 s2 s1 s01 s12 s012
      s1x s1y s1z s01x s01y s01z s12x s12y s12z s012x s012y s012z := by
  have hx01' := bAdd_ok hx01; have hx01sum := (bMul_ok (bMul_ok hx01'.2).2).2
  have hy01' := bAdd_ok hy01; have hy01sum := (bMul_ok (bMul_ok hy01'.2).2).2
  have hz01' := bAdd_ok hz01; have hz01sum := (bMul_ok (bMul_ok hz01'.2).2).2
  have hx12' := bAdd_ok hx12; have hx12sum := (bMul_ok (bMul_ok hx12'.2).2).2
  have hy12' := bAdd_ok hy12; have hy12sum := (bMul_ok (bMul_ok hy12'.2).2).2
  have hz12' := bAdd_ok hz12; have hz12sum := (bMul_ok (bMul_ok hz12'.2).2).2
  have hx012' := bAdd_ok hx012; have hx012s := bSub_ok (bMul_ok hx012'.1).1
  have hy012' := bAdd_ok hy012; have hy012s := bSub_ok (bMul_ok hy012'.1).1
  have hz012' := bAdd_ok hz012; have hz012s := bSub_ok (bMul_ok hz012'.1).1
  have hs1 := hc4.c1.sqrt hx1 hy1 hz1
  have hs01 := hc4.c01.div (hs3.c0.add hs1 hx01sum hy01sum hz01sum)
    hx01 hy01 hz01
  have hs12 := hc4.c12.div (hs1.add hs3.c2 hx12sum hy12sum hz12sum)
    hx12 hy12 hz12
  have hprod := hs01.mul hs12 hx012s.2 hy012s.2 hz012s.2
  have hdiff := hc4.c012.sub hprod (bMul_ok hx012'.1).1 (bMul_ok hy012'.1).1 (bMul_ok hz012'.1).1
  have hs012 := hdiff.mul hinv02 hx012 hy012 hz012
  have hav1 := (bMul_ok (bInv_ok (bMul_ok hx1).1)).2
  have hinv01 := bSq_ok (bNeg_ok (bMul_ok (bMul_ok hx01'.2).2).1)
  have hinv12 := bSq_ok (bNeg_ok (bMul_ok (bMul_ok hx12'.2).2).1)
  have hsum01_v := bInv_ok hinv01
  have hsum12_v := bInv_ok hinv12
  have hdom : ∀ p, B p → 0 ≤ f1 p ∧ Real.sqrt (f0 p) + Real.sqrt (f1 p) ≠ 0 ∧
      Real.sqrt (f1 p) + Real.sqrt (f2 p) ≠ 0 := by
    intro p hp
    have h1 := bSqrt_sound (hc4.c1.val (bSqrt_ok hav1) p hp) hav1
    have hne01 := (bInv_sound (bAdd_sound (hs3.c0.val (bAdd_ok hsum01_v).1 p hp) h1.2 hsum01_v) hinv01).1
    have hne12 := (bInv_sound (bAdd_sound h1.2 (hs3.c2.val (bAdd_ok hsum12_v).2 p hp) hsum12_v) hinv12).1
    exact ⟨h1.1, hne01, hne12⟩
  refine ⟨hdom, {
    c1   := hs1
    c01  := hs01
    c12  := hs12
    c012 := hs012
    r01  := fun p hp => by
      have ⟨h1, hne01, _⟩ := hdom p hp
      have h := hc4.r01 p hp
      have hq0 : Real.sqrt (f0 p) * Real.sqrt (f0 p) = f0 p := Real.mul_self_sqrt (hf0 p hp)
      have hq1 : Real.sqrt (f1 p) * Real.sqrt (f1 p) = f1 p := Real.mul_self_sqrt h1
      field_simp [hne01]
      linarith
    r12  := fun p hp => by
      have ⟨h1, _, hne12⟩ := hdom p hp
      have h := hc4.r12 p hp
      have hq1 : Real.sqrt (f1 p) * Real.sqrt (f1 p) = f1 p := Real.mul_self_sqrt h1
      have hq2 : Real.sqrt (f2 p) * Real.sqrt (f2 p) = f2 p := Real.mul_self_sqrt (hf2 p hp)
      field_simp [hne12]
      linarith
    r012 := fun p hp => by
      have ⟨h1, hne01, hne12⟩ := hdom p hp
      have hne02 := hs02 p hp
      have hΔp := hΔ p hp
      have hr1 := hc4.r01 p hp; have hr2 := hc4.r12 p hp; have hr3 := hc4.r012 p hp
      have hq0 : Real.sqrt (f0 p) ^ 2 = f0 p := Real.sq_sqrt (hf0 p hp)
      have hq1 : Real.sqrt (f1 p) ^ 2 = f1 p := Real.sq_sqrt h1
      have hq2 : Real.sqrt (f2 p) ^ 2 = f2 p := Real.sq_sqrt (hf2 p hp)
      rw [← hq0] at hr1
      rw [← hq1] at hr1 hr2
      rw [← hq2] at hr2
      rw [hΔp] at hr3 ⊢
      field_simp [hne01, hne12, hne02]
      linear_combination (Real.sqrt (f0 p) + Real.sqrt (f1 p)) *
          (Real.sqrt (f1 p) + Real.sqrt (f2 p)) * hr3
        - f12 p * hr1 - f01 p * hr2
  }⟩

lemma T4A3.mulBot2_sound {a3 : T3A3} {a4 : T4A3} {b3 : T3A3} {b4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z
      g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z
      g1 g01 g12 g012 g1x g1y g1z g01x g01y g01z g12x g12y g12z g012x g012y g012z :
      ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Sound a3 B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (ha4 : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hb3 : T3A3Sound b3 B Δ02 g0 g2 g02 g0x g0y g0z g2x g2y g2z g02x g02y g02z)
    (hb4 : T4A3Sound b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012
      g1x g1y g1z g01x g01y g01z g12x g12y g12z g012x g012y g012z)
    (hx12 : (T4A3.mulBot2 a3 a4 b3 b4).1.dx.ok = true)
    (hy12 : (T4A3.mulBot2 a3 a4 b3 b4).1.dy.ok = true)
    (hz12 : (T4A3.mulBot2 a3 a4 b3 b4).1.dz.ok = true)
    (hx012 : (T4A3.mulBot2 a3 a4 b3 b4).2.dx.ok = true)
    (hy012 : (T4A3.mulBot2 a3 a4 b3 b4).2.dy.ok = true)
    (hz012 : (T4A3.mulBot2 a3 a4 b3 b4).2.dz.ok = true) :
    A3Sound (T4A3.mulBot2 a3 a4 b3 b4).1 B
      (fun p => f1 p * g12 p + f12 p * g2 p)
      (fun p => (f1x p * g12 p + f1 p * g12x p) + (f12x p * g2 p + f12 p * g2x p))
      (fun p => (f1y p * g12 p + f1 p * g12y p) + (f12y p * g2 p + f12 p * g2y p))
      (fun p => (f1z p * g12 p + f1 p * g12z p) + (f12z p * g2 p + f12 p * g2z p)) ∧
    A3Sound (T4A3.mulBot2 a3 a4 b3 b4).2 B
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p)
      (fun p => ((f0x p * g012 p + f0 p * g012x p) + (f01x p * g12 p + f01 p * g12x p)) +
        (f012x p * g2 p + f012 p * g2x p))
      (fun p => ((f0y p * g012 p + f0 p * g012y p) + (f01y p * g12 p + f01 p * g12y p)) +
        (f012y p * g2 p + f012 p * g2y p))
      (fun p => ((f0z p * g012 p + f0 p * g012z p) + (f01z p * g12 p + f01 p * g12z p)) +
        (f012z p * g2 p + f012 p * g2z p)) ∧
    (∀ p, B p → f2 p * g2 p - f1 p * g1 p = (f1 p * g12 p + f12 p * g2 p) * Δ12 p) ∧
    (∀ p, B p → (f1 p * g12 p + f12 p * g2 p) - (f0 p * g01 p + f01 p * g1 p) =
      ((f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) * Δ02 p) := by
  have hx12' := bAdd_ok hx12; have hy12' := bAdd_ok hy12; have hz12' := bAdd_ok hz12
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1
  have hz012' := bAdd_ok hz012; have hz012a := bAdd_ok hz012'.1
  refine ⟨
    (ha4.c1.mul hb4.c12 hx12'.1 hy12'.1 hz12'.1).add
      (ha4.c12.mul hb3.c2 hx12'.2 hy12'.2 hz12'.2) hx12 hy12 hz12,
    ((ha3.c0.mul hb4.c012 hx012a.1 hy012a.1 hz012a.1).add
        (ha4.c01.mul hb4.c12 hx012a.2 hy012a.2 hz012a.2) hx012'.1 hy012'.1 hz012'.1).add
      (ha4.c012.mul hb3.c2 hx012'.2 hy012'.2 hz012'.2) hx012 hy012 hz012,
    fun p hp => by linear_combination f1 p * hb4.r12 p hp + g2 p * ha4.r12 p hp,
    fun p hp => by
      have hΔp := hΔ p hp
      have ha1 := ha4.r01 p hp; have ha2 := ha4.r12 p hp; have ha3' := ha4.r012 p hp
      have hb1 := hb4.r01 p hp; have hb2 := hb4.r12 p hp; have hb3' := hb4.r012 p hp
      rw [hΔp] at ha3' hb3' ⊢
      linear_combination f0 p * hb3' + g2 p * ha3' + g12 p * ha1 + f01 p * hb2⟩

lemma T4A3.mulBot2C_sound {a3 : T3A3} {a4 : T4A3} {b3c2 b4c12 b4c012 : A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 : ℝ × ℝ × ℝ → ℝ}
    {f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z
      g0 g1 g01 g2 g12 g012 g2x g2y g2z g12x g12y g12z g012x g012y g012z : ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Sound a3 B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z)
    (ha4 : T4A3Sound a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hb3c2 : A3Sound b3c2 B g2 g2x g2y g2z)
    (hb4c12 : A3Sound b4c12 B g12 g12x g12y g12z)
    (hb4c012 : A3Sound b4c012 B g012 g012x g012y g012z)
    (hg01 : ∀ p, B p → g1 p - g0 p = g01 p * Δ01 p)
    (hg12 : ∀ p, B p → g2 p - g1 p = g12 p * Δ12 p)
    (hg012 : ∀ p, B p → g12 p - g01 p = g012 p * Δ02 p)
    (hx12 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).1.dx.ok = true)
    (hy12 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).1.dy.ok = true)
    (hz12 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).1.dz.ok = true)
    (hx012 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).2.dx.ok = true)
    (hy012 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).2.dy.ok = true)
    (hz012 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).2.dz.ok = true) :
    A3Sound (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).1 B
      (fun p => f1 p * g12 p + f12 p * g2 p)
      (fun p => (f1x p * g12 p + f1 p * g12x p) + (f12x p * g2 p + f12 p * g2x p))
      (fun p => (f1y p * g12 p + f1 p * g12y p) + (f12y p * g2 p + f12 p * g2y p))
      (fun p => (f1z p * g12 p + f1 p * g12z p) + (f12z p * g2 p + f12 p * g2z p)) ∧
    A3Sound (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).2 B
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p)
      (fun p => ((f0x p * g012 p + f0 p * g012x p) + (f01x p * g12 p + f01 p * g12x p)) +
        (f012x p * g2 p + f012 p * g2x p))
      (fun p => ((f0y p * g012 p + f0 p * g012y p) + (f01y p * g12 p + f01 p * g12y p)) +
        (f012y p * g2 p + f012 p * g2y p))
      (fun p => ((f0z p * g012 p + f0 p * g012z p) + (f01z p * g12 p + f01 p * g12z p)) +
        (f012z p * g2 p + f012 p * g2z p)) ∧
    (∀ p, B p → f2 p * g2 p - f1 p * g1 p = (f1 p * g12 p + f12 p * g2 p) * Δ12 p) ∧
    (∀ p, B p → (f1 p * g12 p + f12 p * g2 p) - (f0 p * g01 p + f01 p * g1 p) =
      ((f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) * Δ02 p) := by
  have hx12' := bAdd_ok hx12; have hy12' := bAdd_ok hy12; have hz12' := bAdd_ok hz12
  have hx012' := bAdd_ok hx012; have hx012a := bAdd_ok hx012'.1
  have hy012' := bAdd_ok hy012; have hy012a := bAdd_ok hy012'.1
  have hz012' := bAdd_ok hz012; have hz012a := bAdd_ok hz012'.1
  refine ⟨
    (ha4.c1.mul hb4c12 hx12'.1 hy12'.1 hz12'.1).add
      (ha4.c12.mul hb3c2 hx12'.2 hy12'.2 hz12'.2) hx12 hy12 hz12,
    ((ha3.c0.mul hb4c012 hx012a.1 hy012a.1 hz012a.1).add
        (ha4.c01.mul hb4c12 hx012a.2 hy012a.2 hz012a.2) hx012'.1 hy012'.1 hz012'.1).add
      (ha4.c012.mul hb3c2 hx012'.2 hy012'.2 hz012'.2) hx012 hy012 hz012,
    fun p hp => by linear_combination f1 p * hg12 p hp + g2 p * ha4.r12 p hp,
    fun p hp => by
      have hΔp := hΔ p hp
      have ha1 := ha4.r01 p hp; have ha2 := ha4.r12 p hp; have ha3' := ha4.r012 p hp
      have hb2 := hg12 p hp; have hb3' := hg012 p hp
      rw [hΔp] at ha3' hb3' ⊢
      linear_combination f0 p * hb3' + g2 p * ha3' + g12 p * ha1 + f01 p * hb2⟩

lemma T4A3.invBot2_sound {c4 : T4A3} {i3 : T3A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z
      f1 f01 f12 f012 f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z :
      ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (hi3 : T3A3Sound i3 B Δ02 (fun p => (f0 p)⁻¹) (fun p => (f2 p)⁻¹)
      (fun p => -f02 p * (f0 p)⁻¹ * (f2 p)⁻¹)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p)
      (fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0z p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p)
      (fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2z p)
      f02x f02y f02z)
    (hc4 : T4A3Sound c4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (hf0 : ∀ p, B p → f0 p ≠ 0) (hf2 : ∀ p, B p → f2 p ≠ 0)
    (hx12 : (T4A3.invBot2 c4 i3).1.dx.ok = true)
    (hy12 : (T4A3.invBot2 c4 i3).1.dy.ok = true)
    (hz12 : (T4A3.invBot2 c4 i3).1.dz.ok = true)
    (hx012 : (T4A3.invBot2 c4 i3).2.dx.ok = true)
    (hy012 : (T4A3.invBot2 c4 i3).2.dy.ok = true)
    (hz012 : (T4A3.invBot2 c4 i3).2.dz.ok = true) :
    (∀ p, B p → f1 p ≠ 0) ∧
    let i1 := fun p => (f1 p)⁻¹
    let i1x := fun p => -(i1 p * i1 p) * f1x p
    let i1y := fun p => -(i1 p * i1 p) * f1y p
    let i1z := fun p => -(i1 p * i1 p) * f1z p
    let i0x := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0x p
    let i0y := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0y p
    let i0z := fun p => -((f0 p)⁻¹ * (f0 p)⁻¹) * f0z p
    let i2x := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2x p
    let i2y := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2y p
    let i2z := fun p => -((f2 p)⁻¹ * (f2 p)⁻¹) * f2z p
    let i12 := fun p => (-f12 p * i1 p) * (f2 p)⁻¹
    let i12x := fun p => (-f12x p * i1 p + -f12 p * i1x p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2x p
    let i12y := fun p => (-f12y p * i1 p + -f12 p * i1y p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2y p
    let i12z := fun p => (-f12z p * i1 p + -f12 p * i1z p) * (f2 p)⁻¹ + (-f12 p * i1 p) * i2z p
    let i012 := fun p => -(f0 p)⁻¹ * (f01 p * i12 p + f012 p * (f2 p)⁻¹)
    let i012x := fun p => -i0x p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01x p * i12 p + f01 p * i12x p) + (f012x p * (f2 p)⁻¹ + f012 p * i2x p))
    let i012y := fun p => -i0y p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01y p * i12 p + f01 p * i12y p) + (f012y p * (f2 p)⁻¹ + f012 p * i2y p))
    let i012z := fun p => -i0z p * (f01 p * i12 p + f012 p * (f2 p)⁻¹) +
      -(f0 p)⁻¹ * ((f01z p * i12 p + f01 p * i12z p) + (f012z p * (f2 p)⁻¹ + f012 p * i2z p))
    A3Sound (T4A3.invBot2 c4 i3).1 B i12 i12x i12y i12z ∧
    A3Sound (T4A3.invBot2 c4 i3).2 B i012 i012x i012y i012z ∧
    (∀ p, B p → (f2 p)⁻¹ - i1 p = i12 p * Δ12 p) ∧
    (∀ p, B p → i12 p - (-f01 p * (f0 p)⁻¹ * i1 p) = i012 p * Δ02 p) := by
  have hx12' := bAdd_ok hx12; have hx12a := bAdd_ok (bMul_ok hx12'.1).1
  have hy12' := bAdd_ok hy12; have hy12a := bAdd_ok (bMul_ok hy12'.1).1
  have hz12' := bAdd_ok hz12; have hz12a := bAdd_ok (bMul_ok hz12'.1).1
  have hx012' := bAdd_ok hx012; have hx012b := bAdd_ok (bMul_ok hx012'.2).2
  have hy012' := bAdd_ok hy012; have hy012b := bAdd_ok (bMul_ok hy012'.2).2
  have hz012' := bAdd_ok hz012; have hz012b := bAdd_ok (bMul_ok hz012'.2).2
  have hx1_1 : (A3.inv c4.c1).dx.ok = true := (bMul_ok hx12a.2).2
  have hy1_1 : (A3.inv c4.c1).dy.ok = true := (bMul_ok hy12a.2).2
  have hz1_1 : (A3.inv c4.c1).dz.ok = true := (bMul_ok hz12a.2).2
  have hi1 := hc4.c1.inv hx1_1 hy1_1 hz1_1
  have hinv1 := bSq_ok (bNeg_ok (bMul_ok hx1_1).1)
  have hav1 := bInv_ok hinv1
  have hf1 : ∀ p, B p → f1 p ≠ 0 := fun p hp => (bInv_sound (hc4.c1.val hav1 p hp) hinv1).1
  have hneg12 := hc4.c12.neg (bMul_ok hx12a.1).1 (bMul_ok hy12a.1).1 (bMul_ok hz12a.1).1
  have hnegi0 := hi3.c0.neg (bMul_ok hx012'.1).1 (bMul_ok (bAdd_ok hy012).1).1 (bMul_ok hz012'.1).1
  have hi12 := (hneg12.mul hi1 (bMul_ok hx12'.1).1 (bMul_ok hy12'.1).1 (bMul_ok hz12'.1).1).mul
    hi3.c2 hx12 hy12 hz12
  have hi012 := hnegi0.mul
    ((hc4.c01.mul hi12 hx012b.1 hy012b.1 hz012b.1).add
      (hc4.c012.mul hi3.c2 hx012b.2 hy012b.2 hz012b.2)
      (bMul_ok hx012'.2).2 (bMul_ok hy012'.2).2 (bMul_ok hz012'.2).2)
    hx012 hy012 hz012
  refine ⟨hf1, hi12, hi012, ?_, ?_⟩
  · intro p hp
    have h := hc4.r12 p hp
    field_simp [hf1 p hp, hf2 p hp]
    linear_combination -h
  · intro p hp
    have hΔp := hΔ p hp
    have h1 := hc4.r01 p hp; have h2 := hc4.r12 p hp; have h3 := hc4.r012 p hp
    rw [hΔp] at h3 ⊢
    field_simp [hf0 p hp, hf1 p hp, hf2 p hp]
    linear_combination f12 p * h1 + f01 p * h2 - f1 p * h3

/-! #### 5d. `BT3B`, `BT7B`, `BT3A`, `BT7A` (2- and 3-Node Divided Differences) -/

/-- Soundness invariant for `BT3B`: 2-node divided-difference enclosure with `f1 - f0 = f01 * Δ01`. -/
structure BT3BSound (a : BT3B) (Δ01 f0 f1 f01 : ℝ) : Prop where
  c0  : a.c0.contains f0
  c1  : a.c1.contains f1
  c01 : a.c01.contains f01
  rel : f1 - f0 = f01 * Δ01

/-- Soundness invariant for `BT7B`: 3-node divided-difference enclosure with `Δ02 = Δ01 + Δ12`. -/
structure BT7BSound (a : BT7B) (Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012 : ℝ) : Prop where
  c0   : a.c0.contains f0
  c1   : a.c1.contains f1
  c2   : a.c2.contains f2
  c01  : a.c01.contains f01
  c02  : a.c02.contains f02
  c12  : a.c12.contains f12
  c012 : a.c012.contains f012
  r01  : f1 - f0 = f01 * Δ01
  r02  : f2 - f0 = f02 * Δ02
  r12  : f2 - f1 = f12 * Δ12
  r012 : f12 - f01 = f012 * Δ02

lemma BT3BSound.const {v : Ball48} {Δ01 k : ℝ} (hv : v.contains k) :
    BT3BSound (BT3B.const v) Δ01 k k 0 where
  c0  := hv
  c1  := hv
  c01 := by have hz : Ball48.ofInt 0 = b0 := rfl; simpa [BT3B.const, hz] using b0_contains
  rel := by ring

lemma BT3BSound.add {a b : BT3B} {Δ01 f0 f1 f01 g0 g1 g01 : ℝ}
    (ha : BT3BSound a Δ01 f0 f1 f01) (hb : BT3BSound b Δ01 g0 g1 g01)
    (hok0 : (a.add b).c0.ok = true) (hok1 : (a.add b).c1.ok = true) (hok01 : (a.add b).c01.ok = true) :
    BT3BSound (a.add b) Δ01 (f0 + g0) (f1 + g1) (f01 + g01) where
  c0  := Ball48.add_sound ha.c0 hb.c0 hok0
  c1  := Ball48.add_sound ha.c1 hb.c1 hok1
  c01 := Ball48.add_sound ha.c01 hb.c01 hok01
  rel := by linear_combination ha.rel + hb.rel

lemma BT3BSound.sub {a b : BT3B} {Δ01 f0 f1 f01 g0 g1 g01 : ℝ}
    (ha : BT3BSound a Δ01 f0 f1 f01) (hb : BT3BSound b Δ01 g0 g1 g01)
    (hok0 : (a.sub b).c0.ok = true) (hok1 : (a.sub b).c1.ok = true) (hok01 : (a.sub b).c01.ok = true) :
    BT3BSound (a.sub b) Δ01 (f0 - g0) (f1 - g1) (f01 - g01) where
  c0  := Ball48.sub_sound ha.c0 hb.c0 hok0
  c1  := Ball48.sub_sound ha.c1 hb.c1 hok1
  c01 := Ball48.sub_sound ha.c01 hb.c01 hok01
  rel := by linear_combination ha.rel - hb.rel

lemma BT3BSound.scale {a : BT3B} {s : Ball48} {Δ01 f0 f1 f01 k : ℝ}
    (ha : BT3BSound a Δ01 f0 f1 f01) (hs : s.contains k)
    (hok0 : (a.scale s).c0.ok = true) (hok1 : (a.scale s).c1.ok = true) (hok01 : (a.scale s).c01.ok = true) :
    BT3BSound (a.scale s) Δ01 (f0 * k) (f1 * k) (f01 * k) where
  c0  := Ball48.mul_sound ha.c0 hs hok0
  c1  := Ball48.mul_sound ha.c1 hs hok1
  c01 := Ball48.mul_sound ha.c01 hs hok01
  rel := by linear_combination k * ha.rel

lemma BT3BSound.mul {a b : BT3B} {Δ01 f0 f1 f01 g0 g1 g01 : ℝ}
    (ha : BT3BSound a Δ01 f0 f1 f01) (hb : BT3BSound b Δ01 g0 g1 g01)
    (hok0 : (a.mul b).c0.ok = true) (hok1 : (a.mul b).c1.ok = true) (hok01 : (a.mul b).c01.ok = true) :
    BT3BSound (a.mul b) Δ01 (f0 * g0) (f1 * g1) (f0 * g01 + f01 * g1) where
  c0  := Ball48.mul_sound ha.c0 hb.c0 hok0
  c1  := Ball48.mul_sound ha.c1 hb.c1 hok1
  c01 :=
    have h := ballAdd_ok hok01
    Ball48.add_sound (Ball48.mul_sound ha.c0 hb.c01 h.1) (Ball48.mul_sound ha.c01 hb.c1 h.2) hok01
  rel := by linear_combination f0 * hb.rel + g1 * ha.rel

lemma BT3BSound.inv {c : BT3B} {Δ01 f0 f1 f01 : ℝ}
    (hc : BT3BSound c Δ01 f0 f1 f01)
    (hok0 : c.inv.c0.ok = true) (hok1 : c.inv.c1.ok = true) (hok01 : c.inv.c01.ok = true) :
    f0 ≠ 0 ∧ f1 ≠ 0 ∧ BT3BSound c.inv Δ01 f0⁻¹ f1⁻¹ (-f01 * f0⁻¹ * f1⁻¹) := by
  have hi0 := regimeIII_ballInv_sound hc.c0 hok0
  have hi1 := regimeIII_ballInv_sound hc.c1 hok1
  refine ⟨hi0.1, hi1.1, {
    c0  := hi0.2
    c1  := hi1.2
    c01 := by
      have h1 := ballMul_ok hok01
      have h2 := ballMul_ok h1.1
      exact Ball48.mul_sound (Ball48.mul_sound (Ball48.neg_sound hc.c01 h2.1)
        hi0.2 h1.1) hi1.2 hok01
    rel := by
      have h := hc.rel
      field_simp [hi0.1, hi1.1]
      linear_combination -h
  }⟩

lemma BT3BSound.sqrt {c : BT3B} {Δ01 f0 f1 f01 : ℝ}
    (hc : BT3BSound c Δ01 f0 f1 f01)
    (hok01 : c.sqrt.c01.ok = true) :
    0 ≤ f0 ∧ 0 ≤ f1 ∧ Real.sqrt f0 + Real.sqrt f1 ≠ 0 ∧
    BT3BSound c.sqrt Δ01 (Real.sqrt f0) (Real.sqrt f1) (f01 / (Real.sqrt f0 + Real.sqrt f1)) := by
  have hd := ballDiv_ok hok01
  have hsum_ok := ballAdd_ok hd.2.2
  have hs0 := Ball48.sqrt_sound hc.c0 hsum_ok.1
  have hs1 := Ball48.sqrt_sound hc.c1 hsum_ok.2
  have hdiv := regimeIII_ballDiv_sound hc.c01 (Ball48.add_sound hs0.2 hs1.2 hd.2.2) hok01
  refine ⟨hs0.1, hs1.1, hdiv.1, {
    c0  := hs0.2
    c1  := hs1.2
    c01 := hdiv.2
    rel := by
      have h := hc.rel
      have hq0 : Real.sqrt f0 * Real.sqrt f0 = f0 := Real.mul_self_sqrt hs0.1
      have hq1 : Real.sqrt f1 * Real.sqrt f1 = f1 := Real.mul_self_sqrt hs1.1
      field_simp [hdiv.1]
      linarith
  }⟩

lemma BT7BSound.const {v : Ball48} {Δ01 Δ12 Δ02 k : ℝ} (hv : v.contains k) :
    BT7BSound (BT7B.const v) Δ01 Δ12 Δ02 k k k 0 0 0 0 where
  c0   := hv
  c1   := hv
  c2   := hv
  c01  := by have hz : Ball48.ofInt 0 = b0 := rfl; simpa [BT7B.const, hz] using b0_contains
  c02  := by have hz : Ball48.ofInt 0 = b0 := rfl; simpa [BT7B.const, hz] using b0_contains
  c12  := by have hz : Ball48.ofInt 0 = b0 := rfl; simpa [BT7B.const, hz] using b0_contains
  c012 := by have hz : Ball48.ofInt 0 = b0 := rfl; simpa [BT7B.const, hz] using b0_contains
  r01  := by ring
  r02  := by ring
  r12  := by ring
  r012 := by ring

lemma BT7BSound.add {a b : BT7B}
    {Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012 g0 g1 g2 g01 g02 g12 g012 : ℝ}
    (ha : BT7BSound a Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012)
    (hb : BT7BSound b Δ01 Δ12 Δ02 g0 g1 g2 g01 g02 g12 g012)
    (hok0 : (a.add b).c0.ok = true) (hok1 : (a.add b).c1.ok = true) (hok2 : (a.add b).c2.ok = true)
    (hok01 : (a.add b).c01.ok = true) (hok02 : (a.add b).c02.ok = true)
    (hok12 : (a.add b).c12.ok = true) (hok012 : (a.add b).c012.ok = true) :
    BT7BSound (a.add b) Δ01 Δ12 Δ02
      (f0 + g0) (f1 + g1) (f2 + g2) (f01 + g01) (f02 + g02) (f12 + g12) (f012 + g012) where
  c0   := Ball48.add_sound ha.c0 hb.c0 hok0
  c1   := Ball48.add_sound ha.c1 hb.c1 hok1
  c2   := Ball48.add_sound ha.c2 hb.c2 hok2
  c01  := Ball48.add_sound ha.c01 hb.c01 hok01
  c02  := Ball48.add_sound ha.c02 hb.c02 hok02
  c12  := Ball48.add_sound ha.c12 hb.c12 hok12
  c012 := Ball48.add_sound ha.c012 hb.c012 hok012
  r01  := by linear_combination ha.r01 + hb.r01
  r02  := by linear_combination ha.r02 + hb.r02
  r12  := by linear_combination ha.r12 + hb.r12
  r012 := by linear_combination ha.r012 + hb.r012

lemma BT7BSound.sub {a b : BT7B}
    {Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012 g0 g1 g2 g01 g02 g12 g012 : ℝ}
    (ha : BT7BSound a Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012)
    (hb : BT7BSound b Δ01 Δ12 Δ02 g0 g1 g2 g01 g02 g12 g012)
    (hok0 : (a.sub b).c0.ok = true) (hok1 : (a.sub b).c1.ok = true) (hok2 : (a.sub b).c2.ok = true)
    (hok01 : (a.sub b).c01.ok = true) (hok02 : (a.sub b).c02.ok = true)
    (hok12 : (a.sub b).c12.ok = true) (hok012 : (a.sub b).c012.ok = true) :
    BT7BSound (a.sub b) Δ01 Δ12 Δ02
      (f0 - g0) (f1 - g1) (f2 - g2) (f01 - g01) (f02 - g02) (f12 - g12) (f012 - g012) where
  c0   := Ball48.sub_sound ha.c0 hb.c0 hok0
  c1   := Ball48.sub_sound ha.c1 hb.c1 hok1
  c2   := Ball48.sub_sound ha.c2 hb.c2 hok2
  c01  := Ball48.sub_sound ha.c01 hb.c01 hok01
  c02  := Ball48.sub_sound ha.c02 hb.c02 hok02
  c12  := Ball48.sub_sound ha.c12 hb.c12 hok12
  c012 := Ball48.sub_sound ha.c012 hb.c012 hok012
  r01  := by linear_combination ha.r01 - hb.r01
  r02  := by linear_combination ha.r02 - hb.r02
  r12  := by linear_combination ha.r12 - hb.r12
  r012 := by linear_combination ha.r012 - hb.r012

lemma BT7BSound.scale {a : BT7B} {s : Ball48}
    {Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012 k : ℝ}
    (ha : BT7BSound a Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012) (hs : s.contains k)
    (hok0 : (a.scale s).c0.ok = true) (hok1 : (a.scale s).c1.ok = true) (hok2 : (a.scale s).c2.ok = true)
    (hok01 : (a.scale s).c01.ok = true) (hok02 : (a.scale s).c02.ok = true)
    (hok12 : (a.scale s).c12.ok = true) (hok012 : (a.scale s).c012.ok = true) :
    BT7BSound (a.scale s) Δ01 Δ12 Δ02
      (f0 * k) (f1 * k) (f2 * k) (f01 * k) (f02 * k) (f12 * k) (f012 * k) where
  c0   := Ball48.mul_sound ha.c0 hs hok0
  c1   := Ball48.mul_sound ha.c1 hs hok1
  c2   := Ball48.mul_sound ha.c2 hs hok2
  c01  := Ball48.mul_sound ha.c01 hs hok01
  c02  := Ball48.mul_sound ha.c02 hs hok02
  c12  := Ball48.mul_sound ha.c12 hs hok12
  c012 := Ball48.mul_sound ha.c012 hs hok012
  r01  := by linear_combination k * ha.r01
  r02  := by linear_combination k * ha.r02
  r12  := by linear_combination k * ha.r12
  r012 := by linear_combination k * ha.r012

lemma BT7BSound.mul {a b : BT7B}
    {Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012 g0 g1 g2 g01 g02 g12 g012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (ha : BT7BSound a Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012)
    (hb : BT7BSound b Δ01 Δ12 Δ02 g0 g1 g2 g01 g02 g12 g012)
    (hok0 : (a.mul b).c0.ok = true) (hok1 : (a.mul b).c1.ok = true) (hok2 : (a.mul b).c2.ok = true)
    (hok01 : (a.mul b).c01.ok = true) (hok02 : (a.mul b).c02.ok = true)
    (hok12 : (a.mul b).c12.ok = true) (hok012 : (a.mul b).c012.ok = true) :
    BT7BSound (a.mul b) Δ01 Δ12 Δ02
      (f0 * g0) (f1 * g1) (f2 * g2)
      (f0 * g01 + f01 * g1)
      (f0 * g02 + f02 * g2)
      (f1 * g12 + f12 * g2)
      ((f0 * g012 + f01 * g12) + f012 * g2) := by
  have h01 := ballAdd_ok hok01
  have h02 := ballAdd_ok hok02
  have h12 := ballAdd_ok hok12
  have h012 := ballAdd_ok hok012
  have h012a := ballAdd_ok h012.1
  refine {
    c0   := Ball48.mul_sound ha.c0 hb.c0 hok0
    c1   := Ball48.mul_sound ha.c1 hb.c1 hok1
    c2   := Ball48.mul_sound ha.c2 hb.c2 hok2
    c01  := Ball48.add_sound (Ball48.mul_sound ha.c0 hb.c01 h01.1) (Ball48.mul_sound ha.c01 hb.c1 h01.2) hok01
    c02  := Ball48.add_sound (Ball48.mul_sound ha.c0 hb.c02 h02.1) (Ball48.mul_sound ha.c02 hb.c2 h02.2) hok02
    c12  := Ball48.add_sound (Ball48.mul_sound ha.c1 hb.c12 h12.1) (Ball48.mul_sound ha.c12 hb.c2 h12.2) hok12
    c012 := Ball48.add_sound
      (Ball48.add_sound (Ball48.mul_sound ha.c0 hb.c012 h012a.1) (Ball48.mul_sound ha.c01 hb.c12 h012a.2) h012.1)
      (Ball48.mul_sound ha.c012 hb.c2 h012.2) hok012
    r01  := by linear_combination f0 * hb.r01 + g1 * ha.r01
    r02  := by linear_combination f0 * hb.r02 + g2 * ha.r02
    r12  := by linear_combination f1 * hb.r12 + g2 * ha.r12
    r012 := by
      have ha1 := ha.r01; have ha2 := ha.r12; have ha3' := ha.r012
      have hb1 := hb.r01; have hb2 := hb.r12; have hb3' := hb.r012
      subst hΔ
      linear_combination f0 * hb3' + g2 * ha3' + g12 * ha1 + f01 * hb2
  }

lemma BT7BSound.inv {c : BT7B}
    {Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (hc : BT7BSound c Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012)
    (hok0 : c.inv.c0.ok = true) (hok1 : c.inv.c1.ok = true) (hok2 : c.inv.c2.ok = true)
    (hok01 : c.inv.c01.ok = true) (hok02 : c.inv.c02.ok = true)
    (hok12 : c.inv.c12.ok = true) (hok012 : c.inv.c012.ok = true) :
    f0 ≠ 0 ∧ f1 ≠ 0 ∧ f2 ≠ 0 ∧
    BT7BSound c.inv Δ01 Δ12 Δ02 f0⁻¹ f1⁻¹ f2⁻¹
      (-f01 * f0⁻¹ * f1⁻¹)
      (-f02 * f0⁻¹ * f2⁻¹)
      (-f12 * f1⁻¹ * f2⁻¹)
      (-f0⁻¹ * (f01 * (-f12 * f1⁻¹ * f2⁻¹) + f012 * f2⁻¹)) := by
  have hi0 := regimeIII_ballInv_sound hc.c0 hok0
  have hi1 := regimeIII_ballInv_sound hc.c1 hok1
  have hi2 := regimeIII_ballInv_sound hc.c2 hok2
  have h01 := ballMul_ok hok01; have h01a := ballMul_ok h01.1
  have h02 := ballMul_ok hok02; have h02a := ballMul_ok h02.1
  have h12 := ballMul_ok hok12; have h12a := ballMul_ok h12.1
  have h012 := ballMul_ok hok012; have h012b := ballAdd_ok h012.2
  have hi12c : c.inv.c12.contains (-f12 * f1⁻¹ * f2⁻¹) :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.neg_sound hc.c12 h12a.1) hi1.2 h12.1) hi2.2 hok12
  refine ⟨hi0.1, hi1.1, hi2.1, {
    c0   := hi0.2
    c1   := hi1.2
    c2   := hi2.2
    c01  := Ball48.mul_sound (Ball48.mul_sound (Ball48.neg_sound hc.c01 h01a.1) hi0.2 h01.1) hi1.2 hok01
    c02  := Ball48.mul_sound (Ball48.mul_sound (Ball48.neg_sound hc.c02 h02a.1) hi0.2 h02.1) hi2.2 hok02
    c12  := hi12c
    c012 := Ball48.mul_sound (Ball48.neg_sound hi0.2 h012.1)
      (Ball48.add_sound (Ball48.mul_sound hc.c01 hi12c h012b.1)
        (Ball48.mul_sound hc.c012 hi2.2 h012b.2) h012.2) hok012
    r01  := by have h := hc.r01; field_simp [hi0.1, hi1.1]; linear_combination -h
    r02  := by have h := hc.r02; field_simp [hi0.1, hi2.1]; linear_combination -h
    r12  := by have h := hc.r12; field_simp [hi1.1, hi2.1]; linear_combination -h
    r012 := by
      have h1 := hc.r01; have h2 := hc.r12; have h3 := hc.r012
      subst hΔ
      field_simp [hi0.1, hi1.1, hi2.1]
      linear_combination f12 * h1 + f01 * h2 - f1 * h3
  }⟩

lemma BT7BSound.sqrt {c : BT7B}
    {Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012 : ℝ}
    (hΔ : Δ02 = Δ01 + Δ12)
    (hc : BT7BSound c Δ01 Δ12 Δ02 f0 f1 f2 f01 f02 f12 f012)
    (hok01 : c.sqrt.c01.ok = true) (hok02 : c.sqrt.c02.ok = true)
    (hok12 : c.sqrt.c12.ok = true) (hok012 : c.sqrt.c012.ok = true) :
    0 ≤ f0 ∧ 0 ≤ f1 ∧ 0 ≤ f2 ∧
    Real.sqrt f0 + Real.sqrt f1 ≠ 0 ∧
    Real.sqrt f0 + Real.sqrt f2 ≠ 0 ∧
    Real.sqrt f1 + Real.sqrt f2 ≠ 0 ∧
    BT7BSound c.sqrt Δ01 Δ12 Δ02 (Real.sqrt f0) (Real.sqrt f1) (Real.sqrt f2)
      (f01 / (Real.sqrt f0 + Real.sqrt f1))
      (f02 / (Real.sqrt f0 + Real.sqrt f2))
      (f12 / (Real.sqrt f1 + Real.sqrt f2))
      ((f012 - (f01 / (Real.sqrt f0 + Real.sqrt f1)) * (f12 / (Real.sqrt f1 + Real.sqrt f2))) /
        (Real.sqrt f0 + Real.sqrt f2)) := by
  have hd01 := ballDiv_ok hok01; have ha01 := ballAdd_ok hd01.2.2
  have hd02 := ballDiv_ok hok02; have ha02 := ballAdd_ok hd02.2.2
  have hd12 := ballDiv_ok hok12
  have hs0 := Ball48.sqrt_sound hc.c0 ha01.1
  have hs1 := Ball48.sqrt_sound hc.c1 ha01.2
  have hs2 := Ball48.sqrt_sound hc.c2 ha02.2
  have h01 := regimeIII_ballDiv_sound hc.c01 (Ball48.add_sound hs0.2 hs1.2 hd01.2.2) hok01
  have h02 := regimeIII_ballDiv_sound hc.c02 (Ball48.add_sound hs0.2 hs2.2 hd02.2.2) hok02
  have h12 := regimeIII_ballDiv_sound hc.c12 (Ball48.add_sound hs1.2 hs2.2 hd12.2.2) hok12
  have hd012 := ballDiv_ok hok012; have hsub012 := ballSub_ok hd012.1
  have h012 := regimeIII_ballDiv_sound
    (Ball48.sub_sound hc.c012 (Ball48.mul_sound h01.2 h12.2 hsub012.2) hd012.1)
    (Ball48.add_sound hs0.2 hs2.2 hd012.2.2) hok012
  refine ⟨hs0.1, hs1.1, hs2.1, h01.1, h02.1, h12.1, {
    c0   := hs0.2
    c1   := hs1.2
    c2   := hs2.2
    c01  := h01.2
    c02  := h02.2
    c12  := h12.2
    c012 := h012.2
    r01  := by
      have h := hc.r01
      have hq0 := Real.mul_self_sqrt hs0.1; have hq1 := Real.mul_self_sqrt hs1.1
      field_simp [h01.1]; linarith
    r02  := by
      have h := hc.r02
      have hq0 := Real.mul_self_sqrt hs0.1; have hq2 := Real.mul_self_sqrt hs2.1
      field_simp [h02.1]; linarith
    r12  := by
      have h := hc.r12
      have hq1 := Real.mul_self_sqrt hs1.1; have hq2 := Real.mul_self_sqrt hs2.1
      field_simp [h12.1]; linarith
    r012 := by
      have h1 := hc.r01; have h2 := hc.r12; have h3 := hc.r012
      have hq0 := Real.sq_sqrt hs0.1
      have hq1 := Real.sq_sqrt hs1.1
      have hq2 := Real.sq_sqrt hs2.1
      rw [← hq0] at h1
      rw [← hq1] at h1 h2
      rw [← hq2] at h2
      subst hΔ
      field_simp [h01.1, h12.1, h02.1]
      linear_combination (Real.sqrt f0 + Real.sqrt f1) * (Real.sqrt f1 + Real.sqrt f2) * h3
        - f12 * h1 - f01 * h2
  }⟩

/-- Soundness invariant for `BT3A` (`AD3`-valued 2-node divided differences) over `B ⊆ ℝ × ℝ × ℝ`. -/
structure BT3ASound (a : BT3A) (B : ℝ × ℝ × ℝ → Prop) (Δ01 : ℝ × ℝ × ℝ → ℝ)
    (f0 f1 f01 f0x f0y f0z f1x f1y f1z f01x f01y f01z : ℝ × ℝ × ℝ → ℝ) : Prop where
  c0  : AD3Sound a.c0 B f0 f0x f0y f0z
  c1  : AD3Sound a.c1 B f1 f1x f1y f1z
  c01 : AD3Sound a.c01 B f01 f01x f01y f01z
  rel : ∀ p, B p → f1 p - f0 p = f01 p * Δ01 p

/-- Soundness invariant for `BT7A` (`AD3`-valued 3-node divided differences) over `B ⊆ ℝ × ℝ × ℝ`. -/
structure BT7ASound (a : BT7A) (B : ℝ × ℝ × ℝ → Prop) (Δ01 Δ12 Δ02 : ℝ × ℝ × ℝ → ℝ)
    (f0 f1 f2 f01 f02 f12 f012
      f0x f0y f0z f1x f1y f1z f2x f2y f2z
      f01x f01y f01z f02x f02y f02z f12x f12y f12z f012x f012y f012z : ℝ × ℝ × ℝ → ℝ) : Prop where
  c0   : AD3Sound a.c0 B f0 f0x f0y f0z
  c1   : AD3Sound a.c1 B f1 f1x f1y f1z
  c2   : AD3Sound a.c2 B f2 f2x f2y f2z
  c01  : AD3Sound a.c01 B f01 f01x f01y f01z
  c02  : AD3Sound a.c02 B f02 f02x f02y f02z
  c12  : AD3Sound a.c12 B f12 f12x f12y f12z
  c012 : AD3Sound a.c012 B f012 f012x f012y f012z
  r01  : ∀ p, B p → f1 p - f0 p = f01 p * Δ01 p
  r02  : ∀ p, B p → f2 p - f0 p = f02 p * Δ02 p
  r12  : ∀ p, B p → f2 p - f1 p = f12 p * Δ12 p
  r012 : ∀ p, B p → f12 p - f01 p = f012 p * Δ02 p

lemma BT3ASound.const {v : AD3} {B : ℝ × ℝ × ℝ → Prop} {Δ01 f fv fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (hv : AD3Sound v B f fx fy fz) :
    BT3ASound (BT3A.const v) B Δ01 f f (fun _ => 0) fx fy fz fx fy fz
      (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  c0  := hv
  c1  := hv
  c01 := AD3Sound.const b0_contains
  rel := fun _ _ => by ring

lemma BT3ASound.add {a b : BT3A} {B : ℝ × ℝ × ℝ → Prop} {Δ01 : ℝ × ℝ × ℝ → ℝ}
    {f0 f1 f01 f0x f0y f0z f1x f1y f1z f01x f01y f01z
      g0 g1 g01 g0x g0y g0z g1x g1y g1z g01x g01y g01z : ℝ × ℝ × ℝ → ℝ}
    (ha : BT3ASound a B Δ01 f0 f1 f01 f0x f0y f0z f1x f1y f1z f01x f01y f01z)
    (hb : BT3ASound b B Δ01 g0 g1 g01 g0x g0y g0z g1x g1y g1z g01x g01y g01z)
    (hx0 : (a.add b).c0.dx.ok = true) (hy0 : (a.add b).c0.dy.ok = true) (hz0 : (a.add b).c0.dz.ok = true)
    (hx1 : (a.add b).c1.dx.ok = true) (hy1 : (a.add b).c1.dy.ok = true) (hz1 : (a.add b).c1.dz.ok = true)
    (hx01 : (a.add b).c01.dx.ok = true) (hy01 : (a.add b).c01.dy.ok = true) (hz01 : (a.add b).c01.dz.ok = true) :
    BT3ASound (a.add b) B Δ01
      (fun p => f0 p + g0 p) (fun p => f1 p + g1 p) (fun p => f01 p + g01 p)
      (fun p => f0x p + g0x p) (fun p => f0y p + g0y p) (fun p => f0z p + g0z p)
      (fun p => f1x p + g1x p) (fun p => f1y p + g1y p) (fun p => f1z p + g1z p)
      (fun p => f01x p + g01x p) (fun p => f01y p + g01y p) (fun p => f01z p + g01z p) where
  c0  := ha.c0.add hb.c0 hx0 hy0 hz0
  c1  := ha.c1.add hb.c1 hx1 hy1 hz1
  c01 := ha.c01.add hb.c01 hx01 hy01 hz01
  rel := fun p hp => by linear_combination ha.rel p hp + hb.rel p hp

lemma BT3ASound.sub {a b : BT3A} {B : ℝ × ℝ × ℝ → Prop} {Δ01 : ℝ × ℝ × ℝ → ℝ}
    {f0 f1 f01 f0x f0y f0z f1x f1y f1z f01x f01y f01z
      g0 g1 g01 g0x g0y g0z g1x g1y g1z g01x g01y g01z : ℝ × ℝ × ℝ → ℝ}
    (ha : BT3ASound a B Δ01 f0 f1 f01 f0x f0y f0z f1x f1y f1z f01x f01y f01z)
    (hb : BT3ASound b B Δ01 g0 g1 g01 g0x g0y g0z g1x g1y g1z g01x g01y g01z)
    (hx0 : (a.sub b).c0.dx.ok = true) (hy0 : (a.sub b).c0.dy.ok = true) (hz0 : (a.sub b).c0.dz.ok = true)
    (hx1 : (a.sub b).c1.dx.ok = true) (hy1 : (a.sub b).c1.dy.ok = true) (hz1 : (a.sub b).c1.dz.ok = true)
    (hx01 : (a.sub b).c01.dx.ok = true) (hy01 : (a.sub b).c01.dy.ok = true) (hz01 : (a.sub b).c01.dz.ok = true) :
    BT3ASound (a.sub b) B Δ01
      (fun p => f0 p - g0 p) (fun p => f1 p - g1 p) (fun p => f01 p - g01 p)
      (fun p => f0x p - g0x p) (fun p => f0y p - g0y p) (fun p => f0z p - g0z p)
      (fun p => f1x p - g1x p) (fun p => f1y p - g1y p) (fun p => f1z p - g1z p)
      (fun p => f01x p - g01x p) (fun p => f01y p - g01y p) (fun p => f01z p - g01z p) where
  c0  := ha.c0.sub hb.c0 hx0 hy0 hz0
  c1  := ha.c1.sub hb.c1 hx1 hy1 hz1
  c01 := ha.c01.sub hb.c01 hx01 hy01 hz01
  rel := fun p hp => by linear_combination ha.rel p hp - hb.rel p hp

lemma BT3ASound.mul {a b : BT3A} {B : ℝ × ℝ × ℝ → Prop} {Δ01 : ℝ × ℝ × ℝ → ℝ}
    {f0 f1 f01 f0x f0y f0z f1x f1y f1z f01x f01y f01z
      g0 g1 g01 g0x g0y g0z g1x g1y g1z g01x g01y g01z : ℝ × ℝ × ℝ → ℝ}
    (ha : BT3ASound a B Δ01 f0 f1 f01 f0x f0y f0z f1x f1y f1z f01x f01y f01z)
    (hb : BT3ASound b B Δ01 g0 g1 g01 g0x g0y g0z g1x g1y g1z g01x g01y g01z)
    (hx0 : (a.mul b).c0.dx.ok = true) (hy0 : (a.mul b).c0.dy.ok = true) (hz0 : (a.mul b).c0.dz.ok = true)
    (hx1 : (a.mul b).c1.dx.ok = true) (hy1 : (a.mul b).c1.dy.ok = true) (hz1 : (a.mul b).c1.dz.ok = true)
    (hx01 : (a.mul b).c01.dx.ok = true) (hy01 : (a.mul b).c01.dy.ok = true) (hz01 : (a.mul b).c01.dz.ok = true) :
    BT3ASound (a.mul b) B Δ01
      (fun p => f0 p * g0 p) (fun p => f1 p * g1 p) (fun p => f0 p * g01 p + f01 p * g1 p)
      (fun p => f0x p * g0 p + f0 p * g0x p)
      (fun p => f0y p * g0 p + f0 p * g0y p)
      (fun p => f0z p * g0 p + f0 p * g0z p)
      (fun p => f1x p * g1 p + f1 p * g1x p)
      (fun p => f1y p * g1 p + f1 p * g1y p)
      (fun p => f1z p * g1 p + f1 p * g1z p)
      (fun p => (f0x p * g01 p + f0 p * g01x p) + (f01x p * g1 p + f01 p * g1x p))
      (fun p => (f0y p * g01 p + f0 p * g01y p) + (f01y p * g1 p + f01 p * g1y p))
      (fun p => (f0z p * g01 p + f0 p * g01z p) + (f01z p * g1 p + f01 p * g1z p)) := by
  have hx01' := ballAdd_ok hx01
  have hy01' := ballAdd_ok hy01
  have hz01' := ballAdd_ok hz01
  refine {
    c0  := ha.c0.mul hb.c0 hx0 hy0 hz0
    c1  := ha.c1.mul hb.c1 hx1 hy1 hz1
    c01 := (ha.c0.mul hb.c01 hx01'.1 hy01'.1 hz01'.1).add
      (ha.c01.mul hb.c1 hx01'.2 hy01'.2 hz01'.2) hx01 hy01 hz01
    rel := fun p hp => by linear_combination f0 p * hb.rel p hp + g1 p * ha.rel p hp
  }

end DividedDiffSection

end MflConj39RegimeIIIADSound
