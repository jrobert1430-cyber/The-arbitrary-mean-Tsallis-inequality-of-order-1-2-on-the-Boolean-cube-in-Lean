/-
  Regime II (`0 < |ρ| < 1`) Ball48 Evaluation, 1D Soundness, 512-Bin Concavity,
  and 7-Parameter Bellman Dual Certificate Soundness (`Conj39MidRhoEval`).

  Part 1 of Regime II certificate soundness:
    1. Fast `Ball48` helpers (`bClamp01`, `bHull`, `bMin`, `bAbsMax`, `bPowDyadic`, `bPowZeroHi`).
    2. `MidRhoBasis` supporting linear (`interpLin`) and quadratic (`interpQuad`) `ρ`-bases,
       `thetaEnclosure_sound`, `bHRho_sound`, `hRho_sag_bound`, `evalU`/`evalU'`/`evalU''`
       enclosures and derivatives.
    3. `bellmanK_antitone_rho` and `DualVec7` soundness -> `BellmanDualCert`.
    4. `eval1D_sound` (`hU_1d` across `(0, 1) \ {1/2}`, incl. `c = 0` & `f2` near `c = 1/2`)
       and `concav512_sound` (512 bins `[i/512, (i+1)/512]` incl. factored bin 0).

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoBase
import Lib.RegimeCertSound

namespace MflConj39MidRhoEval

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase

/-! ### 1. Fast `Ball48` Helpers & Soundness -/

section BallHelpers

private lemma s48_pos : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
private lemma s48_ne_zero : (S48 : ℝ) ≠ 0 := ne_of_gt s48_pos

private lemma nat_mid_rad_bounds {lo hi : Nat} (hle : lo ≤ hi) :
    (((lo + hi) / 2 : Nat) : ℝ) - (((hi - lo + 1) / 2 : Nat) : ℝ) ≤ (lo : ℝ) ∧
      (hi : ℝ) ≤ (((lo + hi) / 2 : Nat) : ℝ) + (((hi - lo + 1) / 2 : Nat) : ℝ) := by
  have h1 : (lo + hi) / 2 ≤ lo + (hi - lo + 1) / 2 := by omega
  have h2 : hi ≤ (lo + hi) / 2 + (hi - lo + 1) / 2 := by omega
  have h1R : (((lo + hi) / 2 : Nat) : ℝ) ≤ (lo : ℝ) + (((hi - lo + 1) / 2 : Nat) : ℝ) := by
    exact_mod_cast h1
  exact ⟨by linarith, by exact_mod_cast h2⟩

theorem Ball48.contains_of_between {b : Ball48} {lo hi x : ℝ}
    (hlo : b.contains lo) (hhi : b.contains hi) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    b.contains x := by
  rcases hlo with ⟨hok, hlo1, _⟩
  rcases hhi with ⟨_, _, hhi2⟩
  exact ⟨hok, le_trans hlo1 h1, le_trans h2 hhi2⟩

@[inline] def bIsNonneg (a : Ball48) : Bool :=
  Bool.and a.ok (Nat.ble (Nat.add O48 a.rad) a.mid)

theorem bIsNonneg_sound {a : Ball48} {x : ℝ}
    (hnn : bIsNonneg a = true) (ha : a.contains x) : 0 ≤ x := by
  unfold bIsNonneg at hnn
  have hp := (Bool.and_eq_true _ _).mp hnn
  have hle : O48 + a.rad ≤ a.mid := Nat.ble_eq.mp hp.2
  rw [Ball48.contains_iff_scaled] at ha
  have hleR : (O48 : ℝ) + (a.rad : ℝ) ≤ (a.mid : ℝ) := by exact_mod_cast hle
  have hxS : 0 ≤ x * (S48 : ℝ) := by linarith [ha.2.1]
  exact nonneg_of_mul_nonneg_left hxS s48_pos

theorem b1_sound : b1.contains (1 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩
  · change ((O48 + 1 * S48 : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ 1 * (S48 : ℝ)
    push_cast; linarith
  · change 1 * (S48 : ℝ) ≤ ((O48 + 1 * S48 : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
    push_cast; linarith

theorem b0_sound : b0.contains (0 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩
  · dsimp [b0]; linarith
  · dsimp [b0]; linarith

theorem b2_sound : b2.contains (2 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩
  · change ((O48 + 2 * S48 : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ 2 * (S48 : ℝ)
    push_cast; linarith
  · change 2 * (S48 : ℝ) ≤ ((O48 + 2 * S48 : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
    push_cast; linarith

theorem b4_sound : b4.contains (4 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩
  · change ((O48 + 4 * S48 : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ 4 * (S48 : ℝ)
    push_cast; linarith
  · change 4 * (S48 : ℝ) ≤ ((O48 + 4 * S48 : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
    push_cast; linarith

theorem b1_2_sound : b1_2.contains (1 / 2 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  have hS : (S48 / 2 : Nat) * 2 = S48 := by unfold S48; norm_num
  have hSR : ((S48 / 2 : Nat) : ℝ) = (S48 : ℝ) / 2 := by
    have : ((S48 / 2 : Nat) : ℝ) * 2 = (S48 : ℝ) := by exact_mod_cast hS
    linarith
  refine ⟨rfl, ?_, ?_⟩
  · change ((O48 + S48 / 2 : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ (1 / 2 : ℝ) * (S48 : ℝ)
    push_cast; rw [hSR]; linarith
  · change (1 / 2 : ℝ) * (S48 : ℝ) ≤ ((O48 + S48 / 2 : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
    push_cast; rw [hSR]; linarith

def b1_4 : Ball48 := { mid := Nat.add O48 (Nat.div S48 4), rad := 0, ok := true }

theorem b1_4_sound : b1_4.contains (1 / 4 : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  have hS : (S48 / 4 : Nat) * 4 = S48 := by unfold S48; norm_num
  have hSR : ((S48 / 4 : Nat) : ℝ) = (S48 : ℝ) / 4 := by
    have : ((S48 / 4 : Nat) : ℝ) * 4 = (S48 : ℝ) := by exact_mod_cast hS
    linarith
  refine ⟨rfl, ?_, ?_⟩
  · change ((O48 + S48 / 4 : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ (1 / 4 : ℝ) * (S48 : ℝ)
    push_cast; rw [hSR]; linarith
  · change (1 / 4 : ℝ) * (S48 : ℝ) ≤ ((O48 + S48 / 4 : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
    push_cast; rw [hSR]; linarith

/-- Clamp a `Ball48` known to contain `x ∈ [0, 1]` so `O48 + rad ≤ mid` holds. -/
def bClamp01 (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.max O48 (Nat.sub a.mid a.rad)
    let hi := Nat.min (Nat.add O48 S48) (Nat.add a.mid a.rad)
    if lo > hi then { mid := 0, rad := 0, ok := false }
    else
      let rad := Nat.shiftRight (Nat.add (Nat.sub hi lo) 1) 1
      let mid := Nat.max (Nat.add O48 rad) (Nat.shiftRight (Nat.add lo hi) 1)
      { mid := mid, rad := rad, ok := true }

lemma bClamp01_ok_and_nonneg {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (bClamp01 a).ok = true ∧ O48 + (bClamp01 a).rad ≤ (bClamp01 a).mid ∧
      (bClamp01 a).contains x := by
  have haS := (Ball48.contains_iff_scaled a x).mp ha
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
  have hxlo_S : (O48 : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
    have : 0 ≤ x * (S48 : ℝ) := mul_nonneg hx0 hS.le
    linarith
  have hxhi_S : x * (S48 : ℝ) + (O48 : ℝ) ≤ (O48 : ℝ) + (S48 : ℝ) := by
    have : x * (S48 : ℝ) ≤ (S48 : ℝ) := by nlinarith
    linarith
  have hsub_le : ((Nat.sub a.mid a.rad : Nat) : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
    by_cases h : a.rad ≤ a.mid
    · rw [show Nat.sub a.mid a.rad = a.mid - a.rad from rfl, Nat.cast_sub h]; linarith [haS.2.1]
    · have hz : Nat.sub a.mid a.rad = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le h))
      rw [hz, Nat.cast_zero]; linarith
  have hhi_le : x * (S48 : ℝ) + (O48 : ℝ) ≤ ((a.mid + a.rad : Nat) : ℝ) := by
    push_cast; linarith [haS.2.2]
  set lo := Nat.max O48 (Nat.sub a.mid a.rad)
  set hi := Nat.min (O48 + S48) (a.mid + a.rad)
  have hlo_real : (lo : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
    dsimp [lo]; rw [Nat.cast_max]; exact max_le hxlo_S hsub_le
  have hhi_real : x * (S48 : ℝ) + (O48 : ℝ) ≤ (hi : ℝ) := by
    dsimp [hi]; rw [Nat.cast_min]
    exact le_min (by push_cast; exact hxhi_S) hhi_le
  have hle : lo ≤ hi := by exact_mod_cast le_trans hlo_real hhi_real
  have hnot_gt : ¬ (lo > hi) := Nat.not_lt.mpr hle
  unfold bClamp01
  simp only [haS.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hnot_gt' : ¬ (Nat.max O48 (Nat.sub a.mid a.rad) > Nat.min (Nat.add O48 S48) (Nat.add a.mid a.rad)) := hnot_gt
  simp only [hnot_gt', ↓reduceIte]
  set rad := Nat.shiftRight (Nat.add (Nat.sub hi lo) 1) 1
  set mid := Nat.max (Nat.add O48 rad) (Nat.shiftRight (Nat.add lo hi) 1)
  have hrad_eq : rad = (hi - lo + 1) / 2 := by
    dsimp [rad]; exact Nat.shiftRight_eq_div_pow _ 1
  have hmid_le : (lo + hi) / 2 ≤ mid := by
    dsimp [mid]; rw [Nat.shiftRight_eq_div_pow]; exact le_max_right _ _
  have hmr := nat_mid_rad_bounds hle
  refine ⟨trivial, le_max_left _ _, ?_⟩
  rw [Ball48.contains_iff_scaled]
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · change (mid : ℝ) - (O48 : ℝ) - (rad : ℝ) ≤ x * (S48 : ℝ)
    by_cases hcase : O48 + rad ≤ (lo + hi) / 2
    · have hmid_eq : (mid : ℝ) = (((lo + hi) / 2 : Nat) : ℝ) := by
        dsimp [mid]; rw [Nat.shiftRight_eq_div_pow]
        exact_mod_cast (Nat.max_eq_right hcase)
      rw [hmid_eq, hrad_eq]; linarith [hmr.1, hlo_real]
    · have hmid_eq : (mid : ℝ) = (O48 : ℝ) + (rad : ℝ) := by
        dsimp [mid]; rw [Nat.shiftRight_eq_div_pow]
        exact_mod_cast (Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le hcase)))
      rw [hmid_eq]; linarith
  · change x * (S48 : ℝ) ≤ (mid : ℝ) - (O48 : ℝ) + (rad : ℝ)
    have hmid_ge : (((lo + hi) / 2 : Nat) : ℝ) ≤ (mid : ℝ) := by exact_mod_cast hmid_le
    rw [hrad_eq]
    linarith [hmr.2, hhi_real]

theorem bClamp01_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (bClamp01 a).contains x :=
  (bClamp01_ok_and_nonneg ha hx0 hx1).2.2

/-- Convex hull of two `Ball48` intervals (requires `rad ≤ mid`). -/
def bHull (a b : Ball48) : Ball48 :=
  if !(Bool.and (Bool.and a.ok b.ok) (Bool.and (Nat.ble a.rad a.mid) (Nat.ble b.rad b.mid))) then
    { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.min (Nat.sub a.mid a.rad) (Nat.sub b.mid b.rad)
    let hi := Nat.max (Nat.add a.mid a.rad) (Nat.add b.mid b.rad)
    { mid := Nat.shiftRight (Nat.add lo hi) 1
      rad := Nat.shiftRight (Nat.add (Nat.sub hi lo) 1) 1
      ok := true }

lemma bHull_ok_imp {a b : Ball48} (hok : (bHull a b).ok = true) :
    a.ok = true ∧ b.ok = true ∧ a.rad ≤ a.mid ∧ b.rad ≤ b.mid := by
  unfold bHull at hok
  split_ifs at hok with hbad
  have h1 : Bool.and (Bool.and a.ok b.ok) (Bool.and (Nat.ble a.rad a.mid) (Nat.ble b.rad b.mid)) = true := by
    simpa [Bool.not_eq_true'] using hbad
  have h2 := (Bool.and_eq_true _ _).mp h1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have h4 := (Bool.and_eq_true _ _).mp h2.2
  exact ⟨h3.1, h3.2, Nat.ble_eq.mp h4.1, Nat.ble_eq.mp h4.2⟩

theorem bHull_sound_convex {a b : Ball48} {x y t : ℝ}
    (ha : a.contains x) (hb : b.contains y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hok : (bHull a b).ok = true) :
    (bHull a b).contains ((1 - t) * x + t * y) := by
  have ⟨_, _, hram, hrbm⟩ := bHull_ok_imp hok
  have haS := (Ball48.contains_iff_scaled a x).mp ha
  have hbS := (Ball48.contains_iff_scaled b y).mp hb
  have hxlo : ((a.mid - a.rad : Nat) : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
    rw [Nat.cast_sub hram]; linarith [haS.2.1]
  have hylo : ((b.mid - b.rad : Nat) : ℝ) ≤ y * (S48 : ℝ) + (O48 : ℝ) := by
    rw [Nat.cast_sub hrbm]; linarith [hbS.2.1]
  have hxhi : x * (S48 : ℝ) + (O48 : ℝ) ≤ ((a.mid + a.rad : Nat) : ℝ) := by
    push_cast; linarith [haS.2.2]
  have hyhi : y * (S48 : ℝ) + (O48 : ℝ) ≤ ((b.mid + b.rad : Nat) : ℝ) := by
    push_cast; linarith [hbS.2.2]
  set lo := Nat.min (a.mid - a.rad) (b.mid - b.rad)
  set hi := Nat.max (a.mid + a.rad) (b.mid + b.rad)
  have hmin_lo : (lo : ℝ) ≤ ((1 - t) * x + t * y) * (S48 : ℝ) + (O48 : ℝ) := by
    have h1 : (lo : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) :=
      le_trans (by dsimp [lo]; rw [Nat.cast_min]; exact min_le_left _ _) hxlo
    have h2 : (lo : ℝ) ≤ y * (S48 : ℝ) + (O48 : ℝ) :=
      le_trans (by dsimp [lo]; rw [Nat.cast_min]; exact min_le_right _ _) hylo
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith
  have hmax_hi : ((1 - t) * x + t * y) * (S48 : ℝ) + (O48 : ℝ) ≤ (hi : ℝ) := by
    have h1 : x * (S48 : ℝ) + (O48 : ℝ) ≤ (hi : ℝ) :=
      le_trans hxhi (by dsimp [hi]; rw [Nat.cast_max]; exact le_max_left _ _)
    have h2 : y * (S48 : ℝ) + (O48 : ℝ) ≤ (hi : ℝ) :=
      le_trans hyhi (by dsimp [hi]; rw [Nat.cast_max]; exact le_max_right _ _)
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith
  have hle : lo ≤ hi := by exact_mod_cast le_trans hmin_lo hmax_hi
  have hmr := nat_mid_rad_bounds hle
  unfold bHull at hok ⊢
  split_ifs at hok ⊢ with hbad
  rw [Ball48.contains_iff_scaled]
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · change (((lo + hi) >>> 1 : Nat) : ℝ) - (O48 : ℝ) - (((hi - lo + 1) >>> 1 : Nat) : ℝ) ≤ _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; linarith [hmr.1, hmin_lo]
  · change _ ≤ (((lo + hi) >>> 1 : Nat) : ℝ) - (O48 : ℝ) + (((hi - lo + 1) >>> 1 : Nat) : ℝ)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; linarith [hmr.2, hmax_hi]

theorem bHull_sound_left {a b : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (bHull a b).ok = true) : (bHull a b).contains x := by
  have ⟨_, _, hram, _⟩ := bHull_ok_imp hok
  have haS := (Ball48.contains_iff_scaled a x).mp ha
  have hxlo : ((a.mid - a.rad : Nat) : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
    rw [Nat.cast_sub hram]; linarith [haS.2.1]
  have hxhi : x * (S48 : ℝ) + (O48 : ℝ) ≤ ((a.mid + a.rad : Nat) : ℝ) := by
    push_cast; linarith [haS.2.2]
  set lo := Nat.min (a.mid - a.rad) (b.mid - b.rad)
  set hi := Nat.max (a.mid + a.rad) (b.mid + b.rad)
  have hmin_lo : (lo : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) :=
    le_trans (by dsimp [lo]; rw [Nat.cast_min]; exact min_le_left _ _) hxlo
  have hmax_hi : x * (S48 : ℝ) + (O48 : ℝ) ≤ (hi : ℝ) :=
    le_trans hxhi (by dsimp [hi]; rw [Nat.cast_max]; exact le_max_left _ _)
  have hle : lo ≤ hi := by exact_mod_cast le_trans hmin_lo hmax_hi
  have hmr := nat_mid_rad_bounds hle
  unfold bHull at hok ⊢
  split_ifs at hok ⊢ with hbad
  rw [Ball48.contains_iff_scaled]
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · change (((lo + hi) >>> 1 : Nat) : ℝ) - (O48 : ℝ) - (((hi - lo + 1) >>> 1 : Nat) : ℝ) ≤ _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; linarith [hmr.1, hmin_lo]
  · change _ ≤ (((lo + hi) >>> 1 : Nat) : ℝ) - (O48 : ℝ) + (((hi - lo + 1) >>> 1 : Nat) : ℝ)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; linarith [hmr.2, hmax_hi]

theorem bHull_sound_right {a b : Ball48} {y : ℝ}
    (hb : b.contains y) (hok : (bHull a b).ok = true) : (bHull a b).contains y := by
  have ⟨_, _, _, hrbm⟩ := bHull_ok_imp hok
  have hbS := (Ball48.contains_iff_scaled b y).mp hb
  have hylo : ((b.mid - b.rad : Nat) : ℝ) ≤ y * (S48 : ℝ) + (O48 : ℝ) := by
    rw [Nat.cast_sub hrbm]; linarith [hbS.2.1]
  have hyhi : y * (S48 : ℝ) + (O48 : ℝ) ≤ ((b.mid + b.rad : Nat) : ℝ) := by
    push_cast; linarith [hbS.2.2]
  set lo := Nat.min (a.mid - a.rad) (b.mid - b.rad)
  set hi := Nat.max (a.mid + a.rad) (b.mid + b.rad)
  have hmin_lo : (lo : ℝ) ≤ y * (S48 : ℝ) + (O48 : ℝ) :=
    le_trans (by dsimp [lo]; rw [Nat.cast_min]; exact min_le_right _ _) hylo
  have hmax_hi : y * (S48 : ℝ) + (O48 : ℝ) ≤ (hi : ℝ) :=
    le_trans hyhi (by dsimp [hi]; rw [Nat.cast_max]; exact le_max_right _ _)
  have hle : lo ≤ hi := by exact_mod_cast le_trans hmin_lo hmax_hi
  have hmr := nat_mid_rad_bounds hle
  unfold bHull at hok ⊢
  split_ifs at hok ⊢ with hbad
  rw [Ball48.contains_iff_scaled]
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · change (((lo + hi) >>> 1 : Nat) : ℝ) - (O48 : ℝ) - (((hi - lo + 1) >>> 1 : Nat) : ℝ) ≤ _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; linarith [hmr.1, hmin_lo]
  · change _ ≤ (((lo + hi) >>> 1 : Nat) : ℝ) - (O48 : ℝ) + (((hi - lo + 1) >>> 1 : Nat) : ℝ)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; linarith [hmr.2, hmax_hi]

/-- Interval minimum wrapper checking `rad ≤ mid` unconditionally. -/
def bMin (a b : Ball48) : Ball48 :=
  if !(Bool.and (Nat.ble a.rad a.mid) (Nat.ble b.rad b.mid)) then
    { mid := 0, rad := 0, ok := false }
  else Ball48.min a b

theorem bMin_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (bMin a b).ok = true) :
    (bMin a b).contains (Min.min x y) := by
  unfold bMin at hok ⊢
  split_ifs at hok ⊢ with hbad
  have h1 : Bool.and (Nat.ble a.rad a.mid) (Nat.ble b.rad b.mid) = true := by
    simpa [Bool.not_eq_true'] using hbad
  have h2 := (Bool.and_eq_true _ _).mp h1
  exact Ball48.min_sound ha hb (Or.inl (Nat.ble_eq.mp h2.1)) (Or.inl (Nat.ble_eq.mp h2.2)) hok

/-- Point upper bound on `|x|` for `x ∈ a` (checking `rad ≤ mid`). -/
def bAbsMax (a : Ball48) : Ball48 :=
  if !(Bool.and a.ok (Nat.ble a.rad a.mid)) then { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.sub a.mid a.rad
    let hi := Nat.add a.mid a.rad
    let absLo := if lo <= O48 then Nat.sub O48 lo else Nat.sub lo O48
    let absHi := if hi <= O48 then Nat.sub O48 hi else Nat.sub hi O48
    { mid := Nat.add O48 (Nat.max absLo absHi), rad := 0, ok := true }

theorem bAbsMax_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (bAbsMax a).ok = true) :
    ∃ M : ℝ, (bAbsMax a).contains M ∧ |x| ≤ M := by
  unfold bAbsMax at hok ⊢
  split_ifs at hok ⊢ with hbad
  have h1 : Bool.and a.ok (Nat.ble a.rad a.mid) = true := by
    simpa [Bool.not_eq_true'] using hbad
  have h2 := (Bool.and_eq_true _ _).mp h1
  have hram : a.rad ≤ a.mid := Nat.ble_eq.mp h2.2
  have haS := (Ball48.contains_iff_scaled a x).mp ha
  set lo := Nat.sub a.mid a.rad
  set hi := Nat.add a.mid a.rad
  set absLo := if lo <= O48 then Nat.sub O48 lo else Nat.sub lo O48
  set absHi := if hi <= O48 then Nat.sub O48 hi else Nat.sub hi O48
  set m := Nat.max absLo absHi
  have hlo_real : (lo : ℝ) - (O48 : ℝ) ≤ x * (S48 : ℝ) := by
    dsimp [lo]; rw [Nat.cast_sub hram]; linarith [haS.2.1]
  have hhi_real : x * (S48 : ℝ) ≤ (hi : ℝ) - (O48 : ℝ) := by
    dsimp [hi]; push_cast; linarith [haS.2.2]
  have habsLo : |(lo : ℝ) - (O48 : ℝ)| ≤ (absLo : ℝ) := by
    dsimp [absLo]
    split_ifs with hle
    · have hleR : (lo : ℝ) ≤ (O48 : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub hle, abs_of_nonpos (by linarith)]; linarith
    · have hge : O48 ≤ lo := Nat.le_of_not_le hle
      have hgeR : (O48 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hge
      rw [Nat.cast_sub hge, abs_of_nonneg (by linarith)]
  have habsHi : |(hi : ℝ) - (O48 : ℝ)| ≤ (absHi : ℝ) := by
    dsimp [absHi]
    split_ifs with hle
    · have hleR : (hi : ℝ) ≤ (O48 : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub hle, abs_of_nonpos (by linarith)]; linarith
    · have hge : O48 ≤ hi := Nat.le_of_not_le hle
      have hgeR : (O48 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hge
      rw [Nat.cast_sub hge, abs_of_nonneg (by linarith)]
  have hm_ge : |x * (S48 : ℝ)| ≤ (m : ℝ) := by
    have h1 : -(m : ℝ) ≤ x * (S48 : ℝ) := by
      have := (abs_le.mp habsLo).1
      have : (absLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_max_left absLo absHi)
      linarith
    have h2 : x * (S48 : ℝ) ≤ (m : ℝ) := by
      have := (abs_le.mp habsHi).2
      have : (absHi : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_max_right absLo absHi)
      linarith
    exact abs_le.mpr ⟨h1, h2⟩
  refine ⟨(m : ℝ) / (S48 : ℝ), ?_, ?_⟩
  · rw [Ball48.contains_iff_scaled]
    refine ⟨rfl, ?_, ?_⟩
    · change ((O48 + m : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ ((m : ℝ) / (S48 : ℝ)) * (S48 : ℝ)
      rw [div_mul_cancel₀ _ s48_ne_zero]; push_cast; linarith
    · change ((m : ℝ) / (S48 : ℝ)) * (S48 : ℝ) ≤ ((O48 + m : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
      rw [div_mul_cancel₀ _ s48_ne_zero]; push_cast; linarith
  · rw [abs_mul, abs_of_pos s48_pos] at hm_ge
    exact (le_div_iff₀ s48_pos).mpr hm_ge

/-- Clamp `bSqrt a` so its lower bound is at least `0` (`O48 + rad ≤ mid`),
preserving soundness for `Real.sqrt x ≥ 0` across iterated roots. -/
def bSqrtNonneg (a : Ball48) : Ball48 :=
  let s := bSqrt a
  if Bool.and s.ok (Nat.blt s.mid (Nat.add O48 s.rad)) = true then
    { mid := Nat.add O48 s.rad, rad := s.rad, ok := true }
  else s

/-- Iterated fast `bSqrt` with lower-bound clamp at `0`. -/
def bSqrtIter : Nat → Ball48 → Ball48
  | 0, x => x
  | k + 1, x => bSqrtIter k (bSqrtNonneg x)

/-- Fast binary-exponentiation natural power in `Ball48`. -/
def bPowNat (x : Ball48) : Nat → Ball48
  | 0 => b1
  | n + 1 =>
    let half := bPowNat x ((n + 1) / 2)
    let sq := bSq half
    if (n + 1) % 2 == 0 then sq else bMul sq x
termination_by n => n

/-- Fast dyadic rational power `x^(m / 2^k)` in `Ball48`. -/
def bPowDyadic (x : Ball48) (m k : Nat) : Ball48 :=
  bPowNat (bSqrtIter k x) m

lemma bSqrt_ok_imp {a : Ball48} (h : (bSqrt a).ok = true) : a.ok = true := by
  cases hcond : Bool.and a.ok (Nat.ble (Nat.add O48 a.rad) a.mid)
  · unfold bSqrt at h; rw [hcond] at h; cases h
  · exact ((Bool.and_eq_true _ _).mp hcond).1

lemma bSqrtNonneg_ok_imp {a : Ball48} (h : (bSqrtNonneg a).ok = true) : a.ok = true := by
  dsimp [bSqrtNonneg] at h
  split_ifs at h with hcond
  · exact bSqrt_ok_imp ((Bool.and_eq_true _ _).mp hcond).1
  · exact bSqrt_ok_imp h

theorem bSqrtNonneg_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (bSqrtNonneg a).ok = true) :
    (bSqrtNonneg a).contains (Real.sqrt x) := by
  dsimp [bSqrtNonneg] at hok ⊢
  split_ifs at hok ⊢ with hcond
  · have hpair := (Bool.and_eq_true _ _).mp hcond
    have hs_ok : (bSqrt a).ok = true := hpair.1
    have hlt : (bSqrt a).mid < O48 + (bSqrt a).rad := Nat.blt_eq.mp hpair.2
    have ⟨_, hs⟩ := bSqrt_sound ha hs_ok
    have hsS := (Ball48.contains_iff_scaled (bSqrt a) (Real.sqrt x)).mp hs
    rw [Ball48.contains_iff_scaled]
    refine ⟨rfl, ?_, ?_⟩
    · have hnn : (0 : ℝ) ≤ Real.sqrt x * (S48 : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg x) (le_of_lt s48_pos)
      change ((O48 + (bSqrt a).rad : Nat) : ℝ) - (O48 : ℝ) - ((bSqrt a).rad : ℝ) ≤ _
      push_cast; linarith
    · have hltR : ((bSqrt a).mid : ℝ) < (O48 : ℝ) + ((bSqrt a).rad : ℝ) := by
        exact_mod_cast hlt
      change Real.sqrt x * (S48 : ℝ) ≤
        ((O48 + (bSqrt a).rad : Nat) : ℝ) - (O48 : ℝ) + ((bSqrt a).rad : ℝ)
      push_cast; linarith [hsS.2.2]
  · exact (bSqrt_sound ha hok).2

private lemma bSqrtIter_ok_imp : ∀ (k : Nat) {a : Ball48}, (bSqrtIter k a).ok = true → a.ok = true
  | 0, _a, h => h
  | k + 1, _a, h => bSqrtNonneg_ok_imp (bSqrtIter_ok_imp k h)

lemma bSq_ok_imp {a : Ball48} (h : (bSq a).ok = true) : a.ok = true := by
  rw [bSq_eq_sq] at h; exact Ball48.ok_of_sq h

lemma bMul_ok_imp {a b : Ball48} (h : (bMul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [bMul_eq_mul] at h; exact Ball48.ok_of_mul h

lemma bAdd_ok_imp {a b : Ball48} (h : (bAdd a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [bAdd_eq_add] at h; exact Ball48.ok_of_add h

lemma bNeg_ok_imp {a : Ball48} (h : (bNeg a).ok = true) : a.ok = true := by
  rw [bNeg_eq_neg] at h; exact Ball48.ok_of_neg h

lemma bSub_ok_imp {a b : Ball48} (h : (bSub a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [bSub_eq_sub] at h; exact Ball48.ok_of_sub h

lemma bDiv_ok_imp {a b : Ball48} (h : (bDiv a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rw [bDiv_eq_div] at h; exact Ball48.ok_of_div h

theorem bSqrtIter_sound (k : Nat) {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hx_nn : 0 ≤ x) (hok : (bSqrtIter k a).ok = true) :
    (bSqrtIter k a).contains (x ^ ((1 : ℝ) / (2 : ℝ) ^ k)) := by
  induction k generalizing a x with
  | zero =>
    unfold bSqrtIter at hok ⊢
    simpa using ha
  | succ k ih =>
    unfold bSqrtIter at hok ⊢
    have hsq_ok : (bSqrtNonneg a).ok = true := bSqrtIter_ok_imp k hok
    have hsq := bSqrtNonneg_sound ha hsq_ok
    have ih' := ih hsq (Real.sqrt_nonneg x) hok
    have hexp : (Real.sqrt x) ^ ((1 : ℝ) / (2 : ℝ) ^ k) = x ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn]
      congr 1; rw [pow_succ]; ring
    rwa [hexp] at ih'

theorem bPowNat_sound (n : Nat) {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (bPowNat a n).ok = true) :
    (bPowNat a n).contains (x ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      unfold bPowNat at hok ⊢
      simpa using b1_sound
    | succ m =>
      unfold bPowNat at hok ⊢
      dsimp only at hok ⊢
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have hsq_ok : (bSq (bPowNat a ((m + 1) / 2))).ok = true := by
        by_cases heven : ((m + 1) % 2 == 0) = true
        · simpa [heven] using hok
        · have hf : ((m + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
          exact (bMul_ok_imp hok).1
      have hhalf_ok : (bPowNat a ((m + 1) / 2)).ok = true := bSq_ok_imp hsq_ok
      have hhalf := ih ((m + 1) / 2) hlt hhalf_ok
      have hsq := bSq_sound hhalf hsq_ok
      by_cases heven : ((m + 1) % 2 == 0) = true
      · simp only [heven, ↓reduceIte] at hok ⊢
        have hmod : (m + 1) % 2 = 0 := beq_iff_eq.mp heven
        have hexp : x ^ ((m + 1) / 2) * x ^ ((m + 1) / 2) = x ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rwa [hexp] at hsq
      · have hf : ((m + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hmod : (m + 1) % 2 = 1 := by
          have hne : (m + 1) % 2 ≠ 0 := by simpa using heven
          omega
        have hmul := bMul_sound hsq ha hok
        have hexp : x ^ ((m + 1) / 2) * x ^ ((m + 1) / 2) * x = x ^ (m + 1) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        rwa [hexp] at hmul

theorem bPowDyadic_sound (m k : Nat) {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hx_nn : 0 ≤ x) (hok : (bPowDyadic a m k).ok = true) :
    (bPowDyadic a m k).contains (x ^ ((m : ℝ) / (2 : ℝ) ^ k)) := by
  unfold bPowDyadic at hok ⊢
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, bPowNat] at hok ⊢
    simpa using b1_sound
  · have hiter_ok : (bSqrtIter k a).ok = true := by
      by_contra hnf
      have hfalse : (bSqrtIter k a).ok = false := Bool.eq_false_iff.mpr hnf
      have hprop : ∀ (n : Nat) (b : Ball48), b.ok = false → n ≠ 0 → (bPowNat b n).ok = false := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ihn =>
          intro b hb hn0
          cases n with
          | zero => exact absurd rfl hn0
          | succ r =>
            unfold bPowNat
            dsimp only
            by_cases heven : ((r + 1) % 2 == 0) = true
            · simp only [heven, ↓reduceIte]
              have hhalf_ne : (r + 1) / 2 ≠ 0 := by
                have : (r + 1) % 2 = 0 := beq_iff_eq.mp heven
                omega
              have hhalf_f := ihn ((r + 1) / 2) (Nat.div_lt_self (Nat.succ_pos r) (by omega)) b hb hhalf_ne
              rw [bSq_eq_sq]; unfold Ball48.sq; simp [hhalf_f]
            · have hf : ((r + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              rw [bMul_eq_mul]; unfold Ball48.mul; dsimp only
              split_ifs <;> simp [hb]
      rw [hprop m _ hfalse hm0] at hok
      simp at hok
    have hiter := bSqrtIter_sound k ha hx_nn hiter_ok
    have hpow := bPowNat_sound m hiter hok
    have hexp : (x ^ ((1 : ℝ) / (2 : ℝ) ^ k)) ^ m = x ^ ((m : ℝ) / (2 : ℝ) ^ k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn]
      congr 1; ring
    rwa [hexp] at hpow

/-- Interval `[0, hi]` enclosure from a `Ball48` containing `hi ≥ 0`. -/
def bPowZeroHi (b : Ball48) : Ball48 :=
  if !(Bool.and b.ok (Nat.ble O48 (Nat.add b.mid b.rad))) then { mid := 0, rad := 0, ok := false }
  else
    let hiMag := Nat.sub (Nat.add b.mid b.rad) O48
    let rh := Nat.shiftRight (Nat.add hiMag 1) 1
    { mid := Nat.add O48 rh, rad := rh, ok := true }

theorem bPowZeroHi_sound {b : Ball48} {hi y : ℝ}
    (hb : b.contains hi) (hy0 : 0 ≤ y) (hyhi : y ≤ hi)
    (hok : (bPowZeroHi b).ok = true) :
    (bPowZeroHi b).contains y := by
  unfold bPowZeroHi at hok ⊢
  split_ifs at hok ⊢ with hbad
  have h1 : Bool.and b.ok (Nat.ble O48 (Nat.add b.mid b.rad)) = true := by
    simpa [Bool.not_eq_true'] using hbad
  have h2 := (Bool.and_eq_true _ _).mp h1
  have hOle : O48 ≤ b.mid + b.rad := Nat.ble_eq.mp h2.2
  have hbS := (Ball48.contains_iff_scaled b hi).mp hb
  set hiMag := b.mid + b.rad - O48
  set rh := Nat.shiftRight (Nat.add hiMag 1) 1
  have hhiMag : hi * (S48 : ℝ) ≤ (hiMag : ℝ) := by
    dsimp [hiMag]; rw [Nat.cast_sub hOle]; push_cast; linarith [hbS.2.2]
  have h2rh : (hiMag : ℝ) ≤ 2 * (rh : ℝ) := by
    dsimp [rh]; rw [Nat.shiftRight_eq_div_pow]
    have : hiMag ≤ 2 * ((hiMag + 1) / 2) := by omega
    exact_mod_cast this
  rw [Ball48.contains_iff_scaled]
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · change ((O48 + rh : Nat) : ℝ) - (O48 : ℝ) - (rh : ℝ) ≤ y * (S48 : ℝ)
    push_cast; linarith [mul_nonneg hy0 s48_pos.le]
  · change y * (S48 : ℝ) ≤ ((O48 + rh : Nat) : ℝ) - (O48 : ℝ) + (rh : ℝ)
    push_cast
    have hyS : y * (S48 : ℝ) ≤ hi * (S48 : ℝ) := mul_le_mul_of_nonneg_right hyhi s48_pos.le
    linarith

def bListSum (xs : List Ball48) : Ball48 :=
  xs.foldl bAdd b0

private lemma bListSum_foldl_ok_imp : ∀ (l : List Ball48) (z : Ball48),
    (l.foldl bAdd z).ok = true → z.ok = true
  | [], _z, h => h
  | hd :: tl, z, h => (bAdd_ok_imp (bListSum_foldl_ok_imp tl (bAdd z hd) h)).1

private lemma bListSum_foldl_sound (acc : Ball48) (racc : ℝ) (hacc : acc.contains racc)
    (bxs : List Ball48) (rxs : List ℝ) (hxs : List.Forall₂ Ball48.contains bxs rxs)
    (hok : (bxs.foldl bAdd acc).ok = true) :
    (bxs.foldl bAdd acc).contains (racc + rxs.sum) := by
  induction bxs generalizing acc racc rxs with
  | nil =>
    cases hxs
    simpa using hacc
  | cons b bs ih =>
    cases hxs with
    | cons hb htl =>
      simp only [List.foldl_cons, List.sum_cons] at hok ⊢
      have hadd_ok : (bAdd acc b).ok = true := bListSum_foldl_ok_imp bs (bAdd acc b) hok
      have hadd := bAdd_sound hacc hb hadd_ok
      have ih' := ih (bAdd acc b) (racc + _) hadd _ htl hok
      rwa [add_assoc] at ih'

theorem bListSum_sound {bxs : List Ball48} {rxs : List ℝ}
    (hxs : List.Forall₂ Ball48.contains bxs rxs) (hok : (bListSum bxs).ok = true) :
    (bListSum bxs).contains rxs.sum := by
  have h := bListSum_foldl_sound b0 0 b0_sound bxs rxs hxs hok
  rw [zero_add] at h
  exact h

end BallHelpers

/-! ### 2. `MidRhoBasis`, `hRho` Enclosures, `evalU`/`evalU'`/`evalU''` -/

section BasisAndEval

/-- Rational interval `[loN / loD, hiN / hiD]`. -/
structure RatInterval where
  loN : Int
  loD : Nat
  hiN : Int
  hiD : Nat
  deriving Repr

def RatInterval.mem (I : RatInterval) (x : ℝ) : Prop :=
  (I.loN : ℝ) / (I.loD : ℝ) ≤ x ∧ x ≤ (I.hiN : ℝ) / (I.hiD : ℝ)

def RatInterval.toBall (I : RatInterval) : Ball48 :=
  bOfInterval I.loN I.loD I.hiN I.hiD

theorem RatInterval.toBall_sound {I : RatInterval} {x : ℝ}
    (hx : I.mem x) (hok : I.toBall.ok = true) :
    I.toBall.contains x :=
  bOfInterval_sound hok hx.1 hx.2

/-- Rational helper `(num : ℚ) / (den : ℚ)`. -/
def pairToRat (p : Int × Nat) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)
noncomputable def pairToReal (p : Int × Nat) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

lemma pairToRat_cast {p : Int × Nat} : ((pairToRat p : ℚ) : ℝ) = pairToReal p := by
  unfold pairToRat pairToReal
  push_cast
  rfl

lemma bOfRat_rat_sound (q : ℚ) (hok : (bOfRat q.num q.den).ok = true) :
    (bOfRat q.num q.den).contains (q : ℝ) := by
  have h := (bOfRat_sound q.num q.den hok).2
  rwa [← Rat.cast_def] at h

/-- Dyadic rational `(m : ℚ) / 2^k`. -/
def dyadicToRat (p : Nat × Nat) : ℚ := (p.1 : ℚ) / ((2 ^ p.2 : Nat) : ℚ)

noncomputable def dyadicToReal (p : Nat × Nat) : ℝ := (p.1 : ℝ) / ((2 ^ p.2 : Nat) : ℝ)

lemma dyadicToRat_cast (p : Nat × Nat) : ((dyadicToRat p : ℚ) : ℝ) = dyadicToReal p := by
  unfold dyadicToRat dyadicToReal
  push_cast
  rfl

/-- Parameterization of `θ(ρ)` on a band `[ρLo, ρHi]`: linear or quadratic in `ρ`. -/
inductive RhoCoefs where
  | lin (thetaLo thetaHi : List (Int × Nat))
  | quad (a b d : List (Int × Nat))
  deriving Repr

/-- Parametric Regime II basis specification on `[ρLo, ρHi]`. -/
structure MidRhoBasis where
  powers : List (Nat × Nat)
  mMax : Nat
  rhoLoN : Int
  rhoLoD : Nat
  rhoHiN : Int
  rhoHiD : Nat
  coefs : RhoCoefs
  deriving Repr

def MidRhoBasis.powersQ (B : MidRhoBasis) : List ℚ :=
  B.powers.map dyadicToRat

noncomputable def MidRhoBasis.rhoLoR (B : MidRhoBasis) : ℝ := (B.rhoLoN : ℝ) / (B.rhoLoD : ℝ)
noncomputable def MidRhoBasis.rhoHiR (B : MidRhoBasis) : ℝ := (B.rhoHiN : ℝ) / (B.rhoHiD : ℝ)
def MidRhoBasis.rhoLoQ (B : MidRhoBasis) : ℚ := (B.rhoLoN : ℚ) / (B.rhoLoD : ℚ)
def MidRhoBasis.rhoHiQ (B : MidRhoBasis) : ℚ := (B.rhoHiN : ℚ) / (B.rhoHiD : ℚ)

noncomputable def MidRhoBasis.thetaAt (B : MidRhoBasis) (ρ : ℝ) : List ℝ :=
  match B.coefs with
  | .lin thLo thHi =>
    (thLo.zip thHi).map (fun p => interpLin B.rhoLoR B.rhoHiR ρ (pairToReal p.1) (pairToReal p.2))
  | .quad a b d =>
    ((a.zip b).zip d).map (fun p => interpQuad B.rhoLoR B.rhoHiR ρ (pairToReal p.1.1) (pairToReal p.1.2) (pairToReal p.2))

noncomputable def evalUBasis (B : MidRhoBasis) (ρ c : ℝ) : ℝ :=
  evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) c

lemma evalUBasis_eq_lin (B : MidRhoBasis) (thLo thHi : List (Int × Nat))
    (h : B.coefs = .lin thLo thHi) (ρ c : ℝ) :
    evalUBasis B ρ c =
      evalULin B.powersQ B.mMax B.rhoLoR B.rhoHiR (thLo.map pairToReal) (thHi.map pairToReal) ρ c := by
  unfold evalUBasis MidRhoBasis.thetaAt evalULin
  rw [h]
  congr 2
  clear h
  induction thLo generalizing thHi with
  | nil => simp
  | cons x xs ih =>
    cases thHi with
    | nil => simp
    | cons y ys => simp [ih]

lemma evalUBasis_eq_quad (B : MidRhoBasis) (a b d : List (Int × Nat))
    (h : B.coefs = .quad a b d) (ρ c : ℝ) :
    evalUBasis B ρ c =
      evalUQuad B.powersQ B.mMax B.rhoLoR B.rhoHiR
        (a.map pairToReal) (b.map pairToReal) (d.map pairToReal) ρ c := by
  unfold evalUBasis MidRhoBasis.thetaAt evalUQuad
  rw [h]
  congr 2
  clear h
  induction a generalizing b d with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      cases d with
      | nil => simp
      | cons z zs => simp [ih]

lemma evalUBasis_zero (B : MidRhoBasis)
    (hq : ∀ p ∈ B.powers, 0 < p.1) (ρ : ℝ) :
    evalUBasis B ρ 0 = 0 := by
  apply evalU_zero
  intro q hqm
  unfold MidRhoBasis.powersQ at hqm
  rw [List.mem_map] at hqm
  rcases hqm with ⟨p, hp, rfl⟩
  rw [dyadicToRat_cast]
  unfold dyadicToReal
  exact div_pos (by exact_mod_cast hq p hp) (by positivity)

lemma evalUBasis_one (B : MidRhoBasis) (ρ : ℝ) :
    evalUBasis B ρ 1 = 1 :=
  evalU_one _ _ _ _

lemma evalUBasis_half (B : MidRhoBasis) (ρ : ℝ) :
    evalUBasis B ρ (1 / 2) = hRho ρ :=
  evalU_half _ _ _ _

/-- Interval `Ball48` enclosure of `hRho ρ` via `bSqrt`. -/
def bHRho (bρ : Ball48) : Ball48 :=
  let p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  let d := bClamp01 (bDiv (bSub b1 bρ) b2)
  bDiv (bAdd (bSqrt p) (bSqrt d)) b2

private lemma bClamp01_ok_imp {a : Ball48} (h : (bClamp01 a).ok = true) : a.ok = true := by
  unfold bClamp01 at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

private lemma bHRho_core_sound {c1 c2 bρ rp rd p d sp sd s res : Ball48} {ρ : ℝ}
    (hc1 : c1.contains 1) (hc2 : c2.contains 2) (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hrp : rp = bDiv (bAdd c1 bρ) c2)
    (hrd : rd = bDiv (bSub c1 bρ) c2)
    (hp : p = bClamp01 rp)
    (hd : d = bClamp01 rd)
    (hsp : sp = bSqrt p)
    (hsd : sd = bSqrt d)
    (hs : s = bAdd sp sd)
    (hres : res = bDiv s c2)
    (hok : res.ok = true) :
    res.contains (hRho ρ) := by
  subst hres hs hsp hsd hp hd hrp hrd
  have hdiv_ok := bDiv_ok_imp hok
  have hadd_ok := bAdd_ok_imp hdiv_ok.1
  have hp_ok := bSqrt_ok_imp hadd_ok.1
  have hd_ok := bSqrt_ok_imp hadd_ok.2
  have hrp_ok := bClamp01_ok_imp hp_ok
  have hrd_ok := bClamp01_ok_imp hd_ok
  have hadd1_ok := (bDiv_ok_imp hrp_ok).1
  have hsub1_ok := (bDiv_ok_imp hrd_ok).1
  have hp_raw := (bDiv_sound (bAdd_sound hc1 hρ hadd1_ok) hc2 hrp_ok).2
  have hd_raw := (bDiv_sound (bSub_sound hc1 hρ hsub1_ok) hc2 hrd_ok).2
  have hρ_b := abs_le.mp hρ1
  have hp_c := bClamp01_sound hp_raw (by linarith) (by linarith)
  have hd_c := bClamp01_sound hd_raw (by linarith) (by linarith)
  have hsp_c := (bSqrt_sound hp_c hadd_ok.1).2
  have hsd_c := (bSqrt_sound hd_c hadd_ok.2).2
  have hs_c := bAdd_sound hsp_c hsd_c hdiv_ok.1
  exact (bDiv_sound hs_c hc2 hok).2

theorem bHRho_sound {bρ : Ball48} {ρ : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1) (hok : (bHRho bρ).ok = true) :
    (bHRho bρ).contains (hRho ρ) :=
  bHRho_core_sound b1_sound b2_sound hρ hρ1 rfl rfl rfl rfl rfl rfl rfl rfl hok

/-- Elementary algebraic quadratic sag bound for `Real.sqrt`:
    on `0 < A ≤ X ≤ B` with `X = (1 - t)*A + t*B`, `t ∈ [0, 1]`,
    `0 ≤ √X - ((1 - t)√A + t√B) ≤ (B - A)^2 / (32 * A * √A)`. -/
lemma sqrt_linear_interp_sag {A B t : ℝ} (hA : 0 < A) (hAB : A ≤ B) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let X := (1 - t) * A + t * B
    0 ≤ Real.sqrt X - ((1 - t) * Real.sqrt A + t * Real.sqrt B) ∧
      Real.sqrt X - ((1 - t) * Real.sqrt A + t * Real.sqrt B) ≤
        (B - A) ^ 2 / (32 * (A * Real.sqrt A)) := by
  intro X
  have h1t : 0 ≤ 1 - t := by linarith
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hX : A ≤ X := by dsimp [X]; nlinarith
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  set L := (1 - t) * Real.sqrt A + t * Real.sqrt B
  have hL_nn : 0 ≤ L := add_nonneg (mul_nonneg h1t hsA.le) (mul_nonneg ht0 hsB)
  have hL_ge : Real.sqrt A ≤ L := by
    have : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hAB
    dsimp [L]; nlinarith
  have hdiff_sq : X - L ^ 2 = t * (1 - t) * (Real.sqrt B - Real.sqrt A) ^ 2 := by
    dsimp [X, L]
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
    calc (1 - t) * A + t * B - ((1 - t) * Real.sqrt A + t * Real.sqrt B) ^ 2
        = (1 - t) * Real.sqrt A ^ 2 + t * Real.sqrt B ^ 2 -
            ((1 - t) * Real.sqrt A + t * Real.sqrt B) ^ 2 := by rw [hsqA, hsqB]
      _ = t * (1 - t) * (Real.sqrt B - Real.sqrt A) ^ 2 := by ring
  have hLB : 0 ≤ Real.sqrt X - L := by
    have hsq : L ^ 2 ≤ X := by
      have : 0 ≤ t * (1 - t) * (Real.sqrt B - Real.sqrt A) ^ 2 := by positivity
      linarith
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hL_nn] at this
    linarith
  refine ⟨hLB, ?_⟩
  have hsX : Real.sqrt A ≤ Real.sqrt X := Real.sqrt_le_sqrt hX
  have hden_pos : 0 < Real.sqrt X + L := by linarith
  have hmul : (Real.sqrt X - L) * (Real.sqrt X + L) = t * (1 - t) * (Real.sqrt B - Real.sqrt A) ^ 2 := by
    have hX_nn : 0 ≤ X := le_trans hA.le hX
    calc (Real.sqrt X - L) * (Real.sqrt X + L)
        = (Real.sqrt X) ^ 2 - L ^ 2 := by ring
      _ = X - L ^ 2 := by rw [Real.sq_sqrt hX_nn]
      _ = t * (1 - t) * (Real.sqrt B - Real.sqrt A) ^ 2 := hdiff_sq
  have hdiv : Real.sqrt X - L = (t * (1 - t) * (Real.sqrt B - Real.sqrt A) ^ 2) / (Real.sqrt X + L) :=
    (eq_div_iff hden_pos.ne').mpr hmul
  have ht_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hsBA_eq : (Real.sqrt B - Real.sqrt A) * (Real.sqrt B + Real.sqrt A) = B - A := by
    calc (Real.sqrt B - Real.sqrt A) * (Real.sqrt B + Real.sqrt A)
        = (Real.sqrt B) ^ 2 - (Real.sqrt A) ^ 2 := by ring
      _ = B - A := by rw [Real.sq_sqrt hB.le, Real.sq_sqrt hA.le]
  have hsBA_sum : 2 * Real.sqrt A ≤ Real.sqrt B + Real.sqrt A := by
    linarith [Real.sqrt_le_sqrt hAB]
  have hsBA_sq : (Real.sqrt B - Real.sqrt A) ^ 2 ≤ (B - A) ^ 2 / (4 * A) := by
    have hsum_pos : 0 < Real.sqrt B + Real.sqrt A := by linarith
    have hsub : Real.sqrt B - Real.sqrt A = (B - A) / (Real.sqrt B + Real.sqrt A) :=
      (eq_div_iff hsum_pos.ne').mpr hsBA_eq
    have hle : Real.sqrt B - Real.sqrt A ≤ (B - A) / (2 * Real.sqrt A) := by
      rw [hsub]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hAB) (by linarith) hsBA_sum
    have hnn : 0 ≤ Real.sqrt B - Real.sqrt A := sub_nonneg.mpr (Real.sqrt_le_sqrt hAB)
    have hsq := sq_le_sq' (by linarith) hle
    have hsq_eq : ((B - A) / (2 * Real.sqrt A)) ^ 2 = (B - A) ^ 2 / (4 * A) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hA.le]; ring
    rwa [hsq_eq] at hsq
  have hden_ge : 2 * Real.sqrt A ≤ Real.sqrt X + L := by linarith
  rw [hdiv]
  have hnum_le : t * (1 - t) * (Real.sqrt B - Real.sqrt A) ^ 2 ≤ (1 / 4) * ((B - A) ^ 2 / (4 * A)) :=
    mul_le_mul ht_le hsBA_sq (sq_nonneg _) (by norm_num)
  have hstep := div_le_div₀ (by positivity) hnum_le (by linarith) hden_ge
  refine le_trans hstep ?_
  have heq : (1 / 4 : ℝ) * ((B - A) ^ 2 / (4 * A)) / (2 * Real.sqrt A) =
      (B - A) ^ 2 / (32 * (A * Real.sqrt A)) := by
    field_simp
    ring
  rw [heq]

/-- Exact `sag_h` bound for `hRho` on `[ra, rb] ⊆ (-1, 1)`. -/
theorem hRho_sag_bound {ra rb ρ : ℝ}
    (hra : -1 < ra) (hr : ra ≤ ρ) (hrb : ρ ≤ rb) (hrb1 : rb < 1) :
    let t := if ra = rb then 0 else (ρ - ra) / (rb - ra)
    let pA := (1 + ra) / 2
    let dB := (1 - rb) / 2
    let sagH := ((rb - ra) ^ 2 / 256) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB))
    0 ≤ hRho ρ - ((1 - t) * hRho ra + t * hRho rb) ∧
      hRho ρ - ((1 - t) * hRho ra + t * hRho rb) ≤ sagH := by
  intro t pA dB sagH
  by_cases heq : ra = rb
  · subst heq
    have hρeq : ρ = ra := le_antisymm hrb hr
    subst hρeq
    have ht0 : t = 0 := by simp [t]
    rw [ht0]
    have hsag0 : sagH = 0 := by simp [sagH]
    rw [hsag0]
    constructor <;> linarith
  · have hlt : ra < rb := lt_of_le_of_ne (le_trans hr hrb) heq
    have hden : 0 < rb - ra := sub_pos.mpr hlt
    have ht_eq : t = (ρ - ra) / (rb - ra) := by simp [t, heq]
    have ht0 : 0 ≤ t := by rw [ht_eq]; exact div_nonneg (sub_nonneg.mpr hr) hden.le
    have ht1 : t ≤ 1 := by rw [ht_eq]; exact (div_le_one hden).mpr (by linarith)
    have hpA : 0 < pA := by dsimp [pA]; linarith
    have hdB : 0 < dB := by dsimp [dB]; linarith
    have hp_eq : (1 + ρ) / 2 = (1 - t) * pA + t * ((1 + rb) / 2) := by
      dsimp [pA]; rw [ht_eq]; field_simp; ring
    have hd_eq : (1 - ρ) / 2 = (1 - (1 - t)) * dB + (1 - t) * ((1 - ra) / 2) := by
      dsimp [dB]; rw [ht_eq]; field_simp; ring
    have h1 := @sqrt_linear_interp_sag pA ((1 + rb) / 2) t hpA (by dsimp [pA]; linarith [hr, hrb]) ht0 ht1
    have h2 := @sqrt_linear_interp_sag dB ((1 - ra) / 2) (1 - t) hdB (by dsimp [dB]; linarith [hr, hrb]) (by linarith) (by linarith)
    rw [← hp_eq] at h1
    rw [← hd_eq] at h2
    have hlin1 : (1 + rb) / 2 - pA = (rb - ra) / 2 := by dsimp [pA]; ring
    have hlin2 : (1 - ra) / 2 - dB = (rb - ra) / 2 := by dsimp [dB]; ring
    rw [hlin1] at h1
    rw [hlin2] at h2
    have hdiff : hRho ρ - ((1 - t) * hRho ra + t * hRho rb) =
        ((Real.sqrt ((1 + ρ) / 2) - ((1 - t) * Real.sqrt pA + t * Real.sqrt ((1 + rb) / 2))) +
         (Real.sqrt ((1 - ρ) / 2) - ((1 - (1 - t)) * Real.sqrt dB + (1 - t) * Real.sqrt ((1 - ra) / 2)))) / 2 := by
      unfold hRho; dsimp [pA, dB]; ring
    rw [hdiff]
    constructor
    · linarith [h1.1, h2.1]
    · have hsag_eq : sagH = (((((rb - ra) / 2) ^ 2 / (32 * (pA * Real.sqrt pA))) +
          (((rb - ra) / 2) ^ 2 / (32 * (dB * Real.sqrt dB)))) / 2) := by
        dsimp [sagH]; ring
      rw [hsag_eq]
      linarith [h1.2, h2.2]

/-- Exact rational range enclosure in `Ball48` for quadratic `a + b*t + d*t^2` on `[tLo, tHi]`. -/
def bQuadRange (a b d : Int × Nat) (tLo tHi : ℚ) : Ball48 :=
  let aq := pairToRat a
  let bq := pairToRat b
  let dq := pairToRat d
  let evalQ (t : ℚ) : ℚ := aq + bq * t + dq * (t * t)
  let qLo := evalQ tLo
  let qHi := evalQ tHi
  let bBase := bHull (bOfRat qLo.num qLo.den) (bOfRat qHi.num qHi.den)
  if dq == 0 then bBase
  else
    let tCrit := -bq / (2 * dq)
    if decide (tLo < tCrit ∧ tCrit < tHi) then
      let qC := evalQ tCrit
      bHull bBase (bOfRat qC.num qC.den)
    else bBase

private lemma quad_range_between {a b d tLo tHi t : ℝ}
    (htLo : tLo ≤ t) (htHi : t ≤ tHi) :
    let q := fun s : ℝ => a + b * s + d * (s * s)
    if d ≠ 0 ∧ tLo < -b / (2 * d) ∧ -b / (2 * d) < tHi then
      Min.min (Min.min (q tLo) (q tHi)) (q (-b / (2 * d))) ≤ q t ∧
      q t ≤ Max.max (Max.max (q tLo) (q tHi)) (q (-b / (2 * d)))
    else
      Min.min (q tLo) (q tHi) ≤ q t ∧ q t ≤ Max.max (q tLo) (q tHi) := by
  intro q
  by_cases hd : d = 0
  · subst hd
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    by_cases h0 : tLo = tHi
    · subst h0; have : t = tLo := le_antisymm htHi htLo; subst this; simp [q]
    · have hlt : tLo < tHi := lt_of_le_of_ne (le_trans htLo htHi) h0
      have hden : 0 < tHi - tLo := sub_pos.mpr hlt
      set u := (t - tLo) / (tHi - tLo)
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr htLo) hden.le
      have hu1 : u ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hq : q t = (1 - u) * q tLo + u * q tHi := by
        dsimp [q, u]; field_simp; ring
      rw [hq]
      constructor
      · have h1 : Min.min (q tLo) (q tHi) ≤ q tLo := min_le_left _ _
        have h2 : Min.min (q tLo) (q tHi) ≤ q tHi := min_le_right _ _
        nlinarith
      · have h1 : q tLo ≤ Max.max (q tLo) (q tHi) := le_max_left _ _
        have h2 : q tHi ≤ Max.max (q tLo) (q tHi) := le_max_right _ _
        nlinarith
  · set tc := -b / (2 * d)
    have hq_eq : ∀ s : ℝ, q s = q tc + d * (s - tc) ^ 2 := by
      intro s; dsimp [q, tc]; field_simp; ring
    by_cases hcrit : tLo < tc ∧ tc < tHi
    · simp only [ne_eq, hd, not_false_eq_true, hcrit, and_self, ↓reduceIte]
      have hsq_le : (t - tc) ^ 2 ≤ Max.max ((tLo - tc) ^ 2) ((tHi - tc) ^ 2) := by
        have h1 : tLo - tc ≤ t - tc := by linarith
        have h2 : t - tc ≤ tHi - tc := by linarith
        rcases le_or_gt 0 (t - tc) with hnn | hneg
        · exact le_trans (sq_le_sq' (by linarith) h2) (le_max_right _ _)
        · have hsqL : (t - tc) ^ 2 ≤ (tLo - tc) ^ 2 := by nlinarith
          exact le_trans hsqL (le_max_left _ _)
      rw [hq_eq t, hq_eq tLo, hq_eq tHi]
      rcases le_or_gt 0 d with hd_nn | hd_neg
      · constructor
        · refine le_trans (min_le_right _ _) ?_
          have : 0 ≤ d * (t - tc) ^ 2 := mul_nonneg hd_nn (sq_nonneg _)
          linarith
        · refine le_trans ?_ (le_max_left _ _)
          rcases le_max_iff.mp hsq_le with hL | hR
          · exact le_trans (by nlinarith) (le_max_left _ _)
          · exact le_trans (by nlinarith) (le_max_right _ _)
      · constructor
        · refine le_trans (min_le_left _ _) ?_
          rcases le_max_iff.mp hsq_le with hL | hR
          · exact le_trans (min_le_left _ _) (by nlinarith)
          · exact le_trans (min_le_right _ _) (by nlinarith)
        · refine le_trans ?_ (le_max_right _ _)
          have : d * (t - tc) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd_neg.le (sq_nonneg _)
          linarith
    · simp only [ne_eq, hd, not_false_eq_true, hcrit, and_self, ↓reduceIte]
      have hnot : tc ≤ tLo ∨ tHi ≤ tc := by
        by_contra h
        push Not at h
        exact hcrit h
      have hsq_between :
          Min.min ((tLo - tc) ^ 2) ((tHi - tc) ^ 2) ≤ (t - tc) ^ 2 ∧
          (t - tc) ^ 2 ≤ Max.max ((tLo - tc) ^ 2) ((tHi - tc) ^ 2) := by
        rcases hnot with hL | hR
        · have h1 : (tLo - tc) ^ 2 ≤ (t - tc) ^ 2 := by nlinarith
          have h2 : (t - tc) ^ 2 ≤ (tHi - tc) ^ 2 := by nlinarith
          exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
        · have h1 : (tHi - tc) ^ 2 ≤ (t - tc) ^ 2 := by nlinarith
          have h2 : (t - tc) ^ 2 ≤ (tLo - tc) ^ 2 := by nlinarith
          exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
      rw [hq_eq t, hq_eq tLo, hq_eq tHi]
      rcases le_or_gt 0 d with hd_nn | hd_neg
      · constructor
        · rcases min_le_iff.mp hsq_between.1 with h1 | h2
          · exact le_trans (min_le_left _ _) (by nlinarith)
          · exact le_trans (min_le_right _ _) (by nlinarith)
        · rcases le_max_iff.mp hsq_between.2 with h1 | h2
          · exact le_trans (by nlinarith) (le_max_left _ _)
          · exact le_trans (by nlinarith) (le_max_right _ _)
      · constructor
        · rcases le_max_iff.mp hsq_between.2 with h1 | h2
          · exact le_trans (min_le_left _ _) (by nlinarith)
          · exact le_trans (min_le_right _ _) (by nlinarith)
        · rcases min_le_iff.mp hsq_between.1 with h1 | h2
          · exact le_trans (by nlinarith) (le_max_left _ _)
          · exact le_trans (by nlinarith) (le_max_right _ _)

theorem bQuadRange_sound {a b d : Int × Nat} {tLo tHi : ℚ} {t : ℝ}
    (htLo : (tLo : ℝ) ≤ t) (htHi : t ≤ (tHi : ℝ))
    (hok : (bQuadRange a b d tLo tHi).ok = true) :
    (bQuadRange a b d tLo tHi).contains (pairToReal a + pairToReal b * t + pairToReal d * (t * t)) := by
  unfold bQuadRange at hok ⊢
  dsimp only at hok ⊢
  set aq := pairToRat a
  set bq := pairToRat b
  set dq := pairToRat d
  set evalQ : ℚ → ℚ := fun s => aq + bq * s + dq * (s * s)
  set qLo := evalQ tLo
  set qHi := evalQ tHi
  set bBase := bHull (bOfRat qLo.num qLo.den) (bOfRat qHi.num qHi.den)
  have hevalQ_cast : ∀ s : ℚ, (evalQ s : ℝ) = pairToReal a + pairToReal b * (s : ℝ) + pairToReal d * ((s : ℝ) * (s : ℝ)) := by
    intro s; dsimp [evalQ, aq, bq, dq]; push_cast; simp only [pairToRat_cast]
  have hBase_ok : bBase.ok = true := by
    by_cases hd0 : (dq == 0) = true
    · simpa [hd0] using hok
    · have hdf : (dq == 0) = false := Bool.eq_false_iff.mpr hd0
      simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hok
      split_ifs at hok with hcrit
      · exact (bHull_ok_imp hok).1
      · exact hok
  have hBase_imp := bHull_ok_imp hBase_ok
  have hqLo_b : bBase.contains (evalQ tLo : ℝ) :=
    bHull_sound_left (bOfRat_rat_sound qLo hBase_imp.1) hBase_ok
  have hqHi_b : bBase.contains (evalQ tHi : ℝ) :=
    bHull_sound_right (bOfRat_rat_sound qHi hBase_imp.2.1) hBase_ok
  rw [hevalQ_cast tLo] at hqLo_b
  rw [hevalQ_cast tHi] at hqHi_b
  have hbetween := quad_range_between (a := pairToReal a) (b := pairToReal b) (d := pairToReal d) htLo htHi
  dsimp only at hbetween
  by_cases hd0 : (dq == 0) = true
  · have hdR : pairToReal d = 0 := by
      have : dq = 0 := beq_iff_eq.mp hd0
      rw [← pairToRat_cast]; change ((dq : ℚ) : ℝ) = 0; rw [this, Rat.cast_zero]
    simp only [hd0, ↓reduceIte]
    simp only [ne_eq, hdR, not_true_eq_false, false_and, ↓reduceIte] at hbetween
    have hlo_b : bBase.contains (Min.min
        (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
        (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ)))) := by
      rcases min_choice (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
        (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))) with h | h <;> rw [h]
      · exact hqLo_b
      · exact hqHi_b
    have hhi_b : bBase.contains (Max.max
        (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
        (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ)))) := by
      rcases max_choice (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
        (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))) with h | h <;> rw [h]
      · exact hqLo_b
      · exact hqHi_b
    rw [hdR] at hlo_b hhi_b ⊢
    exact Ball48.contains_of_between hlo_b hhi_b hbetween.1 hbetween.2
  · have hdf : (dq == 0) = false := Bool.eq_false_iff.mpr hd0
    have hdne : dq ≠ 0 := fun h => hd0 (beq_iff_eq.mpr h)
    have hdRne : pairToReal d ≠ 0 := by
      rw [← pairToRat_cast]; exact Rat.cast_ne_zero.mpr hdne
    set tc := -bq / (2 * dq)
    have htc_cast : (tc : ℝ) = -pairToReal b / (2 * pairToReal d) := by
      dsimp [tc, bq, dq]; push_cast; simp only [pairToRat_cast]
    simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hcrit : decide (tLo < tc ∧ tc < tHi) = true
    · simp only [hcrit, ↓reduceIte] at hok ⊢
      have hcritP : tLo < tc ∧ tc < tHi := of_decide_eq_true hcrit
      have hcritR : (tLo : ℝ) < -pairToReal b / (2 * pairToReal d) ∧
          -pairToReal b / (2 * pairToReal d) < (tHi : ℝ) := by
        rw [← htc_cast]; exact ⟨by exact_mod_cast hcritP.1, by exact_mod_cast hcritP.2⟩
      simp only [ne_eq, hdRne, not_false_eq_true, hcritR, and_self, ↓reduceIte] at hbetween
      set bOut := bHull bBase (bOfRat (evalQ tc).num (evalQ tc).den)
      have hOut_imp := bHull_ok_imp hok
      have h1 := bHull_sound_left hqLo_b hok
      have h2 := bHull_sound_left hqHi_b hok
      have h3 := bHull_sound_right (bOfRat_rat_sound (evalQ tc) hOut_imp.2.1) hok
      rw [hevalQ_cast tc, htc_cast] at h3
      have hlo_b : bOut.contains (Min.min
          (Min.min (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
            (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))))
          (pairToReal a + pairToReal b * (-pairToReal b / (2 * pairToReal d)) +
            pairToReal d * (-pairToReal b / (2 * pairToReal d) * (-pairToReal b / (2 * pairToReal d))))) := by
        rcases min_choice (Min.min (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
          (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))))
          (pairToReal a + pairToReal b * (-pairToReal b / (2 * pairToReal d)) +
            pairToReal d * (-pairToReal b / (2 * pairToReal d) * (-pairToReal b / (2 * pairToReal d)))) with h | h <;> rw [h]
        · rcases min_choice (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
            (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))) with h' | h' <;> rw [h']
          · exact h1
          · exact h2
        · exact h3
      have hhi_b : bOut.contains (Max.max
          (Max.max (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
            (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))))
          (pairToReal a + pairToReal b * (-pairToReal b / (2 * pairToReal d)) +
            pairToReal d * (-pairToReal b / (2 * pairToReal d) * (-pairToReal b / (2 * pairToReal d))))) := by
        rcases max_choice (Max.max (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
          (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))))
          (pairToReal a + pairToReal b * (-pairToReal b / (2 * pairToReal d)) +
            pairToReal d * (-pairToReal b / (2 * pairToReal d) * (-pairToReal b / (2 * pairToReal d)))) with h | h <;> rw [h]
        · rcases max_choice (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
            (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))) with h' | h' <;> rw [h']
          · exact h1
          · exact h2
        · exact h3
      exact Ball48.contains_of_between hlo_b hhi_b hbetween.1 hbetween.2
    · have hcritF : decide (tLo < tc ∧ tc < tHi) = false := Bool.eq_false_iff.mpr hcrit
      simp only [hcritF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hnotR : ¬ ((tLo : ℝ) < -pairToReal b / (2 * pairToReal d) ∧
          -pairToReal b / (2 * pairToReal d) < (tHi : ℝ)) := by
        rw [← htc_cast]
        intro h
        exact hcrit (decide_eq_true ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
      simp only [ne_eq, hdRne, not_false_eq_true, hnotR, and_self, ↓reduceIte] at hbetween
      have hlo_b : bBase.contains (Min.min
          (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
          (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ)))) := by
        rcases min_choice (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
          (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))) with h | h <;> rw [h]
        · exact hqLo_b
        · exact hqHi_b
      have hhi_b : bBase.contains (Max.max
          (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
          (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ)))) := by
        rcases max_choice (pairToReal a + pairToReal b * (tLo : ℝ) + pairToReal d * ((tLo : ℝ) * (tLo : ℝ)))
          (pairToReal a + pairToReal b * (tHi : ℝ) + pairToReal d * ((tHi : ℝ) * (tHi : ℝ))) with h | h <;> rw [h]
        · exact hqLo_b
        · exact hqHi_b
      exact Ball48.contains_of_between hlo_b hhi_b hbetween.1 hbetween.2

/-- Exact `Ball48` enclosure of `B.thetaAt ρ` for `ρ ∈ rBox` (linear hull or quad range). -/
def MidRhoBasis.thetaBall (B : MidRhoBasis) (rBox : RatInterval) : List Ball48 :=
  let rLo := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  let rHi := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  let bLo := B.rhoLoQ
  let bHi := B.rhoHiQ
  match B.coefs with
  | .lin thLo thHi =>
    let tA := (rLo - bLo) / (bHi - bLo)
    let tB := (rHi - bLo) / (bHi - bLo)
    (thLo.zip thHi).map fun p =>
      let aq := pairToRat p.1
      let bq := pairToRat p.2
      let vA := (1 - tA) * aq + tA * bq
      let vB := (1 - tB) * aq + tB * bq
      bHull (bOfRat vA.num vA.den) (bOfRat vB.num vB.den)
  | .quad a b d =>
    let bMid := (bLo + bHi) / 2
    let hw := (bHi - bLo) / 2
    let sA := (rLo - bMid) / hw
    let sB := (rHi - bMid) / hw
    ((a.zip b).zip d).map fun p => bQuadRange p.1.1 p.1.2 p.2 sA sB

private lemma forall₂_map_of_all {α : Type*} (f : α → Ball48) (g : α → ℝ) (l : List α)
    (hok : (l.map f).all (·.ok) = true)
    (h : ∀ x ∈ l, (f x).ok = true → (f x).contains (g x)) :
    List.Forall₂ Ball48.contains (l.map f) (l.map g) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, List.forall₂_cons] at hok ⊢
    exact ⟨h hd (by simp) hok.1, ih hok.2 (fun x hx => h x (by simp [hx]))⟩

theorem thetaEnclosure_sound (B : MidRhoBasis) (rBox : RatInterval) {ρ : ℝ}
    (hρ : rBox.mem ρ) (hband : B.rhoLoR < B.rhoHiR)
    (hok : (B.thetaBall rBox).all (·.ok) = true) :
    List.Forall₂ Ball48.contains (B.thetaBall rBox) (B.thetaAt ρ) := by
  have hle_r : (rBox.loN : ℝ) / (rBox.loD : ℝ) ≤ (rBox.hiN : ℝ) / (rBox.hiD : ℝ) :=
    le_trans hρ.1 hρ.2
  unfold MidRhoBasis.thetaBall at hok ⊢
  unfold MidRhoBasis.thetaAt
  dsimp only at hok ⊢
  set rLo : ℚ := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  set rHi : ℚ := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  set bLo : ℚ := B.rhoLoQ
  set bHi : ℚ := B.rhoHiQ
  have hbLo_cast : (bLo : ℝ) = B.rhoLoR := by unfold bLo MidRhoBasis.rhoLoQ MidRhoBasis.rhoLoR; push_cast; rfl
  have hbHi_cast : (bHi : ℝ) = B.rhoHiR := by unfold bHi MidRhoBasis.rhoHiQ MidRhoBasis.rhoHiR; push_cast; rfl
  have hrLo_cast : (rLo : ℝ) = (rBox.loN : ℝ) / (rBox.loD : ℝ) := by unfold rLo; push_cast; rfl
  have hrHi_cast : (rHi : ℝ) = (rBox.hiN : ℝ) / (rBox.hiD : ℝ) := by unfold rHi; push_cast; rfl
  cases hc : B.coefs with
  | lin thLo thHi =>
    simp only [hc] at hok ⊢
    set tA : ℚ := (rLo - bLo) / (bHi - bLo)
    set tB : ℚ := (rHi - bLo) / (bHi - bLo)
    apply forall₂_map_of_all _ _ _ hok
    intro hd _ hbase_ok
    have himp := bHull_ok_imp hbase_ok
    set aq := pairToRat hd.1
    set bq := pairToRat hd.2
    set vA := (1 - tA) * aq + tA * bq
    set vB := (1 - tB) * aq + tB * bq
    have hvA := bOfRat_rat_sound vA himp.1
    have hvB := bOfRat_rat_sound vB himp.2.1
    have hden : 0 < B.rhoHiR - B.rhoLoR := sub_pos.mpr hband
    by_cases hrr : (rLo : ℝ) = (rHi : ℝ)
    · have hρeq : ρ = (rLo : ℝ) := by linarith [hρ.1, hρ.2, hrLo_cast, hrHi_cast]
      have hlin_eq : interpLin B.rhoLoR B.rhoHiR ρ (pairToReal hd.1) (pairToReal hd.2) = (vA : ℝ) := by
        unfold interpLin; dsimp [vA, aq, bq, tA]
        rw [hρeq]; push_cast
        simp only [hbLo_cast, hbHi_cast, pairToRat_cast]
      rw [hlin_eq]
      exact bHull_sound_left hvA hbase_ok
    · have hrlt : (rLo : ℝ) < (rHi : ℝ) := lt_of_le_of_ne (by linarith [hrLo_cast, hrHi_cast]) hrr
      have hrden : 0 < (rHi : ℝ) - (rLo : ℝ) := sub_pos.mpr hrlt
      set u : ℝ := (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
      have hu0 : 0 ≤ u := div_nonneg (by linarith [hρ.1, hrLo_cast]) hrden.le
      have hu1 : u ≤ 1 := (div_le_one hrden).mpr (by linarith [hρ.2, hrHi_cast])
      have hlin_eq : interpLin B.rhoLoR B.rhoHiR ρ (pairToReal hd.1) (pairToReal hd.2) =
          (1 - u) * (vA : ℝ) + u * (vB : ℝ) := by
        unfold interpLin; dsimp [vA, vB, aq, bq, tA, tB, u]
        push_cast
        simp only [hbLo_cast, hbHi_cast, pairToRat_cast]
        have h1 : B.rhoHiR - B.rhoLoR ≠ 0 := hden.ne'
        have h2 : (rHi : ℝ) - (rLo : ℝ) ≠ 0 := hrden.ne'
        field_simp
        ring
      rw [hlin_eq]
      exact bHull_sound_convex hvA hvB hu0 hu1 hbase_ok
  | quad a b d =>
    simp only [hc] at hok ⊢
    set bMid : ℚ := (bLo + bHi) / 2
    set hw : ℚ := (bHi - bLo) / 2
    set sA : ℚ := (rLo - bMid) / hw
    set sB : ℚ := (rHi - bMid) / hw
    have hhw : 0 < (hw : ℝ) := by
      dsimp [hw]; push_cast; rw [hbLo_cast, hbHi_cast]; linarith
    have hsA_le : (sA : ℝ) ≤ (ρ - (B.rhoLoR + B.rhoHiR) / 2) / ((B.rhoHiR - B.rhoLoR) / 2) := by
      dsimp [sA, bMid, hw]; push_cast; rw [hbLo_cast, hbHi_cast, hrLo_cast]
      exact div_le_div_of_nonneg_right (by linarith [hρ.1]) (by linarith)
    have hsB_ge : (ρ - (B.rhoLoR + B.rhoHiR) / 2) / ((B.rhoHiR - B.rhoLoR) / 2) ≤ (sB : ℝ) := by
      dsimp [sB, bMid, hw]; push_cast; rw [hbLo_cast, hbHi_cast, hrHi_cast]
      exact div_le_div_of_nonneg_right (by linarith [hρ.2]) (by linarith)
    apply forall₂_map_of_all _ _ _ hok
    intro hd _ hhd_ok
    simpa [interpQuad, sq] using bQuadRange_sound hsA_le hsB_ge hhd_ok

/-- Direct `Ball48`-based enclosure of `B.thetaAt ρ` from any `bρ` containing `ρ` (tight on narrow leaves). -/
def MidRhoBasis.bThetaOfBall (B : MidRhoBasis) (bρ : Ball48) : List Ball48 :=
  let bLo := bOfRat B.rhoLoN B.rhoLoD
  let bHi := bOfRat B.rhoHiN B.rhoHiD
  match B.coefs with
  | .lin thLo thHi =>
    let t := bDiv (bSub bρ bLo) (bSub bHi bLo)
    (thLo.zip thHi).map fun p =>
      let ba := bOfRat p.1.1 p.1.2
      let bb := bOfRat p.2.1 p.2.2
      bAdd ba (bMul t (bSub bb ba))
  | .quad a b d =>
    let bMid := bDiv (bAdd bLo bHi) b2
    let bHw := bDiv (bSub bHi bLo) b2
    let s := bDiv (bSub bρ bMid) bHw
    ((a.zip b).zip d).map fun p =>
      let ba := bOfRat p.1.1.1 p.1.1.2
      let bb := bOfRat p.1.2.1 p.1.2.2
      let bd := bOfRat p.2.1 p.2.2
      bAdd ba (bMul s (bAdd bb (bMul bd s)))

private lemma bThetaOfBall_quad_hd {bρ c2 ba bb bd bLo bHi : Ball48} {ρ rLo rHi ra rb rd : ℝ}
    (hρ : bρ.contains ρ) (hc2 : c2.contains 2)
    (hba : ba.contains ra) (hbb : bb.contains rb) (hbd : bd.contains rd)
    (hbLo : bLo.contains rLo) (hbHi : bHi.contains rHi)
    (hok : (bAdd ba (bMul (bDiv (bSub bρ (bDiv (bAdd bLo bHi) c2)) (bDiv (bSub bHi bLo) c2))
      (bAdd bb (bMul bd (bDiv (bSub bρ (bDiv (bAdd bLo bHi) c2)) (bDiv (bSub bHi bLo) c2)))))).ok = true) :
    (bAdd ba (bMul (bDiv (bSub bρ (bDiv (bAdd bLo bHi) c2)) (bDiv (bSub bHi bLo) c2))
      (bAdd bb (bMul bd (bDiv (bSub bρ (bDiv (bAdd bLo bHi) c2)) (bDiv (bSub bHi bLo) c2)))))).contains
      (interpQuad rLo rHi ρ ra rb rd) := by
  have ha1 := bAdd_ok_imp hok
  have hm1 := bMul_ok_imp ha1.2
  have ha2 := bAdd_ok_imp hm1.2
  have hm2 := bMul_ok_imp ha2.2
  have hs1 := bDiv_ok_imp hm1.1
  have hs1a := bSub_ok_imp hs1.1
  have hmid1 := bDiv_ok_imp hs1a.2
  have hhw1 := bDiv_ok_imp hs1.2
  have hbMid := (bDiv_sound (bAdd_sound hbLo hbHi hmid1.1) hc2 hs1a.2).2
  have hbHw := (bDiv_sound (bSub_sound hbHi hbLo hhw1.1) hc2 hs1.2).2
  have hs_s := (bDiv_sound (bSub_sound hρ hbMid hs1.1) hbHw hm1.1).2
  have hres := bAdd_sound hba (bMul_sound hs_s (bAdd_sound hbb (bMul_sound hbd hs_s ha2.2) hm1.2) ha1.2) hok
  unfold interpQuad
  convert hres using 1
  ring

theorem bThetaOfBall_sound (B : MidRhoBasis) {bρ : Ball48} {ρ : ℝ}
    (hρ : bρ.contains ρ) (hok : (B.bThetaOfBall bρ).all (·.ok) = true) :
    List.Forall₂ Ball48.contains (B.bThetaOfBall bρ) (B.thetaAt ρ) := by
  unfold MidRhoBasis.bThetaOfBall at hok ⊢
  unfold MidRhoBasis.thetaAt
  dsimp only at hok ⊢
  set bLo := bOfRat B.rhoLoN B.rhoLoD
  set bHi := bOfRat B.rhoHiN B.rhoHiD
  cases hc : B.coefs with
  | lin thLo thHi =>
    simp only [hc] at hok ⊢
    set t := bDiv (bSub bρ bLo) (bSub bHi bLo)
    apply forall₂_map_of_all _ _ _ hok
    intro hd _ hhd_ok
    have ha1 := bAdd_ok_imp hhd_ok
    have hm1 := bMul_ok_imp ha1.2
    have hs1 := bSub_ok_imp hm1.2
    have ht1 := bDiv_ok_imp hm1.1
    have ht1a := bSub_ok_imp ht1.1
    have ht1b := bSub_ok_imp ht1.2
    have hba := (bOfRat_sound hd.1.1 hd.1.2 ha1.1).2
    have hbb := (bOfRat_sound hd.2.1 hd.2.2 hs1.1).2
    have hbLo := (bOfRat_sound B.rhoLoN B.rhoLoD ht1a.2).2
    have hbHi := (bOfRat_sound B.rhoHiN B.rhoHiD ht1b.1).2
    have ht_s := (bDiv_sound (bSub_sound hρ hbLo ht1.1) (bSub_sound hbHi hbLo ht1.2) hm1.1).2
    have hres := bAdd_sound hba (bMul_sound ht_s (bSub_sound hbb hba hm1.2) ha1.2) hhd_ok
    unfold interpLin
    convert hres using 1
    simp only [pairToReal, MidRhoBasis.rhoLoR, MidRhoBasis.rhoHiR]
    ring
  | quad a b d =>
    simp only [hc] at hok ⊢
    apply forall₂_map_of_all _ _ _ hok
    intro hd _ hhd_ok
    have ha1 := bAdd_ok_imp hhd_ok
    have hm1 := bMul_ok_imp ha1.2
    have ha2 := bAdd_ok_imp hm1.2
    have hm2 := bMul_ok_imp ha2.2
    have hs1 := bDiv_ok_imp hm1.1
    have hs1a := bSub_ok_imp hs1.1
    have hmid1a := bAdd_ok_imp (bDiv_ok_imp hs1a.2).1
    have hba := (bOfRat_sound hd.1.1.1 hd.1.1.2 ha1.1).2
    have hbb := (bOfRat_sound hd.1.2.1 hd.1.2.2 ha2.1).2
    have hbd := (bOfRat_sound hd.2.1 hd.2.2 hm2.1).2
    have hbLo := (bOfRat_sound B.rhoLoN B.rhoLoD hmid1a.1).2
    have hbHi := (bOfRat_sound B.rhoHiN B.rhoHiD hmid1a.2).2
    exact bThetaOfBall_quad_hd hρ b2_sound hba hbb hbd hbLo hbHi hhd_ok

/-! #### Chebyshev & `evalU` Derivatives and `Ball48` Evaluators -/

def chebTp : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | m + 2, x => 2 * chebT (m + 1) x + 2 * x * chebTp (m + 1) x - chebTp m x

def chebTpp : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, x => 4 * chebTp (m + 1) x + 2 * x * chebTpp (m + 1) x - chebTpp m x

lemma hasDerivAt_chebT (m : ℕ) (x : ℝ) : HasDerivAt (chebT m) (chebTp m x) x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact hasDerivAt_const x (1 : ℝ)
    | 1 => exact hasDerivAt_id' x
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk := ih k (by omega)
      have hfun : chebT (k + 2) = fun y => 2 * y * chebT (k + 1) y - chebT k y := by
        ext y; rfl
      rw [hfun]
      have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have hmul := h2y.fun_mul hk1
      have hsub := hmul.fun_sub hk
      exact hsub.congr_deriv (by simp only [chebTp])

lemma hasDerivAt_chebTp (m : ℕ) (x : ℝ) : HasDerivAt (chebTp m) (chebTpp m x) x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact hasDerivAt_const x (0 : ℝ)
    | 1 => exact hasDerivAt_const x (1 : ℝ)
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk := ih k (by omega)
      have hfun : chebTp (k + 2) = fun y => 2 * chebT (k + 1) y + 2 * y * chebTp (k + 1) y - chebTp k y := by
        ext y; rfl
      rw [hfun]
      have hdT := (hasDerivAt_chebT (k + 1) x).const_mul 2
      have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have hmul := h2y.fun_mul hk1
      have hsub := (hdT.fun_add hmul).fun_sub hk
      exact hsub.congr_deriv (by simp only [chebTpp]; ring)

noncomputable def evalUT2 (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ) : ℝ :=
  let pwIdx := powers.zip theta
  let chIdx := ((List.range mMax).map (· + 1)).zip (theta.drop powers.length)
  4 * (hVal - 1 / 2) - 4 * ((pwIdx.map (fun p => p.2 * phiHalfPower p.1)).sum +
    (chIdx.map (fun p => p.2 * phiHalfCheb p.1)).sum)

noncomputable def evalU' (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) : ℝ :=
  let pwIdx := powers.zip theta
  let chIdx := ((List.range mMax).map (· + 1)).zip (theta.drop powers.length)
  let t2 := evalUT2 powers mMax theta hVal
  1 + t2 * (1 - 2 * c) +
    (pwIdx.map (fun p => p.2 * ((p.1 : ℝ) * c ^ ((p.1 : ℝ) - 1) - 1))).sum +
    (chIdx.map (fun p => p.2 * ((1 - 2 * c) * chebT p.1 (1 - 2 * c) -
      2 * (c * (1 - c)) * chebTp p.1 (1 - 2 * c)))).sum

noncomputable def evalU'' (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) : ℝ :=
  let pwIdx := powers.zip theta
  let chIdx := ((List.range mMax).map (· + 1)).zip (theta.drop powers.length)
  let t2 := evalUT2 powers mMax theta hVal
  (-2) * t2 +
    (pwIdx.map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - 2)))).sum +
    (chIdx.map (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) -
      4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
      4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum

lemma evalU_eq_evalUT2 (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) :
    evalU powers mMax theta hVal c =
      c + evalUT2 powers mMax theta hVal * (c * (1 - c)) +
        ((powers.zip theta).map (fun p => p.2 * phiBasisPower p.1 c)).sum +
        ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
          (fun p => p.2 * phiBasisCheb p.1 c)).sum := by
  unfold evalU evalUT2; dsimp only; ring

private lemma hasDerivAt_list_sum {ι : Type*} (l : List ι) (f f' : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ a ∈ l, HasDerivAt (f a) (f' a x) x) :
    HasDerivAt (fun y => (l.map (fun a => f a y)).sum) ((l.map (fun a => f' a x)).sum) x := by
  induction l with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf hd (by simp)
    have h2 := ih (fun a ha => hf a (by simp [ha]))
    exact h1.add h2

private lemma hasDerivAt_chebT_comp (m : ℕ) (c : ℝ) :
    HasDerivAt (fun y => chebT m (1 - 2 * y)) (-2 * chebTp m (1 - 2 * c)) c := by
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)
  have hT : HasDerivAt (chebT m ∘ fun y => 1 - 2 * y) (chebTp m (1 - 2 * c) * -2) c :=
    HasDerivAt.comp c (hasDerivAt_chebT m (1 - 2 * c)) h12
  exact hT.congr_deriv (mul_comm (chebTp m (1 - 2 * c)) (-2))

private lemma hasDerivAt_chebTp_comp (m : ℕ) (c : ℝ) :
    HasDerivAt (fun y => chebTp m (1 - 2 * y)) (-2 * chebTpp m (1 - 2 * c)) c := by
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)
  have hTp : HasDerivAt (chebTp m ∘ fun y => 1 - 2 * y) (chebTpp m (1 - 2 * c) * -2) c :=
    HasDerivAt.comp c (hasDerivAt_chebTp m (1 - 2 * c)) h12
  exact hTp.congr_deriv (mul_comm (chebTpp m (1 - 2 * c)) (-2))

lemma hasDerivAt_evalU (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ)
    {c : ℝ} (hc : 0 < c) :
    HasDerivAt (evalU powers mMax theta hVal) (evalU' powers mMax theta hVal c) c := by
  have hfun : evalU powers mMax theta hVal = fun y =>
      (y + evalUT2 powers mMax theta hVal * (y * (1 - y))) +
      (((powers.zip theta).map (fun p => p.2 * phiBasisPower p.1 y)).sum +
       ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
         (fun p => p.2 * phiBasisCheb p.1 y)).sum) := by
    ext y; rw [evalU_eq_evalUT2]; ring
  rw [hfun]
  have hphi_c : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * c) c := by
    have h := (hasDerivAt_id' c).fun_mul ((hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c))
    exact h.congr_deriv (by ring)
  have hbase : HasDerivAt (fun y : ℝ => y + evalUT2 powers mMax theta hVal * (y * (1 - y)))
      (1 + evalUT2 powers mMax theta hVal * (1 - 2 * c)) c :=
    (hasDerivAt_id' c).fun_add (hphi_c.const_mul _)
  have hpw := hasDerivAt_list_sum (powers.zip theta)
    (fun p y => p.2 * phiBasisPower p.1 y)
    (fun p y => p.2 * ((p.1 : ℝ) * y ^ ((p.1 : ℝ) - 1) - 1)) c fun p _ => by
      have hr : HasDerivAt (fun y : ℝ => y ^ (p.1 : ℝ)) ((p.1 : ℝ) * c ^ ((p.1 : ℝ) - 1)) c :=
        Real.hasDerivAt_rpow_const (Or.inl hc.ne')
      exact (hr.fun_sub (hasDerivAt_id' c)).const_mul p.2
  have hch := hasDerivAt_list_sum (((List.range mMax).map (· + 1)).zip (theta.drop powers.length))
    (fun p y => p.2 * phiBasisCheb p.1 y)
    (fun p y => p.2 * ((1 - 2 * y) * chebT p.1 (1 - 2 * y) - 2 * (y * (1 - y)) * chebTp p.1 (1 - 2 * y)))
    c fun p _ => by
      have hmul := hphi_c.fun_mul (hasDerivAt_chebT_comp p.1 c)
      have hm2 := hmul.const_mul p.2
      exact hm2.congr_deriv (by ring)
  have hall := hbase.fun_add (hpw.fun_add hch)
  exact hall.congr_deriv (by unfold evalU'; ring)

lemma hasDerivAt_evalU' (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ)
    {c : ℝ} (hc : 0 < c) :
    HasDerivAt (evalU' powers mMax theta hVal) (evalU'' powers mMax theta hVal c) c := by
  have hfun : evalU' powers mMax theta hVal = fun y =>
      (1 + evalUT2 powers mMax theta hVal * (1 - 2 * y)) +
      (((powers.zip theta).map (fun p => p.2 * ((p.1 : ℝ) * y ^ ((p.1 : ℝ) - 1) - 1))).sum +
       ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
         (fun p => p.2 * ((1 - 2 * y) * chebT p.1 (1 - 2 * y) -
           2 * (y * (1 - y)) * chebTp p.1 (1 - 2 * y)))).sum) := by
    ext y; unfold evalU'; ring
  rw [hfun]
  have h12 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) c :=
    ((hasDerivAt_const c (1 : ℝ)).fun_sub ((hasDerivAt_id' c).const_mul 2)).congr_deriv (by ring)
  have hbase : HasDerivAt (fun y : ℝ => 1 + evalUT2 powers mMax theta hVal * (1 - 2 * y))
      (-2 * evalUT2 powers mMax theta hVal) c :=
    ((hasDerivAt_const c (1 : ℝ)).fun_add (h12.const_mul (evalUT2 powers mMax theta hVal))).congr_deriv (by ring)
  have hpw := hasDerivAt_list_sum (powers.zip theta)
    (fun p y => p.2 * ((p.1 : ℝ) * y ^ ((p.1 : ℝ) - 1) - 1))
    (fun p y => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * y ^ ((p.1 : ℝ) - 2))) c fun p _ => by
      have hr : HasDerivAt (fun y : ℝ => y ^ ((p.1 : ℝ) - 1))
          (((p.1 : ℝ) - 1) * c ^ (((p.1 : ℝ) - 1) - 1)) c :=
        Real.hasDerivAt_rpow_const (Or.inl hc.ne')
      have hs := ((hr.const_mul (p.1 : ℝ)).fun_sub (hasDerivAt_const c (1 : ℝ))).const_mul p.2
      exact hs.congr_deriv (by
        have hexp : ((p.1 : ℝ) - 1) - 1 = (p.1 : ℝ) - 2 := by ring
        rw [hexp]; ring)
  have hphi : HasDerivAt (fun y : ℝ => 2 * (y * (1 - y))) (2 * (1 - 2 * c)) c := by
    have h := ((hasDerivAt_id' c).fun_mul ((hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c))).const_mul 2
    exact h.congr_deriv (by ring)
  have hch := hasDerivAt_list_sum (((List.range mMax).map (· + 1)).zip (theta.drop powers.length))
    (fun p y => p.2 * ((1 - 2 * y) * chebT p.1 (1 - 2 * y) - 2 * (y * (1 - y)) * chebTp p.1 (1 - 2 * y)))
    (fun p y => p.2 * (-2 * chebT p.1 (1 - 2 * y) - 4 * (1 - 2 * y) * chebTp p.1 (1 - 2 * y) +
      4 * (y * (1 - y)) * chebTpp p.1 (1 - 2 * y))) c fun p _ => by
      have hd1 := h12.fun_mul (hasDerivAt_chebT_comp p.1 c)
      have hd2 := hphi.fun_mul (hasDerivAt_chebTp_comp p.1 c)
      have hsub := (hd1.fun_sub hd2).const_mul p.2
      exact hsub.congr_deriv (by ring)
  have hall := hbase.fun_add (hpw.fun_add hch)
  exact hall.congr_deriv (by unfold evalU''; ring)


end BasisAndEval

end MflConj39MidRhoEval
