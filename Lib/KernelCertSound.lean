/-
  Soundness Bridge for `MflKernelCert` (`Lib.KernelCert`) against `ℝ` (Lean 4.36.0 + Mathlib).

  Proves `0 sorry`, `0 native_decide`, standard axioms only (`{Classical.choice, Quot.sound, propext}`)
  soundness theorems for:
    1. `Ball48`: `ofInt`, `ofRat`, `add`, `neg`, `sub`, `mul`, `sq`, `sqrt`, `isPos`, `isNonneg`
    2. `kroneckerAllNonneg`: lane-level bit-159 / `>= 2^159` and signed-slot nonnegativity
    3. `verifySplitTree1D`: BSP binary interval-partition soundness over `[loNum/loDen, hiNum/hiDen]`
-/

import Mathlib
import Lib.KernelCert

namespace MflKernelCert

private lemma s48_pos : (0 : ℝ) < (S48 : ℝ) := by
  unfold S48
  norm_num

private lemma s48_ne_zero : (S48 : ℝ) ≠ 0 := ne_of_gt s48_pos

private lemma s48_nat_pos : 0 < S48 := by
  unfold S48
  omega

/-- Real-number containment semantics for `Ball48`:
    `b.ok = true` and `x ∈ [(b.mid - O48 - b.rad)/S48, (b.mid - O48 + b.rad)/S48]`. -/
def Ball48.contains (b : Ball48) (x : ℝ) : Prop :=
  b.ok = true ∧
    ((b.mid : ℝ) - (O48 : ℝ) - (b.rad : ℝ)) / (S48 : ℝ) ≤ x ∧
    x ≤ ((b.mid : ℝ) - (O48 : ℝ) + (b.rad : ℝ)) / (S48 : ℝ)

lemma Ball48.contains_iff_scaled (b : Ball48) (x : ℝ) :
    b.contains x ↔
      b.ok = true ∧
        (b.mid : ℝ) - (O48 : ℝ) - (b.rad : ℝ) ≤ x * (S48 : ℝ) ∧
        x * (S48 : ℝ) ≤ (b.mid : ℝ) - (O48 : ℝ) + (b.rad : ℝ) := by
  unfold Ball48.contains
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
  constructor
  · rintro ⟨hok, hlo, hhi⟩
    exact ⟨hok, (div_le_iff₀ hS).mp hlo, (le_div_iff₀ hS).mp hhi⟩
  · rintro ⟨hok, hlo, hhi⟩
    exact ⟨hok, (div_le_iff₀ hS).mpr hlo, (le_div_iff₀ hS).mpr hhi⟩

lemma Ball48.contains_iff_abs (b : Ball48) (x : ℝ) :
    b.contains x ↔
      b.ok = true ∧ |x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ))| ≤ (b.rad : ℝ) := by
  rw [Ball48.contains_iff_scaled, abs_le]
  constructor
  · rintro ⟨hok, hlo, hhi⟩
    exact ⟨hok, by linarith, by linarith⟩
  · rintro ⟨hok, hlo, hhi⟩
    exact ⟨hok, by linarith, by linarith⟩

/-- Helper: midpoint/radius enclosure for any `lo ≤ hi` in `Nat`. -/
private lemma nat_mid_rad_bounds {lo hi : Nat} (hle : lo ≤ hi) :
    (((lo + hi) / 2 : Nat) : ℝ) - (((hi - lo + 1) / 2 : Nat) : ℝ) ≤ (lo : ℝ) ∧
      (hi : ℝ) ≤ (((lo + hi) / 2 : Nat) : ℝ) + (((hi - lo + 1) / 2 : Nat) : ℝ) := by
  have h1 : (lo + hi) / 2 ≤ lo + (hi - lo + 1) / 2 := by omega
  have h2 : hi ≤ (lo + hi) / 2 + (hi - lo + 1) / 2 := by omega
  have h1r : (((lo + hi) / 2 : Nat) : ℝ) ≤ (lo : ℝ) + (((hi - lo + 1) / 2 : Nat) : ℝ) := by
    exact_mod_cast h1
  have h2r : (hi : ℝ) ≤ (((lo + hi) / 2 : Nat) : ℝ) + (((hi - lo + 1) / 2 : Nat) : ℝ) := by
    exact_mod_cast h2
  exact ⟨by linarith, h2r⟩

/-- Helper: `q = a / d`, `r = if a % d == 0 then 0 else 1` encloses `a / d` in `ℝ`. -/
private lemma nat_div_rem_bounds (a d : Nat) (hd : d ≠ 0) :
    ((a / d : Nat) : ℝ) * (d : ℝ) ≤ (a : ℝ) ∧
      (a : ℝ) ≤ (((a / d : Nat) : ℝ) + ((if (a % d == 0) then 0 else 1 : Nat) : ℝ)) * (d : ℝ) := by
  have hdm : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hmod_lt : a % d < d := Nat.mod_lt a (Nat.pos_of_ne_zero hd)
  constructor
  · have hle : a / d * d ≤ a := Nat.div_mul_le_self a d
    exact_mod_cast hle
  · by_cases hrem : a % d = 0
    · have hbeq : (a % d == 0) = true := beq_iff_eq.mpr hrem
      simp only [hbeq, ↓reduceIte, Nat.cast_zero, add_zero]
      have heq : a ≤ (a / d) * d := by nlinarith
      exact_mod_cast heq
    · have hbeq : (a % d == 0) = false := beq_false_of_ne hrem
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.cast_one]
      have hle : a ≤ (a / d + 1) * d := by nlinarith
      exact_mod_cast hle

/-! ### 1. `Ball48` Arithmetic Soundness Theorems -/

theorem Ball48.ofInt_sound (n : Int) (hok : (Ball48.ofInt n).ok = true) :
    (Ball48.ofInt n).contains (n : ℝ) := by
  rw [Ball48.contains_iff_scaled]
  unfold Ball48.ofInt at hok ⊢
  dsimp only at hok ⊢
  by_cases hn : n ≥ 0
  · simp only [hn, ↓reduceIte] at hok ⊢
    have htoNat : (n.toNat : ℝ) = (n : ℝ) := by
      have : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
      exact_mod_cast this
    refine ⟨trivial, ?_, ?_⟩
    · change ((O48 + n.toNat * S48 : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ (n : ℝ) * (S48 : ℝ)
      push_cast
      rw [htoNat]; linarith
    · change (n : ℝ) * (S48 : ℝ) ≤ ((O48 + n.toNat * S48 : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
      push_cast
      rw [htoNat]; linarith
  · simp only [hn, ↓reduceIte] at hok ⊢
    split_ifs at hok ⊢ with hmag
    have hmag_le : (-n).toNat * S48 ≤ O48 := hmag
    have htoNat : ((-n).toNat : ℝ) = -(n : ℝ) := by
      have : ((-n).toNat : Int) = -n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hsub : ((O48 - (-n).toNat * S48 : Nat) : ℝ) =
        (O48 : ℝ) - (((-n).toNat : ℝ) * (S48 : ℝ)) := by
      rw [Nat.cast_sub hmag_le, Nat.cast_mul]
    refine ⟨rfl, ?_, ?_⟩
    · change ((O48 - (-n).toNat * S48 : Nat) : ℝ) - (O48 : ℝ) - (0 : ℝ) ≤ (n : ℝ) * (S48 : ℝ)
      rw [hsub, htoNat]; linarith
    · change (n : ℝ) * (S48 : ℝ) ≤ ((O48 - (-n).toNat * S48 : Nat) : ℝ) - (O48 : ℝ) + (0 : ℝ)
      rw [hsub, htoNat]; linarith

theorem Ball48.ofRat_sound (num : Int) (den : Nat) (hok : (Ball48.ofRat num den).ok = true) :
    den ≠ 0 ∧ (Ball48.ofRat num den).contains ((num : ℝ) / (den : ℝ)) := by
  unfold Ball48.ofRat at hok ⊢
  dsimp only at hok ⊢
  by_cases hden : den == 0
  · simp [hden] at hok
  · have hden_ne : den ≠ 0 := by simpa using hden
    have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden_ne)
    refine ⟨hden_ne, ?_⟩
    rw [Ball48.contains_iff_scaled]
    simp only [hden, ↓reduceIte] at hok ⊢
    by_cases hn : num ≥ 0
    · simp only [hn, ↓reduceIte] at hok ⊢
      have htoNat : (num.toNat : ℝ) = (num : ℝ) := by
        have : (num.toNat : Int) = num := Int.toNat_of_nonneg hn
        exact_mod_cast this
      have ⟨hlo, hhi⟩ := nat_div_rem_bounds (num.toNat * S48) den hden_ne
      have hlo' : ((num.toNat * S48 / den : Nat) : ℝ) ≤ (num : ℝ) / (den : ℝ) * (S48 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        simpa [Nat.cast_mul, htoNat] using hlo
      have hhi' : (num : ℝ) / (den : ℝ) * (S48 : ℝ) ≤
          ((num.toNat * S48 / den : Nat) : ℝ) +
            ((if (num.toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        simpa [Nat.cast_mul, htoNat] using hhi
      have hr0 : (0 : ℝ) ≤ ((if (num.toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ) :=
        Nat.cast_nonneg _
      refine ⟨rfl, ?_, ?_⟩
      · change ((O48 + num.toNat * S48 / den : Nat) : ℝ) - (O48 : ℝ) -
            ((if (num.toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ) ≤
            (num : ℝ) / (den : ℝ) * (S48 : ℝ)
        rw [Nat.cast_add]; linarith
      · change (num : ℝ) / (den : ℝ) * (S48 : ℝ) ≤
            ((O48 + num.toNat * S48 / den : Nat) : ℝ) - (O48 : ℝ) +
            ((if (num.toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ)
        rw [Nat.cast_add]; linarith
    · simp only [hn, ↓reduceIte] at hok ⊢
      by_cases hq : Nat.div (Nat.mul (-num).toNat S48) den ≤ O48
      · simp only [hq, ↓reduceIte] at hok ⊢
        have hq_le : (-num).toNat * S48 / den ≤ O48 := hq
        have htoNat : ((-num).toNat : ℝ) = -(num : ℝ) := by
          have : ((-num).toNat : Int) = -num := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have ⟨hlo, hhi⟩ := nat_div_rem_bounds ((-num).toNat * S48) den hden_ne
        have hlo' : (((-num).toNat * S48 / den : Nat) : ℝ) ≤ -(num : ℝ) / (den : ℝ) * (S48 : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
          have h1 : (((-num).toNat * S48 / den : Nat) : ℝ) * (den : ℝ) ≤
              ((-num).toNat : ℝ) * (S48 : ℝ) := by
            simpa [Nat.cast_mul] using hlo
          rw [htoNat] at h1
          linarith
        have hhi' : -(num : ℝ) / (den : ℝ) * (S48 : ℝ) ≤
            (((-num).toNat * S48 / den : Nat) : ℝ) +
              ((if ((-num).toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
          have h1 : ((-num).toNat : ℝ) * (S48 : ℝ) ≤
              ((((-num).toNat * S48 / den : Nat) : ℝ) +
                ((if ((-num).toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ)) * (den : ℝ) := by
            simpa [Nat.cast_mul] using hhi
          rw [htoNat] at h1
          linarith
        have hsub : ((O48 - (-num).toNat * S48 / den : Nat) : ℝ) =
            (O48 : ℝ) - (((-num).toNat * S48 / den : Nat) : ℝ) := by
          rw [Nat.cast_sub hq_le]
        have hr0 : (0 : ℝ) ≤ ((if ((-num).toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ) :=
          Nat.cast_nonneg _
        refine ⟨rfl, ?_, ?_⟩
        · change ((O48 - (-num).toNat * S48 / den : Nat) : ℝ) - (O48 : ℝ) -
              ((if ((-num).toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ) ≤
              (num : ℝ) / (den : ℝ) * (S48 : ℝ)
          rw [hsub]
          have hneg : -(num : ℝ) / (den : ℝ) * (S48 : ℝ) = -((num : ℝ) / (den : ℝ) * (S48 : ℝ)) := by ring
          linarith
        · change (num : ℝ) / (den : ℝ) * (S48 : ℝ) ≤
              ((O48 - (-num).toNat * S48 / den : Nat) : ℝ) - (O48 : ℝ) +
              ((if ((-num).toNat * S48 % den == 0) then 0 else 1 : Nat) : ℝ)
          rw [hsub]
          have hneg : -(num : ℝ) / (den : ℝ) * (S48 : ℝ) = -((num : ℝ) / (den : ℝ) * (S48 : ℝ)) := by ring
          linarith
      · simp only [hq, ↓reduceIte] at hok
        simp at hok

theorem Ball48.add_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (Ball48.add a b).ok = true) :
    (Ball48.add a b).contains (x + y) := by
  rw [Ball48.contains_iff_scaled] at ha hb ⊢
  unfold Ball48.add at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with hsum
  have hsum_ge : a.mid + b.mid ≥ O48 := hsum
  have hsub : ((a.mid + b.mid - O48 : Nat) : ℝ) = (a.mid : ℝ) + (b.mid : ℝ) - (O48 : ℝ) := by
    rw [Nat.cast_sub hsum_ge, Nat.cast_add]
  refine ⟨hok, ?_, ?_⟩
  · change ((a.mid + b.mid - O48 : Nat) : ℝ) - (O48 : ℝ) - ((a.rad + b.rad : Nat) : ℝ) ≤
        (x + y) * (S48 : ℝ)
    rw [hsub, Nat.cast_add, add_mul]
    linarith [ha.2.1, hb.2.1]
  · change (x + y) * (S48 : ℝ) ≤
        ((a.mid + b.mid - O48 : Nat) : ℝ) - (O48 : ℝ) + ((a.rad + b.rad : Nat) : ℝ)
    rw [hsub, Nat.cast_add, add_mul]
    linarith [ha.2.2, hb.2.2]

theorem Ball48.neg_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (Ball48.neg a).ok = true) :
    (Ball48.neg a).contains (-x) := by
  rw [Ball48.contains_iff_scaled] at ha ⊢
  unfold Ball48.neg at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with hle
  have hle' : a.mid ≤ O48 + O48 := hle
  have hsub : ((O48 + O48 - a.mid : Nat) : ℝ) = (O48 : ℝ) + (O48 : ℝ) - (a.mid : ℝ) := by
    rw [Nat.cast_sub hle', Nat.cast_add]
  refine ⟨hok, ?_, ?_⟩
  · change ((O48 + O48 - a.mid : Nat) : ℝ) - (O48 : ℝ) - (a.rad : ℝ) ≤ (-x) * (S48 : ℝ)
    rw [hsub, neg_mul]
    linarith [ha.2.2]
  · change (-x) * (S48 : ℝ) ≤ ((O48 + O48 - a.mid : Nat) : ℝ) - (O48 : ℝ) + (a.rad : ℝ)
    rw [hsub, neg_mul]
    linarith [ha.2.1]

theorem Ball48.sub_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (Ball48.sub a b).ok = true) :
    (Ball48.sub a b).contains (x - y) := by
  unfold Ball48.sub at hok ⊢
  have hneg_ok : (Ball48.neg b).ok = true := by
    unfold Ball48.add at hok
    dsimp only at hok
    split_ifs at hok
    exact (Bool.and_eq_true _ _).mp hok |>.2
  rw [sub_eq_add_neg]
  exact Ball48.add_sound ha (Ball48.neg_sound hb hneg_ok) hok

theorem Ball48.mul_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (Ball48.mul a b).ok = true) :
    (Ball48.mul a b).contains (x * y) := by
  rw [Ball48.contains_iff_abs] at ha hb ⊢
  set ma : ℝ := (a.mid : ℝ) - (O48 : ℝ)
  set mb : ℝ := (b.mid : ℝ) - (O48 : ℝ)
  set da : ℝ := x * (S48 : ℝ) - ma
  set db : ℝ := y * (S48 : ℝ) - mb
  have hda : |da| ≤ (a.rad : ℝ) := ha.2
  have hdb : |db| ≤ (b.rad : ℝ) := hb.2
  have hx : x * (S48 : ℝ) = ma + da := by simp [da]
  have hy : y * (S48 : ℝ) = mb + db := by simp [db]
  set aAbs : Nat := if a.mid ≥ O48 then a.mid - O48 else O48 - a.mid
  set bAbs : Nat := if b.mid ≥ O48 then b.mid - O48 else O48 - b.mid
  have haAbs_eq : (aAbs : ℝ) = |ma| := by
    dsimp only [aAbs, ma]
    split_ifs with h
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · have hle : a.mid ≤ O48 := by omega
      rw [Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]
      ring
  have hbAbs_eq : (bAbs : ℝ) = |mb| := by
    dsimp only [bAbs, mb]
    split_ifs with h
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · have hle : b.mid ≤ O48 := by omega
      rw [Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]
      ring
  have hsign :
      ma * mb = if (decide (a.mid ≥ O48) == decide (b.mid ≥ O48)) then
        ((aAbs * bAbs : Nat) : ℝ) else -((aAbs * bAbs : Nat) : ℝ) := by
    rw [Nat.cast_mul, haAbs_eq, hbAbs_eq]
    by_cases h1 : a.mid ≥ O48 <;> by_cases h2 : b.mid ≥ O48
    · simp only [h1, h2, decide_true, beq_self_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h1)),
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h2))]
    · have h2' : b.mid ≤ O48 := by omega
      simp only [h1, h2, decide_true, decide_false, Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h1)),
          abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h2'))]
      ring
    · have h1' : a.mid ≤ O48 := by omega
      simp only [h1, h2, decide_false, decide_true, Bool.false_beq, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h1')),
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h2))]
      ring
    · have h1' : a.mid ≤ O48 := by omega
      have h2' : b.mid ≤ O48 := by omega
      simp only [h1, h2, decide_false, beq_self_eq_true, ↓reduceIte]
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h1')),
          abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h2'))]
      ring
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
  have hS_ne : (S48 : ℝ) ≠ 0 := s48_ne_zero
  have hS_nat_ne : S48 ≠ 0 := Nat.ne_of_gt s48_nat_pos
  have hxy : x * y * (S48 : ℝ) = (ma * mb + (ma * db + mb * da + da * db)) / (S48 : ℝ) := by
    have : (x * (S48 : ℝ)) * (y * (S48 : ℝ)) = (ma + da) * (mb + db) := by rw [hx, hy]
    field_simp [hS_ne]
    nlinarith
  set prod : Nat := aAbs * bAbs
  set q : Nat := prod / S48
  set roundErr : Nat := if (prod % S48 == 0) then 0 else 1
  set errNum : Nat := aAbs * b.rad + bAbs * a.rad + a.rad * b.rad
  set errQ : Nat := errNum / S48
  set errR : Nat := if (errNum % S48 == 0) then 0 else 1
  have hprod_bounds := nat_div_rem_bounds prod S48 hS_nat_ne
  have herr_bounds := nat_div_rem_bounds errNum S48 hS_nat_ne
  have hround_abs : |(prod : ℝ) / (S48 : ℝ) - (q : ℝ)| ≤ (roundErr : ℝ) := by
    rw [abs_le]
    have h1 : (q : ℝ) ≤ (prod : ℝ) / (S48 : ℝ) := (le_div_iff₀ hS).mpr hprod_bounds.1
    have h2 : (prod : ℝ) / (S48 : ℝ) ≤ (q : ℝ) + (roundErr : ℝ) := (div_le_iff₀ hS).mpr hprod_bounds.2
    have h3 : (0 : ℝ) ≤ (roundErr : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have herr_abs : |(ma * db + mb * da + da * db) / (S48 : ℝ)| ≤ (errQ : ℝ) + (errR : ℝ) := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have htri : |ma * db + mb * da + da * db| ≤
        |ma| * |db| + |mb| * |da| + |da| * |db| := by
      calc |ma * db + mb * da + da * db|
          ≤ |ma * db + mb * da| + |da * db| := abs_add_le _ _
        _ ≤ |ma * db| + |mb * da| + |da * db| := by linarith [abs_add_le (ma * db) (mb * da)]
        _ = |ma| * |db| + |mb| * |da| + |da| * |db| := by simp [abs_mul]
    have hmul1 : |ma| * |db| ≤ (aAbs : ℝ) * (b.rad : ℝ) := by
      rw [← haAbs_eq]
      exact mul_le_mul_of_nonneg_left hdb (Nat.cast_nonneg _)
    have hmul2 : |mb| * |da| ≤ (bAbs : ℝ) * (a.rad : ℝ) := by
      rw [← hbAbs_eq]
      exact mul_le_mul_of_nonneg_left hda (Nat.cast_nonneg _)
    have hmul3 : |da| * |db| ≤ (a.rad : ℝ) * (b.rad : ℝ) :=
      mul_le_mul hda hdb (abs_nonneg _) (Nat.cast_nonneg _)
    have hnum : (errNum : ℝ) =
        (aAbs : ℝ) * (b.rad : ℝ) + (bAbs : ℝ) * (a.rad : ℝ) + (a.rad : ℝ) * (b.rad : ℝ) := by
      simp [errNum]
    linarith [herr_bounds.2]
  unfold Ball48.mul at hok ⊢
  dsimp only at hok ⊢
  by_cases hsame : (decide (a.mid ≥ O48) == decide (b.mid ≥ O48)) = true
  · have hsame' : Bool.beq (decide (a.mid ≥ O48)) (decide (b.mid ≥ O48)) = true := hsame
    simp only [hsame', ↓reduceIte] at hok ⊢
    refine ⟨hok, ?_⟩
    have hm : ((O48 + q : Nat) : ℝ) - (O48 : ℝ) = (q : ℝ) := by push_cast; ring
    have hrad : ((errQ + errR + roundErr : Nat) : ℝ) = (errQ : ℝ) + (errR : ℝ) + (roundErr : ℝ) := by
      push_cast; ring
    have hma_mb : ma * mb = (prod : ℝ) := by simpa [hsame, prod] using hsign
    have hsplit : x * y * (S48 : ℝ) - (q : ℝ) =
        ((prod : ℝ) / (S48 : ℝ) - (q : ℝ)) + (ma * db + mb * da + da * db) / (S48 : ℝ) := by
      rw [hxy, hma_mb]; ring
    change |x * y * (S48 : ℝ) - (((O48 + q : Nat) : ℝ) - (O48 : ℝ))| ≤ ((errQ + errR + roundErr : Nat) : ℝ)
    rw [hm, hrad, hsplit]
    calc |((prod : ℝ) / (S48 : ℝ) - (q : ℝ)) + (ma * db + mb * da + da * db) / (S48 : ℝ)|
        ≤ |(prod : ℝ) / (S48 : ℝ) - (q : ℝ)| + |(ma * db + mb * da + da * db) / (S48 : ℝ)| := abs_add_le _ _
      _ ≤ (roundErr : ℝ) + ((errQ : ℝ) + (errR : ℝ)) := add_le_add hround_abs herr_abs
      _ = (errQ : ℝ) + (errR : ℝ) + (roundErr : ℝ) := by ring
  · have hsame' : Bool.beq (decide (a.mid ≥ O48)) (decide (b.mid ≥ O48)) = false := by
      cases h : Bool.beq (decide (a.mid ≥ O48)) (decide (b.mid ≥ O48))
      · rfl
      · exact absurd h hsame
    simp only [hsame', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hqle : Nat.div (Nat.mul (if a.mid ≥ O48 then Nat.sub a.mid O48 else Nat.sub O48 a.mid)
        (if b.mid ≥ O48 then Nat.sub b.mid O48 else Nat.sub O48 b.mid)) S48 ≤ O48
    · simp only [hqle, ↓reduceIte] at hok ⊢
      have hqle' : q ≤ O48 := hqle
      refine ⟨hok, ?_⟩
      have hm : ((O48 - q : Nat) : ℝ) - (O48 : ℝ) = -(q : ℝ) := by rw [Nat.cast_sub hqle']; ring
      have hrad : ((errQ + errR + roundErr : Nat) : ℝ) = (errQ : ℝ) + (errR : ℝ) + (roundErr : ℝ) := by
        push_cast; ring
      have hma_mb : ma * mb = -(prod : ℝ) := by simpa [hsame, prod] using hsign
      have hsplit : x * y * (S48 : ℝ) - -(q : ℝ) =
          -((prod : ℝ) / (S48 : ℝ) - (q : ℝ)) + (ma * db + mb * da + da * db) / (S48 : ℝ) := by
        rw [hxy, hma_mb]; ring
      change |x * y * (S48 : ℝ) - (((O48 - q : Nat) : ℝ) - (O48 : ℝ))| ≤ ((errQ + errR + roundErr : Nat) : ℝ)
      rw [hm, hrad, hsplit]
      calc |-((prod : ℝ) / (S48 : ℝ) - (q : ℝ)) + (ma * db + mb * da + da * db) / (S48 : ℝ)|
          ≤ |-((prod : ℝ) / (S48 : ℝ) - (q : ℝ))| + |(ma * db + mb * da + da * db) / (S48 : ℝ)| := abs_add_le _ _
        _ = |(prod : ℝ) / (S48 : ℝ) - (q : ℝ)| + |(ma * db + mb * da + da * db) / (S48 : ℝ)| := by rw [abs_neg]
        _ ≤ (roundErr : ℝ) + ((errQ : ℝ) + (errR : ℝ)) := add_le_add hround_abs herr_abs
        _ = (errQ : ℝ) + (errR : ℝ) + (roundErr : ℝ) := by ring
    · simp only [hqle, ↓reduceIte] at hok
      simp at hok

theorem Ball48.sq_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (_hok : (Ball48.sq a).ok = true) :
    (Ball48.sq a).contains (x * x) := by
  rw [Ball48.contains_iff_abs] at ha
  rw [Ball48.contains_iff_scaled]
  unfold Ball48.sq
  have ha_ok : a.ok = true := ha.1
  simp only [ha_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set ma : ℝ := (a.mid : ℝ) - (O48 : ℝ)
  set aAbs : Nat := if a.mid ≥ O48 then a.mid - O48 else O48 - a.mid
  have haAbs_eq : (aAbs : ℝ) = |ma| := by
    dsimp only [aAbs, ma]
    split_ifs with h
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · have hle : a.mid ≤ O48 := by omega
      rw [Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]
      ring
  set hiAbs : Nat := aAbs + a.rad
  set loAbs : Nat := if aAbs ≥ a.rad then aAbs - a.rad else 0
  have hloAbs_le : (loAbs : ℝ) ≤ |x * (S48 : ℝ)| := by
    dsimp only [loAbs]
    split_ifs with h
    · rw [Nat.cast_sub h, haAbs_eq]
      have htri : |ma| - |x * (S48 : ℝ)| ≤ |ma - x * (S48 : ℝ)| := abs_sub_abs_le_abs_sub _ _
      have hcomm : |ma - x * (S48 : ℝ)| = |x * (S48 : ℝ) - ma| := abs_sub_comm _ _
      linarith [ha.2]
    · exact by simpa using abs_nonneg (x * (S48 : ℝ))
  have hhiAbs_ge : |x * (S48 : ℝ)| ≤ (hiAbs : ℝ) := by
    dsimp only [hiAbs]
    rw [Nat.cast_add, haAbs_eq]
    have htri : |x * (S48 : ℝ)| - |ma| ≤ |x * (S48 : ℝ) - ma| := abs_sub_abs_le_abs_sub _ _
    linarith [ha.2]
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
  have hS_ne : (S48 : ℝ) ≠ 0 := s48_ne_zero
  have hS_nat_ne : S48 ≠ 0 := Nat.ne_of_gt s48_nat_pos
  have hsq_eq : x * x * (S48 : ℝ) = |x * (S48 : ℝ)| * |x * (S48 : ℝ)| / (S48 : ℝ) := by
    rw [abs_mul_abs_self]
    field_simp [hS_ne]
  set loSq : Nat := (loAbs * loAbs) / S48
  set hiProd : Nat := hiAbs * hiAbs
  set hiSq : Nat := hiProd / S48 + (if (hiProd % S48 == 0) then 0 else 1)
  have hlo_le_hi : loSq ≤ hiSq := by
    have h1 : loAbs ≤ hiAbs := by
      dsimp only [loAbs, hiAbs]
      split_ifs <;> omega
    have h2 : loAbs * loAbs ≤ hiAbs * hiAbs := Nat.mul_le_mul h1 h1
    have h3 : (loAbs * loAbs) / S48 ≤ (hiAbs * hiAbs) / S48 := Nat.div_le_div_right h2
    dsimp only [loSq, hiSq, hiProd]
    omega
  have hloSq_le : (loSq : ℝ) ≤ x * x * (S48 : ℝ) := by
    rw [hsq_eq, le_div_iff₀ hS]
    have hdiv := (nat_div_rem_bounds (loAbs * loAbs) S48 hS_nat_ne).1
    have hsq_mono : (loAbs : ℝ) * (loAbs : ℝ) ≤ |x * (S48 : ℝ)| * |x * (S48 : ℝ)| :=
      mul_le_mul hloAbs_le hloAbs_le (Nat.cast_nonneg _) (abs_nonneg _)
    have hloSq_eq : (loSq : ℝ) * (S48 : ℝ) ≤ (loAbs : ℝ) * (loAbs : ℝ) := by
      simpa [loSq, Nat.cast_mul] using hdiv
    linarith
  have hhiSq_ge : x * x * (S48 : ℝ) ≤ (hiSq : ℝ) := by
    rw [hsq_eq, div_le_iff₀ hS]
    have hdiv := (nat_div_rem_bounds hiProd S48 hS_nat_ne).2
    have hsq_mono : |x * (S48 : ℝ)| * |x * (S48 : ℝ)| ≤ (hiAbs : ℝ) * (hiAbs : ℝ) :=
      mul_le_mul hhiAbs_ge hhiAbs_ge (abs_nonneg _) (Nat.cast_nonneg _)
    have hhiSq_eq : (hiAbs : ℝ) * (hiAbs : ℝ) ≤ (hiSq : ℝ) * (S48 : ℝ) := by
      simpa [hiSq, hiProd, Nat.cast_add, Nat.cast_mul] using hdiv
    linarith
  have hmidrad := nat_mid_rad_bounds hlo_le_hi
  refine ⟨trivial, ?_, ?_⟩
  · change ((O48 + (loSq + hiSq) / 2 : Nat) : ℝ) - (O48 : ℝ) - (((hiSq - loSq + 1) / 2 : Nat) : ℝ) ≤
        x * x * (S48 : ℝ)
    push_cast
    linarith [hmidrad.1, hloSq_le]
  · change x * x * (S48 : ℝ) ≤
        ((O48 + (loSq + hiSq) / 2 : Nat) : ℝ) - (O48 : ℝ) + (((hiSq - loSq + 1) / 2 : Nat) : ℝ)
    push_cast
    linarith [hmidrad.2, hhiSq_ge]

lemma loOut_sq_le (n s : Nat) :
    (if s * s ≤ n then s else n / s) * (if s * s ≤ n then s else n / s) ≤ n := by
  split_ifs with h
  · exact h
  · have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      omega
    have hgt : n < s * s := by omega
    have hq_le : n / s ≤ s := by
      rw [Nat.div_le_iff_le_mul_add_pred hs_pos]
      omega
    have hq_mul : (n / s) * (n / s) ≤ (n / s) * s := Nat.mul_le_mul_left _ hq_le
    have hdiv_mul : (n / s) * s ≤ n := Nat.div_mul_le_self n s
    omega

lemma le_hiOut_sq (n s : Nat) :
    n ≤ (if n ≤ s * s then s else if (s == 0) then n + 1 else n / s + 1) *
        (if n ≤ s * s then s else if (s == 0) then n + 1 else n / s + 1) := by
  split_ifs with h1 h2
  · exact h1
  · nlinarith
  · have hs_ne : s ≠ 0 := by simpa using h2
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
    have hlt : s * s < n := by omega
    have hdm : s * (n / s) + n % s = n := Nat.div_add_mod n s
    have hmod : n % s < s := Nat.mod_lt n hs_pos
    have h1' : n < s * (n / s + 1) := by nlinarith
    have h2' : s ≤ n / s + 1 := by
      have : s * s < s * (n / s + 1) := lt_trans hlt h1'
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left this)
    nlinarith

theorem Ball48.sqrt_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (Ball48.sqrt a).ok = true) :
    0 ≤ x ∧ (Ball48.sqrt a).contains (Real.sqrt x) := by
  rw [Ball48.contains_iff_scaled] at ha
  unfold Ball48.sqrt at hok ⊢
  dsimp only at hok ⊢
  by_cases hbad : (!(a.ok && decide (a.mid ≥ Nat.add O48 a.rad))) = true
  · simp only [hbad, ↓reduceIte] at hok
    simp at hok
  · simp only [hbad, ↓reduceIte] at hok ⊢
    have hcond : a.ok = true ∧ O48 + a.rad ≤ a.mid := by
      simpa using hbad
    have hrad_le_mid : a.rad ≤ a.mid - O48 := by omega
    have hO_le_mid : O48 ≤ a.mid := by omega
    have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
    have hx_nonneg : 0 ≤ x := by
      have hmid_ge : (0 : ℝ) ≤ (a.mid : ℝ) - (O48 : ℝ) - (a.rad : ℝ) := by
        have : ((O48 + a.rad : Nat) : ℝ) ≤ (a.mid : ℝ) := by exact_mod_cast hcond.2
        push_cast at this
        linarith
      have hxS : 0 ≤ x * (S48 : ℝ) := le_trans hmid_ge ha.2.1
      exact nonneg_of_mul_nonneg_left hxS hS
    refine ⟨hx_nonneg, ?_⟩
    rw [Ball48.contains_iff_scaled]
    set xScaled : Nat := a.mid - O48
    set loScaled : Nat := xScaled - a.rad
    set hiScaled : Nat := xScaled + a.rad
    set loN : Nat := loScaled * S48
    set hiN : Nat := hiScaled * S48
    set sLo : Nat := heronSqrtGuess loN
    set sHi : Nat := heronSqrtGuess hiN
    set loOut : Nat := if sLo * sLo ≤ loN then sLo else loN / sLo
    set hiOut : Nat :=
      if hiN ≤ sHi * sHi then sHi
      else if (sHi == 0) then hiN + 1
      else hiN / sHi + 1
    have hlo_sq : loOut * loOut ≤ loN := loOut_sq_le loN sLo
    have hhi_sq : hiN ≤ hiOut * hiOut := le_hiOut_sq hiN sHi
    have hlo_le_hiN : loN ≤ hiN := Nat.mul_le_mul_right S48 (by omega)
    have hlo_le_hi : loOut ≤ hiOut := by
      have hsq : loOut * loOut ≤ hiOut * hiOut := le_trans hlo_sq (le_trans hlo_le_hiN hhi_sq)
      by_contra hlt
      have hgt : hiOut < loOut := Nat.lt_of_not_le hlt
      have : hiOut * hiOut < loOut * loOut := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    have hloN_le_x : (loN : ℝ) ≤ x * (S48 : ℝ) * (S48 : ℝ) := by
      have hlo_eq : (loScaled : ℝ) = (a.mid : ℝ) - (O48 : ℝ) - (a.rad : ℝ) := by
        dsimp only [loScaled, xScaled]
        rw [Nat.cast_sub hrad_le_mid, Nat.cast_sub hO_le_mid]
      have h1 : (loScaled : ℝ) ≤ x * (S48 : ℝ) := by rw [hlo_eq]; exact ha.2.1
      have h2 : (loN : ℝ) = (loScaled : ℝ) * (S48 : ℝ) := by simp [loN]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
    have hx_le_hiN : x * (S48 : ℝ) * (S48 : ℝ) ≤ (hiN : ℝ) := by
      have hhi_eq : (hiScaled : ℝ) = (a.mid : ℝ) - (O48 : ℝ) + (a.rad : ℝ) := by
        dsimp only [hiScaled, xScaled]
        rw [Nat.cast_add, Nat.cast_sub hO_le_mid]
      have h1 : x * (S48 : ℝ) ≤ (hiScaled : ℝ) := by rw [hhi_eq]; exact ha.2.2
      have h2 : (hiN : ℝ) = (hiScaled : ℝ) * (S48 : ℝ) := by simp [hiN]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
    have hsqrt_sq : (Real.sqrt x * (S48 : ℝ)) * (Real.sqrt x * (S48 : ℝ)) =
        x * (S48 : ℝ) * (S48 : ℝ) := by
      calc (Real.sqrt x * (S48 : ℝ)) * (Real.sqrt x * (S48 : ℝ))
          = (Real.sqrt x * Real.sqrt x) * ((S48 : ℝ) * (S48 : ℝ)) := by ring
        _ = x * ((S48 : ℝ) * (S48 : ℝ)) := by rw [Real.mul_self_sqrt hx_nonneg]
        _ = x * (S48 : ℝ) * (S48 : ℝ) := by ring
    have hloOut_le : (loOut : ℝ) ≤ Real.sqrt x * (S48 : ℝ) := by
      have hsq_r : (loOut : ℝ) ^ 2 ≤ (Real.sqrt x * (S48 : ℝ)) ^ 2 := by
        rw [pow_two, pow_two, hsqrt_sq]
        have hlo_sq_r : (loOut : ℝ) * (loOut : ℝ) ≤ (loN : ℝ) := by exact_mod_cast hlo_sq
        exact le_trans hlo_sq_r hloN_le_x
      have hnn : 0 ≤ Real.sqrt x * (S48 : ℝ) := mul_nonneg (Real.sqrt_nonneg x) (le_of_lt hS)
      exact (sq_le_sq₀ (Nat.cast_nonneg _) hnn).mp hsq_r
    have hhiOut_ge : Real.sqrt x * (S48 : ℝ) ≤ (hiOut : ℝ) := by
      have hsq_r : (Real.sqrt x * (S48 : ℝ)) ^ 2 ≤ (hiOut : ℝ) ^ 2 := by
        rw [pow_two, pow_two, hsqrt_sq]
        have hhi_sq_r : (hiN : ℝ) ≤ (hiOut : ℝ) * (hiOut : ℝ) := by exact_mod_cast hhi_sq
        exact le_trans hx_le_hiN hhi_sq_r
      have hnn : 0 ≤ Real.sqrt x * (S48 : ℝ) := mul_nonneg (Real.sqrt_nonneg x) (le_of_lt hS)
      exact (sq_le_sq₀ hnn (Nat.cast_nonneg _)).mp hsq_r
    have hmidrad := nat_mid_rad_bounds hlo_le_hi
    refine ⟨rfl, ?_, ?_⟩
    · change ((O48 + (loOut + hiOut) / 2 : Nat) : ℝ) - (O48 : ℝ) - (((hiOut - loOut + 1) / 2 : Nat) : ℝ) ≤
          Real.sqrt x * (S48 : ℝ)
      push_cast
      linarith [hmidrad.1, hloOut_le]
    · change Real.sqrt x * (S48 : ℝ) ≤
          ((O48 + (loOut + hiOut) / 2 : Nat) : ℝ) - (O48 : ℝ) + (((hiOut - loOut + 1) / 2 : Nat) : ℝ)
      push_cast
      linarith [hmidrad.2, hhiOut_ge]

theorem Ball48.isPos_sound {a : Ball48} {x : ℝ}
    (hpos : a.isPos = true) (ha : a.contains x) : 0 < x := by
  unfold Ball48.isPos at hpos
  have hgt : O48 + a.rad < a.mid := by
    have := (Bool.and_eq_true _ _).mp hpos |>.2
    exact of_decide_eq_true this
  rw [Ball48.contains_iff_scaled] at ha
  have hgt_r : (O48 : ℝ) + (a.rad : ℝ) < (a.mid : ℝ) := by
    have : ((O48 + a.rad : Nat) : ℝ) < (a.mid : ℝ) := by exact_mod_cast hgt
    push_cast at this
    exact this
  have hxS : 0 < x * (S48 : ℝ) := by linarith [ha.2.1]
  exact pos_of_mul_pos_left hxS (le_of_lt s48_pos)

theorem Ball48.isNonneg_sound {a : Ball48} {x : ℝ}
    (hnn : a.isNonneg = true) (ha : a.contains x) : 0 ≤ x := by
  unfold Ball48.isNonneg at hnn
  have hge : O48 + a.rad ≤ a.mid := by
    have := (Bool.and_eq_true _ _).mp hnn |>.2
    exact of_decide_eq_true this
  rw [Ball48.contains_iff_scaled] at ha
  have hge_r : (O48 : ℝ) + (a.rad : ℝ) ≤ (a.mid : ℝ) := by
    have : ((O48 + a.rad : Nat) : ℝ) ≤ (a.mid : ℝ) := by exact_mod_cast hge
    push_cast at this
    exact this
  have hxS : 0 ≤ x * (S48 : ℝ) := by linarith [ha.2.1]
  exact nonneg_of_mul_nonneg_left hxS s48_pos

private lemma Ball48.sqrt_ok_arg {a : Ball48} (h : (Ball48.sqrt a).ok = true) : a.ok = true := by
  unfold Ball48.sqrt at h
  dsimp only at h
  by_cases hbad : (!(a.ok && decide (a.mid ≥ Nat.add O48 a.rad))) = true
  · simp only [hbad, ↓reduceIte] at h
    simp at h
  · have hcond : a.ok = true ∧ O48 + a.rad ≤ a.mid := by simpa using hbad
    exact hcond.1

private lemma Ball48.mul_ok_left {a b : Ball48} (h : (Ball48.mul a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  unfold Ball48.mul at h
  dsimp only at h
  by_cases hsame : Bool.beq (decide (a.mid ≥ O48)) (decide (b.mid ≥ O48)) = true
  · simp only [hsame, ↓reduceIte] at h
    exact (Bool.and_eq_true _ _).mp h
  · have hsame' : Bool.beq (decide (a.mid ≥ O48)) (decide (b.mid ≥ O48)) = false :=
      Bool.eq_false_iff.mpr hsame
    simp only [hsame', Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> exact (Bool.and_eq_true _ _).mp h

theorem Ball48.sqrtIter_sound (k : Nat) {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (Ball48.sqrtIter k a).ok = true) :
    (k = 0 ∨ 0 ≤ x) ∧ (Ball48.sqrtIter k a).contains (x ^ ((1 : ℝ) / (2 : ℝ) ^ k)) := by
  induction k generalizing a x with
  | zero =>
    simp only [Ball48.sqrtIter, pow_zero, div_one, Real.rpow_one] at hok ⊢
    exact ⟨Or.inl trivial, ha⟩
  | succ k ih =>
    unfold Ball48.sqrtIter at hok ⊢
    have hsqrt_ok : (Ball48.sqrt a).ok = true := by
      -- If (sqrt a).ok = false, sqrtIter k {ok := false} has ok = false
      by_contra hnf
      have hfalse : (Ball48.sqrt a).ok = false := Bool.eq_false_iff.mpr hnf
      have hprop : ∀ (m : Nat) (b : Ball48), b.ok = false → (Ball48.sqrtIter m b).ok = false := by
        intro m
        induction m with
        | zero => intro b hb; exact hb
        | succ m ihm =>
          intro b hb
          unfold Ball48.sqrtIter
          apply ihm
          unfold Ball48.sqrt
          simp [hb]
      rw [hprop k _ hfalse] at hok
      simp at hok
    have ⟨hx_nn, hsqrt_c⟩ := Ball48.sqrt_sound ha hsqrt_ok
    have ⟨_, hiter⟩ := ih hsqrt_c hok
    refine ⟨Or.inr hx_nn, ?_⟩
    have hexp : (Real.sqrt x) ^ ((1 : ℝ) / (2 : ℝ) ^ k) = x ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn]
      congr 1
      rw [pow_succ]
      ring
    rwa [hexp] at hiter

theorem Ball48.powNat_sound (n : Nat) {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (Ball48.powNat a n).ok = true) :
    (Ball48.powNat a n).contains (x ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      unfold Ball48.powNat at hok ⊢
      simpa using Ball48.ofInt_sound 1 hok
    | succ m =>
      unfold Ball48.powNat at hok ⊢
      dsimp only at hok ⊢
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have hsq_ok : (Ball48.sq (Ball48.powNat a ((m + 1) / 2))).ok = true := by
        by_cases heven : ((m + 1) % 2 == 0) = true
        · simpa [heven] using hok
        · have hf : ((m + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
          exact (Ball48.mul_ok_left hok).1
      have hhalf_ok : (Ball48.powNat a ((m + 1) / 2)).ok = true := by
        unfold Ball48.sq at hsq_ok
        dsimp only at hsq_ok
        by_cases h1 : (Ball48.powNat a ((m + 1) / 2)).ok = true
        · exact h1
        · have hf : (Ball48.powNat a ((m + 1) / 2)).ok = false := Bool.eq_false_iff.mpr h1
          simp [hf] at hsq_ok
      have hhalf := ih ((m + 1) / 2) hlt hhalf_ok
      have hsq := Ball48.sq_sound hhalf hsq_ok
      by_cases heven : ((m + 1) % 2 == 0) = true
      · simp only [heven, ↓reduceIte] at hok ⊢
        have hmod : (m + 1) % 2 = 0 := beq_iff_eq.mp heven
        have hexp : x ^ ((m + 1) / 2) * x ^ ((m + 1) / 2) = x ^ (m + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rwa [hexp] at hsq
      · have hf : ((m + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hmod : (m + 1) % 2 = 1 := by
          have hne : (m + 1) % 2 ≠ 0 := by simpa using heven
          omega
        have hmul := Ball48.mul_sound hsq ha hok
        have hexp : x ^ ((m + 1) / 2) * x ^ ((m + 1) / 2) * x = x ^ (m + 1) := by
          rw [← pow_add, ← pow_succ]
          congr 1
          omega
        rwa [hexp] at hmul

theorem Ball48.powDyadic_sound (m k : Nat) {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hx_nn : 0 ≤ x) (hok : (Ball48.powDyadic a m k).ok = true) :
    (Ball48.powDyadic a m k).contains (x ^ ((m : ℝ) / (2 : ℝ) ^ k)) := by
  unfold Ball48.powDyadic at hok ⊢
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, Ball48.powNat] at hok ⊢
    simpa using Ball48.ofInt_sound 1 hok
  · have hiter_ok : (Ball48.sqrtIter k a).ok = true := by
      by_contra hnf
      have hfalse : (Ball48.sqrtIter k a).ok = false := Bool.eq_false_iff.mpr hnf
      have hprop : ∀ (n : Nat) (b : Ball48), b.ok = false → n ≠ 0 → (Ball48.powNat b n).ok = false := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ihn =>
          intro b hb hn0
          cases n with
          | zero => exact absurd rfl hn0
          | succ r =>
            unfold Ball48.powNat
            dsimp only
            by_cases heven : ((r + 1) % 2 == 0) = true
            · simp only [heven, ↓reduceIte]
              have hhalf_ne : (r + 1) / 2 ≠ 0 := by
                have : (r + 1) % 2 = 0 := beq_iff_eq.mp heven
                omega
              have hhalf_f := ihn ((r + 1) / 2) (Nat.div_lt_self (Nat.succ_pos r) (by omega)) b hb hhalf_ne
              unfold Ball48.sq
              simp [hhalf_f]
            · have hf : ((r + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              unfold Ball48.mul
              dsimp only
              split_ifs <;> simp [hb]
      rw [hprop m _ hfalse hm0] at hok
      simp at hok
    have hiter := (Ball48.sqrtIter_sound k ha hiter_ok).2
    have hpow := Ball48.powNat_sound m hiter hok
    have hexp : (x ^ ((1 : ℝ) / (2 : ℝ) ^ k)) ^ m = x ^ ((m : ℝ) / (2 : ℝ) ^ k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn]
      congr 1
      ring
    rwa [hexp] at hpow

/-! ### 2. `kroneckerAllNonneg` Soundness Theorems -/

private lemma kroneckerTopMask_go_shift (n acc : Nat) :
    kroneckerTopMask.go n acc = acc * 2 ^ (160 * n) + kroneckerTopMask.go n 0 := by
  induction n generalizing acc with
  | zero =>
    simp [kroneckerTopMask.go]
  | succ n ih =>
    unfold kroneckerTopMask.go
    rw [ih (Nat.add (Nat.shiftLeft acc 160) (Nat.shiftLeft 1 159))]
    rw [ih (Nat.add (Nat.shiftLeft 0 160) (Nat.shiftLeft 1 159))]
    change (acc <<< 160 + 1 <<< 159) * 2 ^ (160 * n) + kroneckerTopMask.go n 0 =
      acc * 2 ^ (160 * (n + 1)) + ((0 <<< 160 + 1 <<< 159) * 2 ^ (160 * n) + kroneckerTopMask.go n 0)
    simp only [Nat.shiftLeft_eq, zero_mul, zero_add]
    rw [add_mul, mul_assoc, ← pow_add]
    have hpow : 160 + 160 * n = 160 * (n + 1) := by omega
    rw [hpow, add_assoc]

private lemma kroneckerTopMask_go_lt (m : Nat) :
    kroneckerTopMask.go m 0 < 2 ^ (160 * m) := by
  induction m with
  | zero => simp [kroneckerTopMask.go]
  | succ m ihm =>
    unfold kroneckerTopMask.go
    rw [kroneckerTopMask_go_shift]
    change (0 <<< 160 + 1 <<< 159) * 2 ^ (160 * m) + kroneckerTopMask.go m 0 < 2 ^ (160 * (m + 1))
    simp only [Nat.shiftLeft_eq, zero_mul, zero_add, one_mul]
    have h1 : 2 ^ 159 * 2 ^ (160 * m) + kroneckerTopMask.go m 0 <
        2 ^ 159 * 2 ^ (160 * m) + 2 ^ (160 * m) := Nat.add_lt_add_left ihm _
    have h2 : 2 ^ 159 * 2 ^ (160 * m) + 2 ^ (160 * m) ≤ 2 ^ 160 * 2 ^ (160 * m) := by
      have : 2 ^ 159 + 1 ≤ 2 ^ 160 := by norm_num
      nlinarith
    have h3 : 2 ^ 160 * 2 ^ (160 * m) = 2 ^ (160 * (m + 1)) := by
      rw [← pow_add]; congr 1; omega
    omega

private lemma kroneckerTopMask_testBit (k i : Nat) (hi : i < k) :
    Nat.testBit (kroneckerTopMask k) (160 * i + 159) = true := by
  unfold kroneckerTopMask
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    unfold kroneckerTopMask.go
    rw [kroneckerTopMask_go_shift]
    change Nat.testBit ((0 <<< 160 + 1 <<< 159) * 2 ^ (160 * k) + kroneckerTopMask.go k 0)
        (160 * i + 159) = true
    simp only [Nat.shiftLeft_eq, zero_mul, zero_add, one_mul]
    have hmul : 2 ^ 159 * 2 ^ (160 * k) = 2 ^ (160 * k + 159) := by
      rw [← pow_add]; congr 1; omega
    rw [hmul]
    by_cases hlt : i < k
    · have hdiv_even : (2 ^ (160 * k + 159)) / 2 ^ (160 * i + 159) % 2 = 0 := by
        have : 2 ^ (160 * k + 159) = 2 ^ (160 * i + 159) * (2 * 2 ^ (160 * k - 160 * i - 1)) := by
          rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
        rw [this, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        omega
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hmod_add : (2 ^ (160 * k + 159) + kroneckerTopMask.go k 0) / 2 ^ (160 * i + 159) =
          2 ^ (160 * k + 159) / 2 ^ (160 * i + 159) + kroneckerTopMask.go k 0 / 2 ^ (160 * i + 159) :=
        Nat.add_div_of_dvd_right (Nat.pow_dvd_pow 2 (by omega))
      rw [hmod_add]
      have hih := ih i hlt
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hih
      rw [Nat.and_comm, Nat.and_one_is_mod] at hih ⊢
      simp only [bne_iff_ne, ne_eq] at hih ⊢
      omega
    · have hi_eq : i = k := by omega
      subst hi_eq
      have hlt_pow : kroneckerTopMask.go i 0 < 2 ^ (160 * i + 159) :=
        lt_of_lt_of_le (kroneckerTopMask_go_lt i) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (2 ^ (160 * i + 159) + kroneckerTopMask.go i 0) / 2 ^ (160 * i + 159) = 1 := by
        rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hlt_pow]
      rw [hdiv]
      rfl

theorem kroneckerAllNonneg_sound (packed k : Nat)
    (h : kroneckerAllNonneg packed k = true) :
    ∀ i < k, Nat.testBit packed (160 * i + 159) = true ∧
      2 ^ 159 ≤ (packed >>> (160 * i)) % 2 ^ 160 := by
  unfold kroneckerAllNonneg at h
  have hland : (packed &&& kroneckerTopMask k) = kroneckerTopMask k := by
    simpa using h
  intro i hi
  have hmask_bit : Nat.testBit (kroneckerTopMask k) (160 * i + 159) = true :=
    kroneckerTopMask_testBit k i hi
  have hpacked_bit : Nat.testBit packed (160 * i + 159) = true := by
    have hbit := congrArg (fun n => Nat.testBit n (160 * i + 159)) hland
    rw [Nat.testBit_and, hmask_bit, Bool.and_true] at hbit
    exact hbit
  refine ⟨hpacked_bit, ?_⟩
  set lane : Nat := (packed >>> (160 * i)) % 2 ^ 160
  have hlane_bit : Nat.testBit lane 159 = true := by
    dsimp only [lane]
    rw [Nat.testBit_mod_two_pow]
    simp only [show (159 < 160) by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    exact hpacked_bit
  by_contra hlt
  have hdiv0 : lane / 2 ^ 159 = 0 := Nat.div_eq_of_lt (by omega)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0] at hlane_bit
  simp at hlane_bit

/-- Signed-lane corollary: if `packed` encodes `k` signed integers `v : Fin k → Int` with
    `-2^159 ≤ v i < 2^159` via offset `2^159` in base `2^160`, then `kroneckerAllNonneg packed k`
    certifies `∀ i, 0 ≤ v i`. -/
theorem kroneckerAllNonneg_signed_sound {k : Nat} (v : Fin k → Int) (packed : Nat)
    (hbound : ∀ i : Fin k, -(2 ^ 159 : Int) ≤ v i ∧ v i < (2 ^ 159 : Int))
    (hpack : ∀ i : Fin k, (packed >>> (160 * i.val)) % 2 ^ 160 = (v i + 2 ^ 159).toNat)
    (h : kroneckerAllNonneg packed k = true) :
    ∀ i : Fin k, 0 ≤ v i := by
  intro i
  have hlane := (kroneckerAllNonneg_sound packed k h i.val i.isLt).2
  rw [hpack i] at hlane
  have hnn : 0 ≤ v i + 2 ^ 159 := by linarith [(hbound i).1]
  have hcast : ((v i + 2 ^ 159).toNat : Int) = v i + 2 ^ 159 := Int.toNat_of_nonneg hnn
  have hge : ((2 ^ 159 : Nat) : Int) ≤ ((v i + 2 ^ 159).toNat : Int) := by exact_mod_cast hlane
  rw [hcast] at hge
  push_cast at hge
  linarith

/-! ### 3. `verifySplitTree1D` Soundness Theorem -/

theorem verifySplitTree1D_sound
    (pred : Ball48 → Bool) (P : ℝ → Prop)
    (hpred : ∀ b : Ball48, pred b = true → ∀ x : ℝ, b.contains x → P x)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) (t : SplitTree1D)
    (ht : verifySplitTree1D pred loNum loDen hiNum hiDen t = true) :
    ∀ x : ℝ, (loNum : ℝ) / (loDen : ℝ) ≤ x → x ≤ (hiNum : ℝ) / (hiDen : ℝ) → P x := by
  induction t generalizing loNum loDen hiNum hiDen with
  | leaf =>
    unfold verifySplitTree1D at ht
    dsimp only at ht
    set bLo : Ball48 := Ball48.ofRat loNum loDen
    set bHi : Ball48 := Ball48.ofRat hiNum hiDen
    have hsplit : (bLo.ok = true ∧ bHi.ok = true ∧ bLo.mid ≤ bHi.mid) ∧
        pred { mid := (bLo.mid + bHi.mid) / 2,
               rad := (bHi.mid - bLo.mid + 1) / 2 + Nat.max bLo.rad bHi.rad,
               ok := true } = true := by
      split_ifs at ht with hbad
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, not_or, not_lt] at hbad
      refine ⟨⟨?_, ?_, hbad.2⟩, ht⟩
      · by_contra h; simp [h] at hbad
      · by_contra h; simp [h] at hbad
    have hcond := hsplit.1
    have hpred_true := hsplit.2
    have hLo := (Ball48.ofRat_sound loNum loDen hcond.1).2
    have hHi := (Ball48.ofRat_sound hiNum hiDen hcond.2.1).2
    rw [Ball48.contains_iff_scaled] at hLo hHi
    intro x hxlo hxhi
    apply hpred _ hpred_true x
    rw [Ball48.contains_iff_scaled]
    have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
    have hxloS : (loNum : ℝ) / (loDen : ℝ) * (S48 : ℝ) ≤ x * (S48 : ℝ) :=
      mul_le_mul_of_nonneg_right hxlo (le_of_lt hS)
    have hxhiS : x * (S48 : ℝ) ≤ (hiNum : ℝ) / (hiDen : ℝ) * (S48 : ℝ) :=
      mul_le_mul_of_nonneg_right hxhi (le_of_lt hS)
    have hmidrad := nat_mid_rad_bounds hcond.2.2
    have hmaxLo : (bLo.rad : ℝ) ≤ max (bLo.rad : ℝ) (bHi.rad : ℝ) := le_max_left _ _
    have hmaxHi : (bHi.rad : ℝ) ≤ max (bLo.rad : ℝ) (bHi.rad : ℝ) := le_max_right _ _
    refine ⟨rfl, ?_, ?_⟩
    · change (((bLo.mid + bHi.mid) / 2 : Nat) : ℝ) - (O48 : ℝ) -
          (((bHi.mid - bLo.mid + 1) / 2 + Nat.max bLo.rad bHi.rad : Nat) : ℝ) ≤ x * (S48 : ℝ)
      push_cast
      linarith [hmidrad.1, hmaxLo, hLo.2.1, hxloS]
    · change x * (S48 : ℝ) ≤
          (((bLo.mid + bHi.mid) / 2 : Nat) : ℝ) - (O48 : ℝ) +
          (((bHi.mid - bLo.mid + 1) / 2 + Nat.max bLo.rad bHi.rad : Nat) : ℝ)
      push_cast
      linarith [hmidrad.2, hmaxHi, hHi.2.2, hxhiS]
  | split mNum mDen l r ihl ihr =>
    unfold verifySplitTree1D at ht
    split_ifs at ht with hm0
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x hxlo hxhi
    by_cases hxm : x ≤ (mNum : ℝ) / (mDen : ℝ)
    · exact ihl loNum loDen mNum mDen hlr.1 x hxlo hxm
    · exact ihr mNum mDen hiNum hiDen hlr.2 x (le_of_not_ge hxm) hxhi

/-! ### 4. End-to-End Real-Valued Corollaries of `KernelCert` Self-Tests -/

/-- Bridges `cert_sqrt2_gt` to `1414213 / 1000000 < Real.sqrt 2` in `ℝ`. -/
theorem real_sqrt2_gt : (1414213 : ℝ) / 1000000 < Real.sqrt 2 := by
  have h2 : (Ball48.ofInt 2).contains (2 : ℝ) := by
    simpa using Ball48.ofInt_sound 2 (by decide +kernel)
  have hsqrt : (Ball48.sqrt (Ball48.ofInt 2)).contains (Real.sqrt 2) :=
    (Ball48.sqrt_sound h2 (by decide +kernel)).2
  have hrat : (Ball48.ofRat 1414213 1000000).contains ((1414213 : ℝ) / 1000000) := by
    simpa using (Ball48.ofRat_sound 1414213 1000000 (by decide +kernel)).2
  have hsub : (Ball48.sub (Ball48.sqrt (Ball48.ofInt 2)) (Ball48.ofRat 1414213 1000000)).contains
      (Real.sqrt 2 - (1414213 : ℝ) / 1000000) :=
    Ball48.sub_sound hsqrt hrat (by decide +kernel)
  have hpos := Ball48.isPos_sound cert_sqrt2_gt hsub
  linarith

private lemma Ball48.add_ok_left {a b : Ball48} (h : (Ball48.add a b).ok = true) : a.ok = true := by
  unfold Ball48.add at h
  dsimp only at h
  split_ifs at h
  exact (Bool.and_eq_true _ _).mp h |>.1

private lemma Ball48.sq_ok_arg {a : Ball48} (h : (Ball48.sq a).ok = true) : a.ok = true := by
  unfold Ball48.sq at h
  dsimp only at h
  by_cases ha : a.ok = true
  · exact ha
  · have hfalse : a.ok = false := Bool.eq_false_iff.mpr ha
    simp [hfalse] at h

/-- Bridges `cert_bsp_quadratic_pos` to `∀ x ∈ [0, 1], 0 < (x - 1/2)^2 + 1/100` in `ℝ`. -/
theorem real_bsp_quadratic_pos :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < (x - 1 / 2) * (x - 1 / 2) + 1 / 100 := by
  have hmain := verifySplitTree1D_sound
    (fun x =>
      let d := Ball48.sub x (Ball48.ofRat 1 2)
      (Ball48.add (Ball48.sq d) (Ball48.ofRat 1 100)).isPos)
    (fun x => 0 < (x - 1 / 2) * (x - 1 / 2) + 1 / 100)
    (by
      intro b hb x hbx
      have hhalf : (Ball48.ofRat 1 2).contains ((1 : ℝ) / 2) := by
        simpa using (Ball48.ofRat_sound 1 2 (by decide +kernel)).2
      have hcent : (Ball48.ofRat 1 100).contains ((1 : ℝ) / 100) := by
        simpa using (Ball48.ofRat_sound 1 100 (by decide +kernel)).2
      have hadd_ok : (Ball48.add (Ball48.sq (Ball48.sub b (Ball48.ofRat 1 2)))
          (Ball48.ofRat 1 100)).ok = true := by
        unfold Ball48.isPos at hb
        exact (Bool.and_eq_true _ _).mp hb |>.1
      have hsq_ok := Ball48.add_ok_left hadd_ok
      have hsub_ok := Ball48.sq_ok_arg hsq_ok
      have hd := Ball48.sub_sound hbx hhalf hsub_ok
      have hsq := Ball48.sq_sound hd hsq_ok
      have hsum := Ball48.add_sound hsq hcent hadd_ok
      exact Ball48.isPos_sound hb hsum)
    0 1 1 1
    (SplitTree1D.split 1 2 SplitTree1D.leaf SplitTree1D.leaf)
    cert_bsp_quadratic_pos
  intro x h0 h1
  exact hmain x (by simpa using h0) (by simpa using h1)

/-! ### 5. Public `.ok` Propagation Helpers & Extended `Ball48` Operations -/

lemma Ball48.ok_of_isPos {a : Ball48} (h : a.isPos = true) : a.ok = true := by
  unfold Ball48.isPos at h
  exact (Bool.and_eq_true _ _).mp h |>.1

lemma Ball48.ok_of_isNonneg {a : Ball48} (h : a.isNonneg = true) : a.ok = true := by
  unfold Ball48.isNonneg at h
  exact (Bool.and_eq_true _ _).mp h |>.1

lemma Ball48.ok_of_add {a b : Ball48} (h : (Ball48.add a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  unfold Ball48.add at h
  dsimp only at h
  split_ifs at h
  exact (Bool.and_eq_true _ _).mp h

lemma Ball48.ok_of_neg {a : Ball48} (h : (Ball48.neg a).ok = true) : a.ok = true := by
  unfold Ball48.neg at h
  dsimp only at h
  split_ifs at h
  exact h

lemma Ball48.ok_of_sub {a b : Ball48} (h : (Ball48.sub a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  unfold Ball48.sub at h
  have ⟨ha, hnb⟩ := Ball48.ok_of_add h
  exact ⟨ha, Ball48.ok_of_neg hnb⟩

lemma Ball48.ok_of_mul {a b : Ball48} (h : (Ball48.mul a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  unfold Ball48.mul at h
  dsimp only at h
  split_ifs at h <;> exact (Bool.and_eq_true _ _).mp h

lemma Ball48.ok_of_sq {a : Ball48} (h : (Ball48.sq a).ok = true) : a.ok = true := by
  unfold Ball48.sq at h
  dsimp only at h
  by_cases ha : a.ok = true
  · exact ha
  · have hf : a.ok = false := Bool.eq_false_iff.mpr ha
    simp [hf] at h

lemma Ball48.ok_of_sqrt {a : Ball48} (h : (Ball48.sqrt a).ok = true) : a.ok = true :=
  Ball48.sqrt_ok_arg h

lemma Ball48.ok_of_sqrtIter : ∀ (k : Nat) {a : Ball48}, (Ball48.sqrtIter k a).ok = true → a.ok = true
  | 0, _, h => h
  | k + 1, _a, h => Ball48.ok_of_sqrt (Ball48.ok_of_sqrtIter k h)

lemma Ball48.ok_of_powNat_false :
    ∀ (n : Nat) (b : Ball48), b.ok = false → n ≠ 0 → (Ball48.powNat b n).ok = false := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro b hb hn0
    cases n with
    | zero => exact absurd rfl hn0
    | succ r =>
      unfold Ball48.powNat
      dsimp only
      by_cases heven : ((r + 1) % 2 == 0) = true
      · simp only [heven, ↓reduceIte]
        have hhalf_ne : (r + 1) / 2 ≠ 0 := by
          have : (r + 1) % 2 = 0 := beq_iff_eq.mp heven
          omega
        have hhalf_f := ihn ((r + 1) / 2) (Nat.div_lt_self (Nat.succ_pos r) (by omega)) b hb hhalf_ne
        unfold Ball48.sq
        simp [hhalf_f]
      · have hf : ((r + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        unfold Ball48.mul
        dsimp only
        split_ifs <;> simp [hb]

lemma Ball48.ok_of_powNat {n : Nat} {b : Ball48} (hn : n ≠ 0)
    (h : (Ball48.powNat b n).ok = true) : b.ok = true := by
  by_contra hnf
  have hf : b.ok = false := Bool.eq_false_iff.mpr hnf
  rw [Ball48.ok_of_powNat_false n b hf hn] at h
  simp at h

lemma Ball48.ok_of_powDyadic {m k : Nat} {a : Ball48} (hm : m ≠ 0)
    (h : (Ball48.powDyadic a m k).ok = true) : a.ok = true := by
  unfold Ball48.powDyadic at h
  have hiter : (Ball48.sqrtIter k a).ok = true := by
    by_contra hnf
    have hf : (Ball48.sqrtIter k a).ok = false := Bool.eq_false_iff.mpr hnf
    rw [Ball48.ok_of_powNat_false m _ hf hm] at h
    simp at h
  exact Ball48.ok_of_sqrtIter k hiter

/-- Generic *a posteriori* `sqrt` soundness parameterized by arbitrary integer sqrt guesses `sLo`, `sHi`. -/
theorem Ball48.sqrt_aposteriori_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hcond : a.ok = true ∧ O48 + a.rad ≤ a.mid) (sLo sHi : Nat) :
    let xScaled := Nat.sub a.mid O48
    let loScaled := Nat.sub xScaled a.rad
    let hiScaled := Nat.add xScaled a.rad
    let loN := Nat.mul loScaled S48
    let hiN := Nat.mul hiScaled S48
    let loOut := if Nat.mul sLo sLo <= loN then sLo else Nat.div loN sLo
    let hiOut := if hiN <= Nat.mul sHi sHi then sHi else if sHi == 0 then Nat.add hiN 1 else Nat.add (Nat.div hiN sHi) 1
    let midOut := Nat.div (Nat.add loOut hiOut) 2
    let radOut := Nat.div (Nat.add (Nat.sub hiOut loOut) 1) 2
    0 ≤ x ∧ ({ mid := Nat.add O48 midOut, rad := radOut, ok := true } : Ball48).contains (Real.sqrt x) := by
  rw [Ball48.contains_iff_scaled] at ha
  have hrad_le_mid : a.rad ≤ a.mid - O48 := by omega
  have hO_le_mid : O48 ≤ a.mid := by omega
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
  have hx_nonneg : 0 ≤ x := by
    have hmid_ge : (0 : ℝ) ≤ (a.mid : ℝ) - (O48 : ℝ) - (a.rad : ℝ) := by
      have : ((O48 + a.rad : Nat) : ℝ) ≤ (a.mid : ℝ) := by exact_mod_cast hcond.2
      push_cast at this
      linarith
    have hxS : 0 ≤ x * (S48 : ℝ) := le_trans hmid_ge ha.2.1
    exact nonneg_of_mul_nonneg_left hxS hS
  refine ⟨hx_nonneg, ?_⟩
  rw [Ball48.contains_iff_scaled]
  dsimp only
  set xScaled : Nat := a.mid - O48
  set loScaled : Nat := xScaled - a.rad
  set hiScaled : Nat := xScaled + a.rad
  set loN : Nat := loScaled * S48
  set hiN : Nat := hiScaled * S48
  set loOut : Nat := if sLo * sLo ≤ loN then sLo else loN / sLo
  set hiOut : Nat :=
    if hiN ≤ sHi * sHi then sHi
    else if (sHi == 0) then hiN + 1
    else hiN / sHi + 1
  have hlo_sq : loOut * loOut ≤ loN := loOut_sq_le loN sLo
  have hhi_sq : hiN ≤ hiOut * hiOut := le_hiOut_sq hiN sHi
  have hlo_le_hiN : loN ≤ hiN := Nat.mul_le_mul_right S48 (by omega)
  have hlo_le_hi : loOut ≤ hiOut := by
    have hsq : loOut * loOut ≤ hiOut * hiOut := le_trans hlo_sq (le_trans hlo_le_hiN hhi_sq)
    by_contra hlt
    have hgt : hiOut < loOut := Nat.lt_of_not_le hlt
    have : hiOut * hiOut < loOut * loOut := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega
  have hloN_le_x : (loN : ℝ) ≤ x * (S48 : ℝ) * (S48 : ℝ) := by
    have hlo_eq : (loScaled : ℝ) = (a.mid : ℝ) - (O48 : ℝ) - (a.rad : ℝ) := by
      dsimp only [loScaled, xScaled]
      rw [Nat.cast_sub hrad_le_mid, Nat.cast_sub hO_le_mid]
    have h1 : (loScaled : ℝ) ≤ x * (S48 : ℝ) := by rw [hlo_eq]; exact ha.2.1
    have h2 : (loN : ℝ) = (loScaled : ℝ) * (S48 : ℝ) := by simp [loN]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
  have hx_le_hiN : x * (S48 : ℝ) * (S48 : ℝ) ≤ (hiN : ℝ) := by
    have hhi_eq : (hiScaled : ℝ) = (a.mid : ℝ) - (O48 : ℝ) + (a.rad : ℝ) := by
      dsimp only [hiScaled, xScaled]
      rw [Nat.cast_add, Nat.cast_sub hO_le_mid]
    have h1 : x * (S48 : ℝ) ≤ (hiScaled : ℝ) := by rw [hhi_eq]; exact ha.2.2
    have h2 : (hiN : ℝ) = (hiScaled : ℝ) * (S48 : ℝ) := by simp [hiN]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
  have hsqrt_sq : (Real.sqrt x * (S48 : ℝ)) * (Real.sqrt x * (S48 : ℝ)) =
      x * (S48 : ℝ) * (S48 : ℝ) := by
    calc (Real.sqrt x * (S48 : ℝ)) * (Real.sqrt x * (S48 : ℝ))
        = (Real.sqrt x * Real.sqrt x) * ((S48 : ℝ) * (S48 : ℝ)) := by ring
      _ = x * ((S48 : ℝ) * (S48 : ℝ)) := by rw [Real.mul_self_sqrt hx_nonneg]
      _ = x * (S48 : ℝ) * (S48 : ℝ) := by ring
  have hloOut_le : (loOut : ℝ) ≤ Real.sqrt x * (S48 : ℝ) := by
    have hsq_r : (loOut : ℝ) ^ 2 ≤ (Real.sqrt x * (S48 : ℝ)) ^ 2 := by
      rw [pow_two, pow_two, hsqrt_sq]
      have hlo_sq_r : (loOut : ℝ) * (loOut : ℝ) ≤ (loN : ℝ) := by exact_mod_cast hlo_sq
      exact le_trans hlo_sq_r hloN_le_x
    have hnn : 0 ≤ Real.sqrt x * (S48 : ℝ) := mul_nonneg (Real.sqrt_nonneg x) (le_of_lt hS)
    exact (sq_le_sq₀ (Nat.cast_nonneg _) hnn).mp hsq_r
  have hhiOut_ge : Real.sqrt x * (S48 : ℝ) ≤ (hiOut : ℝ) := by
    have hsq_r : (Real.sqrt x * (S48 : ℝ)) ^ 2 ≤ (hiOut : ℝ) ^ 2 := by
      rw [pow_two, pow_two, hsqrt_sq]
      have hhi_sq_r : (hiN : ℝ) ≤ (hiOut : ℝ) * (hiOut : ℝ) := by exact_mod_cast hhi_sq
      exact le_trans hx_le_hiN hhi_sq_r
    have hnn : 0 ≤ Real.sqrt x * (S48 : ℝ) := mul_nonneg (Real.sqrt_nonneg x) (le_of_lt hS)
    exact (sq_le_sq₀ hnn (Nat.cast_nonneg _)).mp hsq_r
  have hmidrad := nat_mid_rad_bounds hlo_le_hi
  refine ⟨rfl, ?_, ?_⟩
  · change ((O48 + (loOut + hiOut) / 2 : Nat) : ℝ) - (O48 : ℝ) - (((hiOut - loOut + 1) / 2 : Nat) : ℝ) ≤
        Real.sqrt x * (S48 : ℝ)
    push_cast
    linarith [hmidrad.1, hloOut_le]
  · change Real.sqrt x * (S48 : ℝ) ≤
        ((O48 + (loOut + hiOut) / 2 : Nat) : ℝ) - (O48 : ℝ) + (((hiOut - loOut + 1) / 2 : Nat) : ℝ)
    push_cast
    linarith [hmidrad.2, hhiOut_ge]

def S48Sq : Nat := Nat.mul S48 S48

def Ball48.center (b : Ball48) : Ball48 := { mid := b.mid, rad := 0, ok := b.ok }
def Ball48.radNonneg (r : Nat) : Ball48 := { mid := Nat.add O48 r, rad := 0, ok := true }

noncomputable def Ball48.centerVal (b : Ball48) : ℝ := ((b.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
noncomputable def Ball48.radVal (b : Ball48) : ℝ := (b.rad : ℝ) / (S48 : ℝ)

lemma Ball48.center_contains {b : Ball48} (hok : b.ok = true) :
    b.center.contains b.centerVal := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨hok, ?_, ?_⟩
  · simp [Ball48.center, Ball48.centerVal, div_mul_cancel₀ _ s48_ne_zero]
  · simp [Ball48.center, Ball48.centerVal, div_mul_cancel₀ _ s48_ne_zero]

lemma Ball48.contains_center_dist {b : Ball48} {x : ℝ} (hb : b.contains x) :
    |x - b.centerVal| ≤ b.radVal := by
  rw [Ball48.contains_iff_abs] at hb
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
  have hEq : x - b.centerVal = (x * (S48 : ℝ) - ((b.mid : ℝ) - (O48 : ℝ))) / (S48 : ℝ) := by
    unfold Ball48.centerVal
    field_simp [s48_ne_zero]
  rw [hEq, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right hb.2 (le_of_lt hS)

lemma Ball48.radNonneg_contains (r : Nat) :
    (Ball48.radNonneg r).contains ((r : ℝ) / (S48 : ℝ)) := by
  rw [Ball48.contains_iff_scaled]
  refine ⟨rfl, ?_, ?_⟩
  · simp [Ball48.radNonneg, div_mul_cancel₀ _ s48_ne_zero]
  · simp [Ball48.radNonneg, div_mul_cancel₀ _ s48_ne_zero]

/-- Exact interval enclosure `[loNum/loDen, hiNum/hiDen]` as a `Ball48`. -/
private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl

def Ball48.ofInterval (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) : Ball48 :=
  let bLo := Ball48.ofRat loNum loDen
  let bHi := Ball48.ofRat hiNum hiDen
  if !(Bool.and bLo.ok bHi.ok) || bLo.mid > bHi.mid then
    { mid := 0, rad := 0, ok := false }
  else
    let mid := Nat.div (Nat.add bLo.mid bHi.mid) 2
    let halfSpan := Nat.add (Nat.div (Nat.add (Nat.sub bHi.mid bLo.mid) 1) 2)
                            (Nat.max bLo.rad bHi.rad)
    { mid := mid, rad := halfSpan, ok := true }

theorem Ball48.ofInterval_sound_endpoints (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (hok : (Ball48.ofInterval loNum loDen hiNum hiDen).ok = true) :
    loDen ≠ 0 ∧ hiDen ≠ 0 ∧
      ∀ x : ℝ, (loNum : ℝ) / (loDen : ℝ) ≤ x → x ≤ (hiNum : ℝ) / (hiDen : ℝ) →
        (Ball48.ofInterval loNum loDen hiNum hiDen).contains x := by
  unfold Ball48.ofInterval at hok ⊢
  dsimp only at hok ⊢
  set bLo : Ball48 := Ball48.ofRat loNum loDen
  set bHi : Ball48 := Ball48.ofRat hiNum hiDen
  split_ifs at hok with hbad'
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, not_or, not_lt] at hbad'
  have hLoOk : bLo.ok = true := by by_contra h; simp [h] at hbad'
  have hHiOk : bHi.ok = true := by by_contra h; simp [h] at hbad'
  have hMidLe : bLo.mid ≤ bHi.mid := hbad'.2
  have hLo := Ball48.ofRat_sound loNum loDen hLoOk
  have hHi := Ball48.ofRat_sound hiNum hiDen hHiOk
  refine ⟨hLo.1, hHi.1, ?_⟩
  have hLoS := (Ball48.contains_iff_scaled bLo _).mp hLo.2
  have hHiS := (Ball48.contains_iff_scaled bHi _).mp hHi.2
  intro x hxlo hxhi
  rw [Ball48.contains_iff_scaled]
  split_ifs with hbad''
  · simp [hLoOk, hHiOk, Nat.not_lt.mpr hMidLe] at hbad''
  · have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
    have hxloS : (loNum : ℝ) / (loDen : ℝ) * (S48 : ℝ) ≤ x * (S48 : ℝ) :=
      mul_le_mul_of_nonneg_right hxlo (le_of_lt hS)
    have hxhiS : x * (S48 : ℝ) ≤ (hiNum : ℝ) / (hiDen : ℝ) * (S48 : ℝ) :=
      mul_le_mul_of_nonneg_right hxhi (le_of_lt hS)
    have hmidrad := nat_mid_rad_bounds hMidLe
    have hmaxLo : (bLo.rad : ℝ) ≤ max (bLo.rad : ℝ) (bHi.rad : ℝ) := le_max_left _ _
    have hmaxHi : (bHi.rad : ℝ) ≤ max (bLo.rad : ℝ) (bHi.rad : ℝ) := le_max_right _ _
    refine ⟨rfl, ?_, ?_⟩
    · change (((bLo.mid + bHi.mid) / 2 : Nat) : ℝ) - (O48 : ℝ) -
          (((bHi.mid - bLo.mid + 1) / 2 + Nat.max bLo.rad bHi.rad : Nat) : ℝ) ≤ x * (S48 : ℝ)
      push_cast
      linarith [hmidrad.1, hmaxLo, hLoS.2.1, hxloS]
    · change x * (S48 : ℝ) ≤
          (((bLo.mid + bHi.mid) / 2 : Nat) : ℝ) - (O48 : ℝ) +
          (((bHi.mid - bLo.mid + 1) / 2 + Nat.max bLo.rad bHi.rad : Nat) : ℝ)
      push_cast
      linarith [hmidrad.2, hmaxHi, hHiS.2.2, hxhiS]

theorem Ball48.ofInterval_sound {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    {x : ℝ} (hok : (Ball48.ofInterval loNum loDen hiNum hiDen).ok = true)
    (hxlo : (loNum : ℝ) / (loDen : ℝ) ≤ x) (hxhi : x ≤ (hiNum : ℝ) / (hiDen : ℝ)) :
    (Ball48.ofInterval loNum loDen hiNum hiDen).contains x :=
  (Ball48.ofInterval_sound_endpoints loNum loDen hiNum hiDen hok).2.2 x hxlo hxhi

private lemma nat_sub_rad_le {b : Ball48} {x : ℝ}
    (hb : b.contains x) (hnn : b.rad ≤ b.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ)) :
    ((Nat.sub b.mid b.rad : Nat) : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
  rw [Ball48.contains_iff_scaled] at hb
  rcases hnn with hle | hge
  · rw [nat_sub_eq, Nat.cast_sub hle]
    linarith [hb.2.1]
  · by_cases hle : b.rad ≤ b.mid
    · rw [nat_sub_eq, Nat.cast_sub hle]
      linarith [hb.2.1]
    · have hsub : Nat.sub b.mid b.rad = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le hle))
      rw [hsub, Nat.cast_zero]
      exact hge

def Ball48.min (a b : Ball48) : Ball48 :=
  if !(Bool.and a.ok b.ok) then { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.min (Nat.sub a.mid a.rad) (Nat.sub b.mid b.rad)
    let hi := Nat.min (Nat.add a.mid a.rad) (Nat.add b.mid b.rad)
    if lo > hi then { mid := 0, rad := 0, ok := false }
    else
      { mid := Nat.div (Nat.add lo hi) 2
       , rad := Nat.div (Nat.add (Nat.sub hi lo) 1) 2
       , ok := true }

lemma Ball48.ok_of_min {a b : Ball48} (h : (Ball48.min a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  unfold Ball48.min at h
  dsimp only at h
  split_ifs at h with hbad
  exact by simpa using hbad

theorem Ball48.min_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hyb : b.rad ≤ b.mid ∨ 0 ≤ y * (S48 : ℝ) + (O48 : ℝ))
    (hok : (Ball48.min a b).ok = true) :
    (Ball48.min a b).contains (Min.min x y) := by
  have haLo := nat_sub_rad_le ha hxa
  have hbLo := nat_sub_rad_le hb hyb
  rw [Ball48.contains_iff_scaled] at ha hb ⊢
  unfold Ball48.min at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with hbad hgt
  have hle : Nat.min (a.mid - a.rad) (b.mid - b.rad) ≤ Nat.min (a.mid + a.rad) (b.mid + b.rad) :=
    Nat.le_of_not_lt hgt
  have hmidrad := nat_mid_rad_bounds hle
  have hS : (0 : ℝ) ≤ (S48 : ℝ) := le_of_lt s48_pos
  have hmin_lo : ((Nat.min (a.mid - a.rad) (b.mid - b.rad) : Nat) : ℝ) ≤
      Min.min x y * (S48 : ℝ) + (O48 : ℝ) := by
    rw [Nat.cast_min, min_mul_of_nonneg _ _ hS, min_add]
    exact min_le_min haLo hbLo
  have hmin_hi : Min.min x y * (S48 : ℝ) + (O48 : ℝ) ≤
      ((Nat.min (a.mid + a.rad) (b.mid + b.rad) : Nat) : ℝ) := by
    rw [Nat.cast_min, min_mul_of_nonneg _ _ hS, min_add]
    push_cast
    exact min_le_min (by linarith [ha.2.2]) (by linarith [hb.2.2])
  refine ⟨rfl, ?_, ?_⟩
  · change (((Nat.min (a.mid - a.rad) (b.mid - b.rad) + Nat.min (a.mid + a.rad) (b.mid + b.rad)) / 2 : Nat) : ℝ) -
        (O48 : ℝ) -
        (((Nat.min (a.mid + a.rad) (b.mid + b.rad) - Nat.min (a.mid - a.rad) (b.mid - b.rad) + 1) / 2 : Nat) : ℝ) ≤
        Min.min x y * (S48 : ℝ)
    linarith [hmidrad.1, hmin_lo]
  · change Min.min x y * (S48 : ℝ) ≤
        (((Nat.min (a.mid - a.rad) (b.mid - b.rad) + Nat.min (a.mid + a.rad) (b.mid + b.rad)) / 2 : Nat) : ℝ) -
        (O48 : ℝ) +
        (((Nat.min (a.mid + a.rad) (b.mid + b.rad) - Nat.min (a.mid - a.rad) (b.mid - b.rad) + 1) / 2 : Nat) : ℝ)
    linarith [hmidrad.2, hmin_hi]

def Ball48.max (a b : Ball48) : Ball48 :=
  if !(Bool.and a.ok b.ok) then { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.max (Nat.sub a.mid a.rad) (Nat.sub b.mid b.rad)
    let hi := Nat.max (Nat.add a.mid a.rad) (Nat.add b.mid b.rad)
    if lo > hi then { mid := 0, rad := 0, ok := false }
    else
      { mid := Nat.div (Nat.add lo hi) 2
       , rad := Nat.div (Nat.add (Nat.sub hi lo) 1) 2
       , ok := true }

lemma Ball48.ok_of_max {a b : Ball48} (h : (Ball48.max a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  unfold Ball48.max at h
  dsimp only at h
  split_ifs at h with hbad
  exact by simpa using hbad

theorem Ball48.max_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hyb : b.rad ≤ b.mid ∨ 0 ≤ y * (S48 : ℝ) + (O48 : ℝ))
    (hok : (Ball48.max a b).ok = true) :
    (Ball48.max a b).contains (Max.max x y) := by
  have haLo := nat_sub_rad_le ha hxa
  have hbLo := nat_sub_rad_le hb hyb
  rw [Ball48.contains_iff_scaled] at ha hb ⊢
  unfold Ball48.max at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with hbad hgt
  have hle : Nat.max (a.mid - a.rad) (b.mid - b.rad) ≤ Nat.max (a.mid + a.rad) (b.mid + b.rad) :=
    Nat.le_of_not_lt hgt
  have hmidrad := nat_mid_rad_bounds hle
  have hS : (0 : ℝ) ≤ (S48 : ℝ) := le_of_lt s48_pos
  have hmax_lo : ((Nat.max (a.mid - a.rad) (b.mid - b.rad) : Nat) : ℝ) ≤
      Max.max x y * (S48 : ℝ) + (O48 : ℝ) := by
    rw [Nat.cast_max, max_mul_of_nonneg _ _ hS, max_add]
    exact max_le_max haLo hbLo
  have hmax_hi : Max.max x y * (S48 : ℝ) + (O48 : ℝ) ≤
      ((Nat.max (a.mid + a.rad) (b.mid + b.rad) : Nat) : ℝ) := by
    rw [Nat.cast_max, max_mul_of_nonneg _ _ hS, max_add]
    push_cast
    exact max_le_max (by linarith [ha.2.2]) (by linarith [hb.2.2])
  refine ⟨rfl, ?_, ?_⟩
  · change (((Nat.max (a.mid - a.rad) (b.mid - b.rad) + Nat.max (a.mid + a.rad) (b.mid + b.rad)) / 2 : Nat) : ℝ) -
        (O48 : ℝ) -
        (((Nat.max (a.mid + a.rad) (b.mid + b.rad) - Nat.max (a.mid - a.rad) (b.mid - b.rad) + 1) / 2 : Nat) : ℝ) ≤
        Max.max x y * (S48 : ℝ)
    linarith [hmidrad.1, hmax_lo]
  · change Max.max x y * (S48 : ℝ) ≤
        (((Nat.max (a.mid - a.rad) (b.mid - b.rad) + Nat.max (a.mid + a.rad) (b.mid + b.rad)) / 2 : Nat) : ℝ) -
        (O48 : ℝ) +
        (((Nat.max (a.mid + a.rad) (b.mid + b.rad) - Nat.max (a.mid - a.rad) (b.mid - b.rad) + 1) / 2 : Nat) : ℝ)
    linarith [hmidrad.2, hmax_hi]

def Ball48.abs (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else
    let aLo := Nat.sub a.mid a.rad
    let aHi := Nat.add a.mid a.rad
    if aLo >= O48 then a
    else if aHi <= O48 then Ball48.neg a
    else
      let hiAbs := Nat.max (Nat.sub O48 aLo) (Nat.sub aHi O48)
      { mid := Nat.add O48 (Nat.div hiAbs 2)
       , rad := Nat.div (Nat.add hiAbs 1) 2
       , ok := true }

lemma Ball48.ok_of_abs {a : Ball48} (h : (Ball48.abs a).ok = true) : a.ok = true := by
  unfold Ball48.abs at h
  dsimp only at h
  split_ifs at h with hbad hlo hhi
  · exact h
  · exact Ball48.ok_of_neg h
  · exact by simpa using hbad

theorem Ball48.abs_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x)
    (hxa : a.rad ≤ a.mid ∨ 0 ≤ x * (S48 : ℝ) + (O48 : ℝ))
    (hok : (Ball48.abs a).ok = true) :
    (Ball48.abs a).contains |x| := by
  have haLo := nat_sub_rad_le ha hxa
  have haS := (Ball48.contains_iff_scaled a x).mp ha
  unfold Ball48.abs at hok ⊢
  dsimp only at hok ⊢
  by_cases haok : (!a.ok) = true
  · simp [haok] at hok
  · simp only [haok, ↓reduceIte] at hok ⊢
    by_cases hlo : Nat.sub a.mid a.rad ≥ O48
    · simp only [hlo, ↓reduceIte] at hok ⊢
      have hO : (O48 : ℝ) ≤ ((Nat.sub a.mid a.rad : Nat) : ℝ) := by exact_mod_cast hlo
      have hxS : 0 ≤ x * (S48 : ℝ) := by linarith
      have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_left hxS s48_pos
      rw [abs_of_nonneg hx0]
      exact ha
    · simp only [hlo, ↓reduceIte] at hok ⊢
      by_cases hhi : Nat.add a.mid a.rad ≤ O48
      · simp only [hhi, ↓reduceIte] at hok ⊢
        have hO : (a.mid : ℝ) + (a.rad : ℝ) ≤ (O48 : ℝ) := by
          change a.mid + a.rad ≤ O48 at hhi
          exact_mod_cast hhi
        have hxS : x * (S48 : ℝ) ≤ 0 := by linarith [haS.2.2]
        have hx0 : x ≤ 0 := nonpos_of_mul_nonpos_left hxS s48_pos
        rw [abs_of_nonpos hx0]
        exact Ball48.neg_sound ha hok
      · simp only [hhi, ↓reduceIte] at hok ⊢
        rw [Ball48.contains_iff_scaled]
        set aLo := Nat.sub a.mid a.rad
        set aHi := Nat.add a.mid a.rad
        set hiAbs := Nat.max (Nat.sub O48 aLo) (Nat.sub aHi O48)
        have haLo_lt : aLo < O48 := Nat.lt_of_not_le hlo
        have haHi_gt : O48 < aHi := Nat.lt_of_not_le hhi
        have hleft : -(x * (S48 : ℝ)) ≤ ((Nat.sub O48 aLo : Nat) : ℝ) := by
          rw [nat_sub_eq, Nat.cast_sub (le_of_lt haLo_lt)]
          linarith
        have hright : x * (S48 : ℝ) ≤ ((Nat.sub aHi O48 : Nat) : ℝ) := by
          rw [nat_sub_eq, Nat.cast_sub (le_of_lt haHi_gt)]
          have haHi_eq : (aHi : ℝ) = (a.mid : ℝ) + (a.rad : ℝ) := by
            change ((a.mid + a.rad : Nat) : ℝ) = _
            push_cast; rfl
          rw [haHi_eq]
          linarith [haS.2.2]
        have habs_le : |x| * (S48 : ℝ) ≤ (hiAbs : ℝ) := by
          rw [← abs_of_pos s48_pos, ← abs_mul, abs_le]
          have h1 : (Nat.sub O48 aLo : ℝ) ≤ (hiAbs : ℝ) := by
            exact_mod_cast Nat.le_max_left (O48 - aLo) (aHi - O48)
          have h2 : (Nat.sub aHi O48 : ℝ) ≤ (hiAbs : ℝ) := by
            exact_mod_cast Nat.le_max_right (O48 - aLo) (aHi - O48)
          exact ⟨by linarith, by linarith⟩
        have hmidrad := nat_mid_rad_bounds (Nat.zero_le hiAbs)
        have h0_le : 0 ≤ |x| * (S48 : ℝ) := mul_nonneg (abs_nonneg x) (le_of_lt s48_pos)
        refine ⟨rfl, ?_, ?_⟩
        · change ((O48 + hiAbs / 2 : Nat) : ℝ) - (O48 : ℝ) - (((hiAbs + 1) / 2 : Nat) : ℝ) ≤
              |x| * (S48 : ℝ)
          push_cast
          simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_zero] at hmidrad
          linarith [hmidrad.1, h0_le]
        · change |x| * (S48 : ℝ) ≤
              ((O48 + hiAbs / 2 : Nat) : ℝ) - (O48 : ℝ) + (((hiAbs + 1) / 2 : Nat) : ℝ)
          push_cast
          simp only [Nat.zero_add, Nat.sub_zero] at hmidrad
          linarith [hmidrad.2, habs_le]

def Ball48.sqrtUb (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else
    let hi := Nat.max O48 (Nat.add a.mid a.rad)
    if hi == O48 then Ball48.ofInt 0
    else Ball48.sqrt { mid := hi, rad := 0, ok := true }

lemma Ball48.ok_of_sqrtUb {a : Ball48} (h : (Ball48.sqrtUb a).ok = true) : a.ok = true := by
  unfold Ball48.sqrtUb at h
  dsimp only at h
  split_ifs at h with hbad
  all_goals exact by simpa using hbad

theorem Ball48.sqrtUb_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (Ball48.sqrtUb a).ok = true) :
    ∃ u : ℝ, 0 ≤ u ∧ x ≤ u ∧ Real.sqrt x ≤ Real.sqrt u ∧ (Ball48.sqrtUb a).contains (Real.sqrt u) := by
  have haS := (Ball48.contains_iff_scaled a x).mp ha
  unfold Ball48.sqrtUb at hok ⊢
  dsimp only at hok ⊢
  by_cases haok : (!a.ok) = true
  · simp [haok] at hok
  · simp only [haok, ↓reduceIte] at hok ⊢
    set hi : Nat := Nat.max O48 (Nat.add a.mid a.rad)
    set u : ℝ := ((hi : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
    have hO_le_hi : O48 ≤ hi := Nat.le_max_left O48 (Nat.add a.mid a.rad)
    have ha_le_hi : a.mid + a.rad ≤ hi := Nat.le_max_right O48 (a.mid + a.rad)
    have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
    have hu0 : 0 ≤ u := by
      apply div_nonneg _ (le_of_lt hS)
      have : (O48 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hO_le_hi
      linarith
    have hxu : x ≤ u := by
      rw [le_div_iff₀ hS]
      have : ((a.mid + a.rad : Nat) : ℝ) ≤ (hi : ℝ) := by exact_mod_cast ha_le_hi
      push_cast at this
      linarith [haS.2.2]
    have hsqrt_le : Real.sqrt x ≤ Real.sqrt u := Real.sqrt_le_sqrt hxu
    refine ⟨u, hu0, hxu, hsqrt_le, ?_⟩
    by_cases hhi : (hi == O48) = true
    · simp only [hhi, ↓reduceIte] at hok ⊢
      have hhi_eq : hi = O48 := beq_iff_eq.mp hhi
      have hu0' : u = 0 := by simp [u, hhi_eq]
      rw [hu0', Real.sqrt_zero]
      simpa using Ball48.ofInt_sound 0 (by decide +kernel)
    · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hhi_cont : ({ mid := hi, rad := 0, ok := true } : Ball48).contains u := by
        rw [Ball48.contains_iff_scaled]
        refine ⟨rfl, ?_, ?_⟩
        · simp [u, div_mul_cancel₀ _ s48_ne_zero]
        · simp [u, div_mul_cancel₀ _ s48_ne_zero]
      exact (Ball48.sqrt_sound hhi_cont hok).2

theorem Ball48.sqrtUb_le_upper {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (Ball48.sqrtUb a).ok = true) :
    Real.sqrt x ≤ (((Ball48.sqrtUb a).mid : ℝ) - (O48 : ℝ) + ((Ball48.sqrtUb a).rad : ℝ)) / (S48 : ℝ) := by
  obtain ⟨u, _, _, hle, hc⟩ := Ball48.sqrtUb_sound ha hok
  exact le_trans hle hc.2.2

def Ball48.inv (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else if a.mid > Nat.add O48 a.rad then
    let x := Nat.sub a.mid O48
    let lo := Nat.sub x a.rad
    let hi := Nat.add x a.rad
    let loInv := Nat.div S48Sq hi
    let hiInv := Nat.div (Nat.sub (Nat.add S48Sq lo) 1) lo
    let midInv := Nat.div (Nat.add loInv hiInv) 2
    let radInv := Nat.div (Nat.add (Nat.sub hiInv loInv) 1) 2
    { mid := Nat.add O48 midInv, rad := radInv, ok := true }
  else if Nat.add a.mid a.rad < O48 then
    let x := Nat.sub O48 a.mid
    let lo := Nat.sub x a.rad
    let hi := Nat.add x a.rad
    let loInv := Nat.div S48Sq hi
    let hiInv := Nat.div (Nat.sub (Nat.add S48Sq lo) 1) lo
    let midInv := Nat.div (Nat.add loInv hiInv) 2
    let radInv := Nat.div (Nat.add (Nat.sub hiInv loInv) 1) 2
    if midInv <= O48 then
      { mid := Nat.sub O48 midInv, rad := radInv, ok := true }
    else
      { mid := 0, rad := 0, ok := false }
  else
    { mid := 0, rad := 0, ok := false }

lemma Ball48.ok_of_inv {a : Ball48} (h : (Ball48.inv a).ok = true) : a.ok = true := by
  unfold Ball48.inv at h
  dsimp only at h
  split_ifs at h with hbad
  · exact by simpa using hbad
  · exact by simpa using hbad

private lemma inv_nat_bounds {lo hi : Nat} (hlo_pos : 0 < lo) (hle : lo ≤ hi) :
    ((S48Sq / hi : Nat) : ℝ) ≤ (S48Sq : ℝ) / (hi : ℝ) ∧
    (S48Sq : ℝ) / (lo : ℝ) ≤ (((S48Sq + lo - 1) / lo : Nat) : ℝ) ∧
    S48Sq / hi ≤ (S48Sq + lo - 1) / lo := by
  have hlo_r : (0 : ℝ) < (lo : ℝ) := Nat.cast_pos.mpr hlo_pos
  have hhi_pos : 0 < hi := lt_of_lt_of_le hlo_pos hle
  have hhi_r : (0 : ℝ) < (hi : ℝ) := Nat.cast_pos.mpr hhi_pos
  have h1 : ((S48Sq / hi : Nat) : ℝ) ≤ (S48Sq : ℝ) / (hi : ℝ) := by
    rw [le_div_iff₀ hhi_r]
    exact_mod_cast Nat.div_mul_le_self S48Sq hi
  have h2_nat : S48Sq ≤ ((S48Sq + lo - 1) / lo) * lo := by
    have hdm := Nat.div_add_mod (S48Sq + lo - 1) lo
    rw [Nat.mul_comm] at hdm
    have hmod := Nat.mod_lt (S48Sq + lo - 1) hlo_pos
    omega
  have h2 : (S48Sq : ℝ) / (lo : ℝ) ≤ (((S48Sq + lo - 1) / lo : Nat) : ℝ) := by
    rw [div_le_iff₀ hlo_r]
    exact_mod_cast h2_nat
  have h3_r : ((S48Sq / hi : Nat) : ℝ) ≤ (((S48Sq + lo - 1) / lo : Nat) : ℝ) := by
    have hdiv : (S48Sq : ℝ) / (hi : ℝ) ≤ (S48Sq : ℝ) / (lo : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlo_r (by exact_mod_cast hle)
    linarith
  exact ⟨h1, h2, Nat.cast_le.mp h3_r⟩

theorem Ball48.inv_sound {a : Ball48} {x : ℝ}
    (ha : a.contains x) (hok : (Ball48.inv a).ok = true) :
    x ≠ 0 ∧ (Ball48.inv a).contains x⁻¹ := by
  have haS := (Ball48.contains_iff_scaled a x).mp ha
  have hS : (0 : ℝ) < (S48 : ℝ) := s48_pos
  have hS_ne : (S48 : ℝ) ≠ 0 := s48_ne_zero
  have hS48Sq : (S48Sq : ℝ) = (S48 : ℝ) * (S48 : ℝ) := by simp [S48Sq]
  unfold Ball48.inv at hok ⊢
  dsimp only at hok ⊢
  simp only [nat_add_eq, nat_sub_eq] at hok ⊢
  by_cases haok : (!a.ok) = true
  · simp [haok] at hok
  · simp only [haok, ↓reduceIte] at hok ⊢
    by_cases hpos : a.mid > O48 + a.rad
    · simp only [hpos, ↓reduceIte] at hok ⊢
      have hO : O48 ≤ a.mid := by omega
      have hrad : a.rad < a.mid - O48 := by omega
      set y : Nat := a.mid - O48
      set lo : Nat := y - a.rad
      set hi : Nat := y + a.rad
      have hlo_pos : 0 < lo := by omega
      have hle : lo ≤ hi := by omega
      have hlo_eq : (lo : ℝ) = (a.mid : ℝ) - (O48 : ℝ) - (a.rad : ℝ) := by
        dsimp only [lo, y]
        rw [Nat.cast_sub (le_of_lt hrad), Nat.cast_sub hO]
      have hhi_eq : (hi : ℝ) = (a.mid : ℝ) - (O48 : ℝ) + (a.rad : ℝ) := by
        dsimp only [hi, y]
        rw [Nat.cast_add, Nat.cast_sub hO]
      have hx_lo : (lo : ℝ) ≤ x * (S48 : ℝ) := by rw [hlo_eq]; exact haS.2.1
      have hx_hi : x * (S48 : ℝ) ≤ (hi : ℝ) := by rw [hhi_eq]; exact haS.2.2
      have hlo_r : (0 : ℝ) < (lo : ℝ) := Nat.cast_pos.mpr hlo_pos
      have hxS_pos : 0 < x * (S48 : ℝ) := lt_of_lt_of_le hlo_r hx_lo
      have hx_pos : 0 < x := pos_of_mul_pos_left hxS_pos (le_of_lt hS)
      refine ⟨ne_of_gt hx_pos, ?_⟩
      rw [Ball48.contains_iff_scaled]
      have hxinvS : x⁻¹ * (S48 : ℝ) = (S48Sq : ℝ) / (x * (S48 : ℝ)) := by
        rw [hS48Sq]
        field_simp [ne_of_gt hx_pos, hS_ne]
      obtain ⟨hb1, hb2, hinv_le⟩ := inv_nat_bounds hlo_pos hle
      have hdiv_lo : (S48Sq : ℝ) / (hi : ℝ) ≤ (S48Sq : ℝ) / (x * (S48 : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hxS_pos hx_hi
      have hdiv_hi : (S48Sq : ℝ) / (x * (S48 : ℝ)) ≤ (S48Sq : ℝ) / (lo : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlo_r hx_lo
      have hmidrad := nat_mid_rad_bounds hinv_le
      refine ⟨rfl, ?_, ?_⟩
      · change ((O48 + (S48Sq / hi + (S48Sq + lo - 1) / lo) / 2 : Nat) : ℝ) - (O48 : ℝ) -
            ((((S48Sq + lo - 1) / lo - S48Sq / hi + 1) / 2 : Nat) : ℝ) ≤ x⁻¹ * (S48 : ℝ)
        rw [hxinvS, Nat.cast_add]
        linarith [hmidrad.1, hb1, hdiv_lo]
      · change x⁻¹ * (S48 : ℝ) ≤
            ((O48 + (S48Sq / hi + (S48Sq + lo - 1) / lo) / 2 : Nat) : ℝ) - (O48 : ℝ) +
            ((((S48Sq + lo - 1) / lo - S48Sq / hi + 1) / 2 : Nat) : ℝ)
        rw [hxinvS, Nat.cast_add]
        linarith [hmidrad.2, hb2, hdiv_hi]
    · simp only [hpos, ↓reduceIte] at hok ⊢
      by_cases hneg : a.mid + a.rad < O48
      · simp only [hneg, ↓reduceIte] at hok ⊢
        by_cases hmidle : (Nat.div (Nat.div S48Sq (O48 - a.mid + a.rad) +
            Nat.div (S48Sq + (O48 - a.mid - a.rad) - 1) (O48 - a.mid - a.rad)) 2) ≤ O48
        · simp only [hmidle, ↓reduceIte] at hok ⊢
          have hO : a.mid ≤ O48 := by omega
          have hrad : a.rad < O48 - a.mid := by omega
          set y : Nat := O48 - a.mid
          set lo : Nat := y - a.rad
          set hi : Nat := y + a.rad
          have hlo_pos : 0 < lo := by omega
          have hle : lo ≤ hi := by omega
          have hlo_eq : (lo : ℝ) = (O48 : ℝ) - (a.mid : ℝ) - (a.rad : ℝ) := by
            dsimp only [lo, y]
            rw [Nat.cast_sub (le_of_lt hrad), Nat.cast_sub hO]
          have hhi_eq : (hi : ℝ) = (O48 : ℝ) - (a.mid : ℝ) + (a.rad : ℝ) := by
            dsimp only [hi, y]
            rw [Nat.cast_add, Nat.cast_sub hO]
          have hnx_lo : (lo : ℝ) ≤ (-x) * (S48 : ℝ) := by rw [hlo_eq, neg_mul]; linarith [haS.2.2]
          have hnx_hi : (-x) * (S48 : ℝ) ≤ (hi : ℝ) := by rw [hhi_eq, neg_mul]; linarith [haS.2.1]
          have hlo_r : (0 : ℝ) < (lo : ℝ) := Nat.cast_pos.mpr hlo_pos
          have hnxS_pos : 0 < (-x) * (S48 : ℝ) := lt_of_lt_of_le hlo_r hnx_lo
          have hnx_pos : 0 < -x := pos_of_mul_pos_left hnxS_pos (le_of_lt hS)
          have hx_ne : x ≠ 0 := by linarith
          refine ⟨hx_ne, ?_⟩
          rw [Ball48.contains_iff_scaled]
          have hnxinvS : (-x)⁻¹ * (S48 : ℝ) = (S48Sq : ℝ) / ((-x) * (S48 : ℝ)) := by
            rw [hS48Sq]
            field_simp [ne_of_gt hnx_pos, hS_ne]
          have hxinv_eq : x⁻¹ * (S48 : ℝ) = -((-x)⁻¹ * (S48 : ℝ)) := by
            rw [inv_neg]; ring
          obtain ⟨hb1, hb2, hinv_le⟩ := inv_nat_bounds hlo_pos hle
          have hdiv_lo : (S48Sq : ℝ) / (hi : ℝ) ≤ (S48Sq : ℝ) / ((-x) * (S48 : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnxS_pos hnx_hi
          have hdiv_hi : (S48Sq : ℝ) / ((-x) * (S48 : ℝ)) ≤ (S48Sq : ℝ) / (lo : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlo_r hnx_lo
          have hmidrad := nat_mid_rad_bounds hinv_le
          have hmidle' : (S48Sq / hi + (S48Sq + lo - 1) / lo) / 2 ≤ O48 := hmidle
          refine ⟨rfl, ?_, ?_⟩
          · change ((O48 - (S48Sq / hi + (S48Sq + lo - 1) / lo) / 2 : Nat) : ℝ) - (O48 : ℝ) -
                ((((S48Sq + lo - 1) / lo - S48Sq / hi + 1) / 2 : Nat) : ℝ) ≤ x⁻¹ * (S48 : ℝ)
            rw [Nat.cast_sub hmidle', hxinv_eq, hnxinvS]
            linarith [hmidrad.2, hb2, hdiv_hi]
          · change x⁻¹ * (S48 : ℝ) ≤
                ((O48 - (S48Sq / hi + (S48Sq + lo - 1) / lo) / 2 : Nat) : ℝ) - (O48 : ℝ) +
                ((((S48Sq + lo - 1) / lo - S48Sq / hi + 1) / 2 : Nat) : ℝ)
            rw [Nat.cast_sub hmidle', hxinv_eq, hnxinvS]
            linarith [hmidrad.1, hb1, hdiv_lo]
        · simp [hmidle] at hok
      · simp [hneg] at hok

def Ball48.div (a b : Ball48) : Ball48 := Ball48.mul a (Ball48.inv b)

lemma Ball48.ok_of_div {a b : Ball48} (h : (Ball48.div a b).ok = true) :
    a.ok = true ∧ b.ok = true := by
  have ⟨ha, hb_inv⟩ := Ball48.ok_of_mul h
  exact ⟨ha, Ball48.ok_of_inv hb_inv⟩

theorem Ball48.div_sound {a b : Ball48} {x y : ℝ}
    (ha : a.contains x) (hb : b.contains y) (hok : (Ball48.div a b).ok = true) :
    y ≠ 0 ∧ (Ball48.div a b).contains (x / y) := by
  have hmul_ok : (Ball48.mul a (Ball48.inv b)).ok = true := hok
  have ⟨_, hinv_ok⟩ := Ball48.ok_of_mul hmul_ok
  have ⟨hy, hinv⟩ := Ball48.inv_sound hb hinv_ok
  refine ⟨hy, ?_⟩
  rw [div_eq_mul_inv]
  exact Ball48.mul_sound ha hinv hmul_ok

end MflKernelCert
