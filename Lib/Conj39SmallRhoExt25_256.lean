/-
  Milestone C7: Unified Small-Rho Conjecture 3.9 Extension to `|ρ| ≤ 25/256`.

  Composes:
    - `SmallRhoV2Core.conj39At_smallRhoV2` (`0 < |ρ| ≤ 1/16`)
    - `Conj39SmallRhoExt25_256_Z1.zone1_zeroOne_ext_25_256` (`0 < c ≤ 533/10000`, `0 < ρ ≤ 25/256`)
    - `Conj39SmallRhoExt25_256_Z2.zone2_ext25_256_core` (`533/10000 ≤ c ≤ 29/64`, `1/16 ≤ ρ ≤ 25/256`)
    - `Conj39SmallRhoExt25_256_Z3.zone3_core_ext_25_256` (`29/64 ≤ c ≤ 1/2`, `1/16 ≤ ρ ≤ 25/256`)
    - `MflConj39.conj39At_zero` (`ρ = 0`) and `MflConj39.conj39At_neg_iff` (`ρ ↔ -ρ`)
  to establish `conj39At_le_25_256 : ∀ {n : ℕ}, 1 ≤ n → ∀ {ρ : ℝ}, |ρ| ≤ 25 / 256 → MflConj39.Conj39At n ρ`.
-/

import Lib.SmallRhoV2Core
import Lib.Conj39SmallRhoExt25_256_Z1
import Lib.Conj39SmallRhoExt25_256_Z2
import Lib.Conj39SmallRhoExt25_256_Z3

namespace Conj39SmallRhoExt25_256

open QStab SmallRhoV2HC SmallRhoV2Bellman SmallRhoV2Zone2 MflConj39 MflConj39Bridge

private lemma smallRhoExt25_256_zeroOne_core {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ_lo : 1 / 16 ≤ ρ) (hρ_hi : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 0 < E g) (hc1 : E g ≤ 1 / 2) :
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) ∧
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ↔
      IsDictator (fun y => 2 * g y - 1)) := by
  have hρ0 : 0 < ρ := by linarith
  rcases le_or_gt (E g) (533 / 10000) with hZ1 | hZ1'
  · exact Conj39SmallRhoExt25_256_Z1.zone1_zeroOne_ext_25_256 hρ0 hρ_hi hg hc0 hZ1
  · rcases le_or_gt (E g) (29 / 64) with hZ2 | hZ3
    · have hlt := Conj39SmallRhoExt25_256_Z2.zone2_ext25_256_core hρ_lo hρ_hi hg hZ1'.le hZ2
      refine ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne, fun hdict => ?_⟩⟩
      have hbal := hdict.isBoolean_and_balanced.2
      have hEf : E (fun y => 2 * g y - 1) = 2 * E g - 1 := by
        have hfun : (fun y => 2 * g y - 1) = fun y => 2 * g y + (-1) * 1 := by funext y; ring
        rw [hfun, E_add, E_smul, E_const]; ring
      linarith
    · exact Conj39SmallRhoExt25_256_Z3.zone3_core_ext_25_256 hn hρ_lo hρ_hi hg hZ3.le hc1

/-- Conjecture 3.9 on the positive extension slab `1/16 ≤ ρ ≤ 25/256` for all `1 ≤ n`. -/
theorem conj39At_slab_1_16_to_25_256 {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ_lo : 1 / 16 ≤ ρ) (hρ_hi : ρ ≤ 25 / 256) :
    MflConj39.Conj39At n ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_ρ : |ρ| = ρ := abs_of_pos hρ0
  have hrhs_pos : 0 < bFun (1 / 2) - bFun ((1 - |ρ|) / 2) := by
    rw [bFun_half_eq, bFun_one_sub_abs_div_two hρ_abs, habs_ρ]
    have hlt := D_lt_sqrt_two (t := ρ) (by rw [habs_ρ]; exact hρ0) hρ_abs
    linarith
  have hmain : ∀ g : (Fin n → Bool) → Bool,
      tsallisHalfMI ρ g ≤ bFun (1 / 2) - bFun ((1 - |ρ|) / 2) ∧
      (tsallisHalfMI ρ g = bFun (1 / 2) - bFun ((1 - |ρ|) / 2) ↔
        isDictator g ∨ isAntiDictator g) := by
    intro g
    set gr : (Fin n → Bool) → ℝ := MflConj39.boolToReal g
    have hgr_zo : IsZeroOne gr := fun x => MflConj39.boolToReal_zero_or_one g x
    have hgr_nn : 0 ≤ E gr := by
      rw [← E_const (ι := Fin n) 0]
      exact E_mono fun x => (isUnitInterval_of_isZeroOne hgr_zo x).1
    have hgr_le1 : E gr ≤ 1 := by
      rw [← E_const (ι := Fin n) 1]
      exact E_mono fun x => (isUnitInterval_of_isZeroOne hgr_zo x).2
    have hmi_eq : tsallisHalfMI ρ g =
        2 * (SmallRhoV2Zone2.s1 (E gr) - E (fun x => SmallRhoV2Zone2.s1 (T ρ gr x))) := by
      unfold tsallisHalfMI
      simp_rw [← E_eq_boolExpect, ← T_eq_noiseOp]
      have hsub1 : bFun (E gr) = 2 * SmallRhoV2Zone2.s1 (E gr) := rfl
      have hsub2 : E (fun x => bFun (T ρ gr x)) = 2 * E (fun x => SmallRhoV2Zone2.s1 (T ρ gr x)) := by
        have hfun : (fun x => bFun (T ρ gr x)) = fun x => 2 * SmallRhoV2Zone2.s1 (T ρ gr x) := rfl
        rw [hfun, E_smul]
      rw [hsub1, hsub2]
      ring
    have hrhs_eq : bFun (1 / 2) - bFun ((1 - |ρ|) / 2) =
        2 * (Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) := by
      rw [bFun_half_eq, bFun_one_sub_abs_div_two hρ_abs, habs_ρ, D_eq_add_sqrt hρ_abs]
      ring
    have h2g_eq : (fun y => 2 * gr y - 1) = boolToSigned g := by
      funext y; exact (boolToSigned_eq_real g y).symm
    have hzero_case : E gr = 0 ∨ E gr = 1 →
        tsallisHalfMI ρ g ≤ bFun (1 / 2) - bFun ((1 - |ρ|) / 2) ∧
        (tsallisHalfMI ρ g = bFun (1 / 2) - bFun ((1 - |ρ|) / 2) ↔
          isDictator g ∨ isAntiDictator g) := by
      intro h01
      have hmi0 : tsallisHalfMI ρ g = 0 := by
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
          simp [h0, hT0, SmallRhoV2Zone2.s1, E_const]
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
          simp [h1, hT1, SmallRhoV2Zone2.s1, E_const]
      rw [hmi0]
      refine ⟨hrhs_pos.le, ⟨fun heq => absurd heq hrhs_pos.ne, fun hdict => ?_⟩⟩
      have hf_dict : IsDictator (boolToSigned g) := (isDictator_iff_qstab g).mp hdict
      have hbal := hf_dict.isBoolean_and_balanced.2
      have hEf : E (boolToSigned g) = 2 * E gr - 1 := by
        rw [← h2g_eq]
        have hfun : (fun y => 2 * gr y - 1) = fun y => 2 * gr y + (-1) * 1 := by funext y; ring
        rw [hfun, E_add, E_smul, E_const]; ring
      rcases h01 with h0 | h1 <;> linarith
    have hs1_symm : ∀ p : ℝ, SmallRhoV2Zone2.s1 (1 - p) = SmallRhoV2Zone2.s1 p := by
      intro p; unfold SmallRhoV2Zone2.s1; rw [sub_sub_cancel]; ring
    rcases eq_or_lt_of_le hgr_nn with h0 | hpos0
    · exact hzero_case (Or.inl h0.symm)
    · rcases eq_or_lt_of_le hgr_le1 with h1 | hlt1
      · exact hzero_case (Or.inr h1)
      · rcases le_or_gt (E gr) (1 / 2) with hle_half | hgt_half
        · obtain ⟨hle, heq_iff⟩ := smallRhoExt25_256_zeroOne_core hn hρ_lo hρ_hi hgr_zo hpos0 hle_half
          rw [h2g_eq, ← isDictator_iff_qstab] at heq_iff
          rw [hmi_eq, hrhs_eq]
          refine ⟨by linarith, ?_⟩
          rw [mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]
          exact heq_iff
        · set gr' : (Fin n → Bool) → ℝ := fun x => 1 - gr x
          have hgr'_zo : IsZeroOne gr' := fun x => by
            rcases hgr_zo x with h | h <;> [right; left] <;> dsimp [gr'] <;> linarith
          have hE_gr' : E gr' = 1 - E gr := by
            have hfun : gr' = fun x => (1 : ℝ) + (-1 : ℝ) * gr x := by
              funext x; dsimp [gr']; ring
            rw [hfun, E_add, E_const, E_smul]; ring
          have hpos' : 0 < E gr' := by linarith
          have hle_half' : E gr' ≤ 1 / 2 := by linarith
          have hT_gr' : ∀ x, T ρ gr' x = 1 - T ρ gr x := by
            intro x
            have hfun : gr' = fun y => (1 : ℝ) + (-1 : ℝ) * gr y := by
              funext y; dsimp [gr']; ring
            rw [hfun, T_add, T_const, T_smul]; ring
          have hdiff_symm : SmallRhoV2Zone2.s1 (E gr) - E (fun x => SmallRhoV2Zone2.s1 (T ρ gr x)) =
              SmallRhoV2Zone2.s1 (E gr') - E (fun x => SmallRhoV2Zone2.s1 (T ρ gr' x)) := by
            rw [← hs1_symm (E gr), ← hE_gr']
            congr 2
            funext x
            rw [hT_gr' x, hs1_symm]
          obtain ⟨hle, heq_iff⟩ := smallRhoExt25_256_zeroOne_core hn hρ_lo hρ_hi hgr'_zo hpos' hle_half'
          have hneg_dict : IsDictator (fun y => 2 * gr' y - 1) ↔ IsDictator (boolToSigned g) := by
            have heq_neg : (fun y => 2 * gr' y - 1) = fun y => -boolToSigned g y := by
              funext y; dsimp [gr']; rw [← h2g_eq]; ring
            rw [heq_neg]
            constructor
            · rintro ⟨i, hi | hi⟩
              · exact ⟨i, Or.inr fun x => by linarith [hi x]⟩
              · exact ⟨i, Or.inl fun x => by linarith [hi x]⟩
            · rintro ⟨i, hi | hi⟩
              · exact ⟨i, Or.inr fun x => by linarith [hi x]⟩
              · exact ⟨i, Or.inl fun x => by linarith [hi x]⟩
          rw [hneg_dict, ← isDictator_iff_qstab] at heq_iff
          rw [hmi_eq, hdiff_symm, hrhs_eq]
          refine ⟨by linarith, ?_⟩
          rw [mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]
          exact heq_iff
  exact ⟨fun g => (hmain g).1, fun _ _ _ g => (hmain g).2⟩

/-- Full Conjecture 3.9 for all `1 ≤ n` and `|ρ| ≤ 25/256`. -/
theorem conj39At_le_25_256 {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : |ρ| ≤ 25 / 256) :
    MflConj39.Conj39At n ρ := by
  rcases eq_or_lt_of_le (abs_nonneg ρ) with h0 | hpos
  · have hρ0 : ρ = 0 := abs_eq_zero.mp h0.symm
    subst hρ0
    exact MflConj39.conj39At_zero n
  · rcases le_or_gt |ρ| (1 / 16) with hsmall | hslab
    · exact SmallRhoV2Core.conj39At_smallRhoV2 hn hpos hsmall
    · rcases le_or_gt 0 ρ with hnn | hneg
      · rw [abs_of_nonneg hnn] at hslab hρ
        exact conj39At_slab_1_16_to_25_256 hn hslab.le hρ
      · rw [abs_of_neg hneg] at hslab hρ
        exact (MflConj39.conj39At_neg_iff n ρ).mp
          (conj39At_slab_1_16_to_25_256 hn hslab.le hρ)

end Conj39SmallRhoExt25_256
