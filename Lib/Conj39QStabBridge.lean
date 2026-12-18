/-
  Bridge between `MflConj39` (`Lib.Conj39Statement`, `{0, 1}`-valued Boolean functions
  `g : (Fin n → Bool) → Bool`) and `QStab` (`Lib.QStab.*`, `{-1, 1}`-valued functions
  on `ι → Bool`).

  Establishes exact identities for:
    1. `boolToSigned g x = QStab.sgn (g x)` and `boolToReal g x = (1 + boolToSigned g x) / 2`.
    2. `QStab.E = MflConj39.boolExpect` and `QStab.T = MflConj39.noiseOp` on `Fin n → Bool`.
    3. `MflConj39.bFun ((1 + t) / 2) = 2 * (QStab.Spec.D t - 1)` for `|t| ≤ 1`.
    4. Exact deficit identity expressing `b(1/2) - b((1 - |ρ|)/2) - tsallisHalfMI ρ g` in terms
       of `QStab.E`, `QStab.T`, `QStab.Spec.D`, and `QStab.Spec.deficit`.
    5. Exact equivalence `(isDictator g ∨ isAntiDictator g) ↔ QStab.IsDictator (boolToSigned g)`.
-/

import Lib.Conj39Statement
import Lib.QStab.Fourier.Basic
import Lib.QStab.Analysis.DFun
import Lib.QStab.Stage1.Compression

namespace MflConj39Bridge

open MflConj39 QStab

/-! ### 1. `{0, 1}` ↔ `{-1, 1}` Function Conversion -/

/-- Signed `{-1, 1}`-valued embedding of `g : (Fin n → Bool) → Bool`. -/
def boolToSigned {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  QStab.sgn (g x)

lemma boolToReal_eq_signed {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    MflConj39.boolToReal g x = (1 + boolToSigned g x) / 2 := by
  unfold MflConj39.boolToReal boolToSigned QStab.sgn
  cases g x <;> norm_num

lemma boolToSigned_eq_real {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolToSigned g x = 2 * MflConj39.boolToReal g x - 1 := by
  rw [boolToReal_eq_signed]
  ring

theorem isBoolean_boolToSigned {n : ℕ} (g : (Fin n → Bool) → Bool) :
    QStab.IsBoolean (boolToSigned g) :=
  fun x => QStab.sgn_eq_or (g x)

theorem isBounded_boolToSigned {n : ℕ} (g : (Fin n → Bool) → Bool) :
    QStab.IsBounded (boolToSigned g) := by
  intro x
  rcases isBoolean_boolToSigned g x with h | h <;> simp [h]

/-! ### 2. Expectation and Noise Operator Identification -/

theorem E_eq_boolExpect {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    QStab.E f = MflConj39.boolExpect f := by
  unfold QStab.E MflConj39.boolExpect
  simp [Fintype.card_fin]

theorem kfac_eq_noiseKernel_factor (ρ : ℝ) (a b : Bool) :
    QStab.kfac ρ a b = if a = b then (1 + ρ) / 2 else (1 - ρ) / 2 :=
  rfl

theorem T_eq_noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    QStab.T ρ f x = MflConj39.noiseOp ρ f x := by
  unfold QStab.T MflConj39.noiseOp MflConj39.noiseKernel QStab.kfac
  rfl

theorem spec_expect_eq_E {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    QStab.Spec.expect f = QStab.E f := by
  unfold QStab.Spec.expect QStab.E
  simp [Fintype.card_fin]

theorem spec_noiseOp_eq_T {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    QStab.Spec.noiseOp ρ f x = QStab.T ρ f x := by
  unfold QStab.Spec.noiseOp QStab.Spec.noiseKernel QStab.T QStab.kfac
  rfl

theorem spec_deficit_eq {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    QStab.Spec.deficit ρ f =
      QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) - QStab.Spec.D |ρ| := by
  unfold QStab.Spec.deficit
  rw [spec_expect_eq_E]
  rfl

theorem boolExpect_boolToReal_eq {n : ℕ} (g : (Fin n → Bool) → Bool) :
    MflConj39.boolExpect (MflConj39.boolToReal g) = (1 + QStab.E (boolToSigned g)) / 2 := by
  rw [← E_eq_boolExpect]
  have hfun : MflConj39.boolToReal g = fun x => (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * boolToSigned g x := by
    ext x
    rw [boolToReal_eq_signed]
    ring
  rw [hfun, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_const]
  ring

theorem noiseOp_boolToReal_eq {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    MflConj39.noiseOp ρ (MflConj39.boolToReal g) x = (1 + QStab.T ρ (boolToSigned g) x) / 2 := by
  rw [← T_eq_noiseOp]
  have hfun : MflConj39.boolToReal g = fun y => (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * boolToSigned g y := by
    ext y
    rw [boolToReal_eq_signed]
    ring
  rw [hfun, QStab.T_add, QStab.T_smul, QStab.T_smul, QStab.T_const]
  ring

lemma abs_E_boolToSigned_le_one {n : ℕ} (g : (Fin n → Bool) → Bool) :
    |QStab.E (boolToSigned g)| ≤ 1 := by
  have h0 : 0 ≤ MflConj39.boolExpect (MflConj39.boolToReal g) :=
    MflConj39.boolExpect_nonneg (MflConj39.boolToReal_nonneg g)
  have h1 : MflConj39.boolExpect (MflConj39.boolToReal g) ≤ 1 :=
    MflConj39.boolExpect_le_one (MflConj39.boolToReal_le_one g)
  rw [boolExpect_boolToReal_eq] at h0 h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 3. Entropy / Half-Order Deficit Identities -/

theorem bFun_one_add_div_two {t : ℝ} (ht : |t| ≤ 1) :
    MflConj39.bFun ((1 + t) / 2) = 2 * (QStab.Spec.D t - 1) := by
  rw [MflConj39.bFun_eq, QStab.D_eq_add_sqrt ht]
  have hsub : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
  rw [hsub]

theorem bFun_half_eq :
    MflConj39.bFun (1 / 2) = 2 * (Real.sqrt 2 - 1) := by
  have h := bFun_one_add_div_two (t := 0) (by norm_num)
  norm_num [QStab.D_zero] at h
  exact h

theorem bFun_one_sub_abs_div_two {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    MflConj39.bFun ((1 - |ρ|) / 2) = 2 * (QStab.Spec.D |ρ| - 1) := by
  have hneg : |(-|ρ|)| ≤ 1 := by simpa using hρ
  have h := bFun_one_add_div_two hneg
  rw [QStab.D_neg] at h
  simpa [sub_eq_add_neg] using h

theorem tsallisHalfMI_eq_D {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (g : (Fin n → Bool) → Bool) :
    MflConj39.tsallisHalfMI ρ g =
      2 * (QStab.Spec.D (QStab.E (boolToSigned g)) -
        QStab.E (fun x => QStab.Spec.D (QStab.T ρ (boolToSigned g) x))) := by
  unfold MflConj39.tsallisHalfMI
  rw [boolExpect_boolToReal_eq, bFun_one_add_div_two (abs_E_boolToSigned_le_one g)]
  have hsum :
      MflConj39.boolExpect (fun x => MflConj39.bFun (MflConj39.noiseOp ρ (MflConj39.boolToReal g) x)) =
        2 * (QStab.E (fun x => QStab.Spec.D (QStab.T ρ (boolToSigned g) x)) - 1) := by
    rw [← E_eq_boolExpect]
    have hfun :
        (fun x => MflConj39.bFun (MflConj39.noiseOp ρ (MflConj39.boolToReal g) x)) =
          fun x => 2 * QStab.Spec.D (QStab.T ρ (boolToSigned g) x) + (-2) := by
      ext x
      rw [noiseOp_boolToReal_eq]
      have hT : |QStab.T ρ (boolToSigned g) x| ≤ 1 :=
        QStab.abs_T_le_one hρ (isBounded_boolToSigned g) x
      rw [bFun_one_add_div_two hT]
      ring
    rw [hfun, QStab.E_add, QStab.E_smul, QStab.E_const]
    ring
  rw [hsum]
  ring

theorem conj39_gap_eq_D {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (g : (Fin n → Bool) → Bool) :
    (MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2)) - MflConj39.tsallisHalfMI ρ g =
      2 * ((QStab.E (fun x => QStab.Spec.D (QStab.T ρ (boolToSigned g) x)) - QStab.Spec.D |ρ|) -
        (QStab.Spec.D (QStab.E (boolToSigned g)) - Real.sqrt 2)) := by
  rw [bFun_half_eq, bFun_one_sub_abs_div_two hρ, tsallisHalfMI_eq_D hρ]
  ring

theorem conj39_gap_eq_deficit_of_balanced {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → Bool} (hbal : QStab.E (boolToSigned g) = 0) :
    (MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2)) - MflConj39.tsallisHalfMI ρ g =
      2 * QStab.Spec.deficit ρ (boolToSigned g) := by
  rw [conj39_gap_eq_D hρ, hbal, QStab.D_zero, spec_deficit_eq]
  ring

/-! ### 4. Dictator Equivalence -/

private lemma sgn_inj : Function.Injective QStab.sgn := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [QStab.sgn] at h

private lemma sgn_not_eq (b : Bool) : QStab.sgn (!b) = -QStab.sgn b := by
  cases b <;> norm_num [QStab.sgn]

theorem isDictator_iff_qstab {n : ℕ} (g : (Fin n → Bool) → Bool) :
    (MflConj39.isDictator g ∨ MflConj39.isAntiDictator g) ↔ QStab.IsDictator (boolToSigned g) := by
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · refine ⟨i, Or.inl fun x => ?_⟩
      simp [boolToSigned, hi]
    · refine ⟨i, Or.inr fun x => ?_⟩
      simp [boolToSigned, hi, sgn_not_eq]
  · rintro ⟨i, hi | hi⟩
    · refine Or.inl ⟨i, funext fun x => ?_⟩
      exact sgn_inj (hi x)
    · refine Or.inr ⟨i, funext fun x => ?_⟩
      have hx : QStab.sgn (g x) = QStab.sgn (!(x i)) := by
        rw [sgn_not_eq]
        exact hi x
      exact sgn_inj hx

end MflConj39Bridge
