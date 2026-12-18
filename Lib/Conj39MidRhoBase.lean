/-
  Regime II (`1/16 ≤ |ρ| ≤ 33/50`, or generally `0 < |ρ| < 1`) Bellman 2-Point
  Supersolution Coordinate-Induction Base (`Conj39MidRhoBase`).

  Provides:
    1. Exact parametric Regime II Bellman supersolution basis matching both
       `verify_regime2_full.py` (linear-in-`ρ`) and `verify_regime2_low.py`
       (quadratic-in-`ρ`): dyadic power terms `c^q - c`, Chebyshev-weighted
       terms `c*(1-c)*T_m(1-2c)`, and pinned `t₂(ρ)` so `U_ρ(1/2) = h_ρ(ρ)`.
    2. Pure real-analysis coordinate-induction theorem bridging clean hypotheses
       on `U : ℝ → ℝ` (endpoint bounds `U 0 ≤ 0`, `U 1 ≤ 1`, midpoint value
       `U (1/2) = hRho ρ`, 1D lower bound `U c + U (1 - c) - 1 > rhs_s1 c ρ`
       off `1/2`, and 2-point dual Bellman certificate `BellmanDualCert` on
       `0 ≤ c₀ < c₁ ≤ 1` with strictness on `c₀ + c₁ = 1`) directly to
       `MflConj39.Conj39At n ρ` (`1 ≤ n`) for both `ρ > 0` and `-ρ`.

  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import Lib.Conj39Statement
import Lib.Conj39QStabBridge
import Lib.QStab.Stage1.Compression

namespace MflConj39MidRhoBase

open MflConj39 MflConj39Bridge QStab

/-! ### 1. Exact Parametric Basis `U_ρ(c)` for Regime II -/

/-- Midpoint target `h_ρ(ρ) = (√((1 + ρ)/2) + √((1 - ρ)/2)) / 2 = Spec.D ρ / 2`. -/
noncomputable def hRho (ρ : ℝ) : ℝ :=
  (Real.sqrt ((1 + ρ) / 2) + Real.sqrt ((1 - ρ) / 2)) / 2

lemma two_mul_hRho_eq_D {ρ : ℝ} (hρ : |ρ| ≤ 1) : 2 * hRho ρ = QStab.Spec.D ρ := by
  unfold hRho
  rw [QStab.D_eq_add_sqrt hρ]
  ring

lemma hRho_lt_half_sqrt2 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    hRho ρ < Real.sqrt 2 / 2 := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  have hρ_pos : 0 < |ρ| := abs_pos.mpr hρ0.ne'
  have hlt := QStab.D_lt_sqrt_two hρ_pos hρ_abs
  linarith [two_mul_hRho_eq_D hρ_abs]

/-- Chebyshev polynomial of the first kind `T_m(x)`. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | m + 2, x => 2 * x * chebT (m + 1) x - chebT m x

/-- Dyadic-power basis feature `c^q - c`. -/
noncomputable def phiBasisPower (q : ℚ) (c : ℝ) : ℝ :=
  c ^ (q : ℝ) - c

/-- Chebyshev basis feature `c * (1 - c) * T_m(1 - 2c)`. -/
def phiBasisCheb (m : ℕ) (c : ℝ) : ℝ :=
  c * (1 - c) * chebT m (1 - 2 * c)

/-- Value of `phiBasisPower q` at `c = 1/2`. -/
noncomputable def phiHalfPower (q : ℚ) : ℝ :=
  (1 / 2 : ℝ) ^ (q : ℝ) - 1 / 2

/-- Value of `phiBasisCheb m` at `c = 1/2`. -/
noncomputable def phiHalfCheb (m : ℕ) : ℝ :=
  (1 / 4 : ℝ) * chebT m 0

/-- Parametric Regime II Bellman function `U(c)` with pinned `U(1/2) = hVal`. -/
noncomputable def evalU (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) : ℝ :=
  let pwIdx := powers.zip theta
  let chTheta := theta.drop powers.length
  let chIdx := ((List.range mMax).map (· + 1)).zip chTheta
  let t2Rest :=
    -4 * ((pwIdx.map (fun p => p.2 * phiHalfPower p.1)).sum +
          (chIdx.map (fun p => p.2 * phiHalfCheb p.1)).sum)
  let t2 := 4 * (hVal - 1 / 2) + t2Rest
  c + t2 * (c * (1 - c)) +
    (pwIdx.map (fun p => p.2 * phiBasisPower p.1 c)).sum +
    (chIdx.map (fun p => p.2 * phiBasisCheb p.1 c)).sum

lemma evalU_zero (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ)
    (hq : ∀ q ∈ powers, (0 : ℝ) < (q : ℝ)) :
    evalU powers mMax theta hVal 0 = 0 := by
  unfold evalU phiBasisPower phiBasisCheb
  dsimp only
  have hpw : ((powers.zip theta).map (fun p => p.2 * ((0 : ℝ) ^ (p.1 : ℝ) - 0))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨q, t⟩, hmem, rfl⟩
    have hq0 : (q : ℝ) ≠ 0 := (hq q (List.of_mem_zip hmem).1).ne'
    simp [Real.zero_rpow hq0]
  have hch : ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
      (fun p => p.2 * (0 * (1 - 0) * chebT p.1 (1 - 2 * 0)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨m, t⟩, _, rfl⟩
    ring
  rw [hpw, hch]
  ring

lemma evalU_one (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ) :
    evalU powers mMax theta hVal 1 = 1 := by
  unfold evalU phiBasisPower phiBasisCheb
  dsimp only
  have hpw : ((powers.zip theta).map (fun p => p.2 * ((1 : ℝ) ^ (p.1 : ℝ) - 1))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨q, t⟩, _, rfl⟩
    simp
  have hch : ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
      (fun p => p.2 * (1 * (1 - 1) * chebT p.1 (1 - 2 * 1)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨m, t⟩, _, rfl⟩
    ring
  rw [hpw, hch]
  ring

lemma evalU_half (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ) :
    evalU powers mMax theta hVal (1 / 2) = hVal := by
  unfold evalU phiBasisPower phiBasisCheb phiHalfPower phiHalfCheb
  dsimp only
  have h1 : (1 - 2 * (1 / 2 : ℝ)) = 0 := by ring
  have h2 : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by ring
  simp only [h1, h2]
  ring

/-- Affine `ρ`-interpolation used by `verify_regime2_full.py`. -/
noncomputable def interpLin (ρLo ρHi ρ a b : ℝ) : ℝ :=
  let t := (ρ - ρLo) / (ρHi - ρLo)
  (1 - t) * a + t * b

/-- Quadratic `ρ`-interpolation used by `verify_regime2_low.py`. -/
noncomputable def interpQuad (ρLo ρHi ρ a b d : ℝ) : ℝ :=
  let t := (ρ - (ρLo + ρHi) / 2) / ((ρHi - ρLo) / 2)
  a + b * t + d * t ^ 2

/-- Linear-in-`ρ` Regime II `U_ρ(c)` matching `verify_regime2_full.py`. -/
noncomputable def evalULin (powers : List ℚ) (mMax : ℕ)
    (ρLo ρHi : ℝ) (thetaLo thetaHi : List ℝ) (ρ c : ℝ) : ℝ :=
  let theta := (thetaLo.zip thetaHi).map (fun p => interpLin ρLo ρHi ρ p.1 p.2)
  evalU powers mMax theta (hRho ρ) c

/-- Quadratic-in-`ρ` Regime II `U_ρ(c)` matching `verify_regime2_low.py`. -/
noncomputable def evalUQuad (powers : List ℚ) (mMax : ℕ)
    (ρLo ρHi : ℝ) (aCoefs bCoefs dCoefs : List ℝ) (ρ c : ℝ) : ℝ :=
  let theta := ((aCoefs.zip bCoefs).zip dCoefs).map
    (fun p => interpQuad ρLo ρHi ρ p.1.1 p.1.2 p.2)
  evalU powers mMax theta (hRho ρ) c

/-! ### 2. `{0, 1}`-Valued Cube Helpers, Coordinate Permutation & Splitting -/

/-- `{0, 1}`-valued function on `ι → Bool`. -/
def IsZeroOne {ι : Type*} (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x, g x = 0 ∨ g x = 1

lemma isZeroOne_bounds {ι : Type*} {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) (x : ι → Bool) :
    0 ≤ g x ∧ g x ≤ 1 := by
  rcases hg x with h | h <;> rw [h] <;> norm_num

lemma isZeroOne_half_add {ι : Type*} {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) :
    IsZeroOne (fun x => (1 + f x) / 2) := by
  intro x
  rcases hf x with h | h <;> dsimp only <;> rw [h] <;> norm_num

lemma monotone_half_add {ι : Type*} {f : (ι → Bool) → ℝ} (hf : Monotone f) :
    Monotone (fun x => (1 + f x) / 2) := by
  intro x y hxy
  linarith [hf hxy]

lemma isZeroOne_T_bounds {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (x : Fin n → Bool) :
    0 ≤ QStab.T ρ g x ∧ QStab.T ρ g x ≤ 1 := by
  have hk_nn : ∀ y : Fin n → Bool, 0 ≤ ∏ i : Fin n, QStab.kfac ρ (x i) (y i) := fun y =>
    Finset.prod_nonneg fun i _ => by
      unfold QStab.kfac
      have ha := abs_le.mp hρ
      split_ifs <;> linarith
  have hk_sum : (∑ y : Fin n → Bool, ∏ i : Fin n, QStab.kfac ρ (x i) (y i)) = 1 := by
    have h := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => QStab.kfac ρ (x i) b)).symm
    rw [h]
    apply Finset.prod_eq_one
    intro i _
    unfold QStab.kfac
    cases x i <;> norm_num <;> ring
  unfold QStab.T
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hk_nn y) (isZeroOne_bounds hg y).1
  · calc ∑ y : Fin n → Bool, (∏ i : Fin n, QStab.kfac ρ (x i) (y i)) * g y
        ≤ ∑ y : Fin n → Bool, (∏ i : Fin n, QStab.kfac ρ (x i) (y i)) * 1 := by
          apply Finset.sum_le_sum
          intro y _
          exact mul_le_mul_of_nonneg_left (isZeroOne_bounds hg y).2 (hk_nn y)
      _ = 1 := by simp [hk_sum]

lemma T_mono_of_le {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g₀ g₁ : (Fin n → Bool) → ℝ} (hle : ∀ y, g₀ y ≤ g₁ y) (x : Fin n → Bool) :
    QStab.T ρ g₀ x ≤ QStab.T ρ g₁ x := by
  unfold QStab.T
  apply Finset.sum_le_sum
  intro y _
  refine mul_le_mul_of_nonneg_left (hle y) ?_
  apply Finset.prod_nonneg
  intro i _
  unfold QStab.kfac
  have ha := abs_le.mp hρ
  split_ifs <;> linarith

lemma E_eq_zero_imp_eq_zero {n : ℕ} {g : (Fin n → Bool) → ℝ}
    (hnn : ∀ x, 0 ≤ g x) (hE : QStab.E g = 0) (x : Fin n → Bool) : g x = 0 := by
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
  have hlt := QStab.E_lt_of_le_of_lt (ι := Fin n) hnn x hpos
  rw [QStab.E_const] at hlt
  linarith

lemma E_eq_one_imp_eq_one {n : ℕ} {g : (Fin n → Bool) → ℝ}
    (hle : ∀ x, g x ≤ 1) (hE : QStab.E g = 1) (x : Fin n → Bool) : g x = 1 := by
  by_contra hne
  have hlt1 : g x < 1 := lt_of_le_of_ne (hle x) hne
  have hlt := QStab.E_lt_of_le_of_lt (ι := Fin n) hle x hlt1
  rw [QStab.E_const] at hlt
  linarith

lemma eq_of_le_of_E_eq {n : ℕ} {g₀ g₁ : (Fin n → Bool) → ℝ}
    (hle : ∀ x, g₀ x ≤ g₁ x) (hE : QStab.E g₀ = QStab.E g₁) (x : Fin n → Bool) :
    g₀ x = g₁ x := by
  by_contra hne
  have hlt1 : g₀ x < g₁ x := lt_of_le_of_ne (hle x) hne
  have hlt := QStab.E_lt_of_le_of_lt (ι := Fin n) hle x hlt1
  linarith

/-- Antipodal complement `x ↦ 1 - g (!x)` preserving monotonicity and `{0, 1}`-valuedness. -/
def flipComp {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  1 - g (hypercubeFlip x)

lemma isZeroOne_flipComp {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    IsZeroOne (flipComp g) := by
  intro x
  unfold flipComp
  rcases hg (hypercubeFlip x) with h | h <;> rw [h] <;> norm_num

lemma monotone_flipComp {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : Monotone g) :
    Monotone (flipComp g) := by
  intro x y hxy
  unfold flipComp
  have hflip : hypercubeFlip y ≤ hypercubeFlip x := by
    intro i
    have hi := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all [hypercubeFlip]
  linarith [hg hflip]

lemma E_flipComp {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    QStab.E (flipComp g) = 1 - QStab.E g := by
  rw [E_eq_boolExpect, E_eq_boolExpect]
  have hfun : flipComp g = fun x => 1 + (-1 : ℝ) * g (hypercubeFlip x) := by
    ext x; unfold flipComp; ring
  have hflip : boolExpect (fun x => g (hypercubeFlip x)) = boolExpect g := boolExpect_flip g
  rw [← E_eq_boolExpect, ← E_eq_boolExpect] at hflip ⊢
  rw [hfun, QStab.E_add, QStab.E_const, QStab.E_smul, hflip]
  ring

lemma T_flipComp {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    QStab.T ρ (flipComp g) x = 1 - QStab.T ρ g (hypercubeFlip x) := by
  have hfun : flipComp g = fun y => 1 + (-1 : ℝ) * g (hypercubeFlip y) := by
    ext y; unfold flipComp; ring
  rw [hfun, QStab.T_add, QStab.T_const, QStab.T_smul]
  have hT : QStab.T ρ (fun y => g (hypercubeFlip y)) x = QStab.T ρ g (hypercubeFlip x) := by
    unfold QStab.T
    have hcomp := (Equiv.sum_comp (hypercubeFlipEquiv n)
      (fun y => (∏ i : Fin n, QStab.kfac ρ (x i) (y i)) * g (hypercubeFlip y))).symm
    refine hcomp.trans ?_
    apply Finset.sum_congr rfl
    intro y _
    simp only [hypercubeFlipEquiv, Equiv.coe_fn_mk, hypercubeFlip_involutive]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold QStab.kfac hypercubeFlip
    cases x i <;> cases y i <;> simp
  rw [hT]
  ring

lemma E_sqrt_T_flipComp {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → ℝ) :
    QStab.E (fun x => Real.sqrt (QStab.T ρ (flipComp g) x)) =
      QStab.E (fun x => Real.sqrt (1 - QStab.T ρ g x)) := by
  simp_rw [T_flipComp]
  rw [E_eq_boolExpect, E_eq_boolExpect]
  exact boolExpect_flip (fun x => Real.sqrt (1 - QStab.T ρ g x))

/-- Coordinate-0 sections `g₀(z) = g(false :: z)` and `g₁(z) = g(true :: z)`. -/
def sec0 {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  g (Fin.cons false z)

def sec1 {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  g (Fin.cons true z)

lemma isZeroOne_sec0 {n : ℕ} {g : (Fin (n + 1) → Bool) → ℝ} (hg : IsZeroOne g) :
    IsZeroOne (sec0 g) := fun z => hg _

lemma isZeroOne_sec1 {n : ℕ} {g : (Fin (n + 1) → Bool) → ℝ} (hg : IsZeroOne g) :
    IsZeroOne (sec1 g) := fun z => hg _

lemma monotone_sec0 {n : ℕ} {g : (Fin (n + 1) → Bool) → ℝ} (hg : Monotone g) :
    Monotone (sec0 g) := by
  intro z w hzw
  apply hg
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using hzw j

lemma monotone_sec1 {n : ℕ} {g : (Fin (n + 1) → Bool) → ℝ} (hg : Monotone g) :
    Monotone (sec1 g) := by
  intro z w hzw
  apply hg
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using hzw j

lemma sec0_le_sec1 {n : ℕ} {g : (Fin (n + 1) → Bool) → ℝ} (hg : Monotone g)
    (z : Fin n → Bool) : sec0 g z ≤ sec1 g z := by
  apply hg
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

private def headTailEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    ext <;> simp
  right_inv x := by
    exact Fin.cons_self_tail x

lemma E_succ_eq {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    QStab.E g = (QStab.E (sec0 g) + QStab.E (sec1 g)) / 2 := by
  unfold QStab.E sec0 sec1
  simp only [Fintype.card_fin]
  have hsum : (∑ x : Fin (n + 1) → Bool, g x) =
      (∑ z : Fin n → Bool, g (Fin.cons false z)) +
        (∑ z : Fin n → Bool, g (Fin.cons true z)) := by
    rw [← Equiv.sum_comp (headTailEquiv n) g, Fintype.sum_prod_type]
    simp [headTailEquiv, add_comm]
  rw [hsum]
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  rw [hpow]
  ring

lemma T_succ_false {n : ℕ} (ρ : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) (z : Fin n → Bool) :
    QStab.T ρ g (Fin.cons false z) =
      ((1 + ρ) / 2) * QStab.T ρ (sec0 g) z + ((1 - ρ) / 2) * QStab.T ρ (sec1 g) z := by
  unfold QStab.T sec0 sec1
  rw [← Equiv.sum_comp (headTailEquiv n)]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ b : Bool,
      (∑ w : Fin n → Bool,
        (∏ i : Fin (n + 1),
          QStab.kfac ρ (Fin.cons (α := fun _ => Bool) false z i)
            (Fin.cons (α := fun _ => Bool) b w i)) *
          g (Fin.cons b w)) =
      QStab.kfac ρ false b *
        ∑ w : Fin n → Bool, (∏ j : Fin n, QStab.kfac ρ (z j) (w j)) * g (Fin.cons b w) := by
    intro b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ, mul_assoc]
  simp only [headTailEquiv, Equiv.coe_fn_mk, Fintype.sum_bool]
  rw [hsplit false, hsplit true]
  unfold QStab.kfac
  norm_num
  ring

lemma T_succ_true {n : ℕ} (ρ : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) (z : Fin n → Bool) :
    QStab.T ρ g (Fin.cons true z) =
      ((1 - ρ) / 2) * QStab.T ρ (sec0 g) z + ((1 + ρ) / 2) * QStab.T ρ (sec1 g) z := by
  unfold QStab.T sec0 sec1
  rw [← Equiv.sum_comp (headTailEquiv n)]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ b : Bool,
      (∑ w : Fin n → Bool,
        (∏ i : Fin (n + 1),
          QStab.kfac ρ (Fin.cons (α := fun _ => Bool) true z i)
            (Fin.cons (α := fun _ => Bool) b w i)) *
          g (Fin.cons b w)) =
      QStab.kfac ρ true b *
        ∑ w : Fin n → Bool, (∏ j : Fin n, QStab.kfac ρ (z j) (w j)) * g (Fin.cons b w) := by
    intro b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ, mul_assoc]
  simp only [headTailEquiv, Equiv.coe_fn_mk, Fintype.sum_bool]
  rw [hsplit false, hsplit true]
  unfold QStab.kfac
  norm_num
  ring

/-- 2-point noise kernel `K_ρ(u, v) = (√(pu + dv) + √(du + pv)) / 2`. -/
noncomputable def bellmanK (ρ u v : ℝ) : ℝ :=
  (Real.sqrt (((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v) +
   Real.sqrt (((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v)) / 2

lemma E_sqrt_T_succ {n : ℕ} (ρ : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) :
    QStab.E (fun x => Real.sqrt (QStab.T ρ g x)) =
      QStab.E (fun z => bellmanK ρ (QStab.T ρ (sec0 g) z) (QStab.T ρ (sec1 g) z)) := by
  rw [E_succ_eq]
  have h0 : sec0 (fun x => Real.sqrt (QStab.T ρ g x)) =
      fun z => Real.sqrt (((1 + ρ) / 2) * QStab.T ρ (sec0 g) z +
                          ((1 - ρ) / 2) * QStab.T ρ (sec1 g) z) := by
    ext z; change Real.sqrt (QStab.T ρ g (Fin.cons false z)) = _; rw [T_succ_false]
  have h1 : sec1 (fun x => Real.sqrt (QStab.T ρ g x)) =
      fun z => Real.sqrt (((1 - ρ) / 2) * QStab.T ρ (sec0 g) z +
                          ((1 + ρ) / 2) * QStab.T ρ (sec1 g) z) := by
    ext z; change Real.sqrt (QStab.T ρ g (Fin.cons true z)) = _; rw [T_succ_true]
  rw [h0, h1]
  have hsum : (fun z => bellmanK ρ (QStab.T ρ (sec0 g) z) (QStab.T ρ (sec1 g) z)) =
      fun z => (1 / 2 : ℝ) *
        (Real.sqrt (((1 + ρ) / 2) * QStab.T ρ (sec0 g) z + ((1 - ρ) / 2) * QStab.T ρ (sec1 g) z) +
         Real.sqrt (((1 - ρ) / 2) * QStab.T ρ (sec0 g) z + ((1 + ρ) / 2) * QStab.T ρ (sec1 g) z)) := by
    ext z; unfold bellmanK; ring
  rw [hsum, QStab.E_smul, QStab.E_add]
  ring

/-! ### 3. Coordinate Permutation Invariance -/

private def permCubeEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

lemma E_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : (Fin n → Bool) → ℝ) :
    QStab.E (fun x => g (x ∘ σ)) = QStab.E g := by
  unfold QStab.E
  congr 1
  exact Equiv.sum_comp (permCubeEquiv σ) g

lemma T_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ρ : ℝ) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    QStab.T ρ (fun y => g (y ∘ σ)) x = QStab.T ρ g (x ∘ σ) := by
  unfold QStab.T
  have hcomp := (Equiv.sum_comp (permCubeEquiv σ.symm)
    (fun y => (∏ i : Fin n, QStab.kfac ρ (x i) (y i)) * g (y ∘ σ))).symm
  refine hcomp.trans ?_
  apply Finset.sum_congr rfl
  intro y _
  have hy : (y ∘ σ.symm) ∘ σ = y := by ext i; simp
  simp only [permCubeEquiv, Equiv.coe_fn_mk, hy]
  congr 1
  have hprod := (Equiv.prod_comp σ (fun i => QStab.kfac ρ (x i) ((y ∘ σ.symm) i))).symm
  refine hprod.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  simp [Function.comp]

lemma monotone_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : (Fin n → Bool) → ℝ}
    (hg : Monotone g) : Monotone (fun x => g (x ∘ σ)) := by
  intro x y hxy
  exact hg (fun i => hxy (σ i))

lemma isZeroOne_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : (Fin n → Bool) → ℝ}
    (hg : IsZeroOne g) : IsZeroOne (fun x => g (x ∘ σ)) :=
  fun x => hg (x ∘ σ)

lemma isDictator_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → ℝ) :
    QStab.IsDictator (fun x => f (x ∘ σ)) ↔ QStab.IsDictator f := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · refine ⟨σ.symm i, Or.inl fun x => ?_⟩
      have h := hi (x ∘ σ.symm)
      dsimp only at h
      have hx : (x ∘ σ.symm) ∘ σ = x := by ext j; simp
      rw [hx] at h
      simpa [Function.comp] using h
    · refine ⟨σ.symm i, Or.inr fun x => ?_⟩
      have h := hi (x ∘ σ.symm)
      dsimp only at h
      have hx : (x ∘ σ.symm) ∘ σ = x := by ext j; simp
      rw [hx] at h
      simpa [Function.comp] using h
  · rintro ⟨i, hi | hi⟩
    · refine ⟨σ i, Or.inl fun x => ?_⟩
      dsimp only
      simpa [Function.comp] using hi (x ∘ σ)
    · refine ⟨σ i, Or.inr fun x => ?_⟩
      dsimp only
      simpa [Function.comp] using hi (x ∘ σ)

/-! ### 4. Bellman 2-Point Dual Certificate & Coordinate Induction -/

/-- Exact 7-parameter Bellman dual LP certificate at `(c₀, c₁)` matching
    `eval_pair_sound` / `diag_margin_on` / `small_c_over_cq1` in the Python verifiers. -/
def BellmanDualCert (U : ℝ → ℝ) (ρ c₀ c₁ : ℝ) (strict : Bool) : Prop :=
  ∃ b a₀ a₁ e₀A e₀B e₁A e₁B : ℝ,
    0 ≤ e₀A ∧ 0 ≤ e₀B ∧ 0 ≤ e₁A ∧ 0 ≤ e₁B ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      b + a₀ * u + a₁ * v +
        e₀A * (Real.sqrt u - u) + e₀B * (Real.sqrt (1 - u) - (1 - u)) +
        e₁A * (Real.sqrt v - v) + e₁B * (Real.sqrt (1 - v) - (1 - v)) ≤
      bellmanK ρ u v) ∧
    (if strict then
      U ((c₀ + c₁) / 2) <
        b + a₀ * c₀ + a₁ * c₁ +
          e₀A * (U c₀ - c₀) + e₀B * (U (1 - c₀) - (1 - c₀)) +
          e₁A * (U c₁ - c₁) + e₁B * (U (1 - c₁) - (1 - c₁))
    else
      U ((c₀ + c₁) / 2) ≤
        b + a₀ * c₀ + a₁ * c₁ +
          e₀A * (U c₀ - c₀) + e₀B * (U (1 - c₀) - (1 - c₀)) +
          e₁A * (U c₁ - c₁) + e₁B * (U (1 - c₁) - (1 - c₁)))

private lemma E_bellmanK_ge_of_dual {n : ℕ} {U : ℝ → ℝ} {ρ c₀ c₁ : ℝ} {strict : Bool}
    (hcert : BellmanDualCert U ρ c₀ c₁ strict)
    {u v : (Fin n → Bool) → ℝ}
    (hu0 : ∀ z, 0 ≤ u z) (huv : ∀ z, u z ≤ v z) (hv1 : ∀ z, v z ≤ 1)
    (hEu : QStab.E u = c₀) (hEv : QStab.E v = c₁)
    (hsu : U c₀ ≤ QStab.E (fun z => Real.sqrt (u z)))
    (hsur : U (1 - c₀) ≤ QStab.E (fun z => Real.sqrt (1 - u z)))
    (hsv : U c₁ ≤ QStab.E (fun z => Real.sqrt (v z)))
    (hsvr : U (1 - c₁) ≤ QStab.E (fun z => Real.sqrt (1 - v z))) :
    if strict then
      U ((c₀ + c₁) / 2) < QStab.E (fun z => bellmanK ρ (u z) (v z))
    else
      U ((c₀ + c₁) / 2) ≤ QStab.E (fun z => bellmanK ρ (u z) (v z)) := by
  rcases hcert with ⟨b, a₀, a₁, e₀A, e₀B, e₁A, e₁B,
    he₀A, he₀B, he₁A, he₁B, hfeas, hobj⟩
  let L : (Fin n → Bool) → ℝ := fun z =>
    b + a₀ * u z + a₁ * v z +
      e₀A * (Real.sqrt (u z) - u z) + e₀B * (Real.sqrt (1 - u z) - (1 - u z)) +
      e₁A * (Real.sqrt (v z) - v z) + e₁B * (Real.sqrt (1 - v z) - (1 - v z))
  have hEL_le : QStab.E L ≤ QStab.E (fun z => bellmanK ρ (u z) (v z)) :=
    QStab.E_mono fun z => hfeas (u z) (v z) (hu0 z) (huv z) (hv1 z)
  have hEL_eq : QStab.E L =
      b + a₀ * c₀ + a₁ * c₁ +
        e₀A * (QStab.E (fun z => Real.sqrt (u z)) - c₀) +
        e₀B * (QStab.E (fun z => Real.sqrt (1 - u z)) - (1 - c₀)) +
        e₁A * (QStab.E (fun z => Real.sqrt (v z)) - c₁) +
        e₁B * (QStab.E (fun z => Real.sqrt (1 - v z)) - (1 - c₁)) := by
    have h1 : QStab.E (fun z => Real.sqrt (u z) - u z) =
        QStab.E (fun z => Real.sqrt (u z)) - c₀ := by
      have hf : (fun z => Real.sqrt (u z) - u z) = fun z => Real.sqrt (u z) + (-1 : ℝ) * u z := by
        ext z; ring
      rw [hf, QStab.E_add, QStab.E_smul, hEu]; ring
    have h2 : QStab.E (fun z => Real.sqrt (1 - u z) - (1 - u z)) =
        QStab.E (fun z => Real.sqrt (1 - u z)) - (1 - c₀) := by
      have hf : (fun z => Real.sqrt (1 - u z) - (1 - u z)) =
          fun z => Real.sqrt (1 - u z) + ((-1 : ℝ) * 1 + u z) := by
        ext z; ring
      rw [hf, QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_const, hEu]; ring
    have h3 : QStab.E (fun z => Real.sqrt (v z) - v z) =
        QStab.E (fun z => Real.sqrt (v z)) - c₁ := by
      have hf : (fun z => Real.sqrt (v z) - v z) = fun z => Real.sqrt (v z) + (-1 : ℝ) * v z := by
        ext z; ring
      rw [hf, QStab.E_add, QStab.E_smul, hEv]; ring
    have h4 : QStab.E (fun z => Real.sqrt (1 - v z) - (1 - v z)) =
        QStab.E (fun z => Real.sqrt (1 - v z)) - (1 - c₁) := by
      have hf : (fun z => Real.sqrt (1 - v z) - (1 - v z)) =
          fun z => Real.sqrt (1 - v z) + ((-1 : ℝ) * 1 + v z) := by
        ext z; ring
      rw [hf, QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_const, hEv]; ring
    have hL : L = fun z =>
        (b * 1 + a₀ * u z) + (a₁ * v z +
          (e₀A * (Real.sqrt (u z) - u z) + e₀B * (Real.sqrt (1 - u z) - (1 - u z)) +
           (e₁A * (Real.sqrt (v z) - v z) + e₁B * (Real.sqrt (1 - v z) - (1 - v z))))) := by
      ext z; dsimp [L]; ring
    rw [hL]
    simp only [QStab.E_add, QStab.E_smul, QStab.E_const, hEu, hEv, h1, h2, h3, h4]
    ring
  have hcomp :
      b + a₀ * c₀ + a₁ * c₁ +
        e₀A * (U c₀ - c₀) + e₀B * (U (1 - c₀) - (1 - c₀)) +
        e₁A * (U c₁ - c₁) + e₁B * (U (1 - c₁) - (1 - c₁)) ≤ QStab.E L := by
    rw [hEL_eq]
    have t1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hsu c₀) he₀A
    have t2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hsur (1 - c₀)) he₀B
    have t3 := mul_le_mul_of_nonneg_left (sub_le_sub_right hsv c₁) he₁A
    have t4 := mul_le_mul_of_nonneg_left (sub_le_sub_right hsvr (1 - c₁)) he₁B
    linarith
  cases strict
  · exact le_trans hobj (le_trans hcomp hEL_le)
  · exact lt_of_lt_of_le hobj (le_trans hcomp hEL_le)

/-- Main coordinate-induction lemma: for any `n : ℕ` and any monotone `{0, 1}`-valued
    `g : (Fin n → Bool) → ℝ`, `U (E g) ≤ E (√(T_ρ g))`. -/
theorem E_sqrt_T_ge_U_of_monotone {U : ℝ → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hU0 : U 0 ≤ 0) (hU1 : U 1 ≤ 1) (hU_half : U (1 / 2) = hRho ρ)
    (hBellman : ∀ c₀ c₁ : ℝ, 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
      BellmanDualCert U ρ c₀ c₁ false) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ),
      IsZeroOne g → Monotone g → U (QStab.E g) ≤ QStab.E (fun x => Real.sqrt (QStab.T ρ g x)) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  intro n
  induction n with
  | zero =>
    intro g hg _
    let x0 : Fin 0 → Bool := fun i => Fin.elim0 i
    have hg_const : g = fun _ => g x0 := funext fun y => by
      have : y = x0 := funext fun i => Fin.elim0 i
      rw [this]
    have hE : QStab.E g = g x0 := by rw [hg_const, QStab.E_const]
    have hT : ∀ x, QStab.T ρ g x = g x0 := fun x => by rw [hg_const, QStab.T_const]
    simp_rw [hT, QStab.E_const, hE]
    rcases hg x0 with h | h <;> rw [h]
    · simpa using hU0
    · simpa using hU1
  | succ n ih =>
    intro g hg hmono
    let g0 := sec0 g
    let g1 := sec1 g
    have hg0_zo := isZeroOne_sec0 hg
    have hg1_zo := isZeroOne_sec1 hg
    have hg0_m := monotone_sec0 hmono
    have hg1_m := monotone_sec1 hmono
    have hg0_le_g1 : ∀ z, g0 z ≤ g1 z := sec0_le_sec1 hmono
    set c0 := QStab.E g0
    set c1 := QStab.E g1
    have hEg : QStab.E g = (c0 + c1) / 2 := E_succ_eq g
    have hc0_nn : 0 ≤ c0 := by
      rw [← QStab.E_const (ι := Fin n) 0]
      exact QStab.E_mono fun z => (isZeroOne_bounds hg0_zo z).1
    have hc1_le1 : c1 ≤ 1 := by
      rw [← QStab.E_const (ι := Fin n) 1]
      exact QStab.E_mono fun z => (isZeroOne_bounds hg1_zo z).2
    have hc0_le_c1 : c0 ≤ c1 := QStab.E_mono hg0_le_g1
    rw [hEg, E_sqrt_T_succ]
    rcases eq_or_lt_of_le hc0_le_c1 with hceq | hclt
    · have hgeq : ∀ z, g0 z = g1 z := eq_of_le_of_E_eq hg0_le_g1 hceq
      have hTeq : ∀ z, QStab.T ρ g0 z = QStab.T ρ g1 z := fun z => by
        have : g0 = g1 := funext hgeq
        rw [this]
      have hKeq : (fun z => bellmanK ρ (QStab.T ρ g0 z) (QStab.T ρ g1 z)) =
          fun z => Real.sqrt (QStab.T ρ g0 z) := by
        ext z
        rw [← hTeq z]
        unfold bellmanK
        have hsum : ((1 + ρ) / 2) * QStab.T ρ g0 z + ((1 - ρ) / 2) * QStab.T ρ g0 z =
            QStab.T ρ g0 z := by ring
        have hsum2 : ((1 - ρ) / 2) * QStab.T ρ g0 z + ((1 + ρ) / 2) * QStab.T ρ g0 z =
            QStab.T ρ g0 z := by ring
        rw [hsum, hsum2]
        ring
      rw [hKeq, ← hceq, show (c0 + c0) / 2 = c0 by ring]
      exact ih g0 hg0_zo hg0_m
    · by_cases h01 : c0 = 0 ∧ c1 = 1
      · rcases h01 with ⟨hc0_0, hc1_1⟩
        have hg0_zero : ∀ z, g0 z = 0 :=
          E_eq_zero_imp_eq_zero (fun z => (isZeroOne_bounds hg0_zo z).1) hc0_0
        have hg1_one : ∀ z, g1 z = 1 :=
          E_eq_one_imp_eq_one (fun z => (isZeroOne_bounds hg1_zo z).2) hc1_1
        have hT0 : ∀ z, QStab.T ρ g0 z = 0 := fun z => by
          have : g0 = fun _ => (0 : ℝ) := funext hg0_zero
          rw [this, QStab.T_const]
        have hT1 : ∀ z, QStab.T ρ g1 z = 1 := fun z => by
          have : g1 = fun _ => (1 : ℝ) := funext hg1_one
          rw [this, QStab.T_const]
        have hK01 : (fun z => bellmanK ρ (QStab.T ρ g0 z) (QStab.T ρ g1 z)) =
            fun _ => hRho ρ := by
          ext z
          rw [hT0 z, hT1 z]
          unfold bellmanK hRho
          norm_num
          ring
        rw [hK01, QStab.E_const, hc0_0, hc1_1, show (0 + 1 : ℝ) / 2 = 1 / 2 by norm_num, hU_half]
      · have hcert := hBellman c0 c1 hc0_nn hclt hc1_le1 h01
        have hEu : QStab.E (QStab.T ρ g0) = c0 := QStab.E_T ρ g0
        have hEv : QStab.E (QStab.T ρ g1) = c1 := QStab.E_T ρ g1
        have hsu : U c0 ≤ QStab.E (fun z => Real.sqrt (QStab.T ρ g0 z)) :=
          ih g0 hg0_zo hg0_m
        have hsur : U (1 - c0) ≤ QStab.E (fun z => Real.sqrt (1 - QStab.T ρ g0 z)) := by
          rw [← E_sqrt_T_flipComp, ← E_flipComp g0]
          exact ih (flipComp g0) (isZeroOne_flipComp hg0_zo) (monotone_flipComp hg0_m)
        have hsv : U c1 ≤ QStab.E (fun z => Real.sqrt (QStab.T ρ g1 z)) :=
          ih g1 hg1_zo hg1_m
        have hsvr : U (1 - c1) ≤ QStab.E (fun z => Real.sqrt (1 - QStab.T ρ g1 z)) := by
          rw [← E_sqrt_T_flipComp, ← E_flipComp g1]
          exact ih (flipComp g1) (isZeroOne_flipComp hg1_zo) (monotone_flipComp hg1_m)
        exact E_bellmanK_ge_of_dual hcert
          (fun z => (isZeroOne_T_bounds hρ_abs hg0_zo z).1)
          (fun z => T_mono_of_le hρ_abs hg0_le_g1 z)
          (fun z => (isZeroOne_T_bounds hρ_abs hg1_zo z).2)
          hEu hEv hsu hsur hsv hsvr

private lemma exists_active_coord_of_nonconst {n : ℕ} {g : (Fin n → Bool) → ℝ}
    (hnc : ∃ x y, g x ≠ g y) :
    ∃ i : Fin n, ∃ x : Fin n → Bool,
      g (Function.update x i false) ≠ g (Function.update x i true) := by
  rcases hnc with ⟨x, y, hxy⟩
  induction n with
  | zero =>
    exfalso
    have : x = y := funext fun i => Fin.elim0 i
    exact hxy (congrArg g this)
  | succ n _ =>
    let P : (k : ℕ) → k ≤ n + 1 → (Fin (n + 1) → Bool) := fun k _ j =>
      if (j : ℕ) < k then y j else x j
    have hP0 : P 0 (Nat.zero_le _) = x := by
      ext j; simp [P]
    have hPn : P (n + 1) le_rfl = y := by
      ext j; simp [P, j.isLt]
    have hex : ∃ k : Fin (n + 1),
        g (P k.1 k.2.le) ≠ g (P (k.1 + 1) k.2) := by
      by_contra h
      push_neg at h
      have hconst : ∀ k (hk : k ≤ n + 1), g (P k hk) = g x := by
        intro k
        induction k with
        | zero => intro _; rw [hP0]
        | succ k ihk =>
          intro hk
          have hk0 : k < n + 1 := hk
          have hstep := h ⟨k, hk0⟩
          have hprev := ihk hk0.le
          exact hstep.symm.trans hprev
      exact hxy (by rw [← hPn, hconst (n + 1) le_rfl])
    rcases hex with ⟨k, hk⟩
    have hupd_eq : ∀ j : Fin (n + 1), j ≠ k → P (k.1 + 1) k.2 j = P k.1 k.2.le j := by
      intro j hjk
      dsimp [P]
      have hne : (j : ℕ) ≠ k.1 := fun h => hjk (Fin.ext h)
      have hiff : (j : ℕ) < k.1 + 1 ↔ (j : ℕ) < k.1 := by omega
      simp [hiff]
    let z := P k.1 k.2.le
    have hP_upd : P (k.1 + 1) k.2 = Function.update z k (y k) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [P]
      · simp [Function.update_of_ne hjk, hupd_eq j hjk, z]
    have hz_upd : z = Function.update z k (x k) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [z, P]
      · simp [Function.update_of_ne hjk]
    have hne : g (Function.update z k (x k)) ≠ g (Function.update z k (y k)) := by
      rwa [← hz_upd, ← hP_upd]
    cases hxk : x k <;> cases hyk : y k <;> rw [hxk, hyk] at hne
    · exact absurd rfl hne
    · exact ⟨k, z, hne⟩
    · exact ⟨k, z, hne.symm⟩
    · exact absurd rfl hne

/-- Strictness for balanced non-dictator monotone `{0, 1}`-valued functions (`n ≥ 1`). -/
theorem E_sqrt_T_gt_hRho_of_balanced_nonDictator {U : ℝ → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hU0 : U 0 ≤ 0) (hU1 : U 1 ≤ 1) (hU_half : U (1 / 2) = hRho ρ)
    (hBellman : ∀ c₀ c₁ : ℝ, 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
      BellmanDualCert U ρ c₀ c₁ false)
    (hBellman_bal : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 / 2 →
      BellmanDualCert U ρ c₀ (1 - c₀) true)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Bool) → ℝ}
    (hg : IsZeroOne g) (hmono : Monotone g)
    (hbal : QStab.E g = 1 / 2)
    (hnd : ¬ QStab.IsDictator (fun x => 2 * g x - 1)) :
    hRho ρ < QStab.E (fun x => Real.sqrt (QStab.T ρ g x)) := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hnc : ∃ x y, g x ≠ g y := by
    by_contra h
    push_neg at h
    let x0 : Fin (m + 1) → Bool := fun _ => false
    have hc : g = fun _ => g x0 := funext fun y => h y x0
    have hE : QStab.E g = g x0 := by rw [hc, QStab.E_const]
    rcases hg x0 with h0 | h1 <;> linarith
  obtain ⟨i, x0, hact⟩ := exists_active_coord_of_nonconst hnc
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
  let g' : (Fin (m + 1) → Bool) → ℝ := fun x => g (x ∘ σ)
  have hg'_zo : IsZeroOne g' := isZeroOne_perm σ hg
  have hg'_m : Monotone g' := monotone_perm σ hmono
  have hg'_bal : QStab.E g' = 1 / 2 := by rw [E_perm, hbal]
  have hg'_nd : ¬ QStab.IsDictator (fun x => 2 * g' x - 1) := by
    intro hd
    apply hnd
    have hfun : (fun x => 2 * g' x - 1) = fun x => (fun y => 2 * g y - 1) (x ∘ σ) := rfl
    rw [hfun, isDictator_perm_iff σ (fun y => 2 * g y - 1)] at hd
    exact hd
  have hE_eq : QStab.E (fun x => Real.sqrt (QStab.T ρ g' x)) =
      QStab.E (fun x => Real.sqrt (QStab.T ρ g x)) := by
    have h1 : (fun x => Real.sqrt (QStab.T ρ g' x)) =
        fun x => (fun y => Real.sqrt (QStab.T ρ g y)) (x ∘ σ) := by
      ext x; rw [T_perm]
    rw [h1, E_perm σ (fun y => Real.sqrt (QStab.T ρ g y))]
  rw [← hE_eq]
  let g0 := sec0 g'
  let g1 := sec1 g'
  have hg0_zo := isZeroOne_sec0 hg'_zo
  have hg1_zo := isZeroOne_sec1 hg'_zo
  have hg0_m := monotone_sec0 hg'_m
  have hg1_m := monotone_sec1 hg'_m
  have hg0_le_g1 : ∀ z, g0 z ≤ g1 z := sec0_le_sec1 hg'_m
  have hne01 : g0 ≠ g1 := by
    intro heq
    apply hact
    let z : Fin m → Bool := fun j => x0 (σ j.succ)
    have hz_cons : ∀ b : Bool,
        (Fin.cons (α := fun _ => Bool) b z) ∘ σ = Function.update x0 i b := by
      intro b
      ext j
      by_cases hji : j = i
      · subst hji; simp [σ, Function.comp]
      · have hsne : σ j ≠ 0 := by
          intro h0
          apply hji
          calc j = σ.symm (σ j) := (σ.symm_apply_apply j).symm
            _ = σ.symm 0 := by rw [h0]
            _ = i := by simp [σ]
        obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hsne
        have hk' : j = σ k.succ := by
          have := congrArg σ.symm hk
          simpa [σ] using this.symm
        have h1 : (Fin.cons (α := fun _ => Bool) b z) (σ j) = z k := by
          rw [← hk, Fin.cons_succ]
        have h2 : z k = x0 j := by
          dsimp [z]
          rw [← hk']
        rw [Function.comp_apply, h1, h2, Function.update_of_ne hji]
    have h0' := congrFun heq z
    dsimp [g0, g1, sec0, sec1, g'] at h0'
    rw [hz_cons false, hz_cons true] at h0'
    exact h0'
  set c0 := QStab.E g0
  set c1 := QStab.E g1
  have hc0_nn : 0 ≤ c0 := by
    rw [← QStab.E_const (ι := Fin m) 0]
    exact QStab.E_mono fun z => (isZeroOne_bounds hg0_zo z).1
  have hc1_le1 : c1 ≤ 1 := by
    rw [← QStab.E_const (ι := Fin m) 1]
    exact QStab.E_mono fun z => (isZeroOne_bounds hg1_zo z).2
  have hc_sum : c0 + c1 = 1 := by
    have h := E_succ_eq g'
    rw [hg'_bal] at h
    linarith
  have hc0_lt_c1 : c0 < c1 := by
    have hle := QStab.E_mono hg0_le_g1
    rcases eq_or_lt_of_le hle with hceq | hclt
    · exfalso; exact hne01 (funext (eq_of_le_of_E_eq hg0_le_g1 hceq))
    · exact hclt
  have hc0_pos : 0 < c0 := by
    by_contra hle0
    have hc0_0 : c0 = 0 := le_antisymm (not_lt.mp hle0) hc0_nn
    have hc1_1 : c1 = 1 := by linarith
    have hg0_zero : ∀ z, g0 z = 0 :=
      E_eq_zero_imp_eq_zero (fun z => (isZeroOne_bounds hg0_zo z).1) hc0_0
    have hg1_one : ∀ z, g1 z = 1 :=
      E_eq_one_imp_eq_one (fun z => (isZeroOne_bounds hg1_zo z).2) hc1_1
    apply hg'_nd
    refine ⟨0, Or.inl fun x => ?_⟩
    have hx := Fin.cons_self_tail x
    rw [← hx]
    cases hx0 : x 0
    · have h0 := hg0_zero (Fin.tail x)
      dsimp [g0, sec0] at h0
      dsimp only
      rw [h0]; simp [QStab.sgn]
    · have h1 := hg1_one (Fin.tail x)
      dsimp [g1, sec1] at h1
      dsimp only
      rw [h1]; simp [QStab.sgn]; norm_num
  have hc0_half : c0 < 1 / 2 := by linarith
  have hc1_eq : c1 = 1 - c0 := by linarith
  have hih := E_sqrt_T_ge_U_of_monotone hρ0 hρ1 hU0 hU1 hU_half hBellman m
  have hcert := hBellman_bal c0 hc0_pos hc0_half
  have hEu : QStab.E (QStab.T ρ g0) = c0 := QStab.E_T ρ g0
  have hEv : QStab.E (QStab.T ρ g1) = 1 - c0 := by rw [← hc1_eq]; exact QStab.E_T ρ g1
  have hsu : U c0 ≤ QStab.E (fun z => Real.sqrt (QStab.T ρ g0 z)) := hih g0 hg0_zo hg0_m
  have hsur : U (1 - c0) ≤ QStab.E (fun z => Real.sqrt (1 - QStab.T ρ g0 z)) := by
    rw [← E_sqrt_T_flipComp, ← E_flipComp g0]
    exact hih (flipComp g0) (isZeroOne_flipComp hg0_zo) (monotone_flipComp hg0_m)
  have hsv : U (1 - c0) ≤ QStab.E (fun z => Real.sqrt (QStab.T ρ g1 z)) := by
    rw [← hc1_eq]; exact hih g1 hg1_zo hg1_m
  have hsvr : U (1 - (1 - c0)) ≤ QStab.E (fun z => Real.sqrt (1 - QStab.T ρ g1 z)) := by
    rw [← hc1_eq, ← E_sqrt_T_flipComp, ← E_flipComp g1]
    exact hih (flipComp g1) (isZeroOne_flipComp hg1_zo) (monotone_flipComp hg1_m)
  have hstrict := E_bellmanK_ge_of_dual hcert
    (fun z => (isZeroOne_T_bounds hρ_abs hg0_zo z).1)
    (fun z => T_mono_of_le hρ_abs hg0_le_g1 z)
    (fun z => (isZeroOne_T_bounds hρ_abs hg1_zo z).2)
    hEu hEv hsu hsur hsv hsvr
  change U ((c0 + (1 - c0)) / 2) < _ at hstrict
  rw [show (c0 + (1 - c0)) / 2 = 1 / 2 by ring, hU_half] at hstrict
  rw [E_sqrt_T_succ]
  exact hstrict

/-! ### 5. Main `MflConj39.Conj39At` Bridge Theorems -/

private lemma isDictator_of_reflectMask {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → ℝ} {m : ι → Bool}
    (hm : ∀ x, g x = f (QStab.reflectMask m x))
    (hd : QStab.IsDictator g) : QStab.IsDictator f := by
  have hfx : ∀ x, f x = g (QStab.reflectMask m x) := fun x => by
    have := hm (QStab.reflectMask m x)
    rw [QStab.reflectMask_reflectMask] at this
    exact this.symm
  have hsgn_xor : ∀ a b : Bool, QStab.sgn (xor a b) = if b then -QStab.sgn a else QStab.sgn a := by
    intro a b; cases a <;> cases b <;> simp [QStab.sgn]
  rcases hd with ⟨i, hi | hi⟩
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp

private lemma tsallisHalfMI_dictator_eq {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → Bool} (hdict : isDictator g ∨ isAntiDictator g) :
    MflConj39.tsallisHalfMI ρ g = MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) := by
  have hf_dict : QStab.IsDictator (boolToSigned g) := (isDictator_iff_qstab g).mp hdict
  obtain ⟨_, hbal⟩ := hf_dict.isBoolean_and_balanced
  have hT : ∀ x, QStab.Spec.D (QStab.T ρ (boolToSigned g) x) = QStab.Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf_dict
    · have hfe : boolToSigned g = fun y => QStab.sgn (y i) := funext hi
      rw [hfe, QStab.T_sgn]
      rcases QStab.sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, QStab.D_neg]
    · have hfe : boolToSigned g = fun y => (-1 : ℝ) * QStab.sgn (y i) := by
        ext y; rw [hi y]; ring
      rw [hfe, QStab.T_smul, QStab.T_sgn]
      rcases QStab.sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, QStab.D_neg]
  have hgap := conj39_gap_eq_deficit_of_balanced hρ hbal
  rw [spec_deficit_eq] at hgap
  have hED : QStab.E (fun x => QStab.Spec.D (QStab.T ρ (boolToSigned g) x)) = QStab.Spec.D ρ := by
    simp_rw [hT, QStab.E_const]
  rw [hED, QStab.D_abs, sub_self, mul_zero] at hgap
  linarith

/-- **Main Regime II Bellman Coordinate-Induction Theorem (`ρ > 0`)**:
    Bridges clean real-valued supersolution hypotheses on `U : ℝ → ℝ` at fixed `ρ ∈ (0, 1)`
    directly to `MflConj39.Conj39At n ρ` for `1 ≤ n`. -/
theorem conj39At_of_bellmanDual {U : ℝ → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hU0 : U 0 ≤ 0) (hU1 : U 1 ≤ 1) (hU_half : U (1 / 2) = hRho ρ)
    (hU_1d : ∀ c : ℝ, 0 < c → c < 1 → c ≠ 1 / 2 →
      Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho ρ - 1) <
        U c + U (1 - c) - 1)
    (hBellman : ∀ c₀ c₁ : ℝ, 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
      BellmanDualCert U ρ c₀ c₁ false)
    (hBellman_bal : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 / 2 →
      BellmanDualCert U ρ c₀ (1 - c₀) true)
    {n : ℕ} (hn : 1 ≤ n) :
    MflConj39.Conj39At n ρ := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  have habs_ρ : |ρ| = ρ := abs_of_pos hρ0
  have hD_rho : QStab.Spec.D ρ = 2 * hRho ρ := (two_mul_hRho_eq_D hρ_abs).symm
  have hh_lt : 2 * hRho ρ < Real.sqrt 2 := by
    have := hRho_lt_half_sqrt2 hρ0 hρ1
    linarith
  have hmain : ∀ g : (Fin n → Bool) → Bool,
      MflConj39.tsallisHalfMI ρ g ≤ MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) ∧
      (MflConj39.tsallisHalfMI ρ g = MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) →
        MflConj39.isDictator g ∨ MflConj39.isAntiDictator g) := by
    intro g
    let f : (Fin n → Bool) → ℝ := boolToSigned g
    have hfB : QStab.IsBoolean f := isBoolean_boolToSigned g
    obtain ⟨h, hhB, hhM, hhE, hhle, hheq⟩ := QStab.compression_main hfB hρ0.le hρ1.le
    let gh : (Fin n → Bool) → ℝ := fun x => (1 + h x) / 2
    have hgh_zo : IsZeroOne gh := isZeroOne_half_add hhB
    have hgh_m : Monotone gh := monotone_half_add hhM
    have hT_gh : ∀ x, QStab.T ρ gh x = (1 + QStab.T ρ h x) / 2 := fun x => by
      have hfun : gh = fun y => (1 / 2 : ℝ) + (1 / 2 : ℝ) * h y := by
        ext y; dsimp [gh]; ring
      rw [hfun, QStab.T_add, QStab.T_const, QStab.T_smul]
      ring
    have hD_Th : QStab.E (fun x => QStab.Spec.D (QStab.T ρ h x)) =
        QStab.E (fun x => Real.sqrt (QStab.T ρ gh x)) +
          QStab.E (fun x => Real.sqrt (1 - QStab.T ρ gh x)) := by
      have hfun : (fun x => QStab.Spec.D (QStab.T ρ h x)) =
          fun x => Real.sqrt (QStab.T ρ gh x) + Real.sqrt (1 - QStab.T ρ gh x) := by
        ext x
        have hTb : |QStab.T ρ h x| ≤ 1 :=
          QStab.abs_T_le_one hρ_abs (fun y => by rcases hhB y with hy | hy <;> simp [hy]) x
        rw [QStab.D_eq_add_sqrt hTb, hT_gh x]
        congr 2
        ring
      rw [hfun, QStab.E_add]
    set c : ℝ := QStab.E gh
    have hc_eq : c = (1 + QStab.E h) / 2 := by
      have hfun : gh = fun y => (1 / 2 : ℝ) + (1 / 2 : ℝ) * h y := by
        ext y; dsimp [gh]; ring
      dsimp [c]
      rw [hfun, QStab.E_add, QStab.E_const, QStab.E_smul]
      ring
    have hc0 : 0 ≤ c := by
      dsimp [c]
      rw [← QStab.E_const (ι := Fin n) 0]
      exact QStab.E_mono fun x => (isZeroOne_bounds hgh_zo x).1
    have hc1 : c ≤ 1 := by
      dsimp [c]
      rw [← QStab.E_const (ι := Fin n) 1]
      exact QStab.E_mono fun x => (isZeroOne_bounds hgh_zo x).2
    have hEh_abs : |QStab.E h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hD_Ef : QStab.Spec.D (QStab.E f) = Real.sqrt c + Real.sqrt (1 - c) := by
      rw [← hhE, QStab.D_eq_add_sqrt hEh_abs, hc_eq]
      congr 2
      ring
    have hih := E_sqrt_T_ge_U_of_monotone hρ0 hρ1 hU0 hU1 hU_half hBellman n
    have hU_lb : U c + U (1 - c) ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ h x)) := by
      rw [hD_Th]
      have h1 := hih gh hgh_zo hgh_m
      have h2 : U (1 - c) ≤ QStab.E (fun x => Real.sqrt (1 - QStab.T ρ gh x)) := by
        rw [← E_sqrt_T_flipComp, ← E_flipComp gh]
        exact hih (flipComp gh) (isZeroOne_flipComp hgh_zo) (monotone_flipComp hgh_m)
      linarith
    have hgap := conj39_gap_eq_D hρ_abs g
    rw [habs_ρ] at hgap
    by_cases h01 : c = 0 ∨ c = 1
    · have hD_Th_eq : QStab.E (fun x => QStab.Spec.D (QStab.T ρ h x)) = 1 := by
        rw [hD_Th]
        rcases h01 with hc_0 | hc_1
        · have hz : ∀ y, gh y = 0 :=
            E_eq_zero_imp_eq_zero (fun y => (isZeroOne_bounds hgh_zo y).1) hc_0
          have hT0 : ∀ x, QStab.T ρ gh x = 0 := fun x => by
            have : gh = fun _ => (0 : ℝ) := funext hz
            rw [this, QStab.T_const]
          simp [hT0, QStab.E_const]
        · have ho : ∀ y, gh y = 1 :=
            E_eq_one_imp_eq_one (fun y => (isZeroOne_bounds hgh_zo y).2) hc_1
          have hT1 : ∀ x, QStab.T ρ gh x = 1 := fun x => by
            have : gh = fun _ => (1 : ℝ) := funext ho
            rw [this, QStab.T_const]
          simp [hT1, QStab.E_const]
      have hD_Ef_eq : QStab.Spec.D (QStab.E f) = 1 := by
        rw [hD_Ef]
        rcases h01 with hc_0 | hc_1
        · rw [hc_0]; norm_num
        · rw [hc_1]; norm_num
      have hstrict : MflConj39.tsallisHalfMI ρ g <
          MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) := by
        rw [habs_ρ]
        linarith
      exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne⟩
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (fun h => h01 (Or.inl h.symm))
      have hc_lt1 : c < 1 := lt_of_le_of_ne hc1 (fun h => h01 (Or.inr h))
      by_cases hhalf : c = 1 / 2
      · have hU_half2 : U c + U (1 - c) = 2 * hRho ρ := by
          rw [hhalf, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hU_half]
          ring
        have hD_Ef_half : QStab.Spec.D (QStab.E f) = Real.sqrt 2 := by
          rw [← hhE]
          have : QStab.E h = 0 := by linarith [hc_eq, hhalf]
          rw [this, QStab.D_zero]
        have hineq : MflConj39.tsallisHalfMI ρ g ≤
            MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) := by
          rw [habs_ρ]; linarith
        refine ⟨hineq, fun heq_ts => ?_⟩
        rw [habs_ρ] at heq_ts
        have hED_eq : QStab.E (fun x => QStab.Spec.D (QStab.T ρ h x)) =
            QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) := by linarith
        have hsqrt1_ge : hRho ρ ≤ QStab.E (fun x => Real.sqrt (QStab.T ρ gh x)) := by
          have := hih gh hgh_zo hgh_m
          have hEc : QStab.E gh = c := rfl
          rwa [hEc, hhalf, hU_half] at this
        have hsqrt2_ge : hRho ρ ≤ QStab.E (fun x => Real.sqrt (1 - QStab.T ρ gh x)) := by
          have := hih (flipComp gh) (isZeroOne_flipComp hgh_zo) (monotone_flipComp hgh_m)
          rw [E_flipComp, E_sqrt_T_flipComp] at this
          have h1c : 1 - c = 1 / 2 := by linarith
          rwa [h1c, hU_half] at this
        have hsqrt1_eq : QStab.E (fun x => Real.sqrt (QStab.T ρ gh x)) = hRho ρ := by
          linarith
        have hgh_bal : QStab.E gh = 1 / 2 := by linarith
        have hh_eq_gh : (fun x => 2 * gh x - 1) = h := by
          ext x; dsimp [gh]; ring
        have hh_dict : QStab.IsDictator h := by
          by_contra hnd
          rw [← hh_eq_gh] at hnd
          have hlt := E_sqrt_T_gt_hRho_of_balanced_nonDictator hρ0 hρ1 hU0 hU1 hU_half
            hBellman hBellman_bal hn hgh_zo hgh_m hgh_bal hnd
          linarith
        obtain ⟨m, hm⟩ := hheq hρ0 hρ1 hED_eq
        exact (isDictator_iff_qstab g).mpr (isDictator_of_reflectMask hm hh_dict)
      · have h1d := hU_1d c hc_pos hc_lt1 hhalf
        have hstrict : MflConj39.tsallisHalfMI ρ g <
            MflConj39.bFun (1 / 2) - MflConj39.bFun ((1 - |ρ|) / 2) := by
          rw [habs_ρ]
          linarith
        exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne⟩
  exact ⟨fun g => (hmain g).1, fun _ _ _ g => ⟨(hmain g).2, fun hdict => tsallisHalfMI_dictator_eq hρ_abs hdict⟩⟩

/-- Symmetry-extended `MflConj39.Conj39At n ρ` for `0 < |ρ| < 1` from a positive-`ρ`
    Bellman supersolution `U` at `|ρ|`. -/
theorem conj39At_of_bellmanDual_abs {U : ℝ → ℝ} {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    (hU0 : U 0 ≤ 0) (hU1 : U 1 ≤ 1) (hU_half : U (1 / 2) = hRho |ρ|)
    (hU_1d : ∀ c : ℝ, 0 < c → c < 1 → c ≠ 1 / 2 →
      Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho |ρ| - 1) <
        U c + U (1 - c) - 1)
    (hBellman : ∀ c₀ c₁ : ℝ, 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
      BellmanDualCert U |ρ| c₀ c₁ false)
    (hBellman_bal : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 / 2 →
      BellmanDualCert U |ρ| c₀ (1 - c₀) true)
    {n : ℕ} (hn : 1 ≤ n) :
    MflConj39.Conj39At n ρ := by
  have hpos := conj39At_of_bellmanDual hρ0 hρ1 hU0 hU1 hU_half hU_1d hBellman hBellman_bal hn
  rcases le_or_gt 0 ρ with hnn | hneg
  · rwa [abs_of_nonneg hnn] at hpos
  · rw [abs_of_neg hneg] at hpos
    exact (MflConj39.conj39At_neg_iff n ρ).mp hpos

end MflConj39MidRhoBase
