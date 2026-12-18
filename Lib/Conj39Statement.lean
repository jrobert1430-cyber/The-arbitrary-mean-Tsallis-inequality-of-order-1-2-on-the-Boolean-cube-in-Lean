/-
  Formal Statement of Conjecture 3.9 (`conj:tsallis_half`, Javanmard–Mirrokni–Woodruff
  arXiv:2612.11578): Order-1/2 Tsallis Mutual Information Inequality for Arbitrary-Mean
  Boolean Functions on the Discrete Hypercube `{-1, 1}^n` (`Fin n → Bool`).

  Imports only `Mathlib` (decoupled TCB statement layer, zero cert/internal dependencies).
  Includes:
    1. `s1(p) = √p + √(1 - p) - 1` and `bFun(p) = 2 * s1(p)`.
    2. Hypercube expectation `boolExpect`, Bonami–Beckner noise kernel `noiseKernel`
       and operator `noiseOp`, and `tsallisHalfMI ρ g = bFun(E[g]) - E[bFun(T_ρ g)]`.
    3. Dictator/anti-dictator predicates, `Conj39IneqAt`, `Conj39EqAt`, `Conj39At`,
       and `Conj39Statement`.
    4. Exact `ρ ↔ -ρ` symmetry (`conj39At_neg_iff`) and boundary cases `ρ = 0`, `|ρ| = 1`.
-/

import Mathlib

namespace MflConj39

/-! ### 1. Symmetric Order-1/2 Tsallis Entropy Kernel `s₁` and `b` -/

/-- Symmetric order-1/2 Tsallis entropy kernel `s₁(p) = √p + √(1 - p) - 1`. -/
noncomputable def s1 (p : ℝ) : ℝ :=
  Real.sqrt p + Real.sqrt (1 - p) - 1

/-- Scaled order-1/2 Tsallis entropy `b(p) = 2 * s₁(p) = 2 * (√p + √(1 - p) - 1)`. -/
noncomputable def bFun (p : ℝ) : ℝ :=
  2 * s1 p

lemma bFun_eq (p : ℝ) : bFun p = 2 * (Real.sqrt p + Real.sqrt (1 - p) - 1) := rfl

lemma s1_symm (p : ℝ) : s1 (1 - p) = s1 p := by
  unfold s1
  rw [sub_sub_cancel]
  ring

lemma bFun_symm (p : ℝ) : bFun (1 - p) = bFun p := by
  unfold bFun
  rw [s1_symm]

@[simp] lemma s1_zero : s1 0 = 0 := by
  unfold s1
  norm_num

@[simp] lemma s1_one : s1 1 = 0 := by
  unfold s1
  norm_num

@[simp] lemma bFun_zero : bFun 0 = 0 := by
  unfold bFun
  simp

@[simp] lemma bFun_one : bFun 1 = 0 := by
  unfold bFun
  simp

lemma s1_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ s1 p := by
  unfold s1
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hsq1 : p ≤ Real.sqrt p := by
    have h : p ^ 2 ≤ p := by nlinarith
    calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp0).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt h
  have hsq2 : 1 - p ≤ Real.sqrt (1 - p) := by
    have h : (1 - p) ^ 2 ≤ 1 - p := by nlinarith
    calc 1 - p = Real.sqrt ((1 - p) ^ 2) := (Real.sqrt_sq h1p0).symm
      _ ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt h
  linarith

lemma bFun_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ bFun p := by
  unfold bFun
  linarith [s1_nonneg hp0 hp1]

lemma s1_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : s1 p ≤ s1 (1 / 2) := by
  unfold s1
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hprod_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hsqrt_prod : Real.sqrt (p * (1 - p)) ≤ 1 / 2 := by
    calc Real.sqrt (p * (1 - p)) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hsq_sum : (Real.sqrt p + Real.sqrt (1 - p)) ^ 2 ≤ 2 := by
    have h1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
    have h2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1p0
    have hm : Real.sqrt p * Real.sqrt (1 - p) = Real.sqrt (p * (1 - p)) :=
      (Real.sqrt_mul hp0 (1 - p)).symm
    nlinarith [h1, h2, hm, hsqrt_prod]
  have hle_sqrt2 : Real.sqrt p + Real.sqrt (1 - p) ≤ Real.sqrt 2 := by
    calc Real.sqrt p + Real.sqrt (1 - p)
        = Real.sqrt ((Real.sqrt p + Real.sqrt (1 - p)) ^ 2) :=
          (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg (1 - p)))).symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq_sum
  have hhalf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 - 1 / 2 : ℝ) = Real.sqrt 2 := by
    have h1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h1]
    have hsq : (Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 / 2 : ℝ)) ^ 2 = 2 := by
      have : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    calc Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 / 2 : ℝ)
        = Real.sqrt ((Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 / 2 : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt 2 := by rw [hsq]
  linarith

lemma bFun_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : bFun p ≤ bFun (1 / 2) := by
  unfold bFun
  linarith [s1_le_half hp0 hp1]

/-! ### 2. Boolean Functions, Hypercube Expectation, and Noise Operator `T_ρ` -/

/-- `{0, 1}`-valued real embedding of a Boolean function `g : (Fin n → Bool) → Bool`. -/
def boolToReal {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℝ :=
  if g x then 1 else 0

lemma boolToReal_nonneg {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    0 ≤ boolToReal g x := by
  unfold boolToReal
  split_ifs <;> norm_num

lemma boolToReal_le_one {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolToReal g x ≤ 1 := by
  unfold boolToReal
  split_ifs <;> norm_num

lemma boolToReal_zero_or_one {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolToReal g x = 0 ∨ boolToReal g x = 1 := by
  unfold boolToReal
  split_ifs <;> simp

/-- Uniform expectation `E[f] = 2⁻ⁿ ∑_{x ∈ {0,1}ⁿ} f(x)`. -/
noncomputable def boolExpect {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, f x) / (2 ^ n : ℝ)

lemma boolExpect_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ boolExpect f := by
  unfold boolExpect
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (by positivity)

lemma boolExpect_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x ≤ 1) :
    boolExpect f ≤ 1 := by
  unfold boolExpect
  rw [div_le_one (by positivity)]
  calc ∑ x : Fin n → Bool, f x
      ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hf x)
    _ = (Fintype.card (Fin n → Bool) : ℝ) := by simp
    _ = (2 ^ n : ℝ) := by simp

lemma boolExpect_const {n : ℕ} (c : ℝ) : boolExpect (fun _ : Fin n → Bool => c) = c := by
  unfold boolExpect
  simp [Fintype.card_fun, Fintype.card_bool]

/-- Bitwise complement involution `x ↦ !x` on `Fin n → Bool`. -/
def hypercubeFlip {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !(x i)

@[simp] lemma hypercubeFlip_involutive {n : ℕ} (x : Fin n → Bool) :
    hypercubeFlip (hypercubeFlip x) = x := by
  ext i
  simp [hypercubeFlip]

def hypercubeFlipEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := hypercubeFlip
  invFun := hypercubeFlip
  left_inv := hypercubeFlip_involutive
  right_inv := hypercubeFlip_involutive

lemma boolExpect_flip {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    boolExpect (fun x => f (hypercubeFlip x)) = boolExpect f := by
  unfold boolExpect
  congr 1
  exact Equiv.sum_comp (hypercubeFlipEquiv n) f

/-- Bonami–Beckner transition kernel `N_ρ(x, y)` on `Fin n → Bool`:
    each coordinate agrees with probability `(1 + ρ)/2` and disagrees with `(1 - ρ)/2`. -/
noncomputable def noiseKernel {n : ℕ} (ρ : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

lemma noiseKernel_nonneg {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin n → Bool) :
    0 ≤ noiseKernel ρ x y := by
  have hρ' := abs_le.mp hρ
  unfold noiseKernel
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

lemma noiseKernel_sum_one {n : ℕ} (ρ : ℝ) (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)).symm
  rw [h]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> norm_num <;> ring

lemma noiseKernel_neg_flip {n : ℕ} (ρ : ℝ) (x y : Fin n → Bool) :
    noiseKernel (-ρ) x (hypercubeFlip y) = noiseKernel ρ x y := by
  unfold noiseKernel hypercubeFlip
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp <;> ring

/-- Bonami–Beckner noise operator `(T_ρ f)(x) = E_{Y ~ N_ρ(x)}[f(Y)]`. -/
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, noiseKernel ρ x y * f y

lemma noiseOp_nonneg {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : Fin n → Bool) :
    0 ≤ noiseOp ρ f x := by
  unfold noiseOp
  exact Finset.sum_nonneg (fun y _ => mul_nonneg (noiseKernel_nonneg hρ x y) (hf y))

lemma noiseOp_le_one {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ y, f y ≤ 1) (x : Fin n → Bool) :
    noiseOp ρ f x ≤ 1 := by
  unfold noiseOp
  calc ∑ y : Fin n → Bool, noiseKernel ρ x y * f y
      ≤ ∑ y : Fin n → Bool, noiseKernel ρ x y * 1 := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hf y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [noiseKernel_sum_one]

lemma noiseOp_neg_flip {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    noiseOp (-ρ) (fun y => f (hypercubeFlip y)) x = noiseOp ρ f x := by
  unfold noiseOp
  have hsum := Equiv.sum_comp (hypercubeFlipEquiv n) (fun y => noiseKernel (-ρ) x y * f y)
  calc ∑ y : Fin n → Bool, noiseKernel (-ρ) x y * f (hypercubeFlip y)
      = ∑ y : Fin n → Bool, noiseKernel (-ρ) x (hypercubeFlip y) * f (hypercubeFlip (hypercubeFlip y)) := by
          exact (Equiv.sum_comp (hypercubeFlipEquiv n)
            (fun y => noiseKernel (-ρ) x y * f (hypercubeFlip y))).symm
    _ = ∑ y : Fin n → Bool, noiseKernel ρ x y * f y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hypercubeFlip_involutive, noiseKernel_neg_flip]

lemma noiseOp_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    noiseOp 0 f x = boolExpect f := by
  unfold noiseOp noiseKernel boolExpect
  have hker : ∀ y : Fin n → Bool,
      (∏ _i : Fin n, if x _i = y _i then (1 + (0 : ℝ)) / 2 else (1 - (0 : ℝ)) / 2) =
        (2 ^ n : ℝ)⁻¹ := by
    intro y
    have hconst : ∀ i : Fin n,
        (if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - (0 : ℝ)) / 2) = (2 : ℝ)⁻¹ := by
      intro i; split_ifs <;> norm_num
    simp [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hker]
  rw [← Finset.mul_sum, inv_mul_eq_div]

lemma noiseOp_one {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    noiseOp 1 f x = f x := by
  unfold noiseOp noiseKernel
  have hker : ∀ y : Fin n → Bool,
      (∏ i : Fin n, if x i = y i then (1 + (1 : ℝ)) / 2 else (1 - (1 : ℝ)) / 2) =
        if y = x then 1 else 0 := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      apply Finset.prod_eq_one
      intro i _
      simp
    · rw [if_neg hyx]
      have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra h
        push_neg at h
        exact hyx (funext (fun i => (h i).symm))
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hker]
  simp

lemma noiseOp_neg_one {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    noiseOp (-1) f x = f (hypercubeFlip x) := by
  have h := noiseOp_neg_flip 1 (fun y => f (hypercubeFlip y)) x
  have hid : (fun y => f (hypercubeFlip (hypercubeFlip y))) = f := by
    ext y; simp
  rw [hid] at h
  rw [h, noiseOp_one]

/-- Order-1/2 Tsallis mutual information `I_{1/2}^{Tsallis}(g(X); Y) = b(E[g]) - E[b(T_ρ g)]`. -/
noncomputable def tsallisHalfMI {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → Bool) : ℝ :=
  bFun (boolExpect (boolToReal g)) - boolExpect (fun x => bFun (noiseOp ρ (boolToReal g) x))

lemma boolToReal_comp_flip {n : ℕ} (g : (Fin n → Bool) → Bool) :
    boolToReal (fun x => g (hypercubeFlip x)) = fun x => boolToReal g (hypercubeFlip x) := rfl

lemma tsallisHalfMI_neg_flip {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → Bool) :
    tsallisHalfMI (-ρ) (fun x => g (hypercubeFlip x)) = tsallisHalfMI ρ g := by
  unfold tsallisHalfMI
  rw [boolToReal_comp_flip, boolExpect_flip]
  congr 1
  unfold boolExpect
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  rw [noiseOp_neg_flip]

/-! ### 3. Dictators, Anti-Dictators, and Conjecture 3.9 Statements -/

/-- `g` is a dictator `g(x) = x_i`. -/
def isDictator {n : ℕ} (g : (Fin n → Bool) → Bool) : Prop :=
  ∃ i : Fin n, g = fun x => x i

/-- `g` is an anti-dictator `g(x) = !x_i`. -/
def isAntiDictator {n : ℕ} (g : (Fin n → Bool) → Bool) : Prop :=
  ∃ i : Fin n, g = fun x => !(x i)

lemma isDictator_flip_iff {n : ℕ} (g : (Fin n → Bool) → Bool) :
    isDictator (fun x => g (hypercubeFlip x)) ↔ isAntiDictator g := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext (fun x => ?_)⟩
    have h := congr_fun hi (hypercubeFlip x)
    simpa [hypercubeFlip] using h
  · rintro ⟨i, hi⟩
    refine ⟨i, funext (fun x => ?_)⟩
    have h := congr_fun hi (hypercubeFlip x)
    simpa [hypercubeFlip] using h

lemma isAntiDictator_flip_iff {n : ℕ} (g : (Fin n → Bool) → Bool) :
    isAntiDictator (fun x => g (hypercubeFlip x)) ↔ isDictator g := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext (fun x => ?_)⟩
    have h := congr_fun hi (hypercubeFlip x)
    simpa [hypercubeFlip] using h
  · rintro ⟨i, hi⟩
    refine ⟨i, funext (fun x => ?_)⟩
    have h := congr_fun hi (hypercubeFlip x)
    simpa [hypercubeFlip] using h

/-- Inequality part of Conjecture 3.9 at `(n, ρ)`:
    `b(E[g]) - E[b(T_ρ g)] ≤ b(1/2) - b((1 - |ρ|)/2)` for all Boolean `g`. -/
def Conj39IneqAt (n : ℕ) (ρ : ℝ) : Prop :=
  ∀ g : (Fin n → Bool) → Bool, tsallisHalfMI ρ g ≤ bFun (1 / 2) - bFun ((1 - |ρ|) / 2)

/-- Equality characterization part of Conjecture 3.9 at `(n, ρ)`. -/
def Conj39EqAt (n : ℕ) (ρ : ℝ) : Prop :=
  ∀ g : (Fin n → Bool) → Bool,
    (tsallisHalfMI ρ g = bFun (1 / 2) - bFun ((1 - |ρ|) / 2) ↔
      isDictator g ∨ isAntiDictator g)

/-- Full Conjecture 3.9 predicate at `(n, ρ)`: inequality plus strict `0 < |ρ| < 1`
    equality characterization (for `n ≥ 1`). -/
def Conj39At (n : ℕ) (ρ : ℝ) : Prop :=
  Conj39IneqAt n ρ ∧ (0 < |ρ| → |ρ| < 1 → 1 ≤ n → Conj39EqAt n ρ)

/-- Conjecture 3.9 (`conj:tsallis_half`): order-1/2 Tsallis mutual information
    inequality for arbitrary-mean Boolean functions across all `n ≥ 1` and `|ρ| ≤ 1`. -/
def Conj39Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ρ : ℝ, |ρ| ≤ 1 → Conj39At n ρ

/-! ### 4. `ρ ↔ -ρ` Symmetry and Boundary Regimes (`ρ = 0`, `|ρ| = 1`) -/

lemma conj39IneqAt_neg_iff (n : ℕ) (ρ : ℝ) :
    Conj39IneqAt n (-ρ) ↔ Conj39IneqAt n ρ := by
  have habs : |-ρ| = |ρ| := abs_neg ρ
  constructor
  · intro h g
    have hg := h (fun x => g (hypercubeFlip x))
    rw [tsallisHalfMI_neg_flip, habs] at hg
    exact hg
  · intro h g
    have hg := h (fun x => g (hypercubeFlip x))
    have hflip : tsallisHalfMI (-ρ) g = tsallisHalfMI ρ (fun x => g (hypercubeFlip x)) := by
      have := tsallisHalfMI_neg_flip ρ (fun x => g (hypercubeFlip x))
      simp only [hypercubeFlip_involutive] at this
      exact this
    rw [hflip, habs]
    exact hg

lemma conj39EqAt_neg_iff (n : ℕ) (ρ : ℝ) :
    Conj39EqAt n (-ρ) ↔ Conj39EqAt n ρ := by
  have habs : |-ρ| = |ρ| := abs_neg ρ
  constructor
  · intro h g
    have hg := h (fun x => g (hypercubeFlip x))
    rw [tsallisHalfMI_neg_flip, habs, isDictator_flip_iff, isAntiDictator_flip_iff, or_comm] at hg
    exact hg
  · intro h g
    have hg := h (fun x => g (hypercubeFlip x))
    have hflip : tsallisHalfMI (-ρ) g = tsallisHalfMI ρ (fun x => g (hypercubeFlip x)) := by
      have := tsallisHalfMI_neg_flip ρ (fun x => g (hypercubeFlip x))
      simp only [hypercubeFlip_involutive] at this
      exact this
    rw [hflip, habs]
    rw [isDictator_flip_iff, isAntiDictator_flip_iff, or_comm] at hg
    exact hg

/-- Exact `ρ ↔ -ρ` symmetry for `Conj39At n ρ`. -/
theorem conj39At_neg_iff (n : ℕ) (ρ : ℝ) :
    Conj39At n (-ρ) ↔ Conj39At n ρ := by
  unfold Conj39At
  rw [abs_neg, conj39IneqAt_neg_iff, conj39EqAt_neg_iff]

/-- Boundary case `ρ = 0`: `T₀ g ≡ E[g]`, so `I_{1/2}^{Tsallis}(g(X); Y) = 0 = b(1/2) - b(1/2)`. -/
theorem conj39IneqAt_zero (n : ℕ) : Conj39IneqAt n 0 := by
  intro g
  unfold tsallisHalfMI
  have hop : (fun x => bFun (noiseOp 0 (boolToReal g) x)) =
      fun _ => bFun (boolExpect (boolToReal g)) := by
    ext x; rw [noiseOp_zero]
  rw [hop, boolExpect_const, sub_self, abs_zero]
  norm_num

theorem conj39At_zero (n : ℕ) : Conj39At n 0 := by
  refine ⟨conj39IneqAt_zero n, fun h0 => ?_⟩
  simp at h0

/-- Boundary case `ρ = 1`: `T₁ g = g` takes values in `{0, 1}` where `b = 0`, so
    `I_{1/2}^{Tsallis}(g(X); Y) = b(E[g]) ≤ b(1/2) = b(1/2) - b(0)`. -/
theorem conj39IneqAt_one (n : ℕ) : Conj39IneqAt n 1 := by
  intro g
  unfold tsallisHalfMI
  have hop : (fun x => bFun (noiseOp 1 (boolToReal g) x)) = fun _ => 0 := by
    ext x
    rw [noiseOp_one]
    rcases boolToReal_zero_or_one g x with h0 | h1
    · rw [h0, bFun_zero]
    · rw [h1, bFun_one]
  rw [hop, boolExpect_const, sub_zero, abs_one]
  have hnorm : (1 - (1 : ℝ)) / 2 = 0 := by norm_num
  rw [hnorm, bFun_zero, sub_zero]
  exact bFun_le_half
    (boolExpect_nonneg (boolToReal_nonneg g))
    (boolExpect_le_one (boolToReal_le_one g))

theorem conj39At_one (n : ℕ) : Conj39At n 1 := by
  refine ⟨conj39IneqAt_one n, fun _ h1 => ?_⟩
  simp at h1

theorem conj39At_neg_one (n : ℕ) : Conj39At n (-1) :=
  (conj39At_neg_iff n 1).mpr (conj39At_one n)

end MflConj39
