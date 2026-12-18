/-
  Reusable Hypercube Fourier, Bellman, Borell Reverse Hypercontractivity (RHC),
  and Bonami–Beckner Hypercontractivity (`2 -> 4`, `2 -> 6`, `2 -> 3`) lemmas
  for Conjecture 3.9 Door 3 v2 (`0 < |ρ| ≤ 1/16`).
-/

import Lib.QStab.Fourier.Basic
import Lib.QStab.Stage1.Compression
import Lib.SmallRhoV2Bellman
import Lib.SmallRhoV2Zone1
import Lib.Conj39QStabBridge

namespace SmallRhoV2HC

open QStab Finset

/-! ## 1. Boolean Fourier Decomposition, Parseval, and Noise Action -/

section Fourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `{0, 1}`-valued function on the cube. -/
def IsZeroOne (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x, g x = 0 ∨ g x = 1

/-- `[0, 1]`-valued function on the cube. -/
def IsUnitInterval (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x, 0 ≤ g x ∧ g x ≤ 1

omit [Fintype ι] [DecidableEq ι] in
lemma isUnitInterval_of_isZeroOne {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    IsUnitInterval g := by
  intro x
  rcases hg x with h | h <;> rw [h] <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma isBoolean_two_mul_sub_one {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    IsBoolean (fun x => 2 * g x - 1) := by
  intro x
  dsimp only
  rcases hg x with h | h <;> rw [h] <;> norm_num

/-- Degree-1 Walsh projection `L₁(f) = ∑_i f̂({i}) x_i`. -/
noncomputable def deg1Part (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i : ι, fc f {i} * sgn (x i)

/-- Higher-degree (`|S| ≥ 2`) Walsh projection `H(f) = ∑_{|S| ≥ 2} f̂(S) χ_S`. -/
noncomputable def hiDegPart (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card), fc f S * chi S x

/-- Higher-degree Fourier weight `W_{≥ 2}(f) = ∑_{|S| ≥ 2} f̂(S)²`. -/
noncomputable def remEnergy (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card), fc f S ^ 2

lemma remEnergy_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ remEnergy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma W1_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ W1 f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma deg1Part_eq_sum_card_one (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    deg1Part f x =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), fc f S * chi S x := by
  unfold deg1Part
  refine Finset.sum_bij (fun i _ => ({i} : Finset ι)) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i _ j _ h; exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    rcases hS with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _; rw [chi_singleton]

lemma W1_eq_sum_card_one (f : (ι → Bool) → ℝ) :
    W1 f = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), fc f S ^ 2 := by
  unfold W1
  refine Finset.sum_bij (fun i _ => ({i} : Finset ι)) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i _ j _ h; exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    rcases hS with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _; rfl

private lemma sum_finset_split_deg (F : Finset ι → ℝ) :
    ∑ S : Finset ι, F S =
      F ∅ +
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), F S) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card), F S) := by
  have hpart : ∀ S : Finset ι, S = ∅ ∨ S.card = 1 ∨ 2 ≤ S.card := by
    intro S
    rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | h2
    · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have h1 :
      ∑ S : Finset ι, F S =
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S = ∅), F S) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), F S) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card), F S) := by
    have hsplit1 :
        ∑ S : Finset ι, F S =
          (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S = ∅), F S) +
          (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S ≠ ∅), F S) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => S = ∅) F]
    have hne :
        Finset.univ.filter (fun S : Finset ι => S ≠ ∅) =
          Finset.univ.filter (fun S : Finset ι => S.card = 1) ∪
            Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        rcases hpart S with rfl | h1 | h2
        · exact absurd rfl h
        · exact Or.inl h1
        · exact Or.inr h2
      · rintro (h1 | h2) <;> intro h0 <;> subst h0 <;> simp at *
    have hdisj :
        Disjoint (Finset.univ.filter (fun S : Finset ι => S.card = 1))
                 (Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hsplit1, hne, Finset.sum_union hdisj, add_assoc]
  have h0 : Finset.univ.filter (fun S : Finset ι => S = ∅) = {∅} := by
    ext S; simp
  rw [h1, h0, Finset.sum_singleton]

theorem fourier_decomp (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = E f + deg1Part f x + hiDegPart f x := by
  rw [fourier_expansion f x, sum_finset_split_deg (fun S => fc f S * chi S x)]
  rw [fc_empty, chi_empty, mul_one, ← deg1Part_eq_sum_card_one]
  rfl

theorem T_deg1Part (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (deg1Part f) x = ρ * deg1Part f x := by
  unfold deg1Part
  have hsum :
      T ρ (fun y => ∑ i : ι, fc f {i} * sgn (y i)) x =
        ∑ i : ι, T ρ (fun y => fc f {i} * sgn (y i)) x := by
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T_smul, T_sgn]
  ring

theorem T_decomp_fourier (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ f x = E f + ρ * deg1Part f x + T ρ (hiDegPart f) x := by
  have hf : f = fun y => E f + (deg1Part f y + hiDegPart f y) := by
    funext y; rw [fourier_decomp f y]; ring
  conv_lhs => rw [hf]
  rw [T_add, T_const, T_add, T_deg1Part]
  ring

theorem fc_deg1Part (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (deg1Part f) S = if S.card = 1 then fc f S else 0 := by
  unfold fc
  have h : (fun x => deg1Part f x * chi S x) =
      fun x => ∑ U ∈ Finset.univ.filter (fun U : Finset ι => U.card = 1),
        fc f U * (chi U x * chi S x) := by
    funext x
    rw [deg1Part_eq_sum_card_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun U _ => by ring
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi, mul_ite, mul_one, mul_zero]
  by_cases hS : S.card = 1
  · simp only [hS, ↓reduceIte]
    rw [Finset.sum_eq_single S]
    · simp [fc]
    · intro U _ hne; simp [hne]
    · intro hmem; simp [hS] at hmem
  · simp only [hS, ↓reduceIte]
    refine Finset.sum_eq_zero fun U hU => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hne : U ≠ S := fun heq => hS (heq ▸ hU)
    simp [hne]

theorem fc_hiDegPart (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (hiDegPart f) S = if 2 ≤ S.card then fc f S else 0 := by
  unfold fc
  have h : (fun x => hiDegPart f x * chi S x) =
      fun x => ∑ U ∈ Finset.univ.filter (fun U : Finset ι => 2 ≤ U.card),
        fc f U * (chi U x * chi S x) := by
    funext x
    unfold hiDegPart
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun U _ => by ring
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi, mul_ite, mul_one, mul_zero]
  by_cases hS : 2 ≤ S.card
  · simp only [hS, ↓reduceIte]
    rw [Finset.sum_eq_single S]
    · simp [fc]
    · intro U _ hne; simp [hne]
    · intro hmem; simp [hS] at hmem
  · simp only [hS, ↓reduceIte]
    refine Finset.sum_eq_zero fun U hU => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hne : U ≠ S := fun heq => hS (heq ▸ hU)
    simp [hne]

theorem E_deg1Part (f : (ι → Bool) → ℝ) : E (deg1Part f) = 0 := by
  rw [← fc_empty, fc_deg1Part]
  simp

theorem E_hiDegPart (f : (ι → Bool) → ℝ) : E (hiDegPart f) = 0 := by
  rw [← fc_empty, fc_hiDegPart]
  simp

theorem E_deg1Part_sq (f : (ι → Bool) → ℝ) :
    E (fun x => deg1Part f x ^ 2) = W1 f := by
  have hsq : (fun x => deg1Part f x ^ 2) = fun x => deg1Part f x * deg1Part f x := by
    funext x; ring
  rw [hsq, plancherel, W1_eq_sum_card_one]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => S.card = 1)]
  have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬S.card = 1),
      fc (deg1Part f) S * fc (deg1Part f) S = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp [fc_deg1Part, hS]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  simp [fc_deg1Part, hS, sq]

theorem E_hiDegPart_sq (f : (ι → Bool) → ℝ) :
    E (fun x => hiDegPart f x ^ 2) = remEnergy f := by
  have hsq : (fun x => hiDegPart f x ^ 2) = fun x => hiDegPart f x * hiDegPart f x := by
    funext x; ring
  rw [hsq, plancherel]
  unfold remEnergy
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => 2 ≤ S.card)]
  have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬2 ≤ S.card),
      fc (hiDegPart f) S * fc (hiDegPart f) S = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp [fc_hiDegPart, hS]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  simp [fc_hiDegPart, hS, sq]

theorem parseval_sq (f : (ι → Bool) → ℝ) :
    E (fun x => f x ^ 2) = E f ^ 2 + W1 f + remEnergy f := by
  have hsq : (fun x => f x ^ 2) = fun x => f x * f x := by funext x; ring
  rw [hsq, plancherel, sum_finset_split_deg (fun S => fc f S * fc f S)]
  rw [fc_empty, ← sq, W1_eq_sum_card_one]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun S _ => (sq _).symm
  · unfold remEnergy
    refine Finset.sum_congr rfl fun S _ => (sq _).symm

theorem T_comp (ρ₁ ρ₂ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ₁ (T ρ₂ f) x = T (ρ₁ * ρ₂) f x := by
  rw [T_eq_sum_fc ρ₁, T_eq_sum_fc (ρ₁ * ρ₂)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, mul_pow]
  ring

theorem E_T_sub_E_sq (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    E (fun x => (T ρ f x - E f) ^ 2) =
      ρ ^ 2 * W1 f +
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card),
        ρ ^ (2 * S.card) * fc f S ^ 2 := by
  let h : (ι → Bool) → ℝ := fun x => T ρ f x - E f
  have hfc : ∀ S : Finset ι, fc h S = if S = ∅ then 0 else ρ ^ S.card * fc f S := by
    intro S
    unfold fc h
    have h1 : (fun x => (T ρ f x - E f) * chi S x) =
        fun x => T ρ f x * chi S x + (-E f) * chi S x := by funext x; ring
    rw [h1, E_add, E_smul]
    change fc (T ρ f) S + (-E f) * E (chi S) = _
    have hEchi : E (chi S) = if ∅ = S then 1 else 0 := by
      have : chi S = fun x => chi ∅ x * chi S x := by
        funext x; simp [chi_empty]
      rw [this, E_chi_mul_chi]
    rw [fc_T, hEchi]
    by_cases hS : S = ∅
    · subst hS; simp [fc_empty]
    · simp [hS, Ne.symm hS, fc]
  have hparse := parseval_sq h
  have hEh : E h = 0 := by rw [← fc_empty, hfc]; simp
  have hW1h : W1 h = ρ ^ 2 * W1 f := by
    unfold W1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : ({i} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty i
    rw [hfc {i}, if_neg hne, Finset.card_singleton, pow_one, mul_pow]
  have hremh :
      remEnergy h =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card),
          ρ ^ (2 * S.card) * fc f S ^ 2 := by
    unfold remEnergy
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hne : S ≠ ∅ := by intro h0; subst h0; simp at hS
    rw [hfc S, if_neg hne, mul_pow, ← pow_mul, mul_comm S.card 2]
  rw [hparse, hEh, hW1h, hremh]
  ring

theorem E_T_sub_E_sq_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → Bool) → ℝ) :
    E (fun x => (T ρ f x - E f) ^ 2) ≤ ρ ^ 2 * (W1 f + ρ ^ 2 * remEnergy f) := by
  rw [E_T_sub_E_sq]
  have hr2 : ρ ^ 2 ≤ 1 := by
    have : |ρ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
    simpa [sq_abs] using this
  have hterm :
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card),
        ρ ^ (2 * S.card) * fc f S ^ 2 ≤
      ρ ^ 4 * remEnergy f := by
    unfold remEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hexp : ρ ^ (2 * S.card) ≤ ρ ^ 4 := by
      have hpow : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 2 :=
        pow_le_pow_of_le_one (sq_nonneg ρ) hr2 hS
      calc ρ ^ (2 * S.card) = (ρ ^ 2) ^ S.card := by rw [pow_mul]
        _ ≤ (ρ ^ 2) ^ 2 := hpow
        _ = ρ ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  linarith

theorem E_T_hiDegPart_sq_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → Bool) → ℝ) :
    E (fun x => T ρ (hiDegPart f) x ^ 2) ≤ ρ ^ 4 * remEnergy f := by
  have hE : E (hiDegPart f) = 0 := E_hiDegPart f
  have hle := E_T_sub_E_sq_le hρ (hiDegPart f)
  simp only [hE, sub_zero] at hle
  have hW1 : W1 (hiDegPart f) = 0 := by
    unfold W1
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [fc_hiDegPart]
    simp
  have hrem : remEnergy (hiDegPart f) = remEnergy f := by
    unfold remEnergy
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [fc_hiDegPart, if_pos hS]
  rw [hW1, zero_add, hrem] at hle
  calc E (fun x => T ρ (hiDegPart f) x ^ 2) ≤ ρ ^ 2 * (ρ ^ 2 * remEnergy f) := hle
    _ = ρ ^ 4 * remEnergy f := by ring

theorem E_sq_of_isZeroOne {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => g x ^ 2) = E g := by
  congr 1
  funext x
  rcases hg x with h | h <;> rw [h] <;> norm_num

theorem remEnergy_of_isZeroOne {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    remEnergy g = E g * (1 - E g) - W1 g := by
  have hp := parseval_sq g
  rw [E_sq_of_isZeroOne hg] at hp
  linarith

theorem remEnergy_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    remEnergy f = 1 - E f ^ 2 - W1 f := by
  have hp := parseval_sq f
  have h1 : (fun x => f x ^ 2) = fun _ => (1 : ℝ) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> norm_num
  rw [h1, E_const] at hp
  linarith

theorem fc_two_mul_sub_one (g : (ι → Bool) → ℝ) {S : Finset ι} (hS : S ≠ ∅) :
    fc (fun x => 2 * g x - 1) S = 2 * fc g S := by
  unfold fc
  have h : (fun x => (2 * g x - 1) * chi S x) =
      fun x => 2 * (g x * chi S x) + (-1) * (chi ∅ x * chi S x) := by
    funext x; simp [chi_empty]; ring
  rw [h, E_add, E_smul, E_smul, E_chi_mul_chi, if_neg (Ne.symm hS)]
  ring

theorem W1_two_mul_sub_one (g : (ι → Bool) → ℝ) :
    W1 (fun x => 2 * g x - 1) = 4 * W1 g := by
  unfold W1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fc_two_mul_sub_one g (Finset.singleton_ne_empty i)]
  ring

theorem remEnergy_two_mul_sub_one (g : (ι → Bool) → ℝ) :
    remEnergy (fun x => 2 * g x - 1) = 4 * remEnergy g := by
  unfold remEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hne : S ≠ ∅ := by intro h0; subst h0; simp at hS
  rw [fc_two_mul_sub_one g hne]
  ring

theorem deg1Part_comp_not (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    deg1Part f (fun i => !x i) = -deg1Part f x := by
  unfold deg1Part
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : x i <;> simp [h, sgn]

theorem E_negPart_deg1Part_rpow (f : (ι → Bool) → ℝ) {p : ℝ} (hp : p ≠ 0) :
    E (fun x => (max (-deg1Part f x) 0) ^ p) =
      (1 / 2 : ℝ) * E (fun x => |deg1Part f x| ^ p) := by
  have hflip :
      E (fun x => (max (-deg1Part f (fun i => !x i)) 0) ^ p) =
        E (fun x => (max (-deg1Part f x) 0) ^ p) :=
    E_comp_not (fun x => (max (-deg1Part f x) 0) ^ p)
  have hpos :
      E (fun x => (max (deg1Part f x) 0) ^ p) =
        E (fun x => (max (-deg1Part f x) 0) ^ p) := by
    calc E (fun x => (max (deg1Part f x) 0) ^ p)
        = E (fun x => (max (-deg1Part f (fun i => !x i)) 0) ^ p) := by
          congr 1; funext x; rw [deg1Part_comp_not, neg_neg]
      _ = E (fun x => (max (-deg1Part f x) 0) ^ p) := hflip
  have hsum :
      (fun x => |deg1Part f x| ^ p) =
        fun x => (max (-deg1Part f x) 0) ^ p + (max (deg1Part f x) 0) ^ p := by
    funext x
    rcases le_total (deg1Part f x) 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx), max_eq_right hx,
        Real.zero_rpow hp, add_zero]
    · rw [abs_of_nonneg hx, max_eq_right (neg_nonpos.mpr hx), max_eq_left hx,
        Real.zero_rpow hp, zero_add]
  have hEsum :
      E (fun x => |deg1Part f x| ^ p) =
        2 * E (fun x => (max (-deg1Part f x) 0) ^ p) := by
    rw [hsum, E_add, hpos]; ring
  linarith

end Fourier

/-! ## 2. Coordinate Splitting (`Fin (n + 1)`) and Bellman `psiAlg` Induction -/

section Split

/-- Equivalence `(Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool)` splitting coordinate `0`. -/
def cubeSuccEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv x := by
    ext i
    refine Fin.cases (by simp) (fun _ => rfl) i

/-- True-branch slice `x ↦ h (Fin.cons true x)`. -/
def sliceT {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => h (Fin.cons true x)

/-- False-branch slice `x ↦ h (Fin.cons false x)`. -/
def sliceF {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => h (Fin.cons false x)

/-- Symmetric average slice `(h|_{x_0 = true} + h|_{x_0 = false}) / 2`. -/
noncomputable def sliceS {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => (sliceT h x + sliceF h x) / 2

/-- Antisymmetric difference slice `(h|_{x_0 = true} - h|_{x_0 = false}) / 2`. -/
noncomputable def sliceD {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => (sliceT h x - sliceF h x) / 2

lemma E_eq_half_slices {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    E h = (E (sliceT h) + E (sliceF h)) / 2 := by
  unfold E sliceT sliceF
  have hsum :
      ∑ y : Fin (n + 1) → Bool, h y =
        (∑ x : Fin n → Bool, h (Fin.cons true x)) +
        (∑ x : Fin n → Bool, h (Fin.cons false x)) := by
    rw [← Equiv.sum_comp (cubeSuccEquiv n) h, Fintype.sum_prod_type]
    simp [cubeSuccEquiv, add_comm]
  rw [hsum, Fintype.card_fin, Fintype.card_fin, pow_succ]
  ring

lemma E_eq_E_sliceS {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    E h = E (sliceS h) := by
  rw [E_eq_half_slices]
  unfold sliceS
  have : (fun x => (sliceT h x + sliceF h x) / 2) =
      fun x => (1 / 2 : ℝ) * sliceT h x + (1 / 2 : ℝ) * sliceF h x := by
    funext x; ring
  rw [this, E_add, E_smul, E_smul]
  ring

lemma E_sq_eq_sliceS_add_sliceD {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    E (fun x => h x ^ 2) = E (fun x => sliceS h x ^ 2) + E (fun x => sliceD h x ^ 2) := by
  have h1 := E_eq_half_slices (fun x => h x ^ 2)
  have h2 :
      (fun x => (sliceT (fun y => h y ^ 2) x + sliceF (fun y => h y ^ 2) x) / 2) =
        fun x => sliceS h x ^ 2 + sliceD h x ^ 2 := by
    funext x
    simp only [sliceS, sliceD, sliceT, sliceF]
    ring
  rw [h1]
  have h3 : (E (sliceT (fun y => h y ^ 2)) + E (sliceF (fun y => h y ^ 2))) / 2 =
      E (fun x => (sliceT (fun y => h y ^ 2) x + sliceF (fun y => h y ^ 2) x) / 2) := by
    have : (fun x => (sliceT (fun y => h y ^ 2) x + sliceF (fun y => h y ^ 2) x) / 2) =
        fun x => (1 / 2 : ℝ) * sliceT (fun y => h y ^ 2) x +
          (1 / 2 : ℝ) * sliceF (fun y => h y ^ 2) x := by funext x; ring
    rw [this, E_add, E_smul, E_smul]
    ring
  rw [h3, h2, E_add]

lemma T_cons_eq {n : ℕ} (ρ : ℝ) (h : (Fin (n + 1) → Bool) → ℝ)
    (b : Bool) (x : Fin n → Bool) :
    T ρ h (Fin.cons b x) =
      kfac ρ b true * T ρ (sliceT h) x + kfac ρ b false * T ρ (sliceF h) x := by
  unfold T sliceT sliceF
  rw [← Equiv.sum_comp (cubeSuccEquiv n)]
  rw [Fintype.sum_prod_type]
  have hterm :
      ∀ (b' : Bool) (y : Fin n → Bool),
        (∏ i : Fin (n + 1), kfac ρ ((Fin.cons b x : Fin (n + 1) → Bool) i) (cubeSuccEquiv n (b', y) i)) *
          h (cubeSuccEquiv n (b', y)) =
        kfac ρ b b' * ((∏ j : Fin n, kfac ρ (x j) (y j)) * h (Fin.cons b' y)) := by
    intro b' y
    simp only [cubeSuccEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  simp only [hterm, ← Finset.mul_sum]
  simp [add_comm]

lemma T_cons_true {n : ℕ} (ρ : ℝ) (h : (Fin (n + 1) → Bool) → ℝ) (x : Fin n → Bool) :
    T ρ h (Fin.cons true x) = T ρ (sliceS h) x + ρ * T ρ (sliceD h) x := by
  rw [T_cons_eq]
  have hk1 : kfac ρ true true = (1 + ρ) / 2 := by simp [kfac]
  have hk2 : kfac ρ true false = (1 - ρ) / 2 := by simp [kfac]
  have hs : sliceS h = fun y => (1 / 2 : ℝ) * sliceT h y + (1 / 2 : ℝ) * sliceF h y := by
    funext y; unfold sliceS; ring
  have hd : sliceD h = fun y => (1 / 2 : ℝ) * sliceT h y + (-1 / 2 : ℝ) * sliceF h y := by
    funext y; unfold sliceD; ring
  simp only [hk1, hk2, hs, hd, T_add, T_smul]
  ring

lemma T_cons_false {n : ℕ} (ρ : ℝ) (h : (Fin (n + 1) → Bool) → ℝ) (x : Fin n → Bool) :
    T ρ h (Fin.cons false x) = T ρ (sliceS h) x - ρ * T ρ (sliceD h) x := by
  rw [T_cons_eq]
  have hk1 : kfac ρ false true = (1 - ρ) / 2 := by simp [kfac]
  have hk2 : kfac ρ false false = (1 + ρ) / 2 := by simp [kfac]
  have hs : sliceS h = fun y => (1 / 2 : ℝ) * sliceT h y + (1 / 2 : ℝ) * sliceF h y := by
    funext y; unfold sliceS; ring
  have hd : sliceD h = fun y => (1 / 2 : ℝ) * sliceT h y + (-1 / 2 : ℝ) * sliceF h y := by
    funext y; unfold sliceD; ring
  simp only [hk1, hk2, hs, hd, T_add, T_smul]
  ring

lemma fc_singleton_zero {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    fc h {(0 : Fin (n + 1))} = (E (sliceT h) - E (sliceF h)) / 2 := by
  unfold fc
  rw [E_eq_half_slices]
  have h1 : sliceT (fun x => h x * chi {(0 : Fin (n + 1))} x) = sliceT h := by
    funext x; simp [sliceT, chi_singleton, sgn]
  have h2 : sliceF (fun x => h x * chi {(0 : Fin (n + 1))} x) = fun x => -sliceF h x := by
    funext x; simp [sliceF, chi_singleton, sgn]
  rw [h1, h2]
  have hneg : E (fun x => -sliceF h x) = -E (sliceF h) := by
    simpa using E_smul (-1) (sliceF h)
  rw [hneg]
  ring

lemma fc_singleton_succ {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) (i : Fin n) :
    fc h {i.succ} = (fc (sliceT h) {i} + fc (sliceF h) {i}) / 2 := by
  unfold fc
  rw [E_eq_half_slices]
  have h1 : sliceT (fun x => h x * chi {i.succ} x) = fun x => sliceT h x * chi {i} x := by
    funext x; simp [sliceT, chi_singleton]
  have h2 : sliceF (fun x => h x * chi {i.succ} x) = fun x => sliceF h x * chi {i} x := by
    funext x; simp [sliceF, chi_singleton]
  rw [h1, h2]

lemma isUnitInterval_sliceT {n : ℕ} {g : (Fin (n + 1) → Bool) → ℝ} (hg : IsUnitInterval g) :
    IsUnitInterval (sliceT g) :=
  fun x => hg (Fin.cons true x)

lemma isUnitInterval_sliceF {n : ℕ} {g : (Fin (n + 1) → Bool) → ℝ} (hg : IsUnitInterval g) :
    IsUnitInterval (sliceF g) :=
  fun x => hg (Fin.cons false x)

/-- Bellman `psiAlg` level-1 Fourier energy bound by induction on `n`:
    for every `[0, 1]`-valued `g : (Fin n → Bool) → ℝ`, `W_1(g) ≤ (psiAlg (E g))^2`. -/
theorem W1_le_psiAlg_sq {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : IsUnitInterval g) :
    W1 g ≤ (SmallRhoV2Bellman.psiAlg (E g)) ^ 2 := by
  induction n with
  | zero =>
      have hW : W1 g = 0 := by unfold W1; simp
      rw [hW]
      exact sq_nonneg _
  | succ n ih =>
      have hgT := isUnitInterval_sliceT hg
      have hgF := isUnitInterval_sliceF hg
      have hET0 : 0 ≤ E (sliceT g) := by
        rw [← E_const (ι := Fin n) 0]
        exact E_mono fun x => (hgT x).1
      have hET1 : E (sliceT g) ≤ 1 := by
        rw [← E_const (ι := Fin n) 1]
        exact E_mono fun x => (hgT x).2
      have hEF0 : 0 ≤ E (sliceF g) := by
        rw [← E_const (ι := Fin n) 0]
        exact E_mono fun x => (hgF x).1
      have hEF1 : E (sliceF g) ≤ 1 := by
        rw [← E_const (ι := Fin n) 1]
        exact E_mono fun x => (hgF x).2
      have ihT := ih hgT
      have ihF := ih hgF
      have hpsiT_nn : 0 ≤ SmallRhoV2Bellman.psiAlg (E (sliceT g)) :=
        SmallRhoV2Bellman.psiAlg_nonneg hET0 hET1
      have hpsiF_nn : 0 ≤ SmallRhoV2Bellman.psiAlg (E (sliceF g)) :=
        SmallRhoV2Bellman.psiAlg_nonneg hEF0 hEF1
      let uT : Fin n → ℝ := fun i => fc (sliceT g) {i} / 2
      let uF : Fin n → ℝ := fun i => fc (sliceF g) {i} / 2
      have hLp := Real.Lp_add_le (Finset.univ : Finset (Fin n)) uT uF (p := 2) (by norm_num)
      have hnormT :
          (∑ i : Fin n, |uT i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (W1 (sliceT g)) / 2 := by
        have hsum :
            ∑ i : Fin n, |uT i| ^ (2 : ℝ) = W1 (sliceT g) / 4 := by
          unfold W1 uT
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          norm_cast
          rw [sq_abs]
          ring
        rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_div (W1_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hnormF :
          (∑ i : Fin n, |uF i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (W1 (sliceF g)) / 2 := by
        have hsum :
            ∑ i : Fin n, |uF i| ^ (2 : ℝ) = W1 (sliceF g) / 4 := by
          unfold W1 uF
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          norm_cast
          rw [sq_abs]
          ring
        rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_div (W1_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hnormSum :
          (∑ i : Fin n, |uT i + uF i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
            Real.sqrt (∑ i : Fin n, fc g {i.succ} ^ 2) := by
        have hsum :
            ∑ i : Fin n, |uT i + uF i| ^ (2 : ℝ) = ∑ i : Fin n, fc g {i.succ} ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          norm_cast
          rw [sq_abs, fc_singleton_succ]
          dsimp [uT, uF]
          ring
        rw [hsum, ← Real.sqrt_eq_rpow]
      rw [hnormSum, hnormT, hnormF] at hLp
      have hW_tail :
          ∑ i : Fin n, fc g {i.succ} ^ 2 ≤
            ((SmallRhoV2Bellman.psiAlg (E (sliceF g)) +
              SmallRhoV2Bellman.psiAlg (E (sliceT g))) / 2) ^ 2 := by
        have hsqrtT : Real.sqrt (W1 (sliceT g)) ≤ SmallRhoV2Bellman.psiAlg (E (sliceT g)) :=
          Real.sqrt_le_iff.mpr ⟨hpsiT_nn, ihT⟩
        have hsqrtF : Real.sqrt (W1 (sliceF g)) ≤ SmallRhoV2Bellman.psiAlg (E (sliceF g)) :=
          Real.sqrt_le_iff.mpr ⟨hpsiF_nn, ihF⟩
        have hcomb :
            Real.sqrt (∑ i : Fin n, fc g {i.succ} ^ 2) ≤
              (SmallRhoV2Bellman.psiAlg (E (sliceF g)) +
                SmallRhoV2Bellman.psiAlg (E (sliceT g))) / 2 := by
          linarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      have hW_split : W1 g = fc g {(0 : Fin (n + 1))} ^ 2 + ∑ i : Fin n, fc g {i.succ} ^ 2 := by
        unfold W1
        rw [Fin.sum_univ_succ]
      have hbell := SmallRhoV2Bellman.psiAlg_bellman_two_point
        (E (sliceF g)) (E (sliceT g)) hEF0 hEF1 hET0 hET1
      rw [hW_split, fc_singleton_zero, E_eq_half_slices]
      have heq_E : (E (sliceT g) + E (sliceF g)) / 2 = (E (sliceF g) + E (sliceT g)) / 2 := by ring
      have heq_diff :
          ((E (sliceT g) - E (sliceF g)) / 2) ^ 2 = ((E (sliceT g) - E (sliceF g)) / 2) ^ 2 := rfl
      rw [heq_E]
      linarith

/-- Variance bound `E[(T_ρ g - E g)^2] ≤ v1` for `{0, 1}`-valued `g`, matching `Zone1`/`Zone2`. -/
theorem E_T_sub_E_sq_le_v1 {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => (T ρ g x - E g) ^ 2) ≤
      ρ ^ 2 * ((1 - ρ ^ 2) * (SmallRhoV2Bellman.psiAlg (E g)) ^ 2 +
        ρ ^ 2 * E g * (1 - E g)) := by
  have hle := E_T_sub_E_sq_le hρ g
  rw [remEnergy_of_isZeroOne hg] at hle
  have hW := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hr2 : 0 ≤ 1 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
      simpa [sq_abs] using this
    linarith
  have h1 :
      W1 g + ρ ^ 2 * (E g * (1 - E g) - W1 g) =
        (1 - ρ ^ 2) * W1 g + ρ ^ 2 * E g * (1 - E g) := by ring
  have h2 :
      (1 - ρ ^ 2) * W1 g + ρ ^ 2 * E g * (1 - E g) ≤
        (1 - ρ ^ 2) * (SmallRhoV2Bellman.psiAlg (E g)) ^ 2 + ρ ^ 2 * E g * (1 - E g) := by
    nlinarith
  calc E (fun x => (T ρ g x - E g) ^ 2)
      ≤ ρ ^ 2 * (W1 g + ρ ^ 2 * (E g * (1 - E g) - W1 g)) := hle
    _ = ρ ^ 2 * ((1 - ρ ^ 2) * W1 g + ρ ^ 2 * E g * (1 - E g)) := by rw [h1]
    _ ≤ ρ ^ 2 * ((1 - ρ ^ 2) * (SmallRhoV2Bellman.psiAlg (E g)) ^ 2 +
          ρ ^ 2 * E g * (1 - E g)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)

end Split

/-! ## 3. Borell Reverse Hypercontractivity (RHC) by Induction on `n` -/

section BorellRHC

/-- Two-point unnormalized Borell RHC inequality for `0 ≤ u, v`, `0 < ρ ≤ 1/16`. -/
theorem borell_two_point_unnorm {ρ u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let p := 1 - ρ ^ 2 / 2
    let a := ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v
    let b := ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v
    ((u ^ p + v ^ p) / 2) ^ (1 / (2 * p)) ≤ (Real.sqrt a + Real.sqrt b) / 2 := by
  intro p a b
  have hp0 : 0 < p := by dsimp [p]; nlinarith
  have h2p0 : 0 < 2 * p := by linarith
  have ha0 : 0 ≤ a := by dsimp [a]; nlinarith
  have hb0 : 0 ≤ b := by dsimp [b]; nlinarith
  by_cases hm0 : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0; subst hv0
    simp only [Real.zero_rpow hp0.ne', add_zero, zero_div, Real.zero_rpow (one_div_pos.mpr h2p0).ne']
    positivity
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hm0)
    set m : ℝ := (u + v) / 2
    have hm_pos : 0 < m := by positivity
    set t : ℝ := (v - u) / (u + v)
    have ht0 : -1 ≤ t := by
      dsimp [t]
      rw [le_div_iff₀ huv_pos]
      linarith
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one huv_pos]
      linarith
    have hu_eq : u = m * (1 - t) := by
      dsimp [m, t]; field_simp [huv_pos.ne']; ring
    have hv_eq : v = m * (1 + t) := by
      dsimp [m, t]; field_simp [huv_pos.ne']; ring
    have htwo := SmallRhoV2Zone1.zone1_borell_two_point hρ0 hρ1 ht0 ht1
    change ((1 - t) ^ p + (1 + t) ^ p) / 2 ≤ ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) ^ p at htwo
    have hmul := mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hm_pos.le p)
    have hLHS :
        m ^ p * (((1 - t) ^ p + (1 + t) ^ p) / 2) = (u ^ p + v ^ p) / 2 := by
      rw [hu_eq, hv_eq, Real.mul_rpow hm_pos.le (by linarith),
        Real.mul_rpow hm_pos.le (by linarith)]
      ring
    have hab_eq : (Real.sqrt a + Real.sqrt b) / 2 =
        Real.sqrt (m * (1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) := by
      have hab_prod : a * b = m ^ 2 * (1 - ρ ^ 2 * t ^ 2) := by
        dsimp [a, b, m, t]
        field_simp [huv_pos.ne']
        ring
      have hsum_ab : a + b = 2 * m := by
        dsimp [a, b, m]; ring
      have hrt : Real.sqrt (a * b) = m * Real.sqrt (1 - ρ ^ 2 * t ^ 2) := by
        rw [hab_prod, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
      have h1mr : 0 ≤ 1 - ρ ^ 2 * t ^ 2 := by
        have ht2 : t ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ⟨ht0, ht1⟩) 2
          simpa [sq_abs] using this
        nlinarith
      have hsq_rhs :
          ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 =
            m * (1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2 := by
        have : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt (a * b) := by
          rw [add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0, mul_assoc, ← Real.sqrt_mul ha0]
          ring
        calc ((Real.sqrt a + Real.sqrt b) / 2) ^ 2
            = (Real.sqrt a + Real.sqrt b) ^ 2 / 4 := by ring
          _ = (2 * m + 2 * (m * Real.sqrt (1 - ρ ^ 2 * t ^ 2))) / 4 := by
            rw [this, hsum_ab, hrt]
          _ = m * (1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2 := by ring
      rw [← hsq_rhs, Real.sqrt_sq (by positivity)]
    have hRHS :
        m ^ p * ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) ^ p =
          ((Real.sqrt a + Real.sqrt b) / 2) ^ (2 * p) := by
      rw [← Real.mul_rpow hm_pos.le (by positivity)]
      have hm_eq : m * ((1 + Real.sqrt (1 - ρ ^ 2 * t ^ 2)) / 2) =
          ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 := by
        rw [hab_eq, Real.sq_sqrt (by positivity)]; ring
      rw [hm_eq, ← Real.rpow_natCast ((Real.sqrt a + Real.sqrt b) / 2) 2,
        ← Real.rpow_mul (by positivity)]
      congr 1
    rw [hLHS, hRHS] at hmul
    have hrpow := Real.rpow_le_rpow (by positivity) hmul (one_div_nonneg.mpr h2p0.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h2p0.ne', Real.rpow_one] at hrpow
    exact hrpow

/-- `ℓ_q` Minkowski inequality for paired expectations (`q ≥ 1`). -/
lemma minkowski_pair_expect {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 1 ≤ q)
    {a b : (ι → Bool) → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    ((E a ^ q + E b ^ q) / 2) ^ (1 / q) ≤
      E (fun x => ((a x ^ q + b x ^ q) / 2) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hsum_ineq : ∀ s : Finset (ι → Bool),
      ((∑ x ∈ s, a x) ^ q + (∑ x ∈ s, b x) ^ q) ^ (1 / q) ≤
        ∑ x ∈ s, (a x ^ q + b x ^ q) ^ (1 / q) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp [Real.zero_rpow hq0.ne', Real.zero_rpow (inv_pos.mpr hq0).ne']
    | @insert x₀ s hx₀ ih =>
        rw [Finset.sum_insert hx₀, Finset.sum_insert hx₀, Finset.sum_insert hx₀]
        let f0 : Fin 2 → ℝ := ![a x₀, b x₀]
        let g0 : Fin 2 → ℝ := ![∑ x ∈ s, a x, ∑ x ∈ s, b x]
        have hLp := Real.Lp_add_le (Finset.univ : Finset (Fin 2)) f0 g0 hq
        have hL :
            (∑ i : Fin 2, |f0 i + g0 i| ^ q) ^ (1 / q) =
              ((a x₀ + ∑ x ∈ s, a x) ^ q + (b x₀ + ∑ x ∈ s, b x) ^ q) ^ (1 / q) := by
          rw [Fin.sum_univ_two]
          have h0 : |f0 0 + g0 0| = a x₀ + ∑ x ∈ s, a x :=
            abs_of_nonneg (add_nonneg (ha x₀) (Finset.sum_nonneg fun x _ => ha x))
          have h1 : |f0 1 + g0 1| = b x₀ + ∑ x ∈ s, b x :=
            abs_of_nonneg (add_nonneg (hb x₀) (Finset.sum_nonneg fun x _ => hb x))
          simp only [f0, g0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
          rw [h0, h1]
        have hR1 :
            (∑ i : Fin 2, |f0 i| ^ q) ^ (1 / q) = (a x₀ ^ q + b x₀ ^ q) ^ (1 / q) := by
          rw [Fin.sum_univ_two]
          simp [f0, abs_of_nonneg (ha x₀), abs_of_nonneg (hb x₀)]
        have hR2 :
            (∑ i : Fin 2, |g0 i| ^ q) ^ (1 / q) =
              ((∑ x ∈ s, a x) ^ q + (∑ x ∈ s, b x) ^ q) ^ (1 / q) := by
          rw [Fin.sum_univ_two]
          simp [g0, abs_of_nonneg (Finset.sum_nonneg fun x _ => ha x),
            abs_of_nonneg (Finset.sum_nonneg fun x _ => hb x)]
        rw [hL, hR1, hR2] at hLp
        linarith
  have hmain := hsum_ineq Finset.univ
  have hcard_pos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hdiv := div_le_div_of_nonneg_right hmain
    (mul_nonneg hcard_pos.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / q)))
  have hLHS :
      ((∑ x, a x) ^ q + (∑ x, b x) ^ q) ^ (1 / q) / ((2 ^ Fintype.card ι : ℝ) * (2 : ℝ) ^ (1 / q)) =
        ((E a ^ q + E b ^ q) / 2) ^ (1 / q) := by
    unfold E
    have hSa : 0 ≤ ∑ x, a x := Finset.sum_nonneg fun x _ => ha x
    have hSb : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => hb x
    rw [Real.div_rpow hSa hcard_pos.le, Real.div_rpow hSb hcard_pos.le, ← add_div, div_div,
      Real.div_rpow (add_nonneg (Real.rpow_nonneg hSa q) (Real.rpow_nonneg hSb q)) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hcard_pos.le q) (by norm_num),
      ← Real.rpow_mul hcard_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hRHS :
      (∑ x, (a x ^ q + b x ^ q) ^ (1 / q)) / ((2 ^ Fintype.card ι : ℝ) * (2 : ℝ) ^ (1 / q)) =
        E (fun x => ((a x ^ q + b x ^ q) / 2) ^ (1 / q)) := by
    unfold E
    have hsub :
        (∑ x, (a x ^ q + b x ^ q) ^ (1 / q)) / (2 : ℝ) ^ (1 / q) =
          ∑ x, ((a x ^ q + b x ^ q) / 2) ^ (1 / q) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.div_rpow (add_nonneg (Real.rpow_nonneg (ha x) q) (Real.rpow_nonneg (hb x) q)) (by norm_num)]
    rw [mul_comm (2 ^ Fintype.card ι : ℝ) ((2 : ℝ) ^ (1 / q)), ← div_div, hsub]
  rw [hLHS, hRHS] at hdiv
  exact hdiv

/-- `n`-cube Borell Reverse Hypercontractivity for any `h ≥ 0`:
    `(E[h^(1 - ρ^2 / 2)])^(1 / (2 - ρ^2)) ≤ E[√(T_ρ h)]`. -/
theorem borell_rhc_rpow {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {h : (Fin n → Bool) → ℝ} (hh : ∀ x, 0 ≤ h x) :
    (E (fun x => h x ^ (1 - ρ ^ 2 / 2))) ^ (1 / (2 - ρ ^ 2)) ≤
      E (fun x => Real.sqrt (T ρ h x)) := by
  set p : ℝ := 1 - ρ ^ 2 / 2
  have hp_eq : 2 * p = 2 - ρ ^ 2 := by dsimp [p]; ring
  have h2p_ge1 : 1 ≤ 2 - ρ ^ 2 := by nlinarith
  have hp0 : 0 < p := by dsimp [p]; nlinarith
  have h2p0 : 0 < 2 * p := by linarith
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  induction n with
  | zero =>
      let c := h (fun _ => false)
      have hc : 0 ≤ c := hh _
      have hE1 : E (fun x => h x ^ p) = c ^ p := by
        have : (fun x => h x ^ p) = fun _ => c ^ p := by
          funext x; congr 1; exact congrArg h (Subsingleton.elim _ _)
        rw [this, E_const]
      have hE2 : E (fun x => Real.sqrt (T ρ h x)) = Real.sqrt c := by
        have hconst : h = fun _ => c := funext fun x => congrArg h (Subsingleton.elim _ _)
        have hT : (fun x => Real.sqrt (T ρ h x)) = fun _ => Real.sqrt c := by
          funext x; rw [hconst, T_const]
        rw [hT, E_const]
      rw [hE1, hE2, ← hp_eq, ← Real.rpow_mul hc, Real.sqrt_eq_rpow]
      apply le_of_eq
      congr 1
      field_simp [hp0.ne']
  | succ n ih =>
      have hhT : ∀ x, 0 ≤ sliceT h x := fun x => hh (Fin.cons true x)
      have hhF : ∀ x, 0 ≤ sliceF h x := fun x => hh (Fin.cons false x)
      have hTT : ∀ x, 0 ≤ T ρ (sliceT h) x := by
        intro x
        unfold T
        exact Finset.sum_nonneg fun y _ => mul_nonneg
          (Finset.prod_nonneg fun _ _ => Compression.kfac_nonneg (by linarith) (by linarith) _ _) (hhT y)
      have hTF : ∀ x, 0 ≤ T ρ (sliceF h) x := by
        intro x
        unfold T
        exact Finset.sum_nonneg fun y _ => mul_nonneg
          (Finset.prod_nonneg fun _ _ => Compression.kfac_nonneg (by linarith) (by linarith) _ _) (hhF y)
      have ihT := ih hhT
      have ihF := ih hhF
      let a : (Fin n → Bool) → ℝ := fun x => Real.sqrt (T ρ (sliceT h) x)
      let b : (Fin n → Bool) → ℝ := fun x => Real.sqrt (T ρ (sliceF h) x)
      have ha_nn : ∀ x, 0 ≤ a x := fun _ => Real.sqrt_nonneg _
      have hb_nn : ∀ x, 0 ≤ b x := fun _ => Real.sqrt_nonneg _
      have hsplit_RHS :
          E (fun x => Real.sqrt (T ρ h x)) =
            E (fun x =>
              (Real.sqrt (((1 + ρ) / 2) * T ρ (sliceT h) x + ((1 - ρ) / 2) * T ρ (sliceF h) x) +
               Real.sqrt (((1 - ρ) / 2) * T ρ (sliceT h) x + ((1 + ρ) / 2) * T ρ (sliceF h) x)) / 2) := by
        rw [E_eq_half_slices]
        have h1 : sliceT (fun y => Real.sqrt (T ρ h y)) =
            fun x => Real.sqrt (((1 + ρ) / 2) * T ρ (sliceT h) x + ((1 - ρ) / 2) * T ρ (sliceF h) x) := by
          funext x; unfold sliceT; dsimp only; rw [T_cons_eq]; simp [kfac]; rfl
        have h2 : sliceF (fun y => Real.sqrt (T ρ h y)) =
            fun x => Real.sqrt (((1 - ρ) / 2) * T ρ (sliceT h) x + ((1 + ρ) / 2) * T ρ (sliceF h) x) := by
          funext x; unfold sliceF; dsimp only; rw [T_cons_eq]; simp [kfac]; rfl
        rw [h1, h2]
        have havg :
            ∀ u v : (Fin n → Bool) → ℝ,
              (E u + E v) / 2 = E (fun x => (u x + v x) / 2) := by
          intro u v
          have : (fun x => (u x + v x) / 2) = fun x => (1 / 2 : ℝ) * u x + (1 / 2 : ℝ) * v x := by
            funext x; ring
          rw [this, E_add, E_smul, E_smul]; ring
        rw [havg]
      have hpt :
          ∀ x,
            ((a x ^ (2 * p) + b x ^ (2 * p)) / 2) ^ (1 / (2 * p)) ≤
              (Real.sqrt (((1 + ρ) / 2) * T ρ (sliceT h) x + ((1 - ρ) / 2) * T ρ (sliceF h) x) +
               Real.sqrt (((1 - ρ) / 2) * T ρ (sliceT h) x + ((1 + ρ) / 2) * T ρ (sliceF h) x)) / 2 := by
        intro x
        have ha_pow : a x ^ (2 * p) = (T ρ (sliceT h) x) ^ p := by
          dsimp [a]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hTT x)]
          congr 1; ring
        have hb_pow : b x ^ (2 * p) = (T ρ (sliceF h) x) ^ p := by
          dsimp [b]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hTF x)]
          congr 1; ring
        rw [ha_pow, hb_pow]
        exact borell_two_point_unnorm hρ0 hρ1 (hTT x) (hTF x)
      have h2p_ge1' : 1 ≤ 2 * p := hp_eq ▸ h2p_ge1
      have hmink := minkowski_pair_expect h2p_ge1' ha_nn hb_nn
      have hET_nn : 0 ≤ E (fun x => sliceT h x ^ p) := by
        rw [← E_const (ι := Fin n) 0]
        exact E_mono fun x => Real.rpow_nonneg (hhT x) p
      have hEF_nn : 0 ≤ E (fun x => sliceF h x ^ p) := by
        rw [← E_const (ι := Fin n) 0]
        exact E_mono fun x => Real.rpow_nonneg (hhF x) p
      have hEa_pow : E (fun x => sliceT h x ^ p) ≤ E a ^ (2 * p) := by
        rw [← hp_eq] at ihT
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hET_nn _) ihT h2p0.le
        rwa [← Real.rpow_mul hET_nn, one_div_mul_cancel h2p0.ne', Real.rpow_one] at hpow
      have hEb_pow : E (fun x => sliceF h x ^ p) ≤ E b ^ (2 * p) := by
        rw [← hp_eq] at ihF
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hEF_nn _) ihF h2p0.le
        rwa [← Real.rpow_mul hEF_nn, one_div_mul_cancel h2p0.ne', Real.rpow_one] at hpow
      have hLHS_eq :
          E (fun x => h x ^ p) =
            (E (fun x => sliceT h x ^ p) + E (fun x => sliceF h x ^ p)) / 2 :=
        E_eq_half_slices (fun x => h x ^ p)
      have hpow_le :
          ((E (fun x => sliceT h x ^ p) + E (fun x => sliceF h x ^ p)) / 2) ^ (1 / (2 * p)) ≤
            ((E a ^ (2 * p) + E b ^ (2 * p)) / 2) ^ (1 / (2 * p)) := by
        apply Real.rpow_le_rpow (by positivity) _ (one_div_nonneg.mpr h2p0.le)
        linarith
      rw [hsplit_RHS, ← hp_eq, hLHS_eq]
      exact hpow_le.trans (hmink.trans (E_mono hpt))

/-- Borell RHC specialized to `{0, 1}`-valued functions `g`:
    `(E g)^(1 / (2 - ρ^2)) ≤ E[√(T_ρ g)]`. -/
theorem borell_rhc_sqrt_zeroOne {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    (E g) ^ (1 / (2 - ρ ^ 2)) ≤ E (fun x => Real.sqrt (T ρ g x)) := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => (isUnitInterval_of_isZeroOne hg x).1
  have h := borell_rhc_rpow hρ0 hρ1 hg_nn
  have heq : (fun x => g x ^ (1 - ρ ^ 2 / 2)) = g := by
    funext x
    have hp0 : 0 < 1 - ρ ^ 2 / 2 := by nlinarith
    rcases hg x with hx | hx
    · rw [hx, Real.zero_rpow hp0.ne']
    · rw [hx, Real.one_rpow]
  rwa [heq] at h

/-- Borell RHC lower bound on `√c - E[√(T_ρ g)]` matching `SmallRhoV2Zone1.zone1_scalar_closure`. -/
theorem borell_rhc_sqrt_deficit {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 0 < E g) :
    Real.sqrt (E g) - E (fun x => Real.sqrt (T ρ g x)) ≤
      Real.sqrt (E g) * (1 - (E g) ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2)))) := by
  have hrhc := borell_rhc_sqrt_zeroOne hρ0 hρ1 hg
  have hexp : 1 / (2 - ρ ^ 2) = (1 / 2 : ℝ) + ρ ^ 2 / (2 * (2 - ρ ^ 2)) := by
    have hden : 2 - ρ ^ 2 ≠ 0 := by nlinarith
    field_simp [hden]
    ring
  have hfac :
      (E g) ^ (1 / (2 - ρ ^ 2)) =
        Real.sqrt (E g) * (E g) ^ (ρ ^ 2 / (2 * (2 - ρ ^ 2))) := by
    rw [hexp, Real.rpow_add hc0, ← Real.sqrt_eq_rpow]
  rw [hfac] at hrhc
  linarith

end BorellRHC

/-! ## 4. Bonami–Beckner Hypercontractivity (`2 -> 4`, `2 -> 6`, `2 -> 3`) -/

section Hypercontractivity

/-- Cauchy-Schwarz on the cube: `(E[u v])^2 ≤ E[u^2] * E[v^2]`. -/
lemma E_mul_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : (ι → Bool) → ℝ) :
    E (fun x => u x * v x) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => v x ^ 2) := by
  have hdisc : ∀ t : ℝ, 0 ≤ E (fun x => (t * u x + v x) ^ 2) := fun t => by
    rw [← E_const (ι := ι) 0]
    exact E_mono fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * E (fun x => u x ^ 2) + 2 * t * E (fun x => u x * v x) +
        E (fun x => v x ^ 2) := by
    intro t
    have heq : (fun x => (t * u x + v x) ^ 2) =
        fun x => t ^ 2 * u x ^ 2 + (2 * t) * (u x * v x) + v x ^ 2 := by
      funext x; ring
    have h := hdisc t
    rw [heq, E_add, E_add, E_smul, E_smul] at h
    exact h
  have hA : 0 ≤ E (fun x => u x ^ 2) := by
    rw [← E_const (ι := ι) 0]; exact E_mono fun _ => sq_nonneg _
  have hC : 0 ≤ E (fun x => v x ^ 2) := by
    rw [← E_const (ι := ι) 0]; exact E_mono fun _ => sq_nonneg _
  by_cases hA0 : E (fun x => u x ^ 2) = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * E (fun x => u x * v x) + E (fun x => v x ^ 2) := by
      intro t; simpa [hA0] using hquad t
    have hB0 : E (fun x => u x * v x) = 0 := by
      by_contra hne
      have hlt := hlin (-(E (fun x => v x ^ 2) + 1) / (2 * E (fun x => u x * v x)))
      have : 2 * (-(E (fun x => v x ^ 2) + 1) / (2 * E (fun x => u x * v x))) *
          E (fun x => u x * v x) + E (fun x => v x ^ 2) = -1 := by
        field_simp [hne]; ring
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < E (fun x => u x ^ 2) := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (-E (fun x => u x * v x) / E (fun x => u x ^ 2))
    have heq :
        (-E (fun x => u x * v x) / E (fun x => u x ^ 2)) ^ 2 * E (fun x => u x ^ 2) +
          2 * (-E (fun x => u x * v x) / E (fun x => u x ^ 2)) * E (fun x => u x * v x) +
          E (fun x => v x ^ 2) =
        (E (fun x => u x ^ 2) * E (fun x => v x ^ 2) - E (fun x => u x * v x) ^ 2) /
          E (fun x => u x ^ 2) := by
      field_simp [hApos.ne']; ring
    rw [heq, le_div_iff₀ (by positivity)] at hmin
    nlinarith

/-- `(2 → 4)` Bonami–Beckner Hypercontractivity by induction on `n`:
    for `ε^2 ≤ 1 / 3`, `E[(T_ε h)^4] ≤ (E[h^2])^2`. -/
theorem hc_two_to_four {n : ℕ} {ε : ℝ} (hε : ε ^ 2 ≤ 1 / 3) (h : (Fin n → Bool) → ℝ) :
    E (fun x => T ε h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  induction n with
  | zero =>
      let c := h (fun _ => false)
      have hc : h = fun _ => c := funext fun x => congrArg h (Subsingleton.elim _ _)
      rw [hc]
      simp only [T_const, E_const]
      ring_nf; rfl
  | succ n ih =>
      have ihS := ih (sliceS h)
      have ihD := ih (sliceD h)
      have hLHS :
          E (fun x => T ε h x ^ 4) =
            E (fun x => T ε (sliceS h) x ^ 4) +
            6 * ε ^ 2 * E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 2) +
            ε ^ 4 * E (fun x => T ε (sliceD h) x ^ 4) := by
        rw [E_eq_half_slices]
        have hT : sliceT (fun y => T ε h y ^ 4) =
            fun x => (T ε (sliceS h) x + ε * T ε (sliceD h) x) ^ 4 := by
          funext x; unfold sliceT; dsimp only; rw [T_cons_true]
        have hF : sliceF (fun y => T ε h y ^ 4) =
            fun x => (T ε (sliceS h) x - ε * T ε (sliceD h) x) ^ 4 := by
          funext x; unfold sliceF; dsimp only; rw [T_cons_false]
        rw [hT, hF]
        have hcomb :
            (E (fun x => (T ε (sliceS h) x + ε * T ε (sliceD h) x) ^ 4) +
             E (fun x => (T ε (sliceS h) x - ε * T ε (sliceD h) x) ^ 4)) / 2 =
              E (fun x =>
                T ε (sliceS h) x ^ 4 +
                (6 * ε ^ 2) * (T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 2) +
                ε ^ 4 * T ε (sliceD h) x ^ 4) := by
          have : (fun x =>
              ((T ε (sliceS h) x + ε * T ε (sliceD h) x) ^ 4 +
               (T ε (sliceS h) x - ε * T ε (sliceD h) x) ^ 4) / 2) =
              fun x =>
                T ε (sliceS h) x ^ 4 +
                (6 * ε ^ 2) * (T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 2) +
                ε ^ 4 * T ε (sliceD h) x ^ 4 := by
            funext x; ring
          have havg :
              ∀ u v : (Fin n → Bool) → ℝ, (E u + E v) / 2 = E (fun x => (u x + v x) / 2) := by
            intro u v
            have h' : (fun x => (u x + v x) / 2) = fun x => (1 / 2 : ℝ) * u x + (1 / 2 : ℝ) * v x := by
              funext x; ring
            rw [h', E_add, E_smul, E_smul]; ring
          rw [havg, this]
        rw [hcomb, E_add, E_add, E_smul, E_smul]
      have hCS_sq :
          E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 2) ^ 2 ≤
            (E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2)) ^ 2 := by
        have hcs := E_mul_sq_le (fun x => T ε (sliceS h) x ^ 2) (fun x => T ε (sliceD h) x ^ 2)
        have hS4 : E (fun x => (T ε (sliceS h) x ^ 2) ^ 2) = E (fun x => T ε (sliceS h) x ^ 4) := by
          congr 1; funext x; ring
        have hD4 : E (fun x => (T ε (sliceD h) x ^ 2) ^ 2) = E (fun x => T ε (sliceD h) x ^ 4) := by
          congr 1; funext x; ring
        rw [hS4, hD4] at hcs
        have hmul : E (fun x => T ε (sliceS h) x ^ 4) * E (fun x => T ε (sliceD h) x ^ 4) ≤
            E (fun x => sliceS h x ^ 2) ^ 2 * E (fun x => sliceD h x ^ 2) ^ 2 :=
          mul_le_mul ihS ihD
            (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity)
            (sq_nonneg _)
        calc E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 2) ^ 2
            ≤ E (fun x => T ε (sliceS h) x ^ 4) * E (fun x => T ε (sliceD h) x ^ 4) := hcs
          _ ≤ E (fun x => sliceS h x ^ 2) ^ 2 * E (fun x => sliceD h x ^ 2) ^ 2 := hmul
          _ = (E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2)) ^ 2 := by ring
      have hCS :
          E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 2) ≤
            E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2) := by
        have hnn : 0 ≤ E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2) :=
          mul_nonneg
            (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _)
            (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _)
        nlinarith [abs_le_of_sq_le_sq' hCS_sq hnn]
      have hES2 : 0 ≤ E (fun x => sliceS h x ^ 2) := by
        rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
      have hED2 : 0 ≤ E (fun x => sliceD h x ^ 2) := by
        rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
      have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
      have hε4 : ε ^ 4 ≤ 1 := by
        have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
        rw [this]
        nlinarith
      have h6ε2 : 6 * ε ^ 2 ≤ 2 := by linarith
      have hε4_nn : 0 ≤ ε ^ 4 := by positivity
      have t2 : 6 * ε ^ 2 * E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 2) ≤
          2 * (E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2)) :=
        (mul_le_mul_of_nonneg_left hCS (by positivity)).trans
          (mul_le_mul_of_nonneg_right h6ε2 (mul_nonneg hES2 hED2))
      have t3 : ε ^ 4 * E (fun x => T ε (sliceD h) x ^ 4) ≤ E (fun x => sliceD h x ^ 2) ^ 2 :=
        (mul_le_mul_of_nonneg_left ihD hε4_nn).trans
          (by simpa using mul_le_mul_of_nonneg_right hε4 (sq_nonneg (E (fun x => sliceD h x ^ 2))))
      rw [hLHS, E_sq_eq_sliceS_add_sliceD, add_sq]
      linarith

/-- Elementary `(2/3, 1/3)` Hölder inequality on the cube:
    `E[u^2 v] ≤ (E[u^3])^(2/3) * (E[v^3])^(1/3)` for `u, v ≥ 0`, expressed as a cube-free polynomial
    `E[u^2 v]^3 ≤ E[u^3]^2 * E[v^3]`. -/
lemma E_sq_mul_cube_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : (ι → Bool) → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    E (fun x => u x ^ 2 * v x) ^ 3 ≤
      E (fun x => u x ^ 3) ^ 2 * E (fun x => v x ^ 3) := by
  have hU3 : 0 ≤ E (fun x => u x ^ 3) := by
    rw [← E_const (ι := ι) 0]; exact E_mono fun x => pow_nonneg (hu x) 3
  have hV3 : 0 ≤ E (fun x => v x ^ 3) := by
    rw [← E_const (ι := ι) 0]; exact E_mono fun x => pow_nonneg (hv x) 3
  have hUV : 0 ≤ E (fun x => u x ^ 2 * v x) := by
    rw [← E_const (ι := ι) 0]; exact E_mono fun x => mul_nonneg (sq_nonneg _) (hv x)
  by_cases hU0 : E (fun x => u x ^ 3) = 0
  · have hux0 : ∀ x, u x = 0 := by
      intro x
      have hx_le : u x ^ 3 ≤ ∑ y, u y ^ 3 :=
        Finset.single_le_sum (fun y _ => pow_nonneg (hu y) 3) (Finset.mem_univ x)
      have hsum0 : ∑ y, u y ^ 3 = 0 := by
        unfold E at hU0
        exact (div_eq_zero_iff.mp hU0).resolve_right (by positivity)
      have hpow0 : u x ^ 3 = 0 := le_antisymm (hsum0 ▸ hx_le) (pow_nonneg (hu x) 3)
      by_contra hne
      have : 0 < u x ^ 3 := pow_pos (lt_of_le_of_ne (hu x) (Ne.symm hne)) 3
      linarith
    have h0 : E (fun x => u x ^ 2 * v x) = 0 := by
      unfold E; simp [hux0]
    rw [h0, hU0]; norm_num
  · by_cases hV0 : E (fun x => v x ^ 3) = 0
    · have hvx0 : ∀ x, v x = 0 := by
        intro x
        have hx_le : v x ^ 3 ≤ ∑ y, v y ^ 3 :=
          Finset.single_le_sum (fun y _ => pow_nonneg (hv y) 3) (Finset.mem_univ x)
        have hsum0 : ∑ y, v y ^ 3 = 0 := by
          unfold E at hV0
          exact (div_eq_zero_iff.mp hV0).resolve_right (by positivity)
        have hpow0 : v x ^ 3 = 0 := le_antisymm (hsum0 ▸ hx_le) (pow_nonneg (hv x) 3)
        by_contra hne
        have : 0 < v x ^ 3 := pow_pos (lt_of_le_of_ne (hv x) (Ne.symm hne)) 3
        linarith
      have h0 : E (fun x => u x ^ 2 * v x) = 0 := by
        unfold E; simp [hvx0]
      rw [h0, hV0]; norm_num
    · have hUpos : 0 < E (fun x => u x ^ 3) := lt_of_le_of_ne hU3 (Ne.symm hU0)
      have hVpos : 0 < E (fun x => v x ^ 3) := lt_of_le_of_ne hV3 (Ne.symm hV0)
      set a := E (fun x => u x ^ 3) ^ ((1 : ℝ) / 3)
      set b := E (fun x => v x ^ 3) ^ ((1 : ℝ) / 3)
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hUpos _
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hVpos _
      have ha3 : a ^ 3 = E (fun x => u x ^ 3) := by
        dsimp [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hUpos.le]
        norm_num
      have hb3 : b ^ 3 = E (fun x => v x ^ 3) := by
        dsimp [b]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hVpos.le]
        norm_num
      have hAMGM : ∀ x, 3 * (u x / a) ^ 2 * (v x / b) ≤ 2 * (u x / a) ^ 3 + (v x / b) ^ 3 := by
        intro x
        have h1 : 0 ≤ (u x / a - v x / b) ^ 2 * (2 * (u x / a) + v x / b) :=
          mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (div_nonneg (hu x) ha_pos.le))
            (div_nonneg (hv x) hb_pos.le))
        linarith
      have hE_amgm := E_mono hAMGM
      have hL :
          E (fun x => 3 * (u x / a) ^ 2 * (v x / b)) =
            3 * E (fun x => u x ^ 2 * v x) / (a ^ 2 * b) := by
        have : (fun x => 3 * (u x / a) ^ 2 * (v x / b)) =
            fun x => (3 / (a ^ 2 * b)) * (u x ^ 2 * v x) := by
          funext x; ring
        rw [this, E_smul]
        ring
      have hR :
          E (fun x => 2 * (u x / a) ^ 3 + (v x / b) ^ 3) = 3 := by
        have : (fun x => 2 * (u x / a) ^ 3 + (v x / b) ^ 3) =
            fun x => (2 / a ^ 3) * (u x ^ 3) + (1 / b ^ 3) * (v x ^ 3) := by
          funext x; ring
        rw [this, E_add, E_smul, E_smul, ← ha3, ← hb3]
        field_simp [ha_pos.ne', hb_pos.ne']
        norm_num
      rw [hL, hR, div_le_iff₀ (by positivity)] at hE_amgm
      have h1 : E (fun x => u x ^ 2 * v x) ≤ a ^ 2 * b := by linarith
      have hpow := pow_le_pow_left₀ hUV h1 3
      calc E (fun x => u x ^ 2 * v x) ^ 3
          ≤ (a ^ 2 * b) ^ 3 := hpow
        _ = (a ^ 3) ^ 2 * b ^ 3 := by ring
        _ = E (fun x => u x ^ 3) ^ 2 * E (fun x => v x ^ 3) := by rw [ha3, hb3]

/-- `(2 → 6)` Bonami–Beckner Hypercontractivity by induction on `n`:
    for `ε^2 ≤ 1 / 5`, `E[(T_ε h)^6] ≤ (E[h^2])^3`. -/
theorem hc_two_to_six {n : ℕ} {ε : ℝ} (hε : ε ^ 2 ≤ 1 / 5) (h : (Fin n → Bool) → ℝ) :
    E (fun x => T ε h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  induction n with
  | zero =>
      let c := h (fun _ => false)
      have hc : h = fun _ => c := funext fun x => congrArg h (Subsingleton.elim _ _)
      rw [hc]
      simp only [T_const, E_const]
      ring_nf; rfl
  | succ n ih =>
      have ihS := ih (sliceS h)
      have ihD := ih (sliceD h)
      have hLHS :
          E (fun x => T ε h x ^ 6) =
            E (fun x => T ε (sliceS h) x ^ 6) +
            15 * ε ^ 2 * E (fun x => T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2) +
            15 * ε ^ 4 * E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4) +
            ε ^ 6 * E (fun x => T ε (sliceD h) x ^ 6) := by
        rw [E_eq_half_slices]
        have hT : sliceT (fun y => T ε h y ^ 6) =
            fun x => (T ε (sliceS h) x + ε * T ε (sliceD h) x) ^ 6 := by
          funext x; unfold sliceT; dsimp only; rw [T_cons_true]
        have hF : sliceF (fun y => T ε h y ^ 6) =
            fun x => (T ε (sliceS h) x - ε * T ε (sliceD h) x) ^ 6 := by
          funext x; unfold sliceF; dsimp only; rw [T_cons_false]
        rw [hT, hF]
        have hcomb :
            (E (fun x => (T ε (sliceS h) x + ε * T ε (sliceD h) x) ^ 6) +
             E (fun x => (T ε (sliceS h) x - ε * T ε (sliceD h) x) ^ 6)) / 2 =
              E (fun x =>
                T ε (sliceS h) x ^ 6 +
                (15 * ε ^ 2) * (T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2) +
                (15 * ε ^ 4) * (T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4) +
                ε ^ 6 * T ε (sliceD h) x ^ 6) := by
          have : (fun x =>
              ((T ε (sliceS h) x + ε * T ε (sliceD h) x) ^ 6 +
               (T ε (sliceS h) x - ε * T ε (sliceD h) x) ^ 6) / 2) =
              fun x =>
                T ε (sliceS h) x ^ 6 +
                (15 * ε ^ 2) * (T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2) +
                (15 * ε ^ 4) * (T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4) +
                ε ^ 6 * T ε (sliceD h) x ^ 6 := by
            funext x; ring
          have havg :
              ∀ u v : (Fin n → Bool) → ℝ, (E u + E v) / 2 = E (fun x => (u x + v x) / 2) := by
            intro u v
            have h' : (fun x => (u x + v x) / 2) = fun x => (1 / 2 : ℝ) * u x + (1 / 2 : ℝ) * v x := by
              funext x; ring
            rw [h', E_add, E_smul, E_smul]; ring
          rw [havg, this]
        rw [hcomb, E_add, E_add, E_add, E_smul, E_smul, E_smul]
      have hES2 : 0 ≤ E (fun x => sliceS h x ^ 2) := by
        rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
      have hED2 : 0 ≤ E (fun x => sliceD h x ^ 2) := by
        rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
      have h42 :
          E (fun x => T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2) ≤
            E (fun x => sliceS h x ^ 2) ^ 2 * E (fun x => sliceD h x ^ 2) := by
        have hhol := E_sq_mul_cube_le
          (u := fun x => T ε (sliceS h) x ^ 2) (v := fun x => T ε (sliceD h) x ^ 2)
          (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
        have heq1 : (fun x => (T ε (sliceS h) x ^ 2) ^ 2 * T ε (sliceD h) x ^ 2) =
            fun x => T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2 := by funext x; ring
        have heq2 : (fun x => (T ε (sliceS h) x ^ 2) ^ 3) =
            fun x => T ε (sliceS h) x ^ 6 := by funext x; ring
        have heq3 : (fun x => (T ε (sliceD h) x ^ 2) ^ 3) =
            fun x => T ε (sliceD h) x ^ 6 := by funext x; ring
        rw [heq1, heq2, heq3] at hhol
        have hpow3 :
            E (fun x => T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2) ^ 3 ≤
              (E (fun x => sliceS h x ^ 2) ^ 2 * E (fun x => sliceD h x ^ 2)) ^ 3 := by
          calc E (fun x => T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2) ^ 3
              ≤ E (fun x => T ε (sliceS h) x ^ 6) ^ 2 * E (fun x => T ε (sliceD h) x ^ 6) := hhol
            _ ≤ (E (fun x => sliceS h x ^ 2) ^ 3) ^ 2 * E (fun x => sliceD h x ^ 2) ^ 3 := by
                exact mul_le_mul (pow_le_pow_left₀
                  (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun x => by positivity) ihS 2)
                  ihD (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun x => by positivity)
                  (sq_nonneg _)
            _ = (E (fun x => sliceS h x ^ 2) ^ 2 * E (fun x => sliceD h x ^ 2)) ^ 3 := by ring
        by_contra hlt
        push_neg at hlt
        have hpow_lt := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      have h24 :
          E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4) ≤
            E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2) ^ 2 := by
        have hhol := E_sq_mul_cube_le
          (u := fun x => T ε (sliceD h) x ^ 2) (v := fun x => T ε (sliceS h) x ^ 2)
          (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
        have heq1 : (fun x => (T ε (sliceD h) x ^ 2) ^ 2 * T ε (sliceS h) x ^ 2) =
            fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4 := by funext x; ring
        have heq2 : (fun x => (T ε (sliceD h) x ^ 2) ^ 3) =
            fun x => T ε (sliceD h) x ^ 6 := by funext x; ring
        have heq3 : (fun x => (T ε (sliceS h) x ^ 2) ^ 3) =
            fun x => T ε (sliceS h) x ^ 6 := by funext x; ring
        rw [heq1, heq2, heq3] at hhol
        have hpow3 :
            E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4) ^ 3 ≤
              (E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2) ^ 2) ^ 3 := by
          calc E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4) ^ 3
              ≤ E (fun x => T ε (sliceD h) x ^ 6) ^ 2 * E (fun x => T ε (sliceS h) x ^ 6) := hhol
            _ ≤ (E (fun x => sliceD h x ^ 2) ^ 3) ^ 2 * E (fun x => sliceS h x ^ 2) ^ 3 := by
                exact mul_le_mul (pow_le_pow_left₀
                  (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun x => by positivity) ihD 2)
                  ihS (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun x => by positivity)
                  (sq_nonneg _)
            _ = (E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2) ^ 2) ^ 3 := by ring
        by_contra hlt
        push_neg at hlt
        have hpow_lt := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      have h15_2 : 15 * ε ^ 2 ≤ 3 := by linarith
      have h15_4 : 15 * ε ^ 4 ≤ 3 := by
        have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg ε]
      have hε6 : ε ^ 6 ≤ 1 := by
        have : ε ^ 6 = (ε ^ 2) ^ 3 := by ring
        rw [this]
        nlinarith [sq_nonneg ε]
      rw [hLHS, E_sq_eq_sliceS_add_sliceD]
      have hexp :
          (E (fun x => sliceS h x ^ 2) + E (fun x => sliceD h x ^ 2)) ^ 3 =
            E (fun x => sliceS h x ^ 2) ^ 3 +
            3 * (E (fun x => sliceS h x ^ 2) ^ 2 * E (fun x => sliceD h x ^ 2)) +
            3 * (E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2) ^ 2) +
            E (fun x => sliceD h x ^ 2) ^ 3 := by ring
      rw [hexp]
      have hε2_nn : 0 ≤ 15 * ε ^ 2 := by positivity
      have hε4_nn : 0 ≤ 15 * ε ^ 4 := by positivity
      have hε6_nn : 0 ≤ ε ^ 6 := by positivity
      have t2 : 15 * ε ^ 2 * E (fun x => T ε (sliceS h) x ^ 4 * T ε (sliceD h) x ^ 2) ≤
          3 * (E (fun x => sliceS h x ^ 2) ^ 2 * E (fun x => sliceD h x ^ 2)) :=
        (mul_le_mul_of_nonneg_left h42 hε2_nn).trans
          (mul_le_mul_of_nonneg_right h15_2 (by positivity))
      have t3 : 15 * ε ^ 4 * E (fun x => T ε (sliceS h) x ^ 2 * T ε (sliceD h) x ^ 4) ≤
          3 * (E (fun x => sliceS h x ^ 2) * E (fun x => sliceD h x ^ 2) ^ 2) :=
        (mul_le_mul_of_nonneg_left h24 hε4_nn).trans
          (mul_le_mul_of_nonneg_right h15_4 (by positivity))
      have t4 : ε ^ 6 * E (fun x => T ε (sliceD h) x ^ 6) ≤ E (fun x => sliceD h x ^ 2) ^ 3 :=
        (mul_le_mul_of_nonneg_left ihD hε6_nn).trans
          (by simpa using mul_le_mul_of_nonneg_right hε6 (by positivity))
      linarith

/-- Two-point `(2 → 3)` hypercontractivity polynomial inequality:
    for `ε^2 ≤ 1 / 2`, `((|s + ε d|^3 + |s - ε d|^3) / 2)^2 ≤ (s^2 + d^2)^3`. -/
private lemma two_point_two_to_three {ε s d : ℝ} (hε : ε ^ 2 ≤ 1 / 2) :
    ((|s + ε * d| ^ 3 + |s - ε * d| ^ 3) / 2) ^ 2 ≤ (s ^ 2 + d ^ 2) ^ 3 := by
  have hcase : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ε ^ 2 ≤ 1 / 2 →
      ((|u + |ε| * v| ^ 3 + |u - |ε| * v| ^ 3) / 2) ^ 2 ≤ (u ^ 2 + v ^ 2) ^ 3 := by
    intro u v hu hv hε'
    have hε_abs : |ε| ^ 2 ≤ 1 / 2 := by simpa [sq_abs] using hε'
    have h1 : |u + |ε| * v| = u + |ε| * v := abs_of_nonneg (by positivity)
    rw [h1]
    rcases le_total (|ε| * v) u with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have heq : ((u + |ε| * v) ^ 3 + (u - |ε| * v) ^ 3) / 2 = u ^ 3 + 3 * u * (ε ^ 2 * v ^ 2) := by
        calc ((u + |ε| * v) ^ 3 + (u - |ε| * v) ^ 3) / 2
            = u ^ 3 + 3 * u * (|ε| ^ 2 * v ^ 2) := by ring
          _ = u ^ 3 + 3 * u * (ε ^ 2 * v ^ 2) := by rw [sq_abs]
      rw [heq]
      have hdiff : (u ^ 2 + v ^ 2) ^ 3 - (u ^ 3 + 3 * u * (ε ^ 2 * v ^ 2)) ^ 2 =
          u ^ 2 * v ^ 2 * (3 * u ^ 2 * (1 - 2 * ε ^ 2) + (3 * v ^ 2 - 9 * ε ^ 4 * v ^ 2)) + v ^ 6 := by
        ring
      have h1m : 0 ≤ 1 - 2 * ε ^ 2 := by linarith
      have h9 : 9 * ε ^ 4 ≤ 3 := by nlinarith [sq_nonneg ε]
      have h3v : 0 ≤ 3 * v ^ 2 - 9 * ε ^ 4 * v ^ 2 := by
        have : 3 * v ^ 2 - 9 * ε ^ 4 * v ^ 2 = (3 - 9 * ε ^ 4) * v ^ 2 := by ring
        rw [this]; exact mul_nonneg (by linarith) (sq_nonneg v)
      have hnonneg : 0 ≤ (u ^ 2 + v ^ 2) ^ 3 - (u ^ 3 + 3 * u * (ε ^ 2 * v ^ 2)) ^ 2 := by
        rw [hdiff]
        exact add_nonneg
          (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) h1m) h3v))
          (by positivity)
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
      have heq : ((u + |ε| * v) ^ 3 + (- (u - |ε| * v)) ^ 3) / 2 =
          |ε| * v * (3 * u ^ 2 + ε ^ 2 * v ^ 2) := by
        calc ((u + |ε| * v) ^ 3 + (- (u - |ε| * v)) ^ 3) / 2
            = |ε| * v * (3 * u ^ 2 + |ε| ^ 2 * v ^ 2) := by ring
          _ = |ε| * v * (3 * u ^ 2 + ε ^ 2 * v ^ 2) := by rw [sq_abs]
      rw [heq]
      have hsq : (|ε| * v * (3 * u ^ 2 + ε ^ 2 * v ^ 2)) ^ 2 =
          ε ^ 2 * v ^ 2 * (3 * u ^ 2 + ε ^ 2 * v ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
      rw [hsq]
      set t := ε ^ 2 * v ^ 2
      have ht_nn : 0 ≤ t := by positivity
      have hv2 : 2 * t ≤ v ^ 2 := by dsimp [t]; nlinarith [sq_nonneg v]
      have hu2_le_t : u ^ 2 ≤ t := by
        have hsq_le := pow_le_pow_left₀ hu hge 2
        rw [mul_pow, sq_abs] at hsq_le
        exact hsq_le
      have hpoly : (u ^ 2 + 2 * t) ^ 3 - t * (3 * u ^ 2 + t) ^ 2 =
          u ^ 6 + 3 * u ^ 2 * t * (t - u ^ 2) + 3 * u ^ 2 * t ^ 2 + 7 * t ^ 3 := by ring
      have hdiff_nn : 0 ≤ (u ^ 2 + 2 * t) ^ 3 - t * (3 * u ^ 2 + t) ^ 2 := by
        rw [hpoly]
        have htu : 0 ≤ t - u ^ 2 := sub_nonneg.mpr hu2_le_t
        positivity
      have hmono : (u ^ 2 + 2 * t) ^ 3 ≤ (u ^ 2 + v ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      change t * (3 * u ^ 2 + t) ^ 2 ≤ (u ^ 2 + v ^ 2) ^ 3
      linarith
  have h1 : (|s + ε * d| ^ 3 + |s - ε * d| ^ 3) =
      (abs (|s| + |ε| * |d|) ^ 3 + abs (|s| - |ε| * |d|) ^ 3) := by
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 (ε * d) with hed | hed
    · rw [abs_of_nonneg hs, ← abs_mul, abs_of_nonneg hed]
    · have h1 : |s + ε * d| = abs (|s| - |ε| * |d|) := by
        rw [abs_of_nonneg hs, ← abs_mul, abs_of_nonpos hed]; ring_nf
      have h2 : |s - ε * d| = abs (|s| + |ε| * |d|) := by
        rw [abs_of_nonneg hs, ← abs_mul, abs_of_nonpos hed]; ring_nf
      rw [h1, h2, add_comm]
    · have h1 : |s + ε * d| = abs (|s| - |ε| * |d|) := by
        rw [abs_of_nonpos hs, ← abs_mul, abs_of_nonneg hed, ← abs_neg (s + ε * d)]; ring_nf
      have h2 : |s - ε * d| = abs (|s| + |ε| * |d|) := by
        rw [abs_of_nonpos hs, ← abs_mul, abs_of_nonneg hed, ← abs_neg (s - ε * d)]; ring_nf
      rw [h1, h2, add_comm]
    · have h1 : |s + ε * d| = abs (|s| + |ε| * |d|) := by
        rw [abs_of_nonpos hs, ← abs_mul, abs_of_nonpos hed, ← abs_neg (s + ε * d)]; ring_nf
      have h2 : |s - ε * d| = abs (|s| - |ε| * |d|) := by
        rw [abs_of_nonpos hs, ← abs_mul, abs_of_nonpos hed, ← abs_neg (s - ε * d)]; ring_nf
      rw [h1, h2]
  have h2 : (|s| ^ 2 + |d| ^ 2) ^ 3 = (s ^ 2 + d ^ 2) ^ 3 := by rw [sq_abs, sq_abs]
  rw [h1, ← h2]
  exact hcase |s| |d| (abs_nonneg s) (abs_nonneg d) hε

/-- `(2 → 3)` Bonami–Beckner Hypercontractivity by induction on `n`:
    for `ε^2 ≤ 1 / 2`, `(E[|T_ε h|^3])^(2/3) ≤ E[h^2]`. -/
theorem hc_two_to_three {n : ℕ} {ε : ℝ} (hε : ε ^ 2 ≤ 1 / 2) (h : (Fin n → Bool) → ℝ) :
    E (fun x => |T ε h x| ^ 3) ^ ((2 : ℝ) / 3) ≤ E (fun x => h x ^ 2) := by
  induction n with
  | zero =>
      let c := h (fun _ => false)
      have hc : h = fun _ => c := funext fun x => congrArg h (Subsingleton.elim _ _)
      rw [hc]
      simp only [T_const, E_const]
      have : (|c| ^ 3) ^ ((2 : ℝ) / 3) = (|c| ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by norm_cast
      rw [this, ← Real.rpow_mul (abs_nonneg c)]
      norm_num [sq_abs]
  | succ n ih =>
      have ihS := ih (sliceS h)
      have ihD := ih (sliceD h)
      have hE_split :
          E (fun x => |T ε h x| ^ 3) =
            E (fun x => (|T ε (sliceS h) x + ε * T ε (sliceD h) x| ^ 3 +
              |T ε (sliceS h) x - ε * T ε (sliceD h) x| ^ 3) / 2) := by
        rw [E_eq_half_slices]
        have hT : sliceT (fun y => |T ε h y| ^ 3) =
            fun x => |T ε (sliceS h) x + ε * T ε (sliceD h) x| ^ 3 := by
          funext x; unfold sliceT; dsimp only; rw [T_cons_true]
        have hF : sliceF (fun y => |T ε h y| ^ 3) =
            fun x => |T ε (sliceS h) x - ε * T ε (sliceD h) x| ^ 3 := by
          funext x; unfold sliceF; dsimp only; rw [T_cons_false]
        rw [hT, hF]
        have havg :
            ∀ u v : (Fin n → Bool) → ℝ, (E u + E v) / 2 = E (fun x => (u x + v x) / 2) := by
          intro u v
          have h' : (fun x => (u x + v x) / 2) = fun x => (1 / 2 : ℝ) * u x + (1 / 2 : ℝ) * v x := by
            funext x; ring
          rw [h', E_add, E_smul, E_smul]; ring
        rw [havg]
      have hpt :
          ∀ x,
            (|T ε (sliceS h) x + ε * T ε (sliceD h) x| ^ 3 +
             |T ε (sliceS h) x - ε * T ε (sliceD h) x| ^ 3) / 2 ≤
              (T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ ((3 : ℝ) / 2) := by
        intro x
        have h2pt := two_point_two_to_three hε (s := T ε (sliceS h) x) (d := T ε (sliceD h) x)
        have hnn : 0 ≤ (T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ ((3 : ℝ) / 2) := by positivity
        have hrpow := Real.rpow_le_rpow (sq_nonneg _) h2pt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hL :
            (((|T ε (sliceS h) x + ε * T ε (sliceD h) x| ^ 3 +
              |T ε (sliceS h) x - ε * T ε (sliceD h) x| ^ 3) / 2) ^ 2) ^ ((1 : ℝ) / 2) =
            (|T ε (sliceS h) x + ε * T ε (sliceD h) x| ^ 3 +
              |T ε (sliceS h) x - ε * T ε (sliceD h) x| ^ 3) / 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          norm_num
        have hR :
            ((T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ 3) ^ ((1 : ℝ) / 2) =
            (T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
          norm_num
        rwa [hL, hR] at hrpow
      have hE_le :
          E (fun x => |T ε h x| ^ 3) ≤
            E (fun x => (T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ ((3 : ℝ) / 2)) := by
        rw [hE_split]; exact E_mono hpt
      have hE_nn : 0 ≤ E (fun x => |T ε h x| ^ 3) := by
        rw [← E_const (ι := Fin (n + 1)) 0]; exact E_mono fun _ => by positivity
      have hpow_le := Real.rpow_le_rpow hE_nn hE_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hLp := Real.Lp_add_le (Finset.univ : Finset (Fin n → Bool))
        (fun x => T ε (sliceS h) x ^ 2) (fun x => T ε (sliceD h) x ^ 2) (p := 3 / 2) (by norm_num)
      have hcard_pos : (0 : ℝ) < 2 ^ Fintype.card (Fin n) := by positivity
      have hdiv := div_le_div_of_nonneg_right hLp (Real.rpow_nonneg hcard_pos.le ((2 : ℝ) / 3))
      have hconv : 1 / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
      rw [hconv] at hdiv
      have hnorm : ∀ u : (Fin n → Bool) → ℝ,
          (∑ x : Fin n → Bool, |u x| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) /
            (2 ^ Fintype.card (Fin n) : ℝ) ^ ((2 : ℝ) / 3) =
          E (fun x => |u x| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
        intro u
        unfold E
        rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => by positivity) hcard_pos.le]
      have hL_norm :
          E (fun x => (T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤
            E (fun x => |T ε (sliceS h) x| ^ 3) ^ ((2 : ℝ) / 3) +
            E (fun x => |T ε (sliceD h) x| ^ 3) ^ ((2 : ℝ) / 3) := by
        have h1 :
            (∑ x : Fin n → Bool, |T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) /
              (2 ^ Fintype.card (Fin n) : ℝ) ^ ((2 : ℝ) / 3) =
            E (fun x => (T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
          have : (fun x => |T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2| ^ ((3 : ℝ) / 2)) =
              fun x => (T ε (sliceS h) x ^ 2 + T ε (sliceD h) x ^ 2) ^ ((3 : ℝ) / 2) := by
            funext x; rw [abs_of_nonneg (by positivity)]
          rw [this]
          unfold E
          rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => by positivity) hcard_pos.le]
        have h2 :
            (∑ x : Fin n → Bool, |T ε (sliceS h) x ^ 2| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) /
              (2 ^ Fintype.card (Fin n) : ℝ) ^ ((2 : ℝ) / 3) =
            E (fun x => |T ε (sliceS h) x| ^ 3) ^ ((2 : ℝ) / 3) := by
          have : (fun x => |T ε (sliceS h) x ^ 2| ^ ((3 : ℝ) / 2)) =
              fun x => |T ε (sliceS h) x| ^ 3 := by
            funext x
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (abs_nonneg _)]
            norm_num
          rw [this]
          unfold E
          rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => by positivity) hcard_pos.le]
        have h3 :
            (∑ x : Fin n → Bool, |T ε (sliceD h) x ^ 2| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) /
              (2 ^ Fintype.card (Fin n) : ℝ) ^ ((2 : ℝ) / 3) =
            E (fun x => |T ε (sliceD h) x| ^ 3) ^ ((2 : ℝ) / 3) := by
          have : (fun x => |T ε (sliceD h) x ^ 2| ^ ((3 : ℝ) / 2)) =
              fun x => |T ε (sliceD h) x| ^ 3 := by
            funext x
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (abs_nonneg _)]
            norm_num
          rw [this]
          unfold E
          rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => by positivity) hcard_pos.le]
        rw [add_div, h1, h2, h3] at hdiv
        exact hdiv
      rw [E_sq_eq_sliceS_add_sliceD]
      exact hpow_le.trans (hL_norm.trans (add_le_add ihS ihD))

/-- 4th-moment bound on `T_ρ (hiDegPart f)` via `(2 → 4)` HC (`3 * ρ^2 ≤ 1`). -/
theorem E_T_hiDegPart_pow4_le {n : ℕ} {ρ : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    E (fun x => T ρ (hiDegPart f) x ^ 4) ≤ (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 := by
  set ε : ℝ := 1 / Real.sqrt 3
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hε2 : ε ^ 2 = 1 / 3 := by
    dsimp [ε]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hT : ∀ x, T ρ (hiDegPart f) x = T ε (T (Real.sqrt 3 * ρ) (hiDegPart f)) x := by
    intro x
    rw [T_comp]
    have heq : ε * (Real.sqrt 3 * ρ) = ρ := by
      dsimp [ε]; field_simp [hs3.ne']
    rw [heq]
  have hhc := hc_two_to_four (le_of_eq hε2) (T (Real.sqrt 3 * ρ) (hiDegPart f))
  have hT_eq : (fun x => T ρ (hiDegPart f) x ^ 4) =
      fun x => T ε (T (Real.sqrt 3 * ρ) (hiDegPart f)) x ^ 4 := by
    funext x; rw [hT x]
  rw [hT_eq]
  have hsq : E (fun x => T (Real.sqrt 3 * ρ) (hiDegPart f) x ^ 2) ≤
      (Real.sqrt 3 * ρ) ^ 4 * remEnergy f := by
    have hsr : |Real.sqrt 3 * ρ| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt (by norm_num)]
      exact hρ
    exact E_T_hiDegPart_sq_le hsr f
  have hsr4 : (Real.sqrt 3 * ρ) ^ 4 = (3 * ρ ^ 2) ^ 2 := by
    calc (Real.sqrt 3 * ρ) ^ 4 = ((Real.sqrt 3) ^ 2 * ρ ^ 2) ^ 2 := by ring
      _ = (3 * ρ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hsr4] at hsq
  have hE_nn : 0 ≤ E (fun x => T (Real.sqrt 3 * ρ) (hiDegPart f) x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hpow := pow_le_pow_left₀ hE_nn hsq 2
  calc E (fun x => T ε (T (Real.sqrt 3 * ρ) (hiDegPart f)) x ^ 4)
      ≤ E (fun x => T (Real.sqrt 3 * ρ) (hiDegPart f) x ^ 2) ^ 2 := hhc
    _ ≤ ((3 * ρ ^ 2) ^ 2 * remEnergy f) ^ 2 := hpow
    _ = (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 := by ring

/-- 6th-moment bound on `T_ρ (hiDegPart f)` via `(2 → 6)` HC (`5 * ρ^2 ≤ 1`). -/
theorem E_T_hiDegPart_pow6_le {n : ℕ} {ρ : ℝ} (hρ : 5 * ρ ^ 2 ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    E (fun x => T ρ (hiDegPart f) x ^ 6) ≤ (5 * ρ ^ 2) ^ 6 * remEnergy f ^ 3 := by
  set ε : ℝ := 1 / Real.sqrt 5
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hε2 : ε ^ 2 = 1 / 5 := by
    dsimp [ε]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hT : ∀ x, T ρ (hiDegPart f) x = T ε (T (Real.sqrt 5 * ρ) (hiDegPart f)) x := by
    intro x
    rw [T_comp]
    have heq : ε * (Real.sqrt 5 * ρ) = ρ := by
      dsimp [ε]; field_simp [hs5.ne']
    rw [heq]
  have hhc := hc_two_to_six (le_of_eq hε2) (T (Real.sqrt 5 * ρ) (hiDegPart f))
  have hT_eq : (fun x => T ρ (hiDegPart f) x ^ 6) =
      fun x => T ε (T (Real.sqrt 5 * ρ) (hiDegPart f)) x ^ 6 := by
    funext x; rw [hT x]
  rw [hT_eq]
  have hsq : E (fun x => T (Real.sqrt 5 * ρ) (hiDegPart f) x ^ 2) ≤
      (Real.sqrt 5 * ρ) ^ 4 * remEnergy f := by
    have hsr : |Real.sqrt 5 * ρ| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt (by norm_num)]
      exact hρ
    exact E_T_hiDegPart_sq_le hsr f
  have hsr4 : (Real.sqrt 5 * ρ) ^ 4 = (5 * ρ ^ 2) ^ 2 := by
    calc (Real.sqrt 5 * ρ) ^ 4 = ((Real.sqrt 5) ^ 2 * ρ ^ 2) ^ 2 := by ring
      _ = (5 * ρ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hsr4] at hsq
  have hE_nn : 0 ≤ E (fun x => T (Real.sqrt 5 * ρ) (hiDegPart f) x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hpow := pow_le_pow_left₀ hE_nn hsq 3
  calc E (fun x => T ε (T (Real.sqrt 5 * ρ) (hiDegPart f)) x ^ 6)
      ≤ E (fun x => T (Real.sqrt 5 * ρ) (hiDegPart f) x ^ 2) ^ 3 := hhc
    _ ≤ ((5 * ρ ^ 2) ^ 2 * remEnergy f) ^ 3 := hpow
    _ = (5 * ρ ^ 2) ^ 6 * remEnergy f ^ 3 := by ring

/-- 3rd-moment bound on `T_ρ (hiDegPart f)` via `(2 → 3)` HC (`2 * ρ^2 ≤ 1`). -/
theorem E_T_hiDegPart_abs_pow3_le {n : ℕ} {ρ : ℝ} (hρ : 2 * ρ ^ 2 ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    E (fun x => |T ρ (hiDegPart f) x| ^ 3) ≤
      (2 * ρ ^ 2 * Real.sqrt (remEnergy f)) ^ 3 := by
  set ε : ℝ := 1 / Real.sqrt 2
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hε2 : ε ^ 2 = 1 / 2 := by
    dsimp [ε]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hT : ∀ x, T ρ (hiDegPart f) x = T ε (T (Real.sqrt 2 * ρ) (hiDegPart f)) x := by
    intro x
    rw [T_comp]
    have heq : ε * (Real.sqrt 2 * ρ) = ρ := by
      dsimp [ε]; field_simp [hs2.ne']
    rw [heq]
  have hhc := hc_two_to_three (le_of_eq hε2) (T (Real.sqrt 2 * ρ) (hiDegPart f))
  have hT_eq : (fun x => |T ρ (hiDegPart f) x| ^ 3) =
      fun x => |T ε (T (Real.sqrt 2 * ρ) (hiDegPart f)) x| ^ 3 := by
    funext x; rw [hT x]
  rw [hT_eq]
  have hsq : E (fun x => T (Real.sqrt 2 * ρ) (hiDegPart f) x ^ 2) ≤
      (Real.sqrt 2 * ρ) ^ 4 * remEnergy f := by
    have hsr : |Real.sqrt 2 * ρ| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt (by norm_num)]
      exact hρ
    exact E_T_hiDegPart_sq_le hsr f
  have hsr4 : (Real.sqrt 2 * ρ) ^ 4 = (2 * ρ ^ 2) ^ 2 := by
    calc (Real.sqrt 2 * ρ) ^ 4 = ((Real.sqrt 2) ^ 2 * ρ ^ 2) ^ 2 := by ring
      _ = (2 * ρ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hsr4] at hsq
  have hcomb : E (fun x => |T ε (T (Real.sqrt 2 * ρ) (hiDegPart f)) x| ^ 3) ^ ((2 : ℝ) / 3) ≤
      (2 * ρ ^ 2) ^ 2 * remEnergy f := hhc.trans hsq
  have hE_nn : 0 ≤ E (fun x => |T ε (T (Real.sqrt 2 * ρ) (hiDegPart f)) x| ^ 3) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
  have hpow := Real.rpow_le_rpow (by positivity) hcomb (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [← Real.rpow_mul hE_nn, show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num, Real.rpow_one] at hpow
  have hRHS : ((2 * ρ ^ 2) ^ 2 * remEnergy f) ^ ((3 : ℝ) / 2) =
      (2 * ρ ^ 2 * Real.sqrt (remEnergy f)) ^ 3 := by
    have h1 : ((2 * ρ ^ 2) ^ 2) ^ ((3 : ℝ) / 2) = (2 * ρ ^ 2) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have h2 : remEnergy f ^ ((3 : ℝ) / 2) = Real.sqrt (remEnergy f) ^ 3 := by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
        Real.rpow_mul (remEnergy_nonneg f), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rw [Real.mul_rpow (sq_nonneg _) (remEnergy_nonneg f), h1, h2]
    ring
  rwa [hRHS] at hpow

end Hypercontractivity

end SmallRhoV2HC

