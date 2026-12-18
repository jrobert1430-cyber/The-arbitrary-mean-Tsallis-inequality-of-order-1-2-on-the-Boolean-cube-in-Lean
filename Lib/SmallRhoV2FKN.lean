/-
  Degree-1 higher moments, degree-3 cross-moment (`E_T_sub_E_pow3_le`),
  and Quantitative FKN + Near-Dictator bounds (`SmallRhoV2FKN`)
  for Conjecture 3.9 Door 3 v2 Zone 3 (`0 < ρ ≤ 1/16`).
-/

import Lib.SmallRhoV2HC
import Lib.SmallRhoV2Zone3

namespace SmallRhoV2FKN

open QStab SmallRhoV2HC SmallRhoV2Zone3 Finset

/-! ## 1. Maximal Degree-1 Coefficient and LinSum Moment Identities -/

section LinSum

/-- Maximal absolute degree-1 Fourier coefficient `a = max_i |fc f {i}|` (returns `0` if empty). -/
noncomputable def maxFc1 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h (fun i => |fc f {i}|)
  else 0

lemma maxFc1_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    0 ≤ maxFc1 f := by
  unfold maxFc1
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |fc f {j}|) hi)
  · exact le_rfl

lemma abs_fc_singleton_le_maxFc1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) :
    |fc f {i}| ≤ maxFc1 f := by
  unfold maxFc1
  rw [dif_pos ⟨i, Finset.mem_univ i⟩]
  exact Finset.le_sup' (fun j => |fc f {j}|) (Finset.mem_univ i)

lemma exists_eq_maxFc1 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : (ι → Bool) → ℝ) :
    ∃ i₀ : ι, maxFc1 f = |fc f {i₀}| := by
  unfold maxFc1
  rw [dif_pos Finset.univ_nonempty]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |fc f {i}|)
  exact ⟨i₀, hi₀⟩

private noncomputable def linSum {n : ℕ} (c : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, c i * sgn (x i)

private lemma deg1Part_eq_linSum {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deg1Part f x = linSum (fun i => fc f {i}) x := rfl

private def boolFinSuccEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cases p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv p := by
    rcases p with ⟨b, y⟩
    rfl
  right_inv x := by
    funext i
    cases i using Fin.cases <;> rfl

private lemma E_succ_eq_half_sum {n : ℕ} (H : (Fin (n + 1) → Bool) → ℝ) :
    E H = (E (fun y : Fin n → Bool => H (Fin.cases true y)) +
           E (fun y : Fin n → Bool => H (Fin.cases false y))) / 2 := by
  unfold E
  simp only [Fintype.card_fin]
  have hsum : ∑ x : Fin (n + 1) → Bool, H x =
      ∑ y : Fin n → Bool, (H (Fin.cases true y) + H (Fin.cases false y)) := by
    rw [← Fintype.sum_equiv (boolFinSuccEquiv n) (fun p => H (Fin.cases p.1 p.2)) H (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Fintype.sum_bool]
  rw [hsum, Finset.sum_add_distrib, add_div, pow_succ]
  ring

private lemma linSum_cases {n : ℕ} (c : Fin (n + 1) → ℝ) (b : Bool) (y : Fin n → Bool) :
    linSum c (Fin.cases b y) = c 0 * sgn b + linSum (fun i => c i.succ) y := by
  unfold linSum
  rw [Fin.sum_univ_succ]
  rfl

private lemma E_linSum_sq {n : ℕ} (c : Fin n → ℝ) :
    E (fun x => linSum c x ^ 2) = ∑ i : Fin n, c i ^ 2 := by
  induction n with
  | zero =>
      simp [linSum, E]
  | succ n ih =>
      rw [E_succ_eq_half_sum]
      simp only [linSum_cases, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      have hhalf : ∀ y : Fin n → Bool,
          ((c 0 + linSum (fun i => c i.succ) y) ^ 2 +
           (-c 0 + linSum (fun i => c i.succ) y) ^ 2) =
          2 * c 0 ^ 2 + 2 * linSum (fun i => c i.succ) y ^ 2 := fun y => by ring
      have hsum :
          E (fun y => (c 0 + linSum (fun i => c i.succ) y) ^ 2) +
          E (fun y => (-c 0 + linSum (fun i => c i.succ) y) ^ 2) =
          2 * c 0 ^ 2 + 2 * E (fun y => linSum (fun i => c i.succ) y ^ 2) := by
        rw [← E_add]
        simp_rw [hhalf, E_add, E_const, E_smul]
      rw [hsum, ih (fun i => c i.succ), Fin.sum_univ_succ]
      ring

private lemma E_linSum_pow4_eq {n : ℕ} (c : Fin n → ℝ) :
    E (fun x => linSum c x ^ 4) =
      3 * (∑ i : Fin n, c i ^ 2) ^ 2 - 2 * ∑ i : Fin n, c i ^ 4 := by
  induction n with
  | zero =>
      simp [linSum, E]
  | succ n ih =>
      rw [E_succ_eq_half_sum]
      simp only [linSum_cases, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      let c' : Fin n → ℝ := fun i => c i.succ
      have hhalf : ∀ y : Fin n → Bool,
          ((c 0 + linSum c' y) ^ 4 + (-c 0 + linSum c' y) ^ 4) =
          2 * c 0 ^ 4 + 12 * c 0 ^ 2 * linSum c' y ^ 2 + 2 * linSum c' y ^ 4 := fun y => by ring
      have hsum :
          E (fun y => (c 0 + linSum c' y) ^ 4) + E (fun y => (-c 0 + linSum c' y) ^ 4) =
          2 * c 0 ^ 4 + 12 * c 0 ^ 2 * E (fun y => linSum c' y ^ 2) +
            2 * E (fun y => linSum c' y ^ 4) := by
        rw [← E_add]
        simp_rw [hhalf, E_add, E_const, E_smul]
      rw [hsum, E_linSum_sq c', ih c', Fin.sum_univ_succ, Fin.sum_univ_succ]
      dsimp [c']
      ring

private lemma E_linSum_pow6_eq {n : ℕ} (c : Fin n → ℝ) :
    E (fun x => linSum c x ^ 6) =
      15 * (∑ i : Fin n, c i ^ 2) ^ 3 -
        30 * (∑ i : Fin n, c i ^ 2) * (∑ i : Fin n, c i ^ 4) +
        16 * ∑ i : Fin n, c i ^ 6 := by
  induction n with
  | zero =>
      simp [linSum, E]
  | succ n ih =>
      rw [E_succ_eq_half_sum]
      simp only [linSum_cases, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      let c' : Fin n → ℝ := fun i => c i.succ
      have hhalf : ∀ y : Fin n → Bool,
          ((c 0 + linSum c' y) ^ 6 + (-c 0 + linSum c' y) ^ 6) =
          2 * c 0 ^ 6 + 30 * c 0 ^ 4 * linSum c' y ^ 2 +
            30 * c 0 ^ 2 * linSum c' y ^ 4 + 2 * linSum c' y ^ 6 := fun y => by ring
      have hsum :
          E (fun y => (c 0 + linSum c' y) ^ 6) + E (fun y => (-c 0 + linSum c' y) ^ 6) =
          2 * c 0 ^ 6 + 30 * c 0 ^ 4 * E (fun y => linSum c' y ^ 2) +
            30 * c 0 ^ 2 * E (fun y => linSum c' y ^ 4) +
            2 * E (fun y => linSum c' y ^ 6) := by
        rw [← E_add]
        simp_rw [hhalf, E_add, E_const, E_smul]
      rw [hsum, E_linSum_sq c', E_linSum_pow4_eq c', ih c',
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      dsimp [c']
      ring

end LinSum

/-! ## 2. Degree-1 4th/6th Moment Bounds and Degree-3 Cross-Moment Bound -/

theorem E_deg1Part_pow4_eq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    E (fun x => deg1Part f x ^ 4) =
      3 * W1 f ^ 2 - 2 * ∑ i : Fin n, fc f {i} ^ 4 := by
  simpa [deg1Part_eq_linSum, W1] using E_linSum_pow4_eq (fun i => fc f {i})

theorem E_deg1Part_pow6_eq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    E (fun x => deg1Part f x ^ 6) =
      15 * W1 f ^ 3 - 30 * W1 f * (∑ i : Fin n, fc f {i} ^ 4) +
        16 * ∑ i : Fin n, fc f {i} ^ 6 := by
  simpa [deg1Part_eq_linSum, W1] using E_linSum_pow6_eq (fun i => fc f {i})

/-- Degree-1 4th-moment bound: `E[L₁^4] ≤ 3 W^2 - 2 a^4 ≤ zone3E2 a W` and `≤ 3 W^2`. -/
theorem E_deg1Part_pow4_le {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    let W := W1 f
    let a := maxFc1 f
    E (fun x => deg1Part f x ^ 4) ≤ 3 * W ^ 2 - 2 * a ^ 4 ∧
      E (fun x => deg1Part f x ^ 4) ≤ zone3E2 a W ∧
      E (fun x => deg1Part f x ^ 4) ≤ 3 * W ^ 2 := by
  intro W a
  have ha4_le : a ^ 4 ≤ ∑ i : Fin n, fc f {i} ^ 4 := by
    by_cases hn : 0 < n
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
      have ha4_eq : a ^ 4 = fc f {i₀} ^ 4 := by
        dsimp [a]
        rw [hi₀, show |fc f {i₀}| ^ 4 = (|fc f {i₀}| ^ 2) ^ 2 by ring, sq_abs]
        ring
      rw [ha4_eq]
      exact Finset.single_le_sum (f := fun i => fc f {i} ^ 4) (fun i _ => by positivity) (Finset.mem_univ i₀)
    · have hn0 : n = 0 := by omega
      subst hn0
      have ha0 : a = 0 := by simp [a, maxFc1]
      rw [ha0]
      simp
  have hmain : E (fun x => deg1Part f x ^ 4) ≤ 3 * W ^ 2 - 2 * a ^ 4 := by
    rw [E_deg1Part_pow4_eq]
    dsimp [W]
    linarith
  refine ⟨hmain, le_trans hmain (le_max_right _ _), ?_⟩
  have ha0 : 0 ≤ a ^ 4 := by positivity
  linarith

/-- Degree-1 6th-moment bound: `E[L₁^6] ≤ 15 W^3 - 30 W a^4 + 16 a^6 ≤ zone3E3 a W`
    and `≤ (1571 / 1000)^6 * W^3`. -/
theorem E_deg1Part_pow6_le {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    let W := W1 f
    let a := maxFc1 f
    E (fun x => deg1Part f x ^ 6) ≤ 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6 ∧
      E (fun x => deg1Part f x ^ 6) ≤ zone3E3 a W ∧
      E (fun x => deg1Part f x ^ 6) ≤ (1571 / 1000 : ℝ) ^ 6 * W ^ 3 := by
  intro W a
  have hmain : E (fun x => deg1Part f x ^ 6) ≤ 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6 := by
    rw [E_deg1Part_pow6_eq]
    by_cases hn : 0 < n
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
      have ha4_eq : a ^ 4 = fc f {i₀} ^ 4 := by
        dsimp [a]
        rw [hi₀, show |fc f {i₀}| ^ 4 = (|fc f {i₀}| ^ 2) ^ 2 by ring, sq_abs]
        ring
      have ha6_eq : a ^ 6 = fc f {i₀} ^ 6 := by
        dsimp [a]
        rw [hi₀, show |fc f {i₀}| ^ 6 = (|fc f {i₀}| ^ 2) ^ 3 by ring, sq_abs]
        ring
      have hQ_sub : ∑ i : Fin n, fc f {i} ^ 4 - a ^ 4 =
          ∑ i ∈ Finset.univ.erase i₀, fc f {i} ^ 4 := by
        rw [ha4_eq, ← Finset.add_sum_erase Finset.univ (fun i => fc f {i} ^ 4) (Finset.mem_univ i₀)]
        ring
      have hS6_sub : ∑ i : Fin n, fc f {i} ^ 6 - a ^ 6 =
          ∑ i ∈ Finset.univ.erase i₀, fc f {i} ^ 6 := by
        rw [ha6_eq, ← Finset.add_sum_erase Finset.univ (fun i => fc f {i} ^ 6) (Finset.mem_univ i₀)]
        ring
      have hS6_le : ∑ i ∈ Finset.univ.erase i₀, fc f {i} ^ 6 ≤
          W * ∑ i ∈ Finset.univ.erase i₀, fc f {i} ^ 4 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hci2 : fc f {i} ^ 2 ≤ W := by
          dsimp [W]; unfold W1
          exact Finset.single_le_sum (f := fun j => fc f {j} ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        calc fc f {i} ^ 6 = fc f {i} ^ 2 * fc f {i} ^ 4 := by ring
          _ ≤ W * fc f {i} ^ 4 := mul_le_mul_of_nonneg_right hci2 (by positivity)
      have hW0 : 0 ≤ W := W1_nonneg f
      have hQ0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, fc f {i} ^ 4 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hS6_diff : ∑ i : Fin n, fc f {i} ^ 6 - a ^ 6 ≤
          W * (∑ i : Fin n, fc f {i} ^ 4 - a ^ 4) := by
        rw [hS6_sub, hQ_sub]; exact hS6_le
      have hWS6 : 0 ≤ W * (∑ i : Fin n, fc f {i} ^ 4 - a ^ 4) :=
        mul_nonneg hW0 (by rw [hQ_sub]; exact hQ0)
      dsimp [W]
      nlinarith
    · have hn0 : n = 0 := by omega
      subst hn0
      have ha0 : a = 0 := by simp [a, maxFc1]
      simp [ha0, W, W1]
  have ha2_le_W : a ^ 2 ≤ W := by
    by_cases hn : 0 < n
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
      have ha2_eq : a ^ 2 = fc f {i₀} ^ 2 := by
        dsimp [a]; rw [hi₀, sq_abs]
      rw [ha2_eq]
      dsimp [W]; unfold W1
      exact Finset.single_le_sum (f := fun j => fc f {j} ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
    · have hn0 : n = 0 := by omega
      subst hn0
      have ha0 : a = 0 := by simp [a, maxFc1]
      rw [ha0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact W1_nonneg f
  have ha4_nonneg : 0 ≤ a ^ 4 := by positivity
  have h15 : 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6 ≤ 15 * W ^ 3 := by
    have : 16 * a ^ 6 = 16 * a ^ 2 * a ^ 4 := by ring
    nlinarith
  have hW3 : 0 ≤ W ^ 3 := pow_nonneg (W1_nonneg f) 3
  have hcoeff : (15 : ℝ) ≤ (1571 / 1000 : ℝ) ^ 6 := by norm_num
  refine ⟨hmain, le_trans hmain (le_max_right _ _), ?_⟩
  calc E (fun x => deg1Part f x ^ 6)
      ≤ 15 * W ^ 3 := le_trans hmain h15
    _ ≤ (1571 / 1000 : ℝ) ^ 6 * W ^ 3 := mul_le_mul_of_nonneg_right hcoeff hW3

private lemma E_deg1Part_pow3_eq_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    E (fun x => deg1Part f x ^ 3) = 0 := by
  have h1 : E (fun x => deg1Part f x ^ 3) = E (fun x => deg1Part f (fun i => !x i) ^ 3) :=
    (E_comp_not (fun x => deg1Part f x ^ 3)).symm
  have h2 : (fun x : Fin n → Bool => deg1Part f (fun i => !x i) ^ 3) =
      fun x => -1 * (deg1Part f x ^ 3) := by
    funext x
    rw [deg1Part_comp_not]
    ring
  rw [h2, E_smul] at h1
  linarith

private lemma fc_deg1Part_sq_of_three_le {n : ℕ} (f : (Fin n → Bool) → ℝ)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    fc (fun x => deg1Part f x ^ 2) S = 0 := by
  unfold fc
  have hexp : (fun x => deg1Part f x ^ 2 * chi S x) =
      fun x => ∑ i : Fin n, ∑ j : Fin n,
        (fc f {i} * fc f {j}) * ((sgn (x i) * sgn (x j)) * chi S x) := by
    funext x
    unfold deg1Part
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, E_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [E_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [E_smul]
  have hij : E (fun x => (sgn (x i) * sgn (x j)) * chi S x) = 0 := by
    by_cases heq : i = j
    · subst heq
      have hsq : ∀ x : Fin n → Bool, sgn (x i) * sgn (x i) = chi ∅ x := fun x => by
        rcases sgn_eq_or (x i) with h | h <;> simp [chi, h]
      simp_rw [hsq]
      rw [E_chi_mul_chi]
      have hne : (∅ : Finset (Fin n)) ≠ S := by
        intro h; rw [← h] at hS; simp at hS
      simp [hne]
    · have hpair : ∀ x : Fin n → Bool, sgn (x i) * sgn (x j) = chi {i, j} x := fun x => by
        simp [chi, Finset.prod_pair heq]
      simp_rw [hpair]
      rw [E_chi_mul_chi]
      have hne : ({i, j} : Finset (Fin n)) ≠ S := by
        intro h
        have hc := congrArg Finset.card h
        have h2 : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair heq
        omega
      simp [hne]
  rw [hij, mul_zero]

private lemma E_abs_le_E_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) : |E g| ≤ E (fun x => |g x|) := by
  unfold E
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card ι)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma E_T_sub_E_pow3_term1 {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ)
    (hW2_sub_a4 : 0 ≤ W1 f ^ 2 - maxFc1 f ^ 4) :
    |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x)| ≤
      ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) := by
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hE_eq : E (fun x => L1 x ^ 2 * R x) =
      ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S * fc f S := by
    rw [plancherel]
    have hfcR : ∀ S : Finset (Fin n),
        fc R S = if 2 ≤ S.card then ρ ^ S.card * fc f S else 0 := fun S => by
      dsimp [R]; rw [fc_T, fc_hiDegPart]
      split_ifs <;> simp
    have hterm : ∀ S : Finset (Fin n),
        fc (fun x => L1 x ^ 2) S * fc R S =
          if S.card = 2 then ρ ^ 2 * (fc (fun x => L1 x ^ 2) S * fc f S) else 0 := by
      intro S
      rw [hfcR S]
      by_cases h2 : S.card = 2
      · rw [if_pos (by omega), if_pos h2, h2]
        ring
      · rw [if_neg h2]
        by_cases hge2 : 2 ≤ S.card
        · rw [if_pos hge2]
          have h3 : 3 ≤ S.card := by omega
          rw [fc_deg1Part_sq_of_three_le f h3, zero_mul]
        · rw [if_neg hge2, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hE_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2))
    (fun S => fc (fun x => L1 x ^ 2) S) (fun S => fc f S)
  have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      fc (fun x => L1 x ^ 2) S ^ 2 ≤ 2 * (W1 f ^ 2 - maxFc1 f ^ 4) := by
    have hp := parseval_sq (fun x => L1 x ^ 2)
    have hL14_eq : E (fun x => (L1 x ^ 2) ^ 2) = E (fun x => deg1Part f x ^ 4) := by
      congr 1; funext x; dsimp [L1]; ring
    have hEL12 : E (fun x => L1 x ^ 2) = W1 f := E_deg1Part_sq f
    have hEL14 := (E_deg1Part_pow4_le f).1
    rw [hL14_eq, hEL12] at hp
    have hsub : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S ^ 2 ≤ remEnergy (fun x => L1 x ^ 2) := by
      unfold remEnergy
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      omega
    have hW1_nn : 0 ≤ W1 (fun x => L1 x ^ 2) := W1_nonneg _
    linarith only [hp, hEL14, hsub, hW1_nn]
  have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      fc f S ^ 2 ≤ remEnergy f := by
    unfold remEnergy
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  have hsum1_nn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      fc (fun x => L1 x ^ 2) S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum2_nn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      fc f S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_sq : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      fc (fun x => L1 x ^ 2) S * fc f S) ^ 2 ≤ 2 * (W1 f ^ 2 - maxFc1 f ^ 4) * remEnergy f :=
    le_trans hcs (mul_le_mul hsum1 hsum2 hsum2_nn (by positivity))
  have habs_sum : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
      fc (fun x => L1 x ^ 2) S * fc f S| ≤
      Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f) := by
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          fc (fun x => L1 x ^ 2) S * fc f S) ^ 2)
        ≤ Real.sqrt (2 * (W1 f ^ 2 - maxFc1 f ^ 4) * remEnergy f) := Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have hcoeff_nn : 0 ≤ 3 * ρ ^ 2 * ρ ^ 2 := by positivity
  calc |3 * ρ ^ 2 * (ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S * fc f S)|
      = (3 * ρ ^ 2 * ρ ^ 2) * |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
        fc (fun x => L1 x ^ 2) S * fc f S| := by
          rw [show 3 * ρ ^ 2 * (ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
            fc (fun x => L1 x ^ 2) S * fc f S) =
            (3 * ρ ^ 2 * ρ ^ 2) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
            fc (fun x => L1 x ^ 2) S * fc f S by ring, abs_mul, abs_of_nonneg hcoeff_nn]
    _ ≤ (3 * ρ ^ 2 * ρ ^ 2) * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) := by
        gcongr
    _ = ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) := by
        ring

private lemma E_T_sub_E_pow3_term2 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (f : (Fin n → Bool) → ℝ) :
    |3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)| ≤
      ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f) := by
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0, hρ1], by linarith only [hρ0, hρ1]⟩
  have hR4 := E_T_hiDegPart_pow4_le hrho3 f
  have hR2 := E_T_hiDegPart_sq_le hrho_abs f
  have hL4 := (E_deg1Part_pow4_le f).2.2
  have hE_abs : |E (fun x => L1 x * R x ^ 2)| ≤ E (fun x => |L1 x| * R x ^ 2) := by
    calc |E (fun x => L1 x * R x ^ 2)|
        ≤ E (fun x => |L1 x * R x ^ 2|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| * R x ^ 2) := by
          congr 1; funext x; rw [abs_mul, abs_sq]
  have hcs1 : E (fun x => |L1 x| * R x ^ 2) ^ 2 ≤
      E (fun x => L1 x ^ 2 * R x ^ 2) * E (fun x => R x ^ 2) := by
    have h := E_mul_sq_le (fun x => |L1 x| * R x) R
    have heq1 : (fun x => (|L1 x| * R x) * R x) = fun x => |L1 x| * R x ^ 2 := by
      funext x; ring
    have heq2 : (fun x => (|L1 x| * R x) ^ 2) = fun x => L1 x ^ 2 * R x ^ 2 := by
      funext x; rw [mul_pow, sq_abs]
    rwa [heq1, heq2] at h
  have hcs2 : E (fun x => L1 x ^ 2 * R x ^ 2) ^ 2 ≤
      E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) := by
    have h := E_mul_sq_le (fun x => L1 x ^ 2) (fun x => R x ^ 2)
    have heq1 : (fun x => (L1 x ^ 2) ^ 2) = fun x => L1 x ^ 4 := by funext x; ring
    have heq2 : (fun x => (R x ^ 2) ^ 2) = fun x => R x ^ 4 := by funext x; ring
    rwa [heq1, heq2] at h
  have hE_nn1 : 0 ≤ E (fun x => |L1 x| * R x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hE_nnR2 : 0 ≤ E (fun x => R x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hpow4 : E (fun x => |L1 x| * R x ^ 2) ^ 4 ≤
      E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2 := by
    calc E (fun x => |L1 x| * R x ^ 2) ^ 4
        = (E (fun x => |L1 x| * R x ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (E (fun x => L1 x ^ 2 * R x ^ 2) * E (fun x => R x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcs1 2
      _ = E (fun x => L1 x ^ 2 * R x ^ 2) ^ 2 * E (fun x => R x ^ 2) ^ 2 := by ring
      _ ≤ (E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4)) * E (fun x => R x ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcs2 (by positivity)
  have hR4' : E (fun x => R x ^ 4) ≤ (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 := hR4
  have hR2' : E (fun x => R x ^ 2) ≤ ρ ^ 4 * remEnergy f := hR2
  have hL4' : E (fun x => L1 x ^ 4) ≤ 3 * W1 f ^ 2 := hL4
  have hrhs4 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2 ≤
      (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by
    have h1 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) ≤
        (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) :=
      mul_le_mul hL4' hR4' (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity)
        (by positivity)
    have h2 : E (fun x => R x ^ 2) ^ 2 ≤ (ρ ^ 4 * remEnergy f) ^ 2 :=
      pow_le_pow_left₀ hE_nnR2 hR2' 2
    have h3 : (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2 =
        (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by
      have hss3 : Real.sqrt (Real.sqrt 3) ^ 4 = 3 := by
        calc Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 := by ring
          _ = Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by positivity)]
          _ = 3 := Real.sq_sqrt (by norm_num)
      have hsqW : Real.sqrt (W1 f) ^ 4 = W1 f ^ 2 := by
        calc Real.sqrt (W1 f) ^ 4 = (Real.sqrt (W1 f) ^ 2) ^ 2 := by ring
          _ = W1 f ^ 2 := by rw [Real.sq_sqrt (W1_nonneg f)]
      calc (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2
          = 3 ^ 4 * 3 * ρ ^ 16 * W1 f ^ 2 * remEnergy f ^ 4 := by ring
        _ = 3 ^ 4 * Real.sqrt (Real.sqrt 3) ^ 4 * ρ ^ 16 * Real.sqrt (W1 f) ^ 4 * remEnergy f ^ 4 := by
            rw [hss3, hsqW]
        _ = (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by ring
    calc E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2
        ≤ (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) * (ρ ^ 4 * remEnergy f) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := h3
  have hbound1 : E (fun x => |L1 x| * R x ^ 2) ≤
      3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f := by
    by_contra hlt
    push_neg at hlt
    have hlt4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    linarith only [hlt4, hpow4, hrhs4]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc 3 * ρ * |E (fun x => L1 x * R x ^ 2)|
      ≤ 3 * ρ * E (fun x => |L1 x| * R x ^ 2) :=
        mul_le_mul_of_nonneg_left hE_abs (by positivity)
    _ ≤ 3 * ρ * (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) :=
        mul_le_mul_of_nonneg_left hbound1 (by positivity)
    _ = ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f) := by ring

private lemma E_T_sub_E_pow3_term3 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (f : (Fin n → Bool) → ℝ) :
    |E (fun x => T ρ (hiDegPart f) x ^ 3)| ≤
      ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0, hρ1], by linarith only [hρ0, hρ1]⟩
  have hR4 := E_T_hiDegPart_pow4_le hrho3 f
  have hR2 := E_T_hiDegPart_sq_le hrho_abs f
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hE_abs : |E (fun x => R x ^ 3)| ≤ E (fun x => R x ^ 2 * |R x|) := by
    calc |E (fun x => R x ^ 3)|
        ≤ E (fun x => |R x ^ 3|) := E_abs_le_E_abs _
      _ = E (fun x => R x ^ 2 * |R x|) := by
          congr 1; funext x
          rw [abs_pow, show |R x| ^ 3 = |R x| ^ 2 * |R x| by ring, sq_abs]
  have hcs : E (fun x => R x ^ 2 * |R x|) ^ 2 ≤
      E (fun x => R x ^ 4) * E (fun x => R x ^ 2) := by
    have h := E_mul_sq_le (fun x => R x ^ 2) (fun x => |R x|)
    have heq1 : (fun x => (R x ^ 2) ^ 2) = fun x => R x ^ 4 := by funext x; ring
    have heq2 : (fun x => |R x| ^ 2) = fun x => R x ^ 2 := by funext x; rw [sq_abs]
    rwa [heq1, heq2] at h
  have hE_nnR2 : 0 ≤ E (fun x => R x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hrhs2 : E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ≤
      (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by
    have hprod := mul_le_mul hR4 hR2 hE_nnR2 (by positivity)
    have hsq : (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 * (ρ ^ 4 * remEnergy f) =
        (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by
      have hs : Real.sqrt (remEnergy f) ^ 2 = remEnergy f := Real.sq_sqrt hrem_nn
      calc (3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2 * (ρ ^ 4 * remEnergy f)
          = 81 * ρ ^ 12 * remEnergy f ^ 2 * remEnergy f := by ring
        _ = 81 * ρ ^ 12 * remEnergy f ^ 2 * Real.sqrt (remEnergy f) ^ 2 := by rw [hs]
        _ = (9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f))) ^ 2 := by ring
    linarith only [hprod, hsq]
  have hbound : E (fun x => R x ^ 2 * |R x|) ≤
      9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f)) := by
    by_contra hlt
    push_neg at hlt
    have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    linarith only [hlt2, hcs, hrhs2]
  calc |E (fun x => R x ^ 3)|
      ≤ E (fun x => R x ^ 2 * |R x|) := hE_abs
    _ ≤ 9 * ρ ^ 6 * (remEnergy f * Real.sqrt (remEnergy f)) := hbound
    _ = ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by ring

private lemma maxFc1_sq_le_W1 {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    maxFc1 f ^ 2 ≤ W1 f := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
    rw [hi₀, sq_abs]
    unfold W1
    exact Finset.single_le_sum (f := fun j => fc f {j} ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
  · have hn0 : n = 0 := by omega
    subst hn0
    have ha0 : maxFc1 f = 0 := by unfold maxFc1; simp
    rw [ha0]; simp [W1_nonneg f]

private lemma E_T_sub_E_pow3_decomp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    E (fun x => (T ρ f x - E f) ^ 3) =
      3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
        3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2) +
        E (fun x => T ρ (hiDegPart f) x ^ 3) := by
  have hdiff : ∀ x, T ρ f x - E f = ρ * deg1Part f x + T ρ (hiDegPart f) x := fun x => by
    have := T_decomp_fourier ρ f x
    linarith only [this]
  have hcube : (fun x => (T ρ f x - E f) ^ 3) =
      fun x => (ρ ^ 3) * (deg1Part f x ^ 3) +
        (3 * ρ ^ 2) * (deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
        (3 * ρ) * (deg1Part f x * T ρ (hiDegPart f) x ^ 2) +
        T ρ (hiDegPart f) x ^ 3 := by
    funext x; rw [hdiff x]; ring
  rw [hcube, E_add, E_add, E_add, E_smul, E_smul, E_smul,
    E_deg1Part_pow3_eq_zero f, mul_zero, zero_add]

/-- Degree-3 cross-moment bound for `T ρ f - μ`:
    `|E[(T ρ f - μ)^3]| ≤ ρ^2 * zone3Eu3R2 ρ a W μ`. -/
theorem E_T_sub_E_pow3_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    |E (fun x => (T ρ f x - μ) ^ 3)| ≤ ρ ^ 2 * zone3Eu3R2 ρ a W μ := by
  intro μ W a
  dsimp only [μ, W, a]
  have hrem : remEnergy f = 1 - E f ^ 2 - W1 f := remEnergy_of_isBoolean hf
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hdel_eq : zone3DeltaRem (W1 f) (E f) = remEnergy f := by
    unfold zone3DeltaRem
    rw [← hrem]
    exact max_eq_right hrem_nn
  have ha2_le_W : maxFc1 f ^ 2 ≤ W1 f := maxFc1_sq_le_W1 f
  have hW2_sub_a4 : 0 ≤ W1 f ^ 2 - maxFc1 f ^ 4 := by
    have ha4_le : maxFc1 f ^ 4 ≤ W1 f ^ 2 := by
      calc maxFc1 f ^ 4 = (maxFc1 f ^ 2) ^ 2 := by ring
        _ ≤ W1 f ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha2_le_W 2
    exact sub_nonneg.mpr ha4_le
  have hterm1 := E_T_sub_E_pow3_term1 ρ f hW2_sub_a4
  have hterm2 := E_T_sub_E_pow3_term2 hρ0 hρ1 f
  have hterm3 := E_T_sub_E_pow3_term3 hρ0 hρ1 f
  have hEu3 : zone3Eu3R2 ρ (maxFc1 f) (W1 f) (E f) =
      3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) +
        9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f +
        9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f)) := by
    unfold zone3Eu3R2
    dsimp only
    rw [hdel_eq]
  have htri1 :
      |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
          3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2) +
          E (fun x => T ρ (hiDegPart f) x ^ 3)| ≤
        |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
            3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)| +
          |E (fun x => T ρ (hiDegPart f) x ^ 3)| :=
    abs_add_le
      (3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
        3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2))
      (E (fun x => T ρ (hiDegPart f) x ^ 3))
  have htri2 :
      |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
          3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)| ≤
        |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x)| +
          |3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)| :=
    abs_add_le
      (3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x))
      (3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2))
  have htri2' :
      |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
          3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)| +
          |E (fun x => T ρ (hiDegPart f) x ^ 3)| ≤
        (|3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x)| +
          |3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)|) +
          |E (fun x => T ρ (hiDegPart f) x ^ 3)| :=
    add_le_add htri2 le_rfl
  rw [E_T_sub_E_pow3_decomp ρ f, hEu3]
  calc
    |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
        3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2) +
        E (fun x => T ρ (hiDegPart f) x ^ 3)|
      ≤ |3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x) +
          3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)| +
          |E (fun x => T ρ (hiDegPart f) x ^ 3)| := htri1
    _ ≤ (|3 * ρ ^ 2 * E (fun x => deg1Part f x ^ 2 * T ρ (hiDegPart f) x)| +
          |3 * ρ * E (fun x => deg1Part f x * T ρ (hiDegPart f) x ^ 2)|) +
          |E (fun x => T ρ (hiDegPart f) x ^ 3)| := htri2'
    _ ≤ (ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) +
          ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f)) +
          ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) +
          9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f +
          9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by
        rw [← mul_add, ← mul_add]

/-! ## 3. Section-Split Lemmas and Quantitative FKN Bounds -/

theorem a_sq_le_W1 {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    maxFc1 f ^ 2 ≤ W1 f ∧ W1 f + E f ^ 2 ≤ 1 := by
  have ha2 : maxFc1 f ^ 2 ≤ W1 f := by
    by_cases hn : 0 < n
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
      rw [hi₀, sq_abs]
      unfold W1
      exact Finset.single_le_sum (f := fun j => fc f {j} ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
    · have hn0 : n = 0 := by omega
      subst hn0
      have ha0 : maxFc1 f = 0 := by unfold maxFc1; simp
      rw [ha0]; simp [W1_nonneg f]
  have hrem := remEnergy_of_isBoolean hf
  have hrem_nn := remEnergy_nonneg f
  exact ⟨ha2, by linarith⟩

private lemma E_secS_eq_E {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ) :
    E (secS i₀ f) = E f := by
  unfold secS E
  have hsplit : ∀ b : Bool, ∑ x : Fin n → Bool, f (Function.update x i₀ b) =
      2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i₀ = b), f x := by
    intro b
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Bool => x i₀ = b) (fun x => f (Function.update x i₀ b))).symm
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i₀ = b),
        f (Function.update x i₀ b) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i₀ = b), f x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Function.update_eq_self_iff.mpr hx.symm]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i₀ = b),
        f (Function.update x i₀ b) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i₀ = b), f x := by
      refine Finset.sum_bij (fun x _ => Function.update x i₀ b) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hxb : x j = !b := by cases hx1 : x j <;> cases b <;> simp_all
          have hyb : y j = !b := by cases hy1 : y j <;> cases b <;> simp_all
          exact hxb.trans hyb.symm
        · have h := congrFun hxy j
          simpa [Function.update, hj] using h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨Function.update y i₀ (!b), ?_, ?_⟩
        · simp
        · funext j
          by_cases hj : j = i₀
          · subst hj; simp [hy]
          · simp [Function.update, hj]
      · intro x _; rfl
    rw [hpart, h1, h2, two_mul]
  have hsum_all := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Fin n → Bool => x i₀ = true) f).symm
  have hnot_true : Finset.univ.filter (fun x : Fin n → Bool => ¬ x i₀ = true) =
      Finset.univ.filter (fun x : Fin n → Bool => x i₀ = false) := by
    ext x; simp
  rw [hnot_true] at hsum_all
  have ht := hsplit true
  have hf := hsplit false
  have hsum : ∑ x : Fin n → Bool, (f (Function.update x i₀ true) + f (Function.update x i₀ false)) / 2 =
      ∑ x : Fin n → Bool, f x := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    linarith [hsum_all, ht, hf]
  rw [hsum]

private lemma flip_update_self {n : ℕ} (i₀ : Fin n) (g : (Fin n → Bool) → ℝ) :
    (∀ x b, g (Function.update x i₀ b) = g x) →
    E (fun x => sgn (x i₀) * g x) = 0 := by
  intro hg
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i₀ (!(x i₀))
  have hinv : Function.Involutive flip := fun x => by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [flip]
    · simp [flip, Function.update, hj]
  have hsum : ∑ x : Fin n → Bool, sgn (x i₀) * g x =
      ∑ x : Fin n → Bool, sgn (flip x i₀) * g (flip x) :=
    (Fintype.sum_bijective flip hinv.bijective _ _ (fun _ => rfl)).symm
  have hneg : ∀ x, sgn (flip x i₀) * g (flip x) = -(sgn (x i₀) * g x) := fun x => by
    have hg' : g (flip x) = g x := hg x (!(x i₀))
    have hs : sgn (flip x i₀) = -sgn (x i₀) := by
      dsimp [flip]; simp only [Function.update_self]; cases x i₀ <;> simp [sgn]
    rw [hg', hs]
    ring
  unfold E
  have heq : ∑ x : Fin n → Bool, sgn (x i₀) * g x =
      -∑ x : Fin n → Bool, sgn (x i₀) * g x := by
    calc ∑ x, sgn (x i₀) * g x = ∑ x, sgn (flip x i₀) * g (flip x) := hsum
      _ = ∑ x, -(sgn (x i₀) * g x) := Finset.sum_congr rfl fun x _ => hneg x
      _ = -∑ x, sgn (x i₀) * g x := Finset.sum_neg_distrib (f := fun x => sgn (x i₀) * g x)
  have hsum0 : ∑ x : Fin n → Bool, sgn (x i₀) * g x = 0 := by linarith
  simp [hsum0]

private lemma secS_indep {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    secS i₀ f (Function.update x i₀ b) = secS i₀ f x := by
  unfold secS
  simp

private lemma secD_indep {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    secD i₀ f (Function.update x i₀ b) = secD i₀ f x := by
  unfold secD
  simp

private lemma f_eq_secS_add_secD {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = secS i₀ f x + sgn (x i₀) * secD i₀ f x := by
  unfold secS secD
  cases hx : x i₀
  · have hu : Function.update x i₀ false = x := Function.update_eq_self_iff.mpr hx.symm
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [hu]; ring
  · have hu : Function.update x i₀ true = x := Function.update_eq_self_iff.mpr hx.symm
    simp only [sgn, ↓reduceIte, one_mul]
    rw [hu]; ring

private lemma fc_singleton_secS {n : ℕ} (i₀ j : Fin n) (f : (Fin n → Bool) → ℝ) :
    fc (secS i₀ f) {j} = if j = i₀ then 0 else fc f {j} := by
  split_ifs with hj
  · subst hj
    unfold fc
    simp_rw [chi_singleton]
    have hcomm : (fun x => secS j f x * sgn (x j)) = fun x => sgn (x j) * secS j f x := by
      funext x; ring
    rw [hcomm]
    exact flip_update_self j (secS j f) (secS_indep j f)
  · unfold fc
    simp_rw [chi_singleton]
    have hsplit : ∀ x, f x * sgn (x j) =
        secS i₀ f x * sgn (x j) + sgn (x i₀) * (secD i₀ f x * sgn (x j)) := fun x => by
      conv_lhs => rw [f_eq_secS_add_secD i₀ f x]
      ring
    have hE_eq : E (fun x => f x * sgn (x j)) =
        E (fun x => secS i₀ f x * sgn (x j)) +
        E (fun x => sgn (x i₀) * (secD i₀ f x * sgn (x j))) := by
      simp_rw [hsplit, E_add]
    have hzero : E (fun x => sgn (x i₀) * (secD i₀ f x * sgn (x j))) = 0 := by
      refine flip_update_self i₀ (fun x => secD i₀ f x * sgn (x j)) fun x b => ?_
      rw [secD_indep, Function.update_of_ne hj]
    linarith

private lemma fc_singleton_eq_E_secD {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ) :
    fc f {i₀} = E (secD i₀ f) := by
  unfold fc
  simp_rw [chi_singleton]
  have hsplit : ∀ x, f x * sgn (x i₀) = sgn (x i₀) * secS i₀ f x + secD i₀ f x := fun x => by
    conv_lhs => rw [f_eq_secS_add_secD i₀ f x]
    have hs2 : sgn (x i₀) * sgn (x i₀) = 1 := by cases x i₀ <;> simp [sgn]
    calc (secS i₀ f x + sgn (x i₀) * secD i₀ f x) * sgn (x i₀)
        = sgn (x i₀) * secS i₀ f x + (sgn (x i₀) * sgn (x i₀)) * secD i₀ f x := by ring
      _ = sgn (x i₀) * secS i₀ f x + secD i₀ f x := by rw [hs2, one_mul]
  simp_rw [hsplit, E_add]
  rw [flip_update_self i₀ (secS i₀ f) (secS_indep i₀ f), zero_add]

private lemma W1_eq_sq_add_W1_secS {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ) :
    W1 f = fc f {i₀} ^ 2 + W1 (secS i₀ f) := by
  unfold W1
  have hsplit := (Finset.add_sum_erase Finset.univ (fun i => fc f {i} ^ 2) (Finset.mem_univ i₀)).symm
  have hsplitS := (Finset.add_sum_erase Finset.univ (fun i => fc (secS i₀ f) {i} ^ 2)
    (Finset.mem_univ i₀)).symm
  have hzero : fc (secS i₀ f) {i₀} = 0 := by rw [fc_singleton_secS, if_pos rfl]
  have hcongr : ∑ i ∈ Finset.univ.erase i₀, fc (secS i₀ f) {i} ^ 2 =
      ∑ i ∈ Finset.univ.erase i₀, fc f {i} ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    rw [fc_singleton_secS, if_neg hne]
  rw [hsplit, hsplitS, hzero, zero_pow (by norm_num), zero_add, hcongr]

private lemma secS_cases {n : ℕ} (i₀ : Fin n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x : Fin n → Bool) :
    (secS i₀ f x = 1 ∨ secS i₀ f x = -1 ∨ secS i₀ f x = 0) ∧
    (secD i₀ f x = 1 ∨ secD i₀ f x = -1 ∨ secD i₀ f x = 0) ∧
    secS i₀ f x ^ 2 ≤ 1 - σ * secD i₀ f x ∧
    |secS i₀ f x| = secS i₀ f x ^ 2 := by
  unfold secS secD
  rcases hf (Function.update x i₀ true) with ht | ht <;>
    rcases hf (Function.update x i₀ false) with hf' | hf' <;>
    rcases hσ with rfl | rfl <;>
    rw [ht, hf'] <;> norm_num

private lemma E_secS_sq_le_one_sub_a {n : ℕ} (i₀ : Fin n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (hmax : maxFc1 f = |fc f {i₀}|) :
    E (fun x => secS i₀ f x ^ 2) ≤ 1 - maxFc1 f := by
  let σ : ℝ := if 0 ≤ fc f {i₀} then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_eq : σ * fc f {i₀} = maxFc1 f := by
    rw [hmax]
    dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hpt : ∀ x, secS i₀ f x ^ 2 ≤ 1 - σ * secD i₀ f x :=
    fun x => (secS_cases i₀ hf σ hσ x).2.2.1
  calc E (fun x => secS i₀ f x ^ 2)
      ≤ E (fun x => 1 - σ * secD i₀ f x) := E_mono hpt
    _ = 1 - σ * E (secD i₀ f) := by
        simp_rw [sub_eq_add_neg, E_add, E_const]
        have : (fun x => -(σ * secD i₀ f x)) = fun x => (-σ) * secD i₀ f x := by funext x; ring
        rw [this, E_smul]; ring
    _ = 1 - maxFc1 f := by rw [← fc_singleton_eq_E_secD, hσ_eq]

/-- `W ≤ 1 - a + a^2` via `i₀`-section split. -/
theorem W1_le_one_sub_a_add_a_sq {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let W := W1 f
    let a := maxFc1 f
    W ≤ 1 - a + a ^ 2 := by
  intro W a
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
  have hW_eq : W = a ^ 2 + W1 (secS i₀ f) := by
    dsimp [W, a]
    rw [W1_eq_sq_add_W1_secS i₀ f, hi₀, sq_abs]
  have hp := parseval_sq (secS i₀ f)
  have hW1s_le : W1 (secS i₀ f) ≤ E (fun x => secS i₀ f x ^ 2) := by
    linarith [remEnergy_nonneg (secS i₀ f), sq_nonneg (E (secS i₀ f))]
  have hs_le := E_secS_sq_le_one_sub_a i₀ hf hi₀
  linarith

private lemma E_mul_deg1Part {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    E (fun x => g x * deg1Part g x) = W1 g := by
  unfold deg1Part W1
  simp_rw [Finset.mul_sum, E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun x => g x * (fc g {i} * sgn (x i))) =
      fun x => fc g {i} * (g x * chi {i} x) := by
    funext x; rw [chi_singleton]; ring
  rw [heq, E_smul]
  unfold fc
  ring

private lemma W1_le_sqrt3_of_E_sq_le {n : ℕ} {g : (Fin n → Bool) → ℝ}
    (hg_abs : ∀ x, |g x| = g x ^ 2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : E (fun x => g x ^ 2) ≤ B) :
    W1 g ≤ Real.sqrt 3 * B * Real.sqrt B := by
  let L := deg1Part g
  have hW1 : W1 g = E (fun x => g x * L x) := (E_mul_deg1Part g).symm
  have hW1_abs : W1 g ≤ E (fun x => |g x| * |L x|) := by
    rw [hW1]
    refine E_mono fun x => ?_
    rw [← abs_mul]
    exact le_abs_self _
  have hcs1 : E (fun x => |g x| * |L x|) ^ 2 ≤
      E (fun x => |g x|) * E (fun x => |g x| * L x ^ 2) := by
    have h := E_mul_sq_le (fun x => Real.sqrt |g x|) (fun x => Real.sqrt |g x| * |L x|)
    have heq1 : (fun x => Real.sqrt |g x| * (Real.sqrt |g x| * |L x|)) =
        fun x => |g x| * |L x| := by
      funext x
      calc Real.sqrt |g x| * (Real.sqrt |g x| * |L x|)
          = (Real.sqrt |g x| ^ 2) * |L x| := by ring
        _ = |g x| * |L x| := by rw [Real.sq_sqrt (abs_nonneg _)]
    have heq2 : (fun x => Real.sqrt |g x| ^ 2) = fun x => |g x| := by
      funext x; exact Real.sq_sqrt (abs_nonneg _)
    have heq3 : (fun x => (Real.sqrt |g x| * |L x|) ^ 2) = fun x => |g x| * L x ^ 2 := by
      funext x
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rwa [heq1, heq2, heq3] at h
  have hcs2 : E (fun x => |g x| * L x ^ 2) ^ 2 ≤
      E (fun x => g x ^ 2) * E (fun x => L x ^ 4) := by
    have h := E_mul_sq_le (fun x => |g x|) (fun x => L x ^ 2)
    have heq1 : (fun x => |g x| ^ 2) = fun x => g x ^ 2 := by funext x; rw [sq_abs]
    have heq2 : (fun x => (L x ^ 2) ^ 2) = fun x => L x ^ 4 := by funext x; ring
    rwa [heq1, heq2] at h
  have hEg_abs : E (fun x => |g x|) = E (fun x => g x ^ 2) := by
    congr 1; funext x; exact hg_abs x
  have hL4 : E (fun x => L x ^ 4) ≤ 3 * W1 g ^ 2 := (E_deg1Part_pow4_le g).2.2
  have hW0 : 0 ≤ W1 g := W1_nonneg g
  have hE1_nn : 0 ≤ E (fun x => |g x| * |L x|) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
  have hE2_nn : 0 ≤ E (fun x => |g x| * L x ^ 2) := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
  have hW4 : W1 g ^ 4 ≤ 3 * B ^ 3 * W1 g ^ 2 := by
    calc W1 g ^ 4 = (W1 g ^ 2) ^ 2 := by ring
      _ ≤ (E (fun x => |g x| * |L x|) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hW0 hW1_abs 2) 2
      _ ≤ (E (fun x => |g x|) * E (fun x => |g x| * L x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcs1 2
      _ = E (fun x => g x ^ 2) ^ 2 * E (fun x => |g x| * L x ^ 2) ^ 2 := by
          rw [hEg_abs]; ring
      _ ≤ E (fun x => g x ^ 2) ^ 2 * (E (fun x => g x ^ 2) * E (fun x => L x ^ 4)) :=
          mul_le_mul_of_nonneg_left hcs2 (by positivity)
      _ ≤ B ^ 2 * (B * (3 * W1 g ^ 2)) := by
          have hEg0 : 0 ≤ E (fun x => g x ^ 2) := by
            rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
          have hL4_nn : 0 ≤ E (fun x => L x ^ 4) := by
            rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
          exact mul_le_mul (pow_le_pow_left₀ hEg0 hB 2)
            (mul_le_mul hB hL4 hL4_nn hB0)
            (mul_nonneg hEg0 hL4_nn) (by positivity)
      _ = 3 * B ^ 3 * W1 g ^ 2 := by ring
  by_cases hWpos : W1 g = 0
  · rw [hWpos]; positivity
  · have hWpos' : 0 < W1 g := lt_of_le_of_ne hW0 (Ne.symm hWpos)
    have hW2_pos : 0 < W1 g ^ 2 := sq_pos_of_pos hWpos'
    have hW2_le : W1 g ^ 2 ≤ 3 * B ^ 3 := by nlinarith
    have hrhs_eq : (Real.sqrt 3 * B * Real.sqrt B) ^ 2 = 3 * B ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hB0]; ring
    rw [← hrhs_eq] at hW2_le
    by_contra hlt
    push_neg at hlt
    have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    linarith

/-- `W ≤ a^2 + √3 (1 - a) √(1 - a)` via `E[s * L₁(s)]` and `2 → 4` HC. -/
theorem W1_le_a_sq_add_sqrt3 {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let W := W1 f
    let a := maxFc1 f
    W ≤ a ^ 2 + Real.sqrt 3 * (1 - a) * Real.sqrt (1 - a) := by
  intro W a
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
  have hW_eq : W = a ^ 2 + W1 (secS i₀ f) := by
    dsimp [W, a]
    rw [W1_eq_sq_add_W1_secS i₀ f, hi₀, sq_abs]
  have ha1 : a ≤ 1 := by
    have h := (a_sq_le_W1 hf).2
    have ha2 := (a_sq_le_W1 hf).1
    nlinarith [maxFc1_nonneg f, sq_nonneg (E f)]
  have hs_abs : ∀ x, |secS i₀ f x| = secS i₀ f x ^ 2 := fun x =>
    (secS_cases i₀ hf 1 (Or.inl rfl) x).2.2.2
  have hs_le := E_secS_sq_le_one_sub_a i₀ hf hi₀
  have hW1s := W1_le_sqrt3_of_E_sq_le hs_abs (by linarith) hs_le
  linarith

/-- Quantitative FKN Bulk Lower Bound:
    if `a ≤ 9/10` and `a^2 < W`, then `1 - W ≥ (1435 / 10000) * W * (W - a^2)`. -/
theorem fkn_bulk_lb {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (ha_le : maxFc1 f ≤ 9 / 10) (hWa : maxFc1 f ^ 2 < W1 f) :
    (1435 / 10000 : ℝ) * W1 f * (W1 f - maxFc1 f ^ 2) ≤ 1 - W1 f := by
  set W := W1 f
  set a := maxFc1 f
  have ha0 : 0 ≤ a := maxFc1_nonneg f
  have hW0 : 0 ≤ W := W1_nonneg f
  have hW1 : W ≤ 1 := by linarith [(a_sq_le_W1 hf).2, sq_nonneg (E f)]
  have hW_pos : 0 < W := lt_of_le_of_lt (sq_nonneg a) hWa
  have hWa_pos : 0 < W - a ^ 2 := sub_pos.mpr hWa
  -- Case 1: `1 - W ≥ 1435/10000`
  by_cases hdel : (1435 / 10000 : ℝ) ≤ 1 - W
  · have hprod : W * (W - a ^ 2) ≤ 1 := by nlinarith [sq_nonneg a]
    nlinarith
  · push_neg at hdel
    have hW_gt : (8565 / 10000 : ℝ) < W := by linarith
    have hW_sec := W1_le_one_sub_a_add_a_sq hn hf
    -- Case 2: `a ≥ 18/100`
    by_cases ha_hi : (18 / 100 : ℝ) ≤ a
    · have ha_large : (82 / 100 : ℝ) < a := by
        by_contra hlt
        push_neg at hlt
        have hquad : 1 - a + a ^ 2 ≤ 8524 / 10000 := by
          nlinarith [sq_nonneg (a - 1 / 2)]
        linarith
      have h1mW : 9 / 100 ≤ 1 - W := by nlinarith
      have hWma2 : W - a ^ 2 ≤ 1 - a := by linarith
      nlinarith
    · -- Case 3: `a < 18/100` and `W > 8565/10000`: impossible via `E[|L₁|] ≥ W` + 6th-moment polynomial
      push_neg at ha_hi
      exfalso
      let L1 := deg1Part f
      have hEL1_ge : W ≤ E (fun x => |L1 x|) := by
        have hW_eq : W = E (fun x => f x * L1 x) := by
          unfold L1 deg1Part W
          simp_rw [Finset.mul_sum, E_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have heq : (fun x => f x * (fc f {i} * sgn (x i))) =
              fun x => fc f {i} * (f x * chi {i} x) := by
            funext x; rw [chi_singleton]; ring
          rw [heq, E_smul]
          unfold fc; ring
        rw [hW_eq]
        refine E_mono fun x => ?_
        calc f x * L1 x ≤ |f x * L1 x| := le_abs_self _
          _ = |f x| * |L1 x| := abs_mul _ _
          _ = |L1 x| := by
              rcases hf x with h | h <;> rw [h] <;> simp
      have hL4_lb : 3 * W ^ 2 - 2 * a ^ 2 * W ≤ E (fun x => L1 x ^ 4) := by
        rw [E_deg1Part_pow4_eq]
        have hsum4_le : ∑ i : Fin n, fc f {i} ^ 4 ≤ a ^ 2 * W := by
          dsimp [W]; unfold W1
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hi_le : fc f {i} ^ 2 ≤ a ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_fc_singleton_le_maxFc1 f i) 2
          calc fc f {i} ^ 4 = fc f {i} ^ 2 * fc f {i} ^ 2 := by ring
            _ ≤ a ^ 2 * fc f {i} ^ 2 := mul_le_mul_of_nonneg_right hi_le (sq_nonneg _)
        linarith
      have hL6_ub : E (fun x => L1 x ^ 6) ≤ 15 * W ^ 3 := by
        have h := (E_deg1Part_pow6_le f).1
        have h16 : 16 * a ^ 6 ≤ 30 * W * a ^ 4 := by
          have ha2W : a ^ 2 ≤ W := hWa.le
          calc 16 * a ^ 6 = (16 * a ^ 2) * a ^ 4 := by ring
            _ ≤ (30 * W) * a ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 30 * W * a ^ 4 := by ring
        dsimp [L1, W, a] at h ⊢
        linarith
      -- Rescale `t x = |L1 x| / √W`:
      set sW := Real.sqrt W
      have hsW_pos : 0 < sW := Real.sqrt_pos.mpr hW_pos
      have hsW2 : sW ^ 2 = W := Real.sq_sqrt hW0
      -- Degree-6 nonnegativity: `0 ≤ (t - 4/5)^2 * (t - 5/2)^2 * (t^2 + 33/5*t + 1289/100)`
      have hpoly : ∀ x : Fin n → Bool,
          (71874 / 500 : ℝ) * (|L1 x| / sW) ≤
            5156 / 100 + (1088121 / 10000 : ℝ) * (|L1 x| / sW) ^ 2 -
              (1578 / 100 : ℝ) * (|L1 x| / sW) ^ 4 + (|L1 x| / sW) ^ 6 := by
        intro x
        set t : ℝ := |L1 x| / sW
        have ht0 : 0 ≤ t := by positivity
        have hnn : 0 ≤ (t - 4 / 5) ^ 2 * (t - 5 / 2) ^ 2 * (t ^ 2 + 33 / 5 * t + 1289 / 100) := by
          positivity
        linarith
      have hEpoly := E_mono hpoly
      have ht2 : E (fun x => (|L1 x| / sW) ^ 2) = 1 := by
        have heq : (fun x => (|L1 x| / sW) ^ 2) = fun x => (1 / W) * L1 x ^ 2 := by
          funext x; rw [div_pow, sq_abs, hsW2]; ring
        rw [heq, E_smul, E_deg1Part_sq f]
        dsimp [W] at hW_pos ⊢
        exact one_div_mul_cancel hW_pos.ne'
      have ht4 : (3 - 2 * (a ^ 2 / W) : ℝ) ≤ E (fun x => (|L1 x| / sW) ^ 4) := by
        have heq : (fun x => (|L1 x| / sW) ^ 4) = fun x => (1 / W ^ 2) * L1 x ^ 4 := by
          funext x
          rw [div_pow, show |L1 x| ^ 4 = (|L1 x| ^ 2) ^ 2 by ring, sq_abs,
            show sW ^ 4 = (sW ^ 2) ^ 2 by ring, hsW2]
          ring
        rw [heq, E_smul]
        have := mul_le_mul_of_nonneg_left hL4_lb (by positivity : 0 ≤ 1 / W ^ 2)
        have heq2 : (1 / W ^ 2) * (3 * W ^ 2 - 2 * a ^ 2 * W) = 3 - 2 * (a ^ 2 / W) := by
          field_simp [hW_pos.ne']
        linarith
      have ht6 : E (fun x => (|L1 x| / sW) ^ 6) ≤ 15 := by
        have heq : (fun x => (|L1 x| / sW) ^ 6) = fun x => (1 / W ^ 3) * L1 x ^ 6 := by
          funext x
          rw [div_pow, show |L1 x| ^ 6 = (|L1 x| ^ 2) ^ 3 by ring, sq_abs,
            show sW ^ 6 = (sW ^ 2) ^ 3 by ring, hsW2]
          ring
        rw [heq, E_smul]
        have := mul_le_mul_of_nonneg_left hL6_ub (by positivity : 0 ≤ 1 / W ^ 3)
        have heq2 : (1 / W ^ 3) * (15 * W ^ 3) = 15 := by field_simp [hW_pos.ne']
        linarith
      have hEt_ge : sW ≤ E (fun x => |L1 x| / sW) := by
        have heq : (fun x => |L1 x| / sW) = fun x => (1 / sW) * |L1 x| := by funext x; ring
        rw [heq, E_smul]
        have := mul_le_mul_of_nonneg_left hEL1_ge (by positivity : 0 ≤ 1 / sW)
        have hsW_eq : (1 / sW) * W = sW := by
          rw [← hsW2]; field_simp [hsW_pos.ne']
        linarith
      have hEt_ub : (71874 / 500 : ℝ) * sW ≤
          5156 / 100 + (1088121 / 10000 : ℝ) * 1 - (1578 / 100 : ℝ) * (3 - 2 * (a ^ 2 / W)) + 15 := by
        have hcomb : E (fun x => 5156 / 100 + (1088121 / 10000 : ℝ) * (|L1 x| / sW) ^ 2 -
            (1578 / 100 : ℝ) * (|L1 x| / sW) ^ 4 + (|L1 x| / sW) ^ 6) =
            5156 / 100 + (1088121 / 10000 : ℝ) * E (fun x => (|L1 x| / sW) ^ 2) -
            (1578 / 100 : ℝ) * E (fun x => (|L1 x| / sW) ^ 4) +
            E (fun x => (|L1 x| / sW) ^ 6) := by
          simp_rw [sub_eq_add_neg, E_add, E_const]
          have hneg : ∀ c : ℝ, ∀ g : (Fin n → Bool) → ℝ,
              E (fun x => -(c * g x)) = -(c * E g) := fun c g => by
            have : (fun x => -(c * g x)) = fun x => (-c) * g x := by funext x; ring
            rw [this, E_smul]; ring
          rw [E_smul, hneg]
        rw [E_smul] at hEpoly
        rw [hcomb, ht2] at hEpoly
        linarith
      have ha2_W : a ^ 2 / W ≤ (18 / 100) ^ 2 / (8565 / 10000) := by
        have ha2 : a ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha_hi.le 2
        rw [div_le_div_iff₀ hW_pos (by norm_num)]
        nlinarith
      have hsW_lb : (9254 / 10000 : ℝ) < sW := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num at *
        linarith
      linarith

/-! ## 4. Near-Dictator Bounds (`9/10 < a < 1`) -/

private lemma T_indep_of_indep {n : ℕ} (ρ : ℝ) (i₀ : Fin n) {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x b, g (Function.update x i₀ b) = g x) (x : Fin n → Bool) (b : Bool) :
    T ρ g (Function.update x i₀ b) = T ρ g x := by
  unfold T
  have hcoord : ∀ y : Fin n → Bool,
      (∏ i, kfac ρ (Function.update x i₀ b i) (y i)) * g y =
        kfac ρ b (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun i => kfac ρ (Function.update x i₀ b i) (y i))
      (Finset.mem_univ i₀), Function.update_self]
    have hprod : ∏ i ∈ Finset.univ.erase i₀, kfac ρ (Function.update x i₀ b i) (y i) =
        ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod]
  have hcoord' : ∀ y : Fin n → Bool,
      (∏ i, kfac ρ (x i) (y i)) * g y =
        kfac ρ (x i₀) (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun i => kfac ρ (x i) (y i)) (Finset.mem_univ i₀)]
  simp_rw [hcoord, hcoord']
  -- Sum over `y i₀ = true` and `y i₀ = false`, using `g y = g (Function.update y i₀ true)`
  have hsplit : ∀ k : Bool → ℝ,
      ∑ y : Fin n → Bool, k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
      (k true + k false) * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
        (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
    intro k
    have hp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin n → Bool => y i₀ = true)
      (fun y => k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y)).symm
    have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
        k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
        k true * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
          (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [hy]; ring
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ¬ y i₀ = true),
        k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
        k false * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
          (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => Function.update y i₀ true) ?_ ?_ ?_ ?_
      · intro y _; simp
      · intro y hy z hz hyz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hyf : y j = false := Bool.eq_false_iff.mpr hy
          have hzf : z j = false := Bool.eq_false_iff.mpr hz
          exact hyf.trans hzf.symm
        · have h := congrFun hyz j
          simpa [Function.update, hj] using h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨Function.update z i₀ false, ?_, ?_⟩
        · simp
        · funext j; by_cases hj : j = i₀ <;> simp [Function.update, hj, hz]
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hyf : y i₀ = false := Bool.eq_false_iff.mpr hy
        have hgy : g (Function.update y i₀ true) = g y := hg y true
        have hp' : ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (Function.update y i₀ true i) =
            ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hyf, hp', hgy]; ring
    rw [hp, h1, h2, add_mul]
  have hsum_kfac : ∀ a : Bool, kfac ρ a true + kfac ρ a false = 1 := fun a => by
    simpa [Fintype.sum_bool] using sum_kfac ρ a
  rw [hsplit (kfac ρ b), hsplit (kfac ρ (x i₀)), hsum_kfac, hsum_kfac]

private lemma T_sgn_mul_indep {n : ℕ} (ρ : ℝ) (i₀ : Fin n) {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x b, g (Function.update x i₀ b) = g x) (x : Fin n → Bool) :
    T ρ (fun y => sgn (y i₀) * g y) x = ρ * sgn (x i₀) * T ρ g x := by
  unfold T
  have hcoord : ∀ y : Fin n → Bool,
      (∏ i, kfac ρ (x i) (y i)) * (sgn (y i₀) * g y) =
        (kfac ρ (x i₀) (y i₀) * sgn (y i₀)) *
          (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := fun y => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => kfac ρ (x i) (y i)) (Finset.mem_univ i₀)]
    ring
  have hcoord0 : ∀ y : Fin n → Bool,
      (∏ i, kfac ρ (x i) (y i)) * g y =
        kfac ρ (x i₀) (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := fun y => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => kfac ρ (x i) (y i)) (Finset.mem_univ i₀)]
  simp_rw [hcoord, hcoord0]
  have hsplit : ∀ k : Bool → ℝ,
      ∑ y : Fin n → Bool, k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
      (k true + k false) * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
        (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
    intro k
    have hp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin n → Bool => y i₀ = true)
      (fun y => k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y)).symm
    have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
        k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
        k true * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
          (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [hy]; ring
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ¬ y i₀ = true),
        k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
        k false * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
          (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => Function.update y i₀ true) ?_ ?_ ?_ ?_
      · intro y _; simp
      · intro y hy z hz hyz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hyf : y j = false := Bool.eq_false_iff.mpr hy
          have hzf : z j = false := Bool.eq_false_iff.mpr hz
          exact hyf.trans hzf.symm
        · have h := congrFun hyz j
          simpa [Function.update, hj] using h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨Function.update z i₀ false, by simp, by funext j; by_cases hj : j = i₀ <;> simp [Function.update, hj, hz]⟩
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hyf : y i₀ = false := Bool.eq_false_iff.mpr hy
        have hgy : g (Function.update y i₀ true) = g y := hg y true
        have hp' : ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (Function.update y i₀ true i) =
            ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hyf, hp', hgy]; ring
    rw [hp, h1, h2, add_mul]
  have hsum_kfac : kfac ρ (x i₀) true + kfac ρ (x i₀) false = 1 := by
    simpa [Fintype.sum_bool] using sum_kfac ρ (x i₀)
  rw [hsplit (fun b => kfac ρ (x i₀) b * sgn b), hsplit (kfac ρ (x i₀)), hsum_kfac, one_mul]
  have hk_sgn : kfac ρ (x i₀) true * sgn true + kfac ρ (x i₀) false * sgn false = ρ * sgn (x i₀) := by
    cases x i₀ <;> simp [kfac, sgn] <;> ring
  rw [hk_sgn, mul_assoc]

private lemma Var_eq_E_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) :
    Var g = E (fun x => (g x - E g) ^ 2) := by
  unfold Var
  have hexp : (fun x => (g x - E g) ^ 2) =
      fun x => g x ^ 2 + (-2 * E g) * g x + E g ^ 2 := by
    funext x; ring
  rw [hexp, E_add, E_add, E_smul, E_const]
  ring

private lemma Var_le_E_sub_const_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (c : ℝ) :
    Var g ≤ E (fun x => (g x - c) ^ 2) := by
  rw [Var_eq_E_sub_sq]
  have hexp : (fun x => (g x - c) ^ 2) =
      fun x => (g x - E g) ^ 2 + 2 * (E g - c) * (g x - E g) + (E g - c) ^ 2 := by
    funext x; ring
  have hE0 : E (fun x => g x - E g) = 0 := by
    have : (fun x => g x - E g) = fun x => g x + (-E g) := by funext x; ring
    rw [this, E_add, E_const]; ring
  rw [hexp, E_add, E_add, E_smul, hE0, mul_zero, add_zero, E_const]
  linarith [sq_nonneg (E g - c)]

private lemma E_T_sub_E_sq_le_var {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (g : (Fin n → Bool) → ℝ) :
    E (fun x => (T ρ g x - E g) ^ 2) ≤ ρ ^ 2 * Var g := by
  calc E (fun x => (T ρ g x - E g) ^ 2)
      ≤ ρ ^ 2 * (W1 g + ρ ^ 2 * remEnergy g) := E_T_sub_E_sq_le hρ g
    _ ≤ ρ ^ 2 * (W1 g + 1 * remEnergy g) := by
        have hr2 : ρ ^ 2 ≤ 1 := by
          have : |ρ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
          rwa [sq_abs, one_pow] at this
        have hrem := remEnergy_nonneg g
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg ρ)
    _ = ρ ^ 2 * Var g := by
        have hvar : Var g = W1 g + remEnergy g := by
          unfold Var; linarith [parseval_sq g]
        rw [hvar]; ring

private lemma near_dictator_varTs2 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (i₀ : Fin n) (f : (Fin n → Bool) → ℝ) (α : ℝ)
    (hs_sq_le : E (fun x => secS i₀ f x ^ 2) ≤ α) :
    Var (fun x => T ρ (secS i₀ f) x ^ 2) ≤
      (3 * ρ ^ 2 * max 0 (α - E f ^ 2) + 2 * |E f| * ρ * Real.sqrt (max 0 (α - E f ^ 2))) ^ 2 := by
  set μ := E f
  set s := secS i₀ f
  set v := max 0 (α - μ ^ 2)
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0, hρ1], by linarith only [hρ0, hρ1]⟩
  have hEs_eq : E s = μ := E_secS_eq_E i₀ f
  have hv0 : 0 ≤ v := le_max_left _ _
  have hVar_s0 : Var s ≤ v := by
    unfold Var; rw [hEs_eq]; exact le_trans (by linarith only [hs_sq_le]) (le_max_right _ _)
  refine le_trans (Var_le_E_sub_const_sq _ (μ ^ 2)) ?_
  let s0 : (Fin n → Bool) → ℝ := fun x => s x - μ
  have hTs_eq : ∀ x, T ρ s x = μ + T ρ s0 x := fun x => by
    have hs_eq : s = fun y => μ + s0 y := by funext y; dsimp [s0]; ring
    conv_lhs => rw [hs_eq, T_add, T_const]
  have hdiff2 : ∀ x, T ρ s x ^ 2 - μ ^ 2 = T ρ s0 x ^ 2 + 2 * μ * T ρ s0 x := fun x => by
    rw [hTs_eq x]; ring
  have hE_s0_sq : E (fun x => s0 x ^ 2) ≤ v := by
    have heq : E (fun x => s0 x ^ 2) = Var s := by
      rw [Var_eq_E_sub_sq, hEs_eq]
    rw [heq]; exact hVar_s0
  have hTs0_pow4 : E (fun x => T ρ s0 x ^ 4) ≤ (3 * ρ ^ 2 * v) ^ 2 := by
    set ε : ℝ := 1 / Real.sqrt 3
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hε2 : ε ^ 2 ≤ 1 / 3 := by
      dsimp [ε]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hT : ∀ x, T ρ s0 x = T ε (T (Real.sqrt 3 * ρ) s0) x := fun x => by
      rw [T_comp]
      have : ε * (Real.sqrt 3 * ρ) = ρ := by dsimp [ε]; field_simp [hs3.ne']
      rw [this]
    have heq : (fun x => T ρ s0 x ^ 4) = fun x => T ε (T (Real.sqrt 3 * ρ) s0) x ^ 4 := by
      funext x; rw [hT x]
    rw [heq]
    have hhc := hc_two_to_four hε2 (T (Real.sqrt 3 * ρ) s0)
    have hsr : |Real.sqrt 3 * ρ| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith only [hρ0, hρ1]
    have hEs0 : E s0 = 0 := by
      have : s0 = fun x => s x + (-μ) := by funext x; dsimp [s0]; ring
      rw [this, E_add, E_const, hEs_eq]; ring
    have hsq : E (fun x => T (Real.sqrt 3 * ρ) s0 x ^ 2) ≤ 3 * ρ ^ 2 * v := by
      have h := E_T_sub_E_sq_le_var hsr s0
      rw [hEs0] at h
      simp only [sub_zero] at h
      have hvars0 : Var s0 ≤ v := by
        unfold Var; rw [hEs0]; linarith only [hE_s0_sq]
      have hr3 : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hr3] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hvars0 (by positivity))
    have hE_nn : 0 ≤ E (fun x => T (Real.sqrt 3 * ρ) s0 x ^ 2) := by
      rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
    exact le_trans hhc (pow_le_pow_left₀ hE_nn hsq 2)
  have hTs0_pow2 : E (fun x => T ρ s0 x ^ 2) ≤ ρ ^ 2 * v := by
    have hEs0 : E s0 = 0 := by
      have : s0 = fun x => s x + (-μ) := by funext x; dsimp [s0]; ring
      rw [this, E_add, E_const, hEs_eq]; ring
    have h := E_T_sub_E_sq_le_var hρ_abs s0
    rw [hEs0] at h; simp only [sub_zero] at h
    have hvars0 : Var s0 ≤ v := by unfold Var; rw [hEs0]; linarith only [hE_s0_sq]
    exact le_trans h (mul_le_mul_of_nonneg_left hvars0 (by positivity))
  have hcross : E (fun x => T ρ s0 x ^ 2 * (2 * μ * T ρ s0 x)) ≤
      (3 * ρ ^ 2 * v) * (2 * |μ| * ρ * Real.sqrt v) := by
    have hcs := E_mul_sq_le (fun x => T ρ s0 x ^ 2) (fun x => 2 * μ * T ρ s0 x)
    have heq1 : (fun x => (T ρ s0 x ^ 2) ^ 2) = fun x => T ρ s0 x ^ 4 := by funext x; ring
    have heq2 : (fun x => (2 * μ * T ρ s0 x) ^ 2) = fun x => 4 * μ ^ 2 * T ρ s0 x ^ 2 := by
      funext x; ring
    rw [heq1, heq2, E_smul] at hcs
    have h2 : E (fun x => 4 * μ ^ 2 * T ρ s0 x ^ 2) ≤ (2 * |μ| * ρ * Real.sqrt v) ^ 2 := by
      rw [E_smul]
      have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
      calc 4 * μ ^ 2 * E (fun x => T ρ s0 x ^ 2)
          ≤ 4 * μ ^ 2 * (ρ ^ 2 * v) := mul_le_mul_of_nonneg_left hTs0_pow2 (by positivity)
        _ = 4 * |μ| ^ 2 * ρ ^ 2 * Real.sqrt v ^ 2 := by rw [sq_abs, hsqv]; ring
        _ = (2 * |μ| * ρ * Real.sqrt v) ^ 2 := by ring
    have hrhs : E (fun x => T ρ s0 x ^ 4) * (4 * μ ^ 2 * E (fun x => T ρ s0 x ^ 2)) ≤
        ((3 * ρ ^ 2 * v) * (2 * |μ| * ρ * Real.sqrt v)) ^ 2 := by
      have h2' : 4 * μ ^ 2 * E (fun x => T ρ s0 x ^ 2) ≤ (2 * |μ| * ρ * Real.sqrt v) ^ 2 := by
        rw [← E_smul]; exact h2
      have h2_nn : 0 ≤ 4 * μ ^ 2 * E (fun x => T ρ s0 x ^ 2) :=
        mul_nonneg (by positivity) (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _)
      calc E (fun x => T ρ s0 x ^ 4) * (4 * μ ^ 2 * E (fun x => T ρ s0 x ^ 2))
          ≤ (3 * ρ ^ 2 * v) ^ 2 * (2 * |μ| * ρ * Real.sqrt v) ^ 2 :=
            mul_le_mul hTs0_pow4 h2' h2_nn (by positivity)
        _ = ((3 * ρ ^ 2 * v) * (2 * |μ| * ρ * Real.sqrt v)) ^ 2 := by ring
    by_contra hlt
    push_neg at hlt
    have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    linarith only [hlt2, hcs, hrhs]
  have hexp : (fun x => (T ρ s x ^ 2 - μ ^ 2) ^ 2) =
      fun x => T ρ s0 x ^ 4 + 2 * (T ρ s0 x ^ 2 * (2 * μ * T ρ s0 x)) +
        4 * μ ^ 2 * T ρ s0 x ^ 2 := by
    funext x; rw [hdiff2 x]; ring
  rw [hexp, E_add, E_add, E_smul, E_smul]
  have h4mu : 4 * μ ^ 2 * E (fun x => T ρ s0 x ^ 2) ≤ (2 * |μ| * ρ * Real.sqrt v) ^ 2 := by
    have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
    calc 4 * μ ^ 2 * E (fun x => T ρ s0 x ^ 2)
        ≤ 4 * μ ^ 2 * (ρ ^ 2 * v) := mul_le_mul_of_nonneg_left hTs0_pow2 (by positivity)
      _ = 4 * |μ| ^ 2 * ρ ^ 2 * Real.sqrt v ^ 2 := by rw [sq_abs, hsqv]; ring
      _ = (2 * |μ| * ρ * Real.sqrt v) ^ 2 := by ring
  have hsq_id : (3 * ρ ^ 2 * v + 2 * |μ| * ρ * Real.sqrt v) ^ 2 =
      (3 * ρ ^ 2 * v) ^ 2 + 2 * ((3 * ρ ^ 2 * v) * (2 * |μ| * ρ * Real.sqrt v)) +
        (2 * |μ| * ρ * Real.sqrt v) ^ 2 := by ring
  linarith only [hTs0_pow4, hcross, h4mu, hsq_id]

private lemma near_dictator_W1d_and_remd {n : ℕ} (i₀ : Fin n)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hσ_eq : σ * fc f {i₀} = maxFc1 f)
    (hα0 : 0 < 1 - maxFc1 f) (hα1 : 1 - maxFc1 f ≤ 1 / 10) :
    let α := 1 - maxFc1 f
    W1 (secD i₀ f) ≤ (4 / 5 : ℝ) * α ∧ remEnergy (secD i₀ f) ≤ 2 * α := by
  intro α
  have hα0' : 0 < α := hα0
  set d := secD i₀ f
  let e : (Fin n → Bool) → ℝ := fun x => 1 - σ * d x
  have he_bounds : ∀ x, 0 ≤ e x ∧ e x ≤ 2 ∧ e x ^ 2 ≤ 2 * e x := fun x => by
    dsimp [e, d]
    rcases (secS_cases i₀ hf σ hσ x).2.1 with h | h | h <;>
      rcases hσ with hσ1 | hσ1 <;> rw [h, hσ1] <;> norm_num
  have hEe : E e = α := by
    have he_eq : e = fun x => 1 + (-σ) * d x := by funext x; dsimp [e]; ring
    rw [he_eq, E_add, E_const, E_smul, ← fc_singleton_eq_E_secD]
    dsimp [α]; linarith only [hσ_eq]
  have hEe2 : E (fun x => e x ^ 2) ≤ 2 * α := by
    calc E (fun x => e x ^ 2) ≤ E (fun x => 2 * e x) := E_mono fun x => (he_bounds x).2.2
      _ = 2 * E e := E_smul _ _
      _ = 2 * α := by rw [hEe]
  have hW1e : W1 e ≤ (4 / 5 : ℝ) * α := by
    let Le := deg1Part e
    have hWe_eq : W1 e = E (fun x => e x * Le x) := (E_mul_deg1Part e).symm
    have hWe_abs : W1 e ≤ E (fun x => e x * |Le x|) := by
      rw [hWe_eq]
      refine E_mono fun x => ?_
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (he_bounds x).1
    have hcs1 : E (fun x => e x * |Le x|) ^ 2 ≤
        E e * E (fun x => e x * Le x ^ 2) := by
      have h := E_mul_sq_le (fun x => Real.sqrt (e x)) (fun x => Real.sqrt (e x) * |Le x|)
      have heq1 : (fun x => Real.sqrt (e x) * (Real.sqrt (e x) * |Le x|)) =
          fun x => e x * |Le x| := by
        funext x
        calc Real.sqrt (e x) * (Real.sqrt (e x) * |Le x|)
            = Real.sqrt (e x) ^ 2 * |Le x| := by ring
          _ = e x * |Le x| := by rw [Real.sq_sqrt (he_bounds x).1]
      have heq2 : (fun x => Real.sqrt (e x) ^ 2) = e := by
        funext x; exact Real.sq_sqrt (he_bounds x).1
      have heq3 : (fun x => (Real.sqrt (e x) * |Le x|) ^ 2) = fun x => e x * Le x ^ 2 := by
        funext x
        rw [mul_pow, Real.sq_sqrt (he_bounds x).1, sq_abs]
      rwa [heq1, heq2, heq3] at h
    have hcs2 : E (fun x => e x * Le x ^ 2) ^ 2 ≤
        E (fun x => e x ^ 2) * E (fun x => Le x ^ 4) := by
      have h := E_mul_sq_le e (fun x => Le x ^ 2)
      have heq : (fun x => (Le x ^ 2) ^ 2) = fun x => Le x ^ 4 := by funext x; ring
      rwa [heq] at h
    have hLe4 : E (fun x => Le x ^ 4) ≤ 3 * W1 e ^ 2 := (E_deg1Part_pow4_le e).2.2
    have hWe0 : 0 ≤ W1 e := W1_nonneg e
    have hE1_nn : 0 ≤ E (fun x => e x * |Le x|) := by
      rw [← E_const (ι := Fin n) 0]; exact E_mono fun x => mul_nonneg (he_bounds x).1 (abs_nonneg _)
    have hW4 : W1 e ^ 4 ≤ 6 * α ^ 3 * W1 e ^ 2 := by
      have hLe4_nn : 0 ≤ E (fun x => Le x ^ 4) := by
        rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity
      calc W1 e ^ 4 = (W1 e ^ 2) ^ 2 := by ring
        _ ≤ (E (fun x => e x * |Le x|) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hWe0 hWe_abs 2) 2
        _ ≤ (E e * E (fun x => e x * Le x ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcs1 2
        _ = E e ^ 2 * E (fun x => e x * Le x ^ 2) ^ 2 := by ring
        _ ≤ E e ^ 2 * (E (fun x => e x ^ 2) * E (fun x => Le x ^ 4)) :=
            mul_le_mul_of_nonneg_left hcs2 (by positivity)
        _ ≤ α ^ 2 * (2 * α * (3 * W1 e ^ 2)) := by
            rw [hEe]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hEe2 hLe4 hLe4_nn (by positivity))
              (by positivity)
        _ = 6 * α ^ 3 * W1 e ^ 2 := by ring
    by_cases hWpos : W1 e = 0
    · rw [hWpos]; positivity
    · have hWpos' : 0 < W1 e := lt_of_le_of_ne hWe0 (Ne.symm hWpos)
      have hW2_pos : 0 < W1 e ^ 2 := sq_pos_of_pos hWpos'
      have hW2_le : W1 e ^ 2 ≤ 6 * α ^ 3 := by
        have hmul : W1 e ^ 2 * W1 e ^ 2 ≤ (6 * α ^ 3) * W1 e ^ 2 := by linarith only [hW4]
        exact le_of_mul_le_mul_right hmul hW2_pos
      have h6a : 6 * α ^ 3 ≤ ((4 / 5 : ℝ) * α) ^ 2 := by
        calc 6 * α ^ 3 = 6 * α * α ^ 2 := by ring
          _ ≤ 6 * (1 / 10) * α ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hα1]) (sq_nonneg α)
          _ ≤ (16 / 25 : ℝ) * α ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg α)
          _ = ((4 / 5 : ℝ) * α) ^ 2 := by ring
      have hW2_le' : W1 e ^ 2 ≤ ((4 / 5 : ℝ) * α) ^ 2 := le_trans hW2_le h6a
      by_contra hlt
      push_neg at hlt
      have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
      linarith only [hlt2, hW2_le']
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hW1d : W1 d = W1 e := by
    unfold W1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfc_e : fc e {i} = -σ * fc d {i} := by
      unfold fc
      have heq : (fun x => e x * chi {i} x) =
          fun x => 1 * chi {i} x + (-σ) * (d x * chi {i} x) := by
        funext x; dsimp [e]; ring
      rw [heq, E_add, E_smul, E_smul]
      have hchi0 : E (fun x => chi {i} x) = 0 := by
        have := E_chi_mul_chi ({i} : Finset (Fin n)) ∅
        simp only [chi_empty, mul_one] at this
        rw [this, if_neg (Finset.singleton_ne_empty i)]
      rw [hchi0, mul_zero, zero_add]
    rw [hfc_e, mul_pow, neg_sq, hσ2, one_mul]
  have hrem_d : remEnergy d ≤ 2 * α := by
    have hvard : Var d = Var e := by
      rw [Var_eq_E_sub_sq, Var_eq_E_sub_sq]
      have hEe' : E e = 1 - σ * E d := by
        have he_eq : e = fun y => 1 + (-σ) * d y := by funext y; dsimp [e]; ring
        rw [he_eq, E_add, E_const, E_smul]; ring
      have heq_fn : (fun x => (e x - E e) ^ 2) = fun x => (d x - E d) ^ 2 := by
        funext x
        dsimp [e]; rw [hEe']
        calc (1 - σ * d x - (1 - σ * E d)) ^ 2 = σ ^ 2 * (d x - E d) ^ 2 := by ring
          _ = (d x - E d) ^ 2 := by rw [hσ2, one_mul]
      rw [heq_fn]
    have hvare : Var e ≤ 2 * α := by
      unfold Var; linarith only [hEe2, sq_nonneg (E e)]
    have hp := parseval_sq d
    unfold Var at hvard hvare
    linarith only [hvard, hvare, hp, W1_nonneg d]
  exact ⟨by rw [hW1d]; exact hW1e, hrem_d⟩

private lemma near_dictator_varTd2 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (i₀ : Fin n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hσ_eq : σ * fc f {i₀} = maxFc1 f)
    (ha_lt : maxFc1 f < 1) (ha_gt : 9 / 10 < maxFc1 f) :
    Var (fun x => T ρ (secD i₀ f) x ^ 2) ≤ 4 * ρ ^ 2 * (1 - maxFc1 f) := by
  set d := secD i₀ f
  set α := 1 - maxFc1 f
  have hα0 : 0 < α := by dsimp [α]; linarith only [ha_lt]
  have hα1 : α ≤ 1 / 10 := by dsimp [α]; linarith only [ha_gt]
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0, hρ1], by linarith only [hρ0, hρ1]⟩
  have hd_bnd : IsBounded d := fun x => by
    dsimp [d]
    rcases (secS_cases i₀ hf σ hσ x).2.1 with h | h | h <;> rw [h] <;> norm_num
  obtain ⟨hW1d', hrem_d⟩ := near_dictator_W1d_and_remd i₀ hf σ hσ hσ_eq hα0 hα1
  have hVarTd : Var (T ρ d) ≤ ρ ^ 2 * α := by
    have hEq : Var (T ρ d) = E (fun x => (T ρ d x - E d) ^ 2) := by
      rw [Var_eq_E_sub_sq, E_T]
    rw [hEq, E_T_sub_E_sq]
    have hrem_sum : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
        ρ ^ (2 * S.card) * fc d S ^ 2 ≤ ρ ^ 4 * remEnergy d := by
      unfold remEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hpow : ρ ^ (2 * S.card) ≤ ρ ^ 4 := by
        have h2le : 4 ≤ 2 * S.card := by omega
        calc ρ ^ (2 * S.card) = ρ ^ (2 * S.card - 4 + 4) := by rw [Nat.sub_add_cancel h2le]
          _ = ρ ^ (2 * S.card - 4) * ρ ^ 4 := by rw [pow_add]
          _ ≤ 1 * ρ ^ 4 := mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0.le (by linarith only [hρ1])) (by positivity)
          _ = ρ ^ 4 := one_mul _
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hrem_d' : ρ ^ 4 * remEnergy d ≤ ρ ^ 4 * (2 * α) :=
      mul_le_mul_of_nonneg_left hrem_d (by positivity)
    have hrho_le : 2 * ρ ^ 2 ≤ 1 / 5 := by nlinarith only [hρ0, hρ1]
    have hrho_small : (4 / 5 : ℝ) * ρ ^ 2 * α + 2 * ρ ^ 4 * α ≤ ρ ^ 2 * α := by
      have hra : 0 ≤ ρ ^ 2 * α := mul_nonneg (sq_nonneg ρ) hα0.le
      calc (4 / 5 : ℝ) * ρ ^ 2 * α + 2 * ρ ^ 4 * α
          = (4 / 5 + 2 * ρ ^ 2) * (ρ ^ 2 * α) := by ring
        _ ≤ 1 * (ρ ^ 2 * α) := mul_le_mul_of_nonneg_right (by linarith only [hrho_le]) hra
        _ = ρ ^ 2 * α := one_mul _
    have hW1d_scaled : ρ ^ 2 * W1 d ≤ (4 / 5 : ℝ) * ρ ^ 2 * α := by
      calc ρ ^ 2 * W1 d ≤ ρ ^ 2 * ((4 / 5 : ℝ) * α) := mul_le_mul_of_nonneg_left hW1d' (sq_nonneg ρ)
        _ = (4 / 5 : ℝ) * ρ ^ 2 * α := by ring
    calc ρ ^ 2 * W1 d + ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
          ρ ^ (2 * S.card) * fc d S ^ 2
        ≤ (4 / 5 : ℝ) * ρ ^ 2 * α + ρ ^ 4 * remEnergy d := add_le_add hW1d_scaled hrem_sum
      _ ≤ (4 / 5 : ℝ) * ρ ^ 2 * α + ρ ^ 4 * (2 * α) := add_le_add le_rfl hrem_d'
      _ = (4 / 5 : ℝ) * ρ ^ 2 * α + 2 * ρ ^ 4 * α := by ring
      _ ≤ ρ ^ 2 * α := hrho_small
  refine le_trans (Var_le_E_sub_const_sq _ (E (T ρ d) ^ 2)) ?_
  have hE_Td_bnd : |E (T ρ d)| ≤ 1 := by
    calc |E (T ρ d)| ≤ E (fun x => |T ρ d x|) := E_abs_le_E_abs _
      _ ≤ E (fun _ => (1 : ℝ)) := E_mono fun x => abs_T_le_one hρ_abs hd_bnd x
      _ = 1 := E_const 1
  have hpt : ∀ x, (T ρ d x ^ 2 - E (T ρ d) ^ 2) ^ 2 ≤ 4 * (T ρ d x - E (T ρ d)) ^ 2 := fun x => by
    have hsum_bnd : (T ρ d x + E (T ρ d)) ^ 2 ≤ 4 := by
      have h1 := abs_T_le_one hρ_abs hd_bnd x
      have h2 : |T ρ d x + E (T ρ d)| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith only [h1, hE_Td_bnd])
      rw [← sq_abs]
      nlinarith only [h2, abs_nonneg (T ρ d x + E (T ρ d))]
    calc (T ρ d x ^ 2 - E (T ρ d) ^ 2) ^ 2
        = (T ρ d x + E (T ρ d)) ^ 2 * (T ρ d x - E (T ρ d)) ^ 2 := by ring
      _ ≤ 4 * (T ρ d x - E (T ρ d)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_bnd (sq_nonneg _)
  calc E (fun x => (T ρ d x ^ 2 - E (T ρ d) ^ 2) ^ 2)
      ≤ E (fun x => 4 * (T ρ d x - E (T ρ d)) ^ 2) := E_mono hpt
    _ = 4 * Var (T ρ d) := by rw [E_smul, ← Var_eq_E_sub_sq]
    _ ≤ 4 * (ρ ^ 2 * α) := mul_le_mul_of_nonneg_left hVarTd (by norm_num)
    _ = 4 * ρ ^ 2 * α := by ring

/-- Near-Dictator closure (`9/10 < a < 1`, `α = 1 - a`):
    `|μ| ≤ α`, `∃ δ` meeting the `δ` lower bound & 2nd-moment upper bound,
    and `Var((T ρ f)^2) ≤ varU2` matching `zone3_near_dictator_cert_sound`. -/
theorem near_dictator_delta_and_varU2 {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (ha_gt : 9 / 10 < maxFc1 f) (ha_lt : maxFc1 f < 1) :
    let μ := E f
    let a := maxFc1 f
    let α := 1 - a
    |μ| ≤ α ∧
    (∃ δ : ℝ, α * (2 - α - Real.sqrt (3 * α)) ≤ δ ∧
      E (fun x => T ρ f x ^ 2) ≤ μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ ∧
      0 ≤ μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ) ∧
    Var (fun x => T ρ f x ^ 2) ≤
      2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 +
        8 * ρ ^ 6 * α + 4 * ρ ^ 2 * μ ^ 2 + 4 * ρ ^ 4 * α := by
  intro μ a α
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
  set s := secS i₀ f
  set d := secD i₀ f
  let σ : ℝ := if 0 ≤ fc f {i₀} then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_eq : σ * fc f {i₀} = a := by
    dsimp [a]; rw [hi₀]
    dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hα0 : 0 < α := by dsimp [α]; linarith only [ha_lt]
  have hα1 : α ≤ 1 / 10 := by dsimp [α]; linarith only [ha_gt]
  have hEs_eq : E s = μ := E_secS_eq_E i₀ f
  have hs_sq_le : E (fun x => s x ^ 2) ≤ α := E_secS_sq_le_one_sub_a i₀ hf hi₀
  -- 1. `|μ| ≤ α`
  have hμ_le_α : |μ| ≤ α := by
    have hE_abs : |E s| ≤ E (fun x => |s x|) := by
      unfold E
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card (Fin n))]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have heq : E (fun x => |s x|) = E (fun x => s x ^ 2) := by
      congr 1; funext x; exact (secS_cases i₀ hf σ hσ x).2.2.2
    rw [← hEs_eq]
    linarith only [hE_abs, heq, hs_sq_le]
  -- 2. `∃ δ` bound
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0, hρ1], by linarith only [hρ0, hρ1]⟩
  have hδ_ex : ∃ δ : ℝ, α * (2 - α - Real.sqrt (3 * α)) ≤ δ ∧
      E (fun x => T ρ f x ^ 2) ≤ μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ ∧
      0 ≤ μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ := by
    refine ⟨1 - W1 f, ?_, ?_, ?_⟩
    · have hW3 := W1_le_a_sq_add_sqrt3 hn hf
      dsimp only at hW3
      have hsq : α * Real.sqrt (3 * α) = Real.sqrt 3 * α * Real.sqrt α := by
        rw [Real.sqrt_mul (by norm_num)]; ring
      have h1 : maxFc1 f = 1 - α := by dsimp [a, α]; ring
      rw [h1] at hW3
      have h1sub : 1 - (1 - α) = α := by ring
      rw [h1sub] at hW3
      dsimp [α] at hW3 ⊢
      linarith only [hW3, hsq]
    · have hT2 := E_T_sub_E_sq_le hρ_abs f
      have hrem : remEnergy f = 1 - μ ^ 2 - W1 f := remEnergy_of_isBoolean hf
      have hET2 : E (fun x => (T ρ f x - μ) ^ 2) = E (fun x => T ρ f x ^ 2) - μ ^ 2 := by
        have hexp : (fun x => (T ρ f x - μ) ^ 2) =
            fun x => T ρ f x ^ 2 + (-2 * μ) * T ρ f x + μ ^ 2 := by funext x; ring
        rw [hexp, E_add, E_add, E_smul, E_T, E_const]
        dsimp [μ]; ring
      rw [hET2, hrem] at hT2
      have hμ2_nn : 0 ≤ μ ^ 2 := sq_nonneg μ
      have hr4mu2 : 0 ≤ ρ ^ 4 * μ ^ 2 := mul_nonneg (pow_nonneg hρ0.le 4) hμ2_nn
      have hid : μ ^ 2 + ρ ^ 2 * (W1 f + ρ ^ 2 * (1 - μ ^ 2 - W1 f)) + ρ ^ 4 * μ ^ 2 =
          μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * (1 - W1 f) := by ring
      linarith only [hT2, hr4mu2, hid]
    · have hET_nn : 0 ≤ E (fun x => T ρ f x ^ 2) := by
        rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
      have hT2 := E_T_sub_E_sq_le hρ_abs f
      have hrem : remEnergy f = 1 - μ ^ 2 - W1 f := remEnergy_of_isBoolean hf
      have hET2 : E (fun x => (T ρ f x - μ) ^ 2) = E (fun x => T ρ f x ^ 2) - μ ^ 2 := by
        have hexp : (fun x => (T ρ f x - μ) ^ 2) =
            fun x => T ρ f x ^ 2 + (-2 * μ) * T ρ f x + μ ^ 2 := by funext x; ring
        rw [hexp, E_add, E_add, E_smul, E_T, E_const]
        dsimp [μ]; ring
      rw [hET2, hrem] at hT2
      have hμ2_nn : 0 ≤ μ ^ 2 := sq_nonneg μ
      have hr4mu2 : 0 ≤ ρ ^ 4 * μ ^ 2 := mul_nonneg (pow_nonneg hρ0.le 4) hμ2_nn
      have hid : μ ^ 2 + ρ ^ 2 * (W1 f + ρ ^ 2 * (1 - μ ^ 2 - W1 f)) + ρ ^ 4 * μ ^ 2 =
          μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * (1 - W1 f) := by ring
      linarith only [hET_nn, hT2, hr4mu2, hid]
  -- 3. `Var((T ρ f)^2) ≤ varU2`
  have hs_indep : ∀ x b, s (Function.update x i₀ b) = s x := secS_indep i₀ f
  have hd_indep : ∀ x b, d (Function.update x i₀ b) = d x := secD_indep i₀ f
  have hTs_indep : ∀ x b, T ρ s (Function.update x i₀ b) = T ρ s x := T_indep_of_indep ρ i₀ hs_indep
  have hTd_indep : ∀ x b, T ρ d (Function.update x i₀ b) = T ρ d x := T_indep_of_indep ρ i₀ hd_indep
  have hTf_eq : ∀ x, T ρ f x = T ρ s x + ρ * sgn (x i₀) * T ρ d x := fun x => by
    have hf_split : f = fun y => s y + sgn (y i₀) * d y := funext (f_eq_secS_add_secD i₀ f)
    conv_lhs => rw [hf_split, T_add, T_sgn_mul_indep ρ i₀ hd_indep x]
  let A : (Fin n → Bool) → ℝ := fun x => T ρ s x ^ 2 + ρ ^ 2 * T ρ d x ^ 2
  let B : (Fin n → Bool) → ℝ := fun x => 2 * ρ * sgn (x i₀) * T ρ s x * T ρ d x
  have hTf2_eq : ∀ x, T ρ f x ^ 2 = A x + B x := fun x => by
    rw [hTf_eq x]
    have hsgn2 : sgn (x i₀) ^ 2 = 1 := by cases x i₀ <;> simp [sgn]
    dsimp [A, B]
    calc (T ρ s x + ρ * sgn (x i₀) * T ρ d x) ^ 2
        = T ρ s x ^ 2 + ρ ^ 2 * sgn (x i₀) ^ 2 * T ρ d x ^ 2 +
            2 * ρ * sgn (x i₀) * T ρ s x * T ρ d x := by ring
      _ = _ := by rw [hsgn2]; ring
  have hA_indep : ∀ x b, A (Function.update x i₀ b) = A x := fun x b => by
    dsimp [A]; rw [hTs_indep, hTd_indep]
  have hEB : E B = 0 := by
    have hB_eq : B = fun x => sgn (x i₀) * (2 * ρ * T ρ s x * T ρ d x) := by
      funext x; dsimp [B]; ring
    rw [hB_eq]
    refine flip_update_self i₀ _ fun x b => ?_
    rw [hTs_indep, hTd_indep]
  have hVar_split : Var (fun x => T ρ f x ^ 2) = Var A + E (fun x => B x ^ 2) := by
    have heq : (fun x => T ρ f x ^ 2) = fun x => A x + B x := funext hTf2_eq
    rw [heq, Var_eq_E_sub_sq, Var_eq_E_sub_sq]
    have hEA : E (fun x => A x + B x) = E A := by rw [E_add, hEB, add_zero]
    rw [hEA]
    have hexp : (fun x => (A x + B x - E A) ^ 2) =
        fun x => (A x - E A) ^ 2 + sgn (x i₀) * (2 * (A x - E A) * (2 * ρ * T ρ s x * T ρ d x)) +
          B x ^ 2 := by
      funext x; dsimp [B]; ring
    rw [hexp, E_add, E_add]
    have hcross : E (fun x => sgn (x i₀) * (2 * (A x - E A) * (2 * ρ * T ρ s x * T ρ d x))) = 0 := by
      refine flip_update_self i₀ _ fun x b => ?_
      rw [hA_indep, hTs_indep, hTd_indep]
    rw [hcross, add_zero]
  -- Bound `E[B^2]`
  have hd_bnd : IsBounded d := fun x => by
    dsimp [d]
    rcases (secS_cases i₀ hf σ hσ x).2.1 with h | h | h <;> rw [h] <;> norm_num
  have hTd_sq_le : ∀ x, T ρ d x ^ 2 ≤ 1 := fun x => by
    have := abs_T_le_one hρ_abs hd_bnd x
    rw [← sq_abs]
    nlinarith only [this, abs_nonneg (T ρ d x)]
  have hEB2 : E (fun x => B x ^ 2) ≤ 4 * ρ ^ 2 * μ ^ 2 + 4 * ρ ^ 4 * α := by
    have hB2_le : ∀ x, B x ^ 2 ≤ 4 * ρ ^ 2 * T ρ s x ^ 2 := fun x => by
      dsimp [B]
      have hsgn2 : sgn (x i₀) ^ 2 = 1 := by cases x i₀ <;> simp [sgn]
      calc (2 * ρ * sgn (x i₀) * T ρ s x * T ρ d x) ^ 2
          = (4 * ρ ^ 2 * T ρ s x ^ 2) * (sgn (x i₀) ^ 2 * T ρ d x ^ 2) := by ring
        _ = (4 * ρ ^ 2 * T ρ s x ^ 2) * T ρ d x ^ 2 := by rw [hsgn2, one_mul]
        _ ≤ (4 * ρ ^ 2 * T ρ s x ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (hTd_sq_le x) (by positivity)
        _ = 4 * ρ ^ 2 * T ρ s x ^ 2 := by ring
    have hETs2 : E (fun x => T ρ s x ^ 2) ≤ μ ^ 2 + ρ ^ 2 * α := by
      have hvar_eq : E (fun x => T ρ s x ^ 2) = μ ^ 2 + E (fun x => (T ρ s x - E s) ^ 2) := by
        have hexp : (fun x => (T ρ s x - E s) ^ 2) =
            fun x => T ρ s x ^ 2 + (-2 * E s) * T ρ s x + E s ^ 2 := by funext x; ring
        rw [hexp, E_add, E_add, E_smul, E_T, E_const, hEs_eq]
        ring
      have hts := E_T_sub_E_sq_le_var hρ_abs s
      have hvars : Var s ≤ α := by
        unfold Var; linarith only [hs_sq_le, sq_nonneg (E s)]
      rw [hvar_eq]
      nlinarith only [hts, hvars, sq_nonneg ρ]
    calc E (fun x => B x ^ 2) ≤ E (fun x => 4 * ρ ^ 2 * T ρ s x ^ 2) := E_mono hB2_le
      _ = 4 * ρ ^ 2 * E (fun x => T ρ s x ^ 2) := E_smul _ _
      _ ≤ 4 * ρ ^ 2 * (μ ^ 2 + ρ ^ 2 * α) := mul_le_mul_of_nonneg_left hETs2 (by positivity)
      _ = 4 * ρ ^ 2 * μ ^ 2 + 4 * ρ ^ 4 * α := by ring
  -- Bound `Var A ≤ 2 * Var((T ρ s)^2) + 2 * ρ^4 * Var((T ρ d)^2)`
  have hVarA_split : Var A ≤ 2 * Var (fun x => T ρ s x ^ 2) + 2 * ρ ^ 4 * Var (fun x => T ρ d x ^ 2) := by
    rw [Var_eq_E_sub_sq, Var_eq_E_sub_sq, Var_eq_E_sub_sq]
    have hEA : E A = E (fun x => T ρ s x ^ 2) + ρ ^ 2 * E (fun x => T ρ d x ^ 2) := by
      dsimp [A]; rw [E_add, E_smul]
    have hpt : ∀ x, (A x - E A) ^ 2 ≤
        2 * (T ρ s x ^ 2 - E (fun y => T ρ s y ^ 2)) ^ 2 +
        2 * ρ ^ 4 * (T ρ d x ^ 2 - E (fun y => T ρ d y ^ 2)) ^ 2 := fun x => by
      dsimp [A]; rw [hEA]
      set u := T ρ s x ^ 2 - E (fun y => T ρ s y ^ 2)
      set v := ρ ^ 2 * (T ρ d x ^ 2 - E (fun y => T ρ d y ^ 2))
      have h1 : (T ρ s x ^ 2 + ρ ^ 2 * T ρ d x ^ 2 -
          (E (fun y => T ρ s y ^ 2) + ρ ^ 2 * E (fun y => T ρ d y ^ 2))) ^ 2 = (u + v) ^ 2 := by
        dsimp [u, v]; ring
      rw [h1]
      have h2 : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
      have h3 : 2 * v ^ 2 = 2 * ρ ^ 4 * (T ρ d x ^ 2 - E (fun y => T ρ d y ^ 2)) ^ 2 := by
        dsimp [v]; ring
      linarith only [h2, h3]
    calc E (fun x => (A x - E A) ^ 2)
        ≤ E (fun x => 2 * (T ρ s x ^ 2 - E (fun y => T ρ s y ^ 2)) ^ 2 +
            2 * ρ ^ 4 * (T ρ d x ^ 2 - E (fun y => T ρ d y ^ 2)) ^ 2) := E_mono hpt
      _ = 2 * E (fun x => (T ρ s x ^ 2 - E (fun y => T ρ s y ^ 2)) ^ 2) +
          2 * ρ ^ 4 * E (fun x => (T ρ d x ^ 2 - E (fun y => T ρ d y ^ 2)) ^ 2) := by
          rw [E_add, E_smul, E_smul]
  have hVarTs2 : Var (fun x => T ρ s x ^ 2) ≤
      (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 :=
    near_dictator_varTs2 hρ0 hρ1 i₀ f α hs_sq_le
  -- Bound `Var((T ρ d)^2) ≤ 4 * ρ^2 * α`
  have hVarTd2 : Var (fun x => T ρ d x ^ 2) ≤ 4 * ρ ^ 2 * α :=
    near_dictator_varTd2 hρ0 hρ1 i₀ hf σ hσ hσ_eq ha_lt ha_gt
  refine ⟨hμ_le_α, hδ_ex, ?_⟩
  rw [hVar_split]
  have h2VarTd2 : 2 * ρ ^ 4 * Var (fun x => T ρ d x ^ 2) ≤ 8 * ρ ^ 6 * α := by
    calc 2 * ρ ^ 4 * Var (fun x => T ρ d x ^ 2)
        ≤ 2 * ρ ^ 4 * (4 * ρ ^ 2 * α) := mul_le_mul_of_nonneg_left hVarTd2 (by positivity)
      _ = 8 * ρ ^ 6 * α := by ring
  linarith only [hVarA_split, hVarTs2, h2VarTd2, hEB2]
