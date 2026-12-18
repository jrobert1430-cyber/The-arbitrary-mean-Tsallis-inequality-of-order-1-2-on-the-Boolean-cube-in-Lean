/-
  Milestone C6-Z3: Zone 3 Core Extension (`1/16 ≤ ρ ≤ 25/256`, `29/64 ≤ E g ≤ 1/2`)
  for Conjecture 3.9 (`SmallRhoV2Core`-matching signature `zone3_core_ext_25_256`).

  Design:
  - Standalone module; does NOT modify any existing `.lean` files.
  - Uses `Conj39SmallRhoExt.zone3_collar_empty_dispatch` (Zone 3a collar is empty for `1/16 ≤ ρ`,
    giving `|2c - 1| ≤ min (3/32) (24 * ρ^2)` uniformly).
  - Uses `SmallRhoV2Zone3.omega_second_diff_lb` directly since
    `μ^2 + ρ^2 ≤ (3/32)^2 + (25/256)^2 = 1201/65536 ≤ 1/16`.
  - Lifts `MflConj39SmallRhoExt25_256Cert.cert_zone3_bulk` (`rho ≤ 25/256`) and mirrors
    Near-Dictator, Bulk, and Dictator equality proofs for `1/16 ≤ ρ ≤ 25/256`.
-/

import Lib.Conj39SmallRhoExt
import Lib.Conj39SmallRhoExt25_256Cert

namespace Conj39SmallRhoExt25_256_Z3

open QStab SmallRhoV2HC SmallRhoV2FKN SmallRhoV2Bellman SmallRhoV2Zone2 SmallRhoV2Zone3
  SmallRhoV2Cross SmallRhoV2Moments SmallRhoV2Core Conj39SmallRhoExt MflConj39SmallRhoExt25_256Cert
  Finset

/-! ## 1. Moment Bounds Extended to `0 < ρ ≤ 25/256` -/

private lemma chi_mul_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) (x : ι → Bool) :
    chi A x * chi B x = chi (symmDiff A B) x := by
  rw [chi_eq_prod_univ, chi_eq_prod_univ, chi_eq_prod_univ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB, symmDiff_def]
  rcases sgn_eq_or (x i) with h | h <;> simp [h]

private lemma fc_mul_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (A S : Finset ι) :
    fc (fun x => g x * chi A x) S = fc g (symmDiff A S) := by
  unfold fc
  refine congrArg E (funext fun x => ?_)
  rw [mul_assoc, chi_mul_chi]

private lemma deg1Part_sq_decomp {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deg1Part f x ^ 2 =
      W1 f + ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        (2 * ∏ i ∈ A, fc f {i}) * chi A x := by
  have hexp : deg1Part f x ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) := by
    unfold deg1Part
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  have hdiag : ∀ i : Fin n,
      ∑ j : Fin n, fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
        fc f {i} ^ 2 + ∑ j ∈ Finset.univ.erase i,
          fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)))
      (Finset.mem_univ i)]
    have hsgn : sgn (x i) * sgn (x i) = 1 := by
      rcases sgn_eq_or (x i) with h | h <;> simp [h]
    rw [hsgn, mul_one, show fc f {i} * fc f {i} = fc f {i} ^ 2 by ring]
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hW1 : ∑ i : Fin n, fc f {i} ^ 2 = W1 f := rfl
  rw [hW1]
  congr 1
  have hoff :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        (2 * ∏ m ∈ A, fc f {m}) * chi A x := by
    have hterm : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
          ((∏ m ∈ ({i, j} : Finset (Fin n)), fc f {m}) * chi ({i, j} : Finset (Fin n)) x) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Finset.prod_pair hij]
      have hchi : chi ({i, j} : Finset (Fin n)) x = sgn (x i) * sgn (x j) := by
        simp [chi, Finset.prod_pair hij]
      rw [hchi]
    have hsum_ij :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) =
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            if ({i, j} : Finset (Fin n)) = A then
              (∏ m ∈ A, fc f {m}) * chi A x
            else 0 := by
      have : ∀ i : Fin n,
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ j ∈ Finset.univ.erase i,
              if ({i, j} : Finset (Fin n)) = A then
                (∏ m ∈ A, fc f {m}) * chi A x else 0) =
          ∑ j ∈ Finset.univ.erase i,
            fc f {i} * fc f {j} * (sgn (x i) * sgn (x j)) := by
        intro i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
        have heq_A : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if ({i, j} : Finset (Fin n)) = A then (∏ m ∈ A, fc f {m}) * chi A x else 0) =
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              if A = {i, j} then (∏ m ∈ ({i, j} : Finset (Fin n)), fc f {m}) * chi {i, j} x else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hAij : A = {i, j}
          · subst hAij; simp
          · simp [hAij, Ne.symm hAij]
        rw [heq_A, Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, hcard, and_self, ite_true]
        exact (hterm i j hj).symm
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            fc f {i} * fc f {j} * (sgn (x i) * sgn (x j))
          = ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ j ∈ Finset.univ.erase i,
                if ({i, j} : Finset (Fin n)) = A then
                  (∏ m ∈ A, fc f {m}) * chi A x else 0 :=
            Finset.sum_congr rfl fun i _ => (this i).symm
        _ = _ := Finset.sum_comm
    rw [hsum_ij]
    refine Finset.sum_congr rfl fun A hA => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
    have hinner :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (if ({i, j} : Finset (Fin n)) = {a, b} then
            (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
        2 * ((∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x) := by
      have hcount :
          ∀ i : Fin n,
            (∑ j ∈ Finset.univ.erase i,
              if ({i, j} : Finset (Fin n)) = {a, b} then
                (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
            if i = a then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
            else if i = b then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
            else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia
          rw [if_pos rfl]
          have hsub : ∀ j ∈ Finset.univ.erase i,
              (({i, j} : Finset (Fin n)) = {i, b}) ↔ j = b := by
            intro j hj
            have hij : j ≠ i := (Finset.mem_erase.mp hj).1
            constructor
            · intro heq
              have hmem : j ∈ ({i, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
              simpa [hij] using hmem
            · intro hjb; subst hjb; rfl
          calc ∑ j ∈ Finset.univ.erase i,
                (if ({i, j} : Finset (Fin n)) = {i, b} then _ else 0)
              = ∑ j ∈ Finset.univ.erase i,
                  (if j = b then (∏ m ∈ ({i, b} : Finset (Fin n)), fc f {m}) * chi {i, b} x else 0) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                by_cases hjb : j = b
                · have heq : ({i, j} : Finset (Fin n)) = {i, b} := (hsub j hj).mpr hjb
                  simp [hjb, heq]
                · have hne : ({i, j} : Finset (Fin n)) ≠ {i, b} := fun h => hjb ((hsub j hj).mp h)
                  simp [hjb, hne]
            _ = _ := by
                rw [Finset.sum_ite_eq']
                have hbmem : b ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
                simp [hbmem]
        · rw [if_neg hia]
          by_cases hib : i = b
          · subst hib
            rw [if_pos rfl]
            have hsub : ∀ j ∈ Finset.univ.erase i,
                (({i, j} : Finset (Fin n)) = {a, i}) ↔ j = a := by
              intro j hj
              have hij : j ≠ i := (Finset.mem_erase.mp hj).1
              constructor
              · intro heq
                have hmem : j ∈ ({a, i} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
                simpa [hij] using hmem
              · intro hja; rw [hja, Finset.pair_comm]
            calc ∑ j ∈ Finset.univ.erase i,
                  (if ({i, j} : Finset (Fin n)) = {a, i} then _ else 0)
                = ∑ j ∈ Finset.univ.erase i,
                    (if j = a then (∏ m ∈ ({a, i} : Finset (Fin n)), fc f {m}) * chi {a, i} x else 0) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  by_cases hja : j = a
                  · have heq : ({i, j} : Finset (Fin n)) = {a, i} := (hsub j hj).mpr hja
                    rw [if_pos heq, if_pos hja]
                  · have hne : ({i, j} : Finset (Fin n)) ≠ {a, i} := fun h => hja ((hsub j hj).mp h)
                    simp [hne, hja]
              _ = _ := by
                  rw [Finset.sum_ite_eq']
                  have hamem : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
                  simp [hamem]
          · rw [if_neg hib]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : ({i, j} : Finset (Fin n)) ≠ {a, b} := by
              intro heq
              have hmem : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i _
              simp [hia, hib] at hmem
            rw [if_neg hne]
      simp_rw [hcount]
      have hs1 : (∑ i : Fin n, if i = a then
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x := by
        simp
      have hs2 : (∑ i : Fin n, if i = a then (0 : ℝ) else if i = b then
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
          (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x := by
        have : ∀ i : Fin n,
            (if i = a then (0 : ℝ) else if i = b then
              (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) =
            if i = b then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0 := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [hab]
          · simp [hia]
        simp_rw [this]
        simp
      have hsplit : (∑ i : Fin n,
          if i = a then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
          else if i = b then (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x
          else 0) =
          (∑ i : Fin n, if i = a then
            (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) +
          (∑ i : Fin n, if i = a then (0 : ℝ) else if i = b then
            (∏ m ∈ ({a, b} : Finset (Fin n)), fc f {m}) * chi {a, b} x else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hsplit, hs1, hs2]
      ring
    rw [hinner]
    ring
  exact hoff

private lemma deg1Part_cube_decomp {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deg1Part f x ^ 3 =
      (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * sgn (x i)) +
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        (6 * ∏ m ∈ B, fc f {m}) * chi B x := by
  have hL13 : deg1Part f x ^ 3 = deg1Part f x ^ 2 * deg1Part f x := by ring
  rw [hL13, deg1Part_sq_decomp]
  have h1 : (W1 f + ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
      (2 * ∏ m ∈ A, fc f {m}) * chi A x) * deg1Part f x =
      W1 f * deg1Part f x +
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k : Fin n, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold deg1Part
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have hsplit_Ak :
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k : Fin n, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))) +
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    have hun : A ∪ (Finset.univ \ A) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [hun]
  rw [hsplit_Ak]
  have hdeg1_term :
      W1 f * deg1Part f x +
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
      ∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * sgn (x i) := by
    have hA_in :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
        ∑ j : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          if j ∈ A then (2 * ∏ m ∈ A, fc f {m}) * fc f {j} * (chi A x * sgn (x j)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have h_inner_A :
        ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∀ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
            ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
      intro A hA k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hAer : (A.erase k).card = 1 := by
        rw [Finset.card_erase_of_mem hk, hA]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hAer
      have hA_eq : A = insert k {i} := by
        rw [← hi, Finset.insert_erase hk]
      have hki : k ≠ i := by
        intro heq
        subst heq
        have : k ∈ A.erase k := hi ▸ Finset.mem_singleton_self k
        exact (Finset.notMem_erase k A) this
      have hprod : ∏ m ∈ A, fc f {m} = fc f {k} * fc f {i} := by
        rw [hA_eq, Finset.prod_insert (by simp [hki]), Finset.prod_singleton]
      have hchi : chi A x * sgn (x k) = sgn (x i) := by
        rw [hA_eq]
        have : chi (insert k {i}) x = sgn (x k) * sgn (x i) := by
          rw [chi, Finset.prod_insert (Finset.notMem_singleton.mpr hki), Finset.prod_singleton]
        rw [this]
        have hsgn : sgn (x k) * sgn (x k) = 1 := by
          rcases sgn_eq_or (x k) with h | h <;> simp [h]
        calc (sgn (x k) * sgn (x i)) * sgn (x k)
            = (sgn (x k) * sgn (x k)) * sgn (x i) := by ring
          _ = sgn (x i) := by rw [hsgn, one_mul]
      rw [hi, Finset.sum_singleton, hprod, hchi]
      ring
    have hsum_k :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
        ∑ i : Fin n, (2 * (W1 f - fc f {i} ^ 2)) * fc f {i} * sgn (x i) := by
      calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))
          = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ k ∈ A, ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
            refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun k hk => h_inner_A A hA k hk
        _ = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
              2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
            have hswap :
                ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  (∑ k ∈ A, ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i)) =
                  ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 := by
              intro A hA
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
              have ha_er : ({a, b} : Finset (Fin n)).erase a = {b} := by
                ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                by_cases hzb : z = b <;> simp [hzb, hab.symm]
              have hb_er : ({a, b} : Finset (Fin n)).erase b = {a} := by
                ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                by_cases hza : z = a <;> simp [hza, hab]
              rw [Finset.sum_pair hab, ha_er, hb_er, Finset.sum_singleton, Finset.sum_singleton]
              have hrhs :
                  ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    (if ({i, k} : Finset (Fin n)) = {a, b} then
                      2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0) =
                  2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) +
                    2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) := by
                have h_i : ∀ i : Fin n,
                    (∑ k ∈ Finset.univ.erase i,
                      if ({i, k} : Finset (Fin n)) = {a, b} then
                        2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0) =
                    if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a)
                    else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b)
                    else 0 := by
                  intro i
                  by_cases hia : i = a
                  · subst hia; rw [if_pos rfl]
                    calc ∑ k ∈ Finset.univ.erase i,
                          (if ({i, k} : Finset (Fin n)) = {i, b} then _ else 0)
                        = ∑ k ∈ Finset.univ.erase i,
                            (if k = b then 2 * fc f {b} ^ 2 * fc f {i} * sgn (x i) else 0) := by
                          refine Finset.sum_congr rfl fun k hk => ?_
                          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                          by_cases hkb : k = b
                          · subst hkb; simp
                          · have hne : ({i, k} : Finset (Fin n)) ≠ {i, b} := by
                              intro heq
                              have : k ∈ ({i, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
                              simp [hki, hkb] at this
                            simp [hkb, hne]
                      _ = _ := by
                          rw [Finset.sum_ite_eq']
                          simp [Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩]
                  · rw [if_neg hia]
                    by_cases hib : i = b
                    · subst hib; rw [if_pos rfl]
                      calc ∑ k ∈ Finset.univ.erase i,
                            (if ({i, k} : Finset (Fin n)) = {a, i} then _ else 0)
                          = ∑ k ∈ Finset.univ.erase i,
                              (if k = a then 2 * fc f {a} ^ 2 * fc f {i} * sgn (x i) else 0) := by
                            refine Finset.sum_congr rfl fun k hk => ?_
                            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                            by_cases hka : k = a
                            · subst hka; simp [Finset.pair_comm]
                            · have hne : ({i, k} : Finset (Fin n)) ≠ {a, i} := by
                                intro heq
                                have : k ∈ ({a, i} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
                                simp [hki, hka] at this
                              simp [hka, hne]
                        _ = _ := by
                            rw [Finset.sum_ite_eq']
                            simp [Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩]
                    · rw [if_neg hib]
                      refine Finset.sum_eq_zero fun k _ => ?_
                      have hne : ({i, k} : Finset (Fin n)) ≠ {a, b} := by
                        intro heq
                        have : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i _
                        simp [hia, hib] at this
                      rw [if_neg hne]
                simp_rw [h_i]
                have ha_b : (∑ i : Fin n,
                    if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a)
                    else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) =
                    (∑ i : Fin n, if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) else 0) +
                    (∑ i : Fin n, if i = a then 0 else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  split_ifs <;> ring
                rw [ha_b]
                have hsum_a : (∑ i : Fin n, if i = a then 2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) else 0) =
                    2 * fc f {b} ^ 2 * fc f {a} * sgn (x a) := by simp
                have hsum_b : (∑ i : Fin n, if i = a then 0 else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) =
                    2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) := by
                  have hsub : ∀ i : Fin n,
                      (if i = a then (0 : ℝ) else if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0) =
                      if i = b then 2 * fc f {a} ^ 2 * fc f {b} * sgn (x b) else 0 := by
                    intro i
                    by_cases hia : i = a
                    · subst hia; simp [hab]
                    · simp [hia]
                  simp_rw [hsub]; simp
                rw [hsum_a, hsum_b]; ring
              rw [hrhs]
            calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  ∑ k ∈ A, ∑ i ∈ A.erase k, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i)
                = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                    ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                      if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 :=
                  Finset.sum_congr rfl hswap
              _ = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                      if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
                    2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
                  have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
                  have heq_ite : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                      if ({i, k} : Finset (Fin n)) = A then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0) =
                      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                        if A = {i, k} then 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i) else 0 := by
                    refine Finset.sum_congr rfl fun A _ => ?_
                    by_cases hAik : A = {i, k}
                    · simp [hAik]
                    · simp [hAik, Ne.symm hAik]
                  rw [heq_ite, Finset.sum_ite_eq']
                  simp [Finset.card_pair hki]
        _ = ∑ i : Fin n, (2 * (W1 f - fc f {i} ^ 2)) * fc f {i} * sgn (x i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsum_er : ∑ k ∈ Finset.univ.erase i, fc f {k} ^ 2 = W1 f - fc f {i} ^ 2 := by
              unfold W1
              have := Finset.add_sum_erase Finset.univ (fun k => fc f {k} ^ 2) (Finset.mem_univ i)
              linarith
            calc ∑ k ∈ Finset.univ.erase i, 2 * fc f {k} ^ 2 * fc f {i} * sgn (x i)
                = (2 * ∑ k ∈ Finset.univ.erase i, fc f {k} ^ 2) * fc f {i} * sgn (x i) := by
                  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              _ = (2 * (W1 f - fc f {i} ^ 2)) * fc f {i} * sgn (x i) := by rw [hsum_er]
    rw [hsum_k]
    unfold deg1Part
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdeg3_term :
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        (6 * ∏ m ∈ B, fc f {m}) * chi B x := by
    have hterm_B : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        ∀ k ∈ Finset.univ \ A,
          (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
            (2 * ∏ m ∈ insert k A, fc f {m}) * chi (insert k A) x := by
      intro A _ k hk
      have hkA : k ∉ A := (Finset.mem_sdiff.mp hk).2
      rw [Finset.prod_insert hkA]
      have hchi : chi (insert k A) x = sgn (x k) * chi A x := by
        simp [chi, Finset.prod_insert hkA]
      rw [hchi]; ring
    have hsum_ins :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ Finset.univ \ A,
              if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
      have hsub : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            ∑ k ∈ Finset.univ \ A,
              if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
          ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k)) := by
        intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkA : k ∉ A := (Finset.mem_sdiff.mp hk).2
        have hcard : (insert k A).card = 3 := by rw [Finset.card_insert_of_notMem hkA, hA]
        have heq_ite : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              if B = insert k A then (2 * ∏ m ∈ insert k A, fc f {m}) * chi (insert k A) x else 0 := by
          refine Finset.sum_congr rfl fun B _ => ?_
          by_cases hB : B = insert k A
          · subst hB; simp
          · simp [hB, Ne.symm hB]
        rw [heq_ite, Finset.sum_ite_eq']
        simp only [Finset.mem_filter, Finset.mem_univ, hcard, and_self, ite_true]
        exact (hterm_B A (by simpa using hA) k hk).symm
      calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ Finset.univ \ A, (2 * ∏ m ∈ A, fc f {m}) * fc f {k} * (chi A x * sgn (x k))
          = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
                ∑ k ∈ Finset.univ \ A,
                  if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 :=
            Finset.sum_congr rfl fun A hA => (hsub A hA).symm
        _ = _ := Finset.sum_comm
    rw [hsum_ins]
    refine Finset.sum_congr rfl fun B hB => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    have hcount :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ∑ k ∈ Finset.univ \ A,
            (if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
        ∑ k ∈ B, (2 * ∏ m ∈ B, fc f {m}) * chi B x := by
      have hswap :
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ∑ k ∈ Finset.univ \ A,
              if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
          ∑ k : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if k ∉ A ∧ insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
        calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              ∑ k ∈ Finset.univ \ A,
                (if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0)
            = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                ∑ k : Fin n,
                  if k ∉ A ∧ insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [← Finset.sum_filter]
              have hf1 : (Finset.univ \ A).filter (fun k => insert k A = B) =
                  Finset.univ.filter (fun k => k ∉ A ∧ insert k A = B) := by
                ext k; simp [and_comm]
              rw [Finset.sum_filter]
              have hf2 :
                  (∑ k ∈ Finset.univ \ A,
                    if insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
                  ∑ k ∈ (Finset.univ \ A).filter (fun k => insert k A = B),
                    (2 * ∏ m ∈ B, fc f {m}) * chi B x := by
                rw [Finset.sum_filter]
              rw [hf2, hf1, Finset.sum_filter]
          _ = _ := Finset.sum_comm
      rw [hswap]
      have h_each : ∀ k : Fin n,
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if k ∉ A ∧ insert k A = B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) =
          if k ∈ B then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0 := by
        intro k
        by_cases hkB : k ∈ B
        · rw [if_pos hkB]
          have huniq : ∀ A : Finset (Fin n),
              (k ∉ A ∧ insert k A = B) ↔ A = B.erase k := by
            intro A
            constructor
            · rintro ⟨hkA, rfl⟩
              exact (Finset.erase_insert hkA).symm
            · rintro rfl
              exact ⟨Finset.notMem_erase k B, Finset.insert_erase hkB⟩
          have hcard_er : (B.erase k).card = 2 := by
            rw [Finset.card_erase_of_mem hkB, hB]
          calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                (if k ∉ A ∧ insert k A = B then _ else 0)
              = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  (if A = B.erase k then (2 * ∏ m ∈ B, fc f {m}) * chi B x else 0) := by
                refine Finset.sum_congr rfl fun A _ => ?_
                by_cases hAe : A = B.erase k
                · have hkA : k ∉ A ∧ insert k A = B := (huniq A).mpr hAe
                  rw [if_pos hkA, if_pos hAe]
                · have hne : ¬ (k ∉ A ∧ insert k A = B) := fun h => hAe ((huniq A).mp h)
                  rw [if_neg hne, if_neg hAe]
            _ = _ := by
                rw [Finset.sum_ite_eq']
                simp [hcard_er]
        · rw [if_neg hkB]
          refine Finset.sum_eq_zero fun A _ => ?_
          have hne : ¬ (k ∉ A ∧ insert k A = B) := by
            rintro ⟨_, heq⟩
            exact hkB (heq ▸ Finset.mem_insert_self k A)
          rw [if_neg hne]
      simp_rw [h_each, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    rw [hcount, Finset.sum_const, hB, nsmul_eq_mul]
    push_cast
    ring
  rw [← add_assoc, hdeg1_term, hdeg3_term]

private lemma sum_prod_card3_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    6 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3), ∏ m ∈ S, w m ≤
      (∑ i : Fin n, w i) ^ 3 := by
  have hsum3 : (∑ i : Fin n, w i) ^ 3 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, w i * w j * w k := by
    simp only [pow_three, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hsum3]
  have hsub :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        (6 * ∏ m ∈ S, w m) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then w i * w j * w k else 0 := by
    refine Finset.sum_le_sum fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
    have hprod : ∏ m ∈ ({a, b, c} : Finset (Fin n)), w m = w a * w b * w c := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
      ring
    -- Sum over all (i,j,k) is >= the 6 explicit permutations of (a,b,c)
    let T : Finset (Fin n × Fin n × Fin n) :=
      Finset.univ.filter (fun p =>
        ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {a, b, c} ∧
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)
    let perms : Finset (Fin n × Fin n × Fin n) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hperms_sub : perms ⊆ T := by
      intro p hp
      simp only [perms, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, hab, hac, hbc⟩
      · exact ⟨by ext z; simp; tauto, hac, hab, hbc.symm⟩
      · exact ⟨by ext z; simp; tauto, hab.symm, hbc, hac⟩
      · exact ⟨by ext z; simp; tauto, hbc, hab.symm, hac.symm⟩
      · exact ⟨by ext z; simp; tauto, hac.symm, hbc.symm, hab⟩
      · exact ⟨by ext z; simp; tauto, hbc.symm, hac.symm, hab.symm⟩
    have hperms_card : perms.card = 6 := by
      dsimp [perms]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    have hsum_perms : ∑ p ∈ perms, w p.1 * w p.2.1 * w p.2.2 = 6 * (w a * w b * w c) := by
      dsimp [perms]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
          Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] <;>
        simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm] <;> ring
    have hle_T : ∑ p ∈ perms, w p.1 * w p.2.1 * w p.2.2 ≤ ∑ p ∈ T, w p.1 * w p.2.1 * w p.2.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hperms_sub fun p _ _ =>
        mul_nonneg (mul_nonneg (hw p.1) (hw p.2.1)) (hw p.2.2)
    have hT_eq : ∑ p ∈ T, w p.1 * w p.2.1 * w p.2.2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if ({i, j, k} : Finset (Fin n)) = {a, b, c} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
            w i * w j * w k else 0 := by
      dsimp [T]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    linarith [hprod, hsum_perms, hle_T, hT_eq]
  have hswap :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
            w i * w j * w k else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, w i * w j * w k := by
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
              w i * w j * w k else 0)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
              (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
                w i * w j * w k else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, w i * w j * w k := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_
          by_cases hdist : i ≠ j ∧ i ≠ k ∧ j ≠ k
          · have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1]),
                  Finset.card_pair hdist.2.2]
            have heq : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
                if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
                  w i * w j * w k else 0) =
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
                  if S = {i, j, k} then w i * w j * w k else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hS : S = {i, j, k}
              · simp [hS, hdist]
              · simp [hS, Ne.symm hS]
            rw [heq, Finset.sum_ite_eq']
            simp [hcard]
          · have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
                (if ({i, j, k} : Finset (Fin n)) = S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
                  w i * w j * w k else 0) = 0 := by
              refine Finset.sum_eq_zero fun S _ => ?_
              simp [hdist]
            rw [h0]
            exact mul_nonneg (mul_nonneg (hw i) (hw j)) (hw k)
  rw [Finset.mul_sum]
  exact le_trans hsub hswap

private lemma sum_prod_card5_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    120 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5), ∏ m ∈ S, w m ≤
      (∑ i : Fin n, w i) ^ 5 := by
  -- Use `Finset.univ.filter (card = 5)` via choosing a 5-element ordered tuple
  -- Notice `S.card = 5` implies `120 * ∏ m ∈ S, w m ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, ...`
  have h120_S : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
      120 * ∏ m ∈ S, w m =
        ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hprod_eq : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        ∀ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
        ∀ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
          w i₁ * w i₂ * w i₃ * w i₄ * w i₅ = ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2 i₃ h3 i₄ h4 i₅ h5
      have h5' := h5
      have hS5 : ((((S.erase i₁).erase i₂).erase i₃).erase i₄).card = 1 := by
        rw [Finset.card_erase_of_mem h4, Finset.card_erase_of_mem h3,
            Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      have hS5_eq : (((S.erase i₁).erase i₂).erase i₃).erase i₄ = {i₅} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hS5
        rw [hz] at h5'
        rw [Finset.mem_singleton] at h5'
        rw [hz, h5']
      have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp h2).1.symm
      have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp h3).2).1.symm
      have h23 : i₂ ≠ i₃ := (Finset.mem_erase.mp h3).1.symm
      have h14 : i₁ ≠ i₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h4).2).2).1.symm
      have h24 : i₂ ≠ i₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp h4).2).1.symm
      have h34 : i₃ ≠ i₄ := (Finset.mem_erase.mp h4).1.symm
      have h15 : i₁ ≠ i₅ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2).2).1.symm
      have h25 : i₂ ≠ i₅ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2).1.symm
      have h35 : i₃ ≠ i₅ := (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).1.symm
      have h45 : i₄ ≠ i₅ := (Finset.mem_erase.mp h5).1.symm
      have hS_ins : S = insert i₁ (insert i₂ (insert i₃ (insert i₄ {i₅}))) := by
        rw [← hS5_eq, Finset.insert_erase h4, Finset.insert_erase h3,
            Finset.insert_erase h2, Finset.insert_erase h1]
      conv_rhs => rw [hS_ins]
      rw [Finset.prod_insert (by simp [h12, h13, h14, h15]),
          Finset.prod_insert (by simp [h23, h24, h25]),
          Finset.prod_insert (by simp [h34, h35]),
          Finset.prod_insert (by simp [h45]),
          Finset.prod_singleton]
      ring
    have hstep5 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        ∀ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
        (∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
          w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2 i₃ h3 i₄ h4
      have hcard5 : ((((S.erase i₁).erase i₂).erase i₃).erase i₄).card = 1 := by
        rw [Finset.card_erase_of_mem h4, Finset.card_erase_of_mem h3,
            Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      calc ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, w i₁ * w i₂ * w i₃ * w i₄ * w i₅
          = ∑ _i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, ∏ m ∈ S, w m :=
            Finset.sum_congr rfl fun i₅ h5 => hprod_eq i₁ h1 i₂ h2 i₃ h3 i₄ h4 i₅ h5
        _ = ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard5, one_nsmul]
    have hstep4 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        (∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
          ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = 2 * ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2 i₃ h3
      have hcard4 : (((S.erase i₁).erase i₂).erase i₃).card = 2 := by
        rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      calc ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃, _
          = ∑ _i₄ ∈ ((S.erase i₁).erase i₂).erase i₃, ∏ m ∈ S, w m :=
            Finset.sum_congr rfl fun i₄ h4 => hstep5 i₁ h1 i₂ h2 i₃ h3 i₄ h4
        _ = 2 * ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num
    have hstep3 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁,
        (∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = 6 * ∏ m ∈ S, w m := by
      intro i₁ h1 i₂ h2
      have hcard3 : ((S.erase i₁).erase i₂).card = 3 := by
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS]
      calc ∑ i₃ ∈ (S.erase i₁).erase i₂, _
          = ∑ _i₃ ∈ (S.erase i₁).erase i₂, (2 * ∏ m ∈ S, w m) :=
            Finset.sum_congr rfl fun i₃ h3 => hstep4 i₁ h1 i₂ h2 i₃ h3
        _ = 6 * ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard3, nsmul_eq_mul]; ring
    have hstep2 : ∀ i₁ ∈ S,
        (∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄,
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅) = 24 * ∏ m ∈ S, w m := by
      intro i₁ h1
      have hcard2 : (S.erase i₁).card = 4 := by rw [Finset.card_erase_of_mem h1, hS]
      calc ∑ i₂ ∈ S.erase i₁, _
          = ∑ _i₂ ∈ S.erase i₁, (6 * ∏ m ∈ S, w m) :=
            Finset.sum_congr rfl fun i₂ h2 => hstep3 i₁ h1 i₂ h2
        _ = 24 * ∏ m ∈ S, w m := by rw [Finset.sum_const, hcard2, nsmul_eq_mul]; ring
    calc 120 * ∏ m ∈ S, w m
        = 5 * (24 * ∏ m ∈ S, w m) := by ring
      _ = ∑ _i₁ ∈ S, (24 * ∏ m ∈ S, w m) := by rw [Finset.sum_const, hS, nsmul_eq_mul]; norm_num
      _ = ∑ i₁ ∈ S, _ := Finset.sum_congr rfl fun i₁ h1 => (hstep2 i₁ h1).symm
  rw [Finset.mul_sum]
  have hsum_rewrite :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5), 120 * ∏ m ∈ S, w m ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
          if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 := by
    refine Finset.sum_le_sum fun S hS => ?_
    rw [h120_S S hS]
    -- Each tuple in the nested erase belongs to `Finset.univ` and has `{i₁,i₂,i₃,i₄,i₅} = S`
    have hS5 := (Finset.mem_filter.mp hS).2
    have hle1 : ∀ i₁ ∈ S, ∀ i₂ ∈ S.erase i₁, ∀ i₃ ∈ (S.erase i₁).erase i₂,
        ∀ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
        (∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, w i₁ * w i₂ * w i₃ * w i₄ * w i₅) ≤
        ∑ i₅ : Fin n,
          if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 := by
      intro i₁ h1 i₂ h2 i₃ h3 i₄ h4
      have hcard5 : ((((S.erase i₁).erase i₂).erase i₃).erase i₄).card = 1 := by
        rw [Finset.card_erase_of_mem h4, Finset.card_erase_of_mem h3,
            Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, hS5]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard5
      have hz_mem : z ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄ := hz ▸ Finset.mem_singleton_self z
      have hS_ins : S = insert i₁ (insert i₂ (insert i₃ (insert i₄ {z}))) := by
        rw [← hz, Finset.insert_erase h4, Finset.insert_erase h3, Finset.insert_erase h2, Finset.insert_erase h1]
      have heq_set : ({i₁, i₂, i₃, i₄, z} : Finset (Fin n)) = S := hS_ins.symm
      rw [hz, Finset.sum_singleton]
      exact Finset.single_le_sum (f := fun i₅ =>
        if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0)
        (fun i₅ _ => by split_ifs <;> positivity [hw i₁, hw i₂, hw i₃, hw i₄, hw i₅])
        (Finset.mem_univ z) |>.trans_eq' (by simp [heq_set])
    have hif_nn : ∀ a b c d e : Fin n,
        0 ≤ if ({a, b, c, d, e} : Finset (Fin n)) = S then w a * w b * w c * w d * w e else 0 :=
      fun a b c d e => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c)) (hw d)) (hw e)
        · exact le_rfl
    calc ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
          ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃,
            ∑ i₅ ∈ (((S.erase i₁).erase i₂).erase i₃).erase i₄, w i₁ * w i₂ * w i₃ * w i₄ * w i₅
        ≤ ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
            ∑ i₄ ∈ ((S.erase i₁).erase i₂).erase i₃, ∑ i₅ : Fin n,
              if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ h1 => Finset.sum_le_sum fun i₂ h2 =>
            Finset.sum_le_sum fun i₃ h3 => Finset.sum_le_sum fun i₄ h4 => hle1 i₁ h1 i₂ h2 i₃ h3 i₄ h4
      _ ≤ ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ ∈ (S.erase i₁).erase i₂,
            ∑ i₄ : Fin n, ∑ i₅ : Fin n,
              if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ =>
            Finset.sum_le_sum fun i₃ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
      _ ≤ ∑ i₁ ∈ S, ∑ i₂ ∈ S.erase i₁, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
      _ ≤ ∑ i₁ ∈ S, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum fun i₁ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
      _ ≤ ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hif_nn _ _ _ _ _)
  have hswap :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
          (if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) ≤
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
        w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            (if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
              w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0)
        = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
              (if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
                w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₃ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₄ _ => Finset.sum_comm
      _ ≤ ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
            w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
          refine Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ =>
            Finset.sum_le_sum fun i₃ _ => Finset.sum_le_sum fun i₄ _ => Finset.sum_le_sum fun i₅ _ => ?_
          by_cases hc : ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)).card = 5
          · have heq : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
                if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
                  w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) =
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
                  if S = {i₁, i₂, i₃, i₄, i₅} then w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hS : S = {i₁, i₂, i₃, i₄, i₅}
              · simp [hS]
              · simp [hS, Ne.symm hS]
            rw [heq, Finset.sum_ite_eq']
            simp [hc]
          · have h0 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
                if ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) = S then
                  w i₁ * w i₂ * w i₃ * w i₄ * w i₅ else 0) = 0 := by
              refine Finset.sum_eq_zero fun S hS => ?_
              have hS5 := (Finset.mem_filter.mp hS).2
              have hne : ({i₁, i₂, i₃, i₄, i₅} : Finset (Fin n)) ≠ S := fun h => hc (h ▸ hS5)
              rw [if_neg hne]
            rw [h0]
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw i₁) (hw i₂)) (hw i₃)) (hw i₄)) (hw i₅)
  have hsum5 : (∑ i : Fin n, w i) ^ 5 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, ∑ i₅ : Fin n,
        w i₁ * w i₂ * w i₃ * w i₄ * w i₅ := by
    simp only [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, pow_two, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
        Finset.sum_congr rfl fun i₅ _ => by ring
  rw [hsum5]
  exact le_trans hsum_rewrite hswap

private lemma deg1Part_pow5_fc_support {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∀ S : Finset (Fin n), S.card ≠ 1 → S.card ≠ 3 → S.card ≠ 5 →
      fc (fun x => deg1Part f x ^ 5) S = 0) ∧
    (∀ S : Finset (Fin n), S.card = 3 →
      |fc (fun x => deg1Part f x ^ 5) S| ≤ 60 * W1 f * |∏ m ∈ S, fc f {m}|) ∧
    (∀ S : Finset (Fin n), S.card = 5 →
      |fc (fun x => deg1Part f x ^ 5) S| ≤ 120 * |∏ m ∈ S, fc f {m}|) := by
  -- Use `L1^5 = L1^3 * L1^2 = (D1 + D3) * (W + Q2)`
  let D1 : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x
  let D3 : (Fin n → Bool) → ℝ := fun x =>
    ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3), (6 * ∏ m ∈ B, fc f {m}) * chi B x
  let Q2 : (Fin n → Bool) → ℝ := fun x =>
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2), (2 * ∏ m ∈ A, fc f {m}) * chi A x
  have hL15 : (fun x => deg1Part f x ^ 5) =
      fun x => W1 f * D1 x + W1 f * D3 x + D1 x * Q2 x + D3 x * Q2 x := by
    funext x
    have hL13 : deg1Part f x ^ 3 = D1 x + D3 x := by
      dsimp [D1, D3]
      rw [deg1Part_cube_decomp f x]
      simp_rw [chi_singleton]
    have hL12 : deg1Part f x ^ 2 = W1 f + Q2 x := by
      dsimp [Q2]
      exact deg1Part_sq_decomp f x
    calc deg1Part f x ^ 5 = deg1Part f x ^ 3 * deg1Part f x ^ 2 := by ring
      _ = (D1 x + D3 x) * (W1 f + Q2 x) := by rw [hL13, hL12]
      _ = W1 f * D1 x + W1 f * D3 x + D1 x * Q2 x + D3 x * Q2 x := by ring
  have hfc_WD1 : ∀ S : Finset (Fin n), S.card ≠ 1 → fc (fun x => W1 f * D1 x) S = 0 := by
    intro S hS1
    unfold fc; dsimp [D1]
    simp_rw [Finset.mul_sum, Finset.sum_mul, E_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : E (fun x => chi {i} x * chi S x) = 0 := by
      rw [E_chi_mul_chi]; simp [show ({i} : Finset (Fin n)) ≠ S from fun h => hS1 (h ▸ Finset.card_singleton i)]
    have hmul : E (fun x => W1 f * ((3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x) * chi S x) =
        W1 f * ((3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i}) * E (fun x => chi {i} x * chi S x) := by
      rw [← E_smul]
      congr 1; funext x; ring
    rw [hmul, h0, mul_zero]
  have hfc_WD3 : ∀ S : Finset (Fin n),
      fc (fun x => W1 f * D3 x) S = if S.card = 3 then 6 * W1 f * ∏ m ∈ S, fc f {m} else 0 := by
    intro S
    change E (fun x => (W1 f * D3 x) * chi S x) = _
    dsimp [D3]
    have hsum : E (fun x => W1 f * (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        (6 * ∏ m ∈ B, fc f {m}) * chi B x) * chi S x) =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          W1 f * (6 * ∏ m ∈ B, fc f {m}) * E (fun x => chi B x * chi S x) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, E_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← E_smul]
      congr 1; funext x; ring
    rw [hsum]
    by_cases h3 : S.card = 3
    · rw [if_pos h3]
      have heq : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          W1 f * (6 * ∏ m ∈ B, fc f {m}) * E (fun x => chi B x * chi S x)) =
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            if B = S then 6 * W1 f * ∏ m ∈ S, fc f {m} else 0 := by
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [E_chi_mul_chi]
        by_cases hBS : B = S
        · subst hBS; simp; ring
        · rw [if_neg hBS, mul_zero, if_neg hBS]
      rw [heq, Finset.sum_ite_eq']
      simp [h3]
    · rw [if_neg h3]
      refine Finset.sum_eq_zero fun B hB => ?_
      have hB3 := (Finset.mem_filter.mp hB).2
      have hne : B ≠ S := fun h => h3 (h ▸ hB3)
      rw [E_chi_mul_chi, if_neg hne, mul_zero]
  have hsymm_card : ∀ (A B : Finset (Fin n)),
      (symmDiff A B).card = A.card + B.card - 2 * (A ∩ B).card := by
    intro A B
    have := Finset.card_sdiff_add_card_inter A B
    have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := symmDiff_def A B
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    omega
  have hfc_D1Q2 : ∀ S : Finset (Fin n),
      fc (fun x => D1 x * Q2 x) S =
        ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          if symmDiff {i} A = S then
            (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
    intro S
    change E (fun x => (D1 x * Q2 x) * chi S x) = _
    dsimp [D1, Q2]
    have hexp : (fun x => (∑ i : Fin n, (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * chi {i} x) *
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (2 * ∏ m ∈ A, fc f {m}) * chi A x) * chi S x) =
        fun x => ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          ((3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m})) *
            (chi (symmDiff {i} A) x * chi S x) := by
      funext x
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← chi_mul_chi]
      ring
    rw [hexp, E_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [E_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [E_smul, E_chi_mul_chi]
    by_cases hEq : symmDiff {i} A = S
    · rw [if_pos hEq, if_pos hEq, mul_one]
    · rw [if_neg hEq, if_neg hEq, mul_zero]
  have hfc_D3Q2 : ∀ S : Finset (Fin n),
      fc (fun x => D3 x * Q2 x) S =
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if symmDiff B A = S then
              (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
    intro S
    change E (fun x => (D3 x * Q2 x) * chi S x) = _
    dsimp [D3, Q2]
    have hexp : (fun x => (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          (6 * ∏ m ∈ B, fc f {m}) * chi B x) *
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (2 * ∏ m ∈ A, fc f {m}) * chi A x) * chi S x) =
        fun x => ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            ((6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m})) *
              (chi (symmDiff B A) x * chi S x) := by
      funext x
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← chi_mul_chi]
      ring
    rw [hexp, E_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [E_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [E_smul, E_chi_mul_chi]
    by_cases hEq : symmDiff B A = S
    · rw [if_pos hEq, if_pos hEq, mul_one]
    · rw [if_neg hEq, if_neg hEq, mul_zero]
  have hfc_all : ∀ S : Finset (Fin n),
      fc (fun x => deg1Part f x ^ 5) S =
        fc (fun x => W1 f * D1 x) S + fc (fun x => W1 f * D3 x) S +
          fc (fun x => D1 x * Q2 x) S + fc (fun x => D3 x * Q2 x) S := by
    intro S
    rw [hL15]
    simp only [fc, add_mul, E_add]
  refine ⟨?_, ?_, ?_⟩
  · intro S hS1 hS3 hS5
    rw [hfc_all S, hfc_WD1 S hS1, hfc_WD3 S, if_neg hS3, hfc_D1Q2 S, hfc_D3Q2 S]
    have hd1q2 : ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
        (if symmDiff {i} A = S then
          (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun A hA => ?_
      have hA2 := (Finset.mem_filter.mp hA).2
      have hne : symmDiff {i} A ≠ S := by
        intro heq
        have hc := hsymm_card {i} A
        rw [heq, Finset.card_singleton, hA2] at hc
        have hinter : ({i} ∩ A).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton i)
        omega
      rw [if_neg hne]
    have hd3q2 : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (if symmDiff B A = S then
            (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun A hA => ?_
      have hB3 := (Finset.mem_filter.mp hB).2
      have hA2 := (Finset.mem_filter.mp hA).2
      have hne : symmDiff B A ≠ S := by
        intro heq
        have hc := hsymm_card B A
        rw [heq, hB3, hA2] at hc
        have hinter : (B ∩ A).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hA2
        omega
      rw [if_neg hne]
    rw [hd1q2, hd3q2]; ring
  · intro S hS3
    rw [hfc_all S, hfc_WD1 S (by omega), hfc_WD3 S, if_pos hS3, hfc_D1Q2 S, hfc_D3Q2 S, zero_add]
    have hd1q2 :
        ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (if symmDiff {i} A = S then
            (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) =
        ∑ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
      have h1 : ∀ i : Fin n,
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if symmDiff {i} A = S then
              (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          if i ∈ S then 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} else 0 := by
        intro i
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]
          have huniq : ∀ A : Finset (Fin n), A.card = 2 →
              (symmDiff {i} A = S ↔ A = S.erase i) := by
            intro A hA2
            constructor
            · intro heq
              have hcard := hsymm_card {i} A
              rw [heq, hS3, Finset.card_singleton, hA2] at hcard
              have hinter0 : ({i} ∩ A).card = 0 := by
                have := (Finset.card_le_card (@Finset.inter_subset_left _ _ {i} A)).trans_eq (Finset.card_singleton i)
                omega
              have hiA : i ∉ A := by
                intro hmem
                have : i ∈ {i} ∩ A := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hmem⟩
                rw [Finset.card_eq_zero.mp hinter0] at this
                exact absurd this (Finset.notMem_empty i)
              have hS_ins : S = insert i A := by
                rw [← heq, symmDiff_def]
                ext z
                simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
                by_cases hzi : z = i <;> simp [hzi, hiA]
              rw [hS_ins, Finset.erase_insert hiA]
            · rintro rfl
              rw [symmDiff_def]
              ext z
              simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
              by_cases hzi : z = i <;> simp [hzi, hiS]
          have hcard_er : (S.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiS, hS3]
          have hprod_er : fc f {i} * ∏ m ∈ S.erase i, fc f {m} = ∏ m ∈ S, fc f {m} := by
            conv_rhs => rw [← Finset.insert_erase hiS, Finset.prod_insert (Finset.notMem_erase i S)]
          calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                (if symmDiff {i} A = S then _ else 0)
              = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  if A = S.erase i then 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} else 0 := by
                refine Finset.sum_congr rfl fun A hA => ?_
                have hA2 := (Finset.mem_filter.mp hA).2
                by_cases hAe : A = S.erase i
                · have heq := (huniq A hA2).mpr hAe
                  rw [if_pos heq, if_pos hAe, hAe]
                  calc (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ S.erase i, fc f {m})
                      = 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * (fc f {i} * ∏ m ∈ S.erase i, fc f {m}) := by ring
                    _ = 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by rw [hprod_er]
                · have hne : symmDiff {i} A ≠ S := fun h => hAe ((huniq A hA2).mp h)
                  rw [if_neg hne, if_neg hAe]
            _ = _ := by rw [Finset.sum_ite_eq']; simp [hcard_er]
        · rw [if_neg hiS]
          refine Finset.sum_eq_zero fun A hA => ?_
          have hA2 := (Finset.mem_filter.mp hA).2
          have hne : symmDiff {i} A ≠ S := by
            intro heq
            have hc := hsymm_card {i} A
            rw [heq, hS3, Finset.card_singleton, hA2] at hc
            have hinter : ({i} ∩ A).card = 0 := by
              have := (Finset.card_le_card (@Finset.inter_subset_left _ _ {i} A)).trans_eq (Finset.card_singleton i)
              omega
            have hiA : i ∉ A := fun hmem => by
              have : i ∈ {i} ∩ A := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hmem⟩
              rw [Finset.card_eq_zero.mp hinter] at this
              exact absurd this (Finset.notMem_empty i)
            have him : i ∈ symmDiff {i} A := by simp [symmDiff_def, hiA]
            exact hiS (heq ▸ him)
          rw [if_neg hne]
      simp_rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    have hd3q2 :
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
        ∑ u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} := by
      -- `symmDiff B A = S` with `|B|=3, |A|=2, |S|=3` iff `|B ∩ A|=1`: `u ∈ S, d ∉ S, B = insert d (S.erase u), A = {u, d}`
      have hchar : ∀ B : Finset (Fin n), B.card = 3 → ∀ A : Finset (Fin n), A.card = 2 →
          symmDiff B A = S →
          ∃ u ∈ S, ∃ d ∈ Finset.univ \ S, B = insert d (S.erase u) ∧ A = {u, d} := by
        intro B hB3 A hA2 heq
        have hc := hsymm_card B A
        rw [heq, hS3, hB3, hA2] at hc
        have hBA1 : (B ∩ A).card = 1 := by omega
        obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hBA1
        have hdBA : d ∈ B ∩ A := hd_eq ▸ Finset.mem_singleton_self d
        have hdB : d ∈ B := (Finset.mem_inter.mp hdBA).1
        have hdA : d ∈ A := (Finset.mem_inter.mp hdBA).2
        have hdS : d ∉ S := by
          rw [← heq, symmDiff_def]
          simp [hdB, hdA]
        have hAer : (A.erase d).card = 1 := by rw [Finset.card_erase_of_mem hdA, hA2]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hAer
        have huA : u ∈ A := Finset.erase_subset d A (hu_eq ▸ Finset.mem_singleton_self u)
        have hud : u ≠ d := by
          have := hu_eq ▸ Finset.mem_singleton_self u
          exact (Finset.mem_erase.mp this).1
        have huB : u ∉ B := by
          intro huB
          have : u ∈ B ∩ A := Finset.mem_inter.mpr ⟨huB, huA⟩
          rw [hd_eq, Finset.mem_singleton] at this
          exact hud this
        have huS : u ∈ S := by
          rw [← heq, symmDiff_def]
          simp [huA, huB]
        have hA_eq : A = {u, d} := by
          conv_lhs => rw [← Finset.insert_erase hdA, hu_eq]
          exact Finset.pair_comm d u
        have hB_eq : B = insert d (S.erase u) := by
          have hsub : insert d (S.erase u) ⊆ B := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_erase] at hz
            rcases hz with rfl | ⟨hzu, hzS⟩
            · exact hdB
            · rw [← heq, symmDiff_def] at hzS
              rcases Finset.mem_union.mp hzS with hzBA | hzAB
              · exact (Finset.mem_sdiff.mp hzBA).1
              · have hzA := (Finset.mem_sdiff.mp hzAB).1
                rw [hA_eq] at hzA
                simp [hzu] at hzA
                subst hzA
                exfalso
                exact (Finset.mem_sdiff.mp hzAB).2 hdB
          have hcard_eq : (insert d (S.erase u)).card = B.card := by
            have hd_not_er : d ∉ S.erase u := fun h => hdS (Finset.erase_subset u S h)
            rw [Finset.card_insert_of_notMem hd_not_er, Finset.card_erase_of_mem huS, hS3, hB3]
          exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
        exact ⟨u, huS, d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hdS⟩, hB_eq, hA_eq⟩
      have hterm_val : ∀ u ∈ S, ∀ d ∈ Finset.univ \ S,
          (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m}) =
            12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} := by
        intro u hu d hd
        have hdS : d ∉ S := (Finset.mem_sdiff.mp hd).2
        have hd_er : d ∉ S.erase u := fun h => hdS (Finset.erase_subset u S h)
        have hud : u ≠ d := fun h => hdS (h ▸ hu)
        rw [Finset.prod_insert hd_er, Finset.prod_pair hud]
        have hprodS : fc f {u} * ∏ m ∈ S.erase u, fc f {m} = ∏ m ∈ S, fc f {m} := by
          conv_rhs => rw [← Finset.insert_erase hu, Finset.prod_insert (Finset.notMem_erase u S)]
        calc (6 * (fc f {d} * ∏ m ∈ S.erase u, fc f {m})) * (2 * (fc f {u} * fc f {d}))
            = 12 * fc f {d} ^ 2 * (fc f {u} * ∏ m ∈ S.erase u, fc f {m}) := by ring
          _ = 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} := by rw [hprodS]
      -- Swap to sum over `(u, d) ∈ S × (univ \ S)`
      have huniq_pair : ∀ u₁ ∈ S, ∀ d₁ ∈ Finset.univ \ S, ∀ u₂ ∈ S, ∀ d₂ ∈ Finset.univ \ S,
          insert d₁ (S.erase u₁) = insert d₂ (S.erase u₂) → ({u₁, d₁} : Finset (Fin n)) = {u₂, d₂} →
          u₁ = u₂ ∧ d₁ = d₂ := by
        intro u₁ hu₁ d₁ hd₁ u₂ hu₂ d₂ hd₂ hB hA
        have hd₁S : d₁ ∉ S := (Finset.mem_sdiff.mp hd₁).2
        have hd₂S : d₂ ∉ S := (Finset.mem_sdiff.mp hd₂).2
        have hd₁_in : d₁ ∈ ({u₂, d₂} : Finset (Fin n)) := hA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₁)
        have hd₁_eq : d₁ = d₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁_in
          rcases hd₁_in with rfl | rfl
          · exfalso; exact hd₁S hu₂
          · rfl
        subst hd₁_eq
        have hu₁_in : u₁ ∈ ({u₂, d₁} : Finset (Fin n)) := hA ▸ Finset.mem_insert_self u₁ _
        have hu₁_eq : u₁ = u₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_in
          rcases hu₁_in with rfl | rfl
          · rfl
          · exfalso; exact hd₁S hu₁
        exact ⟨hu₁_eq, rfl⟩
      have hsymm_pair : ∀ u ∈ S, ∀ d ∈ Finset.univ \ S,
          (insert d (S.erase u)).card = 3 ∧ ({u, d} : Finset (Fin n)).card = 2 ∧
            symmDiff (insert d (S.erase u)) {u, d} = S := by
        intro u hu d hd
        have hdS : d ∉ S := (Finset.mem_sdiff.mp hd).2
        have hd_er : d ∉ S.erase u := fun h => hdS (Finset.erase_subset u S h)
        have hud : u ≠ d := fun h => hdS (h ▸ hu)
        refine ⟨by rw [Finset.card_insert_of_notMem hd_er, Finset.card_erase_of_mem hu, hS3],
            Finset.card_pair hud, ?_⟩
        rw [symmDiff_def]
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton]
        by_cases hzd : z = d
        · subst hzd; simp [hdS]
        · by_cases hzu : z = u
          · subst hzu; simp [hu, hud]
          · simp [hzd, hzu]
      -- Match each valid `(B, A)` with unique `(u, d)`
      have hsum_eq :
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                if B = insert d (S.erase u) ∧ A = {u, d} then
                  (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
        have hswap_all :
            ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
              ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
                ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                  (if B = insert d (S.erase u) ∧ A = {u, d} then
                    (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
                  if B = insert d (S.erase u) ∧ A = {u, d} then
                    (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
          simp_rw [Finset.sum_comm (s := Finset.univ \ S)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          exact Finset.sum_comm
        rw [hswap_all]
        refine Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun A hA => ?_
        have hB3 := (Finset.mem_filter.mp hB).2
        have hA2 := (Finset.mem_filter.mp hA).2
        by_cases heq : symmDiff B A = S
        · rw [if_pos heq]
          obtain ⟨u₀, hu₀, d₀, hd₀, hB_eq, hA_eq⟩ := hchar B hB3 A hA2 heq
          have hsingle :
              (∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
                if B = insert d (S.erase u) ∧ A = {u, d} then
                  (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
              ∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
                if u = u₀ ∧ d = d₀ then
                  (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun d hd => ?_
            by_cases hud : u = u₀ ∧ d = d₀
            · rcases hud with ⟨rfl, rfl⟩
              simp [hB_eq, hA_eq]
            · have hne : ¬ (B = insert d (S.erase u) ∧ A = {u, d}) := by
                rintro ⟨h1, h2⟩
                exact hud (huniq_pair u hu d hd u₀ hu₀ d₀ hd₀ (h1.symm.trans hB_eq) (h2.symm.trans hA_eq))
              simp [hud, hne]
          rw [hsingle]
          have hsum_ud : (∑ u ∈ S, ∑ d ∈ Finset.univ \ S,
              if u = u₀ ∧ d = d₀ then
                (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
              (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) := by
            have hinner : ∀ u ∈ S,
                (∑ d ∈ Finset.univ \ S,
                  if u = u₀ ∧ d = d₀ then
                    (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
                if u = u₀ then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
              intro u _
              by_cases huu : u = u₀
              · subst huu; rw [if_pos rfl]
                have : ∀ d ∈ Finset.univ \ S,
                    (if u = u ∧ d = d₀ then
                      (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
                    if d = d₀ then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0 := by
                  intro d _; simp
                rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
                simp [hd₀]
              · rw [if_neg huu]
                exact Finset.sum_eq_zero fun d _ => by simp [huu]
            rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
            simp [hu₀]
          exact hsum_ud.symm
        · rw [if_neg heq]
          symm
          refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun d hd => ?_
          have hne : ¬ (B = insert d (S.erase u) ∧ A = {u, d}) := by
            rintro ⟨rfl, rfl⟩
            exact heq (hsymm_pair u hu d hd).2.2
          rw [if_neg hne]
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hB3', hA2', _⟩ := hsymm_pair u hu d hd
      have hinner :
          (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              if B = insert d (S.erase u) ∧ A = {u, d} then
                (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m}) := by
        have h1 : ∀ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
            (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              if B = insert d (S.erase u) ∧ A = {u, d} then
                (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
            if B = insert d (S.erase u) then
              (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m})
            else 0 := by
          intro B _
          by_cases hBe : B = insert d (S.erase u)
          · subst hBe; rw [if_pos rfl]
            have : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
                (if insert d (S.erase u) = insert d (S.erase u) ∧ A = {u, d} then
                  (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
                if A = {u, d} then
                  (6 * ∏ m ∈ insert d (S.erase u), fc f {m}) * (2 * ∏ m ∈ ({u, d} : Finset (Fin n)), fc f {m})
                else 0 := by
              intro A _
              by_cases hAe : A = {u, d}
              · subst hAe; simp
              · simp [hAe]
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
            simp [hA2']
          · rw [if_neg hBe]
            exact Finset.sum_eq_zero fun A _ => by simp [hBe]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        simp [hB3']
      rw [hinner, hterm_val u hu d hd]
    rw [hd1q2, hd3q2]
    -- Combine: `6 W1 + sum_{i ∈ S} 2 (3 W1 - 2 c_i^2) + sum_{u ∈ S} sum_{d ∉ S} 12 c_d^2`
    have hcomb :
        6 * W1 f * (∏ m ∈ S, fc f {m}) +
          (∑ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m}) +
          ∑ _u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} =
        (60 * W1 f - 40 * ∑ i ∈ S, fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
      have hS_c : ∑ _u ∈ S, (∑ d ∈ Finset.univ \ S, fc f {d} ^ 2) =
          3 * (W1 f - ∑ i ∈ S, fc f {i} ^ 2) := by
        have hW_split : W1 f = (∑ i ∈ S, fc f {i} ^ 2) + ∑ d ∈ Finset.univ \ S, fc f {d} ^ 2 := by
          unfold W1
          rw [← Finset.sum_union disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset (Finset.subset_univ S)]
        rw [Finset.sum_const, hS3, nsmul_eq_mul]
        push_cast
        linarith
      have hsum1 : ∑ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} =
          (18 * W1 f - 4 * ∑ i ∈ S, fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
        have hex : ∀ i ∈ S, 2 * (3 * W1 f - 2 * fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} =
            (6 * W1 f * ∏ m ∈ S, fc f {m}) - 4 * fc f {i} ^ 2 * ∏ m ∈ S, fc f {m} := fun i _ => by ring
        rw [Finset.sum_congr rfl hex, Finset.sum_sub_distrib, Finset.sum_const, hS3, nsmul_eq_mul]
        push_cast
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have hsum2 : ∑ u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} =
          (36 * W1 f - 36 * ∑ i ∈ S, fc f {i} ^ 2) * ∏ m ∈ S, fc f {m} := by
        have hfac : ∑ u ∈ S, ∑ d ∈ Finset.univ \ S, 12 * fc f {d} ^ 2 * ∏ m ∈ S, fc f {m} =
            12 * (∑ u ∈ S, ∑ d ∈ Finset.univ \ S, fc f {d} ^ 2) * ∏ m ∈ S, fc f {m} := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, hS_c]
        ring
      rw [hsum1, hsum2]
      ring
    rw [hcomb, abs_mul]
    have hcoeff_bd : |60 * W1 f - 40 * ∑ i ∈ S, fc f {i} ^ 2| ≤ 60 * W1 f := by
      have hS_nn : 0 ≤ ∑ i ∈ S, fc f {i} ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hS_le : ∑ i ∈ S, fc f {i} ^ 2 ≤ W1 f := by
        unfold W1
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hcoeff_bd (abs_nonneg _)
  · intro S hS5
    rw [hfc_all S, hfc_WD1 S (by omega), hfc_WD3 S, if_neg (by omega), hfc_D1Q2 S, hfc_D3Q2 S]
    have hd1q2 :
        ∑ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
          (if symmDiff {i} A = S then
            (3 * W1 f - 2 * fc f {i} ^ 2) * fc f {i} * (2 * ∏ m ∈ A, fc f {m}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun A hA => ?_
      have hA2 := (Finset.mem_filter.mp hA).2
      have hne : symmDiff {i} A ≠ S := by
        intro heq
        have hc := hsymm_card {i} A
        rw [heq, hS5, Finset.card_singleton, hA2] at hc
        omega
      rw [if_neg hne]
    rw [hd1q2, zero_add, zero_add, zero_add]
    -- `symmDiff B A = S` with `|B|=3, |A|=2, |S|=5` iff `B ⊆ S, A = S \ B`!
    have hchar5 : ∀ B : Finset (Fin n), B.card = 3 → ∀ A : Finset (Fin n), A.card = 2 →
        (symmDiff B A = S ↔ B ⊆ S ∧ A = S \ B) := by
      intro B hB3 A hA2
      constructor
      · intro heq
        have hc := hsymm_card B A
        rw [heq, hS5, hB3, hA2] at hc
        have hdisj : B ∩ A = ∅ := Finset.card_eq_zero.mp (by omega)
        have hBA : Disjoint B A := Finset.disjoint_iff_inter_eq_empty.mpr hdisj
        have hS_eq : B ∪ A = S := by
          rw [← heq, symmDiff_def, Finset.sdiff_eq_self_of_disjoint hBA,
              Finset.sdiff_eq_self_of_disjoint hBA.symm]
        refine ⟨hS_eq ▸ Finset.subset_union_left, ?_⟩
        rw [← hS_eq, Finset.union_sdiff_cancel_left hBA]
      · rintro ⟨hBS, rfl⟩
        rw [symmDiff_def]
        have hdisj : Disjoint B (S \ B) := disjoint_sdiff_self_right
        rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
            Finset.union_sdiff_of_subset hBS]
    have hterm5 : ∀ B : Finset (Fin n), B ⊆ S →
        (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ S \ B, fc f {m}) = 12 * ∏ m ∈ S, fc f {m} := by
      intro B hBS
      have hprod : (∏ m ∈ B, fc f {m}) * (∏ m ∈ S \ B, fc f {m}) = ∏ m ∈ S, fc f {m} := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hBS]
      calc (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ S \ B, fc f {m})
          = 12 * ((∏ m ∈ B, fc f {m}) * (∏ m ∈ S \ B, fc f {m})) := by ring
        _ = 12 * ∏ m ∈ S, fc f {m} := by rw [hprod]
    have hsum_B :
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
        ((S.powersetCard 3).card : ℝ) * (12 * ∏ m ∈ S, fc f {m}) := by
      have hinner : ∀ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3),
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
            if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
          if B ∈ S.powersetCard 3 then 12 * ∏ m ∈ S, fc f {m} else 0 := by
        intro B hB
        have hB3 := (Finset.mem_filter.mp hB).2
        by_cases hBS : B ⊆ S
        · have hB_ps : B ∈ S.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hBS, hB3⟩
          rw [if_pos hB_ps]
          have hSB2 : (S \ B).card = 2 := by
            have hcs := Finset.card_sdiff_add_card_inter S B
            rw [Finset.inter_eq_right.mpr hBS, hS5, hB3] at hcs
            omega
          have hcond : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = 2),
              (if symmDiff B A = S then (6 * ∏ m ∈ B, fc f {m}) * (2 * ∏ m ∈ A, fc f {m}) else 0) =
              if A = S \ B then 12 * ∏ m ∈ S, fc f {m} else 0 := by
            intro A hA
            have hA2 := (Finset.mem_filter.mp hA).2
            by_cases hAe : A = S \ B
            · have heq := (hchar5 B hB3 A hA2).mpr ⟨hBS, hAe⟩
              rw [if_pos heq, if_pos hAe, hAe, hterm5 B hBS]
            · have hne : symmDiff B A ≠ S := fun h => hAe ((hchar5 B hB3 A hA2).mp h).2
              rw [if_neg hne, if_neg hAe]
          rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq']
          simp [hSB2]
        · have hB_nps : B ∉ S.powersetCard 3 := fun h => hBS (Finset.mem_powersetCard.mp h).1
          rw [if_neg hB_nps]
          refine Finset.sum_eq_zero fun A hA => ?_
          have hA2 := (Finset.mem_filter.mp hA).2
          have hne : symmDiff B A ≠ S := fun h => hBS ((hchar5 B hB3 A hA2).mp h).1
          rw [if_neg hne]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hf_eq : (Finset.univ.filter (fun B : Finset (Fin n) => B.card = 3)).filter
          (fun B => B ∈ S.powersetCard 3) = S.powersetCard 3 := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
        tauto
      rw [hf_eq, Finset.sum_const, nsmul_eq_mul]
    have hps_card : (S.powersetCard 3).card = 10 := by
      rw [Finset.card_powersetCard, hS5]
      decide
    rw [hsum_B, hps_card]
    push_cast
    rw [show (10 : ℝ) * (12 * ∏ m ∈ S, fc f {m}) = 120 * ∏ m ∈ S, fc f {m} by ring, abs_mul,
        abs_of_nonneg (by norm_num)]
/-! ## 1. Moment Bounds Extended to `0 < ρ ≤ 25/256` -/

private lemma E_deg1Part_pow5_mul_T_hiDegPart_le_25_256 {n : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (f : (Fin n → Bool) → ℝ) :
    |E (fun x => deg1Part f x ^ 5 * T ρ (hiDegPart f) x)| ≤
      ρ ^ 3 * (25 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) := by
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have ⟨hsupp0, hsupp3, hsupp5⟩ := deg1Part_pow5_fc_support f
  have hfcR : ∀ S : Finset (Fin n),
      fc R S = if 2 ≤ S.card then ρ ^ S.card * fc f S else 0 := fun S => by
    dsimp [R]; rw [fc_T, fc_hiDegPart]; split_ifs <;> simp
  have hE_eq : E (fun x => L1 x ^ 5 * R x) =
      ρ ^ 3 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc (fun x => L1 x ^ 5) S * fc f S) +
      ρ ^ 5 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc (fun x => L1 x ^ 5) S * fc f S) := by
    rw [plancherel]
    have hterm : ∀ S : Finset (Fin n),
        fc (fun x => L1 x ^ 5) S * fc R S =
          (if S.card = 3 then ρ ^ 3 * (fc (fun x => L1 x ^ 5) S * fc f S) else 0) +
          (if S.card = 5 then ρ ^ 5 * (fc (fun x => L1 x ^ 5) S * fc f S) else 0) := by
      intro S
      rw [hfcR S]
      by_cases h3 : S.card = 3
      · rw [if_pos (by omega), if_pos h3, if_neg (by omega), add_zero, h3]; ring
      · by_cases h5 : S.card = 5
        · rw [if_pos (by omega), if_neg h3, if_pos h5, zero_add, h5]; ring
        · rw [if_neg h3, if_neg h5, add_zero]
          by_cases h1 : S.card = 1
          · rw [if_neg (by omega), mul_zero]
          · rw [hsupp0 S h1 h3 h5, zero_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
  have hW_nn : 0 ≤ W1 f := W1_nonneg f
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hterm3 : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
      fc (fun x => L1 x ^ 5) S * fc f S| ≤
      10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3))
      (fun S => fc (fun x => L1 x ^ 5) S) (fun S => fc f S)
    have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc (fun x => L1 x ^ 5) S ^ 2 ≤ 600 * W1 f ^ 5 := by
      have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S ^ 2 ≤ 3600 * W1 f ^ 2 * ∏ m ∈ S, fc f {m} ^ 2 := by
        intro S hS
        have hS3 := (Finset.mem_filter.mp hS).2
        have hab := hsupp3 S hS3
        calc fc (fun x => L1 x ^ 5) S ^ 2
            = |fc (fun x => L1 x ^ 5) S| ^ 2 := (sq_abs _).symm
          _ ≤ (60 * W1 f * |∏ m ∈ S, fc f {m}|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = 3600 * W1 f ^ 2 * (∏ m ∈ S, fc f {m}) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
          _ = 3600 * W1 f ^ 2 * ∏ m ∈ S, fc f {m} ^ 2 := by rw [Finset.prod_pow]
      have hle := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hle
      have h6 := sum_prod_card3_le (fun i => fc f {i} ^ 2) (fun i => sq_nonneg _)
      have hW : ∑ i : Fin n, fc f {i} ^ 2 = W1 f := rfl
      rw [hW] at h6
      nlinarith [sq_nonneg (W1 f)]
    have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc f S ^ 2 ≤ remEnergy f := by
      unfold remEnergy
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      omega
    have hsq_le : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
        fc (fun x => L1 x ^ 5) S * fc f S) ^ 2 ≤ 600 * W1 f ^ 5 * remEnergy f :=
      le_trans hcs (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hrhs_sq : (10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2 =
        600 * W1 f ^ 5 * remEnergy f := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hW_nn, Real.sq_sqrt hrem_nn]
      ring
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S) ^ 2)
        ≤ Real.sqrt (600 * W1 f ^ 5 * remEnergy f) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2) := by
          rw [hrhs_sq]
      _ = 10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) :=
          Real.sqrt_sq (by positivity)
  have hterm5 : |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
      fc (fun x => L1 x ^ 5) S * fc f S| ≤
      Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5))
      (fun S => fc (fun x => L1 x ^ 5) S) (fun S => fc f S)
    have hsum1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc (fun x => L1 x ^ 5) S ^ 2 ≤ 120 * W1 f ^ 5 := by
      have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S ^ 2 ≤ 14400 * ∏ m ∈ S, fc f {m} ^ 2 := by
        intro S hS
        have hS5 := (Finset.mem_filter.mp hS).2
        have hab := hsupp5 S hS5
        calc fc (fun x => L1 x ^ 5) S ^ 2
            = |fc (fun x => L1 x ^ 5) S| ^ 2 := (sq_abs _).symm
          _ ≤ (120 * |∏ m ∈ S, fc f {m}|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = 14400 * (∏ m ∈ S, fc f {m}) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
          _ = 14400 * ∏ m ∈ S, fc f {m} ^ 2 := by rw [Finset.prod_pow]
      have hle := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hle
      have h120 := sum_prod_card5_le (fun i => fc f {i} ^ 2) (fun i => sq_nonneg _)
      have hW : ∑ i : Fin n, fc f {i} ^ 2 = W1 f := rfl
      rw [hW] at h120
      linarith
    have hsum2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc f S ^ 2 ≤ remEnergy f := by
      unfold remEnergy
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      omega
    have hsq_le : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
        fc (fun x => L1 x ^ 5) S * fc f S) ^ 2 ≤ 120 * W1 f ^ 5 * remEnergy f :=
      le_trans hcs (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hrhs_sq : (Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2 =
        120 * W1 f ^ 5 * remEnergy f := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hW_nn, Real.sq_sqrt hrem_nn]
      ring
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S) ^ 2)
        ≤ Real.sqrt (120 * W1 f ^ 5 * remEnergy f) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) ^ 2) := by
          rw [hrhs_sq]
      _ = Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f) :=
          Real.sqrt_sq (by positivity)
  have hnum : 10 * Real.sqrt 6 + ρ ^ 2 * Real.sqrt 120 ≤ 25 := by
    have hs6 : Real.sqrt 6 ≤ 245 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hs120 : Real.sqrt 120 ≤ 11 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hr2 : ρ ^ 2 ≤ (25 / 256 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ1
    nlinarith [sq_nonneg ρ]
  rw [hE_eq]
  calc |ρ ^ 3 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S) +
        ρ ^ 5 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S)|
      ≤ |ρ ^ 3 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S)| +
        |ρ ^ 5 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S)| := abs_add_le _ _
    _ = ρ ^ 3 * |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 3),
          fc (fun x => L1 x ^ 5) S * fc f S| +
        ρ ^ 5 * |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 5),
          fc (fun x => L1 x ^ 5) S * fc f S| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0.le 3), abs_of_nonneg (pow_nonneg hρ0.le 5)]
    _ ≤ ρ ^ 3 * (10 * Real.sqrt 6 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) +
        ρ ^ 5 * (Real.sqrt 120 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) := by
        gcongr
    _ = ρ ^ 3 * ((10 * Real.sqrt 6 + ρ ^ 2 * Real.sqrt 120) *
          (W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f))) := by ring
    _ ≤ ρ ^ 3 * (25 * (W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f))) := by
        gcongr
    _ = ρ ^ 3 * (25 * W1 f ^ 2 * Real.sqrt (W1 f) * Real.sqrt (remEnergy f)) := by ring

private lemma E_T_sub_E_pow3_le_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    |E (fun x => (T ρ f x - μ) ^ 3)| ≤ ρ ^ 2 * zone3Eu3R2 ρ a W μ := by
  intro μ W a
  dsimp only [μ, W, a]
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrem : remEnergy f = 1 - E f ^ 2 - W1 f := remEnergy_of_isBoolean hf
  have hrem_nn : 0 ≤ remEnergy f := remEnergy_nonneg f
  have hdel_eq : zone3DeltaRem (W1 f) (E f) = remEnergy f := by
    unfold zone3DeltaRem; rw [← hrem]; exact max_eq_right hrem_nn
  have hdiff : ∀ x, T ρ f x - E f = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ f x; dsimp [L1, R]; linarith only [this]
  have hL1_cube : E (fun x => L1 x ^ 3) = 0 := by
    have hflip := E_comp_not (fun x => L1 x ^ 3)
    have hneg : (fun x => L1 (fun i => !x i) ^ 3) = fun x => (-1 : ℝ) * L1 x ^ 3 := by
      funext x
      have hd : L1 (fun i => !x i) = -L1 x := deg1Part_comp_not f x
      rw [hd]; ring
    rw [hneg, E_smul] at hflip
    linarith
  have hdecomp : E (fun x => (T ρ f x - E f) ^ 3) =
      3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
        3 * ρ * E (fun x => L1 x * R x ^ 2) +
        E (fun x => R x ^ 3) := by
    have hcube : (fun x => (T ρ f x - E f) ^ 3) =
        fun x => (ρ ^ 3) * (L1 x ^ 3) +
          (3 * ρ ^ 2) * (L1 x ^ 2 * R x) +
          (3 * ρ) * (L1 x * R x ^ 2) +
          R x ^ 3 := by
      funext x; rw [hdiff x]; ring
    rw [hcube, E_add, E_add, E_add, E_smul, E_smul, E_smul,
      hL1_cube, mul_zero, zero_add]
  have hR4 := E_T_hiDegPart_pow4_le hrho3 f
  have hR2 := E_T_hiDegPart_sq_le hrho_abs f
  have hL4 := (E_deg1Part_pow4_le f).2.2
  have ha2_le_W : maxFc1 f ^ 2 ≤ W1 f := (a_sq_le_W1 hf).1
  have hW2_sub_a4 : 0 ≤ W1 f ^ 2 - maxFc1 f ^ 4 := by
    have ha4_le : maxFc1 f ^ 4 ≤ W1 f ^ 2 := by
      calc maxFc1 f ^ 4 = (maxFc1 f ^ 2) ^ 2 := by ring
        _ ≤ W1 f ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha2_le_W 2
    exact sub_nonneg.mpr ha4_le
  have hterm1 : |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| ≤
      ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) := by
    have hfcR : ∀ S : Finset (Fin n),
        fc R S = if 2 ≤ S.card then ρ ^ S.card * fc f S else 0 := fun S => by
      dsimp [R]; rw [fc_T, fc_hiDegPart]; split_ifs <;> simp
    have hE_eq : E (fun x => L1 x ^ 2 * R x) =
        ρ ^ 2 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 2),
          fc (fun x => L1 x ^ 2) S * fc f S := by
      rw [plancherel]
      have hterm : ∀ S : Finset (Fin n),
          fc (fun x => L1 x ^ 2) S * fc R S =
            if S.card = 2 then ρ ^ 2 * (fc (fun x => L1 x ^ 2) S * fc f S) else 0 := by
        intro S
        rw [hfcR S]
        by_cases h2 : S.card = 2
        · rw [if_pos (by omega), if_pos h2, h2]; ring
        · rw [if_neg h2]
          by_cases hge2 : 2 ≤ S.card
          · rw [if_pos hge2]
            have h3 : 3 ≤ S.card := by omega
            have h0 : fc (fun x => L1 x ^ 2) S = 0 := by
              have hdeg : ∀ T : Finset (Fin n), 3 ≤ T.card → fc (fun x => L1 x ^ 2) T = 0 := by
                intro T hT
                have hL1_eq : L1 = fun x => ∑ i : Fin n, fc f {i} * chi {i} x := by
                  funext x; simp [L1, deg1Part, chi_singleton]
                have hsq_eq : (fun x => L1 x ^ 2) =
                    fun x => ∑ i : Fin n, ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) := by
                  funext x; rw [hL1_eq, sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                unfold fc
                rw [hsq_eq]
                have hzero_pair : ∀ i j : Fin n,
                    E (fun x => (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x) = 0 := by
                  intro i j
                  have hfun_eq : (fun x => (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x) =
                      fun x => (fc f {i} * fc f {j}) * ((chi {i} x * chi {j} x) * chi T x) := by
                    funext x; ring
                  rw [hfun_eq, E_smul]
                  suffices h0 : E (fun x => (chi {i} x * chi {j} x) * chi T x) = 0 by rw [h0, mul_zero]
                  by_cases hij : i = j
                  · subst hij
                    have hchi1 : ∀ x, chi {i} x * chi {i} x = chi ∅ x := fun x => by
                      rw [chi_singleton, chi_empty]
                      rcases sgn_eq_or (x i) with h | h <;> rw [h] <;> norm_num
                    have hfun' : (fun x => (chi {i} x * chi {i} x) * chi T x) =
                        fun x => chi ∅ x * chi T x := by
                      funext x; rw [hchi1 x]
                    rw [hfun', E_chi_mul_chi]
                    have hne : (∅ : Finset (Fin n)) ≠ T := by
                      intro h; subst h; simp at hT
                    simp [hne]
                  · have hchi2 : ∀ x, chi {i} x * chi {j} x = chi {i, j} x := fun x => by
                      rw [chi_singleton, chi_singleton, chi, Finset.prod_pair hij]
                    have hfun' : (fun x => (chi {i} x * chi {j} x) * chi T x) =
                        fun x => chi {i, j} x * chi T x := by
                      funext x; rw [hchi2 x]
                    rw [hfun', E_chi_mul_chi]
                    have hne : ({i, j} : Finset (Fin n)) ≠ T := by
                      intro h
                      have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hij
                      have hc := congrArg Finset.card h
                      rw [hcard] at hc
                      omega
                    simp [hne]
                have hE_sum : ∀ (g : Fin n → (Fin n → Bool) → ℝ),
                    E (fun x => ∑ a : Fin n, g a x) = ∑ a : Fin n, E (g a) := by
                  intro g
                  unfold E
                  rw [Finset.sum_comm, Finset.sum_div]
                have hinner : ∀ i : Fin n,
                    E (fun x => (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) = 0 := by
                  intro i
                  have hfun : (fun x => (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) =
                      fun x => ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x := by
                    funext x; rw [Finset.sum_mul]
                  rw [hfun, hE_sum (fun j x => (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x) * chi T x)]
                  exact Finset.sum_eq_zero fun j _ => hzero_pair i j
                have houter :
                    E (fun x => (∑ i : Fin n, ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) = 0 := by
                  have hfun : (fun x => (∑ i : Fin n, ∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x) =
                      fun x => ∑ i : Fin n, (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x := by
                    funext x; rw [Finset.sum_mul]
                  rw [hfun, hE_sum (fun i x => (∑ j : Fin n, (fc f {i} * fc f {j}) * (chi {i} x * chi {j} x)) * chi T x)]
                  exact Finset.sum_eq_zero fun i _ => hinner i
                exact houter
              exact hdeg S h3
            rw [h0, zero_mul]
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
      have hL14_eq : E (fun x => (L1 x ^ 2) ^ 2) = E (fun x => L1 x ^ 4) := by
        congr 1; funext x; ring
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
  have hterm2 : |3 * ρ * E (fun x => L1 x * R x ^ 2)| ≤
      ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f) := by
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
    have hrhs4 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) * E (fun x => R x ^ 2) ^ 2 ≤
        (3 * Real.sqrt (Real.sqrt 3) * ρ ^ 4 * Real.sqrt (W1 f) * remEnergy f) ^ 4 := by
      have h1 : E (fun x => L1 x ^ 4) * E (fun x => R x ^ 4) ≤
          (3 * W1 f ^ 2) * ((3 * ρ ^ 2) ^ 4 * remEnergy f ^ 2) :=
        mul_le_mul hL4 hR4 (by rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => by positivity)
          (by positivity)
      have h2 : E (fun x => R x ^ 2) ^ 2 ≤ (ρ ^ 4 * remEnergy f) ^ 2 :=
        pow_le_pow_left₀ hE_nnR2 hR2 2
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
  have hterm3 : |E (fun x => R x ^ 3)| ≤
      ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by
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
  have hEu3 : zone3Eu3R2 ρ (maxFc1 f) (W1 f) (E f) =
      3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) +
        9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f +
        9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f)) := by
    unfold zone3Eu3R2; dsimp only; rw [hdel_eq]
  have htri1 :
      |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2) +
          E (fun x => R x ^ 3)| ≤
        |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
            3 * ρ * E (fun x => L1 x * R x ^ 2)| +
          |E (fun x => R x ^ 3)| :=
    abs_add_le _ _
  have htri2 :
      |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2)| ≤
        |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| +
          |3 * ρ * E (fun x => L1 x * R x ^ 2)| :=
    abs_add_le _ _
  have htri2' :
      |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2)| +
          |E (fun x => R x ^ 3)| ≤
        (|3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| +
          |3 * ρ * E (fun x => L1 x * R x ^ 2)|) +
          |E (fun x => R x ^ 3)| :=
    add_le_add htri2 le_rfl
  rw [hdecomp, hEu3]
  calc
    |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
        3 * ρ * E (fun x => L1 x * R x ^ 2) +
        E (fun x => R x ^ 3)|
      ≤ |3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x) +
          3 * ρ * E (fun x => L1 x * R x ^ 2)| +
          |E (fun x => R x ^ 3)| := htri1
    _ ≤ (|3 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x)| +
          |3 * ρ * E (fun x => L1 x * R x ^ 2)|) +
          |E (fun x => R x ^ 3)| := htri2'
    _ ≤ (ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f))) +
          ρ ^ 2 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f)) +
          ρ ^ 2 * (9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ρ ^ 2 * (3 * ρ ^ 2 * (Real.sqrt 2 * Real.sqrt (W1 f ^ 2 - maxFc1 f ^ 4) * Real.sqrt (remEnergy f)) +
          9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt (W1 f) * remEnergy f +
          9 * ρ ^ 4 * (remEnergy f * Real.sqrt (remEnergy f))) := by
        rw [← mul_add, ← mul_add]

private lemma E_T_sub_E_pow4_gen_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (f : (Fin n → Bool) → ℝ) :
    let W := W1 f
    let del := remEnergy f
    let ell2 := Real.sqrt (Real.sqrt 3) * Real.sqrt W
    let rk2 := 3 * ρ * Real.sqrt del
    E (fun x => (T ρ f x - E f) ^ 4) ≤
      ρ ^ 4 * (E (fun x => deg1Part f x ^ 4) +
        4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ell2 ^ 2 * rk2 ^ 2 +
        4 * ell2 * rk2 ^ 3 +
        rk2 ^ 4) := by
  intro W del ell2 rk2
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hdiff : ∀ x, T ρ f x - E f = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ f x
    linarith only [this]
  have hexp : E (fun x => (T ρ f x - E f) ^ 4) =
      ρ ^ 4 * E (fun x => L1 x ^ 4) +
        4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) +
        6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) +
        4 * ρ * E (fun x => L1 x * R x ^ 3) +
        E (fun x => R x ^ 4) := by
    have hfun : (fun x => (T ρ f x - E f) ^ 4) =
        fun x => ρ ^ 4 * L1 x ^ 4 + 4 * ρ ^ 3 * (L1 x ^ 3 * R x) +
          6 * ρ ^ 2 * (L1 x ^ 2 * R x ^ 2) + 4 * ρ * (L1 x * R x ^ 3) + R x ^ 4 := by
      funext x; rw [hdiff x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul]
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hL4 : E (fun x => |L1 x| ^ 4) ≤ ell2 ^ 4 := by
    have h4 := (E_deg1Part_pow4_le f).2.2
    have heq : (fun x => |L1 x| ^ 4) = fun x => L1 x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hW_nn : 0 ≤ W := W1_nonneg f
    have hell2 : ell2 ^ 4 = 3 * W ^ 2 := by
      dsimp [ell2]
      rw [mul_pow, show Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
          show Real.sqrt W ^ 4 = (Real.sqrt W ^ 2) ^ 2 by ring, Real.sq_sqrt hW_nn]
    rw [heq, hell2]; exact h4
  have hR4 : E (fun x => |R x| ^ 4) ≤ (ρ * rk2) ^ 4 := by
    have h4 := E_T_hiDegPart_pow4_le hrho3 f
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hdel_nn : 0 ≤ del := remEnergy_nonneg f
    have hrk2 : (ρ * rk2) ^ 4 = (3 * ρ ^ 2) ^ 4 * del ^ 2 := by
      dsimp [rk2]
      rw [show ρ * (3 * ρ * Real.sqrt del) = (3 * ρ ^ 2) * Real.sqrt del by ring,
          mul_pow, show Real.sqrt del ^ 4 = (Real.sqrt del ^ 2) ^ 2 by ring,
          Real.sq_sqrt hdel_nn]
    rw [heq, hrk2]; exact h4
  have ⟨h22, _, h13⟩ := E_pow4_cross_le (fun x => abs_nonneg (L1 x)) (fun x => abs_nonneg (R x))
    (by positivity) (by positivity) hL4 hR4
  have hL2R2 : E (fun x => L1 x ^ 2 * R x ^ 2) ≤ ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by
    have heq : (fun x => L1 x ^ 2 * R x ^ 2) = fun x => |L1 x| ^ 2 * |R x| ^ 2 := by
      funext x; rw [sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 2 * |R x| ^ 2) ≤ ell2 ^ 2 * (ρ * rk2) ^ 2 := h22
      _ = ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by ring
  have hL1R3 : |E (fun x => L1 x * R x ^ 3)| ≤ ρ ^ 3 * ell2 * rk2 ^ 3 := by
    calc |E (fun x => L1 x * R x ^ 3)|
        ≤ E (fun x => |L1 x * R x ^ 3|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| * |R x| ^ 3) := by
          congr 1; funext x; rw [abs_mul, abs_pow]
      _ ≤ ell2 * (ρ * rk2) ^ 3 := h13
      _ = ρ ^ 3 * ell2 * rk2 ^ 3 := by ring
  have hL3R : |E (fun x => L1 x ^ 3 * R x)| ≤
      ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by
    have h := E_deg1Part_cube_mul_T_hiDegPart_le ρ f
    rwa [abs_of_pos hρ0] at h
  have hR4_bound : E (fun x => R x ^ 4) ≤ ρ ^ 4 * rk2 ^ 4 := by
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← heq]
    linarith [hR4, show (ρ * rk2) ^ 4 = ρ ^ 4 * rk2 ^ 4 by ring]
  have h2_b : 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) ≤
      4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by
    have hle := le_trans (le_abs_self _) hL3R
    calc 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x)
        ≤ 4 * ρ ^ 3 * (ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by ring
  have h4_b : 4 * ρ * E (fun x => L1 x * R x ^ 3) ≤ 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by
    have hle := le_trans (le_abs_self _) hL1R3
    calc 4 * ρ * E (fun x => L1 x * R x ^ 3)
        ≤ 4 * ρ * (ρ ^ 3 * ell2 * rk2 ^ 3) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by ring
  rw [hexp]
  linarith [h2_b, hL2R2, h4_b, hR4_bound,
    show 6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) ≤ 6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 by nlinarith [sq_nonneg ρ],
    show ρ ^ 4 * (E (fun x => L1 x ^ 4) +
        4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) =
      ρ ^ 4 * E (fun x => L1 x ^ 4) +
        4 * ρ ^ 6 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) +
        6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 + 4 * ρ ^ 4 * ell2 * rk2 ^ 3 + ρ ^ 4 * rk2 ^ 4 by ring]

private lemma E_T_sub_E_pow6_gen_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (f : (Fin n → Bool) → ℝ) :
    let W := W1 f
    let del := remEnergy f
    let ell3 := (1571 / 1000 : ℝ) * Real.sqrt W
    let rk3 := 5 * ρ * Real.sqrt del
    E (fun x => (T ρ f x - E f) ^ 6) ≤
      ρ ^ 6 * (E (fun x => deg1Part f x ^ 6) +
        6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt del) +
        15 * ell3 ^ 4 * rk3 ^ 2 +
        20 * ell3 ^ 3 * rk3 ^ 3 +
        15 * ell3 ^ 2 * rk3 ^ 4 +
        6 * ell3 * rk3 ^ 5 +
        rk3 ^ 6) := by
  intro W del ell3 rk3
  set L1 : (Fin n → Bool) → ℝ := deg1Part f
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart f)
  have hdiff : ∀ x, T ρ f x - E f = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ f x
    linarith only [this]
  have hexp : E (fun x => (T ρ f x - E f) ^ 6) =
      ρ ^ 6 * E (fun x => L1 x ^ 6) +
        6 * ρ ^ 5 * E (fun x => L1 x ^ 5 * R x) +
        15 * ρ ^ 4 * E (fun x => L1 x ^ 4 * R x ^ 2) +
        20 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x ^ 3) +
        15 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 4) +
        6 * ρ * E (fun x => L1 x * R x ^ 5) +
        E (fun x => R x ^ 6) := by
    have hfun : (fun x => (T ρ f x - E f) ^ 6) =
        fun x => ρ ^ 6 * L1 x ^ 6 + 6 * ρ ^ 5 * (L1 x ^ 5 * R x) +
          15 * ρ ^ 4 * (L1 x ^ 4 * R x ^ 2) + 20 * ρ ^ 3 * (L1 x ^ 3 * R x ^ 3) +
          15 * ρ ^ 2 * (L1 x ^ 2 * R x ^ 4) + 6 * ρ * (L1 x * R x ^ 5) + R x ^ 6 := by
      funext x; rw [hdiff x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul, E_smul]
  have hrho5 : 5 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hW_nn : 0 ≤ W := W1_nonneg f
  have hdel_nn : 0 ≤ del := remEnergy_nonneg f
  have hL6 : E (fun x => |L1 x| ^ 6) ≤ ell3 ^ 6 := by
    have h6 := (E_deg1Part_pow6_le f).2.2
    have heq : (fun x => |L1 x| ^ 6) = fun x => L1 x ^ 6 := by
      funext x; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    have hell3 : ell3 ^ 6 = (1571 / 1000 : ℝ) ^ 6 * W ^ 3 := by
      dsimp [ell3]
      rw [mul_pow, show Real.sqrt W ^ 6 = (Real.sqrt W ^ 2) ^ 3 by ring, Real.sq_sqrt hW_nn]
    rw [heq, hell3]; exact h6
  have hR6 : E (fun x => |R x| ^ 6) ≤ (ρ * rk3) ^ 6 := by
    have h6 := E_T_hiDegPart_pow6_le hrho5 f
    have heq : (fun x => |R x| ^ 6) = fun x => R x ^ 6 := by
      funext x; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    have hrk3 : (ρ * rk3) ^ 6 = (5 * ρ ^ 2) ^ 6 * del ^ 3 := by
      dsimp [rk3]
      rw [show ρ * (5 * ρ * Real.sqrt del) = (5 * ρ ^ 2) * Real.sqrt del by ring,
          mul_pow, show Real.sqrt del ^ 6 = (Real.sqrt del ^ 2) ^ 3 by ring, Real.sq_sqrt hdel_nn]
    rw [heq, hrk3]; exact h6
  have ⟨h42, h33, h24, h15⟩ := E_pow6_cross_le (fun x => abs_nonneg (L1 x)) (fun x => abs_nonneg (R x))
    (by positivity) (by positivity) hL6 hR6
  have hL4R2 : E (fun x => L1 x ^ 4 * R x ^ 2) ≤ ρ ^ 2 * ell3 ^ 4 * rk3 ^ 2 := by
    have heq : (fun x => L1 x ^ 4 * R x ^ 2) = fun x => |L1 x| ^ 4 * |R x| ^ 2 := by
      funext x
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 4 * |R x| ^ 2) ≤ ell3 ^ 4 * (ρ * rk3) ^ 2 := h42
      _ = ρ ^ 2 * ell3 ^ 4 * rk3 ^ 2 := by ring
  have hL3R3 : |E (fun x => L1 x ^ 3 * R x ^ 3)| ≤ ρ ^ 3 * ell3 ^ 3 * rk3 ^ 3 := by
    calc |E (fun x => L1 x ^ 3 * R x ^ 3)|
        ≤ E (fun x => |L1 x ^ 3 * R x ^ 3|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| ^ 3 * |R x| ^ 3) := by
          congr 1; funext x; rw [abs_mul, abs_pow, abs_pow]
      _ ≤ ell3 ^ 3 * (ρ * rk3) ^ 3 := h33
      _ = ρ ^ 3 * ell3 ^ 3 * rk3 ^ 3 := by ring
  have hL2R4 : E (fun x => L1 x ^ 2 * R x ^ 4) ≤ ρ ^ 4 * ell3 ^ 2 * rk3 ^ 4 := by
    have heq : (fun x => L1 x ^ 2 * R x ^ 4) = fun x => |L1 x| ^ 2 * |R x| ^ 4 := by
      funext x
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 2 * |R x| ^ 4) ≤ ell3 ^ 2 * (ρ * rk3) ^ 4 := h24
      _ = ρ ^ 4 * ell3 ^ 2 * rk3 ^ 4 := by ring
  have hL1R5 : |E (fun x => L1 x * R x ^ 5)| ≤ ρ ^ 5 * ell3 * rk3 ^ 5 := by
    calc |E (fun x => L1 x * R x ^ 5)|
        ≤ E (fun x => |L1 x * R x ^ 5|) := E_abs_le_E_abs _
      _ = E (fun x => |L1 x| * |R x| ^ 5) := by
          congr 1; funext x; rw [abs_mul, abs_pow]
      _ ≤ ell3 * (ρ * rk3) ^ 5 := h15
      _ = ρ ^ 5 * ell3 * rk3 ^ 5 := by ring
  have hL5R : |E (fun x => L1 x ^ 5 * R x)| ≤
      ρ ^ 3 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) :=
    E_deg1Part_pow5_mul_T_hiDegPart_le_25_256 hρ0 hρ1 f
  have hR6_bound : E (fun x => R x ^ 6) ≤ ρ ^ 6 * rk3 ^ 6 := by
    have heq : (fun x => |R x| ^ 6) = fun x => R x ^ 6 := by
      funext x; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← heq]
    linarith [hR6, show (ρ * rk3) ^ 6 = ρ ^ 6 * rk3 ^ 6 by ring]
  have hb51 : 6 * ρ ^ 5 * E (fun x => L1 x ^ 5 * R x) ≤
      6 * ρ ^ 8 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) := by
    have hle := le_trans (le_abs_self _) hL5R
    calc 6 * ρ ^ 5 * E (fun x => L1 x ^ 5 * R x)
        ≤ 6 * ρ ^ 5 * (ρ ^ 3 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 6 * ρ ^ 8 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) := by ring
  have hb33 : 20 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x ^ 3) ≤ 20 * ρ ^ 6 * ell3 ^ 3 * rk3 ^ 3 := by
    have hle := le_trans (le_abs_self _) hL3R3
    calc 20 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x ^ 3)
        ≤ 20 * ρ ^ 3 * (ρ ^ 3 * ell3 ^ 3 * rk3 ^ 3) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 20 * ρ ^ 6 * ell3 ^ 3 * rk3 ^ 3 := by ring
  have hb15 : 6 * ρ * E (fun x => L1 x * R x ^ 5) ≤ 6 * ρ ^ 6 * ell3 * rk3 ^ 5 := by
    have hle := le_trans (le_abs_self _) hL1R5
    calc 6 * ρ * E (fun x => L1 x * R x ^ 5)
        ≤ 6 * ρ * (ρ ^ 5 * ell3 * rk3 ^ 5) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 6 * ρ ^ 6 * ell3 * rk3 ^ 5 := by ring
  have hb42 : 15 * ρ ^ 4 * E (fun x => L1 x ^ 4 * R x ^ 2) ≤ 15 * ρ ^ 6 * ell3 ^ 4 * rk3 ^ 2 := by
    calc 15 * ρ ^ 4 * E (fun x => L1 x ^ 4 * R x ^ 2)
        ≤ 15 * ρ ^ 4 * (ρ ^ 2 * ell3 ^ 4 * rk3 ^ 2) := mul_le_mul_of_nonneg_left hL4R2 (by positivity)
      _ = 15 * ρ ^ 6 * ell3 ^ 4 * rk3 ^ 2 := by ring
  have hb24 : 15 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 4) ≤ 15 * ρ ^ 6 * ell3 ^ 2 * rk3 ^ 4 := by
    calc 15 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 4)
        ≤ 15 * ρ ^ 2 * (ρ ^ 4 * ell3 ^ 2 * rk3 ^ 4) := mul_le_mul_of_nonneg_left hL2R4 (by positivity)
      _ = 15 * ρ ^ 6 * ell3 ^ 2 * rk3 ^ 4 := by ring
  rw [hexp]
  linarith [hb51, hb42, hb33, hb24, hb15, hR6_bound,
    show ρ ^ 6 * (E (fun x => L1 x ^ 6) +
        6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt del) +
        15 * ell3 ^ 4 * rk3 ^ 2 + 20 * ell3 ^ 3 * rk3 ^ 3 +
        15 * ell3 ^ 2 * rk3 ^ 4 + 6 * ell3 * rk3 ^ 5 + rk3 ^ 6) =
      ρ ^ 6 * E (fun x => L1 x ^ 6) +
        6 * ρ ^ 8 * (25 * W ^ 2 * Real.sqrt W * Real.sqrt del) +
        15 * ρ ^ 6 * ell3 ^ 4 * rk3 ^ 2 + 20 * ρ ^ 6 * ell3 ^ 3 * rk3 ^ 3 +
        15 * ρ ^ 6 * ell3 ^ 2 * rk3 ^ 4 + 6 * ρ ^ 6 * ell3 * rk3 ^ 5 + ρ ^ 6 * rk3 ^ 6 by ring]

private lemma zone3DeltaRem_abs_eq_25_256 {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    zone3DeltaRem (W1 f) |E f| = remEnergy f := by
  unfold zone3DeltaRem
  rw [sq_abs, ← remEnergy_of_isBoolean hf]
  exact max_eq_right (remEnergy_nonneg f)

private lemma E_T_sub_E_pow4_le_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => (T ρ f x - μ) ^ 4) ≤ ρ ^ 2 * zone3Eu4R2 ρ a W |μ| := by
  intro μ W a
  have hgen := E_T_sub_E_pow4_gen_25_256 hρ0 hρ1 f
  have hL4 := (E_deg1Part_pow4_le f).2.1
  have hdel : zone3DeltaRem W |μ| = remEnergy f := zone3DeltaRem_abs_eq_25_256 hf
  unfold zone3Eu4R2 zone3P2
  dsimp only
  rw [hdel]
  set tail4 :=
    4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (remEnergy f)) +
      6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
      4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
      (3 * ρ * Real.sqrt (remEnergy f)) ^ 4
  have hstep : E (fun x => (T ρ f x - μ) ^ 4) ≤ ρ ^ 4 * (zone3E2 a W + tail4) := by
    have hgen' : E (fun x => (T ρ f x - μ) ^ 4) ≤ ρ ^ 4 * (E (fun x => deg1Part f x ^ 4) + tail4) := by
      simpa only [add_assoc, tail4] using hgen
    exact le_trans hgen' (mul_le_mul_of_nonneg_left (add_le_add hL4 le_rfl) (pow_nonneg hρ0.le 4))
  calc E (fun x => (T ρ f x - μ) ^ 4)
      ≤ ρ ^ 4 * (zone3E2 a W + tail4) := hstep
    _ = ρ ^ 2 * (ρ ^ 2 * (zone3E2 a W +
          4 * ρ ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (remEnergy f)) +
          6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
          4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
          (3 * ρ * Real.sqrt (remEnergy f)) ^ 4)) := by dsimp [tail4]; ring

private lemma E_T_sub_E_pow6_le_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => (T ρ f x - μ) ^ 6) ≤ ρ ^ 2 * zone3Eu6R2 ρ a W |μ| := by
  intro μ W a
  have hgen := E_T_sub_E_pow6_gen_25_256 hρ0 hρ1 f
  have hL6 := (E_deg1Part_pow6_le f).2.1
  have hdel : zone3DeltaRem W |μ| = remEnergy f := zone3DeltaRem_abs_eq_25_256 hf
  unfold zone3Eu6R2 zone3P3
  dsimp only
  rw [hdel]
  set tail6 :=
    6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (remEnergy f)) +
      15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
      20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
      15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 4 +
      6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * ρ * Real.sqrt (remEnergy f)) ^ 5 +
      (5 * ρ * Real.sqrt (remEnergy f)) ^ 6
  have hstep : E (fun x => (T ρ f x - μ) ^ 6) ≤ ρ ^ 6 * (zone3E3 a W + tail6) := by
    have hgen' : E (fun x => (T ρ f x - μ) ^ 6) ≤ ρ ^ 6 * (E (fun x => deg1Part f x ^ 6) + tail6) := by
      simpa only [add_assoc, tail6] using hgen
    exact le_trans hgen' (mul_le_mul_of_nonneg_left (add_le_add hL6 le_rfl) (pow_nonneg hρ0.le 6))
  calc E (fun x => (T ρ f x - μ) ^ 6)
      ≤ ρ ^ 6 * (zone3E3 a W + tail6) := hstep
    _ = ρ ^ 2 * (ρ ^ 4 * (zone3E3 a W +
          6 * ρ ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (remEnergy f)) +
          15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 2 +
          20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 3 +
          15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * ρ * Real.sqrt (remEnergy f)) ^ 4 +
          6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * ρ * Real.sqrt (remEnergy f)) ^ 5 +
          (5 * ρ * Real.sqrt (remEnergy f)) ^ 6)) := by dsimp [tail6]; ring

private lemma E_T_sub_E_eq_zero_25_256 {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    E (fun x => T ρ f x - E f) = 0 := by
  have hfun : (fun x => T ρ f x - E f) = fun x => ρ * deg1Part f x + T ρ (hiDegPart f) x := by
    funext x; have := T_decomp_fourier ρ f x; linarith
  rw [hfun, E_add, E_smul, E_deg1Part]
  have hR : E (T ρ (hiDegPart f)) = 0 := by
    have h0 : E (T ρ (hiDegPart f)) = fc (T ρ (hiDegPart f)) ∅ := by
      unfold fc; simp [chi_empty]
    rw [h0, fc_T, fc_hiDegPart]
    simp
  rw [hR]; ring

private lemma zone3P2_nonneg_25_256 (r a W μ : ℝ) (hr : 0 ≤ r) (_hW : 0 ≤ W) : 0 ≤ zone3P2 r a W μ := by
  unfold zone3P2 zone3E2 zone3DeltaRem; dsimp only; positivity

private lemma zone3P3_nonneg_25_256 (r a W μ : ℝ) (hr : 0 ≤ r) (_hW : 0 ≤ W) : 0 ≤ zone3P3 r a W μ := by
  unfold zone3P3 zone3E3 zone3DeltaRem; dsimp only; positivity

private lemma E_T_sub_E_sq_le_zone3_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    E (fun x => (T ρ f x - E f) ^ 2) ≤ ρ ^ 2 * zone3Eu2R2 ρ (W1 f) |E f| := by
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := E_T_sub_E_sq_le hrho_abs f
  rw [zone3Eu2R2, zone3DeltaRem_abs_eq_25_256 hf]
  exact hsq

private lemma E_T_sub_E_pow3_le_abs_mu_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    |E (fun x => (T ρ f x - E f) ^ 3)| ≤ ρ ^ 2 * zone3Eu3R2 ρ (maxFc1 f) (W1 f) |E f| := by
  have h3 := E_T_sub_E_pow3_le_25_256 hρ0 hρ1 hf
  have hdel : zone3DeltaRem (W1 f) |E f| = zone3DeltaRem (W1 f) (E f) := by
    unfold zone3DeltaRem; rw [sq_abs]
  unfold zone3Eu3R2
  dsimp only
  rw [hdel]
  exact h3

private lemma E_T_sub_E_abs_pow5_le_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    |E (fun x => (T ρ f x - E f) ^ 5)| ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := by
  set U : (Fin n → Bool) → ℝ := fun x => T ρ f x - E f
  have hU4 := E_T_sub_E_pow4_le_25_256 hρ0 hρ1 hf
  have hU6 := E_T_sub_E_pow6_le_25_256 hρ0 hρ1 hf
  have hcs : E (fun x => U x ^ 2 * |U x| ^ 3) ^ 2 ≤ E (fun x => U x ^ 4) * E (fun x => U x ^ 6) := by
    have h := E_mul_sq_le (fun x => U x ^ 2) (fun x => |U x| ^ 3)
    have h1 : (fun x => (U x ^ 2) ^ 2) = fun x => U x ^ 4 := by funext x; ring
    have h2 : (fun x => (|U x| ^ 3) ^ 2) = fun x => U x ^ 6 := by
      funext x; rw [show (|U x| ^ 3) ^ 2 = (|U x| ^ 2) ^ 3 by ring, sq_abs]; ring
    rwa [h1, h2] at h
  have hnn : 0 ≤ E (fun x => U x ^ 2 * |U x| ^ 3) := E_nonneg_of_nonneg fun x => by positivity
  have hP2_nn : 0 ≤ zone3P2 ρ (maxFc1 f) (W1 f) |E f| := zone3P2_nonneg_25_256 _ _ _ _ hρ0.le (W1_nonneg f)
  have hP3_nn : 0 ≤ zone3P3 ρ (maxFc1 f) (W1 f) |E f| := zone3P3_nonneg_25_256 _ _ _ _ hρ0.le (W1_nonneg f)
  have hEu4_nn : 0 ≤ ρ ^ 2 * zone3Eu4R2 ρ (maxFc1 f) (W1 f) |E f| := by
    unfold zone3Eu4R2; positivity
  have hEu5_nn : 0 ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := by
    unfold zone3Eu5R2; positivity
  have hbound : E (fun x => U x ^ 2 * |U x| ^ 3) ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := by
    apply le_of_pow_le_pow (k := 2) (by norm_num) hnn hEu5_nn
    have hrhs_sq : (ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f|) ^ 2 =
        (ρ ^ 2 * zone3Eu4R2 ρ (maxFc1 f) (W1 f) |E f|) *
        (ρ ^ 2 * zone3Eu6R2 ρ (maxFc1 f) (W1 f) |E f|) := by
      unfold zone3Eu5R2 zone3Eu4R2 zone3Eu6R2
      rw [show (ρ ^ 2 * (ρ ^ 3 * Real.sqrt (zone3P2 ρ (maxFc1 f) (W1 f) |E f|) *
          Real.sqrt (zone3P3 ρ (maxFc1 f) (W1 f) |E f|))) ^ 2 =
          ρ ^ 10 * Real.sqrt (zone3P2 ρ (maxFc1 f) (W1 f) |E f|) ^ 2 *
          Real.sqrt (zone3P3 ρ (maxFc1 f) (W1 f) |E f|) ^ 2 by ring,
        Real.sq_sqrt hP2_nn, Real.sq_sqrt hP3_nn]
      ring
    rw [hrhs_sq]
    exact le_trans hcs (mul_le_mul hU4 hU6 (E_nonneg_of_nonneg fun _ => by positivity) hEu4_nn)
  calc |E (fun x => U x ^ 5)|
      ≤ E (fun x => |U x ^ 5|) := E_abs_le_E_abs _
    _ = E (fun x => U x ^ 2 * |U x| ^ 3) := by
        congr 1; funext x; rw [abs_pow, show |U x| ^ 5 = |U x| ^ 2 * |U x| ^ 3 by ring, sq_abs]
    _ ≤ ρ ^ 2 * zone3Eu5R2 ρ (maxFc1 f) (W1 f) |E f| := hbound

private lemma E_T_pow4_sub_mu4_le_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => T ρ f x ^ 4) - μ ^ 4 ≤ ρ ^ 2 * zone3Eu4MR2 ρ a W |μ| := by
  intro μ W a
  set U : (Fin n → Bool) → ℝ := fun x => T ρ f x - μ
  have hT_eq : ∀ x, T ρ f x = μ + U x := fun x => by dsimp [U]; ring
  have hexp : E (fun x => T ρ f x ^ 4) - μ ^ 4 =
      6 * μ ^ 2 * E (fun x => U x ^ 2) + 4 * μ * E (fun x => U x ^ 3) + E (fun x => U x ^ 4) := by
    have hfun : (fun x => T ρ f x ^ 4) =
        fun x => μ ^ 4 + 4 * μ ^ 3 * U x + 6 * μ ^ 2 * U x ^ 2 + 4 * μ * U x ^ 3 + U x ^ 4 := by
      funext x; rw [hT_eq x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_const, E_smul, E_smul, E_smul,
        E_T_sub_E_eq_zero_25_256 ρ f]
    ring
  have hU2 := E_T_sub_E_sq_le_zone3_25_256 hρ0 hρ1 hf
  have hU3 := E_T_sub_E_pow3_le_abs_mu_25_256 hρ0 hρ1 hf
  have hU4 := E_T_sub_E_pow4_le_25_256 hρ0 hρ1 hf
  have hm3 : 4 * μ * E (fun x => U x ^ 3) ≤ 4 * |μ| * (ρ ^ 2 * zone3Eu3R2 ρ a W |μ|) := by
    have hle := le_abs_self (4 * μ * E (fun x => U x ^ 3))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left hU3 (by positivity))
  have hm2 : 6 * μ ^ 2 * E (fun x => U x ^ 2) ≤ 6 * |μ| ^ 2 * (ρ ^ 2 * zone3Eu2R2 ρ W |μ|) := by
    rw [← sq_abs μ]
    exact mul_le_mul_of_nonneg_left hU2 (by positivity)
  rw [hexp]
  unfold zone3Eu4MR2
  linarith [hm2, hm3, hU4]

private lemma E_T_pow6_sub_mu6_le_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    let μ := E f
    let W := W1 f
    let a := maxFc1 f
    E (fun x => T ρ f x ^ 6) - μ ^ 6 ≤ ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| := by
  intro μ W a
  set U : (Fin n → Bool) → ℝ := fun x => T ρ f x - μ
  have hT_eq : ∀ x, T ρ f x = μ + U x := fun x => by dsimp [U]; ring
  have hexp : E (fun x => T ρ f x ^ 6) - μ ^ 6 =
      15 * μ ^ 4 * E (fun x => U x ^ 2) + 20 * μ ^ 3 * E (fun x => U x ^ 3) +
        15 * μ ^ 2 * E (fun x => U x ^ 4) + 6 * μ * E (fun x => U x ^ 5) + E (fun x => U x ^ 6) := by
    have hfun : (fun x => T ρ f x ^ 6) =
        fun x => μ ^ 6 + 6 * μ ^ 5 * U x + 15 * μ ^ 4 * U x ^ 2 + 20 * μ ^ 3 * U x ^ 3 +
          15 * μ ^ 2 * U x ^ 4 + 6 * μ * U x ^ 5 + U x ^ 6 := by
      funext x; rw [hT_eq x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_add, E_add, E_const,
        E_smul, E_smul, E_smul, E_smul, E_smul, E_T_sub_E_eq_zero_25_256 ρ f]
    ring
  have hU2 := E_T_sub_E_sq_le_zone3_25_256 hρ0 hρ1 hf
  have hU3 := E_T_sub_E_pow3_le_abs_mu_25_256 hρ0 hρ1 hf
  have hU4 := E_T_sub_E_pow4_le_25_256 hρ0 hρ1 hf
  have hU5 := E_T_sub_E_abs_pow5_le_25_256 hρ0 hρ1 hf
  have hU6 := E_T_sub_E_pow6_le_25_256 hρ0 hρ1 hf
  have hm2 : 15 * μ ^ 4 * E (fun x => U x ^ 2) ≤ 15 * |μ| ^ 4 * (ρ ^ 2 * zone3Eu2R2 ρ W |μ|) := by
    rw [show μ ^ 4 = |μ| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    exact mul_le_mul_of_nonneg_left hU2 (by positivity)
  have hm3 : 20 * μ ^ 3 * E (fun x => U x ^ 3) ≤ 20 * |μ| ^ 3 * (ρ ^ 2 * zone3Eu3R2 ρ a W |μ|) := by
    have hle := le_abs_self (20 * μ ^ 3 * E (fun x => U x ^ 3))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20), abs_pow] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left hU3 (by positivity))
  have hm4 : 15 * μ ^ 2 * E (fun x => U x ^ 4) ≤ 15 * |μ| ^ 2 * (ρ ^ 2 * zone3Eu4R2 ρ a W |μ|) := by
    rw [← sq_abs μ]
    exact mul_le_mul_of_nonneg_left hU4 (by positivity)
  have hm5 : 6 * μ * E (fun x => U x ^ 5) ≤ 6 * |μ| * (ρ ^ 2 * zone3Eu5R2 ρ a W |μ|) := by
    have hle := le_abs_self (6 * μ * E (fun x => U x ^ 5))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left hU5 (by positivity))
  rw [hexp]
  unfold zone3Eu6MR2
  linarith [hm2, hm3, hm4, hm5, hU6]

/-! ## 2. Near-Dictator Closure (`9/10 < a < 1`, `|μ| ≤ min (3/32) (24 ρ^2)`, `0 < ρ ≤ 25/256`) -/

private lemma T_zeroOne_eq_half_signed_z3 {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    T ρ g x = (1 + T ρ (fun y => 2 * g y - 1) x) / 2 := by
  have hfun : g = fun y => (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (2 * g y - 1) := by funext y; ring
  conv_lhs => rw [hfun, T_add, T_smul, T_smul, T_const]
  ring

private lemma T_zeroOne_bounds_z3 {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (x : Fin n → Bool) :
    0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hf : IsBoolean (fun y => 2 * g y - 1) := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded (fun y => 2 * g y - 1) := fun y => by rcases hf y with h | h <;> simp [h]
  have hT := abs_le.mp (abs_T_le_one hρ hfb x)
  rw [T_zeroOne_eq_half_signed_z3]
  exact ⟨by linarith, by linarith⟩

private lemma s1_eq_D_sub_one_z3 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SmallRhoV2Zone2.s1 c = Spec.D (2 * c - 1) - 1 := by
  have hμ : |2 * c - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := s1_eq_D_sub_one hμ
  have heq1 : (1 + (2 * c - 1)) / 2 = c := by ring
  have heq2 : (1 - (2 * c - 1)) / 2 = 1 - c := by ring
  rw [heq1, heq2] at h
  exact h

private lemma rhs_eq_sqrt2_sub_D {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) =
      Real.sqrt 2 - Spec.D ρ := by
  rw [D_eq_add_sqrt hρ]
  ring

private lemma s1_diff_eq_D_diff {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    let c := E g
    let f := fun y => 2 * g y - 1
    SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      Spec.D (E f) - E (fun x => Spec.D (T ρ f x)) := by
  intro c f
  have hc0 : 0 ≤ c := by
    dsimp [c]; rw [← E_const (ι := Fin n) 0]
    exact E_mono fun x => (isUnitInterval_of_isZeroOne hg x).1
  have hc1 : c ≤ 1 := by
    dsimp [c]; rw [← E_const (ι := Fin n) 1]
    exact E_mono fun x => (isUnitInterval_of_isZeroOne hg x).2
  have hEf : E f = 2 * c - 1 := by
    have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
    rw [hfun, E_add, E_smul, E_const]; dsimp [c]; ring
  have hT_eq : ∀ x, SmallRhoV2Zone2.s1 (T ρ g x) = Spec.D (T ρ f x) - 1 := fun x => by
    have hTb := T_zeroOne_bounds_z3 hρ hg x
    have hD := s1_eq_D_sub_one_z3 hTb.1 hTb.2
    have h2 : 2 * T ρ g x - 1 = T ρ f x := by
      rw [T_zeroOne_eq_half_signed_z3]; dsimp [f]; ring
    rwa [h2] at hD
  have hE_s1 : E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      E (fun x => Spec.D (T ρ f x)) - 1 := by
    have hfun : (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
        fun x => Spec.D (T ρ f x) + (-1 : ℝ) * 1 := by
      funext x; rw [hT_eq x]; ring
    rw [hfun, E_add, E_smul, E_const]; ring
  rw [s1_eq_D_sub_one_z3 hc0 hc1, hEf, hE_s1]; ring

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
      refine Finset.sum_bij (fun x _ => Function.update x i₀ b) (fun _ _ => by simp) ?_ ?_ (fun _ _ => rfl)
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hxb : x j = !b := by cases hx1 : x j <;> cases b <;> simp_all
          have hyb : y j = !b := by cases hy1 : y j <;> cases b <;> simp_all
          exact hxb.trans hyb.symm
        · simpa [Function.update, hj] using congrFun hxy j
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨Function.update y i₀ (!b), by simp, by funext j; by_cases hj : j = i₀ <;> simp [Function.update, hj, hy]⟩
    rw [hpart, h1, h2, two_mul]
  have hsum_all := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Fin n → Bool => x i₀ = true) f).symm
  have hnot_true : Finset.univ.filter (fun x : Fin n → Bool => ¬ x i₀ = true) =
      Finset.univ.filter (fun x : Fin n → Bool => x i₀ = false) := by ext x; simp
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
    funext j; by_cases hj : j = i₀ <;> simp [flip, Function.update, hj]
  have hsum : ∑ x : Fin n → Bool, sgn (x i₀) * g x =
      ∑ x : Fin n → Bool, sgn (flip x i₀) * g (flip x) :=
    (Fintype.sum_bijective flip hinv.bijective _ _ (fun _ => rfl)).symm
  have hneg : ∀ x, sgn (flip x i₀) * g (flip x) = -(sgn (x i₀) * g x) := fun x => by
    have hg' : g (flip x) = g x := hg x (!(x i₀))
    have hs : sgn (flip x i₀) = -sgn (x i₀) := by
      dsimp [flip]; simp only [Function.update_self]; cases x i₀ <;> simp [sgn]
    rw [hg', hs]; ring
  unfold E
  have heq : ∑ x : Fin n → Bool, sgn (x i₀) * g x = -∑ x : Fin n → Bool, sgn (x i₀) * g x := by
    calc ∑ x, sgn (x i₀) * g x = ∑ x, sgn (flip x i₀) * g (flip x) := hsum
      _ = ∑ x, -(sgn (x i₀) * g x) := Finset.sum_congr rfl fun x _ => hneg x
      _ = -∑ x, sgn (x i₀) * g x := Finset.sum_neg_distrib (f := fun x => sgn (x i₀) * g x)
  have hsum0 : ∑ x : Fin n → Bool, sgn (x i₀) * g x = 0 := by linarith
  simp [hsum0]

private lemma secS_indep {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    secS i₀ f (Function.update x i₀ b) = secS i₀ f x := by unfold secS; simp

private lemma secD_indep {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    secD i₀ f (Function.update x i₀ b) = secD i₀ f x := by unfold secD; simp

private lemma f_eq_secS_add_secD {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = secS i₀ f x + sgn (x i₀) * secD i₀ f x := by
  unfold secS secD
  cases hx : x i₀
  · have hu : Function.update x i₀ false = x := Function.update_eq_self_iff.mpr hx.symm
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]; rw [hu]; ring
  · have hu : Function.update x i₀ true = x := Function.update_eq_self_iff.mpr hx.symm
    simp only [sgn, ↓reduceIte, one_mul]; rw [hu]; ring

private lemma fc_singleton_eq_E_secD {n : ℕ} (i₀ : Fin n) (f : (Fin n → Bool) → ℝ) :
    fc f {i₀} = E (secD i₀ f) := by
  unfold fc; simp_rw [chi_singleton]
  have hsplit : ∀ x, f x * sgn (x i₀) = sgn (x i₀) * secS i₀ f x + secD i₀ f x := fun x => by
    conv_lhs => rw [f_eq_secS_add_secD i₀ f x]
    have hs2 : sgn (x i₀) * sgn (x i₀) = 1 := by cases x i₀ <;> simp [sgn]
    calc (secS i₀ f x + sgn (x i₀) * secD i₀ f x) * sgn (x i₀)
        = sgn (x i₀) * secS i₀ f x + (sgn (x i₀) * sgn (x i₀)) * secD i₀ f x := by ring
      _ = sgn (x i₀) * secS i₀ f x + secD i₀ f x := by rw [hs2, one_mul]
  simp_rw [hsplit, E_add]
  rw [flip_update_self i₀ (secS i₀ f) (secS_indep i₀ f), zero_add]

private lemma secS_cases {n : ℕ} (i₀ : Fin n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x : Fin n → Bool) :
    (secS i₀ f x = 1 ∨ secS i₀ f x = -1 ∨ secS i₀ f x = 0) ∧
    (secD i₀ f x = 1 ∨ secD i₀ f x = -1 ∨ secD i₀ f x = 0) ∧
    secS i₀ f x ^ 2 ≤ 1 - σ * secD i₀ f x ∧
    |secS i₀ f x| = secS i₀ f x ^ 2 := by
  unfold secS secD
  rcases hf (Function.update x i₀ true) with ht | ht <;>
    rcases hf (Function.update x i₀ false) with hf' | hf' <;>
    rcases hσ with rfl | rfl <;> rw [ht, hf'] <;> norm_num

private lemma E_secS_sq_le_one_sub_a {n : ℕ} (i₀ : Fin n) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (hmax : maxFc1 f = |fc f {i₀}|) :
    E (fun x => secS i₀ f x ^ 2) ≤ 1 - maxFc1 f := by
  let σ : ℝ := if 0 ≤ fc f {i₀} then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_eq : σ * fc f {i₀} = maxFc1 f := by
    rw [hmax]; dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hpt : ∀ x, secS i₀ f x ^ 2 ≤ 1 - σ * secD i₀ f x := fun x => (secS_cases i₀ hf σ hσ x).2.2.1
  calc E (fun x => secS i₀ f x ^ 2)
      ≤ E (fun x => 1 - σ * secD i₀ f x) := E_mono hpt
    _ = 1 - σ * E (secD i₀ f) := by
        simp_rw [sub_eq_add_neg, E_add, E_const]
        have : (fun x => -(σ * secD i₀ f x)) = fun x => (-σ) * secD i₀ f x := by funext x; ring
        rw [this, E_smul]; ring
    _ = 1 - maxFc1 f := by rw [← fc_singleton_eq_E_secD, hσ_eq]

private lemma E_mul_deg1Part {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    E (fun x => g x * deg1Part g x) = W1 g := by
  unfold deg1Part W1
  simp_rw [Finset.mul_sum, E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun x => g x * (fc g {i} * sgn (x i))) =
      fun x => fc g {i} * (g x * chi {i} x) := by funext x; rw [chi_singleton]; ring
  rw [heq, E_smul]; unfold fc; ring

private lemma T_indep_of_indep {n : ℕ} (ρ : ℝ) (i₀ : Fin n) {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x b, g (Function.update x i₀ b) = g x) (x : Fin n → Bool) (b : Bool) :
    T ρ g (Function.update x i₀ b) = T ρ g x := by
  unfold T
  have hcoord : ∀ y : Fin n → Bool,
      (∏ i, kfac ρ (Function.update x i₀ b i) (y i)) * g y =
        kfac ρ b (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := fun y => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => kfac ρ (Function.update x i₀ b i) (y i))
      (Finset.mem_univ i₀), Function.update_self]
    have hprod : ∏ i ∈ Finset.univ.erase i₀, kfac ρ (Function.update x i₀ b i) (y i) =
        ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod]
  have hcoord' : ∀ y : Fin n → Bool,
      (∏ i, kfac ρ (x i) (y i)) * g y =
        kfac ρ (x i₀) (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := fun y => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => kfac ρ (x i) (y i)) (Finset.mem_univ i₀)]
  simp_rw [hcoord, hcoord']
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
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; rw [hy]; ring
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ¬ y i₀ = true),
        k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
        k false * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
          (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => Function.update y i₀ true) (fun _ _ => by simp) ?_ ?_ ?_
      · intro y hy z hz hyz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
        funext j; by_cases hj : j = i₀
        · subst hj
          have hyf : y j = false := Bool.eq_false_iff.mpr hy
          have hzf : z j = false := Bool.eq_false_iff.mpr hz
          exact hyf.trans hzf.symm
        · simpa [Function.update, hj] using congrFun hyz j
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨Function.update z i₀ false, by simp, by funext j; by_cases hj : j = i₀ <;> simp [Function.update, hj, hz]⟩
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hyf : y i₀ = false := Bool.eq_false_iff.mpr hy
        have hgy : g (Function.update y i₀ true) = g y := hg y true
        have hp' : ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (Function.update y i₀ true i) =
            ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i) :=
          Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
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
    rw [← Finset.mul_prod_erase Finset.univ (fun i => kfac ρ (x i) (y i)) (Finset.mem_univ i₀)]; ring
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
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; rw [hy]; ring
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ¬ y i₀ = true),
        k (y i₀) * (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y =
        k false * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => y i₀ = true),
          (∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i)) * g y := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => Function.update y i₀ true) (fun _ _ => by simp) ?_ ?_ ?_
      · intro y hy z hz hyz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
        funext j; by_cases hj : j = i₀
        · subst hj
          have hyf : y j = false := Bool.eq_false_iff.mpr hy
          have hzf : z j = false := Bool.eq_false_iff.mpr hz
          exact hyf.trans hzf.symm
        · simpa [Function.update, hj] using congrFun hyz j
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨Function.update z i₀ false, by simp, by funext j; by_cases hj : j = i₀ <;> simp [Function.update, hj, hz]⟩
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hyf : y i₀ = false := Bool.eq_false_iff.mpr hy
        have hgy : g (Function.update y i₀ true) = g y := hg y true
        have hp' : ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (Function.update y i₀ true i) =
            ∏ i ∈ Finset.univ.erase i₀, kfac ρ (x i) (y i) :=
          Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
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
  have hexp : (fun x => (g x - E g) ^ 2) = fun x => g x ^ 2 + (-2 * E g) * g x + E g ^ 2 := by
    funext x; ring
  rw [hexp, E_add, E_add, E_smul, E_const]; ring

private lemma Var_le_E_sub_const_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (c : ℝ) :
    Var g ≤ E (fun x => (g x - c) ^ 2) := by
  rw [Var_eq_E_sub_sq]
  have hexp : (fun x => (g x - c) ^ 2) =
      fun x => (g x - E g) ^ 2 + 2 * (E g - c) * (g x - E g) + (E g - c) ^ 2 := by funext x; ring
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
        have hvar : Var g = W1 g + remEnergy g := by unfold Var; linarith [parseval_sq g]
        rw [hvar]; ring

private lemma near_dictator_varTs2_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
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

private lemma near_dictator_W1d_and_remd_25_256 {n : ℕ} (i₀ : Fin n)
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

private lemma near_dictator_varTd2_25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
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
  obtain ⟨hW1d', hrem_d⟩ := near_dictator_W1d_and_remd_25_256 i₀ hf σ hσ hσ_eq hα0 hα1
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

private lemma near_dictator_delta_and_varU2_25_256 {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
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
  have hμ_le_α : |μ| ≤ α := by
    have hE_abs : |E s| ≤ E (fun x => |s x|) := by
      unfold E
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card (Fin n))]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have heq : E (fun x => |s x|) = E (fun x => s x ^ 2) := by
      congr 1; funext x; exact (secS_cases i₀ hf σ hσ x).2.2.2
    rw [← hEs_eq]
    linarith only [hE_abs, heq, hs_sq_le]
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
    near_dictator_varTs2_25_256 hρ0 hρ1 i₀ f α hs_sq_le
  have hVarTd2 : Var (fun x => T ρ d x ^ 2) ≤ 4 * ρ ^ 2 * α :=
    near_dictator_varTd2_25_256 hρ0 hρ1 i₀ hf σ hσ hσ_eq ha_lt ha_gt
  refine ⟨hμ_le_α, hδ_ex, ?_⟩
  rw [hVar_split]
  have h2VarTd2 : 2 * ρ ^ 4 * Var (fun x => T ρ d x ^ 2) ≤ 8 * ρ ^ 6 * α := by
    calc 2 * ρ ^ 4 * Var (fun x => T ρ d x ^ 2)
        ≤ 2 * ρ ^ 4 * (4 * ρ ^ 2 * α) := mul_le_mul_of_nonneg_left hVarTd2 (by positivity)
      _ = 8 * ρ ^ 6 * α := by ring
  linarith only [hVarA_split, hVarTs2, h2VarTd2, hEB2]

private lemma zone3_near_dictator_cert_ineq_25_256 :
    (3 / 160 : ℝ) + (27 / 100 : ℝ) *
      (5329 / 32768 + 8 * (25 / 256 : ℝ) ^ 4 + 3 / 8 + 4 * (25 / 256 : ℝ) ^ 2) <
      (1 / 8 : ℝ) * Real.sqrt 2 * (1 - (25 / 256 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10)) := by
  have hs2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt (3 / 10) < (548 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (1 / 8 : ℝ) * (1414 / 1000) * (1 - (25 / 256 : ℝ) ^ 2) * (19 / 10 - 548 / 1000) <
      (1 / 8 : ℝ) * Real.sqrt 2 * (1 - (25 / 256 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10)) := by
    nlinarith
  have h2 : (3 / 160 : ℝ) + (27 / 100 : ℝ) *
      (5329 / 32768 + 8 * (25 / 256 : ℝ) ^ 4 + 3 / 8 + 4 * (25 / 256 : ℝ) ^ 2) <
      (1 / 8 : ℝ) * (1414 / 1000) * (1 - (25 / 256 : ℝ) ^ 2) * (19 / 10 - 548 / 1000) := by
    norm_num
  linarith

private lemma zone3_near_dictator_cert_sound_25_256 {ρ α μ δ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 10)
    (hμ_bound : |μ| ≤ 3 / 32)
    (hμ_rho : |μ| ≤ 24 * ρ ^ 2) (hμ_α : |μ| ≤ α)
    (hδ : α * (2 - α - Real.sqrt (3 * α)) ≤ δ)
    (hm2_nn : 0 ≤ μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ) :
    let m2Ub := μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ
    let varU2 :=
      2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 +
        8 * ρ ^ 6 * α + 4 * ρ ^ 2 * μ ^ 2 + 4 * ρ ^ 4 * α
    (27 / 100 : ℝ) * varU2 <
      (QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) := by
  intro m2Ub varU2
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hρ2_le : ρ ^ 2 ≤ (25 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
  have hμ2_le_rho : μ ^ 2 ≤ 24 * ρ ^ 2 * α := by
    calc μ ^ 2 = |μ| ^ 2 := (sq_abs μ).symm
      _ = |μ| * |μ| := sq |μ|
      _ ≤ (24 * ρ ^ 2) * α := mul_le_mul hμ_rho hμ_α (abs_nonneg μ) (by positivity)
  have hμ2_le : μ ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg μ) hμ_bound 2
  have hm2_sum : μ ^ 2 + ρ ^ 2 ≤ 1 / 16 := by nlinarith
  have hm2Ub_le : m2Ub ≤ μ ^ 2 + ρ ^ 2 := by
    have h1mr2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hξ_nn : 0 ≤ 2 - α - Real.sqrt (3 * α) := by
      have h3a : Real.sqrt (3 * α) ≤ Real.sqrt (3 / 10) := Real.sqrt_le_sqrt (by linarith)
      have hs310 : Real.sqrt (3 / 10) < 6 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hδ0 : 0 ≤ δ := le_trans (mul_nonneg hα0.le hξ_nn) hδ
    have : 0 ≤ ρ ^ 2 * (1 - ρ ^ 2) * δ := by positivity
    dsimp [m2Ub]; linarith
  have hdiff1 : ρ ^ 2 * (1 - ρ ^ 2) * δ / (4 * Real.sqrt 2) ≤
      QStab.omega m2Ub - QStab.omega (μ ^ 2 + ρ ^ 2) := by
    have hsub := QStab.omega_sub_ge hm2_nn hm2Ub_le (by linarith)
    have heq : (μ ^ 2 + ρ ^ 2) - m2Ub = ρ ^ 2 * (1 - ρ ^ 2) * δ := by
      dsimp [m2Ub]; ring
    rwa [heq] at hsub
  have hdiff2 : -(1 / 5 : ℝ) * μ ^ 2 * ρ ^ 2 ≤
      (QStab.omega (μ ^ 2 + ρ ^ 2) - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) :=
    omega_second_diff_lb (sq_nonneg μ) hρ2_pos.le hm2_sum
  have hgain_lb :
      (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ - (1 / 5 : ℝ) * μ ^ 2 ≤
        ((QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2))) / ρ ^ 2 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hfrac : (1 / 8 : ℝ) * Real.sqrt 2 = 1 / (4 * Real.sqrt 2) := by
      field_simp [hs2_pos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcomb : ρ ^ 2 * (1 - ρ ^ 2) * δ / (4 * Real.sqrt 2) - (1 / 5 : ℝ) * μ ^ 2 * ρ ^ 2 ≤
        (QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) := by
      linarith
    rw [le_div_iff₀ hρ2_pos]
    calc ((1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ - (1 / 5 : ℝ) * μ ^ 2) * ρ ^ 2
        = ρ ^ 2 * (1 - ρ ^ 2) * δ / (4 * Real.sqrt 2) - (1 / 5 : ℝ) * μ ^ 2 * ρ ^ 2 := by
          rw [hfrac]; ring
      _ ≤ (QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2)) := hcomb
  have hmax_le : max 0 (α - μ ^ 2) ≤ α := max_le hα0.le (by linarith [sq_nonneg μ])
  have hsq_max_le : Real.sqrt (max 0 (α - μ ^ 2)) ≤ Real.sqrt α := Real.sqrt_le_sqrt hmax_le
  have hsq_term :
      2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 ≤
        (5329 / 32768 : ℝ) * α * ρ ^ 2 := by
    have hsqa_le : Real.sqrt α ≤ 1 / 3 := by
      have h1 : Real.sqrt α ≤ Real.sqrt (1 / 10) := Real.sqrt_le_sqrt hα1
      have h2 : Real.sqrt (1 / 10 : ℝ) < 1 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hinner : 3 * ρ * Real.sqrt α + 2 * |μ| ≤ 73 / 256 := by
      have h3r : 3 * ρ * Real.sqrt α ≤ 3 * (25 / 256) * (1 / 3) := by
        nlinarith [Real.sqrt_nonneg α]
      linarith [hμ_bound]
    have hmul : 3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2)) ≤
        (73 / 256 : ℝ) * ρ * Real.sqrt α := by
      have ha_term : 3 * ρ ^ 2 * max 0 (α - μ ^ 2) ≤ 3 * ρ ^ 2 * α :=
        mul_le_mul_of_nonneg_left hmax_le (by positivity)
      have hb_term : 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2)) ≤ 2 * |μ| * ρ * Real.sqrt α :=
        mul_le_mul_of_nonneg_left hsq_max_le (by positivity)
      have hsqa2 : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα0.le
      calc 3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))
          ≤ 3 * ρ ^ 2 * α + 2 * |μ| * ρ * Real.sqrt α := by linarith
        _ = (3 * ρ * Real.sqrt α + 2 * |μ|) * (ρ * Real.sqrt α) := by
            nlinarith [hsqa2]
        _ ≤ (73 / 256 : ℝ) * (ρ * Real.sqrt α) :=
            mul_le_mul_of_nonneg_right hinner (by positivity)
        _ = (73 / 256 : ℝ) * ρ * Real.sqrt α := by ring
    have hsq_pos : 0 ≤ 3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2)) := by
      positivity
    have h2 := pow_le_pow_left₀ hsq_pos hmul 2
    have hsqa : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
    calc 2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2
        ≤ 2 * ((73 / 256 : ℝ) * ρ * Real.sqrt α) ^ 2 := by linarith
      _ = (5329 / 32768 : ℝ) * α * ρ ^ 2 := by
          rw [mul_pow, mul_pow, hsqa]; ring
  have hvar_ub : varU2 ≤
      α * ρ ^ 2 * (5329 / 32768 + 8 * (25 / 256 : ℝ) ^ 4 + 3 / 8 + 4 * (25 / 256 : ℝ) ^ 2) := by
    have hμ2_le_α : μ ^ 2 ≤ (3 / 32 : ℝ) * α := by
      calc μ ^ 2 = |μ| * |μ| := by rw [← sq_abs, sq]
        _ ≤ (3 / 32 : ℝ) * α := mul_le_mul hμ_bound hμ_α (abs_nonneg μ) (by norm_num)
    have h4mu : 4 * ρ ^ 2 * μ ^ 2 ≤ (3 / 8 : ℝ) * α * ρ ^ 2 := by nlinarith
    have h8r6 : 8 * ρ ^ 6 * α ≤ 8 * (25 / 256 : ℝ) ^ 4 * α * ρ ^ 2 := by
      have hr4 : ρ ^ 4 ≤ (25 / 256 : ℝ) ^ 4 := pow_le_pow_left₀ hρ0.le hρ1 4
      calc 8 * ρ ^ 6 * α = 8 * ρ ^ 4 * (α * ρ ^ 2) := by ring
        _ ≤ 8 * (25 / 256 : ℝ) ^ 4 * (α * ρ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr4 (by norm_num)) (by positivity)
        _ = 8 * (25 / 256 : ℝ) ^ 4 * α * ρ ^ 2 := by ring
    have h4r4 : 4 * ρ ^ 4 * α ≤ 4 * (25 / 256 : ℝ) ^ 2 * α * ρ ^ 2 := by
      calc 4 * ρ ^ 4 * α = 4 * ρ ^ 2 * (α * ρ ^ 2) := by ring
        _ ≤ 4 * (25 / 256 : ℝ) ^ 2 * (α * ρ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2_le (by norm_num)) (by positivity)
        _ = 4 * (25 / 256 : ℝ) ^ 2 * α * ρ ^ 2 := by ring
    dsimp [varU2]
    linarith [hsq_term, h8r6, h4mu, h4r4]
  have hmu_loss : (1 / 5 : ℝ) * μ ^ 2 ≤ (3 / 160 : ℝ) * α := by
    have hμ2_le_α : μ ^ 2 ≤ (3 / 32 : ℝ) * α := by
      calc μ ^ 2 = |μ| * |μ| := by rw [← sq_abs, sq]
        _ ≤ (3 / 32 : ℝ) * α := mul_le_mul hμ_bound hμ_α (abs_nonneg μ) (by norm_num)
    linarith
  have hxi_lb : 19 / 10 - Real.sqrt (3 / 10) ≤ 2 - α - Real.sqrt (3 * α) := by
    have hsq : Real.sqrt (3 * α) ≤ Real.sqrt (3 / 10) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hcert := zone3_near_dictator_cert_ineq_25_256
  have hnd_gain_lb :
      α * ((1 / 8 : ℝ) * Real.sqrt 2 * (1 - (25 / 256 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10))) ≤
        (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ := by
    have h1r : 1 - (25 / 256 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by linarith
    have hxi_pos : 0 ≤ 19 / 10 - Real.sqrt (3 / 10) := by
      have : Real.sqrt (3 / 10) < 6 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hα_xi : α * (19 / 10 - Real.sqrt (3 / 10)) ≤ δ :=
      le_trans (mul_le_mul_of_nonneg_left hxi_lb hα0.le) hδ
    have hs2_pos : 0 ≤ (1 / 8 : ℝ) * Real.sqrt 2 := by positivity
    calc α * ((1 / 8 : ℝ) * Real.sqrt 2 * (1 - (25 / 256 : ℝ) ^ 2) * (19 / 10 - Real.sqrt (3 / 10)))
        = (1 / 8 : ℝ) * Real.sqrt 2 * (1 - (25 / 256 : ℝ) ^ 2) * (α * (19 / 10 - Real.sqrt (3 / 10))) := by ring
      _ ≤ (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ := by
          refine mul_le_mul ?_ hα_xi (mul_nonneg hα0.le hxi_pos) (by positivity)
          exact mul_le_mul_of_nonneg_left h1r hs2_pos
  have htotal :
      (27 / 100 : ℝ) * varU2 / ρ ^ 2 + (1 / 5 : ℝ) * μ ^ 2 <
        (1 / 8 : ℝ) * Real.sqrt 2 * (1 - ρ ^ 2) * δ := by
    have hvar_div : (27 / 100 : ℝ) * varU2 / ρ ^ 2 ≤
        α * ((27 / 100 : ℝ) *
          (5329 / 32768 + 8 * (25 / 256 : ℝ) ^ 4 + 3 / 8 + 4 * (25 / 256 : ℝ) ^ 2)) := by
      rw [div_le_iff₀ hρ2_pos]
      calc (27 / 100 : ℝ) * varU2
          ≤ (27 / 100 : ℝ) * (α * ρ ^ 2 *
              (5329 / 32768 + 8 * (25 / 256 : ℝ) ^ 4 + 3 / 8 + 4 * (25 / 256 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hvar_ub (by norm_num)
        _ = α * ((27 / 100 : ℝ) *
              (5329 / 32768 + 8 * (25 / 256 : ℝ) ^ 4 + 3 / 8 + 4 * (25 / 256 : ℝ) ^ 2)) * ρ ^ 2 := by ring
    have hlt := mul_lt_mul_of_pos_left hcert hα0
    linarith
  have hdiv_lt : (27 / 100 : ℝ) * varU2 / ρ ^ 2 <
      ((QStab.omega m2Ub - QStab.omega (ρ ^ 2)) + (Real.sqrt 2 - QStab.omega (μ ^ 2))) / ρ ^ 2 := by
    linarith
  exact (div_lt_div_iff_of_pos_right hρ2_pos).mp hdiv_lt

private theorem zone3c_near_dictator_core_25_256 {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hmu_bound : |2 * E g - 1| ≤ 3 / 32)
    (hmu_le : |2 * E g - 1| ≤ 24 * ρ ^ 2)
    (ha_gt : 9 / 10 < maxFc1 (fun y => 2 * g y - 1))
    (ha_lt : maxFc1 (fun y => 2 * g y - 1) < 1) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded f := fun y => by rcases hf y with h | h <;> simp [h]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hEf : E f = 2 * E g - 1 := by
    have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
    rw [hfun, E_add, E_smul, E_const]; ring
  set μ := E f
  have hμ_bnd : |μ| ≤ 3 / 32 := by rwa [hEf]
  have hμ_rho : |μ| ≤ 24 * ρ ^ 2 := by rwa [hEf]
  set α := 1 - maxFc1 f
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α ≤ 1 / 10 := by dsimp [α]; linarith
  obtain ⟨hμ_α, ⟨δ, hδ, hm2_le, hm2_nn⟩, hvar⟩ :=
    near_dictator_delta_and_varU2_25_256 hn hρ0 hρ1 hf ha_gt ha_lt
  set m2Ub := μ ^ 2 + ρ ^ 2 - ρ ^ 2 * (1 - ρ ^ 2) * δ
  set varU2 :=
    2 * (3 * ρ ^ 2 * max 0 (α - μ ^ 2) + 2 * |μ| * ρ * Real.sqrt (max 0 (α - μ ^ 2))) ^ 2 +
      8 * ρ ^ 6 * α + 4 * ρ ^ 2 * μ ^ 2 + 4 * ρ ^ 4 * α
  have hcert := zone3_near_dictator_cert_sound_25_256 hρ0 hρ1 hα0 hα1 hμ_bnd hμ_rho hμ_α hδ hm2_nn
  dsimp only at hcert
  set m := E (fun x => T ρ f x ^ 2)
  have hm0 : 0 ≤ m := by
    rw [← E_const (ι := Fin n) 0]; exact E_mono fun _ => sq_nonneg _
  have hm2Ub_ub : m2Ub ≤ 1 / 16 := by
    have hμ2 : μ ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg μ) hμ_bnd 2
    have hr2 : ρ ^ 2 ≤ (25 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
    have h1mr2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hξ : 0 ≤ 2 - α - Real.sqrt (3 * α) := by
      have hs : Real.sqrt (3 * α) ≤ 6 / 10 := by
        rw [Real.sqrt_le_iff]; constructor <;> linarith
      linarith
    have hδ0 : 0 ≤ δ := le_trans (mul_nonneg hα0.le hξ) hδ
    have : 0 ≤ ρ ^ 2 * (1 - ρ ^ 2) * δ := by positivity
    dsimp [m2Ub]; linarith
  have hm_le_ub : m ≤ m2Ub := hm2_le
  have hm16 : m ≤ 1 / 16 := le_trans hm_le_ub hm2Ub_ub
  have hpt : ∀ x, omega m + omegaDeriv m * (T ρ f x ^ 2 - m) -
      27 / 100 * (T ρ f x ^ 2 - m) ^ 2 ≤ Spec.D (T ρ f x) := by
    intro x
    have hT := abs_T_le_one hrho_abs hfb x
    have hT2_ub : T ρ f x ^ 2 ≤ 1 := by
      rw [← sq_abs (T ρ f x)]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hT 2
    rw [D_eq_omega_sq]
    exact omega_quadratic_minorant hm0 hm16 (sq_nonneg _) hT2_ub
  have hE_pt := E_mono hpt
  have hE_diff : E (fun x => T ρ f x ^ 2 - m) = 0 := by
    have hfun : (fun x => T ρ f x ^ 2 - m) = fun x => T ρ f x ^ 2 + (-m) * 1 := by
      funext x; ring
    rw [hfun, E_add, E_smul, E_const]; dsimp [m]; ring
  have hE_lhs : E (fun x => omega m + omegaDeriv m * (T ρ f x ^ 2 - m) -
      27 / 100 * (T ρ f x ^ 2 - m) ^ 2) =
      omega m - (27 / 100 : ℝ) * Var (fun x => T ρ f x ^ 2) := by
    have hfun : (fun x => omega m + omegaDeriv m * (T ρ f x ^ 2 - m) -
        27 / 100 * (T ρ f x ^ 2 - m) ^ 2) =
        fun x => omega m + omegaDeriv m * (T ρ f x ^ 2 - m) +
          (-(27 / 100 : ℝ)) * (T ρ f x ^ 2 - m) ^ 2 := by
      funext x; ring
    have hvar_eq : E (fun x => (T ρ f x ^ 2 - m) ^ 2) = Var (fun x => T ρ f x ^ 2) := by
      have hsq : (fun x => (T ρ f x ^ 2 - m) ^ 2) =
          fun x => (T ρ f x ^ 2) ^ 2 + (-2 * m) * T ρ f x ^ 2 + m ^ 2 * 1 := by
        funext x; ring
      rw [hsq, E_add, E_add, E_smul, E_smul, E_const]
      unfold Var; dsimp [m]; ring
    rw [hfun, E_add, E_add, E_const, E_smul, E_smul, hE_diff, hvar_eq]
    ring
  rw [hE_lhs] at hE_pt
  have hm_omega : omega m2Ub ≤ omega m := by
    have hsub := omega_sub_ge hm0 hm_le_ub (by linarith)
    have hden_pos : 0 ≤ (m2Ub - m) / (4 * Real.sqrt 2) :=
      div_nonneg (sub_nonneg.mpr hm_le_ub) (by positivity)
    linarith
  have hD_lb : omega m2Ub - (27 / 100 : ℝ) * varU2 ≤ E (fun x => Spec.D (T ρ f x)) := by
    linarith
  rw [s1_diff_eq_D_diff hrho_abs hg, rhs_eq_sqrt2_sub_D hrho_abs]
  change Spec.D μ - E (fun x => Spec.D (T ρ f x)) < Real.sqrt 2 - Spec.D ρ
  rw [D_eq_omega_sq μ, D_eq_omega_sq ρ]
  linarith

/-! ## 3. Zone 3 Bulk Certificate Lifting (`ρ ≤ 25/256`) -/

noncomputable def zone3BulkGain25_256 (ρ a W μ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ((1 - (25 / 256 : ℝ) ^ 2) * zone3DeltaRemEff a W μ + ρ ^ 2 * μ ^ 2)

private lemma zone3_bulk_loss_mono_25_256 {r1 r2 a W μ : ℝ}
    (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2) (_ha : 0 ≤ a) (hW : a ^ 2 ≤ W) (hμ : 0 ≤ μ) :
    zone3BulkLoss r1 a W μ ≤ zone3BulkLoss r2 a W μ := by
  have hW0 : 0 ≤ W := le_trans (sq_nonneg a) hW
  have hdel : 0 ≤ zone3DeltaRem W μ := le_max_left _ _
  have hsqW : 0 ≤ Real.sqrt W := Real.sqrt_nonneg _
  have hsqD : 0 ≤ Real.sqrt (zone3DeltaRem W μ) := Real.sqrt_nonneg _
  have hE2 : 0 ≤ zone3E2 a W := le_max_left _ _
  have hE3 : 0 ≤ zone3E3 a W := le_max_left _ _
  have hr2_le : r1 ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ hr1 hr12 2
  have hr3_le : r1 ^ 3 ≤ r2 ^ 3 := pow_le_pow_left₀ hr1 hr12 3
  have hr4_le : r1 ^ 4 ≤ r2 ^ 4 := pow_le_pow_left₀ hr1 hr12 4
  have hP2_le : zone3P2 r1 a W μ ≤ zone3P2 r2 a W μ := by
    unfold zone3P2
    have hk2 : 3 * r1 * Real.sqrt (zone3DeltaRem W μ) ≤ 3 * r2 * Real.sqrt (zone3DeltaRem W μ) := by nlinarith
    have hk2_nn : 0 ≤ 3 * r1 * Real.sqrt (zone3DeltaRem W μ) := by positivity
    have hk2_2 := pow_le_pow_left₀ hk2_nn hk2 2
    have hk2_3 := pow_le_pow_left₀ hk2_nn hk2 3
    have hk2_4 := pow_le_pow_left₀ hk2_nn hk2 4
    have hcross : 4 * r1 ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) ≤
        4 * r2 ^ 2 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 ≤
        6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hk2_2 (by positivity)
    have h4 : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 ≤
        4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hk2_3 (by positivity)
    linarith
  have hP3_le : zone3P3 r1 a W μ ≤ zone3P3 r2 a W μ := by
    unfold zone3P3
    have hk3 : 5 * r1 * Real.sqrt (zone3DeltaRem W μ) ≤ 5 * r2 * Real.sqrt (zone3DeltaRem W μ) := by nlinarith
    have hk3_nn : 0 ≤ 5 * r1 * Real.sqrt (zone3DeltaRem W μ) := by positivity
    have hk3_2 := pow_le_pow_left₀ hk3_nn hk3 2
    have hk3_3 := pow_le_pow_left₀ hk3_nn hk3 3
    have hk3_4 := pow_le_pow_left₀ hk3_nn hk3 4
    have hk3_5 := pow_le_pow_left₀ hk3_nn hk3 5
    have hk3_6 := pow_le_pow_left₀ hk3_nn hk3 6
    have hc1 : 6 * r1 ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) ≤
        6 * r2 ^ 2 * ((25 : ℝ) * W ^ 2 * Real.sqrt W * Real.sqrt (zone3DeltaRem W μ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hc2 : 15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 ≤
        15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 4 * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hk3_2 (by positivity)
    have hc3 : 20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 ≤
        20 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 3 * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hk3_3 (by positivity)
    have hc4 : 15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 4 ≤
        15 * ((1571 / 1000 : ℝ) * Real.sqrt W) ^ 2 * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 4 :=
      mul_le_mul_of_nonneg_left hk3_4 (by positivity)
    have hc5 : 6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * r1 * Real.sqrt (zone3DeltaRem W μ)) ^ 5 ≤
        6 * ((1571 / 1000 : ℝ) * Real.sqrt W) * (5 * r2 * Real.sqrt (zone3DeltaRem W μ)) ^ 5 :=
      mul_le_mul_of_nonneg_left hk3_5 (by positivity)
    linarith
  have hP2_nn : 0 ≤ zone3P2 r1 a W μ := zone3P2_nonneg_25_256 r1 a W μ hr1 hW0
  have hP3_nn : 0 ≤ zone3P3 r1 a W μ := zone3P3_nonneg_25_256 r1 a W μ hr1 hW0
  have hEu2 : zone3Eu2R2 r1 W μ ≤ zone3Eu2R2 r2 W μ := by
    unfold zone3Eu2R2
    have := mul_le_mul_of_nonneg_right hr2_le hdel
    linarith
  have hEu3 : zone3Eu3R2 r1 a W μ ≤ zone3Eu3R2 r2 a W μ := by
    unfold zone3Eu3R2
    have hWa4 : 0 ≤ Real.sqrt (W ^ 2 - a ^ 4) := Real.sqrt_nonneg _
    have ht1 : 3 * r1 ^ 2 * (Real.sqrt 2 * Real.sqrt (W ^ 2 - a ^ 4) * Real.sqrt (zone3DeltaRem W μ)) ≤
        3 * r2 ^ 2 * (Real.sqrt 2 * Real.sqrt (W ^ 2 - a ^ 4) * Real.sqrt (zone3DeltaRem W μ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have ht2 : 9 * Real.sqrt (Real.sqrt 3) * r1 ^ 3 * Real.sqrt W * zone3DeltaRem W μ ≤
        9 * Real.sqrt (Real.sqrt 3) * r2 ^ 3 * Real.sqrt W * zone3DeltaRem W μ := by
      have h1 : 9 * Real.sqrt (Real.sqrt 3) * r1 ^ 3 ≤ 9 * Real.sqrt (Real.sqrt 3) * r2 ^ 3 :=
        mul_le_mul_of_nonneg_left hr3_le (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hsqW) hdel
    have ht3 : 9 * r1 ^ 4 * (zone3DeltaRem W μ * Real.sqrt (zone3DeltaRem W μ)) ≤
        9 * r2 ^ 4 * (zone3DeltaRem W μ * Real.sqrt (zone3DeltaRem W μ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hEu4 : zone3Eu4R2 r1 a W μ ≤ zone3Eu4R2 r2 a W μ := by
    unfold zone3Eu4R2
    exact mul_le_mul hr2_le hP2_le hP2_nn (by positivity)
  have hEu5 : zone3Eu5R2 r1 a W μ ≤ zone3Eu5R2 r2 a W μ := by
    unfold zone3Eu5R2
    have hr2 : 0 ≤ r2 := le_trans hr1 hr12
    have hs2 := Real.sqrt_le_sqrt hP2_le
    have hs3 := Real.sqrt_le_sqrt hP3_le
    have h1 : r1 ^ 3 * Real.sqrt (zone3P2 r1 a W μ) ≤ r2 ^ 3 * Real.sqrt (zone3P2 r2 a W μ) :=
      mul_le_mul hr3_le hs2 (Real.sqrt_nonneg _) (pow_nonneg hr2 3)
    exact mul_le_mul h1 hs3 (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hr2 3) (Real.sqrt_nonneg _))
  have hEu6 : zone3Eu6R2 r1 a W μ ≤ zone3Eu6R2 r2 a W μ := by
    unfold zone3Eu6R2
    exact mul_le_mul hr4_le hP3_le hP3_nn (by positivity)
  have hEu4M : zone3Eu4MR2 r1 a W μ ≤ zone3Eu4MR2 r2 a W μ := by
    unfold zone3Eu4MR2
    have t1 := mul_le_mul_of_nonneg_left hEu2 (by positivity : (0 : ℝ) ≤ 6 * μ ^ 2)
    have t2 := mul_le_mul_of_nonneg_left hEu3 (by positivity : (0 : ℝ) ≤ 4 * μ)
    linarith
  have hEu6M : zone3Eu6MR2 r1 a W μ ≤ zone3Eu6MR2 r2 a W μ := by
    unfold zone3Eu6MR2
    have t1 := mul_le_mul_of_nonneg_left hEu2 (by positivity : (0 : ℝ) ≤ 15 * μ ^ 4)
    have t2 := mul_le_mul_of_nonneg_left hEu3 (by positivity : (0 : ℝ) ≤ 20 * μ ^ 3)
    have t3 := mul_le_mul_of_nonneg_left hEu4 (by positivity : (0 : ℝ) ≤ 15 * μ ^ 2)
    have t4 := mul_le_mul_of_nonneg_left hEu5 (by positivity : (0 : ℝ) ≤ 6 * μ)
    linarith
  have hEu6Full : zone3Eu6R2Full r1 a W μ ≤ zone3Eu6R2Full r2 a W μ := by
    unfold zone3Eu6R2Full
    have t1 := mul_le_mul_of_nonneg_left hr2_le (by positivity : (0 : ℝ) ≤ 576 * μ ^ 4)
    linarith
  have htau0 : 0 ≤ QStab.tau3 := QStab.tau3_nonneg_le_tauU.1
  unfold zone3BulkLoss
  have b1 := mul_le_mul_of_nonneg_left hEu4M (by norm_num : (0 : ℝ) ≤ 5 / 128)
  have b2 := mul_le_mul_of_nonneg_left hEu6M (by norm_num : (0 : ℝ) ≤ 21 / 1024)
  have b3 := mul_le_mul_of_nonneg_left hEu6Full htau0
  linarith

section Zone3BulkCert25_256

open MflKernelCert MflRegimeCertSound

private def treeZone3LeafBoundsOk25_256
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat) :
    SplitTree2D → Bool
  | .leaf =>
      (x0d != 0) && (x1d != 0) && (y0d != 0) && (y1d != 0) &&
      decide (0 ≤ x0n) && decide (0 ≤ y0n) &&
      decide (x0n * 40 ≤ 27 * (x0d : Int)) &&
      decide (y0n * (y1d : Int) * 8 + (y0d : Int) * (y1d : Int) ≤ y1n * (y0d : Int) * 8) &&
      decide ((y1d : Int) ≤ 2 * y1n) &&
      decide (y1n ≤ (y1d : Int))
  | .splitX mn md l r =>
      (md != 0) &&
      treeZone3LeafBoundsOk25_256 x0n x0d mn md y0n y0d y1n y1d l &&
      treeZone3LeafBoundsOk25_256 mn md x1n x1d y0n y0d y1n y1d r
  | .splitY mn md l r =>
      (md != 0) &&
      treeZone3LeafBoundsOk25_256 x0n x0d x1n x1d y0n y0d mn md l &&
      treeZone3LeafBoundsOk25_256 x0n x0d x1n x1d mn md y1n y1d r

private lemma treeZone3Bulk_bounds_ok :
    treeZone3LeafBoundsOk25_256 0 1 9 10 0 1 1 1 treeZone3Bulk = true := by
  rfl

private lemma verifySplitTree2D_leaf_sound_25_256
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ x0n x0d x1n x1d y0n y0d y1n y1d,
      let bx := ballOfInterval x0n x0d x1n x1d
      let by_ := ballOfInterval y0n y0d y1n y1d
      x0d ≠ 0 → x1d ≠ 0 → y0d ≠ 0 → y1d ≠ 0 →
      0 ≤ x0n → 0 ≤ y0n →
      (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40 →
      (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ) →
      1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ) →
      (y1n : ℝ) / (y1d : ℝ) ≤ 1 →
      bx.ok = true → by_.ok = true → pred bx by_ = true →
      ∀ x y : ℝ,
        (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
        (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
        P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : SplitTree2D)
    (hbnd : treeZone3LeafBoundsOk25_256 x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (ht : verifySplitTree2D pred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf =>
    unfold verifySplitTree2D at ht
    dsimp only at ht
    set bx := ballOfInterval x0n x0d x1n x1d
    set by_ := ballOfInterval y0n y0d y1n y1d
    split_ifs at ht with hbad
    have hok : bx.ok = true ∧ by_.ok = true := by
      simpa [Bool.not_eq_true'] using hbad
    unfold treeZone3LeafBoundsOk25_256 at hbnd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hbnd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx0d, hx1d⟩, hy0d⟩, hy1d⟩, hx0n⟩, hy0n⟩, hx27⟩, hygap⟩, hyhalf⟩, hyone⟩ := hbnd
    have hx0d_pos : (0 : ℝ) < (x0d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0d)
    have hy0d_pos : (0 : ℝ) < (y0d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy0d)
    have hy1d_pos : (0 : ℝ) < (y1d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy1d)
    have hx27r : (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40 := by
      rw [div_le_iff₀ hx0d_pos]
      have h : (x0n : ℝ) * 40 ≤ 27 * (x0d : ℝ) := by exact_mod_cast hx27
      linarith
    have hygapr : (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ) := by
      have h : (y0n : ℝ) * (y1d : ℝ) * 8 + (y0d : ℝ) * (y1d : ℝ) ≤ (y1n : ℝ) * (y0d : ℝ) * 8 := by
        exact_mod_cast hygap
      rw [div_add_div _ _ hy0d_pos.ne' (by norm_num), div_le_div_iff₀ (by positivity) hy1d_pos]
      linarith
    have hyhalfr : 1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ) := by
      rw [le_div_iff₀ hy1d_pos]
      have h : (y1d : ℝ) ≤ 2 * (y1n : ℝ) := by exact_mod_cast hyhalf
      linarith
    have hyoner : (y1n : ℝ) / (y1d : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hy1d_pos]
      have h : (y1n : ℝ) ≤ (y1d : ℝ) := by exact_mod_cast hyone
      linarith
    exact hpred x0n x0d x1n x1d y0n y0d y1n y1d hx0d hx1d hy0d hy1d hx0n hy0n
      hx27r hygapr hyhalfr hyoner hok.1 hok.2 ht
  | splitX mn md l r ihl ihr =>
    unfold verifySplitTree2D at ht
    unfold treeZone3LeafBoundsOk25_256 at hbnd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hbnd
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d hbnd.1.2 hlr.1 x y hx0 hxm hy0 hy1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d hbnd.2 hlr.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
  | splitY mn md l r ihl ihr =>
    unfold verifySplitTree2D at ht
    unfold treeZone3LeafBoundsOk25_256 at hbnd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hbnd
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md hbnd.1.2 hlr.1 x y hx0 hx1 hy0 hym
    · exact ihr x0n x0d x1n x1d mn md y1n y1d hbnd.2 hlr.2 x y hx0 hx1 (le_of_not_ge hym) hy1

private lemma nat_sub_rad_le_of_nonneg_25_256 {b : Ball48} {x : ℝ}
    (hb : b.contains x) (hx : 0 ≤ x) :
    ((Nat.sub b.mid b.rad : Nat) : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hO : (0 : ℝ) ≤ (O48 : ℝ) := by unfold O48; norm_num
  have hsc := (Ball48.contains_iff_scaled b x).mp hb
  change ((b.mid - b.rad : Nat) : ℝ) ≤ x * (S48 : ℝ) + (O48 : ℝ)
  by_cases hle : b.rad ≤ b.mid
  · rw [Nat.cast_sub hle]
    linarith [hsc.2.1]
  · have h0 : b.mid - b.rad = 0 := Nat.sub_eq_zero_of_le (Nat.lt_of_not_le hle).le
    rw [h0, Nat.cast_zero]
    positivity

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

private lemma zero_rad_ball_contains_25_256 (m : Nat) (hok : Bool) (h : hok = true) :
    ({ mid := m, rad := 0, ok := hok } : Ball48).contains (((m : ℝ) - (O48 : ℝ)) / (S48 : ℝ)) := by
  rw [Ball48.contains_iff_scaled]
  have hS : (S48 : ℝ) ≠ 0 := by unfold S48; norm_num
  refine ⟨h, ?_, ?_⟩ <;> simp [div_mul_cancel₀ _ hS]

private lemma ofRat_nonneg_rad_le_one_25_256 {num : Int} {den : Nat} (hn : 0 ≤ num)
    (hok : (Ball48.ofRat num den).ok = true) :
    O48 ≤ (Ball48.ofRat num den).mid ∧ (Ball48.ofRat num den).rad ≤ 1 := by
  unfold Ball48.ofRat at hok ⊢
  by_cases hden : (den == 0) = true
  · simp [hden] at hok
  · have hnum : num ≥ 0 := hn
    simp only [hden, Bool.false_eq_true, ↓reduceIte, hnum, nat_add_eq, Nat.le_add_right, true_and]
    split_ifs <;> omega

private lemma ofRat_rad_le_one_25_256 (num : Int) (den : Nat) :
    (Ball48.ofRat num den).rad ≤ 1 := by
  unfold Ball48.ofRat
  by_cases hden : (den == 0) = true
  · simp [hden]
  · by_cases hnum : num ≥ 0
    · simp only [hden, Bool.false_eq_true, ↓reduceIte, hnum]
      split_ifs <;> simp
    · simp only [hden, Bool.false_eq_true, ↓reduceIte, hnum]
      split_ifs <;> simp

private lemma ballOfInterval_lo_ge_25_256 {x0n : Int} {x0d : Nat} {x1n : Int} {x1d : Nat}
    (hx0n : 0 ≤ x0n)
    (hok : (ballOfInterval x0n x0d x1n x1d).ok = true) :
    O48 ≤ (ballOfInterval x0n x0d x1n x1d).mid -
      (ballOfInterval x0n x0d x1n x1d).rad + 2 := by
  unfold ballOfInterval at hok ⊢
  dsimp only at hok ⊢
  set bLo := Ball48.ofRat x0n x0d
  set bHi := Ball48.ofRat x1n x1d
  split_ifs at hok ⊢ with hbad
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, not_or, not_lt] at hbad
  have hLoOk : bLo.ok = true := by by_contra h; simp [h] at hbad
  have hMidLe : bLo.mid ≤ bHi.mid := hbad.2
  have hLoM : O48 ≤ bLo.mid := (ofRat_nonneg_rad_le_one_25_256 hx0n hLoOk).1
  have hLoR : bLo.rad ≤ 1 := ofRat_rad_le_one_25_256 x0n x0d
  have hHiR : bHi.rad ≤ 1 := ofRat_rad_le_one_25_256 x1n x1d
  dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_max_eq]
  omega

private lemma ball48_sq_small_neg_contains_zero_25_256 {b : Ball48}
    (hok : b.ok = true) (hrad : b.rad = 0) (hmid_lt : b.mid < O48) (hsmall : O48 - b.mid ≤ 2) :
    (Ball48.sq b).contains 0 := by
  unfold Ball48.sq
  have hnot : (!b.ok) = false := by simp [hok]
  have hnotge : ¬ (b.mid ≥ O48) := by omega
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, hnotge, hrad, nat_add_eq, nat_sub_eq,
    nat_mul_eq, nat_div_eq, nat_mod_eq, Nat.add_zero, Nat.zero_le, Nat.sub_zero]
  have hS : 4 < S48 := by unfold S48; norm_num
  have hsq_lt : (O48 - b.mid) * (O48 - b.mid) < S48 := by nlinarith
  have hdiv0 : (O48 - b.mid) * (O48 - b.mid) / S48 = 0 := Nat.div_eq_of_lt hsq_lt
  rw [Ball48.contains_iff_scaled]
  dsimp only
  rw [hdiv0]
  have hle_nat :
      (0 + (0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1)) / 2 ≤
      ((0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1) - 0 + 1) / 2 := by
    split_ifs <;> omega
  have hle_real :
      (((0 + (0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1)) / 2 : Nat) : ℝ) ≤
      ((((0 + if (O48 - b.mid) * (O48 - b.mid) % S48 == 0 then 0 else 1) - 0 + 1) / 2 : Nat) : ℝ) :=
    by exact_mod_cast hle_nat
  refine ⟨rfl, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

private lemma cap1_interval_max_25_256 {u v x : ℝ} (hux : u ≤ x) (hxv : x ≤ v) :
    1 - x + x ^ 2 ≤ max (1 - u + u ^ 2) (1 - v + v ^ 2) := by
  rcases eq_or_lt_of_le (le_trans hux hxv) with huv | huv
  · subst huv; have : x = u := le_antisymm hxv hux; subst this; exact le_max_left _ _
  · have hvu : 0 < v - u := sub_pos.mpr huv
    have hid : (v - x) * (1 - u + u ^ 2) + (x - u) * (1 - v + v ^ 2) - (v - u) * (1 - x + x ^ 2) =
        (v - u) * (x - u) * (v - x) := by ring
    have hrhs : 0 ≤ (v - u) * (x - u) * (v - x) :=
      mul_nonneg (mul_nonneg hvu.le (sub_nonneg.mpr hux)) (sub_nonneg.mpr hxv)
    have hM1 : 1 - u + u ^ 2 ≤ max (1 - u + u ^ 2) (1 - v + v ^ 2) := le_max_left _ _
    have hM2 : 1 - v + v ^ 2 ≤ max (1 - u + u ^ 2) (1 - v + v ^ 2) := le_max_right _ _
    have hcomb : (v - u) * (1 - x + x ^ 2) ≤
        (v - u) * max (1 - u + u ^ 2) (1 - v + v ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hM1 (sub_nonneg.mpr hxv)
      have h2 := mul_le_mul_of_nonneg_left hM2 (sub_nonneg.mpr hux)
      linarith
    exact le_of_mul_le_mul_left hcomb hvu

private lemma cap2_interval_max_25_256 {u v x : ℝ} (hux : u ≤ x) (hxv : x ≤ v) (hv1 : v ≤ 1) :
    x ^ 2 + Real.sqrt 3 * (1 - x) * Real.sqrt (1 - x) ≤
      max (u ^ 2 + Real.sqrt 3 * (1 - u) * Real.sqrt (1 - u))
          (v ^ 2 + Real.sqrt 3 * (1 - v) * Real.sqrt (1 - v)) := by
  rcases eq_or_lt_of_le (le_trans hux hxv) with huv | huv
  · subst huv; have : x = u := le_antisymm hxv hux; subst this; exact le_max_left _ _
  · have hvu : 0 < v - u := sub_pos.mpr huv
    set t := (v - x) / (v - u)
    set s := (x - u) / (v - u)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxv) hvu.le
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hux) hvu.le
    have hts : t + s = 1 := by dsimp [t, s]; field_simp [hvu.ne']; ring
    have hx_eq : x = t * u + s * v := by dsimp [t, s]; field_simp [hvu.ne']; ring
    have h1mx_eq : 1 - x = t * (1 - u) + s * (1 - v) := by linarith
    have hx2_le : x ^ 2 ≤ t * u ^ 2 + s * v ^ 2 := by
      have : t * u ^ 2 + s * v ^ 2 - x ^ 2 = t * s * (u - v) ^ 2 := by
        rw [hx_eq]; linear_combination -(t * u ^ 2 + s * v ^ 2) * hts
      linarith [mul_nonneg (mul_nonneg ht0 hs0) (sq_nonneg (u - v))]
    set α := Real.sqrt (1 - u)
    set γ := Real.sqrt (1 - v)
    set β := Real.sqrt (1 - x)
    have hα0 : 0 ≤ α := Real.sqrt_nonneg _
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    have hα2 : α ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    have hγ2 : γ ^ 2 = 1 - v := Real.sq_sqrt (by linarith)
    have hβ2 : β ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    have hβ3_le : (1 - x) * β ≤ t * ((1 - u) * α) + s * ((1 - v) * γ) := by
      rw [← hβ2, ← hα2, ← hγ2]
      have hsq : (t * α ^ 2 + s * γ ^ 2) ^ 3 ≤ (t * α ^ 3 + s * γ ^ 3) ^ 2 := by
        have hdiff : (t * α ^ 3 + s * γ ^ 3) ^ 2 - (t * α ^ 2 + s * γ ^ 2) ^ 3 =
            t * s * (t * (α ^ 3 * (α - γ) ^ 2 * (α + 2 * γ)) +
              s * (γ ^ 3 * (γ - α) ^ 2 * (γ + 2 * α))) := by
          linear_combination -(t ^ 2 * α ^ 6 + s ^ 2 * γ ^ 6 + 2 * t * s * α ^ 3 * γ ^ 3) * hts
        have hrhs : 0 ≤ t * s * (t * (α ^ 3 * (α - γ) ^ 2 * (α + 2 * γ)) +
            s * (γ ^ 3 * (γ - α) ^ 2 * (γ + 2 * α))) := by positivity
        linarith
      have hβ3_eq : (β ^ 2 * β) ^ 2 = (t * α ^ 2 + s * γ ^ 2) ^ 3 := by
        rw [show (β ^ 2 * β) ^ 2 = (β ^ 2) ^ 3 by ring, hβ2, h1mx_eq, hα2, hγ2]
      rw [← hβ3_eq] at hsq
      have hrhs_nn : 0 ≤ t * α ^ 3 + s * γ ^ 3 := by positivity
      simpa [pow_succ, mul_assoc] using le_of_sq_le_sq hsq hrhs_nn
    have hmul : Real.sqrt 3 * (1 - x) * β ≤
        t * (Real.sqrt 3 * (1 - u) * α) + s * (Real.sqrt 3 * (1 - v) * γ) := by
      have h := mul_le_mul_of_nonneg_left hβ3_le (Real.sqrt_nonneg 3)
      linarith
    have hcomb : x ^ 2 + Real.sqrt 3 * (1 - x) * β ≤
        t * (u ^ 2 + Real.sqrt 3 * (1 - u) * α) +
        s * (v ^ 2 + Real.sqrt 3 * (1 - v) * γ) := by linarith
    have hM : t * (u ^ 2 + Real.sqrt 3 * (1 - u) * α) +
        s * (v ^ 2 + Real.sqrt 3 * (1 - v) * γ) ≤
        max (u ^ 2 + Real.sqrt 3 * (1 - u) * α) (v ^ 2 + Real.sqrt 3 * (1 - v) * γ) := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (u ^ 2 + Real.sqrt 3 * (1 - u) * α)
        (v ^ 2 + Real.sqrt 3 * (1 - v) * γ)) ht0
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (u ^ 2 + Real.sqrt 3 * (1 - u) * α)
        (v ^ 2 + Real.sqrt 3 * (1 - v) * γ)) hs0
      calc t * (u ^ 2 + Real.sqrt 3 * (1 - u) * α) + s * (v ^ 2 + Real.sqrt 3 * (1 - v) * γ)
          ≤ t * max _ _ + s * max _ _ := add_le_add h1 h2
        _ = (t + s) * max _ _ := by ring
        _ = max _ _ := by rw [hts, one_mul]
    exact le_trans hcomb hM

private def zone3MuBall_25_256 : Ball48 := ballOfInterval 0 1 3 32
private def zone3RMaxBall_25_256 : Ball48 := Ball48.ofRat 25 256

private def zone3DeltaRemBall_25_256 (Wc : Ball48) : Ball48 :=
  ballMax (Ball48.ofInt 0) (Ball48.sub (Ball48.sub (Ball48.ofInt 1) (Ball48.sq zone3MuBall_25_256)) Wc)

private def zone3BulkGainBall_25_256 (a Wc : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  let cFkn := Ball48.ofRat 1435 10000
  let mu := zone3MuBall_25_256
  let mu2 := Ball48.sq mu
  let r := ballOfInterval 0 1 25 256
  let r2 := Ball48.sq r
  let rMax := zone3RMaxBall_25_256
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall_25_256 Wc
  let fknLb := Ball48.mul (Ball48.mul cFkn Wc) (ballMax (Ball48.ofInt 0) (Ball48.sub Wc (Ball48.sq a)))
  let deltaRemEff := ballMax deltaRem fknLb
  Ball48.mul (Ball48.ofRat 1 8)
    (Ball48.add (Ball48.mul (Ball48.sub one r2Max) deltaRemEff) (Ball48.mul r2 mu2))

private def zone3E2Ball_25_256 (a Wc : Ball48) : Ball48 :=
  let w2 := Ball48.sq Wc
  let a4 := Ball48.sq (Ball48.sq a)
  ballMax (Ball48.ofInt 0) (Ball48.sub (Ball48.mul (Ball48.ofInt 3) w2) (Ball48.mul (Ball48.ofInt 2) a4))

private def zone3E3Ball_25_256 (a Wc : Ball48) : Ball48 :=
  let w2 := Ball48.sq Wc
  let w3 := Ball48.mul w2 Wc
  let a4 := Ball48.sq (Ball48.sq a)
  let a6 := Ball48.mul a4 (Ball48.sq a)
  ballMax (Ball48.ofInt 0)
    (Ball48.add (Ball48.sub (Ball48.mul (Ball48.ofInt 15) w3)
      (Ball48.mul (Ball48.mul (Ball48.ofInt 30) Wc) a4)) (Ball48.mul (Ball48.ofInt 16) a6))

private def zone3P2Ball_25_256 (a Wc : Ball48) : Ball48 :=
  let sq3 := Ball48.sqrt (Ball48.ofInt 3)
  let rMax := zone3RMaxBall_25_256
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall_25_256 Wc
  let E2 := zone3E2Ball_25_256 a Wc
  let sqDel := ballSqrtUb deltaRem
  let sqW := ballSqrtUb Wc
  let ell2 := Ball48.mul (Ball48.sqrt sq3) sqW
  let rk2 := Ball48.mul (Ball48.mul (Ball48.ofInt 3) rMax) sqDel
  Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add E2 (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2Max)
          (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 6)) Wc) sqW) sqDel)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq ell2)) (Ball48.sq rk2)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) ell2) (Ball48.mul (Ball48.sq rk2) rk2)))
    (Ball48.sq (Ball48.sq rk2))

private def zone3P3Ball_25_256 (a Wc : Ball48) : Ball48 :=
  let rMax := zone3RMaxBall_25_256
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall_25_256 Wc
  let w2 := Ball48.sq Wc
  let E3 := zone3E3Ball_25_256 a Wc
  let sqDel := ballSqrtUb deltaRem
  let sqW := ballSqrtUb Wc
  let ell3 := Ball48.mul (Ball48.ofRat 1571 1000) sqW
  let rk3 := Ball48.mul (Ball48.mul (Ball48.ofInt 5) rMax) sqDel
  let e3_2 := Ball48.sq ell3
  let e3_3 := Ball48.mul e3_2 ell3
  let e3_4 := Ball48.sq e3_2
  let r3_2 := Ball48.sq rk3
  let r3_3 := Ball48.mul r3_2 rk3
  let r3_4 := Ball48.sq r3_2
  let r3_5 := Ball48.mul r3_4 rk3
  let r3_6 := Ball48.mul r3_4 r3_2
  Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add
          (Ball48.add
            (Ball48.add E3 (Ball48.mul (Ball48.mul (Ball48.ofInt 6) r2Max)
              (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 25) w2) sqW) sqDel)))
            (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_4) r3_2))
          (Ball48.mul (Ball48.mul (Ball48.ofInt 20) e3_3) r3_3))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_2) r3_4))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) ell3) r3_5))
    r3_6

private def zone3Eu2Ball_25_256 (Wc : Ball48) : Ball48 :=
  Ball48.add Wc (Ball48.mul (Ball48.sq zone3RMaxBall_25_256) (zone3DeltaRemBall_25_256 Wc))

private def zone3Eu3Ball_25_256 (a Wc : Ball48) : Ball48 :=
  let sq3 := Ball48.sqrt (Ball48.ofInt 3)
  let rMax := zone3RMaxBall_25_256
  let r2Max := Ball48.sq rMax
  let deltaRem := zone3DeltaRemBall_25_256 Wc
  let w2 := Ball48.sq Wc
  let a4 := Ball48.sq (Ball48.sq a)
  let sqDel := ballSqrtUb deltaRem
  let sqW := ballSqrtUb Wc
  Ball48.add
    (Ball48.add
      (Ball48.mul (Ball48.mul (Ball48.ofInt 3) r2Max)
        (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 2))
          (ballSqrtUb (Ball48.sub w2 a4))) sqDel))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sqrt sq3))
        (Ball48.mul r2Max rMax)) sqW) deltaRem))
    (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sq r2Max)) (Ball48.mul deltaRem sqDel))

private def zone3Eu4Ball_25_256 (a Wc : Ball48) : Ball48 :=
  Ball48.mul (Ball48.sq zone3RMaxBall_25_256) (zone3P2Ball_25_256 a Wc)

private def zone3Eu5Ball_25_256 (a Wc : Ball48) : Ball48 :=
  let rMax := zone3RMaxBall_25_256
  let r2Max := Ball48.sq rMax
  Ball48.mul (Ball48.mul (Ball48.mul r2Max rMax)
    (ballSqrtUb (zone3P2Ball_25_256 a Wc)))
    (ballSqrtUb (zone3P3Ball_25_256 a Wc))

private def zone3Eu6Ball_25_256 (a Wc : Ball48) : Ball48 :=
  Ball48.mul (Ball48.sq (Ball48.sq zone3RMaxBall_25_256)) (zone3P3Ball_25_256 a Wc)

private def zone3Eu4MBall_25_256 (a Wc : Ball48) : Ball48 :=
  let mu := zone3MuBall_25_256
  let mu2 := Ball48.sq mu
  Ball48.add (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 6) mu2) (zone3Eu2Ball_25_256 Wc))
    (Ball48.mul (Ball48.mul (Ball48.ofInt 4) mu) (zone3Eu3Ball_25_256 a Wc))) (zone3Eu4Ball_25_256 a Wc)

private def zone3Eu6MBall_25_256 (a Wc : Ball48) : Ball48 :=
  let mu := zone3MuBall_25_256
  let mu2 := Ball48.sq mu
  Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 15) (Ball48.sq mu2)) (zone3Eu2Ball_25_256 Wc))
          (Ball48.mul (Ball48.mul (Ball48.ofInt 20) (Ball48.mul mu2 mu)) (zone3Eu3Ball_25_256 a Wc)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 15) mu2) (zone3Eu4Ball_25_256 a Wc)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 6) mu) (zone3Eu5Ball_25_256 a Wc)))
    (zone3Eu6Ball_25_256 a Wc)

private def zone3Eu6FullBall_25_256 (a Wc : Ball48) : Ball48 :=
  let mu2 := Ball48.sq zone3MuBall_25_256
  let r2Max := Ball48.sq zone3RMaxBall_25_256
  Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 576) (Ball48.sq mu2)) r2Max) (zone3Eu6MBall_25_256 a Wc)

private def zone3Tau3Ball_25_256 : Ball48 :=
  let one := Ball48.ofInt 1
  let c2 := Ball48.ofRat 5 128
  let c3 := Ball48.ofRat 21 1024
  Ball48.sub (Ball48.sub (Ball48.sub (Ball48.sub one
    (Ball48.mul (Ball48.ofRat 1 2) (Ball48.sqrt (Ball48.ofInt 2))))
    (Ball48.ofRat 1 8)) c2) c3

private def zone3BulkLossBall_25_256 (a Wc : Ball48) : Ball48 :=
  let c2 := Ball48.ofRat 5 128
  let c3 := Ball48.ofRat 21 1024
  Ball48.add (Ball48.add (Ball48.mul c2 (zone3Eu4MBall_25_256 a Wc)) (Ball48.mul c3 (zone3Eu6MBall_25_256 a Wc)))
    (Ball48.mul zone3Tau3Ball_25_256 (zone3Eu6FullBall_25_256 a Wc))

private lemma zone3_deltaRem_sound_25_256
    {Wc : Ball48} {y μ : ℝ}
    (cWc_y : Wc.contains y) (hy_le_one : y ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 3 / 32)
    (hdrOk : (zone3DeltaRemBall_25_256 Wc).ok = true) :
    (zone3DeltaRemBall_25_256 Wc).contains (zone3DeltaRem y μ) := by
  unfold zone3DeltaRemBall_25_256 zone3DeltaRem
  unfold zone3DeltaRemBall_25_256 at hdrOk
  have hsubOk := (Ball48.ok_of_max hdrOk).2
  have h1mOk := (Ball48.ok_of_sub hsubOk).1
  have hmu2Ok := (Ball48.ok_of_sub h1mOk).2
  have hmuOk := Ball48.ok_of_sq hmu2Ok
  have c0 : (Ball48.ofInt 0).contains 0 := by
    simpa using Ball48.ofInt_sound 0 (Ball48.ok_of_max hdrOk).1
  have c1 : (Ball48.ofInt 1).contains 1 := by
    simpa using Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mOk).1
  have cmu : zone3MuBall_25_256.contains μ :=
    Ball48.ofInterval_sound hmuOk (by norm_num; exact hμ0) (by norm_num; exact hμ1)
  have cmu2 : (Ball48.sq zone3MuBall_25_256).contains (μ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cmu hmu2Ok
  have cdel_raw : (Ball48.sub (Ball48.sub (Ball48.ofInt 1) (Ball48.sq zone3MuBall_25_256)) Wc).contains
      (1 - μ ^ 2 - y) :=
    Ball48.sub_sound (Ball48.sub_sound c1 cmu2 h1mOk) cWc_y hsubOk
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have cdel_s : 0 ≤ (1 - μ ^ 2 - y) * (S48 : ℝ) + (O48 : ℝ) := by
    have h1 : -(1 : ℝ) ≤ 1 - μ ^ 2 - y := by nlinarith
    have hO : (S48 : ℝ) ≤ (O48 : ℝ) := by unfold S48 O48; norm_num
    nlinarith [show (0 : ℝ) < (S48 : ℝ) by unfold S48; norm_num]
  exact Ball48.max_sound c0 cdel_raw (Or.inr hzero_s) (Or.inr cdel_s) hdrOk

private lemma zone3_bulk_gain_sound_25_256
    {a Wc : Ball48} {x y ρ μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx2_le_y : x ^ 2 ≤ y) (hy_le_one : y ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 3 / 32)
    (hgainOk : (zone3BulkGainBall_25_256 a Wc).ok = true) :
    (zone3BulkGainBall_25_256 a Wc).contains (zone3BulkGain25_256 ρ x y μ) := by
  unfold zone3BulkGainBall_25_256 zone3BulkGain25_256
  unfold zone3BulkGainBall_25_256 at hgainOk
  dsimp only at hgainOk ⊢
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have hy_nn : 0 ≤ y := le_trans (sq_nonneg x) hx2_le_y
  have hg1Ok := (Ball48.ok_of_mul hgainOk).1
  have hg2Ok := (Ball48.ok_of_mul hgainOk).2
  have hgdOk := (Ball48.ok_of_add hg2Ok).1
  have hgrOk := (Ball48.ok_of_add hg2Ok).2
  have h1mrOk := (Ball48.ok_of_mul hgdOk).1
  have hdeOk := (Ball48.ok_of_mul hgdOk).2
  have hdrOk := (Ball48.ok_of_max hdeOk).1
  have hfknOk := (Ball48.ok_of_max hdeOk).2
  have hr2Ok := (Ball48.ok_of_mul hgrOk).1
  have hmu2Ok := (Ball48.ok_of_mul hgrOk).2
  have hrOk := Ball48.ok_of_sq hr2Ok
  have hmuOk := Ball48.ok_of_sq hmu2Ok
  have hrMaxOk := Ball48.ok_of_sq (Ball48.ok_of_sub h1mrOk).2
  have hfkn1Ok := (Ball48.ok_of_mul hfknOk).1
  have hfknMaxOk := (Ball48.ok_of_mul hfknOk).2
  have hcFknOk := (Ball48.ok_of_mul hfkn1Ok).1
  have cmu : zone3MuBall_25_256.contains μ :=
    Ball48.ofInterval_sound hmuOk (by norm_num; exact hμ0) (by norm_num; exact hμ1)
  have cmu2 : (Ball48.sq zone3MuBall_25_256).contains (μ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cmu hmu2Ok
  have cr : (ballOfInterval 0 1 25 256).contains ρ :=
    Ball48.ofInterval_sound hrOk (by norm_num; exact hρ0.le) (by norm_num; exact hρ1)
  have cr2 : (Ball48.sq (ballOfInterval 0 1 25 256)).contains (ρ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cr hr2Ok
  have crMax : zone3RMaxBall_25_256.contains (25 / 256 : ℝ) := (Ball48.ofRat_sound 25 256 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall_25_256).contains ((25 / 256 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax (Ball48.ok_of_sub h1mrOk).2
  have c1 : (Ball48.ofInt 1).contains 1 := by
    simpa using Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mrOk).1
  have c0 : (Ball48.ofInt 0).contains 0 := by
    simpa using Ball48.ofInt_sound 0 (Ball48.ok_of_max hfknMaxOk).1
  have cdel := zone3_deltaRem_sound_25_256 cWc_y hy_le_one hμ0 hμ1 hdrOk
  have hdel_nn : 0 ≤ zone3DeltaRem y μ := le_max_left _ _
  have ca2 : (Ball48.sq a).contains (x ^ 2) := by
    rw [sq]; exact Ball48.sq_sound ha_x (Ball48.ok_of_sub (Ball48.ok_of_max hfknMaxOk).2).2
  have cw_ma2 : (Ball48.sub Wc (Ball48.sq a)).contains (y - x ^ 2) :=
    Ball48.sub_sound cWc_y ca2 (Ball48.ok_of_max hfknMaxOk).2
  have cfkn_max_s : 0 ≤ (y - x ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
    have hyx2 : 0 ≤ y - x ^ 2 := sub_nonneg.mpr hx2_le_y
    positivity
  have cfkn_max : (ballMax (Ball48.ofInt 0) (Ball48.sub Wc (Ball48.sq a))).contains
      (max 0 (y - x ^ 2)) :=
    Ball48.max_sound c0 cw_ma2 (Or.inr hzero_s) (Or.inr cfkn_max_s) hfknMaxOk
  have cfkn : (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) Wc)
      (ballMax (Ball48.ofInt 0) (Ball48.sub Wc (Ball48.sq a)))).contains
      (zone3FknLb x y) :=
    Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofRat_sound 1435 10000 hcFknOk).2 cWc_y hfkn1Ok)
      cfkn_max hfknOk
  have cfkn_nn : 0 ≤ zone3FknLb x y := by unfold zone3FknLb; positivity
  have cdel_eff : (ballMax (zone3DeltaRemBall_25_256 Wc) _).contains
      (zone3DeltaRemEff x y μ) :=
    Ball48.max_sound cdel cfkn (Or.inr (by positivity)) (Or.inr (by positivity)) hdeOk
  exact Ball48.mul_sound (Ball48.ofRat_sound 1 8 hg1Ok).2
    (Ball48.add_sound
      (Ball48.mul_sound (Ball48.sub_sound c1 cr2Max h1mrOk) cdel_eff hgdOk)
      (Ball48.mul_sound cr2 cmu2 hgrOk) hg2Ok)
    hgainOk

private lemma zone3_E2_sound_25_256
    {a Wc : Ball48} {x y : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y) (hx2_le_y : x ^ 2 ≤ y)
    (hE2Ok : (zone3E2Ball_25_256 a Wc).ok = true) :
    (zone3E2Ball_25_256 a Wc).contains (zone3E2 x y) := by
  unfold zone3E2Ball_25_256
  unfold zone3E2Ball_25_256 at hE2Ok
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have hsubOk := (Ball48.ok_of_max hE2Ok).2
  have hm3Ok := (Ball48.ok_of_sub hsubOk).1
  have hm2Ok := (Ball48.ok_of_sub hsubOk).2
  have hw2Ok := (Ball48.ok_of_mul hm3Ok).2
  have ha4Ok := (Ball48.ok_of_mul hm2Ok).2
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (x ^ 4) := by
    have h := Ball48.sq_sound (Ball48.sq_sound ha_x ha2Ok) ha4Ok
    convert h using 1; ring
  have cE2_raw : (Ball48.sub (Ball48.mul (Ball48.ofInt 3) (Ball48.sq Wc))
      (Ball48.mul (Ball48.ofInt 2) (Ball48.sq (Ball48.sq a)))).contains (3 * y ^ 2 - 2 * x ^ 4) :=
    Ball48.sub_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul hm3Ok).1) cw2 hm3Ok)
      (Ball48.mul_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_mul hm2Ok).1) ca4 hm2Ok)
      hsubOk
  exact Ball48.max_sound (Ball48.ofInt_sound 0 (Ball48.ok_of_max hE2Ok).1) cE2_raw
    (Or.inr hzero_s)
    (Or.inr (by
      have h1 : 0 ≤ 3 * y ^ 2 - 2 * x ^ 4 := by
        have : x ^ 4 ≤ y ^ 2 := by nlinarith [sq_nonneg x, hx2_le_y]
        nlinarith
      positivity))
    hE2Ok

private lemma zone3_E3_sound_25_256
    {a Wc : Ball48} {x y : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (_hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y)
    (hE3Ok : (zone3E3Ball_25_256 a Wc).ok = true) :
    (zone3E3Ball_25_256 a Wc).contains (zone3E3 x y) := by
  unfold zone3E3Ball_25_256
  unfold zone3E3Ball_25_256 at hE3Ok
  have hzero_s : 0 ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; norm_num
  have haddOk := (Ball48.ok_of_max hE3Ok).2
  have hsubOk := (Ball48.ok_of_add haddOk).1
  have hm15Ok := (Ball48.ok_of_sub hsubOk).1
  have hm30Ok := (Ball48.ok_of_sub hsubOk).2
  have hm16Ok := (Ball48.ok_of_add haddOk).2
  have hw3Ok := (Ball48.ok_of_mul hm15Ok).2
  have hw2Ok := (Ball48.ok_of_mul hw3Ok).1
  have ha4Ok := (Ball48.ok_of_mul hm30Ok).2
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have ha6Ok := (Ball48.ok_of_mul hm16Ok).2
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have cw3 : (Ball48.mul (Ball48.sq Wc) Wc).contains (y ^ 3) := by
    convert Ball48.mul_sound cw2 cWc_y hw3Ok using 1; ring
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (x ^ 4) := by
    have h := Ball48.sq_sound (Ball48.sq_sound ha_x ha2Ok) ha4Ok
    convert h using 1; ring
  have ca6 : (Ball48.mul (Ball48.sq (Ball48.sq a)) (Ball48.sq a)).contains (x ^ 6) := by
    have h := Ball48.mul_sound ca4 (Ball48.sq_sound ha_x ha2Ok) ha6Ok
    convert h using 1; ring
  have cE3_raw : (Ball48.add (Ball48.sub (Ball48.mul (Ball48.ofInt 15) (Ball48.mul (Ball48.sq Wc) Wc))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 30) Wc) (Ball48.sq (Ball48.sq a))))
      (Ball48.mul (Ball48.ofInt 16) (Ball48.mul (Ball48.sq (Ball48.sq a)) (Ball48.sq a)))).contains
      (15 * y ^ 3 - 30 * y * x ^ 4 + 16 * x ^ 6) := by
    have h1 := Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul hm15Ok).1) cw3 hm15Ok
    have h2 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 30 (Ball48.ok_of_mul (Ball48.ok_of_mul hm30Ok).1).1)
        cWc_y (Ball48.ok_of_mul hm30Ok).1)
      ca4 hm30Ok
    have h3 := Ball48.mul_sound (Ball48.ofInt_sound 16 (Ball48.ok_of_mul hm16Ok).1) ca6 hm16Ok
    convert Ball48.add_sound (Ball48.sub_sound h1 h2 hsubOk) h3 haddOk using 1
  exact Ball48.max_sound (Ball48.ofInt_sound 0 (Ball48.ok_of_max hE3Ok).1) cE3_raw
    (Or.inr hzero_s)
    (Or.inr (by
      have h1 : 0 ≤ 15 * y ^ 3 - 30 * y * x ^ 4 + 16 * x ^ 6 := by
        have hxy4 : x ^ 4 ≤ y ^ 2 := by nlinarith [sq_nonneg x, hx2_le_y]
        nlinarith [sq_nonneg (y - x ^ 2), sq_nonneg x]
      positivity))
    hE3Ok

private lemma zone3_P2_sound_25_256
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y) (hx2_le_y : x ^ 2 ≤ y)
    (cdel : (zone3DeltaRemBall_25_256 Wc).contains (zone3DeltaRem y μ))
    (hP2Ok : (zone3P2Ball_25_256 a Wc).ok = true) :
    ∃ P2R : ℝ, (zone3P2Ball_25_256 a Wc).contains P2R ∧ zone3P2 (25 / 256) x y μ ≤ P2R := by
  unfold zone3P2Ball_25_256
  unfold zone3P2Ball_25_256 at hP2Ok
  have hy_nn : 0 ≤ y := le_trans (sq_nonneg x) hx2_le_y
  have hP2_12Ok := (Ball48.ok_of_add hP2Ok).1
  have hP2_4Ok := (Ball48.ok_of_add hP2Ok).2
  have hP2_13Ok := (Ball48.ok_of_add hP2_12Ok).1
  have hP2_3Ok := (Ball48.ok_of_add hP2_12Ok).2
  have hP2_1Ok := (Ball48.ok_of_add hP2_13Ok).1
  have hP2_2Ok := (Ball48.ok_of_add hP2_13Ok).2
  have hE2Ok := (Ball48.ok_of_add hP2_1Ok).1
  have hP2cOk := (Ball48.ok_of_add hP2_1Ok).2
  have h4r2Ok := (Ball48.ok_of_mul hP2cOk).1
  have hr2MaxOk := (Ball48.ok_of_mul h4r2Ok).2
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have hP2c2Ok := (Ball48.ok_of_mul hP2cOk).2
  have hP2c3Ok := (Ball48.ok_of_mul hP2c2Ok).1
  have hsqDelOk := (Ball48.ok_of_mul hP2c2Ok).2
  have hP2c4Ok := (Ball48.ok_of_mul hP2c3Ok).1
  have hsqWOk := (Ball48.ok_of_mul hP2c3Ok).2
  have hsq6Ok := (Ball48.ok_of_mul hP2c4Ok).1
  have hell2Ok := Ball48.ok_of_sq (Ball48.ok_of_mul (Ball48.ok_of_mul hP2_2Ok).1).2
  have hsqsq3Ok := (Ball48.ok_of_mul hell2Ok).1
  have hsq3Ok := Ball48.ok_of_sqrt hsqsq3Ok
  have hrk2Ok := Ball48.ok_of_sq (Ball48.ok_of_mul hP2_2Ok).2
  obtain ⟨uDel, huDel0, hdel_uDel, hsqDel_le, cuDel⟩ := Ball48.sqrtUb_sound cdel hsqDelOk
  obtain ⟨uW, huW0, hy_uW, hsqW_le, cuW⟩ := Ball48.sqrtUb_sound cWc_y hsqWOk
  have cE2 := zone3_E2_sound_25_256 ha_x cWc_y hx2_le_y hE2Ok
  have csq6 : (Ball48.sqrt (Ball48.ofInt 6)).contains (Real.sqrt 6) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_sqrt hsq6Ok)) hsq6Ok).2
  have csq3 : (Ball48.sqrt (Ball48.ofInt 3)).contains (Real.sqrt 3) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)) hsq3Ok).2
  have csqsq3 : (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))).contains (Real.sqrt (Real.sqrt 3)) :=
    (Ball48.sqrt_sound csq3 hsqsq3Ok).2
  have crMax : zone3RMaxBall_25_256.contains (25 / 256 : ℝ) := (Ball48.ofRat_sound 25 256 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall_25_256).contains ((25 / 256 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  set sD := Real.sqrt uDel
  set sW := Real.sqrt uW
  set ell2R := Real.sqrt (Real.sqrt 3) * sW
  set rk2R := 3 * (25 / 256 : ℝ) * sD
  set P2R := zone3E2 x y +
    4 * ((25 / 256 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD) +
    6 * ell2R ^ 2 * rk2R ^ 2 + 4 * ell2R * rk2R ^ 3 + rk2R ^ 4
  have cell2 : (Ball48.mul (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3)))
      (ballSqrtUb Wc)).contains ell2R :=
    Ball48.mul_sound csqsq3 cuW hell2Ok
  have crk2 : (Ball48.mul (Ball48.mul (Ball48.ofInt 3) zone3RMaxBall_25_256)
      (ballSqrtUb (zone3DeltaRemBall_25_256 Wc))).contains rk2R :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 3
      (Ball48.ok_of_mul (Ball48.ok_of_mul hrk2Ok).1).1) crMax (Ball48.ok_of_mul hrk2Ok).1)
      cuDel hrk2Ok
  have hc1 : (Ball48.mul (Ball48.mul (Ball48.ofInt 4) (Ball48.sq zone3RMaxBall_25_256))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 6)) Wc)
        (ballSqrtUb Wc))
        (ballSqrtUb (zone3DeltaRemBall_25_256 Wc)))).contains
      (4 * ((25 / 256 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD)) := by
    have ha := Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul h4r2Ok).1) cr2Max h4r2Ok
    have hb := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound csq6 cWc_y hP2c4Ok) cuW hP2c3Ok)
      cuDel hP2c2Ok
    exact Ball48.mul_sound ha hb hP2cOk
  have h6_1 := (Ball48.ok_of_mul hP2_2Ok).1
  have h6_2 := (Ball48.ok_of_mul hP2_2Ok).2
  have hc2 := Ball48.mul_sound
    (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6_1).1)
      (Ball48.sq_sound cell2 (Ball48.ok_of_mul h6_1).2) h6_1)
    (Ball48.sq_sound crk2 h6_2) hP2_2Ok
  have h4_1 := (Ball48.ok_of_mul hP2_3Ok).1
  have h4_2 := (Ball48.ok_of_mul hP2_3Ok).2
  have hc3 := Ball48.mul_sound
    (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul h4_1).1) cell2 h4_1)
    (Ball48.mul_sound (Ball48.sq_sound crk2 (Ball48.ok_of_mul h4_2).1) crk2 h4_2) hP2_3Ok
  have hc4 := Ball48.sq_sound (Ball48.sq_sound crk2 (Ball48.ok_of_sq hP2_4Ok)) hP2_4Ok
  have cP2 : (zone3P2Ball_25_256 a Wc).contains P2R := by
    have h := Ball48.add_sound
      (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound cE2 hc1 hP2_1Ok) hc2 hP2_13Ok) hc3 hP2_12Ok)
      hc4 hP2Ok
    have hP2R_def : P2R = zone3E2 x y +
        4 * ((25 / 256 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD) +
        6 * ell2R ^ 2 * rk2R ^ 2 + 4 * ell2R * rk2R ^ 3 + rk2R ^ 4 := rfl
    rw [hP2R_def]
    convert h using 1
    norm_cast
    ring
  have hP2_le : zone3P2 (25 / 256) x y μ ≤ P2R := by
    unfold zone3P2
    dsimp only
    rw [show P2R = zone3E2 x y +
      4 * ((25 / 256 : ℝ) ^ 2) * (Real.sqrt 6 * y * sW * sD) +
      6 * ell2R ^ 2 * rk2R ^ 2 + 4 * ell2R * rk2R ^ 3 + rk2R ^ 4 from rfl]
    have h1 := Real.sqrt_le_sqrt hdel_uDel
    have h2 := Real.sqrt_le_sqrt hy_uW
    have h1nn : 0 ≤ Real.sqrt (zone3DeltaRem y μ) := Real.sqrt_nonneg _
    have hell : Real.sqrt (Real.sqrt 3) * Real.sqrt y ≤ ell2R :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    have hrk : 3 * (25 / 256 : ℝ) * Real.sqrt (zone3DeltaRem y μ) ≤ rk2R :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hell_nn : 0 ≤ Real.sqrt (Real.sqrt 3) * Real.sqrt y := by positivity
    have hrk_nn : 0 ≤ 3 * (25 / 256 : ℝ) * Real.sqrt (zone3DeltaRem y μ) := by positivity
    have hcross : Real.sqrt 6 * y * Real.sqrt y * Real.sqrt (zone3DeltaRem y μ) ≤
        Real.sqrt 6 * y * sW * sD := by
      have ha : Real.sqrt 6 * y * Real.sqrt y ≤ Real.sqrt 6 * y * sW :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul ha h1 h1nn (by positivity)
    have h6 : 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt y) ^ 2 *
          (3 * (25 / 256 : ℝ) * Real.sqrt (zone3DeltaRem y μ)) ^ 2 ≤
        6 * ell2R ^ 2 * rk2R ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 2) (by norm_num))
        (pow_le_pow_left₀ hrk_nn hrk 2) (by positivity) (by positivity)
    have h4 : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt y) *
          (3 * (25 / 256 : ℝ) * Real.sqrt (zone3DeltaRem y μ)) ^ 3 ≤
        4 * ell2R * rk2R ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hell (by norm_num))
        (pow_le_pow_left₀ hrk_nn hrk 3) (by positivity) (by positivity)
    have hr4 := pow_le_pow_left₀ hrk_nn hrk 4
    linarith [mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 4 * (25 / 256 : ℝ) ^ 2)]
  exact ⟨P2R, cP2, hP2_le⟩

private lemma zone3_P3_sound_25_256
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y)
    (cdel : (zone3DeltaRemBall_25_256 Wc).contains (zone3DeltaRem y μ))
    (hP3Ok : (zone3P3Ball_25_256 a Wc).ok = true) :
    ∃ P3R : ℝ, (zone3P3Ball_25_256 a Wc).contains P3R ∧ zone3P3 (25 / 256) x y μ ≤ P3R := by
  unfold zone3P3Ball_25_256
  unfold zone3P3Ball_25_256 at hP3Ok
  have hy_nn : 0 ≤ y := le_trans (sq_nonneg x) hx2_le_y
  have hP3_15Ok := (Ball48.ok_of_add hP3Ok).1
  have hP3_6Ok := (Ball48.ok_of_add hP3Ok).2
  have hP3_14Ok := (Ball48.ok_of_add hP3_15Ok).1
  have hP3_5Ok := (Ball48.ok_of_add hP3_15Ok).2
  have hP3_13Ok := (Ball48.ok_of_add hP3_14Ok).1
  have hP3_4Ok := (Ball48.ok_of_add hP3_14Ok).2
  have hP3_12Ok := (Ball48.ok_of_add hP3_13Ok).1
  have hP3_3Ok := (Ball48.ok_of_add hP3_13Ok).2
  have hP3_11Ok := (Ball48.ok_of_add hP3_12Ok).1
  have hP3_2Ok := (Ball48.ok_of_add hP3_12Ok).2
  have hE3Ok := (Ball48.ok_of_add hP3_11Ok).1
  have hP3cOk := (Ball48.ok_of_add hP3_11Ok).2
  have h6r2Ok := (Ball48.ok_of_mul hP3cOk).1
  have hr2MaxOk := (Ball48.ok_of_mul h6r2Ok).2
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have hP3c2Ok := (Ball48.ok_of_mul hP3cOk).2
  have hP3c3Ok := (Ball48.ok_of_mul hP3c2Ok).1
  have hsqDelOk := (Ball48.ok_of_mul hP3c2Ok).2
  have hP3c4Ok := (Ball48.ok_of_mul hP3c3Ok).1
  have hsqWOk := (Ball48.ok_of_mul hP3c3Ok).2
  have h25Ok := (Ball48.ok_of_mul hP3c4Ok).1
  have hw2Ok := (Ball48.ok_of_mul hP3c4Ok).2
  have hrk3Ok := Ball48.ok_of_sq (Ball48.ok_of_mul hP3_2Ok).2
  have hell3Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_5Ok).1).2
  obtain ⟨uDel, huDel0, hdel_uDel, hsqDel_le, cuDel⟩ := Ball48.sqrtUb_sound cdel hsqDelOk
  obtain ⟨uW, huW0, hy_uW, hsqW_le, cuW⟩ := Ball48.sqrtUb_sound cWc_y hsqWOk
  have cE3 := zone3_E3_sound_25_256 ha_x cWc_y hx_nn hx2_le_y hE3Ok
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have c25 : (Ball48.ofInt 25).contains (25 : ℝ) := Ball48.ofInt_sound 25 h25Ok
  have crMax : zone3RMaxBall_25_256.contains (25 / 256 : ℝ) := (Ball48.ofRat_sound 25 256 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall_25_256).contains ((25 / 256 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  set sD := Real.sqrt uDel
  set sW := Real.sqrt uW
  set ell3R := (1571 / 1000 : ℝ) * sW
  set rk3R := 5 * (25 / 256 : ℝ) * sD
  set P3R := zone3E3 x y +
    6 * ((25 / 256 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD) +
    15 * ell3R ^ 4 * rk3R ^ 2 + 20 * ell3R ^ 3 * rk3R ^ 3 +
    15 * ell3R ^ 2 * rk3R ^ 4 + 6 * ell3R * rk3R ^ 5 + rk3R ^ 6
  have cell3 : (Ball48.mul (Ball48.ofRat 1571 1000) (ballSqrtUb Wc)).contains ell3R :=
    Ball48.mul_sound (Ball48.ofRat_sound 1571 1000 (Ball48.ok_of_mul hell3Ok).1).2 cuW hell3Ok
  have crk3 : (Ball48.mul (Ball48.mul (Ball48.ofInt 5) zone3RMaxBall_25_256)
      (ballSqrtUb (zone3DeltaRemBall_25_256 Wc))).contains rk3R :=
    Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 5
      (Ball48.ok_of_mul (Ball48.ok_of_mul hrk3Ok).1).1) crMax (Ball48.ok_of_mul hrk3Ok).1)
      cuDel hrk3Ok
  have ce3_2 := Ball48.sq_sound cell3 (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_4Ok).1).2
  have ce3_3 := Ball48.mul_sound ce3_2 cell3 (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_3Ok).1).2
  have ce3_4 := Ball48.sq_sound ce3_2 (Ball48.ok_of_mul (Ball48.ok_of_mul hP3_2Ok).1).2
  have cr3_2 := Ball48.sq_sound crk3 (Ball48.ok_of_mul hP3_2Ok).2
  have cr3_3 := Ball48.mul_sound cr3_2 crk3 (Ball48.ok_of_mul hP3_3Ok).2
  have cr3_4 := Ball48.sq_sound cr3_2 (Ball48.ok_of_mul hP3_4Ok).2
  have cr3_5 := Ball48.mul_sound cr3_4 crk3 (Ball48.ok_of_mul hP3_5Ok).2
  have cr3_6 := Ball48.mul_sound cr3_4 cr3_2 hP3_6Ok
  have hc1 : (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq zone3RMaxBall_25_256))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 25) (Ball48.sq Wc))
        (ballSqrtUb Wc)) (ballSqrtUb (zone3DeltaRemBall_25_256 Wc)))).contains
      (6 * ((25 / 256 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD)) :=
    Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6r2Ok).1) cr2Max h6r2Ok)
      (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound c25 cw2 hP3c4Ok) cuW hP3c3Ok)
        cuDel hP3c2Ok) hP3cOk
  have h15_4_Ok := (Ball48.ok_of_mul hP3_2Ok).1
  have hc2 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul h15_4_Ok).1)
    ce3_4 h15_4_Ok) cr3_2 hP3_2Ok
  have h20_3_Ok := (Ball48.ok_of_mul hP3_3Ok).1
  have hc3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 20 (Ball48.ok_of_mul h20_3_Ok).1)
    ce3_3 h20_3_Ok) cr3_3 hP3_3Ok
  have h15_2_Ok := (Ball48.ok_of_mul hP3_4Ok).1
  have hc4 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul h15_2_Ok).1)
    ce3_2 h15_2_Ok) cr3_4 hP3_4Ok
  have h6_1_Ok := (Ball48.ok_of_mul hP3_5Ok).1
  have hc5 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul h6_1_Ok).1)
    cell3 h6_1_Ok) cr3_5 hP3_5Ok
  have cP3 : (zone3P3Ball_25_256 a Wc).contains P3R := by
    have h := Ball48.add_sound
      (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound
        cE3 hc1 hP3_11Ok) hc2 hP3_12Ok) hc3 hP3_13Ok) hc4 hP3_14Ok) hc5 hP3_15Ok) cr3_6 hP3Ok
    have hP3R_def : P3R = zone3E3 x y +
        6 * ((25 / 256 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD) +
        15 * ell3R ^ 4 * rk3R ^ 2 + 20 * ell3R ^ 3 * rk3R ^ 3 +
        15 * ell3R ^ 2 * rk3R ^ 4 + 6 * ell3R * rk3R ^ 5 + rk3R ^ 6 := rfl
    rw [hP3R_def]
    convert h using 1; norm_cast; ring
  have hP3_le : zone3P3 (25 / 256) x y μ ≤ P3R := by
    unfold zone3P3
    dsimp only
    rw [show P3R = zone3E3 x y +
      6 * ((25 / 256 : ℝ) ^ 2) * ((25 : ℝ) * y ^ 2 * sW * sD) +
      15 * ell3R ^ 4 * rk3R ^ 2 + 20 * ell3R ^ 3 * rk3R ^ 3 +
      15 * ell3R ^ 2 * rk3R ^ 4 + 6 * ell3R * rk3R ^ 5 + rk3R ^ 6 from rfl]
    have h1 := Real.sqrt_le_sqrt hdel_uDel
    have h2 := Real.sqrt_le_sqrt hy_uW
    have h1nn : 0 ≤ Real.sqrt (zone3DeltaRem y μ) := Real.sqrt_nonneg _
    have hell : (1571 / 1000 : ℝ) * Real.sqrt y ≤ ell3R := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hrk : 5 * (25 / 256 : ℝ) * Real.sqrt (zone3DeltaRem y μ) ≤ rk3R :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hell_nn : 0 ≤ (1571 / 1000 : ℝ) * Real.sqrt y := by positivity
    have hrk_nn : 0 ≤ 5 * (25 / 256 : ℝ) * Real.sqrt (zone3DeltaRem y μ) := by positivity
    have hcross : (25 : ℝ) * y ^ 2 * Real.sqrt y * Real.sqrt (zone3DeltaRem y μ) ≤
        (25 : ℝ) * y ^ 2 * sW * sD := by
      have ha : (25 : ℝ) * y ^ 2 * Real.sqrt y ≤ (25 : ℝ) * y ^ 2 * sW :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul ha h1 h1nn (by positivity)
    have hc2' := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 4) (by norm_num : (0:ℝ) ≤ 15))
      (pow_le_pow_left₀ hrk_nn hrk 2) (by positivity) (by positivity)
    have hc3' := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 3) (by norm_num : (0:ℝ) ≤ 20))
      (pow_le_pow_left₀ hrk_nn hrk 3) (by positivity) (by positivity)
    have hc4' := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hell_nn hell 2) (by norm_num : (0:ℝ) ≤ 15))
      (pow_le_pow_left₀ hrk_nn hrk 4) (by positivity) (by positivity)
    have hc5' := mul_le_mul (mul_le_mul_of_nonneg_left hell (by norm_num : (0:ℝ) ≤ 6))
      (pow_le_pow_left₀ hrk_nn hrk 5) (by positivity) (by positivity)
    have hc6' := pow_le_pow_left₀ hrk_nn hrk 6
    linarith [mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 6 * (25 / 256 : ℝ) ^ 2)]
  exact ⟨P3R, cP3, hP3_le⟩

private lemma zone3_eu3_sound_25_256
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (cdel : (zone3DeltaRemBall_25_256 Wc).contains (zone3DeltaRem y μ))
    (heu3Ok : (zone3Eu3Ball_25_256 a Wc).ok = true) :
    ∃ eu3R2R : ℝ, (zone3Eu3Ball_25_256 a Wc).contains eu3R2R ∧ zone3Eu3R2 (25 / 256) x y μ ≤ eu3R2R := by
  unfold zone3Eu3Ball_25_256
  unfold zone3Eu3Ball_25_256 at heu3Ok
  have hdel_nn : 0 ≤ zone3DeltaRem y μ := le_max_left _ _
  have heu3_12Ok := (Ball48.ok_of_add heu3Ok).1
  have heu3_3Ok := (Ball48.ok_of_add heu3_12Ok).1
  have heu3_3_1 := (Ball48.ok_of_mul heu3_3Ok).1
  have hr2MaxOk := (Ball48.ok_of_mul heu3_3_1).2
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have heu3_3cOk := (Ball48.ok_of_mul heu3_3Ok).2
  have heu3_3c1Ok := (Ball48.ok_of_mul heu3_3cOk).1
  have hsqDelOk := (Ball48.ok_of_mul heu3_3cOk).2
  have hsq2Ok := (Ball48.ok_of_mul heu3_3c1Ok).1
  have hsqWAOk := (Ball48.ok_of_mul heu3_3c1Ok).2
  have hwaOk := Ball48.ok_of_sqrtUb hsqWAOk
  have hw2Ok := (Ball48.ok_of_sub hwaOk).1
  have ha4Ok := (Ball48.ok_of_sub hwaOk).2
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have heu3_2 := (Ball48.ok_of_add heu3_12Ok).2
  have heu3_2a := (Ball48.ok_of_mul heu3_2).1
  have heu3_2b := (Ball48.ok_of_mul heu3_2a).1
  have heu3_2c := (Ball48.ok_of_mul heu3_2b).1
  have heu3_2e := (Ball48.ok_of_mul heu3_2b).2
  have hsqsq3Ok := (Ball48.ok_of_mul heu3_2c).2
  have hsq3Ok := Ball48.ok_of_sqrt hsqsq3Ok
  have hsqWOk := (Ball48.ok_of_mul heu3_2a).2
  have heu3_1 := (Ball48.ok_of_add heu3Ok).2
  have heu3_1a := (Ball48.ok_of_mul heu3_1).1
  have heu3_1b := (Ball48.ok_of_mul heu3_1).2
  obtain ⟨uDel, huDel0, hdel_uDel, hsqDel_le, cuDel⟩ := Ball48.sqrtUb_sound cdel hsqDelOk
  obtain ⟨uW, huW0, hy_uW, hsqW_le, cuW⟩ := Ball48.sqrtUb_sound cWc_y hsqWOk
  have cw2 : (Ball48.sq Wc).contains (y ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cWc_y hw2Ok
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (x ^ 4) := by
    have h := Ball48.sq_sound (Ball48.sq_sound ha_x ha2Ok) ha4Ok
    convert h using 1; ring
  have cwa : (Ball48.sub (Ball48.sq Wc) (Ball48.sq (Ball48.sq a))).contains (y ^ 2 - x ^ 4) :=
    Ball48.sub_sound cw2 ca4 hwaOk
  obtain ⟨uWA, huWA0, hwa_uWA, hsqWA_le, cuWA⟩ := Ball48.sqrtUb_sound cwa hsqWAOk
  have csq2 : (Ball48.sqrt (Ball48.ofInt 2)).contains (Real.sqrt 2) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt hsq2Ok)) hsq2Ok).2
  have csq3 : (Ball48.sqrt (Ball48.ofInt 3)).contains (Real.sqrt 3) :=
    (Ball48.sqrt_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)) hsq3Ok).2
  have csqsq3 : (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))).contains (Real.sqrt (Real.sqrt 3)) :=
    (Ball48.sqrt_sound csq3 hsqsq3Ok).2
  have crMax : zone3RMaxBall_25_256.contains (25 / 256 : ℝ) := (Ball48.ofRat_sound 25 256 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall_25_256).contains ((25 / 256 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  set sD := Real.sqrt uDel
  set sW := Real.sqrt uW
  set sWA := Real.sqrt uWA
  set eu3R2R := 3 * (25 / 256 : ℝ) ^ 2 * (Real.sqrt 2 * sWA * sD) +
    9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) ^ 3 * sW * zone3DeltaRem y μ +
    9 * ((25 / 256 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * sD)
  have h3r2 := Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul heu3_3_1).1) cr2Max heu3_3_1
  have ht1 := Ball48.mul_sound h3r2
    (Ball48.mul_sound (Ball48.mul_sound csq2 cuWA heu3_3c1Ok) cuDel heu3_3cOk) heu3_3Ok
  have ht2 := Ball48.mul_sound
    (Ball48.mul_sound
      (Ball48.mul_sound
        (Ball48.mul_sound (Ball48.ofInt_sound 9 (Ball48.ok_of_mul heu3_2c).1) csqsq3 heu3_2c)
        (Ball48.mul_sound cr2Max crMax heu3_2e) heu3_2c)
      cuW heu3_2a)
    cdel heu3_2
  have ht3 := Ball48.mul_sound
    (Ball48.mul_sound (Ball48.ofInt_sound 9 (Ball48.ok_of_mul heu3_1a).1)
      (Ball48.sq_sound cr2Max (Ball48.ok_of_mul heu3_1a).2) heu3_1a)
    (Ball48.mul_sound cdel cuDel heu3_1b) heu3_1
  have ceu3 : (zone3Eu3Ball_25_256 a Wc).contains eu3R2R := by
    have heu3_def : eu3R2R = 3 * (25 / 256 : ℝ) ^ 2 * (Real.sqrt 2 * sWA * sD) +
        9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) ^ 3 * sW * zone3DeltaRem y μ +
        9 * ((25 / 256 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * sD) := rfl
    rw [heu3_def]
    convert Ball48.add_sound (Ball48.add_sound ht1 ht2 heu3_12Ok) ht3 heu3Ok using 1
    norm_cast; ring
  have heu3_le : zone3Eu3R2 (25 / 256) x y μ ≤ eu3R2R := by
    unfold zone3Eu3R2
    extract_lets del sqDel sqW
    dsimp +zetaDelta only [eu3R2R, del, sqDel, sqW]
    have h1 := Real.sqrt_le_sqrt hdel_uDel
    have h2 := Real.sqrt_le_sqrt hy_uW
    have h3 := Real.sqrt_le_sqrt hwa_uWA
    have h1nn : 0 ≤ Real.sqrt (zone3DeltaRem y μ) := Real.sqrt_nonneg _
    have hst1 : Real.sqrt 2 * Real.sqrt (y ^ 2 - x ^ 4) * Real.sqrt (zone3DeltaRem y μ) ≤
        Real.sqrt 2 * sWA * sD := by
      have ha : Real.sqrt 2 * Real.sqrt (y ^ 2 - x ^ 4) ≤ Real.sqrt 2 * sWA :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      exact mul_le_mul ha h1 h1nn (by positivity)
    have hst2 : 9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) ^ 3 * Real.sqrt y * zone3DeltaRem y μ ≤
        9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) ^ 3 * sW * zone3DeltaRem y μ := by
      have ha : 9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) ^ 3 * Real.sqrt y ≤
          9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) ^ 3 * sW :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact mul_le_mul_of_nonneg_right ha hdel_nn
    have hst3 : 9 * ((25 / 256 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * Real.sqrt (zone3DeltaRem y μ)) ≤
        9 * ((25 / 256 : ℝ) ^ 2) ^ 2 * (zone3DeltaRem y μ * sD) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hdel_nn) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hst1 (by norm_num : (0 : ℝ) ≤ 3 * (25 / 256 : ℝ) ^ 2)]
  exact ⟨eu3R2R, ceu3, heu3_le⟩

private lemma zone3_tau3_sound_25_256 (htau3Ok : zone3Tau3Ball_25_256.ok = true) :
    zone3Tau3Ball_25_256.contains QStab.tau3 := by
  unfold zone3Tau3Ball_25_256
  unfold zone3Tau3Ball_25_256 at htau3Ok
  have h3Ok := (Ball48.ok_of_sub htau3Ok).1
  have h2Ok := (Ball48.ok_of_sub h3Ok).1
  have h1Ok := (Ball48.ok_of_sub h2Ok).1
  have hhs2Ok := (Ball48.ok_of_sub h1Ok).2
  have hc1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1Ok).1
  have csq2' := (Ball48.sqrt_sound
    (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt (Ball48.ok_of_mul hhs2Ok).2))
    (Ball48.ok_of_mul hhs2Ok).2).2
  have chs2 := Ball48.mul_sound (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hhs2Ok).1).2
    csq2' hhs2Ok
  have cc18 := (Ball48.ofRat_sound 1 8 (Ball48.ok_of_sub h2Ok).2).2
  have cc2' := (Ball48.ofRat_sound 5 128 (Ball48.ok_of_sub h3Ok).2).2
  have cc3' := (Ball48.ofRat_sound 21 1024 (Ball48.ok_of_sub htau3Ok).2).2
  have h := Ball48.sub_sound
    (Ball48.sub_sound (Ball48.sub_sound (Ball48.sub_sound hc1 chs2 h1Ok) cc18 h2Ok) cc2' h3Ok)
    cc3' htau3Ok
  have htau_eq : QStab.tau3 = 1 - (1 / 2 : ℝ) * Real.sqrt 2 - 1 / 8 - 5 / 128 - 21 / 1024 := by
    rw [QStab.tau3_eq_sqrt_two]; ring
  rw [htau_eq]
  convert h using 1; norm_num

private lemma zone3_bulk_loss_sound_25_256
    {a Wc : Ball48} {x y μ : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y) (hy_le_one : y ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 3 / 32)
    (hlossOk : (zone3BulkLossBall_25_256 a Wc).ok = true) :
    ∃ lossR : ℝ, (zone3BulkLossBall_25_256 a Wc).contains lossR ∧ zone3BulkLoss (25 / 256) x y μ ≤ lossR := by
  unfold zone3BulkLossBall_25_256
  unfold zone3BulkLossBall_25_256 at hlossOk
  have hloss12Ok := (Ball48.ok_of_add hlossOk).1
  have hloss3Ok := (Ball48.ok_of_add hlossOk).2
  have hc2TermOk := (Ball48.ok_of_add hloss12Ok).1
  have hc3TermOk := (Ball48.ok_of_add hloss12Ok).2
  have hc2Ok := (Ball48.ok_of_mul hc2TermOk).1
  have heu4MOk := (Ball48.ok_of_mul hc2TermOk).2
  have hc3Ok := (Ball48.ok_of_mul hc3TermOk).1
  have heu6MOk := (Ball48.ok_of_mul hc3TermOk).2
  have htau3Ok := (Ball48.ok_of_mul hloss3Ok).1
  have heu6FullOk := (Ball48.ok_of_mul hloss3Ok).2
  have heu4MOk' := heu4MOk
  unfold zone3Eu4MBall_25_256 at heu4MOk'
  have heu4M12Ok := (Ball48.ok_of_add heu4MOk').1
  have heu4Ok := (Ball48.ok_of_add heu4MOk').2
  have h6mu2eu2Ok := (Ball48.ok_of_add heu4M12Ok).1
  have h4mueu3Ok := (Ball48.ok_of_add heu4M12Ok).2
  have heu2Ok := (Ball48.ok_of_mul h6mu2eu2Ok).2
  have heu3Ok := (Ball48.ok_of_mul h4mueu3Ok).2
  have heu2Ok' := heu2Ok
  unfold zone3Eu2Ball_25_256 at heu2Ok'
  have hr2MaxOk := (Ball48.ok_of_mul (Ball48.ok_of_add heu2Ok').2).1
  have hrMaxOk := Ball48.ok_of_sq hr2MaxOk
  have hdrOk := (Ball48.ok_of_mul (Ball48.ok_of_add heu2Ok').2).2
  have heu4Ok' := heu4Ok
  unfold zone3Eu4Ball_25_256 at heu4Ok'
  have hP2Ok := (Ball48.ok_of_mul heu4Ok').2
  have heu6MOk' := heu6MOk
  unfold zone3Eu6MBall_25_256 at heu6MOk'
  have heu6M14Ok := (Ball48.ok_of_add heu6MOk').1
  have heu6Ok := (Ball48.ok_of_add heu6MOk').2
  have heu6M13Ok := (Ball48.ok_of_add heu6M14Ok).1
  have h6mueu5Ok := (Ball48.ok_of_add heu6M14Ok).2
  have heu6M12Ok := (Ball48.ok_of_add heu6M13Ok).1
  have h15mu2eu4Ok := (Ball48.ok_of_add heu6M13Ok).2
  have h15mu4eu2Ok := (Ball48.ok_of_add heu6M12Ok).1
  have h20mu3eu3Ok := (Ball48.ok_of_add heu6M12Ok).2
  have heu5Ok := (Ball48.ok_of_mul h6mueu5Ok).2
  have heu5Ok' := heu5Ok
  unfold zone3Eu5Ball_25_256 at heu5Ok'
  have heu5_1Ok := (Ball48.ok_of_mul heu5Ok').1
  have hsqP2Ok := (Ball48.ok_of_mul heu5_1Ok).2
  have hsqP3Ok := (Ball48.ok_of_mul heu5Ok').2
  have heu6Ok' := heu6Ok
  unfold zone3Eu6Ball_25_256 at heu6Ok'
  have hP3Ok := (Ball48.ok_of_mul heu6Ok').2
  have hmu2Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul h6mu2eu2Ok).1).2
  have hmuOk := Ball48.ok_of_sq hmu2Ok
  have cmu : zone3MuBall_25_256.contains μ :=
    Ball48.ofInterval_sound hmuOk (by norm_num; exact hμ0) (by norm_num; exact hμ1)
  have cmu2 : (Ball48.sq zone3MuBall_25_256).contains (μ ^ 2) := by
    rw [sq]; exact Ball48.sq_sound cmu hmu2Ok
  have crMax : zone3RMaxBall_25_256.contains (25 / 256 : ℝ) := (Ball48.ofRat_sound 25 256 hrMaxOk).2
  have cr2Max : (Ball48.sq zone3RMaxBall_25_256).contains ((25 / 256 : ℝ) ^ 2) := by
    rw [sq]; exact Ball48.sq_sound crMax hr2MaxOk
  have cdel := zone3_deltaRem_sound_25_256 cWc_y hy_le_one hμ0 hμ1 hdrOk
  obtain ⟨P2R, cP2, hP2_le⟩ := zone3_P2_sound_25_256 ha_x cWc_y hx2_le_y cdel hP2Ok
  obtain ⟨P3R, cP3, hP3_le⟩ := zone3_P3_sound_25_256 ha_x cWc_y hx_nn hx2_le_y cdel hP3Ok
  obtain ⟨uP2, huP20, hP2R_uP2, hsqP2_le, cuP2⟩ := Ball48.sqrtUb_sound cP2 hsqP2Ok
  obtain ⟨uP3, huP30, hP3R_uP3, hsqP3_le, cuP3⟩ := Ball48.sqrtUb_sound cP3 hsqP3Ok
  obtain ⟨eu3R, ceu3, heu3_le⟩ := zone3_eu3_sound_25_256 ha_x cWc_y cdel heu3Ok
  have hP2_nn : 0 ≤ zone3P2 (25 / 256) x y μ := zone3P2_nonneg_25_256 _ _ _ _ (by norm_num) (le_trans (sq_nonneg x) hx2_le_y)
  have hP3_nn : 0 ≤ zone3P3 (25 / 256) x y μ := zone3P3_nonneg_25_256 _ _ _ _ (by norm_num) (le_trans (sq_nonneg x) hx2_le_y)
  have hdel_nn : 0 ≤ zone3DeltaRem y μ := le_max_left _ _
  have ceu2 : (zone3Eu2Ball_25_256 Wc).contains (zone3Eu2R2 (25 / 256) y μ) := by
    unfold zone3Eu2Ball_25_256 zone3Eu2R2
    exact Ball48.add_sound cWc_y (Ball48.mul_sound cr2Max cdel (Ball48.ok_of_add heu2Ok').2) heu2Ok
  set eu4R := (25 / 256 : ℝ) ^ 2 * P2R
  set eu5R := (25 / 256 : ℝ) ^ 3 * Real.sqrt uP2 * Real.sqrt uP3
  set eu6R := ((25 / 256 : ℝ) ^ 2) ^ 2 * P3R
  have ceu4 : (zone3Eu4Ball_25_256 a Wc).contains eu4R := by
    unfold zone3Eu4Ball_25_256
    exact Ball48.mul_sound cr2Max cP2 heu4Ok
  have ceu5 : (zone3Eu5Ball_25_256 a Wc).contains eu5R := by
    unfold zone3Eu5Ball_25_256
    have hr3 := Ball48.mul_sound cr2Max crMax (Ball48.ok_of_mul heu5_1Ok).1
    have h1 := Ball48.mul_sound hr3 cuP2 heu5_1Ok
    have h2 := Ball48.mul_sound h1 cuP3 heu5Ok
    rw [show eu5R = (25 / 256 : ℝ) ^ 2 * (25 / 256 : ℝ) * Real.sqrt uP2 * Real.sqrt uP3 by dsimp [eu5R]; ring]
    exact h2
  have ceu6 : (zone3Eu6Ball_25_256 a Wc).contains eu6R := by
    unfold zone3Eu6Ball_25_256
    have cr4Max : (Ball48.sq (Ball48.sq zone3RMaxBall_25_256)).contains (((25 / 256 : ℝ) ^ 2) ^ 2) := by
      rw [sq]; exact Ball48.sq_sound cr2Max (Ball48.ok_of_mul heu6Ok').1
    exact Ball48.mul_sound cr4Max cP3 heu6Ok
  set eu4MR := 6 * μ ^ 2 * zone3Eu2R2 (25 / 256) y μ + 4 * μ * eu3R + eu4R
  set eu6MR := 15 * (μ ^ 2) ^ 2 * zone3Eu2R2 (25 / 256) y μ + 20 * (μ ^ 2 * μ) * eu3R +
    15 * μ ^ 2 * eu4R + 6 * μ * eu5R + eu6R
  set eu6FullR := 576 * (μ ^ 2) ^ 2 * (25 / 256 : ℝ) ^ 2 + eu6MR
  set lossR := (5 / 128 : ℝ) * eu4MR + (21 / 1024 : ℝ) * eu6MR + QStab.tau3 * eu6FullR
  have ceu4M : (zone3Eu4MBall_25_256 a Wc).contains eu4MR := by
    unfold zone3Eu4MBall_25_256
    have t1 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul (Ball48.ok_of_mul h6mu2eu2Ok).1).1)
      cmu2 (Ball48.ok_of_mul h6mu2eu2Ok).1) ceu2 h6mu2eu2Ok
    have t2 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul h4mueu3Ok).1).1)
      cmu (Ball48.ok_of_mul h4mueu3Ok).1) ceu3 h4mueu3Ok
    have h := Ball48.add_sound (Ball48.add_sound t1 t2 heu4M12Ok) ceu4 heu4MOk
    convert h using 1
  have ceu6M : (zone3Eu6MBall_25_256 a Wc).contains eu6MR := by
    unfold zone3Eu6MBall_25_256
    have hmu4Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul h15mu4eu2Ok).1).2
    have hmu3Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul h20mu3eu3Ok).1).2
    have cmu4 := Ball48.sq_sound cmu2 hmu4Ok
    have cmu3 := Ball48.mul_sound cmu2 cmu hmu3Ok
    have t1 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul (Ball48.ok_of_mul h15mu4eu2Ok).1).1)
      cmu4 (Ball48.ok_of_mul h15mu4eu2Ok).1) ceu2 h15mu4eu2Ok
    have t2 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 20 (Ball48.ok_of_mul (Ball48.ok_of_mul h20mu3eu3Ok).1).1)
      cmu3 (Ball48.ok_of_mul h20mu3eu3Ok).1) ceu3 h20mu3eu3Ok
    have t3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 15 (Ball48.ok_of_mul (Ball48.ok_of_mul h15mu2eu4Ok).1).1)
      cmu2 (Ball48.ok_of_mul h15mu2eu4Ok).1) ceu4 h15mu2eu4Ok
    have t4 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul (Ball48.ok_of_mul h6mueu5Ok).1).1)
      cmu (Ball48.ok_of_mul h6mueu5Ok).1) ceu5 h6mueu5Ok
    have h := Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound
      t1 t2 heu6M12Ok) t3 heu6M13Ok) t4 heu6M14Ok) ceu6 heu6MOk
    rw [show eu6MR = (15 : ℝ) * (μ ^ 2 * μ ^ 2) * zone3Eu2R2 (25 / 256) y μ + (20 : ℝ) * (μ ^ 2 * μ) * eu3R +
      (15 : ℝ) * μ ^ 2 * eu4R + (6 : ℝ) * μ * eu5R + eu6R by dsimp [eu6MR]; ring]
    exact h
  have ceu6Full : (zone3Eu6FullBall_25_256 a Wc).contains eu6FullR := by
    unfold zone3Eu6FullBall_25_256
    have heu6F1 := (Ball48.ok_of_add heu6FullOk).1
    have h576Ok := (Ball48.ok_of_mul heu6F1).1
    have cmu4 := Ball48.sq_sound cmu2 (Ball48.ok_of_mul h576Ok).2
    have t1 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 576 (Ball48.ok_of_mul h576Ok).1) cmu4 h576Ok)
      cr2Max heu6F1
    have h := Ball48.add_sound t1 ceu6M heu6FullOk
    rw [show eu6FullR = (576 : ℝ) * (μ ^ 2 * μ ^ 2) * (25 / 256 : ℝ) ^ 2 + eu6MR by dsimp [eu6FullR]; ring]
    exact h
  have closs : (zone3BulkLossBall_25_256 a Wc).contains lossR := by
    have cc2 := (Ball48.ofRat_sound 5 128 hc2Ok).2
    have cc3 := (Ball48.ofRat_sound 21 1024 hc3Ok).2
    have ctau := zone3_tau3_sound_25_256 htau3Ok
    have h := Ball48.add_sound
      (Ball48.add_sound (Ball48.mul_sound cc2 ceu4M hc2TermOk) (Ball48.mul_sound cc3 ceu6M hc3TermOk) hloss12Ok)
      (Ball48.mul_sound ctau ceu6Full hloss3Ok) hlossOk
    rw [show lossR = (5 / 128 : ℝ) * eu4MR + (21 / 1024 : ℝ) * eu6MR + QStab.tau3 * eu6FullR by rfl]
    exact h
  have heu4_le : zone3Eu4R2 (25 / 256) x y μ ≤ eu4R := by
    unfold zone3Eu4R2; exact mul_le_mul_of_nonneg_left hP2_le (by norm_num)
  have heu6_le : zone3Eu6R2 (25 / 256) x y μ ≤ eu6R := by
    unfold zone3Eu6R2
    have h1 := mul_le_mul_of_nonneg_left hP3_le (by norm_num : (0 : ℝ) ≤ ((25 / 256 : ℝ) ^ 2) ^ 2)
    have heq : (25 / 256 : ℝ) ^ 4 * zone3P3 (25 / 256) x y μ = ((25 / 256 : ℝ) ^ 2) ^ 2 * zone3P3 (25 / 256) x y μ := by ring
    dsimp [eu6R]; linarith
  have heu5_le : zone3Eu5R2 (25 / 256) x y μ ≤ eu5R := by
    unfold zone3Eu5R2
    have hs2 := Real.sqrt_le_sqrt (le_trans hP2_le hP2R_uP2)
    have hs3 := Real.sqrt_le_sqrt (le_trans hP3_le hP3R_uP3)
    have h1 : (25 / 256 : ℝ) ^ 3 * Real.sqrt (zone3P2 (25 / 256) x y μ) ≤ (25 / 256 : ℝ) ^ 3 * Real.sqrt uP2 :=
      mul_le_mul_of_nonneg_left hs2 (by norm_num)
    exact mul_le_mul h1 hs3 (Real.sqrt_nonneg _) (by positivity)
  have heu4M_le : zone3Eu4MR2 (25 / 256) x y μ ≤ eu4MR := by
    unfold zone3Eu4MR2
    have t2 := mul_le_mul_of_nonneg_left heu3_le (by positivity : (0 : ℝ) ≤ 4 * μ)
    linarith
  have heu6M_le : zone3Eu6MR2 (25 / 256) x y μ ≤ eu6MR := by
    unfold zone3Eu6MR2
    have hmu3_nn : 0 ≤ μ ^ 3 := pow_nonneg hμ0 3
    have t2 := mul_le_mul_of_nonneg_left heu3_le (by positivity : (0 : ℝ) ≤ 20 * μ ^ 3)
    have t3 := mul_le_mul_of_nonneg_left heu4_le (by positivity : (0 : ℝ) ≤ 15 * μ ^ 2)
    have t4 := mul_le_mul_of_nonneg_left heu5_le (by positivity : (0 : ℝ) ≤ 6 * μ)
    have hmu4_eq : (μ ^ 2) ^ 2 = μ ^ 4 := by ring
    have hmu3_eq : μ ^ 2 * μ = μ ^ 3 := by ring
    dsimp [eu6MR]; rw [hmu4_eq, hmu3_eq]; linarith
  have heu6Full_le : zone3Eu6R2Full (25 / 256) x y μ ≤ eu6FullR := by
    unfold zone3Eu6R2Full
    have hmu4_eq : (μ ^ 2) ^ 2 = μ ^ 4 := by ring
    dsimp [eu6FullR]; rw [hmu4_eq]; linarith
  have htau0 : 0 ≤ QStab.tau3 := QStab.tau3_nonneg_le_tauU.1
  have hloss_le : zone3BulkLoss (25 / 256) x y μ ≤ lossR := by
    unfold zone3BulkLoss
    have b1 := mul_le_mul_of_nonneg_left heu4M_le (by norm_num : (0 : ℝ) ≤ 5 / 128)
    have b2 := mul_le_mul_of_nonneg_left heu6M_le (by norm_num : (0 : ℝ) ≤ 21 / 1024)
    have b3 := mul_le_mul_of_nonneg_left heu6Full_le htau0
    dsimp [lossR]; linarith
  exact ⟨lossR, closs, hloss_le⟩

private def zone3WcBall_25_256 (wClipLo wClipHi : Ball48) : Ball48 :=
  { mid := Nat.div (Nat.add wClipLo.mid wClipHi.mid) 2
  , rad := Nat.add (Nat.div (Nat.add (Nat.sub wClipHi.mid wClipLo.mid) 1) 2)
                   (Nat.max wClipLo.rad wClipHi.rad)
  , ok := true }

private lemma zone3_bulk_leaf_core_25_256
    {a Wc : Ball48} {x y : ℝ}
    (ha_x : a.contains x) (cWc_y : Wc.contains y)
    (hx_nn : 0 ≤ x) (hx2_le_y : x ^ 2 ≤ y) (hy_le_one : y ≤ 1)
    (hpred : (Ball48.sub (zone3BulkGainBall_25_256 a Wc) (zone3BulkLossBall_25_256 a Wc)).isPos = true) :
    ∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 25 / 256 → 0 ≤ μ → μ ≤ 3 / 32 →
      zone3BulkLoss (25 / 256) x y μ < zone3BulkGain25_256 ρ x y μ := by
  intro ρ μ hρ0 hρ1 hμ0 hμ1
  have hdiffOk := Ball48.ok_of_isPos hpred
  have hgainOk := (Ball48.ok_of_sub hdiffOk).1
  have hlossOk := (Ball48.ok_of_sub hdiffOk).2
  have cgain := zone3_bulk_gain_sound_25_256 ha_x cWc_y hx2_le_y hy_le_one hρ0 hρ1 hμ0 hμ1 hgainOk
  obtain ⟨lossR, closs, hloss_le⟩ :=
    zone3_bulk_loss_sound_25_256 ha_x cWc_y hx_nn hx2_le_y hy_le_one hμ0 hμ1 hlossOk
  have hgt := Ball48.isPos_sound hpred (Ball48.sub_sound cgain closs hdiffOk)
  linarith

private lemma zone3_bulk_pred_branch45_25_256 (a W : Ball48)
    (hb1 : (Ball48.sub (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
      { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }).isPos ≠ true)
    (hb2a : (Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
      (ballMax
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }))
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })))).isPos ≠ true)
    (hb2b : (Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
      (ballMax
        (Ball48.add (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })
              (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })))))
        (Ball48.add (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })
          (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })
              (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok }))))))).isPos ≠ true)
    (hb3 : ((Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })).isPos &&
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok })
        (Ball48.sub { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
          (Ball48.sq { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok })))
        (Ball48.sub (Ball48.ofInt 1) { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok })).isPos) ≠ true)
    (hnotgt : ¬ ((ballMax
        { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok })).mid >
      (ballMin
        { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } (Ball48.ofInt 1)).mid))
    (hpred : predZone3Bulk a W = true) :
    let Wc := zone3WcBall_25_256
      (ballMax { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
        (Ball48.sq { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }))
      (ballMin { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok } (Ball48.ofInt 1))
    (Ball48.sub (zone3BulkGainBall_25_256 a Wc) (zone3BulkLossBall_25_256 a Wc)).isPos = true := by
  unfold predZone3Bulk at hpred
  extract_lets oneB aLoB aHiB wLoB wHiB cap1LoB cap1HiB omAloB omAhiB sq3B cap2LoB cap2HiB cFknB
    wClipLoB wClipHiB WcB muB mu2B rB r2B rMaxB r2MaxB deltaRemB fknLbB deltaRemEffB gainB
    w2B w3B a4B a6B E2B E3B sqDelB sqWB ell2B rk2B P2B ell3B rk3B
    e3_2B e3_3B e3_4B r3_2B r3_3B r3_4B r3_5B r3_6B P3B
    eu2R2B eu4R2B eu6R2B eu3R2B eu5R2B eu4MR2B eu6MR2B eu6R2FullB
    c2B c3B tau3B lossB at hpred
  rw [ite_eq_right] at hpred; swap; · exact hb1
  rw [ite_eq_right] at hpred; swap; · exact hb2a
  rw [ite_eq_right] at hpred; swap; · exact hb2b
  rw [ite_eq_right] at hpred; swap; · exact hb3
  rw [ite_eq_right] at hpred; swap; · exact hnotgt
  exact hpred

private lemma zone3_bulk_branch1_sound_25_256
    {x0n : Int} {x0d : Nat} {x1n : Int} {x1d : Nat}
    {aLo wHi : Ball48} {x y aLoVal wHiVal : ℝ}
    (hx0n : 0 ≤ x0n) (hbxa : (ballOfInterval x0n x0d x1n x1d).ok = true)
    (haLo_mid : aLo.mid = Nat.sub (ballOfInterval x0n x0d x1n x1d).mid (ballOfInterval x0n x0d x1n x1d).rad)
    (haLo_val : aLoVal = ((aLo.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))
    (caLo : aLo.contains aLoVal) (cwHi : wHi.contains wHiVal)
    (haLo_le_x : aLoVal ≤ x) (hy_le_wHi : y ≤ wHiVal) (hyhalf : 1 / 2 ≤ wHiVal)
    (hb1 : (Ball48.sub (Ball48.sq aLo) wHi).isPos = true) :
    y < x ^ 2 := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hsubOk := Ball48.ok_of_isPos hb1
  have hsqOk := (Ball48.ok_of_sub hsubOk).1
  have hgt := Ball48.isPos_sound hb1 (Ball48.sub_sound (Ball48.sq_sound caLo hsqOk) cwHi hsubOk)
  have hwHi_lt : wHiVal < aLoVal ^ 2 := by linarith
  by_cases haLo0 : 0 ≤ aLoVal
  · have hsq : aLoVal ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ haLo0 haLo_le_x 2; linarith
  · have hmid_lt : aLo.mid < O48 := by
      have : (aLo.mid : ℝ) < (O48 : ℝ) := by
        by_contra h; push Not at h
        have : 0 ≤ aLoVal := by rw [haLo_val]; exact div_nonneg (sub_nonneg.mpr h) hS.le
        linarith
      exact_mod_cast this
    have hlo2 : O48 ≤ aLo.mid + 2 := by rw [haLo_mid]; exact ballOfInterval_lo_ge_25_256 hx0n hbxa
    have haLo_lb : -(2 : ℝ) / (S48 : ℝ) ≤ aLoVal := by
      have h1 : (O48 : ℝ) - 2 ≤ (aLo.mid : ℝ) := by
        have : O48 - 2 ≤ aLo.mid := by omega
        have : ((O48 - 2 : Nat) : ℝ) ≤ (aLo.mid : ℝ) := by exact_mod_cast this
        have hO2 : 2 ≤ O48 := by unfold O48; norm_num
        rw [Nat.cast_sub hO2] at this; push_cast at this; linarith
      rw [haLo_val]; exact div_le_div_of_nonneg_right (by linarith) hS.le
    have hsq_tiny : aLoVal ^ 2 ≤ 4 / (S48 : ℝ) ^ 2 := by
      have haLo_lb' : -(2 / (S48 : ℝ)) ≤ aLoVal := by
        linarith [haLo_lb, show -(2 / (S48 : ℝ)) = (-2 : ℝ) / (S48 : ℝ) by ring]
      have : |aLoVal| ≤ 2 / (S48 : ℝ) := abs_le.mpr ⟨haLo_lb', by linarith⟩
      rw [← sq_abs]; calc |aLoVal| ^ 2 ≤ (2 / (S48 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = 4 / (S48 : ℝ) ^ 2 := by ring
    have hS_big : 4 / (S48 : ℝ) ^ 2 < 1 / 2 := by unfold S48; norm_num
    exfalso; linarith

private lemma zone3_bulk_branch2a_sound_25_256
    {aLo aHi wLo : Ball48} {x y aLoVal aHiVal wLoVal : ℝ}
    (caLo : aLo.contains aLoVal) (caHi : aHi.contains aHiVal) (cwLo : wLo.contains wLoVal)
    (haLo_le_x : aLoVal ≤ x) (hx_le_aHi : x ≤ aHiVal) (hwLo_le_y : wLoVal ≤ y)
    (hb2a : (Ball48.sub wLo (ballMax
      (Ball48.add (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sq aLo))
      (Ball48.add (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sq aHi)))).isPos = true) :
    1 - x + x ^ 2 < y := by
  have hsubOk := Ball48.ok_of_isPos hb2a
  have hmaxOk := (Ball48.ok_of_sub hsubOk).2
  have hcap1LoOk := (Ball48.ok_of_max hmaxOk).1
  have hcap1HiOk := (Ball48.ok_of_max hmaxOk).2
  have h1mloOk := (Ball48.ok_of_add hcap1LoOk).1
  have hsqloOk := (Ball48.ok_of_add hcap1LoOk).2
  have h1mhiOk := (Ball48.ok_of_add hcap1HiOk).1
  have hsqhiOk := (Ball48.ok_of_add hcap1HiOk).2
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mloOk).1
  have cc1Lo := Ball48.add_sound (Ball48.sub_sound c1 caLo h1mloOk) (Ball48.sq_sound caLo hsqloOk) hcap1LoOk
  have cc1Hi := Ball48.add_sound (Ball48.sub_sound c1 caHi h1mhiOk) (Ball48.sq_sound caHi hsqhiOk) hcap1HiOk
  have cc1Lo' : (Ball48.add (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sq aLo)).contains
      (1 - aLoVal + aLoVal ^ 2) := by convert cc1Lo using 1; push_cast; ring
  have cc1Hi' : (Ball48.add (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sq aHi)).contains
      (1 - aHiVal + aHiVal ^ 2) := by convert cc1Hi using 1; push_cast; ring
  have hnn1 : 0 ≤ (1 - aLoVal + aLoVal ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
    have : (0 : ℝ) ≤ 1 - aLoVal + aLoVal ^ 2 := by nlinarith [sq_nonneg (aLoVal - 1 / 2)]
    positivity
  have hnn2 : 0 ≤ (1 - aHiVal + aHiVal ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
    have : (0 : ℝ) ≤ 1 - aHiVal + aHiVal ^ 2 := by nlinarith [sq_nonneg (aHiVal - 1 / 2)]
    positivity
  have cmax := Ball48.max_sound cc1Lo' cc1Hi' (Or.inr hnn1) (Or.inr hnn2) hmaxOk
  have hgt := Ball48.isPos_sound hb2a (Ball48.sub_sound cwLo cmax hsubOk)
  have hcap1 := cap1_interval_max_25_256 haLo_le_x hx_le_aHi
  linarith

private lemma zone3_bulk_branch2b_sound_25_256
    {aLo aHi wLo : Ball48} {x y aLoVal aHiVal wLoVal : ℝ}
    (caLo : aLo.contains aLoVal) (caHi : aHi.contains aHiVal) (cwLo : wLo.contains wLoVal)
    (haLo_le_x : aLoVal ≤ x) (hx_le_aHi : x ≤ aHiVal) (hwLo_le_y : wLoVal ≤ y)
    (hb2b : (Ball48.sub wLo (ballMax
      (Ball48.add (Ball48.sq aLo) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
        (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aLo)))))
      (Ball48.add (Ball48.sq aHi) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
        (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aHi))))))).isPos = true) :
    x ^ 2 + Real.sqrt 3 * (1 - x) * Real.sqrt (1 - x) < y := by
  have hsubOk := Ball48.ok_of_isPos hb2b
  have hmaxOk := (Ball48.ok_of_sub hsubOk).2
  have hcap2LoOk := (Ball48.ok_of_max hmaxOk).1
  have hcap2HiOk := (Ball48.ok_of_max hmaxOk).2
  have hsqloOk := (Ball48.ok_of_add hcap2LoOk).1
  have hm1loOk := (Ball48.ok_of_add hcap2LoOk).2
  have hsq3Ok := (Ball48.ok_of_mul hm1loOk).1
  have hm2loOk := (Ball48.ok_of_mul hm1loOk).2
  have homloOk := (Ball48.ok_of_mul hm2loOk).1
  have hsqomloOk := (Ball48.ok_of_mul hm2loOk).2
  have hsqhiOk := (Ball48.ok_of_add hcap2HiOk).1
  have hm1hiOk := (Ball48.ok_of_add hcap2HiOk).2
  have hm2hiOk := (Ball48.ok_of_mul hm1hiOk).2
  have homhiOk := (Ball48.ok_of_mul hm2hiOk).1
  have hsqomhiOk := (Ball48.ok_of_mul hm2hiOk).2
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub homloOk).1
  have c3 := Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)
  have csq3 := (Ball48.sqrt_sound c3 hsq3Ok).2
  have comlo := Ball48.sub_sound c1 caLo homloOk
  have comhi := Ball48.sub_sound c1 caHi homhiOk
  have hsqomlo := Ball48.sqrt_sound comlo hsqomloOk
  have hsqomhi := Ball48.sqrt_sound comhi hsqomhiOk
  have cc2Lo := Ball48.add_sound (Ball48.sq_sound caLo hsqloOk)
    (Ball48.mul_sound csq3 (Ball48.mul_sound comlo hsqomlo.2 hm2loOk) hm1loOk) hcap2LoOk
  have cc2Hi := Ball48.add_sound (Ball48.sq_sound caHi hsqhiOk)
    (Ball48.mul_sound csq3 (Ball48.mul_sound comhi hsqomhi.2 hm2hiOk) hm1hiOk) hcap2HiOk
  have cc2Lo' : (Ball48.add (Ball48.sq aLo) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
      (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aLo))))).contains
      (aLoVal ^ 2 + Real.sqrt 3 * (1 - aLoVal) * Real.sqrt (1 - aLoVal)) := by
    convert cc2Lo using 1; push_cast; ring
  have cc2Hi' : (Ball48.add (Ball48.sq aHi) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
      (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aHi))))).contains
      (aHiVal ^ 2 + Real.sqrt 3 * (1 - aHiVal) * Real.sqrt (1 - aHiVal)) := by
    convert cc2Hi using 1; push_cast; ring
  have h1malo : 0 ≤ 1 - aLoVal := by have h := hsqomlo.1; push_cast at h; linarith
  have h1mahi : 0 ≤ 1 - aHiVal := by have h := hsqomhi.1; push_cast at h; linarith
  have hnn1 : 0 ≤ (aLoVal ^ 2 + Real.sqrt 3 * (1 - aLoVal) * Real.sqrt (1 - aLoVal)) * (S48 : ℝ) + (O48 : ℝ) := by
    have : 0 ≤ aLoVal ^ 2 + Real.sqrt 3 * (1 - aLoVal) * Real.sqrt (1 - aLoVal) := by positivity
    positivity
  have hnn2 : 0 ≤ (aHiVal ^ 2 + Real.sqrt 3 * (1 - aHiVal) * Real.sqrt (1 - aHiVal)) * (S48 : ℝ) + (O48 : ℝ) := by
    have : 0 ≤ aHiVal ^ 2 + Real.sqrt 3 * (1 - aHiVal) * Real.sqrt (1 - aHiVal) := by positivity
    positivity
  have cmax := Ball48.max_sound cc2Lo' cc2Hi' (Or.inr hnn1) (Or.inr hnn2) hmaxOk
  have hgt := Ball48.isPos_sound hb2b (Ball48.sub_sound cwLo cmax hsubOk)
  have haHi_le1 : aHiVal ≤ 1 := by linarith [h1mahi]
  have hcap2 := cap2_interval_max_25_256 haLo_le_x hx_le_aHi haHi_le1
  linarith

private lemma zone3_bulk_branch3_sound_25_256
    {aHi wLo : Ball48} {x y aHiVal wLoVal : ℝ}
    (caHi : aHi.contains aHiVal) (cwLo : wLo.contains wLoVal)
    (hx_nn : 0 ≤ x) (hx_le_aHi : x ≤ aHiVal) (hwLo_le_y : wLoVal ≤ y)
    (hb3 : ((Ball48.sub wLo (Ball48.sq aHi)).isPos &&
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) wLo) (Ball48.sub wLo (Ball48.sq aHi)))
        (Ball48.sub (Ball48.ofInt 1) wLo)).isPos) = true) :
    x ^ 2 < y ∧ 1 - y < (1435 / 10000 : ℝ) * y * (y - x ^ 2) := by
  have hb3' := (Bool.and_eq_true _ _).mp hb3
  have hsub1Ok := Ball48.ok_of_isPos hb3'.1
  have hsqaHiOk := (Ball48.ok_of_sub hsub1Ok).2
  have hgt1 := Ball48.isPos_sound hb3'.1 (Ball48.sub_sound cwLo (Ball48.sq_sound caHi hsqaHiOk) hsub1Ok)
  have hsub2Ok := Ball48.ok_of_isPos hb3'.2
  have hlhsOk := (Ball48.ok_of_sub hsub2Ok).1
  have hrhsOk := (Ball48.ok_of_sub hsub2Ok).2
  have hm1Ok := (Ball48.ok_of_mul hlhsOk).1
  have hfknOk := (Ball48.ok_of_mul hm1Ok).1
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub hrhsOk).1
  have cfkn := (Ball48.ofRat_sound 1435 10000 hfknOk).2
  have clhs := Ball48.mul_sound (Ball48.mul_sound cfkn cwLo hm1Ok)
    (Ball48.sub_sound cwLo (Ball48.sq_sound caHi hsqaHiOk) hsub1Ok) hlhsOk
  have crhs := Ball48.sub_sound c1 cwLo hrhsOk
  have hgt2 := Ball48.isPos_sound hb3'.2 (Ball48.sub_sound clhs crhs hsub2Ok)
  have ha_sq_le : x ^ 2 ≤ aHiVal ^ 2 := by
    have : |x| ≤ |aHiVal| := by
      rw [abs_of_nonneg hx_nn, abs_of_nonneg (le_trans hx_nn hx_le_aHi)]; exact hx_le_aHi
    rw [← sq_abs x, ← sq_abs aHiVal]; exact pow_le_pow_left₀ (abs_nonneg x) this 2
  have hwLo_pos : 0 < wLoVal := lt_of_le_of_lt (sq_nonneg aHiVal) (by linarith)
  have hgap_pos : 0 < wLoVal - aHiVal ^ 2 := by linarith
  have hgap_le : wLoVal - aHiVal ^ 2 ≤ y - x ^ 2 := by linarith
  have hprod_le : (1435 / 10000 : ℝ) * wLoVal * (wLoVal - aHiVal ^ 2) ≤
      (1435 / 10000 : ℝ) * y * (y - x ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hwLo_le_y (by norm_num)) hgap_le hgap_pos.le (by linarith)
  push_cast at hgt2
  exact ⟨by linarith, by linarith⟩

private lemma zone3_bulk_wClip_sound_25_256
    {x0n : Int} {x0d : Nat} {x1n : Int} {x1d : Nat}
    {y0n : Int} {y0d : Nat} {y1n : Int} {y1d : Nat}
    (hx0n : 0 ≤ x0n)
    (hx27 : (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40)
    (hygap : (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyhalf : 1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyone : (y1n : ℝ) / (y1d : ℝ) ≤ 1)
    (hbxa : (ballOfInterval x0n x0d x1n x1d).ok = true)
    (hbya : (ballOfInterval y0n y0d y1n y1d).ok = true)
    {x y aLoVal wLoVal wHiVal : ℝ}
    (haLo_le_x0 : aLoVal ≤ (x0n : ℝ) / (x0d : ℝ))
    (haLo_le_x : aLoVal ≤ x)
    (hwLo_le_y0 : wLoVal ≤ (y0n : ℝ) / (y0d : ℝ))
    (hwLo_le_y : wLoVal ≤ y)
    (hy1_le_wHi : (y1n : ℝ) / (y1d : ℝ) ≤ wHiVal)
    (hy_le_wHi : y ≤ wHiVal)
    (hy1 : y ≤ (y1n : ℝ) / (y1d : ℝ))
    (hx2_le_y : x ^ 2 ≤ y)
    (caLo : ({ mid := Nat.sub (ballOfInterval x0n x0d x1n x1d).mid
                  (ballOfInterval x0n x0d x1n x1d).rad, rad := 0,
                  ok := (ballOfInterval x0n x0d x1n x1d).ok } : Ball48).contains aLoVal)
    (cwLo : ({ mid := Nat.sub (ballOfInterval y0n y0d y1n y1d).mid
                  (ballOfInterval y0n y0d y1n y1d).rad, rad := 0,
                  ok := (ballOfInterval y0n y0d y1n y1d).ok } : Ball48).contains wLoVal)
    (cwHi : ({ mid := Nat.add (ballOfInterval y0n y0d y1n y1d).mid
                  (ballOfInterval y0n y0d y1n y1d).rad, rad := 0,
                  ok := (ballOfInterval y0n y0d y1n y1d).ok } : Ball48).contains wHiVal)
    (haLo_val : aLoVal = ((Nat.sub (ballOfInterval x0n x0d x1n x1d).mid
      (ballOfInterval x0n x0d x1n x1d).rad : Nat) - (O48 : ℝ)) / (S48 : ℝ))
    (hwLo_val : wLoVal = ((Nat.sub (ballOfInterval y0n y0d y1n y1d).mid
      (ballOfInterval y0n y0d y1n y1d).rad : Nat) - (O48 : ℝ)) / (S48 : ℝ))
    (hwHi_val : wHiVal = ((Nat.add (ballOfInterval y0n y0d y1n y1d).mid
      (ballOfInterval y0n y0d y1n y1d).rad : Nat) - (O48 : ℝ)) / (S48 : ℝ)) :
    let a := ballOfInterval x0n x0d x1n x1d
    let W := ballOfInterval y0n y0d y1n y1d
    let aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
    let wLo : Ball48 := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
    let wHi : Ball48 := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }
    let wClipLo := ballMax wLo (Ball48.sq aLo)
    let wClipHi := ballMin wHi (Ball48.ofInt 1)
    ¬ (wClipLo.mid > wClipHi.mid) ∧ (zone3WcBall_25_256 wClipLo wClipHi).contains y := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  set a := ballOfInterval x0n x0d x1n x1d
  set W := ballOfInterval y0n y0d y1n y1d
  set aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
  set wLo : Ball48 := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
  set wHi : Ball48 := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }
  have hsq_ok : (Ball48.sq aLo).ok = true := by unfold Ball48.sq; simp [show aLo.ok = true from hbxa]
  have hsq_rad1 : (Ball48.sq aLo).rad ≤ 1 := by
    unfold Ball48.sq
    have hnot : (!aLo.ok) = false := by simp [show aLo.ok = true from hbxa]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, show aLo.rad = 0 from rfl,
      nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, Nat.add_zero, Nat.zero_le, Nat.sub_zero]
    split_ifs <;> omega
  have hsq_aLo_le : ∃ u_sq : ℝ, 0 ≤ u_sq ∧ u_sq ≤ (27 / 40 : ℝ) ^ 2 ∧
      u_sq ≤ x ^ 2 ∧ (Ball48.sq aLo).contains u_sq := by
    by_cases haLo0 : 0 ≤ aLoVal
    · refine ⟨aLoVal ^ 2, sq_nonneg _, pow_le_pow_left₀ haLo0 (le_trans haLo_le_x0 hx27) 2,
        pow_le_pow_left₀ haLo0 haLo_le_x 2, ?_⟩
      rw [sq]; exact Ball48.sq_sound caLo hsq_ok
    · have hmid_lt : aLo.mid < O48 := by
        have : (aLo.mid : ℝ) < (O48 : ℝ) := by
          by_contra h; push Not at h
          have : 0 ≤ aLoVal := by rw [haLo_val]; exact div_nonneg (sub_nonneg.mpr h) hS.le
          linarith
        exact_mod_cast this
      have hlo2 : O48 ≤ aLo.mid + 2 := ballOfInterval_lo_ge_25_256 hx0n hbxa
      exact ⟨0, le_rfl, by norm_num, sq_nonneg x,
        ball48_sq_small_neg_contains_zero_25_256 hbxa rfl hmid_lt (by omega)⟩
  obtain ⟨u_sq, hu_sq0, hu_sq27, hu_sq_x2, cu_sq⟩ := hsq_aLo_le
  have hnn_lo : 0 ≤ wLoVal * (S48 : ℝ) + (O48 : ℝ) := by
    rw [hwLo_val, div_mul_cancel₀ _ hS.ne']
    linarith [show (0 : ℝ) ≤ ((Nat.sub W.mid W.rad : Nat) : ℝ) from Nat.cast_nonneg _]
  have hnn_usq : 0 ≤ u_sq * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; positivity
  have hnn_hi : 0 ≤ wHiVal * (S48 : ℝ) + (O48 : ℝ) := by
    rw [hwHi_val, div_mul_cancel₀ _ hS.ne']
    linarith [show (0 : ℝ) ≤ ((Nat.add W.mid W.rad : Nat) : ℝ) from Nat.cast_nonneg _]
  set wClipLo := ballMax wLo (Ball48.sq aLo)
  set wClipHi := ballMin wHi (Ball48.ofInt 1)
  have hwClipLo_ok : wClipLo.ok = true := by
    dsimp [wClipLo, ballMax]
    simp only [show wLo.ok = true from hbya, hsq_ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hgt
    · exfalso
      change max (wLo.mid - wLo.rad) ((Ball48.sq aLo).mid - (Ball48.sq aLo).rad) >
        max (wLo.mid + wLo.rad) ((Ball48.sq aLo).mid + (Ball48.sq aLo).rad) at hgt
      have : max (wLo.mid - wLo.rad) ((Ball48.sq aLo).mid - (Ball48.sq aLo).rad) ≤
          max (wLo.mid + wLo.rad) ((Ball48.sq aLo).mid + (Ball48.sq aLo).rad) :=
        max_le_max (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
          (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
      omega
    · rfl
  have cwClipLo : wClipLo.contains (max wLoVal u_sq) :=
    Ball48.max_sound cwLo cu_sq (Or.inr hnn_lo) (Or.inr hnn_usq) hwClipLo_ok
  have hwClipLo_rad1 : wClipLo.rad ≤ 1 := by
    dsimp [wClipLo, ballMax]
    simp only [show wLo.ok = true from hbya, hsq_ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact Nat.zero_le 1
    · change ((max (wLo.mid + wLo.rad) ((Ball48.sq aLo).mid + (Ball48.sq aLo).rad) -
        max (wLo.mid - wLo.rad) ((Ball48.sq aLo).mid - (Ball48.sq aLo).rad)) + 1) / 2 ≤ 1
      have hwLoR : wLo.rad = 0 := rfl
      omega
  have hwClipHi_ok : wClipHi.ok = true := by
    dsimp [wClipHi, ballMin]
    have h1Ok : (Ball48.ofInt 1).ok = true := rfl
    simp only [show wHi.ok = true from hbya, h1Ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hgt
    · exfalso
      change min (wHi.mid - wHi.rad) ((Ball48.ofInt 1).mid - (Ball48.ofInt 1).rad) >
        min (wHi.mid + wHi.rad) ((Ball48.ofInt 1).mid + (Ball48.ofInt 1).rad) at hgt
      have : min (wHi.mid - wHi.rad) ((Ball48.ofInt 1).mid - (Ball48.ofInt 1).rad) ≤
          min (wHi.mid + wHi.rad) ((Ball48.ofInt 1).mid + (Ball48.ofInt 1).rad) :=
        min_le_min (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
          (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
      omega
    · rfl
  have hnn2 : 0 ≤ (1 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by unfold O48; positivity
  have cwClipHi : wClipHi.contains (min wHiVal 1) :=
    Ball48.min_sound cwHi (Ball48.ofInt_sound 1 rfl) (Or.inr hnn_hi) (Or.inr hnn2) hwClipHi_ok
  have hwClipHi_rad0 : wClipHi.rad = 0 := by
    dsimp [wClipHi, ballMin]
    have h1Ok : (Ball48.ofInt 1).ok = true := rfl
    simp only [show wHi.ok = true from hbya, h1Ok, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · rfl
    · change ((min (wHi.mid + wHi.rad) ((Ball48.ofInt 1).mid + (Ball48.ofInt 1).rad) -
        min (wHi.mid - wHi.rad) ((Ball48.ofInt 1).mid - (Ball48.ofInt 1).rad)) + 1) / 2 = 0
      have hwHiR : wHi.rad = 0 := rfl
      have h1R : (Ball48.ofInt 1).rad = 0 := rfl
      omega
  have hu_lo_ub : max wLoVal u_sq ≤ (y1n : ℝ) / (y1d : ℝ) - 1 / 100 := by
    apply max_le
    · linarith [hwLo_le_y0, hygap]
    · linarith [hu_sq27, hyhalf]
  have hu_hi_lb : (y1n : ℝ) / (y1d : ℝ) ≤ min wHiVal 1 := le_min hy1_le_wHi hyone
  have hwClip_mid_le : wClipLo.mid ≤ wClipHi.mid := by
    have hlo_sc := (Ball48.contains_iff_scaled wClipLo (max wLoVal u_sq)).mp cwClipLo
    have hhi_sc := (Ball48.contains_iff_scaled wClipHi (min wHiVal 1)).mp cwClipHi
    have h_mul : max wLoVal u_sq * (S48 : ℝ) + (1 / 100 : ℝ) * (S48 : ℝ) ≤ min wHiVal 1 * (S48 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (show max wLoVal u_sq + 1 / 100 ≤ min wHiVal 1 by linarith) hS.le
      linarith
    have hr0 : (wClipHi.rad : ℝ) = 0 := by exact_mod_cast hwClipHi_rad0
    have hr1 : (wClipLo.rad : ℝ) ≤ 1 := by exact_mod_cast hwClipLo_rad1
    have hS_100 : (1 : ℝ) < (1 / 100 : ℝ) * (S48 : ℝ) := by unfold S48; norm_num
    have hmid_lt_real : (wClipLo.mid : ℝ) < (wClipHi.mid : ℝ) := by
      linarith [hlo_sc.2.1, hhi_sc.2.2, hr0, hr1, hS_100, h_mul]
    exact Nat.le_of_lt (by exact_mod_cast hmid_lt_real)
  refine ⟨Nat.not_lt.mpr hwClip_mid_le, ?_⟩
  rw [Ball48.contains_iff_scaled]
  have hlo_sc := (Ball48.contains_iff_scaled wClipLo (max wLoVal u_sq)).mp cwClipLo
  have hhi_sc := (Ball48.contains_iff_scaled wClipHi (min wHiVal 1)).mp cwClipHi
  have h1 : (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) -
      (((wClipHi.mid - wClipLo.mid + 1) / 2 : Nat) : ℝ) ≤ (wClipLo.mid : ℝ) := by
    have hnat : (wClipLo.mid + wClipHi.mid) / 2 ≤ wClipLo.mid + (wClipHi.mid - wClipLo.mid + 1) / 2 := by omega
    have hcast : (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) ≤
        (wClipLo.mid : ℝ) + (((wClipHi.mid - wClipLo.mid + 1) / 2 : Nat) : ℝ) := by exact_mod_cast hnat
    linarith
  have h2 : (wClipHi.mid : ℝ) ≤ (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) +
      (((wClipHi.mid - wClipLo.mid + 1) / 2 : Nat) : ℝ) := by
    have : wClipHi.mid ≤ (wClipLo.mid + wClipHi.mid) / 2 + (wClipHi.mid - wClipLo.mid + 1) / 2 := by omega
    exact_mod_cast this
  have hmaxLo : (wClipLo.rad : ℝ) ≤ max (wClipLo.rad : ℝ) (wClipHi.rad : ℝ) := le_max_left _ _
  have hmaxHi : (wClipHi.rad : ℝ) ≤ max (wClipLo.rad : ℝ) (wClipHi.rad : ℝ) := le_max_right _ _
  have hlo_y : max wLoVal u_sq ≤ y := max_le hwLo_le_y (le_trans hu_sq_x2 hx2_le_y)
  have hy_hi : y ≤ min wHiVal 1 := le_min hy_le_wHi (le_trans hy1 hyone)
  refine ⟨rfl, ?_, ?_⟩
  · change (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) - (O48 : ℝ) -
        (((wClipHi.mid - wClipLo.mid + 1) / 2 + max wClipLo.rad wClipHi.rad : Nat) : ℝ) ≤
      y * (S48 : ℝ)
    push_cast
    have : max wLoVal u_sq * (S48 : ℝ) ≤ y * (S48 : ℝ) := mul_le_mul_of_nonneg_right hlo_y hS.le
    linarith [h1, hmaxLo, hlo_sc.2.1]
  · change y * (S48 : ℝ) ≤
      (((wClipLo.mid + wClipHi.mid) / 2 : Nat) : ℝ) - (O48 : ℝ) +
        (((wClipHi.mid - wClipLo.mid + 1) / 2 + max wClipLo.rad wClipHi.rad : Nat) : ℝ)
    push_cast
    have : y * (S48 : ℝ) ≤ min wHiVal 1 * (S48 : ℝ) := mul_le_mul_of_nonneg_right hy_hi hS.le
    linarith [h2, hmaxHi, hhi_sc.2.2]

private lemma zone3_bulk_leaf_sound_25_256
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (_hx0d : x0d ≠ 0) (_hx1d : x1d ≠ 0) (_hy0d : y0d ≠ 0) (_hy1d : y1d ≠ 0)
    (hx0n : 0 ≤ x0n) (hy0n : 0 ≤ y0n)
    (hx27 : (x0n : ℝ) / (x0d : ℝ) ≤ 27 / 40)
    (hygap : (y0n : ℝ) / (y0d : ℝ) + 1 / 8 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyhalf : 1 / 2 ≤ (y1n : ℝ) / (y1d : ℝ))
    (hyone : (y1n : ℝ) / (y1d : ℝ) ≤ 1)
    (hbxa : (ballOfInterval x0n x0d x1n x1d).ok = true)
    (hbya : (ballOfInterval y0n y0d y1n y1d).ok = true)
    (hpred : predZone3Bulk (ballOfInterval x0n x0d x1n x1d) (ballOfInterval y0n y0d y1n y1d) = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      y < x ^ 2 ∨
      1 - x + x ^ 2 < y ∨
      x ^ 2 + Real.sqrt 3 * (1 - x) * Real.sqrt (1 - x) < y ∨
      (x ^ 2 < y ∧ 1 - y < (1435 / 10000 : ℝ) * y * (y - x ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 25 / 256 → 0 ≤ μ → μ ≤ 3 / 32 →
        zone3BulkLoss (25 / 256) x y μ < zone3BulkGain25_256 ρ x y μ) := by
  set a := ballOfInterval x0n x0d x1n x1d
  set W := ballOfInterval y0n y0d y1n y1d
  intro x y hx0 hx1 hy0 hy1
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  have hx0_nn : 0 ≤ (x0n : ℝ) / (x0d : ℝ) := div_nonneg (by exact_mod_cast hx0n) (Nat.cast_nonneg _)
  have hy0_nn : 0 ≤ (y0n : ℝ) / (y0d : ℝ) := div_nonneg (by exact_mod_cast hy0n) (Nat.cast_nonneg _)
  have hx_nn : 0 ≤ x := le_trans hx0_nn hx0
  have ha_x : a.contains x := Ball48.ofInterval_sound hbxa hx0 hx1
  have ha_x0 : a.contains ((x0n : ℝ) / (x0d : ℝ)) := Ball48.ofInterval_sound hbxa le_rfl (le_trans hx0 hx1)
  have hW_y0 : W.contains ((y0n : ℝ) / (y0d : ℝ)) := Ball48.ofInterval_sound hbya le_rfl (le_trans hy0 hy1)
  have hW_y1 : W.contains ((y1n : ℝ) / (y1d : ℝ)) := Ball48.ofInterval_sound hbya (le_trans hy0 hy1) le_rfl
  set aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
  set aHi : Ball48 := { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok }
  set wLo : Ball48 := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
  set wHi : Ball48 := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }
  set aLoVal : ℝ := ((aLo.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  set aHiVal : ℝ := ((aHi.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  set wLoVal : ℝ := ((wLo.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  set wHiVal : ℝ := ((wHi.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ)
  have caLo : aLo.contains aLoVal := zero_rad_ball_contains_25_256 aLo.mid a.ok hbxa
  have caHi : aHi.contains aHiVal := zero_rad_ball_contains_25_256 aHi.mid a.ok hbxa
  have cwLo : wLo.contains wLoVal := zero_rad_ball_contains_25_256 wLo.mid W.ok hbya
  have cwHi : wHi.contains wHiVal := zero_rad_ball_contains_25_256 wHi.mid W.ok hbya
  have haLo_le_x0 : aLoVal ≤ (x0n : ℝ) / (x0d : ℝ) := by
    have h := nat_sub_rad_le_of_nonneg_25_256 ha_x0 hx0_nn
    rw [div_le_iff₀ hS]; dsimp [aLoVal, aLo] at *; linarith
  have haLo_le_x : aLoVal ≤ x := le_trans haLo_le_x0 hx0
  have hx_le_aHi : x ≤ aHiVal := by
    have h := (Ball48.contains_iff_scaled a x).mp ha_x
    rw [le_div_iff₀ hS]; dsimp [aHi]; push_cast; linarith [h.2.2]
  have hwLo_le_y0 : wLoVal ≤ (y0n : ℝ) / (y0d : ℝ) := by
    have h := nat_sub_rad_le_of_nonneg_25_256 hW_y0 hy0_nn
    rw [div_le_iff₀ hS]; dsimp [wLoVal, wLo] at *; linarith
  have hwLo_le_y : wLoVal ≤ y := le_trans hwLo_le_y0 hy0
  have hy1_le_wHi : (y1n : ℝ) / (y1d : ℝ) ≤ wHiVal := by
    have h := (Ball48.contains_iff_scaled W ((y1n : ℝ) / (y1d : ℝ))).mp hW_y1
    rw [le_div_iff₀ hS]; dsimp [wHi]; push_cast; linarith [h.2.2]
  have hy_le_wHi : y ≤ wHiVal := le_trans hy1 hy1_le_wHi
  by_cases hb1 : (Ball48.sub (Ball48.sq aLo) wHi).isPos = true
  · exact Or.inl (zone3_bulk_branch1_sound_25_256 hx0n hbxa rfl rfl caLo cwHi haLo_le_x hy_le_wHi
      (le_trans hyhalf hy1_le_wHi) hb1)
  · by_cases hb2a : (Ball48.sub wLo (ballMax
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sq aLo))
        (Ball48.add (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sq aHi)))).isPos = true
    · exact Or.inr (Or.inl (zone3_bulk_branch2a_sound_25_256 caLo caHi cwLo haLo_le_x hx_le_aHi hwLo_le_y hb2a))
    · by_cases hb2b : (Ball48.sub wLo (ballMax
          (Ball48.add (Ball48.sq aLo) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aLo) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aLo)))))
          (Ball48.add (Ball48.sq aHi) (Ball48.mul (Ball48.sqrt (Ball48.ofInt 3))
            (Ball48.mul (Ball48.sub (Ball48.ofInt 1) aHi) (Ball48.sqrt (Ball48.sub (Ball48.ofInt 1) aHi))))))).isPos = true
      · exact Or.inr (Or.inr (Or.inl (zone3_bulk_branch2b_sound_25_256 caLo caHi cwLo haLo_le_x hx_le_aHi hwLo_le_y hb2b)))
      · by_cases hb3 : ((Ball48.sub wLo (Ball48.sq aHi)).isPos &&
            (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofRat 1435 10000) wLo)
              (Ball48.sub wLo (Ball48.sq aHi))) (Ball48.sub (Ball48.ofInt 1) wLo)).isPos) = true
        · exact Or.inr (Or.inr (Or.inr (Or.inl (zone3_bulk_branch3_sound_25_256 caHi cwLo hx_nn hx_le_aHi hwLo_le_y hb3))))
        · by_cases hy_lt_x2 : y < x ^ 2
          · exact Or.inl hy_lt_x2
          · have hx2_le_y : x ^ 2 ≤ y := le_of_not_gt hy_lt_x2
            obtain ⟨hnotgt, cWc_y⟩ := zone3_bulk_wClip_sound_25_256 hx0n hx27 hygap hyhalf hyone hbxa hbya
              haLo_le_x0 haLo_le_x hwLo_le_y0 hwLo_le_y hy1_le_wHi hy_le_wHi hy1 hx2_le_y
              caLo cwLo cwHi rfl rfl rfl
            have hcore := zone3_bulk_pred_branch45_25_256 a W hb1 hb2a hb2b hb3 hnotgt hpred
            exact Or.inr (Or.inr (Or.inr (Or.inr
              (zone3_bulk_leaf_core_25_256 ha_x cWc_y hx_nn hx2_le_y (le_trans hy1 hyone) hcore))))

theorem zone3_bulk_cert_sound_25_256 :
    ∀ a W : ℝ, 0 ≤ a → a ≤ 9 / 10 → 0 ≤ W → W ≤ 1 →
      W < a ^ 2 ∨
      1 - a + a ^ 2 < W ∨
      a ^ 2 + Real.sqrt 3 * (1 - a) * Real.sqrt (1 - a) < W ∨
      (a ^ 2 < W ∧ 1 - W < (1435 / 10000 : ℝ) * W * (W - a ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 25 / 256 → |μ| ≤ 3 / 32 →
        zone3BulkLoss (25 / 256) a W |μ| < zone3BulkGain25_256 ρ a W |μ|) := by
  have htree := verifySplitTree2D_leaf_sound_25_256 predZone3Bulk
    (fun a W =>
      W < a ^ 2 ∨
      1 - a + a ^ 2 < W ∨
      a ^ 2 + Real.sqrt 3 * (1 - a) * Real.sqrt (1 - a) < W ∨
      (a ^ 2 < W ∧ 1 - W < (1435 / 10000 : ℝ) * W * (W - a ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 25 / 256 → 0 ≤ μ → μ ≤ 3 / 32 →
        zone3BulkLoss (25 / 256) a W μ < zone3BulkGain25_256 ρ a W μ))
    zone3_bulk_leaf_sound_25_256
    0 1 9 10 0 1 1 1 treeZone3Bulk
    treeZone3Bulk_bounds_ok cert_zone3_bulk
  intro a W ha0 ha1 hW0 hW1
  have h := htree a W (by norm_num; exact ha0) (by norm_num; exact ha1)
    (by norm_num; exact hW0) (by norm_num; exact hW1)
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · right; right; right; right
    intro ρ μ hρ0 hρ1 hμ
    exact h5 ρ |μ| hρ0 hρ1 (abs_nonneg μ) hμ

theorem zone3_bulk_mono_closure_25_256 :
    ∀ a W : ℝ, 0 ≤ a → a ≤ 9 / 10 → 0 ≤ W → W ≤ 1 →
      W < a ^ 2 ∨
      1 - a + a ^ 2 < W ∨
      a ^ 2 + Real.sqrt 3 * (1 - a) * Real.sqrt (1 - a) < W ∨
      (a ^ 2 < W ∧ 1 - W < (1435 / 10000 : ℝ) * W * (W - a ^ 2)) ∨
      (∀ ρ μ : ℝ, 0 < ρ → ρ ≤ 25 / 256 → |μ| ≤ 3 / 32 → |μ| ≤ 24 * ρ ^ 2 →
        (5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
          (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
          QStab.tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) <
        zone3BulkGainExact ρ a W |μ|) := by
  intro a W ha0 ha1 hW0 hW1
  rcases zone3_bulk_cert_sound_25_256 a W ha0 ha1 hW0 hW1 with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · by_cases hW_lt : W < a ^ 2
    · exact Or.inl hW_lt
    · have ha2_le_W : a ^ 2 ≤ W := le_of_not_gt hW_lt
      right; right; right; right
      intro ρ μ hρ0 hρ1 hμ_bnd hμ24
      have hcert := h5 ρ μ hρ0 hρ1 hμ_bnd
      have hloss_mono := zone3_bulk_loss_mono_25_256 hρ0.le hρ1 ha0 ha2_le_W (abs_nonneg μ)
      have hmu6_le : μ ^ 6 / ρ ^ 2 ≤ 576 * |μ| ^ 4 * ρ ^ 2 := by
        have h1 : μ ^ 2 ≤ 576 * ρ ^ 4 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg μ]
        have h2 : μ ^ 6 = |μ| ^ 4 * μ ^ 2 := by
          calc μ ^ 6 = (μ ^ 2) ^ 2 * μ ^ 2 := by ring
            _ = (|μ| ^ 2) ^ 2 * μ ^ 2 := by rw [sq_abs]
            _ = |μ| ^ 4 * μ ^ 2 := by ring
        have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
        rw [div_le_iff₀ hρ2_pos, h2]
        have h4 : 0 ≤ |μ| ^ 4 := pow_nonneg (abs_nonneg μ) 4
        calc |μ| ^ 4 * μ ^ 2 ≤ |μ| ^ 4 * (576 * ρ ^ 4) := mul_le_mul_of_nonneg_left h1 h4
          _ = 576 * |μ| ^ 4 * ρ ^ 2 * ρ ^ 2 := by ring
      have htau0 : 0 ≤ QStab.tau3 := QStab.tau3_nonneg_le_tauU.1
      have hLHS_le : (5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
          (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
          QStab.tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) ≤
          zone3BulkLoss ρ a W |μ| := by
        unfold zone3BulkLoss zone3Eu6R2Full
        have := mul_le_mul_of_nonneg_left hmu6_le htau0
        linarith
      have hgain_le : zone3BulkGain25_256 ρ a W |μ| ≤ zone3BulkGainExact ρ a W |μ| := by
        unfold zone3BulkGain25_256 zone3BulkGainExact zone3DeltaRemEff zone3DeltaRem zone3FknLb
        have hdel_nn : 0 ≤ max (max 0 (1 - |μ| ^ 2 - W)) ((1435 / 10000 : ℝ) * W * max 0 (W - a ^ 2)) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have hr2_le : ρ ^ 2 ≤ (25 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hρ1 2
        have h1mr : 1 - (25 / 256 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by linarith
        nlinarith
      linarith

end Zone3BulkCert25_256

/-! ## 4. Zone 3d Bulk, Dictator, and `zone3_core_ext` (`1/16 ≤ ρ ≤ 25/256`, `29/64 ≤ E g ≤ 1/2`) -/

private theorem zone3b_dictator_of_maxFc1_eq_one_25_256 {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (ha : maxFc1 f = 1) :
    IsDictator f := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 f
  rw [ha] at hi₀
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi₀.symm with hpos | hneg
  · exact ⟨i₀, Or.inl (eq_sgn_of_fc_singleton_eq_one hf hpos)⟩
  · have hnf : IsBoolean (fun x => -f x) := fun x => by
      rcases hf x with h | h <;> simp [h]
    have hfc_neg : fc (fun x => -f x) {i₀} = 1 := by
      unfold fc
      have hfun : (fun x => -f x * chi {i₀} x) = fun x => (-1 : ℝ) * (f x * chi {i₀} x) := by
        funext x; ring
      rw [hfun, E_smul]
      change (-1 : ℝ) * fc f {i₀} = 1
      rw [hneg]; norm_num
    have heq := eq_sgn_of_fc_singleton_eq_one hnf hfc_neg
    refine ⟨i₀, Or.inr fun x => ?_⟩
    linarith [heq x]

private theorem dictator_equality_25_256 {n : ℕ} (ρ : ℝ) {f : (Fin n → Bool) → ℝ} (hf : IsDictator f) :
    E f = 0 ∧ E (fun x => Spec.D (T ρ f x)) = Spec.D ρ := by
  obtain ⟨_, hbal⟩ := hf.isBoolean_and_balanced
  refine ⟨hbal, ?_⟩
  have hT : ∀ x, Spec.D (T ρ f x) = Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf
    · have hfe : f = fun y => sgn (y i) := funext hi
      rw [hfe, T_sgn]
      rcases sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, D_neg]
    · have hfe : f = fun y => (-1 : ℝ) * sgn (y i) := by ext y; rw [hi y]; ring
      rw [hfe, T_smul, T_sgn]
      rcases sgn_eq_or (x i) with hxi | hxi <;> simp [hxi, D_neg]
  simp_rw [hT]
  exact E_const _

private theorem zone3d_bulk_core_25_256 {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hmu_bound : |2 * E g - 1| ≤ 3 / 32)
    (hmu_le : |2 * E g - 1| ≤ 24 * ρ ^ 2)
    (ha_le : maxFc1 (fun y => 2 * g y - 1) ≤ 9 / 10) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded f := fun y => by rcases hf y with h | h <;> simp [h]
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hEf : E f = 2 * E g - 1 := by
    have hfun : f = fun y => 2 * g y + (-1) * 1 := by funext y; dsimp [f]; ring
    rw [hfun, E_add, E_smul, E_const]; ring
  set μ := E f
  set W := W1 f
  set a := maxFc1 f
  have hμ_bnd : |μ| ≤ 3 / 32 := by rwa [hEf]
  have hμ_rho : |μ| ≤ 24 * ρ ^ 2 := by rwa [hEf]
  have ha0 : 0 ≤ a := maxFc1_nonneg f
  have hW0 : 0 ≤ W := W1_nonneg f
  have hWa := a_sq_le_W1 hf
  have hW1 : W ≤ 1 := by linarith [sq_nonneg μ]
  have hW_sec := W1_le_one_sub_a_add_a_sq hn hf
  have hW_sqrt3 := W1_le_a_sq_add_sqrt3 hn hf
  dsimp only at hWa hW_sec hW_sqrt3
  have hcert := zone3_bulk_mono_closure_25_256 a W ha0 ha_le hW0 hW1
  have hscalar : (5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
      (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
      tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) <
      zone3BulkGainExact ρ a W |μ| := by
    rcases hcert with h1 | h2 | h3 | ⟨h4a, h4b⟩ | h5
    · exfalso; linarith [hWa.1]
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith [fkn_bulk_lb hn hf ha_le h4a]
    · exact h5 ρ μ hρ0 hρ1 hμ_bnd hμ_rho
  have hdel_eff_le : zone3DeltaRemEff a W |μ| ≤ 1 - W := by
    unfold zone3DeltaRemEff zone3DeltaRem zone3FknLb
    refine max_le (max_le (by linarith) (by nlinarith [sq_nonneg μ])) ?_
    rcases le_or_gt W (a ^ 2) with hWa_le | hWa_lt
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; exact fkn_bulk_lb hn hf ha_le hWa_lt
  have hT2_le : E (fun x => T ρ f x ^ 2) - μ ^ 2 - ρ ^ 2 ≤
      -ρ ^ 2 * ((1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| + ρ ^ 2 * μ ^ 2) := by
    have hU2_var : E (fun x => (T ρ f x - μ) ^ 2) = E (fun x => T ρ f x ^ 2) - μ ^ 2 := by
      have hfun : (fun x => (T ρ f x - μ) ^ 2) =
          fun x => T ρ f x ^ 2 + (-2 * μ) * T ρ f x + μ ^ 2 * 1 := by
        funext x; ring
      rw [hfun, E_add, E_add, E_smul, E_smul, E_const, E_T]
      dsimp [μ]; ring
    have hU2_le := E_T_sub_E_sq_le hrho_abs f
    rw [remEnergy_of_isBoolean hf] at hU2_le
    have h1mr2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    calc E (fun x => T ρ f x ^ 2) - μ ^ 2 - ρ ^ 2
        = E (fun x => (T ρ f x - μ) ^ 2) - ρ ^ 2 := by rw [hU2_var]
      _ ≤ ρ ^ 2 * (W + ρ ^ 2 * (1 - μ ^ 2 - W)) - ρ ^ 2 := by linarith
      _ = -ρ ^ 2 * ((1 - ρ ^ 2) * (1 - W) + ρ ^ 2 * μ ^ 2) := by ring
      _ ≤ -ρ ^ 2 * ((1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| + ρ ^ 2 * μ ^ 2) := by
          have h1 : (1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| ≤ (1 - ρ ^ 2) * (1 - W) :=
            mul_le_mul_of_nonneg_left hdel_eff_le h1mr2
          have h2 : (1 - ρ ^ 2) * zone3DeltaRemEff a W |μ| + ρ ^ 2 * μ ^ 2 ≤
              (1 - ρ ^ 2) * (1 - W) + ρ ^ 2 * μ ^ 2 := by linarith only [h1]
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)
          linarith only [h3]
  have hE_phi_ub : E (fun x => phi (T ρ f x)) ≤
      (c1 : ℝ) * E (fun x => T ρ f x ^ 2) + c2 * E (fun x => T ρ f x ^ 4) +
        c3 * E (fun x => T ρ f x ^ 6) + tau3 * E (fun x => T ρ f x ^ 6) := by
    have hpt : ∀ x, phi (T ρ f x) ≤
        (c1 : ℝ) * T ρ f x ^ 2 + c2 * T ρ f x ^ 4 + c3 * T ρ f x ^ 6 + tau3 * T ρ f x ^ 6 :=
      fun x => phi_le_partial_add_tail (abs_T_le_one hrho_abs hfb x)
    have h := E_mono hpt
    simp only [E_add, E_smul] at h
    exact h
  have hμ_abs_le : |μ| ≤ 1 := by
    have : |E f| ≤ 1 := by
      have : E f ^ 2 ≤ 1 := by linarith [hWa.2]
      rw [← sq_abs] at this
      nlinarith [abs_nonneg (E f)]
    exact this
  have hphi_μ := phi_ge_partial hμ_abs_le
  have hphi_ρ := phi_ge_partial hrho_abs
  have hT4_le := E_T_pow4_sub_mu4_le_25_256 hρ0 hρ1 hf
  have hT6_le := E_T_pow6_sub_mu6_le_25_256 hρ0 hρ1 hf
  dsimp only at hT4_le hT6_le
  have hc1_eq : (c1 : ℝ) = 1 / 8 := by unfold c1; norm_num
  have hc2_eq : (c2 : ℝ) = 5 / 128 := by unfold c2; norm_num
  have hc3_eq : (c3 : ℝ) = 21 / 1024 := by unfold c3; norm_num
  have htau0 : 0 ≤ tau3 := tau3_nonneg_le_tauU.1
  have hr2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hnet_lt : E (fun x => phi (T ρ f x)) - phi μ - phi ρ < 0 := by
    have hc1_term : (c1 : ℝ) * (E (fun x => T ρ f x ^ 2) - μ ^ 2 - ρ ^ 2) ≤
        -ρ ^ 2 * zone3BulkGainExact ρ a W |μ| := by
      rw [hc1_eq]; unfold zone3BulkGainExact; rw [sq_abs]; linarith only [hT2_le]
    have hc2_term : (c2 : ℝ) * (E (fun x => T ρ f x ^ 4) - μ ^ 4) ≤
        ρ ^ 2 * ((5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ|) := by
      rw [hc2_eq]
      change (E fun x => T ρ f x ^ 4) - μ ^ 4 ≤ ρ ^ 2 * zone3Eu4MR2 ρ a W |μ| at hT4_le
      have h1 := mul_le_mul_of_nonneg_left hT4_le (by norm_num : (0 : ℝ) ≤ 5 / 128)
      linarith only [h1]
    have hc3_term : (c3 : ℝ) * (E (fun x => T ρ f x ^ 6) - μ ^ 6) ≤
        ρ ^ 2 * ((21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ|) := by
      rw [hc3_eq]
      change (E fun x => T ρ f x ^ 6) - μ ^ 6 ≤ ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| at hT6_le
      have h1 := mul_le_mul_of_nonneg_left hT6_le (by norm_num : (0 : ℝ) ≤ 21 / 1024)
      linarith only [h1]
    have htau_term : tau3 * E (fun x => T ρ f x ^ 6) ≤
        ρ ^ 2 * (tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|)) := by
      change (E fun x => T ρ f x ^ 6) - μ ^ 6 ≤ ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| at hT6_le
      have h1 : E (fun x => T ρ f x ^ 6) ≤ μ ^ 6 + ρ ^ 2 * zone3Eu6MR2 ρ a W |μ| := by linarith only [hT6_le]
      have h2 : tau3 * E (fun x => T ρ f x ^ 6) ≤
          tau3 * (μ ^ 6 + ρ ^ 2 * zone3Eu6MR2 ρ a W |μ|) := mul_le_mul_of_nonneg_left h1 htau0
      have heq : tau3 * (μ ^ 6 + ρ ^ 2 * zone3Eu6MR2 ρ a W |μ|) =
          ρ ^ 2 * (tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|)) := by
        field_simp [hr2_pos.ne']
      linarith only [h2, heq]
    have hc2_drop : 0 ≤ (c2 : ℝ) * ρ ^ 4 := by rw [hc2_eq]; positivity
    have hc3_drop : 0 ≤ (c3 : ℝ) * ρ ^ 6 := by rw [hc3_eq]; positivity
    have hcomb : E (fun x => phi (T ρ f x)) - phi μ - phi ρ ≤
        ρ ^ 2 * ((5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
          (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
          tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) -
          zone3BulkGainExact ρ a W |μ|) := by
      linarith only [hE_phi_ub, hphi_μ, hphi_ρ, hc1_term, hc2_term, hc3_term, htau_term, hc2_drop, hc3_drop]
    have hrhs_neg : ρ ^ 2 * ((5 / 128 : ℝ) * zone3Eu4MR2 ρ a W |μ| +
        (21 / 1024 : ℝ) * zone3Eu6MR2 ρ a W |μ| +
        tau3 * (μ ^ 6 / ρ ^ 2 + zone3Eu6MR2 ρ a W |μ|) -
        zone3BulkGainExact ρ a W |μ|) < 0 :=
      mul_neg_of_pos_of_neg hr2_pos (sub_neg.mpr hscalar)
    linarith only [hcomb, hrhs_neg]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD_phi : ∀ t, Spec.D t = Real.sqrt 2 * (1 - phi t) := by
    intro t; unfold phi; field_simp [hs2_pos.ne']; ring
  have hED_phi : E (fun x => Spec.D (T ρ f x)) =
      Real.sqrt 2 * (1 - E (fun x => phi (T ρ f x))) := by
    have hfun : (fun x => Spec.D (T ρ f x)) =
        fun x => Real.sqrt 2 * 1 + (-Real.sqrt 2) * phi (T ρ f x) := by
      funext x; rw [hD_phi]; ring
    rw [hfun, E_add, E_smul, E_smul, E_const]; ring
  rw [s1_diff_eq_D_diff hrho_abs hg, rhs_eq_sqrt2_sub_D hrho_abs]
  change Spec.D μ - E (fun x => Spec.D (T ρ f x)) < Real.sqrt 2 - Spec.D ρ
  rw [hD_phi μ, hD_phi ρ, hED_phi]
  have h1 := mul_lt_mul_of_pos_left hnet_lt hs2_pos
  linarith only [h1]

/-- Zone 3 closure on `1/16 ≤ ρ ≤ 25/256` and `29/64 ≤ E g ≤ 1/2`, matching
    `SmallRhoV2Core.smallRhoV2_zeroOne_core`. -/
theorem zone3_core_ext_25_256 {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ_lo : 1 / 16 ≤ ρ) (hρ_hi : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 29 / 64 ≤ E g) (hc1 : E g ≤ 1 / 2) :
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) ∧
    (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ↔
      IsDictator (fun y => 2 * g y - 1)) := by
  have hρ0 : 0 < ρ := by linarith
  have hrho_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hstrict_to_pair :
      SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
        Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) →
      (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
        Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) ∧
      (SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
        Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) ↔
        IsDictator (fun y => 2 * g y - 1)) := by
    intro hlt
    refine ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne, fun hdict => ?_⟩⟩
    obtain ⟨hbal, hET⟩ := dictator_equality_25_256 ρ hdict
    have hdiff := s1_diff_eq_D_diff hrho_abs hg
    have hrhs := rhs_eq_sqrt2_sub_D hrho_abs
    dsimp only at hdiff
    rw [hbal, D_zero, hET] at hdiff
    linarith
  obtain ⟨_, hmu_bound, hmu_le⟩ := zone3_collar_empty_dispatch hρ_lo hc0 hc1
  set f : (Fin n → Bool) → ℝ := fun y => 2 * g y - 1
  have hf : IsBoolean f := isBoolean_two_mul_sub_one hg
  have ha_le1 : maxFc1 f ≤ 1 := by
    have h := (a_sq_le_W1 hf).1
    have hW := (a_sq_le_W1 hf).2
    nlinarith [maxFc1_nonneg f, sq_nonneg (E f)]
  rcases eq_or_lt_of_le ha_le1 with ha_eq1 | ha_lt1
  · have hdict : IsDictator f := zone3b_dictator_of_maxFc1_eq_one_25_256 hn hf ha_eq1
    obtain ⟨hbal, hET⟩ := dictator_equality_25_256 ρ hdict
    have hdiff := s1_diff_eq_D_diff hrho_abs hg
    have hrhs := rhs_eq_sqrt2_sub_D hrho_abs
    dsimp only at hdiff
    rw [hbal, D_zero, hET] at hdiff
    have heq : SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) =
        Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
      linarith
    exact ⟨heq.le, ⟨fun _ => hdict, fun _ => heq⟩⟩
  · rcases lt_or_ge (9 / 10 : ℝ) (maxFc1 f) with hZ3c | hZ3d
    · exact hstrict_to_pair (zone3c_near_dictator_core_25_256 hn hρ0 hρ_hi hg hmu_bound hmu_le hZ3c ha_lt1)
    · exact hstrict_to_pair (zone3d_bulk_core_25_256 hn hρ0 hρ_hi hg hmu_bound hmu_le hZ3d)

end Conj39SmallRhoExt25_256_Z3
