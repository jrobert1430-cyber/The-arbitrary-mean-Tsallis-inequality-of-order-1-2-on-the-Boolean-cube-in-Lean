/-
  Generic Splice & Dual-Transfer Framework for Conj39 Regime II (`0 < |ρ| < 1`):
    1. `dual_transfer`, `dual_transfer_A`: pointwise transfer of `BellmanDualCert`
       across an auxiliary target `U` and a spliced target `V`.
    2. `no_dual_of_two_atoms`: two-atom primal refutation of `BellmanDualCert U r a b false`.
    3. `conj39At_of_splice`: splice `P` below `δ` with `U` above `δ`, keeping outer
       `BellmanDualCert`s on `(a + b) / 2 > δ` and transferring inner pairs `(a + b) / 2 ≤ δ`
       from pure-power two-point bounds on `P`.
    4. `conj39At_of_purePower_splice`: combined corollary discharging the inner bound
       automatically via `MflConj39PowerConvex.purePower_bellman_exists` for
       `P(c) = U(δ) * (c / δ) ^ q` (`q ≥ 1 / (2 - |ρ|^2)`, `U(δ) > 0`).

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoBase
import Lib.Conj39MidRhoEval
import Lib.Conj39MidRhoDual
import Lib.Conj39MidRhoU
import Lib.Conj39PowerConvex

namespace MflConj39Splice

open MflConj39MidRhoBase MflConj39PowerConvex

/-- Upgrade all four lower bounds while preserving the target at the midpoint. -/
theorem dual_transfer {U V : ℝ → ℝ} {r a b : ℝ} {strict : Bool}
    (h : BellmanDualCert U r a b strict)
    (ha : U a ≤ V a) (hb : U b ≤ V b)
    (ha' : U (1 - a) ≤ V (1 - a)) (hb' : U (1 - b) ≤ V (1 - b))
    (hm : V ((a + b) / 2) ≤ U ((a + b) / 2)) :
    BellmanDualCert V r a b strict := by
  obtain ⟨d, x, y, f, g, j, k, hf, hg, hj, hk, hpt, hgoal⟩ := h
  refine ⟨d, x, y, f, g, j, k, hf, hg, hj, hk, hpt, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left ha hf
  have h2 := mul_le_mul_of_nonneg_left ha' hg
  have h3 := mul_le_mul_of_nonneg_left hb hj
  have h4 := mul_le_mul_of_nonneg_left hb' hk
  cases strict <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hgoal ⊢ <;>
    linarith only [hm, hgoal, h1, h2, h3, h4]

/-- For the inner half of the splice, transfer from a global pure-power bound
    with zero complement coefficients. -/
theorem dual_transfer_A {U V : ℝ → ℝ} {r a b A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpt : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      A * Real.sqrt u + B * Real.sqrt v ≤ bellmanK r u v)
    (hgoal : U ((a + b) / 2) ≤ A * U a + B * U b)
    (ha : U a ≤ V a) (hb : U b ≤ V b)
    (hm : V ((a + b) / 2) ≤ U ((a + b) / 2)) :
    BellmanDualCert V r a b false := by
  refine ⟨0, A, B, A, 0, B, 0, hA, le_rfl, hB, le_rfl, ?_, ?_⟩
  · intro u v hu huv hv
    linarith only [hpt u v hu huv hv]
  · simp only [Bool.false_eq_true, ite_false]
    linarith only [hm, hgoal, mul_le_mul_of_nonneg_left ha hA, mul_le_mul_of_nonneg_left hb hB]

/-- Two ordered atoms suffice to refute `BellmanDualCert U r a b false`. -/
theorem no_dual_of_two_atoms {U : ℝ → ℝ} {r a b p u v w z : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hw : 0 ≤ w) (hwz : w ≤ z) (hz : z ≤ 1)
    (ha : a = p * u + (1 - p) * w) (hb : b = p * v + (1 - p) * z)
    (ha1 : U a ≤ p * Real.sqrt u + (1 - p) * Real.sqrt w)
    (hb1 : U b ≤ p * Real.sqrt v + (1 - p) * Real.sqrt z)
    (ha2 : U (1 - a) ≤ p * Real.sqrt (1 - u) + (1 - p) * Real.sqrt (1 - w))
    (hb2 : U (1 - b) ≤ p * Real.sqrt (1 - v) + (1 - p) * Real.sqrt (1 - z))
    (bad : p * bellmanK r u v + (1 - p) * bellmanK r w z < U ((a + b) / 2)) :
    ¬ BellmanDualCert U r a b false := by
  rintro ⟨d, x, y, f, g, j, k, hf, hg, hj, hk, hpt, hgoal⟩
  simp only [Bool.false_eq_true, ite_false] at hgoal
  subst a
  subst b
  linarith only [bad, hgoal, mul_le_mul_of_nonneg_left (hpt u v hu huv hv) hp,
    mul_le_mul_of_nonneg_left (hpt w z hw hwz hz) (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left ha1 hf, mul_le_mul_of_nonneg_left ha2 hg,
    mul_le_mul_of_nonneg_left hb1 hj, mul_le_mul_of_nonneg_left hb2 hk]

/-- At the join, `hjoin` lets the inner inequality prove the non-strict bound.
    Balanced pairs still use the original strict certificate via `hbal`. -/
theorem conj39At_of_splice {U P : ℝ → ℝ} {ρ δ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hP0 : P 0 ≤ 0) (hU1 : U 1 ≤ 1) (hU_half : U (1 / 2) = hRho |ρ|)
    (hl : ∀ c : ℝ, 0 ≤ c → c < δ → U c ≤ P c)
    (hr : ∀ c : ℝ, δ ≤ c → c ≤ 2 * δ → P c ≤ U c)
    (hU_1d : ∀ c : ℝ, 0 < c → c < 1 → c ≠ 1 / 2 →
      Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho |ρ| - 1) <
        U c + U (1 - c) - 1)
    (hout : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬(a = 0 ∧ b = 1) →
      δ < (a + b) / 2 → BellmanDualCert U |ρ| a b false)
    (hbal : ∀ a : ℝ, 0 < a → a < 1 / 2 → BellmanDualCert U |ρ| a (1 - a) true)
    (hjoin : U δ = P δ)
    (hin : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 2 * δ → (a + b) / 2 ≤ δ →
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
          A * Real.sqrt u + B * Real.sqrt v ≤ bellmanK |ρ| u v) ∧
        P ((a + b) / 2) ≤ A * P a + B * P b)
    {n : ℕ} (hn : 1 ≤ n) : MflConj39.Conj39At n ρ := by
  let V := fun c => if c < δ then P c else U c
  have up (c : ℝ) (hc : 0 ≤ c) : U c ≤ V c := by
    dsimp [V]
    split
    · exact hl c hc (by assumption)
    · exact le_rfl
  have pu (c : ℝ) (hc : c ≤ 2 * δ) : P c ≤ V c := by
    dsimp [V]
    split
    · exact le_rfl
    · exact hr c (by linarith) hc
  have same (c : ℝ) (hc : δ ≤ c) : V c = U c := ite_eq_right (not_lt.mpr hc)
  refine conj39At_of_bellmanDual_abs (U := V) hρ0 hρ1 ?_ ?_ ?_ ?_ ?_ ?_ hn
  · simpa [V, hd] using hP0
  · rw [same 1 (by linarith)]
    exact hU1
  · rw [same _ hd']
    exact hU_half
  · intro c hc hc' hne
    linarith only [hU_1d c hc hc' hne, up c hc.le, up (1 - c) (by linarith)]
  · intro a b ha hab hb hne
    by_cases h : (a + b) / 2 ≤ δ
    · obtain ⟨A, B, hA, hB, hpt, hgoal⟩ := hin a b ha hab (by linarith) h
      exact dual_transfer_A hA hB hpt hgoal (pu a (by linarith)) (pu b (by linarith))
        (by
          rcases h.lt_or_eq with hlt | heq
          · exact (ite_eq_left hlt).le
          · rw [heq, same δ le_rfl, hjoin])
    · exact dual_transfer (hout a b ha hab hb hne (lt_of_not_ge h)) (up a ha)
        (up b (by linarith)) (up _ (by linarith)) (up _ (by linarith))
        (same _ (lt_of_not_ge h).le).le
  · intro a ha ha'
    exact dual_transfer (hbal a ha ha') (up a ha.le) (up _ (by linarith))
      (up _ (by linarith)) (up _ (by linarith)) (same _ (by linarith)).le

/-- Combined pure-power splice corollary: discharges `hin` automatically via
    `MflConj39PowerConvex.purePower_bellman_exists` for `P(c) = U(δ) * (c / δ) ^ q`
    with `q ≥ 1 / (2 - |ρ|^2)` and `U(δ) > 0`. -/
theorem conj39At_of_purePower_splice {U : ℝ → ℝ} {ρ δ q : ℝ}
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hq : 1 / (2 - |ρ| ^ 2) ≤ q) (hUδ : 0 < U δ)
    (hU1 : U 1 ≤ 1) (hU_half : U (1 / 2) = hRho |ρ|)
    (hl : ∀ c : ℝ, 0 ≤ c → c < δ → U c ≤ U δ * (c / δ) ^ q)
    (hr : ∀ c : ℝ, δ ≤ c → c ≤ 2 * δ → U δ * (c / δ) ^ q ≤ U c)
    (hU_1d : ∀ c : ℝ, 0 < c → c < 1 → c ≠ 1 / 2 →
      Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho |ρ| - 1) <
        U c + U (1 - c) - 1)
    (hout : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬(a = 0 ∧ b = 1) →
      δ < (a + b) / 2 → BellmanDualCert U |ρ| a b false)
    (hbal : ∀ a : ℝ, 0 < a → a < 1 / 2 → BellmanDualCert U |ρ| a (1 - a) true)
    {n : ℕ} (hn : 1 ≤ n) : MflConj39.Conj39At n ρ := by
  let P : ℝ → ℝ := fun c => U δ * (c / δ) ^ q
  have hq_pos : 0 < q := by
    have hs : 0 < 2 - |ρ| ^ 2 := by nlinarith [abs_nonneg ρ]
    exact lt_of_lt_of_le (div_pos one_pos hs) hq
  have hP0 : P 0 ≤ 0 := by
    dsimp [P]
    rw [zero_div, Real.zero_rpow hq_pos.ne', mul_zero]
  refine conj39At_of_splice hρ0 hρ1 hd hd' hP0 hU1 hU_half hl hr hU_1d hout hbal ?_ ?_ hn
  · simp [P, hd.ne']
  intro a b ha hab _ _
  exact purePower_bellman_exists hρ0 hρ1 hUδ hd hq ha hab

/-! ### 5. Computable `Ball48` Splice Checker (`SpliceSlab`, `spliceSlab_ok`, `spliceSlabsChain_ok`) -/

section ComputableSplice

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual

/-- Horner-in-bits enclosure of `x ^ ((m % 2^k) / 2^k)` avoiding underflow on `x^m`. -/
def bPowDyadicFrac (x : Ball48) (m : Nat) : Nat → Ball48
  | 0 => b1
  | k + 1 =>
    if m % 2 ^ (k + 1) == 0 then b1
    else
      let sub := bPowDyadicFrac x m k
      bSqrtNonneg (if (m / 2 ^ k) % 2 == 1 then bMul x sub else sub)

lemma bPowDyadicFrac_sound {x : Ball48} {c : ℝ} (hc : 0 ≤ c) (hx : x.contains c) :
    ∀ (m k : Nat), (bPowDyadicFrac x m k).ok = true →
      (bPowDyadicFrac x m k).contains (c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k))
  | m, 0, _hok => by
    simp only [bPowDyadicFrac, pow_zero, Nat.mod_one, Nat.cast_zero, zero_div, Real.rpow_zero]
    exact b1_sound
  | m, k + 1, hok => by
    unfold bPowDyadicFrac at hok ⊢
    dsimp only at hok ⊢
    by_cases hzero : (m % 2 ^ (k + 1) == 0) = true
    · simp only [hzero, ↓reduceIte] at hok ⊢
      have hmod0 : m % 2 ^ (k + 1) = 0 := beq_iff_eq.mp hzero
      simp only [hmod0, Nat.cast_zero, zero_div, Real.rpow_zero]
      exact b1_sound
    · have hzf : (m % 2 ^ (k + 1) == 0) = false := Bool.eq_false_iff.mpr hzero
      simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have harg_ok : (if (m / 2 ^ k) % 2 == 1 then bMul x (bPowDyadicFrac x m k)
          else bPowDyadicFrac x m k).ok = true := bSqrtNonneg_ok_imp hok
      have hpow2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_mod : m % 2 ^ (k + 1) = (m / 2 ^ k) % 2 * 2 ^ k + m % 2 ^ k := by
        have h1 : m % 2 ^ (k + 1) = 2 ^ k * ((m % 2 ^ (k + 1)) / 2 ^ k) + m % 2 ^ k := by
          have hm := Nat.div_add_mod (m % 2 ^ (k + 1)) (2 ^ k)
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k))] at hm
          omega
        have h2 : (m % 2 ^ (k + 1)) / 2 ^ k = (m / 2 ^ k) % 2 := by
          rw [Nat.pow_succ, mul_comm (2 ^ k) 2, Nat.mod_mul_left_div_self]
        rw [h1, h2, mul_comm]
      by_cases hbit : ((m / 2 ^ k) % 2 == 1) = true
      · simp only [hbit, ↓reduceIte] at hok harg_ok ⊢
        have hsub_ok : (bPowDyadicFrac x m k).ok = true := (bMul_ok_imp harg_ok).2
        have hsub := bPowDyadicFrac_sound hc hx m k hsub_ok
        have hmul := bMul_sound hx hsub harg_ok
        have hsq := bSqrtNonneg_sound hmul hok
        have hbit_eq : (m / 2 ^ k) % 2 = 1 := beq_iff_eq.mp hbit
        have hmod_eq : m % 2 ^ (k + 1) = 2 ^ k + m % 2 ^ k := by
          rw [hdiv_mod, hbit_eq, one_mul]
        have hreal_eq : Real.sqrt (c * c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k)) =
            c ^ (((m % 2 ^ (k + 1) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
          rw [Real.sqrt_eq_rpow]
          have h1 : c * c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) =
              c ^ (1 + ((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) := by
            rcases hc.eq_or_lt with rfl | hcp
            · have : (0 : ℝ) < ((1 : ℝ) + ((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) := by positivity
              rw [Real.zero_rpow this.ne', zero_mul]
            · calc c * c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k)
                  = c ^ (1 : ℝ) * c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) := by
                      rw [Real.rpow_one]
                _ = c ^ (1 + ((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) :=
                      (Real.rpow_add hcp 1 _).symm
          rw [h1, ← Real.rpow_mul hc, hmod_eq]
          congr 1
          push_cast
          rw [pow_succ]
          field_simp [hpow2k.ne']
        rwa [hreal_eq] at hsq
      · have hf : ((m / 2 ^ k) % 2 == 1) = false := Bool.eq_false_iff.mpr hbit
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok harg_ok ⊢
        have hsub := bPowDyadicFrac_sound hc hx m k harg_ok
        have hsq := bSqrtNonneg_sound hsub hok
        have hbit_eq : (m / 2 ^ k) % 2 = 0 := by
          have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hne : (m / 2 ^ k) % 2 ≠ 1 := fun h => hbit (beq_iff_eq.mpr h)
          omega
        have hmod_eq : m % 2 ^ (k + 1) = m % 2 ^ k := by
          rw [hdiv_mod, hbit_eq, zero_mul, zero_add]
        have hreal_eq : Real.sqrt (c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k)) =
            c ^ (((m % 2 ^ (k + 1) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc, hmod_eq]
          congr 1
          rw [pow_succ]
          field_simp [hpow2k.ne']
        rwa [hreal_eq] at hsq

/-- Underflow-safe `Ball48` enclosure of `x ^ (m / 2^k)`. -/
def bPowDyadicClean (x : Ball48) (m k : Nat) : Ball48 :=
  if m % 2 ^ k == 0 then bPowNat x (m / 2 ^ k)
  else bMul (bPowNat x (m / 2 ^ k)) (bPowDyadicFrac x m k)

lemma bPowDyadicClean_sound (m k : Nat) {x : Ball48} {c : ℝ}
    (hx : x.contains c) (hc : 0 ≤ c) (hok : (bPowDyadicClean x m k).ok = true) :
    (bPowDyadicClean x m k).contains (c ^ ((m : ℝ) / (2 : ℝ) ^ k)) := by
  unfold bPowDyadicClean at hok ⊢
  have hpow2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdm : m = (m / 2 ^ k) * 2 ^ k + m % 2 ^ k := by
    rw [mul_comm, Nat.div_add_mod]
  by_cases hzero : (m % 2 ^ k == 0) = true
  · simp only [hzero, ↓reduceIte] at hok ⊢
    have hmod0 : m % 2 ^ k = 0 := beq_iff_eq.mp hzero
    have hp := bPowNat_sound (m / 2 ^ k) hx hok
    have heq : c ^ (m / 2 ^ k) = c ^ ((m : ℝ) / (2 : ℝ) ^ k) := by
      rw [← Real.rpow_natCast c (m / 2 ^ k)]
      congr 1
      have hmul : m = (m / 2 ^ k) * 2 ^ k := by omega
      conv_rhs => rw [hmul]
      push_cast
      field_simp [hpow2k.ne']
    rwa [heq] at hp
  · have hzf : (m % 2 ^ k == 0) = false := Bool.eq_false_iff.mpr hzero
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨hp_ok, hf_ok⟩ := bMul_ok_imp hok
    have hp := bPowNat_sound (m / 2 ^ k) hx hp_ok
    have hf := bPowDyadicFrac_sound hc hx m k hf_ok
    have hm := bMul_sound hp hf hok
    have heq : c ^ (m / 2 ^ k) * c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) =
        c ^ ((m : ℝ) / (2 : ℝ) ^ k) := by
      rcases hc.eq_or_lt with rfl | hcp
      · by_cases hm0 : m = 0
        · subst hm0; simp
        · by_cases hq0 : m / 2 ^ k = 0
          · have hr0 : m % 2 ^ k ≠ 0 := by
              intro h
              have hm' := hdm
              rw [hq0, zero_mul, zero_add, h] at hm'
              exact hm0 hm'
            have he1 : (0 : ℝ) < ((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k := by positivity
            have he2 : (0 : ℝ) < (m : ℝ) / (2 : ℝ) ^ k := by positivity
            rw [Real.zero_rpow he1.ne', Real.zero_rpow he2.ne', mul_zero]
          · have he2 : (0 : ℝ) < (m : ℝ) / (2 : ℝ) ^ k := by positivity
            rw [zero_pow hq0, zero_mul, Real.zero_rpow he2.ne']
      · rw [← Real.rpow_natCast c (m / 2 ^ k), ← Real.rpow_add hcp]
        congr 1
        conv_rhs => rw [hdm]
        push_cast
        field_simp [hpow2k.ne']
    rwa [heq] at hm

/-- Precompute `[x^(1/2), x^(1/4), ..., x^(1/2^k)]` once per box/slab. -/
def bPowDyadicRoots (x : Ball48) : Nat → List Ball48
  | 0 => []
  | k + 1 =>
    let r := bSqrtNonneg x
    r :: bPowDyadicRoots r k

/-- Evaluate `x ^ ((m % 2^k) / 2^k)` using precomputed `roots = bPowDyadicRoots x k`. -/
def bPowDyadicFracRoots (m : Nat) : Nat → List Ball48 → Ball48
  | 0, _ => b1
  | _ + 1, [] => { mid := 0, rad := 0, ok := false }
  | k + 1, r :: rs =>
    if m % 2 ^ (k + 1) == 0 then b1
    else
      let tail := bPowDyadicFracRoots m k rs
      if (m / 2 ^ k) % 2 == 1 then bMul r tail else tail

private lemma bPowDyadicFracRoots_ok_imp_r_ok (m : Nat) :
    ∀ (k : Nat) (x : Ball48), m % 2 ^ k ≠ 0 →
      (bPowDyadicFracRoots m k (bPowDyadicRoots x k)).ok = true → (bSqrtNonneg x).ok = true
  | 0, _x, hne, _ => absurd (Nat.mod_one m) hne
  | k + 1, x, hne, hok => by
    unfold bPowDyadicRoots bPowDyadicFracRoots at hok
    dsimp only at hok
    have hzf : (m % 2 ^ (k + 1) == 0) = false := beq_false_of_ne hne
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hbit : ((m / 2 ^ k) % 2 == 1) = true
    · simp only [hbit, ↓reduceIte] at hok
      exact (bMul_ok_imp hok).1
    · have hf : ((m / 2 ^ k) % 2 == 1) = false := Bool.eq_false_iff.mpr hbit
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
      have hbit0 : (m / 2 ^ k) % 2 = 0 := by
        have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hne1 : (m / 2 ^ k) % 2 ≠ 1 := fun h => hbit (beq_iff_eq.mpr h)
        omega
      have hne_sub : m % 2 ^ k ≠ 0 := by
        have h1 : m % 2 ^ (k + 1) = (m / 2 ^ k) % 2 * 2 ^ k + m % 2 ^ k := by
          have hm := Nat.div_add_mod (m % 2 ^ (k + 1)) (2 ^ k)
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k))] at hm
          have h2 : (m % 2 ^ (k + 1)) / 2 ^ k = (m / 2 ^ k) % 2 := by
            rw [Nat.pow_succ, mul_comm (2 ^ k) 2, Nat.mod_mul_left_div_self]
          rw [h2, mul_comm] at hm; omega
        rw [h1, hbit0, zero_mul, zero_add] at hne; exact hne
      exact bSqrtNonneg_ok_imp (bPowDyadicFracRoots_ok_imp_r_ok m k (bSqrtNonneg x) hne_sub hok)

lemma bPowDyadicFracRoots_sound (m : Nat) :
    ∀ (k : Nat) {x : Ball48} {c : ℝ}, 0 ≤ c → x.contains c →
      (bPowDyadicFracRoots m k (bPowDyadicRoots x k)).ok = true →
      (bPowDyadicFracRoots m k (bPowDyadicRoots x k)).contains
        (c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k))
  | 0, _x, _c, _hc, _hx, _hok => by
    simp only [bPowDyadicRoots, bPowDyadicFracRoots, pow_zero, Nat.mod_one,
      Nat.cast_zero, zero_div, Real.rpow_zero]
    exact b1_sound
  | k + 1, x, c, hc, hx, hok => by
    unfold bPowDyadicRoots bPowDyadicFracRoots at hok ⊢
    dsimp only at hok ⊢
    by_cases hzero : (m % 2 ^ (k + 1) == 0) = true
    · simp only [hzero, ↓reduceIte] at hok ⊢
      have hmod0 : m % 2 ^ (k + 1) = 0 := beq_iff_eq.mp hzero
      simp only [hmod0, Nat.cast_zero, zero_div, Real.rpow_zero]
      exact b1_sound
    · have hzf : (m % 2 ^ (k + 1) == 0) = false := Bool.eq_false_iff.mpr hzero
      have hne : m % 2 ^ (k + 1) ≠ 0 := fun h => hzero (beq_iff_eq.mpr h)
      have hr_ok : (bSqrtNonneg x).ok = true := by
        apply bPowDyadicFracRoots_ok_imp_r_ok m (k + 1) x hne
        simpa [bPowDyadicRoots, bPowDyadicFracRoots] using hok
      have hr : (bSqrtNonneg x).contains (Real.sqrt c) := bSqrtNonneg_sound hx hr_ok
      simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hpow2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_mod : m % 2 ^ (k + 1) = (m / 2 ^ k) % 2 * 2 ^ k + m % 2 ^ k := by
        have h1 : m % 2 ^ (k + 1) = 2 ^ k * ((m % 2 ^ (k + 1)) / 2 ^ k) + m % 2 ^ k := by
          have hm := Nat.div_add_mod (m % 2 ^ (k + 1)) (2 ^ k)
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k))] at hm
          omega
        have h2 : (m % 2 ^ (k + 1)) / 2 ^ k = (m / 2 ^ k) % 2 := by
          rw [Nat.pow_succ, mul_comm (2 ^ k) 2, Nat.mod_mul_left_div_self]
        rw [h1, h2, mul_comm]
      by_cases hbit : ((m / 2 ^ k) % 2 == 1) = true
      · simp only [hbit, ↓reduceIte] at hok ⊢
        have htail_ok : (bPowDyadicFracRoots m k (bPowDyadicRoots (bSqrtNonneg x) k)).ok = true :=
          (bMul_ok_imp hok).2
        have htail := bPowDyadicFracRoots_sound m k (Real.sqrt_nonneg c) hr htail_ok
        have hmul := bMul_sound hr htail hok
        have hbit_eq : (m / 2 ^ k) % 2 = 1 := beq_iff_eq.mp hbit
        have hmod_eq : m % 2 ^ (k + 1) = 2 ^ k + m % 2 ^ k := by
          rw [hdiv_mod, hbit_eq, one_mul]
        have hreal_eq : Real.sqrt c * (Real.sqrt c) ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) =
            c ^ (((m % 2 ^ (k + 1) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc]
          rcases hc.eq_or_lt with rfl | hcp
          · have he1 : (0 : ℝ) < (1 / 2 : ℝ) := by positivity
            have he2 : (0 : ℝ) < ((m % 2 ^ (k + 1) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1) := by
              have hpos : (0 : ℝ) < (m % 2 ^ (k + 1) : Nat) := by exact_mod_cast Nat.pos_of_ne_zero hne
              positivity
            rw [Real.zero_rpow he1.ne', zero_mul, Real.zero_rpow he2.ne']
          · rw [← Real.rpow_add hcp, hmod_eq]
            congr 1; push_cast; rw [pow_succ]; field_simp [hpow2k.ne']
        rwa [hreal_eq] at hmul
      · have hf : ((m / 2 ^ k) % 2 == 1) = false := Bool.eq_false_iff.mpr hbit
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have htail := bPowDyadicFracRoots_sound m k (Real.sqrt_nonneg c) hr hok
        have hbit_eq : (m / 2 ^ k) % 2 = 0 := by
          have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hne1 : (m / 2 ^ k) % 2 ≠ 1 := fun h => hbit (beq_iff_eq.mpr h)
          omega
        have hmod_eq : m % 2 ^ (k + 1) = m % 2 ^ k := by
          rw [hdiv_mod, hbit_eq, zero_mul, zero_add]
        have hreal_eq : (Real.sqrt c) ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) =
            c ^ (((m % 2 ^ (k + 1) : Nat) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc, hmod_eq]
          congr 1; rw [pow_succ]; field_simp [hpow2k.ne']
        rwa [hreal_eq] at htail

/-- Underflow-safe `Ball48` enclosure of `x ^ (m / 2^k)` using precomputed `roots = bPowDyadicRoots x k`. -/
def bPowDyadicFromRoots (roots : List Ball48) (x : Ball48) (m k : Nat) : Ball48 :=
  if m % 2 ^ k == 0 then bPowNat x (m / 2 ^ k)
  else bMul (bPowNat x (m / 2 ^ k)) (bPowDyadicFracRoots m k roots)

lemma bPowDyadicFromRoots_sound (m k : Nat) {x : Ball48} {c : ℝ}
    (hx : x.contains c) (hc : 0 ≤ c)
    (hok : (bPowDyadicFromRoots (bPowDyadicRoots x k) x m k).ok = true) :
    (bPowDyadicFromRoots (bPowDyadicRoots x k) x m k).contains (c ^ ((m : ℝ) / (2 : ℝ) ^ k)) := by
  unfold bPowDyadicFromRoots at hok ⊢
  have hpow2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdm : m = (m / 2 ^ k) * 2 ^ k + m % 2 ^ k := by
    rw [mul_comm, Nat.div_add_mod]
  by_cases hzero : (m % 2 ^ k == 0) = true
  · simp only [hzero, ↓reduceIte] at hok ⊢
    have hmod0 : m % 2 ^ k = 0 := beq_iff_eq.mp hzero
    have hp := bPowNat_sound (m / 2 ^ k) hx hok
    have heq : c ^ (m / 2 ^ k) = c ^ ((m : ℝ) / (2 : ℝ) ^ k) := by
      rw [← Real.rpow_natCast c (m / 2 ^ k)]
      congr 1
      have hmul : m = (m / 2 ^ k) * 2 ^ k := by omega
      conv_rhs => rw [hmul]
      push_cast; field_simp [hpow2k.ne']
    rwa [heq] at hp
  · have hzf : (m % 2 ^ k == 0) = false := Bool.eq_false_iff.mpr hzero
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨hp_ok, hf_ok⟩ := bMul_ok_imp hok
    have hp := bPowNat_sound (m / 2 ^ k) hx hp_ok
    have hf := bPowDyadicFracRoots_sound m k hc hx hf_ok
    have hm := bMul_sound hp hf hok
    have heq : c ^ (m / 2 ^ k) * c ^ (((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k) =
        c ^ ((m : ℝ) / (2 : ℝ) ^ k) := by
      rcases hc.eq_or_lt with rfl | hcp
      · by_cases hm0 : m = 0
        · subst hm0; simp
        · by_cases hq0 : m / 2 ^ k = 0
          · have hr0 : m % 2 ^ k ≠ 0 := by
              intro h; have hm' := hdm; rw [hq0, zero_mul, zero_add, h] at hm'; exact hm0 hm'
            have he1 : (0 : ℝ) < ((m % 2 ^ k : Nat) : ℝ) / (2 : ℝ) ^ k := by positivity
            have he2 : (0 : ℝ) < (m : ℝ) / (2 : ℝ) ^ k := by positivity
            rw [Real.zero_rpow he1.ne', Real.zero_rpow he2.ne', mul_zero]
          · have he2 : (0 : ℝ) < (m : ℝ) / (2 : ℝ) ^ k := by positivity
            rw [zero_pow hq0, zero_mul, Real.zero_rpow he2.ne']
      · rw [← Real.rpow_natCast c (m / 2 ^ k), ← Real.rpow_add hcp]
        congr 1
        conv_rhs => rw [hdm]
        push_cast
        field_simp [hpow2k.ne']
    rwa [heq] at hm

private lemma bInv_ok_imp_s {a : Ball48} (h : (bInv a).ok = true) : a.ok = true := by
  cases ha : a.ok
  · simp [bInv, ha] at h
  · rfl

private lemma bPowNat_ok_imp_s : ∀ (n : Nat) {a : Ball48}, n ≠ 0 → (bPowNat a n).ok = true → a.ok = true
  | 0, _a, hn0, _ => absurd rfl hn0
  | n + 1, a, _, hok => by
    unfold bPowNat at hok
    dsimp only at hok
    by_cases heven : ((n + 1) % 2 == 0) = true
    · simp only [heven, ↓reduceIte] at hok
      have hhalf_ne : (n + 1) / 2 ≠ 0 := by
        have : (n + 1) % 2 = 0 := beq_iff_eq.mp heven
        omega
      exact bPowNat_ok_imp_s ((n + 1) / 2) hhalf_ne (bSq_ok_imp hok)
    · have hf : ((n + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
      exact (bMul_ok_imp hok).2

/-- Underflow-safe `c ^ (p1 - p0)` enclosure for `[cLo, cHi]` (`0 ≤ cLo`), supporting `cLo = 0` when `p1 ≥ p0`. -/
def bPowDyadicDiffIvClean (cBox : RatInterval) (bc : Ball48) (p1 p0 : Nat × Nat) : Ball48 :=
  let k := Nat.max p1.2 p0.2
  let m1 := p1.1 * 2 ^ (k - p1.2)
  let m0 := p0.1 * 2 ^ (k - p0.2)
  if m1 == m0 then b1
  else if cBox.loN == 0 then
    if m0 < m1 then
      let cHi := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
      let bup := bUpperPoint (bOfRat cHi.num cHi.den)
      if bup.ok then bPowZeroHi (bPowDyadicClean bup (m1 - m0) k)
      else { mid := 0, rad := 0, ok := false }
    else { mid := 0, rad := 0, ok := false }
  else if m0 ≤ m1 then
    bPowDyadicClean bc (m1 - m0) k
  else
    bInv (bPowDyadicClean bc (m0 - m1) k)

lemma bPowDyadicDiffIvClean_sound (cBox : RatInterval) (p1 p0 : Nat × Nat) {bc : Ball48} {c : ℝ}
    (hc_mem : cBox.mem c) (hbc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bPowDyadicDiffIvClean cBox bc p1 p0).ok = true) :
    (bPowDyadicDiffIvClean cBox bc p1 p0).contains (c ^ (dyadicToReal p1 - dyadicToReal p0)) := by
  unfold bPowDyadicDiffIvClean at hok ⊢
  dsimp only at hok ⊢
  set k := Nat.max p1.2 p0.2
  set m1 := p1.1 * 2 ^ (k - p1.2)
  set m0 := p0.1 * 2 ^ (k - p0.2)
  have hk1 : p1.2 ≤ k := Nat.le_max_left _ _
  have hk0 : p0.2 ≤ k := Nat.le_max_right _ _
  have hdy1 : dyadicToReal p1 = (m1 : ℝ) / (2 : ℝ) ^ k := by
    unfold dyadicToReal; dsimp [m1]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ p1.2 * (2 : ℝ) ^ (k - p1.2) := by
      rw [← pow_add, Nat.add_sub_of_le hk1]
    push_cast; rw [hpow]
    have h2 : (2 : ℝ) ^ (k - p1.2) ≠ 0 := by positivity
    field_simp
  have hdy0 : dyadicToReal p0 = (m0 : ℝ) / (2 : ℝ) ^ k := by
    unfold dyadicToReal; dsimp [m0]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ p0.2 * (2 : ℝ) ^ (k - p0.2) := by
      rw [← pow_add, Nat.add_sub_of_le hk0]
    push_cast; rw [hpow]
    have h2 : (2 : ℝ) ^ (k - p0.2) ≠ 0 := by positivity
    field_simp
  by_cases heq : m1 = m0
  · have hbeq : (m1 == m0) = true := beq_iff_eq.mpr heq
    simp only [hbeq, ↓reduceIte] at hok ⊢
    have hsub : dyadicToReal p1 - dyadicToReal p0 = 0 := by rw [hdy1, hdy0, heq, sub_self]
    rw [hsub, Real.rpow_zero]
    exact b1_sound
  · have hne : (m1 == m0) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hz : cBox.loN = 0
    · have hzb : (cBox.loN == 0) = true := beq_iff_eq.mpr hz
      simp only [hzb, ↓reduceIte] at hok ⊢
      by_cases hlt : m0 < m1
      · simp only [hlt, ↓reduceIte] at hok ⊢
        set cHi : ℚ := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
        set bup := bUpperPoint (bOfRat cHi.num cHi.den)
        by_cases hup_ok : bup.ok = true
        · simp only [hup_ok, ↓reduceIte] at hok ⊢
          have hc_le : c ≤ (cHi : ℝ) := by
            unfold RatInterval.mem at hc_mem
            dsimp [cHi]; push_cast; exact hc_mem.2
          have h0Hi : 0 ≤ (cHi : ℝ) := le_trans hc_nn hc_le
          have hpow_ok : (bPowDyadicClean bup (m1 - m0) k).ok = true := by
            unfold bPowZeroHi at hok
            split_ifs at hok with hbad
            set p := bPowDyadicClean bup (m1 - m0) k
            have h1 : Bool.and p.ok (Nat.ble O48 (Nat.add p.mid p.rad)) = true := by
              simpa [Bool.not_eq_true'] using hbad
            exact ((Bool.and_eq_true _ _).mp h1).1
          have hb_ok : (bOfRat cHi.num cHi.den).ok = true := by
            have hup' := hup_ok
            unfold bup bUpperPoint at hup'
            split_ifs at hup' with hbad
            set r := bOfRat cHi.num cHi.den
            have h1 : Bool.and r.ok (Nat.ble O48 (Nat.add r.mid r.rad)) = true := by
              simpa [Bool.not_eq_true'] using hbad
            exact ((Bool.and_eq_true _ _).mp h1).1
          have hrat := (bOfRat_sound cHi.num cHi.den hb_ok).2
          rw [← Rat.cast_def] at hrat
          obtain ⟨hi, hhi_ge, hup_c⟩ := bUpperPoint_sound hrat h0Hi hup_ok
          have hhi_nn : 0 ≤ hi := le_trans h0Hi hhi_ge
          have hpow := bPowDyadicClean_sound (m1 - m0) k hup_c hhi_nn hpow_ok
          have hexp : ((m1 - m0 : Nat) : ℝ) / (2 : ℝ) ^ k = dyadicToReal p1 - dyadicToReal p0 := by
            rw [Nat.cast_sub hlt.le, hdy1, hdy0]; ring
          rw [hexp] at hpow
          have hexp_nn : 0 ≤ dyadicToReal p1 - dyadicToReal p0 := by
            rw [← hexp]; positivity
          exact bPowZeroHi_sound hpow (Real.rpow_nonneg hc_nn _)
            (Real.rpow_le_rpow hc_nn (le_trans hc_le hhi_ge) hexp_nn) hok
        · have hup_f : bup.ok = false := Bool.eq_false_iff.mpr hup_ok
          simp only [hup_f, Bool.false_eq_true, ↓reduceIte] at hok
      · simp only [hlt, ↓reduceIte] at hok
        exact absurd hok (by decide)
    · have hzb : (cBox.loN == 0) = false := beq_false_of_ne hz
      simp only [hzb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hle : m0 ≤ m1
      · simp only [hle, ↓reduceIte] at hok ⊢
        have hpow := bPowDyadicClean_sound (m1 - m0) k hbc hc_nn hok
        have hexp : ((m1 - m0 : Nat) : ℝ) / (2 : ℝ) ^ k = dyadicToReal p1 - dyadicToReal p0 := by
          rw [Nat.cast_sub hle, hdy1, hdy0]; ring
        rwa [hexp] at hpow
      · simp only [hle, ↓reduceIte] at hok ⊢
        have hlt : m1 < m0 := Nat.lt_of_not_le hle
        have hpow_ok : (bPowDyadicClean bc (m0 - m1) k).ok = true := bInv_ok_imp_s hok
        have hpow := bPowDyadicClean_sound (m0 - m1) k hbc hc_nn hpow_ok
        have ⟨_, hinv⟩ := bInv_sound hpow hok
        have hexp : -(((m0 - m1 : Nat) : ℝ) / (2 : ℝ) ^ k) = dyadicToReal p1 - dyadicToReal p0 := by
          rw [Nat.cast_sub hlt.le, hdy1, hdy0]; ring
        rwa [← Real.rpow_neg hc_nn, hexp] at hinv

/-- Root-hoisted `c ^ (p1 - p0)` enclosure reusing `roots = bPowDyadicRoots bc (max p1.2 p0.2)`
and precomputed `bup` / `upRoots = bPowDyadicRoots bup (max p1.2 p0.2)` when `cBox.loN == 0`. -/
def bPowDyadicDiffIvFromRoots (cBox : RatInterval) (bc : Ball48) (roots : List Ball48)
    (bup : Ball48) (upRoots : List Ball48) (p1 p0 : Nat × Nat) : Ball48 :=
  let k := Nat.max p1.2 p0.2
  let m1 := p1.1 * 2 ^ (k - p1.2)
  let m0 := p0.1 * 2 ^ (k - p0.2)
  if m1 == m0 then b1
  else if cBox.loN == 0 then
    if m0 < m1 then
      if bup.ok then bPowZeroHi (bPowDyadicFromRoots upRoots bup (m1 - m0) k)
      else { mid := 0, rad := 0, ok := false }
    else { mid := 0, rad := 0, ok := false }
  else if m0 ≤ m1 then
    bPowDyadicFromRoots roots bc (m1 - m0) k
  else
    bInv (bPowDyadicFromRoots roots bc (m0 - m1) k)

lemma bPowDyadicDiffIvFromRoots_sound (cBox : RatInterval) (p1 p0 : Nat × Nat)
    {bc bup : Ball48} {roots upRoots : List Ball48} {c : ℝ}
    (hc_mem : cBox.mem c) (hbc : bc.contains c) (hc_nn : 0 ≤ c)
    (hroots : cBox.loN ≠ 0 → roots = bPowDyadicRoots bc (Nat.max p1.2 p0.2))
    (hbup : cBox.loN = 0 →
      bup = bUpperPoint (bOfRat ((cBox.hiN : ℚ) / (cBox.hiD : ℚ)).num ((cBox.hiN : ℚ) / (cBox.hiD : ℚ)).den) ∧
      upRoots = bPowDyadicRoots bup (Nat.max p1.2 p0.2))
    (hok : (bPowDyadicDiffIvFromRoots cBox bc roots bup upRoots p1 p0).ok = true) :
    (bPowDyadicDiffIvFromRoots cBox bc roots bup upRoots p1 p0).contains (c ^ (dyadicToReal p1 - dyadicToReal p0)) := by
  unfold bPowDyadicDiffIvFromRoots at hok ⊢
  dsimp only at hok ⊢
  set k := Nat.max p1.2 p0.2
  set m1 := p1.1 * 2 ^ (k - p1.2)
  set m0 := p0.1 * 2 ^ (k - p0.2)
  have hk1 : p1.2 ≤ k := Nat.le_max_left _ _
  have hk0 : p0.2 ≤ k := Nat.le_max_right _ _
  have hdy1 : dyadicToReal p1 = (m1 : ℝ) / (2 : ℝ) ^ k := by
    unfold dyadicToReal; dsimp [m1]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ p1.2 * (2 : ℝ) ^ (k - p1.2) := by
      rw [← pow_add, Nat.add_sub_of_le hk1]
    push_cast; rw [hpow]
    have h2 : (2 : ℝ) ^ (k - p1.2) ≠ 0 := by positivity
    field_simp
  have hdy0 : dyadicToReal p0 = (m0 : ℝ) / (2 : ℝ) ^ k := by
    unfold dyadicToReal; dsimp [m0]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ p0.2 * (2 : ℝ) ^ (k - p0.2) := by
      rw [← pow_add, Nat.add_sub_of_le hk0]
    push_cast; rw [hpow]
    have h2 : (2 : ℝ) ^ (k - p0.2) ≠ 0 := by positivity
    field_simp
  by_cases heq : m1 = m0
  · have hbeq : (m1 == m0) = true := beq_iff_eq.mpr heq
    simp only [hbeq, ↓reduceIte] at hok ⊢
    have hsub : dyadicToReal p1 - dyadicToReal p0 = 0 := by rw [hdy1, hdy0, heq, sub_self]
    rw [hsub, Real.rpow_zero]
    exact b1_sound
  · have hne : (m1 == m0) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hz : cBox.loN = 0
    · obtain ⟨hbup_eq, hupRoots_eq⟩ := hbup hz
      subst hbup_eq; subst hupRoots_eq
      have hzb : (cBox.loN == 0) = true := beq_iff_eq.mpr hz
      simp only [hzb, ↓reduceIte] at hok ⊢
      by_cases hlt : m0 < m1
      · simp only [hlt, ↓reduceIte] at hok ⊢
        set cHi : ℚ := (cBox.hiN : ℚ) / (cBox.hiD : ℚ)
        set bup' := bUpperPoint (bOfRat cHi.num cHi.den)
        by_cases hup_ok : bup'.ok = true
        · simp only [hup_ok, ↓reduceIte] at hok ⊢
          have hc_le : c ≤ (cHi : ℝ) := by
            unfold RatInterval.mem at hc_mem
            dsimp [cHi]; push_cast; exact hc_mem.2
          have h0Hi : 0 ≤ (cHi : ℝ) := le_trans hc_nn hc_le
          have hpow_ok : (bPowDyadicFromRoots (bPowDyadicRoots bup' k) bup' (m1 - m0) k).ok = true := by
            unfold bPowZeroHi at hok
            split_ifs at hok with hbad
            set p := bPowDyadicFromRoots (bPowDyadicRoots bup' k) bup' (m1 - m0) k
            have h1 : Bool.and p.ok (Nat.ble O48 (Nat.add p.mid p.rad)) = true := by
              simpa [Bool.not_eq_true'] using hbad
            exact ((Bool.and_eq_true _ _).mp h1).1
          have hb_ok : (bOfRat cHi.num cHi.den).ok = true := by
            have hup' := hup_ok
            unfold bup' bUpperPoint at hup'
            split_ifs at hup' with hbad
            set r := bOfRat cHi.num cHi.den
            have h1 : Bool.and r.ok (Nat.ble O48 (Nat.add r.mid r.rad)) = true := by
              simpa [Bool.not_eq_true'] using hbad
            exact ((Bool.and_eq_true _ _).mp h1).1
          have hrat := (bOfRat_sound cHi.num cHi.den hb_ok).2
          rw [← Rat.cast_def] at hrat
          obtain ⟨hi, hhi_ge, hup_c⟩ := bUpperPoint_sound hrat h0Hi hup_ok
          have hhi_nn : 0 ≤ hi := le_trans h0Hi hhi_ge
          have hpow := bPowDyadicFromRoots_sound (m1 - m0) k hup_c hhi_nn hpow_ok
          have hexp : ((m1 - m0 : Nat) : ℝ) / (2 : ℝ) ^ k = dyadicToReal p1 - dyadicToReal p0 := by
            rw [Nat.cast_sub hlt.le, hdy1, hdy0]; ring
          rw [hexp] at hpow
          have hexp_nn : 0 ≤ dyadicToReal p1 - dyadicToReal p0 := by
            rw [← hexp]; positivity
          exact bPowZeroHi_sound hpow (Real.rpow_nonneg hc_nn _)
            (Real.rpow_le_rpow hc_nn (le_trans hc_le hhi_ge) hexp_nn) hok
        · have hup_f : bup'.ok = false := Bool.eq_false_iff.mpr hup_ok
          simp only [hup_f, Bool.false_eq_true, ↓reduceIte] at hok
      · simp only [hlt, ↓reduceIte] at hok
        exact absurd hok (by decide)
    · have hroots_eq := hroots hz
      subst hroots_eq
      have hzb : (cBox.loN == 0) = false := beq_false_of_ne hz
      simp only [hzb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hle : m0 ≤ m1
      · simp only [hle, ↓reduceIte] at hok ⊢
        have hpow := bPowDyadicFromRoots_sound (m1 - m0) k hbc hc_nn hok
        have hexp : ((m1 - m0 : Nat) : ℝ) / (2 : ℝ) ^ k = dyadicToReal p1 - dyadicToReal p0 := by
          rw [Nat.cast_sub hle, hdy1, hdy0]; ring
        rwa [hexp] at hpow
      · simp only [hle, ↓reduceIte] at hok ⊢
        have hlt : m1 < m0 := Nat.lt_of_not_le hle
        have hpow_ok : (bPowDyadicFromRoots (bPowDyadicRoots bc k) bc (m0 - m1) k).ok = true :=
          bInv_ok_imp_s hok
        have hpow := bPowDyadicFromRoots_sound (m0 - m1) k hbc hc_nn hpow_ok
        have ⟨_, hinv⟩ := bInv_sound hpow hok
        have hexp : -(((m0 - m1 : Nat) : ℝ) / (2 : ℝ) ^ k) = dyadicToReal p1 - dyadicToReal p0 := by
          rw [Nat.cast_sub hlt.le, hdy1, hdy0]; ring
        rwa [← Real.rpow_neg hc_nn, hexp] at hinv

/-- Leaf check kind for pure-power splice inequality `G(x) = U(δx)/x^q` on `[lo, hi]`. -/
inductive SpliceCheckKind where
  | deriv
  | direct
  deriving Repr, DecidableEq

/-- Single interval `[lo, hi]` in normalized coordinate `x = c / δ`. -/
structure SpliceSeg where
  lo : ℚ
  hi : ℚ
  kind : SpliceCheckKind
  deriving Repr

/-- Pure-power splice certificate for one `ρ`-slab `[rLo, rHi]` with exponent `q`. -/
structure SpliceSlab where
  rLo : ℚ
  rHi : ℚ
  q : Nat × Nat
  belowSegs : List SpliceSeg
  aboveSegs : List SpliceSeg
  deriving Repr

private def ratBoxOfQ (lo hi : ℚ) : RatInterval :=
  { loN := lo.num, loD := lo.den, hiN := hi.num, hiD := hi.den }

private lemma ratBoxOfQ_mem {lo hi : ℚ} {x : ℝ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (ratBoxOfQ lo hi).mem x := by
  unfold ratBoxOfQ RatInterval.mem
  dsimp only
  rw [← Rat.cast_def, ← Rat.cast_def]
  exact ⟨hlo, hhi⟩

def spliceDeriv_ok (D q0Num : Nat) (gdTerms : List (Nat × Ball48)) (seg : SpliceSeg) : Bool :=
  let xBox := ratBoxOfQ seg.lo seg.hi
  let bx := xBox.toBall
  let cHi : ℚ := (xBox.hiN : ℚ) / (xBox.hiD : ℚ)
  let bup := if xBox.loN == 0 then bUpperPoint (bOfRat cHi.num cHi.den) else b0
  let roots := if xBox.loN == 0 then [] else bPowDyadicRoots bx D
  let upRoots := if xBox.loN == 0 then bPowDyadicRoots bup D else []
  decide (0 ≤ seg.lo ∧ seg.lo < seg.hi) && bx.ok &&
    bIsPos (bListSum (gdTerms.map fun (kNum, gdc) =>
      bMul gdc (bPowDyadicDiffIvFromRoots xBox bx roots bup upRoots (kNum, D) (q0Num, D))))

def spliceDirectBelow_ok (D : Nat) (q : Nat × Nat) (gTerms : List (Nat × Ball48))
    (seg : SpliceSeg) : Bool :=
  let xBox := ratBoxOfQ seg.lo seg.hi
  let bx := xBox.toBall
  let kMax := Nat.max D q.2
  let roots := bPowDyadicRoots bx kMax
  decide (0 < seg.lo ∧ seg.lo < seg.hi ∧ seg.hi < 1) && bx.ok &&
    bIsPos (bListSum (gTerms.map fun (kNum, gc) =>
      bMul gc (bSub b1 (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (kNum, D) q))))

def spliceDirectAbove_ok (D : Nat) (q : Nat × Nat) (gTerms : List (Nat × Ball48))
    (seg : SpliceSeg) : Bool :=
  let xBox := ratBoxOfQ seg.lo seg.hi
  let bx := xBox.toBall
  let kMax := Nat.max D q.2
  let roots := bPowDyadicRoots bx kMax
  decide (1 < seg.lo ∧ seg.lo < seg.hi) && bx.ok &&
    bIsPos (bListSum (gTerms.map fun (kNum, gc) =>
      bMul gc (bSub (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (kNum, D) q) b1)))

def spliceBelowChain_ok (D q0Num : Nat) (q : Nat × Nat) (gTerms gdTerms : List (Nat × Ball48))
    (cur : ℚ) : List SpliceSeg → Bool
  | [] => false
  | [seg] =>
    decide (seg.lo ≤ cur ∧ cur < seg.hi ∧ seg.hi = 1) &&
      match seg.kind with
      | .deriv => spliceDeriv_ok D q0Num gdTerms seg
      | .direct => false
  | seg :: rest =>
    decide (seg.lo ≤ cur ∧ cur < seg.hi ∧ seg.hi < 1) &&
      (match seg.kind with
      | .deriv => spliceDeriv_ok D q0Num gdTerms seg
      | .direct => spliceDirectBelow_ok D q gTerms seg) &&
      spliceBelowChain_ok D q0Num q gTerms gdTerms seg.hi rest

def spliceAboveChain_ok (D q0Num : Nat) (q : Nat × Nat) (gTerms gdTerms : List (Nat × Ball48))
    (cur : ℚ) : List SpliceSeg → Bool
  | [] => false
  | [seg] =>
    decide (seg.lo ≤ cur ∧ cur < seg.hi ∧ 2 ≤ seg.hi) &&
      match seg.kind with
      | .deriv => spliceDeriv_ok D q0Num gdTerms seg
      | .direct => spliceDirectAbove_ok D q gTerms seg
  | seg :: rest =>
    decide (seg.lo ≤ cur ∧ cur < seg.hi) &&
      (match seg.kind with
      | .deriv => spliceDeriv_ok D q0Num gdTerms seg
      | .direct => spliceDirectAbove_ok D q gTerms seg) &&
      spliceAboveChain_ok D q0Num q gTerms gdTerms seg.hi rest

/-- Computable `Ball48` verifier for a single `SpliceSlab` at splice threshold `δ`. -/
def spliceSlab_ok (B : MidRhoBasis) (δ : ℚ) (s : SpliceSlab) : Bool :=
  let qRat := dyadicToRat s.q
  let sBox := ratBoxOfQ s.rLo s.rHi
  decide (0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < s.rLo ∧ s.rLo ≤ s.rHi ∧ s.rHi < 1 ∧
      1 ≤ qRat * (2 - s.rHi ^ 2) ∧ 0 < qRat) &&
    match uScaledRBoxTerms B sBox with
    | none => false
    | some (D, q0Num, uTerms) =>
      let bδ := bOfRat δ.num δ.den
      let bq := bOfRat qRat.num qRat.den
      let δRoots := bPowDyadicRoots bδ D
      let gTerms := uTerms.map fun (kNum, bc) => (kNum, bMul bc (bPowDyadicFromRoots δRoots bδ kNum D))
      let gdTerms := gTerms.map fun (kNum, gc) =>
        (kNum, bMul gc (bSub (bOfRatQ ((kNum : ℚ) / (2 ^ D : ℚ))) bq))
      bδ.ok && bq.ok &&
        decide (qRat < (q0Num : ℚ) / (2 ^ D : ℚ)) &&
        gTerms.all (·.2.ok) && gdTerms.all (·.2.ok) &&
        bIsPos (bListSum (gTerms.map Prod.snd)) &&
        spliceBelowChain_ok D q0Num s.q gTerms gdTerms 0 s.belowSegs &&
        spliceAboveChain_ok D q0Num s.q gTerms gdTerms 1 s.aboveSegs

/-- Chain verifier checking that `slabs` covers `[rLo, rHi]` and each `SpliceSlab` passes `spliceSlab_ok`. -/
def spliceSlabsChain_ok (B : MidRhoBasis) (δ rHi cur : ℚ) : List SpliceSlab → Bool
  | [] => false
  | [s] => decide (s.rLo ≤ cur ∧ s.rLo ≤ s.rHi ∧ rHi ≤ s.rHi) && spliceSlab_ok B δ s
  | s :: rest =>
    decide (s.rLo ≤ cur ∧ s.rLo ≤ s.rHi) &&
      spliceSlab_ok B δ s &&
      spliceSlabsChain_ok B δ rHi s.rHi rest

private lemma bListSum_ok_imp_mem_s : ∀ (l : List Ball48),
    (bListSum l).ok = true → ∀ x ∈ l, x.ok = true := by
  intro l hok x hx
  have aux : ∀ (ys : List Ball48) (z : Ball48), (ys.foldl bAdd z).ok = true →
      z.ok = true ∧ ∀ y ∈ ys, y.ok = true := by
    intro ys
    induction ys with
    | nil => intro z h; exact ⟨h, fun _ hy => by simp at hy⟩
    | cons hd tl ih =>
      intro z h
      have ⟨hadd, htl⟩ := ih (bAdd z hd) h
      have ⟨hz, hhd⟩ := bAdd_ok_imp hadd
      refine ⟨hz, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hhd
      · exact htl y hy'
  exact (aux l b0 hok).2 x hx

private lemma spliceDeriv_sound {D q0Num : Nat} {gdTerms : List (Nat × Ball48)}
    {gdReal : List (Nat × ℝ)} {seg : SpliceSeg}
    (htc : TermsContains gdTerms gdReal)
    (hmin : ∀ pa ∈ gdReal, q0Num ≤ pa.1)
    (hok : spliceDeriv_ok D q0Num gdTerms seg = true)
    {x : ℝ} (hx_pos : 0 < x) (hx_lo : (seg.lo : ℝ) ≤ x) (hx_hi : x ≤ (seg.hi : ℝ)) :
    0 < (gdReal.map fun pa => pa.2 * x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - ((q0Num : ℝ) / (2 : ℝ) ^ D))).sum := by
  unfold spliceDeriv_ok at hok
  dsimp only at hok
  set xBox := ratBoxOfQ seg.lo seg.hi
  set bx := xBox.toBall
  set cHi : ℚ := (xBox.hiN : ℚ) / (xBox.hiD : ℚ)
  set bup := if xBox.loN == 0 then bUpperPoint (bOfRat cHi.num cHi.den) else b0
  set roots := if xBox.loN == 0 then [] else bPowDyadicRoots bx D
  set upRoots := if xBox.loN == 0 then bPowDyadicRoots bup D else []
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbx_ok : bx.ok = true := hp1.2
  have hsum_pos := hp2.2
  have hsum_ok : (bListSum (gdTerms.map fun p =>
      bMul p.2 (bPowDyadicDiffIvFromRoots xBox bx roots bup upRoots
        (p.1, D) (q0Num, D)))).ok = true := by
    unfold bIsPos at hsum_pos
    exact ((Bool.and_eq_true _ _).mp hsum_pos).1
  have hx_mem := ratBoxOfQ_mem hx_lo hx_hi
  have hbx_c := xBox.toBall_sound hx_mem hbx_ok
  have hmem_ok := bListSum_ok_imp_mem_s _ hsum_ok
  have hroots : xBox.loN ≠ 0 → roots = bPowDyadicRoots bx (Nat.max D D) := by
    intro hne; dsimp [roots]; simp [beq_false_of_ne hne]
  have hbup : xBox.loN = 0 →
      bup = bUpperPoint (bOfRat cHi.num cHi.den) ∧ upRoots = bPowDyadicRoots bup (Nat.max D D) := by
    intro hz; dsimp [bup, upRoots]; simp [hz]
  have hfa : List.Forall₂ Ball48.contains
      (gdTerms.map fun p =>
        bMul p.2 (bPowDyadicDiffIvFromRoots xBox bx roots bup upRoots
          (p.1, D) (q0Num, D)))
      (gdReal.map fun pa =>
        pa.2 * x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - ((q0Num : ℝ) / (2 : ℝ) ^ D))) := by
    have aux : ∀ {bt : List (Nat × Ball48)} {rt : List (Nat × ℝ)},
        TermsContains bt rt →
        (∀ b ∈ bt.map (fun p => bMul p.2 (bPowDyadicDiffIvFromRoots xBox bx roots bup upRoots
          (p.1, D) (q0Num, D))), b.ok = true) →
        List.Forall₂ Ball48.contains
          (bt.map fun p => bMul p.2 (bPowDyadicDiffIvFromRoots xBox bx roots bup upRoots
            (p.1, D) (q0Num, D)))
          (rt.map fun pa => pa.2 * x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - ((q0Num : ℝ) / (2 : ℝ) ^ D))) := by
      intro bt rt htc' hall
      induction htc' with
      | nil => simp
      | @cons pb pr btl rtl hhd _ ih =>
        simp only [List.map_cons]
        have hm_ok : (bMul pb.2 (bPowDyadicDiffIvFromRoots xBox bx roots bup upRoots
            (pb.1, D) (q0Num, D))).ok = true := hall _ (by simp)
        have hpow_ok := (bMul_ok_imp hm_ok).2
        have hpow_c := bPowDyadicDiffIvFromRoots_sound xBox (pb.1, D) (q0Num, D)
          hx_mem hbx_c hx_pos.le hroots hbup hpow_ok
        have hdy1 : dyadicToReal (pb.1, D) = (pr.1 : ℝ) / (2 : ℝ) ^ D := by
          unfold dyadicToReal; rw [hhd.1]; push_cast; rfl
        have hdy0 : dyadicToReal (q0Num, D) = (q0Num : ℝ) / (2 : ℝ) ^ D := by
          unfold dyadicToReal; push_cast; rfl
        rw [hdy1, hdy0] at hpow_c
        exact List.Forall₂.cons (bMul_sound hhd.2 hpow_c hm_ok) (ih fun b hb => hall b (by simp [hb]))
    exact aux htc hmem_ok
  exact bIsPos_sound hsum_pos (bListSum_sound hfa hsum_ok)

private lemma spliceDirectBelow_sound {D : Nat} {q : Nat × Nat} {gTerms : List (Nat × Ball48)}
    {gReal : List (Nat × ℝ)} {seg : SpliceSeg}
    (htc : TermsContains gTerms gReal)
    (hok : spliceDirectBelow_ok D q gTerms seg = true)
    {x : ℝ} (hx_lo : (seg.lo : ℝ) ≤ x) (hx_hi : x ≤ (seg.hi : ℝ)) :
    0 < (gReal.map fun pa => pa.2 * (1 - x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q))).sum := by
  unfold spliceDirectBelow_ok at hok
  dsimp only at hok
  set xBox := ratBoxOfQ seg.lo seg.hi
  set bx := xBox.toBall
  set roots := bPowDyadicRoots bx (Nat.max D q.2)
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbds := of_decide_eq_true hp1.1
  have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hbds.1) hx_lo
  have hloN_ne : xBox.loN ≠ 0 := by
    intro h0; have hq0 : seg.lo = 0 := by
      have : seg.lo.num = 0 := h0
      exact Rat.num_eq_zero.mp this
    linarith [hbds.1]
  have hbx_ok : bx.ok = true := hp1.2
  have hsum_pos := hp2.2
  have hsum_ok : (bListSum (gTerms.map fun p =>
      bMul p.2 (bSub b1 (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q)))).ok = true := by
    unfold bIsPos at hsum_pos
    exact ((Bool.and_eq_true _ _).mp hsum_pos).1
  have hx_mem := ratBoxOfQ_mem hx_lo hx_hi
  have hbx_c := xBox.toBall_sound hx_mem hbx_ok
  have hmem_ok := bListSum_ok_imp_mem_s _ hsum_ok
  have hfa : List.Forall₂ Ball48.contains
      (gTerms.map fun p => bMul p.2 (bSub b1 (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q)))
      (gReal.map fun pa => pa.2 * (1 - x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q))) := by
    have aux : ∀ {bt : List (Nat × Ball48)} {rt : List (Nat × ℝ)},
        TermsContains bt rt →
        (∀ b ∈ bt.map (fun p => bMul p.2 (bSub b1 (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q))), b.ok = true) →
        List.Forall₂ Ball48.contains
          (bt.map fun p => bMul p.2 (bSub b1 (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q)))
          (rt.map fun pa => pa.2 * (1 - x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q))) := by
      intro bt rt htc' hall
      induction htc' with
      | nil => simp
      | @cons pb pr btl rtl hhd _ ih =>
        simp only [List.map_cons]
        have hm_ok : (bMul pb.2 (bSub b1 (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (pb.1, D) q))).ok = true := hall _ (by simp)
        have hsub_ok := (bMul_ok_imp hm_ok).2
        have hpow_ok := (bSub_ok_imp hsub_ok).2
        have hpow_c := bPowDyadicDiffIvFromRoots_sound xBox (pb.1, D) q
          hx_mem hbx_c hx_pos.le (fun _ => rfl) (fun h => absurd h hloN_ne) hpow_ok
        have hdy1 : dyadicToReal (pb.1, D) = (pr.1 : ℝ) / (2 : ℝ) ^ D := by
          unfold dyadicToReal; rw [hhd.1]; push_cast; rfl
        rw [hdy1] at hpow_c
        exact List.Forall₂.cons (bMul_sound hhd.2 (bSub_sound b1_sound hpow_c hsub_ok) hm_ok)
          (ih fun b hb => hall b (by simp [hb]))
    exact aux htc hmem_ok
  exact bIsPos_sound hsum_pos (bListSum_sound hfa hsum_ok)

private lemma spliceDirectAbove_sound {D : Nat} {q : Nat × Nat} {gTerms : List (Nat × Ball48)}
    {gReal : List (Nat × ℝ)} {seg : SpliceSeg}
    (htc : TermsContains gTerms gReal)
    (hok : spliceDirectAbove_ok D q gTerms seg = true)
    {x : ℝ} (hx_lo : (seg.lo : ℝ) ≤ x) (hx_hi : x ≤ (seg.hi : ℝ)) :
    0 < (gReal.map fun pa => pa.2 * (x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q) - 1)).sum := by
  unfold spliceDirectAbove_ok at hok
  dsimp only at hok
  set xBox := ratBoxOfQ seg.lo seg.hi
  set bx := xBox.toBall
  set roots := bPowDyadicRoots bx (Nat.max D q.2)
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbds := of_decide_eq_true hp1.1
  have hx_pos : 0 < x := lt_of_lt_of_le (by linarith [show (1 : ℝ) < (seg.lo : ℝ) by exact_mod_cast hbds.1]) hx_lo
  have hloN_ne : xBox.loN ≠ 0 := by
    intro h0; have hq0 : seg.lo = 0 := Rat.num_eq_zero.mp h0
    linarith [hbds.1]
  have hbx_ok : bx.ok = true := hp1.2
  have hsum_pos := hp2.2
  have hsum_ok : (bListSum (gTerms.map fun p =>
      bMul p.2 (bSub (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q) b1))).ok = true := by
    unfold bIsPos at hsum_pos
    exact ((Bool.and_eq_true _ _).mp hsum_pos).1
  have hx_mem := ratBoxOfQ_mem hx_lo hx_hi
  have hbx_c := xBox.toBall_sound hx_mem hbx_ok
  have hmem_ok := bListSum_ok_imp_mem_s _ hsum_ok
  have hfa : List.Forall₂ Ball48.contains
      (gTerms.map fun p => bMul p.2 (bSub (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q) b1))
      (gReal.map fun pa => pa.2 * (x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q) - 1)) := by
    have aux : ∀ {bt : List (Nat × Ball48)} {rt : List (Nat × ℝ)},
        TermsContains bt rt →
        (∀ b ∈ bt.map (fun p => bMul p.2 (bSub (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q) b1)), b.ok = true) →
        List.Forall₂ Ball48.contains
          (bt.map fun p => bMul p.2 (bSub (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (p.1, D) q) b1))
          (rt.map fun pa => pa.2 * (x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q) - 1)) := by
      intro bt rt htc' hall
      induction htc' with
      | nil => simp
      | @cons pb pr btl rtl hhd _ ih =>
        simp only [List.map_cons]
        have hm_ok : (bMul pb.2 (bSub (bPowDyadicDiffIvFromRoots xBox bx roots b0 [] (pb.1, D) q) b1)).ok = true := hall _ (by simp)
        have hsub_ok := (bMul_ok_imp hm_ok).2
        have hpow_ok := (bSub_ok_imp hsub_ok).1
        have hpow_c := bPowDyadicDiffIvFromRoots_sound xBox (pb.1, D) q
          hx_mem hbx_c hx_pos.le (fun _ => rfl) (fun h => absurd h hloN_ne) hpow_ok
        have hdy1 : dyadicToReal (pb.1, D) = (pr.1 : ℝ) / (2 : ℝ) ^ D := by
          unfold dyadicToReal; rw [hhd.1]; push_cast; rfl
        rw [hdy1] at hpow_c
        exact List.Forall₂.cons (bMul_sound hhd.2 (bSub_sound hpow_c b1_sound hsub_ok) hm_ok)
          (ih fun b hb => hall b (by simp [hb]))
    exact aux htc hmem_ok
  exact bIsPos_sound hsum_pos (bListSum_sound hfa hsum_ok)

private noncomputable def evalG (D : Nat) (gReal : List (Nat × ℝ)) (qR x : ℝ) : ℝ :=
  (gReal.map fun pa => pa.2 * x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR)).sum

private lemma evalG_deriv_hasDerivAt (D : Nat) (gReal : List (Nat × ℝ)) (qR : ℝ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (evalG D gReal qR)
      ((gReal.map fun pa =>
        pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) * x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1)).sum) x := by
  unfold evalG
  induction gReal with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : HasDerivAt (fun t : ℝ => hd.2 * t ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR))
        (hd.2 * (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR) * x ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1)) x := by
      have h := (Real.hasDerivAt_rpow_const (p := ((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR) (Or.inl hx.ne')).const_mul hd.2
      exact h.congr_deriv (by ring)
    exact h1.add ih

private lemma evalG_le_of_deriv_pos {D q0Num : Nat} {gReal : List (Nat × ℝ)} {qR a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hpos : ∀ x : ℝ, a < x → x < b →
      0 < (gReal.map fun pa =>
        pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) *
          x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - ((q0Num : ℝ) / (2 : ℝ) ^ D))).sum) :
    evalG D gReal qR a ≤ evalG D gReal qR b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn (evalG D gReal qR) (Set.Icc a b) := fun x hx =>
      (evalG_deriv_hasDerivAt D gReal qR (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (evalG D gReal qR)
        ((gReal.map fun pa =>
          pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) * x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1)).sum) x :=
      fun x hx => evalG_deriv_hasDerivAt D gReal qR (lt_trans ha hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (evalG D gReal qR) _ hlt hcont hderiv
    have hξ_pos : 0 < ξ := lt_trans ha hξ.1
    have hfac_pos : 0 < ξ ^ (1 + qR - ((q0Num : ℝ) / (2 : ℝ) ^ D)) := Real.rpow_pos_of_pos hξ_pos _
    have hmul_eq : ξ ^ (1 + qR - ((q0Num : ℝ) / (2 : ℝ) ^ D)) *
        (gReal.map fun pa =>
          pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) * ξ ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1)).sum =
        (gReal.map fun pa =>
          pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) *
            ξ ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - ((q0Num : ℝ) / (2 : ℝ) ^ D))).sum := by
      have aux : ∀ (l : List (Nat × ℝ)),
          ξ ^ (1 + qR - ((q0Num : ℝ) / (2 : ℝ) ^ D)) *
            (l.map fun pa =>
              pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) * ξ ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1)).sum =
            (l.map fun pa =>
              pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) *
                ξ ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - ((q0Num : ℝ) / (2 : ℝ) ^ D))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, ih]
          congr 1
          have hexp : ξ ^ (1 + qR - ((q0Num : ℝ) / (2 : ℝ) ^ D)) *
              ξ ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1) =
              ξ ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - ((q0Num : ℝ) / (2 : ℝ) ^ D)) := by
            rw [← Real.rpow_add hξ_pos]
            congr 1; ring
          calc ξ ^ (1 + qR - ((q0Num : ℝ) / (2 : ℝ) ^ D)) *
                (hd.2 * (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR) * ξ ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1))
              = hd.2 * (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR) *
                  (ξ ^ (1 + qR - ((q0Num : ℝ) / (2 : ℝ) ^ D)) * ξ ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1)) := by ring
            _ = _ := by rw [hexp]
      exact aux gReal
    have hd_pos : 0 < (gReal.map fun pa =>
        pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) * ξ ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR - 1)).sum := by
      have hp := hpos ξ hξ.1 hξ.2
      rw [← hmul_eq] at hp
      exact (mul_pos_iff_of_pos_left hfac_pos).mp hp
    have hden : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hden.ne'] at hslope
    nlinarith

private lemma evalG_one_sub_eq {D : Nat} (gReal : List (Nat × ℝ)) (qR x : ℝ) :
    evalG D gReal qR 1 - evalG D gReal qR x =
      (gReal.map fun pa => pa.2 * (1 - x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR))).sum := by
  unfold evalG
  induction gReal with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Real.one_rpow, mul_one] at ih ⊢
    linarith

private lemma evalG_sub_one_eq {D : Nat} (gReal : List (Nat × ℝ)) (qR x : ℝ) :
    evalG D gReal qR x - evalG D gReal qR 1 =
      (gReal.map fun pa => pa.2 * (x ^ (((pa.1 : ℝ) / (2 : ℝ) ^ D) - qR) - 1)).sum := by
  unfold evalG
  induction gReal with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Real.one_rpow, mul_one] at ih ⊢
    linarith

private lemma spliceBelowChain_sound {D q0Num : Nat} {q : Nat × Nat}
    {gTerms gdTerms : List (Nat × Ball48)} {gReal gdReal : List (Nat × ℝ)}
    (hg_tc : TermsContains gTerms gReal) (hgd_tc : TermsContains gdTerms gdReal)
    (hgd_eq : gdReal = gReal.map fun pa => (pa.1, pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q)))
    (hmin : ∀ pa ∈ gdReal, q0Num ≤ pa.1) :
    ∀ (segs : List SpliceSeg) (cur : ℚ),
      0 ≤ cur → cur < 1 →
      spliceBelowChain_ok D q0Num q gTerms gdTerms cur segs = true →
      ∀ x : ℝ, (cur : ℝ) < x → x ≤ 1 →
        evalG D gReal (dyadicToReal q) x ≤ evalG D gReal (dyadicToReal q) 1 := by
  intro segs
  induction segs with
  | nil => intro cur _ _ hok; simp [spliceBelowChain_ok] at hok
  | cons seg rest ih =>
    intro cur hcur_nn hcur_lt1 hok x hx_gt hx_le1
    cases rest with
    | nil =>
      unfold spliceBelowChain_ok at hok
      have hp := (Bool.and_eq_true _ _).mp hok
      have hbds := of_decide_eq_true hp.1
      have hseg_hi1 : (seg.hi : ℝ) = 1 := by exact_mod_cast hbds.2.2
      have hx_pos : 0 < x := lt_of_le_of_lt (by exact_mod_cast hcur_nn) hx_gt
      have hx_lo : (seg.lo : ℝ) ≤ x := le_trans (by exact_mod_cast hbds.1) hx_gt.le
      cases hk : seg.kind with
      | direct => simp [hk] at hp
      | deriv =>
        have hd_ok : spliceDeriv_ok D q0Num gdTerms seg = true := by simpa [hk] using hp.2
        refine @evalG_le_of_deriv_pos D q0Num gReal (dyadicToReal q) x 1 hx_pos hx_le1 (fun y hy_lo hy_hi => ?_)
        have hy_gd := spliceDeriv_sound hgd_tc hmin hd_ok (lt_trans hx_pos hy_lo)
          (le_trans hx_lo hy_lo.le) (by rw [hseg_hi1]; exact hy_hi.le)
        simpa [hgd_eq, List.map_map, Function.comp_def] using hy_gd
    | cons seg2 rest2 =>
      unfold spliceBelowChain_ok at hok
      have hp2 := (Bool.and_eq_true _ _).mp hok
      have hp1 := (Bool.and_eq_true _ _).mp hp2.1
      have hbds := of_decide_eq_true hp1.1
      have hseg_hi_nn : 0 ≤ seg.hi := le_trans hcur_nn hbds.2.1.le
      have hseg_hi_pos : (0 : ℝ) < (seg.hi : ℝ) := by
        exact_mod_cast lt_of_le_of_lt hcur_nn hbds.2.1
      have h_ih := ih seg.hi hseg_hi_nn hbds.2.2 hp2.2
      by_cases hx_gt_hi : (seg.hi : ℝ) < x
      · exact h_ih x hx_gt_hi hx_le1
      · have hx_le_hi : x ≤ (seg.hi : ℝ) := le_of_not_gt hx_gt_hi
        have hx_pos : 0 < x := lt_of_le_of_lt (by exact_mod_cast hcur_nn) hx_gt
        have hx_lo : (seg.lo : ℝ) ≤ x := le_trans (by exact_mod_cast hbds.1) hx_gt.le
        have h_at_hi : evalG D gReal (dyadicToReal q) (seg.hi : ℝ) ≤
            evalG D gReal (dyadicToReal q) 1 := by
          have hcont : ContinuousAt (evalG D gReal (dyadicToReal q)) (seg.hi : ℝ) :=
            (evalG_deriv_hasDerivAt D gReal (dyadicToReal q) hseg_hi_pos).continuousAt
          have hlim : Filter.Tendsto (evalG D gReal (dyadicToReal q))
              (nhdsWithin (seg.hi : ℝ) (Set.Ioi (seg.hi : ℝ)))
              (nhds (evalG D gReal (dyadicToReal q) (seg.hi : ℝ))) := hcont.continuousWithinAt
          have hev : ∀ᶠ y in nhdsWithin (seg.hi : ℝ) (Set.Ioi (seg.hi : ℝ)),
              evalG D gReal (dyadicToReal q) y ≤ evalG D gReal (dyadicToReal q) 1 := by
            have hlt1 : (seg.hi : ℝ) < 1 := by exact_mod_cast hbds.2.2
            filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hlt1)] with y hy
            exact h_ih y hy.1 hy.2.le
          exact le_of_tendsto hlim hev
        cases hk : seg.kind with
        | direct =>
          have hdb_ok : spliceDirectBelow_ok D q gTerms seg = true := by simpa [hk] using hp1.2
          have hpos := spliceDirectBelow_sound hg_tc hdb_ok hx_lo hx_le_hi
          rw [← evalG_one_sub_eq] at hpos
          linarith
        | deriv =>
          have hd_ok : spliceDeriv_ok D q0Num gdTerms seg = true := by simpa [hk] using hp1.2
          have hle := @evalG_le_of_deriv_pos D q0Num gReal (dyadicToReal q) x (seg.hi : ℝ) hx_pos hx_le_hi (fun y hy_lo hy_hi => by
            have hy_gd := spliceDeriv_sound hgd_tc hmin hd_ok (lt_trans hx_pos hy_lo)
              (le_trans hx_lo hy_lo.le) hy_hi.le
            simpa [hgd_eq, List.map_map, Function.comp_def] using hy_gd)
          exact le_trans hle h_at_hi

private lemma spliceAboveChain_sound {D q0Num : Nat} {q : Nat × Nat}
    {gTerms gdTerms : List (Nat × Ball48)} {gReal gdReal : List (Nat × ℝ)}
    (hg_tc : TermsContains gTerms gReal) (hgd_tc : TermsContains gdTerms gdReal)
    (hgd_eq : gdReal = gReal.map fun pa => (pa.1, pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal q)))
    (hmin : ∀ pa ∈ gdReal, q0Num ≤ pa.1) :
    ∀ (segs : List SpliceSeg) (cur : ℚ),
      1 ≤ cur →
      evalG D gReal (dyadicToReal q) 1 ≤ evalG D gReal (dyadicToReal q) (cur : ℝ) →
      spliceAboveChain_ok D q0Num q gTerms gdTerms cur segs = true →
      ∀ x : ℝ, (cur : ℝ) ≤ x → x ≤ 2 →
        evalG D gReal (dyadicToReal q) 1 ≤ evalG D gReal (dyadicToReal q) x := by
  intro segs
  induction segs with
  | nil => intro cur _ _ hok; simp [spliceAboveChain_ok] at hok
  | cons seg rest ih =>
    intro cur hcur_ge1 hG_cur hok x hx_ge hx_le2
    have hcur_pos : (0 : ℝ) < (cur : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hcur_ge1
    have h_seg : ∀ y : ℝ, (cur : ℝ) ≤ y → y ≤ (seg.hi : ℝ) →
        seg.lo ≤ cur → cur < seg.hi →
        (match seg.kind with
        | .deriv => spliceDeriv_ok D q0Num gdTerms seg
        | .direct => spliceDirectAbove_ok D q gTerms seg) = true →
        evalG D gReal (dyadicToReal q) 1 ≤ evalG D gReal (dyadicToReal q) y := by
      intro y hy_lo hy_hi hlo_cur hcur_lt hseg_ok
      have hy_lo' : (seg.lo : ℝ) ≤ y := le_trans (by exact_mod_cast hlo_cur) hy_lo
      cases hk : seg.kind with
      | direct =>
        have hda_ok : spliceDirectAbove_ok D q gTerms seg = true := by simpa [hk] using hseg_ok
        have hpos := spliceDirectAbove_sound hg_tc hda_ok hy_lo' hy_hi
        rw [← evalG_sub_one_eq] at hpos
        linarith
      | deriv =>
        have hd_ok : spliceDeriv_ok D q0Num gdTerms seg = true := by simpa [hk] using hseg_ok
        have hle := @evalG_le_of_deriv_pos D q0Num gReal (dyadicToReal q) (cur : ℝ) y hcur_pos hy_lo (fun z hz_lo hz_hi => by
          have hz_gd := spliceDeriv_sound hgd_tc hmin hd_ok (lt_trans hcur_pos hz_lo)
            (le_trans (by exact_mod_cast hlo_cur) hz_lo.le) (le_trans hz_hi.le hy_hi)
          simpa [hgd_eq, List.map_map, Function.comp_def] using hz_gd)
        exact le_trans hG_cur hle
    cases rest with
    | nil =>
      unfold spliceAboveChain_ok at hok
      have hp := (Bool.and_eq_true _ _).mp hok
      have hbds := of_decide_eq_true hp.1
      have hx_hi : x ≤ (seg.hi : ℝ) := le_trans hx_le2 (by exact_mod_cast hbds.2.2)
      exact h_seg x hx_ge hx_hi hbds.1 hbds.2.1 hp.2
    | cons seg2 rest2 =>
      unfold spliceAboveChain_ok at hok
      have hp2 := (Bool.and_eq_true _ _).mp hok
      have hp1 := (Bool.and_eq_true _ _).mp hp2.1
      have hbds := of_decide_eq_true hp1.1
      by_cases hx_le_hi : x ≤ (seg.hi : ℝ)
      · exact h_seg x hx_ge hx_le_hi hbds.1 hbds.2 hp1.2
      · have hx_gt_hi : (seg.hi : ℝ) < x := lt_of_not_ge hx_le_hi
        have hseg_ge1 : 1 ≤ seg.hi := le_trans hcur_ge1 hbds.2.le
        have hG_hi := h_seg (seg.hi : ℝ) (by exact_mod_cast hbds.2.le) le_rfl
          hbds.1 hbds.2 hp1.2
        exact ih seg.hi hseg_ge1 hG_hi hp2.2 x hx_gt_hi.le hx_le2

theorem spliceSlab_sound (B : MidRhoBasis) (δ : ℚ) (s : SpliceSlab)
    (hband : B.rhoLoR < B.rhoHiR)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : spliceSlab_ok B δ s = true)
    {ρ : ℝ} (hρ_lo : (s.rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (s.rHi : ℝ)) :
    0 < (δ : ℝ) ∧ (δ : ℝ) ≤ 1 / 2 ∧
      1 / (2 - |ρ| ^ 2) ≤ (dyadicToReal s.q) ∧
      0 < evalUBasis B |ρ| (δ : ℝ) ∧
      (∀ c : ℝ, 0 ≤ c → c < (δ : ℝ) →
        evalUBasis B |ρ| c ≤ evalUBasis B |ρ| (δ : ℝ) * (c / (δ : ℝ)) ^ (dyadicToReal s.q)) ∧
      (∀ c : ℝ, (δ : ℝ) ≤ c → c ≤ 2 * (δ : ℝ) →
        evalUBasis B |ρ| (δ : ℝ) * (c / (δ : ℝ)) ^ (dyadicToReal s.q) ≤ evalUBasis B |ρ| c) := by
  unfold spliceSlab_ok at hok
  dsimp only at hok
  have hp_top := (Bool.and_eq_true _ _).mp hok
  have hbds := of_decide_eq_true hp_top.1
  have hd_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hbds.1
  have hd_le_half : (δ : ℝ) ≤ 1 / 2 := by
    have h : (δ : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hbds.2.1
    push_cast at h; exact h
  have hrLo_pos : (0 : ℝ) < (s.rLo : ℝ) := by exact_mod_cast hbds.2.2.1
  have hrHi_lt1 : (s.rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.2.2.1
  have hρ_abs_pos : 0 < |ρ| := lt_of_lt_of_le hrLo_pos hρ_lo
  have hρ_abs_lt1 : |ρ| < 1 := lt_of_le_of_lt hρ_hi hrHi_lt1
  have hρ_abs_le1 : |(|ρ|)| ≤ 1 := by rw [abs_abs]; exact hρ_abs_lt1.le
  have hρ_mem : (ratBoxOfQ s.rLo s.rHi).mem |ρ| := ratBoxOfQ_mem hρ_lo hρ_hi
  have hq_ge : 1 / (2 - |ρ| ^ 2) ≤ dyadicToReal s.q := by
    have hq_prod : (1 : ℝ) ≤ (dyadicToReal s.q) * (2 - (s.rHi : ℝ) ^ 2) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hbds.2.2.2.2.2.1
      rw [← dyadicToRat_cast]
      simpa using h
    have hq_nn : 0 ≤ dyadicToReal s.q := by
      rw [← dyadicToRat_cast]
      exact_mod_cast hbds.2.2.2.2.2.2.le
    have hsq_le : |ρ| ^ 2 ≤ (s.rHi : ℝ) ^ 2 := by nlinarith [hρ_abs_pos, hρ_hi]
    have hden_pos : 0 < 2 - |ρ| ^ 2 := by nlinarith [abs_nonneg ρ, hρ_abs_lt1]
    have hprod2 : 1 ≤ dyadicToReal s.q * (2 - |ρ| ^ 2) := by
      calc (1 : ℝ) ≤ dyadicToReal s.q * (2 - (s.rHi : ℝ) ^ 2) := hq_prod
        _ ≤ dyadicToReal s.q * (2 - |ρ| ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hq_nn
    exact (div_le_iff₀ hden_pos).mpr hprod2
  have hrest := hp_top.2
  cases hu_res : uScaledRBoxTerms B (ratBoxOfQ s.rLo s.rHi) with
  | none => simp [hu_res] at hrest
  | some val =>
    rcases val with ⟨D, q0Num, uTerms⟩
    simp only [hu_res] at hrest
    obtain ⟨p0, prest, _, _, _, _, _, heval_u, hmin_u, hu_tc⟩ :=
      uScaledRBoxTerms_sound B (ratBoxOfQ s.rLo s.rHi) hband hu_res hρ_mem hρ_abs_le1
    set rU := (uScaledRealTerms (p0 :: prest) B.mMax (B.thetaAt |ρ|)
      (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (B.thetaAt |ρ|) (hRho |ρ|))).2
    have h1 := (Bool.and_eq_true _ _).mp hrest
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    have h4 := (Bool.and_eq_true _ _).mp h3.1
    have h5 := (Bool.and_eq_true _ _).mp h4.1
    have h6 := (Bool.and_eq_true _ _).mp h5.1
    have h7 := (Bool.and_eq_true _ _).mp h6.1
    have hbδ_ok : (bOfRat δ.num δ.den).ok = true := h7.1
    have hbq_ok : (bOfRat (dyadicToRat s.q).num (dyadicToRat s.q).den).ok = true := h7.2
    have hq_lt_q0 : dyadicToRat s.q < (q0Num : ℚ) / (2 ^ D : ℚ) := of_decide_eq_true h6.2
    have hg_all_ok : (uTerms.map fun (kNum, bc) =>
        (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D))).all (·.2.ok) = true := h5.2
    have hgd_all_ok : ((uTerms.map fun (kNum, bc) =>
        (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D))).map fun (kNum, gc) =>
          (kNum, bMul gc (bSub (bOfRatQ ((kNum : ℚ) / (2 ^ D : ℚ)))
            (bOfRat (dyadicToRat s.q).num (dyadicToRat s.q).den)))).all (·.2.ok) = true := h4.2
    have hUδ_pos_b := h3.2
    have hbelow_ok := h2.2
    have habove_ok := h1.2
    have hbδ_c : (bOfRat δ.num δ.den).contains (δ : ℝ) := by
      have h := (bOfRat_sound δ.num δ.den hbδ_ok).2
      rwa [← Rat.cast_def] at h
    have hbq_c : (bOfRat (dyadicToRat s.q).num (dyadicToRat s.q).den).contains (dyadicToReal s.q) := by
      have h := (bOfRat_sound (dyadicToRat s.q).num (dyadicToRat s.q).den hbq_ok).2
      rwa [← Rat.cast_def, dyadicToRat_cast] at h
    let gReal : List (Nat × ℝ) :=
      rU.map fun pa => (pa.1, pa.2 * (δ : ℝ) ^ ((pa.1 : ℝ) / (2 : ℝ) ^ D))
    let gdReal : List (Nat × ℝ) :=
      gReal.map fun pa => (pa.1, pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal s.q))
    have hg_tc : TermsContains
        (uTerms.map fun (kNum, bc) => (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D)))
        gReal := by
      have aux : ∀ {bt : List (Nat × Ball48)} {rt : List (Nat × ℝ)},
          TermsContains bt rt →
          ((bt.map fun (kNum, bc) =>
            (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D))).all (·.2.ok) = true) →
          TermsContains
            (bt.map fun (kNum, bc) => (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D)))
            (rt.map fun pa => (pa.1, pa.2 * (δ : ℝ) ^ ((pa.1 : ℝ) / (2 : ℝ) ^ D))) := by
        intro bt rt htc' hall
        induction htc' with
        | nil => simp [TermsContains]
        | @cons pb pr btl rtl hhd _ ih =>
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
          have hpow_ok := (bMul_ok_imp hall.1).2
          have hpow_c := bPowDyadicFromRoots_sound pb.1 D hbδ_c hd_pos.le hpow_ok
          have hpow_c' : (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) pb.1 D).contains
              ((δ : ℝ) ^ ((pr.1 : ℝ) / (2 : ℝ) ^ D)) := by
            rwa [← hhd.1]
          exact List.Forall₂.cons ⟨hhd.1, bMul_sound hhd.2 hpow_c' hall.1⟩ (ih hall.2)
      exact aux hu_tc hg_all_ok
    have hgd_tc : TermsContains
        ((uTerms.map fun (kNum, bc) =>
          (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D))).map fun (kNum, gc) =>
            (kNum, bMul gc (bSub (bOfRatQ ((kNum : ℚ) / (2 ^ D : ℚ)))
              (bOfRat (dyadicToRat s.q).num (dyadicToRat s.q).den))))
        gdReal := by
      have aux : ∀ {bt : List (Nat × Ball48)} {rt : List (Nat × ℝ)},
          TermsContains bt rt →
          ((bt.map fun (kNum, gc) =>
            (kNum, bMul gc (bSub (bOfRatQ ((kNum : ℚ) / (2 ^ D : ℚ)))
              (bOfRat (dyadicToRat s.q).num (dyadicToRat s.q).den)))).all (·.2.ok) = true) →
          TermsContains
            (bt.map fun (kNum, gc) =>
              (kNum, bMul gc (bSub (bOfRatQ ((kNum : ℚ) / (2 ^ D : ℚ)))
                (bOfRat (dyadicToRat s.q).num (dyadicToRat s.q).den))))
            (rt.map fun pa => (pa.1, pa.2 * (((pa.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal s.q))) := by
        intro bt rt htc' hall
        induction htc' with
        | nil => simp [TermsContains]
        | @cons pb pr btl rtl hhd _ ih =>
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
          have hsub_ok := (bMul_ok_imp hall.1).2
          have hrat_ok := (bSub_ok_imp hsub_ok).1
          have hrat_c := bOfRatQ_sound hrat_ok
          have hrat_eq : (((pb.1 : ℚ) / (2 ^ D : ℚ) : ℚ) : ℝ) = (pr.1 : ℝ) / (2 : ℝ) ^ D := by
            push_cast; rw [hhd.1]
          rw [hrat_eq] at hrat_c
          exact List.Forall₂.cons ⟨hhd.1, bMul_sound hhd.2 (bSub_sound hrat_c hbq_c hsub_ok) hall.1⟩ (ih hall.2)
      exact aux hg_tc hgd_all_ok
    have hmin_gd : ∀ pa ∈ gdReal, q0Num ≤ pa.1 := by
      intro pa hpa
      dsimp [gdReal, gReal] at hpa
      simp only [List.mem_map] at hpa
      rcases hpa with ⟨_, ⟨pb, hpb, rfl⟩, rfl⟩
      exact hmin_u pb hpb
    have hG_one_eq : evalG D gReal (dyadicToReal s.q) 1 = evalUBasis B |ρ| (δ : ℝ) := by
      rw [heval_u (δ : ℝ) hd_pos]
      unfold evalG evalScaledTerms
      dsimp [gReal]
      simp only [List.map_map, Real.one_rpow, mul_one]
      rfl
    have hG_eq : ∀ x : ℝ, 0 < x →
        evalG D gReal (dyadicToReal s.q) x =
          evalUBasis B |ρ| ((δ : ℝ) * x) / x ^ (dyadicToReal s.q) := by
      intro x hx
      rw [heval_u ((δ : ℝ) * x) (mul_pos hd_pos hx)]
      unfold evalG evalScaledTerms
      dsimp [gReal]
      have hpow_pos : 0 < x ^ (dyadicToReal s.q) := Real.rpow_pos_of_pos hx _
      rw [eq_div_iff hpow_pos.ne']
      clear hpow_pos heval_u hmin_u hu_tc hg_tc hgd_tc
      induction rU with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, ih]
        congr 1
        have h1 : x ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal s.q) * x ^ (dyadicToReal s.q) =
            x ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) := by
          rw [← Real.rpow_add hx]
          congr 1; ring
        have h2 : ((δ : ℝ) * x) ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) =
            (δ : ℝ) ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) * x ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) :=
          Real.mul_rpow hd_pos.le hx.le
        calc hd.2 * (δ : ℝ) ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) *
              x ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal s.q) * x ^ (dyadicToReal s.q)
            = hd.2 * (δ : ℝ) ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) *
                (x ^ (((hd.1 : ℝ) / (2 : ℝ) ^ D) - dyadicToReal s.q) * x ^ (dyadicToReal s.q)) := by ring
          _ = hd.2 * ((δ : ℝ) ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) * x ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D)) := by rw [h1]; ring
          _ = hd.2 * ((δ : ℝ) * x) ^ ((hd.1 : ℝ) / (2 : ℝ) ^ D) := by rw [← h2]
    have hUδ_pos : 0 < evalUBasis B |ρ| (δ : ℝ) := by
      have hsum_ok : (bListSum ((uTerms.map fun (kNum, bc) =>
          (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D))).map Prod.snd)).ok = true := by
        unfold bIsPos at hUδ_pos_b
        exact ((Bool.and_eq_true _ _).mp hUδ_pos_b).1
      have hfa : List.Forall₂ Ball48.contains
          ((uTerms.map fun (kNum, bc) =>
            (kNum, bMul bc (bPowDyadicFromRoots (bPowDyadicRoots (bOfRat δ.num δ.den) D) (bOfRat δ.num δ.den) kNum D))).map Prod.snd)
          (gReal.map Prod.snd) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact hg_tc.imp (fun {_ _} h => h.2)
      have hpos := bIsPos_sound hUδ_pos_b (bListSum_sound hfa hsum_ok)
      have heq_sum : (gReal.map Prod.snd).sum = evalG D gReal (dyadicToReal s.q) 1 := by
        unfold evalG; simp [Real.one_rpow]
      rwa [heq_sum, hG_one_eq] at hpos
    have hq_pos : 0 < dyadicToReal s.q := by
      rw [← dyadicToRat_cast]
      exact_mod_cast hbds.2.2.2.2.2.2
    have hbel := spliceBelowChain_sound hg_tc hgd_tc rfl hmin_gd s.belowSegs 0 le_rfl (by norm_num) hbelow_ok
    have habv := spliceAboveChain_sound hg_tc hgd_tc rfl hmin_gd s.aboveSegs 1 le_rfl le_rfl habove_ok
    refine ⟨hd_pos, hd_le_half, hq_ge, hUδ_pos, ?_, ?_⟩
    · intro c hc0 hcd
      rcases hc0.eq_or_lt with rfl | hc_pos
      · rw [evalUBasis_zero B hq |ρ|, zero_div, Real.zero_rpow hq_pos.ne', mul_zero]
      · have hx_pos : 0 < c / (δ : ℝ) := div_pos hc_pos hd_pos
        have hx_le1 : c / (δ : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hcd.le
        have hG_le := hbel (c / (δ : ℝ)) (by simpa using hx_pos) hx_le1
        rw [hG_eq (c / (δ : ℝ)) hx_pos, hG_one_eq, mul_div_cancel₀ _ hd_pos.ne'] at hG_le
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mp hG_le
    · intro c hcd hc2d
      have hx_ge1 : 1 ≤ c / (δ : ℝ) := (one_le_div hd_pos).mpr hcd
      have hx_le2 : c / (δ : ℝ) ≤ 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
      have hx_pos : 0 < c / (δ : ℝ) := lt_of_lt_of_le zero_lt_one hx_ge1
      have hG_ge := habv (c / (δ : ℝ)) (by simpa using hx_ge1) (by simpa using hx_le2)
      rw [hG_eq (c / (δ : ℝ)) hx_pos, hG_one_eq, mul_div_cancel₀ _ hd_pos.ne'] at hG_ge
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mp hG_ge

theorem spliceSlabsChain_sound (B : MidRhoBasis) (δ rHi : ℚ) :
    ∀ (slabs : List SpliceSlab) (cur : ℚ),
      spliceSlabsChain_ok B δ rHi cur slabs = true →
      ∀ {ρ : ℝ}, (cur : ℝ) ≤ |ρ| → |ρ| ≤ (rHi : ℝ) →
      ∃ s ∈ slabs, spliceSlab_ok B δ s = true ∧ (s.rLo : ℝ) ≤ |ρ| ∧ |ρ| ≤ (s.rHi : ℝ) := by
  intro slabs
  induction slabs with
  | nil => intro cur hok; simp [spliceSlabsChain_ok] at hok
  | cons s rest ih =>
    intro cur hok ρ hρ_lo hρ_hi
    cases rest with
    | nil =>
      unfold spliceSlabsChain_ok at hok
      have hp := (Bool.and_eq_true _ _).mp hok
      have hbds := of_decide_eq_true hp.1
      refine ⟨s, by simp, hp.2, le_trans (by exact_mod_cast hbds.1) hρ_lo,
        le_trans hρ_hi (by exact_mod_cast hbds.2.2)⟩
    | cons s2 rest2 =>
      unfold spliceSlabsChain_ok at hok
      have hp2 := (Bool.and_eq_true _ _).mp hok
      have hp1 := (Bool.and_eq_true _ _).mp hp2.1
      have hbds := of_decide_eq_true hp1.1
      by_cases hle : |ρ| ≤ (s.rHi : ℝ)
      · exact ⟨s, by simp, hp1.2, le_trans (by exact_mod_cast hbds.1) hρ_lo, hle⟩
      · have hgt : (s.rHi : ℝ) < |ρ| := lt_of_not_ge hle
        obtain ⟨s', hs'_mem, hs'_ok, hs'_lo, hs'_hi⟩ := ih s.rHi hp2.2 hgt.le hρ_hi
        exact ⟨s', by simp [hs'_mem], hs'_ok, hs'_lo, hs'_hi⟩

end ComputableSplice

end MflConj39Splice
