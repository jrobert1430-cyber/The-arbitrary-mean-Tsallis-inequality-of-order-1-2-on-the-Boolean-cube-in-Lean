/-
  Milestone C6-Z2: Zone 2a & Zone 2b (`533/10000 ≤ c ≤ 29/64`) closure
  for Conjecture 3.9 on the extension slab `1/16 ≤ ρ ≤ 25/256`.

  - For `1/16 ≤ ρ ≤ 5/64`, delegates to `Conj39SmallRhoExt5_64_Z2.zone2_ext5_64_core`.
  - For `5/64 ≤ ρ ≤ 25/256`, uses the layered sixth-order closure:
    - `Conj39ThinTail.s1_gap_clipped` (exact 6th-order `1/32` coeff + `228/10^8` uniform tail, zero 8th moments)
    - `Conj39CubicLower.cubic_lower` (`k = 1/4` one-sided signed-cubic lower bound)
    - `Conj39CubicLower.transfer` (Bellman `W ≤ w₁ = ψ_alg(c)²` transfer)
    - `Conj39CubicLower.endpoint` (`ρ² ∈ [0, (25/256)²]` two-endpoint monotonicity)
    - `Conj39SmallRhoExt.rhs_deficit_quartic_slab_lb` (`(4101/32768) * √2 * ρ²` RHS bound)
    - `MflConj39SmallRhoExt25_256Cert.cert_zone2a_layered` & `cert_zone2b_layered`
-/

import Lib.Conj39SmallRhoExt
import Lib.Conj39CubicLower
import Lib.Conj39LayeredEntropy
import Lib.Conj39SmallRhoExt5_64_Z2
import Lib.Conj39SmallRhoExt25_256Cert

namespace Conj39SmallRhoExt25_256_Z2

open QStab SmallRhoV2HC SmallRhoV2FKN SmallRhoV2Bellman SmallRhoV2Zone2
  SmallRhoV2Moments Conj39SmallRhoExt Conj39ThinTail MflKernelCert MflRegimeCertSound Finset

/-! ## 1. Elementary Helpers & `Ball48` Soundness for `Conj39SmallRhoExt25_256Cert` -/

private lemma T_zeroOne_eq_half_signed {n : ℕ} (ρ : ℝ) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    T ρ g x = (1 + T ρ (fun y => 2 * g y - 1) x) / 2 := by
  have hfun : g = fun y => (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (2 * g y - 1) := by
    funext y; ring
  conv_lhs => rw [hfun, T_add, T_smul, T_smul, T_const]
  ring

private lemma T_zeroOne_bounds {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (x : Fin n → Bool) :
    0 ≤ T ρ g x ∧ T ρ g x ≤ 1 := by
  have hf : IsBoolean (fun y => 2 * g y - 1) := isBoolean_two_mul_sub_one hg
  have hfb : IsBounded (fun y => 2 * g y - 1) := fun y => by
    rcases hf y with h | h <;> simp [h]
  have hT := abs_le.mp (abs_T_le_one hρ hfb x)
  rw [T_zeroOne_eq_half_signed]
  exact ⟨by linarith, by linarith⟩

private lemma E_abs_le_E_abs_z2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) : |E g| ≤ E (fun x => |g x|) := by
  unfold E
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card ι)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma ext25_ballMax_eq : MflConj39SmallRhoExt25_256Cert.ballMax = Ball48.max := by
  funext a b
  rfl

private lemma ext25_psiAlgBall_sound {b : Ball48} {c : ℝ}
    (hc0 : 0 ≤ c) (hc12 : c ≤ 1 / 2) (hc : b.contains c)
    (hok : (MflConj39SmallRhoExt25_256Cert.psiAlgBall b).ok = true) :
    (MflConj39SmallRhoExt25_256Cert.psiAlgBall b).contains (psiAlg c) := by
  change (MflConj39SmallRhoV2Cert.psiAlgBall b).ok = true at hok
  exact psiAlgBall_sound hc0 hc12 hc hok

/-! ## 2. Ratio Bounds `w₁ / (c(1-c))` on Zone 2a & Zone 2b -/

private def predZone2Ratio (num : Int) (den : Int) (c : Ball48) : Bool :=
  let v := Ball48.mul c (Ball48.sub (Ball48.ofInt 1) c)
  let w1 := Ball48.sq (MflConj39SmallRhoExt25_256Cert.psiAlgBall c)
  (Ball48.sub (Ball48.mul (Ball48.ofInt den) v) (Ball48.mul (Ball48.ofInt num) w1)).isPos

private def treeZone2aRatio : SplitTree1D :=
  SplitTree1D.split 4033 20000
    (SplitTree1D.split 5099 40000
      (SplitTree1D.split 7231 80000 SplitTree1D.leaf SplitTree1D.leaf)
      (SplitTree1D.split 2633 16000 SplitTree1D.leaf SplitTree1D.leaf))
    (SplitTree1D.split 11033 40000
      (SplitTree1D.split 19099 80000
        (SplitTree1D.split 35231 160000 SplitTree1D.leaf SplitTree1D.leaf)
        (SplitTree1D.split 8233 32000 SplitTree1D.leaf SplitTree1D.leaf))
      (SplitTree1D.split 25033 80000
        (SplitTree1D.split 47099 160000
          (SplitTree1D.split 91231 320000 SplitTree1D.leaf SplitTree1D.leaf)
          (SplitTree1D.split 19433 64000 SplitTree1D.leaf SplitTree1D.leaf))
        (SplitTree1D.split 53033 160000
          (SplitTree1D.split 103099 320000
            (SplitTree1D.split 203231 640000 SplitTree1D.leaf SplitTree1D.leaf)
            (SplitTree1D.split 41833 128000 SplitTree1D.leaf SplitTree1D.leaf))
          (SplitTree1D.split 109033 320000
            (SplitTree1D.split 215099 640000 SplitTree1D.leaf SplitTree1D.leaf)
            (SplitTree1D.split 221033 640000
              (SplitTree1D.split 439099 1280000 SplitTree1D.leaf SplitTree1D.leaf)
              (SplitTree1D.split 445033 1280000 SplitTree1D.leaf SplitTree1D.leaf))))))

private def treeZone2bRatio : SplitTree1D :=
  SplitTree1D.split 257 640
    (SplitTree1D.split 481 1280
      (SplitTree1D.split 929 2560 SplitTree1D.leaf SplitTree1D.leaf)
      (SplitTree1D.split 199 512
        SplitTree1D.leaf
        (SplitTree1D.split 2023 5120 SplitTree1D.leaf SplitTree1D.leaf)))
    (SplitTree1D.split 547 1280
      (SplitTree1D.split 1061 2560
        (SplitTree1D.split 2089 5120 SplitTree1D.leaf SplitTree1D.leaf)
        (SplitTree1D.split 431 1024 SplitTree1D.leaf SplitTree1D.leaf))
      (SplitTree1D.split 1127 2560
        (SplitTree1D.split 2221 5120
          (SplitTree1D.split 4409 10240 SplitTree1D.leaf SplitTree1D.leaf)
          (SplitTree1D.split 895 2048 SplitTree1D.leaf SplitTree1D.leaf))
        (SplitTree1D.split 2287 5120
          (SplitTree1D.split 4541 10240
            SplitTree1D.leaf
            (SplitTree1D.split 1823 4096 SplitTree1D.leaf SplitTree1D.leaf))
          (SplitTree1D.split 4607 10240
            (SplitTree1D.split 9181 20480 SplitTree1D.leaf SplitTree1D.leaf)
            (SplitTree1D.split 9247 20480 SplitTree1D.leaf SplitTree1D.leaf)))))

private theorem cert_zone2a_ratio :
    verifySplitTree1D (predZone2Ratio 20 17) 533 10000 35 100 treeZone2aRatio = true := by
  decide +kernel

private theorem cert_zone2b_ratio :
    verifySplitTree1D (predZone2Ratio 25 24) 35 100 29 64 treeZone2bRatio = true := by
  decide +kernel

private lemma predZone2Ratio_sound {num den : Int} {bc : Ball48}
    (hpred : predZone2Ratio num den bc = true)
    {c' : ℝ} (hc' : bc.contains c') (hc'0 : 0 ≤ c') (hc'1 : c' ≤ 1 / 2) :
    (num : ℝ) * (psiAlg c') ^ 2 < (den : ℝ) * (c' * (1 - c')) := by
  unfold predZone2Ratio at hpred
  extract_lets vB w1B at hpred
  have hv : vB = Ball48.mul bc (Ball48.sub (Ball48.ofInt 1) bc) := rfl
  have hw1 : w1B = Ball48.sq (MflConj39SmallRhoExt25_256Cert.psiAlgBall bc) := rfl
  clear_value vB w1B
  have hsubOk := Ball48.ok_of_isPos hpred
  have hlOk := (Ball48.ok_of_sub hsubOk).1
  have hrOk := (Ball48.ok_of_sub hsubOk).2
  have hvOk := (Ball48.ok_of_mul hlOk).2
  have hw1Ok := (Ball48.ok_of_mul hrOk).2
  have hpsiOk := Ball48.ok_of_sq (hw1 ▸ hw1Ok)
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub (Ball48.ok_of_mul (hv ▸ hvOk)).2).1
  have comc := Ball48.sub_sound c1 hc' (Ball48.ok_of_mul (hv ▸ hvOk)).2
  have cv : vB.contains (c' * (1 - c')) := hv ▸ Ball48.mul_sound hc' comc (hv ▸ hvOk)
  have cpsi := ext25_psiAlgBall_sound hc'0 hc'1 hc' hpsiOk
  have cw1 : w1B.contains ((psiAlg c') ^ 2) := by
    rw [hw1]; simpa [pow_two] using Ball48.sq_sound cpsi (hw1 ▸ hw1Ok)
  have cl := Ball48.mul_sound (Ball48.ofInt_sound den (Ball48.ok_of_mul hlOk).1) cv hlOk
  have cr := Ball48.mul_sound (Ball48.ofInt_sound num (Ball48.ok_of_mul hrOk).1) cw1 hrOk
  exact sub_pos.mp (Ball48.isPos_sound hpred (Ball48.sub_sound cl cr hsubOk))

private lemma psiAlg_sq_ratio_2a {c : ℝ} (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 35 / 100) :
    20 * (psiAlg c) ^ 2 ≤ 17 * (c * (1 - c)) := by
  have htree := verifySplitTree1D_sound (predZone2Ratio 20 17)
    (fun c' => 533 / 10000 ≤ c' → c' ≤ 35 / 100 → (20 : ℝ) * (psiAlg c') ^ 2 < 17 * (c' * (1 - c')))
    (fun bc hpred c' hc' hc'0 hc'1 => by
      simpa using predZone2Ratio_sound hpred hc' (by linarith) (by linarith))
    533 10000 35 100 treeZone2aRatio cert_zone2a_ratio
  exact (htree c (by linarith) (by linarith) hc0 hc1).le

private lemma psiAlg_sq_ratio_2b {c : ℝ} (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 29 / 64) :
    25 * (psiAlg c) ^ 2 ≤ 24 * (c * (1 - c)) := by
  rcases le_total c (35 / 100) with h2a | h2b
  · have h := psiAlg_sq_ratio_2a hc0 h2a
    have hnn : 0 ≤ (psiAlg c) ^ 2 := sq_nonneg _
    have hv_nn : 0 ≤ c * (1 - c) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have htree := verifySplitTree1D_sound (predZone2Ratio 25 24)
      (fun c' => 35 / 100 ≤ c' → c' ≤ 29 / 64 → (25 : ℝ) * (psiAlg c') ^ 2 < 24 * (c' * (1 - c')))
      (fun bc hpred c' hc' hc'0 hc'1 => by
        simpa using predZone2Ratio_sound hpred hc' (by linarith) (by linarith))
      35 100 29 64 treeZone2bRatio cert_zone2b_ratio
    exact (htree c (by linarith) (by linarith) h2b hc1).le

/-! ## 3. Layered Moment Bounds (`5/64 ≤ ρ ≤ 25/256`) -/

private lemma E_Z_sq_le_bellman {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) :
    E (fun x => (T ρ g x - E g) ^ 2) ≤
      ρ ^ 2 * (W1 g + ρ ^ 2 * (E g * (1 - E g) - W1 g)) := by
  set Z : (Fin n → Bool) → ℝ := fun x => T ρ g x - E g
  have hZ_sq : E (fun x => Z x ^ 2) = ∑ S : Finset (Fin n), fc Z S ^ 2 := by
    have h := plancherel Z Z
    simpa [sq] using h
  have hfcZ : ∀ S : Finset (Fin n), fc Z S = if S = ∅ then 0 else ρ ^ S.card * fc g S := by
    intro S
    unfold fc
    have hfun : (fun x => Z x * chi S x) = fun x => T ρ g x * chi S x + (-E g) * (chi S x * chi ∅ x) := by
      funext x; dsimp [Z]; rw [chi_empty]; ring
    rw [hfun, E_add, E_smul]
    change fc (T ρ g) S + (-E g) * E (fun x => chi S x * chi ∅ x) = _
    rw [fc_T, E_chi_mul_chi]
    by_cases hS : S = ∅
    · subst hS
      simp only [ite_true, Finset.card_empty, pow_zero, one_mul]
      have hfc0 : fc g ∅ = E g := by unfold fc; simp [chi_empty]
      linarith
    · rw [if_neg hS, if_neg hS]; unfold fc; ring
  have hsplit : ∑ S : Finset (Fin n), fc Z S ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), fc Z S ^ 2 +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), fc Z S ^ 2 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1))
        (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)) := by
      rw [Finset.disjoint_filter]
      intro S _ h1 h2; omega
    have hunion : Finset.univ =
        insert ∅ (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) ∪
          Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · left; exact Finset.card_eq_zero.mp h0
      · right; omega
    have hnot : (∅ : Finset (Fin n)) ∉
        Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) ∪
        Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card) := by
      simp
    conv_lhs => rw [hunion, Finset.sum_insert hnot, Finset.sum_union hdisj]
    rw [hfcZ ∅, if_pos rfl, sq, mul_zero, zero_add]
  have h1_eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), fc Z S ^ 2 =
      ρ ^ 2 * W1 g := by
    have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
        fc Z S ^ 2 = ρ ^ 2 * fc g S ^ 2 := by
      intro S hS
      have hc1 : S.card = 1 := (Finset.mem_filter.mp hS).2
      have hne : S ≠ ∅ := by intro h; simp [h] at hc1
      rw [hfcZ S, if_neg hne, hc1, pow_one]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    unfold W1
    symm
    refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i j _ _ h; exact Finset.singleton_injective h
    · intro S hS
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
    · intro i _; rfl
  have h2_le : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), fc Z S ^ 2 ≤
      ρ ^ 4 * remEnergy g := by
    unfold remEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hc2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    have hne : S ≠ ∅ := by intro h; simp [h] at hc2
    rw [hfcZ S, if_neg hne, mul_pow]
    have hpow_le : (ρ ^ S.card) ^ 2 ≤ ρ ^ 4 := by
      rw [← pow_mul]
      have hrho2 : ρ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one ρ).mpr hρ
      calc ρ ^ (S.card * 2) = (ρ ^ 2) ^ S.card := by rw [← pow_mul, mul_comm]
        _ ≤ (ρ ^ 2) ^ 2 := pow_le_pow_of_le_one (sq_nonneg ρ) hrho2 hc2
        _ = ρ ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  rw [hZ_sq, hsplit, h1_eq]
  have hrem := remEnergy_of_isZeroOne hg
  calc ρ ^ 2 * W1 g + ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), fc Z S ^ 2
      ≤ ρ ^ 2 * W1 g + ρ ^ 4 * remEnergy g := add_le_add le_rfl h2_le
    _ = ρ ^ 2 * (W1 g + ρ ^ 2 * (E g * (1 - E g) - W1 g)) := by rw [hrem]; ring

private noncomputable def z2LayeredM4NoR4 (c r : ℝ) : ℝ :=
  let w1 := (psiAlg c) ^ 2
  let rem := zone2Rem c
  let l2 := Real.sqrt (Real.sqrt 3) * psiAlg c
  let r2L := 3 * r * Real.sqrt rem
  3 * w1 ^ 2 +
    4 * r ^ 2 * Real.sqrt (6 * w1 ^ 3 * rem) +
    6 * l2 ^ 2 * r2L ^ 2 +
    4 * l2 * r2L ^ 3 +
    r2L ^ 4

private noncomputable def z2LayeredB (high : Bool) (c r : ℝ) : ℝ :=
  (7 / 5 : ℝ) * psiAlg c + 5 * r * Real.sqrt (if high then c * (1 - c) else zone2Rem c)

private noncomputable def z2LayeredSigned (c r : ℝ) : ℝ :=
  let w1 := (psiAlg c) ^ 2
  let v := c * (1 - c)
  3 * r ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * w1) +
    9 * Real.sqrt (Real.sqrt 3) * r ^ 3 * psiAlg c * v +
    9 * r ^ 4 * v * Real.sqrt v

private noncomputable def z2LayeredRemainder (c : ℝ) : ℝ :=
  (933888 / 1953125 : ℝ) * c ^ 7 * (1 - c) ^ 7 * (Real.sqrt c + Real.sqrt (1 - c))

private noncomputable def z2LayeredLhs (high : Bool) (c r : ℝ) : ℝ :=
  let omc := 1 - c
  let sc := Real.sqrt c
  let s1c := Real.sqrt omc
  let DA2 := 160 * c ^ 6 * omc ^ 6 * (omc * s1c + c * sc)
  let w1 := (psiAlg c) ^ 2
  let v1R2 := w1 + r ^ 2 * zone2Rem c
  let m4R2 := r ^ 2 * z2LayeredM4NoR4 c r
  let b6 := (z2LayeredB high c r) ^ 6
  let m6HalfR2 := r ^ 4 * b6
  let m5HalfR2 := r ^ 2 * Real.sqrt (z2LayeredM4NoR4 c r) * Real.sqrt (r ^ 2 * b6)
  let Dt3 := 80 * c ^ 5 * omc ^ 5 * (omc ^ 2 * s1c - c ^ 2 * sc) * z2LayeredSigned c r
  let Dt4 := 50 * c ^ 4 * omc ^ 4 * (omc ^ 3 * s1c + c ^ 3 * sc) * m4R2
  let Dt5 := 35 * c ^ 3 * omc ^ 3 * (omc ^ 4 * s1c + c ^ 4 * sc) * m5HalfR2
  let Dt6 := 40 * c ^ 2 * omc ^ 2 * (omc ^ 5 * s1c + c ^ 5 * sc) * m6HalfR2
  DA2 * v1R2 + Dt3 + Dt4 + Dt5 + Dt6 + z2LayeredRemainder c

private lemma m4_W_mono_top {v W w1 r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 25 / 256)
    (hW0 : 0 ≤ W) (hWw1 : W ≤ w1) (hw1_v : 25 * w1 ≤ 24 * v) :
    let d := v - W
    let d1 := v - w1
    let m4Of := fun (a b : ℝ) =>
      let l2 := Real.sqrt (Real.sqrt 3) * Real.sqrt a
      let r2L := 3 * r * Real.sqrt b
      3 * a ^ 2 +
        4 * r ^ 2 * Real.sqrt (6 * a ^ 3 * b) +
        6 * l2 ^ 2 * r2L ^ 2 +
        4 * l2 * r2L ^ 3 +
        r2L ^ 4
    m4Of W d ≤ m4Of w1 d1 := by
  intro d d1 m4Of
  have hv_nn : 0 ≤ v := by linarith
  have hw1_nn : 0 ≤ w1 := le_trans hW0 hWw1
  have hw1_le_v : w1 ≤ v := by linarith
  have hd1_nn : 0 ≤ d1 := by dsimp [d1]; linarith
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith
  have hw1_le_24d1 : w1 ≤ 24 * d1 := by dsimp [d1]; linarith
  set δ : ℝ := w1 - W
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hWw1
  have hd_sub : d - d1 = δ := by dsimp [d, d1, δ]; ring
  have hsq3_lo : (173 / 100 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 ≤ (174 / 100 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq6_hi : Real.sqrt 6 ≤ (5 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqsq3_hi : Real.sqrt (Real.sqrt 3) ≤ (4 / 3 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    calc Real.sqrt 3 ≤ (174 / 100 : ℝ) := hsq3_hi
      _ ≤ (4 / 3 : ℝ) ^ 2 := by norm_num
  have hsq3_sq : Real.sqrt (Real.sqrt 3) ^ 2 = Real.sqrt 3 := Real.sq_sqrt (by positivity)
  -- Group Terms 1 + 3 + 5
  have ht135 :
      (3 * w1 ^ 2 + 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) ^ 2 * (3 * r * Real.sqrt d1) ^ 2 +
          (3 * r * Real.sqrt d1) ^ 4) -
      (3 * W ^ 2 + 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * r * Real.sqrt d) ^ 2 +
          (3 * r * Real.sqrt d) ^ 4) =
      δ * ((3 - 54 * Real.sqrt 3 * r ^ 2 + 81 * r ^ 4) * (w1 + W) +
        (54 * Real.sqrt 3 * r ^ 2 - 162 * r ^ 4) * v) := by
    have h1 : (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) ^ 2 = Real.sqrt 3 * w1 := by
      rw [mul_pow, hsq3_sq, Real.sq_sqrt hw1_nn]
    have h2 : (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 = Real.sqrt 3 * W := by
      rw [mul_pow, hsq3_sq, Real.sq_sqrt hW0]
    have h3 : (3 * r * Real.sqrt d1) ^ 2 = 9 * r ^ 2 * d1 := by
      rw [mul_pow, Real.sq_sqrt hd1_nn]; ring
    have h4 : (3 * r * Real.sqrt d) ^ 2 = 9 * r ^ 2 * d := by
      rw [mul_pow, Real.sq_sqrt hd_nn]; ring
    have h5 : (3 * r * Real.sqrt d1) ^ 4 = 81 * r ^ 4 * d1 ^ 2 := by
      rw [show (3 * r * Real.sqrt d1) ^ 4 = ((3 * r * Real.sqrt d1) ^ 2) ^ 2 by ring, h3]; ring
    have h6 : (3 * r * Real.sqrt d) ^ 4 = 81 * r ^ 4 * d ^ 2 := by
      rw [show (3 * r * Real.sqrt d) ^ 4 = ((3 * r * Real.sqrt d) ^ 2) ^ 2 by ring, h4]; ring
    rw [h1, h2, h3, h4, h5, h6]
    dsimp [d, d1, δ]
    ring
  have hr2_ub : r ^ 2 ≤ (25 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
  have hc1_lb : (21 / 10 : ℝ) ≤ 3 - 54 * Real.sqrt 3 * r ^ 2 + 81 * r ^ 4 := by
    have hmul : 54 * Real.sqrt 3 * r ^ 2 ≤ 54 * (174 / 100 : ℝ) * (25 / 256 : ℝ) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq3_hi (by norm_num)) hr2_ub (sq_nonneg r) (by norm_num)
    have h4_nn : 0 ≤ 81 * r ^ 4 := by positivity
    linarith
  have hc2_lb : 91 * r ^ 2 ≤ 54 * Real.sqrt 3 * r ^ 2 - 162 * r ^ 4 := by
    have hconst : (91 : ℝ) ≤ 54 * (173 / 100) - 162 * (25 / 256) ^ 2 := by norm_num
    have hcoeff : (91 : ℝ) ≤ 54 * Real.sqrt 3 - 162 * r ^ 2 := by
      have h1 : (173 / 100 : ℝ) ≤ Real.sqrt 3 := hsq3_lo
      nlinarith [hr2_ub]
    calc 91 * r ^ 2 ≤ (54 * Real.sqrt 3 - 162 * r ^ 2) * r ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r)
      _ = 54 * Real.sqrt 3 * r ^ 2 - 162 * r ^ 4 := by ring
  have ht135_lb : δ * ((21 / 10 : ℝ) * w1 + 91 * r ^ 2 * v) ≤
      (3 * w1 ^ 2 + 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) ^ 2 * (3 * r * Real.sqrt d1) ^ 2 +
          (3 * r * Real.sqrt d1) ^ 4) -
      (3 * W ^ 2 + 6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) ^ 2 * (3 * r * Real.sqrt d) ^ 2 +
          (3 * r * Real.sqrt d) ^ 4) := by
    rw [ht135]
    refine mul_le_mul_of_nonneg_left ?_ hδ_nn
    have hA : (21 / 10 : ℝ) * w1 ≤ (3 - 54 * Real.sqrt 3 * r ^ 2 + 81 * r ^ 4) * (w1 + W) :=
      mul_le_mul hc1_lb (by linarith) hw1_nn (by linarith [hc1_lb])
    have hB : 91 * r ^ 2 * v ≤ (54 * Real.sqrt 3 * r ^ 2 - 162 * r ^ 4) * v :=
      mul_le_mul_of_nonneg_right hc2_lb hv_nn
    linarith
  -- Term 2 loss
  have hsq_diff_mul : Real.sqrt w1 * (Real.sqrt d - Real.sqrt d1) ≤ 5 * δ := by
    by_cases hd1_0 : d1 = 0
    · have hw1_0 : w1 = 0 := by linarith
      rw [hw1_0, Real.sqrt_zero, zero_mul]
      positivity
    · have hd1_pos : 0 < d1 := lt_of_le_of_ne hd1_nn (Ne.symm hd1_0)
      have hsd1_pos : 0 < Real.sqrt d1 := Real.sqrt_pos.mpr hd1_pos
      have hsum_pos : 0 < Real.sqrt d + Real.sqrt d1 := by positivity
      have hmul_eq : (Real.sqrt d - Real.sqrt d1) * (Real.sqrt d + Real.sqrt d1) = δ := by
        rw [← hd_sub, show (Real.sqrt d - Real.sqrt d1) * (Real.sqrt d + Real.sqrt d1) =
          Real.sqrt d ^ 2 - Real.sqrt d1 ^ 2 by ring, Real.sq_sqrt hd_nn, Real.sq_sqrt hd1_nn]
      have hdiv : Real.sqrt d - Real.sqrt d1 = δ / (Real.sqrt d + Real.sqrt d1) :=
        eq_div_of_mul_eq hsum_pos.ne' hmul_eq
      have hle_d1 : Real.sqrt d - Real.sqrt d1 ≤ δ / Real.sqrt d1 := by
        rw [hdiv]
        exact div_le_div_of_nonneg_left hδ_nn hsd1_pos (by linarith [Real.sqrt_nonneg d])
      have hsw1_le : Real.sqrt w1 ≤ 5 * Real.sqrt d1 := by
        calc Real.sqrt w1 ≤ Real.sqrt (25 * d1) := Real.sqrt_le_sqrt (by linarith)
          _ = 5 * Real.sqrt d1 := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = (5 : ℝ) by norm_num]
      calc Real.sqrt w1 * (Real.sqrt d - Real.sqrt d1)
          ≤ Real.sqrt w1 * (δ / Real.sqrt d1) :=
            mul_le_mul_of_nonneg_left hle_d1 (Real.sqrt_nonneg _)
        _ ≤ (5 * Real.sqrt d1) * (δ / Real.sqrt d1) :=
            mul_le_mul_of_nonneg_right hsw1_le (div_nonneg hδ_nn hsd1_pos.le)
        _ = 5 * δ := by field_simp [hsd1_pos.ne']
  have ht2_loss : 4 * r ^ 2 * Real.sqrt (6 * W ^ 3 * d) - 4 * r ^ 2 * Real.sqrt (6 * w1 ^ 3 * d1) ≤
      50 * r ^ 2 * (δ * w1) := by
    have hW3 : W ^ 3 ≤ w1 ^ 3 := pow_le_pow_left₀ hW0 hWw1 3
    have hsq_le : Real.sqrt (6 * W ^ 3 * d) ≤ Real.sqrt (6 * w1 ^ 3 * d) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW3 (by norm_num)) hd_nn)
    have hdecomp : ∀ b, 0 ≤ b → Real.sqrt (6 * w1 ^ 3 * b) = Real.sqrt 6 * w1 * Real.sqrt w1 * Real.sqrt b := by
      intro b hb
      rw [show 6 * w1 ^ 3 * b = 6 * w1 ^ 2 * w1 * b by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hw1_nn]
    calc 4 * r ^ 2 * Real.sqrt (6 * W ^ 3 * d) - 4 * r ^ 2 * Real.sqrt (6 * w1 ^ 3 * d1)
        ≤ 4 * r ^ 2 * (Real.sqrt (6 * w1 ^ 3 * d) - Real.sqrt (6 * w1 ^ 3 * d1)) := by
          linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 4 * r ^ 2)]
      _ = 4 * r ^ 2 * Real.sqrt 6 * w1 * (Real.sqrt w1 * (Real.sqrt d - Real.sqrt d1)) := by
          rw [hdecomp d hd_nn, hdecomp d1 hd1_nn]; ring
      _ ≤ 4 * r ^ 2 * (5 / 2 : ℝ) * w1 * (5 * δ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq6_hi (by positivity)) hw1_nn)
            hsq_diff_mul (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))))
            (by positivity)
      _ = 50 * r ^ 2 * (δ * w1) := by ring
  -- Term 4 loss
  have hd_cube_diff : d * Real.sqrt d - d1 * Real.sqrt d1 ≤ 2 * δ * Real.sqrt v := by
    have hdiff_id : d * Real.sqrt d - d1 * Real.sqrt d1 =
        (Real.sqrt d - Real.sqrt d1) * (d + Real.sqrt d * Real.sqrt d1 + d1) := by
      have h1 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_nn
      have h2 : Real.sqrt d1 * Real.sqrt d1 = d1 := Real.mul_self_sqrt hd1_nn
      calc d * Real.sqrt d - d1 * Real.sqrt d1
          = (Real.sqrt d * Real.sqrt d) * Real.sqrt d - (Real.sqrt d1 * Real.sqrt d1) * Real.sqrt d1 := by
            rw [h1, h2]
        _ = (Real.sqrt d - Real.sqrt d1) * (Real.sqrt d * Real.sqrt d + Real.sqrt d * Real.sqrt d1 + Real.sqrt d1 * Real.sqrt d1) := by ring
        _ = (Real.sqrt d - Real.sqrt d1) * (d + Real.sqrt d * Real.sqrt d1 + d1) := by rw [h1, h2]
    have hsum_le : d + Real.sqrt d * Real.sqrt d1 + d1 ≤ (Real.sqrt d + Real.sqrt d1) ^ 2 := by
      have h1 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_nn
      have h2 : Real.sqrt d1 * Real.sqrt d1 = d1 := Real.mul_self_sqrt hd1_nn
      nlinarith [Real.sqrt_nonneg d, Real.sqrt_nonneg d1]
    have hsd_le : Real.sqrt d + Real.sqrt d1 ≤ 2 * Real.sqrt v := by
      have h1 : Real.sqrt d ≤ Real.sqrt v := Real.sqrt_le_sqrt (by dsimp [d]; linarith)
      have h2 : Real.sqrt d1 ≤ Real.sqrt v := Real.sqrt_le_sqrt (by dsimp [d1]; linarith)
      linarith
    have hsd_diff_nn : 0 ≤ Real.sqrt d - Real.sqrt d1 := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    calc d * Real.sqrt d - d1 * Real.sqrt d1
        = (Real.sqrt d - Real.sqrt d1) * (d + Real.sqrt d * Real.sqrt d1 + d1) := hdiff_id
      _ ≤ (Real.sqrt d - Real.sqrt d1) * (Real.sqrt d + Real.sqrt d1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le hsd_diff_nn
      _ = ((Real.sqrt d - Real.sqrt d1) * (Real.sqrt d + Real.sqrt d1)) * (Real.sqrt d + Real.sqrt d1) := by ring
      _ = δ * (Real.sqrt d + Real.sqrt d1) := by
          rw [show (Real.sqrt d - Real.sqrt d1) * (Real.sqrt d + Real.sqrt d1) =
            Real.sqrt d ^ 2 - Real.sqrt d1 ^ 2 by ring, Real.sq_sqrt hd_nn, Real.sq_sqrt hd1_nn, hd_sub]
      _ ≤ δ * (2 * Real.sqrt v) := mul_le_mul_of_nonneg_left hsd_le hδ_nn
      _ = 2 * δ * Real.sqrt v := by ring
  have ht4_loss : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * r * Real.sqrt d) ^ 3 -
      4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) * (3 * r * Real.sqrt d1) ^ 3 ≤
      288 * r ^ 3 * (δ * v) := by
    have hcube : ∀ b, 0 ≤ b → (3 * r * Real.sqrt b) ^ 3 = 27 * r ^ 3 * (b * Real.sqrt b) := by
      intro b hb
      rw [mul_pow, mul_pow, show Real.sqrt b ^ 3 = Real.sqrt b ^ 2 * Real.sqrt b by ring,
        Real.sq_sqrt hb]; ring
    have hsw : Real.sqrt W ≤ Real.sqrt w1 := Real.sqrt_le_sqrt hWw1
    have hterm_le : 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * r * Real.sqrt d) ^ 3 ≤
        4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) * (3 * r * Real.sqrt d) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsw (by positivity)) (by norm_num)
    have hswv : Real.sqrt w1 * Real.sqrt v ≤ v := by
      calc Real.sqrt w1 * Real.sqrt v ≤ Real.sqrt v * Real.sqrt v :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw1_le_v) (Real.sqrt_nonneg _)
        _ = v := Real.mul_self_sqrt hv_nn
    calc 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt W) * (3 * r * Real.sqrt d) ^ 3 -
          4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) * (3 * r * Real.sqrt d1) ^ 3
        ≤ 4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) * (3 * r * Real.sqrt d) ^ 3 -
          4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) * (3 * r * Real.sqrt d1) ^ 3 := by linarith
      _ = 108 * Real.sqrt (Real.sqrt 3) * r ^ 3 * Real.sqrt w1 * (d * Real.sqrt d - d1 * Real.sqrt d1) := by
          rw [hcube d hd_nn, hcube d1 hd1_nn]; ring
      _ ≤ 108 * (4 / 3 : ℝ) * r ^ 3 * Real.sqrt w1 * (2 * δ * Real.sqrt v) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqsq3_hi (by norm_num)) (by positivity)) (Real.sqrt_nonneg _))
            hd_cube_diff (sub_nonneg.mpr (mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
              (Real.sqrt_nonneg _) hd_nn)) (by positivity)
      _ = 288 * r ^ 3 * δ * (Real.sqrt w1 * Real.sqrt v) := by ring
      _ ≤ 288 * r ^ 3 * δ * v := mul_le_mul_of_nonneg_left hswv (by positivity)
      _ = 288 * r ^ 3 * (δ * v) := by ring
  -- Combine all 5 terms
  have hcomb1 : 50 * r ^ 2 * (δ * w1) ≤ (21 / 10 : ℝ) * (δ * w1) := by
    have hcoeff : 50 * r ^ 2 ≤ (21 / 10 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hδ_nn hw1_nn)
  have hcomb2 : 288 * r ^ 3 * (δ * v) ≤ 91 * r ^ 2 * (δ * v) := by
    have hcoeff : 288 * r ^ 3 ≤ 91 * r ^ 2 := by
      rw [show 288 * r ^ 3 = (288 * r) * r ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
    exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hδ_nn hv_nn)
  have hgain : 50 * r ^ 2 * (δ * w1) + 288 * r ^ 3 * (δ * v) ≤
      δ * ((21 / 10 : ℝ) * w1 + 91 * r ^ 2 * v) := by
    linarith [hcomb1, hcomb2]
  dsimp [m4Of]
  linarith [ht135_lb, ht2_loss, ht4_loss, hgain]

private lemma E_Z_pow4_le_ext25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 29 / 64) :
    E (fun x => (T ρ g x - E g) ^ 4) ≤ ρ ^ 4 * z2LayeredM4NoR4 (E g) (25 / 256) := by
  set c := E g
  set L1 : (Fin n → Bool) → ℝ := deg1Part g
  set R : (Fin n → Bool) → ℝ := T ρ (hiDegPart g)
  set W := W1 g
  set del := remEnergy g
  set ell2 := Real.sqrt (Real.sqrt 3) * Real.sqrt W
  set rk2 := 3 * ρ * Real.sqrt del
  have hdiff : ∀ x, T ρ g x - c = ρ * L1 x + R x := fun x => by
    have := T_decomp_fourier ρ g x
    dsimp [c, L1, R]; linarith only [this]
  have hexp : E (fun x => (T ρ g x - c) ^ 4) =
      ρ ^ 4 * E (fun x => L1 x ^ 4) +
        4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) +
        6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) +
        4 * ρ * E (fun x => L1 x * R x ^ 3) +
        E (fun x => R x ^ 4) := by
    have hfun : (fun x => (T ρ g x - c) ^ 4) =
        fun x => ρ ^ 4 * L1 x ^ 4 + 4 * ρ ^ 3 * (L1 x ^ 3 * R x) +
          6 * ρ ^ 2 * (L1 x ^ 2 * R x ^ 2) + 4 * ρ * (L1 x * R x ^ 3) + R x ^ 4 := by
      funext x; rw [hdiff x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul]
  have hrho3 : 3 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hW_nn : 0 ≤ W := W1_nonneg g
  have hdel_nn : 0 ≤ del := remEnergy_nonneg g
  have hL4 : E (fun x => |L1 x| ^ 4) ≤ ell2 ^ 4 := by
    have h4 := (E_deg1Part_pow4_le g).2.2
    have heq : (fun x => |L1 x| ^ 4) = fun x => L1 x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hell2 : ell2 ^ 4 = 3 * W ^ 2 := by
      dsimp [ell2]
      rw [mul_pow, show Real.sqrt (Real.sqrt 3) ^ 4 = (Real.sqrt (Real.sqrt 3) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
        show Real.sqrt W ^ 4 = (Real.sqrt W ^ 2) ^ 2 by ring, Real.sq_sqrt hW_nn]
    rw [heq, hell2]; exact h4
  have hR4 : E (fun x => |R x| ^ 4) ≤ (ρ * rk2) ^ 4 := by
    have h4 := E_T_hiDegPart_pow4_le hrho3 g
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hrk2 : (ρ * rk2) ^ 4 = (3 * ρ ^ 2) ^ 4 * del ^ 2 := by
      dsimp [rk2]
      rw [show ρ * (3 * ρ * Real.sqrt del) = (3 * ρ ^ 2) * Real.sqrt del by ring,
        mul_pow, show Real.sqrt del ^ 4 = (Real.sqrt del ^ 2) ^ 2 by ring,
        Real.sq_sqrt hdel_nn]
    rw [heq, hrk2]; exact h4
  have ⟨h22, _, h13⟩ := SmallRhoV2Cross.E_pow4_cross_le (fun x => abs_nonneg (L1 x)) (fun x => abs_nonneg (R x))
    (by positivity) (by positivity) hL4 hR4
  have hL2R2 : E (fun x => L1 x ^ 2 * R x ^ 2) ≤ ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by
    have heq : (fun x => L1 x ^ 2 * R x ^ 2) = fun x => |L1 x| ^ 2 * |R x| ^ 2 := by
      funext x; rw [sq_abs, sq_abs]
    rw [heq]
    calc E (fun x => |L1 x| ^ 2 * |R x| ^ 2) ≤ ell2 ^ 2 * (ρ * rk2) ^ 2 := h22
      _ = ρ ^ 2 * ell2 ^ 2 * rk2 ^ 2 := by ring
  have hL1R3 : |E (fun x => L1 x * R x ^ 3)| ≤ ρ ^ 3 * ell2 * rk2 ^ 3 := by
    calc |E (fun x => L1 x * R x ^ 3)|
        ≤ E (fun x => |L1 x * R x ^ 3|) := E_abs_le_E_abs_z2 _
      _ = E (fun x => |L1 x| * |R x| ^ 3) := by
          congr 1; funext x; rw [abs_mul, abs_pow]
      _ ≤ ell2 * (ρ * rk2) ^ 3 := h13
      _ = ρ ^ 3 * ell2 * rk2 ^ 3 := by ring
  have hL3R : |E (fun x => L1 x ^ 3 * R x)| ≤
      ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del) := by
    have h := SmallRhoV2Cross.E_deg1Part_cube_mul_T_hiDegPart_le ρ g
    rwa [abs_of_pos hρ0] at h
  have hR4_bound : E (fun x => R x ^ 4) ≤ ρ ^ 4 * rk2 ^ 4 := by
    have heq : (fun x => |R x| ^ 4) = fun x => R x ^ 4 := by
      funext x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← heq]
    linarith [hR4, show (ρ * rk2) ^ 4 = ρ ^ 4 * rk2 ^ 4 by ring]
  have hL4_all : E (fun x => L1 x ^ 4) ≤ 3 * W ^ 2 := (E_deg1Part_pow4_le g).2.2
  have hgen : E (fun x => (T ρ g x - c) ^ 4) ≤
      ρ ^ 4 * (3 * W ^ 2 +
        4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) +
        6 * ell2 ^ 2 * rk2 ^ 2 +
        4 * ell2 * rk2 ^ 3 +
        rk2 ^ 4) := by
    have hsq_rw : Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del =
        Real.sqrt (6 * W ^ 3 * del) := by
      rw [show 6 * W ^ 3 * del = 6 * W ^ 2 * W * del by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hW_nn]
    have h2_b : 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x) ≤
        4 * ρ ^ 6 * Real.sqrt (6 * W ^ 3 * del) := by
      have hle := le_trans (le_abs_self _) hL3R
      calc 4 * ρ ^ 3 * E (fun x => L1 x ^ 3 * R x)
          ≤ 4 * ρ ^ 3 * (ρ ^ 3 * (Real.sqrt 6 * W * Real.sqrt W * Real.sqrt del)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 4 * ρ ^ 6 * Real.sqrt (6 * W ^ 3 * del) := by rw [← hsq_rw]; ring
    have h4_b : 4 * ρ * E (fun x => L1 x * R x ^ 3) ≤ 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by
      have hle := le_trans (le_abs_self _) hL1R3
      calc 4 * ρ * E (fun x => L1 x * R x ^ 3)
          ≤ 4 * ρ * (ρ ^ 3 * ell2 * rk2 ^ 3) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 4 * ρ ^ 4 * ell2 * rk2 ^ 3 := by ring
    rw [hexp]
    linarith [hL4_all, h2_b, hL2R2, h4_b, hR4_bound,
      show ρ ^ 4 * E (fun x => L1 x ^ 4) ≤ ρ ^ 4 * (3 * W ^ 2) by
        exact mul_le_mul_of_nonneg_left hL4_all (by positivity),
      show 6 * ρ ^ 2 * E (fun x => L1 x ^ 2 * R x ^ 2) ≤ 6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 by
        nlinarith [sq_nonneg ρ],
      show ρ ^ 4 * (3 * W ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) +
          6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4) =
        ρ ^ 4 * (3 * W ^ 2) + 4 * ρ ^ 6 * Real.sqrt (6 * W ^ 3 * del) +
          6 * ρ ^ 4 * ell2 ^ 2 * rk2 ^ 2 + 4 * ρ ^ 4 * ell2 * rk2 ^ 3 + ρ ^ 4 * rk2 ^ 4 by ring]
  -- Monotonicity in `ρ ≤ 25/256`, then `m4_W_mono_top`
  set v := c * (1 - c)
  set w1 := (psiAlg c) ^ 2
  have hrem_eq : del = v - W := remEnergy_of_isZeroOne hg
  have hW_le : W ≤ w1 := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hw1_v : 25 * w1 ≤ 24 * v := psiAlg_sq_ratio_2b hc0 hc1
  have hrk2_mono : rk2 ≤ 3 * (25 / 256 : ℝ) * Real.sqrt del :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ1 (by norm_num)) (Real.sqrt_nonneg _)
  have hrho_mono : 3 * W ^ 2 + 4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) +
        6 * ell2 ^ 2 * rk2 ^ 2 + 4 * ell2 * rk2 ^ 3 + rk2 ^ 4 ≤
      3 * W ^ 2 + 4 * (25 / 256 : ℝ) ^ 2 * Real.sqrt (6 * W ^ 3 * del) +
        6 * ell2 ^ 2 * (3 * (25 / 256 : ℝ) * Real.sqrt del) ^ 2 +
        4 * ell2 * (3 * (25 / 256 : ℝ) * Real.sqrt del) ^ 3 +
        (3 * (25 / 256 : ℝ) * Real.sqrt del) ^ 4 := by
    have h1 : 4 * ρ ^ 2 * Real.sqrt (6 * W ^ 3 * del) ≤
        4 * (25 / 256 : ℝ) ^ 2 * Real.sqrt (6 * W ^ 3 * del) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρ1 2) (by norm_num))
        (Real.sqrt_nonneg _)
    have h2 : 6 * ell2 ^ 2 * rk2 ^ 2 ≤ 6 * ell2 ^ 2 * (3 * (25 / 256 : ℝ) * Real.sqrt del) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrk2_mono 2) (by positivity)
    have h3 : 4 * ell2 * rk2 ^ 3 ≤ 4 * ell2 * (3 * (25 / 256 : ℝ) * Real.sqrt del) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrk2_mono 3) (by positivity)
    have h4 : rk2 ^ 4 ≤ (3 * (25 / 256 : ℝ) * Real.sqrt del) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hrk2_mono 4
    linarith
  have hm4_top := m4_W_mono_top (r := 25 / 256) (by norm_num) le_rfl hW_nn hW_le hw1_v
  dsimp only at hm4_top
  rw [← hrem_eq] at hm4_top
  have hpsi_nn : 0 ≤ psiAlg c := psiAlg_nonneg (by linarith) (by linarith)
  have hrem_z : zone2Rem c = v - w1 := by
    unfold zone2Rem
    exact max_eq_right (sub_nonneg.mpr (psiAlg_sq_le (by linarith) (by linarith)))
  have htop_eq : 3 * w1 ^ 2 +
      4 * (25 / 256 : ℝ) ^ 2 * Real.sqrt (6 * w1 ^ 3 * (v - w1)) +
      6 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) ^ 2 * (3 * (25 / 256 : ℝ) * Real.sqrt (v - w1)) ^ 2 +
      4 * (Real.sqrt (Real.sqrt 3) * Real.sqrt w1) * (3 * (25 / 256 : ℝ) * Real.sqrt (v - w1)) ^ 3 +
      (3 * (25 / 256 : ℝ) * Real.sqrt (v - w1)) ^ 4 = z2LayeredM4NoR4 c (25 / 256) := by
    unfold z2LayeredM4NoR4
    rw [hrem_z, Real.sqrt_sq hpsi_nn]
  rw [htop_eq] at hm4_top
  exact le_trans hgen (mul_le_mul_of_nonneg_left (le_trans hrho_mono hm4_top) (by positivity))

private lemma E_negPart_deg1Part_pow6 {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    E (fun x => max (-deg1Part g x) 0 ^ 6) = (1 / 2 : ℝ) * E (fun x => deg1Part g x ^ 6) := by
  set L1 : (Fin n → Bool) → ℝ := deg1Part g
  have hsymm : E (fun x => max (-L1 x) 0 ^ 6) = E (fun x => max (L1 x) 0 ^ 6) := by
    have h1 := E_comp_not (fun x => max (-L1 x) 0 ^ 6)
    have h2 : (fun x : Fin n → Bool => max (-L1 (fun i => !x i)) 0 ^ 6) =
        fun x => max (L1 x) 0 ^ 6 := by
      funext x
      dsimp [L1]
      rw [deg1Part_comp_not]
      ring_nf
    rw [h2] at h1
    exact h1.symm
  have hsum : E (fun x => max (-L1 x) 0 ^ 6) + E (fun x => max (L1 x) 0 ^ 6) =
      E (fun x => L1 x ^ 6) := by
    rw [← E_add]
    congr 1; funext x
    rcases le_total (L1 x) 0 with hx | hx
    · rw [max_eq_left (by linarith), max_eq_right hx]; ring
    · rw [max_eq_right (by linarith), max_eq_left hx]; ring
  linarith

private lemma E_posPart_deg1Part_pow6 {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    E (fun x => max (deg1Part g x) 0 ^ 6) = (1 / 2 : ℝ) * E (fun x => deg1Part g x ^ 6) := by
  have h1 := E_comp_not (fun x => max (-deg1Part g x) 0 ^ 6)
  have h2 : (fun x : Fin n → Bool => max (-deg1Part g (fun i => !x i)) 0 ^ 6) =
      fun x => max (deg1Part g x) 0 ^ 6 := by
    funext x
    rw [deg1Part_comp_not]
    ring_nf
  rw [h2] at h1
  rw [h1, E_negPart_deg1Part_pow6]

private lemma half_moment_pow6_le_ext25_256 {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 29 / 64)
    (u : (Fin n → Bool) → ℝ) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_le : (∀ x, u x ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x|) ∨
      (∀ x, u x ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x|)) :
    let c := E g
    let high := decide (35 / 100 ≤ c)
    E (fun x => u x ^ 6) ≤ ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6 := by
  intro c high
  set V := c * (1 - c)
  set W := W1 g
  set del := remEnergy g
  have hrem : del = V - W := remEnergy_of_isZeroOne hg
  have hW_nn : 0 ≤ W := W1_nonneg g
  have hW_le : W ≤ (psiAlg c) ^ 2 := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hdel_nn : 0 ≤ del := remEnergy_nonneg g
  have hdel_le : del ≤ V := by rw [hrem]; linarith
  set R : (Fin n → Bool) → ℝ := fun x => |T ρ (hiDegPart g) x|
  have hrho5 : 5 * ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hR6 : E (fun x => R x ^ 6) ≤ (ρ * (5 * ρ * Real.sqrt del)) ^ 6 := by
    have h6 := E_T_hiDegPart_pow6_le hrho5 g
    have heq : (fun x => R x ^ 6) = fun x => T ρ (hiDegPart g) x ^ 6 := by
      funext x; dsimp [R]; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    have hrhs : (ρ * (5 * ρ * Real.sqrt del)) ^ 6 = (5 * ρ ^ 2) ^ 6 * del ^ 3 := by
      rw [show ρ * (5 * ρ * Real.sqrt del) = (5 * ρ ^ 2) * Real.sqrt del by ring,
        mul_pow, show Real.sqrt del ^ 6 = (Real.sqrt del ^ 2) ^ 3 by ring, Real.sq_sqrt hdel_nn]
    rw [heq, hrhs]; exact h6
  have hL6_all : E (fun x => deg1Part g x ^ 6) ≤ 15 * W ^ 3 := by
    have h6 := (E_deg1Part_pow6_le g).1
    have ha2_le_W : maxFc1 g ^ 2 ≤ W := by
      by_cases hn : 0 < n
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        obtain ⟨i₀, hi₀⟩ := exists_eq_maxFc1 g
        rw [show maxFc1 g ^ 2 = fc g {i₀} ^ 2 by rw [hi₀, sq_abs]]
        exact Finset.single_le_sum (f := fun j => fc g {j} ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i₀)
      · have hn0 : n = 0 := by omega
        subst hn0; simp [maxFc1, W, W1]
    have ha4_nn : 0 ≤ maxFc1 g ^ 4 := by positivity
    have h15 : 15 * W ^ 3 - 30 * W * maxFc1 g ^ 4 + 16 * maxFc1 g ^ 6 ≤ 15 * W ^ 3 := by
      have : 16 * maxFc1 g ^ 6 = 16 * maxFc1 g ^ 2 * maxFc1 g ^ 4 := by ring
      nlinarith
    exact le_trans h6 h15
  set MA := ρ * ((7 / 5 : ℝ) * Real.sqrt W)
  set MB := ρ * (5 * ρ * Real.sqrt del)
  have hL6_half : (1 / 2 : ℝ) * E (fun x => deg1Part g x ^ 6) ≤
      ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 := by
    have hW3 : W ^ 3 = Real.sqrt W ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hW_nn]
    have hcoeff : (15 / 2 : ℝ) ≤ (7 / 5 : ℝ) ^ 6 := by norm_num
    calc (1 / 2 : ℝ) * E (fun x => deg1Part g x ^ 6)
        ≤ (1 / 2 : ℝ) * (15 * W ^ 3) := mul_le_mul_of_nonneg_left hL6_all (by norm_num)
      _ = (15 / 2 : ℝ) * Real.sqrt W ^ 6 := by rw [hW3]; ring
      _ ≤ (7 / 5 : ℝ) ^ 6 * Real.sqrt W ^ 6 :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (Real.sqrt_nonneg _) 6)
      _ = ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 := by ring
  have hadd6 : ∀ (A : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ A x) →
      (∀ x, u x ≤ A x + R x) → E (fun x => A x ^ 6) ≤ MA ^ 6 →
      E (fun x => u x ^ 6) ≤ (MA + MB) ^ 6 := fun A hA huAR hEA =>
    SmallRhoV2Cross.E_add_pow6_le hu_nn huAR hA (fun x => abs_nonneg _) (by positivity) (by positivity) hEA hR6
  have hu_bound : E (fun x => u x ^ 6) ≤ (MA + MB) ^ 6 := by
    rcases hu_le with hneg | hpos
    · refine hadd6 (fun x => ρ * max (-deg1Part g x) 0) (fun x => by positivity) hneg ?_
      have hfun : (fun x => (ρ * max (-deg1Part g x) 0) ^ 6) =
          fun x => ρ ^ 6 * (max (-deg1Part g x) 0 ^ 6) := by funext x; ring
      rw [hfun, E_smul, E_negPart_deg1Part_pow6 g]
      calc ρ ^ 6 * ((1 / 2 : ℝ) * E (fun x => deg1Part g x ^ 6))
          ≤ ρ ^ 6 * ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 :=
            mul_le_mul_of_nonneg_left hL6_half (by positivity)
        _ = MA ^ 6 := by dsimp [MA]; ring
    · refine hadd6 (fun x => ρ * max (deg1Part g x) 0) (fun x => by positivity) hpos ?_
      have hfun : (fun x => (ρ * max (deg1Part g x) 0) ^ 6) =
          fun x => ρ ^ 6 * (max (deg1Part g x) 0 ^ 6) := by funext x; ring
      rw [hfun, E_smul, E_posPart_deg1Part_pow6 g]
      calc ρ ^ 6 * ((1 / 2 : ℝ) * E (fun x => deg1Part g x ^ 6))
          ≤ ρ ^ 6 * ((7 / 5 : ℝ) * Real.sqrt W) ^ 6 :=
            mul_le_mul_of_nonneg_left hL6_half (by positivity)
        _ = MA ^ 6 := by dsimp [MA]; ring
  have hpsi_nn : 0 ≤ psiAlg c := psiAlg_nonneg (by linarith) (by linarith)
  have hsqrtW_le : Real.sqrt W ≤ psiAlg c := by
    calc Real.sqrt W ≤ Real.sqrt ((psiAlg c) ^ 2) := Real.sqrt_le_sqrt hW_le
      _ = psiAlg c := Real.sqrt_sq hpsi_nn
  have hMAMB : MA + MB ≤ ρ * z2LayeredB high c (25 / 256) := by
    dsimp [MA, MB, z2LayeredB]
    have hmb : 5 * ρ * Real.sqrt del ≤ 5 * (25 / 256 : ℝ) * Real.sqrt del :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ1 (by norm_num)) (Real.sqrt_nonneg _)
    by_cases hhi : 35 / 100 ≤ c
    · have hhigh : high = true := decide_eq_true hhi
      rw [hhigh, if_pos rfl]
      have h1 : (7 / 5 : ℝ) * Real.sqrt W ≤ (7 / 5 : ℝ) * psiAlg c :=
        mul_le_mul_of_nonneg_left hsqrtW_le (by norm_num)
      have h2 : 5 * (25 / 256 : ℝ) * Real.sqrt del ≤ 5 * (25 / 256 : ℝ) * Real.sqrt V :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdel_le) (by positivity)
      nlinarith
    · have h2a : c ≤ 35 / 100 := by linarith
      have hlow : high = false := decide_eq_false hhi
      rw [hlow, if_neg Bool.false_ne_true]
      have hrem_z : zone2Rem c = V - (psiAlg c) ^ 2 := by
        unfold zone2Rem
        exact max_eq_right (sub_nonneg.mpr (psiAlg_sq_le (by linarith) (by linarith)))
      rw [hrem_z]
      set w1 := (psiAlg c) ^ 2
      set d1 := V - w1
      have hd1_nn : 0 ≤ d1 := sub_nonneg.mpr (psiAlg_sq_le (by linarith) (by linarith))
      have hratio : 20 * w1 ≤ 17 * V := psiAlg_sq_ratio_2a hc0 h2a
      have hw1_d1 : 3 * w1 ≤ 17 * d1 := by dsimp [d1]; linarith
      have hsum_pos : 0 < Real.sqrt del + Real.sqrt d1 := by
        have hv_pos : 0 < V := mul_pos (by linarith) (by linarith)
        have hd1_pos : 0 < d1 := by linarith
        positivity
      have hdiff_sqrt : Real.sqrt del - Real.sqrt d1 =
          ((psiAlg c - Real.sqrt W) * (psiAlg c + Real.sqrt W)) / (Real.sqrt del + Real.sqrt d1) := by
        have hsq : Real.sqrt del ^ 2 - Real.sqrt d1 ^ 2 = (psiAlg c - Real.sqrt W) * (psiAlg c + Real.sqrt W) := by
          rw [Real.sq_sqrt hdel_nn, Real.sq_sqrt hd1_nn, hrem]
          dsimp [d1, w1]
          rw [show V - W - (V - psiAlg c ^ 2) = psiAlg c ^ 2 - Real.sqrt W ^ 2 by rw [Real.sq_sqrt hW_nn]; ring]
          ring
        rw [← hsq, sq_sub_sq]
        field_simp [hsum_pos.ne']
      have hcoeff : 5 * (25 / 256 : ℝ) * (psiAlg c + Real.sqrt W) ≤
          (7 / 5 : ℝ) * (Real.sqrt del + Real.sqrt d1) := by
        have hL : 5 * (25 / 256 : ℝ) * (psiAlg c + Real.sqrt W) ≤ (125 / 128 : ℝ) * psiAlg c := by
          linarith [hsqrtW_le]
        have hd1_le_del : d1 ≤ del := by dsimp [d1]; linarith [hrem, hW_le]
        have hR : (14 / 5 : ℝ) * Real.sqrt d1 ≤ (7 / 5 : ℝ) * (Real.sqrt del + Real.sqrt d1) := by
          have hsq_le : Real.sqrt d1 ≤ Real.sqrt del := Real.sqrt_le_sqrt hd1_le_del
          linarith
        have hmid : (125 / 128 : ℝ) * psiAlg c ≤ (14 / 5 : ℝ) * Real.sqrt d1 := by
          apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
          rw [mul_pow, mul_pow, Real.sq_sqrt hd1_nn]
          change ((125 / 128 : ℝ) ^ 2) * w1 ≤ (14 / 5 : ℝ) ^ 2 * d1
          have hnum : ((125 / 128 : ℝ) ^ 2) * (17 / 3 : ℝ) ≤ (14 / 5 : ℝ) ^ 2 := by norm_num
          nlinarith [hw1_d1]
        exact le_trans hL (le_trans hmid hR)
      have hpsi_sub : 0 ≤ psiAlg c - Real.sqrt W := sub_nonneg.mpr hsqrtW_le
      have hmain : 5 * (25 / 256 : ℝ) * (Real.sqrt del - Real.sqrt d1) ≤
          (7 / 5 : ℝ) * (psiAlg c - Real.sqrt W) := by
        rw [hdiff_sqrt]
        have h1 : 5 * (25 / 256 : ℝ) * ((psiAlg c - Real.sqrt W) * (psiAlg c + Real.sqrt W)) ≤
            ((7 / 5 : ℝ) * (Real.sqrt del + Real.sqrt d1)) * (psiAlg c - Real.sqrt W) := by
          rw [show 5 * (25 / 256 : ℝ) * ((psiAlg c - Real.sqrt W) * (psiAlg c + Real.sqrt W)) =
              (5 * (25 / 256 : ℝ) * (psiAlg c + Real.sqrt W)) * (psiAlg c - Real.sqrt W) by ring]
          exact mul_le_mul_of_nonneg_right hcoeff hpsi_sub
        rw [← mul_div_assoc, div_le_iff₀ hsum_pos]
        linarith [h1]
      nlinarith
  have hpow6 : (MA + MB) ^ 6 ≤ (ρ * z2LayeredB high c (25 / 256)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) hMAMB 6
  calc E (fun x => u x ^ 6) ≤ (MA + MB) ^ 6 := hu_bound
    _ ≤ (ρ * z2LayeredB high c (25 / 256)) ^ 6 := hpow6
    _ = ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6 := by ring

private lemma Zn_le_decomp_z2 {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    max (-(T ρ g x - E g)) 0 ≤ ρ * max (-deg1Part g x) 0 + |T ρ (hiDegPart g) x| := by
  have hT := T_decomp_fourier ρ g x
  have h1 : -(T ρ g x - E g) = ρ * (-deg1Part g x) + (-T ρ (hiDegPart g) x) := by linarith
  rw [h1]
  refine max_le ?_ (by positivity)
  have ha : ρ * (-deg1Part g x) ≤ ρ * max (-deg1Part g x) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hρ
  have hb : -T ρ (hiDegPart g) x ≤ |T ρ (hiDegPart g) x| := neg_le_abs _
  linarith

private lemma Zp_le_decomp_z2 {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    max (T ρ g x - E g) 0 ≤ ρ * max (deg1Part g x) 0 + |T ρ (hiDegPart g) x| := by
  have hT := T_decomp_fourier ρ g x
  have h1 : T ρ g x - E g = ρ * deg1Part g x + T ρ (hiDegPart g) x := by linarith
  rw [h1]
  refine max_le ?_ (by positivity)
  have ha : ρ * deg1Part g x ≤ ρ * max (deg1Part g x) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hρ
  have hb : T ρ (hiDegPart g) x ≤ |T ρ (hiDegPart g) x| := le_abs_self _
  linarith

/-! ## 4. Layered Zone 2 Certificate Soundness (`533/10000 ≤ c ≤ 29/64`, `r = 25/256`) -/

private lemma predZone2LayeredCore_sound (high : Bool) {bc : Ball48}
    (hpred : MflConj39SmallRhoExt25_256Cert.predZone2LayeredCore high bc = true)
    {c' : ℝ} (hc' : bc.contains c') (hc'0 : 533 / 10000 ≤ c') (hc'1 : c' ≤ 29 / 64) :
    let omc := 1 - c'
    let sc := Real.sqrt c'
    let s1c := Real.sqrt omc
    let D := 1280 * c' ^ 7 * omc ^ 7 * sc * s1c
    let DA2 := 160 * c' ^ 6 * omc ^ 6 * (omc * s1c + c' * sc)
    let rhs := (4101 / 32768 : ℝ) * Real.sqrt 2 * D
    DA2 * (psiAlg c') ^ 2 + z2LayeredRemainder c' < rhs ∧
      z2LayeredLhs high c' (25 / 256) < rhs := by
  unfold MflConj39SmallRhoExt25_256Cert.predZone2LayeredCore at hpred
  extract_lets oneB omcB scB s1cB c2B c3B c4B c5B c6B c7B
    omc2B omc3B omc4B omc5B omc6B omc7B DB DA2B psiB w1B vB remDeltaB
    rB r2B r3B r4B v1R2B l2B r2LB w1SqB m4NoR4B m4R2B signedB
    bB b2B b6B m6HalfR2B m5HalfR2B
    Dt3B Dt4B Dt5B Dt6B tailB remainderB interceptB lhsB rhsB at hpred
  have hone : oneB = Ball48.ofInt 1 := rfl
  have homc : omcB = Ball48.sub oneB bc := rfl
  have hsc : scB = Ball48.sqrt bc := rfl
  have hs1c : s1cB = Ball48.sqrt omcB := rfl
  have hc2 : c2B = Ball48.sq bc := rfl
  have hc3 : c3B = Ball48.mul c2B bc := rfl
  have hc4 : c4B = Ball48.sq c2B := rfl
  have hc5 : c5B = Ball48.mul c4B bc := rfl
  have hc6 : c6B = Ball48.mul c4B c2B := rfl
  have hc7 : c7B = Ball48.mul c4B c3B := rfl
  have homc2 : omc2B = Ball48.sq omcB := rfl
  have homc3 : omc3B = Ball48.mul omc2B omcB := rfl
  have homc4 : omc4B = Ball48.sq omc2B := rfl
  have homc5 : omc5B = Ball48.mul omc4B omcB := rfl
  have homc6 : omc6B = Ball48.mul omc4B omc2B := rfl
  have homc7 : omc7B = Ball48.mul omc4B omc3B := rfl
  have hD : DB = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 1280) c7B) omc7B) scB) s1cB := rfl
  have hDA2 : DA2B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 160) c6B) omc6B)
    (Ball48.add (Ball48.mul omcB s1cB) (Ball48.mul bc scB)) := rfl
  have hpsi : psiB = MflConj39SmallRhoExt25_256Cert.psiAlgBall bc := rfl
  have hw1 : w1B = Ball48.sq psiB := rfl
  have hv : vB = Ball48.mul bc omcB := rfl
  have hremDelta : remDeltaB = MflConj39SmallRhoExt25_256Cert.ballMax (Ball48.ofInt 0) (Ball48.sub vB w1B) := rfl
  have hr : rB = Ball48.ofRat 25 256 := rfl
  have hr2 : r2B = Ball48.sq rB := rfl
  have hr3 : r3B = Ball48.mul r2B rB := rfl
  have hr4 : r4B = Ball48.sq r2B := rfl
  have hv1R2 : v1R2B = Ball48.add w1B (Ball48.mul r2B remDeltaB) := rfl
  have hl2 : l2B = Ball48.mul (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))) psiB := rfl
  have hr2L : r2LB = Ball48.mul (Ball48.mul (Ball48.ofInt 3) rB) (Ball48.sqrt remDeltaB) := rfl
  have hw1Sq : w1SqB = Ball48.sq w1B := rfl
  have hm4NoR4 : m4NoR4B = Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add (Ball48.mul (Ball48.ofInt 3) w1SqB)
                    (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2B)
                                (Ball48.sqrt (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.mul w1SqB w1B)) remDeltaB))))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq l2B)) (Ball48.sq r2LB)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) l2B) (Ball48.mul (Ball48.sq r2LB) r2LB)))
    (Ball48.sq (Ball48.sq r2LB)) := rfl
  have hm4R2 : m4R2B = Ball48.mul r2B m4NoR4B := rfl
  have hsigned : signedB = Ball48.add
    (Ball48.add
      (Ball48.mul (Ball48.mul (Ball48.ofInt 3) r2B)
        (Ball48.sub (Ball48.mul bc (Ball48.ofRat 1 16))
                    (Ball48.mul (Ball48.sub (Ball48.ofRat 1 2) bc) w1B)))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9)
        (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3)))) r3B) psiB) vB))
    (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) r4B) vB) (Ball48.sqrt vB)) := rfl
  have hb : bB = Ball48.add (Ball48.mul (Ball48.ofRat 7 5) psiB)
                            (Ball48.mul (Ball48.mul (Ball48.ofInt 5) rB) (Ball48.sqrt (if high then vB else remDeltaB))) := rfl
  have hb2 : b2B = Ball48.sq bB := rfl
  have hb6 : b6B = Ball48.mul (Ball48.sq b2B) b2B := rfl
  have hm6HalfR2 : m6HalfR2B = Ball48.mul r4B b6B := rfl
  have hm5HalfR2 : m5HalfR2B = Ball48.mul (Ball48.mul r2B (Ball48.sqrt m4NoR4B)) (Ball48.sqrt (Ball48.mul r2B b6B)) := rfl
  have hDt3 : Dt3B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 80) c5B) omc5B)
    (Ball48.sub (Ball48.mul omc2B s1cB) (Ball48.mul c2B scB))) signedB := rfl
  have hDt4 : Dt4B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 50) c4B) omc4B)
    (Ball48.add (Ball48.mul omc3B s1cB) (Ball48.mul c3B scB))) m4R2B := rfl
  have hDt5 : Dt5B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 35) c3B) omc3B)
    (Ball48.add (Ball48.mul omc4B s1cB) (Ball48.mul c4B scB))) m5HalfR2B := rfl
  have hDt6 : Dt6B = Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 40) c2B) omc2B)
    (Ball48.add (Ball48.mul omc5B s1cB) (Ball48.mul c5B scB))) m6HalfR2B := rfl
  have htail : tailB = Ball48.ofRat 933888 1953125 := rfl
  have hremainder : remainderB = Ball48.mul (Ball48.mul (Ball48.mul tailB c7B) omc7B) (Ball48.add scB s1cB) := rfl
  have hintercept : interceptB = Ball48.add (Ball48.mul DA2B w1B) remainderB := rfl
  have hlhs : lhsB = Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.mul DA2B v1R2B) Dt3B) Dt4B) Dt5B) Dt6B) remainderB := rfl
  have hrhs : rhsB = Ball48.mul (Ball48.mul (Ball48.ofRat 4101 32768) (Ball48.sqrt (Ball48.ofInt 2))) DB := rfl
  clear_value oneB omcB scB s1cB c2B c3B c4B c5B c6B c7B
    omc2B omc3B omc4B omc5B omc6B omc7B DB DA2B psiB w1B vB remDeltaB
    rB r2B r3B r4B v1R2B l2B r2LB w1SqB m4NoR4B m4R2B signedB
    bB b2B b6B m6HalfR2B m5HalfR2B
    Dt3B Dt4B Dt5B Dt6B tailB remainderB interceptB lhsB rhsB
  rw [Bool.and_eq_true] at hpred
  have hpred0 := hpred.1
  have hpred1 := hpred.2
  have hsub0Ok := Ball48.ok_of_isPos hpred0
  have hsub1Ok := Ball48.ok_of_isPos hpred1
  have hinterceptOk := (Ball48.ok_of_sub hsub0Ok).2
  have hinterceptOk' := hintercept ▸ hinterceptOk
  have hDA2w1Ok := (Ball48.ok_of_add hinterceptOk').1
  have hrhsOk := (Ball48.ok_of_sub hsub1Ok).1
  have hlhsOk := (Ball48.ok_of_sub hsub1Ok).2
  have hlhsOk' := hlhs ▸ hlhsOk
  have hlhs5Ok := (Ball48.ok_of_add hlhsOk').1
  have hremOk := (Ball48.ok_of_add hlhsOk').2
  have hlhs4Ok := (Ball48.ok_of_add hlhs5Ok).1
  have hDt6Ok := (Ball48.ok_of_add hlhs5Ok).2
  have hlhs3Ok := (Ball48.ok_of_add hlhs4Ok).1
  have hDt5Ok := (Ball48.ok_of_add hlhs4Ok).2
  have hlhs2Ok := (Ball48.ok_of_add hlhs3Ok).1
  have hDt4Ok := (Ball48.ok_of_add hlhs3Ok).2
  have hlhs1Ok := (Ball48.ok_of_add hlhs2Ok).1
  have hDt3Ok := (Ball48.ok_of_add hlhs2Ok).2
  have hDA2Ok := (Ball48.ok_of_mul hlhs1Ok).1
  have hv1R2Ok := (Ball48.ok_of_mul hlhs1Ok).2
  have hrhsOk' := hrhs ▸ hrhsOk
  have hrhs1Ok := (Ball48.ok_of_mul hrhsOk').1
  have hDOk := (Ball48.ok_of_mul hrhsOk').2
  have hsq2Ok := (Ball48.ok_of_mul hrhs1Ok).2
  have hDOk' := hD ▸ hDOk
  have hD_1 := (Ball48.ok_of_mul hDOk').1
  have hs1cOk := (Ball48.ok_of_mul hDOk').2
  have hD_2 := (Ball48.ok_of_mul hD_1).1
  have hscOk := (Ball48.ok_of_mul hD_1).2
  have hD_3 := (Ball48.ok_of_mul hD_2).1
  have homc7Ok := (Ball48.ok_of_mul hD_2).2
  have hc7Ok := (Ball48.ok_of_mul hD_3).2
  have hscOk' := hsc ▸ hscOk
  have hcOk := Ball48.ok_of_sqrt hscOk'
  have hs1cOk' := hs1c ▸ hs1cOk
  have homcOk := Ball48.ok_of_sqrt hs1cOk'
  have honeOk := (Ball48.ok_of_sub (homc ▸ homcOk)).1
  have hc7Ok' := hc7 ▸ hc7Ok
  have hc4Ok := (Ball48.ok_of_mul hc7Ok').1
  have hc3Ok := (Ball48.ok_of_mul hc7Ok').2
  have hc2Ok := Ball48.ok_of_sq (hc4 ▸ hc4Ok)
  have homc7Ok' := homc7 ▸ homc7Ok
  have homc4Ok := (Ball48.ok_of_mul homc7Ok').1
  have homc3Ok := (Ball48.ok_of_mul homc7Ok').2
  have homc2Ok := Ball48.ok_of_sq (homc4 ▸ homc4Ok)
  have hDt3Ok' := hDt3 ▸ hDt3Ok
  have hDt3FacOk := (Ball48.ok_of_mul hDt3Ok').1
  have hsignedOk := (Ball48.ok_of_mul hDt3Ok').2
  have hDt3_1 := (Ball48.ok_of_mul hDt3FacOk).1
  have hDt3DiffOk := (Ball48.ok_of_mul hDt3FacOk).2
  have hc5Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hDt3_1).1).2
  have homc5Ok := (Ball48.ok_of_mul hDt3_1).2
  have hDA2Ok' := hDA2 ▸ hDA2Ok
  have hc6Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1).2
  have homc6Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).2
  have hDA2SumOk := (Ball48.ok_of_mul hDA2Ok').2
  have hv1R2Ok' := hv1R2 ▸ hv1R2Ok
  have hw1Ok := (Ball48.ok_of_add hv1R2Ok').1
  have hr2remOk := (Ball48.ok_of_add hv1R2Ok').2
  have hpsiOk := Ball48.ok_of_sq (hw1 ▸ hw1Ok)
  have hr2Ok := (Ball48.ok_of_mul hr2remOk).1
  have hremDeltaOk := (Ball48.ok_of_mul hr2remOk).2
  have hrOk := Ball48.ok_of_sq (hr2 ▸ hr2Ok)
  have hremDeltaOk' : (Ball48.max (Ball48.ofInt 0) (Ball48.sub vB w1B)).ok = true := by
    rw [← ext25_ballMax_eq]; exact hremDelta ▸ hremDeltaOk
  have hvSubOk := (Ball48.ok_of_max hremDeltaOk').2
  have hvOk := (Ball48.ok_of_sub hvSubOk).1
  have hDt4Ok' := hDt4 ▸ hDt4Ok
  have hm4R2Ok := (Ball48.ok_of_mul hDt4Ok').2
  have hDt4SumOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hDt4Ok').1).2
  have hDt5Ok' := hDt5 ▸ hDt5Ok
  have hm5HalfR2Ok := (Ball48.ok_of_mul hDt5Ok').2
  have hDt5SumOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hDt5Ok').1).2
  have hDt6Ok' := hDt6 ▸ hDt6Ok
  have hm6HalfR2Ok := (Ball48.ok_of_mul hDt6Ok').2
  have hDt6SumOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hDt6Ok').1).2
  have hremOk' := hremainder ▸ hremOk
  have hrem_1 := (Ball48.ok_of_mul hremOk').1
  have hremSumOk := (Ball48.ok_of_mul hremOk').2
  have htailOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hrem_1).1).1
  have hm4NoR4Ok := (Ball48.ok_of_mul (hm4R2 ▸ hm4R2Ok)).2
  have hm4NoR4Ok' := hm4NoR4 ▸ hm4NoR4Ok
  have hm4t1234 := (Ball48.ok_of_add hm4NoR4Ok').1
  have hm4t5Ok := (Ball48.ok_of_add hm4NoR4Ok').2
  have hm4t123 := (Ball48.ok_of_add hm4t1234).1
  have hm4t4Ok := (Ball48.ok_of_add hm4t1234).2
  have hm4t12 := (Ball48.ok_of_add hm4t123).1
  have hm4t3Ok := (Ball48.ok_of_add hm4t123).2
  have hm4t1Ok := (Ball48.ok_of_add hm4t12).1
  have hm4t2Ok := (Ball48.ok_of_add hm4t12).2
  have hw1SqOk := (Ball48.ok_of_mul hm4t1Ok).2
  have hsqrt6Ok := (Ball48.ok_of_mul hm4t2Ok).2
  have hl2SqOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hm4t3Ok).1).2
  have hl2Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hm4t4Ok).1).2
  have hsqsq3Ok := (Ball48.ok_of_mul (hl2 ▸ hl2Ok)).1
  have hsq3Ok := Ball48.ok_of_sqrt hsqsq3Ok
  have hr2L2Ok := (Ball48.ok_of_mul hm4t3Ok).2
  have hr2LOk := Ball48.ok_of_sq hr2L2Ok
  have h3rOk := (Ball48.ok_of_mul (hr2L ▸ hr2LOk)).1
  have hsremOk := (Ball48.ok_of_mul (hr2L ▸ hr2LOk)).2
  have hsignedOk' := hsigned ▸ hsignedOk
  have hsig12Ok := (Ball48.ok_of_add hsignedOk').1
  have hsig3Ok := (Ball48.ok_of_add hsignedOk').2
  have hsig1Ok := (Ball48.ok_of_add hsig12Ok).1
  have hsig2Ok := (Ball48.ok_of_add hsig12Ok).2
  have hsig1SubOk := (Ball48.ok_of_mul hsig1Ok).2
  have hsig2_1 := (Ball48.ok_of_mul hsig2Ok).1
  have hr3Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hsig2_1).1).2
  have hr4Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hsig3Ok).1).1).2
  have hsvOk := (Ball48.ok_of_mul hsig3Ok).2
  have hm6HalfR2Ok' := hm6HalfR2 ▸ hm6HalfR2Ok
  have hb6Ok := (Ball48.ok_of_mul hm6HalfR2Ok').2
  have hb2Ok := (Ball48.ok_of_mul (hb6 ▸ hb6Ok)).2
  have hbOk := Ball48.ok_of_sq (hb2 ▸ hb2Ok)
  have hm5HalfR2Ok' := hm5HalfR2 ▸ hm5HalfR2Ok
  have hm5_1 := (Ball48.ok_of_mul hm5HalfR2Ok').1
  have hsqrtM4Ok := (Ball48.ok_of_mul hm5_1).2
  have hsqrtR2B6Ok := (Ball48.ok_of_mul hm5HalfR2Ok').2
  -- Soundness propagation
  have c1 : oneB.contains (1 : ℝ) := hone ▸ Ball48.ofInt_sound 1 (hone ▸ honeOk)
  have comc : omcB.contains (1 - c') := homc ▸ Ball48.sub_sound c1 hc' (homc ▸ homcOk)
  have csc : scB.contains (Real.sqrt c') := hsc ▸ (Ball48.sqrt_sound hc' hscOk').2
  have cs1c : s1cB.contains (Real.sqrt (1 - c')) := hs1c ▸ (Ball48.sqrt_sound comc hs1cOk').2
  have cc2 : c2B.contains (c' ^ 2) := by
    rw [hc2]; simpa [pow_two] using Ball48.sq_sound hc' (hc2 ▸ hc2Ok)
  have cc3 : c3B.contains (c' ^ 3) := by
    rw [hc3]; simpa [show c' ^ 2 * c' = c' ^ 3 by ring] using Ball48.mul_sound cc2 hc' (hc3 ▸ hc3Ok)
  have cc4 : c4B.contains (c' ^ 4) := by
    rw [hc4]; convert Ball48.sq_sound cc2 (hc4 ▸ hc4Ok) using 1; ring
  have cc5 : c5B.contains (c' ^ 5) := by
    rw [hc5]; simpa [show c' ^ 4 * c' = c' ^ 5 by ring] using Ball48.mul_sound cc4 hc' (hc5 ▸ hc5Ok)
  have cc6 : c6B.contains (c' ^ 6) := by
    rw [hc6]; simpa [show c' ^ 4 * c' ^ 2 = c' ^ 6 by ring] using Ball48.mul_sound cc4 cc2 (hc6 ▸ hc6Ok)
  have cc7 : c7B.contains (c' ^ 7) := by
    rw [hc7]; simpa [show c' ^ 4 * c' ^ 3 = c' ^ 7 by ring] using Ball48.mul_sound cc4 cc3 (hc7 ▸ hc7Ok)
  have comc2 : omc2B.contains ((1 - c') ^ 2) := by
    rw [homc2]; simpa [pow_two] using Ball48.sq_sound comc (homc2 ▸ homc2Ok)
  have comc3 : omc3B.contains ((1 - c') ^ 3) := by
    rw [homc3]; simpa [show (1 - c') ^ 2 * (1 - c') = (1 - c') ^ 3 by ring] using
      Ball48.mul_sound comc2 comc (homc3 ▸ homc3Ok)
  have comc4 : omc4B.contains ((1 - c') ^ 4) := by
    rw [homc4]; convert Ball48.sq_sound comc2 (homc4 ▸ homc4Ok) using 1; ring
  have comc5 : omc5B.contains ((1 - c') ^ 5) := by
    rw [homc5]; simpa [show (1 - c') ^ 4 * (1 - c') = (1 - c') ^ 5 by ring] using
      Ball48.mul_sound comc4 comc (homc5 ▸ homc5Ok)
  have comc6 : omc6B.contains ((1 - c') ^ 6) := by
    rw [homc6]; simpa [show (1 - c') ^ 4 * (1 - c') ^ 2 = (1 - c') ^ 6 by ring] using
      Ball48.mul_sound comc4 comc2 (homc6 ▸ homc6Ok)
  have comc7 : omc7B.contains ((1 - c') ^ 7) := by
    rw [homc7]; simpa [show (1 - c') ^ 4 * (1 - c') ^ 3 = (1 - c') ^ 7 by ring] using
      Ball48.mul_sound comc4 comc3 (homc7 ▸ homc7Ok)
  have cD : DB.contains (1280 * c' ^ 7 * (1 - c') ^ 7 * Real.sqrt c' * Real.sqrt (1 - c')) := hD ▸
    Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofInt_sound 1280 (Ball48.ok_of_mul hD_3).1) cc7 hD_3)
      comc7 hD_2) csc hD_1) cs1c hDOk'
  have cDA2 : DA2B.contains (160 * c' ^ 6 * (1 - c') ^ 6 * ((1 - c') * Real.sqrt (1 - c') + c' * Real.sqrt c')) :=
    hDA2 ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofInt_sound 160 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1).1)
      cc6 (Ball48.ok_of_mul (Ball48.ok_of_mul hDA2Ok').1).1) comc6 (Ball48.ok_of_mul hDA2Ok').1)
      (Ball48.add_sound (Ball48.mul_sound comc cs1c (Ball48.ok_of_add hDA2SumOk).1)
        (Ball48.mul_sound hc' csc (Ball48.ok_of_add hDA2SumOk).2) hDA2SumOk) hDA2Ok'
  have cpsi : psiB.contains (psiAlg c') :=
    hpsi ▸ ext25_psiAlgBall_sound (by linarith) (by linarith) hc' (hpsi ▸ hpsiOk)
  have cw1 : w1B.contains ((psiAlg c') ^ 2) := by
    rw [hw1]; simpa [pow_two] using Ball48.sq_sound cpsi (hw1 ▸ hw1Ok)
  have cv : vB.contains (c' * (1 - c')) := hv ▸ Ball48.mul_sound hc' comc (hv ▸ hvOk)
  have cremDelta : remDeltaB.contains (zone2Rem c') := by
    rw [hremDelta, ext25_ballMax_eq]
    have h0 := Ball48.ofInt_sound 0 (Ball48.ok_of_max hremDeltaOk').1
    have hsub := Ball48.sub_sound cv cw1 hvSubOk
    have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
    have hO : (0 : ℝ) ≤ (O48 : ℝ) := by norm_num [O48]
    have hsc1 : (0 : ℝ) ≤ (0 : ℝ) * (S48 : ℝ) + (O48 : ℝ) := by positivity
    have hsc2 : 0 ≤ (c' * (1 - c') - (psiAlg c') ^ 2) * (S48 : ℝ) + (O48 : ℝ) := by
      have hnn : 0 ≤ c' * (1 - c') - (psiAlg c') ^ 2 :=
        sub_nonneg.mpr (psiAlg_sq_le (by linarith) (by linarith))
      positivity
    exact smallRho_ballMax_sound h0 hsub (Or.inr hsc1) (Or.inr hsc2) hremDeltaOk'
  have cr : rB.contains ((25 : ℝ) / 256) := by
    rw [hr]; simpa using (Ball48.ofRat_sound 25 256 (hr ▸ hrOk)).2
  have cr2 : r2B.contains (((25 : ℝ) / 256) ^ 2) := by
    rw [hr2]; simpa [pow_two] using Ball48.sq_sound cr (hr2 ▸ hr2Ok)
  have cr3 : r3B.contains (((25 : ℝ) / 256) ^ 3) := by
    rw [hr3]; convert Ball48.mul_sound cr2 cr (hr3 ▸ hr3Ok) using 1; ring
  have cr4 : r4B.contains (((25 : ℝ) / 256) ^ 4) := by
    rw [hr4]; convert Ball48.sq_sound cr2 (hr4 ▸ hr4Ok) using 1; ring
  have cv1R2 : v1R2B.contains ((psiAlg c') ^ 2 + ((25 : ℝ) / 256) ^ 2 * zone2Rem c') :=
    hv1R2 ▸ Ball48.add_sound cw1 (Ball48.mul_sound cr2 cremDelta hr2remOk) hv1R2Ok'
  have csqsq3 : (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))).contains (Real.sqrt (Real.sqrt 3)) :=
    (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_sqrt hsq3Ok)) hsq3Ok).2 hsqsq3Ok).2
  have cl2 : l2B.contains (Real.sqrt (Real.sqrt 3) * psiAlg c') :=
    hl2 ▸ Ball48.mul_sound csqsq3 cpsi (hl2 ▸ hl2Ok)
  have csv : (Ball48.sqrt vB).contains (Real.sqrt (c' * (1 - c'))) :=
    (Ball48.sqrt_sound cv hsvOk).2
  have csrem : (Ball48.sqrt remDeltaB).contains (Real.sqrt (zone2Rem c')) :=
    (Ball48.sqrt_sound cremDelta hsremOk).2
  have cr2L : r2LB.contains (3 * ((25 : ℝ) / 256) * Real.sqrt (zone2Rem c')) :=
    hr2L ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul h3rOk).1) cr h3rOk)
      csrem (hr2L ▸ hr2LOk)
  have cw1Sq : w1SqB.contains (((psiAlg c') ^ 2) ^ 2) := by
    rw [hw1Sq]; simpa [pow_two] using Ball48.sq_sound cw1 (hw1Sq ▸ hw1SqOk)
  have cm4NoR4 : m4NoR4B.contains (z2LayeredM4NoR4 c' (25 / 256)) := by
    rw [hm4NoR4]
    have ht1 := Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul hm4t1Ok).1) cw1Sq hm4t1Ok
    have ht2 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4t2Ok).1).1) cr2
        (Ball48.ok_of_mul hm4t2Ok).1)
      (Ball48.sqrt_sound (Ball48.mul_sound (Ball48.mul_sound
        (Ball48.ofInt_sound 6 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_sqrt hsqrt6Ok)).1).1)
        (Ball48.mul_sound cw1Sq cw1 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_sqrt hsqrt6Ok)).1).2)
        (Ball48.ok_of_mul (Ball48.ok_of_sqrt hsqrt6Ok)).1) cremDelta (Ball48.ok_of_sqrt hsqrt6Ok)) hsqrt6Ok).2
      hm4t2Ok
    have cl2Sq := Ball48.sq_sound cl2 hl2SqOk
    have cr2LSq := Ball48.sq_sound cr2L hr2L2Ok
    have ht3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 6 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4t3Ok).1).1)
      cl2Sq (Ball48.ok_of_mul hm4t3Ok).1) cr2LSq hm4t3Ok
    have cr2L3 := Ball48.mul_sound cr2LSq cr2L (Ball48.ok_of_mul hm4t4Ok).2
    have ht4 := Ball48.mul_sound (Ball48.mul_sound (Ball48.ofInt_sound 4 (Ball48.ok_of_mul (Ball48.ok_of_mul hm4t4Ok).1).1)
      cl2 (Ball48.ok_of_mul hm4t4Ok).1) cr2L3 hm4t4Ok
    have ht5 := Ball48.sq_sound cr2LSq hm4t5Ok
    have hadd := Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound ht1 ht2 hm4t12)
      ht3 hm4t123) ht4 hm4t1234) ht5 hm4NoR4Ok'
    convert hadd using 1
    unfold z2LayeredM4NoR4
    ring_nf
  have cm4R2 : m4R2B.contains (((25 : ℝ) / 256) ^ 2 * z2LayeredM4NoR4 c' (25 / 256)) :=
    hm4R2 ▸ Ball48.mul_sound cr2 cm4NoR4 (hm4R2 ▸ hm4R2Ok)
  have csigned : signedB.contains (z2LayeredSigned c' (25 / 256)) := by
    rw [hsigned]
    have h1_16 := (Ball48.ofRat_sound 1 16 (Ball48.ok_of_mul (Ball48.ok_of_sub hsig1SubOk).1).2).2
    have h1_2 := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_sub (Ball48.ok_of_mul (Ball48.ok_of_sub hsig1SubOk).2).1).1).2
    have hsub := Ball48.sub_sound (Ball48.mul_sound hc' h1_16 (Ball48.ok_of_sub hsig1SubOk).1)
      (Ball48.mul_sound (Ball48.sub_sound h1_2 hc' (Ball48.ok_of_mul (Ball48.ok_of_sub hsig1SubOk).2).1)
        cw1 (Ball48.ok_of_sub hsig1SubOk).2) hsig1SubOk
    have hs1 := Ball48.mul_sound
      (Ball48.mul_sound (Ball48.ofInt_sound 3 (Ball48.ok_of_mul (Ball48.ok_of_mul hsig1Ok).1).1) cr2
        (Ball48.ok_of_mul hsig1Ok).1) hsub hsig1Ok
    have hs2 := Ball48.mul_sound
      (Ball48.mul_sound
        (Ball48.mul_sound
          (Ball48.mul_sound (Ball48.ofInt_sound 9 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hsig2_1).1).1).1)
            csqsq3 (Ball48.ok_of_mul (Ball48.ok_of_mul hsig2_1).1).1)
          cr3 (Ball48.ok_of_mul hsig2_1).1)
        cpsi hsig2_1)
      cv hsig2Ok
    have hs3 := Ball48.mul_sound
      (Ball48.mul_sound
        (Ball48.mul_sound (Ball48.ofInt_sound 9 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hsig3Ok).1).1).1)
          cr4 (Ball48.ok_of_mul (Ball48.ok_of_mul hsig3Ok).1).1)
        cv (Ball48.ok_of_mul hsig3Ok).1)
      csv hsig3Ok
    have hadd := Ball48.add_sound (Ball48.add_sound hs1 hs2 hsig12Ok) hs3 hsignedOk'
    convert hadd using 1
    unfold z2LayeredSigned
    ring_nf
  have cb : bB.contains (z2LayeredB high c' (25 / 256)) := by
    rw [hb]
    have h75 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul (Ball48.ok_of_add (hb ▸ hbOk)).1).1).2
    have hm1 := Ball48.mul_sound h75 cpsi (Ball48.ok_of_add (hb ▸ hbOk)).1
    cases high
    · have csarg : (Ball48.sqrt remDeltaB).contains (Real.sqrt (zone2Rem c')) :=
        (Ball48.sqrt_sound cremDelta (Ball48.ok_of_mul (Ball48.ok_of_add (hb ▸ hbOk)).2).2).2
      have hm2 := Ball48.mul_sound
        (Ball48.mul_sound (Ball48.ofInt_sound 5 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_add (hb ▸ hbOk)).2).1).1)
          cr (Ball48.ok_of_mul (Ball48.ok_of_add (hb ▸ hbOk)).2).1)
        csarg (Ball48.ok_of_add (hb ▸ hbOk)).2
      have hadd := Ball48.add_sound hm1 hm2 (hb ▸ hbOk)
      convert hadd using 1
      · simp
      · unfold z2LayeredB; norm_num
    · have csarg : (Ball48.sqrt vB).contains (Real.sqrt (c' * (1 - c'))) :=
        (Ball48.sqrt_sound cv (Ball48.ok_of_mul (Ball48.ok_of_add (hb ▸ hbOk)).2).2).2
      have hm2 := Ball48.mul_sound
        (Ball48.mul_sound (Ball48.ofInt_sound 5 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_add (hb ▸ hbOk)).2).1).1)
          cr (Ball48.ok_of_mul (Ball48.ok_of_add (hb ▸ hbOk)).2).1)
        csarg (Ball48.ok_of_add (hb ▸ hbOk)).2
      have hadd := Ball48.add_sound hm1 hm2 (hb ▸ hbOk)
      convert hadd using 1
      · simp
      · unfold z2LayeredB; norm_num
  have cb2 : b2B.contains (z2LayeredB high c' (25 / 256) ^ 2) := by
    rw [hb2]; simpa [pow_two] using Ball48.sq_sound cb (hb2 ▸ hb2Ok)
  have cb6 : b6B.contains (z2LayeredB high c' (25 / 256) ^ 6) := by
    rw [hb6]
    have hb4 := Ball48.sq_sound cb2 (Ball48.ok_of_mul (hb6 ▸ hb6Ok)).1
    convert Ball48.mul_sound hb4 cb2 (hb6 ▸ hb6Ok) using 1
    ring
  have cm6HalfR2 : m6HalfR2B.contains (((25 : ℝ) / 256) ^ 4 * z2LayeredB high c' (25 / 256) ^ 6) :=
    hm6HalfR2 ▸ Ball48.mul_sound cr4 cb6 hm6HalfR2Ok'
  have cm5HalfR2 : m5HalfR2B.contains (((25 : ℝ) / 256) ^ 2 * Real.sqrt (z2LayeredM4NoR4 c' (25 / 256)) *
      Real.sqrt (((25 : ℝ) / 256) ^ 2 * z2LayeredB high c' (25 / 256) ^ 6)) :=
    hm5HalfR2 ▸ Ball48.mul_sound
      (Ball48.mul_sound cr2 (Ball48.sqrt_sound cm4NoR4 hsqrtM4Ok).2 hm5_1)
      (Ball48.sqrt_sound (Ball48.mul_sound cr2 cb6 (Ball48.ok_of_sqrt hsqrtR2B6Ok)) hsqrtR2B6Ok).2
      hm5HalfR2Ok'
  have cDt3 : Dt3B.contains (80 * c' ^ 5 * (1 - c') ^ 5 * ((1 - c') ^ 2 * Real.sqrt (1 - c') - c' ^ 2 * Real.sqrt c') *
      z2LayeredSigned c' (25 / 256)) :=
    hDt3 ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofInt_sound 80 (Ball48.ok_of_mul (Ball48.ok_of_mul hDt3_1).1).1)
      cc5 (Ball48.ok_of_mul hDt3_1).1) comc5 hDt3_1)
      (Ball48.sub_sound (Ball48.mul_sound comc2 cs1c (Ball48.ok_of_sub hDt3DiffOk).1)
        (Ball48.mul_sound cc2 csc (Ball48.ok_of_sub hDt3DiffOk).2) hDt3DiffOk) hDt3FacOk)
      csigned hDt3Ok'
  have cDt4 : Dt4B.contains (50 * c' ^ 4 * (1 - c') ^ 4 * ((1 - c') ^ 3 * Real.sqrt (1 - c') + c' ^ 3 * Real.sqrt c') *
      (((25 : ℝ) / 256) ^ 2 * z2LayeredM4NoR4 c' (25 / 256))) :=
    hDt4 ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofInt_sound 50 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt4Ok').1).1).1).1)
      cc4 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt4Ok').1).1).1)
      comc4 (Ball48.ok_of_mul (Ball48.ok_of_mul hDt4Ok').1).1)
      (Ball48.add_sound (Ball48.mul_sound comc3 cs1c (Ball48.ok_of_add hDt4SumOk).1)
        (Ball48.mul_sound cc3 csc (Ball48.ok_of_add hDt4SumOk).2) hDt4SumOk)
      (Ball48.ok_of_mul hDt4Ok').1) cm4R2 hDt4Ok'
  have cDt5 : Dt5B.contains (35 * c' ^ 3 * (1 - c') ^ 3 * ((1 - c') ^ 4 * Real.sqrt (1 - c') + c' ^ 4 * Real.sqrt c') *
      (((25 : ℝ) / 256) ^ 2 * Real.sqrt (z2LayeredM4NoR4 c' (25 / 256)) *
        Real.sqrt (((25 : ℝ) / 256) ^ 2 * z2LayeredB high c' (25 / 256) ^ 6))) :=
    hDt5 ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofInt_sound 35 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt5Ok').1).1).1).1)
      cc3 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt5Ok').1).1).1)
      comc3 (Ball48.ok_of_mul (Ball48.ok_of_mul hDt5Ok').1).1)
      (Ball48.add_sound (Ball48.mul_sound comc4 cs1c (Ball48.ok_of_add hDt5SumOk).1)
        (Ball48.mul_sound cc4 csc (Ball48.ok_of_add hDt5SumOk).2) hDt5SumOk)
      (Ball48.ok_of_mul hDt5Ok').1) cm5HalfR2 hDt5Ok'
  have cDt6 : Dt6B.contains (40 * c' ^ 2 * (1 - c') ^ 2 * ((1 - c') ^ 5 * Real.sqrt (1 - c') + c' ^ 5 * Real.sqrt c') *
      (((25 : ℝ) / 256) ^ 4 * z2LayeredB high c' (25 / 256) ^ 6)) :=
    hDt6 ▸ Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound
      (Ball48.ofInt_sound 40 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt6Ok').1).1).1).1)
      cc2 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hDt6Ok').1).1).1)
      comc2 (Ball48.ok_of_mul (Ball48.ok_of_mul hDt6Ok').1).1)
      (Ball48.add_sound (Ball48.mul_sound comc5 cs1c (Ball48.ok_of_add hDt6SumOk).1)
        (Ball48.mul_sound cc5 csc (Ball48.ok_of_add hDt6SumOk).2) hDt6SumOk)
      (Ball48.ok_of_mul hDt6Ok').1) cm6HalfR2 hDt6Ok'
  have ctail : tailB.contains ((933888 : ℝ) / 1953125) := by
    rw [htail]; simpa using (Ball48.ofRat_sound 933888 1953125 (htail ▸ htailOk)).2
  have crem : remainderB.contains (z2LayeredRemainder c') := by
    rw [hremainder]
    have hadd := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound ctail cc7
      (Ball48.ok_of_mul hrem_1).1) comc7 hrem_1) (Ball48.add_sound csc cs1c hremSumOk) hremOk'
    convert hadd using 1
    unfold z2LayeredRemainder
    ring
  have cintercept : interceptB.contains
      (160 * c' ^ 6 * (1 - c') ^ 6 * ((1 - c') * Real.sqrt (1 - c') + c' * Real.sqrt c') * (psiAlg c') ^ 2 +
        z2LayeredRemainder c') :=
    hintercept ▸ Ball48.add_sound (Ball48.mul_sound cDA2 cw1 hDA2w1Ok) crem hinterceptOk'
  have clhs : lhsB.contains (z2LayeredLhs high c' (25 / 256)) := by
    rw [hlhs]
    have hadd := Ball48.add_sound (Ball48.add_sound (Ball48.add_sound (Ball48.add_sound
      (Ball48.add_sound (Ball48.mul_sound cDA2 cv1R2 hlhs1Ok) cDt3 hlhs2Ok)
      cDt4 hlhs3Ok) cDt5 hlhs4Ok) cDt6 hlhs5Ok) crem hlhsOk'
    convert hadd using 1
    unfold z2LayeredLhs
    dsimp only
  have crhs : rhsB.contains ((4101 / 32768 : ℝ) * Real.sqrt 2 *
      (1280 * c' ^ 7 * (1 - c') ^ 7 * Real.sqrt c' * Real.sqrt (1 - c'))) := by
    rw [hrhs]
    have hq := (Ball48.ofRat_sound 4101 32768 (Ball48.ok_of_mul hrhs1Ok).1).2
    have hs2 := (Ball48.sqrt_sound (Ball48.ofInt_sound 2 (Ball48.ok_of_sqrt hsq2Ok)) hsq2Ok).2
    convert Ball48.mul_sound (Ball48.mul_sound hq hs2 hrhs1Ok) cD hrhsOk' using 1
  have hpos0 := sub_pos.mp (Ball48.isPos_sound hpred0 (Ball48.sub_sound crhs cintercept hsub0Ok))
  have hpos1 := sub_pos.mp (Ball48.isPos_sound hpred1 (Ball48.sub_sound crhs clhs hsub1Ok))
  exact ⟨hpos0, hpos1⟩

private lemma zone2_ext25_256_cert_ineq {c : ℝ} (hc0 : 533 / 10000 ≤ c) (hc1 : c ≤ 29 / 64) :
    let omc := 1 - c
    let sc := Real.sqrt c
    let s1c := Real.sqrt omc
    let D := 1280 * c ^ 7 * omc ^ 7 * sc * s1c
    let DA2 := 160 * c ^ 6 * omc ^ 6 * (omc * s1c + c * sc)
    let rhs := (4101 / 32768 : ℝ) * Real.sqrt 2 * D
    let high := decide (35 / 100 ≤ c)
    DA2 * (psiAlg c) ^ 2 + z2LayeredRemainder c < rhs ∧ z2LayeredLhs high c (25 / 256) < rhs := by
  rcases le_total c (35 / 100) with h2a | h2b
  · by_cases hhi : 35 / 100 ≤ c
    · have hc_eq : c = 35 / 100 := le_antisymm h2a hhi
      subst hc_eq
      have htree := verifySplitTree1D_sound MflConj39SmallRhoExt25_256Cert.predZone2bLayered
        (fun c' => 35 / 100 ≤ c' → c' ≤ 29 / 64 →
          let omc := 1 - c'
          let sc := Real.sqrt c'
          let s1c := Real.sqrt omc
          let D := 1280 * c' ^ 7 * omc ^ 7 * sc * s1c
          let DA2 := 160 * c' ^ 6 * omc ^ 6 * (omc * s1c + c' * sc)
          let rhs := (4101 / 32768 : ℝ) * Real.sqrt 2 * D
          DA2 * (psiAlg c') ^ 2 + z2LayeredRemainder c' < rhs ∧ z2LayeredLhs true c' (25 / 256) < rhs)
        (fun bc hpred c' hc' hc'0 hc'1 =>
          predZone2LayeredCore_sound true hpred hc' (by linarith) hc'1)
        35 100 29 64 MflConj39SmallRhoExt25_256Cert.treeZone2bLayered
        MflConj39SmallRhoExt25_256Cert.cert_zone2b_layered
      have hhigh : decide (35 / 100 ≤ (35 / 100 : ℝ)) = true := decide_eq_true le_rfl
      simpa [hhigh] using htree (35 / 100) (by norm_num) (by norm_num) le_rfl (by norm_num)
    · have hhigh : decide (35 / 100 ≤ c) = false := decide_eq_false hhi
      have htree := verifySplitTree1D_sound MflConj39SmallRhoExt25_256Cert.predZone2aLayered
        (fun c' => 533 / 10000 ≤ c' → c' ≤ 35 / 100 →
          let omc := 1 - c'
          let sc := Real.sqrt c'
          let s1c := Real.sqrt omc
          let D := 1280 * c' ^ 7 * omc ^ 7 * sc * s1c
          let DA2 := 160 * c' ^ 6 * omc ^ 6 * (omc * s1c + c' * sc)
          let rhs := (4101 / 32768 : ℝ) * Real.sqrt 2 * D
          DA2 * (psiAlg c') ^ 2 + z2LayeredRemainder c' < rhs ∧ z2LayeredLhs false c' (25 / 256) < rhs)
        (fun bc hpred c' hc' hc'0 hc'1 =>
          predZone2LayeredCore_sound false hpred hc' hc'0 (by linarith))
        533 10000 35 100 MflConj39SmallRhoExt25_256Cert.treeZone2aLayered
        MflConj39SmallRhoExt25_256Cert.cert_zone2a_layered
      simpa [hhigh] using htree c (by linarith) (by linarith) hc0 h2a
  · have hhigh : decide (35 / 100 ≤ c) = true := decide_eq_true h2b
    have htree := verifySplitTree1D_sound MflConj39SmallRhoExt25_256Cert.predZone2bLayered
      (fun c' => 35 / 100 ≤ c' → c' ≤ 29 / 64 →
        let omc := 1 - c'
        let sc := Real.sqrt c'
        let s1c := Real.sqrt omc
        let D := 1280 * c' ^ 7 * omc ^ 7 * sc * s1c
        let DA2 := 160 * c' ^ 6 * omc ^ 6 * (omc * s1c + c' * sc)
        let rhs := (4101 / 32768 : ℝ) * Real.sqrt 2 * D
        DA2 * (psiAlg c') ^ 2 + z2LayeredRemainder c' < rhs ∧ z2LayeredLhs true c' (25 / 256) < rhs)
      (fun bc hpred c' hc' hc'0 hc'1 =>
        predZone2LayeredCore_sound true hpred hc' (by linarith) hc'1)
      35 100 29 64 MflConj39SmallRhoExt25_256Cert.treeZone2bLayered
      MflConj39SmallRhoExt25_256Cert.cert_zone2b_layered
    simpa [hhigh] using htree c (by linarith) (by linarith) h2b hc1

/-! ## 5. Zone 2a & Zone 2b Unified Closure for `1/16 ≤ ρ ≤ 25/256` -/

set_option maxHeartbeats 4000000 in
/-- Unified Zone 2 (`533/10000 ≤ E g ≤ 29/64`) core closure theorem on the extension slab
    `1/16 ≤ ρ ≤ 25/256`. -/
theorem zone2_ext25_256_core {n : ℕ} {ρ : ℝ} (hρ0 : 1 / 16 ≤ ρ) (hρ1 : ρ ≤ 25 / 256)
    {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g)
    (hc0 : 533 / 10000 ≤ E g) (hc1 : E g ≤ 29 / 64) :
    SmallRhoV2Zone2.s1 (E g) - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      Real.sqrt 2 - (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2)) := by
  rcases le_total ρ (5 / 64) with h5_64 | h5_64
  · exact Conj39SmallRhoExt5_64_Z2.zone2_ext5_64_core hρ0 h5_64 hg hc0 hc1
  set c := E g
  have hρ_pos : 0 < ρ := by linarith
  have hρ_ninth : ρ ≤ 1 / 9 := by linarith
  have hρ_half : ρ ≤ 1 / 2 := by linarith
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hρ2_bound : ρ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
  have hc_pos : 0 < c := by linarith
  have homc_pos : 0 < 1 - c := by linarith
  have hc_lt1 : c < 1 := by linarith
  have hc_le_half : c ≤ 1 / 2 := by linarith
  have hc_le_omc : c ≤ 1 - c := by linarith
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr homc_pos
  have hD_pos : 0 < 1280 * c ^ 7 * (1 - c) ^ 7 * Real.sqrt c * Real.sqrt (1 - c) := by positivity
  set Z : (Fin n → Bool) → ℝ := fun x => T ρ g x - c
  set Zn : (Fin n → Bool) → ℝ := fun x => max (-Z x) 0
  set Zp : (Fin n → Bool) → ℝ := fun x => max (Z x) 0
  -- 1. Layered sixth-order entropy gap from Conj39ThinTail.s1_gap_clipped
  have hgap := Conj39ThinTail.s1_gap_clipped hρ_pos.le hρ_ninth hg hc_pos hc_lt1
  dsimp only at hgap
  change SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) ≤
      Real.sqrt c * E (fun x => clipped (-Z x / c)) +
      Real.sqrt (1 - c) * E (fun x => clipped (Z x / (1 - c))) +
      (228 / 100000000) * (1 / Real.sqrt c + 1 / Real.sqrt (1 - c)) at hgap
  have hmax_neg : ∀ x, max (-Z x / c) 0 = Zn x / c := fun x => by
    dsimp [Zn]
    rcases le_total (-Z x) 0 with hx | hx
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hx hc_pos.le), max_eq_right hx, zero_div]
    · rw [max_eq_left (div_nonneg hx hc_pos.le), max_eq_left hx]
  have hmax_pos : ∀ x, max (Z x / (1 - c)) 0 = Zp x / (1 - c) := fun x => by
    dsimp [Zp]
    rcases le_total (Z x) 0 with hx | hx
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hx homc_pos.le), max_eq_right hx, zero_div]
    · rw [max_eq_left (div_nonneg hx homc_pos.le), max_eq_left hx]
  have hEc : E (fun x => clipped (-Z x / c)) =
      (1 / (8 * c ^ 2)) * E (fun x => Z x ^ 2) +
      (1 / (16 * c ^ 3)) * (-E (fun x => Z x ^ 3)) +
      (5 / (128 * c ^ 4)) * E (fun x => Z x ^ 4) +
      (7 / (256 * c ^ 5)) * E (fun x => Zn x ^ 5) +
      (1 / (32 * c ^ 6)) * E (fun x => Zn x ^ 6) := by
    have hfun : (fun x => clipped (-Z x / c)) =
        fun x => (1 / (8 * c ^ 2)) * Z x ^ 2 + (-1 / (16 * c ^ 3)) * Z x ^ 3 +
          (5 / (128 * c ^ 4)) * Z x ^ 4 + (7 / (256 * c ^ 5)) * Zn x ^ 5 +
          (1 / (32 * c ^ 6)) * Zn x ^ 6 := by
      funext x; unfold clipped; rw [hmax_neg x]; ring
    rw [hfun, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul]
    ring
  have hEomc : E (fun x => clipped (Z x / (1 - c))) =
      (1 / (8 * (1 - c) ^ 2)) * E (fun x => Z x ^ 2) +
      (-(1 / (16 * (1 - c) ^ 3))) * (-E (fun x => Z x ^ 3)) +
      (5 / (128 * (1 - c) ^ 4)) * E (fun x => Z x ^ 4) +
      (7 / (256 * (1 - c) ^ 5)) * E (fun x => Zp x ^ 5) +
      (1 / (32 * (1 - c) ^ 6)) * E (fun x => Zp x ^ 6) := by
    have hfun : (fun x => clipped (Z x / (1 - c))) =
        fun x => (1 / (8 * (1 - c) ^ 2)) * Z x ^ 2 + (1 / (16 * (1 - c) ^ 3)) * Z x ^ 3 +
          (5 / (128 * (1 - c) ^ 4)) * Z x ^ 4 + (7 / (256 * (1 - c) ^ 5)) * Zp x ^ 5 +
          (1 / (32 * (1 - c) ^ 6)) * Zp x ^ 6 := by
      funext x; unfold clipped; rw [hmax_pos x]; field_simp [homc_pos.ne']
    rw [hfun, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul]
    ring
  -- 2. Moment bounds on Z
  set W := W1 g
  set v := c * (1 - c)
  set w1 := (psiAlg c) ^ 2
  set high := decide (35 / 100 ≤ c)
  have hW_nn : 0 ≤ W := W1_nonneg g
  have hW_le : W ≤ w1 := W1_le_psiAlg_sq (isUnitInterval_of_isZeroOne hg)
  have hrem_eq : remEnergy g = v - W := remEnergy_of_isZeroOne hg
  have hdel_nn : 0 ≤ remEnergy g := remEnergy_nonneg g
  have hdel_le_v : remEnergy g ≤ v := by rw [hrem_eq]; linarith
  have hpsi_nn : 0 ≤ psiAlg c := psiAlg_nonneg hc_pos.le (by linarith)
  have hsqrtW_le : Real.sqrt W ≤ psiAlg c := by
    calc Real.sqrt W ≤ Real.sqrt w1 := Real.sqrt_le_sqrt hW_le
      _ = psiAlg c := Real.sqrt_sq hpsi_nn
  have hE2 := E_Z_sq_le_bellman hρ_abs hg
  have hcubic := Conj39CubicLower.cubic_lower (fun x => (isUnitInterval_of_isZeroOne hg x).1)
    hρ_pos hρ_half (1 / 4 : ℝ)
  have hE3_neg : -E (fun x => Z x ^ 3) ≤
      ρ ^ 2 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * W) +
        9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v +
        9 * ρ ^ 4 * v * Real.sqrt v) := by
    have hcoeff : (2 * (1 / 4 : ℝ) - c) * W - (1 / 4 : ℝ) ^ 2 * c = -(c * (1 / 16 : ℝ) - (1 / 2 - c) * W) := by
      ring
    have h9a : 9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt W * remEnergy g ≤
        9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v := by
      have h1 : Real.sqrt W * remEnergy g ≤ psiAlg c * v :=
        mul_le_mul hsqrtW_le hdel_le_v hdel_nn hpsi_nn
      have hfac : 0 ≤ 9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 := by positivity
      calc 9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt W * remEnergy g
          = (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3) * (Real.sqrt W * remEnergy g) := by ring
        _ ≤ (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3) * (psiAlg c * v) :=
            mul_le_mul_of_nonneg_left h1 hfac
        _ = 9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v := by ring
    have h9b : 9 * ρ ^ 4 * (remEnergy g * Real.sqrt (remEnergy g)) ≤ 9 * ρ ^ 4 * v * Real.sqrt v := by
      have h1 : remEnergy g * Real.sqrt (remEnergy g) ≤ v * Real.sqrt v :=
        mul_le_mul hdel_le_v (Real.sqrt_le_sqrt hdel_le_v) (Real.sqrt_nonneg _) (by positivity)
      have hfac : 0 ≤ 9 * ρ ^ 4 := by positivity
      calc 9 * ρ ^ 4 * (remEnergy g * Real.sqrt (remEnergy g))
          ≤ 9 * ρ ^ 4 * (v * Real.sqrt v) := mul_le_mul_of_nonneg_left h1 hfac
        _ = 9 * ρ ^ 4 * v * Real.sqrt v := by ring
    dsimp only [Z]
    change -(E (fun x => (T ρ g x - c) ^ 3)) ≤ _
    dsimp only [c] at hcubic hcoeff ⊢
    rw [hcoeff] at hcubic
    have hneg : -(E (fun x => (T ρ g x - E g) ^ 3)) ≤
        ρ ^ 2 * (3 * ρ ^ 2 * (E g * (1 / 16 : ℝ) - (1 / 2 - E g) * W) +
          9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt W * remEnergy g +
          9 * ρ ^ 4 * (remEnergy g * Real.sqrt (remEnergy g))) := by
      linarith only [hcubic]
    have hadd : ρ ^ 2 * (3 * ρ ^ 2 * (E g * (1 / 16 : ℝ) - (1 / 2 - E g) * W) +
          9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * Real.sqrt W * remEnergy g +
          9 * ρ ^ 4 * (remEnergy g * Real.sqrt (remEnergy g))) ≤
        ρ ^ 2 * (3 * ρ ^ 2 * (E g * (1 / 16 : ℝ) - (1 / 2 - E g) * W) +
          9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg (E g) * v +
          9 * ρ ^ 4 * v * Real.sqrt v) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
      linarith
    exact le_trans hneg hadd
  have hE4 := E_Z_pow4_le_ext25_256 hρ_pos hρ1 hg hc0 hc1
  change E (fun x => Z x ^ 4) ≤ ρ ^ 4 * z2LayeredM4NoR4 c (25 / 256) at hE4
  have hZn6 : E (fun x => Zn x ^ 6) ≤ ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6 :=
    half_moment_pow6_le_ext25_256 hρ_pos hρ1 hg hc0 hc1 Zn
      (fun _ => le_max_right _ _) (Or.inl (Zn_le_decomp_z2 hρ_pos.le g))
  have hZp6 : E (fun x => Zp x ^ 6) ≤ ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6 :=
    half_moment_pow6_le_ext25_256 hρ_pos hρ1 hg hc0 hc1 Zp
      (fun _ => le_max_right _ _) (Or.inr (Zp_le_decomp_z2 hρ_pos.le g))
  have hhalf5_le : ∀ (u : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ u x) → (∀ x, u x ≤ |Z x|) →
      E (fun x => u x ^ 6) ≤ ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6 →
      E (fun x => u x ^ 5) ≤ ρ ^ 5 * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
        Real.sqrt (z2LayeredB high c (25 / 256) ^ 6) := by
    intro u hu_nn hu_abs hu6
    have hu4 : E (fun x => u x ^ 4) ≤ ρ ^ 4 * z2LayeredM4NoR4 c (25 / 256) := by
      refine le_trans (E_mono fun x => ?_) hE4
      calc u x ^ 4 ≤ |Z x| ^ 4 := pow_le_pow_left₀ (hu_nn x) (hu_abs x) 4
        _ = Z x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hcs : E (fun x => u x ^ 5) ^ 2 ≤ E (fun x => u x ^ 4) * E (fun x => u x ^ 6) := by
      have h := E_mul_sq_le (fun x => u x ^ 2) (fun x => u x ^ 3)
      have h1 : (fun x => u x ^ 2 * u x ^ 3) = fun x => u x ^ 5 := by funext x; ring
      have h2 : (fun x => (u x ^ 2) ^ 2) = fun x => u x ^ 4 := by funext x; ring
      have h3 : (fun x => (u x ^ 3) ^ 2) = fun x => u x ^ 6 := by funext x; ring
      rwa [h1, h2, h3] at h
    have hm4_nn : 0 ≤ z2LayeredM4NoR4 c (25 / 256) := by
      unfold z2LayeredM4NoR4; positivity
    have hb6_nn : 0 ≤ z2LayeredB high c (25 / 256) ^ 6 := by positivity
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
    calc E (fun x => u x ^ 5) ^ 2
        ≤ E (fun x => u x ^ 4) * E (fun x => u x ^ 6) := hcs
      _ ≤ (ρ ^ 4 * z2LayeredM4NoR4 c (25 / 256)) * (ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6) :=
          mul_le_mul hu4 hu6 (SmallRhoV2Cross.E_nonneg_of_nonneg fun x => pow_nonneg (hu_nn x) 6) (by positivity)
      _ = (ρ ^ 5 * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
            Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm4_nn, Real.sq_sqrt hb6_nn]; ring
  have hZn5 := hhalf5_le Zn (fun _ => le_max_right _ _)
    (fun x => max_le (neg_le_abs _) (abs_nonneg _)) hZn6
  have hZp5 := hhalf5_le Zp (fun _ => le_max_right _ _)
    (fun x => max_le (le_abs_self _) (abs_nonneg _)) hZp6
  -- 3. Clear denominator `D` and normalize uniform tail by `(5/64)^2 ≤ ρ^2`
  set D : ℝ := 1280 * c ^ 7 * (1 - c) ^ 7 * Real.sqrt c * Real.sqrt (1 - c)
  set DA2 : ℝ := 160 * c ^ 6 * (1 - c) ^ 6 * ((1 - c) * Real.sqrt (1 - c) + c * Real.sqrt c)
  set DB3 : ℝ := 80 * c ^ 5 * (1 - c) ^ 5 * ((1 - c) ^ 2 * Real.sqrt (1 - c) - c ^ 2 * Real.sqrt c)
  set DC4 : ℝ := 50 * c ^ 4 * (1 - c) ^ 4 * ((1 - c) ^ 3 * Real.sqrt (1 - c) + c ^ 3 * Real.sqrt c)
  set DC5 : ℝ := 35 * c ^ 3 * (1 - c) ^ 3 * ((1 - c) ^ 4 * Real.sqrt (1 - c) + c ^ 4 * Real.sqrt c)
  set DC6 : ℝ := 40 * c ^ 2 * (1 - c) ^ 2 * ((1 - c) ^ 5 * Real.sqrt (1 - c) + c ^ 5 * Real.sqrt c)
  have hD_A2 : D * (Real.sqrt c * (1 / (8 * c ^ 2)) + Real.sqrt (1 - c) * (1 / (8 * (1 - c) ^ 2))) = DA2 := by
    dsimp [D, DA2]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [Real.sq_sqrt hc_pos.le, Real.sq_sqrt homc_pos.le]
    ring
  have hD_B3 : D * (Real.sqrt c * (1 / (16 * c ^ 3)) - Real.sqrt (1 - c) * (1 / (16 * (1 - c) ^ 3))) = DB3 := by
    dsimp [D, DB3]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [Real.sq_sqrt hc_pos.le, Real.sq_sqrt homc_pos.le]
    ring
  have hD_C4 : D * (Real.sqrt c * (5 / (128 * c ^ 4)) + Real.sqrt (1 - c) * (5 / (128 * (1 - c) ^ 4))) = DC4 := by
    dsimp [D, DC4]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [Real.sq_sqrt hc_pos.le, Real.sq_sqrt homc_pos.le]
    ring
  have hD_C5c : D * (Real.sqrt c * (7 / (256 * c ^ 5))) = 35 * c ^ 3 * (1 - c) ^ 3 * ((1 - c) ^ 4 * Real.sqrt (1 - c)) := by
    dsimp [D]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [Real.sq_sqrt hc_pos.le]
  have hD_C5omc : D * (Real.sqrt (1 - c) * (7 / (256 * (1 - c) ^ 5))) = 35 * c ^ 3 * (1 - c) ^ 3 * (c ^ 4 * Real.sqrt c) := by
    dsimp [D]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [Real.sq_sqrt homc_pos.le]
    ring
  have hD_C6c : D * (Real.sqrt c * (1 / (32 * c ^ 6))) = 40 * c ^ 2 * (1 - c) ^ 2 * ((1 - c) ^ 5 * Real.sqrt (1 - c)) := by
    dsimp [D]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [Real.sq_sqrt hc_pos.le]
  have hD_C6omc : D * (Real.sqrt (1 - c) * (1 / (32 * (1 - c) ^ 6))) = 40 * c ^ 2 * (1 - c) ^ 2 * (c ^ 5 * Real.sqrt c) := by
    dsimp [D]
    field_simp [hc_pos.ne', homc_pos.ne', hsc_pos.ne', hs1c_pos.ne']
    ring_nf
    simp only [Real.sq_sqrt homc_pos.le]
    ring
  have hD_rem : D * ((228 / 100000000 : ℝ) * (1 / Real.sqrt c + 1 / Real.sqrt (1 - c))) ≤
      ρ ^ 2 * z2LayeredRemainder c := by
    have h564_sq : (5 / 64 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) h5_64 2
    have heq : D * ((228 / 100000000 : ℝ) * (1 / Real.sqrt c + 1 / Real.sqrt (1 - c))) =
        (5 / 64 : ℝ) ^ 2 * z2LayeredRemainder c := by
      dsimp [D, z2LayeredRemainder]
      field_simp [hsc_pos.ne', hs1c_pos.ne']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h564_sq (by unfold z2LayeredRemainder; positivity)
  have hDB3_nn : 0 ≤ DB3 := by
    dsimp [DB3]
    have h1 : c ^ 2 * Real.sqrt c ≤ (1 - c) ^ 2 * Real.sqrt (1 - c) :=
      mul_le_mul (pow_le_pow_left₀ hc_pos.le hc_le_omc 2) (Real.sqrt_le_sqrt hc_le_omc)
        (Real.sqrt_nonneg _) (by positivity)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  have h2cB3_le_A2 : 2 * c * DB3 ≤ DA2 := by
    dsimp [DA2, DB3]
    have hinner : (1 - c) ^ 2 * Real.sqrt (1 - c) - c ^ 2 * Real.sqrt c ≤
        (1 - c) * ((1 - c) * Real.sqrt (1 - c) + c * Real.sqrt c) := by
      have hp1 : 0 ≤ c ^ 2 * Real.sqrt c := by positivity
      have hp2 : 0 ≤ (1 - c) * c * Real.sqrt c := by positivity
      nlinarith
    calc 2 * c * (80 * c ^ 5 * (1 - c) ^ 5 * ((1 - c) ^ 2 * Real.sqrt (1 - c) - c ^ 2 * Real.sqrt c))
        = 160 * c ^ 6 * (1 - c) ^ 5 * ((1 - c) ^ 2 * Real.sqrt (1 - c) - c ^ 2 * Real.sqrt c) := by ring
      _ ≤ 160 * c ^ 6 * (1 - c) ^ 5 * ((1 - c) * ((1 - c) * Real.sqrt (1 - c) + c * Real.sqrt c)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 160 * c ^ 6 * (1 - c) ^ 6 * ((1 - c) * Real.sqrt (1 - c) + c * Real.sqrt c) := by ring
  -- Combine into `D * gap ≤ ρ² * (...)`
  have hr2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hD_mul_lhs : D * (SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x))) ≤
      ρ ^ 2 * (DA2 * (W + ρ ^ 2 * (v - W)) +
        DB3 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * W)) +
        DB3 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v + 9 * ρ ^ 4 * v * Real.sqrt v) +
        DC4 * (ρ ^ 2 * z2LayeredM4NoR4 c (25 / 256)) +
        DC5 * (ρ ^ 3 * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
          Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) +
        DC6 * (ρ ^ 4 * (z2LayeredB high c (25 / 256)) ^ 6) +
        z2LayeredRemainder c) := by
    rw [hEc, hEomc] at hgap
    have hE_mul := mul_le_mul_of_nonneg_left hgap hD_pos.le
    have hsplit : D * (Real.sqrt c *
          ((1 / (8 * c ^ 2)) * E (fun x => Z x ^ 2) +
           (1 / (16 * c ^ 3)) * (-E (fun x => Z x ^ 3)) +
           (5 / (128 * c ^ 4)) * E (fun x => Z x ^ 4) +
           (7 / (256 * c ^ 5)) * E (fun x => Zn x ^ 5) +
           (1 / (32 * c ^ 6)) * E (fun x => Zn x ^ 6)) +
          Real.sqrt (1 - c) *
          ((1 / (8 * (1 - c) ^ 2)) * E (fun x => Z x ^ 2) +
           (-(1 / (16 * (1 - c) ^ 3))) * (-E (fun x => Z x ^ 3)) +
           (5 / (128 * (1 - c) ^ 4)) * E (fun x => Z x ^ 4) +
           (7 / (256 * (1 - c) ^ 5)) * E (fun x => Zp x ^ 5) +
           (1 / (32 * (1 - c) ^ 6)) * E (fun x => Zp x ^ 6)) +
          (228 / 100000000) * (1 / Real.sqrt c + 1 / Real.sqrt (1 - c))) =
        DA2 * E (fun x => Z x ^ 2) +
        DB3 * (-E (fun x => Z x ^ 3)) +
        DC4 * E (fun x => Z x ^ 4) +
        (35 * c ^ 3 * (1 - c) ^ 3 * ((1 - c) ^ 4 * Real.sqrt (1 - c)) * E (fun x => Zn x ^ 5) +
         35 * c ^ 3 * (1 - c) ^ 3 * (c ^ 4 * Real.sqrt c) * E (fun x => Zp x ^ 5)) +
        (40 * c ^ 2 * (1 - c) ^ 2 * ((1 - c) ^ 5 * Real.sqrt (1 - c)) * E (fun x => Zn x ^ 6) +
         40 * c ^ 2 * (1 - c) ^ 2 * (c ^ 5 * Real.sqrt c) * E (fun x => Zp x ^ 6)) +
        D * ((228 / 100000000) * (1 / Real.sqrt c + 1 / Real.sqrt (1 - c))) := by
      calc _ = (D * (Real.sqrt c * (1 / (8 * c ^ 2)) + Real.sqrt (1 - c) * (1 / (8 * (1 - c) ^ 2)))) * E (fun x => Z x ^ 2) +
            (D * (Real.sqrt c * (1 / (16 * c ^ 3)) - Real.sqrt (1 - c) * (1 / (16 * (1 - c) ^ 3)))) * (-E (fun x => Z x ^ 3)) +
            (D * (Real.sqrt c * (5 / (128 * c ^ 4)) + Real.sqrt (1 - c) * (5 / (128 * (1 - c) ^ 4)))) * E (fun x => Z x ^ 4) +
            ((D * (Real.sqrt c * (7 / (256 * c ^ 5)))) * E (fun x => Zn x ^ 5) +
             (D * (Real.sqrt (1 - c) * (7 / (256 * (1 - c) ^ 5)))) * E (fun x => Zp x ^ 5)) +
            ((D * (Real.sqrt c * (1 / (32 * c ^ 6)))) * E (fun x => Zn x ^ 6) +
             (D * (Real.sqrt (1 - c) * (1 / (32 * (1 - c) ^ 6)))) * E (fun x => Zp x ^ 6)) +
            D * ((228 / 100000000) * (1 / Real.sqrt c + 1 / Real.sqrt (1 - c))) := by ring
        _ = _ := by rw [hD_A2, hD_B3, hD_C4, hD_C5c, hD_C5omc, hD_C6c, hD_C6omc]
    have ht2 : DA2 * E (fun x => Z x ^ 2) ≤ DA2 * (ρ ^ 2 * (W + ρ ^ 2 * (v - W))) :=
      mul_le_mul_of_nonneg_left hE2 (by dsimp [DA2]; positivity)
    have ht3 : DB3 * (-E (fun x => Z x ^ 3)) ≤
        DB3 * (ρ ^ 2 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * W) +
          9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v + 9 * ρ ^ 4 * v * Real.sqrt v)) :=
      mul_le_mul_of_nonneg_left hE3_neg hDB3_nn
    have ht4 : DC4 * E (fun x => Z x ^ 4) ≤ DC4 * (ρ ^ 4 * z2LayeredM4NoR4 c (25 / 256)) :=
      mul_le_mul_of_nonneg_left hE4 (by dsimp [DC4]; positivity)
    have ht5 : 35 * c ^ 3 * (1 - c) ^ 3 * ((1 - c) ^ 4 * Real.sqrt (1 - c)) * E (fun x => Zn x ^ 5) +
          35 * c ^ 3 * (1 - c) ^ 3 * (c ^ 4 * Real.sqrt c) * E (fun x => Zp x ^ 5) ≤
        DC5 * (ρ ^ 5 * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
          Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) := by
      have h1 := mul_le_mul_of_nonneg_left hZn5 (by positivity : 0 ≤ 35 * c ^ 3 * (1 - c) ^ 3 * ((1 - c) ^ 4 * Real.sqrt (1 - c)))
      have h2 := mul_le_mul_of_nonneg_left hZp5 (by positivity : 0 ≤ 35 * c ^ 3 * (1 - c) ^ 3 * (c ^ 4 * Real.sqrt c))
      dsimp [DC5]
      linarith
    have ht6 : 40 * c ^ 2 * (1 - c) ^ 2 * ((1 - c) ^ 5 * Real.sqrt (1 - c)) * E (fun x => Zn x ^ 6) +
          40 * c ^ 2 * (1 - c) ^ 2 * (c ^ 5 * Real.sqrt c) * E (fun x => Zp x ^ 6) ≤
        DC6 * (ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6) := by
      have h1 := mul_le_mul_of_nonneg_left hZn6 (by positivity : 0 ≤ 40 * c ^ 2 * (1 - c) ^ 2 * ((1 - c) ^ 5 * Real.sqrt (1 - c)))
      have h2 := mul_le_mul_of_nonneg_left hZp6 (by positivity : 0 ≤ 40 * c ^ 2 * (1 - c) ^ 2 * (c ^ 5 * Real.sqrt c))
      dsimp [DC6]
      linarith
    rw [hsplit] at hE_mul
    calc D * (SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)))
        ≤ _ := hE_mul
      _ ≤ DA2 * (ρ ^ 2 * (W + ρ ^ 2 * (v - W))) +
            DB3 * (ρ ^ 2 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * W) +
              9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v + 9 * ρ ^ 4 * v * Real.sqrt v)) +
            DC4 * (ρ ^ 4 * z2LayeredM4NoR4 c (25 / 256)) +
            DC5 * (ρ ^ 5 * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
              Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) +
            DC6 * (ρ ^ 6 * (z2LayeredB high c (25 / 256)) ^ 6) +
            ρ ^ 2 * z2LayeredRemainder c := by
          linarith only [ht2, ht3, ht4, ht5, ht6, hD_rem]
      _ = _ := by ring
  -- Apply Bellman transfer (`W ≤ w1`) and `v - w1 ≤ zone2Rem c`
  have htrans := Conj39CubicLower.transfer (V := v) hc0 hρ2_bound hW_le hDB3_nn h2cB3_le_A2
  have hrem_max : v - w1 ≤ zone2Rem c := le_max_right _ _
  have hDA2_nn : 0 ≤ DA2 := by dsimp [DA2]; positivity
  have hv1_replace : DA2 * (w1 + ρ ^ 2 * (v - w1)) ≤ DA2 * (w1 + ρ ^ 2 * zone2Rem c) :=
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem_max (sq_nonneg ρ))) hDA2_nn
  -- Apply `Conj39CubicLower.endpoint` on `ρ² ∈ [0, (25/256)²]`
  set X : ℝ := (25 / 256 : ℝ) ^ 2
  set x : ℝ := ρ ^ 2
  set a : ℝ := DA2 * w1 + z2LayeredRemainder c
  set b : ℝ := DA2 * zone2Rem c + DB3 * (3 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * w1))
  let tailOf : ℝ → ℝ := fun r =>
    DB3 * (9 * Real.sqrt (Real.sqrt 3) * r * psiAlg c * v + 9 * r ^ 2 * v * Real.sqrt v) +
    DC4 * z2LayeredM4NoR4 c (25 / 256) +
    DC5 * (r * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
      Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) +
    DC6 * (r ^ 2 * (z2LayeredB high c (25 / 256)) ^ 6)
  have ht_mono : tailOf ρ ≤ tailOf (25 / 256) := by
    have hr2_mono : ρ ^ 2 ≤ (25 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ1 2
    have hDB3_term : DB3 * (9 * Real.sqrt (Real.sqrt 3) * ρ * psiAlg c * v + 9 * ρ ^ 2 * v * Real.sqrt v) ≤
        DB3 * (9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) * psiAlg c * v + 9 * (25 / 256 : ℝ) ^ 2 * v * Real.sqrt v) := by
      apply mul_le_mul_of_nonneg_left _ hDB3_nn
      have ha' : 9 * Real.sqrt (Real.sqrt 3) * ρ * psiAlg c * v ≤
          9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) * psiAlg c * v := by
        have : 9 * Real.sqrt (Real.sqrt 3) * ρ ≤ 9 * Real.sqrt (Real.sqrt 3) * (25 / 256 : ℝ) :=
          mul_le_mul_of_nonneg_left hρ1 (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hpsi_nn) (by positivity)
      have hb' : 9 * ρ ^ 2 * v * Real.sqrt v ≤ 9 * (25 / 256 : ℝ) ^ 2 * v * Real.sqrt v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2_mono (by norm_num)) (by positivity)) (by positivity)
      linarith
    have hDC5_term : DC5 * (ρ * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
          Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) ≤
        DC5 * ((25 / 256 : ℝ) * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
          Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [DC5]; positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hDC6_term : DC6 * (ρ ^ 2 * z2LayeredB high c (25 / 256) ^ 6) ≤
        DC6 * ((25 / 256 : ℝ) ^ 2 * z2LayeredB high c (25 / 256) ^ 6) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2_mono (by positivity)) (by dsimp [DC6]; positivity)
    dsimp [tailOf]
    linarith only [hDB3_term, hDC5_term, hDC6_term]
  have hcert := zone2_ext25_256_cert_ineq hc0 hc1
  dsimp only at hcert
  have hbound_0 : a < (4101 / 32768 : ℝ) * Real.sqrt 2 * D := hcert.1
  have hbound_X : a + X * (b + tailOf (25 / 256)) < (4101 / 32768 : ℝ) * Real.sqrt 2 * D := by
    have hX_eq : a + X * (b + tailOf (25 / 256)) = z2LayeredLhs high c (25 / 256) := by
      have hsqrt_r2 : Real.sqrt (((25 / 256 : ℝ) ^ 2) * z2LayeredB high c (25 / 256) ^ 6) =
          (25 / 256 : ℝ) * Real.sqrt (z2LayeredB high c (25 / 256) ^ 6) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      dsimp [a, X, b, tailOf, DA2, DB3, DC4, DC5, DC6]
      unfold z2LayeredLhs z2LayeredSigned
      dsimp only
      rw [hsqrt_r2]
      ring
    rw [hX_eq]
    exact hcert.2
  have hend := Conj39CubicLower.endpoint (sq_nonneg ρ) (pow_le_pow_left₀ hρ_pos.le hρ1 2)
    ht_mono hbound_0 hbound_X
  have hx_eq : DA2 * (w1 + ρ ^ 2 * zone2Rem c) +
      DB3 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * w1)) +
      DB3 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v + 9 * ρ ^ 4 * v * Real.sqrt v) +
      DC4 * (ρ ^ 2 * z2LayeredM4NoR4 c (25 / 256)) +
      DC5 * (ρ ^ 3 * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
        Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) +
      DC6 * (ρ ^ 4 * (z2LayeredB high c (25 / 256)) ^ 6) +
      z2LayeredRemainder c = a + x * (b + tailOf ρ) := by
    dsimp [a, x, b, tailOf]
    ring
  have hdiv_lt : D * (SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x))) <
      ρ ^ 2 * ((4101 / 32768 : ℝ) * Real.sqrt 2 * D) := by
    have hle1 : DA2 * (W + ρ ^ 2 * (v - W)) +
          DB3 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * W)) +
          DB3 * (9 * Real.sqrt (Real.sqrt 3) * ρ ^ 3 * psiAlg c * v + 9 * ρ ^ 4 * v * Real.sqrt v) +
          DC4 * (ρ ^ 2 * z2LayeredM4NoR4 c (25 / 256)) +
          DC5 * (ρ ^ 3 * Real.sqrt (z2LayeredM4NoR4 c (25 / 256)) *
            Real.sqrt (z2LayeredB high c (25 / 256) ^ 6)) +
          DC6 * (ρ ^ 4 * (z2LayeredB high c (25 / 256)) ^ 6) +
          z2LayeredRemainder c ≤ a + x * (b + tailOf ρ) := by
      rw [← hx_eq]
      have htrans' : DA2 * (W + ρ ^ 2 * (v - W)) + DB3 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * W)) ≤
          DA2 * (w1 + ρ ^ 2 * zone2Rem c) + DB3 * (3 * ρ ^ 2 * (c * (1 / 16 : ℝ) - (1 / 2 - c) * w1)) := by
        dsimp only [x] at htrans hv1_replace
        rw [div_eq_mul_one_div] at htrans
        exact le_trans htrans (add_le_add hv1_replace le_rfl)
      linarith only [htrans']
    have hlt_inner := lt_of_le_of_lt hle1 hend
    exact lt_of_le_of_lt hD_mul_lhs (mul_lt_mul_of_pos_left hlt_inner hr2_pos)
  have hslab := rhs_deficit_quartic_slab_lb hρ0 (by linarith)
  have hcoeff_eq : ((1 / 8 : ℝ) + 5 / (128 * 256)) = (4101 / 32768 : ℝ) := by norm_num
  rw [hcoeff_eq] at hslab
  have hlt_unscaled : SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)) <
      (4101 / 32768 : ℝ) * Real.sqrt 2 * ρ ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hD_pos.le
    calc D * (SmallRhoV2Zone2.s1 c - E (fun x => SmallRhoV2Zone2.s1 (T ρ g x)))
        < ρ ^ 2 * ((4101 / 32768 : ℝ) * Real.sqrt 2 * D) := hdiv_lt
      _ = D * ((4101 / 32768 : ℝ) * Real.sqrt 2 * ρ ^ 2) := by ring
  exact lt_of_lt_of_le hlt_unscaled hslab

end Conj39SmallRhoExt25_256_Z2
