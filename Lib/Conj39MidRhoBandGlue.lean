/-
  Regime II (`0 < |ρ| < 1`) Small-Origin Collars & Unified Band Cover Glue (`Conj39MidRhoBandGlue`):
    1. `smallOriginPolar_ok` / `smallOriginPolar_sound`:
       Factored `c₁^{q₀}` small-origin polar cover on `0 ≤ c₀ < c₁ ≤ c₁Max`, `r = c₀/c₁ ∈ [rl, rh] ⊂ [0, 1)`
       using `bPowDyadicDiff` + `bChebWeightedSum`.
    2. `bellmanK_diag_lower_bound_div_sqrt_v`, `dualVec7_smallOrigin_feasible_of_tree`,
       and `smallOriginRToOne_ok` / `smallOriginRToOne_sound`:
       Homogeneous `1 / √v` diagonal lower bound for `bellmanK` and scale-invariant `r → 1`
       small-origin collar all the way to `c₁ → 0`.
    3. `conj39At_of_bandCovers`:
       Unified band certificate glue combining 1D concavity/gap (`concav512_ok`, `eval1D_ok`),
       2D dual banks (`DualFeasSpec`), 2D/4-corner boxes, `(m, d)` boxes, diagonal collars
       (`diagQuadCollar_ok`, `diagCollar_ok`), small-origin polar & `r → 1` collars,
       `smallCPDivC_collar_ok`, and `antiCornerFTC_ok` via a computable `CoverTree2D`
       checker to conclude `∀ n ≥ 1, ∀ ρ : ℝ, (rLo : ℝ) ≤ |ρ| → |ρ| ≤ (rHi : ℝ) → MflConj39.Conj39At n ρ`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoSound

namespace MflConj39MidRhoBandGlue

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound

/-! ### 0. Shared Private `Ball48` & `BellmanDualCert` Helpers -/

section Helpers

private lemma bClamp01_ok_imp_bg {a : Ball48} (h : (bClamp01 a).ok = true) : a.ok = true := by
  unfold bClamp01 at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

private lemma ballLoR_contains_bg {b : Ball48} (hok : b.ok = true) :
    b.contains (ballLoR b) := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  rw [Ball48.contains_iff_scaled]
  dsimp [ballLoR]
  rw [div_mul_cancel₀ _ hS.ne']
  exact ⟨hok, le_rfl, by linarith⟩

private lemma ballHiR_contains_bg {b : Ball48} (hok : b.ok = true) :
    b.contains (ballHiR b) := by
  have hS : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
  rw [Ball48.contains_iff_scaled]
  dsimp [ballHiR]
  rw [div_mul_cancel₀ _ hS.ne']
  exact ⟨hok, by linarith, le_rfl⟩

private lemma bool_if_not_false {c : Bool} {b : Bool} (h : (if !c then false else b) = true) :
    c = true ∧ b = true := by
  cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨rfl, h⟩

private lemma bIsPos_ok_imp {a : Ball48} (h : bIsPos a = true) : a.ok = true := by
  unfold bIsPos at h
  exact ((Bool.and_eq_true _ _).mp h).1

private lemma bIsNonneg_ok_imp {a : Ball48} (h : bIsNonneg a = true) : a.ok = true := by
  unfold bIsNonneg at h
  exact ((Bool.and_eq_true _ _).mp h).1

private lemma bIfStrict_ok_imp {strict : Bool} {a : Ball48}
    (h : (if strict then bIsPos a else bIsNonneg a) = true) : a.ok = true := by
  cases strict
  · exact bIsNonneg_ok_imp h
  · exact bIsPos_ok_imp h

private lemma bClamp01_ok_imp' {a : Ball48} (h : (bClamp01 a).ok = true) : a.ok = true := by
  unfold bClamp01 at h
  cases ha : a.ok
  · simp [ha] at h
  · rfl

private lemma bEvalUT2_bH_ok {powers : List (Nat × Nat)} {mMax : Nat}
    {bTh : List Ball48} {bH : Ball48}
    (h : (bEvalUT2 powers mMax bTh bH).ok = true) : bH.ok = true := by
  unfold bEvalUT2 at h
  exact (bSub_ok_imp (bMul_ok_imp (bSub_ok_imp h).1).2).1

private lemma bListSum_ok_forall' : ∀ (l : List Ball48),
    (bListSum l).ok = true → ∀ x ∈ l, x.ok = true := by
  intro l h
  unfold bListSum at h
  have hgo : ∀ (xs : List Ball48) (z : Ball48),
      (xs.foldl bAdd z).ok = true → ∀ x ∈ xs, x.ok = true := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hx; simp at hx
    | cons hd tl ih =>
      intro z hz x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hstep : ∀ (ys : List Ball48) (w : Ball48), (ys.foldl bAdd w).ok = true → w.ok = true := by
          intro ys
          induction ys with
          | nil => intro w hw; exact hw
          | cons y ys ihy => intro w hw; exact (bAdd_ok_imp (ihy (bAdd w y) hw)).1
        exact (bAdd_ok_imp (hstep tl (bAdd z x) hz)).2
      · exact ih (bAdd z hd) hz x hmem
  exact hgo l b0 h

private lemma bZipSum_sound' (pows : List (Nat × Nat)) (bTh : List Ball48) (rTh : List ℝ)
    (hTh : List.Forall₂ Ball48.contains bTh rTh)
    (fB : Nat × Nat → Ball48) (fR : ℚ → ℝ)
    (hf : ∀ p ∈ pows, (fB p).ok = true → (fB p).contains (fR (dyadicToRat p)))
    (hok : (bListSum ((pows.zip bTh).map fun pt => bMul pt.2 (fB pt.1))).ok = true) :
    (bListSum ((pows.zip bTh).map fun pt => bMul pt.2 (fB pt.1))).contains
      (((pows.map dyadicToRat).zip rTh).map (fun p => p.2 * fR p.1)).sum := by
  have hall := bListSum_ok_forall' _ hok
  have hfa : List.Forall₂ Ball48.contains
      ((pows.zip bTh).map fun pt => bMul pt.2 (fB pt.1))
      (((pows.map dyadicToRat).zip rTh).map (fun p => p.2 * fR p.1)) := by
    clear hok
    induction pows generalizing bTh rTh with
    | nil =>
      simp only [List.zip_nil_left, List.map_nil, List.Forall₂.nil]
    | cons p ps ih =>
      cases hTh with
      | nil => simp
      | cons hb htl =>
        rename_i bth rth bRest rRest
        simp only [List.map_cons, List.zip_cons_cons]
        have hm_ok : (bMul bth (fB p)).ok = true := hall _ (by simp)
        have hf_ok : (fB p).ok = true := (bMul_ok_imp hm_ok).2
        have hhead : (bMul bth (fB p)).contains (rth * fR (dyadicToRat p)) :=
          bMul_sound hb (hf p (by simp) hf_ok) hm_ok
        have hall_tl : ∀ x ∈ ((ps.zip bRest).map fun pt => bMul pt.2 (fB pt.1)), x.ok = true :=
          fun x hx => hall x (by simp [hx])
        exact List.Forall₂.cons hhead (ih bRest rRest htl (fun p hp => hf p (by simp [hp])) hall_tl)
  exact bListSum_sound hfa hok

private lemma forall₂_drop' {α β : Type*} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => by simp [h]
  | _ + 1, [], [], h => by simp [h]
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons _ h => forall₂_drop' n h

private lemma forall₂_take' {α β : Type*} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.take n) (l₂.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], _ => by simp
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons h₁ h₂ => List.Forall₂.cons h₁ (forall₂_take' n h₂)

private lemma zip_range_shift_take' {α : Type*} (n k : Nat) (l : List α) :
    ((List.range n).map (· + k)).zip l =
      ((List.range (l.take n).length).map (· + k)).zip (l.take n) := by
  induction n generalizing k l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons hd tl =>
      have hrs : ∀ m : Nat, (List.range (m + 1)).map (· + k) = k :: (List.range m).map (· + (k + 1)) := by
        intro m
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
        congr 1
        apply List.map_congr_left
        intro x _
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        omega
      simp only [List.take_succ_cons, List.length_cons, hrs, List.zip_cons_cons]
      congr 1
      exact ih (k + 1) tl

private lemma sum_map_const_mul' {α : Type*} (l : List α) (f : α → ℝ) (k : ℝ) :
    (l.map (fun x => k * f x)).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, mul_add]

lemma bellmanDualCert_of_dualVec7R {U : ℝ → ℝ} {ρ c₀ c₁ : ℝ} {strict : Bool}
    (dv : DualVec7R)
    (he0A : 0 ≤ dv.e0A) (he0B : 0 ≤ dv.e0B) (he1A : 0 ≤ dv.e1A) (he1B : 0 ≤ dv.e1B)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEvalR dv u v ≤ bellmanK ρ u v)
    (hobj : if strict then U ((c₀ + c₁) / 2) < dualObjR U dv c₀ c₁
            else U ((c₀ + c₁) / 2) ≤ dualObjR U dv c₀ c₁) :
    BellmanDualCert U ρ c₀ c₁ strict :=
  ⟨dv.b, dv.a0, dv.a1, dv.e0A, dv.e0B, dv.e1A, dv.e1B,
    he0A, he0B, he1A, he1B, hfeas, hobj⟩

lemma bellmanDualCert_weaken {U : ℝ → ℝ} {ρ c₀ c₁ : ℝ}
    (h : BellmanDualCert U ρ c₀ c₁ true) :
    BellmanDualCert U ρ c₀ c₁ false := by
  rcases h with ⟨b, a₀, a₁, e₀A, e₀B, e₁A, e₁B, h0, h1, h2, h3, hfeas, hobj⟩
  simp only [↓reduceIte] at hobj
  exact ⟨b, a₀, a₁, e₀A, e₀B, e₁A, e₁B, h0, h1, h2, h3, hfeas, by simpa using hobj.le⟩

lemma bellmanDualCert_of_bool {U : ℝ → ℝ} {ρ c₀ c₁ : ℝ} {s : Bool}
    (h : BellmanDualCert U ρ c₀ c₁ s) (needStrict : Bool)
    (hs : (!needStrict || s) = true) :
    BellmanDualCert U ρ c₀ c₁ needStrict := by
  cases needStrict
  · cases s
    · exact h
    · exact bellmanDualCert_weaken h
  · simp only [Bool.not_true, Bool.false_or] at hs
    subst hs
    exact h

private lemma evalU'_antitone_on_Ioo'
    (B : MidRhoBasis) (rBox : RatInterval) (hconc_ok : concav512_ok B rBox = true)
    {ρ x y : ℝ} (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y ≤
      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc x y) := fun z hz =>
      (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
        (lt_of_lt_of_le hx0 hz.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y,
        HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
          (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
      hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hx0 hz.1)
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
      (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) hlt hcont hderiv
    have hη_neg : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η < 0 :=
      concav512_deriv2_neg B rBox hconc_ok hband hρ_mem hρ_abs (lt_trans hx0 hη.1) (lt_trans hη.2 hy1)
    have hden : 0 < y - x := sub_pos.mpr hlt
    have heq : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) y -
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x =
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) η * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hden.ne']
    nlinarith

private lemma evalUBasis_one_sub_ge_of_deriv_ub'
    (B : MidRhoBasis) (rBox : RatInterval)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {ρ δ t u1Hi : ℝ}
    (hband : B.rhoLoR < B.rhoHiR) (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht0 : 0 ≤ t) (htδ : t ≤ δ)
    (hu1 : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (1 - δ) ≤ u1Hi) :
    1 - u1Hi * t ≤ evalUBasis B ρ (1 - t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [evalUBasis_one]
  · have h1t_lt1 : 1 - t < 1 := by linarith
    have h1t_pos : 0 < 1 - t := by linarith
    have hcont : ContinuousOn (evalUBasis B ρ) (Set.Icc (1 - t) 1) := by
      refine (continuousOn_evalU _ _ _ _ ?_).mono (fun z hz => ⟨by linarith [hz.1], hz.2⟩)
      intro q hqm
      unfold MidRhoBasis.powersQ at hqm
      rw [List.mem_map] at hqm
      rcases hqm with ⟨p, hp, rfl⟩
      rw [dyadicToRat_cast]; unfold dyadicToReal
      exact div_pos (by exact_mod_cast hq p hp) (by positivity)
    have hderiv : ∀ z ∈ Set.Ioo (1 - t) 1,
        HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
      hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans h1t_pos hz.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (evalUBasis B ρ)
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) h1t_lt1 hcont hderiv
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1δ_le_ξ : 1 - δ ≤ ξ := by linarith [hξ.1]
    have hU'_le : evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ ≤ u1Hi :=
      le_trans (evalU'_antitone_on_Ioo' B rBox hconc_ok hband hρ_mem hρ_abs h1δ_pos h1δ_le_ξ hξ.2) hu1
    have heq : 1 - evalUBasis B ρ (1 - t) =
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * t := by
      have h1 : 1 - (1 - t) = t := by ring
      have hU1 : evalUBasis B ρ 1 = 1 := evalUBasis_one B ρ
      rw [hslope, h1, div_mul_cancel₀ _ ht_pos.ne', hU1]
    nlinarith

private lemma rpow_tangent_le {q m y : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm : 0 < m) (hy : 0 < y) :
    y ^ q ≤ m ^ q + q * m ^ (q - 1) * (y - m) := by
  rcases lt_trichotomy y m with hlt | rfl | hgt
  · have hderiv : ∀ z ∈ Set.Ioo y m, HasDerivAt (fun x : ℝ => x ^ q) (q * z ^ (q - 1)) z :=
      fun z hz => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hy hz.1).ne')
    have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc y m) :=
      ContinuousOn.rpow_const continuousOn_id (fun z hz => Or.inl (lt_of_lt_of_le hy hz.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q)
      (fun z => q * z ^ (q - 1)) hlt hcont hderiv
    have hξ_pos : 0 < ξ := lt_trans hy hξ.1
    have hpow_le : m ^ (q - 1) ≤ ξ ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    have hmul : q * m ^ (q - 1) ≤ q * ξ ^ (q - 1) := mul_le_mul_of_nonneg_left hpow_le hq0
    have hden : 0 < m - y := sub_pos.mpr hlt
    have heq : m ^ q - y ^ q = q * ξ ^ (q - 1) * (m - y) := by
      rw [hslope, div_mul_cancel₀ _ hden.ne']
    nlinarith
  · simp
  · have hderiv : ∀ z ∈ Set.Ioo m y, HasDerivAt (fun x : ℝ => x ^ q) (q * z ^ (q - 1)) z :=
      fun z hz => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm hz.1).ne')
    have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc m y) :=
      ContinuousOn.rpow_const continuousOn_id (fun z hz => Or.inl (lt_of_lt_of_le hm hz.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q)
      (fun z => q * z ^ (q - 1)) hgt hcont hderiv
    have hpow_le : ξ ^ (q - 1) ≤ m ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hm hξ.1.le (by linarith)
    have hmul : q * ξ ^ (q - 1) ≤ q * m ^ (q - 1) := mul_le_mul_of_nonneg_left hpow_le hq0
    have hden : 0 < y - m := sub_pos.mpr hgt
    have heq : y ^ q - m ^ q = q * ξ ^ (q - 1) * (y - m) := by
      rw [hslope, div_mul_cancel₀ _ hden.ne']
    nlinarith

private lemma ratInterval_cast_bounds (I : RatInterval) {x : ℝ} (hx : I.mem x) :
    (((I.loN : ℚ) / (I.loD : ℚ) : ℚ) : ℝ) ≤ x ∧ x ≤ (((I.hiN : ℚ) / (I.hiD : ℚ) : ℚ) : ℝ) := by
  unfold RatInterval.mem at hx
  push_cast
  exact hx

private def ratIntervalOfQ (lo hi : ℚ) : RatInterval :=
  { loN := lo.num, loD := lo.den, hiN := hi.num, hiD := hi.den }

private lemma ratIntervalOfQ_mem {lo hi : ℚ} {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (ratIntervalOfQ lo hi).mem x := by
  unfold ratIntervalOfQ RatInterval.mem
  dsimp only
  rw [← Rat.cast_def, ← Rat.cast_def]
  exact ⟨hlo, hhi⟩

private def mk1mRatPoint (q : ℚ) : RatInterval :=
  ratIntervalOfQ (1 - q) (1 - q)

private lemma mk1mRatPoint_mem (q : ℚ) : (mk1mRatPoint q).mem (1 - (q : ℝ)) := by
  apply ratIntervalOfQ_mem <;> push_cast <;> exact le_rfl

private def mkProdRatInterval (a b : RatInterval) : RatInterval :=
  let al := (a.loN : ℚ) / (a.loD : ℚ)
  let bl := (b.loN : ℚ) / (b.loD : ℚ)
  let ah := (a.hiN : ℚ) / (a.hiD : ℚ)
  let bh := (b.hiN : ℚ) / (b.hiD : ℚ)
  ratIntervalOfQ (al * bl) (ah * bh)

private lemma mkProdRatInterval_mem {a b : RatInterval} {x y : ℝ}
    (ha : a.mem x) (hb : b.mem y) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hal0 : 0 ≤ (a.loN : ℚ) / (a.loD : ℚ)) (hbl0 : 0 ≤ (b.loN : ℚ) / (b.loD : ℚ)) :
    (mkProdRatInterval a b).mem (x * y) := by
  unfold mkProdRatInterval
  apply ratIntervalOfQ_mem
  · push_cast
    have hax := ratInterval_cast_bounds a ha
    have hby := ratInterval_cast_bounds b hb
    push_cast at hax hby
    have hblR : (0 : ℝ) ≤ ((b.loN : ℚ) / (b.loD : ℚ) : ℝ) := by exact_mod_cast hbl0
    push_cast at hblR
    exact mul_le_mul hax.1 hby.1 hblR hx0
  · push_cast
    have hax := ratInterval_cast_bounds a ha
    have hby := ratInterval_cast_bounds b hb
    push_cast at hax hby
    have halR : (0 : ℝ) ≤ ((a.loN : ℚ) / (a.loD : ℚ) : ℝ) := by exact_mod_cast hal0
    push_cast at halR
    exact mul_le_mul hax.2 hby.2 hy0 (le_trans halR (le_trans hax.1 hax.2))

private def mkMid1PlusHalfInterval (rBox : RatInterval) : RatInterval :=
  let rl := (rBox.loN : ℚ) / (rBox.loD : ℚ)
  let rh := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
  ratIntervalOfQ ((1 + rl) / 2) ((1 + rh) / 2)

private lemma mkMid1PlusHalfInterval_mem {rBox : RatInterval} {r : ℝ} (hr : rBox.mem r) :
    (mkMid1PlusHalfInterval rBox).mem ((1 + r) / 2) := by
  unfold mkMid1PlusHalfInterval
  apply ratIntervalOfQ_mem <;> push_cast <;> have h := ratInterval_cast_bounds rBox hr <;> push_cast at h <;> linarith

private def ratIntervalsCover (loTarget hiTarget : ℚ) : List RatInterval → Bool
  | [] => false
  | [b] =>
    let lo := (b.loN : ℚ) / (b.loD : ℚ)
    let hi := (b.hiN : ℚ) / (b.hiD : ℚ)
    !(Nat.beq b.loD 0) && !(Nat.beq b.hiD 0) && decide (lo ≤ loTarget ∧ lo ≤ hi ∧ hiTarget ≤ hi)
  | b :: rest =>
    let lo := (b.loN : ℚ) / (b.loD : ℚ)
    let hi := (b.hiN : ℚ) / (b.hiD : ℚ)
    !(Nat.beq b.loD 0) && !(Nat.beq b.hiD 0) && decide (lo ≤ loTarget ∧ lo ≤ hi) &&
      ratIntervalsCover (if loTarget < hi then hi else loTarget) hiTarget rest

private lemma ratIntervalsCover_mem :
    ∀ (l : List RatInterval) (loTarget hiTarget : ℚ) {x : ℝ},
      (loTarget : ℝ) ≤ x → x ≤ (hiTarget : ℝ) →
      ratIntervalsCover loTarget hiTarget l = true →
      ∃ b ∈ l, b.mem x
  | [], _, _, _, _, _, h => by simp [ratIntervalsCover] at h
  | [b], loT, hiT, x, hx0, hx1, h => by
    unfold ratIntervalsCover at h
    have hbds := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    refine ⟨b, by simp, ?_⟩
    unfold RatInterval.mem
    have hlo : (((b.loN : ℚ) / (b.loD : ℚ) : ℚ) : ℝ) ≤ (loT : ℝ) := by exact_mod_cast hbds.1
    have hhi : (hiT : ℝ) ≤ (((b.hiN : ℚ) / (b.hiD : ℚ) : ℚ) : ℝ) := by exact_mod_cast hbds.2.2
    push_cast at hlo hhi
    exact ⟨le_trans hlo hx0, le_trans hx1 hhi⟩
  | b :: c :: rest, loT, hiT, x, hx0, hx1, h => by
    unfold ratIntervalsCover at h
    have hp := (Bool.and_eq_true _ _).mp h
    have hp1 := (Bool.and_eq_true _ _).mp hp.1
    have hbds := of_decide_eq_true hp1.2
    have hlo : (((b.loN : ℚ) / (b.loD : ℚ) : ℚ) : ℝ) ≤ (loT : ℝ) := by exact_mod_cast hbds.1
    push_cast at hlo
    by_cases hx_hi : x ≤ (b.hiN : ℝ) / (b.hiD : ℝ)
    · exact ⟨b, by simp, ⟨le_trans hlo hx0, hx_hi⟩⟩
    · have hx_gt : ((b.hiN : ℚ) / (b.hiD : ℚ) : ℝ) < x := by push_cast; linarith
      have hx_next : ((if loT < (b.hiN : ℚ) / (b.hiD : ℚ) then (b.hiN : ℚ) / (b.hiD : ℚ) else loT : ℚ) : ℝ) ≤ x := by
        split_ifs
        · push_cast; exact hx_gt.le
        · exact hx0
      rcases ratIntervalsCover_mem (c :: rest) _ hiT hx_next hx1 hp.2 with ⟨b', hb'm, hb'x⟩
      exact ⟨b', by simp [hb'm], hb'x⟩

private def subRatInterval (lo hi : ℚ) (n i : Nat) : RatInterval :=
  let a := lo + (hi - lo) * (i : ℚ) / (n : ℚ)
  let b := lo + (hi - lo) * ((i + 1 : ℕ) : ℚ) / (n : ℚ)
  { loN := a.num, loD := a.den, hiN := b.num, hiD := b.den }

private lemma subRatInterval_covers {lo hi : ℚ} {n : Nat} (hn : 0 < n) (hle : lo ≤ hi)
    {x : ℝ} (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ)) :
    ∃ i ∈ List.range n, (subRatInterval lo hi n i).mem x := by
  by_cases hlt : lo = hi
  · refine ⟨0, List.mem_range.mpr hn, ?_⟩
    subst hlt
    unfold subRatInterval RatInterval.mem
    dsimp only
    rw [← Rat.cast_def, ← Rat.cast_def]
    have h0 : lo + (lo - lo) * ((0 : ℕ) : ℚ) / (n : ℚ) = lo := by ring
    have h1 : lo + (lo - lo) * ((0 + 1 : ℕ) : ℚ) / (n : ℚ) = lo := by ring
    rw [h0, h1]
    exact ⟨hx_lo, hx_hi⟩
  · have hlt_q : lo < hi := lt_of_le_of_ne hle hlt
    have hlt_r : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt_q
    have hdiff_pos : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := sub_pos.mpr hlt_r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set t : ℝ := (x - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) * (n : ℝ)
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have ht_le : t ≤ (n : ℝ) := by
      dsimp [t]
      have h1 : (x - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) ≤ 1 :=
        (div_le_one hdiff_pos).mpr (by linarith)
      nlinarith
    set k : Nat := Nat.floor t
    set i : Nat := min (n - 1) k
    have hi_lt : i < n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn (by norm_num))
    refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
    unfold subRatInterval RatInterval.mem
    dsimp only
    rw [← Rat.cast_def, ← Rat.cast_def]
    push_cast
    have hx_eq : x = (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * t / (n : ℝ) := by
      dsimp [t]
      field_simp [hdiff_pos.ne', hn_pos.ne']
      ring
    have h_bounds : (i : ℝ) ≤ t ∧ t ≤ ((i + 1 : ℕ) : ℝ) := by
      by_cases hk : k < n
      · have hik : i = k := min_eq_right (Nat.le_pred_of_lt hk)
        rw [hik]
        exact ⟨Nat.floor_le ht_nn, (Nat.lt_floor_add_one t).le.trans (by push_cast; rfl)⟩
      · have hk_ge : n ≤ k := Nat.le_of_not_lt hk
        have hik : i = n - 1 := min_eq_left (by omega)
        have hn_eq : ((i + 1 : ℕ) : ℝ) = (n : ℝ) := by
          rw [hik, Nat.sub_add_cancel hn]
        have hn_le_t : (n : ℝ) ≤ t := by
          have h1 : ((n : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          exact h1.trans (Nat.floor_le ht_nn)
        have ht_eq : t = (n : ℝ) := le_antisymm ht_le hn_le_t
        rw [hn_eq, ht_eq]
        have him1 : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi_lt.le
        exact ⟨him1, le_rfl⟩
    rw [hx_eq]
    constructor
    · have := h_bounds.1
      nlinarith [div_pos hdiff_pos hn_pos, show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * (i : ℝ) / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * (i : ℝ) from by ring,
        show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * t / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * t from by ring]
    · have := h_bounds.2
      have hi1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      nlinarith [div_pos hdiff_pos hn_pos, show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * t / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * t from by ring,
        show (lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * ((i : ℝ) + 1) / (n : ℝ) =
        (lo : ℝ) + (((hi : ℝ) - (lo : ℝ)) / (n : ℝ)) * ((i : ℝ) + 1) from by ring]

end Helpers

/-! ### 1. Factored Small-Origin Polar Cover (`smallOriginPolar_ok` / `smallOriginPolar_sound`) -/

section SmallOriginPolar

/-- Factored remainder `(U(c) - th0 * c^{q0}) / c^{qRef}` (valid for all `c ≥ 0` when
    `0 < q0 < qRef ≤ 1` and `∀ q ∈ qrest, qRef ≤ q`). -/
noncomputable def uRemOverQRef (q0 qRef : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal c : ℝ) : ℝ :=
  let t2 := evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal
  let chIdx := ((List.range mMax).map (· + 1)).zip (thRest.drop qrest.length)
  let c1mqRef := c ^ (1 - (qRef : ℝ))
  c1mqRef * (1 - th0 + t2 * (1 - c)) +
    ((qrest.zip thRest).map (fun p => p.2 * (c ^ ((p.1 : ℝ) - (qRef : ℝ)) - c1mqRef))).sum +
    (chIdx.map (fun p => p.2 * ((c1mqRef * (1 - c)) * chebT p.1 (1 - 2 * c)))).sum

lemma evalU_eq_lead_add_qRef (q0 qRef : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal : ℝ)
    (hq0 : (0 : ℝ) < (q0 : ℝ)) (hqRef : (0 : ℝ) < (qRef : ℝ))
    (hq_rest : ∀ q ∈ qrest, (0 : ℝ) < (q : ℝ))
    {c : ℝ} (hc : 0 ≤ c) :
    evalU (q0 :: qrest) mMax (th0 :: thRest) hVal c =
      th0 * c ^ (q0 : ℝ) + c ^ (qRef : ℝ) * uRemOverQRef q0 qRef qrest mMax th0 thRest hVal c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [evalU_zero (q0 :: qrest) mMax (th0 :: thRest) hVal (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hr
      · exact hq0
      · exact hq_rest q hr)]
    simp [Real.zero_rpow hq0.ne', Real.zero_rpow hqRef.ne']
  · rw [evalU_eq_evalUT2]
    unfold uRemOverQRef phiBasisPower phiBasisCheb
    dsimp only
    have hmul : ∀ a b d : ℝ, c ^ (qRef : ℝ) * (a + b + d) =
        c ^ (qRef : ℝ) * a + c ^ (qRef : ℝ) * b + c ^ (qRef : ℝ) * d := fun _ _ _ => by ring
    rw [hmul, ← sum_map_const_mul', ← sum_map_const_mul']
    have hc1m : c ^ (qRef : ℝ) * c ^ (1 - (qRef : ℝ)) = c := by
      rw [← Real.rpow_add hc_pos]
      have : (qRef : ℝ) + (1 - (qRef : ℝ)) = 1 := by ring
      rw [this, Real.rpow_one]
    have hlead : c ^ (qRef : ℝ) * (c ^ (1 - (qRef : ℝ)) * (1 - th0 +
        evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal * (1 - c))) =
        c * (1 - th0 + evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal * (1 - c)) := by
      calc c ^ (qRef : ℝ) * (c ^ (1 - (qRef : ℝ)) * (1 - th0 +
            evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal * (1 - c)))
          = (c ^ (qRef : ℝ) * c ^ (1 - (qRef : ℝ))) * (1 - th0 +
            evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal * (1 - c)) := by ring
        _ = _ := by rw [hc1m]
    have hpw :
        ((qrest.zip thRest).map (fun p => c ^ (qRef : ℝ) *
          (p.2 * (c ^ ((p.1 : ℝ) - (qRef : ℝ)) - c ^ (1 - (qRef : ℝ)))))).sum =
        ((qrest.zip thRest).map (fun p => p.2 * (c ^ (p.1 : ℝ) - c))).sum := by
      congr 1; apply List.map_congr_left; intro p _
      have hr : c ^ (qRef : ℝ) * c ^ ((p.1 : ℝ) - (qRef : ℝ)) = c ^ (p.1 : ℝ) := by
        rw [← Real.rpow_add hc_pos]; ring_nf
      calc c ^ (qRef : ℝ) * (p.2 * (c ^ ((p.1 : ℝ) - (qRef : ℝ)) - c ^ (1 - (qRef : ℝ))))
          = p.2 * (c ^ (qRef : ℝ) * c ^ ((p.1 : ℝ) - (qRef : ℝ)) - c ^ (qRef : ℝ) * c ^ (1 - (qRef : ℝ))) := by ring
        _ = p.2 * (c ^ (p.1 : ℝ) - c) := by rw [hr, hc1m]
    have hch :
        ((((List.range mMax).map (· + 1)).zip (thRest.drop qrest.length)).map
          (fun p => c ^ (qRef : ℝ) * (p.2 * (c ^ (1 - (qRef : ℝ)) * (1 - c) * chebT p.1 (1 - 2 * c))))).sum =
        ((((List.range mMax).map (· + 1)).zip ((th0 :: thRest).drop (q0 :: qrest).length)).map
          (fun p => p.2 * (c * (1 - c) * chebT p.1 (1 - 2 * c)))).sum := by
      simp only [List.length_cons, List.drop_succ_cons]
      congr 1; apply List.map_congr_left; intro p _
      calc c ^ (qRef : ℝ) * (p.2 * (c ^ (1 - (qRef : ℝ)) * (1 - c) * chebT p.1 (1 - 2 * c)))
          = p.2 * ((c ^ (qRef : ℝ) * c ^ (1 - (qRef : ℝ))) * (1 - c) * chebT p.1 (1 - 2 * c)) := by ring
        _ = p.2 * (c * (1 - c) * chebT p.1 (1 - 2 * c)) := by rw [hc1m]
    rw [hlead, hpw, hch]
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    ring

/-- Remainder `(U(c) - th0 * c^{q0} - (1 - th0) * c) / c^{qRef}` (valid for all `c ≥ 0`
    when `0 < q0 < qRef ≤ 1` and `∀ q ∈ qrest, qRef ≤ q`). -/
noncomputable def uRemNoC1OverQRef (q0 qRef : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal c : ℝ) : ℝ :=
  let t2 := evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal
  let chIdx := ((List.range mMax).map (· + 1)).zip (thRest.drop qrest.length)
  let c1mqRef := c ^ (1 - (qRef : ℝ))
  c1mqRef * (t2 * (1 - c)) +
    ((qrest.zip thRest).map (fun p => p.2 * (c ^ ((p.1 : ℝ) - (qRef : ℝ)) - c1mqRef))).sum +
    (chIdx.map (fun p => p.2 * ((c1mqRef * (1 - c)) * chebT p.1 (1 - 2 * c)))).sum

lemma uRemOverQRef_eq_add_noC1 (q0 qRef : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal c : ℝ) :
    uRemOverQRef q0 qRef qrest mMax th0 thRest hVal c =
      c ^ (1 - (qRef : ℝ)) * (1 - th0) +
        uRemNoC1OverQRef q0 qRef qrest mMax th0 thRest hVal c := by
  unfold uRemOverQRef uRemNoC1OverQRef
  ring

lemma evalU_eq_lead_add_c_add_qRef (q0 qRef : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal : ℝ)
    (hq0 : (0 : ℝ) < (q0 : ℝ)) (hqRef : (0 : ℝ) < (qRef : ℝ))
    (hq_rest : ∀ q ∈ qrest, (0 : ℝ) < (q : ℝ))
    {c : ℝ} (hc : 0 ≤ c) :
    evalU (q0 :: qrest) mMax (th0 :: thRest) hVal c =
      th0 * c ^ (q0 : ℝ) + (1 - th0) * c +
        c ^ (qRef : ℝ) * uRemNoC1OverQRef q0 qRef qrest mMax th0 thRest hVal c := by
  rw [evalU_eq_lead_add_qRef q0 qRef qrest mMax th0 thRest hVal hq0 hqRef hq_rest hc,
    uRemOverQRef_eq_add_noC1]
  have hpow_c : c ^ (qRef : ℝ) * c ^ (1 - (qRef : ℝ)) = c := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [Real.zero_rpow hqRef.ne']
    · rw [← Real.rpow_add hc_pos]
      have : (qRef : ℝ) + (1 - (qRef : ℝ)) = 1 := by ring
      rw [this, Real.rpow_one]
  calc
    th0 * c ^ (q0 : ℝ) +
        c ^ (qRef : ℝ) * (c ^ (1 - (qRef : ℝ)) * (1 - th0) +
          uRemNoC1OverQRef q0 qRef qrest mMax th0 thRest hVal c)
        = th0 * c ^ (q0 : ℝ) + (c ^ (qRef : ℝ) * c ^ (1 - (qRef : ℝ))) * (1 - th0) +
            c ^ (qRef : ℝ) * uRemNoC1OverQRef q0 qRef qrest mMax th0 thRest hVal c := by ring
    _ = th0 * c ^ (q0 : ℝ) + (1 - th0) * c +
          c ^ (qRef : ℝ) * uRemNoC1OverQRef q0 qRef qrest mMax th0 thRest hVal c := by
        rw [hpow_c]; ring

/-- `Ball48` enclosure of `uRemOverQRef` given `bt2`. -/
def bURemOverQRefOfT2 (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 bc : Ball48) (pRef : Nat × Nat) : Ball48 :=
  match powers, bTh with
  | _ :: prest, bth0 :: bthRest =>
    let c1mqRef := bPowDyadicDiff bc (1, 0) pRef
    let bc1m := bSub b1 bc
    let lead := bMul c1mqRef (bAdd (bSub b1 bth0) (bMul bt2 bc1m))
    let pwRest := bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bPowDyadicDiff bc pt.1 pRef) c1mqRef))
    let chTh := (bthRest.drop prest.length).take mMax
    let bx := bSub b1 (bMul b2 bc)
    let b2x := bMul b2 bx
    let bw := bMul c1mqRef bc1m
    let chSum := bChebWeightedSum b2x bw chTh b1 bx b0
    bAdd lead (bAdd pwRest chSum)
  | _, _ => b0

/-- `Ball48` enclosure of `uRemNoC1OverQRef` given `bt2` (without the `(1 - th0)` linear term). -/
def bURemOverQRefNoC1OfT2 (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 bc : Ball48) (pRef : Nat × Nat) : Ball48 :=
  match powers, bTh with
  | _ :: prest, _ :: bthRest =>
    let c1mqRef := bPowDyadicDiff bc (1, 0) pRef
    let bc1m := bSub b1 bc
    let lead := bMul c1mqRef (bMul bt2 bc1m)
    let pwRest := bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bPowDyadicDiff bc pt.1 pRef) c1mqRef))
    let chTh := (bthRest.drop prest.length).take mMax
    let bx := bSub b1 (bMul b2 bc)
    let b2x := bMul b2 bx
    let bw := bMul c1mqRef bc1m
    let chSum := bChebWeightedSum b2x bw chTh b1 bx b0
    bAdd lead (bAdd pwRest chSum)
  | _, _ => b0

private lemma bURemTail_core_sound (prest : List (Nat × Nat)) (mMax : Nat)
    (pRef : Nat × Nat) {c0 c1 c2 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2)
    {bthRest : List Ball48} {thRest : List ℝ}
    (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {c1mqRef pwRest chSum : Ball48}
    (hc1mq : c1mqRef.contains (c ^ (1 - (dyadicToRat pRef : ℝ))))
    (hpw_eq : pwRest = bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bPowDyadicDiff bc pt.1 pRef) c1mqRef)))
    (hch_eq' : chSum = bChebWeightedSum (bMul c2 (bSub c1 (bMul c2 bc)))
      (bMul c1mqRef (bSub c1 bc)) ((bthRest.drop prest.length).take mMax) c1 (bSub c1 (bMul c2 bc)) c0)
    (hok : (bAdd pwRest chSum).ok = true) :
    (bAdd pwRest chSum).contains
      ((((prest.map dyadicToRat).zip thRest).map
        (fun p => p.2 * (c ^ ((p.1 : ℝ) - (dyadicToRat pRef : ℝ)) - c ^ (1 - (dyadicToRat pRef : ℝ))))).sum +
       ((((List.range mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * (c ^ (1 - (dyadicToRat pRef : ℝ)) * (1 - c) * chebT p.1 (1 - 2 * c)))).sum) := by
  subst hpw_eq hch_eq'
  have haR := bAdd_ok_imp hok
  have hpw := bZipSum_sound' prest bthRest thRest hthRest
    (fun p => bSub (bPowDyadicDiff bc p pRef) c1mqRef)
    (fun q => c ^ ((q : ℝ) - (dyadicToRat pRef : ℝ)) - c ^ (1 - (dyadicToRat pRef : ℝ)))
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hp := bPowDyadicDiff_sound p pRef hc hc_nn hs'.1
      have hres := bSub_sound hp hc1mq hpok
      simpa [dyadicToRat_cast] using hres)
    haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) :=
    forall₂_take' mMax (forall₂_drop' prest.length hthRest)
  have hbx : (bSub c1 (bMul c2 bc)).ok = true → (bSub c1 (bMul c2 bc)).contains (1 - 2 * c) := by
    intro hbx_ok
    exact bSub_sound hc1 (bMul_sound hc2 hc (bSub_ok_imp hbx_ok).2) hbx_ok
  have hb2x : (bMul c2 (bSub c1 (bMul c2 bc))).ok = true →
      (bMul c2 (bSub c1 (bMul c2 bc))).contains (2 * (1 - 2 * c)) := by
    intro hb2x_ok
    exact bMul_sound hc2 (hbx (bMul_ok_imp hb2x_ok).2) hb2x_ok
  have hbw : (bMul c1mqRef (bSub c1 bc)).ok = true →
      (bMul c1mqRef (bSub c1 bc)).contains (c ^ (1 - (dyadicToRat pRef : ℝ)) * (1 - c)) := by
    intro hbw_ok
    have h1mc' := bSub_sound hc1 hc (bMul_ok_imp hbw_ok).2
    exact bMul_sound hc1mq h1mc' hbw_ok
  have hch := bChebWeightedSum_sound hb2x hbw
    ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) hch_fa
    0 c1 (bSub c1 (bMul c2 bc)) c0 0
    (fun _ => by simpa [chebT] using hc1)
    (fun hbx_ok => by simpa [chebT] using hbx hbx_ok)
    hc0 haR.2
  have hch_eq :
      0 + (((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1)).zip
        ((thRest.drop prest.length).take mMax) |>.map
        (fun p => p.2 * (c ^ (1 - (dyadicToRat pRef : ℝ)) * (1 - c) * chebT p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * (c ^ (1 - (dyadicToRat pRef : ℝ)) * (1 - c) * chebT p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take' mMax 1]
    simp
  rw [hch_eq] at hch
  exact bAdd_sound hpw hch hok

private lemma bURemOverQRefOfT2_core_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    (pRef : Nat × Nat) {c0 c1 c2 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {c1mqRef lead pwRest chSum res : Ball48}
    (hc1mq_eq : c1mqRef = bPowDyadicDiff bc (1, 0) pRef)
    (hlead_eq : lead = bMul c1mqRef (bAdd (bSub c1 bth0) (bMul bt2 (bSub c1 bc))))
    (hpw_eq : pwRest = bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bPowDyadicDiff bc pt.1 pRef) c1mqRef)))
    (hch_eq' : chSum = bChebWeightedSum (bMul c2 (bSub c1 (bMul c2 bc)))
      (bMul c1mqRef (bSub c1 bc)) ((bthRest.drop prest.length).take mMax) c1 (bSub c1 (bMul c2 bc)) c0)
    (hres_eq : res = bAdd lead (bAdd pwRest chSum))
    (hok : res.ok = true) :
    res.contains (uRemOverQRef (dyadicToRat p0) (dyadicToRat pRef) (prest.map dyadicToRat) mMax
      th0 thRest hVal c) := by
  subst hres_eq hlead_eq
  have ha := bAdd_ok_imp hok
  have hmL := bMul_ok_imp ha.1
  have haL := bAdd_ok_imp hmL.2
  have hmT2 := bMul_ok_imp haL.2
  have hc1mq_ok : c1mqRef.ok = true := hmL.1
  have hc1mq_raw := hc1mq_eq ▸ bPowDyadicDiff_sound (1, 0) pRef hc hc_nn (hc1mq_eq ▸ hc1mq_ok)
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  have hc1mq : c1mqRef.contains (c ^ (1 - (dyadicToRat pRef : ℝ))) := by
    rw [dyadicToRat_cast, ← hdy1]; exact hc1mq_raw
  have h1mc : (bSub c1 bc).contains (1 - c) := bSub_sound hc1 hc hmT2.2
  have hlead_c := bMul_sound hc1mq
    (bAdd_sound (bSub_sound hc1 hth0 haL.1) (bMul_sound ht2 h1mc haL.2) hmL.2) ha.1
  have htail := bURemTail_core_sound prest mMax pRef hc0 hc1 hc2 hthRest hc hc_nn
    hc1mq hpw_eq hch_eq' ha.2
  have hres := bAdd_sound hlead_c htail hok
  unfold uRemOverQRef
  simpa only [List.map_cons, mul_assoc, add_assoc] using hres

theorem bURemOverQRefOfT2_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    (pRef : Nat × Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bURemOverQRefOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc pRef).ok = true) :
    (bURemOverQRefOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc pRef).contains
      (uRemOverQRef (dyadicToRat p0) (dyadicToRat pRef) (prest.map dyadicToRat) mMax
        th0 thRest hVal c) :=
  bURemOverQRefOfT2_core_sound p0 prest mMax pRef b0_sound b1_sound b2_sound
    hth0 hthRest ht2 hc hc_nn rfl rfl rfl rfl rfl hok

private lemma bURemOverQRefNoC1OfT2_core_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    (pRef : Nat × Nat) {c0 c1 c2 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2)
    (bth0 : Ball48) {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {c1mqRef lead pwRest chSum res : Ball48}
    (hc1mq_eq : c1mqRef = bPowDyadicDiff bc (1, 0) pRef)
    (hlead_eq : lead = bMul c1mqRef (bMul bt2 (bSub c1 bc)))
    (hpw_eq : pwRest = bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bPowDyadicDiff bc pt.1 pRef) c1mqRef)))
    (hch_eq' : chSum = bChebWeightedSum (bMul c2 (bSub c1 (bMul c2 bc)))
      (bMul c1mqRef (bSub c1 bc)) ((bthRest.drop prest.length).take mMax) c1 (bSub c1 (bMul c2 bc)) c0)
    (hres_eq : res = bAdd lead (bAdd pwRest chSum))
    (hok : res.ok = true) :
    res.contains (uRemNoC1OverQRef (dyadicToRat p0) (dyadicToRat pRef) (prest.map dyadicToRat) mMax
      th0 thRest hVal c) := by
  subst hres_eq hlead_eq
  have ha := bAdd_ok_imp hok
  have hmL := bMul_ok_imp ha.1
  have hmT2 := bMul_ok_imp hmL.2
  have hc1mq_ok : c1mqRef.ok = true := hmL.1
  have hc1mq_raw := hc1mq_eq ▸ bPowDyadicDiff_sound (1, 0) pRef hc hc_nn (hc1mq_eq ▸ hc1mq_ok)
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  have hc1mq : c1mqRef.contains (c ^ (1 - (dyadicToRat pRef : ℝ))) := by
    rw [dyadicToRat_cast, ← hdy1]; exact hc1mq_raw
  have h1mc : (bSub c1 bc).contains (1 - c) := bSub_sound hc1 hc hmT2.2
  have hlead_c := bMul_sound hc1mq (bMul_sound ht2 h1mc hmL.2) ha.1
  have htail := bURemTail_core_sound prest mMax pRef hc0 hc1 hc2 hthRest hc hc_nn
    hc1mq hpw_eq hch_eq' ha.2
  have hres := bAdd_sound hlead_c htail hok
  unfold uRemNoC1OverQRef
  simpa only [List.map_cons, mul_assoc, add_assoc] using hres

theorem bURemOverQRefNoC1OfT2_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    (pRef : Nat × Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bURemOverQRefNoC1OfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc pRef).ok = true) :
    (bURemOverQRefNoC1OfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc pRef).contains
      (uRemNoC1OverQRef (dyadicToRat p0) (dyadicToRat pRef) (prest.map dyadicToRat) mMax
        th0 thRest hVal c) :=
  bURemOverQRefNoC1OfT2_core_sound p0 prest mMax pRef b0_sound b1_sound b2_sound bth0
    hthRest ht2 hc hc_nn rfl rfl rfl rfl rfl hok

/-- Interval-aware `Ball48` enclosure of `uRemOverQRef` given `bt2`. -/
def bURemOverQRefOfT2Iv (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 : Ball48) (cBox : RatInterval) (pRef : Nat × Nat) : Ball48 :=
  let bc := bClamp01 cBox.toBall
  match powers, bTh with
  | _ :: prest, bth0 :: bthRest =>
    let c1mqRef := bPowDyadicDiffIv cBox bc (1, 0) pRef
    let bc1m := bSub b1 bc
    let lead := bMul c1mqRef (bAdd (bSub b1 bth0) (bMul bt2 bc1m))
    let pwRest := bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bPowDyadicDiffIv cBox bc pt.1 pRef) c1mqRef))
    let chTh := (bthRest.drop prest.length).take mMax
    let bx := bSub b1 (bMul b2 bc)
    let b2x := bMul b2 bx
    let bw := bMul c1mqRef bc1m
    let chSum := bChebWeightedSum b2x bw chTh b1 bx b0
    bAdd lead (bAdd pwRest chSum)
  | _, _ => b0

theorem bURemOverQRefOfT2Iv_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    (pRef : Nat × Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {cBox : RatInterval} {c : ℝ} (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c) (hc_le1 : c ≤ 1)
    (hcBox_ok : cBox.toBall.ok = true)
    (hok : (bURemOverQRefOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox pRef).ok = true) :
    (bURemOverQRefOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox pRef).contains
      (uRemOverQRef (dyadicToRat p0) (dyadicToRat pRef) (prest.map dyadicToRat) mMax
        th0 thRest hVal c) := by
  unfold bURemOverQRefOfT2Iv at hok ⊢
  dsimp only at hok ⊢
  set bc := bClamp01 cBox.toBall
  have hc : bc.contains c := bClamp01_sound (cBox.toBall_sound hc_mem hcBox_ok) hc_nn hc_le1
  have ha := bAdd_ok_imp hok
  have hmL := bMul_ok_imp ha.1
  have haL := bAdd_ok_imp hmL.2
  have hmT2 := bMul_ok_imp haL.2
  have hc1mq_raw := bPowDyadicDiffIv_sound cBox (1, 0) pRef hc_mem hc hc_nn hmL.1
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  have hc1mq : (bPowDyadicDiffIv cBox bc (1, 0) pRef).contains (c ^ (1 - (dyadicToRat pRef : ℝ))) := by
    rw [dyadicToRat_cast, ← hdy1]; exact hc1mq_raw
  have h1mc : (bSub b1 bc).contains (1 - c) := bSub_sound b1_sound hc hmT2.2
  have hlead_c := bMul_sound hc1mq
    (bAdd_sound (bSub_sound b1_sound hth0 haL.1) (bMul_sound ht2 h1mc haL.2) hmL.2) ha.1
  have haR := bAdd_ok_imp ha.2
  have hpw := bZipSum_sound' prest bthRest thRest hthRest
    (fun p => bSub (bPowDyadicDiffIv cBox bc p pRef) (bPowDyadicDiffIv cBox bc (1, 0) pRef))
    (fun q => c ^ ((q : ℝ) - (dyadicToRat pRef : ℝ)) - c ^ (1 - (dyadicToRat pRef : ℝ)))
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hp := bPowDyadicDiffIv_sound cBox p pRef hc_mem hc hc_nn hs'.1
      have hres := bSub_sound hp hc1mq hpok
      simpa [dyadicToRat_cast] using hres)
    haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) :=
    forall₂_take' mMax (forall₂_drop' prest.length hthRest)
  have hbx : (bSub b1 (bMul b2 bc)).ok = true → (bSub b1 (bMul b2 bc)).contains (1 - 2 * c) := fun hbx_ok =>
    bSub_sound b1_sound (bMul_sound b2_sound hc (bSub_ok_imp hbx_ok).2) hbx_ok
  have hb2x : (bMul b2 (bSub b1 (bMul b2 bc))).ok = true →
      (bMul b2 (bSub b1 (bMul b2 bc))).contains (2 * (1 - 2 * c)) := fun hb2x_ok =>
    bMul_sound b2_sound (hbx (bMul_ok_imp hb2x_ok).2) hb2x_ok
  have hbw : (bMul (bPowDyadicDiffIv cBox bc (1, 0) pRef) (bSub b1 bc)).ok = true →
      (bMul (bPowDyadicDiffIv cBox bc (1, 0) pRef) (bSub b1 bc)).contains
        (c ^ (1 - (dyadicToRat pRef : ℝ)) * (1 - c)) := fun hbw_ok =>
    bMul_sound hc1mq (bSub_sound b1_sound hc (bMul_ok_imp hbw_ok).2) hbw_ok
  have hch := bChebWeightedSum_sound hb2x hbw
    ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) hch_fa
    0 b1 (bSub b1 (bMul b2 bc)) b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun hbx_ok => by simpa [chebT] using hbx hbx_ok)
    b0_sound haR.2
  have hch_eq :
      0 + (((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1)).zip
        ((thRest.drop prest.length).take mMax) |>.map
        (fun p => p.2 * (c ^ (1 - (dyadicToRat pRef : ℝ)) * (1 - c) * chebT p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * (c ^ (1 - (dyadicToRat pRef : ℝ)) * (1 - c) * chebT p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take' mMax 1]
    simp
  rw [hch_eq] at hch
  have hres := bAdd_sound hlead_c (bAdd_sound hpw hch ha.2) hok
  unfold uRemOverQRef
  simpa only [List.map_cons, mul_assoc, add_assoc] using hres

private lemma gTan_min_le {e0A e1A q0 rl rh r : ℝ}
    (he0A : 0 ≤ e0A) (hq0_pos : 0 ≤ q0) (hq0_le1 : q0 ≤ 1)
    (hrl0 : 0 ≤ rl) (hrl_le : rl ≤ r) (hr_le : r ≤ rh) :
    let rm := (rl + rh) / 2
    let mr := (1 + rm) / 2
    let t0 := mr ^ q0
    let t1 := (1 / 2) * q0 * mr ^ (q0 - 1)
    let gTan (x : ℝ) := e0A * x ^ q0 + e1A - (t0 + t1 * (x - rm))
    min (gTan rl) (gTan rh) ≤ e0A * r ^ q0 + e1A - ((1 + r) / 2) ^ q0 := by
  intro rm mr t0 t1 gTan
  have hmr_pos : 0 < mr := by dsimp [mr, rm]; linarith
  have hy_pos : 0 < (1 + r) / 2 := by linarith
  have htan := rpow_tangent_le hq0_pos hq0_le1 hmr_pos hy_pos
  have hdiff_eq : (1 + r) / 2 - mr = (r - rm) / 2 := by dsimp [mr]; ring
  have htan' : ((1 + r) / 2) ^ q0 ≤ t0 + t1 * (r - rm) := by
    dsimp [t0, t1]; rw [hdiff_eq] at htan; linarith
  have hconc := Real.concaveOn_rpow hq0_pos hq0_le1
  have hr_eq : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = (1 - t) * rl + t * rh := by
    by_cases h : rl = rh
    · subst h; have : r = rl := le_antisymm hr_le hrl_le; subst this; exact ⟨0, le_rfl, zero_le_one, by ring⟩
    · have hlt : rl < rh := lt_of_le_of_ne (le_trans hrl_le hr_le) h
      have hden : 0 < rh - rl := sub_pos.mpr hlt
      refine ⟨(r - rl) / (rh - rl), div_nonneg (sub_nonneg.mpr hrl_le) hden.le,
        (div_le_one hden).mpr (by linarith), ?_⟩
      field_simp [hden.ne']; ring
  rcases hr_eq with ⟨t, ht0, ht1, hreq⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hrl_mem : rl ∈ Set.Ici (0 : ℝ) := hrl0
  have hrh_mem : rh ∈ Set.Ici (0 : ℝ) := le_trans hrl0 (le_trans hrl_le hr_le)
  have hrpow_conc : (1 - t) * rl ^ q0 + t * rh ^ q0 ≤ r ^ q0 := by
    have h := hconc.2 hrl_mem hrh_mem h1t ht0 (by ring)
    simpa [smul_eq_mul, ← hreq] using h
  have hlin_g : (1 - t) * gTan rl + t * gTan rh =
      e0A * ((1 - t) * rl ^ q0 + t * rh ^ q0) + e1A - (t0 + t1 * (r - rm)) := by
    dsimp [gTan]; rw [hreq]; ring
  have hg_min : min (gTan rl) (gTan rh) ≤ (1 - t) * gTan rl + t * gTan rh := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (gTan rl) (gTan rh)) h1t
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (gTan rl) (gTan rh)) ht0
    linarith
  have he0A_conc := mul_le_mul_of_nonneg_left hrpow_conc he0A
  linarith

private def polarGTanB (p0 : Nat × Nat) (dv : DualVec7) (rlQ rhQ rEp : ℚ) : Ball48 :=
  let rm := (rlQ + rhQ) / 2
  let bm_r := bOfRatQ ((1 + rm) / 2)
  let bt0 := bPowDyadic bm_r p0.1 p0.2
  let bt1 := bMul (bMul b1_2 (bOfDyadic p0)) (bPowDyadicDiff bm_r p0 (1, 0))
  bSub (bAdd (bMul (bOfRatQ dv.e0A) (bPowDyadic (bOfRatQ rEp) p0.1 p0.2)) (bOfRatQ dv.e1A))
    (bAdd bt0 (bMul bt1 (bOfRatQ (rEp - rm))))

private lemma polarGTanB_sound (p0 : Nat × Nat) (dv : DualVec7) (rlQ rhQ rEp : ℚ)
    (hrEp : 0 ≤ (rEp : ℝ)) (hmr : 0 ≤ (((1 + (rlQ + rhQ) / 2) / 2 : ℚ) : ℝ))
    (hbr_ok : (bOfRatQ rEp).ok = true)
    (hbmr_ok : (bOfRatQ ((1 + (rlQ + rhQ) / 2) / 2)).ok = true)
    (hok : (polarGTanB p0 dv rlQ rhQ rEp).ok = true) :
    let rm := ((rlQ + rhQ) / 2 : ℝ)
    let mr := (1 + rm) / 2
    (polarGTanB p0 dv rlQ rhQ rEp).contains
      ((dv.e0A : ℝ) * (rEp : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
        (mr ^ (dyadicToRat p0 : ℝ) + (1 / 2) * (dyadicToRat p0 : ℝ) * mr ^ ((dyadicToRat p0 : ℝ) - 1) * ((rEp : ℝ) - rm))) := by
  unfold polarGTanB at hok ⊢
  dsimp only at hok ⊢
  set rmQ := (rlQ + rhQ) / 2
  set mrQ := (1 + rmQ) / 2
  have hs := bSub_ok_imp hok
  have ha1 := bAdd_ok_imp hs.1
  have hm1 := bMul_ok_imp ha1.1
  have ha2 := bAdd_ok_imp hs.2
  have hm2 := bMul_ok_imp ha2.2
  have hm3 := bMul_ok_imp hm2.1
  have hm4 := bMul_ok_imp hm3.1
  have hr_pow := bPowDyadic_sound p0.1 p0.2 (bOfRatQ_sound hbr_ok) hrEp hm1.2
  have hmr_pow := bPowDyadic_sound p0.1 p0.2 (bOfRatQ_sound hbmr_ok) hmr ha2.1
  have hmr_diff := bPowDyadicDiff_sound p0 (1, 0) (bOfRatQ_sound hbmr_ok) hmr hm3.2
  have hq0_eq : ((p0.1 : ℝ) / (2 : ℝ) ^ p0.2) = (dyadicToRat p0 : ℝ) := by
    rw [dyadicToRat_cast]; unfold dyadicToReal; push_cast; rfl
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  rw [hq0_eq] at hr_pow hmr_pow
  rw [← dyadicToRat_cast p0, hdy1] at hmr_diff
  have hl := bAdd_sound (bMul_sound (bOfRatQ_sound hm1.1) hr_pow ha1.1) (bOfRatQ_sound ha1.2) hs.1
  have ht1_c := bMul_sound (bMul_sound b1_2_sound (bOfDyadic_sound p0 hm4.2) hm3.1) hmr_diff hm2.1
  have hr_part := bAdd_sound hmr_pow (bMul_sound ht1_c (bOfRatQ_sound hm2.2) ha2.2) hs.2
  have hres := bSub_sound hl hr_part hok
  have hmr_eq : (mrQ : ℝ) = (1 + ((rlQ + rhQ) / 2 : ℝ)) / 2 := by dsimp [mrQ, rmQ]; push_cast; rfl
  have hdy_eq : dyadicToReal p0 = (dyadicToRat p0 : ℝ) := (dyadicToRat_cast p0).symm
  have hdiff_r : ((rEp - rmQ : ℚ) : ℝ) = (rEp : ℝ) - ((rlQ + rhQ) / 2 : ℝ) := by
    dsimp [rmQ]; push_cast; rfl
  rw [hmr_eq, hdy_eq, hdiff_r] at hres
  exact hres

private def polarLinAtB (dv : DualVec7) (bth0 : Ball48) (u1Hi rEp : ℚ) : Ball48 :=
  let bOneMu := bSub b1 (bOfRatQ u1Hi)
  let bLinSlope := bAdd (bSub (bOfRatQ dv.a0) (bOfRatQ dv.e0A)) (bMul (bOfRatQ dv.e0B) bOneMu)
  let bLinConst := bAdd (bSub (bOfRatQ dv.a1) (bOfRatQ dv.e1A)) (bMul (bOfRatQ dv.e1B) bOneMu)
  let bBase := bAdd (bMul bLinSlope (bOfRatQ rEp)) bLinConst
  let bThCoeff := bSub (bAdd (bMul (bOfRatQ dv.e0A) (bOfRatQ rEp)) (bOfRatQ dv.e1A))
    (bOfRatQ ((1 + rEp) / 2))
  bAdd bBase (bMul (bSub b1 bth0) bThCoeff)

private lemma polarLinAtB_sound (dv : DualVec7) (bth0 : Ball48) (th0 : ℝ)
    (hth0 : bth0.contains th0) (u1Hi rEp : ℚ)
    (hok : (polarLinAtB dv bth0 u1Hi rEp).ok = true) :
    (polarLinAtB dv bth0 u1Hi rEp).contains
      (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * (rEp : ℝ) +
        (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
       (1 - th0) * ((dv.e0A : ℝ) * (rEp : ℝ) + (dv.e1A : ℝ) - (1 + (rEp : ℝ)) / 2)) := by
  unfold polarLinAtB at hok ⊢
  dsimp only at hok ⊢
  have haTot := bAdd_ok_imp hok
  have ha := bAdd_ok_imp haTot.1
  have hm := bMul_ok_imp ha.1
  have haS := bAdd_ok_imp hm.1
  have hsS := bSub_ok_imp haS.1
  have hmS := bMul_ok_imp haS.2
  have hsMu := bSub_ok_imp hmS.2
  have haC := bAdd_ok_imp ha.2
  have hsC := bSub_ok_imp haC.1
  have hmC := bMul_ok_imp haC.2
  have hsCu := bSub_ok_imp hmC.2
  have hmTh := bMul_ok_imp haTot.2
  have hsTh := bSub_ok_imp hmTh.2
  have haTh := bAdd_ok_imp hsTh.1
  have hmTh0 := bMul_ok_imp haTh.1
  have h1muS := bSub_sound b1_sound (bOfRatQ_sound hsMu.2) hmS.2
  have h1muC := bSub_sound b1_sound (bOfRatQ_sound hsCu.2) hmC.2
  have hS := bAdd_sound (bSub_sound (bOfRatQ_sound hsS.1) (bOfRatQ_sound hsS.2) haS.1)
    (bMul_sound (bOfRatQ_sound hmS.1) h1muS haS.2) hm.1
  have hC := bAdd_sound (bSub_sound (bOfRatQ_sound hsC.1) (bOfRatQ_sound hsC.2) haC.1)
    (bMul_sound (bOfRatQ_sound hmC.1) h1muC haC.2) ha.2
  have hBase := bAdd_sound (bMul_sound hS (bOfRatQ_sound hm.2) ha.1) hC haTot.1
  have h1mth0 := bSub_sound b1_sound hth0 hmTh.1
  have hThC := bSub_sound
    (bAdd_sound (bMul_sound (bOfRatQ_sound hmTh0.1) (bOfRatQ_sound hmTh0.2) haTh.1)
      (bOfRatQ_sound haTh.2) hsTh.1)
    (bOfRatQ_sound hsTh.2) hmTh.2
  have hhalf_eq : (((1 + rEp) / 2 : ℚ) : ℝ) = (1 + (rEp : ℝ)) / 2 := by push_cast; rfl
  rw [hhalf_eq] at hThC
  exact bAdd_sound hBase (bMul_sound h1mth0 hThC haTot.2) hok

private def bChebList (b2x : Ball48) : Nat → Ball48 → Ball48 → List Ball48
  | 0, _, _ => []
  | n + 1, t0, t1 => t1 :: bChebList b2x n t1 (bSub (bMul b2x t1) t0)

private lemma bChebList_forall2 {b2x : Ball48} {x : ℝ}
    (hx : b2x.ok = true → b2x.contains (2 * x)) :
    ∀ (n m : Nat) (t0 t1 : Ball48),
      (t0.ok = true → t0.contains (chebT m x)) →
      (t1.ok = true → t1.contains (chebT (m + 1) x)) →
      List.Forall₂ (fun b r => b.ok = true → b.contains r)
        (bChebList b2x n t0 t1)
        (((List.range n).map (· + (m + 1))).map (fun k => chebT k x)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; simp [bChebList]
  | succ n ih =>
    intro m t0 t1 ht0 ht1
    have hrs : (List.range (n + 1)).map (· + (m + 1)) =
        (m + 1) :: (List.range n).map (· + (m + 2)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      omega
    rw [hrs, List.map_cons]
    refine List.Forall₂.cons ht1 (ih (m + 1) t1 (bSub (bMul b2x t1) t0) ht1 ?_)
    intro hok
    have hs := bSub_ok_imp hok
    have hm := bMul_ok_imp hs.1
    have hres := bSub_sound (bMul_sound (hx hm.1) (ht1 hm.2) hs.1) (ht0 hs.2) hok
    simpa [chebT] using hres

private def bPolarChCoeff (bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 t0 t1 tm : Ball48) : Ball48 :=
  let g0m1 := bSub (bMul bc0m1 t0) b1
  let g1m1 := bSub (bMul bc1m1 t1) b1
  let gmm1 := bSub (bMul bcmm1 tm) b1
  bAdd bL1 (bSub (bAdd (bMul be0A (bMul br g0m1)) (bMul be1A g1m1)) (bMul brm gmm1))

private def bPolarChSum (bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 : Ball48) :
    List Ball48 → List Ball48 → List Ball48 → List Ball48 → Ball48 → Ball48
  | [], _, _, _, acc => acc
  | th :: ths, t0L, t1L, tmL, acc =>
    match t0L with
    | [] => acc
    | t0 :: t0s =>
      match t1L with
      | [] => acc
      | t1 :: t1s =>
        match tmL with
        | [] => acc
        | tm :: tms =>
          let coeff := bPolarChCoeff bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 t0 t1 tm
          bPolarChSum bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 ths t0s t1s tms (bAdd acc (bMul th coeff))

private lemma bChebList_take (b2x : Ball48) :
    ∀ (k n : Nat) (t0 t1 : Ball48), k ≤ n →
      (bChebList b2x n t0 t1).take k = bChebList b2x k t0 t1
  | 0, n, t0, t1, _ => by cases n <;> simp [bChebList]
  | k + 1, 0, _, _, hk => by omega
  | k + 1, n + 1, t0, t1, hk => by
    simp only [bChebList, List.take_succ_cons]
    congr 1
    exact bChebList_take b2x k n t1 (bSub (bMul b2x t1) t0) (by omega)

private lemma bPolarChSum_eq_take (bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 : Ball48) :
    ∀ (bTh : List Ball48) (k : Nat) (t0L t1L tmL : List Ball48) (acc : Ball48),
      bTh.length ≤ k →
      bPolarChSum bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 bTh t0L t1L tmL acc =
      bPolarChSum bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 bTh
        (t0L.take k) (t1L.take k) (tmL.take k) acc
  | [], _, _, _, _, acc, _ => by unfold bPolarChSum; rfl
  | _ :: _, 0, _, _, _, _, hk => by simp at hk
  | _ :: _, _ + 1, [], _, _, acc, _ => by unfold bPolarChSum; simp [List.take]
  | _ :: _, _ + 1, _ :: _, [], _, acc, _ => by unfold bPolarChSum; simp [List.take]
  | _ :: _, _ + 1, _ :: _, _ :: _, [], acc, _ => by unfold bPolarChSum; simp [List.take]
  | th :: ths, k + 1, t0 :: t0s, t1 :: t1s, tm :: tms, acc, hk => by
    unfold bPolarChSum
    dsimp only
    rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons]
    exact bPolarChSum_eq_take bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 ths k t0s t1s tms
      (bAdd acc (bMul th (bPolarChCoeff bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 t0 t1 tm)))
      (Nat.le_of_succ_le_succ hk)

private noncomputable def polarChSumR (l1Val e0A e1A r mr c0 c1 m : ℝ) :
    List ℝ → List ℕ → ℝ → ℝ
  | th :: ths, k :: ks, acc =>
    let g0m1 := (1 - c0) * chebT k (1 - 2 * c0) - 1
    let g1m1 := (1 - c1) * chebT k (1 - 2 * c1) - 1
    let gmm1 := (1 - m) * chebT k (1 - 2 * m) - 1
    let coeff := l1Val + (e0A * (r * g0m1) + e1A * g1m1 - mr * gmm1)
    polarChSumR l1Val e0A e1A r mr c0 c1 m ths ks (acc + th * coeff)
  | _, _, acc => acc

private lemma polarChSumR_eq_sum (l1Val e0A e1A r mr c0 c1 m : ℝ) :
    ∀ (ths : List ℝ) (ks : List ℕ) (acc : ℝ),
      polarChSumR l1Val e0A e1A r mr c0 c1 m ths ks acc =
        acc + ((ks.zip ths).map (fun p => p.2 * (l1Val + (e0A * (r * ((1 - c0) * chebT p.1 (1 - 2 * c0) - 1)) +
          e1A * ((1 - c1) * chebT p.1 (1 - 2 * c1) - 1) - mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1))))).sum := by
  intro ths
  induction ths with
  | nil => intro ks acc; cases ks <;> simp [polarChSumR]
  | cons th ths ih =>
    intro ks acc
    cases ks with
    | nil => simp [polarChSumR]
    | cons k ks =>
      simp only [polarChSumR, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih ks _]
      ring

private lemma bPolarChSum_ok_imp (bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 : Ball48) :
    ∀ (bTh t0L t1L tmL : List Ball48) (acc : Ball48),
      (bPolarChSum bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 bTh t0L t1L tmL acc).ok = true →
      acc.ok = true := by
  intro bTh
  induction bTh with
  | nil => intro _ _ _ acc h; unfold bPolarChSum at h; exact h
  | cons _ _ ih =>
    intro t0L t1L tmL acc h
    cases t0L with
    | nil => unfold bPolarChSum at h; exact h
    | cons _ _ =>
      cases t1L with
      | nil => unfold bPolarChSum at h; exact h
      | cons _ _ =>
        cases tmL with
        | nil => unfold bPolarChSum at h; exact h
        | cons _ _ =>
          unfold bPolarChSum at h
          dsimp only at h
          exact (bAdd_ok_imp (ih _ _ _ _ h)).1

private lemma bPolarChSum_sound {bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 : Ball48}
    {l1Val e0A e1A r mr c0 c1 m : ℝ}
    (hL1 : bL1.contains l1Val) (he0A : be0A.contains e0A) (he1A : be1A.contains e1A)
    (hbr : br.contains r) (hbrm : brm.contains mr)
    (h1mc0 : bc0m1.ok = true → bc0m1.contains (1 - c0))
    (h1mc1 : bc1m1.ok = true → bc1m1.contains (1 - c1))
    (h1mcm : bcmm1.ok = true → bcmm1.contains (1 - m)) :
    ∀ (bTh : List Ball48) (rTh : List ℝ) (ks : List ℕ) (t0L t1L tmL : List Ball48) (acc : Ball48) (racc : ℝ),
      List.Forall₂ Ball48.contains bTh rTh →
      List.Forall₂ (fun b v => b.ok = true → b.contains v) t0L (ks.map (fun k => chebT k (1 - 2 * c0))) →
      List.Forall₂ (fun b v => b.ok = true → b.contains v) t1L (ks.map (fun k => chebT k (1 - 2 * c1))) →
      List.Forall₂ (fun b v => b.ok = true → b.contains v) tmL (ks.map (fun k => chebT k (1 - 2 * m))) →
      acc.contains racc →
      (bPolarChSum bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 bTh t0L t1L tmL acc).ok = true →
      (bPolarChSum bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 bTh t0L t1L tmL acc).contains
        (polarChSumR l1Val e0A e1A r mr c0 c1 m rTh ks racc) := by
  intro bTh
  induction bTh with
  | nil =>
    intro rTh ks t0L t1L tmL acc racc hTh _ _ _ hacc _
    cases hTh
    unfold bPolarChSum polarChSumR
    exact hacc
  | cons bth bths ih =>
    intro rTh ks t0L t1L tmL acc racc hTh ht0 ht1 htm hacc hok
    cases hTh with
    | cons hth hths =>
      rename_i rth rths
      cases ks with
      | nil =>
        cases ht0
        unfold bPolarChSum polarChSumR
        exact hacc
      | cons k ks =>
        cases ht0 with
        | cons ht0_hd ht0_tl =>
          cases ht1 with
          | cons ht1_hd ht1_tl =>
            cases htm with
            | cons htm_hd htm_tl =>
              unfold bPolarChSum bPolarChCoeff at hok ⊢
              dsimp only at hok ⊢
              have hstep_ok : (bAdd acc (bMul bth (bAdd bL1 (bSub (bAdd (bMul be0A (bMul br
                  (bSub (bMul bc0m1 _) b1))) (bMul be1A (bSub (bMul bc1m1 _) b1)))
                  (bMul brm (bSub (bMul bcmm1 _) b1)))))).ok = true :=
                bPolarChSum_ok_imp bL1 be0A be1A br brm bc0m1 bc1m1 bcmm1 bths _ _ _ _ hok
              have ha := bAdd_ok_imp hstep_ok
              have hm := bMul_ok_imp ha.2
              have hc := bAdd_ok_imp hm.2
              have hs := bSub_ok_imp hc.2
              have hae := bAdd_ok_imp hs.1
              have hm0 := bMul_ok_imp hae.1
              have hm0r := bMul_ok_imp hm0.2
              have hs0 := bSub_ok_imp hm0r.2
              have hm0c := bMul_ok_imp hs0.1
              have hm1 := bMul_ok_imp hae.2
              have hs1 := bSub_ok_imp hm1.2
              have hm1c := bMul_ok_imp hs1.1
              have hmm := bMul_ok_imp hs.2
              have hsm := bSub_ok_imp hmm.2
              have hmmc := bMul_ok_imp hsm.1
              have hg0 := bSub_sound (bMul_sound (h1mc0 hm0c.1) (ht0_hd hm0c.2) hs0.1) b1_sound hm0r.2
              have hg1 := bSub_sound (bMul_sound (h1mc1 hm1c.1) (ht1_hd hm1c.2) hs1.1) b1_sound hm1.2
              have hgm := bSub_sound (bMul_sound (h1mcm hmmc.1) (htm_hd hmmc.2) hsm.1) b1_sound hmm.2
              have hcoeff := bAdd_sound hL1
                (bSub_sound (bAdd_sound (bMul_sound he0A (bMul_sound hbr hg0 hm0.2) hae.1)
                  (bMul_sound he1A hg1 hae.2) hs.1) (bMul_sound hbrm hgm hs.2) hc.2) hm.2
              have hacc' := bAdd_sound hacc (bMul_sound hth hcoeff ha.2) hstep_ok
              simpa only [polarChSumR, List.map_cons] using ih rths ks _ _ _ _ _ hths ht0_tl ht1_tl htm_tl hacc' hok

private def bPolarPwSum (be0A be1A br brm bc1 bL1 bc1_1mp0 : Ball48)
    (ca cb : ℚ) (p0 : Nat × Nat) (prest : List (Nat × Nat)) (bthRest : List Ball48) : Ball48 :=
  bListSum ((prest.zip bthRest).map fun pt =>
    let pj := pt.1
    let bc1_pjmp0 :=
      if decide (ca = 0) then bHull b0 (bPowDyadicDiff (bOfRatQ cb) pj p0)
      else bPowDyadicDiff bc1 pj p0
    let bLr_pj := bSub (bAdd (bMul be0A (bPowDyadic br pj.1 pj.2)) be1A) (bPowDyadic brm pj.1 pj.2)
    bMul pt.2 (bSub (bMul bc1_pjmp0 bLr_pj) (bMul bc1_1mp0 bL1)))

private lemma bSqrtIter_ok_imp' : ∀ (k : Nat) {a : Ball48}, (bSqrtIter k a).ok = true → a.ok = true
  | 0, _a, h => h
  | k + 1, _a, h => bSqrtNonneg_ok_imp (bSqrtIter_ok_imp' k h)

private lemma bPowNat_ok_imp' : ∀ (n : Nat) {a : Ball48}, n ≠ 0 → (bPowNat a n).ok = true → a.ok = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro a hn0 hok
    cases n with
    | zero => exact absurd rfl hn0
    | succ r =>
      unfold bPowNat at hok
      dsimp only at hok
      by_cases heven : ((r + 1) % 2 == 0) = true
      · simp only [heven, ↓reduceIte] at hok
        have hhalf_ne : (r + 1) / 2 ≠ 0 := by
          have : (r + 1) % 2 = 0 := beq_iff_eq.mp heven
          omega
        exact ihn ((r + 1) / 2) (Nat.div_lt_self (Nat.succ_pos r) (by omega)) hhalf_ne (bSq_ok_imp hok)
      · have hf : ((r + 1) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
        exact (bMul_ok_imp hok).2

private lemma bPowDyadicDiff_b_ok_of_lt {b : Ball48} {p1 p0 : Nat × Nat}
    (hlt : (dyadicToRat p0 : ℝ) < (dyadicToRat p1 : ℝ))
    (hok : (bPowDyadicDiff b p1 p0).ok = true) : b.ok = true := by
  unfold bPowDyadicDiff at hok
  dsimp only at hok
  set k := Nat.max p1.2 p0.2
  set m1 := p1.1 * (2 ^ (k - p1.2))
  set m0 := p0.1 * (2 ^ (k - p0.2))
  have hlt_real : dyadicToReal p0 < dyadicToReal p1 := by
    rwa [← dyadicToRat_cast p0, ← dyadicToRat_cast p1]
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
  have hm_lt : m0 < m1 := by
    rw [hdy0, hdy1] at hlt_real
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hcast : (m0 : ℝ) < (m1 : ℝ) := (div_lt_div_iff_of_pos_right h2k).mp hlt_real
    exact_mod_cast hcast
  have hle : m0 ≤ m1 := hm_lt.le
  simp only [hle, ↓reduceIte] at hok
  unfold bPowDyadic at hok
  exact bSqrtIter_ok_imp' k (bPowNat_ok_imp' (m1 - m0) (by omega) hok)

private lemma bHull0PowDiff_sound (p p0 : Nat × Nat) (cb : ℚ) {c₁ : ℝ}
    (hcb_pos : 0 < (cb : ℝ)) (hc₁_nn : 0 ≤ c₁) (hc₁_le_cb : c₁ ≤ (cb : ℝ))
    (hδ_pos : 0 < (dyadicToRat p : ℝ) - (dyadicToRat p0 : ℝ))
    (hok : (bHull b0 (bPowDyadicDiff (bOfRatQ cb) p p0)).ok = true) :
    (bHull b0 (bPowDyadicDiff (bOfRatQ cb) p p0)).contains
      (c₁ ^ ((dyadicToRat p : ℝ) - (dyadicToRat p0 : ℝ))) := by
  have hok_parts := bHull_ok_imp hok
  have hcb_ok := bPowDyadicDiff_b_ok_of_lt (sub_pos.mp hδ_pos) hok_parts.2.1
  have hcb_pow := bPowDyadicDiff_sound p p0 (bOfRatQ_sound hcb_ok) hcb_pos.le hok_parts.2.1
  rw [← dyadicToRat_cast p, ← dyadicToRat_cast p0] at hcb_pow
  set δ : ℝ := (dyadicToRat p : ℝ) - (dyadicToRat p0 : ℝ)
  have hcbδ_pos : 0 < (cb : ℝ) ^ δ := Real.rpow_pos_of_pos hcb_pos δ
  set t : ℝ := c₁ ^ δ / (cb : ℝ) ^ δ
  have ht0 : 0 ≤ t := div_nonneg (Real.rpow_nonneg hc₁_nn δ) hcbδ_pos.le
  have ht1 : t ≤ 1 := (div_le_one hcbδ_pos).mpr (Real.rpow_le_rpow hc₁_nn hc₁_le_cb hδ_pos.le)
  have hconv : (1 - t) * 0 + t * (cb : ℝ) ^ δ = c₁ ^ δ := by
    dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hcbδ_pos.ne']
  rw [← hconv]
  exact bHull_sound_convex b0_sound hcb_pow ht0 ht1 hok

private def polarCheckTail (B : MidRhoBasis) (rBox rRatioBox c₁Box : RatInterval)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (bTh : List Ball48) (bth0 : Ball48) (bthRest : List Ball48) (gL gR : Ball48) : Bool :=
  let rl := (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)
  let rh := (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)
  let ca := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  let cb := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  let rmBox := mkMid1PlusHalfInterval rRatioBox
  let c0Box := mkProdRatInterval rRatioBox c₁Box
  let cmBox := mkProdRatInterval rmBox c₁Box
  let lL := polarLinAtB dv bth0 u1Hi rl
  let lR := polarLinAtB dv bth0 u1Hi rh
  let bH := bHRho rBox.toBall
  let bt2 := bEvalUT2 B.powers B.mMax bTh bH
  let bLead := bMul bth0 (bMin gL gR)
  let be0A := bOfRatQ dv.e0A
  let be1A := bOfRatQ dv.e1A
  let br := rRatioBox.toBall
  let brm := rmBox.toBall
  let bc0 := c0Box.toBall
  let bc1 := c₁Box.toBall
  let bcm := cmBox.toBall
  let bL1 := bAdd (bMul (bSub be0A b1_2) br) (bSub be1A b1_2)
  let bT2C1 := bSub (bAdd (bMul be0A (bMul br bc0)) (bMul be1A bc1)) (bMul brm bcm)
  let bT2Term := bMul bt2 (bSub bL1 bT2C1)
  let chTh := (bthRest.drop prest.length).take B.mMax
  let bx0 := bSub b1 (bMul b2 bc0)
  let bx1 := bSub b1 (bMul b2 bc1)
  let bxm := bSub b1 (bMul b2 bcm)
  let t0L := bChebList (bMul b2 bx0) chTh.length b1 bx0
  let t1L := bChebList (bMul b2 bx1) chTh.length b1 bx1
  let tmL := bChebList (bMul b2 bxm) chTh.length b1 bxm
  let bChTerm := bPolarChSum bL1 be0A be1A br brm
    (bSub b1 bc0) (bSub b1 bc1) (bSub b1 bcm) chTh t0L t1L tmL b0
  let bc1_1mp0 :=
    if decide (ca = 0) then bHull b0 (bPowDyadicDiff (bOfRatQ cb) (1, 0) p0)
    else bPowDyadicDiff bc1 (1, 0) p0
  let bPwTerm := bPolarPwSum be0A be1A br brm bc1 bL1 bc1_1mp0 ca cb p0 prest bthRest
  let bLinCoeff := bMin lL lR
  let bRemLinScaled := bAdd (bMul bc1_1mp0 (bAdd (bAdd bT2Term bChTerm) bLinCoeff)) bPwTerm
  let bConstTerm :=
    if decide (ca = 0) then b0
    else bMul (bOfRatQ dv.b) (bPowDyadicDiff bc1 (0, 0) p0)
  let bTot := bAdd bLead (bAdd bRemLinScaled bConstTerm)
  lL.ok && lR.ok && bIsNonneg bth0 && bt2.ok &&
    evalU'Bounds_ok B rBox (mk1mRatPoint cb) (-1000) u1Hi &&
    (if strict then bIsPos bTot else bIsNonneg bTot)

/-- `Ball48` check for the factored `c₁^{q₀}` small-origin polar cover on
    `(rRatioBox = [rl, rh]) × (c₁Box = [ca, cb])`. -/
def smallOriginPolar_ok (B : MidRhoBasis) (rBox rRatioBox c₁Box : RatInterval)
    (pRef : Nat × Nat) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool) : Bool :=
  match B.powers with
  | [] => false
  | p0 :: prest =>
    let q0 := dyadicToRat p0
    let qRef := dyadicToRat pRef
    let rl := (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)
    let rh := (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)
    let ca := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
    let cb := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
    let rmBox := mkMid1PlusHalfInterval rRatioBox
    let c0Box := mkProdRatInterval rRatioBox c₁Box
    let cmBox := mkProdRatInterval rmBox c₁Box
    let rm := (rl + rh) / 2
    let mr := (1 + rm) / 2
    if !(dualVec7_e_nonneg dv &&
        !(Nat.beq rBox.loD 0) && !(Nat.beq rBox.hiD 0) &&
        !(Nat.beq rRatioBox.loD 0) && !(Nat.beq rRatioBox.hiD 0) &&
        !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
        decide (0 < q0 ∧ q0 < qRef ∧ qRef ≤ 1) &&
        prest.all (fun p => decide (qRef ≤ dyadicToRat p)) &&
        decide (0 ≤ rl ∧ rl ≤ rh ∧ rh < 1 ∧ 0 ≤ ca ∧ ca ≤ cb ∧ 0 < cb ∧ cb < 1) &&
        (if decide (ca = 0) then decide (0 ≤ dv.b) else true)) then false
    else
      let bTh := B.thetaBall rBox
      let gL := polarGTanB p0 dv rl rh rl
      let gR := polarGTanB p0 dv rl rh rh
      if !(bTh.all (·.ok) && rBox.toBall.ok && rRatioBox.toBall.ok && c₁Box.toBall.ok &&
          rmBox.toBall.ok && c0Box.toBall.ok && cmBox.toBall.ok &&
          (bOfRatQ rl).ok && (bOfRatQ rh).ok && (bOfRatQ mr).ok &&
          gL.ok && gR.ok) then false
      else
        match bTh with
        | [] => false
        | bth0 :: bthRest =>
          polarCheckTail B rBox rRatioBox c₁Box p0 prest u1Hi dv strict bTh bth0 bthRest gL gR

private lemma smallOriginPolar_scaled_le
    (B : MidRhoBasis) (p0 : Nat × Nat) (prest : List (Nat × Nat))
    (dv : DualVec7) (u1Hi rlQ rhQ : ℚ)
    {ρ c₀ c₁ th0 : ℝ} {thRest : List ℝ} {r mr m t2Val pwSumR chSumR : ℝ} {cTerm : ℝ}
    (hpow : B.powers = p0 :: prest)
    (hthAt : B.thetaAt ρ = th0 :: thRest)
    (hr_def : r = c₀ / c₁)
    (hmr_def : mr = (1 + r) / 2)
    (hm_def : m = (c₀ + c₁) / 2)
    (ht2_def : t2Val = evalUT2 (dyadicToRat p0 :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ))
    (hpw_def : pwSumR = List.sum (((prest.map dyadicToRat).zip thRest).map
      (fun (p : ℚ × ℝ) => p.2 * (c₁ ^ ((p.1 : ℝ) - (dyadicToRat p0 : ℝ)) * ((dv.e0A : ℝ) * r ^ (p.1 : ℝ) + (dv.e1A : ℝ) - mr ^ (p.1 : ℝ)) -
        c₁ ^ (1 - (dyadicToRat p0 : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2))))))
    (hch_def : chSumR = List.sum ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
      (fun (p : ℕ × ℝ) => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
        ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT p.1 (1 - 2 * c₀) - 1)) +
         (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
         mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1))))))
    (he0A : (0 : ℝ) ≤ (dv.e0A : ℝ))
    (he0B : (0 : ℝ) ≤ (dv.e0B : ℝ))
    (he1B : (0 : ℝ) ≤ (dv.e1B : ℝ))
    (hq0_pos : (0 : ℝ) < (dyadicToRat p0 : ℝ))
    (hq0_le1 : (dyadicToRat p0 : ℝ) ≤ 1)
    (hrl0 : (0 : ℝ) ≤ (rlQ : ℝ))
    (hc₁_pos : 0 < c₁)
    (hr_bds_R : (rlQ : ℝ) ≤ r ∧ r ≤ (rhQ : ℝ))
    (hth0_nn : 0 ≤ th0)
    (hU_1c0 : (1 - (u1Hi : ℝ)) * c₀ ≤ evalUBasis B ρ (1 - c₀) - (1 - c₀))
    (hU_1c1 : (1 - (u1Hi : ℝ)) * c₁ ≤ evalUBasis B ρ (1 - c₁) - (1 - c₁))
    (hcTerm_le : cTerm ≤ (dv.b : ℝ) * c₁ ^ (-(dyadicToRat p0 : ℝ))) :
    th0 * Min.min
      ((dv.e0A : ℝ) * (rlQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
        ((((1 + ((rlQ + rhQ) / 2) : ℚ) / 2 : ℚ) : ℝ) ^ (dyadicToRat p0 : ℝ) +
          1 / 2 * (dyadicToRat p0 : ℝ) * (((1 + ((rlQ + rhQ) / 2) : ℚ) / 2 : ℚ) : ℝ) ^ ((dyadicToRat p0 : ℝ) - 1) *
            ((rlQ : ℝ) - (((rlQ + rhQ) / 2 : ℚ) : ℝ))))
      ((dv.e0A : ℝ) * (rhQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
        ((((1 + ((rlQ + rhQ) / 2) : ℚ) / 2 : ℚ) : ℝ) ^ (dyadicToRat p0 : ℝ) +
          1 / 2 * (dyadicToRat p0 : ℝ) * (((1 + ((rlQ + rhQ) / 2) : ℚ) / 2 : ℚ) : ℝ) ^ ((dyadicToRat p0 : ℝ) - 1) *
            ((rhQ : ℝ) - (((rlQ + rhQ) / 2 : ℚ) : ℝ)))) +
    ((c₁ ^ (1 - (dyadicToRat p0 : ℝ)) *
      (t2Val * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) -
         ((dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m)) +
       chSumR +
       Min.min
         (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * (rlQ : ℝ) +
           (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
          (1 - th0) * ((dv.e0A : ℝ) * (rlQ : ℝ) + (dv.e1A : ℝ) - (1 + (rlQ : ℝ)) / 2))
         (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * (rhQ : ℝ) +
           (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
          (1 - th0) * ((dv.e0A : ℝ) * (rhQ : ℝ) + (dv.e1A : ℝ) - (1 + (rhQ : ℝ)) / 2))) +
      pwSumR) +
     cTerm) ≤
    (dualObjR (evalUBasis B ρ) dv.toR c₀ c₁ - evalUBasis B ρ m) / c₁ ^ (dyadicToRat p0 : ℝ) := by
  subst hr_def hmr_def hm_def ht2_def hpw_def hch_def
  set q0Q := dyadicToRat p0
  set rmQ := (rlQ + rhQ) / 2
  set mrQ := (1 + rmQ) / 2
  set r : ℝ := c₀ / c₁
  set mr : ℝ := (1 + r) / 2
  set m : ℝ := (c₀ + c₁) / 2
  have hr_eq : c₀ = r * c₁ := by dsimp [r]; field_simp [hc₁_pos.ne']
  have hm_eq : m = mr * c₁ := by dsimp [m, mr]; rw [hr_eq]; ring
  have hr_nn : 0 ≤ r := le_trans hrl0 hr_bds_R.1
  have hc₀_nn : 0 ≤ c₀ := by rw [hr_eq]; exact mul_nonneg hr_nn hc₁_pos.le
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hgTan_le := @gTan_min_le (dv.e0A : ℝ) (dv.e1A : ℝ) (q0Q : ℝ) (rlQ : ℝ) (rhQ : ℝ) r
    he0A hq0_pos.le hq0_le1 hrl0 hr_bds_R.1 hr_bds_R.2
  dsimp only at hgTan_le
  have hLead_le :
      th0 * Min.min
        ((dv.e0A : ℝ) * (rlQ : ℝ) ^ (q0Q : ℝ) + (dv.e1A : ℝ) -
          ((mrQ : ℝ) ^ (q0Q : ℝ) + 1 / 2 * (q0Q : ℝ) * (mrQ : ℝ) ^ ((q0Q : ℝ) - 1) * ((rlQ : ℝ) - (rmQ : ℝ))))
        ((dv.e0A : ℝ) * (rhQ : ℝ) ^ (q0Q : ℝ) + (dv.e1A : ℝ) -
          ((mrQ : ℝ) ^ (q0Q : ℝ) + 1 / 2 * (q0Q : ℝ) * (mrQ : ℝ) ^ ((q0Q : ℝ) - 1) * ((rhQ : ℝ) - (rmQ : ℝ)))) ≤
      th0 * ((dv.e0A : ℝ) * r ^ (q0Q : ℝ) + (dv.e1A : ℝ) - ((1 + r) / 2) ^ (q0Q : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hth0_nn
    have hrm_eq : (rmQ : ℝ) = ((rlQ : ℝ) + (rhQ : ℝ)) / 2 := by dsimp [rmQ]; push_cast; rfl
    have hmr_eq : (mrQ : ℝ) = (1 + ((rlQ : ℝ) + (rhQ : ℝ)) / 2) / 2 := by
      dsimp [mrQ, rmQ]; push_cast; rfl
    rw [hrm_eq, hmr_eq]
    exact hgTan_le
  have hLin_le :
      Min.min
        (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * (rlQ : ℝ) +
          (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
         (1 - th0) * ((dv.e0A : ℝ) * (rlQ : ℝ) + (dv.e1A : ℝ) - (1 + (rlQ : ℝ)) / 2))
        (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * (rhQ : ℝ) +
          (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
         (1 - th0) * ((dv.e0A : ℝ) * (rhQ : ℝ) + (dv.e1A : ℝ) - (1 + (rhQ : ℝ)) / 2)) ≤
      ((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * r +
        (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
       (1 - th0) * ((dv.e0A : ℝ) * r + (dv.e1A : ℝ) - (1 + r) / 2) := by
    set sl := ((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ)) +
      (1 - th0) * ((dv.e0A : ℝ) - 1 / 2)
    set ic := ((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)) +
      (1 - th0) * ((dv.e1A : ℝ) - 1 / 2)
    have hlin_eq : ∀ x : ℝ,
        ((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * x +
          (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
         (1 - th0) * ((dv.e0A : ℝ) * x + (dv.e1A : ℝ) - (1 + x) / 2) = sl * x + ic := by
      intro x; dsimp [sl, ic]; ring
    rw [hlin_eq (rlQ : ℝ), hlin_eq (rhQ : ℝ), hlin_eq r]
    by_cases hsl : 0 ≤ sl
    · have hm := mul_le_mul_of_nonneg_left hr_bds_R.1 hsl
      exact le_trans (min_le_left _ _) (by linarith)
    · have hm := mul_le_mul_of_nonpos_left hr_bds_R.2 (le_of_not_ge hsl)
      exact le_trans (min_le_right _ _) (by linarith)
  have hc1_q0_pos : 0 < c₁ ^ (q0Q : ℝ) := Real.rpow_pos_of_pos hc₁_pos _
  have hc1_1mq0_mul : c₁ ^ (q0Q : ℝ) * c₁ ^ (1 - (q0Q : ℝ)) = c₁ := by
    rw [← Real.rpow_add hc₁_pos, add_sub_cancel, Real.rpow_one]
  have hc1_neg_mul : c₁ ^ (q0Q : ℝ) * c₁ ^ (-(q0Q : ℝ)) = 1 := by
    rw [← Real.rpow_add hc₁_pos, add_neg_cancel, Real.rpow_zero]
  have hc0_q0 : c₀ ^ (q0Q : ℝ) = r ^ (q0Q : ℝ) * c₁ ^ (q0Q : ℝ) := by
    rw [hr_eq, Real.mul_rpow hr_nn hc₁_pos.le]
  have hm_q0 : m ^ (q0Q : ℝ) = mr ^ (q0Q : ℝ) * c₁ ^ (q0Q : ℝ) := by
    rw [hm_eq, Real.mul_rpow (by dsimp [mr]; linarith) hc₁_pos.le]
  set t2Val : ℝ := evalUT2 (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ)
  set pwSumR : ℝ := ((prest.map dyadicToRat).zip thRest).map
    (fun p => p.2 * (c₁ ^ ((p.1 : ℝ) - (q0Q : ℝ)) * ((dv.e0A : ℝ) * r ^ (p.1 : ℝ) + (dv.e1A : ℝ) - mr ^ (p.1 : ℝ)) -
      c₁ ^ (1 - (q0Q : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))) |>.sum
  set chSumR : ℝ := (((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
    (fun p => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
      ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT p.1 (1 - 2 * c₀) - 1)) +
       (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
       mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1)))) |>.sum
  have hU_expand : ∀ z : ℝ, 0 ≤ z →
      evalUBasis B ρ z =
        th0 * z ^ (q0Q : ℝ) + (1 - th0) * z +
          t2Val * (z * (1 - z)) +
          (((prest.map dyadicToRat).zip thRest).map (fun p => p.2 * (z ^ (p.1 : ℝ) - z))).sum +
          ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
            (fun p => p.2 * (z * (1 - z) * chebT p.1 (1 - 2 * z)))).sum := by
    intro z _
    have h := evalU_eq_evalUT2 (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) z
    have h' : evalUBasis B ρ z = z + t2Val * (z * (1 - z)) +
        (th0 * (z ^ (q0Q : ℝ) - z) +
          (((prest.map dyadicToRat).zip thRest).map (fun p => p.2 * (z ^ (p.1 : ℝ) - z))).sum) +
        ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
          (fun p => p.2 * (z * (1 - z) * chebT p.1 (1 - 2 * z)))).sum := by
      simpa [evalUBasis, MidRhoBasis.powersQ, hpow, hthAt, t2Val, phiBasisPower, phiBasisCheb] using h
    rw [h']
    ring
  have hpw_c_eq : c₁ ^ (q0Q : ℝ) * pwSumR =
      (dv.e0A : ℝ) * ((prest.map dyadicToRat).zip thRest |>.map (fun p => p.2 * (c₀ ^ (p.1 : ℝ) - c₀))).sum +
      (dv.e1A : ℝ) * ((prest.map dyadicToRat).zip thRest |>.map (fun p => p.2 * (c₁ ^ (p.1 : ℝ) - c₁))).sum -
      ((prest.map dyadicToRat).zip thRest |>.map (fun p => p.2 * (m ^ (p.1 : ℝ) - m))).sum := by
    dsimp [pwSumR]
    rw [← sum_map_const_mul']
    have hsplit : ∀ (qL : List ℚ) (tL : List ℝ),
        (qL.zip tL |>.map (fun p => c₁ ^ (q0Q : ℝ) * (p.2 * (c₁ ^ ((p.1 : ℝ) - (q0Q : ℝ)) *
          ((dv.e0A : ℝ) * r ^ (p.1 : ℝ) + (dv.e1A : ℝ) - mr ^ (p.1 : ℝ)) -
          c₁ ^ (1 - (q0Q : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))))).sum =
        (dv.e0A : ℝ) * (qL.zip tL |>.map (fun p => p.2 * (c₀ ^ (p.1 : ℝ) - c₀))).sum +
        (dv.e1A : ℝ) * (qL.zip tL |>.map (fun p => p.2 * (c₁ ^ (p.1 : ℝ) - c₁))).sum -
        (qL.zip tL |>.map (fun p => p.2 * (m ^ (p.1 : ℝ) - m))).sum := by
      intro qL tL
      induction qL generalizing tL with
      | nil => simp
      | cons q qs ih =>
        cases tL with
        | nil => simp
        | cons th ths =>
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
          rw [ih ths]
          have hq_mul : c₁ ^ (q0Q : ℝ) * c₁ ^ ((q : ℝ) - (q0Q : ℝ)) = c₁ ^ (q : ℝ) := by
            rw [← Real.rpow_add hc₁_pos]; ring_nf
          have hc0_q : c₀ ^ (q : ℝ) = r ^ (q : ℝ) * c₁ ^ (q : ℝ) := by
            rw [hr_eq, Real.mul_rpow hr_nn hc₁_pos.le]
          have hm_q : m ^ (q : ℝ) = mr ^ (q : ℝ) * c₁ ^ (q : ℝ) := by
            rw [hm_eq, Real.mul_rpow (by dsimp [mr]; linarith) hc₁_pos.le]
          have hterm : c₁ ^ (q0Q : ℝ) * (th * (c₁ ^ ((q : ℝ) - (q0Q : ℝ)) *
              ((dv.e0A : ℝ) * r ^ (q : ℝ) + (dv.e1A : ℝ) - mr ^ (q : ℝ)) -
              c₁ ^ (1 - (q0Q : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))) =
              (dv.e0A : ℝ) * (th * (c₀ ^ (q : ℝ) - c₀)) +
              (dv.e1A : ℝ) * (th * (c₁ ^ (q : ℝ) - c₁)) -
              th * (m ^ (q : ℝ) - m) := by
            have h1 : c₁ ^ (q0Q : ℝ) * (th * (c₁ ^ ((q : ℝ) - (q0Q : ℝ)) *
                ((dv.e0A : ℝ) * r ^ (q : ℝ) + (dv.e1A : ℝ) - mr ^ (q : ℝ)) -
                c₁ ^ (1 - (q0Q : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))) =
                th * ((c₁ ^ (q0Q : ℝ) * c₁ ^ ((q : ℝ) - (q0Q : ℝ))) *
                  ((dv.e0A : ℝ) * r ^ (q : ℝ) + (dv.e1A : ℝ) - mr ^ (q : ℝ)) -
                  (c₁ ^ (q0Q : ℝ) * c₁ ^ (1 - (q0Q : ℝ))) *
                    (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2))) := by ring
            rw [h1, hq_mul, hc1_1mq0_mul, hc0_q, hm_q]
            dsimp [mr]; rw [hr_eq, hm_eq]; dsimp [mr]; ring
          linarith
    exact hsplit (prest.map dyadicToRat) thRest
  have hch_c_eq : c₁ * chSumR =
      (dv.e0A : ℝ) * ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * (c₀ * (1 - c₀) * chebT p.1 (1 - 2 * c₀)))).sum +
      (dv.e1A : ℝ) * ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * (c₁ * (1 - c₁) * chebT p.1 (1 - 2 * c₁)))).sum -
      ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * (m * (1 - m) * chebT p.1 (1 - 2 * m)))).sum := by
    dsimp [chSumR]
    rw [← sum_map_const_mul']
    have hsplit : ∀ (kL : List ℕ) (tL : List ℝ),
        (kL.zip tL |>.map (fun p => c₁ * (p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
          ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT p.1 (1 - 2 * c₀) - 1)) +
           (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
           mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1)))))).sum =
        (dv.e0A : ℝ) * (kL.zip tL |>.map (fun p => p.2 * (c₀ * (1 - c₀) * chebT p.1 (1 - 2 * c₀)))).sum +
        (dv.e1A : ℝ) * (kL.zip tL |>.map (fun p => p.2 * (c₁ * (1 - c₁) * chebT p.1 (1 - 2 * c₁)))).sum -
        (kL.zip tL |>.map (fun p => p.2 * (m * (1 - m) * chebT p.1 (1 - 2 * m)))).sum := by
      intro kL tL
      induction kL generalizing tL with
      | nil => simp
      | cons k ks ih =>
        cases tL with
        | nil => simp
        | cons th ths =>
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
          rw [ih ths]
          have hterm : c₁ * (th * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
              ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT k (1 - 2 * c₀) - 1)) +
               (dv.e1A : ℝ) * ((1 - c₁) * chebT k (1 - 2 * c₁) - 1) -
               mr * ((1 - m) * chebT k (1 - 2 * m) - 1)))) =
              (dv.e0A : ℝ) * (th * (c₀ * (1 - c₀) * chebT k (1 - 2 * c₀))) +
              (dv.e1A : ℝ) * (th * (c₁ * (1 - c₁) * chebT k (1 - 2 * c₁))) -
              th * (m * (1 - m) * chebT k (1 - 2 * m)) := by
            dsimp [mr]; rw [hr_eq, hm_eq]; dsimp [mr]; ring
          linarith
    exact hsplit ((List.range B.mMax).map (· + 1)) (thRest.drop (prest.map dyadicToRat).length)
  have he0B' := mul_le_mul_of_nonneg_left hU_1c0 he0B
  have he1B' := mul_le_mul_of_nonneg_left hU_1c1 he1B
  rw [le_div_iff₀ hc1_q0_pos]
  have hexpand :
      c₁ ^ (q0Q : ℝ) *
        (th0 * ((dv.e0A : ℝ) * r ^ (q0Q : ℝ) + (dv.e1A : ℝ) - ((1 + r) / 2) ^ (q0Q : ℝ)) +
         ((c₁ ^ (1 - (q0Q : ℝ)) *
           (t2Val * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) -
              ((dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m)) +
            chSumR +
            (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * r +
              (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
             (1 - th0) * ((dv.e0A : ℝ) * r + (dv.e1A : ℝ) - (1 + r) / 2))) +
           pwSumR) +
          (dv.b : ℝ) * c₁ ^ (-(q0Q : ℝ)))) =
      (dv.b : ℝ) + (dv.a0 : ℝ) * c₀ + (dv.a1 : ℝ) * c₁ +
        (dv.e0A : ℝ) * (evalUBasis B ρ c₀ - c₀) +
        (dv.e0B : ℝ) * ((1 - (u1Hi : ℝ)) * c₀) +
        (dv.e1A : ℝ) * (evalUBasis B ρ c₁ - c₁) +
        (dv.e1B : ℝ) * ((1 - (u1Hi : ℝ)) * c₁) -
        evalUBasis B ρ m := by
    have h1 : c₁ ^ (q0Q : ℝ) * (c₁ ^ (1 - (q0Q : ℝ)) *
        (t2Val * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) -
           ((dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m)) +
         chSumR +
         (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * r +
           (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
          (1 - th0) * ((dv.e0A : ℝ) * r + (dv.e1A : ℝ) - (1 + r) / 2)))) =
        c₁ * (t2Val * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) -
           ((dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m)) +
         chSumR +
         (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * r +
           (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
          (1 - th0) * ((dv.e0A : ℝ) * r + (dv.e1A : ℝ) - (1 + r) / 2))) := by
      rw [← mul_assoc, hc1_1mq0_mul]
    have h2 : c₁ ^ (q0Q : ℝ) * ((dv.b : ℝ) * c₁ ^ (-(q0Q : ℝ))) = (dv.b : ℝ) := by
      rw [mul_comm (dv.b : ℝ) _, ← mul_assoc, hc1_neg_mul, one_mul]
    rw [mul_add, mul_add, mul_add, h1, h2, hpw_c_eq, mul_add, mul_add, hch_c_eq,
      hU_expand c₀ hc₀_nn, hU_expand c₁ hc₁_pos.le, hU_expand m hm_pos.le,
      hc0_q0, hm_q0]
    dsimp [mr] at *
    rw [hr_eq, hm_eq]
    ring
  have hobj_expand : dualObjR (evalUBasis B ρ) dv.toR c₀ c₁ - evalUBasis B ρ m =
      (dv.b : ℝ) + (dv.a0 : ℝ) * c₀ + (dv.a1 : ℝ) * c₁ +
        (dv.e0A : ℝ) * (evalUBasis B ρ c₀ - c₀) +
        (dv.e0B : ℝ) * (evalUBasis B ρ (1 - c₀) - (1 - c₀)) +
        (dv.e1A : ℝ) * (evalUBasis B ρ c₁ - c₁) +
        (dv.e1B : ℝ) * (evalUBasis B ρ (1 - c₁) - (1 - c₁)) -
        evalUBasis B ρ m := by
    unfold dualObjR DualVec7.toR; ring
  rw [hobj_expand]
  have hsum_le := add_le_add hLead_le
    (add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_left
          (add_le_add
            (le_refl (t2Val * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) -
              ((dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m)) + chSumR))
            hLin_le)
          (Real.rpow_nonneg hc₁_pos.le (1 - (q0Q : ℝ))))
        (le_refl pwSumR))
      hcTerm_le)
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le hc1_q0_pos.le
  rw [hexpand] at hmul_le
  linarith only [hmul_le, he0B', he1B']

private lemma smallOriginPolar_ch_sound
    (mMax : Nat) (prest : List (Nat × Nat)) (dv : DualVec7)
    {bthRest : List Ball48} {thRest : List ℝ}
    (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bL1 be0A be1A br brm bc0 bc1 bcm : Ball48}
    {r mr c₀ c₁ m : ℝ}
    (hL1_c : bL1.contains (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))
    (he0A_c : be0A.contains (dv.e0A : ℝ))
    (he1A_c : be1A.contains (dv.e1A : ℝ))
    (hbr_c : br.contains r)
    (hbrm_c : brm.contains mr)
    (hbc0_c : bc0.contains c₀)
    (hbc1_c : bc1.contains c₁)
    (hbcm_c : bcm.contains m)
    (hok : (bPolarChSum bL1 be0A be1A br brm (bSub b1 bc0) (bSub b1 bc1) (bSub b1 bcm)
      ((bthRest.drop prest.length).take mMax)
      (bChebList (bMul b2 (bSub b1 (bMul b2 bc0))) ((bthRest.drop prest.length).take mMax).length b1 (bSub b1 (bMul b2 bc0)))
      (bChebList (bMul b2 (bSub b1 (bMul b2 bc1))) ((bthRest.drop prest.length).take mMax).length b1 (bSub b1 (bMul b2 bc1)))
      (bChebList (bMul b2 (bSub b1 (bMul b2 bcm))) ((bthRest.drop prest.length).take mMax).length b1 (bSub b1 (bMul b2 bcm)))
      b0).ok = true) :
    (bPolarChSum bL1 be0A be1A br brm (bSub b1 bc0) (bSub b1 bc1) (bSub b1 bcm)
      ((bthRest.drop prest.length).take mMax)
      (bChebList (bMul b2 (bSub b1 (bMul b2 bc0))) ((bthRest.drop prest.length).take mMax).length b1 (bSub b1 (bMul b2 bc0)))
      (bChebList (bMul b2 (bSub b1 (bMul b2 bc1))) ((bthRest.drop prest.length).take mMax).length b1 (bSub b1 (bMul b2 bc1)))
      (bChebList (bMul b2 (bSub b1 (bMul b2 bcm))) ((bthRest.drop prest.length).take mMax).length b1 (bSub b1 (bMul b2 bcm)))
      b0).contains
      (List.sum ((((List.range mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
          ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT p.1 (1 - 2 * c₀) - 1)) +
           (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
           mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1)))))) := by
  have hch_fa : List.Forall₂ Ball48.contains
      ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) :=
    forall₂_take' mMax (forall₂_drop' prest.length hthRest)
  have hch_len : ((bthRest.drop prest.length).take mMax).length =
      ((thRest.drop prest.length).take mMax).length := hch_fa.length_eq
  have hbx0_ok : ∀ c_b : Ball48, ∀ c_r : ℝ, c_b.contains c_r →
      (bSub b1 (bMul b2 c_b)).ok = true → (bSub b1 (bMul b2 c_b)).contains (1 - 2 * c_r) := fun c_b c_r hc_b hbx_ok =>
    bSub_sound b1_sound (bMul_sound b2_sound hc_b (bSub_ok_imp hbx_ok).2) hbx_ok
  have hb2x_ok : ∀ c_b : Ball48, ∀ c_r : ℝ, c_b.contains c_r →
      (bMul b2 (bSub b1 (bMul b2 c_b))).ok = true →
      (bMul b2 (bSub b1 (bMul b2 c_b))).contains (2 * (1 - 2 * c_r)) := fun c_b c_r hc_b hb2x_ok =>
    bMul_sound b2_sound (hbx0_ok c_b c_r hc_b (bMul_ok_imp hb2x_ok).2) hb2x_ok
  have ht0L_fa := bChebList_forall2 (hb2x_ok _ _ hbc0_c)
    ((bthRest.drop prest.length).take mMax).length 0 b1 (bSub b1 (bMul b2 bc0))
    (fun _ => by simpa [chebT] using b1_sound) (fun h => by simpa [chebT] using hbx0_ok _ _ hbc0_c h)
  have ht1L_fa := bChebList_forall2 (hb2x_ok _ _ hbc1_c)
    ((bthRest.drop prest.length).take mMax).length 0 b1 (bSub b1 (bMul b2 bc1))
    (fun _ => by simpa [chebT] using b1_sound) (fun h => by simpa [chebT] using hbx0_ok _ _ hbc1_c h)
  have htmL_fa := bChebList_forall2 (hb2x_ok _ _ hbcm_c)
    ((bthRest.drop prest.length).take mMax).length 0 b1 (bSub b1 (bMul b2 bcm))
    (fun _ => by simpa [chebT] using b1_sound) (fun h => by simpa [chebT] using hbx0_ok _ _ hbcm_c h)
  have h1mc_ok : ∀ c_b : Ball48, ∀ c_r : ℝ, c_b.contains c_r →
      (bSub b1 c_b).ok = true → (bSub b1 c_b).contains (1 - c_r) := fun c_b c_r hc_b h_ok =>
    bSub_sound b1_sound hc_b h_ok
  have hCh_raw := bPolarChSum_sound hL1_c he0A_c he1A_c hbr_c hbrm_c
    (h1mc_ok _ _ hbc0_c) (h1mc_ok _ _ hbc1_c) (h1mc_ok _ _ hbcm_c)
    ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax)
    ((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1))
    _ _ _ b0 0 hch_fa ht0L_fa ht1L_fa htmL_fa b0_sound hok
  have hCh_eq :
      polarChSumR (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2))
        (dv.e0A : ℝ) (dv.e1A : ℝ) r mr c₀ c₁ m
        ((thRest.drop prest.length).take mMax)
        ((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1)) 0 =
      List.sum ((((List.range mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
          ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT p.1 (1 - 2 * c₀) - 1)) +
           (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
           mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1))))) := by
    rw [polarChSumR_eq_sum, zero_add, hch_len, ← zip_range_shift_take' mMax 1]; simp
  rwa [hCh_eq] at hCh_raw

private lemma smallOriginPolar_pw_sound
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (dv : DualVec7) (ca cb : ℚ)
    {bthRest : List Ball48} {thRest : List ℝ}
    (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {be0A be1A br brm bc1 bL1 bc1_1mp0 : Ball48}
    {r mr c₁ : ℝ}
    (he0A_c : be0A.contains (dv.e0A : ℝ))
    (he1A_c : be1A.contains (dv.e1A : ℝ))
    (hbr_c : br.contains r)
    (hbrm_c : brm.contains mr)
    (hbc1_c : bc1.contains c₁)
    (hL1_c : bL1.contains (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))
    (hbc1_1mp0_c : bc1_1mp0.contains (c₁ ^ (1 - (dyadicToRat p0 : ℝ))))
    (hr_nn : 0 ≤ r) (hmr_nn : 0 ≤ mr) (hc₁_nn : 0 ≤ c₁) (hc₁_le_cb : c₁ ≤ (cb : ℝ))
    (hcb_pos : 0 < (cb : ℝ))
    (hq_gt_q0 : ∀ pj ∈ prest, 0 < (dyadicToRat pj : ℝ) - (dyadicToRat p0 : ℝ))
    (hok : (bPolarPwSum be0A be1A br brm bc1 bL1 bc1_1mp0 ca cb p0 prest bthRest).ok = true) :
    (bPolarPwSum be0A be1A br brm bc1 bL1 bc1_1mp0 ca cb p0 prest bthRest).contains
      (List.sum (((prest.map dyadicToRat).zip thRest).map
        (fun p => p.2 * (c₁ ^ ((p.1 : ℝ) - (dyadicToRat p0 : ℝ)) *
          ((dv.e0A : ℝ) * r ^ (p.1 : ℝ) + (dv.e1A : ℝ) - mr ^ (p.1 : ℝ)) -
          c₁ ^ (1 - (dyadicToRat p0 : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))))) := by
  unfold bPolarPwSum at hok ⊢
  exact bZipSum_sound' prest bthRest thRest hthRest
    (fun pj =>
      let bc1_pjmp0 :=
        if decide (ca = 0) then bHull b0 (bPowDyadicDiff (bOfRatQ cb) pj p0)
        else bPowDyadicDiff bc1 pj p0
      let bLr_pj := bSub (bAdd (bMul be0A (bPowDyadic br pj.1 pj.2)) be1A) (bPowDyadic brm pj.1 pj.2)
      bSub (bMul bc1_pjmp0 bLr_pj) (bMul bc1_1mp0 bL1))
    (fun q => c₁ ^ ((q : ℝ) - (dyadicToRat p0 : ℝ)) * ((dv.e0A : ℝ) * r ^ (q : ℝ) + (dv.e1A : ℝ) - mr ^ (q : ℝ)) -
      c₁ ^ (1 - (dyadicToRat p0 : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))
    (fun pj hpj hpok => by
      have hs_pj := bSub_ok_imp hpok
      have hm_p1 := bMul_ok_imp hs_pj.1
      have hm_p2 := bMul_ok_imp hs_pj.2
      have hs_Lr := bSub_ok_imp hm_p1.2
      have ha_Lr := bAdd_ok_imp hs_Lr.1
      have hm_Lr0 := bMul_ok_imp ha_Lr.1
      have hq_gt_q0_pj := hq_gt_q0 pj hpj
      have hbc1_pj_c :
          (if decide (ca = 0) then bHull b0 (bPowDyadicDiff (bOfRatQ cb) pj p0)
           else bPowDyadicDiff bc1 pj p0).contains
            (c₁ ^ ((dyadicToRat pj : ℝ) - (dyadicToRat p0 : ℝ))) := by
        by_cases hca_zero : ca = 0
        · simp only [hca_zero, decide_true, ↓reduceIte] at hm_p1 ⊢
          exact bHull0PowDiff_sound pj p0 cb hcb_pos hc₁_nn hc₁_le_cb hq_gt_q0_pj hm_p1.1
        · simp only [hca_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at hm_p1 ⊢
          have hres := bPowDyadicDiff_sound pj p0 hbc1_c hc₁_nn hm_p1.1
          rwa [← dyadicToRat_cast pj, ← dyadicToRat_cast p0] at hres
      have hq_eq : ((pj.1 : ℝ) / (2 : ℝ) ^ pj.2) = (dyadicToRat pj : ℝ) := by
        rw [dyadicToRat_cast]; unfold dyadicToReal; push_cast; rfl
      have hbr_pj := bPowDyadic_sound pj.1 pj.2 hbr_c hr_nn hm_Lr0.2
      have hbrm_pj := bPowDyadic_sound pj.1 pj.2 hbrm_c hmr_nn hs_Lr.2
      rw [hq_eq] at hbr_pj hbrm_pj
      have hLr_c := bSub_sound
        (bAdd_sound (bMul_sound he0A_c hbr_pj ha_Lr.1) he1A_c hs_Lr.1)
        hbrm_pj hm_p1.2
      exact bSub_sound (bMul_sound hbc1_pj_c hLr_c hs_pj.1)
        (bMul_sound hbc1_1mp0_c hL1_c hs_pj.2) hpok)
    hok

private lemma smallOriginPolar_1mp0_sound
    (p0 : Nat × Nat) (ca cb : ℚ) {bc1 : Ball48} {c₁ : ℝ}
    (hbc1_c : bc1.contains c₁) (hcb_pos : 0 < (cb : ℝ))
    (hc₁_nn : 0 ≤ c₁) (hc₁_le_cb : c₁ ≤ (cb : ℝ))
    (h1mq0_pos : 0 < 1 - (dyadicToRat p0 : ℝ))
    (hok : (if decide (ca = 0) then bHull b0 (bPowDyadicDiff (bOfRatQ cb) (1, 0) p0)
      else bPowDyadicDiff bc1 (1, 0) p0).ok = true) :
    (if decide (ca = 0) then bHull b0 (bPowDyadicDiff (bOfRatQ cb) (1, 0) p0)
      else bPowDyadicDiff bc1 (1, 0) p0).contains (c₁ ^ (1 - (dyadicToRat p0 : ℝ))) := by
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  have hdy1Q : (dyadicToRat (1, 0) : ℝ) = 1 := by unfold dyadicToRat; norm_num
  by_cases hca_zero : ca = 0
  · simp only [hca_zero, decide_true, ↓reduceIte] at hok ⊢
    have hres := bHull0PowDiff_sound (1, 0) p0 cb hcb_pos hc₁_nn hc₁_le_cb
      (by rwa [hdy1Q]) hok
    rwa [hdy1Q] at hres
  · simp only [hca_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hres := bPowDyadicDiff_sound (1, 0) p0 hbc1_c hc₁_nn hok
    rwa [hdy1, ← dyadicToRat_cast] at hres

private lemma smallOriginPolar_const_sound
    (p0 : Nat × Nat) (dv : DualVec7) (ca : ℚ) {bc1 : Ball48} {c₁ : ℝ}
    (hbc1_c : bc1.contains c₁) (hc₁_nn : 0 ≤ c₁)
    (hca0_b_cond : (if decide (ca = 0) then decide (0 ≤ dv.b) else true) = true)
    (hok : (if decide (ca = 0) then b0 else bMul (bOfRatQ dv.b) (bPowDyadicDiff bc1 (0, 0) p0)).ok = true) :
    ∃ cTerm : ℝ,
      (if decide (ca = 0) then b0 else bMul (bOfRatQ dv.b) (bPowDyadicDiff bc1 (0, 0) p0)).contains cTerm ∧
      cTerm ≤ (dv.b : ℝ) * c₁ ^ (-(dyadicToRat p0 : ℝ)) := by
  by_cases hca_zero : ca = 0
  · have hdb_nn : (0 : ℝ) ≤ (dv.b : ℝ) := by
      simp only [hca_zero, decide_true, ↓reduceIte] at hca0_b_cond
      exact_mod_cast of_decide_eq_true hca0_b_cond
    refine ⟨0, ?_, mul_nonneg hdb_nn (Real.rpow_nonneg hc₁_nn _)⟩
    simp only [hca_zero, decide_true, ↓reduceIte]; exact b0_sound
  · simp only [hca_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hm_c := bMul_ok_imp hok
    have hC1_const := bPowDyadicDiff_sound (0, 0) p0 hbc1_c hc₁_nn hm_c.2
    have hdy0 : dyadicToReal (0, 0) = (0 : ℝ) := by unfold dyadicToReal; norm_num
    rw [hdy0, ← dyadicToRat_cast, zero_sub] at hC1_const
    exact ⟨(dv.b : ℝ) * c₁ ^ (-(dyadicToRat p0 : ℝ)),
      bMul_sound (bOfRatQ_sound hm_c.1) hC1_const hok, le_rfl⟩

private lemma smallOriginPolar_core_sound
    (B : MidRhoBasis) (p0 : Nat × Nat) (prest : List (Nat × Nat))
    (dv : DualVec7) (u1Hi rlQ rhQ : ℚ) (strict : Bool)
    {ρ c₀ c₁ th0 : ℝ} {thRest : List ℝ} {r mr m t2Val pwSumR chSumR cTerm : ℝ}
    {bLead bc1_1mp0 bT2Term bChTerm bLinCoeff bPwTerm bRemLinScaled bConstTerm bTot : Ball48}
    (hRem_eq : bRemLinScaled = bAdd (bMul bc1_1mp0 (bAdd (bAdd bT2Term bChTerm) bLinCoeff)) bPwTerm)
    (hTot_eq : bTot = bAdd bLead (bAdd bRemLinScaled bConstTerm))
    (hLead_c :
      let rm := ((rlQ + rhQ) / 2 : ℝ)
      let mr := (1 + rm) / 2
      bLead.contains
        (th0 * min
          ((dv.e0A : ℝ) * (rlQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
            (mr ^ (dyadicToRat p0 : ℝ) + (1 / 2) * (dyadicToRat p0 : ℝ) * mr ^ ((dyadicToRat p0 : ℝ) - 1) * ((rlQ : ℝ) - rm)))
          ((dv.e0A : ℝ) * (rhQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
            (mr ^ (dyadicToRat p0 : ℝ) + (1 / 2) * (dyadicToRat p0 : ℝ) * mr ^ ((dyadicToRat p0 : ℝ) - 1) * ((rhQ : ℝ) - rm)))))
    (hc1_1mp0_c : bc1_1mp0.contains (c₁ ^ (1 - (dyadicToRat p0 : ℝ))))
    (hT2_c : bT2Term.contains
      (t2Val * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) -
        ((dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m))))
    (hCh_c : bChTerm.contains chSumR)
    (hLin_c : bLinCoeff.contains
      (min
        (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * (rlQ : ℝ) +
          (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
         (1 - th0) * ((dv.e0A : ℝ) * (rlQ : ℝ) + (dv.e1A : ℝ) - (1 + (rlQ : ℝ)) / 2))
        (((((dv.a0 : ℝ) - (dv.e0A : ℝ)) + (dv.e0B : ℝ) * (1 - (u1Hi : ℝ))) * (rhQ : ℝ) +
          (((dv.a1 : ℝ) - (dv.e1A : ℝ)) + (dv.e1B : ℝ) * (1 - (u1Hi : ℝ)))) +
         (1 - th0) * ((dv.e0A : ℝ) * (rhQ : ℝ) + (dv.e1A : ℝ) - (1 + (rhQ : ℝ)) / 2))))
    (hPw_c : bPwTerm.contains pwSumR)
    (hConst_c : bConstTerm.contains cTerm)
    (htot_chk : (if strict then bIsPos bTot else bIsNonneg bTot) = true)
    (hpow : B.powers = p0 :: prest)
    (hthAt : B.thetaAt ρ = th0 :: thRest)
    (hr_def : r = c₀ / c₁)
    (hmr_def : mr = (1 + r) / 2)
    (hm_def : m = (c₀ + c₁) / 2)
    (ht2_def : t2Val = evalUT2 (dyadicToRat p0 :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ))
    (hpw_def : pwSumR = List.sum (((prest.map dyadicToRat).zip thRest).map
      (fun (p : ℚ × ℝ) => p.2 * (c₁ ^ ((p.1 : ℝ) - (dyadicToRat p0 : ℝ)) * ((dv.e0A : ℝ) * r ^ (p.1 : ℝ) + (dv.e1A : ℝ) - mr ^ (p.1 : ℝ)) -
        c₁ ^ (1 - (dyadicToRat p0 : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2))))))
    (hch_def : chSumR = List.sum ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
      (fun (p : ℕ × ℝ) => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
        ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT p.1 (1 - 2 * c₀) - 1)) +
         (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
         mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1))))))
    (he0A : (0 : ℝ) ≤ (dv.e0A : ℝ))
    (he0B : (0 : ℝ) ≤ (dv.e0B : ℝ))
    (he1A : (0 : ℝ) ≤ (dv.e1A : ℝ))
    (he1B : (0 : ℝ) ≤ (dv.e1B : ℝ))
    (hq0_pos : (0 : ℝ) < (dyadicToRat p0 : ℝ))
    (hq0_le1 : (dyadicToRat p0 : ℝ) ≤ 1)
    (hrl0 : (0 : ℝ) ≤ (rlQ : ℝ))
    (hc₁_pos : 0 < c₁)
    (hr_bds : (rlQ : ℝ) ≤ r ∧ r ≤ (rhQ : ℝ))
    (hth0_nn : 0 ≤ th0)
    (hU_1c0 : (1 - (u1Hi : ℝ)) * c₀ ≤ evalUBasis B ρ (1 - c₀) - (1 - c₀))
    (hU_1c1 : (1 - (u1Hi : ℝ)) * c₁ ≤ evalUBasis B ρ (1 - c₁) - (1 - c₁))
    (hcTerm_le : cTerm ≤ (dv.b : ℝ) * c₁ ^ (-(dyadicToRat p0 : ℝ)))
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  subst hTot_eq hRem_eq
  have htot_ok := bIfStrict_ok_imp htot_chk
  have ha_tot := bAdd_ok_imp htot_ok
  have ha_rem := bAdd_ok_imp ha_tot.2
  have ha_remlin := bAdd_ok_imp ha_rem.1
  have hm_remlin := bMul_ok_imp ha_remlin.1
  have ha_t2ch := bAdd_ok_imp hm_remlin.2
  have hRemLin_c := bAdd_sound
    (bMul_sound hc1_1mp0_c
      (bAdd_sound (bAdd_sound hT2_c hCh_c ha_t2ch.1) hLin_c hm_remlin.2)
      ha_remlin.1)
    hPw_c ha_rem.1
  have hscaled_le := @smallOriginPolar_scaled_le B p0 prest dv u1Hi rlQ rhQ
    ρ c₀ c₁ th0 thRest r mr m t2Val pwSumR chSumR cTerm
    hpow hthAt hr_def hmr_def hm_def ht2_def hpw_def hch_def
    he0A he0B he1B hq0_pos hq0_le1 hrl0 hc₁_pos hr_bds hth0_nn
    hU_1c0 hU_1c1 hcTerm_le
  have hc1_q0_pos : 0 < c₁ ^ (dyadicToRat p0 : ℝ) := Real.rpow_pos_of_pos hc₁_pos _
  refine bellmanDualCert_of_dualVec7R dv.toR he0A he0B he1A he1B
    (fun u v hu0 huv hv1 => by simpa [dualEvalR_toR] using hfeas u v hu0 huv hv1) ?_
  push_cast at hscaled_le
  have hTot_c := bAdd_sound hLead_c (bAdd_sound hRemLin_c hConst_c ha_tot.2) htot_ok
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at htot_chk ⊢
    have hnn := bIsNonneg_sound htot_chk hTot_c
    have hdiv_nn : 0 ≤ (dualObjR (evalUBasis B ρ) dv.toR c₀ c₁ - evalUBasis B ρ m) / c₁ ^ (dyadicToRat p0 : ℝ) :=
      le_trans hnn hscaled_le
    have hmul := mul_nonneg hdiv_nn hc1_q0_pos.le
    rw [div_mul_cancel₀ _ hc1_q0_pos.ne'] at hmul
    rw [hm_def] at hmul; linarith only [hmul]
  · simp only [↓reduceIte] at htot_chk ⊢
    have hpos := bIsPos_sound htot_chk hTot_c
    have hdiv_pos : 0 < (dualObjR (evalUBasis B ρ) dv.toR c₀ c₁ - evalUBasis B ρ m) / c₁ ^ (dyadicToRat p0 : ℝ) :=
      lt_of_lt_of_le hpos hscaled_le
    have hmul := mul_pos hdiv_pos hc1_q0_pos
    rw [div_mul_cancel₀ _ hc1_q0_pos.ne'] at hmul
    rw [hm_def] at hmul; linarith only [hmul]

set_option maxRecDepth 4096 in
private lemma polarCheckTail_sound
    (B : MidRhoBasis) (rBox rRatioBox c₁Box : RatInterval)
    (rlQ rhQ : ℚ)
    (hrlQ_def : rlQ = (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ))
    (hrhQ_def : rhQ = (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ))
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (bTh : List Ball48) (bth0 : Ball48) (bthRest : List Ball48) (gL gR : Ball48)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hpow : B.powers = p0 :: prest)
    {ρ c₀ c₁ th0 : ℝ} {thRest : List ℝ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (hthAt : B.thetaAt ρ = th0 :: thRest)
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hrBox_ok : rBox.toBall.ok = true)
    (hrRatio_ok : rRatioBox.toBall.ok = true)
    (hc₁_ok : c₁Box.toBall.ok = true)
    (hrm_ok : (mkMid1PlusHalfInterval rRatioBox).toBall.ok = true)
    (hc0_ok : (mkProdRatInterval rRatioBox c₁Box).toBall.ok = true)
    (hcm_ok : (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) c₁Box).toBall.ok = true)
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_lo : (rlQ : ℝ) * c₁ ≤ c₀)
    (hc₀_hi : c₀ ≤ (rhQ : ℝ) * c₁)
    (hgL :
      let rm := ((rlQ + rhQ) / 2 : ℝ)
      let mr := (1 + rm) / 2
      gL.contains
        ((dv.e0A : ℝ) * (rlQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
          (mr ^ (dyadicToRat p0 : ℝ) + (1 / 2) * (dyadicToRat p0 : ℝ) * mr ^ ((dyadicToRat p0 : ℝ) - 1) * ((rlQ : ℝ) - rm))))
    (hgR :
      let rm := ((rlQ + rhQ) / 2 : ℝ)
      let mr := (1 + rm) / 2
      gR.contains
        ((dv.e0A : ℝ) * (rhQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
          (mr ^ (dyadicToRat p0 : ℝ) + (1 / 2) * (dyadicToRat p0 : ℝ) * mr ^ ((dyadicToRat p0 : ℝ) - 1) * ((rhQ : ℝ) - rm))))
    (he_nn : (0 : ℝ) ≤ (dv.e0A : ℝ) ∧ (0 : ℝ) ≤ (dv.e0B : ℝ) ∧ (0 : ℝ) ≤ (dv.e1A : ℝ) ∧ (0 : ℝ) ≤ (dv.e1B : ℝ))
    (hq0_pos : (0 : ℝ) < (dyadicToRat p0 : ℝ))
    (hq0_le1 : (dyadicToRat p0 : ℝ) ≤ 1)
    (hq0_lt1 : (dyadicToRat p0 : ℝ) < 1)
    (hq_rest_gt : ∀ pj ∈ prest, 0 < (dyadicToRat pj : ℝ) - (dyadicToRat p0 : ℝ))
    (hrl0 : (0 : ℝ) ≤ (rlQ : ℝ))
    (hrh1 : (rhQ : ℝ) < 1)
    (hr_bdsQ : 0 ≤ rlQ ∧ rlQ ≤ rhQ ∧ rhQ < 1 ∧
      0 ≤ ((c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)) ∧
      ((c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)) ≤ ((c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)) ∧
      0 < ((c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)) ∧
      ((c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)) < 1)
    (hca0_b_cond : (if decide (((c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)) = 0) then decide (0 ≤ dv.b) else true) = true)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v)
    (hok : polarCheckTail B rBox rRatioBox c₁Box p0 prest u1Hi dv strict bTh bth0 bthRest gL gR = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold polarCheckTail at hok
  dsimp only at hok
  rw [← hrlQ_def, ← hrhQ_def] at hok
  have htail := (Bool.and_eq_true _ _).mp hok
  have htail1 := (Bool.and_eq_true _ _).mp htail.1
  have htail2 := (Bool.and_eq_true _ _).mp htail1.1
  have htail3 := (Bool.and_eq_true _ _).mp htail2.1
  have htail4 := (Bool.and_eq_true _ _).mp htail3.1
  have htot_chk := htail.2
  have htot_ok := bIfStrict_ok_imp htot_chk
  have ha_tot := bAdd_ok_imp htot_ok
  have ha_rem := bAdd_ok_imp ha_tot.2
  have ha_remlin := bAdd_ok_imp ha_rem.1
  have hm_remlin := bMul_ok_imp ha_remlin.1
  have ha_t2ch := bAdd_ok_imp hm_remlin.2
  have ha_t2ch0 := bAdd_ok_imp ha_t2ch.1
  have hm_lead := bMul_ok_imp ha_tot.1
  have hth0_nn : 0 ≤ th0 := bIsNonneg_sound htail3.2 hth0
  have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)).ok = true := htail2.2
  have hbH_ok : (bHRho rBox.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok
  have hH := bHRho_sound (rBox.toBall_sound hρ_mem hrBox_ok) hρ_abs hbH_ok
  have ht2_raw := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
  have ht2 : (bEvalUT2 B.powers B.mMax bTh (bHRho rBox.toBall)).contains
      (evalUT2 (dyadicToRat p0 :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ)) := by
    rwa [← List.map_cons, ← hpow, ← hthAt]
  set caQ := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  set cbQ := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  set r : ℝ := c₀ / c₁
  have hr_eq : c₀ = r * c₁ := by dsimp [r]; field_simp [hc₁_pos.ne']
  have hr_mem : rRatioBox.mem r := by
    unfold RatInterval.mem; dsimp [r]
    rw [le_div_iff₀ hc₁_pos, div_le_iff₀ hc₁_pos]
    have hlo : ((rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ)) = (rlQ : ℝ) := by
      rw [hrlQ_def]; push_cast; rfl
    have hhi : ((rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ)) = (rhQ : ℝ) := by
      rw [hrhQ_def]; push_cast; rfl
    rw [hlo, hhi]
    exact ⟨hc₀_lo, hc₀_hi⟩
  have hr_bds_R := ratInterval_cast_bounds rRatioBox hr_mem
  have hr_bds_R' : (rlQ : ℝ) ≤ r ∧ r ≤ (rhQ : ℝ) := by
    rwa [← hrlQ_def, ← hrhQ_def] at hr_bds_R
  have hr_nn : 0 ≤ r := le_trans hrl0 hr_bds_R'.1
  have hc₀_nn : 0 ≤ c₀ := by rw [hr_eq]; exact mul_nonneg hr_nn hc₁_pos.le
  have hc₁_bds := ratInterval_cast_bounds c₁Box hc₁_mem
  have hcb_pos : (0 : ℝ) < (cbQ : ℝ) := by exact_mod_cast hr_bdsQ.2.2.2.2.2.1
  have hcb_lt1 : (cbQ : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.2.2.2.2.2
  have hc₁_le_cb : c₁ ≤ (cbQ : ℝ) := hc₁_bds.2
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_bds_R'.2 hrh1
  have hc₀_lt_c₁ : c₀ < c₁ := by
    rw [hr_eq]; exact mul_lt_of_lt_one_left hc₁_pos hr_lt1
  have hc₀_le_cb : c₀ ≤ (cbQ : ℝ) := le_trans hc₀_lt_c₁.le hc₁_le_cb
  set mr : ℝ := (1 + r) / 2
  set m : ℝ := (c₀ + c₁) / 2
  have hm_eq : m = mr * c₁ := by dsimp [m, mr]; rw [hr_eq]; ring
  have hmr_pos : 0 < mr := by dsimp [mr]; linarith
  have hc0Box_mem : (mkProdRatInterval rRatioBox c₁Box).mem c₀ := by
    rw [hr_eq]
    exact mkProdRatInterval_mem hr_mem hc₁_mem hr_nn hc₁_pos.le (hrlQ_def ▸ hr_bdsQ.1) hr_bdsQ.2.2.2.1
  have h1pr2_mem : (mkMid1PlusHalfInterval rRatioBox).mem mr :=
    mkMid1PlusHalfInterval_mem hr_mem
  have hcmBox_mem : (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) c₁Box).mem m := by
    rw [hm_eq]
    have h1pr2_nn : 0 ≤ mr := by dsimp [mr]; linarith
    have hlo_nn : 0 ≤ ((mkMid1PlusHalfInterval rRatioBox).loN : ℚ) /
        ((mkMid1PlusHalfInterval rRatioBox).loD : ℚ) := by
      unfold mkMid1PlusHalfInterval ratIntervalOfQ
      dsimp only
      rw [Rat.num_div_den]
      linarith [hr_bdsQ.1]
    exact mkProdRatInterval_mem h1pr2_mem hc₁_mem h1pr2_nn hc₁_pos.le hlo_nn hr_bdsQ.2.2.2.1
  have hLead_c := bMul_sound hth0 (bMin_sound hgL hgR hm_lead.2) ha_tot.1
  have hbr_c := rRatioBox.toBall_sound hr_mem hrRatio_ok
  have hbrm_c := (mkMid1PlusHalfInterval rRatioBox).toBall_sound h1pr2_mem hrm_ok
  have hbc0_c := (mkProdRatInterval rRatioBox c₁Box).toBall_sound hc0Box_mem hc0_ok
  have hbc1_c := c₁Box.toBall_sound hc₁_mem hc₁_ok
  have hbcm_c := (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) c₁Box).toBall_sound hcmBox_mem hcm_ok
  have hm_t2 := bMul_ok_imp ha_t2ch0.1
  have hs_t2 := bSub_ok_imp hm_t2.2
  have ha_L1 := bAdd_ok_imp hs_t2.1
  have hm_L1a := bMul_ok_imp ha_L1.1
  have hs_L1a := bSub_ok_imp hm_L1a.1
  have hs_L1b := bSub_ok_imp ha_L1.2
  have he0A_c := bOfRatQ_sound hs_L1a.1
  have he1A_c := bOfRatQ_sound hs_L1b.1
  have hL1_c : (bAdd (bMul (bSub (bOfRatQ dv.e0A) b1_2) rRatioBox.toBall) (bSub (bOfRatQ dv.e1A) b1_2)).contains
      (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) :=
    bAdd_sound
      (bMul_sound (bSub_sound he0A_c b1_2_sound hm_L1a.1) hbr_c ha_L1.1)
      (bSub_sound he1A_c b1_2_sound ha_L1.2)
      hs_t2.1
  have hs_t2c1 := bSub_ok_imp hs_t2.2
  have ha_t2c1 := bAdd_ok_imp hs_t2c1.1
  have hm_t2_0 := bMul_ok_imp ha_t2c1.1
  have hm_t2_1 := bMul_ok_imp ha_t2c1.2
  have ht2c1_c := bSub_sound
    (bAdd_sound
      (bMul_sound (bOfRatQ_sound hm_t2_0.1) (bMul_sound hbr_c hbc0_c hm_t2_0.2) ha_t2c1.1)
      (bMul_sound (bOfRatQ_sound hm_t2_1.1) hbc1_c ha_t2c1.2)
      hs_t2c1.1)
    (bMul_sound hbrm_c hbcm_c hs_t2c1.2)
    hs_t2.2
  have hT2Term_c := bMul_sound ht2 (bSub_sound hL1_c ht2c1_c hm_t2.2) ha_t2ch0.1
  have hCh_raw := smallOriginPolar_ch_sound B.mMax prest dv hthRest
    hL1_c he0A_c he1A_c hbr_c hbrm_c hbc0_c hbc1_c hbcm_c ha_t2ch0.2
  have hbc1_1mp0_c := smallOriginPolar_1mp0_sound p0 caQ cbQ hbc1_c hcb_pos hc₁_pos.le hc₁_le_cb
    (by linarith) hm_remlin.1
  have hPw_c := smallOriginPolar_pw_sound p0 prest dv caQ cbQ hthRest
    he0A_c he1A_c hbr_c hbrm_c hbc1_c hL1_c hbc1_1mp0_c
    hr_nn hmr_pos.le hc₁_pos.le hc₁_le_cb hcb_pos hq_rest_gt ha_remlin.2
  have hlL := polarLinAtB_sound dv bth0 th0 hth0 u1Hi rlQ htail4.1
  have hlR := polarLinAtB_sound dv bth0 th0 hth0 u1Hi rhQ htail4.2
  have hLinCoeff_c := bMin_sound hlL hlR ha_t2ch.2
  rcases smallOriginPolar_const_sound p0 dv caQ hbc1_c hc₁_pos.le hca0_b_cond ha_rem.2 with
    ⟨cTerm, hConst_c, hcTerm_le⟩
  have hu1_bds := evalU'Bounds_sound B rBox (mk1mRatPoint cbQ) (-1000) u1Hi htail1.2
    hband hρ_mem hρ_abs (mk1mRatPoint_mem cbQ) (by linarith)
  have hU_1c0 : (1 - (u1Hi : ℝ)) * c₀ ≤ evalUBasis B ρ (1 - c₀) - (1 - c₀) := by
    have h := evalUBasis_one_sub_ge_of_deriv_ub' B rBox hconc_ok hq hband hρ_mem hρ_abs
      hcb_pos hcb_lt1 hc₀_nn hc₀_le_cb hu1_bds.2.le
    linarith
  have hU_1c1 : (1 - (u1Hi : ℝ)) * c₁ ≤ evalUBasis B ρ (1 - c₁) - (1 - c₁) := by
    have h := evalUBasis_one_sub_ge_of_deriv_ub' B rBox hconc_ok hq hband hρ_mem hρ_abs
      hcb_pos hcb_lt1 hc₁_pos.le hc₁_le_cb hu1_bds.2.le
    linarith
  exact smallOriginPolar_core_sound B p0 prest dv u1Hi rlQ rhQ strict
    rfl rfl hLead_c hbc1_1mp0_c hT2Term_c hCh_raw hLinCoeff_c hPw_c hConst_c htot_chk
    hpow hthAt rfl rfl rfl rfl rfl rfl
    he_nn.1 he_nn.2.1 he_nn.2.2.1 he_nn.2.2.2 hq0_pos hq0_le1 hrl0 hc₁_pos hr_bds_R' hth0_nn
    hU_1c0 hU_1c1 hcTerm_le hfeas

set_option maxRecDepth 4096 in
/-- Soundness of `smallOriginPolar_ok`: certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict`
    across `ρ ∈ rBox`, `c₁ ∈ c₁Box` (`0 < c₁`), and `rl * c₁ ≤ c₀ ≤ rh * c₁`. -/
theorem smallOriginPolar_sound
    (B : MidRhoBasis) (rBox rRatioBox c₁Box : RatInterval)
    (pRef : Nat × Nat) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : smallOriginPolar_ok B rBox rRatioBox c₁Box pRef u1Hi dv strict = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_lo : (((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) : ℚ) : ℝ) * c₁ ≤ c₀)
    (hc₀_hi : c₀ ≤ (((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) : ℚ) : ℝ) * c₁)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginPolar_ok at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    simp only [hpow] at hok
    obtain ⟨hhdr, hok1⟩ := bool_if_not_false hok
    obtain ⟨hcond2, hok2⟩ := bool_if_not_false hok1
    set rlQ := (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)
    set rhQ := (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)
    set rmQ := (rlQ + rhQ) / 2
    set mrQ := (1 + rmQ) / 2
    have hd10 := (Bool.and_eq_true _ _).mp hhdr
    have hd9 := (Bool.and_eq_true _ _).mp hd10.1
    have hd8 := (Bool.and_eq_true _ _).mp hd9.1
    have hd7 := (Bool.and_eq_true _ _).mp hd8.1
    have hd6 := (Bool.and_eq_true _ _).mp hd7.1
    have hd5 := (Bool.and_eq_true _ _).mp hd6.1
    have hd4 := (Bool.and_eq_true _ _).mp hd5.1
    have hd3 := (Bool.and_eq_true _ _).mp hd4.1
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have he_nn := dualVec7_e_nonneg_sound hd1.1
    have hq_bds := of_decide_eq_true hd7.2
    have hpre_bds := List.all_eq_true.mp hd8.2
    have hr_bds := of_decide_eq_true hd9.2
    have hq0_pos : (0 : ℝ) < (dyadicToRat p0 : ℝ) := by exact_mod_cast hq_bds.1
    have hq0_lt_qRef : (dyadicToRat p0 : ℝ) < (dyadicToRat pRef : ℝ) := by exact_mod_cast hq_bds.2.1
    have hqRef_le1 : (dyadicToRat pRef : ℝ) ≤ 1 := by exact_mod_cast hq_bds.2.2
    have hq0_lt1 : (dyadicToRat p0 : ℝ) < 1 := lt_of_lt_of_le hq0_lt_qRef hqRef_le1
    have hq_rest_gt : ∀ pj ∈ prest, (0 : ℝ) < (dyadicToRat pj : ℝ) - (dyadicToRat p0 : ℝ) := by
      intro pj hpj
      have hle : (dyadicToRat pRef : ℝ) ≤ (dyadicToRat pj : ℝ) := by
        exact_mod_cast of_decide_eq_true (hpre_bds pj hpj)
      linarith
    have hrl0 : (0 : ℝ) ≤ (rlQ : ℝ) := by exact_mod_cast hr_bds.1
    have hrlh : (rlQ : ℝ) ≤ (rhQ : ℝ) := by exact_mod_cast hr_bds.2.1
    have hrh1 : (rhQ : ℝ) < 1 := by exact_mod_cast hr_bds.2.2.1
    have hc11 := (Bool.and_eq_true _ _).mp hcond2
    have hc10 := (Bool.and_eq_true _ _).mp hc11.1
    have hc9 := (Bool.and_eq_true _ _).mp hc10.1
    have hc8 := (Bool.and_eq_true _ _).mp hc9.1
    have hc7 := (Bool.and_eq_true _ _).mp hc8.1
    have hc6 := (Bool.and_eq_true _ _).mp hc7.1
    have hc5 := (Bool.and_eq_true _ _).mp hc6.1
    have hc4 := (Bool.and_eq_true _ _).mp hc5.1
    have hc3 := (Bool.and_eq_true _ _).mp hc4.1
    have hc2 := (Bool.and_eq_true _ _).mp hc3.1
    have hc1 := (Bool.and_eq_true _ _).mp hc2.1
    have hmr_nn : (0 : ℝ) ≤ (mrQ : ℝ) := by dsimp [mrQ, rmQ]; push_cast; linarith
    have hgL := polarGTanB_sound p0 dv rlQ rhQ rlQ hrl0 hmr_nn hc7.2 hc9.2 hc10.2
    have hgR := polarGTanB_sound p0 dv rlQ rhQ rhQ (le_trans hrl0 hrlh) hmr_nn hc8.2 hc9.2 hc11.2
    set bTh := B.thetaBall rBox
    have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
      thetaEnclosure_sound B rBox hρ_mem hband hc1.1
    cases hbTh_list : bTh with
    | nil =>
      simp only [hbTh_list] at hok2
      exact absurd hok2 (by decide)
    | cons bth0 bthRest =>
      simp only [hbTh_list] at hok2
      have hTh' : List.Forall₂ Ball48.contains (bth0 :: bthRest) (B.thetaAt ρ) := by
        rwa [← hbTh_list]
      cases hthAt : B.thetaAt ρ with
      | nil =>
        rw [hthAt] at hTh'
        exact False.elim (by cases hTh')
      | cons th0 thRest =>
        rw [hthAt] at hTh'
        cases hTh' with
        | cons hth0 hthRest =>
          have hok2' : polarCheckTail B rBox rRatioBox c₁Box p0 prest u1Hi dv strict
              bTh bth0 bthRest (polarGTanB p0 dv rlQ rhQ rlQ) (polarGTanB p0 dv rlQ rhQ rhQ) = true := by
            rwa [hbTh_list]
          exact polarCheckTail_sound B rBox rRatioBox c₁Box rlQ rhQ rfl rfl p0 prest u1Hi dv strict
            bTh bth0 bthRest (polarGTanB p0 dv rlQ rhQ rlQ) (polarGTanB p0 dv rlQ rhQ rhQ)
            hconc_ok hq hpow hTh hthAt hth0 hthRest hband hρ_mem hρ_abs
            hc1.2 hc2.2 hc3.2 hc4.2 hc5.2 hc6.2 hc₁_mem hc₁_pos hc₀_lo hc₀_hi
            hgL hgR ⟨he_nn.1, he_nn.2.1, he_nn.2.2.1, he_nn.2.2.2⟩
            hq0_pos hq0_lt1.le hq0_lt1 hq_rest_gt hrl0 hrh1 hr_bds hd10.2 hfeas hok2'

/-! #### Upgrade A: 1st-Order `c₁`-MVT + `nRSplit` Polar Cover (`smallOriginPolarMVT_ok` / `_sound`) -/

private def bPolarChDeriv (bTh : List Ball48) (bc : Ball48) : Ball48 :=
  let b1mc := bSub b1 bc
  let b1m2c := bSub b1 (bMul b2 bc)
  let b2x := bMul b2 b1m2c
  bChebDerivSum b2x (bNeg b1) (bNeg (bMul b2 b1mc)) b0 bTh b1 b1m2c b0 b1 b0 b0 b0

private lemma bPolarChDeriv_sound
    (bTh : List Ball48) (rTh : List ℝ) (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c)
    (hok : (bPolarChDeriv bTh bc).ok = true) :
    (bPolarChDeriv bTh bc).contains
      ((((List.range bTh.length).map (· + 1)).zip rTh).map
        (fun p => p.2 * (-chebT p.1 (1 - 2 * c) - 2 * (1 - c) * chebTp p.1 (1 - 2 * c)))).sum := by
  unfold bPolarChDeriv at hok ⊢
  dsimp only at hok ⊢
  have h1mc : (bSub b1 bc).ok = true → (bSub b1 bc).contains (1 - c) := fun h =>
    bSub_sound b1_sound hc h
  have h1m2c : (bSub b1 (bMul b2 bc)).ok = true →
      (bSub b1 (bMul b2 bc)).contains (1 - 2 * c) := fun h =>
    bSub_sound b1_sound (bMul_sound b2_sound hc (bSub_ok_imp h).2) h
  have hb2x : (bMul b2 (bSub b1 (bMul b2 bc))).ok = true →
      (bMul b2 (bSub b1 (bMul b2 bc))).contains (2 * (1 - 2 * c)) := fun h =>
    bMul_sound b2_sound (h1m2c (bMul_ok_imp h).2) h
  have hba : (bNeg b1).ok = true → (bNeg b1).contains (-1 : ℝ) := fun h =>
    bNeg_sound b1_sound h
  have hbb : (bNeg (bMul b2 (bSub b1 bc))).ok = true →
      (bNeg (bMul b2 (bSub b1 bc))).contains (-(2 * (1 - c))) := fun h => by
    have hn := bNeg_ok_imp h
    have hm := bMul_ok_imp hn
    exact bNeg_sound (bMul_sound b2_sound (h1mc hm.2) hn) h
  have hres := bChebDerivSum_sound hb2x hba hbb (fun _ => b0_sound) bTh rTh hTh 0
    b1 (bSub b1 (bMul b2 bc)) b0 b1 b0 b0 b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun h => by simpa [chebT] using h1m2c h)
    (fun _ => by simpa [chebTp] using b0_sound)
    (fun _ => by simpa [chebTp] using b1_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    b0_sound hok
  convert hres using 1
  simp only [Nat.zero_add, zero_add]
  congr 1
  apply List.map_congr_left
  intro p _
  ring

private lemma polarCh_mvt
    (mMax : ℕ) (prestLen : ℕ) (thRest : List ℝ)
    (l1Val e0A e1A r mr ca cb cmid c₁ : ℝ)
    (hca : ca ≤ c₁) (hcb : c₁ ≤ cb) (hcmid : ca ≤ cmid ∧ cmid ≤ cb) :
    ∃ ξ : ℝ, ca ≤ ξ ∧ ξ ≤ cb ∧
      ((((List.range mMax).map (· + 1)).zip (thRest.drop prestLen)).map
        (fun p => p.2 * (l1Val + (e0A * (r * ((1 - r * c₁) * chebT p.1 (1 - 2 * (r * c₁)) - 1)) +
          e1A * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
          mr * ((1 - mr * c₁) * chebT p.1 (1 - 2 * (mr * c₁)) - 1))))).sum =
      ((((List.range mMax).map (· + 1)).zip (thRest.drop prestLen)).map
        (fun p => p.2 * (l1Val + (e0A * (r * ((1 - r * cmid) * chebT p.1 (1 - 2 * (r * cmid)) - 1)) +
          e1A * ((1 - cmid) * chebT p.1 (1 - 2 * cmid) - 1) -
          mr * ((1 - mr * cmid) * chebT p.1 (1 - 2 * (mr * cmid)) - 1))))).sum +
        (c₁ - cmid) *
          (e0A * (r * r) * ((((List.range mMax).map (· + 1)).zip (thRest.drop prestLen)).map
            (fun p => p.2 * (-chebT p.1 (1 - 2 * (r * ξ)) - 2 * (1 - r * ξ) * chebTp p.1 (1 - 2 * (r * ξ))))).sum +
           e1A * ((((List.range mMax).map (· + 1)).zip (thRest.drop prestLen)).map
            (fun p => p.2 * (-chebT p.1 (1 - 2 * ξ) - 2 * (1 - ξ) * chebTp p.1 (1 - 2 * ξ)))).sum -
           (mr * mr) * ((((List.range mMax).map (· + 1)).zip (thRest.drop prestLen)).map
            (fun p => p.2 * (-chebT p.1 (1 - 2 * (mr * ξ)) - 2 * (1 - mr * ξ) * chebTp p.1 (1 - 2 * (mr * ξ))))).sum) := by
  let pairs := ((List.range mMax).map (· + 1)).zip (thRest.drop prestLen)
  let g : ℕ → ℝ → ℝ := fun k y => (1 - y) * chebT k (1 - 2 * y) - 1
  let dg : ℕ → ℝ → ℝ := fun k y => -chebT k (1 - 2 * y) - 2 * (1 - y) * chebTp k (1 - 2 * y)
  have hdg : ∀ (k : ℕ) (y : ℝ), HasDerivAt (g k) (dg k y) y := fun k y => by
    have h1y : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
    have hT := hasDerivAt_chebT_comp' k y
    have hm := (h1y.fun_mul hT).sub (hasDerivAt_const y (1 : ℝ))
    exact hm.congr_deriv (by dsimp [dg]; ring)
  let F : ℝ → ℝ := fun x =>
    (pairs.map (fun p => p.2 * (l1Val + (e0A * (r * g p.1 (r * x)) +
      e1A * g p.1 x - mr * g p.1 (mr * x))))).sum
  let F' : ℝ → ℝ := fun x =>
    (pairs.map (fun p => p.2 * (e0A * (r * r) * dg p.1 (r * x) +
      e1A * dg p.1 x - (mr * mr) * dg p.1 (mr * x)))).sum
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x => by
    refine hasDerivAt_list_sum' pairs
      (fun p y => p.2 * (l1Val + (e0A * (r * g p.1 (r * y)) +
        e1A * g p.1 y - mr * g p.1 (mr * y))))
      (fun p y => p.2 * (e0A * (r * r) * dg p.1 (r * y) +
        e1A * dg p.1 y - (mr * mr) * dg p.1 (mr * y))) x ?_
    intro p _
    have hd0 : HasDerivAt (fun t : ℝ => g p.1 (r * t)) (dg p.1 (r * x) * r) x :=
      (hdg p.1 (r * x)).comp x (by simpa using (hasDerivAt_id' x).const_mul r)
    have hd1 : HasDerivAt (fun t : ℝ => g p.1 t) (dg p.1 x) x := hdg p.1 x
    have hdm : HasDerivAt (fun t : ℝ => g p.1 (mr * t)) (dg p.1 (mr * x) * mr) x :=
      (hdg p.1 (mr * x)).comp x (by simpa using (hasDerivAt_id' x).const_mul mr)
    have hterm := ((hasDerivAt_const x l1Val).fun_add
      ((((hd0.const_mul r).const_mul e0A).fun_add (hd1.const_mul e1A)).fun_sub
        (hdm.const_mul mr))).const_mul p.2
    have hterm' : HasDerivAt (fun y : ℝ => p.2 * (l1Val + (e0A * (r * g p.1 (r * y)) +
        e1A * g p.1 y - mr * g p.1 (mr * y))))
        (p.2 * (e0A * (r * r) * dg p.1 (r * x) + e1A * dg p.1 x - (mr * mr) * dg p.1 (mr * x))) x :=
      hterm.congr_deriv (by ring)
    exact hterm'
  have hF'_eq : ∀ x : ℝ,
      F' x =
        e0A * (r * r) * (pairs.map (fun p => p.2 * dg p.1 (r * x))).sum +
        e1A * (pairs.map (fun p => p.2 * dg p.1 x)).sum -
        (mr * mr) * (pairs.map (fun p => p.2 * dg p.1 (mr * x))).sum := fun x => by
    dsimp [F']
    generalize pairs = ps
    induction ps with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [ih]
  have hcont_F : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF_deriv x).continuousAt)
  rcases lt_trichotomy c₁ cmid with hlt | heq | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' hlt
      hcont_F.continuousOn (fun x _ => hF_deriv x)
    refine ⟨ξ, le_trans hca hξ.1.le, le_trans hξ.2.le hcmid.2, ?_⟩
    have hdiff : F cmid - F c₁ = F' ξ * (cmid - c₁) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hres : F c₁ = F cmid + (c₁ - cmid) * F' ξ := by linarith
    simpa [F, F', pairs, g, dg, hF'_eq ξ] using hres
  · subst heq
    refine ⟨c₁, hca, hcb, ?_⟩
    simp [sub_self]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' hgt
      hcont_F.continuousOn (fun x _ => hF_deriv x)
    refine ⟨ξ, le_trans hcmid.1 hξ.1.le, le_trans hξ.2.le hcb, ?_⟩
    have hdiff : F c₁ - F cmid = F' ξ * (c₁ - cmid) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    have hres : F c₁ = F cmid + (c₁ - cmid) * F' ξ := by linarith
    simpa [F, F', pairs, g, dg, hF'_eq ξ] using hres

private def bPolarPwSumMVT (be0A be1A br brm bc1 bL1 bc1_1mp0 : Ball48)
    (ca cb : ℚ) (p0 : Nat × Nat) (prest : List (Nat × Nat)) (bthRest : List Ball48) : Ball48 :=
  bListSum ((prest.zip bthRest).map fun pt =>
    let pj := pt.1
    let bc1_pjmp0 :=
      if decide (ca = 0) then bPowDyadicDiffZero cb pj p0
      else bPowDyadicDiff bc1 pj p0
    let bLr_pj := bSub (bAdd (bMul be0A (bPowDyadic br pj.1 pj.2)) be1A) (bPowDyadic brm pj.1 pj.2)
    bMul pt.2 (bSub (bMul bc1_pjmp0 bLr_pj) (bMul bc1_1mp0 bL1)))

private lemma smallOriginPolarMVT_pw_sound
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (dv : DualVec7) (ca cb : ℚ)
    {bthRest : List Ball48} {thRest : List ℝ}
    (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {be0A be1A br brm bc1 bL1 bc1_1mp0 : Ball48}
    {r mr c₁ : ℝ}
    (he0A_c : be0A.contains (dv.e0A : ℝ))
    (he1A_c : be1A.contains (dv.e1A : ℝ))
    (hbr_c : br.contains r)
    (hbrm_c : brm.contains mr)
    (hbc1_c : bc1.contains c₁)
    (hL1_c : bL1.contains (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))
    (hbc1_1mp0_c : bc1_1mp0.contains (c₁ ^ (1 - (dyadicToRat p0 : ℝ))))
    (hr_nn : 0 ≤ r) (hmr_nn : 0 ≤ mr) (hc₁_nn : 0 ≤ c₁) (hc₁_le_cb : c₁ ≤ (cb : ℝ))
    (hok : (bPolarPwSumMVT be0A be1A br brm bc1 bL1 bc1_1mp0 ca cb p0 prest bthRest).ok = true) :
    (bPolarPwSumMVT be0A be1A br brm bc1 bL1 bc1_1mp0 ca cb p0 prest bthRest).contains
      (List.sum (((prest.map dyadicToRat).zip thRest).map
        (fun p => p.2 * (c₁ ^ ((p.1 : ℝ) - (dyadicToRat p0 : ℝ)) *
          ((dv.e0A : ℝ) * r ^ (p.1 : ℝ) + (dv.e1A : ℝ) - mr ^ (p.1 : ℝ)) -
          c₁ ^ (1 - (dyadicToRat p0 : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))))) := by
  unfold bPolarPwSumMVT at hok ⊢
  exact bZipSum_sound' prest bthRest thRest hthRest
    (fun pj =>
      let bc1_pjmp0 :=
        if decide (ca = 0) then bPowDyadicDiffZero cb pj p0
        else bPowDyadicDiff bc1 pj p0
      let bLr_pj := bSub (bAdd (bMul be0A (bPowDyadic br pj.1 pj.2)) be1A) (bPowDyadic brm pj.1 pj.2)
      bSub (bMul bc1_pjmp0 bLr_pj) (bMul bc1_1mp0 bL1))
    (fun q => c₁ ^ ((q : ℝ) - (dyadicToRat p0 : ℝ)) * ((dv.e0A : ℝ) * r ^ (q : ℝ) + (dv.e1A : ℝ) - mr ^ (q : ℝ)) -
      c₁ ^ (1 - (dyadicToRat p0 : ℝ)) * (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)))
    (fun pj _ hpok => by
      have hs_pj := bSub_ok_imp hpok
      have hm_p1 := bMul_ok_imp hs_pj.1
      have hs_Lr := bSub_ok_imp hm_p1.2
      have ha_Lr := bAdd_ok_imp hs_Lr.1
      have hm_Lr0 := bMul_ok_imp ha_Lr.1
      have hbc1_pj_c :
          (if decide (ca = 0) then bPowDyadicDiffZero cb pj p0
           else bPowDyadicDiff bc1 pj p0).contains
            (c₁ ^ ((dyadicToRat pj : ℝ) - (dyadicToRat p0 : ℝ))) := by
        by_cases hca_zero : ca = 0
        · simp only [hca_zero, decide_true, ↓reduceIte] at hm_p1 ⊢
          have hres := bPowDyadicDiffZero_sound cb pj p0 hc₁_nn hc₁_le_cb hm_p1.1
          rwa [← dyadicToRat_cast pj, ← dyadicToRat_cast p0] at hres
        · simp only [hca_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at hm_p1 ⊢
          have hres := bPowDyadicDiff_sound pj p0 hbc1_c hc₁_nn hm_p1.1
          rwa [← dyadicToRat_cast pj, ← dyadicToRat_cast p0] at hres
      have hq_eq : ((pj.1 : ℝ) / (2 : ℝ) ^ pj.2) = (dyadicToRat pj : ℝ) := by
        rw [dyadicToRat_cast]; unfold dyadicToReal; push_cast; rfl
      have hbr_pj := bPowDyadic_sound pj.1 pj.2 hbr_c hr_nn hm_Lr0.2
      have hbrm_pj := bPowDyadic_sound pj.1 pj.2 hbrm_c hmr_nn hs_Lr.2
      rw [hq_eq] at hbr_pj hbrm_pj
      have hLr_c := bSub_sound
        (bAdd_sound (bMul_sound he0A_c hbr_pj ha_Lr.1) he1A_c hs_Lr.1)
        hbrm_pj hm_p1.2
      exact bSub_sound (bMul_sound hbc1_pj_c hLr_c hs_pj.1)
        (bMul_sound hbc1_1mp0_c hL1_c hs_pj.2) hpok)
    hok

private lemma smallOriginPolarMVT_1mp0_sound
    (p0 : Nat × Nat) (ca cb : ℚ) {bc1 : Ball48} {c₁ : ℝ}
    (hbc1_c : bc1.contains c₁)
    (hc₁_nn : 0 ≤ c₁) (hc₁_le_cb : c₁ ≤ (cb : ℝ))
    (hok : (if decide (ca = 0) then bPowDyadicDiffZero cb (1, 0) p0
      else bPowDyadicDiff bc1 (1, 0) p0).ok = true) :
    (if decide (ca = 0) then bPowDyadicDiffZero cb (1, 0) p0
      else bPowDyadicDiff bc1 (1, 0) p0).contains (c₁ ^ (1 - (dyadicToRat p0 : ℝ))) := by
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  by_cases hca_zero : ca = 0
  · simp only [hca_zero, decide_true, ↓reduceIte] at hok ⊢
    have hres := bPowDyadicDiffZero_sound cb (1, 0) p0 hc₁_nn hc₁_le_cb hok
    rwa [hdy1, ← dyadicToRat_cast] at hres
  · simp only [hca_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hres := bPowDyadicDiff_sound (1, 0) p0 hbc1_c hc₁_nn hok
    rwa [hdy1, ← dyadicToRat_cast] at hres

private def polarCheckTailMVT (B : MidRhoBasis) (rSub rRatioBox c₁Box : RatInterval)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (ca cb rl rh : ℚ) (gL gR br brm bc0 bc1 bcm bc0Mid bcmid bcmMid bdc1 bL1 bT2C1
      bc1_1mp0 bConstTerm : Ball48)
    (t0MidL t1MidL tmMidL : List Ball48) : Bool :=
  if !rSub.toBall.ok then false
  else
    let bTh := B.thetaBall rSub
    match bTh with
    | [] => false
    | bth0 :: bthRest =>
      if !(bTh.all (·.ok) && bIsNonneg bth0) then false
      else
        let lL := polarLinAtB dv bth0 u1Hi rl
        let lR := polarLinAtB dv bth0 u1Hi rh
        let bH := bHRho rSub.toBall
        let bt2 := bEvalUT2 B.powers B.mMax bTh bH
        let bLead := bMul bth0 (bMin gL gR)
        let be0A := bOfRatQ dv.e0A
        let be1A := bOfRatQ dv.e1A
        let bT2Term := bMul bt2 (bSub bL1 bT2C1)
        let chTh := (bthRest.drop prest.length).take B.mMax
        let bChMid := bPolarChSum bL1 be0A be1A br brm
          (bSub b1 bc0Mid) (bSub b1 bcmid) (bSub b1 bcmMid) chTh t0MidL t1MidL tmMidL b0
        let bdg0 := bPolarChDeriv chTh bc0
        let bdg1 := bPolarChDeriv chTh bc1
        let bdgm := bPolarChDeriv chTh bcm
        let bHPrime := bSub (bAdd (bMul (bMul be0A (bSq br)) bdg0) (bMul be1A bdg1))
          (bMul (bSq brm) bdgm)
        let bChTerm := bAdd bChMid (bMul bdc1 bHPrime)
        let bPwTerm := bPolarPwSumMVT be0A be1A br brm bc1 bL1 bc1_1mp0 ca cb p0 prest bthRest
        let bLinCoeff := bMin lL lR
        let bRemLinScaled := bAdd (bMul bc1_1mp0 (bAdd (bAdd bT2Term bChTerm) bLinCoeff)) bPwTerm
        let bTot := bAdd bLead (bAdd bRemLinScaled bConstTerm)
        let _ := (rRatioBox, c₁Box)
        lL.ok && lR.ok && bt2.ok &&
          evalU'Bounds_ok B rSub (mk1mRatPoint cb) (-1000) u1Hi &&
          (if strict then bIsPos bTot else bIsNonneg bTot)

/-- Upgraded `Ball48` check for the factored `c₁^{q₀}` small-origin polar cover on
    `(rRatioBox = [rl, rh]) × (c₁Box = [ca, cb])`, using:
    (i) algebraic `c₁`-factoring in `bT2Term` and 1st-order `c₁`-MVT around `(ca + cb)/2`
        for `bPolarChSum`, eliminating `c0Box`/`c1Box`/`cmBox` decoupling loss;
    (ii) `nRSplit` (default `32`) `subRatInterval` subboxes of `rBox` to tighten `thetaBall`
         and `evalUT2` by `1/nRSplit`;
    (iii) `bPowDyadicDiffZero` for `ca = 0` and `bClamp01` for tiny `c₁`. -/
def smallOriginPolarMVT_ok (B : MidRhoBasis) (rBox rRatioBox c₁Box : RatInterval)
    (pRef : Nat × Nat) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (nRSplit : Nat := 32) : Bool :=
  match B.powers with
  | [] => false
  | p0 :: prest =>
    let q0 := dyadicToRat p0
    let qRef := dyadicToRat pRef
    let rLo := (rBox.loN : ℚ) / (rBox.loD : ℚ)
    let rHi := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
    let rl := (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)
    let rh := (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)
    let ca := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
    let cb := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
    let cmid := (ca + cb) / 2
    let rmBox := mkMid1PlusHalfInterval rRatioBox
    let c0Box := mkProdRatInterval rRatioBox c₁Box
    let cmBox := mkProdRatInterval rmBox c₁Box
    let cMidRat := ratIntervalOfQ cmid cmid
    let c0MidBox := mkProdRatInterval rRatioBox cMidRat
    let cmMidBox := mkProdRatInterval rmBox cMidRat
    let dc1Box := ratIntervalOfQ ((ca - cb) / 2) ((cb - ca) / 2)
    let rm := (rl + rh) / 2
    let mr := (1 + rm) / 2
    if !(dualVec7_e_nonneg dv &&
        !(Nat.beq rBox.loD 0) && !(Nat.beq rBox.hiD 0) &&
        !(Nat.beq rRatioBox.loD 0) && !(Nat.beq rRatioBox.hiD 0) &&
        !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
        decide (0 < nRSplit ∧ rLo ≤ rHi) &&
        decide (0 < q0 ∧ q0 < qRef ∧ qRef ≤ 1) &&
        prest.all (fun p => decide (qRef ≤ dyadicToRat p)) &&
        decide (0 ≤ rl ∧ rl ≤ rh ∧ rh < 1 ∧ 0 ≤ ca ∧ ca ≤ cb ∧ 0 < cb ∧ cb < 1) &&
        (if decide (ca = 0) then decide (0 ≤ dv.b) else true)) then false
    else
      let gL := polarGTanB p0 dv rl rh rl
      let gR := polarGTanB p0 dv rl rh rh
      if !(rRatioBox.toBall.ok && c₁Box.toBall.ok &&
          rmBox.toBall.ok && c0Box.toBall.ok && cmBox.toBall.ok &&
          c0MidBox.toBall.ok && cmMidBox.toBall.ok && dc1Box.toBall.ok &&
          (bOfRatQ cmid).ok && (bOfRatQ rl).ok && (bOfRatQ rh).ok && (bOfRatQ mr).ok &&
          gL.ok && gR.ok) then false
      else
        let be0A := bOfRatQ dv.e0A
        let be1A := bOfRatQ dv.e1A
        let br := rRatioBox.toBall
        let brm := rmBox.toBall
        let bc0 := bClamp01 c0Box.toBall
        let bc1 := bClamp01 c₁Box.toBall
        let bcm := bClamp01 cmBox.toBall
        let bc0Mid := bClamp01 c0MidBox.toBall
        let bcmid := bClamp01 (bOfRatQ cmid)
        let bcmMid := bClamp01 cmMidBox.toBall
        let bdc1 := dc1Box.toBall
        let bL1 := bAdd (bMul (bSub be0A b1_2) br) (bSub be1A b1_2)
        let bT2C1 := bMul bc1 (bSub (bAdd (bMul be0A (bSq br)) be1A) (bSq brm))
        let bx0Mid := bSub b1 (bMul b2 bc0Mid)
        let bx1Mid := bSub b1 (bMul b2 bcmid)
        let bxmMid := bSub b1 (bMul b2 bcmMid)
        let t0MidL := bChebList (bMul b2 bx0Mid) B.mMax b1 bx0Mid
        let t1MidL := bChebList (bMul b2 bx1Mid) B.mMax b1 bx1Mid
        let tmMidL := bChebList (bMul b2 bxmMid) B.mMax b1 bxmMid
        let bc1_1mp0 :=
          if decide (ca = 0) then bPowDyadicDiffZero cb (1, 0) p0
          else bPowDyadicDiff bc1 (1, 0) p0
        let bConstTerm :=
          if decide (ca = 0) then b0
          else bMul (bOfRatQ dv.b) (bPowDyadicDiff bc1 (0, 0) p0)
        (List.range nRSplit).all (fun k =>
          polarCheckTailMVT B (subRatInterval rLo rHi nRSplit k) rRatioBox c₁Box
            p0 prest u1Hi dv strict ca cb rl rh gL gR br brm bc0 bc1 bcm
            bc0Mid bcmid bcmMid bdc1 bL1 bT2C1 bc1_1mp0 bConstTerm t0MidL t1MidL tmMidL)

set_option maxRecDepth 4096 in
private lemma polarCheckTailMVT_sound
    (B : MidRhoBasis) (rBox rSub rRatioBox c₁Box : RatInterval)
    (rlQ rhQ caQ cbQ cmidQ : ℚ)
    (hrlQ_def : rlQ = (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ))
    (hrhQ_def : rhQ = (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ))
    (hcaQ_def : caQ = (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ))
    (hcbQ_def : cbQ = (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ))
    (hcmid_def : cmidQ = (caQ + cbQ) / 2)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (gL gR : Ball48)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hpow : B.powers = p0 :: prest)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_box : rBox.mem ρ) (hρ_mem : rSub.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hrRatio_ok : rRatioBox.toBall.ok = true)
    (hc₁_ok : c₁Box.toBall.ok = true)
    (hrm_ok : (mkMid1PlusHalfInterval rRatioBox).toBall.ok = true)
    (hc0_ok : (mkProdRatInterval rRatioBox c₁Box).toBall.ok = true)
    (hcm_ok : (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) c₁Box).toBall.ok = true)
    (hc0Mid_ok : (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall.ok = true)
    (hcmMid_ok : (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall.ok = true)
    (hdc1_ok : (ratIntervalOfQ ((caQ - cbQ) / 2) ((cbQ - caQ) / 2)).toBall.ok = true)
    (hcmid_ok : (bOfRatQ cmidQ).ok = true)
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_lo : (rlQ : ℝ) * c₁ ≤ c₀)
    (hc₀_hi : c₀ ≤ (rhQ : ℝ) * c₁)
    (hgL :
      let rm := ((rlQ + rhQ) / 2 : ℝ)
      let mr := (1 + rm) / 2
      gL.contains
        ((dv.e0A : ℝ) * (rlQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
          (mr ^ (dyadicToRat p0 : ℝ) + (1 / 2) * (dyadicToRat p0 : ℝ) * mr ^ ((dyadicToRat p0 : ℝ) - 1) * ((rlQ : ℝ) - rm))))
    (hgR :
      let rm := ((rlQ + rhQ) / 2 : ℝ)
      let mr := (1 + rm) / 2
      gR.contains
        ((dv.e0A : ℝ) * (rhQ : ℝ) ^ (dyadicToRat p0 : ℝ) + (dv.e1A : ℝ) -
          (mr ^ (dyadicToRat p0 : ℝ) + (1 / 2) * (dyadicToRat p0 : ℝ) * mr ^ ((dyadicToRat p0 : ℝ) - 1) * ((rhQ : ℝ) - rm))))
    (he_nn : (0 : ℝ) ≤ (dv.e0A : ℝ) ∧ (0 : ℝ) ≤ (dv.e0B : ℝ) ∧ (0 : ℝ) ≤ (dv.e1A : ℝ) ∧ (0 : ℝ) ≤ (dv.e1B : ℝ))
    (hq0_pos : (0 : ℝ) < (dyadicToRat p0 : ℝ))
    (hq0_le1 : (dyadicToRat p0 : ℝ) ≤ 1)
    (hrl0 : (0 : ℝ) ≤ (rlQ : ℝ))
    (hrh1 : (rhQ : ℝ) < 1)
    (hr_bdsQ : 0 ≤ rlQ ∧ rlQ ≤ rhQ ∧ rhQ < 1 ∧ 0 ≤ caQ ∧ caQ ≤ cbQ ∧ 0 < cbQ ∧ cbQ < 1)
    (hca0_b_cond : (if decide (caQ = 0) then decide (0 ≤ dv.b) else true) = true)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v)
    (hok :
      let be0A := bOfRatQ dv.e0A
      let be1A := bOfRatQ dv.e1A
      let br := rRatioBox.toBall
      let brm := (mkMid1PlusHalfInterval rRatioBox).toBall
      let bc0 := bClamp01 (mkProdRatInterval rRatioBox c₁Box).toBall
      let bc1 := bClamp01 c₁Box.toBall
      let bcm := bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) c₁Box).toBall
      let bc0Mid := bClamp01 (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall
      let bcmid := bClamp01 (bOfRatQ cmidQ)
      let bcmMid := bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall
      let bdc1 := (ratIntervalOfQ ((caQ - cbQ) / 2) ((cbQ - caQ) / 2)).toBall
      let bL1 := bAdd (bMul (bSub be0A b1_2) br) (bSub be1A b1_2)
      let bT2C1 := bMul bc1 (bSub (bAdd (bMul be0A (bSq br)) be1A) (bSq brm))
      let bx0Mid := bSub b1 (bMul b2 bc0Mid)
      let bx1Mid := bSub b1 (bMul b2 bcmid)
      let bxmMid := bSub b1 (bMul b2 bcmMid)
      let t0MidL := bChebList (bMul b2 bx0Mid) B.mMax b1 bx0Mid
      let t1MidL := bChebList (bMul b2 bx1Mid) B.mMax b1 bx1Mid
      let tmMidL := bChebList (bMul b2 bxmMid) B.mMax b1 bxmMid
      let bc1_1mp0 :=
        if decide (caQ = 0) then bPowDyadicDiffZero cbQ (1, 0) p0
        else bPowDyadicDiff bc1 (1, 0) p0
      let bConstTerm :=
        if decide (caQ = 0) then b0
        else bMul (bOfRatQ dv.b) (bPowDyadicDiff bc1 (0, 0) p0)
      polarCheckTailMVT B rSub rRatioBox c₁Box p0 prest u1Hi dv strict caQ cbQ rlQ rhQ gL gR
        br brm bc0 bc1 bcm bc0Mid bcmid bcmMid bdc1 bL1 bT2C1 bc1_1mp0 bConstTerm
        t0MidL t1MidL tmMidL = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  dsimp only at hok
  unfold polarCheckTailMVT at hok
  dsimp only at hok
  obtain ⟨hrSub_ok, hok1⟩ := bool_if_not_false hok
  set bTh := B.thetaBall rSub
  cases hbTh_list : bTh with
  | nil => simp [hbTh_list] at hok1
  | cons bth0 bthRest =>
    simp only [hbTh_list] at hok1
    obtain ⟨hth_cond, hok2⟩ := bool_if_not_false hok1
    have hth_pair := (Bool.and_eq_true _ _).mp hth_cond
    have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
      thetaEnclosure_sound B rSub hρ_mem hband (by dsimp [bTh] at hbTh_list; rw [hbTh_list]; exact hth_pair.1)
    have hTh' : List.Forall₂ Ball48.contains (bth0 :: bthRest) (B.thetaAt ρ) := by
      rwa [← hbTh_list]
    cases hthAt : B.thetaAt ρ with
    | nil =>
      rw [hthAt] at hTh'
      exact False.elim (by cases hTh')
    | cons th0 thRest =>
      rw [hthAt] at hTh'
      cases hTh' with
      | cons hth0 hthRest =>
        have hth0_nn : 0 ≤ th0 := bIsNonneg_sound hth_pair.2 hth0
        have htail := (Bool.and_eq_true _ _).mp hok2
        have htail1 := (Bool.and_eq_true _ _).mp htail.1
        have htail2 := (Bool.and_eq_true _ _).mp htail1.1
        have htail3 := (Bool.and_eq_true _ _).mp htail2.1
        have htot_chk := htail.2
        have htot_ok := bIfStrict_ok_imp htot_chk
        have ha_tot := bAdd_ok_imp htot_ok
        have ha_rem := bAdd_ok_imp ha_tot.2
        have ha_remlin := bAdd_ok_imp ha_rem.1
        have hm_remlin := bMul_ok_imp ha_remlin.1
        have ha_t2ch := bAdd_ok_imp hm_remlin.2
        have ha_t2ch0 := bAdd_ok_imp ha_t2ch.1
        have hm_lead := bMul_ok_imp ha_tot.1
        have hbt2_ok' : (bEvalUT2 B.powers B.mMax bTh (bHRho rSub.toBall)).ok = true := by
          rw [hbTh_list]; exact htail2.2
        have hbH_ok : (bHRho rSub.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok'
        have hH := bHRho_sound (rSub.toBall_sound hρ_mem hrSub_ok) hρ_abs hbH_ok
        have ht2_raw := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok'
        have ht2 : (bEvalUT2 B.powers B.mMax (bth0 :: bthRest) (bHRho rSub.toBall)).contains
            (evalUT2 (dyadicToRat p0 :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ)) := by
          rw [← hbTh_list, ← List.map_cons, ← hpow, ← hthAt]; exact ht2_raw
        set r : ℝ := c₀ / c₁
        have hr_eq : c₀ = r * c₁ := by dsimp [r]; field_simp [hc₁_pos.ne']
        have hr_mem : rRatioBox.mem r := by
          unfold RatInterval.mem; dsimp [r]
          rw [le_div_iff₀ hc₁_pos, div_le_iff₀ hc₁_pos]
          have hlo : ((rRatioBox.loN : ℝ) / (rRatioBox.loD : ℝ)) = (rlQ : ℝ) := by
            rw [hrlQ_def]; push_cast; rfl
          have hhi : ((rRatioBox.hiN : ℝ) / (rRatioBox.hiD : ℝ)) = (rhQ : ℝ) := by
            rw [hrhQ_def]; push_cast; rfl
          rw [hlo, hhi]
          exact ⟨hc₀_lo, hc₀_hi⟩
        have hr_bds_R := ratInterval_cast_bounds rRatioBox hr_mem
        have hr_bds_R' : (rlQ : ℝ) ≤ r ∧ r ≤ (rhQ : ℝ) := by
          rwa [← hrlQ_def, ← hrhQ_def] at hr_bds_R
        have hr_nn : 0 ≤ r := le_trans hrl0 hr_bds_R'.1
        have hc₀_nn : 0 ≤ c₀ := by rw [hr_eq]; exact mul_nonneg hr_nn hc₁_pos.le
        have hc₁_bds := ratInterval_cast_bounds c₁Box hc₁_mem
        have hc₁_bds' : (caQ : ℝ) ≤ c₁ ∧ c₁ ≤ (cbQ : ℝ) := by
          rwa [← hcaQ_def, ← hcbQ_def] at hc₁_bds
        have hcb_pos : (0 : ℝ) < (cbQ : ℝ) := by exact_mod_cast hr_bdsQ.2.2.2.2.2.1
        have hcb_lt1 : (cbQ : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.2.2.2.2.2
        have hc₁_le_cb : c₁ ≤ (cbQ : ℝ) := hc₁_bds'.2
        have hr_lt1 : r < 1 := lt_of_le_of_lt hr_bds_R'.2 hrh1
        have hc₀_lt_c₁ : c₀ < c₁ := by rw [hr_eq]; exact mul_lt_of_lt_one_left hc₁_pos hr_lt1
        have hc₁_lt1 : c₁ < 1 := lt_of_le_of_lt hc₁_le_cb hcb_lt1
        have hc₀_le_cb : c₀ ≤ (cbQ : ℝ) := le_trans hc₀_lt_c₁.le hc₁_le_cb
        set mr : ℝ := (1 + r) / 2
        set m : ℝ := (c₀ + c₁) / 2
        have hm_eq : m = mr * c₁ := by dsimp [m, mr]; rw [hr_eq]; ring
        have hmr_pos : 0 < mr := by dsimp [mr]; linarith
        have hmr_lt1 : mr < 1 := by dsimp [mr]; linarith
        have h1pr2_mem : (mkMid1PlusHalfInterval rRatioBox).mem mr :=
          mkMid1PlusHalfInterval_mem hr_mem
        have hLead_c := bMul_sound hth0 (bMin_sound hgL hgR hm_lead.2) ha_tot.1
        have hbr_c := rRatioBox.toBall_sound hr_mem hrRatio_ok
        have hbrm_c := (mkMid1PlusHalfInterval rRatioBox).toBall_sound h1pr2_mem hrm_ok
        have hbc1_c := bClamp01_sound (c₁Box.toBall_sound hc₁_mem hc₁_ok) hc₁_pos.le hc₁_lt1.le
        have hm_t2 := bMul_ok_imp ha_t2ch0.1
        have hs_t2 := bSub_ok_imp hm_t2.2
        have ha_L1 := bAdd_ok_imp hs_t2.1
        have hm_L1a := bMul_ok_imp ha_L1.1
        have hs_L1a := bSub_ok_imp hm_L1a.1
        have hs_L1b := bSub_ok_imp ha_L1.2
        have he0A_c := bOfRatQ_sound hs_L1a.1
        have he1A_c := bOfRatQ_sound hs_L1b.1
        have hL1_c : (bAdd (bMul (bSub (bOfRatQ dv.e0A) b1_2) rRatioBox.toBall) (bSub (bOfRatQ dv.e1A) b1_2)).contains
            (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) :=
          bAdd_sound
            (bMul_sound (bSub_sound he0A_c b1_2_sound hm_L1a.1) hbr_c ha_L1.1)
            (bSub_sound he1A_c b1_2_sound ha_L1.2)
            hs_t2.1
        have hT2C1_c :
            (bMul (bClamp01 c₁Box.toBall)
              (bSub (bAdd (bMul (bOfRatQ dv.e0A) (bSq rRatioBox.toBall)) (bOfRatQ dv.e1A))
                (bSq (mkMid1PlusHalfInterval rRatioBox).toBall))).contains
              ((dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m) := by
          have hm_c1 := bMul_ok_imp hs_t2.2
          have hs_q := bSub_ok_imp hm_c1.2
          have ha_q := bAdd_ok_imp hs_q.1
          have hm_q0 := bMul_ok_imp ha_q.1
          have hq_c := bSub_sound
            (bAdd_sound (bMul_sound (bOfRatQ_sound hm_q0.1) (bSq_sound hbr_c hm_q0.2) ha_q.1)
              (bOfRatQ_sound ha_q.2) hs_q.1)
            (bSq_sound hbrm_c hs_q.2) hm_c1.2
          have hmul_c := bMul_sound hbc1_c hq_c hs_t2.2
          have heq : c₁ * ((dv.e0A : ℝ) * (r * r) + (dv.e1A : ℝ) - mr * mr) =
              (dv.e0A : ℝ) * (r * c₀) + (dv.e1A : ℝ) * c₁ - mr * m := by
            rw [hr_eq, hm_eq]; ring
          rwa [← heq]
        have hT2Term_c := bMul_sound ht2 (bSub_sound hL1_c hT2C1_c hm_t2.2) ha_t2ch0.1
        have hcmid_bds : (caQ : ℝ) ≤ (cmidQ : ℝ) ∧ (cmidQ : ℝ) ≤ (cbQ : ℝ) := by
          have h1 : caQ ≤ cbQ := hr_bdsQ.2.2.2.2.1
          have h2 : caQ ≤ cmidQ := by rw [hcmid_def]; linarith
          have h3 : cmidQ ≤ cbQ := by rw [hcmid_def]; linarith
          exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
        have hcmid_nn : (0 : ℝ) ≤ (cmidQ : ℝ) :=
          le_trans (by exact_mod_cast hr_bdsQ.2.2.2.1) hcmid_bds.1
        have hcmid_le1 : (cmidQ : ℝ) ≤ 1 :=
          le_trans hcmid_bds.2 (by exact_mod_cast hr_bdsQ.2.2.2.2.2.2.le)
        obtain ⟨ξ, hξ_ca, hξ_cb, hch_mvt⟩ := polarCh_mvt B.mMax (prest.map dyadicToRat).length thRest
          (((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2))
          (dv.e0A : ℝ) (dv.e1A : ℝ) r mr (caQ : ℝ) (cbQ : ℝ) (cmidQ : ℝ) c₁
          hc₁_bds'.1 hc₁_bds'.2 hcmid_bds
        have hξ_mem : c₁Box.mem ξ := by
          unfold RatInterval.mem
          have hlo : ((c₁Box.loN : ℝ) / (c₁Box.loD : ℝ)) = (caQ : ℝ) := by
            rw [hcaQ_def]; push_cast; rfl
          have hhi : ((c₁Box.hiN : ℝ) / (c₁Box.hiD : ℝ)) = (cbQ : ℝ) := by
            rw [hcbQ_def]; push_cast; rfl
          rw [hlo, hhi]
          exact ⟨hξ_ca, hξ_cb⟩
        have hξ_nn : 0 ≤ ξ := le_trans (by exact_mod_cast hr_bdsQ.2.2.2.1) hξ_ca
        have hξ_le1 : ξ ≤ 1 := le_trans hξ_cb hcb_lt1.le
        have hrξ_mem : (mkProdRatInterval rRatioBox c₁Box).mem (r * ξ) :=
          mkProdRatInterval_mem hr_mem hξ_mem hr_nn hξ_nn (hrlQ_def ▸ hr_bdsQ.1) (hcaQ_def ▸ hr_bdsQ.2.2.2.1)
        have hmrξ_mem : (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) c₁Box).mem (mr * ξ) := by
          have hlo_nn : 0 ≤ ((mkMid1PlusHalfInterval rRatioBox).loN : ℚ) /
              ((mkMid1PlusHalfInterval rRatioBox).loD : ℚ) := by
            unfold mkMid1PlusHalfInterval ratIntervalOfQ; dsimp only
            rw [Rat.num_div_den]; linarith [hr_bdsQ.1]
          exact mkProdRatInterval_mem h1pr2_mem hξ_mem hmr_pos.le hξ_nn hlo_nn (hcaQ_def ▸ hr_bdsQ.2.2.2.1)
        have hrξ_nn : 0 ≤ r * ξ := mul_nonneg hr_nn hξ_nn
        have hrξ_le1 : r * ξ ≤ 1 := mul_le_one₀ hr_lt1.le hξ_nn hξ_le1
        have hmrξ_nn : 0 ≤ mr * ξ := mul_nonneg hmr_pos.le hξ_nn
        have hmrξ_le1 : mr * ξ ≤ 1 := mul_le_one₀ hmr_lt1.le hξ_nn hξ_le1
        have hbc0_ξ := bClamp01_sound ((mkProdRatInterval rRatioBox c₁Box).toBall_sound hrξ_mem hc0_ok) hrξ_nn hrξ_le1
        have hbc1_ξ := bClamp01_sound (c₁Box.toBall_sound hξ_mem hc₁_ok) hξ_nn hξ_le1
        have hbcm_ξ := bClamp01_sound ((mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) c₁Box).toBall_sound hmrξ_mem hcm_ok) hmrξ_nn hmrξ_le1
        have hcmid_mem : (ratIntervalOfQ cmidQ cmidQ).mem (cmidQ : ℝ) :=
          ratIntervalOfQ_mem le_rfl le_rfl
        have hrcmid_mem : (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).mem (r * (cmidQ : ℝ)) :=
          mkProdRatInterval_mem hr_mem hcmid_mem hr_nn hcmid_nn (hrlQ_def ▸ hr_bdsQ.1) (by
            unfold ratIntervalOfQ; dsimp only; rw [Rat.num_div_den]
            exact_mod_cast hcmid_nn)
        have hmrcmid_mem : (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).mem (mr * (cmidQ : ℝ)) := by
          have hlo_nn : 0 ≤ ((mkMid1PlusHalfInterval rRatioBox).loN : ℚ) /
              ((mkMid1PlusHalfInterval rRatioBox).loD : ℚ) := by
            unfold mkMid1PlusHalfInterval ratIntervalOfQ; dsimp only
            rw [Rat.num_div_den]; linarith [hr_bdsQ.1]
          exact mkProdRatInterval_mem h1pr2_mem hcmid_mem hmr_pos.le hcmid_nn hlo_nn (by
            unfold ratIntervalOfQ; dsimp only; rw [Rat.num_div_den]
            exact_mod_cast hcmid_nn)
        have hrcmid_nn : 0 ≤ r * (cmidQ : ℝ) := mul_nonneg hr_nn hcmid_nn
        have hrcmid_le1 : r * (cmidQ : ℝ) ≤ 1 := mul_le_one₀ hr_lt1.le hcmid_nn hcmid_le1
        have hmrcmid_nn : 0 ≤ mr * (cmidQ : ℝ) := mul_nonneg hmr_pos.le hcmid_nn
        have hmrcmid_le1 : mr * (cmidQ : ℝ) ≤ 1 := mul_le_one₀ hmr_lt1.le hcmid_nn hcmid_le1
        have hbc0Mid_c := bClamp01_sound ((mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall_sound hrcmid_mem hc0Mid_ok) hrcmid_nn hrcmid_le1
        have hbcmid_c := bClamp01_sound (bOfRatQ_sound hcmid_ok) hcmid_nn hcmid_le1
        have hbcmMid_c := bClamp01_sound ((mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall_sound hmrcmid_mem hcmMid_ok) hmrcmid_nn hmrcmid_le1
        have ha_ch := bAdd_ok_imp ha_t2ch0.2
        have ha_ch_take_ok :
            (bPolarChSum (bAdd (bMul (bSub (bOfRatQ dv.e0A) b1_2) rRatioBox.toBall) (bSub (bOfRatQ dv.e1A) b1_2))
              (bOfRatQ dv.e0A) (bOfRatQ dv.e1A) rRatioBox.toBall (mkMid1PlusHalfInterval rRatioBox).toBall
              (bSub b1 (bClamp01 (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall))
              (bSub b1 (bClamp01 (bOfRatQ cmidQ)))
              (bSub b1 (bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall))
              ((bthRest.drop prest.length).take B.mMax)
              (bChebList (bMul b2 (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall))))
                ((bthRest.drop prest.length).take B.mMax).length b1
                (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall))))
              (bChebList (bMul b2 (bSub b1 (bMul b2 (bClamp01 (bOfRatQ cmidQ)))))
                ((bthRest.drop prest.length).take B.mMax).length b1
                (bSub b1 (bMul b2 (bClamp01 (bOfRatQ cmidQ)))))
              (bChebList (bMul b2 (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall))))
                ((bthRest.drop prest.length).take B.mMax).length b1
                (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall))))
              b0).ok = true := by
          have h := ha_ch.1
          rw [bPolarChSum_eq_take _ _ _ _ _ _ _ _ ((bthRest.drop prest.length).take B.mMax)
            ((bthRest.drop prest.length).take B.mMax).length _ _ _ _ le_rfl] at h
          rw [bChebList_take _ _ B.mMax _ _ (List.length_take_le _ _),
              bChebList_take _ _ B.mMax _ _ (List.length_take_le _ _),
              bChebList_take _ _ B.mMax _ _ (List.length_take_le _ _)] at h
          exact h
        have hChMid_c_take := smallOriginPolar_ch_sound B.mMax prest dv hthRest
          hL1_c he0A_c he1A_c hbr_c hbrm_c hbc0Mid_c hbcmid_c hbcmMid_c ha_ch_take_ok
        have hChMid_c :
            (bPolarChSum (bAdd (bMul (bSub (bOfRatQ dv.e0A) b1_2) rRatioBox.toBall) (bSub (bOfRatQ dv.e1A) b1_2))
              (bOfRatQ dv.e0A) (bOfRatQ dv.e1A) rRatioBox.toBall (mkMid1PlusHalfInterval rRatioBox).toBall
              (bSub b1 (bClamp01 (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall))
              (bSub b1 (bClamp01 (bOfRatQ cmidQ)))
              (bSub b1 (bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall))
              ((bthRest.drop prest.length).take B.mMax)
              (bChebList (bMul b2 (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall))))
                B.mMax b1 (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval rRatioBox (ratIntervalOfQ cmidQ cmidQ)).toBall))))
              (bChebList (bMul b2 (bSub b1 (bMul b2 (bClamp01 (bOfRatQ cmidQ)))))
                B.mMax b1 (bSub b1 (bMul b2 (bClamp01 (bOfRatQ cmidQ)))))
              (bChebList (bMul b2 (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall))))
                B.mMax b1 (bSub b1 (bMul b2 (bClamp01 (mkProdRatInterval (mkMid1PlusHalfInterval rRatioBox) (ratIntervalOfQ cmidQ cmidQ)).toBall))))
              b0).contains
              (List.sum ((((List.range B.mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
                (fun p => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
                  ((dv.e0A : ℝ) * (r * ((1 - r * (cmidQ : ℝ)) * chebT p.1 (1 - 2 * (r * (cmidQ : ℝ))) - 1)) +
                   (dv.e1A : ℝ) * ((1 - (cmidQ : ℝ)) * chebT p.1 (1 - 2 * (cmidQ : ℝ)) - 1) -
                   mr * ((1 - mr * (cmidQ : ℝ)) * chebT p.1 (1 - 2 * (mr * (cmidQ : ℝ))) - 1)))))) := by
          rw [bPolarChSum_eq_take _ _ _ _ _ _ _ _ ((bthRest.drop prest.length).take B.mMax)
                ((bthRest.drop prest.length).take B.mMax).length _ _ _ _ le_rfl,
              bChebList_take _ _ B.mMax _ _ (List.length_take_le _ _),
              bChebList_take _ _ B.mMax _ _ (List.length_take_le _ _),
              bChebList_take _ _ B.mMax _ _ (List.length_take_le _ _)]
          exact hChMid_c_take
        simp only [List.length_map] at hChMid_c
        have hm_dc1 := bMul_ok_imp ha_ch.2
        have hs_hp := bSub_ok_imp hm_dc1.2
        have ha_hp := bAdd_ok_imp hs_hp.1
        have hm_hp0 := bMul_ok_imp ha_hp.1
        have hm_hp0r := bMul_ok_imp hm_hp0.1
        have hm_hp1 := bMul_ok_imp ha_hp.2
        have hm_hpm := bMul_ok_imp hs_hp.2
        have hch_fa : List.Forall₂ Ball48.contains
            ((bthRest.drop prest.length).take B.mMax) ((thRest.drop prest.length).take B.mMax) :=
          forall₂_take' B.mMax (forall₂_drop' prest.length hthRest)
        have hch_len : ((bthRest.drop prest.length).take B.mMax).length =
            ((thRest.drop prest.length).take B.mMax).length := hch_fa.length_eq
        have hdg0_c := bPolarChDeriv_sound _ _ hch_fa hbc0_ξ hm_hp0.2
        have hdg1_c := bPolarChDeriv_sound _ _ hch_fa hbc1_ξ hm_hp1.2
        have hdgm_c := bPolarChDeriv_sound _ _ hch_fa hbcm_ξ hm_hpm.2
        rw [hch_len, ← zip_range_shift_take' B.mMax 1] at hdg0_c hdg1_c hdgm_c
        simp only [Nat.add_one, List.length_map, List.length_range] at hdg0_c hdg1_c hdgm_c
        have hHPrime_c := bSub_sound
          (bAdd_sound
            (bMul_sound (bMul_sound (bOfRatQ_sound hm_hp0r.1) (bSq_sound hbr_c hm_hp0r.2) hm_hp0.1) hdg0_c ha_hp.1)
            (bMul_sound (bOfRatQ_sound hm_hp1.1) hdg1_c ha_hp.2) hs_hp.1)
          (bMul_sound (bSq_sound hbrm_c hm_hpm.1) hdgm_c hs_hp.2) hm_dc1.2
        have hdc1_mem : (ratIntervalOfQ ((caQ - cbQ) / 2) ((cbQ - caQ) / 2)).mem (c₁ - (cmidQ : ℝ)) := by
          apply ratIntervalOfQ_mem
          · have h1 : (caQ : ℝ) - (cbQ : ℝ) ≤ 2 * (c₁ - (cmidQ : ℝ)) := by
              have hcm : (cmidQ : ℝ) = ((caQ : ℝ) + (cbQ : ℝ)) / 2 := by rw [hcmid_def]; push_cast; rfl
              linarith [hc₁_bds'.1]
            push_cast; linarith
          · have h1 : 2 * (c₁ - (cmidQ : ℝ)) ≤ (cbQ : ℝ) - (caQ : ℝ) := by
              have hcm : (cmidQ : ℝ) = ((caQ : ℝ) + (cbQ : ℝ)) / 2 := by rw [hcmid_def]; push_cast; rfl
              linarith [hc₁_bds'.2]
            push_cast; linarith
        have hdc1_c := (ratIntervalOfQ ((caQ - cbQ) / 2) ((cbQ - caQ) / 2)).toBall_sound hdc1_mem hdc1_ok
        have hCh_raw := bAdd_sound hChMid_c (bMul_sound hdc1_c hHPrime_c ha_ch.2) ha_t2ch0.2
        have hCh_eq :
            ((((List.range B.mMax).map (· + 1)).zip (thRest.drop prest.length)).map
              (fun p => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
                ((dv.e0A : ℝ) * (r * ((1 - c₀) * chebT p.1 (1 - 2 * c₀) - 1)) +
                 (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
                 mr * ((1 - m) * chebT p.1 (1 - 2 * m) - 1))))) =
            ((((List.range B.mMax).map (· + 1)).zip (thRest.drop prest.length)).map
              (fun p => p.2 * ((((dv.e0A : ℝ) - 1 / 2) * r + ((dv.e1A : ℝ) - 1 / 2)) +
                ((dv.e0A : ℝ) * (r * ((1 - r * c₁) * chebT p.1 (1 - 2 * (r * c₁)) - 1)) +
                 (dv.e1A : ℝ) * ((1 - c₁) * chebT p.1 (1 - 2 * c₁) - 1) -
                 mr * ((1 - mr * c₁) * chebT p.1 (1 - 2 * (mr * c₁)) - 1))))) := by
          rw [hr_eq, hm_eq]
        have hCh_c := hCh_raw
        rw [List.length_map] at hch_mvt
        rw [← hch_mvt, ← hCh_eq] at hCh_c
        have hbc1_1mp0_c := smallOriginPolarMVT_1mp0_sound p0 caQ cbQ hbc1_c hc₁_pos.le hc₁_le_cb hm_remlin.1
        have hPw_c := smallOriginPolarMVT_pw_sound p0 prest dv caQ cbQ hthRest
          he0A_c he1A_c hbr_c hbrm_c hbc1_c hL1_c hbc1_1mp0_c
          hr_nn hmr_pos.le hc₁_pos.le hc₁_le_cb ha_remlin.2
        have hlL := polarLinAtB_sound dv bth0 th0 hth0 u1Hi rlQ htail3.1
        have hlR := polarLinAtB_sound dv bth0 th0 hth0 u1Hi rhQ htail3.2
        have hLinCoeff_c := bMin_sound hlL hlR ha_t2ch.2
        rcases smallOriginPolar_const_sound p0 dv caQ hbc1_c hc₁_pos.le hca0_b_cond ha_rem.2 with
          ⟨cTerm, hConst_c, hcTerm_le⟩
        have hu1_bds := evalU'Bounds_sound B rSub (mk1mRatPoint cbQ) (-1000) u1Hi htail1.2
          hband hρ_mem hρ_abs (mk1mRatPoint_mem cbQ) (by linarith)
        have hU_1c0 : (1 - (u1Hi : ℝ)) * c₀ ≤ evalUBasis B ρ (1 - c₀) - (1 - c₀) := by
          have h := evalUBasis_one_sub_ge_of_deriv_ub' B rBox hconc_ok hq hband hρ_box hρ_abs
            hcb_pos hcb_lt1 hc₀_nn hc₀_le_cb hu1_bds.2.le
          linarith
        have hU_1c1 : (1 - (u1Hi : ℝ)) * c₁ ≤ evalUBasis B ρ (1 - c₁) - (1 - c₁) := by
          have h := evalUBasis_one_sub_ge_of_deriv_ub' B rBox hconc_ok hq hband hρ_box hρ_abs
            hcb_pos hcb_lt1 hc₁_pos.le hc₁_le_cb hu1_bds.2.le
          linarith
        exact smallOriginPolar_core_sound B p0 prest dv u1Hi rlQ rhQ strict
          rfl rfl hLead_c hbc1_1mp0_c hT2Term_c hCh_c hLinCoeff_c hPw_c hConst_c htot_chk
          hpow hthAt rfl rfl rfl rfl rfl (by simp [List.length_map])
          he_nn.1 he_nn.2.1 he_nn.2.2.1 he_nn.2.2.2 hq0_pos hq0_le1 hrl0 hc₁_pos hr_bds_R' hth0_nn
          hU_1c0 hU_1c1 hcTerm_le hfeas

set_option maxRecDepth 4096 in
/-- Soundness of `smallOriginPolarMVT_ok`: certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict`
    across `ρ ∈ rBox`, `c₁ ∈ c₁Box` (`0 < c₁`), and `rl * c₁ ≤ c₀ ≤ rh * c₁`. -/
theorem smallOriginPolarMVT_sound
    (B : MidRhoBasis) (rBox rRatioBox c₁Box : RatInterval)
    (pRef : Nat × Nat) (u1Hi : ℚ) (dv : DualVec7) (strict : Bool)
    (nRSplit : Nat := 32)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : smallOriginPolarMVT_ok B rBox rRatioBox c₁Box pRef u1Hi dv strict nRSplit = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_lo : (((rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ) : ℚ) : ℝ) * c₁ ≤ c₀)
    (hc₀_hi : c₀ ≤ (((rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ) : ℚ) : ℝ) * c₁)
    (hfeas : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK ρ u v) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginPolarMVT_ok at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    simp only [hpow] at hok
    obtain ⟨hhdr, hok1⟩ := bool_if_not_false hok
    obtain ⟨hcond2, hok2⟩ := bool_if_not_false hok1
    set rLo := (rBox.loN : ℚ) / (rBox.loD : ℚ)
    set rHi := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
    set rlQ := (rRatioBox.loN : ℚ) / (rRatioBox.loD : ℚ)
    set rhQ := (rRatioBox.hiN : ℚ) / (rRatioBox.hiD : ℚ)
    set caQ := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
    set cbQ := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
    set cmidQ := (caQ + cbQ) / 2
    set rmQ := (rlQ + rhQ) / 2
    set mrQ := (1 + rmQ) / 2
    have hd11 := (Bool.and_eq_true _ _).mp hhdr
    have hd10 := (Bool.and_eq_true _ _).mp hd11.1
    have hd9 := (Bool.and_eq_true _ _).mp hd10.1
    have hd8 := (Bool.and_eq_true _ _).mp hd9.1
    have hd7 := (Bool.and_eq_true _ _).mp hd8.1
    have hd6 := (Bool.and_eq_true _ _).mp hd7.1
    have hd5 := (Bool.and_eq_true _ _).mp hd6.1
    have hd4 := (Bool.and_eq_true _ _).mp hd5.1
    have hd3 := (Bool.and_eq_true _ _).mp hd4.1
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have he_nn := dualVec7_e_nonneg_sound hd1.1
    have hrSplit_bds := of_decide_eq_true hd7.2
    have hq_bds := of_decide_eq_true hd8.2
    have hr_bds := of_decide_eq_true hd10.2
    have hq0_pos : (0 : ℝ) < (dyadicToRat p0 : ℝ) := by exact_mod_cast hq_bds.1
    have hq0_lt1 : (dyadicToRat p0 : ℝ) < 1 :=
      by exact_mod_cast lt_of_lt_of_le hq_bds.2.1 hq_bds.2.2
    have hrl0 : (0 : ℝ) ≤ (rlQ : ℝ) := by exact_mod_cast hr_bds.1
    have hrlh : (rlQ : ℝ) ≤ (rhQ : ℝ) := by exact_mod_cast hr_bds.2.1
    have hrh1 : (rhQ : ℝ) < 1 := by exact_mod_cast hr_bds.2.2.1
    have hc14 := (Bool.and_eq_true _ _).mp hcond2
    have hc13 := (Bool.and_eq_true _ _).mp hc14.1
    have hc12 := (Bool.and_eq_true _ _).mp hc13.1
    have hc11 := (Bool.and_eq_true _ _).mp hc12.1
    have hc10 := (Bool.and_eq_true _ _).mp hc11.1
    have hc9 := (Bool.and_eq_true _ _).mp hc10.1
    have hc8 := (Bool.and_eq_true _ _).mp hc9.1
    have hc7 := (Bool.and_eq_true _ _).mp hc8.1
    have hc6 := (Bool.and_eq_true _ _).mp hc7.1
    have hc5 := (Bool.and_eq_true _ _).mp hc6.1
    have hc4 := (Bool.and_eq_true _ _).mp hc5.1
    have hc3 := (Bool.and_eq_true _ _).mp hc4.1
    have hc2 := (Bool.and_eq_true _ _).mp hc3.1
    have hmr_nn : (0 : ℝ) ≤ (mrQ : ℝ) := by dsimp [mrQ, rmQ]; push_cast; linarith
    have hgL := polarGTanB_sound p0 dv rlQ rhQ rlQ hrl0 hmr_nn hc10.2 hc12.2 hc13.2
    have hgR := polarGTanB_sound p0 dv rlQ rhQ rhQ (le_trans hrl0 hrlh) hmr_nn hc11.2 hc12.2 hc14.2
    have hρ_bds := ratInterval_cast_bounds rBox hρ_mem
    have hρ_lo : (rLo : ℝ) ≤ ρ := by dsimp [rLo]; push_cast at hρ_bds ⊢; exact hρ_bds.1
    have hρ_hi : ρ ≤ (rHi : ℝ) := by dsimp [rHi]; push_cast at hρ_bds ⊢; exact hρ_bds.2
    obtain ⟨k, hk_mem, hρ_sub⟩ :=
      subRatInterval_covers hrSplit_bds.1 hrSplit_bds.2 hρ_lo hρ_hi
    have hsub_k := List.all_eq_true.mp hok2 k hk_mem
    exact polarCheckTailMVT_sound B rBox (subRatInterval rLo rHi nRSplit k) rRatioBox c₁Box
      rlQ rhQ caQ cbQ cmidQ rfl rfl rfl rfl rfl p0 prest u1Hi dv strict
      (polarGTanB p0 dv rlQ rhQ rlQ) (polarGTanB p0 dv rlQ rhQ rhQ)
      hconc_ok hq hpow hband hρ_mem hρ_sub hρ_abs
      hc2.1 hc2.2 hc3.2 hc4.2 hc5.2 hc6.2 hc7.2 hc8.2 hc9.2
      hc₁_mem hc₁_pos hc₀_lo hc₀_hi hgL hgR
      ⟨he_nn.1, he_nn.2.1, he_nn.2.2.1, he_nn.2.2.2⟩
      hq0_pos hq0_lt1.le hrl0 hrh1 hr_bds hd11.2 hfeas hsub_k

end SmallOriginPolar
set_option maxRecDepth 512

/-! ### 2. Homogeneous `1 / √v` Lower Bound, Small-Origin Feasibility & `smallOriginRToOne` -/

section SmallOriginRToOne

/-- Homogeneous degree-`1/2` diagonal lower bound for `bellmanK`:
    for `0 ≤ ρ ≤ 1`, `0 ≤ u ≤ v ≤ 1`, `0 < v`:
    `(√u + √v)/2 + ((1 - ρ^2)/(8 * √v)) * (√v - √u)^2 ≤ bellmanK ρ u v`. -/
theorem bellmanK_diag_lower_bound_div_sqrt_v {ρ u v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (_hv1 : v ≤ 1) (hv0 : 0 < v) :
    (Real.sqrt u + Real.sqrt v) / 2 +
      ((1 - ρ ^ 2) / (8 * Real.sqrt v)) * (Real.sqrt v - Real.sqrt u) ^ 2 ≤
      bellmanK ρ u v := by
  set s := u / v
  have hs0 : 0 ≤ s := div_nonneg hu0 hv0.le
  have hs1 : s ≤ 1 := (div_le_one hv0).mpr huv
  have h1 := bellmanK_diag_lower_bound hρ0 hρ1 hs0 hs1 le_rfl
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hsqrt_s : Real.sqrt s * Real.sqrt v = Real.sqrt u := by
    rw [Real.sqrt_div hu0, div_mul_cancel₀ _ hsv.ne']
  have hK_scale : Real.sqrt v * bellmanK ρ s 1 = bellmanK ρ u v := by
    unfold bellmanK
    have hm1 : Real.sqrt v * Real.sqrt ((1 + ρ) / 2 * s + (1 - ρ) / 2 * 1) =
        Real.sqrt ((1 + ρ) / 2 * u + (1 - ρ) / 2 * v) := by
      rw [← Real.sqrt_mul hv0.le]
      congr 1; dsimp [s]; field_simp [hv0.ne']
    have hm2 : Real.sqrt v * Real.sqrt ((1 - ρ) / 2 * s + (1 + ρ) / 2 * 1) =
        Real.sqrt ((1 - ρ) / 2 * u + (1 + ρ) / 2 * v) := by
      rw [← Real.sqrt_mul hv0.le]
      congr 1; dsimp [s]; field_simp [hv0.ne']
    linarith [hm1, hm2]
  have hmul := mul_le_mul_of_nonneg_left h1 hsv.le
  rw [hK_scale] at hmul
  have hlhs : Real.sqrt v *
      ((Real.sqrt s + Real.sqrt 1) / 2 + ((1 - ρ ^ 2) / 8) * (Real.sqrt 1 - Real.sqrt s) ^ 2) =
      (Real.sqrt u + Real.sqrt v) / 2 +
        ((1 - ρ ^ 2) / (8 * Real.sqrt v)) * (Real.sqrt v - Real.sqrt u) ^ 2 := by
    rw [Real.sqrt_one]
    have hs_div : Real.sqrt s = Real.sqrt u / Real.sqrt v := by
      rw [← hsqrt_s, mul_div_cancel_right₀ _ hsv.ne']
    rw [hs_div]
    field_simp [hsv.ne']
  linarith [hmul, hlhs]

/-- Parametric homogeneous `r → 1` small-origin dual vector (`b = e0B = e1B = 0`). -/
noncomputable def rToOneOriginDual (A cDelta t : ℝ) : DualVec7R :=
  let eps := A * t
  let delta := cDelta * t ^ 2
  { b := 0,
    a0 := (1 - delta) / 2 - eps,
    a1 := (1 - delta) / 2 + eps,
    e0A := (1 - delta) / 2 - eps,
    e0B := 0,
    e1A := (1 - delta) / 2 + eps,
    e1B := 0 }

lemma rToOneOriginDual_feasible {ρ ρHi A cDelta t u v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ ρHi) (hρHi1 : ρHi < 1)
    (_ht0 : 0 ≤ t) (_hcDelta : 0 < cDelta)
    (hquad : (A + (cDelta / 2) * t) ^ 2 ≤ 4 * ((1 - ρHi ^ 2) / 8) * cDelta)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEvalR (rToOneOriginDual A cDelta t) u v ≤ bellmanK ρ u v := by
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1.le
  rcases eq_or_lt_of_le (le_trans hu0 huv) with hv_zero | hv_pos
  · have hu_zero : u = 0 := le_antisymm (hv_zero ▸ huv) hu0
    subst hu_zero hv_zero
    unfold dualEvalR rToOneOriginDual bellmanK
    simp
  · set KHi := (1 - ρHi ^ 2) / 8
    have hKHi_pos : 0 < KHi := by dsimp [KHi]; nlinarith
    have hK_le : KHi ≤ (1 - ρ ^ 2) / 8 := by dsimp [KHi]; nlinarith
    have hlb := bellmanK_diag_lower_bound_div_sqrt_v hρ0 hρ1 hu0 huv hv1 hv_pos
    have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    set y := (Real.sqrt v - Real.sqrt u) / Real.sqrt v
    have hy_eq : Real.sqrt v - Real.sqrt u = y * Real.sqrt v := by
      dsimp [y]; field_simp [hsv_pos.ne']
    have hsum_eq : Real.sqrt u + Real.sqrt v = (2 - y) * Real.sqrt v := by linarith
    set eps := A * t
    set delta := cDelta * t ^ 2
    have hdual_eq : dualEvalR (rToOneOriginDual A cDelta t) u v =
        (Real.sqrt u + Real.sqrt v) / 2 + ((eps + delta / 2) * y - delta) * Real.sqrt v := by
      calc dualEvalR (rToOneOriginDual A cDelta t) u v
          = ((1 - delta) / 2 - eps) * Real.sqrt u + ((1 - delta) / 2 + eps) * Real.sqrt v := by
              unfold dualEvalR rToOneOriginDual; dsimp [eps, delta]; ring
        _ = (Real.sqrt u + Real.sqrt v) / 2 - (delta / 2) * (Real.sqrt u + Real.sqrt v) +
              eps * (Real.sqrt v - Real.sqrt u) := by ring
        _ = (Real.sqrt u + Real.sqrt v) / 2 + ((eps + delta / 2) * y - delta) * Real.sqrt v := by
              rw [hsum_eq, hy_eq]; ring
    have hdisc : (eps + delta / 2) ^ 2 ≤ 4 * KHi * delta := by
      dsimp [eps, delta]
      have hid1 : (A * t + cDelta * t ^ 2 / 2) ^ 2 = t ^ 2 * (A + (cDelta / 2) * t) ^ 2 := by ring
      have hid2 : 4 * KHi * (cDelta * t ^ 2) = t ^ 2 * (4 * KHi * cDelta) := by ring
      rw [hid1, hid2]
      exact mul_le_mul_of_nonneg_left hquad (sq_nonneg t)
    have hpoly_nn : 0 ≤ KHi * y ^ 2 - (eps + delta / 2) * y + delta := by
      have h4 := sq_nonneg (2 * KHi * y - (eps + delta / 2))
      have hid : 4 * KHi * (KHi * y ^ 2 - (eps + delta / 2) * y + delta) =
          (2 * KHi * y - (eps + delta / 2)) ^ 2 + (4 * KHi * delta - (eps + delta / 2) ^ 2) := by
        ring
      have hprod : 0 ≤ 4 * KHi * (KHi * y ^ 2 - (eps + delta / 2) * y + delta) := by
        rw [hid]; linarith
      nlinarith
    have hquad_K : KHi * y ^ 2 * Real.sqrt v ≤
        ((1 - ρ ^ 2) / (8 * Real.sqrt v)) * (Real.sqrt v - Real.sqrt u) ^ 2 := by
      rw [hy_eq]
      have heq : ((1 - ρ ^ 2) / (8 * Real.sqrt v)) * (y * Real.sqrt v) ^ 2 =
          ((1 - ρ ^ 2) / 8) * y ^ 2 * Real.sqrt v := by
        field_simp [hsv_pos.ne']
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg y)
      exact mul_le_mul_of_nonneg_right h1 hsv_pos.le
    rw [hdual_eq]
    have hmul_sv := mul_le_mul_of_nonneg_right hpoly_nn hsv_pos.le
    linarith

/-- Scaled `U(c) / c^{q0}` for `c > 0` (`pRef = p0`). -/
noncomputable def uScaled (q0 : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal c : ℝ) : ℝ :=
  th0 + uRemOverQRef q0 q0 qrest mMax th0 thRest hVal c

lemma evalU_eq_rpow_mul_uScaled (q0 : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal : ℝ)
    (hq0 : (0 : ℝ) < (q0 : ℝ)) (hq_rest : ∀ q ∈ qrest, (0 : ℝ) < (q : ℝ))
    {c : ℝ} (hc : 0 ≤ c) :
    evalU (q0 :: qrest) mMax (th0 :: thRest) hVal c =
      c ^ (q0 : ℝ) * uScaled q0 qrest mMax th0 thRest hVal c := by
  unfold uScaled
  rw [mul_add, mul_comm (c ^ (q0 : ℝ)) th0]
  exact evalU_eq_lead_add_qRef q0 q0 qrest mMax th0 thRest hVal hq0 hq0 hq_rest hc

/-- `Ball48` enclosure of `uScaled` given `bt2`. -/
def bUScaledOfT2 (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 bc : Ball48) : Ball48 :=
  match powers, bTh with
  | p0 :: _, bth0 :: _ => bAdd bth0 (bURemOverQRefOfT2 powers mMax bTh bt2 bc p0)
  | _, _ => b0

theorem bUScaledOfT2_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bUScaledOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc).ok = true) :
    (bUScaledOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc).contains
      (uScaled (dyadicToRat p0) (prest.map dyadicToRat) mMax th0 thRest hVal c) := by
  unfold bUScaledOfT2 at hok ⊢
  have ha := bAdd_ok_imp hok
  exact bAdd_sound hth0 (bURemOverQRefOfT2_sound p0 prest mMax p0 hth0 hthRest ht2 hc hc_nn ha.2) hok

/-- Scaled `c^{1 - q0} * evalU' ... c` (for `c > 0`, `q0 ≤ 1` and `∀ q ∈ qrest, q0 ≤ q`). -/
noncomputable def evalU'Scaled (q0 : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal c : ℝ) : ℝ :=
  let t2 := evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal
  let chIdx := ((List.range mMax).map (· + 1)).zip (thRest.drop qrest.length)
  let c1mq0 := c ^ (1 - (q0 : ℝ))
  th0 * (q0 : ℝ) +
    c1mq0 * (1 - th0 + t2 * (1 - 2 * c)) +
    ((qrest.zip thRest).map (fun p => p.2 * ((p.1 : ℝ) * c ^ ((p.1 : ℝ) - (q0 : ℝ)) - c1mq0))).sum +
    (chIdx.map (fun p => p.2 * ((c1mq0 * (1 - 2 * c)) * chebT p.1 (1 - 2 * c) +
      (-(c1mq0 * (2 * (c * (1 - c))))) * chebTp p.1 (1 - 2 * c)))).sum

lemma evalU'_eq_rpow_mul_scaled (q0 : ℚ) (qrest : List ℚ) (mMax : ℕ)
    (th0 : ℝ) (thRest : List ℝ) (hVal : ℝ) {c : ℝ} (hc : 0 < c) :
    c ^ (1 - (q0 : ℝ)) * evalU' (q0 :: qrest) mMax (th0 :: thRest) hVal c =
      evalU'Scaled q0 qrest mMax th0 thRest hVal c := by
  unfold evalU' evalU'Scaled
  dsimp only
  have hmul : ∀ a b d e : ℝ, c ^ (1 - (q0 : ℝ)) * (a + b + d + e) =
      c ^ (1 - (q0 : ℝ)) * a + c ^ (1 - (q0 : ℝ)) * b +
        c ^ (1 - (q0 : ℝ)) * d + c ^ (1 - (q0 : ℝ)) * e := fun _ _ _ _ => by ring
  rw [hmul, ← sum_map_const_mul', ← sum_map_const_mul']
  have hq0_mul : c ^ (1 - (q0 : ℝ)) * c ^ ((q0 : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add hc]
    have : (1 - (q0 : ℝ)) + ((q0 : ℝ) - 1) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hpw :
      ((qrest.zip thRest).map (fun p => c ^ (1 - (q0 : ℝ)) *
        (p.2 * ((p.1 : ℝ) * c ^ ((p.1 : ℝ) - 1) - 1)))).sum =
      ((qrest.zip thRest).map (fun p => p.2 * ((p.1 : ℝ) * c ^ ((p.1 : ℝ) - (q0 : ℝ)) - c ^ (1 - (q0 : ℝ))))).sum := by
    congr 1; apply List.map_congr_left; intro p _
    have hr : c ^ (1 - (q0 : ℝ)) * c ^ ((p.1 : ℝ) - 1) = c ^ ((p.1 : ℝ) - (q0 : ℝ)) := by
      rw [← Real.rpow_add hc]; ring_nf
    calc c ^ (1 - (q0 : ℝ)) * (p.2 * ((p.1 : ℝ) * c ^ ((p.1 : ℝ) - 1) - 1))
        = p.2 * ((p.1 : ℝ) * (c ^ (1 - (q0 : ℝ)) * c ^ ((p.1 : ℝ) - 1)) - c ^ (1 - (q0 : ℝ))) := by ring
      _ = p.2 * ((p.1 : ℝ) * c ^ ((p.1 : ℝ) - (q0 : ℝ)) - c ^ (1 - (q0 : ℝ))) := by rw [hr]
  have hch :
      ((((List.range mMax).map (· + 1)).zip ((th0 :: thRest).drop (q0 :: qrest).length)).map
        (fun p => c ^ (1 - (q0 : ℝ)) * (p.2 * ((1 - 2 * c) * chebT p.1 (1 - 2 * c) -
          2 * (c * (1 - c)) * chebTp p.1 (1 - 2 * c))))).sum =
      ((((List.range mMax).map (· + 1)).zip (thRest.drop qrest.length)).map
        (fun p => p.2 * ((c ^ (1 - (q0 : ℝ)) * (1 - 2 * c)) * chebT p.1 (1 - 2 * c) +
          (-(c ^ (1 - (q0 : ℝ)) * (2 * (c * (1 - c))))) * chebTp p.1 (1 - 2 * c)))).sum := by
    simp only [List.length_cons, List.drop_succ_cons]
    congr 1; apply List.map_congr_left; intro p _; ring
  simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
  rw [hpw, hch]
  have hhead : c ^ (1 - (q0 : ℝ)) * 1 + c ^ (1 - (q0 : ℝ)) * (th0 * ((q0 : ℝ) * c ^ ((q0 : ℝ) - 1) - 1)) =
      th0 * (q0 : ℝ) + c ^ (1 - (q0 : ℝ)) * (1 - th0) := by
    calc c ^ (1 - (q0 : ℝ)) * 1 + c ^ (1 - (q0 : ℝ)) * (th0 * ((q0 : ℝ) * c ^ ((q0 : ℝ) - 1) - 1))
        = th0 * (q0 : ℝ) * (c ^ (1 - (q0 : ℝ)) * c ^ ((q0 : ℝ) - 1)) + c ^ (1 - (q0 : ℝ)) * (1 - th0) := by ring
      _ = th0 * (q0 : ℝ) + c ^ (1 - (q0 : ℝ)) * (1 - th0) := by rw [hq0_mul]; ring
  linarith [hhead]

/-- `Ball48` enclosure of `evalU'Scaled` given `bt2`. -/
def bEvalU'ScaledOfT2 (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 bc : Ball48) : Ball48 :=
  match powers, bTh with
  | p0 :: prest, bth0 :: bthRest =>
    let bq0 := bOfDyadic p0
    let c1mq0 := bPowDyadicDiff bc (1, 0) p0
    let bc1m := bSub b1 bc
    let b1m2c := bSub b1 (bMul b2 bc)
    let b2x := bMul b2 b1m2c
    let lead := bMul bth0 bq0
    let lin := bMul c1mq0 (bAdd (bSub b1 bth0) (bMul bt2 b1m2c))
    let pwRest := bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bMul (bOfDyadic pt.1) (bPowDyadicDiff bc pt.1 p0)) c1mq0))
    let chTh := (bthRest.drop prest.length).take mMax
    let ba := bMul c1mq0 b1m2c
    let bb := bNeg (bMul c1mq0 (bMul b2 (bMul bc bc1m)))
    let chSum := bChebDerivSum b2x ba bb b0 chTh b1 b1m2c b0 b1 b0 b0 b0
    bAdd (bAdd lead lin) (bAdd pwRest chSum)
  | _, _ => b0

private lemma bEvalU'ScaledOfT2_core_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {c0 c1 c2 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {c1mq0 b1m2c lead lin pwRest chSum res : Ball48}
    (hc1mq_eq : c1mq0 = bPowDyadicDiff bc (1, 0) p0)
    (hb1m2c_eq : b1m2c = bSub c1 (bMul c2 bc))
    (hlead_eq : lead = bMul bth0 (bOfDyadic p0))
    (hlin_eq : lin = bMul c1mq0 (bAdd (bSub c1 bth0) (bMul bt2 b1m2c)))
    (hpw_eq : pwRest = bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bMul (bOfDyadic pt.1) (bPowDyadicDiff bc pt.1 p0)) c1mq0)))
    (hch_eq' : chSum = bChebDerivSum (bMul c2 b1m2c) (bMul c1mq0 b1m2c)
      (bNeg (bMul c1mq0 (bMul c2 (bMul bc (bSub c1 bc))))) c0
      ((bthRest.drop prest.length).take mMax) c1 b1m2c c0 c1 c0 c0 c0)
    (hres_eq : res = bAdd (bAdd lead lin) (bAdd pwRest chSum))
    (hok : res.ok = true) :
    res.contains (evalU'Scaled (dyadicToRat p0) (prest.map dyadicToRat) mMax th0 thRest hVal c) := by
  subst hres_eq hlead_eq hlin_eq hpw_eq hch_eq'
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have haR := bAdd_ok_imp ha.2
  have hmLead := bMul_ok_imp haL.1
  have hmLin := bMul_ok_imp haL.2
  have haLin := bAdd_ok_imp hmLin.2
  have hmT2 := bMul_ok_imp haLin.2
  have hc1mq_ok : c1mq0.ok = true := hmLin.1
  have hc1mq_raw := hc1mq_eq ▸ bPowDyadicDiff_sound (1, 0) p0 hc hc_nn (hc1mq_eq ▸ hc1mq_ok)
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  have hc1mq : c1mq0.contains (c ^ (1 - (dyadicToRat p0 : ℝ))) := by
    rw [dyadicToRat_cast, ← hdy1]; exact hc1mq_raw
  have hb1m2c_ok : b1m2c.ok = true := hmT2.2
  have h1m2c : b1m2c.contains (1 - 2 * c) := by
    rw [hb1m2c_eq]
    have hok' := hb1m2c_eq ▸ hb1m2c_ok
    exact bSub_sound hc1 (bMul_sound hc2 hc (bSub_ok_imp hok').2) hok'
  have hlead_raw := bMul_sound hth0 (bOfDyadic_sound p0 hmLead.2) haL.1
  have hlead_c : (bMul bth0 (bOfDyadic p0)).contains (th0 * (dyadicToRat p0 : ℝ)) := by
    simpa [dyadicToRat_cast] using hlead_raw
  have hlin_c := bMul_sound hc1mq
    (bAdd_sound (bSub_sound hc1 hth0 haLin.1) (bMul_sound ht2 h1m2c haLin.2) hmLin.2) haL.2
  have hpw := bZipSum_sound' prest bthRest thRest hthRest
    (fun p => bSub (bMul (bOfDyadic p) (bPowDyadicDiff bc p p0)) c1mq0)
    (fun q => (q : ℝ) * c ^ ((q : ℝ) - (dyadicToRat p0 : ℝ)) - c ^ (1 - (dyadicToRat p0 : ℝ)))
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hm := bMul_ok_imp hs'.1
      have hp := bPowDyadicDiff_sound p p0 hc hc_nn hm.2
      have hq := bOfDyadic_sound p hm.1
      have hres := bSub_sound (bMul_sound hq hp hs'.1) hc1mq hpok
      simpa [dyadicToRat_cast] using hres)
    haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) :=
    forall₂_take' mMax (forall₂_drop' prest.length hthRest)
  have h1m2c_fn : b1m2c.ok = true → b1m2c.contains (1 - 2 * c) := fun _ => h1m2c
  have hb2x : (bMul c2 b1m2c).ok = true → (bMul c2 b1m2c).contains (2 * (1 - 2 * c)) := fun h =>
    bMul_sound hc2 h1m2c h
  have hba : (bMul c1mq0 b1m2c).ok = true →
      (bMul c1mq0 b1m2c).contains (c ^ (1 - (dyadicToRat p0 : ℝ)) * (1 - 2 * c)) := fun h =>
    bMul_sound hc1mq h1m2c h
  have hbb : (bNeg (bMul c1mq0 (bMul c2 (bMul bc (bSub c1 bc))))).ok = true →
      (bNeg (bMul c1mq0 (bMul c2 (bMul bc (bSub c1 bc))))).contains
        (-(c ^ (1 - (dyadicToRat p0 : ℝ)) * (2 * (c * (1 - c))))) := by
    intro h
    have hn := bNeg_ok_imp h
    have hm1 := bMul_ok_imp hn
    have hm2 := bMul_ok_imp hm1.2
    have hm3 := bMul_ok_imp hm2.2
    exact bNeg_sound (bMul_sound hc1mq (bMul_sound hc2 (bMul_sound hc (bSub_sound hc1 hc hm3.2) hm2.2) hm1.2) hn) h
  have hch := bChebDerivSum_sound hb2x hba hbb (fun _ => hc0)
    ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) hch_fa
    0 c1 b1m2c c0 c1 c0 c0 c0 0
    (fun _ => by simpa [chebT] using hc1)
    (fun h => by simpa [chebT] using h1m2c_fn h)
    (fun _ => by simpa [chebTp] using hc0)
    (fun _ => by simpa [chebTp] using hc1)
    (fun _ => by simpa [chebTpp] using hc0)
    (fun _ => by simpa [chebTpp] using hc0)
    hc0 haR.2
  have hch_eq :
      0 + (((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1)).zip
        ((thRest.drop prest.length).take mMax) |>.map
        (fun p => p.2 * ((c ^ (1 - (dyadicToRat p0 : ℝ)) * (1 - 2 * c)) * chebT p.1 (1 - 2 * c) +
          (-(c ^ (1 - (dyadicToRat p0 : ℝ)) * (2 * (c * (1 - c))))) * chebTp p.1 (1 - 2 * c) +
          0 * chebTpp p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * ((c ^ (1 - (dyadicToRat p0 : ℝ)) * (1 - 2 * c)) * chebT p.1 (1 - 2 * c) +
          (-(c ^ (1 - (dyadicToRat p0 : ℝ)) * (2 * (c * (1 - c))))) * chebTp p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take' mMax 1]
    simp
  rw [hch_eq] at hch
  have hres := bAdd_sound (bAdd_sound hlead_c hlin_c ha.1) (bAdd_sound hpw hch ha.2) hok
  unfold evalU'Scaled
  simpa only [List.map_cons, add_assoc] using hres

theorem bEvalU'ScaledOfT2_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU'ScaledOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc).ok = true) :
    (bEvalU'ScaledOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc).contains
      (evalU'Scaled (dyadicToRat p0) (prest.map dyadicToRat) mMax th0 thRest hVal c) :=
  bEvalU'ScaledOfT2_core_sound p0 prest mMax b0_sound b1_sound b2_sound
    hth0 hthRest ht2 hc hc_nn rfl rfl rfl rfl rfl rfl rfl hok

/-- Interval-aware `Ball48` enclosure of `uScaled` given `bt2`. -/
def bUScaledOfT2Iv (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 : Ball48) (cBox : RatInterval) : Ball48 :=
  match powers, bTh with
  | p0 :: _, bth0 :: _ => bAdd bth0 (bURemOverQRefOfT2Iv powers mMax bTh bt2 cBox p0)
  | _, _ => b0

theorem bUScaledOfT2Iv_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {cBox : RatInterval} {c : ℝ} (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c) (hc_le1 : c ≤ 1)
    (hcBox_ok : cBox.toBall.ok = true)
    (hok : (bUScaledOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox).ok = true) :
    (bUScaledOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox).contains
      (uScaled (dyadicToRat p0) (prest.map dyadicToRat) mMax th0 thRest hVal c) := by
  unfold bUScaledOfT2Iv at hok ⊢
  have ha := bAdd_ok_imp hok
  exact bAdd_sound hth0
    (bURemOverQRefOfT2Iv_sound p0 prest mMax p0 hth0 hthRest ht2 hc_mem hc_nn hc_le1 hcBox_ok ha.2)
    hok

/-- Interval-aware `Ball48` enclosure of `evalU'Scaled` given `bt2`. -/
def bEvalU'ScaledOfT2Iv (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 : Ball48) (cBox : RatInterval) : Ball48 :=
  let bc := bClamp01 cBox.toBall
  match powers, bTh with
  | p0 :: prest, bth0 :: bthRest =>
    let bq0 := bOfDyadic p0
    let c1mq0 := bPowDyadicDiffIv cBox bc (1, 0) p0
    let bc1m := bSub b1 bc
    let b1m2c := bSub b1 (bMul b2 bc)
    let b2x := bMul b2 b1m2c
    let lead := bMul bth0 bq0
    let lin := bMul c1mq0 (bAdd (bSub b1 bth0) (bMul bt2 b1m2c))
    let pwRest := bListSum ((prest.zip bthRest).map fun pt =>
      bMul pt.2 (bSub (bMul (bOfDyadic pt.1) (bPowDyadicDiffIv cBox bc pt.1 p0)) c1mq0))
    let chTh := (bthRest.drop prest.length).take mMax
    let ba := bMul c1mq0 b1m2c
    let bb := bNeg (bMul c1mq0 (bMul b2 (bMul bc bc1m)))
    let chSum := bChebDerivSum b2x ba bb b0 chTh b1 b1m2c b0 b1 b0 b0 b0
    bAdd (bAdd lead lin) (bAdd pwRest chSum)
  | _, _ => b0

theorem bEvalU'ScaledOfT2Iv_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {cBox : RatInterval} {c : ℝ} (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c) (hc_le1 : c ≤ 1)
    (hcBox_ok : cBox.toBall.ok = true)
    (hok : (bEvalU'ScaledOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox).ok = true) :
    (bEvalU'ScaledOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox).contains
      (evalU'Scaled (dyadicToRat p0) (prest.map dyadicToRat) mMax th0 thRest hVal c) := by
  unfold bEvalU'ScaledOfT2Iv at hok ⊢
  dsimp only at hok ⊢
  set bc := bClamp01 cBox.toBall
  have hc : bc.contains c := bClamp01_sound (cBox.toBall_sound hc_mem hcBox_ok) hc_nn hc_le1
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have haR := bAdd_ok_imp ha.2
  have hmLead := bMul_ok_imp haL.1
  have hmLin := bMul_ok_imp haL.2
  have haLin := bAdd_ok_imp hmLin.2
  have hmT2 := bMul_ok_imp haLin.2
  have hc1mq_raw := bPowDyadicDiffIv_sound cBox (1, 0) p0 hc_mem hc hc_nn hmLin.1
  have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
  have hc1mq : (bPowDyadicDiffIv cBox bc (1, 0) p0).contains (c ^ (1 - (dyadicToRat p0 : ℝ))) := by
    rw [dyadicToRat_cast, ← hdy1]; exact hc1mq_raw
  have h1m2c : (bSub b1 (bMul b2 bc)).contains (1 - 2 * c) :=
    bSub_sound b1_sound (bMul_sound b2_sound hc (bSub_ok_imp hmT2.2).2) hmT2.2
  have hlead_raw := bMul_sound hth0 (bOfDyadic_sound p0 hmLead.2) haL.1
  have hlead_c : (bMul bth0 (bOfDyadic p0)).contains (th0 * (dyadicToRat p0 : ℝ)) := by
    simpa [dyadicToRat_cast] using hlead_raw
  have hlin_c := bMul_sound hc1mq
    (bAdd_sound (bSub_sound b1_sound hth0 haLin.1) (bMul_sound ht2 h1m2c haLin.2) hmLin.2) haL.2
  have hpw := bZipSum_sound' prest bthRest thRest hthRest
    (fun p => bSub (bMul (bOfDyadic p) (bPowDyadicDiffIv cBox bc p p0)) (bPowDyadicDiffIv cBox bc (1, 0) p0))
    (fun q => (q : ℝ) * c ^ ((q : ℝ) - (dyadicToRat p0 : ℝ)) - c ^ (1 - (dyadicToRat p0 : ℝ)))
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hm := bMul_ok_imp hs'.1
      have hp := bPowDyadicDiffIv_sound cBox p p0 hc_mem hc hc_nn hm.2
      have hq := bOfDyadic_sound p hm.1
      have hres := bSub_sound (bMul_sound hq hp hs'.1) hc1mq hpok
      simpa [dyadicToRat_cast] using hres)
    haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) :=
    forall₂_take' mMax (forall₂_drop' prest.length hthRest)
  have h1m2c_fn : (bSub b1 (bMul b2 bc)).ok = true → (bSub b1 (bMul b2 bc)).contains (1 - 2 * c) :=
    fun _ => h1m2c
  have hb2x : (bMul b2 (bSub b1 (bMul b2 bc))).ok = true →
      (bMul b2 (bSub b1 (bMul b2 bc))).contains (2 * (1 - 2 * c)) := fun h =>
    bMul_sound b2_sound h1m2c h
  have hbb : (bNeg (bMul (bPowDyadicDiffIv cBox bc (1, 0) p0) (bMul b2 (bMul bc (bSub b1 bc))))).ok = true →
      (bNeg (bMul (bPowDyadicDiffIv cBox bc (1, 0) p0) (bMul b2 (bMul bc (bSub b1 bc))))).contains
        (-(c ^ (1 - (dyadicToRat p0 : ℝ)) * (2 * (c * (1 - c))))) := by
    intro h
    have hn := bNeg_ok_imp h
    have hm1 := bMul_ok_imp hn
    have hm2 := bMul_ok_imp hm1.2
    have hm3 := bMul_ok_imp hm2.2
    exact bNeg_sound (bMul_sound hc1mq (bMul_sound b2_sound (bMul_sound hc (bSub_sound b1_sound hc hm3.2) hm2.2) hm1.2) hn) h
  have hch := bChebDerivSum_sound hb2x (fun h => bMul_sound hc1mq h1m2c h) hbb (fun _ => b0_sound)
    ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) hch_fa
    0 b1 (bSub b1 (bMul b2 bc)) b0 b1 b0 b0 b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun h => by simpa [chebT] using h1m2c_fn h)
    (fun _ => by simpa [chebTp] using b0_sound)
    (fun _ => by simpa [chebTp] using b1_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    b0_sound haR.2
  have hch_eq :
      0 + (((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1)).zip
        ((thRest.drop prest.length).take mMax) |>.map
        (fun p => p.2 * ((c ^ (1 - (dyadicToRat p0 : ℝ)) * (1 - 2 * c)) * chebT p.1 (1 - 2 * c) +
          (-(c ^ (1 - (dyadicToRat p0 : ℝ)) * (2 * (c * (1 - c))))) * chebTp p.1 (1 - 2 * c) +
          0 * chebTpp p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (thRest.drop (prest.map dyadicToRat).length)).map
        (fun p => p.2 * ((c ^ (1 - (dyadicToRat p0 : ℝ)) * (1 - 2 * c)) * chebT p.1 (1 - 2 * c) +
          (-(c ^ (1 - (dyadicToRat p0 : ℝ)) * (2 * (c * (1 - c))))) * chebTp p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take' mMax 1]
    simp
  rw [hch_eq] at hch
  have hres := bAdd_sound (bAdd_sound hlead_c hlin_c ha.1) (bAdd_sound hpw hch ha.2) hok
  unfold evalU'Scaled
  simpa only [List.map_cons, add_assoc] using hres

private lemma midpoint_sub_avg_ge_of_deriv2_ge'
    {f f' f'' : ℝ → ℝ} {c₀ c₁ lo : ℝ}
    (_hc₀ : 0 < c₀) (hcc : c₀ < c₁)
    (hcont : ContinuousOn f (Set.Icc c₀ c₁))
    (hderiv : ∀ x ∈ Set.Ioo c₀ c₁, HasDerivAt f (f' x) x)
    (hcont' : ContinuousOn f' (Set.Icc c₀ c₁))
    (hderiv' : ∀ x ∈ Set.Ioo c₀ c₁, HasDerivAt f' (f'' x) x)
    (hlo : ∀ x ∈ Set.Ioo c₀ c₁, lo ≤ f'' x) :
    (lo / 8) * (c₁ - c₀) ^ 2 ≤ (f c₀ + f c₁) / 2 - f ((c₀ + c₁) / 2) := by
  set m := (c₀ + c₁) / 2
  set d := (c₁ - c₀) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
  have hm_add : m + d = c₁ := by dsimp [m, d]; ring
  let g : ℝ → ℝ := fun x => (f (m - x) + f (m + x)) / 2 - f m - (lo / 2) * x ^ 2
  let g' : ℝ → ℝ := fun x => (f' (m + x) - f' (m - x)) / 2 - lo * x
  have hg_cont : ContinuousOn g (Set.Icc 0 d) := by
    have hsub_c : ContinuousOn (fun x => f (m - x)) (Set.Icc 0 d) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn
        (fun x hx => ⟨by linarith [hx.1, hx.2, hm_sub], by linarith [hx.1, hx.2, hm_add]⟩)
    have hadd_c : ContinuousOn (fun x => f (m + x)) (Set.Icc 0 d) :=
      hcont.comp (continuous_const.add continuous_id).continuousOn
        (fun x hx => ⟨by linarith [hx.1, hx.2, hm_sub], by linarith [hx.1, hx.2, hm_add]⟩)
    exact ((hsub_c.add hadd_c).div_const 2 |>.sub continuousOn_const).sub
      (continuousOn_const.mul (continuous_id.pow 2).continuousOn)
  have hg_deriv : ∀ x ∈ Set.Ioo 0 d, HasDerivAt g (g' x) x := by
    intro x hx
    have hmx_mem : m - x ∈ Set.Ioo c₀ c₁ := ⟨by linarith [hx.1, hx.2, hm_sub], by linarith [hx.1, hx.2, hm_add]⟩
    have hpx_mem : m + x ∈ Set.Ioo c₀ c₁ := ⟨by linarith [hx.1, hx.2, hm_sub], by linarith [hx.1, hx.2, hm_add]⟩
    have hd1 : HasDerivAt (fun t => f (m - t)) (f' (m - x) * (-1)) x := by
      have hlin : HasDerivAt (fun t : ℝ => m - t) (-1) x := by
        simpa using (hasDerivAt_const x m).fun_sub (hasDerivAt_id' x)
      exact HasDerivAt.comp x (hderiv _ hmx_mem) hlin
    have hd2 : HasDerivAt (fun t => f (m + t)) (f' (m + x) * 1) x := by
      have hlin : HasDerivAt (fun t : ℝ => m + t) 1 x := by
        simpa using (hasDerivAt_const x m).fun_add (hasDerivAt_id' x)
      exact HasDerivAt.comp x (hderiv _ hpx_mem) hlin
    have hd_sq : HasDerivAt (fun t : ℝ => (lo / 2) * t ^ 2) ((lo / 2) * (2 * x)) x := by
      have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact hpow.const_mul (lo / 2)
    have hcomb := (((hd1.add hd2).div_const 2).sub (hasDerivAt_const x (f m))).sub hd_sq
    refine hcomb.congr_deriv ?_
    dsimp [g']; ring
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hd_pos hg_cont hg_deriv
  have hτ_sub_lt : m - τ < m + τ := by linarith [hτ.1]
  have hτ_sub_ge : c₀ < m - τ := by linarith [hτ.2, hm_sub]
  have hτ_add_le : m + τ < c₁ := by linarith [hτ.2, hm_add]
  have hcont'_sub : ContinuousOn f' (Set.Icc (m - τ) (m + τ)) :=
    hcont'.mono (fun z hz => ⟨le_trans hτ_sub_ge.le hz.1, le_trans hz.2 hτ_add_le.le⟩)
  have hderiv'_sub : ∀ z ∈ Set.Ioo (m - τ) (m + τ), HasDerivAt f' (f'' z) z :=
    fun z hz => hderiv' z ⟨lt_trans hτ_sub_ge hz.1, lt_trans hz.2 hτ_add_le⟩
  obtain ⟨η, hη, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hτ_sub_lt hcont'_sub hderiv'_sub
  have hη_lo : lo ≤ f'' η := hlo η ⟨lt_trans hτ_sub_ge hη.1, lt_trans hη.2 hτ_add_le⟩
  have hdiff' : f' (m + τ) - f' (m - τ) = f'' η * (2 * τ) := by
    have heq : (m + τ) - (m - τ) = 2 * τ := by ring
    rw [hslope', heq, div_mul_cancel₀ _ (by linarith [hτ.1])]
  have hg'_nn : 0 ≤ g' τ := by dsimp [g']; rw [hdiff']; nlinarith [hτ.1]
  have hg0 : g 0 = 0 := by dsimp [g]; ring
  have hgd : g d = (f c₀ + f c₁) / 2 - f m - (lo / 8) * (c₁ - c₀) ^ 2 := by
    dsimp [g]; rw [hm_sub, hm_add]; dsimp [d]; ring
  have hgd_nn : 0 ≤ g d := by
    have heq : g d - g 0 = g' τ * (d - 0) := by
      rw [hslope, sub_zero, div_mul_cancel₀ _ hd_pos.ne']
    rw [hg0] at heq
    linarith [mul_nonneg hg'_nn hd_pos.le]
  linarith

private def smallOriginRToOneHdr_ok (p0 : Nat × Nat) (prest : List (Nat × Nat))
    (c₁Box : RatInterval) (rCut ρHi A cDelta uppSc upSc uScMax : ℚ) (strict : Bool) : Bool :=
  let q0 := dyadicToRat p0
  let c₁a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  let c₁b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  let cScanBox := ratIntervalOfQ (rCut * c₁a) c₁b
  let ηMax := (1 - rCut) / (1 + rCut)
  let KHi := (1 - ρHi * ρHi) / 8
  let b1mBase := bOfRatQ (1 - ηMax)
  let b1pBase := bOfRatQ (1 + ηMax)
  let bMargin := bSub
    (bAdd (bMul (bOfRatQ (uppSc / 2)) (bPowDyadicDiff b1mBase p0 (2, 0)))
      (bMul (bOfRatQ (2 * A * upSc)) (bPowDyadicDiff b1pBase p0 (1, 0))))
    (bOfRatQ (cDelta * uScMax))
  !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
    decide (0 < q0 ∧ q0 < 1) &&
    prest.all (fun p => decide (q0 ≤ dyadicToRat p)) &&
    decide (0 ≤ c₁a ∧ c₁a ≤ c₁b ∧ 0 < c₁b ∧ c₁b < 1) &&
    decide (0 < rCut ∧ rCut < 1 ∧ 0 ≤ ρHi ∧ ρHi < 1 ∧ 0 ≤ A ∧ 0 < cDelta) &&
    decide (0 ≤ upSc ∧ 0 < uScMax ∧ uppSc ≤ 0) &&
    decide ((cDelta / 2) * ηMax * ηMax + A * ηMax ≤ 1 / 2) &&
    decide ((A + (cDelta / 2) * ηMax) * (A + (cDelta / 2) * ηMax) ≤ 4 * KHi * cDelta) &&
    b1mBase.ok && b1pBase.ok &&
    (if strict then bIsPos bMargin else bIsNonneg bMargin) &&
    cScanBox.toBall.ok

private def smallOriginRToOneSubBox_ok (B : MidRhoBasis) (rSubBox cScanBox : RatInterval)
    (uppSc upSc uScMax : ℚ) : Bool :=
  let bTh := B.thetaBall rSubBox
  if !(!(Nat.beq rSubBox.loD 0) && !(Nat.beq rSubBox.hiD 0) &&
      bTh.all (·.ok) && rSubBox.toBall.ok) then false
  else
    match bTh with
    | [] => false
    | _ :: _ =>
      let bH := bHRho rSubBox.toBall
      let bt2 := bEvalUT2 B.powers B.mMax bTh bH
      let bc := cScanBox.toBall
      bIsPos (bSub (bEvalU''FactoredOfT2 B.powers B.mMax bTh bt2 bc) (bOfRatQ uppSc)) &&
        bIsPos (bSub (bEvalU'ScaledOfT2 B.powers B.mMax bTh bt2 bc) (bOfRatQ upSc)) &&
        bIsPos (bSub (bOfRatQ uScMax) (bUScaledOfT2 B.powers B.mMax bTh bt2 bc))

/-- Scale-invariant `r → 1` small-origin collar check on `c₁ ∈ c₁Box` (`0 ≤ c₁a < c₁b < 1`),
    `rCut * c₁ ≤ c₀ < c₁` (`c₁ > 0`).
    Uses `e₀A = a₀ = (1 - δ)/2 - ε`, `e₁A = a₁ = (1 - δ)/2 + ε`, `b = e₀B = e₁B = 0`
    with `ε = A * (d/m)`, `δ = cDelta * (d/m)^2` (for example `cDelta = A^2 / (2 * KHi)`). -/
def smallOriginRToOne_ok (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta uppSc upSc uScMax : ℚ) (strict : Bool) : Bool :=
  match B.powers with
  | [] => false
  | p0 :: prest =>
    let c₁a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
    let c₁b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
    let cScanBox := ratIntervalOfQ (rCut * c₁a) c₁b
    smallOriginRToOneHdr_ok p0 prest c₁Box rCut ρHi A cDelta uppSc upSc uScMax strict &&
      smallOriginRToOneSubBox_ok B rBox cScanBox uppSc upSc uScMax

/-- `N`-subinterval (default `N = 32`) scale-invariant `r → 1` small-origin collar check:
    splits `rBox` into `nRSplit` subintervals via `subRatInterval` to tighten `thetaBall`
    while keeping `cScanBox = [rCut * c₁a, c₁b]` over `c₁ ∈ c₁Box`. -/
def smallOriginRToOneSub_ok (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta uppSc upSc uScMax : ℚ) (strict : Bool)
    (nRSplit : Nat := 32) : Bool :=
  match B.powers with
  | [] => false
  | p0 :: prest =>
    let rLo := (rBox.loN : ℚ) / (rBox.loD : ℚ)
    let rHi := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
    let c₁a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
    let c₁b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
    let cScanBox := ratIntervalOfQ (rCut * c₁a) c₁b
    !(Nat.beq rBox.loD 0) && !(Nat.beq rBox.hiD 0) &&
      decide (0 < nRSplit ∧ rLo ≤ rHi) &&
      smallOriginRToOneHdr_ok p0 prest c₁Box rCut ρHi A cDelta uppSc upSc uScMax strict &&
      (List.range nRSplit).all (fun k =>
        smallOriginRToOneSubBox_ok B (subRatInterval rLo rHi nRSplit k) cScanBox uppSc upSc uScMax)

private lemma smallOriginRToOne_of_subBox
    (B : MidRhoBasis) (rBox rSubBox c₁Box : RatInterval)
    (rCut ρHi A cDelta uppSc upSc uScMax : ℚ) (strict : Bool)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (hpow : B.powers = p0 :: prest)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hhdr : smallOriginRToOneHdr_ok p0 prest c₁Box rCut ρHi A cDelta uppSc upSc uScMax strict = true)
    (hsub : smallOriginRToOneSubBox_ok B rSubBox
      (ratIntervalOfQ (rCut * ((c₁Box.loN : ℚ) / (c₁Box.loD : ℚ))) ((c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)))
      uppSc upSc uScMax = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_sub : rSubBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginRToOneHdr_ok at hhdr
  unfold smallOriginRToOneSubBox_ok at hsub
  dsimp only at hhdr hsub
  obtain ⟨hcond2, hok2⟩ := bool_if_not_false hsub
  set q0Q := dyadicToRat p0
  set c₁aQ := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  set c₁bQ := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  set cScanBox := ratIntervalOfQ (rCut * c₁aQ) c₁bQ
  set ηMaxQ := (1 - rCut) / (1 + rCut)
  set KHiQ := (1 - ρHi * ρHi) / 8
  set b1mBase := bOfRatQ (1 - ηMaxQ)
  set b1pBase := bOfRatQ (1 + ηMaxQ)
  set bMargin := bSub
    (bAdd (bMul (bOfRatQ (uppSc / 2)) (bPowDyadicDiff b1mBase p0 (2, 0)))
      (bMul (bOfRatQ (2 * A * upSc)) (bPowDyadicDiff b1pBase p0 (1, 0))))
    (bOfRatQ (cDelta * uScMax))
  have hd12 := (Bool.and_eq_true _ _).mp hhdr
  have hd11 := (Bool.and_eq_true _ _).mp hd12.1
  have hd10 := (Bool.and_eq_true _ _).mp hd11.1
  have hd9 := (Bool.and_eq_true _ _).mp hd10.1
  have hd8 := (Bool.and_eq_true _ _).mp hd9.1
  have hd7 := (Bool.and_eq_true _ _).mp hd8.1
  have hd6 := (Bool.and_eq_true _ _).mp hd7.1
  have hd5 := (Bool.and_eq_true _ _).mp hd6.1
  have hd4 := (Bool.and_eq_true _ _).mp hd5.1
  have hd3 := (Bool.and_eq_true _ _).mp hd4.1
  have hd2 := (Bool.and_eq_true _ _).mp hd3.1
  have hq_bds := of_decide_eq_true hd2.2
  have hpre_bds := List.all_eq_true.mp hd3.2
  have hc1_bds := of_decide_eq_true hd4.2
  have hr_bds := of_decide_eq_true hd5.2
  have hsc_bds := of_decide_eq_true hd6.2
  have he0A_bd := of_decide_eq_true hd7.2
  have hquad_bd := of_decide_eq_true hd8.2
  have hb1mBase_ok : b1mBase.ok = true := hd9.2
  have hb1pBase_ok : b1pBase.ok = true := hd10.2
  have hmarg_chk := hd11.2
  have hcScan_ok : cScanBox.toBall.ok = true := hd12.2
  have hq0_pos : (0 : ℝ) < (q0Q : ℝ) := by exact_mod_cast hq_bds.1
  have hq0_lt1 : (q0Q : ℝ) < 1 := by exact_mod_cast hq_bds.2
  have hq_rest_pos : ∀ q ∈ prest.map dyadicToRat, (0 : ℝ) < (q : ℝ) := by
    intro q hqm
    rw [List.mem_map] at hqm
    rcases hqm with ⟨p, hp, rfl⟩
    have hle : (q0Q : ℝ) ≤ (dyadicToRat p : ℝ) := by
      exact_mod_cast of_decide_eq_true (hpre_bds p hp)
    exact lt_of_lt_of_le hq0_pos hle
  have hc1b_lt1 : (c₁bQ : ℝ) < 1 := by exact_mod_cast hc1_bds.2.2.2
  have hrCut_pos : (0 : ℝ) < (rCut : ℝ) := by exact_mod_cast hr_bds.1
  have hrCut_lt1 : (rCut : ℝ) < 1 := by exact_mod_cast hr_bds.2.1
  have hρHi1 : (ρHi : ℝ) < 1 := by exact_mod_cast hr_bds.2.2.2.1
  have hA_nn : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hr_bds.2.2.2.2.1
  have hcDelta_pos : (0 : ℝ) < (cDelta : ℝ) := by exact_mod_cast hr_bds.2.2.2.2.2
  have hupSc_nn : (0 : ℝ) ≤ (upSc : ℝ) := by exact_mod_cast hsc_bds.1
  have huppSc_np : (uppSc : ℝ) ≤ 0 := by exact_mod_cast hsc_bds.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1.le
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  have hc1 := (Bool.and_eq_true _ _).mp hcond2
  have hbTh_ok : (B.thetaBall rSubBox).all (·.ok) = true := (Bool.and_eq_true _ _).mp hc1.1 |>.2
  have hrSubBox_ok : rSubBox.toBall.ok = true := hc1.2
  set bTh := B.thetaBall rSubBox
  have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
    thetaEnclosure_sound B rSubBox hρ_sub hband hbTh_ok
  dsimp only [bTh] at hok2
  cases hbTh_list : B.thetaBall rSubBox with
  | nil =>
    simp [hbTh_list] at hok2
  | cons bth0 bthRest =>
    simp only [hbTh_list, hpow] at hok2
    have hp_and := (Bool.and_eq_true _ _).mp hok2
    have hp_and1 := (Bool.and_eq_true _ _).mp hp_and.1
    have hupp_chk := hp_and1.1
    have hup_chk := hp_and1.2
    have hu_chk := hp_and.2
    have hTh' : List.Forall₂ Ball48.contains (bth0 :: bthRest) (B.thetaAt ρ) := by
      rwa [← hbTh_list]
    cases hthAt : B.thetaAt ρ with
    | nil =>
      rw [hthAt] at hTh'
      exact False.elim (by cases hTh')
    | cons th0 thRest =>
      rw [hthAt] at hTh'
      cases hTh' with
      | cons hth0 hthRest =>
        have hupp_sub_ok := bIsPos_ok_imp hupp_chk
        have hup_sub_ok := bIsPos_ok_imp hup_chk
        have hu_sub_ok := bIsPos_ok_imp hu_chk
        have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho rSubBox.toBall)).ok = true := by
          have h := (bSub_ok_imp hu_sub_ok).2
          dsimp only [bTh]
          rw [hbTh_list, hpow]
          unfold bUScaledOfT2 bURemOverQRefOfT2 at h
          exact (bMul_ok_imp (bAdd_ok_imp (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).2).1).2).2).1
        have hbH_ok : (bHRho rSubBox.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok
        have hH := bHRho_sound (rSubBox.toBall_sound hρ_sub hrSubBox_ok) hρ_abs hbH_ok
        have ht2_raw := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
        have ht2 : (bEvalUT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bHRho rSubBox.toBall)).contains
            (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ)) := by
          rw [← hpow, ← hbTh_list, ← hthAt]; exact ht2_raw
        have hupp_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x →
            (uppSc : ℝ) < evalU''Factored (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x := by
          intro x hx hx_nn
          have hfac := bEvalU''FactoredOfT2_sound p0 prest B.mMax hth0 hthRest ht2
            (cScanBox.toBall_sound hx hcScan_ok) hx_nn (bSub_ok_imp hupp_sub_ok).1
          have hpos := bIsPos_sound hupp_chk (bSub_sound hfac (bOfRatQ_sound (bSub_ok_imp hupp_sub_ok).2) hupp_sub_ok)
          have heq : ((p0 :: prest).map dyadicToRat) = q0Q :: prest.map dyadicToRat := rfl
          rw [heq] at hfac hpos
          linarith
        have hup_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x →
            (upSc : ℝ) < evalU'Scaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x := by
          intro x hx hx_nn
          have hsc := bEvalU'ScaledOfT2_sound p0 prest B.mMax hth0 hthRest ht2
            (cScanBox.toBall_sound hx hcScan_ok) hx_nn (bSub_ok_imp hup_sub_ok).1
          have hpos := bIsPos_sound hup_chk (bSub_sound hsc (bOfRatQ_sound (bSub_ok_imp hup_sub_ok).2) hup_sub_ok)
          linarith
        have hu_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x →
            uScaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x < (uScMax : ℝ) := by
          intro x hx hx_nn
          have hsc := bUScaledOfT2_sound p0 prest B.mMax hth0 hthRest ht2
            (cScanBox.toBall_sound hx hcScan_ok) hx_nn (bSub_ok_imp hu_sub_ok).2
          have hpos := bIsPos_sound hu_chk (bSub_sound (bOfRatQ_sound (bSub_ok_imp hu_sub_ok).1) hsc hu_sub_ok)
          linarith
        clear hupp_chk hup_chk hu_chk hupp_sub_ok hup_sub_ok hu_sub_ok hp_and hp_and1 hok2 hcond2 hsub hhdr ht2 ht2_raw hbt2_ok
        · have hc₁_bdsR := ratInterval_cast_bounds c₁Box hc₁_mem
          have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (mul_pos hrCut_pos hc₁_pos) hc₀_ge
          have hc₁_lt1 : c₁ < 1 := lt_of_le_of_lt hc₁_bdsR.2 hc1b_lt1
          set m : ℝ := (c₀ + c₁) / 2
          set d : ℝ := (c₁ - c₀) / 2
          set t : ℝ := d / m
          have hm_pos : 0 < m := by dsimp [m]; linarith
          have hd_pos : 0 < d := by dsimp [d]; linarith
          have ht_pos : 0 < t := div_pos hd_pos hm_pos
          have hηMax_eq : (ηMaxQ : ℝ) = (1 - (rCut : ℝ)) / (1 + (rCut : ℝ)) := by
            dsimp [ηMaxQ]; push_cast; rfl
          have hηMax_pos : 0 < (ηMaxQ : ℝ) := by
            rw [hηMax_eq]; exact div_pos (by linarith) (by linarith)
          have hηMax_lt1 : (ηMaxQ : ℝ) < 1 := by
            rw [hηMax_eq, div_lt_one (by linarith)]; linarith
          have ht_le : t ≤ (ηMaxQ : ℝ) := by
            rw [hηMax_eq]
            dsimp [t, d, m]
            have h1 : (c₁ - c₀) / 2 / ((c₀ + c₁) / 2) = (c₁ - c₀) / (c₀ + c₁) :=
              div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) (c₁ - c₀) (c₀ + c₁)
            rw [h1, div_le_div_iff₀ (by linarith) (by linarith)]
            have hlin : (1 - (rCut : ℝ)) * (c₀ + c₁) - (c₁ - c₀) * (1 + (rCut : ℝ)) =
                2 * (c₀ - (rCut : ℝ) * c₁) := by ring
            linarith [hc₀_ge, hlin]
          have h1m_η_pos : 0 < 1 - (ηMaxQ : ℝ) := sub_pos.mpr hηMax_lt1
          have hcScan_sub : ∀ x : ℝ, c₀ ≤ x → x ≤ c₁ → cScanBox.mem x := by
            intro x hx0 hx1
            apply ratIntervalOfQ_mem
            · dsimp [c₁aQ]
              push_cast
              have h1 : (rCut : ℝ) * ((c₁Box.loN : ℝ) / (c₁Box.loD : ℝ)) ≤ (rCut : ℝ) * c₁ :=
                mul_le_mul_of_nonneg_left (by push_cast at hc₁_bdsR; exact hc₁_bdsR.1) hrCut_pos.le
              linarith
            · dsimp [c₁bQ]; push_cast; push_cast at hc₁_bdsR; exact le_trans hx1 hc₁_bdsR.2
          have hm_mem : cScanBox.mem m := hcScan_sub m (by dsimp [m]; linarith) (by dsimp [m]; linarith)
          have hc₀_ge_m : (1 - (ηMaxQ : ℝ)) * m ≤ c₀ := by
            have htm : t * m = d := by dsimp [t]; exact div_mul_cancel₀ _ hm_pos.ne'
            have hc0_eq : c₀ = (1 - t) * m := by
              calc c₀ = m - d := by dsimp [m, d]; ring
                _ = m - t * m := by rw [htm]
                _ = (1 - t) * m := by ring
            rw [hc0_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
          have hc₁_le_m : c₁ ≤ (1 + (ηMaxQ : ℝ)) * m := by
            have htm : t * m = d := by dsimp [t]; exact div_mul_cancel₀ _ hm_pos.ne'
            have hc1_eq : c₁ = (1 + t) * m := by
              calc c₁ = m + d := by dsimp [m, d]; ring
                _ = m + t * m := by rw [htm]
                _ = (1 + t) * m := by ring
            rw [hc1_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
          have hU''_lo : ∀ x ∈ Set.Ioo c₀ c₁,
              ((uppSc : ℝ) * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) ≤
                evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x := by
            intro x hx
            have hx_pos : 0 < x := lt_trans hc₀_pos hx.1
            have hx_mem : cScanBox.mem x := hcScan_sub x hx.1.le hx.2.le
            have hfac_lt := hupp_b x hx_mem hx_pos.le
            have hfac_eq := evalU''_eq_factored q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) hx_pos
            have hU''_eq : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x =
                x ^ ((q0Q : ℝ) - 2) *
                  evalU''Factored (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x := by
              simpa [MidRhoBasis.powersQ, hpow, hthAt] using hfac_eq
            rw [hU''_eq]
            have h1 : (uppSc : ℝ) * x ^ ((q0Q : ℝ) - 2) ≤
                x ^ ((q0Q : ℝ) - 2) *
                  evalU''Factored (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x := by
              rw [mul_comm (uppSc : ℝ)]
              exact mul_le_mul_of_nonneg_left hfac_lt.le (Real.rpow_nonneg hx_pos.le _)
            have hx_ge : (1 - (ηMaxQ : ℝ)) * m ≤ x := le_trans hc₀_ge_m hx.1.le
            have hpow_le : x ^ ((q0Q : ℝ) - 2) ≤
                (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2) * m ^ ((q0Q : ℝ) - 2) := by
              rw [← Real.mul_rpow h1m_η_pos.le hm_pos.le]
              exact Real.rpow_le_rpow_of_nonpos (mul_pos h1m_η_pos hm_pos) hx_ge (by linarith)
            have hmul_np : (uppSc : ℝ) * ((1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2) * m ^ ((q0Q : ℝ) - 2)) ≤
                (uppSc : ℝ) * x ^ ((q0Q : ℝ) - 2) :=
              mul_le_mul_of_nonpos_left hpow_le huppSc_np
            linarith [show (uppSc : ℝ) * ((1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2) * m ^ ((q0Q : ℝ) - 2)) =
              ((uppSc : ℝ) * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) by ring]
          have hmid_sub_avg :
              ((uppSc : ℝ) / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ (q0Q : ℝ) * t ^ 2 ≤
                (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m := by
            have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc c₀ c₁) := fun z hz =>
              (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
                (lt_of_lt_of_le hc₀_pos hz.1)).continuousAt.continuousWithinAt
            have hderiv_U : ∀ z ∈ Set.Ioo c₀ c₁,
                HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
              hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hz.1)
            have hcont_U' : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc c₀ c₁) := fun z hz =>
              (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
                (lt_of_lt_of_le hc₀_pos hz.1)).continuousAt.continuousWithinAt
            have hderiv_U' : ∀ z ∈ Set.Ioo c₀ c₁,
                HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
                  (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
              hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hz.1)
            have hms := midpoint_sub_avg_ge_of_deriv2_ge' hc₀_pos hcc hcont_U hderiv_U hcont_U' hderiv_U' hU''_lo
            have hm_q0_eq : m ^ ((q0Q : ℝ) - 2) * (c₁ - c₀) ^ 2 = 4 * m ^ (q0Q : ℝ) * t ^ 2 := by
              have hcc_eq : c₁ - c₀ = 2 * (t * m) := by dsimp [t, d, m]; field_simp [hm_pos.ne']
              have hm2 : m ^ ((q0Q : ℝ) - 2) * m ^ (2 : ℝ) = m ^ (q0Q : ℝ) := by
                rw [← Real.rpow_add hm_pos]; ring_nf
              rw [hcc_eq]
              calc m ^ ((q0Q : ℝ) - 2) * (2 * (t * m)) ^ 2
                  = 4 * t ^ 2 * (m ^ ((q0Q : ℝ) - 2) * m ^ (2 : ℝ)) := by norm_num; ring
                _ = 4 * t ^ 2 * m ^ (q0Q : ℝ) := by rw [hm2]
                _ = 4 * m ^ (q0Q : ℝ) * t ^ 2 := by ring
            have heq_lhs : (((uppSc : ℝ) * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) / 8) *
                  (c₁ - c₀) ^ 2 =
                ((uppSc : ℝ) / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ (q0Q : ℝ) * t ^ 2 := by
              calc (((uppSc : ℝ) * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) / 8) * (c₁ - c₀) ^ 2
                  = (((uppSc : ℝ) / 8) * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) *
                      (m ^ ((q0Q : ℝ) - 2) * (c₁ - c₀) ^ 2) := by ring
                _ = (((uppSc : ℝ) / 8) * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) *
                      (4 * m ^ (q0Q : ℝ) * t ^ 2) := by rw [hm_q0_eq]
                _ = ((uppSc : ℝ) / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ (q0Q : ℝ) * t ^ 2 := by ring
            rw [heq_lhs] at hms
            exact hms
          have hU_diff : (2 * (upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t ≤
              evalUBasis B ρ c₁ - evalUBasis B ρ c₀ := by
            have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc c₀ c₁) := fun z hz =>
              (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
                (lt_of_lt_of_le hc₀_pos hz.1)).continuousAt.continuousWithinAt
            have hderiv_U : ∀ z ∈ Set.Ioo c₀ c₁,
                HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
              hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hz.1)
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (evalUBasis B ρ)
              (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) hcc hcont_U hderiv_U
            have hξ_pos : 0 < ξ := lt_trans hc₀_pos hξ.1
            have hξ_mem : cScanBox.mem ξ := hcScan_sub ξ hξ.1.le hξ.2.le
            have hsc_lt := hup_b ξ hξ_mem hξ_pos.le
            have hsc_eq := evalU'_eq_rpow_mul_scaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) hξ_pos
            have hU'_eq : ξ ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ =
                evalU'Scaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) ξ := by
              simpa [MidRhoBasis.powersQ, hpow, hthAt] using hsc_eq
            have hU'_ge : (upSc : ℝ) * ξ ^ ((q0Q : ℝ) - 1) ≤
                evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
              have hmul : (upSc : ℝ) ≤ ξ ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
                rw [hU'_eq]; exact hsc_lt.le
              have hinv : ξ ^ ((q0Q : ℝ) - 1) * ξ ^ (1 - (q0Q : ℝ)) = 1 := by
                rw [← Real.rpow_add hξ_pos]; ring_nf; exact Real.rpow_zero ξ
              calc (upSc : ℝ) * ξ ^ ((q0Q : ℝ) - 1)
                  ≤ (ξ ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ) * ξ ^ ((q0Q : ℝ) - 1) :=
                    mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hξ_pos.le _)
                _ = (ξ ^ ((q0Q : ℝ) - 1) * ξ ^ (1 - (q0Q : ℝ))) *
                      evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by ring
                _ = evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by rw [hinv, one_mul]
            have hξ_le : ξ ≤ (1 + (ηMaxQ : ℝ)) * m := le_trans hξ.2.le hc₁_le_m
            have h1p_pos : 0 < 1 + (ηMaxQ : ℝ) := by linarith
            have hpow_ge : (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1) * m ^ ((q0Q : ℝ) - 1) ≤ ξ ^ ((q0Q : ℝ) - 1) := by
              rw [← Real.mul_rpow h1p_pos.le hm_pos.le]
              exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le (by linarith)
            have hU'_ge_m : ((upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ ((q0Q : ℝ) - 1) ≤
                evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ :=
              le_trans (by
                have h := mul_le_mul_of_nonneg_left hpow_ge hupSc_nn
                linarith) hU'_ge
            have hden : 0 < c₁ - c₀ := sub_pos.mpr hcc
            have heq_diff : evalUBasis B ρ c₁ - evalUBasis B ρ c₀ =
                evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (c₁ - c₀) := by
              rw [hslope, div_mul_cancel₀ _ hden.ne']
            have hm_q0_eq : m ^ ((q0Q : ℝ) - 1) * (c₁ - c₀) = 2 * m ^ (q0Q : ℝ) * t := by
              have hcc_eq : c₁ - c₀ = 2 * (t * m) := by dsimp [t, d, m]; field_simp [hm_pos.ne']
              have hm1 : m ^ ((q0Q : ℝ) - 1) * m = m ^ (q0Q : ℝ) := by
                calc m ^ ((q0Q : ℝ) - 1) * m = m ^ ((q0Q : ℝ) - 1) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = m ^ (((q0Q : ℝ) - 1) + 1) := (Real.rpow_add hm_pos _ _).symm
                  _ = m ^ (q0Q : ℝ) := by ring_nf
              rw [hcc_eq]
              calc m ^ ((q0Q : ℝ) - 1) * (2 * (t * m))
                  = 2 * (m ^ ((q0Q : ℝ) - 1) * m) * t := by ring
                _ = 2 * m ^ (q0Q : ℝ) * t := by rw [hm1]
            rw [heq_diff]
            calc (2 * (upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t
                = ((upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * (2 * m ^ (q0Q : ℝ) * t) := by ring
              _ = ((upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * (m ^ ((q0Q : ℝ) - 1) * (c₁ - c₀)) := by
                  rw [hm_q0_eq]
              _ = ((upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ ((q0Q : ℝ) - 1) * (c₁ - c₀) := by ring
              _ ≤ evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (c₁ - c₀) :=
                mul_le_mul_of_nonneg_right hU'_ge_m hden.le
          have havg_ub : (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 ≤ (uScMax : ℝ) * m ^ (q0Q : ℝ) := by
            have hconc := (concav512_strictConcaveOn_Icc B rBox hconc_ok hq hband hρ_mem hρ_abs).concaveOn
            have hc0_mem01 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₀_pos.le, le_trans hcc.le hc₁_lt1.le⟩
            have hc1_mem01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₁_pos.le, hc₁_lt1.le⟩
            have hmid_le : (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 ≤ evalUBasis B ρ m := by
              have h := hconc.2 hc0_mem01 hc1_mem01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
              have hm_half : (1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c₁ = m := by
                dsimp [m]; simp; ring
              rw [hm_half] at h
              simp at h
              linarith
            have hu_m := hu_b m hm_mem hm_pos.le
            have hU_m_eq : evalUBasis B ρ m =
                m ^ (q0Q : ℝ) * uScaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) m := by
              simpa [evalUBasis, MidRhoBasis.powersQ, hpow, hthAt] using
                evalU_eq_rpow_mul_uScaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ)
                  hq0_pos hq_rest_pos hm_pos.le
            have hU_m_ub : evalUBasis B ρ m ≤ (uScMax : ℝ) * m ^ (q0Q : ℝ) := by
              rw [hU_m_eq, mul_comm (uScMax : ℝ)]
              exact mul_le_mul_of_nonneg_left hu_m.le (Real.rpow_nonneg hm_pos.le _)
            exact le_trans hmid_le hU_m_ub
          set dvR := rToOneOriginDual (A : ℝ) (cDelta : ℝ) t
          have he0A_nn : 0 ≤ dvR.e0A := by
            dsimp [dvR, rToOneOriginDual]
            have hR : (((cDelta / 2) * ηMaxQ * ηMaxQ + A * ηMaxQ : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
              exact_mod_cast he0A_bd
            push_cast at hR
            have ht_sq : t ^ 2 ≤ (ηMaxQ : ℝ) * (ηMaxQ : ℝ) := by
              rw [sq]; exact mul_le_mul ht_le ht_le ht_pos.le hηMax_pos.le
            have hc1 : ((cDelta : ℝ) / 2) * t ^ 2 ≤ ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ) * (ηMaxQ : ℝ) := by
              have h := mul_le_mul_of_nonneg_left ht_sq (by linarith : 0 ≤ (cDelta : ℝ) / 2)
              linarith
            have hc2 : (A : ℝ) * t ≤ (A : ℝ) * (ηMaxQ : ℝ) := mul_le_mul_of_nonneg_left ht_le hA_nn
            linarith
          have he1A_nn : 0 ≤ dvR.e1A := by
            dsimp [dvR, rToOneOriginDual] at he0A_nn ⊢
            linarith [mul_nonneg hA_nn ht_pos.le]
          have hquad_t : ((A : ℝ) + ((cDelta : ℝ) / 2) * t) ^ 2 ≤ 4 * ((1 - (ρHi : ℝ) ^ 2) / 8) * (cDelta : ℝ) := by
            have hR : (((A + (cDelta / 2) * ηMaxQ) * (A + (cDelta / 2) * ηMaxQ) : ℚ) : ℝ) ≤
                ((4 * KHiQ * cDelta : ℚ) : ℝ) := by
              exact_mod_cast hquad_bd
            dsimp [KHiQ] at hR
            push_cast at hR
            have hle : (A : ℝ) + ((cDelta : ℝ) / 2) * t ≤ (A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ) := by
              have hm := mul_le_mul_of_nonneg_left ht_le (by linarith : 0 ≤ (cDelta : ℝ) / 2)
              linarith
            have hsq : ((A : ℝ) + ((cDelta : ℝ) / 2) * t) ^ 2 ≤
                ((A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ)) * ((A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ)) := by
              have hnn : 0 ≤ (A : ℝ) + ((cDelta : ℝ) / 2) * t := by positivity
              rw [sq]; exact mul_le_mul hle hle hnn (by positivity)
            linarith
          have hobj_eq : dualObjR (evalUBasis B ρ) dvR c₀ c₁ - evalUBasis B ρ m =
              ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m) +
                ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) -
                ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2) := by
            unfold dualObjR; dsimp [dvR, rToOneOriginDual]; ring
          set marginR : ℝ :=
            (uppSc : ℝ) / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2) +
              2 * (A : ℝ) * (upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1) -
              (cDelta : ℝ) * (uScMax : ℝ)
          have hbMargin_sound : bMargin.ok = true → bMargin.contains marginR := by
            intro hmok
            have hs := bSub_ok_imp hmok
            have ha := bAdd_ok_imp hs.1
            have hm1 := bMul_ok_imp ha.1
            have hm2 := bMul_ok_imp ha.2
            have hb1m_c := bPowDyadicDiff_sound p0 (2, 0)
              (by simpa [b1mBase] using bOfRatQ_sound hb1mBase_ok) h1m_η_pos.le hm1.2
            have hb1p_c := bPowDyadicDiff_sound p0 (1, 0)
              (by simpa [b1pBase] using bOfRatQ_sound hb1pBase_ok) (by linarith : 0 ≤ 1 + (ηMaxQ : ℝ)) hm2.2
            have hdy2 : dyadicToReal (2, 0) = (2 : ℝ) := by unfold dyadicToReal; norm_num
            have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
            have hdy0 : dyadicToReal p0 = (q0Q : ℝ) := (dyadicToRat_cast p0).symm
            rw [hdy0, hdy2] at hb1m_c
            rw [hdy0, hdy1] at hb1p_c
            have hc_upp := bOfRatQ_sound hm1.1
            have hc_up := bOfRatQ_sound hm2.1
            have hc_cd := bOfRatQ_sound hs.2
            push_cast at hc_upp hc_up hc_cd
            exact bSub_sound
              (bAdd_sound (bMul_sound hc_upp hb1m_c ha.1) (bMul_sound hc_up hb1p_c ha.2) hs.1)
              hc_cd hmok
          have hmargin_ge :
              marginR * m ^ (q0Q : ℝ) * t ^ 2 ≤
                dualObjR (evalUBasis B ρ) dvR c₀ c₁ - evalUBasis B ρ m := by
            have hAt : 0 ≤ (A : ℝ) * t := mul_nonneg hA_nn ht_pos.le
            have hcdt : 0 ≤ (cDelta : ℝ) * t ^ 2 := mul_nonneg hcDelta_pos.le (sq_nonneg t)
            have h2 := mul_le_mul_of_nonneg_left hU_diff hAt
            have h3 := mul_le_mul_of_nonneg_left havg_ub hcdt
            have h2' : (2 * (A : ℝ) * (upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t ^ 2 ≤
                ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) := by
              calc (2 * (A : ℝ) * (upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t ^ 2
                  = ((A : ℝ) * t) * ((2 * (upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t) := by
                    ring
                _ ≤ ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) := h2
            have h3' : ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2) ≤
                ((cDelta : ℝ) * (uScMax : ℝ)) * m ^ (q0Q : ℝ) * t ^ 2 := by
              calc ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2)
                  ≤ ((cDelta : ℝ) * t ^ 2) * ((uScMax : ℝ) * m ^ (q0Q : ℝ)) := h3
                _ = ((cDelta : ℝ) * (uScMax : ℝ)) * m ^ (q0Q : ℝ) * t ^ 2 := by ring
            have hcomb : (uppSc : ℝ) / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2) * m ^ (q0Q : ℝ) * t ^ 2 +
                2 * (A : ℝ) * (upSc : ℝ) * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1) * m ^ (q0Q : ℝ) * t ^ 2 -
                (cDelta : ℝ) * (uScMax : ℝ) * m ^ (q0Q : ℝ) * t ^ 2 =
                marginR * m ^ (q0Q : ℝ) * t ^ 2 := by
              dsimp [marginR]; ring
            rw [hobj_eq, ← hcomb]
            linarith [hmid_sub_avg, h2', h3']
          refine bellmanDualCert_of_dualVec7R dvR he0A_nn le_rfl he1A_nn le_rfl
            (fun u v hu0 huv hv1 =>
              rToOneOriginDual_feasible hρ0 hρ_le hρHi1 ht_pos.le hcDelta_pos hquad_t hu0 huv hv1) ?_
          have hm_q0_pos : 0 < m ^ (q0Q : ℝ) := Real.rpow_pos_of_pos hm_pos _
          have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
          cases strict
          · simp only [Bool.false_eq_true, ↓reduceIte] at hmarg_chk ⊢
            have hm_nn : 0 ≤ marginR :=
              bIsNonneg_sound hmarg_chk (hbMargin_sound (bIsNonneg_ok_imp hmarg_chk))
            have hprod := mul_nonneg (mul_nonneg hm_nn hm_q0_pos.le) ht_sq_pos.le
            dsimp [m] at hmargin_ge hprod; linarith
          · simp only [↓reduceIte] at hmarg_chk ⊢
            have hm_pos' : 0 < marginR :=
              bIsPos_sound hmarg_chk (hbMargin_sound (bIsPos_ok_imp hmarg_chk))
            have hprod := mul_pos (mul_pos hm_pos' hm_q0_pos) ht_sq_pos
            dsimp [m] at hmargin_ge hprod; linarith

/-- Soundness of `smallOriginRToOne_ok`: certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict`
    across `ρ ∈ rBox` (`0 ≤ ρ ≤ ρHi`), `c₁ ∈ c₁Box` (`0 < c₁`), and `(rCut : ℝ) * c₁ ≤ c₀ < c₁`. -/
theorem smallOriginRToOne_sound
    (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta uppSc upSc uScMax : ℚ) (strict : Bool)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : smallOriginRToOne_ok B rBox c₁Box rCut ρHi A cDelta uppSc upSc uScMax strict = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginRToOne_ok at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    simp only [hpow] at hok
    have hp := (Bool.and_eq_true _ _).mp hok
    exact smallOriginRToOne_of_subBox B rBox rBox c₁Box rCut ρHi A cDelta uppSc upSc uScMax strict
      p0 prest hpow hconc_ok hq hp.1 hp.2 hband hρ_mem hρ_mem hρ0 hρ_le hc₁_mem hc₁_pos hc₀_ge hcc

/-- Soundness of `smallOriginRToOneSub_ok`: certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict`
    across `ρ ∈ rBox` (`0 ≤ ρ ≤ ρHi`), `c₁ ∈ c₁Box` (`0 < c₁`), and `(rCut : ℝ) * c₁ ≤ c₀ < c₁`
    using `nRSplit` (default `32`) `subRatInterval` subboxes of `rBox`. -/
theorem smallOriginRToOneSub_sound
    (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta uppSc upSc uScMax : ℚ) (strict : Bool) (nRSplit : Nat := 32)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : smallOriginRToOneSub_ok B rBox c₁Box rCut ρHi A cDelta uppSc upSc uScMax strict nRSplit = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginRToOneSub_ok at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    simp only [hpow] at hok
    have hp4 := (Bool.and_eq_true _ _).mp hok
    have hp3 := (Bool.and_eq_true _ _).mp hp4.1
    have hp2 := (Bool.and_eq_true _ _).mp hp3.1
    have hbds := of_decide_eq_true hp2.2
    have hρ_bds := ratInterval_cast_bounds rBox hρ_mem
    have hρ_lo : (((rBox.loN : ℚ) / (rBox.loD : ℚ) : ℚ) : ℝ) ≤ ρ := by
      push_cast at hρ_bds ⊢; exact hρ_bds.1
    have hρ_hi : ρ ≤ (((rBox.hiN : ℚ) / (rBox.hiD : ℚ) : ℚ) : ℝ) := by
      push_cast at hρ_bds ⊢; exact hρ_bds.2
    obtain ⟨k, hk_mem, hρ_sub⟩ :=
      subRatInterval_covers hbds.1 hbds.2 hρ_lo hρ_hi
    have hsub_k := List.all_eq_true.mp hp4.2 k hk_mem
    exact smallOriginRToOne_of_subBox B rBox
      (subRatInterval ((rBox.loN : ℚ) / (rBox.loD : ℚ)) ((rBox.hiN : ℚ) / (rBox.hiD : ℚ)) nRSplit k)
      c₁Box rCut ρHi A cDelta uppSc upSc uScMax strict
      p0 prest hpow hconc_ok hq hp3.2 hsub_k hband hρ_mem hρ_sub hρ0 hρ_le hc₁_mem hc₁_pos hc₀_ge hcc

/-! #### Upgrade B+C: Per-`rSub_k` Bounds, Zero-Lower Monotone Power, & 4th-Order Symmetric-Taylor `r → 1` -/

private def smallOriginRToOneSubV2Box_ok (B : MidRhoBasis) (rSubBox cScanBox : RatInterval)
    (A cDelta : ℚ) (bPow1m bPow1p : Ball48) (strict : Bool) : Bool :=
  let bTh := B.thetaBall rSubBox
  if !(!(Nat.beq rSubBox.loD 0) && !(Nat.beq rSubBox.hiD 0) &&
      bTh.all (·.ok) && rSubBox.toBall.ok) then false
  else
    match bTh with
    | [] => false
    | _ :: _ =>
      let bH := bHRho rSubBox.toBall
      let bt2 := bEvalUT2 B.powers B.mMax bTh bH
      let bUpp := bEvalU''FactoredOfT2Iv B.powers B.mMax bTh bt2 cScanBox
      let bUp := bEvalU'ScaledOfT2Iv B.powers B.mMax bTh bt2 cScanBox
      let bU := bUScaledOfT2Iv B.powers B.mMax bTh bt2 cScanBox
      let bMargin := bSub
        (bAdd (bMul (bDiv (bMinZero bUpp) b2) bPow1m)
          (bMul (bMul (bOfRatQ (2 * A)) bUp) bPow1p))
        (bMul (bOfRatQ cDelta) bU)
      bIsNonneg bUp && (if strict then bIsPos bMargin else bIsNonneg bMargin)

private def smallOriginRToOneSubSymmCell_ok (B : MidRhoBasis) (p0 : Nat × Nat)
    (bTh : List Ball48) (bt2 : Ball48) (c₁SubBox : RatInterval)
    (rCut A cDelta ηMaxSq : ℚ) (strict : Bool) : Bool :=
  let ca' := (c₁SubBox.loN : ℚ) / (c₁SubBox.loD : ℚ)
  let cb' := (c₁SubBox.hiN : ℚ) / (c₁SubBox.hiD : ℚ)
  let mBox := ratIntervalOfQ (((1 + rCut) / 2) * ca') cb'
  let cScanSub := ratIntervalOfQ (rCut * ca') cb'
  if !(!(Nat.beq c₁SubBox.loD 0) && !(Nat.beq c₁SubBox.hiD 0) &&
      mBox.toBall.ok && cScanSub.toBall.ok) then false
  else
    let bm := bClamp01 mBox.toBall
    let bcScan := bClamp01 cScanSub.toBall
    let bUppM := bEvalU''FactoredOfT2 B.powers B.mMax bTh bt2 bm
    let bUpM := bEvalU'ScaledOfT2 B.powers B.mMax bTh bt2 bm
    let bUM := bUScaledOfT2 B.powers B.mMax bTh bt2 bm
    let bU3 := bMinZero (bEvalU3OfT2 B.powers B.mMax bTh bcScan)
    let bU4 := bMinZero (bEvalU4OfT2 B.powers B.mMax bTh bcScan)
    let bEtaSq := bOfRatQ ηMaxSq
    let bm4mq0 := bPowDyadicDiff bm (4, 0) p0
    let bm1mq0 := bPowDyadicDiff bm (1, 0) p0
    let bu4Corr := bMul (bDiv (bMul bEtaSq bm4mq0) (bOfRatQ 24)) bU4
    let bu3Corr := bMul (bDiv (bMul bEtaSq bm1mq0) (bOfRatQ 3)) bU3
    let bMarginSymm := bSub
      (bAdd (bAdd (bDiv bUppM b2) bu4Corr)
        (bMul (bOfRatQ A) (bAdd (bMul b2 bUpM) bu3Corr)))
      (bMul (bOfRatQ cDelta) bUM)
    if strict then bIsPos bMarginSymm else bIsNonneg bMarginSymm

private def smallOriginRToOneSubSymmRBox_ok (B : MidRhoBasis) (p0 : Nat × Nat)
    (rSubBox c₁Box : RatInterval) (rCut A cDelta ηMaxSq : ℚ)
    (strict : Bool) (nCSplit : Nat) : Bool :=
  let bTh := B.thetaBall rSubBox
  let c₁a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  let c₁b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  if !(!(Nat.beq rSubBox.loD 0) && !(Nat.beq rSubBox.hiD 0) &&
      bTh.all (·.ok) && rSubBox.toBall.ok) then false
  else
    match bTh with
    | [] => false
    | _ :: _ =>
      let bH := bHRho rSubBox.toBall
      let bt2 := bEvalUT2 B.powers B.mMax bTh bH
      bt2.ok && (List.range nCSplit).all (fun j =>
        smallOriginRToOneSubSymmCell_ok B p0 bTh bt2 (subRatInterval c₁a c₁b nCSplit j)
          rCut A cDelta ηMaxSq strict)

/-- Upgraded `r → 1` small-origin collar verifier (`V2`):
    (i) computes `(bUpp, bUp, bU)` and `bMargin` per `rSub_k` (`nRSplit`, default `32`),
        eliminating global cross-subbox worst-casing;
    (ii) uses monotone nonnegative `[0, cHi]` power enclosure `bPowDyadicDiffZero` when `c₁a = 0`,
         fixing centered-ball `[0, cHi]` blowup and tiny `cHi` (`2^-40`, `2^-48`) underflows;
    (iii) when `useSymmTaylor = true` (requiring `c₁a > 0`), uses 4th-order Symmetric-Taylor
          bounds via `bEvalU3OfT2` / `bEvalU4OfT2` (with optional `nCSplit`, default `1`). -/
def smallOriginRToOneSubV2_ok (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta : ℚ) (strict : Bool)
    (nRSplit : Nat := 32) (useSymmTaylor : Bool := false) (nCSplit : Nat := 1) : Bool :=
  match B.powers with
  | [] => false
  | p0 :: prest =>
    let q0 := dyadicToRat p0
    let rLo := (rBox.loN : ℚ) / (rBox.loD : ℚ)
    let rHi := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
    let c₁a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
    let c₁b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
    let ηMax := (1 - rCut) / (1 + rCut)
    let KHi := (1 - ρHi * ρHi) / 8
    if !( !(Nat.beq rBox.loD 0) && !(Nat.beq rBox.hiD 0) &&
        !(Nat.beq c₁Box.loD 0) && !(Nat.beq c₁Box.hiD 0) &&
        decide (0 < nRSplit ∧ rLo ≤ rHi) &&
        decide (0 < q0 ∧ q0 < 1) &&
        prest.all (fun p => decide (q0 ≤ dyadicToRat p)) &&
        decide (0 ≤ c₁a ∧ c₁a ≤ c₁b ∧ 0 < c₁b ∧ c₁b < 1) &&
        decide (0 < rCut ∧ rCut < 1 ∧ 0 ≤ ρHi ∧ ρHi < 1 ∧ 0 ≤ A ∧ 0 < cDelta) &&
        decide ((cDelta / 2) * ηMax * ηMax + A * ηMax ≤ 1 / 2) &&
        decide ((A + (cDelta / 2) * ηMax) * (A + (cDelta / 2) * ηMax) ≤ 4 * KHi * cDelta) ) then false
    else if !useSymmTaylor then
      let cScanBox := ratIntervalOfQ (rCut * c₁a) c₁b
      let b1mBase := bOfRatQ (1 - ηMax)
      let b1pBase := bOfRatQ (1 + ηMax)
      let bPow1m := bPowDyadicDiff b1mBase p0 (2, 0)
      let bPow1p := bPowDyadicDiff b1pBase p0 (1, 0)
      b1mBase.ok && b1pBase.ok && cScanBox.toBall.ok && bPow1m.ok && bPow1p.ok &&
        (List.range nRSplit).all (fun k =>
          smallOriginRToOneSubV2Box_ok B (subRatInterval rLo rHi nRSplit k) cScanBox
            A cDelta bPow1m bPow1p strict)
    else
      decide (0 < c₁a ∧ 0 < nCSplit) &&
        (List.range nRSplit).all (fun k =>
          smallOriginRToOneSubSymmRBox_ok B p0 (subRatInterval rLo rHi nRSplit k) c₁Box
            rCut A cDelta (ηMax * ηMax) strict nCSplit)

/-- Dedicated 4th-order Symmetric-Taylor alias for `smallOriginRToOneSubV2_ok ... true`. -/
def smallOriginRToOneSubSymm_ok (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta : ℚ) (strict : Bool)
    (nRSplit : Nat := 32) (nCSplit : Nat := 1) : Bool :=
  smallOriginRToOneSubV2_ok B rBox c₁Box rCut ρHi A cDelta strict nRSplit true nCSplit

private lemma smallOriginRToOneSubV2_analytic_bounds
    (B : MidRhoBasis) (rBox cScanBox : RatInterval)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (hpow : B.powers = p0 :: prest)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hq_bds : 0 < dyadicToRat p0 ∧ dyadicToRat p0 < 1)
    (hpre_bds : ∀ p ∈ prest, dyadicToRat p0 ≤ dyadicToRat p)
    {ρ c₀ c₁ th0 : ℝ} {thRest : List ℝ}
    (hthAt : B.thetaAt ρ = th0 :: thRest)
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_abs : |ρ| ≤ 1)
    {ηMax uppR upR uMaxR : ℝ}
    (hηMax_pos : 0 < ηMax) (hηMax_lt1 : ηMax < 1)
    (huppR_np : uppR ≤ 0) (hupR_nn : 0 ≤ upR)
    (hc₀_pos : 0 < c₀) (hcc : c₀ < c₁) (hc₁_lt1 : c₁ < 1)
    (hcScan_sub : ∀ x : ℝ, c₀ ≤ x → x ≤ c₁ → cScanBox.mem x)
    (hupp_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
      uppR ≤ evalU''Factored (dyadicToRat p0 :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x)
    (hup_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
      upR ≤ evalU'Scaled (dyadicToRat p0) (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x)
    (hu_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
      uScaled (dyadicToRat p0) (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x ≤ uMaxR)
    (hc₀_ge_m : (1 - ηMax) * ((c₀ + c₁) / 2) ≤ c₀)
    (hc₁_le_m : c₁ ≤ (1 + ηMax) * ((c₀ + c₁) / 2)) :
    let m : ℝ := (c₀ + c₁) / 2
    let t : ℝ := ((c₁ - c₀) / 2) / m
    let q0R : ℝ := (dyadicToRat p0 : ℝ)
    (uppR / 2 * (1 - ηMax) ^ (q0R - 2)) * m ^ q0R * t ^ 2 ≤
        (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m ∧
      (2 * upR * (1 + ηMax) ^ (q0R - 1)) * m ^ q0R * t ≤
        evalUBasis B ρ c₁ - evalUBasis B ρ c₀ ∧
      (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 ≤ uMaxR * m ^ q0R := by
  intro m t q0R
  set q0Q := dyadicToRat p0
  have hq0_pos : (0 : ℝ) < (q0Q : ℝ) := by exact_mod_cast hq_bds.1
  have hq0_lt1 : (q0Q : ℝ) < 1 := by exact_mod_cast hq_bds.2
  have hq_rest_pos : ∀ q ∈ prest.map dyadicToRat, (0 : ℝ) < (q : ℝ) := by
    intro q hqm
    rw [List.mem_map] at hqm
    rcases hqm with ⟨p, hp, rfl⟩
    exact lt_of_lt_of_le hq0_pos (by exact_mod_cast hpre_bds p hp)
  have hm_pos : 0 < m := by dsimp [m]; linarith only [hc₀_pos, hcc]
  have hm_lt1 : m < 1 := by dsimp [m]; linarith only [hcc, hc₁_lt1]
  have h1m_η_pos : 0 < 1 - ηMax := sub_pos.mpr hηMax_lt1
  have hm_mem : cScanBox.mem m :=
    hcScan_sub m (by dsimp [m]; linarith only [hcc]) (by dsimp [m]; linarith only [hcc])
  have hm2_ne : c₀ + c₁ ≠ 0 := by linarith only [hc₀_pos, hcc]
  have hcc_eq : c₁ - c₀ = 2 * (t * m) := by
    dsimp [t, m]
    field_simp [hm_pos.ne', hm2_ne]
  have hU''_lo : ∀ x ∈ Set.Ioo c₀ c₁,
      (uppR * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) ≤
        evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hc₀_pos hx.1
    have hx_le1 : x ≤ 1 := le_trans hx.2.le hc₁_lt1.le
    have hfac_lt := hupp_b x (hcScan_sub x hx.1.le hx.2.le) hx_pos.le hx_le1
    have hfac_eq := evalU''_eq_factored q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) hx_pos
    have hU''_eq : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) x =
        x ^ ((q0Q : ℝ) - 2) *
          evalU''Factored (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x := by
      simpa [MidRhoBasis.powersQ, hpow, hthAt] using hfac_eq
    rw [hU''_eq]
    have h1 : uppR * x ^ ((q0Q : ℝ) - 2) ≤
        x ^ ((q0Q : ℝ) - 2) *
          evalU''Factored (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x := by
      rw [mul_comm uppR]
      exact mul_le_mul_of_nonneg_left hfac_lt (Real.rpow_nonneg hx_pos.le _)
    have hx_ge : (1 - ηMax) * m ≤ x := le_trans hc₀_ge_m hx.1.le
    have hpow_le : x ^ ((q0Q : ℝ) - 2) ≤
        (1 - ηMax) ^ ((q0Q : ℝ) - 2) * m ^ ((q0Q : ℝ) - 2) := by
      rw [← Real.mul_rpow h1m_η_pos.le hm_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos h1m_η_pos hm_pos) hx_ge
        (by linarith only [hq0_lt1])
    have hmul_np : uppR * ((1 - ηMax) ^ ((q0Q : ℝ) - 2) * m ^ ((q0Q : ℝ) - 2)) ≤
        uppR * x ^ ((q0Q : ℝ) - 2) :=
      mul_le_mul_of_nonpos_left hpow_le huppR_np
    linarith only [h1, hmul_np,
      show uppR * ((1 - ηMax) ^ ((q0Q : ℝ) - 2) * m ^ ((q0Q : ℝ) - 2)) =
        (uppR * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) by ring]
  have hmid_sub_avg :
      (uppR / 2 * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) * m ^ (q0Q : ℝ) * t ^ 2 ≤
        (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m := by
    have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc c₀ c₁) := fun z hz =>
      (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
        (lt_of_lt_of_le hc₀_pos hz.1)).continuousAt.continuousWithinAt
    have hderiv_U : ∀ z ∈ Set.Ioo c₀ c₁,
        HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
      hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hz.1)
    have hcont_U' : ContinuousOn (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) (Set.Icc c₀ c₁) := fun z hz =>
      (hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
        (lt_of_lt_of_le hc₀_pos hz.1)).continuousAt.continuousWithinAt
    have hderiv_U' : ∀ z ∈ Set.Ioo c₀ c₁,
        HasDerivAt (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ))
          (evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
      hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hz.1)
    have hms := midpoint_sub_avg_ge_of_deriv2_ge' hc₀_pos hcc hcont_U hderiv_U hcont_U' hderiv_U' hU''_lo
    have hm_q0_eq : m ^ ((q0Q : ℝ) - 2) * (c₁ - c₀) ^ 2 = 4 * m ^ (q0Q : ℝ) * t ^ 2 := by
      have hm2 : m ^ ((q0Q : ℝ) - 2) * m ^ (2 : ℝ) = m ^ (q0Q : ℝ) := by
        rw [← Real.rpow_add hm_pos]; ring_nf
      rw [hcc_eq]
      calc m ^ ((q0Q : ℝ) - 2) * (2 * (t * m)) ^ 2
          = 4 * t ^ 2 * (m ^ ((q0Q : ℝ) - 2) * m ^ (2 : ℝ)) := by norm_num; ring
        _ = 4 * t ^ 2 * m ^ (q0Q : ℝ) := by rw [hm2]
        _ = 4 * m ^ (q0Q : ℝ) * t ^ 2 := by ring
    have heq_lhs : ((uppR * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) / 8) *
          (c₁ - c₀) ^ 2 =
        (uppR / 2 * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) * m ^ (q0Q : ℝ) * t ^ 2 := by
      calc ((uppR * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) * m ^ ((q0Q : ℝ) - 2) / 8) * (c₁ - c₀) ^ 2
          = ((uppR / 8) * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) *
              (m ^ ((q0Q : ℝ) - 2) * (c₁ - c₀) ^ 2) := by ring
        _ = ((uppR / 8) * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) *
              (4 * m ^ (q0Q : ℝ) * t ^ 2) := by rw [hm_q0_eq]
        _ = (uppR / 2 * (1 - ηMax) ^ ((q0Q : ℝ) - 2)) * m ^ (q0Q : ℝ) * t ^ 2 := by ring
    rw [heq_lhs] at hms; exact hms
  have hU_diff : (2 * upR * (1 + ηMax) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t ≤
      evalUBasis B ρ c₁ - evalUBasis B ρ c₀ := by
    have hcont_U : ContinuousOn (evalUBasis B ρ) (Set.Icc c₀ c₁) := fun z hz =>
      (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)
        (lt_of_lt_of_le hc₀_pos hz.1)).continuousAt.continuousWithinAt
    have hderiv_U : ∀ z ∈ Set.Ioo c₀ c₁,
        HasDerivAt (evalUBasis B ρ) (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) z) z := fun z hz =>
      hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) (lt_trans hc₀_pos hz.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (evalUBasis B ρ)
      (evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) hcc hcont_U hderiv_U
    have hξ_pos : 0 < ξ := lt_trans hc₀_pos hξ.1
    have hξ_le1 : ξ ≤ 1 := le_trans hξ.2.le hc₁_lt1.le
    have hsc_lt := hup_b ξ (hcScan_sub ξ hξ.1.le hξ.2.le) hξ_pos.le hξ_le1
    have hsc_eq := evalU'_eq_rpow_mul_scaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) hξ_pos
    have hU'_eq : ξ ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ =
        evalU'Scaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) ξ := by
      simpa [MidRhoBasis.powersQ, hpow, hthAt] using hsc_eq
    have hU'_ge : upR * ξ ^ ((q0Q : ℝ) - 1) ≤
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
      have hmul : upR ≤ ξ ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by
        rw [hU'_eq]; exact hsc_lt
      have hinv : ξ ^ ((q0Q : ℝ) - 1) * ξ ^ (1 - (q0Q : ℝ)) = 1 := by
        rw [← Real.rpow_add hξ_pos]; ring_nf; exact Real.rpow_zero ξ
      calc upR * ξ ^ ((q0Q : ℝ) - 1)
          ≤ (ξ ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ) * ξ ^ ((q0Q : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hξ_pos.le _)
        _ = (ξ ^ ((q0Q : ℝ) - 1) * ξ ^ (1 - (q0Q : ℝ))) *
              evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by ring
        _ = evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ := by rw [hinv, one_mul]
    have hξ_le : ξ ≤ (1 + ηMax) * m := le_trans hξ.2.le hc₁_le_m
    have h1p_pos : 0 < 1 + ηMax := by linarith only [hηMax_pos]
    have hpow_ge : (1 + ηMax) ^ ((q0Q : ℝ) - 1) * m ^ ((q0Q : ℝ) - 1) ≤ ξ ^ ((q0Q : ℝ) - 1) := by
      rw [← Real.mul_rpow h1p_pos.le hm_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le (by linarith only [hq0_lt1])
    have hU'_ge_m : (upR * (1 + ηMax) ^ ((q0Q : ℝ) - 1)) * m ^ ((q0Q : ℝ) - 1) ≤
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ :=
      le_trans (by have h := mul_le_mul_of_nonneg_left hpow_ge hupR_nn; linarith only [h]) hU'_ge
    have hden : 0 < c₁ - c₀ := sub_pos.mpr hcc
    have heq_diff : evalUBasis B ρ c₁ - evalUBasis B ρ c₀ =
        evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (c₁ - c₀) := by
      rw [hslope, div_mul_cancel₀ _ hden.ne']
    have hm_q0_eq : m ^ ((q0Q : ℝ) - 1) * (c₁ - c₀) = 2 * m ^ (q0Q : ℝ) * t := by
      have hm1 : m ^ ((q0Q : ℝ) - 1) * m = m ^ (q0Q : ℝ) := by
        calc m ^ ((q0Q : ℝ) - 1) * m = m ^ ((q0Q : ℝ) - 1) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = m ^ (((q0Q : ℝ) - 1) + 1) := (Real.rpow_add hm_pos _ _).symm
          _ = m ^ (q0Q : ℝ) := by ring_nf
      rw [hcc_eq]
      calc m ^ ((q0Q : ℝ) - 1) * (2 * (t * m)) = 2 * (m ^ ((q0Q : ℝ) - 1) * m) * t := by ring
        _ = 2 * m ^ (q0Q : ℝ) * t := by rw [hm1]
    rw [heq_diff]
    calc (2 * upR * (1 + ηMax) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t
        = (upR * (1 + ηMax) ^ ((q0Q : ℝ) - 1)) * (2 * m ^ (q0Q : ℝ) * t) := by ring
      _ = (upR * (1 + ηMax) ^ ((q0Q : ℝ) - 1)) * (m ^ ((q0Q : ℝ) - 1) * (c₁ - c₀)) := by
          rw [hm_q0_eq]
      _ = (upR * (1 + ηMax) ^ ((q0Q : ℝ) - 1)) * m ^ ((q0Q : ℝ) - 1) * (c₁ - c₀) := by ring
      _ ≤ evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ξ * (c₁ - c₀) :=
        mul_le_mul_of_nonneg_right hU'_ge_m hden.le
  have havg_ub : (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 ≤ uMaxR * m ^ (q0Q : ℝ) := by
    have hconc := (concav512_strictConcaveOn_Icc B rBox hconc_ok hq hband hρ_mem hρ_abs).concaveOn
    have hc₁_pos : 0 < c₁ := lt_trans hc₀_pos hcc
    have hc0_mem01 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₀_pos.le, le_trans hcc.le hc₁_lt1.le⟩
    have hc1_mem01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₁_pos.le, hc₁_lt1.le⟩
    have hmid_le : (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 ≤ evalUBasis B ρ m := by
      have h := hconc.2 hc0_mem01 hc1_mem01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hm_half : (1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c₁ = m := by dsimp [m]; simp; ring
      rw [hm_half] at h; simp at h; linarith only [h]
    have hu_m := hu_b m hm_mem hm_pos.le hm_lt1.le
    have hU_m_eq : evalUBasis B ρ m =
        m ^ (q0Q : ℝ) * uScaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) m := by
      simpa [evalUBasis, MidRhoBasis.powersQ, hpow, hthAt] using
        evalU_eq_rpow_mul_uScaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ)
          hq0_pos hq_rest_pos hm_pos.le
    have hU_m_ub : evalUBasis B ρ m ≤ uMaxR * m ^ (q0Q : ℝ) := by
      rw [hU_m_eq, mul_comm uMaxR]
      exact mul_le_mul_of_nonneg_left hu_m (Real.rpow_nonneg hm_pos.le _)
    exact le_trans hmid_le hU_m_ub
  exact ⟨hmid_sub_avg, hU_diff, havg_ub⟩

private lemma smallOriginRToOneSubV2_ball_margin
    (A cDelta : ℚ) {uppRaw upR uMaxR pow1mR pow1pR : ℝ}
    {bUpp bUp bU bPow1m bPow1p : Ball48} {strict : Bool}
    (hbUpp : bUpp.contains uppRaw)
    (hbUp : bUp.contains upR)
    (hbU : bU.contains uMaxR)
    (hbPow1m : bPow1m.contains pow1mR)
    (hbPow1p : bPow1p.contains pow1pR)
    (hmarg_chk : (if strict then
        bIsPos (bSub
          (bAdd (bMul (bDiv (bMinZero bUpp) b2) bPow1m)
            (bMul (bMul (bOfRatQ (2 * A)) bUp) bPow1p))
          (bMul (bOfRatQ cDelta) bU))
      else
        bIsNonneg (bSub
          (bAdd (bMul (bDiv (bMinZero bUpp) b2) bPow1m)
            (bMul (bMul (bOfRatQ (2 * A)) bUp) bPow1p))
          (bMul (bOfRatQ cDelta) bU))) = true) :
    let marginR : ℝ := (min 0 uppRaw) / 2 * pow1mR + 2 * (A : ℝ) * upR * pow1pR - (cDelta : ℝ) * uMaxR
    if strict then 0 < marginR else 0 ≤ marginR := by
  have hmarg_ok := bIfStrict_ok_imp hmarg_chk
  have hs_marg := bSub_ok_imp hmarg_ok
  have ha_marg := bAdd_ok_imp hs_marg.1
  have hm1_marg := bMul_ok_imp ha_marg.1
  have hd_upp := bDiv_ok_imp hm1_marg.1
  have hm2_marg := bMul_ok_imp ha_marg.2
  have hm2_A := bMul_ok_imp hm2_marg.1
  have hm3_marg := bMul_ok_imp hs_marg.2
  have hbUpp_min_c := bMinZero_sound hbUpp hd_upp.1
  have h2A : (bOfRatQ (2 * A)).contains (2 * (A : ℝ)) := by
    have h := bOfRatQ_sound hm2_A.1; push_cast at h; exact h
  have hcD : (bOfRatQ cDelta).contains (cDelta : ℝ) := bOfRatQ_sound hm3_marg.1
  have ht1 := bMul_sound (bDiv_sound hbUpp_min_c b2_sound hm1_marg.1).2 hbPow1m ha_marg.1
  have ht2' := bMul_sound (bMul_sound h2A hbUp hm2_marg.1) hbPow1p ha_marg.2
  have ht3 := bMul_sound hcD hbU hs_marg.2
  have hbMargin_c := bSub_sound (bAdd_sound ht1 ht2' hs_marg.1) ht3 hmarg_ok
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmarg_chk ⊢
    exact bIsNonneg_sound hmarg_chk hbMargin_c
  · simp only [↓reduceIte] at hmarg_chk ⊢
    exact bIsPos_sound hmarg_chk hbMargin_c

private lemma smallOriginRToOneSubV2_extract_ok
    (A cDelta : ℚ) {bUpp bUp bU bPow1m bPow1p : Ball48} {strict : Bool}
    (hmarg_chk : (if strict then
        bIsPos (bSub
          (bAdd (bMul (bDiv (bMinZero bUpp) b2) bPow1m)
            (bMul (bMul (bOfRatQ (2 * A)) bUp) bPow1p))
          (bMul (bOfRatQ cDelta) bU))
      else
        bIsNonneg (bSub
          (bAdd (bMul (bDiv (bMinZero bUpp) b2) bPow1m)
            (bMul (bMul (bOfRatQ (2 * A)) bUp) bPow1p))
          (bMul (bOfRatQ cDelta) bU))) = true) :
    bUpp.ok = true ∧ bUp.ok = true ∧ bU.ok = true := by
  have hmarg_ok := bIfStrict_ok_imp hmarg_chk
  have hs_marg := bSub_ok_imp hmarg_ok
  have ha_marg := bAdd_ok_imp hs_marg.1
  have hm1_marg := bMul_ok_imp ha_marg.1
  have hd_upp := bDiv_ok_imp hm1_marg.1
  have hm2_marg := bMul_ok_imp ha_marg.2
  have hm2_A := bMul_ok_imp hm2_marg.1
  have hm3_marg := bMul_ok_imp hs_marg.2
  exact ⟨bMinZero_ok_imp hd_upp.1, hm2_A.2, hm3_marg.2⟩

private lemma smallOriginRToOneSubV2_of_boxes
    (B : MidRhoBasis) (rBox c₁Box cScanBox : RatInterval)
    (rCut ρHi A cDelta : ℚ) (bUpp bUp bU bPow1m bPow1p : Ball48) (strict : Bool)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (hpow : B.powers = p0 :: prest)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hq_bds : 0 < dyadicToRat p0 ∧ dyadicToRat p0 < 1)
    (hpre_bds : ∀ p ∈ prest, dyadicToRat p0 ≤ dyadicToRat p)
    (hc1_bdsQ : 0 ≤ (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
      0 < (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) < 1)
    (hr_bdsQ : 0 < rCut ∧ rCut < 1 ∧ 0 ≤ ρHi ∧ ρHi < 1 ∧ 0 ≤ A ∧ 0 < cDelta)
    (he0A_bd : (cDelta / 2) * ((1 - rCut) / (1 + rCut)) * ((1 - rCut) / (1 + rCut)) +
      A * ((1 - rCut) / (1 + rCut)) ≤ 1 / 2)
    (hquad_bd : (A + (cDelta / 2) * ((1 - rCut) / (1 + rCut))) *
      (A + (cDelta / 2) * ((1 - rCut) / (1 + rCut))) ≤ 4 * ((1 - ρHi * ρHi) / 8) * cDelta)
    (hcScan_eq : cScanBox = ratIntervalOfQ (rCut * ((c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)))
      ((c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)))
    (hbPow1m_c : bPow1m.contains ((1 - (((1 - rCut) / (1 + rCut) : ℚ) : ℝ)) ^ ((dyadicToRat p0 : ℝ) - 2)))
    (hbPow1p_c : bPow1p.contains ((1 + (((1 - rCut) / (1 + rCut) : ℚ) : ℝ)) ^ ((dyadicToRat p0 : ℝ) - 1)))
    (hbUpp_ok : bUpp.ok = true) (hbUp_ok : bUp.ok = true) (hbU_ok : bU.ok = true)
    (hup_nn_chk : bIsNonneg bUp = true)
    (hmarg_chk : (if strict then
        bIsPos (bSub
          (bAdd (bMul (bDiv (bMinZero bUpp) b2) bPow1m)
            (bMul (bMul (bOfRatQ (2 * A)) bUp) bPow1p))
          (bMul (bOfRatQ cDelta) bU))
      else
        bIsNonneg (bSub
          (bAdd (bMul (bDiv (bMinZero bUpp) b2) bPow1m)
            (bMul (bMul (bOfRatQ (2 * A)) bUp) bPow1p))
          (bMul (bOfRatQ cDelta) bU))) = true)
    {ρ c₀ c₁ th0 : ℝ} {thRest : List ℝ}
    (hthAt : B.thetaAt ρ = th0 :: thRest)
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁)
    (hupp_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
      min 0 (ballLoR bUpp) ≤ evalU''Factored (dyadicToRat p0 :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x)
    (hup_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
      ballLoR bUp ≤ evalU'Scaled (dyadicToRat p0) (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x)
    (hu_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
      uScaled (dyadicToRat p0) (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x ≤ ballHiR bU) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  set q0Q := dyadicToRat p0
  set c₁aQ := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
  set c₁bQ := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
  set ηMaxQ := (1 - rCut) / (1 + rCut)
  have hc1b_lt1 : (c₁bQ : ℝ) < 1 := by exact_mod_cast hc1_bdsQ.2.2.2
  have hrCut_pos : (0 : ℝ) < (rCut : ℝ) := by exact_mod_cast hr_bdsQ.1
  have hrCut_lt1 : (rCut : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.1
  have hρHi1 : (ρHi : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.2.2.1
  have hA_nn : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hr_bdsQ.2.2.2.2.1
  have hcDelta_pos : (0 : ℝ) < (cDelta : ℝ) := by exact_mod_cast hr_bdsQ.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1.le
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  set uppR : ℝ := min 0 (ballLoR bUpp)
  set upR : ℝ := ballLoR bUp
  set uMaxR : ℝ := ballHiR bU
  have huppR_np : uppR ≤ 0 := min_le_left _ _
  have hupR_nn : 0 ≤ upR := bIsNonneg_sound hup_nn_chk (ballLoR_contains_bg hbUp_ok)
  have hbUp_c : bUp.contains upR := ballLoR_contains_bg hbUp_ok
  have hbU_c : bU.contains uMaxR := ballHiR_contains_bg hbU_ok
  have hc₁_bdsR := ratInterval_cast_bounds c₁Box hc₁_mem
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (mul_pos hrCut_pos hc₁_pos) hc₀_ge
  have hc₁_lt1 : c₁ < 1 := lt_of_le_of_lt hc₁_bdsR.2 hc1b_lt1
  set m : ℝ := (c₀ + c₁) / 2
  set d : ℝ := (c₁ - c₀) / 2
  set t : ℝ := d / m
  have hm_pos : 0 < m := by dsimp [m]; linarith only [hc₀_pos, hc₁_pos]
  have hd_pos : 0 < d := by dsimp [d]; linarith only [hcc]
  have ht_pos : 0 < t := div_pos hd_pos hm_pos
  have hηMax_eq : (ηMaxQ : ℝ) = (1 - (rCut : ℝ)) / (1 + (rCut : ℝ)) := by
    dsimp [ηMaxQ]; push_cast; rfl
  have hηMax_pos : 0 < (ηMaxQ : ℝ) := by
    rw [hηMax_eq]; exact div_pos (by linarith only [hrCut_lt1]) (by linarith only [hrCut_pos])
  have hηMax_lt1 : (ηMaxQ : ℝ) < 1 := by
    rw [hηMax_eq, div_lt_one (by linarith only [hrCut_pos])]; linarith only [hrCut_pos]
  have ht_le : t ≤ (ηMaxQ : ℝ) := by
    rw [hηMax_eq]; dsimp [t, d, m]
    have h1 : (c₁ - c₀) / 2 / ((c₀ + c₁) / 2) = (c₁ - c₀) / (c₀ + c₁) :=
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) (c₁ - c₀) (c₀ + c₁)
    rw [h1, div_le_div_iff₀ (by linarith only [hc₀_pos, hc₁_pos]) (by linarith only [hrCut_pos])]
    have hlin : (1 - (rCut : ℝ)) * (c₀ + c₁) - (c₁ - c₀) * (1 + (rCut : ℝ)) =
        2 * (c₀ - (rCut : ℝ) * c₁) := by ring
    linarith only [hc₀_ge, hlin]
  have hcScan_sub : ∀ x : ℝ, c₀ ≤ x → x ≤ c₁ → cScanBox.mem x := by
    intro x hx0 hx1
    rw [hcScan_eq]
    apply ratIntervalOfQ_mem
    · dsimp [c₁aQ]; push_cast
      have h1 : (rCut : ℝ) * ((c₁Box.loN : ℝ) / (c₁Box.loD : ℝ)) ≤ (rCut : ℝ) * c₁ :=
        mul_le_mul_of_nonneg_left (by push_cast at hc₁_bdsR; exact hc₁_bdsR.1) hrCut_pos.le
      linarith only [h1, hc₀_ge, hx0]
    · dsimp [c₁bQ]; push_cast; push_cast at hc₁_bdsR; exact le_trans hx1 hc₁_bdsR.2
  have hc₀_ge_m : (1 - (ηMaxQ : ℝ)) * m ≤ c₀ := by
    have htm : t * m = d := by dsimp [t]; exact div_mul_cancel₀ _ hm_pos.ne'
    have hc0_eq : c₀ = (1 - t) * m := by
      calc c₀ = m - d := by dsimp [m, d]; ring
        _ = m - t * m := by rw [htm]
        _ = (1 - t) * m := by ring
    rw [hc0_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [ht_le]) hm_pos.le
  have hc₁_le_m : c₁ ≤ (1 + (ηMaxQ : ℝ)) * m := by
    have htm : t * m = d := by dsimp [t]; exact div_mul_cancel₀ _ hm_pos.ne'
    have hc1_eq : c₁ = (1 + t) * m := by
      calc c₁ = m + d := by dsimp [m, d]; ring
        _ = m + t * m := by rw [htm]
        _ = (1 + t) * m := by ring
    rw [hc1_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [ht_le]) hm_pos.le
  obtain ⟨hmid_sub_avg, hU_diff, havg_ub⟩ :=
    smallOriginRToOneSubV2_analytic_bounds B rBox cScanBox p0 prest hpow hconc_ok hq hq_bds
      hpre_bds hthAt hband hρ_mem hρ_abs hηMax_pos hηMax_lt1 huppR_np hupR_nn hc₀_pos hcc
      hc₁_lt1 hcScan_sub hupp_b hup_b hu_b hc₀_ge_m hc₁_le_m
  set dvR := rToOneOriginDual (A : ℝ) (cDelta : ℝ) t
  have he0A_nn : 0 ≤ dvR.e0A := by
    dsimp [dvR, rToOneOriginDual]
    have hR : (((cDelta / 2) * ηMaxQ * ηMaxQ + A * ηMaxQ : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
      exact_mod_cast he0A_bd
    push_cast at hR
    have ht_sq : t ^ 2 ≤ (ηMaxQ : ℝ) * (ηMaxQ : ℝ) := by
      rw [sq]; exact mul_le_mul ht_le ht_le ht_pos.le hηMax_pos.le
    have hc1_le : ((cDelta : ℝ) / 2) * t ^ 2 ≤ ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ) * (ηMaxQ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left ht_sq (by linarith only [hcDelta_pos] : 0 ≤ (cDelta : ℝ) / 2)
      linarith only [h]
    have hc2_le : (A : ℝ) * t ≤ (A : ℝ) * (ηMaxQ : ℝ) := mul_le_mul_of_nonneg_left ht_le hA_nn
    linarith only [hR, hc1_le, hc2_le]
  have he1A_nn : 0 ≤ dvR.e1A := by
    dsimp [dvR, rToOneOriginDual] at he0A_nn ⊢
    linarith only [he0A_nn, mul_nonneg hA_nn ht_pos.le]
  have hquad_t : ((A : ℝ) + ((cDelta : ℝ) / 2) * t) ^ 2 ≤ 4 * ((1 - (ρHi : ℝ) ^ 2) / 8) * (cDelta : ℝ) := by
    have hR : (((A + (cDelta / 2) * ηMaxQ) * (A + (cDelta / 2) * ηMaxQ) : ℚ) : ℝ) ≤
        ((4 * ((1 - ρHi * ρHi) / 8) * cDelta : ℚ) : ℝ) := by
      exact_mod_cast hquad_bd
    push_cast at hR
    have hle : (A : ℝ) + ((cDelta : ℝ) / 2) * t ≤ (A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left ht_le (by linarith only [hcDelta_pos] : 0 ≤ (cDelta : ℝ) / 2)
      linarith only [hm]
    have hsq : ((A : ℝ) + ((cDelta : ℝ) / 2) * t) ^ 2 ≤
        ((A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ)) * ((A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ)) := by
      have hnn : 0 ≤ (A : ℝ) + ((cDelta : ℝ) / 2) * t := by positivity
      rw [sq]; exact mul_le_mul hle hle hnn (by positivity)
    linarith only [hR, hsq]
  have hobj_eq : dualObjR (evalUBasis B ρ) dvR c₀ c₁ - evalUBasis B ρ m =
      ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m) +
        ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) -
        ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2) := by
    unfold dualObjR; dsimp [dvR, rToOneOriginDual]; ring
  set marginR : ℝ :=
    uppR / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2) +
      2 * (A : ℝ) * upR * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1) -
      (cDelta : ℝ) * uMaxR
  have hbPow1m_c' : bPow1m.contains ((1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) := by
    simpa [ηMaxQ, q0Q] using hbPow1m_c
  have hbPow1p_c' : bPow1p.contains ((1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) := by
    simpa [ηMaxQ, q0Q] using hbPow1p_c
  have hmargin_sign := smallOriginRToOneSubV2_ball_margin A cDelta
    (ballLoR_contains_bg hbUpp_ok) hbUp_c hbU_c hbPow1m_c' hbPow1p_c' hmarg_chk
  have hmid_sub_avg' :
      (uppR / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2)) * m ^ (q0Q : ℝ) * t ^ 2 ≤
        (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m := hmid_sub_avg
  have hmargin_ge :
      marginR * m ^ (q0Q : ℝ) * t ^ 2 ≤
        dualObjR (evalUBasis B ρ) dvR c₀ c₁ - evalUBasis B ρ m := by
    have hAt : 0 ≤ (A : ℝ) * t := mul_nonneg hA_nn ht_pos.le
    have hcdt : 0 ≤ (cDelta : ℝ) * t ^ 2 := mul_nonneg hcDelta_pos.le (sq_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left hU_diff hAt
    have h3 := mul_le_mul_of_nonneg_left havg_ub hcdt
    have h2' : (2 * (A : ℝ) * upR * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t ^ 2 ≤
        ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) := by
      calc (2 * (A : ℝ) * upR * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t ^ 2
          = ((A : ℝ) * t) * ((2 * upR * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1)) * m ^ (q0Q : ℝ) * t) := by
            ring
        _ ≤ ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) := h2
    have h3' : ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2) ≤
        ((cDelta : ℝ) * uMaxR) * m ^ (q0Q : ℝ) * t ^ 2 := by
      calc ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2)
          ≤ ((cDelta : ℝ) * t ^ 2) * (uMaxR * m ^ (q0Q : ℝ)) := h3
        _ = ((cDelta : ℝ) * uMaxR) * m ^ (q0Q : ℝ) * t ^ 2 := by ring
    have hcomb : uppR / 2 * (1 - (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 2) * m ^ (q0Q : ℝ) * t ^ 2 +
        2 * (A : ℝ) * upR * (1 + (ηMaxQ : ℝ)) ^ ((q0Q : ℝ) - 1) * m ^ (q0Q : ℝ) * t ^ 2 -
        (cDelta : ℝ) * uMaxR * m ^ (q0Q : ℝ) * t ^ 2 =
        marginR * m ^ (q0Q : ℝ) * t ^ 2 := by
      dsimp [marginR]; ring
    rw [hobj_eq, ← hcomb]
    linarith only [hmid_sub_avg', h2', h3']
  refine bellmanDualCert_of_dualVec7R dvR he0A_nn le_rfl he1A_nn le_rfl
    (fun u v hu0 huv hv1 =>
      rToOneOriginDual_feasible hρ0 hρ_le hρHi1 ht_pos.le hcDelta_pos hquad_t hu0 huv hv1) ?_
  have hm_q0_pos : 0 < m ^ (q0Q : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmargin_sign ⊢
    have hprod := mul_nonneg (mul_nonneg hmargin_sign hm_q0_pos.le) ht_sq_pos.le
    dsimp [m, marginR, uppR] at hmargin_ge hprod; linarith only [hmargin_ge, hprod]
  · simp only [↓reduceIte] at hmargin_sign ⊢
    have hprod := mul_pos (mul_pos hmargin_sign hm_q0_pos) ht_sq_pos
    dsimp [m, marginR, uppR] at hmargin_ge hprod; linarith only [hmargin_ge, hprod]

private lemma smallOriginRToOneSubV2_of_subBox
    (B : MidRhoBasis) (rBox rSubBox c₁Box cScanBox : RatInterval)
    (rCut ρHi A cDelta : ℚ) (bPow1m bPow1p : Ball48) (strict : Bool)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (hpow : B.powers = p0 :: prest)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hq_bds : 0 < dyadicToRat p0 ∧ dyadicToRat p0 < 1)
    (hpre_bds : ∀ p ∈ prest, dyadicToRat p0 ≤ dyadicToRat p)
    (hc1_bdsQ : 0 ≤ (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ∧
      (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ) ≤ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧
      0 < (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) ∧ (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ) < 1)
    (hr_bdsQ : 0 < rCut ∧ rCut < 1 ∧ 0 ≤ ρHi ∧ ρHi < 1 ∧ 0 ≤ A ∧ 0 < cDelta)
    (he0A_bd : (cDelta / 2) * ((1 - rCut) / (1 + rCut)) * ((1 - rCut) / (1 + rCut)) +
      A * ((1 - rCut) / (1 + rCut)) ≤ 1 / 2)
    (hquad_bd : (A + (cDelta / 2) * ((1 - rCut) / (1 + rCut))) *
      (A + (cDelta / 2) * ((1 - rCut) / (1 + rCut))) ≤ 4 * ((1 - ρHi * ρHi) / 8) * cDelta)
    (hcScan_eq : cScanBox = ratIntervalOfQ (rCut * ((c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)))
      ((c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)))
    (hcScan_ok : cScanBox.toBall.ok = true)
    (hbPow1m_c : bPow1m.contains ((1 - (((1 - rCut) / (1 + rCut) : ℚ) : ℝ)) ^ ((dyadicToRat p0 : ℝ) - 2)))
    (hbPow1p_c : bPow1p.contains ((1 + (((1 - rCut) / (1 + rCut) : ℚ) : ℝ)) ^ ((dyadicToRat p0 : ℝ) - 1)))
    (hsub : smallOriginRToOneSubV2Box_ok B rSubBox cScanBox A cDelta bPow1m bPow1p strict = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_sub : rSubBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginRToOneSubV2Box_ok at hsub
  dsimp only at hsub
  obtain ⟨hcond2, hok2⟩ := bool_if_not_false hsub
  have hρHi1 : (ρHi : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.2.2.1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], le_trans hρ_le hρHi1.le⟩
  have hc1 := (Bool.and_eq_true _ _).mp hcond2
  have hbTh_ok : (B.thetaBall rSubBox).all (·.ok) = true := (Bool.and_eq_true _ _).mp hc1.1 |>.2
  have hrSubBox_ok : rSubBox.toBall.ok = true := hc1.2
  have hTh : List.Forall₂ Ball48.contains (B.thetaBall rSubBox) (B.thetaAt ρ) :=
    thetaEnclosure_sound B rSubBox hρ_sub hband hbTh_ok
  cases hbTh_list : B.thetaBall rSubBox with
  | nil => simp [hbTh_list] at hok2
  | cons bth0 bthRest =>
    simp only [hbTh_list, hpow] at hok2
    have hp_and := (Bool.and_eq_true _ _).mp hok2
    have hup_nn_chk := hp_and.1
    have hmarg_chk := hp_and.2
    have hTh' : List.Forall₂ Ball48.contains (bth0 :: bthRest) (B.thetaAt ρ) := by
      rwa [← hbTh_list]
    cases hthAt : B.thetaAt ρ with
    | nil =>
      rw [hthAt] at hTh'
      exact False.elim (by cases hTh')
    | cons th0 thRest =>
      rw [hthAt] at hTh'
      cases hTh' with
      | cons hth0 hthRest =>
        obtain ⟨hbUpp_ok, hbUp_ok, hbU_ok⟩ := smallOriginRToOneSubV2_extract_ok A cDelta hmarg_chk
        have hbt2_ok : (bEvalUT2 B.powers B.mMax (B.thetaBall rSubBox) (bHRho rSubBox.toBall)).ok = true := by
          rw [hbTh_list, hpow]
          have h := hbU_ok
          unfold bUScaledOfT2Iv bURemOverQRefOfT2Iv at h
          exact (bMul_ok_imp (bAdd_ok_imp (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).2).1).2).2).1
        have hbH_ok : (bHRho rSubBox.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok
        have hH := bHRho_sound (rSubBox.toBall_sound hρ_sub hrSubBox_ok) hρ_abs hbH_ok
        have ht2_raw := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
        have ht2 : (bEvalUT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bHRho rSubBox.toBall)).contains
            (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ)) := by
          rw [← hpow, ← hbTh_list, ← hthAt]; exact ht2_raw
        have hupp_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
            min 0 (ballLoR (bEvalU''FactoredOfT2Iv (p0 :: prest) B.mMax (bth0 :: bthRest)
              (bEvalUT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bHRho rSubBox.toBall)) cScanBox)) ≤
              evalU''Factored (dyadicToRat p0 :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) x := by
          intro x hx hx_nn hx_le1
          have hfac := bEvalU''FactoredOfT2Iv_sound p0 prest B.mMax hth0 hthRest ht2
            hx hx_nn hx_le1 hcScan_ok hbUpp_ok
          exact le_trans (min_le_right _ _) (ballLoR_le_and_le_ballHiR hfac).1
        have hup_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
            ballLoR (bEvalU'ScaledOfT2Iv (p0 :: prest) B.mMax (bth0 :: bthRest)
              (bEvalUT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bHRho rSubBox.toBall)) cScanBox) ≤
              evalU'Scaled (dyadicToRat p0) (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x := by
          intro x hx hx_nn hx_le1
          have hsc := bEvalU'ScaledOfT2Iv_sound p0 prest B.mMax hth0 hthRest ht2
            hx hx_nn hx_le1 hcScan_ok hbUp_ok
          exact (ballLoR_le_and_le_ballHiR hsc).1
        have hu_b : ∀ x : ℝ, cScanBox.mem x → 0 ≤ x → x ≤ 1 →
            uScaled (dyadicToRat p0) (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) x ≤
              ballHiR (bUScaledOfT2Iv (p0 :: prest) B.mMax (bth0 :: bthRest)
                (bEvalUT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bHRho rSubBox.toBall)) cScanBox) := by
          intro x hx hx_nn hx_le1
          have hsc := bUScaledOfT2Iv_sound p0 prest B.mMax hth0 hthRest ht2
            hx hx_nn hx_le1 hcScan_ok hbU_ok
          exact (ballLoR_le_and_le_ballHiR hsc).2
        exact smallOriginRToOneSubV2_of_boxes B rBox c₁Box cScanBox rCut ρHi A cDelta
          _ _ _ bPow1m bPow1p strict p0 prest hpow hconc_ok hq hq_bds hpre_bds hc1_bdsQ
          hr_bdsQ he0A_bd hquad_bd hcScan_eq hbPow1m_c hbPow1p_c hbUpp_ok hbUp_ok hbU_ok
          hup_nn_chk hmarg_chk hthAt hband hρ_mem hρ0 hρ_le hc₁_mem hc₁_pos hc₀_ge hcc
          hupp_b hup_b hu_b

set_option maxRecDepth 16384 in
private lemma smallOriginRToOneSubSymm_of_subBox
    (B : MidRhoBasis) (rBox rSubBox c₁SubBox : RatInterval)
    (rCut ρHi A cDelta : ℚ) (strict : Bool)
    (p0 : Nat × Nat) (prest : List (Nat × Nat)) (hpow : B.powers = p0 :: prest)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hq_bds : 0 < dyadicToRat p0 ∧ dyadicToRat p0 < 1)
    (hpre_bds : ∀ p ∈ prest, dyadicToRat p0 ≤ dyadicToRat p)
    (hc1Sub_bdsQ : 0 < (c₁SubBox.loN : ℚ) / (c₁SubBox.loD : ℚ) ∧
      (c₁SubBox.loN : ℚ) / (c₁SubBox.loD : ℚ) ≤ (c₁SubBox.hiN : ℚ) / (c₁SubBox.hiD : ℚ) ∧
      (c₁SubBox.hiN : ℚ) / (c₁SubBox.hiD : ℚ) < 1)
    (hr_bdsQ : 0 < rCut ∧ rCut < 1 ∧ 0 ≤ ρHi ∧ ρHi < 1 ∧ 0 ≤ A ∧ 0 < cDelta)
    (he0A_bd : (cDelta / 2) * ((1 - rCut) / (1 + rCut)) * ((1 - rCut) / (1 + rCut)) +
      A * ((1 - rCut) / (1 + rCut)) ≤ 1 / 2)
    (hquad_bd : (A + (cDelta / 2) * ((1 - rCut) / (1 + rCut))) *
      (A + (cDelta / 2) * ((1 - rCut) / (1 + rCut))) ≤ 4 * ((1 - ρHi * ρHi) / 8) * cDelta)
    (hrSub_dens : rSubBox.loD ≠ 0 ∧ rSubBox.hiD ≠ 0)
    (hbTh_ok : (B.thetaBall rSubBox).all (·.ok) = true)
    (hrSub_ok : rSubBox.toBall.ok = true)
    (hbTh_ne : B.thetaBall rSubBox ≠ [])
    (hcell : smallOriginRToOneSubSymmCell_ok B p0 (B.thetaBall rSubBox)
      (bEvalUT2 B.powers B.mMax (B.thetaBall rSubBox) (bHRho rSubBox.toBall))
      c₁SubBox rCut A cDelta (((1 - rCut) / (1 + rCut)) * ((1 - rCut) / (1 + rCut))) strict = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ_sub : rSubBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁SubBox.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginRToOneSubSymmCell_ok at hcell
  dsimp only at hcell
  obtain ⟨hcond_c, hok_c⟩ := bool_if_not_false hcell
  set q0Q := dyadicToRat p0
  set ca'Q := (c₁SubBox.loN : ℚ) / (c₁SubBox.loD : ℚ)
  set cb'Q := (c₁SubBox.hiN : ℚ) / (c₁SubBox.hiD : ℚ)
  set ηMaxQ := (1 - rCut) / (1 + rCut)
  set mBox := ratIntervalOfQ (((1 + rCut) / 2) * ca'Q) cb'Q
  set cScanSub := ratIntervalOfQ (rCut * ca'Q) cb'Q
  have hc_p3 := (Bool.and_eq_true _ _).mp hcond_c
  have hc_p2 := (Bool.and_eq_true _ _).mp hc_p3.1
  have hmBox_ok : mBox.toBall.ok = true := hc_p2.2
  have hcScan_ok : cScanSub.toBall.ok = true := hc_p3.2
  have hq0_pos : (0 : ℝ) < (q0Q : ℝ) := by exact_mod_cast hq_bds.1
  have hq_rest_pos : ∀ q ∈ prest.map dyadicToRat, (0 : ℝ) < (q : ℝ) := by
    intro q hqm; rw [List.mem_map] at hqm
    rcases hqm with ⟨p, hp, rfl⟩
    exact lt_of_lt_of_le hq0_pos (by exact_mod_cast hpre_bds p hp)
  have hca'_pos : (0 : ℝ) < (ca'Q : ℝ) := by exact_mod_cast hc1Sub_bdsQ.1
  have hcb'_lt1 : (cb'Q : ℝ) < 1 := by exact_mod_cast hc1Sub_bdsQ.2.2
  have hrCut_pos : (0 : ℝ) < (rCut : ℝ) := by exact_mod_cast hr_bdsQ.1
  have hrCut_lt1 : (rCut : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.1
  have hρHi1 : (ρHi : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.2.2.1
  have hA_nn : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hr_bdsQ.2.2.2.2.1
  have hcDelta_pos : (0 : ℝ) < (cDelta : ℝ) := by exact_mod_cast hr_bdsQ.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1.le
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  set bTh := B.thetaBall rSubBox
  have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ) :=
    thetaEnclosure_sound B rSubBox hρ_sub hband hbTh_ok
  dsimp only [bTh] at hok_c
  cases hbTh_list : B.thetaBall rSubBox with
  | nil => exact absurd hbTh_list hbTh_ne
  | cons bth0 bthRest =>
    simp only [hbTh_list, hpow] at hok_c
    have hTh' : List.Forall₂ Ball48.contains (bth0 :: bthRest) (B.thetaAt ρ) := by
      rwa [← hbTh_list]
    cases hthAt : B.thetaAt ρ with
    | nil => rw [hthAt] at hTh'; exact False.elim (by cases hTh')
    | cons th0 thRest =>
      rw [hthAt] at hTh'
      cases hTh' with
      | cons hth0 hthRest =>
        have hmarg_ok := bIfStrict_ok_imp hok_c
        have hs_marg := bSub_ok_imp hmarg_ok
        have ha_marg := bAdd_ok_imp hs_marg.1
        have ha_t2 := bAdd_ok_imp ha_marg.1
        have hd_upp := bDiv_ok_imp ha_t2.1
        have hm_u4 := bMul_ok_imp ha_t2.2
        have hd_u4 := bDiv_ok_imp hm_u4.1
        have hm_u4e := bMul_ok_imp hd_u4.1
        have hm_A := bMul_ok_imp ha_marg.2
        have ha_t1 := bAdd_ok_imp hm_A.2
        have hm_2up := bMul_ok_imp ha_t1.1
        have hm_u3 := bMul_ok_imp ha_t1.2
        have hd_u3 := bDiv_ok_imp hm_u3.1
        have hm_u3e := bMul_ok_imp hd_u3.1
        have hm_cD := bMul_ok_imp hs_marg.2
        have hbt2_ok : (bEvalUT2 B.powers B.mMax bTh (bHRho rSubBox.toBall)).ok = true := by
          dsimp only [bTh]; rw [hbTh_list, hpow]
          unfold bUScaledOfT2 bURemOverQRefOfT2 at hm_cD
          exact (bMul_ok_imp (bAdd_ok_imp (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hm_cD.2).2).1).2).2).1
        have hbH_ok : (bHRho rSubBox.toBall).ok = true := bEvalUT2_bH_ok hbt2_ok
        have hH := bHRho_sound (rSubBox.toBall_sound hρ_sub hrSub_ok) hρ_abs hbH_ok
        have ht2_raw := bEvalUT2_sound B.powers B.mMax hTh hH hbt2_ok
        have ht2 : (bEvalUT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bHRho rSubBox.toBall)).contains
            (evalUT2 ((p0 :: prest).map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ)) := by
          rw [← hpow, ← hbTh_list, ← hthAt]; exact ht2_raw
        have hc₁_bdsR := ratInterval_cast_bounds c₁SubBox hc₁_mem
        have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (mul_pos hrCut_pos hc₁_pos) hc₀_ge
        have hc₁_lt1 : c₁ < 1 := lt_of_le_of_lt hc₁_bdsR.2 hcb'_lt1
        set m : ℝ := (c₀ + c₁) / 2
        set d : ℝ := (c₁ - c₀) / 2
        set t : ℝ := d / m
        have hm_pos : 0 < m := by dsimp [m]; linarith
        have hm_lt1 : m < 1 := by dsimp [m]; linarith
        have hd_pos : 0 < d := by dsimp [d]; linarith
        have ht_pos : 0 < t := div_pos hd_pos hm_pos
        have hηMax_eq : (ηMaxQ : ℝ) = (1 - (rCut : ℝ)) / (1 + (rCut : ℝ)) := by
          dsimp [ηMaxQ]; push_cast; rfl
        have hηMax_pos : 0 < (ηMaxQ : ℝ) := by
          rw [hηMax_eq]; exact div_pos (by linarith [hrCut_lt1]) (by linarith [hrCut_pos])
        have hηMax_lt1 : (ηMaxQ : ℝ) < 1 := by
          rw [hηMax_eq, div_lt_one (by linarith [hrCut_pos])]; linarith [hrCut_pos]
        have ht_le : t ≤ (ηMaxQ : ℝ) := by
          rw [hηMax_eq]; dsimp [t, d, m]
          have h1 : (c₁ - c₀) / 2 / ((c₀ + c₁) / 2) = (c₁ - c₀) / (c₀ + c₁) :=
            div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) (c₁ - c₀) (c₀ + c₁)
          rw [h1, div_le_div_iff₀ (by linarith) (by linarith)]
          have hlin : (1 - (rCut : ℝ)) * (c₀ + c₁) - (c₁ - c₀) * (1 + (rCut : ℝ)) =
              2 * (c₀ - (rCut : ℝ) * c₁) := by ring
          linarith [hc₀_ge, hlin]
        have hm_mem : mBox.mem m := by
          apply ratIntervalOfQ_mem
          · have h1 : (((1 + rCut) / 2 * ca'Q : ℚ) : ℝ) ≤ ((1 + (rCut : ℝ)) / 2) * c₁ := by
              dsimp [ca'Q]; push_cast; push_cast at hc₁_bdsR
              exact mul_le_mul_of_nonneg_left hc₁_bdsR.1 (by linarith)
            have h2 : ((1 + (rCut : ℝ)) / 2) * c₁ ≤ m := by dsimp [m]; linarith [hc₀_ge]
            exact le_trans h1 h2
          · dsimp [cb'Q]; push_cast; push_cast at hc₁_bdsR
            exact le_trans (by dsimp [m]; linarith) hc₁_bdsR.2
        have hcScan_sub : ∀ x : ℝ, c₀ ≤ x → x ≤ c₁ → cScanSub.mem x := by
          intro x hx0 hx1
          apply ratIntervalOfQ_mem
          · dsimp [ca'Q]; push_cast; push_cast at hc₁_bdsR
            have h1 := mul_le_mul_of_nonneg_left hc₁_bdsR.1 hrCut_pos.le
            linarith
          · dsimp [cb'Q]; push_cast; push_cast at hc₁_bdsR; exact le_trans hx1 hc₁_bdsR.2
        have hbm_c : (bClamp01 mBox.toBall).contains m :=
          bClamp01_sound (mBox.toBall_sound hm_mem hmBox_ok) hm_pos.le hm_lt1.le
        have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
        have hm_add : m + d = c₁ := by dsimp [m, d]; ring
        have hmd_pos : 0 < m - d := by rw [hm_sub]; exact hc₀_pos
        obtain ⟨ξ₃, hξ₃_in, hsymm1⟩ := evalUBasis_symm_diff1_eq_deriv3 B hmd_pos hd_pos
        obtain ⟨ξ₄, hξ₄_in, hsymm2⟩ := evalUBasis_symm_diff2_eq_deriv4 B hmd_pos hd_pos
        have hξ₃_c : cScanSub.mem ξ₃ := hcScan_sub ξ₃ (by linarith [hm_sub, hξ₃_in.1]) (by linarith [hm_add, hξ₃_in.2])
        have hξ₄_c : cScanSub.mem ξ₄ := hcScan_sub ξ₄ (by linarith [hm_sub, hξ₄_in.1]) (by linarith [hm_add, hξ₄_in.2])
        have hξ₃_pos : 0 < ξ₃ := lt_trans hc₀_pos (by linarith [hm_sub, hξ₃_in.1])
        have hξ₄_pos : 0 < ξ₄ := lt_trans hc₀_pos (by linarith [hm_sub, hξ₄_in.1])
        have hξ₃_le1 : ξ₃ ≤ 1 := le_trans (by linarith [hm_add, hξ₃_in.2]) hc₁_lt1.le
        have hξ₄_le1 : ξ₄ ≤ 1 := le_trans (by linarith [hm_add, hξ₄_in.2]) hc₁_lt1.le
        have hbc₃ := bClamp01_sound (cScanSub.toBall_sound hξ₃_c hcScan_ok) hξ₃_pos.le hξ₃_le1
        have hbc₄ := bClamp01_sound (cScanSub.toBall_sound hξ₄_c hcScan_ok) hξ₄_pos.le hξ₄_le1
        have hbUpp_c := bEvalU''FactoredOfT2_sound p0 prest B.mMax hth0 hthRest ht2 hbm_c hm_pos.le hd_upp.1
        have hbUp_c := bEvalU'ScaledOfT2_sound p0 prest B.mMax hth0 hthRest ht2 hbm_c hm_pos.le hm_2up.2
        have hbU_c := bUScaledOfT2_sound p0 prest B.mMax hth0 hthRest ht2 hbm_c hm_pos.le hm_cD.2
        have hbU3_raw : (bEvalU3OfT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bClamp01 cScanSub.toBall)).contains
            (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) := by
          simpa [MidRhoBasis.powersQ, hpow, hthAt] using
            bEvalU3OfT2_sound (p0 :: prest) B.mMax (List.Forall₂.cons hth0 hthRest) hbc₃ hξ₃_pos.le
              (bMinZero_ok_imp hm_u3.2)
        have hbU4_raw : (bEvalU4OfT2 (p0 :: prest) B.mMax (bth0 :: bthRest) (bClamp01 cScanSub.toBall)).contains
            (evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄) := by
          simpa [MidRhoBasis.powersQ, hpow, hthAt] using
            bEvalU4OfT2_sound (p0 :: prest) B.mMax (List.Forall₂.cons hth0 hthRest) hbc₄ hξ₄_pos.le
              (bMinZero_ok_imp hm_u4.2)
        have hbU3_c := bMinZero_sound hbU3_raw hm_u3.2
        have hbU4_c := bMinZero_sound hbU4_raw hm_u4.2
        have hbm4_c := bPowDyadicDiff_sound (4, 0) p0 hbm_c hm_pos.le hm_u4e.2
        have hbm1_c := bPowDyadicDiff_sound (1, 0) p0 hbm_c hm_pos.le hm_u3e.2
        have hdy4 : dyadicToReal (4, 0) - dyadicToReal p0 = 4 - (q0Q : ℝ) := by
          have h4 : dyadicToReal (4, 0) = (4 : ℝ) := by unfold dyadicToReal; norm_num
          rw [h4, dyadicToRat_cast]
        have hdy1 : dyadicToReal (1, 0) - dyadicToReal p0 = 1 - (q0Q : ℝ) := by
          have h1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
          rw [h1, dyadicToRat_cast]
        rw [hdy4] at hbm4_c
        rw [hdy1] at hbm1_c
        have hEtaSq_c : (bOfRatQ (ηMaxQ * ηMaxQ)).contains ((ηMaxQ : ℝ) ^ 2) := by
          have h := bOfRatQ_sound hm_u4e.1
          push_cast at h
          simpa [sq] using h
        have h24_c : (bOfRatQ 24).contains (24 : ℝ) := by simpa using bOfRatQ_sound hd_u4.2
        have h3_c : (bOfRatQ 3).contains (3 : ℝ) := by simpa using bOfRatQ_sound hd_u3.2
        have hbu4Corr_c : _ := bMul_sound
          (bDiv_sound (bMul_sound hEtaSq_c hbm4_c hd_u4.1) h24_c hm_u4.1).2
          hbU4_c ha_t2.2
        have hbu3Corr_c : _ := bMul_sound
          (bDiv_sound (bMul_sound hEtaSq_c hbm1_c hd_u3.1) h3_c hm_u3.1).2
          hbU3_c ha_t1.2
        have hMarginSymm_c := bSub_sound
          (bAdd_sound
            (bAdd_sound (bDiv_sound hbUpp_c b2_sound ha_t2.1).2 hbu4Corr_c ha_marg.1)
            (bMul_sound (bOfRatQ_sound hm_A.1)
              (bAdd_sound (bMul_sound b2_sound hbUp_c ha_t1.1) hbu3Corr_c hm_A.2) ha_marg.2)
            hs_marg.1)
          (bMul_sound (bOfRatQ_sound hm_cD.1) hbU_c hs_marg.2)
          hmarg_ok
        set u4CorrR : ℝ := (ηMaxQ : ℝ) ^ 2 * m ^ (4 - (q0Q : ℝ)) / 24 * min 0 (evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄)
        set u3CorrR : ℝ := (ηMaxQ : ℝ) ^ 2 * m ^ (1 - (q0Q : ℝ)) / 3 * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃)
        set uppM : ℝ := evalU''Factored (q0Q :: prest.map dyadicToRat) B.mMax (th0 :: thRest) (hRho ρ) m
        set upM : ℝ := evalU'Scaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) m
        set uM : ℝ := uScaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) m
        set marginSymmR : ℝ := (uppM / 2 + u4CorrR) + (A : ℝ) * (2 * upM + u3CorrR) - (cDelta : ℝ) * uM
        have hm_q0_pos : 0 < m ^ (q0Q : ℝ) := Real.rpow_pos_of_pos hm_pos _
        have htm_eq : m * t = d := by dsimp [t]; exact mul_div_cancel₀ _ hm_pos.ne'
        have hmid_sub_avg :
            (uppM / 2 + u4CorrR) * m ^ (q0Q : ℝ) * t ^ 2 ≤
              (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m := by
          have hu4_le : u4CorrR * m ^ (q0Q : ℝ) * t ^ 2 ≤
              (d ^ 4 / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ := by
            have ht_sq_le : t ^ 2 ≤ (ηMaxQ : ℝ) ^ 2 := by
              rw [sq, sq]; exact mul_le_mul ht_le ht_le ht_pos.le hηMax_pos.le
            have hmin4 : min 0 (evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄) ≤
                evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ := min_le_right _ _
            have hmin4_np : min 0 (evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄) ≤ 0 := min_le_left _ _
            have h1 : ((ηMaxQ : ℝ) ^ 2 * m ^ (4 - (q0Q : ℝ)) / 24) * min 0 (evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄) ≤
                (t ^ 2 * m ^ (4 - (q0Q : ℝ)) / 24) * min 0 (evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄) := by
              apply mul_le_mul_of_nonpos_right _ hmin4_np
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right ht_sq_le (Real.rpow_nonneg hm_pos.le _))
                (by norm_num)
            have h2 : (t ^ 2 * m ^ (4 - (q0Q : ℝ)) / 24) * min 0 (evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄) ≤
                (t ^ 2 * m ^ (4 - (q0Q : ℝ)) / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ :=
              mul_le_mul_of_nonneg_left hmin4 (div_nonneg (mul_nonneg (sq_nonneg t) (Real.rpow_nonneg hm_pos.le _)) (by norm_num))
            have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (mul_nonneg hm_q0_pos.le (sq_nonneg t))
            have hm4_eq : m ^ (4 - (q0Q : ℝ)) * m ^ (q0Q : ℝ) = m ^ (4 : ℕ) := by
              rw [← Real.rpow_add hm_pos, sub_add_cancel]
              simpa using Real.rpow_natCast m 4
            have h_rhs : (t ^ 2 * m ^ (4 - (q0Q : ℝ)) / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ *
                (m ^ (q0Q : ℝ) * t ^ 2) = (d ^ 4 / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ := by
              calc (t ^ 2 * m ^ (4 - (q0Q : ℝ)) / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ *
                    (m ^ (q0Q : ℝ) * t ^ 2)
                  = ((m ^ (4 - (q0Q : ℝ)) * m ^ (q0Q : ℝ)) * (t ^ 2 * t ^ 2) / 24) *
                      evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ := by ring
                _ = (m ^ (4 : ℕ) * t ^ 4 / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ := by
                    rw [hm4_eq]; ring
                _ = ((m * t) ^ 4 / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ := by rw [mul_pow]
                _ = (d ^ 4 / 24) * evalU4 B.powersQ B.mMax (B.thetaAt ρ) ξ₄ := by rw [htm_eq]
            dsimp [u4CorrR]
            linarith [h3, h_rhs]
          have hupp_eq : (uppM / 2) * m ^ (q0Q : ℝ) * t ^ 2 =
              (d ^ 2 / 2) * evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m := by
            have hfac := evalU''_eq_factored q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) hm_pos
            have hU''_eq : evalU'' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m =
                m ^ ((q0Q : ℝ) - 2) * uppM := by
              simpa [MidRhoBasis.powersQ, hpow, hthAt, uppM] using hfac
            have hm2 : m ^ (q0Q : ℝ) = m ^ (2 : ℕ) * m ^ ((q0Q : ℝ) - 2) := by
              rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm_pos]; ring_nf
            rw [hU''_eq, ← htm_eq, mul_pow]
            calc (uppM / 2) * m ^ (q0Q : ℝ) * t ^ 2
                = (uppM / 2) * (m ^ (2 : ℕ) * m ^ ((q0Q : ℝ) - 2)) * t ^ 2 := by rw [hm2]
              _ = ((m ^ (2 : ℕ) * t ^ 2) / 2) * (m ^ ((q0Q : ℝ) - 2) * uppM) := by ring
          rw [← hm_sub, ← hm_add]
          linarith [hsymm2, hu4_le, hupp_eq]
        have hU_diff : (2 * upM + u3CorrR) * m ^ (q0Q : ℝ) * t ≤
            evalUBasis B ρ c₁ - evalUBasis B ρ c₀ := by
          have hu3_le : u3CorrR * m ^ (q0Q : ℝ) * t ≤
              (d ^ 3 / 3) * evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃ := by
            have ht_sq_le : t ^ 2 ≤ (ηMaxQ : ℝ) ^ 2 := by
              rw [sq, sq]; exact mul_le_mul ht_le ht_le ht_pos.le hηMax_pos.le
            have hmin3 : min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) ≤
                evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃ := min_le_right _ _
            have hmin3_np : min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) ≤ 0 := min_le_left _ _
            have h1 : ((ηMaxQ : ℝ) ^ 2 * m ^ (1 - (q0Q : ℝ)) / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) ≤
                (t ^ 2 * m ^ (1 - (q0Q : ℝ)) / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) := by
              apply mul_le_mul_of_nonpos_right _ hmin3_np
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right ht_sq_le (Real.rpow_nonneg hm_pos.le _))
                (by norm_num)
            have h1_mul := mul_le_mul_of_nonneg_right h1 (mul_nonneg hm_q0_pos.le ht_pos.le)
            have hm1_eq : m ^ (1 - (q0Q : ℝ)) * m ^ (q0Q : ℝ) = m := by
              rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
            have hm3_le_m : m ^ 3 ≤ m := by
              have h1 : m * m ≤ 1 * 1 := mul_le_mul hm_lt1.le hm_lt1.le hm_pos.le zero_le_one
              calc m ^ 3 = m * (m * m) := by ring
                _ ≤ m * (1 * 1) := mul_le_mul_of_nonneg_left h1 hm_pos.le
                _ = m := by ring
            have hd3_le : d ^ 3 / 3 ≤ m * t ^ 3 / 3 := by
              rw [← htm_eq, mul_pow]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hm3_le_m (pow_nonneg ht_pos.le 3)) (by norm_num)
            have h2 : (m * t ^ 3 / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) ≤
                (d ^ 3 / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) :=
              mul_le_mul_of_nonpos_right hd3_le hmin3_np
            have h3 : (d ^ 3 / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) ≤
                (d ^ 3 / 3) * evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃ :=
              mul_le_mul_of_nonneg_left hmin3 (div_nonneg (pow_nonneg hd_pos.le 3) (by norm_num))
            have h_lhs_eq : (t ^ 2 * m ^ (1 - (q0Q : ℝ)) / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) *
                (m ^ (q0Q : ℝ) * t) = (m * t ^ 3 / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) := by
              calc (t ^ 2 * m ^ (1 - (q0Q : ℝ)) / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) *
                    (m ^ (q0Q : ℝ) * t)
                  = ((m ^ (1 - (q0Q : ℝ)) * m ^ (q0Q : ℝ)) * (t ^ 2 * t) / 3) *
                      min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) := by ring
                _ = (m * t ^ 3 / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) := by
                    rw [hm1_eq]; ring
            calc u3CorrR * m ^ (q0Q : ℝ) * t
                = ((ηMaxQ : ℝ) ^ 2 * m ^ (1 - (q0Q : ℝ)) / 3) *
                    min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) * (m ^ (q0Q : ℝ) * t) := by
                  dsimp [u3CorrR]; ring
              _ ≤ (t ^ 2 * m ^ (1 - (q0Q : ℝ)) / 3) *
                    min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) * (m ^ (q0Q : ℝ) * t) := h1_mul
              _ = (m * t ^ 3 / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) := h_lhs_eq
              _ ≤ (d ^ 3 / 3) * min 0 (evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃) := h2
              _ ≤ (d ^ 3 / 3) * evalU3 B.powersQ B.mMax (B.thetaAt ρ) ξ₃ := h3
          have hup_eq : (2 * upM) * m ^ (q0Q : ℝ) * t =
              2 * d * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m := by
            have hsc := evalU'_eq_rpow_mul_scaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ) hm_pos
            have hU'_eq : m ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m = upM := by
              simpa [MidRhoBasis.powersQ, hpow, hthAt, upM] using hsc
            have hm1 : m ^ (1 - (q0Q : ℝ)) * m ^ (q0Q : ℝ) = m := by
              rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
            rw [← hU'_eq, ← htm_eq]
            calc (2 * (m ^ (1 - (q0Q : ℝ)) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m)) * m ^ (q0Q : ℝ) * t
                = 2 * ((m ^ (1 - (q0Q : ℝ)) * m ^ (q0Q : ℝ)) * t) *
                    evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m := by ring
              _ = 2 * (m * t) * evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) m := by rw [hm1]
          rw [← hm_sub, ← hm_add]
          linarith only [hsymm1, hu3_le, hup_eq]
        have havg_ub : (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 ≤ uM * m ^ (q0Q : ℝ) := by
          have hconc := (concav512_strictConcaveOn_Icc B rBox hconc_ok hq hband hρ_mem hρ_abs).concaveOn
          have hc0_mem01 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₀_pos.le, le_trans hcc.le hc₁_lt1.le⟩
          have hc1_mem01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₁_pos.le, hc₁_lt1.le⟩
          have hmid_le : (evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 ≤ evalUBasis B ρ m := by
            have h := hconc.2 hc0_mem01 hc1_mem01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            have hm_half : (1 / 2 : ℝ) • c₀ + (1 / 2 : ℝ) • c₁ = m := by dsimp [m]; simp; ring
            rw [hm_half] at h; simp at h; linarith only [h]
          have hU_m_eq : evalUBasis B ρ m = uM * m ^ (q0Q : ℝ) := by
            rw [mul_comm uM]
            simpa [evalUBasis, MidRhoBasis.powersQ, hpow, hthAt, uM] using
              evalU_eq_rpow_mul_uScaled q0Q (prest.map dyadicToRat) B.mMax th0 thRest (hRho ρ)
                hq0_pos hq_rest_pos hm_pos.le
          linarith only [hmid_le, hU_m_eq]
        set dvR := rToOneOriginDual (A : ℝ) (cDelta : ℝ) t
        have he0A_nn : 0 ≤ dvR.e0A := by
          dsimp [dvR, rToOneOriginDual]
          have hR : (((cDelta / 2) * ηMaxQ * ηMaxQ + A * ηMaxQ : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
            exact_mod_cast he0A_bd
          push_cast at hR
          have ht_sq : t ^ 2 ≤ (ηMaxQ : ℝ) * (ηMaxQ : ℝ) := by
            rw [sq]; exact mul_le_mul ht_le ht_le ht_pos.le hηMax_pos.le
          have hc1_le : ((cDelta : ℝ) / 2) * t ^ 2 ≤ ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ) * (ηMaxQ : ℝ) := by
            have h := mul_le_mul_of_nonneg_left ht_sq (by linarith : 0 ≤ (cDelta : ℝ) / 2)
            linarith
          have hc2_le : (A : ℝ) * t ≤ (A : ℝ) * (ηMaxQ : ℝ) := mul_le_mul_of_nonneg_left ht_le hA_nn
          linarith
        have he1A_nn : 0 ≤ dvR.e1A := by
          dsimp [dvR, rToOneOriginDual] at he0A_nn ⊢
          linarith [mul_nonneg hA_nn ht_pos.le]
        have hquad_t : ((A : ℝ) + ((cDelta : ℝ) / 2) * t) ^ 2 ≤ 4 * ((1 - (ρHi : ℝ) ^ 2) / 8) * (cDelta : ℝ) := by
          have hR : (((A + (cDelta / 2) * ηMaxQ) * (A + (cDelta / 2) * ηMaxQ) : ℚ) : ℝ) ≤
              ((4 * ((1 - ρHi * ρHi) / 8) * cDelta : ℚ) : ℝ) := by
            exact_mod_cast hquad_bd
          push_cast at hR
          have hle : (A : ℝ) + ((cDelta : ℝ) / 2) * t ≤ (A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left ht_le (by linarith : 0 ≤ (cDelta : ℝ) / 2)
            linarith
          have hsq : ((A : ℝ) + ((cDelta : ℝ) / 2) * t) ^ 2 ≤
              ((A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ)) * ((A : ℝ) + ((cDelta : ℝ) / 2) * (ηMaxQ : ℝ)) := by
            have hnn : 0 ≤ (A : ℝ) + ((cDelta : ℝ) / 2) * t := by positivity
            rw [sq]; exact mul_le_mul hle hle hnn (by positivity)
          linarith
        have hobj_eq : dualObjR (evalUBasis B ρ) dvR c₀ c₁ - evalUBasis B ρ m =
            ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2 - evalUBasis B ρ m) +
              ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) -
              ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2) := by
          unfold dualObjR; dsimp [dvR, rToOneOriginDual]; ring
        have hmargin_ge :
            marginSymmR * m ^ (q0Q : ℝ) * t ^ 2 ≤
              dualObjR (evalUBasis B ρ) dvR c₀ c₁ - evalUBasis B ρ m := by
          have hAt : 0 ≤ (A : ℝ) * t := mul_nonneg hA_nn ht_pos.le
          have hcdt : 0 ≤ (cDelta : ℝ) * t ^ 2 := mul_nonneg hcDelta_pos.le (sq_nonneg t)
          have h2 := mul_le_mul_of_nonneg_left hU_diff hAt
          have h3 := mul_le_mul_of_nonneg_left havg_ub hcdt
          have h2' : ((A : ℝ) * (2 * upM + u3CorrR)) * m ^ (q0Q : ℝ) * t ^ 2 ≤
              ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) := by
            calc ((A : ℝ) * (2 * upM + u3CorrR)) * m ^ (q0Q : ℝ) * t ^ 2
                = ((A : ℝ) * t) * ((2 * upM + u3CorrR) * m ^ (q0Q : ℝ) * t) := by ring
              _ ≤ ((A : ℝ) * t) * (evalUBasis B ρ c₁ - evalUBasis B ρ c₀) := h2
          have h3' : ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2) ≤
              ((cDelta : ℝ) * uM) * m ^ (q0Q : ℝ) * t ^ 2 := by
            calc ((cDelta : ℝ) * t ^ 2) * ((evalUBasis B ρ c₀ + evalUBasis B ρ c₁) / 2)
                ≤ ((cDelta : ℝ) * t ^ 2) * (uM * m ^ (q0Q : ℝ)) := h3
              _ = ((cDelta : ℝ) * uM) * m ^ (q0Q : ℝ) * t ^ 2 := by ring
          have hcomb : (uppM / 2 + u4CorrR) * m ^ (q0Q : ℝ) * t ^ 2 +
              ((A : ℝ) * (2 * upM + u3CorrR)) * m ^ (q0Q : ℝ) * t ^ 2 -
              ((cDelta : ℝ) * uM) * m ^ (q0Q : ℝ) * t ^ 2 =
              marginSymmR * m ^ (q0Q : ℝ) * t ^ 2 := by
            dsimp [marginSymmR]; ring
          rw [hobj_eq, ← hcomb]
          linarith [hmid_sub_avg, h2', h3']
        refine bellmanDualCert_of_dualVec7R dvR he0A_nn le_rfl he1A_nn le_rfl
          (fun u v hu0 huv hv1 =>
            rToOneOriginDual_feasible hρ0 hρ_le hρHi1 ht_pos.le hcDelta_pos hquad_t hu0 huv hv1) ?_
        have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte] at hok_c ⊢
          have hm_nn : 0 ≤ marginSymmR := bIsNonneg_sound hok_c hMarginSymm_c
          have hprod := mul_nonneg (mul_nonneg hm_nn hm_q0_pos.le) ht_sq_pos.le
          dsimp [m] at hmargin_ge hprod; linarith
        · simp only [↓reduceIte] at hok_c ⊢
          have hm_pos' : 0 < marginSymmR := bIsPos_sound hok_c hMarginSymm_c
          have hprod := mul_pos (mul_pos hm_pos' hm_q0_pos) ht_sq_pos
          dsimp [m] at hmargin_ge hprod; linarith

/-- Soundness of `smallOriginRToOneSubV2_ok`: certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict`
    across `ρ ∈ rBox` (`0 ≤ ρ ≤ ρHi`), `c₁ ∈ c₁Box` (`0 < c₁`), and `(rCut : ℝ) * c₁ ≤ c₀ < c₁`. -/
theorem smallOriginRToOneSubV2_sound
    (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta : ℚ) (strict : Bool)
    (nRSplit : Nat := 32) (useSymmTaylor : Bool := false) (nCSplit : Nat := 1)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : smallOriginRToOneSubV2_ok B rBox c₁Box rCut ρHi A cDelta strict nRSplit useSymmTaylor nCSplit = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold smallOriginRToOneSubV2_ok at hok
  cases hpow : B.powers with
  | nil => simp [hpow] at hok
  | cons p0 prest =>
    simp only [hpow] at hok
    obtain ⟨hhdr, hok1⟩ := bool_if_not_false hok
    set rLo := (rBox.loN : ℚ) / (rBox.loD : ℚ)
    set rHi := (rBox.hiN : ℚ) / (rBox.hiD : ℚ)
    set c₁a := (c₁Box.loN : ℚ) / (c₁Box.loD : ℚ)
    set c₁b := (c₁Box.hiN : ℚ) / (c₁Box.hiD : ℚ)
    have hd11 := (Bool.and_eq_true _ _).mp hhdr
    have hd10 := (Bool.and_eq_true _ _).mp hd11.1
    have hd9 := (Bool.and_eq_true _ _).mp hd10.1
    have hd8 := (Bool.and_eq_true _ _).mp hd9.1
    have hd7 := (Bool.and_eq_true _ _).mp hd8.1
    have hd6 := (Bool.and_eq_true _ _).mp hd7.1
    have hd5 := (Bool.and_eq_true _ _).mp hd6.1
    have hrSplit_bds := of_decide_eq_true hd5.2
    have hq_bds := of_decide_eq_true hd6.2
    have hpre_bds := List.all_eq_true.mp hd7.2
    have hc1_bdsQ := of_decide_eq_true hd8.2
    have hr_bdsQ := of_decide_eq_true hd9.2
    have he0A_bd := of_decide_eq_true hd10.2
    have hquad_bd := of_decide_eq_true hd11.2
    have hρ_bds := ratInterval_cast_bounds rBox hρ_mem
    have hρ_lo : (rLo : ℝ) ≤ ρ := by dsimp [rLo]; push_cast at hρ_bds ⊢; exact hρ_bds.1
    have hρ_hi : ρ ≤ (rHi : ℝ) := by dsimp [rHi]; push_cast at hρ_bds ⊢; exact hρ_bds.2
    obtain ⟨k, hk_mem, hρ_sub⟩ :=
      subRatInterval_covers hrSplit_bds.1 hrSplit_bds.2 hρ_lo hρ_hi
    cases useSymmTaylor
    · simp only [Bool.not_false, ↓reduceIte] at hok1
      have hp5 := (Bool.and_eq_true _ _).mp hok1
      have hp4 := (Bool.and_eq_true _ _).mp hp5.1
      have hp3 := (Bool.and_eq_true _ _).mp hp4.1
      have hp2 := (Bool.and_eq_true _ _).mp hp3.1
      have hp1 := (Bool.and_eq_true _ _).mp hp2.1
      have hsub_k := List.all_eq_true.mp hp5.2 k hk_mem
      have hrCut_pos' : (0 : ℝ) < (rCut : ℝ) := by exact_mod_cast hr_bdsQ.1
      have h1m_nn : 0 ≤ 1 - (((1 - rCut) / (1 + rCut) : ℚ) : ℝ) := by
        push_cast
        have h1 : (1 - (rCut : ℝ)) / (1 + (rCut : ℝ)) < 1 := by
          rw [div_lt_one (by linarith only [hrCut_pos'])]
          linarith only [hrCut_pos']
        linarith only [h1]
      have h1p_nn : 0 ≤ 1 + (((1 - rCut) / (1 + rCut) : ℚ) : ℝ) := by
        push_cast
        have hrCut_lt1' : (rCut : ℝ) < 1 := by exact_mod_cast hr_bdsQ.2.1
        have h1 : 0 < (1 - (rCut : ℝ)) / (1 + (rCut : ℝ)) :=
          div_pos (by linarith only [hrCut_lt1']) (by linarith only [hrCut_pos'])
        linarith only [h1]
      have hdy2 : dyadicToReal (2, 0) = (2 : ℝ) := by unfold dyadicToReal; norm_num
      have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
      have hdy0 : dyadicToReal p0 = (dyadicToRat p0 : ℝ) := (dyadicToRat_cast p0).symm
      have hb1m_c : (bOfRatQ (1 - (1 - rCut) / (1 + rCut))).contains
          (1 - (((1 - rCut) / (1 + rCut) : ℚ) : ℝ)) := by
        simpa using bOfRatQ_sound hp1.1
      have hb1p_c : (bOfRatQ (1 + (1 - rCut) / (1 + rCut))).contains
          (1 + (((1 - rCut) / (1 + rCut) : ℚ) : ℝ)) := by
        simpa using bOfRatQ_sound hp1.2
      have hbPow1m_c := bPowDyadicDiff_sound p0 (2, 0) hb1m_c h1m_nn hp3.2
      have hbPow1p_c := bPowDyadicDiff_sound p0 (1, 0) hb1p_c h1p_nn hp4.2
      rw [hdy0, hdy2] at hbPow1m_c
      rw [hdy0, hdy1] at hbPow1p_c
      exact smallOriginRToOneSubV2_of_subBox B rBox (subRatInterval rLo rHi nRSplit k) c₁Box
        (ratIntervalOfQ (rCut * c₁a) c₁b)
        rCut ρHi A cDelta
        (bPowDyadicDiff (bOfRatQ (1 - (1 - rCut) / (1 + rCut))) p0 (2, 0))
        (bPowDyadicDiff (bOfRatQ (1 + (1 - rCut) / (1 + rCut))) p0 (1, 0))
        strict p0 prest hpow hconc_ok hq hq_bds (fun p hp => of_decide_eq_true (hpre_bds p hp))
        hc1_bdsQ hr_bdsQ he0A_bd hquad_bd rfl hp2.2 hbPow1m_c hbPow1p_c hsub_k
        hband hρ_mem hρ_sub hρ0 hρ_le hc₁_mem hc₁_pos hc₀_ge hcc
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      have hp := (Bool.and_eq_true _ _).mp hok1
      have hcSplit_bds := of_decide_eq_true hp.1
      have hsub_k := List.all_eq_true.mp hp.2 k hk_mem
      unfold smallOriginRToOneSubSymmRBox_ok at hsub_k
      dsimp only at hsub_k
      obtain ⟨hcond_r, hok_r⟩ := bool_if_not_false hsub_k
      have hr_p4 := (Bool.and_eq_true _ _).mp hcond_r
      have hr_p3 := (Bool.and_eq_true _ _).mp hr_p4.1
      have hr_p2 := (Bool.and_eq_true _ _).mp hr_p3.1
      have hrSub_dens : (subRatInterval rLo rHi nRSplit k).loD ≠ 0 ∧
          (subRatInterval rLo rHi nRSplit k).hiD ≠ 0 :=
        ⟨fun h => by simp [h] at hr_p2, fun h => by simp [h] at hr_p2⟩
      set rSub := subRatInterval rLo rHi nRSplit k
      cases hbTh_list : B.thetaBall rSub with
      | nil => simp [hbTh_list] at hok_r
      | cons bth0 bthRest =>
        simp only [hbTh_list] at hok_r
        have hok_r' := (Bool.and_eq_true _ _).mp hok_r
        have hc₁_bds := ratInterval_cast_bounds c₁Box hc₁_mem
        have hc₁_lo : (c₁a : ℝ) ≤ c₁ := by dsimp [c₁a]; push_cast at hc₁_bds ⊢; exact hc₁_bds.1
        have hc₁_hi : c₁ ≤ (c₁b : ℝ) := by dsimp [c₁b]; push_cast at hc₁_bds ⊢; exact hc₁_bds.2
        obtain ⟨j, hj_mem, hc₁_sub⟩ :=
          subRatInterval_covers hcSplit_bds.2 hc1_bdsQ.2.1 hc₁_lo hc₁_hi
        have hcell_j := List.all_eq_true.mp hok_r'.2 j hj_mem
        rw [← hbTh_list] at hcell_j
        set c₁Sub := subRatInterval c₁a c₁b nCSplit j
        have hc1Sub_bdsQ : 0 < (c₁Sub.loN : ℚ) / (c₁Sub.loD : ℚ) ∧
            (c₁Sub.loN : ℚ) / (c₁Sub.loD : ℚ) ≤ (c₁Sub.hiN : ℚ) / (c₁Sub.hiD : ℚ) ∧
            (c₁Sub.hiN : ℚ) / (c₁Sub.hiD : ℚ) < 1 := by
          have hj_lt : j < nCSplit := List.mem_range.mp hj_mem
          have hn_pos : (0 : ℚ) < (nCSplit : ℚ) := by exact_mod_cast hcSplit_bds.2
          have hdiff_nn : (0 : ℚ) ≤ c₁b - c₁a := sub_nonneg.mpr hc1_bdsQ.2.1
          have hlo_eq : (c₁Sub.loN : ℚ) / (c₁Sub.loD : ℚ) =
              c₁a + (c₁b - c₁a) * (j : ℚ) / (nCSplit : ℚ) := by
            dsimp [c₁Sub, subRatInterval]; rw [Rat.num_div_den]
          have hhi_eq : (c₁Sub.hiN : ℚ) / (c₁Sub.hiD : ℚ) =
              c₁a + (c₁b - c₁a) * ((j + 1 : ℕ) : ℚ) / (nCSplit : ℚ) := by
            dsimp [c₁Sub, subRatInterval]; rw [Rat.num_div_den]
          rw [hlo_eq, hhi_eq]
          refine ⟨?_, ?_, ?_⟩
          · have : 0 ≤ (c₁b - c₁a) * (j : ℚ) / (nCSplit : ℚ) := by positivity
            linarith [hcSplit_bds.1]
          · have hj_le : (j : ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ j
            have h1 := mul_le_mul_of_nonneg_left hj_le hdiff_nn
            have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
            linarith
          · have hj1_le : ((j + 1 : ℕ) : ℚ) ≤ (nCSplit : ℚ) := by
              exact_mod_cast Nat.succ_le_of_lt hj_lt
            have h1 : ((j + 1 : ℕ) : ℚ) / (nCSplit : ℚ) ≤ 1 := (div_le_one hn_pos).mpr hj1_le
            have h2 := mul_le_mul_of_nonneg_left h1 hdiff_nn
            have h2' : (c₁b - c₁a) * ((j + 1 : ℕ) : ℚ) / (nCSplit : ℚ) ≤ c₁b - c₁a := by
              rw [mul_div_assoc]; linarith [h2]
            linarith [h2', hc1_bdsQ.2.2.2]
        exact smallOriginRToOneSubSymm_of_subBox B rBox rSub c₁Sub
          rCut ρHi A cDelta strict p0 prest hpow hconc_ok hq hq_bds
          (fun p hp => of_decide_eq_true (hpre_bds p hp)) hc1Sub_bdsQ hr_bdsQ he0A_bd hquad_bd
          hrSub_dens hr_p3.2 hr_p4.2 (by rw [hbTh_list]; simp) hcell_j hband hρ_mem hρ_sub hρ0 hρ_le hc₁_sub hc₁_pos hc₀_ge hcc

/-- Soundness of `smallOriginRToOneSubSymm_ok` (4th-order Symmetric-Taylor `r → 1` collar). -/
theorem smallOriginRToOneSubSymm_sound
    (B : MidRhoBasis) (rBox c₁Box : RatInterval)
    (rCut ρHi A cDelta : ℚ) (strict : Bool)
    (nRSplit : Nat := 32) (nCSplit : Nat := 1)
    (hconc_ok : concav512_ok B rBox = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    (hok : smallOriginRToOneSubSymm_ok B rBox c₁Box rCut ρHi A cDelta strict nRSplit nCSplit = true)
    {ρ c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hc₁_mem : c₁Box.mem c₁) (hc₁_pos : 0 < c₁)
    (hc₀_ge : (rCut : ℝ) * c₁ ≤ c₀) (hcc : c₀ < c₁) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict :=
  smallOriginRToOneSubV2_sound B rBox c₁Box rCut ρHi A cDelta strict nRSplit true nCSplit
    hconc_ok hq hok hband hρ_mem hρ0 hρ_le hc₁_mem hc₁_pos hc₀_ge hcc

/-- Combined `Ball48` predicate for `dv.b = 0` feasibility: skips `[0, vCut]` in 2D. -/
def dualFeasSmallOriginPred2D (ρHi vCut : ℚ) (dv : DualVec7) (bu bv : Ball48) : Bool :=
  Bool.or (bIsNonneg (bSub (bOfRatQ vCut) bv)) (dualFeasPred2D ρHi dv bu bv)

lemma dualFeasSmallOriginPred2D_sound {ρHi vCut : ℚ} (hρ1 : |(ρHi : ℝ)| ≤ 1)
    {dv : DualVec7} {bu bv : Ball48}
    (hok : dualFeasSmallOriginPred2D ρHi vCut dv bu bv = true)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    v ≤ (vCut : ℝ) ∨ dualEval dv u v ≤ bellmanK (ρHi : ℝ) u v := by
  unfold dualFeasSmallOriginPred2D at hok
  rcases (Bool.or_eq_true _ _).mp hok with hcut | h2d
  · left
    have hs_ok := bIsNonneg_ok_imp hcut
    have hsub := bSub_sound (bOfRatQ_sound (bSub_ok_imp hs_ok).1) hv hs_ok
    have hnn := bIsNonneg_sound hcut hsub
    linarith
  · right
    exact dualFeasPred2D_sound hρ1 h2d hu hv hu0 huv hv1

private lemma sqrt_one_sub_sub_one_sub_le_half {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) - (1 - x) ≤ x / 2 := by
  have h1 : 1 - x ≤ (1 - x / 2) ^ 2 := by nlinarith [sq_nonneg x]
  have h2 : Real.sqrt (1 - x) ≤ 1 - x / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by linarith, h1⟩
  linarith

private lemma bClamp01_ok_imp_glue {a : Ball48} (h : (bClamp01 a).ok = true) : a.ok = true := by
  unfold bClamp01 at h
  cases ha : a.ok <;> simp_all

/-- Centered-form 1D MVT feasibility check at `v = 1` (`bv = b1`) on interior `bu' ⊆ (0, 1)`. -/
def dualFeasCenteredAt1 (ρHi : ℚ) (dv : DualVec7) (bu : Ball48) : Bool :=
  let bu' := bClamp01 bu
  let bρ := bOfRatQ ρHi
  let p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  let d := bClamp01 (bDiv (bSub b1 bρ) b2)
  let s1 := bAdd (bMul p bu') d
  let s2 := bAdd (bMul d bu') p
  if !(bIsPos bu' && bIsPos (bSub b1 bu') && bIsPos s1 && bIsPos s2) then false
  else
    let buMid := bCenter bu'
    let valMid := bSub (bBellmanK bρ buMid b1) (bDualL dv buMid b1)
    let termU := bMul (bDualDiffDu bρ dv bu' b1) (bDelta bu')
    bIsNonneg (bAdd valMid termU)

lemma dualFeasCenteredAt1_sound {ρHi : ℚ} (hρ1 : |(ρHi : ℝ)| ≤ 1)
    {dv : DualVec7} {bu : Ball48}
    (hok : dualFeasCenteredAt1 ρHi dv bu = true)
    {u : ℝ} (hu : bu.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    dualEval dv u 1 ≤ bellmanK (ρHi : ℝ) u 1 := by
  unfold dualFeasCenteredAt1 at hok
  dsimp only at hok
  set bu' := bClamp01 bu
  set bρ := bOfRatQ ρHi
  set p := bClamp01 (bDiv (bAdd b1 bρ) b2)
  set d := bClamp01 (bDiv (bSub b1 bρ) b2)
  set s1 := bAdd (bMul p bu') d
  set s2 := bAdd (bMul d bu') p
  set cond := bIsPos bu' && bIsPos (bSub b1 bu') && bIsPos s1 && bIsPos s2
  cases hcond : cond
  · simp [cond, hcond] at hok
  · simp only [cond, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hc3 := (Bool.and_eq_true _ _).mp hcond
    have hc2 := (Bool.and_eq_true _ _).mp hc3.1
    have hc1 := (Bool.and_eq_true _ _).mp hc2.1
    have hpos_u : bIsPos bu' = true := hc1.1
    have hpos_1u : bIsPos (bSub b1 bu') = true := hc1.2
    have hpos_s1 : bIsPos s1 = true := hc2.2
    have hpos_s2 : bIsPos s2 = true := hc3.2
    have hres_ok : (bAdd (bSub (bBellmanK bρ (bCenter bu') b1) (bDualL dv (bCenter bu') b1))
        (bMul (bDualDiffDu bρ dv bu' b1) (bDelta bu'))).ok = true :=
      ((Bool.and_eq_true _ _).mp hok).1
    have ha := bAdd_ok_imp hres_ok
    have hval_ok := ha.1
    have hmU_ok := ha.2
    have hu' : bu'.contains u := bClamp01_sound hu hu0 hu1
    have hu'_ok : bu'.ok = true := ((Bool.and_eq_true _ _).mp hpos_u).1
    set uMid := bCenterReal bu'
    have huMid_c : (bCenter bu').contains uMid := bCenter_contains hu'_ok
    have huMid_b : bu'.contains uMid := b_contains_centerReal hu'_ok
    have hbu_bounds : ∀ x, bu'.contains x → 0 < x ∧ x < 1 := fun x hx => by
      have hx0 : 0 < x := bIsPos_sound hpos_u hx
      have h1u_ok : (bSub b1 bu').ok = true := ((Bool.and_eq_true _ _).mp hpos_1u).1
      have hx1 : 0 < 1 - x := bIsPos_sound hpos_1u (bSub_sound b1_sound hx h1u_ok)
      exact ⟨hx0, by linarith⟩
    have hs1_ok : s1.ok = true := ((Bool.and_eq_true _ _).mp hpos_s1).1
    have hs2_ok : s2.ok = true := ((Bool.and_eq_true _ _).mp hpos_s2).1
    have hs1_a := bAdd_ok_imp hs1_ok
    have hp_raw_ok := bClamp01_ok_imp_glue (bMul_ok_imp hs1_a.1).1
    have hd_raw_ok := bClamp01_ok_imp_glue hs1_a.2
    have hbρ_ok : bρ.ok = true := (bAdd_ok_imp (bDiv_ok_imp hp_raw_ok).1).2
    have hρ_c : bρ.contains (ρHi : ℝ) := bOfRatQ_sound hbρ_ok
    have hρ_b := abs_le.mp hρ1
    have hp_c : p.contains ((1 + (ρHi : ℝ)) / 2) :=
      bClamp01_sound (bDiv_sound (bAdd_sound b1_sound hρ_c (bDiv_ok_imp hp_raw_ok).1) b2_sound hp_raw_ok).2
        (by linarith) (by linarith)
    have hd_c : d.contains ((1 - (ρHi : ℝ)) / 2) :=
      bClamp01_sound (bDiv_sound (bSub_sound b1_sound hρ_c (bDiv_ok_imp hd_raw_ok).1) b2_sound hd_raw_ok).2
        (by linarith) (by linarith)
    have hs_pos : ∀ x, bu'.contains x →
        0 < ((1 + (ρHi : ℝ)) / 2) * x + ((1 - (ρHi : ℝ)) / 2) * 1 ∧
        0 < ((1 - (ρHi : ℝ)) / 2) * x + ((1 + (ρHi : ℝ)) / 2) * 1 := fun x hx => by
      have hs1_c := bAdd_sound (bMul_sound hp_c hx hs1_a.1) hd_c hs1_ok
      have hs2_a := bAdd_ok_imp hs2_ok
      have hs2_c := bAdd_sound (bMul_sound hd_c hx hs2_a.1) hp_c hs2_ok
      have h1 : 0 < ((1 + (ρHi : ℝ)) / 2) * x + (1 - (ρHi : ℝ)) / 2 := bIsPos_sound hpos_s1 hs1_c
      have h2 : 0 < ((1 - (ρHi : ℝ)) / 2) * x + (1 + (ρHi : ℝ)) / 2 := bIsPos_sound hpos_s2 hs2_c
      exact ⟨by simpa only [mul_one] using h1, by simpa only [mul_one] using h2⟩
    have huMid_bds := hbu_bounds uMid huMid_b
    have hval_s := bSub_ok_imp hval_ok
    have hvalMid_c : (bSub (bBellmanK bρ (bCenter bu') b1) (bDualL dv (bCenter bu') b1)).contains
        (bellmanK (ρHi : ℝ) uMid 1 - dualEval dv uMid 1) :=
      bSub_sound
        (bBellmanK_sound hρ_c hρ1 huMid_c huMid_bds.1.le huMid_bds.2.le
          b1_sound (by norm_num) le_rfl hval_s.1)
        (bDualL_sound dv huMid_c huMid_bds.1.le huMid_bds.2.le
          b1_sound (by norm_num) le_rfl hval_s.2)
        hval_ok
    have hmin_u : bu'.contains (min u uMid) := by
      rcases min_choice u uMid with h | h <;> rw [h]
      · exact hu'
      · exact huMid_b
    have hmax_u : bu'.contains (max u uMid) := by
      rcases max_choice u uMid with h | h <;> rw [h]
      · exact hu'
      · exact huMid_b
    have hu_stage : (bAdd (bSub (bBellmanK bρ (bCenter bu') b1) (bDualL dv (bCenter bu') b1))
        (bMul (bDualDiffDu bρ dv bu' b1) (bDelta bu'))).contains
        (bellmanK (ρHi : ℝ) u 1 - dualEval dv u 1) := by
      refine mvt_interval_bound (f := fun x => bellmanK (ρHi : ℝ) x 1 - dualEval dv x 1)
        (f' := fun x => dualDiffDu (ρHi : ℝ) dv x 1)
        (cLo := min u uMid) (cHi := max u uMid)
        hvalMid_c ?_ (bDelta_contains hu') ⟨min_le_right _ _, le_max_right _ _⟩
        ⟨min_le_left _ _, le_max_left _ _⟩ ?_ hres_ok
      · intro ξ hξ1 hξ2
        have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
        have hξ_bds := hbu_bounds ξ hξ_in
        exact bDualDiffDu_sound dv hρ_c hρ1 hξ_in hξ_bds.1.le hξ_bds.2.le
          b1_sound (by norm_num) le_rfl (bMul_ok_imp hmU_ok).1
      · intro ξ hξ1 hξ2
        have hξ_in : bu'.contains ξ := Ball48.contains_of_between hmin_u hmax_u hξ1 hξ2
        have hξ_bds := hbu_bounds ξ hξ_in
        have hs_p := hs_pos ξ hξ_in
        exact hasDerivAt_dualDiff_u dv hξ_bds.1 hξ_bds.2 hs_p.1.ne' hs_p.2.ne'
    have hnn := bIsNonneg_sound hok hu_stage
    linarith

/-- Computable `Bool` feasibility check for `dv` with `dv.b ≤ 0` (including `dv.b = 0`!)
    using 1D scaling on `[0, vCut]` (`sBoxes` covering `[0, 1]`) + `SplitTree2DFast` on the rest. -/
def dualFeasSmallOrigin_ok (ρHi vCut vCutSqrtHi : ℚ) (dv : DualVec7)
    (sBoxes : List RatInterval) (tree : SplitTree2DFast) : Bool :=
  if vCut ≤ 0 then
    verifySplitTree2DFast (dualFeasPred2D ρHi dv) (dualFeasPred2D ρHi dv) 0 1 1 1 0 1 1 1 tree
  else
    let cLin := max 0 (dv.a0 - dv.e0A) + max 0 (dv.a1 - dv.e1A) + dv.e0B / 2 + dv.e1B / 2
    let dvSmall : DualVec7 :=
      { b := vCutSqrtHi * cLin, a0 := dv.e0A, a1 := dv.e1A,
        e0A := dv.e0A, e0B := 0, e1A := dv.e1A, e1B := 0 }
    decide (dv.b ≤ 0 ∧ 0 ≤ dv.e0B ∧ 0 ≤ dv.e1B ∧ 0 ≤ vCutSqrtHi ∧ vCut ≤ vCutSqrtHi * vCutSqrtHi) &&
      ratIntervalsCover 0 1 sBoxes &&
      sBoxes.all (fun sb => sb.toBall.ok &&
        Bool.or (dualFeasPred2D ρHi dvSmall sb.toBall b1) (dualFeasCenteredAt1 ρHi dvSmall sb.toBall)) &&
      verifySplitTree2DFast (dualFeasSmallOriginPred2D ρHi vCut dv)
        (dualFeasSmallOriginPred2D ρHi vCut dv) 0 1 1 1 0 1 1 1 tree

theorem dualVec7_smallOrigin_feasible_of_tree
    {ρHi vCut vCutSqrtHi : ℚ} (hρ0 : 0 ≤ (ρHi : ℝ)) (hρ1 : (ρHi : ℝ) ≤ 1)
    {dv : DualVec7} {sBoxes : List RatInterval} {tree : SplitTree2DFast}
    (hok : dualFeasSmallOrigin_ok ρHi vCut vCutSqrtHi dv sBoxes tree = true) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (ρHi : ℝ) →
        dualEval dv u v ≤ bellmanK ρ u v := by
  unfold dualFeasSmallOrigin_ok at hok
  split_ifs at hok with hvcut
  · exact dualVec7_feasible_of_tree hρ0 hρ1 hok
  · have hρ_abs : |(ρHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
    set cLinQ := max 0 (dv.a0 - dv.e0A) + max 0 (dv.a1 - dv.e1A) + dv.e0B / 2 + dv.e1B / 2
    let dvSmall : DualVec7 :=
      { b := vCutSqrtHi * cLinQ, a0 := dv.e0A, a1 := dv.e1A,
        e0A := dv.e0A, e0B := 0, e1A := dv.e1A, e1B := 0 }
    have hp3 := (Bool.and_eq_true _ _).mp hok
    have hp2 := (Bool.and_eq_true _ _).mp hp3.1
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    have hbds := of_decide_eq_true hp1.1
    have hdb_np : (dv.b : ℝ) ≤ 0 := by exact_mod_cast hbds.1
    have he0B_nn : (0 : ℝ) ≤ (dv.e0B : ℝ) := by exact_mod_cast hbds.2.1
    have he1B_nn : (0 : ℝ) ≤ (dv.e1B : ℝ) := by exact_mod_cast hbds.2.2.1
    have hvSqrt_nn : (0 : ℝ) ≤ (vCutSqrtHi : ℝ) := by exact_mod_cast hbds.2.2.2.1
    have hvCut_sq : (vCut : ℝ) ≤ (vCutSqrtHi : ℝ) * (vCutSqrtHi : ℝ) := by exact_mod_cast hbds.2.2.2.2
    have hcov := hp1.2
    have hsAll := List.all_eq_true.mp hp2.2
    have htree := verifySplitTree2DFast_sound
      (dualFeasSmallOriginPred2D ρHi vCut dv) (dualFeasSmallOriginPred2D ρHi vCut dv)
      (fun u v => 0 ≤ u → u ≤ v → v ≤ 1 → v ≤ (vCut : ℝ) ∨ dualEval dv u v ≤ bellmanK (ρHi : ℝ) u v)
      (fun _ _ hp x y hbx hby hx0 hxy hy1 => dualFeasSmallOriginPred2D_sound hρ_abs hp hbx hby hx0 hxy hy1)
      (fun _ _ hp x y hbx hby hx0 hxy hy1 => dualFeasSmallOriginPred2D_sound hρ_abs hp hbx hby hx0 hxy hy1)
      0 1 1 1 0 1 1 1 tree hp3.2
    intro u v hu0 huv hv1 ρ hρ_nn hρ_le
    refine le_trans ?_ (bellmanK_antitone_rho_nonneg hρ_nn hρ_le hρ1 hu0 huv hv1)
    have h2d := htree u v (by norm_num; exact hu0) (by norm_num; exact le_trans huv hv1)
      (by norm_num; exact le_trans hu0 huv) (by norm_num; exact hv1) hu0 huv hv1
    rcases h2d with hv_cut | hle
    · rcases eq_or_lt_of_le (le_trans hu0 huv) with hv_zero | hv_pos
      · have hu_zero : u = 0 := le_antisymm (hv_zero ▸ huv) hu0
        subst hu_zero hv_zero
        unfold dualEval bellmanK; simp [hdb_np]
      · set s := u / v
        have hs0 : 0 ≤ s := div_nonneg hu0 hv_pos.le
        have hs1 : s ≤ 1 := (div_le_one hv_pos).mpr huv
        obtain ⟨sb, hsb_m, hsb_x⟩ := ratIntervalsCover_mem sBoxes 0 1 hs0 hs1 hcov
        have hsb_ok := (Bool.and_eq_true _ _).mp (hsAll sb hsb_m)
        have hpred : dualEval dvSmall s 1 ≤ bellmanK (ρHi : ℝ) s 1 := by
          rcases (Bool.or_eq_true _ _).mp hsb_ok.2 with h2d | h1c
          · exact dualFeasPred2D_sound hρ_abs h2d (sb.toBall_sound hsb_x hsb_ok.1) b1_sound hs0 hs1 le_rfl
          · exact dualFeasCenteredAt1_sound hρ_abs h1c (sb.toBall_sound hsb_x hsb_ok.1) hs0 hs1
        have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
        have hsv_le : Real.sqrt v ≤ (vCutSqrtHi : ℝ) :=
          (Real.sqrt_le_iff).mpr ⟨hvSqrt_nn, le_trans hv_cut (by simpa [sq] using hvCut_sq)⟩
        have hv_le_sv : v ≤ Real.sqrt v * (vCutSqrtHi : ℝ) := by
          calc v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv_pos.le).symm
            _ ≤ Real.sqrt v * (vCutSqrtHi : ℝ) := mul_le_mul_of_nonneg_left hsv_le hsv_pos.le
        have hcLin_eq : (cLinQ : ℝ) =
            max 0 ((dv.a0 : ℝ) - (dv.e0A : ℝ)) + max 0 ((dv.a1 : ℝ) - (dv.e1A : ℝ)) +
              (dv.e0B : ℝ) / 2 + (dv.e1B : ℝ) / 2 := by
          dsimp [cLinQ]; push_cast; rfl
        have h1mu : Real.sqrt (1 - u) - (1 - u) ≤ u / 2 :=
          sqrt_one_sub_sub_one_sub_le_half hu0 (le_trans huv hv1)
        have h1mv : Real.sqrt (1 - v) - (1 - v) ≤ v / 2 :=
          sqrt_one_sub_sub_one_sub_le_half (le_trans hu0 huv) hv1
        have ha0_le : ((dv.a0 : ℝ) - (dv.e0A : ℝ)) * u ≤ max 0 ((dv.a0 : ℝ) - (dv.e0A : ℝ)) * v :=
          le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu0)
            (mul_le_mul_of_nonneg_left huv (le_max_left _ _))
        have ha1_le : ((dv.a1 : ℝ) - (dv.e1A : ℝ)) * v ≤ max 0 ((dv.a1 : ℝ) - (dv.e1A : ℝ)) * v :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le
        have he0B_le : (dv.e0B : ℝ) * (Real.sqrt (1 - u) - (1 - u)) ≤ ((dv.e0B : ℝ) / 2) * v := by
          have h1 := mul_le_mul_of_nonneg_left h1mu he0B_nn
          have h2 : (dv.e0B : ℝ) * (u / 2) ≤ (dv.e0B : ℝ) * (v / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) he0B_nn
          linarith
        have he1B_le : (dv.e1B : ℝ) * (Real.sqrt (1 - v) - (1 - v)) ≤ ((dv.e1B : ℝ) / 2) * v := by
          have h1 := mul_le_mul_of_nonneg_left h1mv he1B_nn
          linarith
        have hdual_ub : dualEval dv u v ≤
            (dv.e0A : ℝ) * Real.sqrt u + (dv.e1A : ℝ) * Real.sqrt v + (cLinQ : ℝ) * v := by
          have hid : dualEval dv u v =
              (dv.b : ℝ) + (dv.e0A : ℝ) * Real.sqrt u + (dv.e1A : ℝ) * Real.sqrt v +
                ((dv.a0 : ℝ) - (dv.e0A : ℝ)) * u + ((dv.a1 : ℝ) - (dv.e1A : ℝ)) * v +
                (dv.e0B : ℝ) * (Real.sqrt (1 - u) - (1 - u)) +
                (dv.e1B : ℝ) * (Real.sqrt (1 - v) - (1 - v)) := by
            unfold dualEval; ring
          rw [hid, hcLin_eq]
          linarith
        have hcLin_nn : 0 ≤ (cLinQ : ℝ) := by
          rw [hcLin_eq]
          have h1 : 0 ≤ max 0 ((dv.a0 : ℝ) - (dv.e0A : ℝ)) := le_max_left _ _
          have h2 : 0 ≤ max 0 ((dv.a1 : ℝ) - (dv.e1A : ℝ)) := le_max_left _ _
          linarith
        have hlin_sv : (cLinQ : ℝ) * v ≤ Real.sqrt v * ((vCutSqrtHi : ℝ) * (cLinQ : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hv_le_sv hcLin_nn
          linarith
        have hsqrt_s : Real.sqrt s * Real.sqrt v = Real.sqrt u := by
          rw [Real.sqrt_div hu0, div_mul_cancel₀ _ hsv_pos.ne']
        have hdvSmall_eq : Real.sqrt v * dualEval dvSmall s 1 =
            (dv.e0A : ℝ) * Real.sqrt u + (dv.e1A : ℝ) * Real.sqrt v +
              Real.sqrt v * ((vCutSqrtHi : ℝ) * (cLinQ : ℝ)) := by
          have hid : dualEval dvSmall s 1 =
              (dv.e0A : ℝ) * Real.sqrt s + (dv.e1A : ℝ) + (vCutSqrtHi : ℝ) * (cLinQ : ℝ) := by
            unfold dualEval; dsimp [dvSmall]; push_cast; rw [Real.sqrt_one]; ring
          rw [hid, mul_add, mul_add, ← mul_assoc, mul_comm (Real.sqrt v) (dv.e0A : ℝ), mul_assoc,
            mul_comm (Real.sqrt v) (Real.sqrt s), hsqrt_s]
          ring
        have hK_scale : Real.sqrt v * bellmanK (ρHi : ℝ) s 1 = bellmanK (ρHi : ℝ) u v := by
          unfold bellmanK
          have hm1 : Real.sqrt v * Real.sqrt ((1 + (ρHi : ℝ)) / 2 * s + (1 - (ρHi : ℝ)) / 2 * 1) =
              Real.sqrt ((1 + (ρHi : ℝ)) / 2 * u + (1 - (ρHi : ℝ)) / 2 * v) := by
            rw [← Real.sqrt_mul hv_pos.le]
            congr 1; dsimp [s]; field_simp [hv_pos.ne']
          have hm2 : Real.sqrt v * Real.sqrt ((1 - (ρHi : ℝ)) / 2 * s + (1 + (ρHi : ℝ)) / 2 * 1) =
              Real.sqrt ((1 - (ρHi : ℝ)) / 2 * u + (1 + (ρHi : ℝ)) / 2 * v) := by
            rw [← Real.sqrt_mul hv_pos.le]
            congr 1; dsimp [s]; field_simp [hv_pos.ne']
          linarith [hm1, hm2]
        have hmul_pred := mul_le_mul_of_nonneg_left hpred hsv_pos.le
        rw [hdvSmall_eq, hK_scale] at hmul_pred
        linarith
    · exact hle

end SmallOriginRToOne

/-! ### 2b. Zero-`ρ`-Bloat Endpoint-Interpolated 4-Corner Box Certification -/

section Box4CornerInterp

private noncomputable def evalUTheta (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (c : ℝ) : ℝ :=
  evalU powers mMax theta (1 / 2) c - c

private lemma evalU_eq_hVal_add_evalUTheta (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) :
    evalU powers mMax theta hVal c =
      c + 4 * (hVal - 1 / 2) * (c * (1 - c)) + evalUTheta powers mMax theta c := by
  unfold evalUTheta evalU
  dsimp only
  ring

private lemma zip_sum_linear {α : Type*} (l : List α) (g : α → ℝ) (a b : ℝ) :
    ∀ (th1 th2 : List ℝ), th1.length = th2.length →
      ((l.zip (List.zipWith (fun x y => a * x + b * y) th1 th2)).map (fun p => p.2 * g p.1)).sum =
        a * ((l.zip th1).map (fun p => p.2 * g p.1)).sum +
        b * ((l.zip th2).map (fun p => p.2 * g p.1)).sum := by
  induction l with
  | nil =>
    intro th1 th2 _
    simp
  | cons hd tl ih =>
    intro th1 th2 hlen
    cases th1 with
    | nil =>
      cases th2 with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons x1 xs1 =>
      cases th2 with
      | nil => simp at hlen
      | cons x2 xs2 =>
        have hlen' : xs1.length = xs2.length := by simpa using hlen
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
        rw [ih xs1 xs2 hlen']
        ring

private lemma list_drop_zipWith (f : ℝ → ℝ → ℝ) :
    ∀ (n : ℕ) (l1 l2 : List ℝ),
      (List.zipWith f l1 l2).drop n = List.zipWith f (l1.drop n) (l2.drop n)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: xs, _ :: ys => by
    simpa [List.zipWith_cons_cons, List.drop_succ_cons] using list_drop_zipWith f n xs ys

private lemma evalUTheta_zipWith_linear (powers : List ℚ) (mMax : ℕ) (a b : ℝ)
    {th1 th2 : List ℝ} (hlen : th1.length = th2.length) (c : ℝ) :
    evalUTheta powers mMax (List.zipWith (fun x y => a * x + b * y) th1 th2) c =
      a * evalUTheta powers mMax th1 c + b * evalUTheta powers mMax th2 c := by
  unfold evalUTheta evalU
  dsimp only
  have h1 := zip_sum_linear powers phiHalfPower a b th1 th2 hlen
  have h2 := zip_sum_linear powers (fun q => phiBasisPower q c) a b th1 th2 hlen
  have hdrop_len : (th1.drop powers.length).length = (th2.drop powers.length).length := by
    simp [hlen]
  have h3 := zip_sum_linear ((List.range mMax).map (· + 1)) phiHalfCheb a b
    (th1.drop powers.length) (th2.drop powers.length) hdrop_len
  have h4 := zip_sum_linear ((List.range mMax).map (· + 1)) (fun m => phiBasisCheb m c) a b
    (th1.drop powers.length) (th2.drop powers.length) hdrop_len
  rw [list_drop_zipWith]
  rw [h1, h2, h3, h4]
  ring

private lemma map_interpLin_eq (a b rLo rHi ρ t : ℝ) (hden : b - a ≠ 0)
    (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    ∀ thLo thHi : List (Int × Nat),
      (thLo.zip thHi).map (fun p => interpLin a b ρ (pairToReal p.1) (pairToReal p.2)) =
        List.zipWith (fun x y => (1 - t) * x + t * y)
          ((thLo.zip thHi).map (fun p => interpLin a b rLo (pairToReal p.1) (pairToReal p.2)))
          ((thLo.zip thHi).map (fun p => interpLin a b rHi (pairToReal p.1) (pairToReal p.2)))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ (map_interpLin_eq a b rLo rHi ρ t hden hρ_eq xs ys)
    unfold interpLin
    rw [hρ_eq]
    field_simp [hden]
    ring

private lemma thetaAt_lin_eq (B : MidRhoBasis) (thLo thHi : List (Int × Nat))
    (hcoef : B.coefs = .lin thLo thHi) (hband : B.rhoLoR < B.rhoHiR)
    {rLo rHi ρ t : ℝ} (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    B.thetaAt ρ = List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi) := by
  unfold MidRhoBasis.thetaAt
  rw [hcoef]
  exact map_interpLin_eq B.rhoLoR B.rhoHiR rLo rHi ρ t (sub_pos.mpr hband).ne' hρ_eq thLo thHi

private lemma thetaAt_quad_eq (B : MidRhoBasis) (a b d : List (Int × Nat))
    (hcoef : B.coefs = .quad a b d) (hband : B.rhoLoR < B.rhoHiR)
    {rLo rHi ρ t : ℝ} (hρ_eq : ρ = (1 - t) * rLo + t * rHi) :
    let hw := (B.rhoHiR - B.rhoLoR) / 2
    let mid := (B.rhoLoR + B.rhoHiR) / 2
    let sLo := (rLo - mid) / hw
    let sHi := (rHi - mid) / hw
    let α := t * (1 - t) * (sHi - sLo) ^ 2
    let dUsed := (((a.zip b).zip d).map (fun p => pairToReal p.2))
    B.thetaAt ρ =
      List.zipWith (fun x y => x - α * y)
        (List.zipWith (fun x y => (1 - t) * x + t * y) (B.thetaAt rLo) (B.thetaAt rHi))
        dUsed := by
  intro hw mid sLo sHi α dUsed
  unfold MidRhoBasis.thetaAt
  rw [hcoef]
  dsimp only [dUsed]
  have hhw : hw ≠ 0 := by dsimp [hw]; linarith
  have hs_id :
      ((ρ - mid) / hw) ^ 2 =
        (1 - t) * sLo ^ 2 + t * sHi ^ 2 - α := by
    dsimp [α, sLo, sHi]
    rw [hρ_eq]
    field_simp [hw]
    ring
  have hs_lin : (ρ - mid) / hw = (1 - t) * sLo + t * sHi := by
    dsimp [sLo, sHi]
    rw [hρ_eq]
    field_simp [hw]
    ring
  induction ((a.zip b).zip d) with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    refine congrArg₂ List.cons ?_ ih
    unfold interpQuad
    dsimp only
    change pairToReal hd.1.1 + pairToReal hd.1.2 * ((ρ - mid) / hw) +
        pairToReal hd.2 * ((ρ - mid) / hw) ^ 2 =
      ((1 - t) * (pairToReal hd.1.1 + pairToReal hd.1.2 * sLo + pairToReal hd.2 * sLo ^ 2) +
        t * (pairToReal hd.1.1 + pairToReal hd.1.2 * sHi + pairToReal hd.2 * sHi ^ 2)) -
        α * pairToReal hd.2
    rw [hs_id, hs_lin]
    ring

private lemma thetaAt_length_eq (B : MidRhoBasis) (r₁ r₂ : ℝ) :
    (B.thetaAt r₁).length = (B.thetaAt r₂).length := by
  unfold MidRhoBasis.thetaAt
  cases B.coefs <;> simp

private lemma dualEval_interpolated_margin_identity
    (U_ρ U_Lo U_Hi : ℝ → ℝ) (dvLo dvHi : DualVec7R) (t c₀ c₁ : ℝ) :
    let dv_t := (dvLo.smul (1 - t)).add (dvHi.smul t)
    let m := (c₀ + c₁) / 2
    let δU := fun c => U_ρ c - ((1 - t) * U_Lo c + t * U_Hi c)
    dualObjR U_ρ dv_t c₀ c₁ - U_ρ m =
      ((1 - t) * (dualObjR U_Lo dvLo c₀ c₁ - U_Lo m) +
        t * (dualObjR U_Hi dvHi c₀ c₁ - U_Hi m)) -
      t * (1 - t) *
        ((dvHi.e0A - dvLo.e0A) * (U_Hi c₀ - U_Lo c₀) +
         (dvHi.e0B - dvLo.e0B) * (U_Hi (1 - c₀) - U_Lo (1 - c₀)) +
         (dvHi.e1A - dvLo.e1A) * (U_Hi c₁ - U_Lo c₁) +
         (dvHi.e1B - dvLo.e1B) * (U_Hi (1 - c₁) - U_Lo (1 - c₁))) +
      (dv_t.e0A * δU c₀ + dv_t.e0B * δU (1 - c₀) +
       dv_t.e1A * δU c₁ + dv_t.e1B * δU (1 - c₁) - δU m) := by
  intro dv_t m δU
  dsimp [dv_t, m, δU]
  unfold dualObjR DualVec7R.add DualVec7R.smul
  ring

private lemma ch_centered_identity (e₀ e₁ c₀ c₁ : ℝ) :
    let m := (c₀ + c₁) / 2
    let d := (c₁ - c₀) / 2
    e₀ * (c₀ * (1 - c₀)) + e₁ * (c₁ * (1 - c₁)) - m * (1 - m) =
      (e₀ + e₁ - 1) * (m * (1 - m)) + (e₁ - e₀) * (1 - 2 * m) * d - (e₀ + e₁) * (d * d) := by
  intro m d
  dsimp [m, d]
  ring

private lemma bEvalU_point_sound' (B : MidRhoBasis) {bTh : List Ball48} {bt2 : Ball48}
    {ρ : ℝ} (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    {q : ℚ} (hq0 : 0 ≤ (q : ℝ))
    (hok : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ q)).ok = true) :
    (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ q)).contains (evalUBasis B ρ (q : ℝ)) := by
  have hb_ok : (bOfRatQ q).ok = true := by
    unfold bEvalUOfT2 at hok
    exact (bAdd_ok_imp (bAdd_ok_imp hok).1).1
  exact bEvalUOfT2_sound B.powers B.mMax hTh ht2 (bOfRatQ_sound hb_ok) hq0 hok

private lemma dualCornerMargin_b_sound' (B : MidRhoBasis) {bTh : List Ball48} {bt2 bu0 bu0' : Ball48}
    {ρ m0 u0 u0' : ℝ} {m0Q c0 c1 : ℚ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hbu0 : bu0.contains u0) (hbu0' : bu0'.contains u0')
    (hm0_eq : (m0Q : ℝ) = m0)
    (hc0_0 : 0 ≤ (c0 : ℝ)) (hc1_0 : 0 ≤ (c1 : ℝ))
    (hc0_1 : (c0 : ℝ) ≤ 1) (hc1_1 : (c1 : ℝ) ≤ 1)
    (dv : DualVec7)
    (hok : (dualCornerMargin_b B bTh bt2 bu0 bu0' m0Q dv c0 c1).ok = true) :
    (dualCornerMargin_b B bTh bt2 bu0 bu0' m0Q dv c0 c1).contains
      (tangentRelaxedMargin (evalUBasis B ρ) dv.toR m0 u0 u0' c0 c1) := by
  unfold dualCornerMargin_b at hok ⊢
  dsimp only at hok ⊢
  have hs := bSub_ok_imp hok
  have hrhs := bAdd_ok_imp hs.1
  have hlin := bAdd_ok_imp hrhs.1
  have ha := bAdd_ok_imp hlin.2
  have hm_a0 := bMul_ok_imp ha.1
  have hm_a1 := bMul_ok_imp ha.2
  have he01 := bAdd_ok_imp hrhs.2
  have he0 := bAdd_ok_imp he01.1
  have he1 := bAdd_ok_imp he01.2
  have hm_e0A := bMul_ok_imp he0.1
  have hm_e0B := bMul_ok_imp he0.2
  have hm_e1A := bMul_ok_imp he1.1
  have hm_e1B := bMul_ok_imp he1.2
  have hs_e0A := bSub_ok_imp hm_e0A.2
  have hs_e0B := bSub_ok_imp hm_e0B.2
  have hs_e1A := bSub_ok_imp hm_e1A.2
  have hs_e1B := bSub_ok_imp hm_e1B.2
  have htan := bAdd_ok_imp hs.2
  have hm_tan := bMul_ok_imp htan.2
  have hc0_c := bOfRatQ_sound hm_a0.2
  have hc1_c := bOfRatQ_sound hm_a1.2
  have h1c0_c : (bOfRatQ (1 - c0)).contains (1 - (c0 : ℝ)) := by
    simpa using bOfRatQ_sound hs_e0B.2
  have h1c1_c : (bOfRatQ (1 - c1)).contains (1 - (c1 : ℝ)) := by
    simpa using bOfRatQ_sound hs_e1B.2
  have hu0A := bEvalU_point_sound' B hTh ht2 hc0_0 hs_e0A.1
  have hu0B : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ (1 - c0))).contains
      (evalUBasis B ρ (1 - (c0 : ℝ))) := by
    simpa using bEvalU_point_sound' B hTh ht2 (by push_cast; linarith) hs_e0B.1
  have hu1A := bEvalU_point_sound' B hTh ht2 hc1_0 hs_e1A.1
  have hu1B : (bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ (1 - c1))).contains
      (evalUBasis B ρ (1 - (c1 : ℝ))) := by
    simpa using bEvalU_point_sound' B hTh ht2 (by push_cast; linarith) hs_e1B.1
  have hlin_c := bAdd_sound (bOfRatQ_sound hlin.1)
    (bAdd_sound (bMul_sound (bOfRatQ_sound hm_a0.1) hc0_c ha.1)
      (bMul_sound (bOfRatQ_sound hm_a1.1) hc1_c ha.2) hlin.2) hrhs.1
  have he0_c := bAdd_sound
    (bMul_sound (bOfRatQ_sound hm_e0A.1) (bSub_sound hu0A hc0_c hm_e0A.2) he0.1)
    (bMul_sound (bOfRatQ_sound hm_e0B.1) (bSub_sound hu0B h1c0_c hm_e0B.2) he0.2) he01.1
  have he1_c := bAdd_sound
    (bMul_sound (bOfRatQ_sound hm_e1A.1) (bSub_sound hu1A hc1_c hm_e1A.2) he1.1)
    (bMul_sound (bOfRatQ_sound hm_e1B.1) (bSub_sound hu1B h1c1_c hm_e1B.2) he1.2) he01.2
  have hrhs_c := bAdd_sound hlin_c (bAdd_sound he0_c he1_c hrhs.2) hs.1
  have hmDiff_c : (bOfRatQ ((c0 + c1) / 2 - m0Q)).contains (((c0 : ℝ) + (c1 : ℝ)) / 2 - m0) := by
    have h := bOfRatQ_sound hm_tan.2
    push_cast at h
    rwa [hm0_eq] at h
  have htan_c := bAdd_sound hbu0 (bMul_sound hbu0' hmDiff_c htan.2) hs.2
  have hsub_c := bSub_sound hrhs_c htan_c hok
  unfold tangentRelaxedMargin dualObjR DualVec7.toR
  convert hsub_c using 1
  ring

private def dualCornerMarginSub_ok (B : MidRhoBasis) (bTh : List Ball48)
    (bt2 bu0 bu0' bErr : Ball48) (m0 : ℚ) (dv : DualVec7) (strict : Bool)
    (c0 c1 : ℚ) : Bool :=
  let m := bSub (dualCornerMargin_b B bTh bt2 bu0 bu0' m0 dv c0 c1) bErr
  if strict then bIsPos m else bIsNonneg m

private def dualCorners4Sub_ok (B : MidRhoBasis) (bTh : List Ball48)
    (bt2 bu0 bu0' bErr : Ball48) (m0 : ℚ) (dv : DualVec7) (strict : Bool)
    (c₀a c₀b c₁a c₁b : ℚ) : Bool :=
  dualCornerMarginSub_ok B bTh bt2 bu0 bu0' bErr m0 dv strict c₀a c₁a &&
    dualCornerMarginSub_ok B bTh bt2 bu0 bu0' bErr m0 dv strict c₀a c₁b &&
    dualCornerMarginSub_ok B bTh bt2 bu0 bu0' bErr m0 dv strict c₀b c₁a &&
    dualCornerMarginSub_ok B bTh bt2 bu0 bu0' bErr m0 dv strict c₀b c₁b

private lemma dualCornerMarginSub_sound (B : MidRhoBasis) {bTh : List Ball48}
    {bt2 bu0 bu0' bErr : Ball48} {ρ m0 u0 u0' E : ℝ} {m0Q c0 c1 : ℚ}
    (hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt ρ))
    (ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)))
    (hbu0 : bu0.contains u0) (hbu0' : bu0'.contains u0')
    (hbErr : bErr.contains E)
    (hm0_eq : (m0Q : ℝ) = m0)
    (hc0_0 : 0 ≤ (c0 : ℝ)) (hc0_1 : (c0 : ℝ) ≤ 1)
    (hc1_0 : 0 ≤ (c1 : ℝ)) (hc1_1 : (c1 : ℝ) ≤ 1)
    (dv : DualVec7) (strict : Bool)
    (hok : dualCornerMarginSub_ok B bTh bt2 bu0 bu0' bErr m0Q dv strict c0 c1 = true) :
    if strict then E < tangentRelaxedMargin (evalUBasis B ρ) dv.toR m0 u0 u0' c0 c1
    else E ≤ tangentRelaxedMargin (evalUBasis B ρ) dv.toR m0 u0 u0' c0 c1 := by
  unfold dualCornerMarginSub_ok at hok
  dsimp only at hok
  have hm_ok : (bSub (dualCornerMargin_b B bTh bt2 bu0 bu0' m0Q dv c0 c1) bErr).ok = true :=
    bIfStrict_ok_imp hok
  have hmargin_ok := (bSub_ok_imp hm_ok).1
  have hmargin := dualCornerMargin_b_sound' B hTh ht2 hbu0 hbu0' hm0_eq hc0_0 hc1_0 hc0_1 hc1_1 dv hmargin_ok
  have hsub := bSub_sound hmargin hbErr hm_ok
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    linarith [bIsNonneg_sound hok hsub]
  · simp only [↓reduceIte] at hok ⊢
    linarith [bIsPos_sound hok hsub]

private lemma dualCorners4Sub_sound (B : MidRhoBasis) (rQ : ℚ) (bTh : List Ball48)
    (bt2 bu0 bu0' bErr : Ball48) (m0Q : ℚ) (dv : DualVec7) (strict : Bool)
    (c₀a c₀b c₁a c₁b : ℚ) {E : ℝ}
    (hband : B.rhoLoR < B.rhoHiR) (hr_abs : |(rQ : ℝ)| ≤ 1)
    (hbTh : bTh.all (·.ok) = true) (hbTh_eq : bTh = B.thetaBall (ratIntervalOfQ rQ rQ))
    (hbt2_eq : bt2 = bEvalUT2 B.powers B.mMax bTh (bHRho (ratIntervalOfQ rQ rQ).toBall))
    (hbu0_eq : bu0 = bEvalUOfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q))
    (hbu0'_eq : bu0' = bEvalU'OfT2 B.powers B.mMax bTh bt2 (bOfRatQ m0Q))
    (hbErr : bErr.contains E)
    (hm0_nn : 0 ≤ (m0Q : ℝ))
    (hc0a0 : 0 ≤ (c₀a : ℝ)) (hc0b1 : (c₀b : ℝ) ≤ 1) (hc0ab : (c₀a : ℝ) ≤ (c₀b : ℝ))
    (hc1a0 : 0 ≤ (c₁a : ℝ)) (hc1b1 : (c₁b : ℝ) ≤ 1) (hc1ab : (c₁a : ℝ) ≤ (c₁b : ℝ))
    (hok : dualCorners4Sub_ok B bTh bt2 bu0 bu0' bErr m0Q dv strict c₀a c₀b c₁a c₁b = true) :
    let u0 := evalUBasis B (rQ : ℝ) (m0Q : ℝ)
    let u0' := evalU' B.powersQ B.mMax (B.thetaAt (rQ : ℝ)) (hRho (rQ : ℝ)) (m0Q : ℝ)
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁a
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁a) ∧
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁b
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀a c₁b) ∧
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁a
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁a) ∧
    (if strict then E < tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁b
     else E ≤ tangentRelaxedMargin (evalUBasis B (rQ : ℝ)) dv.toR (m0Q : ℝ) u0 u0' c₀b c₁b) := by
  unfold dualCorners4Sub_ok at hok
  have hp3 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have h00_sub_ok := bIfStrict_ok_imp hp1.1
  have h00_ok := (bSub_ok_imp h00_sub_ok).1
  have hs00 := bSub_ok_imp h00_ok
  have htan00 := bAdd_ok_imp hs00.2
  have hm00 := bMul_ok_imp htan00.2
  have hbu0_ok : bu0.ok = true := htan00.1
  have hbu0'_ok : bu0'.ok = true := hm00.1
  have hbt2_ok : bt2.ok = true := by
    rw [hbu0_eq] at hbu0_ok
    unfold bEvalUOfT2 at hbu0_ok
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hbu0_ok).1).2).1
  have hr_mem : (ratIntervalOfQ rQ rQ).mem (rQ : ℝ) := ratIntervalOfQ_mem le_rfl le_rfl
  have hTh : List.Forall₂ Ball48.contains bTh (B.thetaAt (rQ : ℝ)) := by
    rw [hbTh_eq]; exact thetaEnclosure_sound B (ratIntervalOfQ rQ rQ) hr_mem hband (hbTh_eq ▸ hbTh)
  have hbH_ok : (bHRho (ratIntervalOfQ rQ rQ).toBall).ok = true := by
    rw [hbt2_eq] at hbt2_ok; exact bEvalUT2_bH_ok hbt2_ok
  have hr_ball_ok : (ratIntervalOfQ rQ rQ).toBall.ok = true := by
    unfold bHRho at hbH_ok
    exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp hbH_ok).1).1))).1).2
  have hbH : (bHRho (ratIntervalOfQ rQ rQ).toBall).contains (hRho (rQ : ℝ)) :=
    bHRho_sound ((ratIntervalOfQ rQ rQ).toBall_sound hr_mem hr_ball_ok) hr_abs hbH_ok
  have ht2 : bt2.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rQ : ℝ)) (hRho (rQ : ℝ))) := by
    rw [hbt2_eq]; simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hTh hbH (hbt2_eq ▸ hbt2_ok)
  have hbu0 : bu0.contains (evalUBasis B (rQ : ℝ) (m0Q : ℝ)) := by
    rw [hbu0_eq]; simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalU_point_sound' B hTh ht2 hm0_nn (hbu0_eq ▸ hbu0_ok)
  have hbu0' : bu0'.contains (evalU' B.powersQ B.mMax (B.thetaAt (rQ : ℝ)) (hRho (rQ : ℝ)) (m0Q : ℝ)) := by
    rw [hbu0'_eq]
    have hbm_ok : (bOfRatQ m0Q).ok = true := by
      rw [hbu0'_eq] at hbu0'_ok
      unfold bEvalU'OfT2 at hbu0'_ok
      exact (bMul_ok_imp (bSub_ok_imp (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hbu0'_ok).1).2).2).2).2
    simpa [MidRhoBasis.powersQ] using bEvalU'OfT2_sound B.powers B.mMax hTh ht2 (bOfRatQ_sound hbm_ok) hm0_nn (hbu0'_eq ▸ hbu0'_ok)
  have hc0a1 : (c₀a : ℝ) ≤ 1 := le_trans hc0ab hc0b1
  have hc0b0 : 0 ≤ (c₀b : ℝ) := le_trans hc0a0 hc0ab
  have hc1a1 : (c₁a : ℝ) ≤ 1 := le_trans hc1ab hc1b1
  have hc1b0 : 0 ≤ (c₁b : ℝ) := le_trans hc1a0 hc1ab
  exact ⟨
    dualCornerMarginSub_sound B hTh ht2 hbu0 hbu0' hbErr rfl hc0a0 hc0a1 hc1a0 hc1a1 dv strict hp1.1,
    dualCornerMarginSub_sound B hTh ht2 hbu0 hbu0' hbErr rfl hc0a0 hc0a1 hc1b0 hc1b1 dv strict hp1.2,
    dualCornerMarginSub_sound B hTh ht2 hbu0 hbu0' hbErr rfl hc0b0 hc0b1 hc1a0 hc1a1 dv strict hp2.2,
    dualCornerMarginSub_sound B hTh ht2 hbu0 hbu0' hbErr rfl hc0b0 hc0b1 hc1b0 hc1b1 dv strict hp3.2⟩

private lemma bAbsMax_ok_imp {a : Ball48} (hok : (bAbsMax a).ok = true) : a.ok = true := by
  unfold bAbsMax at hok
  split_ifs at hok with hbad
  have h1 : Bool.and a.ok (Nat.ble a.rad a.mid) = true := by simpa [Bool.not_eq_true'] using hbad
  exact ((Bool.and_eq_true _ _).mp h1).1

private lemma tangentRelaxedMargin_ge_four_corners
    {U : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) U)
    (dv : DualVec7R) (he0A : 0 ≤ dv.e0A) (he0B : 0 ≤ dv.e0B) (he1A : 0 ≤ dv.e1A) (he1B : 0 ≤ dv.e1B)
    {m₀ u0 u0' c0a c0b c1a c1b c0 c1 : ℝ}
    (hc0a_0 : 0 ≤ c0a) (hc0b_1 : c0b ≤ 1) (hc0_lo : c0a ≤ c0) (hc0_hi : c0 ≤ c0b)
    (hc1a_0 : 0 ≤ c1a) (hc1b_1 : c1b ≤ 1) (hc1_lo : c1a ≤ c1) (hc1_hi : c1 ≤ c1b) :
    let t0 := if c0a = c0b then 0 else (c0 - c0a) / (c0b - c0a)
    let t1 := if c1a = c1b then 0 else (c1 - c1a) / (c1b - c1a)
    (1 - t0) * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1a +
      (1 - t0) * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1b +
      t0 * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1a +
      t0 * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1b ≤
      tangentRelaxedMargin U dv m₀ u0 u0' c0 c1 := by
  intro t0 t1
  have ht0_bds : 0 ≤ t0 ∧ t0 ≤ 1 ∧ c0 = (1 - t0) * c0a + t0 * c0b := by
    by_cases h : c0a = c0b
    · subst h; have : c0 = c0a := le_antisymm hc0_hi hc0_lo; subst this
      simp [t0]
    · have hlt : c0a < c0b := lt_of_le_of_ne (le_trans hc0_lo hc0_hi) h
      have hden : 0 < c0b - c0a := sub_pos.mpr hlt
      have ht : t0 = (c0 - c0a) / (c0b - c0a) := by simp [t0, h]
      refine ⟨by rw [ht]; exact div_nonneg (sub_nonneg.mpr hc0_lo) hden.le,
        by rw [ht]; exact (div_le_one hden).mpr (by linarith),
        by rw [ht]; field_simp [hden.ne']; ring⟩
  have ht1_bds : 0 ≤ t1 ∧ t1 ≤ 1 ∧ c1 = (1 - t1) * c1a + t1 * c1b := by
    by_cases h : c1a = c1b
    · subst h; have : c1 = c1a := le_antisymm hc1_hi hc1_lo; subst this
      simp [t1]
    · have hlt : c1a < c1b := lt_of_le_of_ne (le_trans hc1_lo hc1_hi) h
      have hden : 0 < c1b - c1a := sub_pos.mpr hlt
      have ht : t1 = (c1 - c1a) / (c1b - c1a) := by simp [t1, h]
      refine ⟨by rw [ht]; exact div_nonneg (sub_nonneg.mpr hc1_lo) hden.le,
        by rw [ht]; exact (div_le_one hden).mpr (by linarith),
        by rw [ht]; field_simp [hden.ne']; ring⟩
  rcases ht0_bds with ⟨ht0_0, ht0_1, hc0_eq⟩
  rcases ht1_bds with ⟨ht1_0, ht1_1, hc1_eq⟩
  have h1t0 : 0 ≤ 1 - t0 := sub_nonneg.mpr ht0_1
  have h1t1 : 0 ≤ 1 - t1 := sub_nonneg.mpr ht1_1
  have hc0a_mem : c0a ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0a_0, le_trans (le_trans hc0_lo hc0_hi) hc0b_1⟩
  have hc0b_mem : c0b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hc0a_0 (le_trans hc0_lo hc0_hi), hc0b_1⟩
  have hc1a_mem : c1a ∈ Set.Icc (0 : ℝ) 1 := ⟨hc1a_0, le_trans (le_trans hc1_lo hc1_hi) hc1b_1⟩
  have hc1b_mem : c1b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hc1a_0 (le_trans hc1_lo hc1_hi), hc1b_1⟩
  have h1c0a_mem : 1 - c0a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc0a_mem.2], by linarith [hc0a_mem.1]⟩
  have h1c0b_mem : 1 - c0b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc0b_mem.2], by linarith [hc0b_mem.1]⟩
  have h1c1a_mem : 1 - c1a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc1a_mem.2], by linarith [hc1a_mem.1]⟩
  have h1c1b_mem : 1 - c1b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc1b_mem.2], by linarith [hc1b_mem.1]⟩
  have hU_c0 : (1 - t0) * U c0a + t0 * U c0b ≤ U c0 := by
    have h := hconc.2 hc0a_mem hc0b_mem h1t0 ht0_0 (by ring)
    simpa [smul_eq_mul, ← hc0_eq] using h
  have hU_1c0 : (1 - t0) * U (1 - c0a) + t0 * U (1 - c0b) ≤ U (1 - c0) := by
    have h := hconc.2 h1c0a_mem h1c0b_mem h1t0 ht0_0 (by ring)
    have hid : (1 - t0) * (1 - c0a) + t0 * (1 - c0b) = 1 - c0 := by rw [hc0_eq]; ring
    simpa [smul_eq_mul, hid] using h
  have hU_c1 : (1 - t1) * U c1a + t1 * U c1b ≤ U c1 := by
    have h := hconc.2 hc1a_mem hc1b_mem h1t1 ht1_0 (by ring)
    simpa [smul_eq_mul, ← hc1_eq] using h
  have hU_1c1 : (1 - t1) * U (1 - c1a) + t1 * U (1 - c1b) ≤ U (1 - c1) := by
    have h := hconc.2 h1c1a_mem h1c1b_mem h1t1 ht1_0 (by ring)
    have hid : (1 - t1) * (1 - c1a) + t1 * (1 - c1b) = 1 - c1 := by rw [hc1_eq]; ring
    simpa [smul_eq_mul, hid] using h
  have hw0A := mul_le_mul_of_nonneg_left hU_c0 he0A
  have hw0B := mul_le_mul_of_nonneg_left hU_1c0 he0B
  have hw1A := mul_le_mul_of_nonneg_left hU_c1 he1A
  have hw1B := mul_le_mul_of_nonneg_left hU_1c1 he1B
  have he0A_id : (1 - t0) * (1 - t1) * (U c0a - c0a) + (1 - t0) * t1 * (U c0a - c0a) +
      t0 * (1 - t1) * (U c0b - c0b) + t0 * t1 * (U c0b - c0b) =
      ((1 - t0) * U c0a + t0 * U c0b) - c0 := by rw [hc0_eq]; ring
  have he0B_id : (1 - t0) * (1 - t1) * (U (1 - c0a) - (1 - c0a)) + (1 - t0) * t1 * (U (1 - c0a) - (1 - c0a)) +
      t0 * (1 - t1) * (U (1 - c0b) - (1 - c0b)) + t0 * t1 * (U (1 - c0b) - (1 - c0b)) =
      ((1 - t0) * U (1 - c0a) + t0 * U (1 - c0b)) - (1 - c0) := by rw [hc0_eq]; ring
  have he1A_id : (1 - t0) * (1 - t1) * (U c1a - c1a) + (1 - t0) * t1 * (U c1b - c1b) +
      t0 * (1 - t1) * (U c1a - c1a) + t0 * t1 * (U c1b - c1b) =
      ((1 - t1) * U c1a + t1 * U c1b) - c1 := by rw [hc1_eq]; ring
  have he1B_id : (1 - t0) * (1 - t1) * (U (1 - c1a) - (1 - c1a)) + (1 - t0) * t1 * (U (1 - c1b) - (1 - c1b)) +
      t0 * (1 - t1) * (U (1 - c1a) - (1 - c1a)) + t0 * t1 * (U (1 - c1b) - (1 - c1b)) =
      ((1 - t1) * U (1 - c1a) + t1 * U (1 - c1b)) - (1 - c1) := by rw [hc1_eq]; ring
  have hlin_eq :
      (1 - t0) * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1a +
        (1 - t0) * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0a c1b +
        t0 * (1 - t1) * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1a +
        t0 * t1 * tangentRelaxedMargin U dv m₀ u0 u0' c0b c1b =
      dv.b + dv.a0 * c0 + dv.a1 * c1 +
        dv.e0A * (((1 - t0) * U c0a + t0 * U c0b) - c0) +
        dv.e0B * (((1 - t0) * U (1 - c0a) + t0 * U (1 - c0b)) - (1 - c0)) +
        dv.e1A * (((1 - t1) * U c1a + t1 * U c1b) - c1) +
        dv.e1B * (((1 - t1) * U (1 - c1a) + t1 * U (1 - c1b)) - (1 - c1)) -
        (u0 + u0' * ((c0 + c1) / 2 - m₀)) := by
    unfold tangentRelaxedMargin dualObjR
    rw [← he0A_id, ← he0B_id, ← he1A_id, ← he1B_id, hc0_eq, hc1_eq]
    ring
  rw [hlin_eq]
  unfold tangentRelaxedMargin dualObjR
  linarith [hw0A, hw0B, hw1A, hw1B]

private def box4CrossErrBall (B : MidRhoBasis) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ) (bThLo bThHi : List Ball48) (bt2Lo bt2Hi : Ball48) : Ball48 :=
  let bc0 := (ratIntervalOfQ c₀a c₀b).toBall
  let bc1 := (ratIntervalOfQ c₁a c₁b).toBall
  let b1mc0 := bSub b1 bc0
  let b1mc1 := bSub b1 bc1
  let bDiffU := fun bx : Ball48 =>
    bSub (bEvalUOfT2 B.powers B.mMax bThHi bt2Hi bx) (bEvalUOfT2 B.powers B.mMax bThLo bt2Lo bx)
  let bCrossSum :=
    bAdd
      (bAdd (bMul (bOfRatQ (dvHi.e0A - dvLo.e0A)) (bDiffU bc0))
            (bMul (bOfRatQ (dvHi.e0B - dvLo.e0B)) (bDiffU b1mc0)))
      (bAdd (bMul (bOfRatQ (dvHi.e1A - dvLo.e1A)) (bDiffU bc1))
            (bMul (bOfRatQ (dvHi.e1B - dvLo.e1B)) (bDiffU b1mc1)))
  bMul (bOfRatQ (1 / 4)) (bAbsMax bCrossSum)

private def box4HRhoErrBall (rLo rHi : ℚ) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ) : Ball48 :=
  let bc0 := (ratIntervalOfQ c₀a c₀b).toBall
  let bc1 := (ratIntervalOfQ c₁a c₁b).toBall
  let bE0 := bHull (bOfRatQ (dvLo.e0A + dvLo.e0B)) (bOfRatQ (dvHi.e0A + dvHi.e0B))
  let bE1 := bHull (bOfRatQ (dvLo.e1A + dvLo.e1B)) (bOfRatQ (dvHi.e1A + dvHi.e1B))
  let bM := bDiv (bAdd bc0 bc1) b2
  let bD := bDiv (bSub bc1 bc0) b2
  let bCh := bMul (bOfRatQ 4)
    (bSub
      (bAdd (bMul (bSub (bAdd bE0 bE1) b1) (bMul bM (bSub b1 bM)))
            (bMul (bMul (bSub bE1 bE0) (bSub b1 (bMul b2 bM))) bD))
      (bMul (bAdd bE0 bE1) (bMul bD bD)))
  let bpA := bOfRatQ ((1 + rLo) / 2)
  let bdB := bOfRatQ ((1 - rHi) / 2)
  let bSagH := bMul (bOfRatQ (((rHi - rLo) * (rHi - rLo)) / 256))
    (bAdd (bDiv b1 (bMul bpA (bSqrt bpA))) (bDiv b1 (bMul bdB (bSqrt bdB))))
  bMul (bAbsMax bCh) bSagH

private def box4QuadErrBall (B : MidRhoBasis) (rLo rHi : ℚ) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ) : Ball48 :=
  match B.coefs with
  | .lin _ _ => b0
  | .quad a b d =>
    let bc0 := (ratIntervalOfQ c₀a c₀b).toBall
    let bc1 := (ratIntervalOfQ c₁a c₁b).toBall
    let b1mc0 := bSub b1 bc0
    let b1mc1 := bSub b1 bc1
    let bM := bDiv (bAdd bc0 bc1) b2
    let bDCoefs := ((a.zip b).zip d).map (fun p : ((Int × Nat) × (Int × Nat)) × (Int × Nat) => bOfRat p.2.1 p.2.2)
    let bt2D := bEvalUT2 B.powers B.mMax bDCoefs (bOfRatQ (1 / 2))
    let bPhiD := fun bx : Ball48 => bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D bx) bx
    let bE0A := bHull (bOfRatQ dvLo.e0A) (bOfRatQ dvHi.e0A)
    let bE0B := bHull (bOfRatQ dvLo.e0B) (bOfRatQ dvHi.e0B)
    let bE1A := bHull (bOfRatQ dvLo.e1A) (bOfRatQ dvHi.e1A)
    let bE1B := bHull (bOfRatQ dvLo.e1B) (bOfRatQ dvHi.e1B)
    let bPhiTerm := bSub
      (bAdd (bAdd (bMul bE0A (bPhiD bc0)) (bMul bE0B (bPhiD b1mc0)))
            (bAdd (bMul bE1A (bPhiD bc1)) (bMul bE1B (bPhiD b1mc1))))
      (bPhiD bM)
    let ratio := (rHi - rLo) / (B.rhoHiQ - B.rhoLoQ)
    bMul (bOfRatQ (ratio * ratio)) (bAbsMax bPhiTerm)

private def box4InterpErrBall (B : MidRhoBasis) (rLo rHi : ℚ) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ) (bThLo bThHi : List Ball48) (bt2Lo bt2Hi : Ball48) : Ball48 :=
  let bCrossErr := box4CrossErrBall B dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi
  let bHRhoErr := box4HRhoErrBall rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b
  let bQuadErr := box4QuadErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b
  bAdd bCrossErr (bAdd bHRhoErr bQuadErr)

private lemma box4QuadErr_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ)
    {ρ t c₀ c₁ : ℝ}
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_eq : ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc0_0 : 0 ≤ c₀) (hc0_1 : c₀ ≤ 1) (hc1_0 : 0 ≤ c₁) (hc1_1 : c₁ ≤ 1)
    (hbc0 : (ratIntervalOfQ c₀a c₀b).toBall.contains c₀)
    (hbc1 : (ratIntervalOfQ c₁a c₁b).toBall.contains c₁)
    (hb1mc0 : (bSub b1 (ratIntervalOfQ c₀a c₀b).toBall).contains (1 - c₀))
    (hb1mc1 : (bSub b1 (ratIntervalOfQ c₁a c₁b).toBall).contains (1 - c₁))
    (hQuad_ok : (box4QuadErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b).ok = true)
    (hQuadCoefs_ok : (match B.coefs with
      | .lin _ _ => true
      | .quad a b d => (((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)).all (·.ok)) = true) :
    let dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
    let m_c : ℝ := (c₀ + c₁) / 2
    ∃ E_quad : ℝ,
      (box4QuadErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b).contains E_quad ∧
      -(dv_t.e0A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₀ -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₀ +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₀)) +
        dv_t.e0B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₀) -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₀) +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₀))) +
        dv_t.e1A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₁ -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₁ +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₁)) +
        dv_t.e1B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₁) -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₁) +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₁))) -
        (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) m_c -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) m_c +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) m_c))) ≤ E_quad := by
  intro dv_t m_c
  unfold box4QuadErrBall at hQuad_ok ⊢
  dsimp only at hQuad_ok ⊢
  cases hcoef : B.coefs with
  | lin thLo thHi =>
    simp only
    refine ⟨0, b0_sound, ?_⟩
    have hth := thetaAt_lin_eq B thLo thHi hcoef hband hρ_eq
    have hlen := thetaAt_length_eq B (rLo : ℝ) (rHi : ℝ)
    have hlin : ∀ x, evalUTheta B.powersQ B.mMax (B.thetaAt ρ) x =
        (1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) x +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) x := fun x => by
      rw [hth]; exact evalUTheta_zipWith_linear B.powersQ B.mMax (1 - t) t hlen x
    simp [hlin]
  | quad a b d =>
    simp only [hcoef] at hQuad_ok hQuadCoefs_ok ⊢
    set dCoefs := ((a.zip b).zip d).map (fun p => p.2)
    set bDCoefs := ((a.zip b).zip d).map (fun p : ((Int × Nat) × (Int × Nat)) × (Int × Nat) => bOfRat p.2.1 p.2.2)
    set bt2D := bEvalUT2 B.powers B.mMax bDCoefs (bOfRatQ (1 / 2))
    set bM := bDiv (bAdd (ratIntervalOfQ c₀a c₀b).toBall (ratIntervalOfQ c₁a c₁b).toBall) b2
    have hq_mul := bMul_ok_imp hQuad_ok
    have hPhi_abs_ok := hq_mul.2
    have hPhiTerm_ok := bAbsMax_ok_imp hPhi_abs_ok
    have hpt_sub := bSub_ok_imp hPhiTerm_ok
    have hpt_add := bAdd_ok_imp hpt_sub.1
    have hptL := bAdd_ok_imp hpt_add.1
    have hptR := bAdd_ok_imp hpt_add.2
    have hbt2D_ok : bt2D.ok = true := by
      have h := (bSub_ok_imp hpt_sub.2).1
      unfold bEvalUOfT2 at h
      exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).1).2).1
    have hD_all : bDCoefs.all (·.ok) = true := hQuadCoefs_ok
    have hD_f2 : List.Forall₂ Ball48.contains bDCoefs (dCoefs.map pairToReal) := by
      dsimp [bDCoefs, dCoefs] at hD_all ⊢
      clear hq_mul hPhi_abs_ok hPhiTerm_ok hpt_sub hpt_add hptL hptR hbt2D_ok hQuad_ok
      generalize ((a.zip b).zip d) = xs at hD_all ⊢
      revert hD_all
      induction xs with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hD_all
        simp only [List.map_cons, List.all_cons, Bool.and_eq_true, List.forall₂_cons] at hD_all ⊢
        exact ⟨(bOfRat_sound hd.2.1 hd.2.2 hD_all.1).2, ih hD_all.2⟩
    have hbHalf_ok : (bOfRatQ (1 / 2)).ok = true := bEvalUT2_bH_ok hbt2D_ok
    have hbHalf_c : (bOfRatQ (1 / 2)).contains (1 / 2 : ℝ) := by
      simpa using bOfRatQ_sound hbHalf_ok
    have ht2D_c : bt2D.contains
        (evalUT2 B.powersQ B.mMax (dCoefs.map pairToReal) (1 / 2)) := by
      simpa [bt2D, MidRhoBasis.powersQ] using
        bEvalUT2_sound B.powers B.mMax hD_f2 hbHalf_c hbt2D_ok
    have hPhi_pt : ∀ {bx : Ball48} {x : ℝ}, bx.contains x → 0 ≤ x →
        (bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D bx) bx).ok = true →
        (bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D bx) bx).contains
          (evalUTheta B.powersQ B.mMax (dCoefs.map pairToReal) x) := by
      intro bx x hbx hx0 hsub_ok
      have hu := bEvalUOfT2_sound B.powers B.mMax hD_f2 ht2D_c hbx hx0 (bSub_ok_imp hsub_ok).1
      have hs := bSub_sound hu hbx hsub_ok
      unfold evalUTheta
      simpa [MidRhoBasis.powersQ] using hs
    have hM_nn : 0 ≤ m_c := by dsimp [m_c]; linarith
    have hM_c' : bM.contains m_c := by
      have hbm_ok : bM.ok = true := (bSub_ok_imp hpt_sub.2).2
      exact (bDiv_sound (bAdd_sound hbc0 hbc1 (bDiv_ok_imp hbm_ok).1) b2_sound hbm_ok).2
    have hPhi_c0 := hPhi_pt hbc0 hc0_0 (bMul_ok_imp hptL.1).2
    have hPhi_1c0 := hPhi_pt hb1mc0 (sub_nonneg.mpr hc0_1) (bMul_ok_imp hptL.2).2
    have hPhi_c1 := hPhi_pt hbc1 hc1_0 (bMul_ok_imp hptR.1).2
    have hPhi_1c1 := hPhi_pt hb1mc1 (sub_nonneg.mpr hc1_1) (bMul_ok_imp hptR.2).2
    have hPhi_m := hPhi_pt hM_c' hM_nn hpt_sub.2
    have he0A_imp := bHull_ok_imp (bMul_ok_imp hptL.1).1
    have he0B_imp := bHull_ok_imp (bMul_ok_imp hptL.2).1
    have he1A_imp := bHull_ok_imp (bMul_ok_imp hptR.1).1
    have he1B_imp := bHull_ok_imp (bMul_ok_imp hptR.2).1
    have he0A_c : (bHull (bOfRatQ dvLo.e0A) (bOfRatQ dvHi.e0A)).contains dv_t.e0A := by
      have heq : dv_t.e0A = (1 - t) * (dvLo.e0A : ℝ) + t * (dvHi.e0A : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex (bOfRatQ_sound he0A_imp.1) (bOfRatQ_sound he0A_imp.2.1)
        ht0 ht1 (bMul_ok_imp hptL.1).1
    have he0B_c : (bHull (bOfRatQ dvLo.e0B) (bOfRatQ dvHi.e0B)).contains dv_t.e0B := by
      have heq : dv_t.e0B = (1 - t) * (dvLo.e0B : ℝ) + t * (dvHi.e0B : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex (bOfRatQ_sound he0B_imp.1) (bOfRatQ_sound he0B_imp.2.1)
        ht0 ht1 (bMul_ok_imp hptL.2).1
    have he1A_c : (bHull (bOfRatQ dvLo.e1A) (bOfRatQ dvHi.e1A)).contains dv_t.e1A := by
      have heq : dv_t.e1A = (1 - t) * (dvLo.e1A : ℝ) + t * (dvHi.e1A : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex (bOfRatQ_sound he1A_imp.1) (bOfRatQ_sound he1A_imp.2.1)
        ht0 ht1 (bMul_ok_imp hptR.1).1
    have he1B_c : (bHull (bOfRatQ dvLo.e1B) (bOfRatQ dvHi.e1B)).contains dv_t.e1B := by
      have heq : dv_t.e1B = (1 - t) * (dvLo.e1B : ℝ) + t * (dvHi.e1B : ℝ) := by
        dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]
      rw [heq]
      exact bHull_sound_convex (bOfRatQ_sound he1B_imp.1) (bOfRatQ_sound he1B_imp.2.1)
        ht0 ht1 (bMul_ok_imp hptR.2).1
    set dReal := dCoefs.map pairToReal
    set S_Phi : ℝ :=
      dv_t.e0A * evalUTheta B.powersQ B.mMax dReal c₀ +
      dv_t.e0B * evalUTheta B.powersQ B.mMax dReal (1 - c₀) +
      dv_t.e1A * evalUTheta B.powersQ B.mMax dReal c₁ +
      dv_t.e1B * evalUTheta B.powersQ B.mMax dReal (1 - c₁) -
      evalUTheta B.powersQ B.mMax dReal m_c
    have hPhiTerm_c : (bSub
        (bAdd (bAdd (bMul (bHull (bOfRatQ dvLo.e0A) (bOfRatQ dvHi.e0A))
                      (bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D (ratIntervalOfQ c₀a c₀b).toBall)
                            (ratIntervalOfQ c₀a c₀b).toBall))
                    (bMul (bHull (bOfRatQ dvLo.e0B) (bOfRatQ dvHi.e0B))
                      (bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D (bSub b1 (ratIntervalOfQ c₀a c₀b).toBall))
                            (bSub b1 (ratIntervalOfQ c₀a c₀b).toBall))))
              (bAdd (bMul (bHull (bOfRatQ dvLo.e1A) (bOfRatQ dvHi.e1A))
                      (bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D (ratIntervalOfQ c₁a c₁b).toBall)
                            (ratIntervalOfQ c₁a c₁b).toBall))
                    (bMul (bHull (bOfRatQ dvLo.e1B) (bOfRatQ dvHi.e1B))
                      (bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D (bSub b1 (ratIntervalOfQ c₁a c₁b).toBall))
                            (bSub b1 (ratIntervalOfQ c₁a c₁b).toBall)))))
        (bSub (bEvalUOfT2 B.powers B.mMax bDCoefs bt2D bM) bM)).contains S_Phi := by
      have hL1 := bAdd_sound (bMul_sound he0A_c hPhi_c0 hptL.1) (bMul_sound he0B_c hPhi_1c0 hptL.2) hpt_add.1
      have hR1 := bAdd_sound (bMul_sound he1A_c hPhi_c1 hptR.1) (bMul_sound he1B_c hPhi_1c1 hptR.2) hpt_add.2
      convert bSub_sound (bAdd_sound hL1 hR1 hpt_sub.1) hPhi_m hPhiTerm_ok using 1; dsimp [S_Phi]; ring
    obtain ⟨M_Phi, hM_Phi_c, hM_Phi_ge⟩ := bAbsMax_sound hPhiTerm_c hPhi_abs_ok
    set ratio : ℚ := (rHi - rLo) / (B.rhoHiQ - B.rhoLoQ)
    set ratioR : ℝ := ((rHi : ℝ) - (rLo : ℝ)) / (B.rhoHiR - B.rhoLoR)
    have hratio_eq : (ratio : ℝ) = ratioR := by
      dsimp [ratio, ratioR]
      unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
      push_cast; rfl
    have hAlphaMax_c : (bOfRatQ (ratio * ratio)).contains (ratioR * ratioR) := by
      have h := bOfRatQ_sound hq_mul.1
      push_cast at h
      rwa [hratio_eq] at h
    refine ⟨ratioR * ratioR * M_Phi, bMul_sound hAlphaMax_c hM_Phi_c hQuad_ok, ?_⟩
    set hw := (B.rhoHiR - B.rhoLoR) / 2
    set mid := (B.rhoLoR + B.rhoHiR) / 2
    set sLo := ((rLo : ℝ) - mid) / hw
    set sHi := ((rHi : ℝ) - mid) / hw
    set α := t * (1 - t) * (sHi - sLo) ^ 2
    have hth_q := thetaAt_quad_eq B a b d hcoef hband hρ_eq
    dsimp only at hth_q
    have hdReal_eq : dReal = ((a.zip b).zip d).map (fun p => pairToReal p.2) := by
      dsimp [dReal, dCoefs]
      simp [List.map_map, Function.comp_def]
    rw [← hdReal_eq] at hth_q
    have hlen_th : (B.thetaAt (rLo : ℝ)).length = (B.thetaAt (rHi : ℝ)).length :=
      thetaAt_length_eq B (rLo : ℝ) (rHi : ℝ)
    have hlen_d : (List.zipWith (fun x y => (1 - t) * x + t * y)
        (B.thetaAt (rLo : ℝ)) (B.thetaAt (rHi : ℝ))).length = dReal.length := by
      unfold MidRhoBasis.thetaAt
      rw [hcoef]
      simp [dReal, dCoefs]
    have hdiff_x : ∀ x,
        evalUTheta B.powersQ B.mMax (B.thetaAt ρ) x -
          ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) x +
            t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) x) =
          -α * evalUTheta B.powersQ B.mMax dReal x := by
      intro x
      rw [hth_q]
      have h1 := evalUTheta_zipWith_linear B.powersQ B.mMax 1 (-α) hlen_d x
      have h2 : List.zipWith (fun x y => 1 * x + (-α) * y)
          (List.zipWith (fun x y => (1 - t) * x + t * y)
            (B.thetaAt (rLo : ℝ)) (B.thetaAt (rHi : ℝ))) dReal =
          List.zipWith (fun x y => x - α * y)
            (List.zipWith (fun x y => (1 - t) * x + t * y)
              (B.thetaAt (rLo : ℝ)) (B.thetaAt (rHi : ℝ))) dReal := by
        refine congrArg (fun f => List.zipWith f _ dReal) (funext fun p => funext fun q => by ring)
      rw [← h2, h1, evalUTheta_zipWith_linear B.powersQ B.mMax (1 - t) t hlen_th x]
      dsimp [dReal, dCoefs]
      ring
    rw [hdiff_x c₀, hdiff_x (1 - c₀), hdiff_x c₁, hdiff_x (1 - c₁), hdiff_x m_c]
    have hsimp_lhs :
        -(dv_t.e0A * (-α * evalUTheta B.powersQ B.mMax dReal c₀) +
          dv_t.e0B * (-α * evalUTheta B.powersQ B.mMax dReal (1 - c₀)) +
          dv_t.e1A * (-α * evalUTheta B.powersQ B.mMax dReal c₁) +
          dv_t.e1B * (-α * evalUTheta B.powersQ B.mMax dReal (1 - c₁)) -
          (-α * evalUTheta B.powersQ B.mMax dReal m_c)) = α * S_Phi := by
      dsimp [S_Phi]; ring
    rw [hsimp_lhs]
    have hhw_ne : B.rhoHiR - B.rhoLoR ≠ 0 := (sub_pos.mpr hband).ne'
    have hα_eq : α = 4 * (t * (1 - t)) * (ratioR * ratioR) := by
      dsimp [α, sLo, sHi, hw, ratioR]
      field_simp [hhw_ne]
      ring
    have hα_nn : 0 ≤ α := by
      rw [hα_eq]
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht0 (sub_nonneg.mpr ht1))) (mul_self_nonneg _)
    have hα_le : α ≤ ratioR * ratioR := by
      rw [hα_eq]
      have hsq_nn : 0 ≤ ratioR * ratioR := mul_self_nonneg _
      have ht1t_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2)]
      have h4 : 4 * (t * (1 - t)) ≤ 1 := by linarith only [ht1t_le]
      calc 4 * (t * (1 - t)) * (ratioR * ratioR)
          ≤ 1 * (ratioR * ratioR) := mul_le_mul_of_nonneg_right h4 hsq_nn
        _ = ratioR * ratioR := one_mul _
    have h1 : α * S_Phi ≤ α * M_Phi :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hM_Phi_ge) hα_nn
    have h2 : α * M_Phi ≤ (ratioR * ratioR) * M_Phi :=
      mul_le_mul_of_nonneg_right hα_le (le_trans (abs_nonneg _) hM_Phi_ge)
    exact le_trans h1 h2

private lemma box4CrossErr_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ) (bThLo bThHi : List Ball48) (bt2Lo bt2Hi : Ball48)
    {t c₀ c₁ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc0_0 : 0 ≤ c₀) (hc0_1 : c₀ ≤ 1) (hc1_0 : 0 ≤ c₁) (hc1_1 : c₁ ≤ 1)
    (hThLo : List.Forall₂ Ball48.contains bThLo (B.thetaAt (rLo : ℝ)))
    (hThHi : List.Forall₂ Ball48.contains bThHi (B.thetaAt (rHi : ℝ)))
    (ht2Lo : bt2Lo.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ))))
    (ht2Hi : bt2Hi.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ))))
    (hbc0 : (ratIntervalOfQ c₀a c₀b).toBall.contains c₀)
    (hbc1 : (ratIntervalOfQ c₁a c₁b).toBall.contains c₁)
    (hb1mc0 : (bSub b1 (ratIntervalOfQ c₀a c₀b).toBall).contains (1 - c₀))
    (hb1mc1 : (bSub b1 (ratIntervalOfQ c₁a c₁b).toBall).contains (1 - c₁))
    (hCross_ok : (box4CrossErrBall B dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi).ok = true) :
    let S_cross : ℝ :=
      ((dvHi.e0A : ℝ) - (dvLo.e0A : ℝ)) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
      ((dvHi.e0B : ℝ) - (dvLo.e0B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
      ((dvHi.e1A : ℝ) - (dvLo.e1A : ℝ)) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
      ((dvHi.e1B : ℝ) - (dvLo.e1B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁))
    ∃ E_cross : ℝ,
      (box4CrossErrBall B dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi).contains E_cross ∧
      t * (1 - t) * S_cross ≤ E_cross := by
  intro S_cross
  unfold box4CrossErrBall at hCross_ok ⊢
  dsimp only at hCross_ok ⊢
  have hCross_mul := bMul_ok_imp hCross_ok
  have hCross_abs_ok := hCross_mul.2
  have hCrossSum_ok := bAbsMax_ok_imp hCross_abs_ok
  have hcs1 := bAdd_ok_imp hCrossSum_ok
  have hcsL := bAdd_ok_imp hcs1.1
  have hcsR := bAdd_ok_imp hcs1.2
  have hdiff0A_ok := (bMul_ok_imp hcsL.1).2
  have hdiff0B_ok := (bMul_ok_imp hcsL.2).2
  have hdiff1A_ok := (bMul_ok_imp hcsR.1).2
  have hdiff1B_ok := (bMul_ok_imp hcsR.2).2
  have h0A := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hbc0 hc0_0 (bSub_ok_imp hdiff0A_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hbc0 hc0_0 (bSub_ok_imp hdiff0A_ok).2)
    hdiff0A_ok
  have h0B := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hb1mc0 (by linarith) (bSub_ok_imp hdiff0B_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hb1mc0 (by linarith) (bSub_ok_imp hdiff0B_ok).2)
    hdiff0B_ok
  have h1A := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hbc1 hc1_0 (bSub_ok_imp hdiff1A_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hbc1 hc1_0 (bSub_ok_imp hdiff1A_ok).2)
    hdiff1A_ok
  have h1B := bSub_sound
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThHi ht2Hi hb1mc1 (by linarith) (bSub_ok_imp hdiff1B_ok).1)
    (by simpa [evalUBasis, MidRhoBasis.powersQ] using bEvalUOfT2_sound B.powers B.mMax hThLo ht2Lo hb1mc1 (by linarith) (bSub_ok_imp hdiff1B_ok).2)
    hdiff1B_ok
  have m0A := bMul_sound (by simpa using bOfRatQ_sound (bMul_ok_imp hcsL.1).1) h0A hcsL.1
  have m0B := bMul_sound (by simpa using bOfRatQ_sound (bMul_ok_imp hcsL.2).1) h0B hcsL.2
  have m1A := bMul_sound (by simpa using bOfRatQ_sound (bMul_ok_imp hcsR.1).1) h1A hcsR.1
  have m1B := bMul_sound (by simpa using bOfRatQ_sound (bMul_ok_imp hcsR.2).1) h1B hcsR.2
  have hCrossSum_c : (bAdd
      (bAdd (bMul (bOfRatQ (dvHi.e0A - dvLo.e0A))
              (bSub (bEvalUOfT2 B.powers B.mMax bThHi bt2Hi (ratIntervalOfQ c₀a c₀b).toBall)
                    (bEvalUOfT2 B.powers B.mMax bThLo bt2Lo (ratIntervalOfQ c₀a c₀b).toBall)))
            (bMul (bOfRatQ (dvHi.e0B - dvLo.e0B))
              (bSub (bEvalUOfT2 B.powers B.mMax bThHi bt2Hi (bSub b1 (ratIntervalOfQ c₀a c₀b).toBall))
                    (bEvalUOfT2 B.powers B.mMax bThLo bt2Lo (bSub b1 (ratIntervalOfQ c₀a c₀b).toBall)))))
      (bAdd (bMul (bOfRatQ (dvHi.e1A - dvLo.e1A))
              (bSub (bEvalUOfT2 B.powers B.mMax bThHi bt2Hi (ratIntervalOfQ c₁a c₁b).toBall)
                    (bEvalUOfT2 B.powers B.mMax bThLo bt2Lo (ratIntervalOfQ c₁a c₁b).toBall)))
            (bMul (bOfRatQ (dvHi.e1B - dvLo.e1B))
              (bSub (bEvalUOfT2 B.powers B.mMax bThHi bt2Hi (bSub b1 (ratIntervalOfQ c₁a c₁b).toBall))
                    (bEvalUOfT2 B.powers B.mMax bThLo bt2Lo (bSub b1 (ratIntervalOfQ c₁a c₁b).toBall)))))).contains S_cross := by
    have hres := bAdd_sound (bAdd_sound m0A m0B hcs1.1) (bAdd_sound m1A m1B hcs1.2) hCrossSum_ok
    dsimp [S_cross, evalUBasis, MidRhoBasis.powersQ]; convert hres using 1; ring
  obtain ⟨M_cross, hM_cross_c, hM_cross_ge⟩ := bAbsMax_sound hCrossSum_c hCross_abs_ok
  have hCrossErr_c : (bMul (bOfRatQ (1 / 4)) (bAbsMax _)).contains ((1 / 4 : ℝ) * M_cross) :=
    bMul_sound (by simpa using bOfRatQ_sound hCross_mul.1) hM_cross_c hCross_ok
  have ht1t_le : t * (1 - t) ≤ 1 / 4 := by linarith [sq_nonneg (t - 1 / 2)]
  have ht1t_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  refine ⟨(1 / 4 : ℝ) * M_cross, hCrossErr_c, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans (le_abs_self S_cross) hM_cross_ge) ht1t_nn)
    (mul_le_mul_of_nonneg_right ht1t_le (le_trans (abs_nonneg S_cross) hM_cross_ge))

private lemma box4HRhoErr_sound
    (rLo rHi : ℚ) (dvLo dvHi : DualVec7) (c₀a c₀b c₁a c₁b : ℚ)
    {ρ t c₀ c₁ : ℝ}
    (hrLo_pos : (0 : ℝ) < (rLo : ℝ)) (hrHi_lt1 : (rHi : ℝ) < 1)
    (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    (hρ_eq : ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbc0 : (ratIntervalOfQ c₀a c₀b).toBall.contains c₀)
    (hbc1 : (ratIntervalOfQ c₁a c₁b).toBall.contains c₁)
    (hHRho_ok : (box4HRhoErrBall rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b).ok = true) :
    let dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
    let e₀_t : ℝ := dv_t.e0A + dv_t.e0B
    let e₁_t : ℝ := dv_t.e1A + dv_t.e1B
    let m_c : ℝ := (c₀ + c₁) / 2
    let C_h : ℝ := e₀_t * (c₀ * (1 - c₀)) + e₁_t * (c₁ * (1 - c₁)) - m_c * (1 - m_c)
    let Δh : ℝ := hRho ρ - ((1 - t) * hRho (rLo : ℝ) + t * hRho (rHi : ℝ))
    ∃ E_h : ℝ,
      (box4HRhoErrBall rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b).contains E_h ∧
      -(4 * Δh * C_h) ≤ E_h := by
  intro dv_t e₀_t e₁_t m_c C_h Δh
  unfold box4HRhoErrBall at hHRho_ok ⊢
  dsimp only at hHRho_ok ⊢
  set d_c : ℝ := (c₁ - c₀) / 2
  have hHRho_mul := bMul_ok_imp hHRho_ok
  have hCh_abs_ok := hHRho_mul.1
  have hSagH_ok := hHRho_mul.2
  have hCh_ok := bAbsMax_ok_imp hCh_abs_ok
  have hCh_mul := bMul_ok_imp hCh_ok
  have hCh_sub := bSub_ok_imp hCh_mul.2
  have hCh_add := bAdd_ok_imp hCh_sub.1
  have hCh_t1 := bMul_ok_imp hCh_add.1
  have hCh_t2 := bMul_ok_imp hCh_add.2
  have hCh_t3 := bMul_ok_imp hCh_sub.2
  have hE0_hull_ok := (bAdd_ok_imp (bSub_ok_imp hCh_t1.1).1).1
  have hE1_hull_ok := (bAdd_ok_imp (bSub_ok_imp hCh_t1.1).1).2
  have hE0_imp := bHull_ok_imp hE0_hull_ok
  have hE1_imp := bHull_ok_imp hE1_hull_ok
  have hE0_c : (bHull (bOfRatQ (dvLo.e0A + dvLo.e0B)) (bOfRatQ (dvHi.e0A + dvHi.e0B))).contains e₀_t := by
    have heq : e₀_t = (1 - t) * ((dvLo.e0A + dvLo.e0B : ℚ) : ℝ) + t * ((dvHi.e0A + dvHi.e0B : ℚ) : ℝ) := by
      dsimp [e₀_t, dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; push_cast; ring
    rw [heq]
    exact bHull_sound_convex (bOfRatQ_sound hE0_imp.1) (bOfRatQ_sound hE0_imp.2.1) ht0 ht1 hE0_hull_ok
  have hE1_c : (bHull (bOfRatQ (dvLo.e1A + dvLo.e1B)) (bOfRatQ (dvHi.e1A + dvHi.e1B))).contains e₁_t := by
    have heq : e₁_t = (1 - t) * ((dvLo.e1A + dvLo.e1B : ℚ) : ℝ) + t * ((dvHi.e1A + dvHi.e1B : ℚ) : ℝ) := by
      dsimp [e₁_t, dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; push_cast; ring
    rw [heq]
    exact bHull_sound_convex (bOfRatQ_sound hE1_imp.1) (bOfRatQ_sound hE1_imp.2.1) ht0 ht1 hE1_hull_ok
  have hM_ok := hCh_t1.2
  have hM_c : (bDiv (bAdd (ratIntervalOfQ c₀a c₀b).toBall (ratIntervalOfQ c₁a c₁b).toBall) b2).contains m_c :=
    (bDiv_sound (bAdd_sound hbc0 hbc1 (bDiv_ok_imp (bMul_ok_imp hM_ok).1).1) b2_sound (bMul_ok_imp hM_ok).1).2
  have hD_ok := (bMul_ok_imp hCh_t3.2).1
  have hD_c : (bDiv (bSub (ratIntervalOfQ c₁a c₁b).toBall (ratIntervalOfQ c₀a c₀b).toBall) b2).contains d_c :=
    (bDiv_sound (bSub_sound hbc1 hbc0 (bDiv_ok_imp hD_ok).1) b2_sound hD_ok).2
  have hCh_eq : ((4 : ℚ) : ℝ) * (
      ((e₀_t + e₁_t) - 1) * (m_c * (1 - m_c)) +
      ((e₁_t - e₀_t) * (1 - 2 * m_c)) * d_c -
      (e₀_t + e₁_t) * (d_c * d_c)) = 4 * C_h := by
    have hid := ch_centered_identity e₀_t e₁_t c₀ c₁
    dsimp [C_h, m_c, d_c] at hid ⊢
    push_cast
    rw [hid]
  have hCh_c := hCh_eq ▸
    bMul_sound (bOfRatQ_sound hCh_mul.1)
      (bSub_sound
        (bAdd_sound
          (bMul_sound (bSub_sound (bAdd_sound hE0_c hE1_c (bSub_ok_imp hCh_t1.1).1) b1_sound hCh_t1.1)
            (bMul_sound hM_c (bSub_sound b1_sound hM_c (bMul_ok_imp hCh_t1.2).2) hCh_t1.2) hCh_add.1)
          (bMul_sound
            (bMul_sound (bSub_sound hE1_c hE0_c (bMul_ok_imp hCh_t2.1).1)
              (bSub_sound b1_sound (bMul_sound b2_sound hM_c (bSub_ok_imp (bMul_ok_imp hCh_t2.1).2).2) (bMul_ok_imp hCh_t2.1).2)
              hCh_t2.1)
            hD_c hCh_add.2)
          hCh_sub.1)
        (bMul_sound (bAdd_sound hE0_c hE1_c hCh_t3.1) (bMul_sound hD_c hD_c hCh_t3.2) hCh_sub.2)
        hCh_mul.2)
      hCh_ok
  obtain ⟨M_h, hM_h_c, hM_h_ge⟩ := bAbsMax_sound hCh_c hCh_abs_ok
  set pA : ℝ := (1 + (rLo : ℝ)) / 2
  set dB : ℝ := (1 - (rHi : ℝ)) / 2
  set sagH : ℝ := (((rHi : ℝ) - (rLo : ℝ)) ^ 2 / 256) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB))
  have hSagH_mul := bMul_ok_imp hSagH_ok
  have hSagH_add := bAdd_ok_imp hSagH_mul.2
  have hpA_div := bDiv_ok_imp hSagH_add.1
  have hdB_div := bDiv_ok_imp hSagH_add.2
  have hpA_mul := bMul_ok_imp hpA_div.2
  have hdB_mul := bMul_ok_imp hdB_div.2
  have hpA_c : (bOfRatQ ((1 + rLo) / 2)).contains pA := by
    simpa [pA] using bOfRatQ_sound hpA_mul.1
  have hdB_c : (bOfRatQ ((1 - rHi) / 2)).contains dB := by
    simpa [dB] using bOfRatQ_sound hdB_mul.1
  have hSagH_eq : ((((rHi - rLo) * (rHi - rLo)) / 256 : ℚ) : ℝ) * (1 / (pA * Real.sqrt pA) + 1 / (dB * Real.sqrt dB)) = sagH := by
    dsimp [sagH]; push_cast; ring
  have hSagH_c := hSagH_eq ▸
    bMul_sound (bOfRatQ_sound hSagH_mul.1)
      (bAdd_sound
        (bDiv_sound b1_sound (bMul_sound hpA_c (bSqrt_sound hpA_c hpA_mul.2).2 hpA_div.2) hSagH_add.1).2
        (bDiv_sound b1_sound (bMul_sound hdB_c (bSqrt_sound hdB_c hdB_mul.2).2 hdB_div.2) hSagH_add.2).2
        hSagH_mul.2)
      hSagH_ok
  have hHRhoErr_c : (bMul (bAbsMax _) _).contains (M_h * sagH) :=
    bMul_sound hM_h_c hSagH_c hHRho_ok
  have hsag_bds := hRho_sag_bound (by linarith only [hrLo_pos] : (-1 : ℝ) < (rLo : ℝ)) hρ_lo hρ_hi hrHi_lt1
  have hsag_bds' : 0 ≤ Δh ∧ Δh ≤ sagH := by
    by_cases heq : (rLo : ℝ) = (rHi : ℝ)
    · have hρ_l : ρ = (rLo : ℝ) := le_antisymm (heq ▸ hρ_hi) hρ_lo
      have hsag0 : 0 ≤ sagH := by
        have hpA_pos : 0 < pA := by dsimp [pA]; linarith
        have hdB_pos : 0 < dB := by dsimp [dB]; linarith
        dsimp [sagH]; positivity
      dsimp [Δh]; rw [hρ_l, heq]; constructor <;> linarith
    · have hden : (rHi : ℝ) - (rLo : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have ht_eq : (if (rLo : ℝ) = (rHi : ℝ) then (0 : ℝ) else (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))) = t := by
        rw [if_neg heq, hρ_eq]; field_simp [hden]; ring
      simpa only [Δh, ht_eq, pA, dB, sagH] using hsag_bds
  refine ⟨M_h * sagH, hHRhoErr_c, ?_⟩
  have h1 : -(4 * Δh * C_h) ≤ Δh * |4 * C_h| := by
    have hneg : -(4 * C_h) ≤ |4 * C_h| := neg_le_abs _
    calc -(4 * Δh * C_h) = Δh * -(4 * C_h) := by ring
      _ ≤ Δh * |4 * C_h| := mul_le_mul_of_nonneg_left hneg hsag_bds'.1
  have h2 : Δh * |4 * C_h| ≤ sagH * M_h :=
    mul_le_mul hsag_bds'.2 hM_h_ge (abs_nonneg _) (by positivity)
  exact h1.trans (h2.trans_eq (mul_comm sagH M_h))

private lemma box4InterpErrBall_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ)
    (bThLo bThHi : List Ball48) (bt2Lo bt2Hi : Ball48)
    {ρ t c₀ c₁ : ℝ}
    (hrLo_pos : (0 : ℝ) < (rLo : ℝ)) (hrLoHi : (rLo : ℝ) ≤ (rHi : ℝ)) (hrHi_lt1 : (rHi : ℝ) < 1)
    (hband : B.rhoLoR < B.rhoHiR)
    (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    (hρ_eq : ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc0a0 : (0 : ℝ) ≤ (c₀a : ℝ)) (hc0b1 : (c₀b : ℝ) ≤ 1)
    (hc1a0 : (0 : ℝ) ≤ (c₁a : ℝ)) (hc1b1 : (c₁b : ℝ) ≤ 1)
    (hc₀_lo : (c₀a : ℝ) ≤ c₀) (hc₀_hi : c₀ ≤ (c₀b : ℝ))
    (hc₁_lo : (c₁a : ℝ) ≤ c₁) (hc₁_hi : c₁ ≤ (c₁b : ℝ))
    (hbThLo_eq : bThLo = B.thetaBall (ratIntervalOfQ rLo rLo))
    (hbThHi_eq : bThHi = B.thetaBall (ratIntervalOfQ rHi rHi))
    (hbt2Lo_eq : bt2Lo = bEvalUT2 B.powers B.mMax bThLo (bHRho (ratIntervalOfQ rLo rLo).toBall))
    (hbt2Hi_eq : bt2Hi = bEvalUT2 B.powers B.mMax bThHi (bHRho (ratIntervalOfQ rHi rHi).toBall))
    (hbTh_lo : bThLo.all (·.ok) = true)
    (hbTh_hi : bThHi.all (·.ok) = true)
    (hbErr_ok : (box4InterpErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi).ok = true)
    (hQuadCoefs_ok : (match B.coefs with
      | .lin _ _ => true
      | .quad a b d => (((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)).all (·.ok)) = true) :
    let bErr := box4InterpErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi
    let dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
    let m_c : ℝ := (c₀ + c₁) / 2
    ∃ E_bound : ℝ,
      bErr.contains E_bound ∧
      (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
        t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c) - E_bound ≤
        dualObjR (evalUBasis B ρ) dv_t c₀ c₁ - evalUBasis B ρ m_c := by
  intro bErr dv_t m_c
  set rBoxLo := ratIntervalOfQ rLo rLo
  set rBoxHi := ratIntervalOfQ rHi rHi
  have hrLo_abs : |(rLo : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrHi_abs : |(rHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrLo_mem_pt : rBoxLo.mem (rLo : ℝ) := ratIntervalOfQ_mem le_rfl le_rfl
  have hrHi_mem_pt : rBoxHi.mem (rHi : ℝ) := ratIntervalOfQ_mem le_rfl le_rfl
  have hThLo : List.Forall₂ Ball48.contains bThLo (B.thetaAt (rLo : ℝ)) := by
    rw [hbThLo_eq]
    exact thetaEnclosure_sound B rBoxLo hrLo_mem_pt hband (hbThLo_eq ▸ hbTh_lo)
  have hThHi : List.Forall₂ Ball48.contains bThHi (B.thetaAt (rHi : ℝ)) := by
    rw [hbThHi_eq]
    exact thetaEnclosure_sound B rBoxHi hrHi_mem_pt hband (hbThHi_eq ▸ hbTh_hi)
  have hbErr_ok' := hbErr_ok
  unfold box4InterpErrBall at hbErr_ok'
  dsimp only at hbErr_ok'
  have hErr_add1 := bAdd_ok_imp hbErr_ok'
  have hErr_add2 := bAdd_ok_imp hErr_add1.2
  have hCross_ok : (box4CrossErrBall B dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi).ok = true := hErr_add1.1
  have hHRho_ok : (box4HRhoErrBall rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b).ok = true := hErr_add2.1
  have hQuad_ok : (box4QuadErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b).ok = true := hErr_add2.2
  have hCross_ok' := hCross_ok
  unfold box4CrossErrBall at hCross_ok'
  dsimp only at hCross_ok'
  have hcs1 := bAdd_ok_imp (bAbsMax_ok_imp (bMul_ok_imp hCross_ok').2)
  have hdiff0A_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.1).1).2
  have hdiff0B_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.1).2).2
  have hdiff1A_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.2).1).2
  have hdiff1B_ok := (bMul_ok_imp (bAdd_ok_imp hcs1.2).2).2
  have hbt2Hi_ok : bt2Hi.ok = true := by
    have h := (bSub_ok_imp hdiff0A_ok).1; unfold bEvalUOfT2 at h
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).1).2).1
  have hbt2Lo_ok : bt2Lo.ok = true := by
    have h := (bSub_ok_imp hdiff0A_ok).2; unfold bEvalUOfT2 at h
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp h).1).2).1
  have hbHLo_ok : (bHRho rBoxLo.toBall).ok = true := by
    rw [hbt2Lo_eq] at hbt2Lo_ok; exact bEvalUT2_bH_ok hbt2Lo_ok
  have hbHHi_ok : (bHRho rBoxHi.toBall).ok = true := by
    rw [hbt2Hi_eq] at hbt2Hi_ok; exact bEvalUT2_bH_ok hbt2Hi_ok
  have hrLoBall_ok : rBoxLo.toBall.ok = true := by
    unfold bHRho at hbHLo_ok
    exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp hbHLo_ok).1).1))).1).2
  have hrHiBall_ok : rBoxHi.toBall.ok = true := by
    unfold bHRho at hbHHi_ok
    exact (bAdd_ok_imp (bDiv_ok_imp (bClamp01_ok_imp' (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp hbHHi_ok).1).1))).1).2
  have ht2Lo : bt2Lo.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ))) := by
    rw [hbt2Lo_eq]
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hThLo
      (bHRho_sound (rBoxLo.toBall_sound hrLo_mem_pt hrLoBall_ok) hrLo_abs hbHLo_ok) (hbt2Lo_eq ▸ hbt2Lo_ok)
  have ht2Hi : bt2Hi.contains (evalUT2 B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ))) := by
    rw [hbt2Hi_eq]
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hThHi
      (bHRho_sound (rBoxHi.toBall_sound hrHi_mem_pt hrHiBall_ok) hrHi_abs hbHHi_ok) (hbt2Hi_eq ▸ hbt2Hi_ok)
  have hc0_mem : (ratIntervalOfQ c₀a c₀b).mem c₀ := ratIntervalOfQ_mem hc₀_lo hc₀_hi
  have hc1_mem : (ratIntervalOfQ c₁a c₁b).mem c₁ := ratIntervalOfQ_mem hc₁_lo hc₁_hi
  have hbc0_ok : (ratIntervalOfQ c₀a c₀b).toBall.ok = true := by
    have h := (bSub_ok_imp hdiff0A_ok).1; unfold bEvalUOfT2 at h
    exact (bAdd_ok_imp (bAdd_ok_imp h).1).1
  have hbc1_ok : (ratIntervalOfQ c₁a c₁b).toBall.ok = true := by
    have h := (bSub_ok_imp hdiff1A_ok).1; unfold bEvalUOfT2 at h
    exact (bAdd_ok_imp (bAdd_ok_imp h).1).1
  have hbc0 : (ratIntervalOfQ c₀a c₀b).toBall.contains c₀ := (ratIntervalOfQ c₀a c₀b).toBall_sound hc0_mem hbc0_ok
  have hbc1 : (ratIntervalOfQ c₁a c₁b).toBall.contains c₁ := (ratIntervalOfQ c₁a c₁b).toBall_sound hc1_mem hbc1_ok
  have hc0_0 : 0 ≤ c₀ := le_trans hc0a0 hc₀_lo
  have hc0_1 : c₀ ≤ 1 := le_trans hc₀_hi hc0b1
  have hc1_0 : 0 ≤ c₁ := le_trans hc1a0 hc₁_lo
  have hc1_1 : c₁ ≤ 1 := le_trans hc₁_hi hc1b1
  have hb1mc0 : (bSub b1 (ratIntervalOfQ c₀a c₀b).toBall).contains (1 - c₀) := by
    have h := (bSub_ok_imp hdiff0B_ok).1; unfold bEvalUOfT2 at h
    exact bSub_sound b1_sound hbc0 (bAdd_ok_imp (bAdd_ok_imp h).1).1
  have hb1mc1 : (bSub b1 (ratIntervalOfQ c₁a c₁b).toBall).contains (1 - c₁) := by
    have h := (bSub_ok_imp hdiff1B_ok).1; unfold bEvalUOfT2 at h
    exact bSub_sound b1_sound hbc1 (bAdd_ok_imp (bAdd_ok_imp h).1).1
  rcases box4CrossErr_sound B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi
      ht0 ht1 hc0_0 hc0_1 hc1_0 hc1_1 hThLo hThHi ht2Lo ht2Hi hbc0 hbc1 hb1mc0 hb1mc1 hCross_ok with
    ⟨E_cross, hCrossErr_c, hE_cross_ub⟩
  rcases box4HRhoErr_sound rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b
      hrLo_pos hrHi_lt1 hρ_lo hρ_hi hρ_eq ht0 ht1 hbc0 hbc1 hHRho_ok with
    ⟨E_h, hHRhoErr_c, hE_h_ub⟩
  rcases box4QuadErr_sound B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b hband hρ_eq ht0 ht1
      hc0_0 hc0_1 hc1_0 hc1_1 hbc0 hbc1 hb1mc0 hb1mc1 hQuad_ok hQuadCoefs_ok with
    ⟨E_quad, hQuadErr_c, hE_quad_ub⟩
  set E_bound : ℝ := E_cross + (E_h + E_quad)
  have hbErr_c : bErr.contains E_bound := by
    dsimp only [bErr, box4InterpErrBall]
    exact bAdd_sound hCrossErr_c (bAdd_sound hHRhoErr_c hQuadErr_c hErr_add1.2) hbErr_ok'
  refine ⟨E_bound, hbErr_c, ?_⟩
  set e₀_t : ℝ := dv_t.e0A + dv_t.e0B
  set e₁_t : ℝ := dv_t.e1A + dv_t.e1B
  set C_h : ℝ := e₀_t * (c₀ * (1 - c₀)) + e₁_t * (c₁ * (1 - c₁)) - m_c * (1 - m_c)
  set Δh : ℝ := hRho ρ - ((1 - t) * hRho (rLo : ℝ) + t * hRho (rHi : ℝ))
  have hδU_eq : ∀ x : ℝ,
      (evalUBasis B ρ x - ((1 - t) * evalUBasis B (rLo : ℝ) x + t * evalUBasis B (rHi : ℝ) x)) =
        4 * Δh * (x * (1 - x)) +
          (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) x -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) x +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) x)) := by
    intro x; unfold evalUBasis
    rw [evalU_eq_hVal_add_evalUTheta, evalU_eq_hVal_add_evalUTheta, evalU_eq_hVal_add_evalUTheta]
    dsimp [Δh]; ring
  have hid_M := dualEval_interpolated_margin_identity
    (evalUBasis B ρ) (evalUBasis B (rLo : ℝ)) (evalUBasis B (rHi : ℝ)) dvLo.toR dvHi.toR t c₀ c₁
  dsimp only at hid_M
  have hδ_split :
      (dv_t.e0A * (evalUBasis B ρ c₀ - ((1 - t) * evalUBasis B (rLo : ℝ) c₀ + t * evalUBasis B (rHi : ℝ) c₀)) +
       dv_t.e0B * (evalUBasis B ρ (1 - c₀) - ((1 - t) * evalUBasis B (rLo : ℝ) (1 - c₀) + t * evalUBasis B (rHi : ℝ) (1 - c₀))) +
       dv_t.e1A * (evalUBasis B ρ c₁ - ((1 - t) * evalUBasis B (rLo : ℝ) c₁ + t * evalUBasis B (rHi : ℝ) c₁)) +
       dv_t.e1B * (evalUBasis B ρ (1 - c₁) - ((1 - t) * evalUBasis B (rLo : ℝ) (1 - c₁) + t * evalUBasis B (rHi : ℝ) (1 - c₁))) -
       (evalUBasis B ρ m_c - ((1 - t) * evalUBasis B (rLo : ℝ) m_c + t * evalUBasis B (rHi : ℝ) m_c))) =
      4 * Δh * C_h +
        (dv_t.e0A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₀ -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₀ +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₀)) +
         dv_t.e0B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₀) -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₀) +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₀))) +
         dv_t.e1A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₁ -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₁ +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₁)) +
         dv_t.e1B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₁) -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₁) +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₁))) -
         (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) m_c -
            ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) m_c +
              t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) m_c))) := by
    rw [hδU_eq c₀, hδU_eq (1 - c₀), hδU_eq c₁, hδU_eq (1 - c₁), hδU_eq m_c]
    dsimp [C_h, e₀_t, e₁_t]; ring
  have hCross_eq :
      ((dvHi.toR.e0A - dvLo.toR.e0A) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
       (dvHi.toR.e0B - dvLo.toR.e0B) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
       (dvHi.toR.e1A - dvLo.toR.e1A) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
       (dvHi.toR.e1B - dvLo.toR.e1B) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁))) =
      (((dvHi.e0A : ℝ) - (dvLo.e0A : ℝ)) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
       ((dvHi.e0B : ℝ) - (dvLo.e0B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
       ((dvHi.e1A : ℝ) - (dvLo.e1A : ℝ)) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
       ((dvHi.e1B : ℝ) - (dvLo.e1B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁))) := by
    dsimp [DualVec7.toR]
  have hsum := add_le_add (add_le_add hE_cross_ub hE_h_ub) hE_quad_ub
  rw [hid_M, hδ_split, hCross_eq]
  dsimp [E_bound]
  set A_base := (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
    t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c)
  set S_cross_term := t * (1 - t) *
    (((dvHi.e0A : ℝ) - (dvLo.e0A : ℝ)) * (evalUBasis B (rHi : ℝ) c₀ - evalUBasis B (rLo : ℝ) c₀) +
     ((dvHi.e0B : ℝ) - (dvLo.e0B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₀) - evalUBasis B (rLo : ℝ) (1 - c₀)) +
     ((dvHi.e1A : ℝ) - (dvLo.e1A : ℝ)) * (evalUBasis B (rHi : ℝ) c₁ - evalUBasis B (rLo : ℝ) c₁) +
     ((dvHi.e1B : ℝ) - (dvLo.e1B : ℝ)) * (evalUBasis B (rHi : ℝ) (1 - c₁) - evalUBasis B (rLo : ℝ) (1 - c₁)))
  set S_h_term := 4 * Δh * C_h
  set S_quad_term := dv_t.e0A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₀ -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₀ +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₀)) +
    dv_t.e0B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₀) -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₀) +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₀))) +
    dv_t.e1A * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) c₁ -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) c₁ +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) c₁)) +
    dv_t.e1B * (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) (1 - c₁) -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (1 - c₁) +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (1 - c₁))) -
    (evalUTheta B.powersQ B.mMax (B.thetaAt ρ) m_c -
      ((1 - t) * evalUTheta B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) m_c +
        t * evalUTheta B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) m_c))
  change S_cross_term + -S_h_term + -S_quad_term ≤ E_cross + E_h + E_quad at hsum
  change A_base - (E_cross + (E_h + E_quad)) ≤ A_base - S_cross_term + (S_h_term + S_quad_term)
  have h_arith : ∀ a b c d e f g : ℝ, b + -c + -d ≤ e + f + g → a - (e + (f + g)) ≤ a - b + (c + d) :=
    fun a b c d e f g h => by linarith
  exact h_arith A_base S_cross_term S_h_term S_quad_term E_cross E_h E_quad hsum

/-- **Zero-`ρ`-bloat endpoint-interpolated 4-corner box checker**:
    Evaluates `evalUBasis` and the 4 corner `tangentRelaxedMargin`s at **pointwise** `rLo` (with `dvLo`)
    and **pointwise** `rHi` (with `dvHi`), subtracting the exact `t(1-t)` cross-term, `hRho` sag,
    and (for `.quad`) quadratic `d`-sag bounds over `[rLo, rHi] × [c₀a, c₀b] × [c₁a, c₁b]`. -/
def dualCertBox_4corner_interp_ok (B : MidRhoBasis) (rLo rHi : ℚ)
    (dvLo dvHi : DualVec7) (c₀a c₀b c₁a c₁b : ℚ) (strict : Bool) : Bool :=
  let m0 := ((c₀a + c₀b) / 2 + (c₁a + c₁b) / 2) / 2
  if !(dualVec7_e_nonneg dvLo && dualVec7_e_nonneg dvHi &&
      !(Nat.beq B.rhoLoD 0) && !(Nat.beq B.rhoHiD 0) &&
      decide (0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ ∧
        0 ≤ c₀a ∧ c₀a ≤ c₀b ∧ c₀b ≤ 1 ∧
        0 ≤ c₁a ∧ c₁a ≤ c₁b ∧ c₁b ≤ 1 ∧ 0 < m0 ∧ m0 < 1))
  then false
  else
    let rBoxLo := ratIntervalOfQ rLo rLo
    let rBoxHi := ratIntervalOfQ rHi rHi
    let bThLo := B.thetaBall rBoxLo
    let bThHi := B.thetaBall rBoxHi
    if !(bThLo.all (·.ok) && bThHi.all (·.ok)) then false
    else
      let bt2Lo := bEvalUT2 B.powers B.mMax bThLo (bHRho rBoxLo.toBall)
      let bt2Hi := bEvalUT2 B.powers B.mMax bThHi (bHRho rBoxHi.toBall)
      let bm0 := bOfRatQ m0
      let bu0Lo := bEvalUOfT2 B.powers B.mMax bThLo bt2Lo bm0
      let bu0'Lo := bEvalU'OfT2 B.powers B.mMax bThLo bt2Lo bm0
      let bu0Hi := bEvalUOfT2 B.powers B.mMax bThHi bt2Hi bm0
      let bu0'Hi := bEvalU'OfT2 B.powers B.mMax bThHi bt2Hi bm0
      let bErr := box4InterpErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi
      bErr.ok &&
        (match B.coefs with
         | .lin _ _ => true
         | .quad a b d => (((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)).all (·.ok)) &&
        dualCorners4Sub_ok B bThLo bt2Lo bu0Lo bu0'Lo bErr m0 dvLo strict c₀a c₀b c₁a c₁b &&
        dualCorners4Sub_ok B bThHi bt2Hi bu0Hi bu0'Hi bErr m0 dvHi strict c₀a c₀b c₁a c₁b

/-- Soundness of `dualCertBox_4corner_interp_ok`:
    from pointwise dual feasibility of `dvLo` at `rLo` and `dvHi` at `rHi`,
    certifies `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict` for ALL
    `ρ ∈ [rLo, rHi]` and `(c₀, c₁) ∈ [c₀a, c₀b] × [c₁a, c₁b]`. -/
theorem dualCertBox_4corner_interp_sound
    (B : MidRhoBasis) (rLo rHi : ℚ) (dvLo dvHi : DualVec7)
    (c₀a c₀b c₁a c₁b : ℚ) (strict : Bool)
    (hconc_ok : concav512_ok B (ratIntervalOfQ rLo rHi) = true)
    (hq : ∀ p ∈ B.powers, 0 < p.1)
    {ρ c₀ c₁ : ℝ}
    (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    (hc₀_lo : (c₀a : ℝ) ≤ c₀) (hc₀_hi : c₀ ≤ (c₀b : ℝ))
    (hc₁_lo : (c₁a : ℝ) ≤ c₁) (hc₁_hi : c₁ ≤ (c₁b : ℝ))
    (hfeasLo : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dvLo u v ≤ bellmanK (rLo : ℝ) u v)
    (hfeasHi : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dvHi u v ≤ bellmanK (rHi : ℝ) u v)
    (hok : dualCertBox_4corner_interp_ok B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b strict = true) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ strict := by
  unfold dualCertBox_4corner_interp_ok at hok
  dsimp only at hok
  set m0Q : ℚ := ((c₀a + c₀b) / 2 + (c₁a + c₁b) / 2) / 2
  set hdr := dualVec7_e_nonneg dvLo && dualVec7_e_nonneg dvHi &&
      !(Nat.beq B.rhoLoD 0) && !(Nat.beq B.rhoHiD 0) &&
      decide (0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ ∧
        0 ≤ c₀a ∧ c₀a ≤ c₀b ∧ c₀b ≤ 1 ∧
        0 ≤ c₁a ∧ c₁a ≤ c₁b ∧ c₁b ≤ 1 ∧ 0 < m0Q ∧ m0Q < 1)
  cases hhdr : hdr
  · simp [hhdr] at hok
  · simp only [hdr, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hd4 := (Bool.and_eq_true _ _).mp hhdr
    have hd3 := (Bool.and_eq_true _ _).mp hd4.1
    have hd2 := (Bool.and_eq_true _ _).mp hd3.1
    have hd1 := (Bool.and_eq_true _ _).mp hd2.1
    have heLo_nn := dualVec7_e_nonneg_sound hd1.1
    have heHi_nn := dualVec7_e_nonneg_sound hd1.2
    have hbds := of_decide_eq_true hd4.2
    have hrLo_pos : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hbds.1
    have hrLoHi : (rLo : ℝ) ≤ (rHi : ℝ) := by exact_mod_cast hbds.2.1
    have hrHi_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.1
    have hband : B.rhoLoR < B.rhoHiR := by
      have hqB : ((B.rhoLoQ : ℚ) : ℝ) < ((B.rhoHiQ : ℚ) : ℝ) := by exact_mod_cast hbds.2.2.2.1
      unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ at hqB
      unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
      push_cast at hqB; exact hqB
    have hc0a0 : (0 : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hbds.2.2.2.2.1
    have hc0ab : (c₀a : ℝ) ≤ (c₀b : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.1
    have hc0b1 : (c₀b : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.2.1
    have hc1a0 : (0 : ℝ) ≤ (c₁a : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.2.2.1
    have hc1ab : (c₁a : ℝ) ≤ (c₁b : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.2.2.2.1
    have hc1b1 : (c₁b : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.2.2.2.2.1
    have hm0_pos : (0 : ℝ) < (m0Q : ℝ) := by exact_mod_cast hbds.2.2.2.2.2.2.2.2.2.2.1
    have hm0_lt1 : (m0Q : ℝ) < 1 := by exact_mod_cast hbds.2.2.2.2.2.2.2.2.2.2.2
    set rBoxLo := ratIntervalOfQ rLo rLo
    set rBoxHi := ratIntervalOfQ rHi rHi
    set bThLo := B.thetaBall rBoxLo
    set bThHi := B.thetaBall rBoxHi
    cases hbTh : bThLo.all (·.ok) && bThHi.all (·.ok)
    · simp [bThLo, bThHi, rBoxLo, rBoxHi, hbTh] at hok
    · simp only [bThLo, bThHi, rBoxLo, rBoxHi, hbTh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hbTh_split := (Bool.and_eq_true _ _).mp hbTh
      have hp_hok3 := (Bool.and_eq_true _ _).mp hok
      have hp_hok2 := (Bool.and_eq_true _ _).mp hp_hok3.1
      have hp_hok1 := (Bool.and_eq_true _ _).mp hp_hok2.1
      have hbErr_ok : (box4InterpErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi
          (bEvalUT2 B.powers B.mMax bThLo (bHRho rBoxLo.toBall))
          (bEvalUT2 B.powers B.mMax bThHi (bHRho rBoxHi.toBall))).ok = true := hp_hok1.1
      have hQuadCoefs_ok : (match B.coefs with
          | .lin _ _ => true
          | .quad a b d => (((a.zip b).zip d).map (fun p => bOfRat p.2.1 p.2.2)).all (·.ok)) = true :=
        hp_hok1.2
      have hcLo_ok : dualCorners4Sub_ok B bThLo _ _ _ _ m0Q dvLo strict c₀a c₀b c₁a c₁b = true := hp_hok2.2
      have hcHi_ok : dualCorners4Sub_ok B bThHi _ _ _ _ m0Q dvHi strict c₀a c₀b c₁a c₁b = true := hp_hok3.2
      have hrLo_abs : |(rLo : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hrHi_abs : |(rHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hrLo_mem_band : (ratIntervalOfQ rLo rHi).mem (rLo : ℝ) := ratIntervalOfQ_mem le_rfl hrLoHi
      have hrHi_mem_band : (ratIntervalOfQ rLo rHi).mem (rHi : ℝ) := ratIntervalOfQ_mem hrLoHi le_rfl
      set bt2Lo := bEvalUT2 B.powers B.mMax bThLo (bHRho rBoxLo.toBall)
      set bt2Hi := bEvalUT2 B.powers B.mMax bThHi (bHRho rBoxHi.toBall)
      set bErr := box4InterpErrBall B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b bThLo bThHi bt2Lo bt2Hi
      set t : ℝ := if (rLo : ℝ) = (rHi : ℝ) then 0 else (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
      have ht_bds : 0 ≤ t ∧ t ≤ 1 ∧ ρ = (1 - t) * (rLo : ℝ) + t * (rHi : ℝ) := by
        by_cases heq : (rLo : ℝ) = (rHi : ℝ)
        · have hρeq : ρ = (rLo : ℝ) := le_antisymm (heq ▸ hρ_hi) hρ_lo
          simp [t, heq, hρeq]
        · have hlt : (rLo : ℝ) < (rHi : ℝ) := lt_of_le_of_ne hrLoHi heq
          have hden : 0 < (rHi : ℝ) - (rLo : ℝ) := sub_pos.mpr hlt
          have ht_eq : t = (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ)) := by simp [t, heq]
          refine ⟨by rw [ht_eq]; exact div_nonneg (sub_nonneg.mpr hρ_lo) hden.le,
            by rw [ht_eq]; exact (div_le_one hden).mpr (by linarith),
            by rw [ht_eq]; field_simp [hden.ne']; ring⟩
      rcases ht_bds with ⟨ht0, ht1, hρ_eq⟩
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      set dv_t : DualVec7R := (dvLo.toR.smul (1 - t)).add (dvHi.toR.smul t)
      set m_c : ℝ := (c₀ + c₁) / 2
      rcases box4InterpErrBall_sound B rLo rHi dvLo dvHi c₀a c₀b c₁a c₁b
          bThLo bThHi bt2Lo bt2Hi
          hrLo_pos hrLoHi hrHi_lt1 hband hρ_lo hρ_hi hρ_eq ht0 ht1
          hc0a0 hc0b1 hc1a0 hc1b1 hc₀_lo hc₀_hi hc₁_lo hc₁_hi
          rfl rfl rfl rfl hbTh_split.1 hbTh_split.2 hbErr_ok hQuadCoefs_ok with
        ⟨E_bound, hbErr_c, hdiff_ge⟩
      have h4Lo := dualCorners4Sub_sound B rLo bThLo bt2Lo _ _ bErr m0Q dvLo strict
        c₀a c₀b c₁a c₁b hband hrLo_abs hbTh_split.1 rfl rfl rfl rfl hbErr_c hm0_pos.le
        hc0a0 hc0b1 hc0ab hc1a0 hc1b1 hc1ab hcLo_ok
      have h4Hi := dualCorners4Sub_sound B rHi bThHi bt2Hi _ _ bErr m0Q dvHi strict
        c₀a c₀b c₁a c₁b hband hrHi_abs hbTh_split.2 rfl rfl rfl rfl hbErr_c hm0_pos.le
        hc0a0 hc0b1 hc0ab hc1a0 hc1b1 hc1ab hcHi_ok
      have hconcLo := (concav512_strictConcaveOn_Icc B (ratIntervalOfQ rLo rHi)
        hconc_ok hq hband hrLo_mem_band hrLo_abs).concaveOn
      have hconcHi := (concav512_strictConcaveOn_Icc B (ratIntervalOfQ rLo rHi)
        hconc_ok hq hband hrHi_mem_band hrHi_abs).concaveOn
      have hGLo := tangentRelaxedMargin_ge_four_corners hconcLo dvLo.toR
        heLo_nn.1 heLo_nn.2.1 heLo_nn.2.2.1 heLo_nn.2.2.2
        (m₀ := (m0Q : ℝ)) (u0 := evalUBasis B (rLo : ℝ) (m0Q : ℝ))
        (u0' := evalU' B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ)) (m0Q : ℝ))
        hc0a0 hc0b1 hc₀_lo hc₀_hi hc1a0 hc1b1 hc₁_lo hc₁_hi
      have hGHi := tangentRelaxedMargin_ge_four_corners hconcHi dvHi.toR
        heHi_nn.1 heHi_nn.2.1 heHi_nn.2.2.1 heHi_nn.2.2.2
        (m₀ := (m0Q : ℝ)) (u0 := evalUBasis B (rHi : ℝ) (m0Q : ℝ))
        (u0' := evalU' B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ)) (m0Q : ℝ))
        hc0a0 hc0b1 hc₀_lo hc₀_hi hc1a0 hc1b1 hc₁_lo hc₁_hi
      set t0 := if (c₀a : ℝ) = (c₀b : ℝ) then 0 else (c₀ - (c₀a : ℝ)) / ((c₀b : ℝ) - (c₀a : ℝ))
      set t1 := if (c₁a : ℝ) = (c₁b : ℝ) then 0 else (c₁ - (c₁a : ℝ)) / ((c₁b : ℝ) - (c₁a : ℝ))
      have ht0_0 : 0 ≤ t0 := by
        dsimp [t0]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hc₀_lo) (sub_pos.mpr (lt_of_le_of_ne hc0ab h)).le
      have ht0_1 : t0 ≤ 1 := by
        dsimp [t0]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hc0ab h))).mpr (by linarith)
      have ht1_0 : 0 ≤ t1 := by
        dsimp [t1]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hc₁_lo) (sub_pos.mpr (lt_of_le_of_ne hc1ab h)).le
      have ht1_1 : t1 ≤ 1 := by
        dsimp [t1]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hc1ab h))).mpr (by linarith)
      have hm_0 : 0 ≤ m_c := by dsimp [m_c]; linarith
      have hm_1 : m_c ≤ 1 := by dsimp [m_c]; linarith
      have htanLo := evalUBasis_tangent B (ratIntervalOfQ rLo rHi) hconc_ok hq hband
        hrLo_mem_band hrLo_abs hm0_pos hm0_lt1 hm_0 hm_1
      have htanHi := evalUBasis_tangent B (ratIntervalOfQ rLo rHi) hconc_ok hq hband
        hrHi_mem_band hrHi_abs hm0_pos hm0_lt1 hm_0 hm_1
      have hTRM_blend : ∀ {A00 A01 A10 A11 M : ℝ},
          (if strict then E_bound < A00 else E_bound ≤ A00) →
          (if strict then E_bound < A01 else E_bound ≤ A01) →
          (if strict then E_bound < A10 else E_bound ≤ A10) →
          (if strict then E_bound < A11 else E_bound ≤ A11) →
          (1 - t0) * (1 - t1) * A00 + (1 - t0) * t1 * A01 +
            t0 * (1 - t1) * A10 + t0 * t1 * A11 ≤ M →
          if strict then E_bound < M else E_bound ≤ M := by
        intro A00 A01 A10 A11 M h00 h01 h10 h11 hM
        have hw_sum : (1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1 = 1 := by ring
        have hw00 : 0 ≤ (1 - t0) * (1 - t1) := mul_nonneg (sub_nonneg.mpr ht0_1) (sub_nonneg.mpr ht1_1)
        have hw01 : 0 ≤ (1 - t0) * t1 := mul_nonneg (sub_nonneg.mpr ht0_1) ht1_0
        have hw10 : 0 ≤ t0 * (1 - t1) := mul_nonneg ht0_0 (sub_nonneg.mpr ht1_1)
        have hw11 : 0 ≤ t0 * t1 := mul_nonneg ht0_0 ht1_0
        cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11 ⊢
          have hsum : (1 - t0) * (1 - t1) * E_bound + (1 - t0) * t1 * E_bound +
              t0 * (1 - t1) * E_bound + t0 * t1 * E_bound ≤
              (1 - t0) * (1 - t1) * A00 + (1 - t0) * t1 * A01 +
                t0 * (1 - t1) * A10 + t0 * t1 * A11 :=
            add_le_add
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_left h00 hw00) (mul_le_mul_of_nonneg_left h01 hw01))
                (mul_le_mul_of_nonneg_left h10 hw10))
              (mul_le_mul_of_nonneg_left h11 hw11)
          have hE : (1 - t0) * (1 - t1) * E_bound + (1 - t0) * t1 * E_bound +
              t0 * (1 - t1) * E_bound + t0 * t1 * E_bound = E_bound := by
            calc _ = ((1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1) * E_bound := by ring
              _ = E_bound := by rw [hw_sum, one_mul]
          linarith only [hsum, hE, hM]
        · simp only [↓reduceIte] at h00 h01 h10 h11 ⊢
          have hmin : 0 < min (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)) := by
            exact lt_min (lt_min (sub_pos.mpr h00) (sub_pos.mpr h01)) (lt_min (sub_pos.mpr h10) (sub_pos.mpr h11))
          set δ := min (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound))
          have h00' : E_bound + δ ≤ A00 := by linarith only [min_le_left (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_left (A00 - E_bound) (A01 - E_bound)]
          have h01' : E_bound + δ ≤ A01 := by linarith only [min_le_left (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_right (A00 - E_bound) (A01 - E_bound)]
          have h10' : E_bound + δ ≤ A10 := by linarith only [min_le_right (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_left (A10 - E_bound) (A11 - E_bound)]
          have h11' : E_bound + δ ≤ A11 := by linarith only [min_le_right (min (A00 - E_bound) (A01 - E_bound)) (min (A10 - E_bound) (A11 - E_bound)), min_le_right (A10 - E_bound) (A11 - E_bound)]
          have hsum : (1 - t0) * (1 - t1) * (E_bound + δ) + (1 - t0) * t1 * (E_bound + δ) +
              t0 * (1 - t1) * (E_bound + δ) + t0 * t1 * (E_bound + δ) ≤
              (1 - t0) * (1 - t1) * A00 + (1 - t0) * t1 * A01 +
                t0 * (1 - t1) * A10 + t0 * t1 * A11 :=
            add_le_add
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_left h00' hw00) (mul_le_mul_of_nonneg_left h01' hw01))
                (mul_le_mul_of_nonneg_left h10' hw10))
              (mul_le_mul_of_nonneg_left h11' hw11)
          have hE : (1 - t0) * (1 - t1) * (E_bound + δ) + (1 - t0) * t1 * (E_bound + δ) +
              t0 * (1 - t1) * (E_bound + δ) + t0 * t1 * (E_bound + δ) = E_bound + δ := by
            calc _ = ((1 - t0) * (1 - t1) + (1 - t0) * t1 + t0 * (1 - t1) + t0 * t1) * (E_bound + δ) := by ring
              _ = E_bound + δ := by rw [hw_sum, one_mul]
          linarith only [hmin, hsum, hE, hM]
      have hG_Lo_le : tangentRelaxedMargin (evalUBasis B (rLo : ℝ)) dvLo.toR (m0Q : ℝ)
          (evalUBasis B (rLo : ℝ) (m0Q : ℝ))
          (evalU' B.powersQ B.mMax (B.thetaAt (rLo : ℝ)) (hRho (rLo : ℝ)) (m0Q : ℝ)) c₀ c₁ ≤
          dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c := by
        unfold tangentRelaxedMargin; dsimp [m_c] at htanLo ⊢; linarith only [htanLo]
      have hG_Hi_le : tangentRelaxedMargin (evalUBasis B (rHi : ℝ)) dvHi.toR (m0Q : ℝ)
          (evalUBasis B (rHi : ℝ) (m0Q : ℝ))
          (evalU' B.powersQ B.mMax (B.thetaAt (rHi : ℝ)) (hRho (rHi : ℝ)) (m0Q : ℝ)) c₀ c₁ ≤
          dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c := by
        unfold tangentRelaxedMargin; dsimp [m_c] at htanHi ⊢; linarith only [htanHi]
      have hM_Lo := hTRM_blend h4Lo.1 h4Lo.2.1 h4Lo.2.2.1 h4Lo.2.2.2 (le_trans hGLo hG_Lo_le)
      have hM_Hi := hTRM_blend h4Hi.1 h4Hi.2.1 h4Hi.2.2.1 h4Hi.2.2.2 (le_trans hGHi hG_Hi_le)
      have hM_interp : if strict then
            E_bound < (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
              t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c)
          else
            E_bound ≤ (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c) +
              t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c) := by
        cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte] at hM_Lo hM_Hi ⊢
          have h1 := mul_le_mul_of_nonneg_left hM_Lo h1t
          have h2 := mul_le_mul_of_nonneg_left hM_Hi ht0
          linarith only [h1, h2]
        · simp only [↓reduceIte] at hM_Lo hM_Hi ⊢
          by_cases ht_zero : t = 0
          · rw [ht_zero]; simpa using hM_Lo
          · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
            have h1 : 0 ≤ (1 - t) * (dualObjR (evalUBasis B (rLo : ℝ)) dvLo.toR c₀ c₁ - evalUBasis B (rLo : ℝ) m_c - E_bound) :=
              mul_nonneg h1t (sub_pos.mpr hM_Lo).le
            have h2 : 0 < t * (dualObjR (evalUBasis B (rHi : ℝ)) dvHi.toR c₀ c₁ - evalUBasis B (rHi : ℝ) m_c - E_bound) :=
              mul_pos ht_pos (sub_pos.mpr hM_Hi)
            linarith only [h1, h2]
      have hM_final : if strict then
            evalUBasis B ρ ((c₀ + c₁) / 2) < dualObjR (evalUBasis B ρ) dv_t c₀ c₁
          else
            evalUBasis B ρ ((c₀ + c₁) / 2) ≤ dualObjR (evalUBasis B ρ) dv_t c₀ c₁ := by
        cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte] at hM_interp ⊢
          change evalUBasis B ρ m_c ≤ dualObjR (evalUBasis B ρ) dv_t c₀ c₁
          linarith only [hM_interp, hdiff_ge]
        · simp only [↓reduceIte] at hM_interp ⊢
          change evalUBasis B ρ m_c < dualObjR (evalUBasis B ρ) dv_t c₀ c₁
          linarith only [hM_interp, hdiff_ge]
      refine bellmanDualCert_of_dualVec7R dv_t
        (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t heLo_nn.1) (mul_nonneg ht0 heHi_nn.1))
        (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t heLo_nn.2.1) (mul_nonneg ht0 heHi_nn.2.1))
        (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t heLo_nn.2.2.1) (mul_nonneg ht0 heHi_nn.2.2.1))
        (by dsimp [dv_t, DualVec7R.add, DualVec7R.smul, DualVec7.toR]; exact add_nonneg (mul_nonneg h1t heLo_nn.2.2.2) (mul_nonneg ht0 heHi_nn.2.2.2))
        ?_ hM_final
      intro u v hu0 huv hv1
      rw [hρ_eq]
      exact dualInterp_feasible_of_endpoints dvLo.toR dvHi.toR hrLo_abs hrHi_abs ht0 ht1
        (fun x y hx0 hxy hy1 => by simpa [dualEvalR_toR] using hfeasLo x y hx0 hxy hy1)
        (fun x y hx0 hxy hy1 => by simpa [dualEvalR_toR] using hfeasHi x y hx0 hxy hy1)
        hu0 huv hv1

end Box4CornerInterp


section BandGlue

/-- Certified 2D dual vector entry in a band's bank (`vCut ≤ 0` uses standard 2D tree;
    `0 < vCut` uses `dualFeasSmallOrigin_ok` for `dv.b = 0` polar duals). -/
structure DualFeasSpec where
  dv : DualVec7
  vCut : ℚ
  vCutSqrtHi : ℚ
  sBoxes : List RatInterval
  tree : SplitTree2DFast

structure Box4CornerSpec where
  c₀Box : RatInterval
  c₁Box : RatInterval
  bankIdx : Nat
  strict : Bool

structure Box4CornerInterpSpec where
  c₀a : ℚ
  c₀b : ℚ
  c₁a : ℚ
  c₁b : ℚ
  dvLoIdx : Nat
  dvHiIdx : Nat
  strict : Bool

structure DualBoxSpec where
  c₀Box : RatInterval
  c₁Box : RatInterval
  bankIdx : Nat
  strict : Bool

structure MDBox4CornerSpec where
  mBox : RatInterval
  dBox : RatInterval
  bankIdx : Nat
  strict : Bool

structure SmallCPDivCSpec where
  c₁Box : RatInterval
  δ₀ : ℚ
  pMin : ℚ
  u1Hi : ℚ
  bankIdx : Nat
  strict : Bool

structure SmallOriginPolarSpec where
  rRatioBox : RatInterval
  c₁Box : RatInterval
  pRef : Nat × Nat
  u1Hi : ℚ
  bankIdx : Nat
  strict : Bool

structure SmallOriginRToOneSpec where
  c₁Box : RatInterval
  rCut : ℚ
  A : ℚ
  cDelta : ℚ
  uppSc : ℚ
  upSc : ℚ
  uScMax : ℚ
  strict : Bool
  nRSplit : Nat := 1

structure SmallOriginStrip where
  c1Lo : ℚ
  c1Hi : ℚ
  rCutPolar : ℚ
  rCutRToOne : ℚ
  polarSpec? : Option (List SmallOriginPolarSpec) := none
  rToOneSpec? : Option SmallOriginRToOneSpec := none

structure DiagCollarSpec where
  cBox : RatInterval
  u2Lo : ℚ
  u2Hi : ℚ
  u1Lo : ℚ
  u1Hi : ℚ
  strict : Bool

structure DiagQuadCollarSpec where
  mBox : RatInterval
  dMax : ℚ
  dv₀ : DualVec7
  dv₁ : DualVec7
  dv₂ : DualVec7
  tree : SplitTree2DFast
  u2Lo : ℚ
  u2Hi : ℚ
  u1Lo : ℚ
  u1Hi : ℚ
  strict : Bool

structure DiagQuadCornerCollarSpec where
  cBox : RatInterval
  dMax : ℚ
  dv₀ : DualVec7
  dv₁ : DualVec7
  dv₂ : DualVec7
  tree : SplitTree2DFast
  u2Lo : ℚ
  u2Hi : ℚ
  u1Lo : ℚ
  u1Hi : ℚ
  strict : Bool

structure AntiCornerSpec where
  δ₀ : ℚ
  δ₁ : ℚ
  a₀ : ℚ
  a₁ : ℚ
  e₀B : ℚ
  e₁A : ℚ
  uHalfLo : ℚ
  uHalfHi : ℚ
  u1mδ0Hi : ℚ
  u1mδ1Hi : ℚ

structure DiagQuadCollarSymmSpec where
  mBox : RatInterval
  dMax : ℚ
  dv₀ : DualVec7
  dv₁ : DualVec7
  dv₂ : DualVec7
  tree : SplitTree2DFast
  nCSplit : Nat
  nMSplit : Nat
  strict : Bool

structure PolarStripSpec where
  c₁Box : RatInterval
  rCut : ℚ
  polarIdxs : List Nat
  rToOneIdx : Nat

structure DiagMDStripSpec where
  mBox : RatInterval
  quadIdx : Nat
  mdIdxs : List Nat
  useSymm : Bool := false

inductive CoverLeaf where
  | vacuous
  | polarOrigin
  | antiCorner
  | box4Corner (idx : Nat)
  | box4CornerInterp (idx : Nat)
  | dualBox (idx : Nat)
  | smallCPDivC (idx : Nat)
  | diagCollar (idx : Nat)
  | rToOneCollar (idx : Nat) (rMin cMin : ℚ)
  | diagQuad (idx : Nat)
  | diagQuadCorner (idx : Nat)
  | diagQuadSymm (idx : Nat)
  | mdBox (idx : Nat)
  | diagMDSector (mStrips : List DiagMDStripSpec)

inductive CoverTree2D where
  | leaf (c : CoverLeaf)
  | splitC0 (mid : ℚ) (lo hi : CoverTree2D)
  | splitC1 (mid : ℚ) (lo hi : CoverTree2D)

structure BandCoverBundle where
  basis : MidRhoBasis
  cCut1D : ℚ
  tree1D_1 : SplitTree2DFast
  tree1D_2 : SplitTree2DFast
  bank : List DualFeasSpec
  bankLo : List DualFeasSpec := []
  box4Corners : List Box4CornerSpec
  box4CornersInterp : List Box4CornerInterpSpec := []
  dualBoxes : List DualBoxSpec
  mdBoxes : List MDBox4CornerSpec
  smallCPDivCs : List SmallCPDivCSpec
  polarBoxes : List SmallOriginPolarSpec
  smallRToOnes : List SmallOriginRToOneSpec
  diagCollars : List DiagCollarSpec
  diagQuadCollars : List DiagQuadCollarSpec
  diagQuadCornerCollars : List DiagQuadCornerCollarSpec := []
  diagQuadSymmCollars : List DiagQuadCollarSymmSpec := []
  antiCorner : Option AntiCornerSpec
  polarC1Max : ℚ
  polarStrips : List PolarStripSpec
  smallOriginStrips : List SmallOriginStrip := []
  coverTree : CoverTree2D
  useCombined1D : Bool := false

private def intervalContainsQ (outer : RatInterval) (lo hi : ℚ) : Bool :=
  !(Nat.beq outer.loD 0) && !(Nat.beq outer.hiD 0) &&
    decide ((outer.loN : ℚ) / (outer.loD : ℚ) ≤ lo ∧ hi ≤ (outer.hiN : ℚ) / (outer.hiD : ℚ))

private lemma intervalContainsQ_mem {outer : RatInterval} {lo hi : ℚ} {x : ℝ}
    (hok : intervalContainsQ outer lo hi = true)
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    outer.mem x := by
  unfold intervalContainsQ at hok
  have hbds := of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).2
  have h1 : (((outer.loN : ℚ) / (outer.loD : ℚ) : ℚ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hbds.1
  have h2 : (hi : ℝ) ≤ (((outer.hiN : ℚ) / (outer.hiD : ℚ) : ℚ) : ℝ) := by exact_mod_cast hbds.2
  push_cast at h1 h2
  exact ⟨le_trans h1 hlo, le_trans hhi h2⟩

private def needStrictAt (c₀a c₀b c₁a c₁b : ℚ) : Bool :=
  decide (c₀a + c₁a ≤ 1 ∧ 1 ≤ c₀b + c₁b ∧ c₀a < 1 / 2)

private lemma needStrictAt_of_antiDiag {c₀a c₀b c₁a c₁b c₀ : ℝ}
    (hc0_lo : c₀a ≤ c₀) (hc0_hi : c₀ ≤ c₀b)
    (hc1_lo : c₁a ≤ 1 - c₀) (hc1_hi : 1 - c₀ ≤ c₁b)
    (_hc0_pos : 0 < c₀) (hc0_lt : c₀ < 1 / 2) :
    c₀a + c₁a ≤ 1 ∧ 1 ≤ c₀b + c₁b ∧ c₀a < 1 / 2 :=
  ⟨by linarith, by linarith, by linarith⟩

def polarStrip_ok (bundle : BandCoverBundle) (st : PolarStripSpec) : Bool :=
  let ca := (st.c₁Box.loN : ℚ) / (st.c₁Box.loD : ℚ)
  let cb := (st.c₁Box.hiN : ℚ) / (st.c₁Box.hiD : ℚ)
  !(Nat.beq st.c₁Box.loD 0) && !(Nat.beq st.c₁Box.hiD 0) &&
    decide (0 ≤ ca ∧ ca ≤ cb ∧ 0 < st.rCut ∧ st.rCut < 1) &&
    (match bundle.smallRToOnes[st.rToOneIdx]? with
     | none => false
     | some rt => intervalContainsQ rt.c₁Box ca cb && decide (rt.rCut ≤ st.rCut)) &&
    (let rBoxes := st.polarIdxs.filterMap (fun i =>
       match bundle.polarBoxes[i]? with
       | none => none
       | some pb => if intervalContainsQ pb.c₁Box ca cb then some pb.rRatioBox else none)
     decide (rBoxes.length = st.polarIdxs.length) && ratIntervalsCover 0 st.rCut rBoxes)

def polarSectorCovered (bundle : BandCoverBundle) : Bool :=
  decide (0 < bundle.polarC1Max ∧ bundle.polarC1Max < 1 / 2) &&
    ratIntervalsCover 0 bundle.polarC1Max (bundle.polarStrips.map (·.c₁Box)) &&
    bundle.polarStrips.all (polarStrip_ok bundle)

/-- Computable per-strip small-origin verifier for `SmallOriginStrip`:
    - `polarSpec? = some pSpecs` certifies `r = c₀/c₁ ∈ [0, rCutPolar]` on `c₁ ∈ [c1Lo, c1Hi]`
    - `polarSpec? = none` requires `rCutPolar = 0`
    - `rToOneSpec? = some rt` certifies `r ∈ [rCutRToOne, 1)` on `c₁ ∈ [c1Lo, c1Hi]` via
      `smallOriginRToOneSub_ok` (`N = 32` `rSub_k` splitting by default + `cScanBox = [rt.rCut * c₁a, c₁b]`)
    - `rToOneSpec? = none` requires `rCutRToOne = 1`. -/
def smallOriginStrip_ok (rLo rHi : ℚ) (bundle : BandCoverBundle) (st : SmallOriginStrip) : Bool :=
  let rBox := ratIntervalOfQ rLo rHi
  let B := bundle.basis
  decide (0 ≤ st.c1Lo ∧ st.c1Lo ≤ st.c1Hi ∧ 0 < st.c1Hi ∧ st.c1Hi < 1 / 2) &&
    (match st.polarSpec? with
     | none => decide (st.rCutPolar = 0)
     | some pSpecs =>
       decide (0 < st.rCutPolar ∧ st.rCutPolar < 1) &&
         pSpecs.all (fun pb =>
           pb.bankIdx < bundle.bank.length &&
             intervalContainsQ pb.c₁Box st.c1Lo st.c1Hi &&
             match bundle.bank[pb.bankIdx]? with
             | none => false
             | some e => smallOriginPolar_ok B rBox pb.rRatioBox pb.c₁Box pb.pRef pb.u1Hi e.dv pb.strict) &&
         ratIntervalsCover 0 st.rCutPolar (pSpecs.map (·.rRatioBox))) &&
    (match st.rToOneSpec? with
     | none => decide (st.rCutRToOne = 1)
     | some rt =>
       let nSplit := if rt.nRSplit ≤ 1 then 32 else rt.nRSplit
       decide (0 < st.rCutRToOne ∧ st.rCutRToOne < 1 ∧ rt.rCut ≤ st.rCutRToOne) &&
         intervalContainsQ rt.c₁Box st.c1Lo st.c1Hi &&
         smallOriginRToOneSub_ok B rBox rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict nSplit)

def smallOriginStripsCovered (rLo rHi : ℚ) (bundle : BandCoverBundle) : Bool :=
  decide (0 < bundle.polarC1Max ∧ bundle.polarC1Max < 1 / 2) &&
    ratIntervalsCover 0 bundle.polarC1Max
      (bundle.smallOriginStrips.map (fun st => ratIntervalOfQ st.c1Lo st.c1Hi)) &&
    bundle.smallOriginStrips.all (smallOriginStrip_ok rLo rHi bundle)

def smallOriginCovered (rLo rHi : ℚ) (bundle : BandCoverBundle) : Bool :=
  if bundle.smallOriginStrips.isEmpty then
    polarSectorCovered bundle
  else
    smallOriginStripsCovered rLo rHi bundle

private def stripCoversBox (c₀a c₀b c₁a c₁b : ℚ) (st : SmallOriginStrip) : Bool :=
  let c₁EffLo := max c₁a st.c1Lo
  let c₁EffHi := min c₁b st.c1Hi
  (st.polarSpec?.isSome && st.rToOneSpec?.isSome && decide (st.rCutRToOne ≤ st.rCutPolar)) ||
    (st.polarSpec?.isSome && decide (c₀b ≤ st.rCutPolar * c₁EffLo)) ||
    (st.rToOneSpec?.isSome && decide (st.rCutRToOne * c₁EffHi ≤ c₀a))

private def diagMDStripQuad (bundle : BandCoverBundle) (st : DiagMDStripSpec) :
    Option (RatInterval × ℚ × Bool) :=
  if st.useSymm then
    bundle.diagQuadSymmCollars[st.quadIdx]?.map (fun qc => (qc.mBox, qc.dMax, qc.strict))
  else
    bundle.diagQuadCollars[st.quadIdx]?.map (fun qc => (qc.mBox, qc.dMax, qc.strict))

def diagMDStrip_ok (bundle : BandCoverBundle) (dHi : ℚ) (needStrict : Bool)
    (st : DiagMDStripSpec) : Bool :=
  let ml := (st.mBox.loN : ℚ) / (st.mBox.loD : ℚ)
  let mh := (st.mBox.hiN : ℚ) / (st.mBox.hiD : ℚ)
  !(Nat.beq st.mBox.loD 0) && !(Nat.beq st.mBox.hiD 0) && decide (ml ≤ mh) &&
    (match diagMDStripQuad bundle st with
     | none => false
     | some (qmBox, qdMax, qStrict) =>
       intervalContainsQ qmBox ml mh && (!needStrict || qStrict) &&
         (if decide (dHi ≤ qdMax) then true
          else
            let dBoxes := st.mdIdxs.filterMap (fun i =>
              match bundle.mdBoxes[i]? with
              | none => none
              | some mb =>
                if intervalContainsQ mb.mBox ml mh && (!needStrict || mb.strict) then some mb.dBox else none)
            decide (dBoxes.length = st.mdIdxs.length) && ratIntervalsCover qdMax dHi dBoxes))

def coverLeaf_ok (bundle : BandCoverBundle) (c₀a c₀b c₁a c₁b : ℚ) :
    CoverLeaf → Bool
  | .vacuous => decide (c₁b ≤ c₀a)
  | .polarOrigin =>
    decide (c₀b ≤ bundle.polarC1Max ∧ c₁b ≤ bundle.polarC1Max) &&
      (if bundle.smallOriginStrips.isEmpty then true
       else
         let validStrips := bundle.smallOriginStrips.filter (fun st =>
           decide (c₁a < st.c1Hi ∧ st.c1Lo < c₁b) && stripCoversBox c₀a c₀b c₁a c₁b st)
         ratIntervalsCover c₁a c₁b (validStrips.map (fun st => ratIntervalOfQ st.c1Lo st.c1Hi)))
  | .antiCorner =>
    match bundle.antiCorner with
    | none => false
    | some ac => decide (c₀b ≤ ac.δ₀ ∧ 1 - ac.δ₁ ≤ c₁a)
  | .box4Corner idx =>
    match bundle.box4Corners[idx]? with
    | none => false
    | some bx =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      intervalContainsQ bx.c₀Box c₀a c₀b && intervalContainsQ bx.c₁Box c₁a c₁b && (!ns || bx.strict)
  | .box4CornerInterp idx =>
    match bundle.box4CornersInterp[idx]? with
    | none => false
    | some bx =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      decide (bx.c₀a ≤ c₀a ∧ c₀b ≤ bx.c₀b ∧ bx.c₁a ≤ c₁a ∧ c₁b ≤ bx.c₁b) && (!ns || bx.strict)
  | .dualBox idx =>
    match bundle.dualBoxes[idx]? with
    | none => false
    | some bx =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      intervalContainsQ bx.c₀Box c₀a c₀b && intervalContainsQ bx.c₁Box c₁a c₁b && (!ns || bx.strict)
  | .smallCPDivC idx =>
    match bundle.smallCPDivCs[idx]? with
    | none => false
    | some sc =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      decide (c₀b ≤ sc.δ₀) && intervalContainsQ sc.c₁Box c₁a c₁b && (!ns || sc.strict)
  | .diagCollar idx =>
    match bundle.diagCollars[idx]? with
    | none => false
    | some dc =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      intervalContainsQ dc.cBox c₀a c₁b && (!ns || dc.strict)
  | .rToOneCollar idx rMin cMin =>
    match bundle.diagCollars[idx]? with
    | none => false
    | some dc =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      decide (0 < rMin ∧ 0 < cMin ∧ cMin ≤ c₁a ∧ rMin * c₁b ≤ c₀a) &&
        intervalContainsQ dc.cBox (rMin * cMin) 1 && (!ns || dc.strict)
  | .diagQuad idx =>
    match bundle.diagQuadCollars[idx]? with
    | none => false
    | some qc =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      let mLo := (c₀a + c₁a) / 2
      let mHi := (c₀b + c₁b) / 2
      let dHi := (c₁b - c₀a) / 2
      intervalContainsQ qc.mBox mLo mHi && decide (dHi ≤ qc.dMax) && (!ns || qc.strict)
  | .diagQuadCorner idx =>
    match bundle.diagQuadCornerCollars[idx]? with
    | none => false
    | some qc =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      intervalContainsQ qc.cBox c₀a c₁b && (!ns || qc.strict)
  | .diagQuadSymm idx =>
    match bundle.diagQuadSymmCollars[idx]? with
    | none => false
    | some qc =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      let mLo := (c₀a + c₁a) / 2
      let mHi := (c₀b + c₁b) / 2
      let dHi := (c₁b - c₀a) / 2
      intervalContainsQ qc.mBox mLo mHi && decide (dHi ≤ qc.dMax) && (!ns || qc.strict)
  | .mdBox idx =>
    match bundle.mdBoxes[idx]? with
    | none => false
    | some mb =>
      let ns := needStrictAt c₀a c₀b c₁a c₁b
      let mLo := (c₀a + c₁a) / 2
      let mHi := (c₀b + c₁b) / 2
      let dLo := (c₁a - c₀b) / 2
      let dHi := (c₁b - c₀a) / 2
      intervalContainsQ mb.mBox mLo mHi && intervalContainsQ mb.dBox dLo dHi && (!ns || mb.strict)
  | .diagMDSector mStrips =>
    let ns := needStrictAt c₀a c₀b c₁a c₁b
    let mLo := (c₀a + c₁a) / 2
    let mHi := (c₀b + c₁b) / 2
    let dHi := (c₁b - c₀a) / 2
    decide (mLo ≤ mHi ∧ 0 < dHi) &&
      ratIntervalsCover mLo mHi (mStrips.map (·.mBox)) &&
      mStrips.all (diagMDStrip_ok bundle dHi ns)

def coverTree_ok (bundle : BandCoverBundle) :
    ℚ → ℚ → ℚ → ℚ → CoverTree2D → Bool
  | c₀a, c₀b, c₁a, c₁b, .leaf lf => coverLeaf_ok bundle c₀a c₀b c₁a c₁b lf
  | c₀a, c₀b, c₁a, c₁b, .splitC0 mid lo hi =>
    decide (c₀a ≤ mid ∧ mid ≤ c₀b) &&
      coverTree_ok bundle c₀a mid c₁a c₁b lo &&
      coverTree_ok bundle mid c₀b c₁a c₁b hi
  | c₀a, c₀b, c₁a, c₁b, .splitC1 mid lo hi =>
    decide (c₁a ≤ mid ∧ mid ≤ c₁b) &&
      coverTree_ok bundle c₀a c₀b c₁a mid lo &&
      coverTree_ok bundle c₀a c₀b mid c₁b hi

/-- Complete computable `Bool` verifier for a `BandCoverBundle` over `[rLo, rHi] ⊂ (0, 1)`. -/
def bandCoverBundle_ok (rLo rHi : ℚ) (bundle : BandCoverBundle) : Bool :=
  let rBox := ratIntervalOfQ rLo rHi
  let B := bundle.basis
  !(Nat.beq B.rhoLoD 0) && !(Nat.beq B.rhoHiD 0) &&
    decide (0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ B.rhoLoQ < B.rhoHiQ) &&
    concav512_ok B rBox &&
    (if bundle.useCombined1D then
       eval1DCombined_ok B rBox bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2
     else
       eval1D_ok B rBox bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2) &&
    bundle.bank.all (fun e => dualFeasSmallOrigin_ok rHi e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree) &&
    bundle.bankLo.all (fun e => dualFeasSmallOrigin_ok rLo e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree) &&
    bundle.box4Corners.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_4corner_ok B rBox bx.c₀Box bx.c₁Box e.dv bx.strict) &&
    bundle.box4CornersInterp.all (fun bx =>
      bx.dvLoIdx < bundle.bankLo.length && bx.dvHiIdx < bundle.bank.length &&
        match bundle.bankLo[bx.dvLoIdx]?, bundle.bank[bx.dvHiIdx]? with
        | some eLo, some eHi =>
          dualCertBox_4corner_interp_ok B rLo rHi eLo.dv eHi.dv bx.c₀a bx.c₀b bx.c₁a bx.c₁b bx.strict
        | _, _ => false) &&
    bundle.dualBoxes.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_ok B rBox bx.c₀Box bx.c₁Box e.dv bx.strict) &&
    bundle.mdBoxes.all (fun mb =>
      mb.bankIdx < bundle.bank.length &&
        match bundle.bank[mb.bankIdx]? with
        | none => false
        | some e => dualCertMDBox_4corner_ok B rBox mb.mBox mb.dBox e.dv mb.strict) &&
    bundle.smallCPDivCs.all (fun sc =>
      sc.bankIdx < bundle.bank.length &&
        match bundle.bank[sc.bankIdx]? with
        | none => false
        | some e => smallCPDivC_collar_ok B rBox sc.c₁Box sc.δ₀ sc.pMin sc.u1Hi e.dv sc.strict) &&
    bundle.polarBoxes.all (fun pb =>
      pb.bankIdx < bundle.bank.length &&
        match bundle.bank[pb.bankIdx]? with
        | none => false
        | some e => smallOriginPolar_ok B rBox pb.rRatioBox pb.c₁Box pb.pRef pb.u1Hi e.dv pb.strict) &&
    bundle.smallRToOnes.all (fun rt =>
      if rt.nRSplit ≤ 1 then
        smallOriginRToOne_ok B rBox rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict
      else
        smallOriginRToOneSub_ok B rBox rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict rt.nRSplit) &&
    bundle.diagCollars.all (fun dc =>
      diagCollar_ok B rBox dc.cBox rHi dc.u2Lo dc.u2Hi dc.u1Lo dc.u1Hi dc.strict) &&
    bundle.diagQuadCollars.all (fun qc =>
      diagQuadCollar_ok B rBox qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) &&
    bundle.diagQuadCornerCollars.all (fun qc =>
      diagQuadCornerCollar_ok B rBox qc.cBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) &&
    bundle.diagQuadSymmCollars.all (fun qc =>
      diagQuadCollarSymm_ok B rBox qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.nCSplit qc.nMSplit qc.strict) &&
    (match bundle.antiCorner with
     | none => true
     | some ac => antiCornerFTC_ok B rBox ac.δ₀ ac.δ₁ ac.a₀ ac.a₁ ac.e₀B ac.e₁A
         ac.uHalfLo ac.uHalfHi ac.u1mδ0Hi ac.u1mδ1Hi) &&
    smallOriginCovered rLo rHi bundle &&
    coverTree_ok bundle 0 1 0 1 bundle.coverTree

/-- Split `coverTree_ok` along `CoverTree2D.splitC0` so large trees can be checked in chunks. -/
theorem coverTree_ok_splitC0 (bundle : BandCoverBundle)
    (c₀a c₀b c₁a c₁b mid : ℚ) (lo hi : CoverTree2D)
    (hmid : c₀a ≤ mid ∧ mid ≤ c₀b)
    (hlo : coverTree_ok bundle c₀a mid c₁a c₁b lo = true)
    (hhi : coverTree_ok bundle mid c₀b c₁a c₁b hi = true) :
    coverTree_ok bundle c₀a c₀b c₁a c₁b (.splitC0 mid lo hi) = true := by
  simp [coverTree_ok, hmid, hlo, hhi]

/-- Split `coverTree_ok` along `CoverTree2D.splitC1` so large trees can be checked in chunks. -/
theorem coverTree_ok_splitC1 (bundle : BandCoverBundle)
    (c₀a c₀b c₁a c₁b mid : ℚ) (lo hi : CoverTree2D)
    (hmid : c₁a ≤ mid ∧ mid ≤ c₁b)
    (hlo : coverTree_ok bundle c₀a c₀b c₁a mid lo = true)
    (hhi : coverTree_ok bundle c₀a c₀b mid c₁b hi = true) :
    coverTree_ok bundle c₀a c₀b c₁a c₁b (.splitC1 mid lo hi) = true := by
  simp [coverTree_ok, hmid, hlo, hhi]

/-- Compose `eval1D_ok` from separate proofs for `cCut`, `tree1`, and `tree2`. -/
theorem eval1D_ok_of_parts (B : MidRhoBasis) (rBox : RatInterval) (cCut : ℚ)
    (tree1 tree2 : SplitTree2DFast)
    (hcut : 0 < cCut ∧ cCut < 1 / 2)
    (htree1 : verifySplitTree2DFast (eval1DDirectPred B) (eval1DFastPred B)
      0 1 cCut.num cCut.den rBox.loN rBox.loD rBox.hiN rBox.hiD tree1 = true)
    (htree2 : verifySplitTree2DFast (eval1DF2Pred B) (eval1DF2Pred B)
      cCut.num cCut.den 1 2 rBox.loN rBox.loD rBox.hiN rBox.hiD tree2 = true) :
    eval1D_ok B rBox cCut tree1 tree2 = true := by
  unfold eval1D_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hcut, htree1⟩, htree2⟩

/-- Compose `eval1DCombined_ok` from separate proofs for `cCut`, `tree1`, and `tree2`. -/
theorem eval1DCombined_ok_of_parts (B : MidRhoBasis) (rBox : RatInterval) (cCut : ℚ)
    (tree1 tree2 : SplitTree2DFast)
    (hcut : 0 < cCut ∧ cCut < 1 / 2)
    (htree1 : verifySplitTree2DFast (eval1DDirectPred B) (eval1DCombinedMVTPred B)
      0 1 cCut.num cCut.den rBox.loN rBox.loD rBox.hiN rBox.hiD tree1 = true)
    (htree2 : verifySplitTree2DFast (eval1DF2Pred B) (eval1DF2CombinedPred B)
      cCut.num cCut.den 1 2 rBox.loN rBox.loD rBox.hiN rBox.hiD tree2 = true) :
    eval1DCombined_ok B rBox cCut tree1 tree2 = true := by
  unfold eval1DCombined_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hcut, htree1⟩, htree2⟩

/-- Compose `polarSectorCovered` from its range bound, interval cover, and strip list check. -/
theorem polarSectorCovered_of_parts (bundle : BandCoverBundle)
    (hc1 : 0 < bundle.polarC1Max ∧ bundle.polarC1Max < 1 / 2)
    (hcov : ratIntervalsCover 0 bundle.polarC1Max (bundle.polarStrips.map (·.c₁Box)) = true)
    (hstrips : bundle.polarStrips.all (polarStrip_ok bundle) = true) :
    polarSectorCovered bundle = true := by
  unfold polarSectorCovered
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hc1, hcov⟩, hstrips⟩

/-- Compose `bandCoverBundle_ok rLo rHi bundle = true` from individual component checks. -/
theorem bandCoverBundle_ok_of_parts
    (rLo rHi : ℚ) (bundle : BandCoverBundle)
    (hden0 : !(Nat.beq bundle.basis.rhoLoD 0) = true)
    (hden1 : !(Nat.beq bundle.basis.rhoHiD 0) = true)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ bundle.basis.rhoLoQ < bundle.basis.rhoHiQ)
    (hconc : concav512_ok bundle.basis
      { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den } = true)
    (heval1d : eval1D_ok bundle.basis
      { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
      bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2 = true)
    (hbank : bundle.bank.all (fun e =>
      dualFeasSmallOrigin_ok rHi e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree) = true)
    (hbox4 : bundle.box4Corners.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_4corner_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            bx.c₀Box bx.c₁Box e.dv bx.strict) = true)
    (hdual : bundle.dualBoxes.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            bx.c₀Box bx.c₁Box e.dv bx.strict) = true)
    (hmd : bundle.mdBoxes.all (fun mb =>
      mb.bankIdx < bundle.bank.length &&
        match bundle.bank[mb.bankIdx]? with
        | none => false
        | some e => dualCertMDBox_4corner_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            mb.mBox mb.dBox e.dv mb.strict) = true)
    (hcp : bundle.smallCPDivCs.all (fun sc =>
      sc.bankIdx < bundle.bank.length &&
        match bundle.bank[sc.bankIdx]? with
        | none => false
        | some e => smallCPDivC_collar_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            sc.c₁Box sc.δ₀ sc.pMin sc.u1Hi e.dv sc.strict) = true)
    (hpolar : bundle.polarBoxes.all (fun pb =>
      pb.bankIdx < bundle.bank.length &&
        match bundle.bank[pb.bankIdx]? with
        | none => false
        | some e => smallOriginPolar_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            pb.rRatioBox pb.c₁Box pb.pRef pb.u1Hi e.dv pb.strict) = true)
    (hr21 : bundle.smallRToOnes.all (fun rt =>
      if rt.nRSplit ≤ 1 then
        smallOriginRToOne_ok bundle.basis
          { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
          rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict
      else
        smallOriginRToOneSub_ok bundle.basis
          { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
          rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict rt.nRSplit) = true)
    (hdc : bundle.diagCollars.all (fun dc =>
      diagCollar_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        dc.cBox rHi dc.u2Lo dc.u2Hi dc.u1Lo dc.u1Hi dc.strict) = true)
    (hdqc : bundle.diagQuadCollars.all (fun qc =>
      diagQuadCollar_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) = true)
    (hanti : (match bundle.antiCorner with
      | none => true
      | some ac => antiCornerFTC_ok bundle.basis
          { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
          ac.δ₀ ac.δ₁ ac.a₀ ac.a₁ ac.e₀B ac.e₁A
          ac.uHalfLo ac.uHalfHi ac.u1mδ0Hi ac.u1mδ1Hi) = true)
    (hpolCov : smallOriginCovered rLo rHi bundle = true)
    (htree : coverTree_ok bundle 0 1 0 1 bundle.coverTree = true)
    (hbankLo : bundle.bankLo.all (fun e =>
      dualFeasSmallOrigin_ok rLo e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree) = true := by simp)
    (hbox4Interp : bundle.box4CornersInterp.all (fun bx =>
      bx.dvLoIdx < bundle.bankLo.length && bx.dvHiIdx < bundle.bank.length &&
        match bundle.bankLo[bx.dvLoIdx]?, bundle.bank[bx.dvHiIdx]? with
        | some eLo, some eHi =>
          dualCertBox_4corner_interp_ok bundle.basis rLo rHi eLo.dv eHi.dv
            bx.c₀a bx.c₀b bx.c₁a bx.c₁b bx.strict
        | _, _ => false) = true := by simp)
    (hdqcc : bundle.diagQuadCornerCollars.all (fun qc =>
      diagQuadCornerCollar_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        qc.cBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) = true := by simp)
    (hdqcs : bundle.diagQuadSymmCollars.all (fun qc =>
      diagQuadCollarSymm_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.nCSplit qc.nMSplit qc.strict) = true := by simp)
    (huse1d : bundle.useCombined1D = false := by simp) :
    bandCoverBundle_ok rLo rHi bundle = true := by
  unfold bandCoverBundle_ok
  dsimp only
  simp only [huse1d, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden0, hden1⟩, hbds⟩, hconc⟩, heval1d⟩, hbank⟩, hbankLo⟩, hbox4⟩,
    hbox4Interp⟩, hdual⟩, hmd⟩, hcp⟩, hpolar⟩, hr21⟩, hdc⟩, hdqc⟩, hdqcc⟩, hdqcs⟩, hanti⟩, hpolCov⟩, htree⟩

/-- Compose `bandCoverBundle_ok rLo rHi bundle = true` using `eval1DCombined_ok`
    when `bundle.useCombined1D = true`. -/
theorem bandCoverBundle_ok_of_parts_combined
    (rLo rHi : ℚ) (bundle : BandCoverBundle)
    (hden0 : !(Nat.beq bundle.basis.rhoLoD 0) = true)
    (hden1 : !(Nat.beq bundle.basis.rhoHiD 0) = true)
    (hbds : 0 < rLo ∧ rLo ≤ rHi ∧ rHi < 1 ∧ bundle.basis.rhoLoQ < bundle.basis.rhoHiQ)
    (hconc : concav512_ok bundle.basis
      { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den } = true)
    (heval1d : eval1DCombined_ok bundle.basis
      { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
      bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2 = true)
    (hbank : bundle.bank.all (fun e =>
      dualFeasSmallOrigin_ok rHi e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree) = true)
    (hbox4 : bundle.box4Corners.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_4corner_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            bx.c₀Box bx.c₁Box e.dv bx.strict) = true)
    (hdual : bundle.dualBoxes.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            bx.c₀Box bx.c₁Box e.dv bx.strict) = true)
    (hmd : bundle.mdBoxes.all (fun mb =>
      mb.bankIdx < bundle.bank.length &&
        match bundle.bank[mb.bankIdx]? with
        | none => false
        | some e => dualCertMDBox_4corner_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            mb.mBox mb.dBox e.dv mb.strict) = true)
    (hcp : bundle.smallCPDivCs.all (fun sc =>
      sc.bankIdx < bundle.bank.length &&
        match bundle.bank[sc.bankIdx]? with
        | none => false
        | some e => smallCPDivC_collar_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            sc.c₁Box sc.δ₀ sc.pMin sc.u1Hi e.dv sc.strict) = true)
    (hpolar : bundle.polarBoxes.all (fun pb =>
      pb.bankIdx < bundle.bank.length &&
        match bundle.bank[pb.bankIdx]? with
        | none => false
        | some e => smallOriginPolar_ok bundle.basis
            { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
            pb.rRatioBox pb.c₁Box pb.pRef pb.u1Hi e.dv pb.strict) = true)
    (hr21 : bundle.smallRToOnes.all (fun rt =>
      if rt.nRSplit ≤ 1 then
        smallOriginRToOne_ok bundle.basis
          { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
          rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict
      else
        smallOriginRToOneSub_ok bundle.basis
          { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
          rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict rt.nRSplit) = true)
    (hdc : bundle.diagCollars.all (fun dc =>
      diagCollar_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        dc.cBox rHi dc.u2Lo dc.u2Hi dc.u1Lo dc.u1Hi dc.strict) = true)
    (hdqc : bundle.diagQuadCollars.all (fun qc =>
      diagQuadCollar_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) = true)
    (hanti : (match bundle.antiCorner with
      | none => true
      | some ac => antiCornerFTC_ok bundle.basis
          { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
          ac.δ₀ ac.δ₁ ac.a₀ ac.a₁ ac.e₀B ac.e₁A
          ac.uHalfLo ac.uHalfHi ac.u1mδ0Hi ac.u1mδ1Hi) = true)
    (hpolCov : smallOriginCovered rLo rHi bundle = true)
    (htree : coverTree_ok bundle 0 1 0 1 bundle.coverTree = true)
    (hbankLo : bundle.bankLo.all (fun e =>
      dualFeasSmallOrigin_ok rLo e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree) = true := by simp)
    (hbox4Interp : bundle.box4CornersInterp.all (fun bx =>
      bx.dvLoIdx < bundle.bankLo.length && bx.dvHiIdx < bundle.bank.length &&
        match bundle.bankLo[bx.dvLoIdx]?, bundle.bank[bx.dvHiIdx]? with
        | some eLo, some eHi =>
          dualCertBox_4corner_interp_ok bundle.basis rLo rHi eLo.dv eHi.dv
            bx.c₀a bx.c₀b bx.c₁a bx.c₁b bx.strict
        | _, _ => false) = true := by simp)
    (hdqcc : bundle.diagQuadCornerCollars.all (fun qc =>
      diagQuadCornerCollar_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        qc.cBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) = true := by simp)
    (hdqcs : bundle.diagQuadSymmCollars.all (fun qc =>
      diagQuadCollarSymm_ok bundle.basis
        { loN := rLo.num, loD := rLo.den, hiN := rHi.num, hiD := rHi.den }
        qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.nCSplit qc.nMSplit qc.strict) = true := by simp)
    (huse1d : bundle.useCombined1D = true := by simp) :
    bandCoverBundle_ok rLo rHi bundle = true := by
  unfold bandCoverBundle_ok
  dsimp only
  simp only [huse1d, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden0, hden1⟩, hbds⟩, hconc⟩, heval1d⟩, hbank⟩, hbankLo⟩, hbox4⟩,
    hbox4Interp⟩, hdual⟩, hmd⟩, hcp⟩, hpolar⟩, hr21⟩, hdc⟩, hdqc⟩, hdqcc⟩, hdqcs⟩, hanti⟩, hpolCov⟩, htree⟩

private lemma list_all_getElem? {α : Type*} {p : α → Bool} {l : List α}
    (hall : l.all p = true) {i : Nat} {x : α} (hget : l[i]? = some x) : p x = true := by
  have hmem : x ∈ l := List.mem_of_getElem? hget
  exact List.all_eq_true.mp hall x hmem

private lemma polarSectorCovered_sound
    {rLo rHi : ℚ} (bundle : BandCoverBundle)
    (hband : bundle.basis.rhoLoR < bundle.basis.rhoHiR)
    (hconc : concav512_ok bundle.basis (ratIntervalOfQ rLo rHi) = true)
    (hq : ∀ p ∈ bundle.basis.powers, 0 < p.1)
    (hpol_cov : polarSectorCovered bundle = true)
    (hpol_all : bundle.polarBoxes.all (fun pb =>
      pb.bankIdx < bundle.bank.length &&
        match bundle.bank[pb.bankIdx]? with
        | none => false
        | some e => smallOriginPolar_ok bundle.basis (ratIntervalOfQ rLo rHi) pb.rRatioBox pb.c₁Box pb.pRef pb.u1Hi e.dv pb.strict) = true)
    (hrt_all : bundle.smallRToOnes.all (fun rt =>
      if rt.nRSplit ≤ 1 then
        smallOriginRToOne_ok bundle.basis (ratIntervalOfQ rLo rHi) rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict
      else
        smallOriginRToOneSub_ok bundle.basis (ratIntervalOfQ rLo rHi) rt.c₁Box rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict rt.nRSplit) = true)
    (hbank_feas : ∀ (i : Nat) (e : DualFeasSpec), bundle.bank[i]? = some e →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval e.dv u v ≤ bellmanK ρ u v)
    {ρ c₀ c₁ : ℝ}
    (hρ_mem : (ratIntervalOfQ rLo rHi).mem ρ)
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (rHi : ℝ)) (hρ_abs : |ρ| ≤ 1)
    (hc0_0 : 0 ≤ c₀) (hcc : c₀ < c₁) (hc1_le : c₁ ≤ (bundle.polarC1Max : ℝ)) :
    BellmanDualCert (evalUBasis bundle.basis ρ) ρ c₀ c₁ false := by
  unfold polarSectorCovered at hpol_cov
  have hp2 := (Bool.and_eq_true _ _).mp hpol_cov
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hc1max_bds := of_decide_eq_true hp1.1
  have hcov := hp1.2
  have hstrips := List.all_eq_true.mp hp2.2
  have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0_0 hcc
  obtain ⟨sb, hsb_m, hsb_x⟩ := ratIntervalsCover_mem (bundle.polarStrips.map (·.c₁Box)) 0 bundle.polarC1Max
    hc1_pos.le hc1_le hcov
  rw [List.mem_map] at hsb_m
  rcases hsb_m with ⟨st, hst_m, rfl⟩
  have hst_ok := hstrips st hst_m
  unfold polarStrip_ok at hst_ok
  dsimp only at hst_ok
  have hs3 := (Bool.and_eq_true _ _).mp hst_ok
  have hs2 := (Bool.and_eq_true _ _).mp hs3.1
  have hs1 := (Bool.and_eq_true _ _).mp hs2.1
  have hst_bds := of_decide_eq_true hs1.2
  have hrt_chk := hs2.2
  have hr_cov_pair := (Bool.and_eq_true _ _).mp hs3.2
  by_cases hc0_ge : (st.rCut : ℝ) * c₁ ≤ c₀
  · cases hget : bundle.smallRToOnes[st.rToOneIdx]? with
    | none => simp [hget] at hrt_chk
    | some rt =>
      simp only [hget] at hrt_chk
      have hrt_pair := (Bool.and_eq_true _ _).mp hrt_chk
      have hrt_cut : (rt.rCut : ℝ) ≤ (st.rCut : ℝ) := by exact_mod_cast of_decide_eq_true hrt_pair.2
      have hc1_rt : rt.c₁Box.mem c₁ :=
        intervalContainsQ_mem hrt_pair.1 (ratInterval_cast_bounds st.c₁Box hsb_x).1
          (ratInterval_cast_bounds st.c₁Box hsb_x).2
      have hrt_ok := list_all_getElem? hrt_all hget
      have hcert : BellmanDualCert (evalUBasis bundle.basis ρ) ρ c₀ c₁ rt.strict := by
        split_ifs at hrt_ok
        · exact smallOriginRToOne_sound bundle.basis (ratIntervalOfQ rLo rHi) rt.c₁Box
            rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict
            hconc hq hrt_ok hband hρ_mem hρ0 hρ_le hc1_rt hc1_pos
            (le_trans (mul_le_mul_of_nonneg_right hrt_cut hc1_pos.le) hc0_ge) hcc
        · exact smallOriginRToOneSub_sound bundle.basis (ratIntervalOfQ rLo rHi) rt.c₁Box
            rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict rt.nRSplit
            hconc hq hrt_ok hband hρ_mem hρ0 hρ_le hc1_rt hc1_pos
            (le_trans (mul_le_mul_of_nonneg_right hrt_cut hc1_pos.le) hc0_ge) hcc
      exact bellmanDualCert_of_bool hcert false (by simp)
  · have hr_lt : c₀ < (st.rCut : ℝ) * c₁ := lt_of_not_ge hc0_ge
    set r : ℝ := c₀ / c₁
    have hr0 : 0 ≤ r := div_nonneg hc0_0 hc1_pos.le
    have hr_le : r ≤ (st.rCut : ℝ) := (div_le_iff₀ hc1_pos).mpr hr_lt.le
    set rBoxes := st.polarIdxs.filterMap (fun i =>
      match bundle.polarBoxes[i]? with
      | none => none
      | some pb => if intervalContainsQ pb.c₁Box ((st.c₁Box.loN : ℚ) / (st.c₁Box.loD : ℚ))
          ((st.c₁Box.hiN : ℚ) / (st.c₁Box.hiD : ℚ)) then some pb.rRatioBox else none)
    obtain ⟨rb, hrb_m, hrb_x⟩ := ratIntervalsCover_mem rBoxes 0 st.rCut hr0 hr_le hr_cov_pair.2
    rw [List.mem_filterMap] at hrb_m
    rcases hrb_m with ⟨idx, _, hfm⟩
    cases hget_pb : bundle.polarBoxes[idx]? with
    | none => simp [hget_pb] at hfm
    | some pb =>
      simp only [hget_pb] at hfm
      split_ifs at hfm with hcont
      injection hfm with hrb_eq
      subst hrb_eq
      have hpb_all := (Bool.and_eq_true _ _).mp (list_all_getElem? hpol_all hget_pb)
      cases hget_e : bundle.bank[pb.bankIdx]? with
      | none => simp [hget_e] at hpb_all
      | some e =>
        simp only [hget_e] at hpb_all
        have hc1_pb : pb.c₁Box.mem c₁ :=
          intervalContainsQ_mem hcont (ratInterval_cast_bounds st.c₁Box hsb_x).1
            (ratInterval_cast_bounds st.c₁Box hsb_x).2
        have hrb_bds := ratInterval_cast_bounds pb.rRatioBox hrb_x
        have hc0_lo : (((pb.rRatioBox.loN : ℚ) / (pb.rRatioBox.loD : ℚ) : ℚ) : ℝ) * c₁ ≤ c₀ := by
          have := mul_le_mul_of_nonneg_right hrb_bds.1 hc1_pos.le
          dsimp [r] at this; rw [div_mul_cancel₀ _ hc1_pos.ne'] at this; exact this
        have hc0_hi : c₀ ≤ (((pb.rRatioBox.hiN : ℚ) / (pb.rRatioBox.hiD : ℚ) : ℚ) : ℝ) * c₁ := by
          have := mul_le_mul_of_nonneg_right hrb_bds.2 hc1_pos.le
          dsimp [r] at this; rw [div_mul_cancel₀ _ hc1_pos.ne'] at this; exact this
        have hcert := smallOriginPolar_sound bundle.basis (ratIntervalOfQ rLo rHi) pb.rRatioBox pb.c₁Box
          pb.pRef pb.u1Hi e.dv pb.strict hconc hq hpb_all.2 hband hρ_mem hρ_abs
          hc1_pb hc1_pos hc0_lo hc0_hi (fun u v hu0 huv hv1 => hbank_feas pb.bankIdx e hget_e u v hu0 huv hv1 ρ hρ0 hρ_le)
        exact bellmanDualCert_of_bool hcert false (by simp)

private lemma smallOriginStrip_polar_sound
    {rLo rHi : ℚ} (bundle : BandCoverBundle) (st : SmallOriginStrip)
    (hband : bundle.basis.rhoLoR < bundle.basis.rhoHiR)
    (hconc : concav512_ok bundle.basis (ratIntervalOfQ rLo rHi) = true)
    (hq : ∀ p ∈ bundle.basis.powers, 0 < p.1)
    (hst_ok : smallOriginStrip_ok rLo rHi bundle st = true)
    {pSpecs : List SmallOriginPolarSpec} (hpSpecs : st.polarSpec? = some pSpecs)
    (hbank_feas : ∀ (i : Nat) (e : DualFeasSpec), bundle.bank[i]? = some e →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval e.dv u v ≤ bellmanK ρ u v)
    {ρ c₀ c₁ : ℝ}
    (hρ_mem : (ratIntervalOfQ rLo rHi).mem ρ)
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (rHi : ℝ)) (hρ_abs : |ρ| ≤ 1)
    (hc1_lo : (st.c1Lo : ℝ) ≤ c₁) (hc1_hi : c₁ ≤ (st.c1Hi : ℝ))
    (hc0_0 : 0 ≤ c₀) (hcc : c₀ < c₁) (hc0_le : c₀ ≤ (st.rCutPolar : ℝ) * c₁) :
    BellmanDualCert (evalUBasis bundle.basis ρ) ρ c₀ c₁ false := by
  unfold smallOriginStrip_ok at hst_ok
  rw [hpSpecs] at hst_ok
  dsimp only at hst_ok
  have hs2 := (Bool.and_eq_true _ _).mp hst_ok
  have hs1 := (Bool.and_eq_true _ _).mp hs2.1
  have hp2 := (Bool.and_eq_true _ _).mp hs1.2
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hp_all := List.all_eq_true.mp hp1.2
  have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0_0 hcc
  set r : ℝ := c₀ / c₁
  have hr0 : 0 ≤ r := div_nonneg hc0_0 hc1_pos.le
  have hr_le : r ≤ (st.rCutPolar : ℝ) := (div_le_iff₀ hc1_pos).mpr hc0_le
  obtain ⟨rb, hrb_m, hrb_x⟩ := ratIntervalsCover_mem (pSpecs.map (·.rRatioBox)) 0 st.rCutPolar
    hr0 hr_le hp2.2
  rw [List.mem_map] at hrb_m
  rcases hrb_m with ⟨pb, hpb_m, rfl⟩
  have hpb_ok := hp_all pb hpb_m
  have hb2 := (Bool.and_eq_true _ _).mp hpb_ok
  have hb1 := (Bool.and_eq_true _ _).mp hb2.1
  have hc1_pb : pb.c₁Box.mem c₁ := intervalContainsQ_mem hb1.2 hc1_lo hc1_hi
  cases hget_e : bundle.bank[pb.bankIdx]? with
  | none => simp [hget_e] at hb2
  | some e =>
    have hpb_pol := hb2.2
    simp only [hget_e] at hpb_pol
    have hrb_bds := ratInterval_cast_bounds pb.rRatioBox hrb_x
    have hc0_lo : (((pb.rRatioBox.loN : ℚ) / (pb.rRatioBox.loD : ℚ) : ℚ) : ℝ) * c₁ ≤ c₀ := by
      have := mul_le_mul_of_nonneg_right hrb_bds.1 hc1_pos.le
      dsimp [r] at this; rw [div_mul_cancel₀ _ hc1_pos.ne'] at this; exact this
    have hc0_hi : c₀ ≤ (((pb.rRatioBox.hiN : ℚ) / (pb.rRatioBox.hiD : ℚ) : ℚ) : ℝ) * c₁ := by
      have := mul_le_mul_of_nonneg_right hrb_bds.2 hc1_pos.le
      dsimp [r] at this; rw [div_mul_cancel₀ _ hc1_pos.ne'] at this; exact this
    have hcert := smallOriginPolar_sound bundle.basis (ratIntervalOfQ rLo rHi) pb.rRatioBox pb.c₁Box
      pb.pRef pb.u1Hi e.dv pb.strict hconc hq hpb_pol hband hρ_mem hρ_abs
      hc1_pb hc1_pos hc0_lo hc0_hi
      (fun u v hu0 huv hv1 => hbank_feas pb.bankIdx e hget_e u v hu0 huv hv1 ρ hρ0 hρ_le)
    exact bellmanDualCert_of_bool hcert false (by simp)

private lemma smallOriginStrip_rToOne_sound
    {rLo rHi : ℚ} (bundle : BandCoverBundle) (st : SmallOriginStrip)
    (hband : bundle.basis.rhoLoR < bundle.basis.rhoHiR)
    (hconc : concav512_ok bundle.basis (ratIntervalOfQ rLo rHi) = true)
    (hq : ∀ p ∈ bundle.basis.powers, 0 < p.1)
    (hst_ok : smallOriginStrip_ok rLo rHi bundle st = true)
    {rt : SmallOriginRToOneSpec} (hrtSpec : st.rToOneSpec? = some rt)
    {ρ c₀ c₁ : ℝ}
    (hρ_mem : (ratIntervalOfQ rLo rHi).mem ρ)
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (rHi : ℝ))
    (hc1_lo : (st.c1Lo : ℝ) ≤ c₁) (hc1_hi : c₁ ≤ (st.c1Hi : ℝ))
    (hc0_0 : 0 ≤ c₀) (hcc : c₀ < c₁) (hc0_ge : (st.rCutRToOne : ℝ) * c₁ ≤ c₀) :
    BellmanDualCert (evalUBasis bundle.basis ρ) ρ c₀ c₁ false := by
  unfold smallOriginStrip_ok at hst_ok
  rw [hrtSpec] at hst_ok
  dsimp only at hst_ok
  have hs2 := (Bool.and_eq_true _ _).mp hst_ok
  have hr2 := (Bool.and_eq_true _ _).mp hs2.2
  have hr1 := (Bool.and_eq_true _ _).mp hr2.1
  have hr_bds := of_decide_eq_true hr1.1
  have hrt_cut : (rt.rCut : ℝ) ≤ (st.rCutRToOne : ℝ) := by exact_mod_cast hr_bds.2.2
  have hc1_rt : rt.c₁Box.mem c₁ := intervalContainsQ_mem hr1.2 hc1_lo hc1_hi
  have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0_0 hcc
  have hcert := smallOriginRToOneSub_sound bundle.basis (ratIntervalOfQ rLo rHi) rt.c₁Box
    rt.rCut rHi rt.A rt.cDelta rt.uppSc rt.upSc rt.uScMax rt.strict
    (if rt.nRSplit ≤ 1 then 32 else rt.nRSplit)
    hconc hq hr2.2 hband hρ_mem hρ0 hρ_le hc1_rt hc1_pos
    (le_trans (mul_le_mul_of_nonneg_right hrt_cut hc1_pos.le) hc0_ge) hcc
  exact bellmanDualCert_of_bool hcert false (by simp)

private lemma smallOriginStripsCovered_box_sound
    {rLo rHi : ℚ} (bundle : BandCoverBundle)
    (hband : bundle.basis.rhoLoR < bundle.basis.rhoHiR)
    (hconc : concav512_ok bundle.basis (ratIntervalOfQ rLo rHi) = true)
    (hq : ∀ p ∈ bundle.basis.powers, 0 < p.1)
    (hcov : smallOriginStripsCovered rLo rHi bundle = true)
    (hbank_feas : ∀ (i : Nat) (e : DualFeasSpec), bundle.bank[i]? = some e →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval e.dv u v ≤ bellmanK ρ u v)
    {ρ c₀ c₁ : ℝ} {c₀a c₀b c₁a c₁b : ℚ}
    (hρ_mem : (ratIntervalOfQ rLo rHi).mem ρ)
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (rHi : ℝ)) (hρ_abs : |ρ| ≤ 1)
    (hc0a : (c₀a : ℝ) ≤ c₀) (hc0b : c₀ ≤ (c₀b : ℝ))
    (hc1a : (c₁a : ℝ) ≤ c₁) (hc1b : c₁ ≤ (c₁b : ℝ))
    (hc0_0 : 0 ≤ c₀) (hcc : c₀ < c₁)
    (hleaf : ratIntervalsCover c₁a c₁b
      ((bundle.smallOriginStrips.filter (fun st =>
        decide (c₁a < st.c1Hi ∧ st.c1Lo < c₁b) && stripCoversBox c₀a c₀b c₁a c₁b st)).map
        (fun st => ratIntervalOfQ st.c1Lo st.c1Hi)) = true) :
    BellmanDualCert (evalUBasis bundle.basis ρ) ρ c₀ c₁ false := by
  unfold smallOriginStripsCovered at hcov
  have hstrips := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hcov).2
  obtain ⟨sb, hsb_m, hsb_x⟩ := ratIntervalsCover_mem _ c₁a c₁b hc1a hc1b hleaf
  rw [List.mem_map] at hsb_m
  rcases hsb_m with ⟨st, hst_f, rfl⟩
  rw [List.mem_filter] at hst_f
  have hst_ok := hstrips st hst_f.1
  have hbox := ((Bool.and_eq_true _ _).mp hst_f.2).2
  have hc1_bds : (st.c1Lo : ℝ) ≤ c₁ ∧ c₁ ≤ (st.c1Hi : ℝ) := by
    unfold ratIntervalOfQ RatInterval.mem at hsb_x
    dsimp only at hsb_x
    rwa [← Rat.cast_def, ← Rat.cast_def] at hsb_x
  have hc1_lo : (st.c1Lo : ℝ) ≤ c₁ := hc1_bds.1
  have hc1_hi : c₁ ≤ (st.c1Hi : ℝ) := hc1_bds.2
  have hc1_pos : 0 < c₁ := lt_of_le_of_lt hc0_0 hcc
  unfold stripCoversBox at hbox
  dsimp only at hbox
  rcases (Bool.or_eq_true _ _).mp hbox with h12 | h3
  · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
    · have ha2 := (Bool.and_eq_true _ _).mp h1
      have ha1 := (Bool.and_eq_true _ _).mp ha2.1
      have hcut : (st.rCutRToOne : ℝ) ≤ (st.rCutPolar : ℝ) := by
        exact_mod_cast of_decide_eq_true ha2.2
      cases hp : st.polarSpec? with
      | none => simp [hp] at ha1
      | some pSpecs =>
        cases hr : st.rToOneSpec? with
        | none => simp [hr] at ha1
        | some rt =>
          by_cases hc0_le : c₀ ≤ (st.rCutPolar : ℝ) * c₁
          · exact smallOriginStrip_polar_sound bundle st hband hconc hq hst_ok hp hbank_feas
              hρ_mem hρ0 hρ_le hρ_abs hc1_lo hc1_hi hc0_0 hcc hc0_le
          · have hc0_ge : (st.rCutRToOne : ℝ) * c₁ ≤ c₀ := by
              have hlt : (st.rCutPolar : ℝ) * c₁ < c₀ := lt_of_not_ge hc0_le
              exact le_trans (mul_le_mul_of_nonneg_right hcut hc1_pos.le) hlt.le
            exact smallOriginStrip_rToOne_sound bundle st hband hconc hq hst_ok hr
              hρ_mem hρ0 hρ_le hc1_lo hc1_hi hc0_0 hcc hc0_ge
    · have ha := (Bool.and_eq_true _ _).mp h2
      cases hp : st.polarSpec? with
      | none => simp [hp] at ha
      | some pSpecs =>
        have hpol_pos : (0 : ℝ) ≤ (st.rCutPolar : ℝ) := by
          have hst_pol := hst_ok
          unfold smallOriginStrip_ok at hst_pol
          rw [hp] at hst_pol
          have hs2 := (Bool.and_eq_true _ _).mp hst_pol
          have hs1 := (Bool.and_eq_true _ _).mp hs2.1
          have hp2 := (Bool.and_eq_true _ _).mp hs1.2
          have hp1 := (Bool.and_eq_true _ _).mp hp2.1
          have hbd : 0 < st.rCutPolar ∧ st.rCutPolar < 1 := of_decide_eq_true hp1.1
          exact_mod_cast hbd.1.le
        have hleR : (c₀b : ℝ) ≤ (st.rCutPolar : ℝ) * ((max c₁a st.c1Lo : ℚ) : ℝ) := by
          have hqR : ((c₀b : ℚ) : ℝ) ≤ ((st.rCutPolar * max c₁a st.c1Lo : ℚ) : ℝ) :=
            by exact_mod_cast of_decide_eq_true ha.2
          push_cast at hqR; exact hqR
        have hmax_le : ((max c₁a st.c1Lo : ℚ) : ℝ) ≤ c₁ := by
          push_cast; exact max_le hc1a hc1_lo
        have hc0_le : c₀ ≤ (st.rCutPolar : ℝ) * c₁ :=
          le_trans hc0b (le_trans hleR (mul_le_mul_of_nonneg_left hmax_le hpol_pos))
        exact smallOriginStrip_polar_sound bundle st hband hconc hq hst_ok hp hbank_feas
          hρ_mem hρ0 hρ_le hρ_abs hc1_lo hc1_hi hc0_0 hcc hc0_le
  · have ha := (Bool.and_eq_true _ _).mp h3
    cases hr : st.rToOneSpec? with
    | none => simp [hr] at ha
    | some rt =>
      have hr21_pos : (0 : ℝ) ≤ (st.rCutRToOne : ℝ) := by
        have hst_rt := hst_ok
        unfold smallOriginStrip_ok at hst_rt
        rw [hr] at hst_rt
        have hs2 := (Bool.and_eq_true _ _).mp hst_rt
        have hr2 := (Bool.and_eq_true _ _).mp hs2.2
        have hr1 := (Bool.and_eq_true _ _).mp hr2.1
        have hbd := of_decide_eq_true hr1.1
        exact_mod_cast hbd.1.le
      have hleR : (st.rCutRToOne : ℝ) * ((min c₁b st.c1Hi : ℚ) : ℝ) ≤ (c₀a : ℝ) := by
        have hqR : ((st.rCutRToOne * min c₁b st.c1Hi : ℚ) : ℝ) ≤ ((c₀a : ℚ) : ℝ) :=
          by exact_mod_cast of_decide_eq_true ha.2
        push_cast at hqR; exact hqR
      have hle_min : c₁ ≤ ((min c₁b st.c1Hi : ℚ) : ℝ) := by
        push_cast; exact le_min hc1b hc1_hi
      have hc0_ge : (st.rCutRToOne : ℝ) * c₁ ≤ c₀ :=
        le_trans (mul_le_mul_of_nonneg_left hle_min hr21_pos) (le_trans hleR hc0a)
      exact smallOriginStrip_rToOne_sound bundle st hband hconc hq hst_ok hr
        hρ_mem hρ0 hρ_le hc1_lo hc1_hi hc0_0 hcc hc0_ge

private lemma coverTree_sound
    {rLo rHi : ℚ} (bundle : BandCoverBundle)
    (hband : bundle.basis.rhoLoR < bundle.basis.rhoHiR)
    (hrLo_nn : 0 ≤ (rLo : ℝ))
    (hconc : concav512_ok bundle.basis (ratIntervalOfQ rLo rHi) = true)
    (hq : ∀ p ∈ bundle.basis.powers, 0 < p.1)
    (hbank_feas : ∀ (i : Nat) (e : DualFeasSpec), bundle.bank[i]? = some e →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rHi : ℝ) → dualEval e.dv u v ≤ bellmanK ρ u v)
    (hbankLo_feas : ∀ (i : Nat) (e : DualFeasSpec), bundle.bankLo[i]? = some e →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (rLo : ℝ) → dualEval e.dv u v ≤ bellmanK ρ u v)
    (hbox4_all : bundle.box4Corners.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_4corner_ok bundle.basis (ratIntervalOfQ rLo rHi) bx.c₀Box bx.c₁Box e.dv bx.strict) = true)
    (hbox4Interp_all : bundle.box4CornersInterp.all (fun bx =>
      bx.dvLoIdx < bundle.bankLo.length && bx.dvHiIdx < bundle.bank.length &&
        match bundle.bankLo[bx.dvLoIdx]?, bundle.bank[bx.dvHiIdx]? with
        | some eLo, some eHi =>
          dualCertBox_4corner_interp_ok bundle.basis rLo rHi eLo.dv eHi.dv
            bx.c₀a bx.c₀b bx.c₁a bx.c₁b bx.strict
        | _, _ => false) = true)
    (hdual_all : bundle.dualBoxes.all (fun bx =>
      bx.bankIdx < bundle.bank.length &&
        match bundle.bank[bx.bankIdx]? with
        | none => false
        | some e => dualCertBox_ok bundle.basis (ratIntervalOfQ rLo rHi) bx.c₀Box bx.c₁Box e.dv bx.strict) = true)
    (hmd_all : bundle.mdBoxes.all (fun mb =>
      mb.bankIdx < bundle.bank.length &&
        match bundle.bank[mb.bankIdx]? with
        | none => false
        | some e => dualCertMDBox_4corner_ok bundle.basis (ratIntervalOfQ rLo rHi) mb.mBox mb.dBox e.dv mb.strict) = true)
    (hcp_all : bundle.smallCPDivCs.all (fun sc =>
      sc.bankIdx < bundle.bank.length &&
        match bundle.bank[sc.bankIdx]? with
        | none => false
        | some e => smallCPDivC_collar_ok bundle.basis (ratIntervalOfQ rLo rHi) sc.c₁Box sc.δ₀ sc.pMin sc.u1Hi e.dv sc.strict) = true)
    (hdc_all : bundle.diagCollars.all (fun dc =>
      diagCollar_ok bundle.basis (ratIntervalOfQ rLo rHi) dc.cBox rHi dc.u2Lo dc.u2Hi dc.u1Lo dc.u1Hi dc.strict) = true)
    (hqc_all : bundle.diagQuadCollars.all (fun qc =>
      diagQuadCollar_ok bundle.basis (ratIntervalOfQ rLo rHi) qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) = true)
    (hqcc_all : bundle.diagQuadCornerCollars.all (fun qc =>
      diagQuadCornerCollar_ok bundle.basis (ratIntervalOfQ rLo rHi) qc.cBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict) = true)
    (hqcs_all : bundle.diagQuadSymmCollars.all (fun qc =>
      diagQuadCollarSymm_ok bundle.basis (ratIntervalOfQ rLo rHi) qc.mBox qc.dMax rHi qc.dv₀ qc.dv₁ qc.dv₂ qc.tree
        qc.nCSplit qc.nMSplit qc.strict) = true)
    (hanti_ok : (match bundle.antiCorner with
     | none => true
     | some ac => antiCornerFTC_ok bundle.basis (ratIntervalOfQ rLo rHi) ac.δ₀ ac.δ₁ ac.a₀ ac.a₁ ac.e₀B ac.e₁A
         ac.uHalfLo ac.uHalfHi ac.u1mδ0Hi ac.u1mδ1Hi) = true)
    (hanti_feas : ∀ ac, bundle.antiCorner = some ac →
      ∀ ρ : ℝ, (ratIntervalOfQ rLo rHi).mem ρ →
        ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
          dualEvalR
            { b := hRho ρ - (ac.a₁ : ℝ), a0 := ac.a₀, a1 := ac.a₁,
              e0A := 0, e0B := ac.e₀B, e1A := ac.e₁A, e1B := 0 } u v ≤ bellmanK ρ u v)
    (hpol_lt : (bundle.polarC1Max : ℝ) < 1 / 2)
    (hpol_sound : ∀ {ρ c₀ c₁ : ℝ} {c₀a c₀b c₁a c₁b : ℚ},
      (ratIntervalOfQ rLo rHi).mem ρ → 0 ≤ ρ → ρ ≤ (rHi : ℝ) → |ρ| ≤ 1 →
      (c₀a : ℝ) ≤ c₀ → c₀ ≤ (c₀b : ℝ) → (c₁a : ℝ) ≤ c₁ → c₁ ≤ (c₁b : ℝ) →
      0 ≤ c₀ → c₀ < c₁ →
      coverLeaf_ok bundle c₀a c₀b c₁a c₁b .polarOrigin = true →
      BellmanDualCert (evalUBasis bundle.basis ρ) ρ c₀ c₁ false)
    {ρ : ℝ} (hρ_mem : (ratIntervalOfQ rLo rHi).mem ρ)
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (rHi : ℝ)) (hρ_abs : |ρ| ≤ 1) :
    ∀ (c₀a c₀b c₁a c₁b : ℚ) (t : CoverTree2D),
      coverTree_ok bundle c₀a c₀b c₁a c₁b t = true →
      ∀ {c₀ c₁ : ℝ},
        (c₀a : ℝ) ≤ c₀ → c₀ ≤ (c₀b : ℝ) →
        (c₁a : ℝ) ≤ c₁ → c₁ ≤ (c₁b : ℝ) →
        0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
        ∀ needStrict : Bool,
          (needStrict = true → c₁ = 1 - c₀ ∧ 0 < c₀ ∧ c₀ < 1 / 2) →
          BellmanDualCert (evalUBasis bundle.basis ρ) ρ c₀ c₁ needStrict := by
  intro c₀a c₀b c₁a c₁b t
  induction t generalizing c₀a c₀b c₁a c₁b with
  | splitC0 mid lo hi ihlo ihhi =>
    intro hok c₀ c₁ hc0a hc0b hc1a hc1b hc0_0 hcc hc1_1 hne needStrict hns
    unfold coverTree_ok at hok
    have hp2 := (Bool.and_eq_true _ _).mp hok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    by_cases hc0_mid : c₀ ≤ (mid : ℝ)
    · exact ihlo c₀a mid c₁a c₁b hp1.2 hc0a hc0_mid hc1a hc1b hc0_0 hcc hc1_1 hne needStrict hns
    · exact ihhi mid c₀b c₁a c₁b hp2.2 (by linarith) hc0b hc1a hc1b hc0_0 hcc hc1_1 hne needStrict hns
  | splitC1 mid lo hi ihlo ihhi =>
    intro hok c₀ c₁ hc0a hc0b hc1a hc1b hc0_0 hcc hc1_1 hne needStrict hns
    unfold coverTree_ok at hok
    have hp2 := (Bool.and_eq_true _ _).mp hok
    have hp1 := (Bool.and_eq_true _ _).mp hp2.1
    by_cases hc1_mid : c₁ ≤ (mid : ℝ)
    · exact ihlo c₀a c₀b c₁a mid hp1.2 hc0a hc0b hc1a hc1_mid hc0_0 hcc hc1_1 hne needStrict hns
    · exact ihhi c₀a c₀b mid c₁b hp2.2 hc0a hc0b (by linarith) hc1b hc0_0 hcc hc1_1 hne needStrict hns
  | leaf lf =>
    intro hok c₀ c₁ hc0a hc0b hc1a hc1b hc0_0 hcc hc1_1 hne needStrict hns
    have hns_imp : needStrict = true → needStrictAt c₀a c₀b c₁a c₁b = true := by
      intro hnt
      obtain ⟨hc1_eq, hc0_pos, hc0_half⟩ := hns hnt
      unfold needStrictAt
      have hR := needStrictAt_of_antiDiag hc0a hc0b (hc1_eq ▸ hc1a) (hc1_eq ▸ hc1b) hc0_pos hc0_half
      have hR3 : ((c₀a : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by push_cast; exact hR.2.2
      exact decide_eq_true ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2.1, by exact_mod_cast hR3⟩
    cases lf with
    | vacuous =>
      unfold coverTree_ok coverLeaf_ok at hok
      have hle : (c₁b : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast of_decide_eq_true hok
      linarith
    | polarOrigin =>
      have hleaf_ok : coverLeaf_ok bundle c₀a c₀b c₁a c₁b .polarOrigin = true := hok
      unfold coverTree_ok coverLeaf_ok at hok
      have hbds := of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).1
      have hc1_le : c₁ ≤ (bundle.polarC1Max : ℝ) := le_trans hc1b (by exact_mod_cast hbds.2)
      cases needStrict
      · exact hpol_sound hρ_mem hρ0 hρ_le hρ_abs hc0a hc0b hc1a hc1b hc0_0 hcc hleaf_ok
      · obtain ⟨hc1_eq, hc0_pos, _⟩ := hns rfl
        exfalso
        linarith [hc0_pos, hc1_le, hc1_eq, hpol_lt]
    | antiCorner =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hac : bundle.antiCorner with
      | none => simp [hac] at hok
      | some ac =>
        simp only [hac] at hok
        have hbds := of_decide_eq_true hok
        have hc0_hi : c₀ ≤ (ac.δ₀ : ℝ) := le_trans hc0b (by exact_mod_cast hbds.1)
        have hc1_lo : 1 - (ac.δ₁ : ℝ) ≤ c₁ := by
          have h : (1 - ac.δ₁ : ℝ) ≤ (c₁a : ℝ) := by
            have h' : ((1 - ac.δ₁ : ℚ) : ℝ) ≤ (c₁a : ℝ) := by exact_mod_cast hbds.2
            push_cast at h'; exact h'
          linarith
        simp only [hac] at hanti_ok
        have hcert := antiCornerFTC_sound bundle.basis (ratIntervalOfQ rLo rHi)
          ac.δ₀ ac.δ₁ ac.a₀ ac.a₁ ac.e₀B ac.e₁A ac.uHalfLo ac.uHalfHi ac.u1mδ0Hi ac.u1mδ1Hi
          hconc hq hanti_ok hband hρ_mem hρ_abs hc0_0 hc0_hi hc1_lo hc1_1 hne
          (hanti_feas ac hac ρ hρ_mem)
        cases needStrict
        · exact bellmanDualCert_weaken hcert
        · exact hcert
    | box4Corner idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.box4Corners[idx]? with
      | none => simp [hget] at hok
      | some bx =>
        simp only [hget] at hok
        have hp2 := (Bool.and_eq_true _ _).mp hok
        have hp1 := (Bool.and_eq_true _ _).mp hp2.1
        have hbx_all := (Bool.and_eq_true _ _).mp (list_all_getElem? hbox4_all hget)
        cases hget_e : bundle.bank[bx.bankIdx]? with
        | none => simp [hget_e] at hbx_all
        | some e =>
          simp only [hget_e] at hbx_all
          have hcert := dualCertBox_4corner_sound bundle.basis (ratIntervalOfQ rLo rHi) bx.c₀Box bx.c₁Box
            e.dv bx.strict hconc hq hband hρ_mem hρ_abs
            (intervalContainsQ_mem hp1.1 hc0a hc0b) (intervalContainsQ_mem hp1.2 hc1a hc1b)
            (fun u v hu0 huv hv1 => hbank_feas bx.bankIdx e hget_e u v hu0 huv hv1 ρ hρ0 hρ_le)
            hbx_all.2
          exact bellmanDualCert_of_bool hcert needStrict
            (by cases needStrict <;> simp_all)
    | box4CornerInterp idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.box4CornersInterp[idx]? with
      | none => simp [hget] at hok
      | some bx =>
        simp only [hget] at hok
        have hp_lf := (Bool.and_eq_true _ _).mp hok
        have hbds_lf := of_decide_eq_true hp_lf.1
        have hc0_lo' : (bx.c₀a : ℝ) ≤ c₀ := le_trans (by exact_mod_cast hbds_lf.1) hc0a
        have hc0_hi' : c₀ ≤ (bx.c₀b : ℝ) := le_trans hc0b (by exact_mod_cast hbds_lf.2.1)
        have hc1_lo' : (bx.c₁a : ℝ) ≤ c₁ := le_trans (by exact_mod_cast hbds_lf.2.2.1) hc1a
        have hc1_hi' : c₁ ≤ (bx.c₁b : ℝ) := le_trans hc1b (by exact_mod_cast hbds_lf.2.2.2)
        have hbx_all := list_all_getElem? hbox4Interp_all hget
        have hbx2 := (Bool.and_eq_true _ _).mp hbx_all
        cases hgetLo : bundle.bankLo[bx.dvLoIdx]? with
        | none => simp [hgetLo] at hbx2
        | some eLo =>
          cases hgetHi : bundle.bank[bx.dvHiIdx]? with
          | none => simp [hgetLo, hgetHi] at hbx2
          | some eHi =>
            simp only [hgetLo, hgetHi] at hbx2
            have hr_lo : (rLo : ℝ) ≤ ρ := by
              unfold ratIntervalOfQ RatInterval.mem at hρ_mem
              dsimp only at hρ_mem
              rw [← Rat.cast_def] at hρ_mem
              exact hρ_mem.1
            have hrLo_nn : 0 ≤ (rLo : ℝ) := hrLo_nn
            have hcert := dualCertBox_4corner_interp_sound bundle.basis rLo rHi eLo.dv eHi.dv
              bx.c₀a bx.c₀b bx.c₁a bx.c₁b bx.strict hconc hq hr_lo hρ_le
              hc0_lo' hc0_hi' hc1_lo' hc1_hi'
              (fun u v hu0 huv hv1 => hbankLo_feas bx.dvLoIdx eLo hgetLo u v hu0 huv hv1 (rLo : ℝ) hrLo_nn le_rfl)
              (fun u v hu0 huv hv1 => hbank_feas bx.dvHiIdx eHi hgetHi u v hu0 huv hv1 (rHi : ℝ) (by linarith) le_rfl)
              hbx2.2
            exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | dualBox idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.dualBoxes[idx]? with
      | none => simp [hget] at hok
      | some bx =>
        simp only [hget] at hok
        have hp2 := (Bool.and_eq_true _ _).mp hok
        have hp1 := (Bool.and_eq_true _ _).mp hp2.1
        have hbx_all := (Bool.and_eq_true _ _).mp (list_all_getElem? hdual_all hget)
        cases hget_e : bundle.bank[bx.bankIdx]? with
        | none => simp [hget_e] at hbx_all
        | some e =>
          simp only [hget_e] at hbx_all
          have hcert := bellmanDualCert_of_dualBox bundle.basis (ratIntervalOfQ rLo rHi) bx.c₀Box bx.c₁Box
            e.dv bx.strict hband hρ_mem hρ_abs
            (intervalContainsQ_mem hp1.1 hc0a hc0b) (intervalContainsQ_mem hp1.2 hc1a hc1b)
            hc0_0 (le_trans hcc.le hc1_1) (le_trans hc0_0 hcc.le) hc1_1
            (fun u v hu0 huv hv1 => hbank_feas bx.bankIdx e hget_e u v hu0 huv hv1 ρ hρ0 hρ_le)
            hbx_all.2
          exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | smallCPDivC idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.smallCPDivCs[idx]? with
      | none => simp [hget] at hok
      | some sc =>
        simp only [hget] at hok
        have hp2 := (Bool.and_eq_true _ _).mp hok
        have hp1 := (Bool.and_eq_true _ _).mp hp2.1
        have hsc_all := (Bool.and_eq_true _ _).mp (list_all_getElem? hcp_all hget)
        cases hget_e : bundle.bank[sc.bankIdx]? with
        | none => simp [hget_e] at hsc_all
        | some e =>
          simp only [hget_e] at hsc_all
          have hc0_hi : c₀ ≤ (sc.δ₀ : ℝ) := le_trans hc0b (by exact_mod_cast of_decide_eq_true hp1.1)
          have hcert := smallCPDivC_collar_sound bundle.basis (ratIntervalOfQ rLo rHi) sc.c₁Box
            sc.δ₀ sc.pMin sc.u1Hi e.dv sc.strict hconc hq hsc_all.2 hband hρ_mem hρ_abs
            hc0_0 hc0_hi (intervalContainsQ_mem hp1.2 hc1a hc1b)
            (fun u v hu0 huv hv1 => hbank_feas sc.bankIdx e hget_e u v hu0 huv hv1 ρ hρ0 hρ_le)
          exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | diagCollar idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.diagCollars[idx]? with
      | none => simp [hget] at hok
      | some dc =>
        simp only [hget] at hok
        have hp1 := (Bool.and_eq_true _ _).mp hok
        have hdc_ok := list_all_getElem? hdc_all hget
        have hc0_mem := intervalContainsQ_mem hp1.1 hc0a (le_trans hcc.le hc1b)
        have hc1_mem := intervalContainsQ_mem hp1.1 (le_trans hc0a hcc.le) hc1b
        have hcert := diagCollar_sound bundle.basis (ratIntervalOfQ rLo rHi) dc.cBox rHi
          dc.u2Lo dc.u2Hi dc.u1Lo dc.u1Hi dc.strict hdc_ok hband hρ_mem hρ0 hρ_le
          hc0_mem hc1_mem hcc
        exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | rToOneCollar idx rMin cMin =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.diagCollars[idx]? with
      | none => simp [hget] at hok
      | some dc =>
        simp only [hget] at hok
        have hp2 := (Bool.and_eq_true _ _).mp hok
        have hp1 := (Bool.and_eq_true _ _).mp hp2.1
        have hbds := of_decide_eq_true hp1.1
        have hdc_ok := list_all_getElem? hdc_all hget
        have hrMin_pos : 0 < rMin := hbds.1
        have hcMin_pos : 0 < cMin := hbds.2.1
        have hc1_ge : (cMin : ℝ) ≤ c₁ := le_trans (by exact_mod_cast hbds.2.2.1) hc1a
        have hrMin_nn : (0 : ℝ) ≤ (rMin : ℝ) := by exact_mod_cast hrMin_pos.le
        have hc0_ge : (rMin : ℝ) * c₁ ≤ c₀ := by
          have h1 : (rMin : ℝ) * c₁ ≤ (rMin : ℝ) * (c₁b : ℝ) := mul_le_mul_of_nonneg_left hc1b hrMin_nn
          have h2 : (rMin : ℝ) * (c₁b : ℝ) ≤ (c₀a : ℝ) := by exact_mod_cast hbds.2.2.2
          linarith
        have hcBox_bds := hp1.2
        unfold intervalContainsQ at hcBox_bds
        have hc_bds := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcBox_bds).2
        have hcert := rToOneCollar_sound bundle.basis (ratIntervalOfQ rLo rHi) dc.cBox
          rMin cMin rHi dc.u2Lo dc.u2Hi dc.u1Lo dc.u1Hi dc.strict hrMin_pos hcMin_pos
          hc_bds.1 hc_bds.2 hdc_ok hband hρ_mem hρ0 hρ_le hc1_ge hc1_1 hc0_ge hcc
        exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | diagQuad idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.diagQuadCollars[idx]? with
      | none => simp [hget] at hok
      | some qc =>
        simp only [hget] at hok
        have hp2 := (Bool.and_eq_true _ _).mp hok
        have hp1 := (Bool.and_eq_true _ _).mp hp2.1
        have hqc_ok := list_all_getElem? hqc_all hget
        set m := (c₀ + c₁) / 2
        set d := (c₁ - c₀) / 2
        have hm_lo : (((c₀a + c₁a) / 2 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
        have hm_hi : m ≤ (((c₀b + c₁b) / 2 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
        have hm_mem := intervalContainsQ_mem hp1.1 hm_lo hm_hi
        have hd0 : 0 < d := by dsimp [d]; linarith
        have hd_le : d ≤ (qc.dMax : ℝ) := by
          have h1 : d ≤ (((c₁b - c₀a) / 2 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
          have h2 : (((c₁b - c₀a) / 2 : ℚ) : ℝ) ≤ (qc.dMax : ℝ) := by
            exact_mod_cast of_decide_eq_true hp1.2
          linarith
        have hcert := diagQuadCollar_sound bundle.basis (ratIntervalOfQ rLo rHi) qc.mBox qc.dMax rHi
          qc.dv₀ qc.dv₁ qc.dv₂ qc.tree qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict
          hqc_ok hband hρ_mem hρ0 hρ_le hm_mem hd0 hd_le
        have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
        have hm_add : m + d = c₁ := by dsimp [m, d]; ring
        rw [hm_sub, hm_add] at hcert
        exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | diagQuadCorner idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.diagQuadCornerCollars[idx]? with
      | none => simp [hget] at hok
      | some qc =>
        simp only [hget] at hok
        have hp1 := (Bool.and_eq_true _ _).mp hok
        have hqc_ok := list_all_getElem? hqcc_all hget
        have hc0_mem := intervalContainsQ_mem hp1.1 hc0a (le_trans hcc.le hc1b)
        have hc1_mem := intervalContainsQ_mem hp1.1 (le_trans hc0a hcc.le) hc1b
        have hcert := diagQuadCornerCollar_sound bundle.basis (ratIntervalOfQ rLo rHi) qc.cBox qc.dMax rHi
          qc.dv₀ qc.dv₁ qc.dv₂ qc.tree qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict
          hqc_ok hband hρ_mem hρ0 hρ_le hc0_mem hc1_mem hcc
        exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | diagQuadSymm idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.diagQuadSymmCollars[idx]? with
      | none => simp [hget] at hok
      | some qc =>
        simp only [hget] at hok
        have hp2 := (Bool.and_eq_true _ _).mp hok
        have hp1 := (Bool.and_eq_true _ _).mp hp2.1
        have hqc_ok := list_all_getElem? hqcs_all hget
        set m := (c₀ + c₁) / 2
        set d := (c₁ - c₀) / 2
        have hm_lo : (((c₀a + c₁a) / 2 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
        have hm_hi : m ≤ (((c₀b + c₁b) / 2 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
        have hm_mem := intervalContainsQ_mem hp1.1 hm_lo hm_hi
        have hd0 : 0 < d := by dsimp [d]; linarith
        have hd_le : d ≤ (qc.dMax : ℝ) := by
          have h1 : d ≤ (((c₁b - c₀a) / 2 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
          have h2 : (((c₁b - c₀a) / 2 : ℚ) : ℝ) ≤ (qc.dMax : ℝ) := by
            exact_mod_cast of_decide_eq_true hp1.2
          linarith
        have hcert := diagQuadCollarSymm_sound bundle.basis (ratIntervalOfQ rLo rHi) qc.mBox qc.dMax rHi
          qc.dv₀ qc.dv₁ qc.dv₂ qc.tree qc.nCSplit qc.nMSplit qc.strict
          hqc_ok hband hρ_mem hρ0 hρ_le hm_mem hd0 hd_le
        have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
        have hm_add : m + d = c₁ := by dsimp [m, d]; ring
        rw [hm_sub, hm_add] at hcert
        exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | mdBox idx =>
      unfold coverTree_ok coverLeaf_ok at hok
      cases hget : bundle.mdBoxes[idx]? with
      | none => simp [hget] at hok
      | some mb =>
        simp only [hget] at hok
        have hp2 := (Bool.and_eq_true _ _).mp hok
        have hp1 := (Bool.and_eq_true _ _).mp hp2.1
        have hmb_all := (Bool.and_eq_true _ _).mp (list_all_getElem? hmd_all hget)
        cases hget_e : bundle.bank[mb.bankIdx]? with
        | none => simp [hget_e] at hmb_all
        | some e =>
          simp only [hget_e] at hmb_all
          set m := (c₀ + c₁) / 2
          set d := (c₁ - c₀) / 2
          have hm_mem : mb.mBox.mem m := intervalContainsQ_mem hp1.1
            (by push_cast; dsimp [m]; linarith) (by push_cast; dsimp [m]; linarith)
          have hd_mem : mb.dBox.mem d := intervalContainsQ_mem hp1.2
            (by push_cast; dsimp [d]; linarith) (by push_cast; dsimp [d]; linarith)
          have hcert := dualCertMDBox_4corner_sound bundle.basis (ratIntervalOfQ rLo rHi) mb.mBox mb.dBox
            e.dv mb.strict hconc hq hband hρ_mem hρ_abs hm_mem hd_mem
            (fun u v hu0 huv hv1 => hbank_feas mb.bankIdx e hget_e u v hu0 huv hv1 ρ hρ0 hρ_le)
            hmb_all.2
          have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
          have hm_add : m + d = c₁ := by dsimp [m, d]; ring
          rw [hm_sub, hm_add] at hcert
          exact bellmanDualCert_of_bool hcert needStrict (by cases needStrict <;> simp_all)
    | diagMDSector mStrips =>
      unfold coverTree_ok coverLeaf_ok at hok
      have hp2 := (Bool.and_eq_true _ _).mp hok
      have hp1 := (Bool.and_eq_true _ _).mp hp2.1
      set m := (c₀ + c₁) / 2
      set d := (c₁ - c₀) / 2
      have hm_lo : (((c₀a + c₁a) / 2 : ℚ) : ℝ) ≤ m := by push_cast; dsimp [m]; linarith
      have hm_hi : m ≤ (((c₀b + c₁b) / 2 : ℚ) : ℝ) := by push_cast; dsimp [m]; linarith
      have hd0 : 0 < d := by dsimp [d]; linarith
      have hd_hi : d ≤ (((c₁b - c₀a) / 2 : ℚ) : ℝ) := by push_cast; dsimp [d]; linarith
      obtain ⟨mb, hmb_m, hmb_x⟩ := ratIntervalsCover_mem (mStrips.map (·.mBox))
        ((c₀a + c₁a) / 2) ((c₀b + c₁b) / 2) hm_lo hm_hi hp1.2
      rw [List.mem_map] at hmb_m
      rcases hmb_m with ⟨st, hst_m, rfl⟩
      have hst_ok := List.all_eq_true.mp hp2.2 st hst_m
      unfold diagMDStrip_ok at hst_ok
      dsimp only at hst_ok
      have hs1 := (Bool.and_eq_true _ _).mp hst_ok
      cases hget_q : diagMDStripQuad bundle st with
      | none => simp [hget_q] at hs1
      | some qval =>
        rcases qval with ⟨qmBox, qdMax, qStrict⟩
        simp only [hget_q] at hs1
        have hq2 := (Bool.and_eq_true _ _).mp hs1.2
        have hq1 := (Bool.and_eq_true _ _).mp hq2.1
        have hm_qc : qmBox.mem m :=
          intervalContainsQ_mem hq1.1 (ratInterval_cast_bounds st.mBox hmb_x).1
            (ratInterval_cast_bounds st.mBox hmb_x).2
        have hns_q : (!needStrictAt c₀a c₀b c₁a c₁b || qStrict) = true := hq1.2
        have hns_q' : (!needStrict || qStrict) = true := by
          cases needStrict
          · simp
          · simp only [Bool.not_true, Bool.false_or] at hns_q ⊢
            simpa [hns_imp rfl] using hns_q
        by_cases hd_le_max : d ≤ (qdMax : ℝ)
        · have hcert : BellmanDualCert (evalUBasis bundle.basis ρ) ρ (m - d) (m + d) qStrict := by
            unfold diagMDStripQuad at hget_q
            cases hus : st.useSymm
            · simp only [hus, Bool.false_eq_true, ↓reduceIte] at hget_q
              cases hget_c : bundle.diagQuadCollars[st.quadIdx]? with
              | none => simp [hget_c] at hget_q
              | some qc =>
                simp only [hget_c, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget_q
                rcases hget_q with ⟨rfl, rfl, rfl⟩
                exact diagQuadCollar_sound bundle.basis (ratIntervalOfQ rLo rHi) qc.mBox qc.dMax rHi
                  qc.dv₀ qc.dv₁ qc.dv₂ qc.tree qc.u2Lo qc.u2Hi qc.u1Lo qc.u1Hi qc.strict
                  (list_all_getElem? hqc_all hget_c) hband hρ_mem hρ0 hρ_le hm_qc hd0 hd_le_max
            · simp only [hus, ↓reduceIte] at hget_q
              cases hget_s : bundle.diagQuadSymmCollars[st.quadIdx]? with
              | none => simp [hget_s] at hget_q
              | some qc =>
                simp only [hget_s, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget_q
                rcases hget_q with ⟨rfl, rfl, rfl⟩
                exact diagQuadCollarSymm_sound bundle.basis (ratIntervalOfQ rLo rHi) qc.mBox qc.dMax rHi
                  qc.dv₀ qc.dv₁ qc.dv₂ qc.tree qc.nCSplit qc.nMSplit qc.strict
                  (list_all_getElem? hqcs_all hget_s) hband hρ_mem hρ0 hρ_le hm_qc hd0 hd_le_max
          have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
          have hm_add : m + d = c₁ := by dsimp [m, d]; ring
          rw [hm_sub, hm_add] at hcert
          exact bellmanDualCert_of_bool hcert needStrict hns_q'
        · have hd_ge_max : (qdMax : ℝ) ≤ d := by linarith
          have hd_branch := hq2.2
          have hnot_le : ¬(((c₁b - c₀a) / 2 : ℚ) ≤ qdMax) := by
            intro h
            have : (((c₁b - c₀a) / 2 : ℚ) : ℝ) ≤ (qdMax : ℝ) := by exact_mod_cast h
            linarith
          simp only [hnot_le, decide_false, Bool.false_eq_true, ↓reduceIte] at hd_branch
          have hd_cov := (Bool.and_eq_true _ _).mp hd_branch
          set dBoxes := st.mdIdxs.filterMap (fun i =>
            match bundle.mdBoxes[i]? with
            | none => none
            | some mb =>
              if intervalContainsQ mb.mBox ((st.mBox.loN : ℚ) / (st.mBox.loD : ℚ))
                  ((st.mBox.hiN : ℚ) / (st.mBox.hiD : ℚ)) &&
                 (!needStrictAt c₀a c₀b c₁a c₁b || mb.strict) then some mb.dBox else none)
          obtain ⟨db, hdb_m, hdb_x⟩ := ratIntervalsCover_mem dBoxes qdMax ((c₁b - c₀a) / 2)
            hd_ge_max hd_hi hd_cov.2
          rw [List.mem_filterMap] at hdb_m
          rcases hdb_m with ⟨idx, _, hfm⟩
          cases hget_mb : bundle.mdBoxes[idx]? with
          | none => simp [hget_mb] at hfm
          | some mb =>
            simp only [hget_mb] at hfm
            split_ifs at hfm with hmb_cond
            injection hfm with hdb_eq
            subst hdb_eq
            have hmb_c := (Bool.and_eq_true _ _).mp hmb_cond
            have hmb_all := (Bool.and_eq_true _ _).mp (list_all_getElem? hmd_all hget_mb)
            cases hget_e : bundle.bank[mb.bankIdx]? with
            | none => simp [hget_e] at hmb_all
            | some e =>
              simp only [hget_e] at hmb_all
              have hm_mb : mb.mBox.mem m :=
                intervalContainsQ_mem hmb_c.1 (ratInterval_cast_bounds st.mBox hmb_x).1
                  (ratInterval_cast_bounds st.mBox hmb_x).2
              have hcert := dualCertMDBox_4corner_sound bundle.basis (ratIntervalOfQ rLo rHi) mb.mBox mb.dBox
                e.dv mb.strict hconc hq hband hρ_mem hρ_abs hm_mb hdb_x
                (fun u v hu0 huv hv1 => hbank_feas mb.bankIdx e hget_e u v hu0 huv hv1 ρ hρ0 hρ_le)
                hmb_all.2
              have hm_sub : m - d = c₀ := by dsimp [m, d]; ring
              have hm_add : m + d = c₁ := by dsimp [m, d]; ring
              rw [hm_sub, hm_add] at hcert
              have hns_mb : (!needStrictAt c₀a c₀b c₁a c₁b || mb.strict) = true := hmb_c.2
              have hns_mb' : (!needStrict || mb.strict) = true := by
                cases needStrict
                · simp
                · simp only [Bool.not_true, Bool.false_or] at hns_mb ⊢
                  simpa [hns_imp rfl] using hns_mb
              exact bellmanDualCert_of_bool hcert needStrict hns_mb'

/-- **Unified Band Certificate Glue Theorem**:
    Given a `BandCoverBundle` verified by `bandCoverBundle_ok rLo rHi bundle = true`
    (plus the anti-diagonal endpoint feasibility `hanti_feas` if `bundle.antiCorner` is present),
    concludes `MflConj39.Conj39At n ρ` for all `n ≥ 1` and all `ρ` with `rLo ≤ |ρ| ≤ rHi`. -/
theorem conj39At_of_bandCovers
    (rLo rHi : ℚ) (bundle : BandCoverBundle)
    (hq : ∀ p ∈ bundle.basis.powers, 0 < p.1)
    (hbundle_ok : bandCoverBundle_ok rLo rHi bundle = true)
    (hanti_feas : ∀ ac, bundle.antiCorner = some ac →
      ∀ ρ : ℝ, (ratIntervalOfQ rLo rHi).mem ρ →
        ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
          dualEvalR
            { b := hRho ρ - (ac.a₁ : ℝ), a0 := ac.a₀, a1 := ac.a₁,
              e0A := 0, e0B := ac.e₀B, e1A := ac.e₁A, e1B := 0 } u v ≤ bellmanK ρ u v)
    {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ |ρ|) (hρ_hi : |ρ| ≤ (rHi : ℝ)) :
    MflConj39.Conj39At n ρ := by
  unfold bandCoverBundle_ok at hbundle_ok
  dsimp only at hbundle_ok
  have hp19 := (Bool.and_eq_true _ _).mp hbundle_ok
  have hp18 := (Bool.and_eq_true _ _).mp hp19.1
  have hp17 := (Bool.and_eq_true _ _).mp hp18.1
  have hp16 := (Bool.and_eq_true _ _).mp hp17.1
  have hp15 := (Bool.and_eq_true _ _).mp hp16.1
  have hp14 := (Bool.and_eq_true _ _).mp hp15.1
  have hp13 := (Bool.and_eq_true _ _).mp hp14.1
  have hp12 := (Bool.and_eq_true _ _).mp hp13.1
  have hp11 := (Bool.and_eq_true _ _).mp hp12.1
  have hp10 := (Bool.and_eq_true _ _).mp hp11.1
  have hp9 := (Bool.and_eq_true _ _).mp hp10.1
  have hp8 := (Bool.and_eq_true _ _).mp hp9.1
  have hp7 := (Bool.and_eq_true _ _).mp hp8.1
  have hp6 := (Bool.and_eq_true _ _).mp hp7.1
  have hp5 := (Bool.and_eq_true _ _).mp hp6.1
  have hp4 := (Bool.and_eq_true _ _).mp hp5.1
  have hp3 := (Bool.and_eq_true _ _).mp hp4.1
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbds := of_decide_eq_true hp1.2
  have hrLo_pos : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hbds.1
  have hrLo_lt1 : (rLo : ℝ) < 1 := by exact_mod_cast lt_of_le_of_lt hbds.2.1 hbds.2.2.1
  have hrHi_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hbds.2.2.1
  have hband : bundle.basis.rhoLoR < bundle.basis.rhoHiR := by
    have hq : ((bundle.basis.rhoLoQ : ℚ) : ℝ) < ((bundle.basis.rhoHiQ : ℚ) : ℝ) := by
      exact_mod_cast hbds.2.2.2
    unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ at hq
    unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
    push_cast at hq; exact hq
  have hρ_abs_pos : 0 < |ρ| := lt_of_lt_of_le hrLo_pos hρ_lo
  have hρ_abs_lt1 : |ρ| < 1 := lt_of_le_of_lt hρ_hi hrHi_lt1
  have hρ_mem : (ratIntervalOfQ rLo rHi).mem |ρ| := ratIntervalOfQ_mem hρ_lo hρ_hi
  have hρ_abs_abs : |(|ρ|)| ≤ 1 := by rw [abs_abs]; exact hρ_abs_lt1.le
  have hρ_abs_nn : 0 ≤ |ρ| := abs_nonneg ρ
  have hconc : concav512_ok bundle.basis (ratIntervalOfQ rLo rHi) = true := hp2.2
  have heval1d_all : ∀ c : ℝ, 0 < c → c < 1 → c ≠ 1 / 2 →
      Real.sqrt c + Real.sqrt (1 - c) - Real.sqrt 2 + (2 * hRho |ρ| - 1) <
        evalUBasis bundle.basis |ρ| c + evalUBasis bundle.basis |ρ| (1 - c) - 1 := by
    by_cases hcomb : bundle.useCombined1D = true
    · have heval1d : eval1DCombined_ok bundle.basis (ratIntervalOfQ rLo rHi)
          bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2 = true := by
        simpa [hcomb] using hp3.2
      exact fun c hc0 hc1 hhalf => eval1DCombined_sound bundle.basis (ratIntervalOfQ rLo rHi)
        bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2 heval1d hρ_mem hρ_abs_abs hc0 hc1 hhalf
    · have heval1d : eval1D_ok bundle.basis (ratIntervalOfQ rLo rHi)
          bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2 = true := by
        simpa [hcomb] using hp3.2
      exact fun c hc0 hc1 hhalf => eval1D_sound bundle.basis (ratIntervalOfQ rLo rHi)
        bundle.cCut1D bundle.tree1D_1 bundle.tree1D_2 heval1d hρ_mem hρ_abs_abs hc0 hc1 hhalf
  have hbank_all := List.all_eq_true.mp hp4.2
  have hbank_feas : ∀ (i : Nat) (e : DualFeasSpec), bundle.bank[i]? = some e →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ r : ℝ, 0 ≤ r → r ≤ (rHi : ℝ) → dualEval e.dv u v ≤ bellmanK r u v := by
    intro i e hget
    have he_ok := hbank_all e (List.mem_of_getElem? hget)
    exact dualVec7_smallOrigin_feasible_of_tree (by linarith [hbds.1, hbds.2.1]) hrHi_lt1.le he_ok
  have hbankLo_all := List.all_eq_true.mp hp5.2
  have hbankLo_feas : ∀ (i : Nat) (e : DualFeasSpec), bundle.bankLo[i]? = some e →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        ∀ r : ℝ, 0 ≤ r → r ≤ (rLo : ℝ) → dualEval e.dv u v ≤ bellmanK r u v := by
    intro i e hget
    have he_ok := hbankLo_all e (List.mem_of_getElem? hget)
    exact dualVec7_smallOrigin_feasible_of_tree hrLo_pos.le hrLo_lt1.le he_ok
  have hpol_cov := hp18.2
  have hpol_lt : (bundle.polarC1Max : ℝ) < 1 / 2 := by
    unfold smallOriginCovered at hpol_cov
    by_cases hEmp : bundle.smallOriginStrips.isEmpty = true
    · simp only [hEmp, ↓reduceIte] at hpol_cov
      unfold polarSectorCovered at hpol_cov
      have hpc := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpol_cov).1).1
      have hpc2 : (bundle.polarC1Max : ℚ) < (1 / 2 : ℚ) := hpc.2
      simpa using (show ((bundle.polarC1Max : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) from by exact_mod_cast hpc2)
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hpol_cov
      unfold smallOriginStripsCovered at hpol_cov
      have hpc := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hpol_cov).1).1
      have hpc2 : (bundle.polarC1Max : ℚ) < (1 / 2 : ℚ) := hpc.2
      simpa using (show ((bundle.polarC1Max : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) from by exact_mod_cast hpc2)
  have hpol_sound : ∀ {r c₀ c₁ : ℝ} {c₀a c₀b c₁a c₁b : ℚ},
      (ratIntervalOfQ rLo rHi).mem r → 0 ≤ r → r ≤ (rHi : ℝ) → |r| ≤ 1 →
      (c₀a : ℝ) ≤ c₀ → c₀ ≤ (c₀b : ℝ) → (c₁a : ℝ) ≤ c₁ → c₁ ≤ (c₁b : ℝ) →
      0 ≤ c₀ → c₀ < c₁ →
      coverLeaf_ok bundle c₀a c₀b c₁a c₁b .polarOrigin = true →
      BellmanDualCert (evalUBasis bundle.basis r) r c₀ c₁ false := by
    intro r c₀ c₁ c₀a c₀b c₁a c₁b hrm hr0 hrle hrabs hc0a hc0b hc1a hc1b hc0 hcc hleaf
    unfold coverLeaf_ok at hleaf
    have hp_lf := (Bool.and_eq_true _ _).mp hleaf
    have hbds_lf := of_decide_eq_true hp_lf.1
    have hc1_le : c₁ ≤ (bundle.polarC1Max : ℝ) := le_trans hc1b (by exact_mod_cast hbds_lf.2)
    unfold smallOriginCovered at hpol_cov
    by_cases hEmp : bundle.smallOriginStrips.isEmpty = true
    · simp only [hEmp, ↓reduceIte] at hpol_cov
      exact polarSectorCovered_sound bundle hband hconc hq hpol_cov hp11.2 hp12.2 hbank_feas
        hrm hr0 hrle hrabs hc0 hcc hc1_le
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hpol_cov
      have hstrip_cov := hp_lf.2
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hstrip_cov
      exact smallOriginStripsCovered_box_sound bundle hband hconc hq hpol_cov hbank_feas
        hrm hr0 hrle hrabs hc0a hc0b hc1a hc1b hc0 hcc hstrip_cov
  have htree : ∀ {c₀ c₁ : ℝ},
      ((0 : ℚ) : ℝ) ≤ c₀ → c₀ ≤ ((1 : ℚ) : ℝ) →
      ((0 : ℚ) : ℝ) ≤ c₁ → c₁ ≤ ((1 : ℚ) : ℝ) →
      0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 → ¬(c₀ = 0 ∧ c₁ = 1) →
      ∀ needStrict : Bool,
        (needStrict = true → c₁ = 1 - c₀ ∧ 0 < c₀ ∧ c₀ < 1 / 2) →
        BellmanDualCert (evalUBasis bundle.basis |ρ|) |ρ| c₀ c₁ needStrict := by
    intro c₀ c₁ hc0a
    exact coverTree_sound bundle hband hrLo_pos.le hconc hq hbank_feas hbankLo_feas
      hp6.2 hp7.2 hp8.2 hp9.2 hp10.2 hp13.2 hp14.2 hp15.2 hp16.2 hp17.2 hanti_feas hpol_lt hpol_sound
      hρ_mem hρ_abs_nn hρ_hi hρ_abs_abs 0 1 0 1 bundle.coverTree hp19.2 hc0a
  refine conj39At_of_bellmanDual_abs hρ_abs_pos hρ_abs_lt1
    (evalUBasis_zero bundle.basis hq |ρ|).le
    (evalUBasis_one bundle.basis |ρ|).le
    (evalUBasis_half bundle.basis |ρ|)
    heval1d_all
    ?_ ?_ hn
  · intro c₀ c₁ hc0 hcc hc1 hne
    exact htree (by norm_num; exact hc0) (by norm_num; exact le_trans hcc.le hc1)
      (by norm_num; exact le_trans hc0 hcc.le) (by norm_num; exact hc1)
      hc0 hcc hc1 hne false (by simp)
  · intro c₀ hc0 hc_half
    exact htree (by norm_num; exact hc0.le) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      hc0.le (by linarith) (by linarith) (fun ⟨h1, _⟩ => by linarith)
      true (fun _ => ⟨rfl, hc0, hc_half⟩)

/-! ### 4. Anti-Diagonal Endpoint Feasibility (`antiCorner_feas_of_box_and_tree`) -/

section AntiCornerFeas

private def acBp (bρ : Ball48) : Ball48 := bClamp01 (bDiv (bAdd b1 bρ) b2)
private def acBd (bρ : Ball48) : Ball48 := bClamp01 (bDiv (bSub b1 bρ) b2)
private def acBs1 (bρ buC bvC : Ball48) : Ball48 :=
  bClamp01 (bAdd (bMul (acBp bρ) buC) (bMul (acBd bρ) bvC))
private def acBs2 (bρ buC bvC : Ball48) : Ball48 :=
  bClamp01 (bAdd (bMul (acBd bρ) buC) (bMul (acBp bρ) bvC))
private def acBz1 (bρ buC bvC : Ball48) : Ball48 :=
  bAdd (bSqrt (acBs1 bρ buC bvC)) (bSqrt (acBd bρ))
private def acBz2 (bρ buC bvC : Ball48) : Ball48 :=
  bAdd (bSqrt (acBs2 bρ buC bvC)) (bSqrt (acBp bρ))

private lemma acBp_sound {bρ : Ball48} {ρ : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1) (hok : (acBp bρ).ok = true) :
    (acBp bρ).contains ((1 + ρ) / 2) := by
  unfold acBp at hok ⊢
  have hρ_b := abs_le.mp hρ1
  have hrp_ok := bClamp01_ok_imp' hok
  have hp_add_ok := (bDiv_ok_imp hrp_ok).1
  exact bClamp01_sound (bDiv_sound (bAdd_sound b1_sound hρ hp_add_ok) b2_sound hrp_ok).2
    (by linarith only [hρ_b.1]) (by linarith only [hρ_b.2])

private lemma acBd_sound {bρ : Ball48} {ρ : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1) (hok : (acBd bρ).ok = true) :
    (acBd bρ).contains ((1 - ρ) / 2) := by
  unfold acBd at hok ⊢
  have hρ_b := abs_le.mp hρ1
  have hrd_ok := bClamp01_ok_imp' hok
  have hd_sub_ok := (bDiv_ok_imp hrd_ok).1
  exact bClamp01_sound (bDiv_sound (bSub_sound b1_sound hρ hd_sub_ok) b2_sound hrd_ok).2
    (by linarith only [hρ_b.2]) (by linarith only [hρ_b.1])

private lemma acBz1_sound {bρ buC bvC : Ball48} {ρ u v : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hu : buC.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bvC.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (acBz1 bρ buC bvC).ok = true) :
    (acBz1 bρ buC bvC).contains (Real.sqrt (((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v) + Real.sqrt ((1 - ρ) / 2)) := by
  unfold acBz1 at hok ⊢
  have hadd_ok := bAdd_ok_imp hok
  have hbs1_ok := bSqrt_ok_imp hadd_ok.1
  have hbd_ok := bSqrt_ok_imp hadd_ok.2
  have hrs1_ok : (bAdd (bMul (acBp bρ) buC) (bMul (acBd bρ) bvC)).ok = true := by
    unfold acBs1 at hbs1_ok; exact bClamp01_ok_imp' hbs1_ok
  have hrs1_parts := bAdd_ok_imp hrs1_ok
  have hbp := acBp_sound hρ hρ1 (bMul_ok_imp hrs1_parts.1).1
  have hbd := acBd_sound hρ hρ1 hbd_ok
  have hρ_b := abs_le.mp hρ1
  have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith only [hρ_b.1]
  have hd0 : 0 ≤ (1 - ρ) / 2 := by linarith only [hρ_b.2]
  have hs1_0 : 0 ≤ ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v :=
    add_nonneg (mul_nonneg hp0 hu0) (mul_nonneg hd0 hv0)
  have hs1_1 : ((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hu1 hp0
    have h2 := mul_le_mul_of_nonneg_left hv1 hd0
    linarith
  have hbs1 : (acBs1 bρ buC bvC).contains (((1 + ρ) / 2) * u + ((1 - ρ) / 2) * v) := by
    unfold acBs1
    exact bClamp01_sound
      (bAdd_sound (bMul_sound hbp hu hrs1_parts.1) (bMul_sound hbd hv hrs1_parts.2) hrs1_ok) hs1_0 hs1_1
  exact bAdd_sound (bSqrt_sound hbs1 hadd_ok.1).2 (bSqrt_sound hbd hadd_ok.2).2 hok

private lemma acBz2_sound {bρ buC bvC : Ball48} {ρ u v : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hu : buC.contains u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : bvC.contains v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hok : (acBz2 bρ buC bvC).ok = true) :
    (acBz2 bρ buC bvC).contains (Real.sqrt (((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v) + Real.sqrt ((1 + ρ) / 2)) := by
  unfold acBz2 at hok ⊢
  have hadd_ok := bAdd_ok_imp hok
  have hbs2_ok := bSqrt_ok_imp hadd_ok.1
  have hbp_ok := bSqrt_ok_imp hadd_ok.2
  have hrs2_ok : (bAdd (bMul (acBd bρ) buC) (bMul (acBp bρ) bvC)).ok = true := by
    unfold acBs2 at hbs2_ok; exact bClamp01_ok_imp' hbs2_ok
  have hrs2_parts := bAdd_ok_imp hrs2_ok
  have hbp := acBp_sound hρ hρ1 hbp_ok
  have hbd := acBd_sound hρ hρ1 (bMul_ok_imp hrs2_parts.1).1
  have hρ_b := abs_le.mp hρ1
  have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith only [hρ_b.1]
  have hd0 : 0 ≤ (1 - ρ) / 2 := by linarith only [hρ_b.2]
  have hs2_0 : 0 ≤ ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v :=
    add_nonneg (mul_nonneg hd0 hu0) (mul_nonneg hp0 hv0)
  have hs2_1 : ((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hu1 hd0
    have h2 := mul_le_mul_of_nonneg_left hv1 hp0
    linarith
  have hbs2 : (acBs2 bρ buC bvC).contains (((1 - ρ) / 2) * u + ((1 + ρ) / 2) * v) := by
    unfold acBs2
    exact bClamp01_sound
      (bAdd_sound (bMul_sound hbd hu hrs2_parts.1) (bMul_sound hbp hv hrs2_parts.2) hrs2_ok) hs2_0 hs2_1
  exact bAdd_sound (bSqrt_sound hbs2 hadd_ok.1).2 (bSqrt_sound hbp hadd_ok.2).2 hok

/-- `Ball48` corner check on `[0, δc] × [1 - δc, 1]` for `antiCorner` dual feasibility:
    rationalizes `√(p u + d v) - √d = (p u - d (1 - v)) / (√(p u + d v) + √d)` and
    `√(d u + p v) - √p = (d u - p (1 - v)) / (√(d u + p v) + √p)`, and checks
    `Cu ≥ a₀ + e₀B / 2` and `Cy ≤ a₁ - e₁A / 2` over `bρ`. -/
def antiCornerBoxPred (bρ : Ball48) (δc a₀ a₁ e₀B e₁A : ℚ) : Bool :=
  let buC := (ratIntervalOfQ 0 δc).toBall
  let bvC := (ratIntervalOfQ (1 - δc) 1).toBall
  let bp := acBp bρ
  let bd := acBd bρ
  let bz1 := acBz1 bρ buC bvC
  let bz2 := acBz2 bρ buC bvC
  let bCu := bDiv (bAdd (bDiv bp bz1) (bDiv bd bz2)) b2
  let bCy := bDiv (bAdd (bDiv bd bz1) (bDiv bp bz2)) b2
  let bRhsU := bAdd (bOfRatQ a₀) (bDiv (bOfRatQ e₀B) b2)
  let bRhsY := bSub (bOfRatQ a₁) (bDiv (bOfRatQ e₁A) b2)
  decide (0 ≤ δc ∧ δc ≤ 1 ∧ 0 ≤ e₀B ∧ 0 ≤ e₁A) &&
    buC.ok && bvC.ok &&
    bIsNonneg (bSub bCu bRhsU) &&
    bIsNonneg (bSub bRhsY bCy)

theorem antiCornerBoxPred_sound
    {bρ : Ball48} {δc a₀ a₁ e₀B e₁A : ℚ}
    (hok : antiCornerBoxPred bρ δc a₀ a₁ e₀B e₁A = true)
    {ρ : ℝ} (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    {u v : ℝ} (hu0 : 0 ≤ u) (huδ : u ≤ (δc : ℝ)) (hvδ : 1 - (δc : ℝ) ≤ v) (hv1 : v ≤ 1) :
    dualEvalR
      { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
        e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v ≤ bellmanK ρ u v := by
  unfold antiCornerBoxPred at hok
  dsimp only at hok
  have hp4 := (Bool.and_eq_true _ _).mp hok
  have hp3 := (Bool.and_eq_true _ _).mp hp4.1
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbds := of_decide_eq_true hp1.1
  have hbuC_ok : (ratIntervalOfQ 0 δc).toBall.ok = true := hp1.2
  have hbvC_ok : (ratIntervalOfQ (1 - δc) 1).toBall.ok = true := hp2.2
  have hcu_nn := hp3.2
  have hcy_nn := hp4.2
  have hδ0 : (0 : ℝ) ≤ (δc : ℝ) := by exact_mod_cast hbds.1
  have hδ1 : (δc : ℝ) ≤ 1 := by exact_mod_cast hbds.2.1
  have he0B : (0 : ℝ) ≤ (e₀B : ℝ) := by exact_mod_cast hbds.2.2.1
  have he1A : (0 : ℝ) ≤ (e₁A : ℝ) := by exact_mod_cast hbds.2.2.2
  have hu_mem : (ratIntervalOfQ 0 δc).mem u :=
    ratIntervalOfQ_mem (by norm_num; exact hu0) huδ
  have hv_mem : (ratIntervalOfQ (1 - δc) 1).mem v :=
    ratIntervalOfQ_mem (by push_cast; exact hvδ) (by norm_num; exact hv1)
  have hbuC := (ratIntervalOfQ 0 δc).toBall_sound hu_mem hbuC_ok
  have hbvC := (ratIntervalOfQ (1 - δc) 1).toBall_sound hv_mem hbvC_ok
  have hu1 : u ≤ 1 := le_trans huδ hδ1
  have hv0 : 0 ≤ v := le_trans (by linarith only [hδ1]) hvδ
  have hcu_sub_ok := bIsNonneg_ok_imp hcu_nn
  have hcu_sub_parts := bSub_ok_imp hcu_sub_ok
  have hcy_sub_ok := bIsNonneg_ok_imp hcy_nn
  have hcy_sub_parts := bSub_ok_imp hcy_sub_ok
  have hCu_add_ok := (bDiv_ok_imp hcu_sub_parts.1).1
  have hCu_add_parts := bAdd_ok_imp hCu_add_ok
  have hCy_add_ok := (bDiv_ok_imp hcy_sub_parts.2).1
  have hCy_add_parts := bAdd_ok_imp hCy_add_ok
  have hbp := acBp_sound hρ hρ1 (bDiv_ok_imp hCu_add_parts.1).1
  have hbz1 := acBz1_sound hρ hρ1 hbuC hu0 hu1 hbvC hv0 hv1 (bDiv_ok_imp hCu_add_parts.1).2
  have hbd := acBd_sound hρ hρ1 (bDiv_ok_imp hCu_add_parts.2).1
  have hbz2 := acBz2_sound hρ hρ1 hbuC hu0 hu1 hbvC hv0 hv1 (bDiv_ok_imp hCu_add_parts.2).2
  have ha0_ok := (bAdd_ok_imp hcu_sub_parts.2).1
  have he0B_div_ok := (bAdd_ok_imp hcu_sub_parts.2).2
  have he0B_ok := (bDiv_ok_imp he0B_div_ok).1
  have ha1_ok := (bSub_ok_imp hcy_sub_parts.1).1
  have he1A_div_ok := (bSub_ok_imp hcy_sub_parts.1).2
  have he1A_ok := (bDiv_ok_imp he1A_div_ok).1
  have hpz1 := bDiv_sound hbp hbz1 hCu_add_parts.1
  have hdz2 := bDiv_sound hbd hbz2 hCu_add_parts.2
  have hdz1 := bDiv_sound hbd hbz1 hCy_add_parts.1
  have hpz2 := bDiv_sound hbp hbz2 hCy_add_parts.2
  have hbCu := (bDiv_sound (bAdd_sound hpz1.2 hdz2.2 hCu_add_ok) b2_sound hcu_sub_parts.1).2
  have hbCy := (bDiv_sound (bAdd_sound hdz1.2 hpz2.2 hCy_add_ok) b2_sound hcy_sub_parts.2).2
  have hbRhsU := bAdd_sound (bOfRatQ_sound ha0_ok)
    (bDiv_sound (bOfRatQ_sound he0B_ok) b2_sound he0B_div_ok).2 hcu_sub_parts.2
  have hbRhsY := bSub_sound (bOfRatQ_sound ha1_ok)
    (bDiv_sound (bOfRatQ_sound he1A_ok) b2_sound he1A_div_ok).2 hcy_sub_parts.1
  have hCu_ge := bIsNonneg_sound hcu_nn (bSub_sound hbCu hbRhsU hcu_sub_ok)
  have hCy_le := bIsNonneg_sound hcy_nn (bSub_sound hbRhsY hbCy hcy_sub_ok)
  have hρ_b := abs_le.mp hρ1
  set p := (1 + ρ) / 2
  set d := (1 - ρ) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith only [hρ_b.1]
  have hd0 : 0 ≤ d := by dsimp [d]; linarith only [hρ_b.2]
  set s₁ := p * u + d * v
  set s₂ := d * u + p * v
  have hs1_0 : 0 ≤ s₁ := add_nonneg (mul_nonneg hp0 hu0) (mul_nonneg hd0 hv0)
  have hs2_0 : 0 ≤ s₂ := add_nonneg (mul_nonneg hd0 hu0) (mul_nonneg hp0 hv0)
  set z₁ := Real.sqrt s₁ + Real.sqrt d
  set z₂ := Real.sqrt s₂ + Real.sqrt p
  set y := 1 - v
  have hy0 : 0 ≤ y := by dsimp [y]; linarith only [hv1]
  have hy1 : y ≤ 1 := by dsimp [y]; linarith only [hv0]
  have hdiff1 : Real.sqrt s₁ - Real.sqrt d = (p * u - d * y) / z₁ := by
    apply eq_div_of_mul_eq hpz1.1
    have hmul : (Real.sqrt s₁ - Real.sqrt d) * z₁ = Real.sqrt s₁ * Real.sqrt s₁ - Real.sqrt d * Real.sqrt d := by
      dsimp [z₁]; ring
    rw [hmul, Real.mul_self_sqrt hs1_0, Real.mul_self_sqrt hd0]
    dsimp [s₁, y]; ring
  have hdiff2 : Real.sqrt s₂ - Real.sqrt p = (d * u - p * y) / z₂ := by
    apply eq_div_of_mul_eq hdz2.1
    have hmul : (Real.sqrt s₂ - Real.sqrt p) * z₂ = Real.sqrt s₂ * Real.sqrt s₂ - Real.sqrt p * Real.sqrt p := by
      dsimp [z₂]; ring
    rw [hmul, Real.mul_self_sqrt hs2_0, Real.mul_self_sqrt hp0]
    dsimp [s₂, y]; ring
  have hK_diff : bellmanK ρ u v - hRho ρ =
      ((p / z₁ + d / z₂) / 2) * u - ((d / z₁ + p / z₂) / 2) * y := by
    unfold bellmanK hRho
    change (Real.sqrt s₁ + Real.sqrt s₂) / 2 - (Real.sqrt p + Real.sqrt d) / 2 = _
    rw [show (Real.sqrt s₁ + Real.sqrt s₂) / 2 - (Real.sqrt p + Real.sqrt d) / 2 =
      ((Real.sqrt s₁ - Real.sqrt d) + (Real.sqrt s₂ - Real.sqrt p)) / 2 by ring]
    rw [hdiff1, hdiff2]; ring
  have h1mu := sqrt_one_sub_sub_one_sub_le_half hu0 hu1
  have h1mv := sqrt_one_sub_sub_one_sub_le_half hy0 hy1
  have h1y : (1 : ℝ) - y = v := by dsimp [y]; ring
  have he0B_term : (e₀B : ℝ) * (Real.sqrt (1 - u) - (1 - u)) ≤ ((e₀B : ℝ) / 2) * u := by
    have h := mul_le_mul_of_nonneg_left h1mu he0B
    linarith only [h]
  have he1A_term : (e₁A : ℝ) * (Real.sqrt v - v) ≤ ((e₁A : ℝ) / 2) * y := by
    rw [← h1y]
    have h := mul_le_mul_of_nonneg_left h1mv he1A
    linarith only [h]
  have hL_diff : dualEvalR
      { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
        e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v - hRho ρ =
      (a₀ : ℝ) * u - (a₁ : ℝ) * y +
        (e₀B : ℝ) * (Real.sqrt (1 - u) - (1 - u)) + (e₁A : ℝ) * (Real.sqrt v - v) := by
    unfold dualEvalR; dsimp [y]; ring
  have hu_prod : 0 ≤ (((p / z₁ + d / z₂) / 2) - ((a₀ : ℝ) + (e₀B : ℝ) / 2)) * u :=
    mul_nonneg (by linarith only [hCu_ge]) hu0
  have hy_prod : 0 ≤ (((a₁ : ℝ) - (e₁A : ℝ) / 2) - ((d / z₁ + p / z₂) / 2)) * y :=
    mul_nonneg (by linarith only [hCy_le]) hy0
  linarith only [hK_diff, hL_diff, he0B_term, he1A_term, hu_prod, hy_prod]

/-- 2D `Ball48` predicate for `antiCorner` feasibility outside `[0, δc] × [1 - δc, 1]`
    and below the diagonal `u ≤ v`. -/
def antiCornerFeasPred2D (bρ : Ball48) (δc : ℚ) (dvNoB : DualVec7)
    (bu bv : Ball48) : Bool :=
  if bIsPos (bSub bu bv) then true
  else
    let bu' := bClamp01 bu
    let bv' := bClamp01 bv
    if bIsNonneg (bSub (bOfRatQ δc) bu') && bIsNonneg (bSub bv' (bOfRatQ (1 - δc))) then true
    else bIsNonneg (bSub (bSub (bBellmanK bρ bu' bv') (bHRho bρ)) (bDualL dvNoB bu' bv'))

lemma antiCornerFeasPred2D_sound
    {bρ : Ball48} {δc : ℚ} {dvNoB : DualVec7} {bu bv : Ball48}
    (hok : antiCornerFeasPred2D bρ δc dvNoB bu bv = true)
    {ρ : ℝ} (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    {u v : ℝ} (hu : bu.contains u) (hv : bv.contains v)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    (u ≤ (δc : ℝ) ∧ 1 - (δc : ℝ) ≤ v) ∨ dualEval dvNoB u v ≤ bellmanK ρ u v - hRho ρ := by
  unfold antiCornerFeasPred2D at hok
  cases hvac : bIsPos (bSub bu bv)
  · simp only [hvac, Bool.false_eq_true, ↓reduceIte] at hok
    have hu' := bClamp01_sound hu hu0 (le_trans huv hv1)
    have hv' := bClamp01_sound hv (le_trans hu0 huv) hv1
    cases hskip : bIsNonneg (bSub (bOfRatQ δc) (bClamp01 bu)) &&
        bIsNonneg (bSub (bClamp01 bv) (bOfRatQ (1 - δc)))
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hok
      right
      have hdiff_ok := bIsNonneg_ok_imp hok
      have hs_ok := bSub_ok_imp hdiff_ok
      have hkh_ok := bSub_ok_imp hs_ok.1
      have hK := bBellmanK_sound hρ hρ1 hu' hu0 (le_trans huv hv1)
        hv' (le_trans hu0 huv) hv1 hkh_ok.1
      have hH := bHRho_sound hρ hρ1 hkh_ok.2
      have hKH := bSub_sound hK hH hs_ok.1
      have hL := bDualL_sound dvNoB hu' hu0 (le_trans huv hv1)
        hv' (le_trans hu0 huv) hv1 hs_ok.2
      have hnn := bIsNonneg_sound hok (bSub_sound hKH hL hdiff_ok)
      linarith
    · left
      have hsp := (Bool.and_eq_true _ _).mp hskip
      have hsub1_ok := bIsNonneg_ok_imp hsp.1
      have hsub2_ok := bIsNonneg_ok_imp hsp.2
      have hδ_c := bOfRatQ_sound (bSub_ok_imp hsub1_ok).1
      have h1mδ_c := bOfRatQ_sound (bSub_ok_imp hsub2_ok).2
      have hnn1 := bIsNonneg_sound hsp.1 (bSub_sound hδ_c hu' hsub1_ok)
      have hnn2 := bIsNonneg_sound hsp.2 (bSub_sound hv' h1mδ_c hsub2_ok)
      have h1mδ_cast : ((1 - δc : ℚ) : ℝ) = 1 - (δc : ℝ) := by push_cast; rfl
      rw [h1mδ_cast] at hnn2
      exact ⟨by linarith, by linarith⟩
  · have hsub_ok := bIsPos_ok_imp hvac
    have hlt := bIsPos_sound hvac (bSub_sound hu hv hsub_ok)
    linarith

/-- Single `RatInterval` `ρ`-box feasibility checker for `antiCorner` dual. -/
def antiCornerFeasBox_ok (rb : RatInterval) (δc a₀ a₁ e₀B e₁A : ℚ)
    (tree : SplitTree2DFast) : Bool :=
  let dvNoB : DualVec7 :=
    { b := -a₁, a0 := a₀, a1 := a₁, e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 }
  let bρ := rb.toBall
  bρ.ok &&
    antiCornerBoxPred bρ δc a₀ a₁ e₀B e₁A &&
    verifySplitTree2DFast
      (antiCornerFeasPred2D bρ δc dvNoB)
      (antiCornerFeasPred2D bρ δc dvNoB)
      0 1 1 1 0 1 1 1 tree

theorem antiCornerFeasBox_sound
    {rb : RatInterval} {δc a₀ a₁ e₀B e₁A : ℚ} {tree : SplitTree2DFast}
    (hok : antiCornerFeasBox_ok rb δc a₀ a₁ e₀B e₁A tree = true)
    {ρ : ℝ} (hρ_mem : rb.mem ρ) (hρ_abs : |ρ| ≤ 1)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEvalR
      { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
        e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v ≤ bellmanK ρ u v := by
  unfold antiCornerFeasBox_ok at hok
  dsimp only at hok
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbρ := rb.toBall_sound hρ_mem hp1.1
  set dvNoB : DualVec7 :=
    { b := -a₁, a0 := a₀, a1 := a₁, e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 }
  have htree := verifySplitTree2DFast_sound
    (antiCornerFeasPred2D rb.toBall δc dvNoB)
    (antiCornerFeasPred2D rb.toBall δc dvNoB)
    (fun u v => 0 ≤ u → u ≤ v → v ≤ 1 →
      (u ≤ (δc : ℝ) ∧ 1 - (δc : ℝ) ≤ v) ∨ dualEval dvNoB u v ≤ bellmanK ρ u v - hRho ρ)
    (fun _ _ hp x y hbx hby hx0 hxy hy1 =>
      antiCornerFeasPred2D_sound hp hbρ hρ_abs hbx hby hx0 hxy hy1)
    (fun _ _ hp x y hbx hby hx0 hxy hy1 =>
      antiCornerFeasPred2D_sound hp hbρ hρ_abs hbx hby hx0 hxy hy1)
    0 1 1 1 0 1 1 1 tree hp2.2
  have h2d := htree u v (by norm_num; exact hu0) (by norm_num; exact le_trans huv hv1)
    (by norm_num; exact le_trans hu0 huv) (by norm_num; exact hv1) hu0 huv hv1
  rcases h2d with ⟨huδ, hvδ⟩ | hle
  · exact antiCornerBoxPred_sound hp1.2 hbρ hρ_abs hu0 huδ hvδ hv1
  · have heq : dualEvalR
        { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
          e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v =
        dualEval dvNoB u v + hRho ρ := by
      unfold dualEvalR dualEval; dsimp [dvNoB]; push_cast; ring
    rw [heq]; linarith

/-- Complete `Bool` verifier for `antiCorner` dual feasibility over a `List RatInterval`
    partition of `[rLo, rHi]` and a shared `SplitTree2DFast` over `(u, v) ∈ [0, 1]^2`. -/
def antiCornerFeas_ok (rLo rHi δc a₀ a₁ e₀B e₁A : ℚ)
    (rList : List RatInterval) (tree : SplitTree2DFast) : Bool :=
  decide (0 ≤ rLo ∧ rLo ≤ rHi ∧ rHi ≤ 1) &&
    ratIntervalsCover rLo rHi rList &&
    rList.all (fun rb => antiCornerFeasBox_ok rb δc a₀ a₁ e₀B e₁A tree)

/-- Compose `antiCornerFeas_ok` from its range check, interval cover, and per-box checks. -/
theorem antiCornerFeas_ok_of_parts
    (rLo rHi δc a₀ a₁ e₀B e₁A : ℚ)
    (rList : List RatInterval) (tree : SplitTree2DFast)
    (hr : 0 ≤ rLo ∧ rLo ≤ rHi ∧ rHi ≤ 1)
    (hcov : ratIntervalsCover rLo rHi rList = true)
    (hall : rList.all (fun rb => antiCornerFeasBox_ok rb δc a₀ a₁ e₀B e₁A tree) = true) :
    antiCornerFeas_ok rLo rHi δc a₀ a₁ e₀B e₁A rList tree = true := by
  simp [antiCornerFeas_ok, hr, hcov, hall]

/-- Proves the `hanti_feas` obligation of `conj39At_of_bandCovers` from
    `antiCornerFeas_ok rLo rHi δc a₀ a₁ e₀B e₁A rList tree = true`. -/
theorem antiCorner_feas_of_box_and_tree
    {rLo rHi δc a₀ a₁ e₀B e₁A : ℚ}
    {rList : List RatInterval} {tree : SplitTree2DFast}
    (hok : antiCornerFeas_ok rLo rHi δc a₀ a₁ e₀B e₁A rList tree = true) :
    ∀ ρ : ℝ, (ratIntervalOfQ rLo rHi).mem ρ →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        dualEvalR
          { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
            e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v ≤ bellmanK ρ u v := by
  unfold antiCornerFeas_ok at hok
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hr := of_decide_eq_true hp1.1
  have hrLo_nn : (0 : ℝ) ≤ (rLo : ℝ) := by exact_mod_cast hr.1
  have hrHi_le1 : (rHi : ℝ) ≤ 1 := by exact_mod_cast hr.2.2
  have hall := List.all_eq_true.mp hp2.2
  intro ρ hρ_mem u v hu0 huv hv1
  unfold ratIntervalOfQ RatInterval.mem at hρ_mem
  dsimp only at hρ_mem
  rw [← Rat.cast_def, ← Rat.cast_def] at hρ_mem
  have hρ_lo : (rLo : ℝ) ≤ ρ := hρ_mem.1
  have hρ_hi : ρ ≤ (rHi : ℝ) := hρ_mem.2
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨rb, hrb_mem, hrb_x⟩ := ratIntervalsCover_mem rList rLo rHi hρ_lo hρ_hi hp1.2
  exact antiCornerFeasBox_sound (hall rb hrb_mem) hrb_x hρ_abs hu0 huv hv1

/-! #### (su, sv) = (√u, √v) Anti-Corner Feasibility Verifier (`antiCornerFeasSqrt_ok`) -/

/-- `Ball48` enclosure of `dualEval dv (su * su) (sv * sv)` for `su, sv ∈ [0, 1]`,
    evaluating `√u = su` and `√v = sv` linearly without `sqrt(0)` interval bloat. -/
def bDualLSqrt (dv : DualVec7) (bsu bsv : Ball48) : Ball48 :=
  let bu := bClamp01 (bSq bsu)
  let bv := bClamp01 (bSq bsv)
  let bu1m := bClamp01 (bSub b1 bu)
  let bv1m := bClamp01 (bSub b1 bv)
  let lin := bAdd (bOfRatQ dv.b)
    (bAdd (bMul (bOfRatQ dv.a0) bu) (bMul (bOfRatQ dv.a1) bv))
  let e0 := bAdd (bMul (bOfRatQ dv.e0A) (bSub bsu bu))
    (bMul (bOfRatQ dv.e0B) (bSub (bSqrt bu1m) bu1m))
  let e1 := bAdd (bMul (bOfRatQ dv.e1A) (bSub bsv bv))
    (bMul (bOfRatQ dv.e1B) (bSub (bSqrt bv1m) bv1m))
  bAdd lin (bAdd e0 e1)

lemma bDualLSqrt_sound (dv : DualVec7) {bsu bsv : Ball48} {su sv : ℝ}
    (hsu : bsu.contains su) (hsu0 : 0 ≤ su) (hsu1 : su ≤ 1)
    (hsv : bsv.contains sv) (hsv0 : 0 ≤ sv) (hsv1 : sv ≤ 1)
    (hok : (bDualLSqrt dv bsu bsv).ok = true) :
    (bDualLSqrt dv bsu bsv).contains (dualEval dv (su * su) (sv * sv)) := by
  unfold bDualLSqrt at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have haLa := bAdd_ok_imp haL.2
  have hm0 := bMul_ok_imp haLa.1
  have hm1 := bMul_ok_imp haLa.2
  have haE := bAdd_ok_imp ha.2
  have haE0 := bAdd_ok_imp haE.1
  have haE1 := bAdd_ok_imp haE.2
  have hm0A := bMul_ok_imp haE0.1
  have hm0B := bMul_ok_imp haE0.2
  have hm1A := bMul_ok_imp haE1.1
  have hm1B := bMul_ok_imp haE1.2
  have hs0A := bSub_ok_imp hm0A.2
  have hs0B := bSub_ok_imp hm0B.2
  have hs1A := bSub_ok_imp hm1A.2
  have hs1B := bSub_ok_imp hm1B.2
  have hbu_raw_ok : (bSq bsu).ok = true := bClamp01_ok_imp' hs0A.2
  have hbv_raw_ok : (bSq bsv).ok = true := bClamp01_ok_imp' hs1A.2
  have hu_nn : 0 ≤ su * su := mul_nonneg hsu0 hsu0
  have hu_le1 : su * su ≤ 1 := mul_le_one₀ hsu1 hsu0 hsu1
  have hv_nn : 0 ≤ sv * sv := mul_nonneg hsv0 hsv0
  have hv_le1 : sv * sv ≤ 1 := mul_le_one₀ hsv1 hsv0 hsv1
  have hbu_c := bClamp01_sound (bSq_sound hsu hbu_raw_ok) hu_nn hu_le1
  have hbv_c := bClamp01_sound (bSq_sound hsv hbv_raw_ok) hv_nn hv_le1
  have hu1m_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hs0B.1)
  have hv1m_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp hs1B.1)
  have hu1m_c := bClamp01_sound (bSub_sound b1_sound hbu_c hu1m_raw_ok) (by linarith) (by linarith)
  have hv1m_c := bClamp01_sound (bSub_sound b1_sound hbv_c hv1m_raw_ok) (by linarith) (by linarith)
  have hb_c := bOfRatQ_sound haL.1
  have ha0_c := bOfRatQ_sound hm0.1
  have ha1_c := bOfRatQ_sound hm1.1
  have he0A_c := bOfRatQ_sound hm0A.1
  have he0B_c := bOfRatQ_sound hm0B.1
  have he1A_c := bOfRatQ_sound hm1A.1
  have he1B_c := bOfRatQ_sound hm1B.1
  have hlin := bAdd_sound hb_c
    (bAdd_sound (bMul_sound ha0_c hbu_c haLa.1) (bMul_sound ha1_c hbv_c haLa.2) haL.2) ha.1
  have hsu1 := (bSqrt_sound hu1m_c hs0B.1).2
  have hsv1 := (bSqrt_sound hv1m_c hs1B.1).2
  have he0_c := bAdd_sound
    (bMul_sound he0A_c (bSub_sound hsu hbu_c hm0A.2) haE0.1)
    (bMul_sound he0B_c (bSub_sound hsu1 hu1m_c hm0B.2) haE0.2) haE.1
  have he1_c := bAdd_sound
    (bMul_sound he1A_c (bSub_sound hsv hbv_c hm1A.2) haE1.1)
    (bMul_sound he1B_c (bSub_sound hsv1 hv1m_c hm1B.2) haE1.2) haE.2
  have hres := bAdd_sound hlin (bAdd_sound he0_c he1_c ha.2) hok
  have hsq_u : Real.sqrt (su * su) = su := by rw [← sq, Real.sqrt_sq hsu0]
  have hsq_v : Real.sqrt (sv * sv) = sv := by rw [← sq, Real.sqrt_sq hsv0]
  unfold dualEval
  rw [hsq_u, hsq_v]
  convert hres using 1
  ring

/-- `Ball48` enclosure of `∂/∂su (bellmanK ρ (su^2) (sv^2) - dualEval dv (su^2) (sv^2))`
    assuming `dv.e0A = 0`. -/
def bAcDiffDsu (bρ : Ball48) (dv : DualVec7) (bsu bsv : Ball48) : Ball48 :=
  let bu := bClamp01 (bSq bsu)
  let bv := bClamp01 (bSq bsv)
  let bp := acBp bρ
  let bd := acBd bρ
  let s1 := bClamp01 (bAdd (bMul bp bu) (bMul bd bv))
  let s2 := bClamp01 (bAdd (bMul bd bu) (bMul bp bv))
  let dK := bMul bsu (bAdd (bDiv bp (bMul b2 (bSqrt s1))) (bDiv bd (bMul b2 (bSqrt s2))))
  let bu1m := bClamp01 (bSub b1 bu)
  let dLu := bAdd (bOfRatQ dv.a0) (bMul (bOfRatQ dv.e0B) (bSub b1 (bDiv b1 (bMul b2 (bSqrt bu1m)))))
  bSub dK (bMul b2 (bMul bsu dLu))

/-- `Ball48` enclosure of `∂/∂sv (bellmanK ρ (su^2) (sv^2) - dualEval dv (su^2) (sv^2))`
    assuming `dv.e1B = 0` and `0 < sv`. -/
def bAcDiffDsv (bρ : Ball48) (dv : DualVec7) (bsu bsv : Ball48) : Ball48 :=
  let bu := bClamp01 (bSq bsu)
  let bv := bClamp01 (bSq bsv)
  let bp := acBp bρ
  let bd := acBd bρ
  let s1 := bClamp01 (bAdd (bMul bp bu) (bMul bd bv))
  let s2 := bClamp01 (bAdd (bMul bd bu) (bMul bp bv))
  let dK := bMul bsv (bAdd (bDiv bd (bMul b2 (bSqrt s1))) (bDiv bp (bMul b2 (bSqrt s2))))
  let dL := bAdd (bMul b2 (bMul (bOfRatQ dv.a1) bsv)) (bMul (bOfRatQ dv.e1A) (bSub b1 (bMul b2 bsv)))
  bSub dK dL

private noncomputable def acDiffDsuReal (ρ : ℝ) (dv : DualVec7) (su sv : ℝ) : ℝ :=
  let p := (1 + ρ) / 2
  let d := (1 - ρ) / 2
  let s1 := p * (su * su) + d * (sv * sv)
  let s2 := d * (su * su) + p * (sv * sv)
  su * (p / (2 * Real.sqrt s1) + d / (2 * Real.sqrt s2)) -
    2 * (su * ((dv.a0 : ℝ) + (dv.e0B : ℝ) * (1 - 1 / (2 * Real.sqrt (1 - su * su)))))

private noncomputable def acDiffDsvReal (ρ : ℝ) (dv : DualVec7) (su sv : ℝ) : ℝ :=
  let p := (1 + ρ) / 2
  let d := (1 - ρ) / 2
  let s1 := p * (su * su) + d * (sv * sv)
  let s2 := d * (su * su) + p * (sv * sv)
  sv * (d / (2 * Real.sqrt s1) + p / (2 * Real.sqrt s2)) -
    (2 * ((dv.a1 : ℝ) * sv) + (dv.e1A : ℝ) * (1 - 2 * sv))

private lemma bAcDiffDsu_sound (dv : DualVec7) {bρ bsu bsv : Ball48} {ρ su sv : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hsu : bsu.contains su) (hsu0 : 0 ≤ su) (hsu1 : su ≤ 1)
    (hsv : bsv.contains sv) (hsv0 : 0 ≤ sv) (hsv1 : sv ≤ 1)
    (hok : (bAcDiffDsu bρ dv bsu bsv).ok = true) :
    (bAcDiffDsu bρ dv bsu bsv).contains (acDiffDsuReal ρ dv su sv) := by
  unfold bAcDiffDsu at hok ⊢
  dsimp only at hok ⊢
  have hs := bSub_ok_imp hok
  have hdK_m := bMul_ok_imp hs.1
  have hdK_a := bAdd_ok_imp hdK_m.2
  have hdK_d1 := bDiv_ok_imp hdK_a.1
  have hdK_d2 := bDiv_ok_imp hdK_a.2
  have hs1_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp (bMul_ok_imp hdK_d1.2).2)
  have hs2_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp (bMul_ok_imp hdK_d2.2).2)
  have hs1_a := bAdd_ok_imp hs1_raw_ok
  have hs2_a := bAdd_ok_imp hs2_raw_ok
  have hbu_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.1).2
  have hbv_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.2).2
  have hbu_c := bClamp01_sound (bSq_sound hsu hbu_raw_ok) (mul_nonneg hsu0 hsu0) (mul_le_one₀ hsu1 hsu0 hsu1)
  have hbv_c := bClamp01_sound (bSq_sound hsv hbv_raw_ok) (mul_nonneg hsv0 hsv0) (mul_le_one₀ hsv1 hsv0 hsv1)
  have hp_c := acBp_sound hρ hρ1 (bMul_ok_imp hs1_a.1).1
  have hd_c := acBd_sound hρ hρ1 (bMul_ok_imp hs1_a.2).1
  have hρ_b := abs_le.mp hρ1
  have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith only [hρ_b.1]
  have hd0 : 0 ≤ (1 - ρ) / 2 := by linarith only [hρ_b.2]
  have hu1 : su * su ≤ 1 := mul_le_one₀ hsu1 hsu0 hsu1
  have hv1 : sv * sv ≤ 1 := mul_le_one₀ hsv1 hsv0 hsv1
  have hs1_0 : 0 ≤ ((1 + ρ) / 2) * (su * su) + ((1 - ρ) / 2) * (sv * sv) :=
    add_nonneg (mul_nonneg hp0 (mul_nonneg hsu0 hsu0)) (mul_nonneg hd0 (mul_nonneg hsv0 hsv0))
  have hs1_1 : ((1 + ρ) / 2) * (su * su) + ((1 - ρ) / 2) * (sv * sv) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hu1 hp0
    have h2 := mul_le_mul_of_nonneg_left hv1 hd0
    linarith
  have hs2_0 : 0 ≤ ((1 - ρ) / 2) * (su * su) + ((1 + ρ) / 2) * (sv * sv) :=
    add_nonneg (mul_nonneg hd0 (mul_nonneg hsu0 hsu0)) (mul_nonneg hp0 (mul_nonneg hsv0 hsv0))
  have hs2_1 : ((1 - ρ) / 2) * (su * su) + ((1 + ρ) / 2) * (sv * sv) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hu1 hd0
    have h2 := mul_le_mul_of_nonneg_left hv1 hp0
    linarith
  have hs1_c := bClamp01_sound (bAdd_sound (bMul_sound hp_c hbu_c hs1_a.1) (bMul_sound hd_c hbv_c hs1_a.2) hs1_raw_ok) hs1_0 hs1_1
  have hs2_c := bClamp01_sound (bAdd_sound (bMul_sound hd_c hbu_c hs2_a.1) (bMul_sound hp_c hbv_c hs2_a.2) hs2_raw_ok) hs2_0 hs2_1
  have hsq1_c := (bSqrt_sound hs1_c (bMul_ok_imp hdK_d1.2).2).2
  have hsq2_c := (bSqrt_sound hs2_c (bMul_ok_imp hdK_d2.2).2).2
  have hdK_c := bMul_sound hsu
    (bAdd_sound
      (bDiv_sound hp_c (bMul_sound b2_sound hsq1_c hdK_d1.2) hdK_a.1).2
      (bDiv_sound hd_c (bMul_sound b2_sound hsq2_c hdK_d2.2) hdK_a.2).2 hdK_m.2)
    hs.1
  have hdL2 := bMul_ok_imp hs.2
  have hdLs := bMul_ok_imp hdL2.2
  have hdLu := bAdd_ok_imp hdLs.2
  have he0B_m := bMul_ok_imp hdLu.2
  have he0B_s := bSub_ok_imp he0B_m.2
  have he0B_d := bDiv_ok_imp he0B_s.2
  have hbu1m_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp (bMul_ok_imp he0B_d.2).2)
  have hbu1m_c := bClamp01_sound (bSub_sound b1_sound hbu_c hbu1m_raw_ok)
    (by linarith only [hu1]) (by nlinarith only [hsu0])
  have hsq1m_c := (bSqrt_sound hbu1m_c (bMul_ok_imp he0B_d.2).2).2
  have hdLu_c := bAdd_sound (bOfRatQ_sound hdLu.1)
    (bMul_sound (bOfRatQ_sound he0B_m.1)
      (bSub_sound b1_sound (bDiv_sound b1_sound (bMul_sound b2_sound hsq1m_c he0B_d.2) he0B_s.2).2 he0B_m.2)
      hdLu.2)
    hdLs.2
  have hdL_c := bMul_sound b2_sound (bMul_sound hsu hdLu_c hdL2.2) hs.2
  exact bSub_sound hdK_c hdL_c hok

private lemma bAcDiffDsv_sound (dv : DualVec7) {bρ bsu bsv : Ball48} {ρ su sv : ℝ}
    (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    (hsu : bsu.contains su) (hsu0 : 0 ≤ su) (hsu1 : su ≤ 1)
    (hsv : bsv.contains sv) (hsv0 : 0 ≤ sv) (hsv1 : sv ≤ 1)
    (hok : (bAcDiffDsv bρ dv bsu bsv).ok = true) :
    (bAcDiffDsv bρ dv bsu bsv).contains (acDiffDsvReal ρ dv su sv) := by
  unfold bAcDiffDsv at hok ⊢
  dsimp only at hok ⊢
  have hs := bSub_ok_imp hok
  have hdK_m := bMul_ok_imp hs.1
  have hdK_a := bAdd_ok_imp hdK_m.2
  have hdK_d1 := bDiv_ok_imp hdK_a.1
  have hdK_d2 := bDiv_ok_imp hdK_a.2
  have hs1_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp (bMul_ok_imp hdK_d1.2).2)
  have hs2_raw_ok := bClamp01_ok_imp' (bSqrt_ok_imp (bMul_ok_imp hdK_d2.2).2)
  have hs1_a := bAdd_ok_imp hs1_raw_ok
  have hs2_a := bAdd_ok_imp hs2_raw_ok
  have hbu_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.1).2
  have hbv_raw_ok := bClamp01_ok_imp' (bMul_ok_imp hs1_a.2).2
  have hbu_c := bClamp01_sound (bSq_sound hsu hbu_raw_ok) (mul_nonneg hsu0 hsu0) (mul_le_one₀ hsu1 hsu0 hsu1)
  have hbv_c := bClamp01_sound (bSq_sound hsv hbv_raw_ok) (mul_nonneg hsv0 hsv0) (mul_le_one₀ hsv1 hsv0 hsv1)
  have hp_c := acBp_sound hρ hρ1 (bMul_ok_imp hs1_a.1).1
  have hd_c := acBd_sound hρ hρ1 (bMul_ok_imp hs1_a.2).1
  have hρ_b := abs_le.mp hρ1
  have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith only [hρ_b.1]
  have hd0 : 0 ≤ (1 - ρ) / 2 := by linarith only [hρ_b.2]
  have hu1 : su * su ≤ 1 := mul_le_one₀ hsu1 hsu0 hsu1
  have hv1 : sv * sv ≤ 1 := mul_le_one₀ hsv1 hsv0 hsv1
  have hs1_0 : 0 ≤ ((1 + ρ) / 2) * (su * su) + ((1 - ρ) / 2) * (sv * sv) :=
    add_nonneg (mul_nonneg hp0 (mul_nonneg hsu0 hsu0)) (mul_nonneg hd0 (mul_nonneg hsv0 hsv0))
  have hs1_1 : ((1 + ρ) / 2) * (su * su) + ((1 - ρ) / 2) * (sv * sv) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hu1 hp0
    have h2 := mul_le_mul_of_nonneg_left hv1 hd0
    linarith
  have hs2_0 : 0 ≤ ((1 - ρ) / 2) * (su * su) + ((1 + ρ) / 2) * (sv * sv) :=
    add_nonneg (mul_nonneg hd0 (mul_nonneg hsu0 hsu0)) (mul_nonneg hp0 (mul_nonneg hsv0 hsv0))
  have hs2_1 : ((1 - ρ) / 2) * (su * su) + ((1 + ρ) / 2) * (sv * sv) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hu1 hd0
    have h2 := mul_le_mul_of_nonneg_left hv1 hp0
    linarith
  have hs1_c := bClamp01_sound (bAdd_sound (bMul_sound hp_c hbu_c hs1_a.1) (bMul_sound hd_c hbv_c hs1_a.2) hs1_raw_ok) hs1_0 hs1_1
  have hs2_c := bClamp01_sound (bAdd_sound (bMul_sound hd_c hbu_c hs2_a.1) (bMul_sound hp_c hbv_c hs2_a.2) hs2_raw_ok) hs2_0 hs2_1
  have hsq1_c := (bSqrt_sound hs1_c (bMul_ok_imp hdK_d1.2).2).2
  have hsq2_c := (bSqrt_sound hs2_c (bMul_ok_imp hdK_d2.2).2).2
  have hdK_c := bMul_sound hsv
    (bAdd_sound
      (bDiv_sound hd_c (bMul_sound b2_sound hsq1_c hdK_d1.2) hdK_a.1).2
      (bDiv_sound hp_c (bMul_sound b2_sound hsq2_c hdK_d2.2) hdK_a.2).2 hdK_m.2)
    hs.1
  have hdL_a := bAdd_ok_imp hs.2
  have hm1 := bMul_ok_imp hdL_a.1
  have hm1i := bMul_ok_imp hm1.2
  have hm2 := bMul_ok_imp hdL_a.2
  have hm2s := bSub_ok_imp hm2.2
  have hdL_c := bAdd_sound
    (bMul_sound b2_sound (bMul_sound (bOfRatQ_sound hm1i.1) hsv hm1.2) hdL_a.1)
    (bMul_sound (bOfRatQ_sound hm2.1) (bSub_sound b1_sound (bMul_sound b2_sound hsv hm2s.2) hm2.2) hdL_a.2)
    hs.2
  exact bSub_sound hdK_c hdL_c hok

private lemma hasDerivAt_acDiff_su {ρ su sv : ℝ} {dv : DualVec7}
    (he0A : dv.e0A = 0) (hu1 : su * su < 1)
    (hs1 : ((1 + ρ) / 2) * (su * su) + ((1 - ρ) / 2) * (sv * sv) ≠ 0)
    (hs2 : ((1 - ρ) / 2) * (su * su) + ((1 + ρ) / 2) * (sv * sv) ≠ 0) :
    HasDerivAt (fun x => bellmanK ρ (x * x) (sv * sv) - hRho ρ - dualEval dv (x * x) (sv * sv))
      (acDiffDsuReal ρ dv su sv) su := by
  set p := (1 + ρ) / 2
  set d := (1 - ρ) / 2
  have hsq : HasDerivAt (fun x : ℝ => x * x) (2 * su) su := by
    convert (hasDerivAt_id su).mul (hasDerivAt_id su) using 1
    · ext x; rfl
    · simp only [id_eq]; ring
  have hs1d : HasDerivAt (fun x : ℝ => p * (x * x) + d * (sv * sv)) (p * (2 * su)) su := by
    convert (hsq.const_mul p).add_const (d * (sv * sv)) using 1
  have hs2d : HasDerivAt (fun x : ℝ => d * (x * x) + p * (sv * sv)) (d * (2 * su)) su := by
    convert (hsq.const_mul d).add_const (p * (sv * sv)) using 1
  have hK : HasDerivAt (fun x : ℝ => bellmanK ρ (x * x) (sv * sv) - hRho ρ)
      (su * (p / (2 * Real.sqrt (p * (su * su) + d * (sv * sv))) +
        d / (2 * Real.sqrt (d * (su * su) + p * (sv * sv))))) su := by
    have h1 := (Real.hasDerivAt_sqrt hs1).comp su hs1d
    have h2 := (Real.hasDerivAt_sqrt hs2).comp su hs2d
    have hsum := ((h1.add h2).div_const 2).sub_const (hRho ρ)
    convert hsum using 1
    · ext x; unfold bellmanK; rfl
    · ring
  have h1mu : 1 - su * su ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have h1mu_d : HasDerivAt (fun x : ℝ => 1 - x * x) (-(2 * su)) su := by
    convert (hasDerivAt_const su (1 : ℝ)).sub hsq using 1; ring
  have he0B_d : HasDerivAt (fun x : ℝ => (dv.e0B : ℝ) * (Real.sqrt (1 - x * x) - (1 - x * x)))
      ((dv.e0B : ℝ) * ((-(2 * su)) / (2 * Real.sqrt (1 - su * su)) - (-(2 * su)))) su := by
    convert (((Real.hasDerivAt_sqrt h1mu).comp su h1mu_d).sub h1mu_d).const_mul (dv.e0B : ℝ) using 1
    · ext x; rfl
    · ring
  have ha0_d : HasDerivAt (fun x : ℝ => (dv.a0 : ℝ) * (x * x)) ((dv.a0 : ℝ) * (2 * su)) su :=
    hsq.const_mul (dv.a0 : ℝ)
  have hL : HasDerivAt (fun x : ℝ => dualEval dv (x * x) (sv * sv))
      (2 * (su * ((dv.a0 : ℝ) + (dv.e0B : ℝ) * (1 - 1 / (2 * Real.sqrt (1 - su * su)))))) su := by
    set cConst := (dv.b : ℝ) + (dv.a1 : ℝ) * (sv * sv) +
      (dv.e1A : ℝ) * (Real.sqrt (sv * sv) - sv * sv) +
      (dv.e1B : ℝ) * (Real.sqrt (1 - sv * sv) - (1 - sv * sv))
    have hsum := (ha0_d.add he0B_d).add_const cConst
    convert hsum using 1
    · ext x; unfold dualEval; rw [he0A]; simp only [Pi.add_apply, Rat.cast_zero, zero_mul, cConst]; ring
    · ring
  convert hK.sub hL using 1
  unfold acDiffDsuReal; rfl

private lemma hasDerivAt_acDiff_sv {ρ su sv : ℝ} {dv : DualVec7}
    (he1B : dv.e1B = 0) (hsv0 : 0 < sv)
    (hs1 : ((1 + ρ) / 2) * (su * su) + ((1 - ρ) / 2) * (sv * sv) ≠ 0)
    (hs2 : ((1 - ρ) / 2) * (su * su) + ((1 + ρ) / 2) * (sv * sv) ≠ 0) :
    HasDerivAt (fun y => bellmanK ρ (su * su) (y * y) - hRho ρ - dualEval dv (su * su) (y * y))
      (acDiffDsvReal ρ dv su sv) sv := by
  set p := (1 + ρ) / 2
  set d := (1 - ρ) / 2
  have hsq : HasDerivAt (fun y : ℝ => y * y) (2 * sv) sv := by
    convert (hasDerivAt_id sv).mul (hasDerivAt_id sv) using 1
    · ext y; rfl
    · simp only [id_eq]; ring
  have hs1d : HasDerivAt (fun y : ℝ => p * (su * su) + d * (y * y)) (d * (2 * sv)) sv :=
    ((hasDerivAt_const sv (p * (su * su))).add (hsq.const_mul d)).congr_deriv (by ring)
  have hs2d : HasDerivAt (fun y : ℝ => d * (su * su) + p * (y * y)) (p * (2 * sv)) sv :=
    ((hasDerivAt_const sv (d * (su * su))).add (hsq.const_mul p)).congr_deriv (by ring)
  have hK : HasDerivAt (fun y : ℝ => bellmanK ρ (su * su) (y * y) - hRho ρ)
      (sv * (d / (2 * Real.sqrt (p * (su * su) + d * (sv * sv))) +
        p / (2 * Real.sqrt (d * (su * su) + p * (sv * sv))))) sv := by
    have h1 := (Real.hasDerivAt_sqrt hs1).comp sv hs1d
    have h2 := (Real.hasDerivAt_sqrt hs2).comp sv hs2d
    have hsum := ((h1.add h2).div_const 2).sub_const (hRho ρ)
    convert hsum using 1
    · ext y; unfold bellmanK; rfl
    · ring
  set cConst := (dv.b : ℝ) + (dv.a0 : ℝ) * (su * su) +
    (dv.e0A : ℝ) * (Real.sqrt (su * su) - su * su) +
    (dv.e0B : ℝ) * (Real.sqrt (1 - su * su) - (1 - su * su))
  have ha1_d : HasDerivAt (fun y : ℝ => (dv.a1 : ℝ) * (y * y)) ((dv.a1 : ℝ) * (2 * sv)) sv :=
    hsq.const_mul (dv.a1 : ℝ)
  have he1A_lin : HasDerivAt (fun y : ℝ => (dv.e1A : ℝ) * (y - y * y))
      ((dv.e1A : ℝ) * (1 - 2 * sv)) sv :=
    ((hasDerivAt_id sv).sub hsq).const_mul (dv.e1A : ℝ)
  have hL_smooth : HasDerivAt (fun y : ℝ => cConst + (dv.a1 : ℝ) * (y * y) + (dv.e1A : ℝ) * (y - y * y))
      (2 * ((dv.a1 : ℝ) * sv) + (dv.e1A : ℝ) * (1 - 2 * sv)) sv := by
    convert ((hasDerivAt_const sv cConst).add ha1_d).add he1A_lin using 1; ring
  have hL : HasDerivAt (fun y : ℝ => dualEval dv (su * su) (y * y))
      (2 * ((dv.a1 : ℝ) * sv) + (dv.e1A : ℝ) * (1 - 2 * sv)) sv := by
    refine hL_smooth.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hsv0] with y hy
    have hsy : Real.sqrt (y * y) = y := by rw [← sq, Real.sqrt_sq hy.le]
    unfold dualEval
    rw [he1B, hsy]
    simp only [Rat.cast_zero, zero_mul, add_zero, cConst]
    ring
  convert hK.sub hL using 1
  unfold acDiffDsvReal; rfl

private lemma bellmanK_ge_hRho_mul_sv {ρ u sv : ℝ}
    (hρ1 : |ρ| ≤ 1) (hu0 : 0 ≤ u) (hsv0 : 0 ≤ sv) :
    hRho ρ * sv ≤ bellmanK ρ u (sv * sv) := by
  have hρ_b := abs_le.mp hρ1
  have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith only [hρ_b.1]
  have hd0 : 0 ≤ (1 - ρ) / 2 := by linarith only [hρ_b.2]
  have h1 : Real.sqrt ((1 - ρ) / 2) * sv ≤ Real.sqrt (((1 + ρ) / 2) * u + ((1 - ρ) / 2) * (sv * sv)) := by
    have hsq : Real.sqrt ((1 - ρ) / 2) * sv = Real.sqrt (((1 - ρ) / 2) * (sv * sv)) := by
      rw [Real.sqrt_mul hd0, ← sq, Real.sqrt_sq hsv0]
    rw [hsq]
    exact Real.sqrt_le_sqrt (by nlinarith only [hp0, hu0])
  have h2 : Real.sqrt ((1 + ρ) / 2) * sv ≤ Real.sqrt (((1 - ρ) / 2) * u + ((1 + ρ) / 2) * (sv * sv)) := by
    have hsq : Real.sqrt ((1 + ρ) / 2) * sv = Real.sqrt (((1 + ρ) / 2) * (sv * sv)) := by
      rw [Real.sqrt_mul hp0, ← sq, Real.sqrt_sq hsv0]
    rw [hsq]
    exact Real.sqrt_le_sqrt (by nlinarith only [hd0, hu0])
  unfold bellmanK hRho
  linarith only [h1, h2]

private lemma antiCornerSmallOrigin_sound
    {bρ : Ball48} {svCut a₀ a₁ e₀B e₁A : ℚ}
    (hcut0 : 0 ≤ svCut) (he0B : 0 ≤ e₀B) (he1A : 0 ≤ e₁A)
    (ha1_ok : bIsNonneg (bSub (bOfRatQ a₁) (bHRho bρ)) = true)
    (hquad_ok : bIsNonneg (bSub (bSub (bHRho bρ) (bOfRatQ e₁A))
      (bMul (bOfRatQ (max 0 (max 0 a₀ + max 0 a₁ + e₀B / 2 - e₁A))) (bOfRatQ svCut))) = true)
    {ρ : ℝ} (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    {u sv : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ sv * sv) (hsv0 : 0 ≤ sv) (hsvCut : sv ≤ (svCut : ℝ)) (hv1 : sv * sv ≤ 1) :
    dualEvalR
      { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
        e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u (sv * sv) ≤ bellmanK ρ u (sv * sv) := by
  have ha1_nn_ok := bIsNonneg_ok_imp ha1_ok
  have ha1_sub := bSub_ok_imp ha1_nn_ok
  have ha1_ge : (hRho ρ) ≤ (a₁ : ℝ) := by
    have h := bIsNonneg_sound ha1_ok
      (bSub_sound (bOfRatQ_sound ha1_sub.1) (bHRho_sound hρ hρ1 ha1_sub.2) ha1_nn_ok)
    linarith only [h]
  set cQuadQ : ℚ := max 0 (max 0 a₀ + max 0 a₁ + e₀B / 2 - e₁A)
  have hq_nn_ok := bIsNonneg_ok_imp hquad_ok
  have hq_sub := bSub_ok_imp hq_nn_ok
  have hq_sub1 := bSub_ok_imp hq_sub.1
  have hq_mul := bMul_ok_imp hq_sub.2
  have hq_ge : (cQuadQ : ℝ) * (svCut : ℝ) ≤ hRho ρ - (e₁A : ℝ) := by
    have h := bIsNonneg_sound hquad_ok
      (bSub_sound
        (bSub_sound (bHRho_sound hρ hρ1 hq_sub1.1) (bOfRatQ_sound hq_sub1.2) hq_sub.1)
        (bMul_sound (bOfRatQ_sound hq_mul.1) (bOfRatQ_sound hq_mul.2) hq_sub.2)
        hq_nn_ok)
    linarith only [h]
  have hcQuad_nn : (0 : ℝ) ≤ (cQuadQ : ℝ) := by
    have h : (0 : ℚ) ≤ cQuadQ := le_max_left _ _
    exact_mod_cast h
  have hcQuad_ge : max 0 (a₀ : ℝ) + max 0 (a₁ : ℝ) + (e₀B : ℝ) / 2 - (e₁A : ℝ) ≤ (cQuadQ : ℝ) := by
    have h : max 0 a₀ + max 0 a₁ + e₀B / 2 - e₁A ≤ cQuadQ := le_max_right _ _
    have h' : ((max 0 a₀ + max 0 a₁ + e₀B / 2 - e₁A : ℚ) : ℝ) ≤ (cQuadQ : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  have hu1 : u ≤ 1 := le_trans huv hv1
  have he0B_r : (0 : ℝ) ≤ (e₀B : ℝ) := by exact_mod_cast he0B
  have hsqrt1u : Real.sqrt (1 - u) - (1 - u) ≤ u / 2 := sqrt_one_sub_sub_one_sub_le_half hu0 hu1
  have he0B_bd : (e₀B : ℝ) * (Real.sqrt (1 - u) - (1 - u)) ≤ ((e₀B : ℝ) / 2) * (sv * sv) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt1u he0B_r
    have h2 : (e₀B : ℝ) * (u / 2) = ((e₀B : ℝ) / 2) * u := by ring
    have h3 : ((e₀B : ℝ) / 2) * u ≤ ((e₀B : ℝ) / 2) * (sv * sv) :=
      mul_le_mul_of_nonneg_left huv (by positivity)
    linarith only [h1, h2, h3]
  have ha0_bd : (a₀ : ℝ) * u ≤ max 0 (a₀ : ℝ) * (sv * sv) := by
    have h1 : (a₀ : ℝ) * u ≤ max 0 (a₀ : ℝ) * u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu0
    have h2 : max 0 (a₀ : ℝ) * u ≤ max 0 (a₀ : ℝ) * (sv * sv) :=
      mul_le_mul_of_nonneg_left huv (le_max_left _ _)
    linarith only [h1, h2]
  have ha1_bd : (a₁ : ℝ) * (sv * sv) ≤ max 0 (a₁ : ℝ) * (sv * sv) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hsv0 hsv0)
  have hsv_sqrt : Real.sqrt (sv * sv) = sv := by rw [← sq, Real.sqrt_sq hsv0]
  have hL_le : dualEvalR
      { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
        e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u (sv * sv) ≤
      hRho ρ - (a₁ : ℝ) + (e₁A : ℝ) * sv + (cQuadQ : ℝ) * (sv * sv) := by
    unfold dualEvalR
    dsimp only
    rw [hsv_sqrt]
    simp only [Rat.cast_zero, zero_mul, add_zero]
    have hcQuad_mul : (max 0 (a₀ : ℝ) + max 0 (a₁ : ℝ) + (e₀B : ℝ) / 2 - (e₁A : ℝ)) * (sv * sv) ≤
        (cQuadQ : ℝ) * (sv * sv) :=
      mul_le_mul_of_nonneg_right hcQuad_ge (mul_nonneg hsv0 hsv0)
    linarith only [ha0_bd, ha1_bd, he0B_bd, hcQuad_mul]
  have hK_ge : hRho ρ * sv ≤ bellmanK ρ u (sv * sv) := bellmanK_ge_hRho_mul_sv hρ1 hu0 hsv0
  have hsv_quad : (cQuadQ : ℝ) * (sv * sv) ≤ (hRho ρ - (e₁A : ℝ)) * sv := by
    have h1 : (cQuadQ : ℝ) * sv ≤ (cQuadQ : ℝ) * (svCut : ℝ) :=
      mul_le_mul_of_nonneg_left hsvCut hcQuad_nn
    have h2 : (cQuadQ : ℝ) * sv ≤ hRho ρ - (e₁A : ℝ) := le_trans h1 hq_ge
    have h3 := mul_le_mul_of_nonneg_right h2 hsv0
    nlinarith only [h3]
  linarith only [hL_le, hK_ge, ha1_ge, hsv_quad]

/-- 2D `Ball48` predicate in `(su, sv) = (√u, √v)` coordinates for `antiCorner` feasibility
    outside `[0, δc] × [1 - δc, 1]` and `[0, svCut]` (below `su ≤ sv`). -/
def antiCornerFeasSqrtPred2D (bρ : Ball48) (δc svCut : ℚ) (dvNoB : DualVec7)
    (bsu bsv : Ball48) : Bool :=
  if bIsPos (bSub bsu bsv) then true
  else
    let bsu' := bClamp01 bsu
    let bsv' := bClamp01 bsv
    if bIsNonneg (bSub (bOfRatQ svCut) bsv') then true
    else
      let bu' := bClamp01 (bSq bsu')
      let bv' := bClamp01 (bSq bsv')
      if bIsNonneg (bSub (bOfRatQ δc) bu') && bIsNonneg (bSub bv' (bOfRatQ (1 - δc))) then true
      else if bIsNonneg (bSub (bSub (bBellmanK bρ bu' bv') (bHRho bρ)) (bDualLSqrt dvNoB bsu' bsv')) then true
      else
        let bp := acBp bρ
        let bd := acBd bρ
        let s1 := bAdd (bMul bp bu') (bMul bd bv')
        let s2 := bAdd (bMul bd bu') (bMul bp bv')
        if !(bIsPos bsv' && bIsPos (bSub b1 bu') && bIsPos s1 && bIsPos s2) then false
        else
          let suMid := bCenter bsu'
          let svMid := bCenter bsv'
          let buMid := bClamp01 (bSq suMid)
          let bvMid := bClamp01 (bSq svMid)
          let valMid := bSub (bSub (bBellmanK bρ buMid bvMid) (bHRho bρ)) (bDualLSqrt dvNoB suMid svMid)
          let termSv := bMul (bAcDiffDsv bρ dvNoB suMid bsv') (bDelta bsv')
          let termSu := bMul (bAcDiffDsu bρ dvNoB bsu' bsv') (bDelta bsu')
          bIsNonneg (bAdd (bAdd valMid termSv) termSu)

private lemma bClamp01_bounds {a : Ball48} {x : ℝ}
    (hx : (bClamp01 a).contains x) (_ha_ok : a.ok = true) :
    0 ≤ x ∧ x ≤ 1 := by
  have hxS := (Ball48.contains_iff_scaled (bClamp01 a) x).mp hx
  have hok : (bClamp01 a).ok = true := hxS.1
  unfold bClamp01 at hok hxS
  dsimp only at hok hxS
  rw [if_neg (by simp [_ha_ok])] at hok hxS
  set lo := Nat.max O48 (Nat.sub a.mid a.rad)
  set hi := Nat.min (Nat.add O48 S48) (Nat.add a.mid a.rad)
  by_cases hgt : lo > hi
  · rw [if_pos hgt] at hok; simp at hok
  · rw [if_neg hgt] at hxS
    set rad := Nat.shiftRight (Nat.add (Nat.sub hi lo) 1) 1
    set mid := Nat.max (Nat.add O48 rad) (Nat.shiftRight (Nat.add lo hi) 1)
    have hle : lo ≤ hi := Nat.not_lt.mp hgt
    have hlo_ge : O48 ≤ lo := Nat.le_max_left _ _
    have hhi_le : hi ≤ O48 + S48 := Nat.min_le_left _ _
    have hrad_eq : rad = (hi - lo + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
    have hmid_ge : O48 + rad ≤ mid := Nat.le_max_left _ _
    have hS_even : S48 = 2 * (S48 / 2) := by unfold S48; norm_num
    have hmid_hi_le : mid + rad ≤ O48 + S48 := by
      dsimp [mid]
      rw [Nat.shiftRight_eq_div_pow, hrad_eq, pow_one]
      simp only [Nat.max_def]
      split_ifs <;> omega
    have hlo_r : (O48 : ℝ) + (rad : ℝ) ≤ (mid : ℝ) := by exact_mod_cast hmid_ge
    have hhi_r : (mid : ℝ) + (rad : ℝ) ≤ (O48 : ℝ) + (S48 : ℝ) := by exact_mod_cast hmid_hi_le
    have hx_lo : 0 ≤ x * (S48 : ℝ) := by linarith [hxS.2.1, hlo_r]
    have hx_hi : x * (S48 : ℝ) ≤ (S48 : ℝ) := by linarith [hxS.2.2, hhi_r]
    have hS_pos : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
    exact ⟨by nlinarith [hx_lo, hS_pos], by nlinarith [hx_hi, hS_pos]⟩

lemma antiCornerFeasSqrtPred2D_sound
    {bρ : Ball48} {δc svCut : ℚ} {dvNoB : DualVec7} {bsu bsv : Ball48}
    (he0A : dvNoB.e0A = 0) (he1B : dvNoB.e1B = 0)
    (hok : antiCornerFeasSqrtPred2D bρ δc svCut dvNoB bsu bsv = true)
    {ρ : ℝ} (hρ : bρ.contains ρ) (hρ1 : |ρ| ≤ 1)
    {su sv : ℝ} (hsu : bsu.contains su) (hsv : bsv.contains sv)
    (hsu0 : 0 ≤ su) (hsuv : su ≤ sv) (hsv1 : sv ≤ 1) :
    sv ≤ (svCut : ℝ) ∨
      (su * su ≤ (δc : ℝ) ∧ 1 - (δc : ℝ) ≤ sv * sv) ∨
      dualEval dvNoB (su * su) (sv * sv) ≤ bellmanK ρ (su * su) (sv * sv) - hRho ρ := by
  unfold antiCornerFeasSqrtPred2D at hok
  dsimp only at hok
  cases hvac : bIsPos (bSub bsu bsv)
  · simp only [hvac, Bool.false_eq_true, ↓reduceIte] at hok
    have hsu' := bClamp01_sound hsu hsu0 (le_trans hsuv hsv1)
    have hsv' := bClamp01_sound hsv (le_trans hsu0 hsuv) hsv1
    cases hcut : bIsNonneg (bSub (bOfRatQ svCut) (bClamp01 bsv))
    · simp only [hcut, Bool.false_eq_true, ↓reduceIte] at hok
      set bsu' := bClamp01 bsu
      set bsv' := bClamp01 bsv
      set bu' := bClamp01 (bSq bsu')
      set bv' := bClamp01 (bSq bsv')
      cases hskip : bIsNonneg (bSub (bOfRatQ δc) bu') && bIsNonneg (bSub bv' (bOfRatQ (1 - δc)))
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hok
        right; right
        cases hdir : bIsNonneg (bSub (bSub (bBellmanK bρ bu' bv') (bHRho bρ)) (bDualLSqrt dvNoB bsu' bsv'))
        · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hok
          set bp := acBp bρ
          set bd := acBd bρ
          set s1 := bAdd (bMul bp bu') (bMul bd bv')
          set s2 := bAdd (bMul bd bu') (bMul bp bv')
          set cond := bIsPos bsv' && bIsPos (bSub b1 bu') && bIsPos s1 && bIsPos s2
          cases hcond : cond
          · simp [cond, hcond] at hok
          · simp only [cond, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            have hc3 := (Bool.and_eq_true _ _).mp hcond
            have hc2 := (Bool.and_eq_true _ _).mp hc3.1
            have hc1 := (Bool.and_eq_true _ _).mp hc2.1
            have hpos_sv : bIsPos bsv' = true := hc1.1
            have hpos_1u : bIsPos (bSub b1 bu') = true := hc1.2
            have hpos_s1 : bIsPos s1 = true := hc2.2
            have hpos_s2 : bIsPos s2 = true := hc3.2
            have hres_ok := bIsNonneg_ok_imp hok
            have ha_out := bAdd_ok_imp hres_ok
            have ha_in := bAdd_ok_imp ha_out.1
            have hval_ok := ha_in.1
            have hmV_ok := ha_in.2
            have hmU_ok := ha_out.2
            have hsu'_ok : bsu'.ok = true := (bMul_ok_imp hmU_ok).2
            have hsv'_ok : bsv'.ok = true := bIsPos_ok_imp hpos_sv
            have hbu'_raw_ok : (bSq bsu').ok = true :=
              bClamp01_ok_imp' (bIsPos_ok_imp hpos_1u |> bSub_ok_imp).2
            have hbv'_raw_ok : (bSq bsv').ok = true :=
              bClamp01_ok_imp' (bMul_ok_imp (bAdd_ok_imp (bIsPos_ok_imp hpos_s1)).2).2
            have hs1_a := bAdd_ok_imp (bIsPos_ok_imp hpos_s1)
            have hs2_a := bAdd_ok_imp (bIsPos_ok_imp hpos_s2)
            have hp_c := acBp_sound hρ hρ1 (bMul_ok_imp hs1_a.1).1
            have hd_c := acBd_sound hρ hρ1 (bMul_ok_imp hs1_a.2).1
            have hsu_bds : ∀ x, bsu'.contains x → 0 ≤ x ∧ x ≤ 1 := fun x hx =>
              bClamp01_bounds hx (bClamp01_ok_imp' hsu'_ok)
            have hsv_bds : ∀ y, bsv'.contains y → 0 < y ∧ y ≤ 1 := fun y hy => by
              have hy0 := bIsPos_sound hpos_sv hy
              have hyb := bClamp01_bounds hy (bClamp01_ok_imp' hsv'_ok)
              exact ⟨hy0, hyb.2⟩
            have h1mu_pos : ∀ x, bsu'.contains x → x * x < 1 := fun x hx => by
              have hxb := hsu_bds x hx
              have hbx2 := bClamp01_sound (bSq_sound hx hbu'_raw_ok)
                (mul_nonneg hxb.1 hxb.1) (mul_le_one₀ hxb.2 hxb.1 hxb.2)
              have hlt := bIsPos_sound hpos_1u (bSub_sound b1_sound hbx2 (bIsPos_ok_imp hpos_1u))
              linarith only [hlt]
            have hs_pos : ∀ x y, bsu'.contains x → bsv'.contains y →
                0 < ((1 + ρ) / 2) * (x * x) + ((1 - ρ) / 2) * (y * y) ∧
                0 < ((1 - ρ) / 2) * (x * x) + ((1 + ρ) / 2) * (y * y) := fun x y hx hy => by
              have hxb := hsu_bds x hx
              have hyb := hsv_bds y hy
              have hbx2 := bClamp01_sound (bSq_sound hx hbu'_raw_ok)
                (mul_nonneg hxb.1 hxb.1) (mul_le_one₀ hxb.2 hxb.1 hxb.2)
              have hby2 := bClamp01_sound (bSq_sound hy hbv'_raw_ok)
                (mul_nonneg hyb.1.le hyb.1.le) (mul_le_one₀ hyb.2 hyb.1.le hyb.2)
              have hs1_c := bAdd_sound (bMul_sound hp_c hbx2 hs1_a.1) (bMul_sound hd_c hby2 hs1_a.2) (bIsPos_ok_imp hpos_s1)
              have hs2_c := bAdd_sound (bMul_sound hd_c hbx2 hs2_a.1) (bMul_sound hp_c hby2 hs2_a.2) (bIsPos_ok_imp hpos_s2)
              exact ⟨bIsPos_sound hpos_s1 hs1_c, bIsPos_sound hpos_s2 hs2_c⟩
            set suMid := bCenterReal bsu'
            set svMid := bCenterReal bsv'
            have hsuMid_c : (bCenter bsu').contains suMid := bCenter_contains hsu'_ok
            have hsvMid_c : (bCenter bsv').contains svMid := bCenter_contains hsv'_ok
            have hsuMid_b : bsu'.contains suMid := b_contains_centerReal hsu'_ok
            have hsvMid_b : bsv'.contains svMid := b_contains_centerReal hsv'_ok
            have hsuMid_bds := hsu_bds suMid hsuMid_b
            have hsvMid_bds := hsv_bds svMid hsvMid_b
            have hval_s := bSub_ok_imp hval_ok
            have hkh_s := bSub_ok_imp hval_s.1
            have hbuMid_raw_ok : (bSq (bCenter bsu')).ok = true := by
              have h := hkh_s.1
              unfold bBellmanK at h
              exact bClamp01_ok_imp' (bMul_ok_imp (bAdd_ok_imp (bClamp01_ok_imp'
                (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).1).2
            have hbvMid_raw_ok : (bSq (bCenter bsv')).ok = true := by
              have h := hkh_s.1
              unfold bBellmanK at h
              exact bClamp01_ok_imp' (bMul_ok_imp (bAdd_ok_imp (bClamp01_ok_imp'
                (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).2).2
            have hbuMid_c := bClamp01_sound (bSq_sound hsuMid_c hbuMid_raw_ok)
              (mul_nonneg hsuMid_bds.1 hsuMid_bds.1) (mul_le_one₀ hsuMid_bds.2 hsuMid_bds.1 hsuMid_bds.2)
            have hbvMid_c := bClamp01_sound (bSq_sound hsvMid_c hbvMid_raw_ok)
              (mul_nonneg hsvMid_bds.1.le hsvMid_bds.1.le) (mul_le_one₀ hsvMid_bds.2 hsvMid_bds.1.le hsvMid_bds.2)
            have hvalMid_c : (bSub (bSub (bBellmanK bρ (bClamp01 (bSq (bCenter bsu'))) (bClamp01 (bSq (bCenter bsv'))))
                (bHRho bρ)) (bDualLSqrt dvNoB (bCenter bsu') (bCenter bsv'))).contains
                (bellmanK ρ (suMid * suMid) (svMid * svMid) - hRho ρ - dualEval dvNoB (suMid * suMid) (svMid * svMid)) :=
              bSub_sound
                (bSub_sound
                  (bBellmanK_sound hρ hρ1 hbuMid_c (mul_nonneg hsuMid_bds.1 hsuMid_bds.1)
                    (mul_le_one₀ hsuMid_bds.2 hsuMid_bds.1 hsuMid_bds.2)
                    hbvMid_c (mul_nonneg hsvMid_bds.1.le hsvMid_bds.1.le)
                    (mul_le_one₀ hsvMid_bds.2 hsvMid_bds.1.le hsvMid_bds.2) hkh_s.1)
                  (bHRho_sound hρ hρ1 hkh_s.2) hval_s.1)
                (bDualLSqrt_sound dvNoB hsuMid_c hsuMid_bds.1 hsuMid_bds.2
                  hsvMid_c hsvMid_bds.1.le hsvMid_bds.2 hval_s.2)
                hval_ok
            have hmin_sv : bsv'.contains (min sv svMid) := by
              rcases min_choice sv svMid with h | h <;> rw [h]
              · exact hsv'
              · exact hsvMid_b
            have hmax_sv : bsv'.contains (max sv svMid) := by
              rcases max_choice sv svMid with h | h <;> rw [h]
              · exact hsv'
              · exact hsvMid_b
            have hsv_stage : (bAdd (bSub (bSub (bBellmanK bρ (bClamp01 (bSq (bCenter bsu'))) (bClamp01 (bSq (bCenter bsv'))))
                (bHRho bρ)) (bDualLSqrt dvNoB (bCenter bsu') (bCenter bsv')))
                (bMul (bAcDiffDsv bρ dvNoB (bCenter bsu') bsv') (bDelta bsv'))).contains
                (bellmanK ρ (suMid * suMid) (sv * sv) - hRho ρ - dualEval dvNoB (suMid * suMid) (sv * sv)) := by
              refine mvt_interval_bound
                (f := fun y => bellmanK ρ (suMid * suMid) (y * y) - hRho ρ - dualEval dvNoB (suMid * suMid) (y * y))
                (f' := fun y => acDiffDsvReal ρ dvNoB suMid y)
                (cLo := min sv svMid) (cHi := max sv svMid)
                hvalMid_c ?_ (bDelta_contains hsv') ⟨min_le_right _ _, le_max_right _ _⟩
                ⟨min_le_left _ _, le_max_left _ _⟩ ?_ ha_out.1
              · intro η hη1 hη2
                have hη_in : bsv'.contains η := Ball48.contains_of_between hmin_sv hmax_sv hη1 hη2
                have hη_bds := hsv_bds η hη_in
                exact bAcDiffDsv_sound dvNoB hρ hρ1 hsuMid_c hsuMid_bds.1 hsuMid_bds.2
                  hη_in hη_bds.1.le hη_bds.2 (bMul_ok_imp hmV_ok).1
              · intro η hη1 hη2
                have hη_in : bsv'.contains η := Ball48.contains_of_between hmin_sv hmax_sv hη1 hη2
                have hη_bds := hsv_bds η hη_in
                have hs_p := hs_pos suMid η hsuMid_b hη_in
                exact hasDerivAt_acDiff_sv he1B hη_bds.1 hs_p.1.ne' hs_p.2.ne'
            have hmin_su : bsu'.contains (min su suMid) := by
              rcases min_choice su suMid with h | h <;> rw [h]
              · exact hsu'
              · exact hsuMid_b
            have hmax_su : bsu'.contains (max su suMid) := by
              rcases max_choice su suMid with h | h <;> rw [h]
              · exact hsu'
              · exact hsuMid_b
            have hsu_stage : (bAdd (bAdd (bSub (bSub (bBellmanK bρ (bClamp01 (bSq (bCenter bsu'))) (bClamp01 (bSq (bCenter bsv'))))
                (bHRho bρ)) (bDualLSqrt dvNoB (bCenter bsu') (bCenter bsv')))
                (bMul (bAcDiffDsv bρ dvNoB (bCenter bsu') bsv') (bDelta bsv')))
                (bMul (bAcDiffDsu bρ dvNoB bsu' bsv') (bDelta bsu'))).contains
                (bellmanK ρ (su * su) (sv * sv) - hRho ρ - dualEval dvNoB (su * su) (sv * sv)) := by
              refine mvt_interval_bound
                (f := fun x => bellmanK ρ (x * x) (sv * sv) - hRho ρ - dualEval dvNoB (x * x) (sv * sv))
                (f' := fun x => acDiffDsuReal ρ dvNoB x sv)
                (cLo := min su suMid) (cHi := max su suMid)
                hsv_stage ?_ (bDelta_contains hsu') ⟨min_le_right _ _, le_max_right _ _⟩
                ⟨min_le_left _ _, le_max_left _ _⟩ ?_ hres_ok
              · intro ξ hξ1 hξ2
                have hξ_in : bsu'.contains ξ := Ball48.contains_of_between hmin_su hmax_su hξ1 hξ2
                have hξ_bds := hsu_bds ξ hξ_in
                exact bAcDiffDsu_sound dvNoB hρ hρ1 hξ_in hξ_bds.1 hξ_bds.2
                  hsv' (le_trans hsu0 hsuv) hsv1 (bMul_ok_imp hmU_ok).1
              · intro ξ hξ1 hξ2
                have hξ_in : bsu'.contains ξ := Ball48.contains_of_between hmin_su hmax_su hξ1 hξ2
                have h1u_lt := h1mu_pos ξ hξ_in
                have hs_p := hs_pos ξ sv hξ_in hsv'
                exact hasDerivAt_acDiff_su he0A h1u_lt hs_p.1.ne' hs_p.2.ne'
            have hnn := bIsNonneg_sound hok hsu_stage
            linarith only [hnn]
        · have hdiff_ok := bIsNonneg_ok_imp hdir
          have hs_ok := bSub_ok_imp hdiff_ok
          have hkh_ok := bSub_ok_imp hs_ok.1
          have hbu_raw_ok : (bSq bsu').ok = true := by
            have h := hkh_ok.1
            unfold bBellmanK at h
            exact bClamp01_ok_imp' (bMul_ok_imp (bAdd_ok_imp (bClamp01_ok_imp'
              (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).1).2
          have hbv_raw_ok : (bSq bsv').ok = true := by
            have h := hkh_ok.1
            unfold bBellmanK at h
            exact bClamp01_ok_imp' (bMul_ok_imp (bAdd_ok_imp (bClamp01_ok_imp'
              (bSqrt_ok_imp (bAdd_ok_imp (bDiv_ok_imp h).1).1))).2).2
          have hu_nn : 0 ≤ su * su := mul_nonneg hsu0 hsu0
          have hu_le1 : su * su ≤ 1 := mul_le_one₀ (le_trans hsuv hsv1) hsu0 (le_trans hsuv hsv1)
          have hv_nn : 0 ≤ sv * sv := mul_nonneg (le_trans hsu0 hsuv) (le_trans hsu0 hsuv)
          have hv_le1 : sv * sv ≤ 1 := mul_le_one₀ hsv1 (le_trans hsu0 hsuv) hsv1
          have hbu_c := bClamp01_sound (bSq_sound hsu' hbu_raw_ok) hu_nn hu_le1
          have hbv_c := bClamp01_sound (bSq_sound hsv' hbv_raw_ok) hv_nn hv_le1
          have hK := bBellmanK_sound hρ hρ1 hbu_c hu_nn hu_le1 hbv_c hv_nn hv_le1 hkh_ok.1
          have hH := bHRho_sound hρ hρ1 hkh_ok.2
          have hKH := bSub_sound hK hH hs_ok.1
          have hL := bDualLSqrt_sound dvNoB hsu' hsu0 (le_trans hsuv hsv1)
            hsv' (le_trans hsu0 hsuv) hsv1 hs_ok.2
          have hnn := bIsNonneg_sound hdir (bSub_sound hKH hL hdiff_ok)
          linarith only [hnn]
      · right; left
        have hsp := (Bool.and_eq_true _ _).mp hskip
        have hsub1_ok := bIsNonneg_ok_imp hsp.1
        have hsub2_ok := bIsNonneg_ok_imp hsp.2
        have hδ_c := bOfRatQ_sound (bSub_ok_imp hsub1_ok).1
        have h1mδ_c := bOfRatQ_sound (bSub_ok_imp hsub2_ok).2
        have hbu_raw_ok := bClamp01_ok_imp' (bSub_ok_imp hsub1_ok).2
        have hbv_raw_ok := bClamp01_ok_imp' (bSub_ok_imp hsub2_ok).1
        have hu_nn : 0 ≤ su * su := mul_nonneg hsu0 hsu0
        have hu_le1 : su * su ≤ 1 := mul_le_one₀ (le_trans hsuv hsv1) hsu0 (le_trans hsuv hsv1)
        have hv_nn : 0 ≤ sv * sv := mul_nonneg (le_trans hsu0 hsuv) (le_trans hsu0 hsuv)
        have hv_le1 : sv * sv ≤ 1 := mul_le_one₀ hsv1 (le_trans hsu0 hsuv) hsv1
        have hbu_c := bClamp01_sound (bSq_sound hsu' hbu_raw_ok) hu_nn hu_le1
        have hbv_c := bClamp01_sound (bSq_sound hsv' hbv_raw_ok) hv_nn hv_le1
        have hnn1 := bIsNonneg_sound hsp.1 (bSub_sound hδ_c hbu_c hsub1_ok)
        have hnn2 := bIsNonneg_sound hsp.2 (bSub_sound hbv_c h1mδ_c hsub2_ok)
        have h1mδ_cast : ((1 - δc : ℚ) : ℝ) = 1 - (δc : ℝ) := by push_cast; rfl
        rw [h1mδ_cast] at hnn2
        exact ⟨by linarith only [hnn1], by linarith only [hnn2]⟩
    · left
      have hsub_ok := bIsNonneg_ok_imp hcut
      have hcut_c := bOfRatQ_sound (bSub_ok_imp hsub_ok).1
      have hnn := bIsNonneg_sound hcut (bSub_sound hcut_c hsv' hsub_ok)
      linarith only [hnn]
  · have hsub_ok := bIsPos_ok_imp hvac
    have hlt := bIsPos_sound hvac (bSub_sound hsu hsv hsub_ok)
    linarith only [hlt, hsuv]

/-- Single `RatInterval` `ρ`-box feasibility checker in `(su, sv) = (√u, √v)` coordinates. -/
def antiCornerFeasSqrtBox_ok (rb : RatInterval) (δc svCut a₀ a₁ e₀B e₁A : ℚ)
    (tree : SplitTree2DFast) : Bool :=
  let dvNoB : DualVec7 :=
    { b := -a₁, a0 := a₀, a1 := a₁, e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 }
  let bρ := rb.toBall
  let cQuad : ℚ := max 0 (max 0 a₀ + max 0 a₁ + e₀B / 2 - e₁A)
  bρ.ok &&
    decide (0 ≤ svCut ∧ svCut ≤ 1 ∧ 0 ≤ e₀B ∧ 0 ≤ e₁A) &&
    bIsNonneg (bSub (bOfRatQ a₁) (bHRho bρ)) &&
    bIsNonneg (bSub (bSub (bHRho bρ) (bOfRatQ e₁A)) (bMul (bOfRatQ cQuad) (bOfRatQ svCut))) &&
    antiCornerBoxPred bρ δc a₀ a₁ e₀B e₁A &&
    verifySplitTree2DFast
      (antiCornerFeasSqrtPred2D bρ δc svCut dvNoB)
      (antiCornerFeasSqrtPred2D bρ δc svCut dvNoB)
      0 1 1 1 0 1 1 1 tree

theorem antiCornerFeasSqrtBox_sound
    {rb : RatInterval} {δc svCut a₀ a₁ e₀B e₁A : ℚ} {tree : SplitTree2DFast}
    (hok : antiCornerFeasSqrtBox_ok rb δc svCut a₀ a₁ e₀B e₁A tree = true)
    {ρ : ℝ} (hρ_mem : rb.mem ρ) (hρ_abs : |ρ| ≤ 1)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    dualEvalR
      { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
        e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v ≤ bellmanK ρ u v := by
  unfold antiCornerFeasSqrtBox_ok at hok
  dsimp only at hok
  have hp5 := (Bool.and_eq_true _ _).mp hok
  have hp4 := (Bool.and_eq_true _ _).mp hp5.1
  have hp3 := (Bool.and_eq_true _ _).mp hp4.1
  have hp2 := (Bool.and_eq_true _ _).mp hp3.1
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hbρ := rb.toBall_sound hρ_mem hp1.1
  have hbds := of_decide_eq_true hp1.2
  set dvNoB : DualVec7 :=
    { b := -a₁, a0 := a₀, a1 := a₁, e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 }
  have htree := verifySplitTree2DFast_sound
    (antiCornerFeasSqrtPred2D rb.toBall δc svCut dvNoB)
    (antiCornerFeasSqrtPred2D rb.toBall δc svCut dvNoB)
    (fun su sv => 0 ≤ su → su ≤ sv → sv ≤ 1 →
      sv ≤ (svCut : ℝ) ∨
        (su * su ≤ (δc : ℝ) ∧ 1 - (δc : ℝ) ≤ sv * sv) ∨
        dualEval dvNoB (su * su) (sv * sv) ≤ bellmanK ρ (su * su) (sv * sv) - hRho ρ)
    (fun _ _ hp x y hbx hby hx0 hxy hy1 =>
      antiCornerFeasSqrtPred2D_sound rfl rfl hp hbρ hρ_abs hbx hby hx0 hxy hy1)
    (fun _ _ hp x y hbx hby hx0 hxy hy1 =>
      antiCornerFeasSqrtPred2D_sound rfl rfl hp hbρ hρ_abs hbx hby hx0 hxy hy1)
    0 1 1 1 0 1 1 1 tree hp5.2
  set su := Real.sqrt u
  set sv := Real.sqrt v
  have hsu0 : 0 ≤ su := Real.sqrt_nonneg u
  have hsuv : su ≤ sv := Real.sqrt_le_sqrt huv
  have hsv1 : sv ≤ 1 := Real.sqrt_le_one.mpr hv1
  have hsu_sq : su * su = u := Real.mul_self_sqrt hu0
  have hsv_sq : sv * sv = v := Real.mul_self_sqrt (le_trans hu0 huv)
  have h2d := htree su sv (by norm_num; exact hsu0) (by norm_num; exact le_trans hsuv hsv1)
    (by norm_num; exact le_trans hsu0 hsuv) (by norm_num; exact hsv1) hsu0 hsuv hsv1
  rcases h2d with hsv_cut | ⟨huδ, hvδ⟩ | hle
  · rw [← hsv_sq] at huv hv1 ⊢
    exact antiCornerSmallOrigin_sound hbds.1 hbds.2.2.1 hbds.2.2.2 hp2.2 hp3.2 hbρ hρ_abs
      hu0 huv (le_trans hsu0 hsuv) hsv_cut hv1
  · rw [hsu_sq] at huδ
    rw [hsv_sq] at hvδ
    exact antiCornerBoxPred_sound hp4.2 hbρ hρ_abs hu0 huδ hvδ hv1
  · rw [hsu_sq, hsv_sq] at hle
    have heq : dualEvalR
        { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
          e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v =
        dualEval dvNoB u v + hRho ρ := by
      unfold dualEvalR dualEval; dsimp [dvNoB]; push_cast; ring
    rw [heq]; linarith only [hle]

/-- Complete `Bool` verifier for `antiCorner` dual feasibility in `(su, sv) = (√u, √v)`
    over a `List RatInterval` partition of `[rLo, rHi]` and a shared `SplitTree2DFast` over `(su, sv) ∈ [0, 1]^2`. -/
def antiCornerFeasSqrt_ok (rLo rHi δc svCut a₀ a₁ e₀B e₁A : ℚ)
    (rList : List RatInterval) (tree : SplitTree2DFast) : Bool :=
  decide (0 ≤ rLo ∧ rLo ≤ rHi ∧ rHi ≤ 1) &&
    ratIntervalsCover rLo rHi rList &&
    rList.all (fun rb => antiCornerFeasSqrtBox_ok rb δc svCut a₀ a₁ e₀B e₁A tree)

/-- Compose `antiCornerFeasSqrt_ok` from its range check, interval cover, and per-box checks. -/
theorem antiCornerFeasSqrt_ok_of_parts
    (rLo rHi δc svCut a₀ a₁ e₀B e₁A : ℚ)
    (rList : List RatInterval) (tree : SplitTree2DFast)
    (hr : 0 ≤ rLo ∧ rLo ≤ rHi ∧ rHi ≤ 1)
    (hcov : ratIntervalsCover rLo rHi rList = true)
    (hall : rList.all (fun rb => antiCornerFeasSqrtBox_ok rb δc svCut a₀ a₁ e₀B e₁A tree) = true) :
    antiCornerFeasSqrt_ok rLo rHi δc svCut a₀ a₁ e₀B e₁A rList tree = true := by
  simp [antiCornerFeasSqrt_ok, hr, hcov, hall]

/-- Proves the `hanti_feas` obligation of `conj39At_of_bandCovers` from
    `antiCornerFeasSqrt_ok rLo rHi δc svCut a₀ a₁ e₀B e₁A rList tree = true`. -/
theorem antiCorner_feas_sqrt_of_box_and_tree
    {rLo rHi δc svCut a₀ a₁ e₀B e₁A : ℚ}
    {rList : List RatInterval} {tree : SplitTree2DFast}
    (hok : antiCornerFeasSqrt_ok rLo rHi δc svCut a₀ a₁ e₀B e₁A rList tree = true) :
    ∀ ρ : ℝ, (ratIntervalOfQ rLo rHi).mem ρ →
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        dualEvalR
          { b := hRho ρ - (a₁ : ℝ), a0 := a₀, a1 := a₁,
            e0A := 0, e0B := e₀B, e1A := e₁A, e1B := 0 } u v ≤ bellmanK ρ u v := by
  unfold antiCornerFeasSqrt_ok at hok
  have hp2 := (Bool.and_eq_true _ _).mp hok
  have hp1 := (Bool.and_eq_true _ _).mp hp2.1
  have hr := of_decide_eq_true hp1.1
  have hrLo_nn : (0 : ℝ) ≤ (rLo : ℝ) := by exact_mod_cast hr.1
  have hrHi_le1 : (rHi : ℝ) ≤ 1 := by exact_mod_cast hr.2.2
  have hall := List.all_eq_true.mp hp2.2
  intro ρ hρ_mem u v hu0 huv hv1
  unfold ratIntervalOfQ RatInterval.mem at hρ_mem
  dsimp only at hρ_mem
  rw [← Rat.cast_def, ← Rat.cast_def] at hρ_mem
  have hρ_lo : (rLo : ℝ) ≤ ρ := hρ_mem.1
  have hρ_hi : ρ ≤ (rHi : ℝ) := hρ_mem.2
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨rb, hrb_mem, hrb_x⟩ := ratIntervalsCover_mem rList rLo rHi hρ_lo hρ_hi hp1.2
  exact antiCornerFeasSqrtBox_sound (hall rb hrb_mem) hrb_x hρ_abs hu0 huv hv1

end AntiCornerFeas

end BandGlue

end MflConj39MidRhoBandGlue

