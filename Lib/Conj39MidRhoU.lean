/-
  Regime II (`0 < |ρ| < 1`) `Ball48` Evaluators for `evalU`, `evalU'`, `evalU''`,
  Centered-Form MVT, `pDivC`, and Factored Bin-0 `evalU''` (`Conj39MidRhoU`).

  Split out of `Conj39MidRhoEval.lean` so both modules build well within `-M 8192`.
  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoEval

namespace MflConj39MidRhoEval

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase

section EvaluatorsU

private lemma forall₂_drop {α β : Type*} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => by simp [h]
  | _ + 1, [], [], h => by simp [h]
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons _ h => forall₂_drop n h

private lemma forall₂_take {α β : Type*} {R : α → β → Prop} :
    ∀ (n : Nat) {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.take n) (l₂.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], _ => by simp
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons h₁ h₂ => List.Forall₂.cons h₁ (forall₂_take n h₂)

private lemma range_shift_succ (n m : Nat) :
    (List.range (n + 1)).map (· + m) = m :: (List.range n).map (· + (m + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  omega

private lemma zip_range_shift_take {α : Type*} (n k : Nat) (l : List α) :
    ((List.range n).map (· + k)).zip l =
      ((List.range (l.take n).length).map (· + k)).zip (l.take n) := by
  induction n generalizing k l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons hd tl =>
      simp only [List.take_succ_cons, List.length_cons, range_shift_succ, List.zip_cons_cons]
      congr 1
      exact ih (k + 1) tl

/-- Compute `[T_0(x), ..., T_{mMax}(x)]` in `Ball48`. -/
def bChebTList (bx : Ball48) (mMax : Nat) : List Ball48 :=
  let rec go : Nat → Ball48 → Ball48 → List Ball48 → List Ball48
    | 0, _t0, _t1, acc => acc.reverse
    | k + 1, t0, t1, acc =>
      let t2 := bSub (bMul (bMul b2 bx) t1) t0
      go k t1 t2 (t2 :: acc)
  match mMax with
  | 0 => [b1]
  | 1 => [b1, bx]
  | m + 2 => go (m + 1) b1 bx [bx, b1]

/-- Compute `(T_list, Tp_list, Tpp_list)` up to `mMax` in `Ball48`. -/
def bChebAll (bx : Ball48) (mMax : Nat) : List Ball48 × List Ball48 × List Ball48 :=
  let rec go : Nat → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 →
      List Ball48 → List Ball48 → List Ball48 → List Ball48 × List Ball48 × List Ball48
    | 0, _t0, _t1, _p0, _p1, _pp0, _pp1, at_, ap, app => (at_.reverse, ap.reverse, app.reverse)
    | k + 1, t0, t1, p0, p1, pp0, pp1, at_, ap, app =>
      let b2x := bMul b2 bx
      let t2 := bSub (bMul b2x t1) t0
      let p2 := bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0
      let pp2 := bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0
      go k t1 t2 p1 p2 pp1 pp2 (t2 :: at_) (p2 :: ap) (pp2 :: app)
  match mMax with
  | 0 => ([b1], [b0], [b0])
  | 1 => ([b1, bx], [b0, b1], [b0, b0])
  | m + 2 => go (m + 1) b1 bx b0 b1 b0 b0 [bx, b1] [b1, b0] [b0, b0]

private lemma continuousOn_list_sum {ι : Type*} (l : List ι) (f : ι → ℝ → ℝ) (s : Set ℝ)
    (hf : ∀ a ∈ l, ContinuousOn (f a) s) :
    ContinuousOn (fun y => (l.map (fun a => f a y)).sum) s := by
  induction l with
  | nil => simpa using continuousOn_const
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf hd (by simp)).add (ih (fun a ha => hf a (by simp [ha])))

lemma continuousOn_evalU (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ)
    (hq : ∀ q ∈ powers, (0 : ℝ) < (q : ℝ)) :
    ContinuousOn (evalU powers mMax theta hVal) (Set.Icc 0 1) := by
  have hfun : evalU powers mMax theta hVal = fun y =>
      (y + evalUT2 powers mMax theta hVal * (y * (1 - y))) +
      (((powers.zip theta).map (fun p => p.2 * phiBasisPower p.1 y)).sum +
       ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
         (fun p => p.2 * phiBasisCheb p.1 y)).sum) := by
    ext y; rw [evalU_eq_evalUT2]; ring
  rw [hfun]
  refine ContinuousOn.add
    (continuousOn_id.add (continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))))
    (ContinuousOn.add ?_ ?_)
  · apply continuousOn_list_sum
    intro p hp
    have hq_mem : p.1 ∈ powers := (List.of_mem_zip hp).1
    have hqp : (0 : ℝ) < (p.1 : ℝ) := hq p.1 hq_mem
    refine ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.sub (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hqp.le) continuousOn_id
  · apply continuousOn_list_sum
    intro p _
    refine ContinuousOn.mul continuousOn_const ?_
    have hcT : ∀ m : ℕ, Continuous (fun y : ℝ => chebT m (1 - 2 * y)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => simp [chebT]; fun_prop
        | 1 => simp [chebT]; fun_prop
        | k + 2 =>
          have h1 := ih (k + 1) (by omega)
          have h2 := ih k (by omega)
          have hdef : (fun y : ℝ => chebT (k + 2) (1 - 2 * y)) =
              fun y => 2 * (1 - 2 * y) * chebT (k + 1) (1 - 2 * y) - chebT k (1 - 2 * y) := rfl
          rw [hdef]; fun_prop
    exact (Continuous.mul (continuous_id.mul (continuous_const.sub continuous_id)) (hcT p.1)).continuousOn

/-- Direct Chebyshev sum `∑_{k=0}^{n-1} th_k * (T_{m+k}(x) * w)` via 2-term recurrence. -/
def bChebWeightedSum (b2x bw : Ball48) : List Ball48 → Ball48 → Ball48 → Ball48 → Ball48
  | [], _t0, _t1, acc => acc
  | th :: rest, t0, t1, acc =>
    let term := bMul th (bMul bw t1)
    bChebWeightedSum b2x bw rest t1 (bSub (bMul b2x t1) t0) (bAdd acc term)

lemma bChebWeightedSum_sound {b2x bw : Ball48} {x w : ℝ}
    (hx : b2x.ok = true → b2x.contains (2 * x))
    (hw : bw.ok = true → bw.contains w)
    (bTh : List Ball48) (rTh : List ℝ) (hTh : List.Forall₂ Ball48.contains bTh rTh)
    (m : Nat) (t0 t1 acc : Ball48) (racc : ℝ)
    (ht0 : t0.ok = true → t0.contains (chebT m x))
    (ht1 : t1.ok = true → t1.contains (chebT (m + 1) x))
    (hacc : acc.contains racc)
    (hok : (bChebWeightedSum b2x bw bTh t0 t1 acc).ok = true) :
    (bChebWeightedSum b2x bw bTh t0 t1 acc).contains
      (racc + (((List.range bTh.length).map (· + (m + 1))).zip rTh |>.map
        (fun p => p.2 * (w * chebT p.1 x))).sum) := by
  have hok_imp : ∀ (l : List Ball48) (a b z : Ball48),
      (bChebWeightedSum b2x bw l a b z).ok = true → z.ok = true := by
    intro l
    induction l with
    | nil => intro a b z hz; simpa [bChebWeightedSum] using hz
    | cons hd tl iht =>
      intro a b z hz
      have hz' := iht _ _ _ hz
      exact (bAdd_ok_imp hz').1
  have hok_t : ∀ (l : List Ball48) (a b z : Ball48), l ≠ [] →
      (bChebWeightedSum b2x bw l a b z).ok = true → b.ok = true := by
    intro l
    induction l with
    | nil => intro _ _ _ hne; exact absurd rfl hne
    | cons hd tl iht =>
      intro a b z _ hz
      cases tl with
      | nil =>
        have h1 := hok_imp [] b (bSub (bMul b2x b) a) (bAdd z (bMul hd (bMul bw b))) hz
        exact (bMul_ok_imp (bMul_ok_imp (bAdd_ok_imp h1).2).2).2
      | cons hd2 tl2 =>
        have h1 := iht b (bSub (bMul b2x b) a) (bAdd z (bMul hd (bMul bw b))) (by simp) hz
        exact (bMul_ok_imp (bSub_ok_imp h1).1).2
  induction bTh generalizing rTh m t0 t1 acc racc with
  | nil =>
    cases hTh
    simpa [bChebWeightedSum] using hacc
  | cons th rest ih =>
    match rTh, hTh with
    | rhd :: rtl, List.Forall₂.cons hth htl =>
      unfold bChebWeightedSum at hok ⊢
      have hadd_ok : (bAdd acc (bMul th (bMul bw t1))).ok = true :=
        hok_imp rest t1 (bSub (bMul b2x t1) t0) _ hok
      have ha_imp := bAdd_ok_imp hadd_ok
      have hm1 := bMul_ok_imp ha_imp.2
      have hm2 := bMul_ok_imp hm1.2
      have ht1_c := ht1 hm2.2
      have hterm := bMul_sound hth (bMul_sound (hw hm2.1) ht1_c hm1.2) ha_imp.2
      have hacc' := bAdd_sound hacc hterm hadd_ok
      cases rest with
      | nil =>
        cases htl
        simpa [bChebWeightedSum] using hacc'
      | cons hd2 tl2 =>
        match rtl, htl with
        | rhd2 :: rtl2, List.Forall₂.cons hhd2 htl2 =>
          have ht2_ok : (bSub (bMul b2x t1) t0).ok = true := hok_t _ _ _ _ (by simp) hok
          have hs_imp := bSub_ok_imp ht2_ok
          have hmx_imp := bMul_ok_imp hs_imp.1
          have ht2_raw := bSub_sound (bMul_sound (hx hmx_imp.1) ht1_c hs_imp.1) (ht0 hs_imp.2) ht2_ok
          have ht2 : (bSub (bMul b2x t1) t0).contains (chebT (m + 2) x) := by
            change (bSub (bMul b2x t1) t0).contains (2 * x * chebT (m + 1) x - chebT m x)
            exact ht2_raw
          have ih' := ih (rhd2 :: rtl2) (List.Forall₂.cons hhd2 htl2) (m + 1) t1 (bSub (bMul b2x t1) t0)
            (bAdd acc (bMul th (bMul bw t1))) (racc + rhd * (w * chebT (m + 1) x))
            (fun _ => ht1_c) (fun _ => ht2) hacc' hok
          have hsum_eq :
              racc + rhd * (w * chebT (m + 1) x) +
                (((List.range (hd2 :: tl2).length).map (· + (m + 2))).zip (rhd2 :: rtl2) |>.map
                  (fun p => p.2 * (w * chebT p.1 x))).sum =
              racc + (((List.range (hd2 :: tl2).length.succ).map (· + (m + 1))).zip (rhd :: rhd2 :: rtl2) |>.map
                (fun p => p.2 * (w * chebT p.1 x))).sum := by
            rw [range_shift_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
            ring
          simpa only [List.length_cons, Nat.succ_eq_add_one] using hsum_eq ▸ ih'

/-- Direct Chebyshev derivative sum
    `acc + ∑_{k=0}^{n-1} th_k * (a * T_{m+1+k}(x) + b * T'_{m+1+k}(x) + d * T''_{m+1+k}(x))`. -/
def bChebDerivSum (b2x ba bb bd : Ball48) :
    List Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48
  | [], _t0, _t1, _p0, _p1, _pp0, _pp1, acc => acc
  | th :: rest, t0, t1, p0, p1, pp0, pp1, acc =>
    let comb := bAdd (bAdd (bMul ba t1) (bMul bb p1)) (bMul bd pp1)
    let term := bMul th comb
    let t2 := bSub (bMul b2x t1) t0
    let p2 := bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0
    let pp2 := bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0
    bChebDerivSum b2x ba bb bd rest t1 t2 p1 p2 pp1 pp2 (bAdd acc term)

lemma bChebDerivSum_sound {b2x ba bb bd : Ball48} {x a b d : ℝ}
    (hx : b2x.ok = true → b2x.contains (2 * x))
    (ha : ba.ok = true → ba.contains a)
    (hb : bb.ok = true → bb.contains b)
    (hd : bd.ok = true → bd.contains d)
    (bTh : List Ball48) (rTh : List ℝ) (hTh : List.Forall₂ Ball48.contains bTh rTh)
    (m : Nat) (t0 t1 p0 p1 pp0 pp1 acc : Ball48) (racc : ℝ)
    (ht0 : t0.ok = true → t0.contains (chebT m x))
    (ht1 : t1.ok = true → t1.contains (chebT (m + 1) x))
    (hp0 : p0.ok = true → p0.contains (chebTp m x))
    (hp1 : p1.ok = true → p1.contains (chebTp (m + 1) x))
    (hpp0 : pp0.ok = true → pp0.contains (chebTpp m x))
    (hpp1 : pp1.ok = true → pp1.contains (chebTpp (m + 1) x))
    (hacc : acc.contains racc)
    (hok : (bChebDerivSum b2x ba bb bd bTh t0 t1 p0 p1 pp0 pp1 acc).ok = true) :
    (bChebDerivSum b2x ba bb bd bTh t0 t1 p0 p1 pp0 pp1 acc).contains
      (racc + (((List.range bTh.length).map (· + (m + 1))).zip rTh |>.map
        (fun p => p.2 * (a * chebT p.1 x + b * chebTp p.1 x + d * chebTpp p.1 x))).sum) := by
  have hok_imp : ∀ (l : List Ball48) (t0' t1' p0' p1' pp0' pp1' z : Ball48),
      (bChebDerivSum b2x ba bb bd l t0' t1' p0' p1' pp0' pp1' z).ok = true → z.ok = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ z hz; simpa [bChebDerivSum] using hz
    | cons hd' tl iht =>
      intro _ _ _ _ _ _ z hz
      exact (bAdd_ok_imp (iht _ _ _ _ _ _ _ hz)).1
  have hok_next : ∀ (l : List Ball48) (t0' t1' p0' p1' pp0' pp1' z : Ball48), l ≠ [] →
      (bChebDerivSum b2x ba bb bd l t0' t1' p0' p1' pp0' pp1' z).ok = true →
      t1'.ok = true ∧ p1'.ok = true ∧ pp1'.ok = true := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
    | cons hd' tl iht =>
      intro t0' t1' p0' p1' pp0' pp1' z _ hz
      cases tl with
      | nil =>
        have h1 := hok_imp [] t1' b0 p1' b0 pp1' b0 _ hz
        have hcomb := (bMul_ok_imp (bAdd_ok_imp h1).2).2
        have hadd1 := bAdd_ok_imp hcomb
        have hadd0 := bAdd_ok_imp hadd1.1
        exact ⟨(bMul_ok_imp hadd0.1).2, (bMul_ok_imp hadd0.2).2, (bMul_ok_imp hadd1.2).2⟩
      | cons hd2 tl2 =>
        have h1 := iht t1' _ p1' _ pp1' _ _ (by simp) hz
        have htm := bMul_ok_imp (bSub_ok_imp h1.1).1
        have hpm := bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp h1.2.1).1).2
        have hppm := bMul_ok_imp (bAdd_ok_imp (bSub_ok_imp h1.2.2).1).2
        exact ⟨htm.2, hpm.2, hppm.2⟩
  induction bTh generalizing rTh m t0 t1 p0 p1 pp0 pp1 acc racc with
  | nil =>
    cases hTh
    simpa [bChebDerivSum] using hacc
  | cons th rest ih =>
    match rTh, hTh with
    | rhd :: rtl, List.Forall₂.cons hth htl =>
      unfold bChebDerivSum at hok ⊢
      have hadd_ok : (bAdd acc (bMul th (bAdd (bAdd (bMul ba t1) (bMul bb p1)) (bMul bd pp1)))).ok = true :=
        hok_imp rest _ _ _ _ _ _ _ hok
      have ha_imp := bAdd_ok_imp hadd_ok
      have hm_th := bMul_ok_imp ha_imp.2
      have hc1 := bAdd_ok_imp hm_th.2
      have hc0 := bAdd_ok_imp hc1.1
      have hma := bMul_ok_imp hc0.1
      have hmb := bMul_ok_imp hc0.2
      have hmd := bMul_ok_imp hc1.2
      have ht1_c := ht1 hma.2
      have hp1_c := hp1 hmb.2
      have hpp1_c := hpp1 hmd.2
      have hterm := bMul_sound hth
        (bAdd_sound
          (bAdd_sound (bMul_sound (ha hma.1) ht1_c hc0.1) (bMul_sound (hb hmb.1) hp1_c hc0.2) hc1.1)
          (bMul_sound (hd hmd.1) hpp1_c hc1.2) hm_th.2)
        ha_imp.2
      have hacc' := bAdd_sound hacc hterm hadd_ok
      cases rest with
      | nil =>
        cases htl
        simpa [bChebDerivSum] using hacc'
      | cons hd2 tl2 =>
        match rtl, htl with
        | rhd2 :: rtl2, List.Forall₂.cons hhd2 htl2 =>
          have hnext := hok_next _ _ _ _ _ _ _ _ (by simp) hok
          have ht2_ok := hnext.1
          have hp2_ok := hnext.2.1
          have hpp2_ok := hnext.2.2
          have ht2_imp := bSub_ok_imp ht2_ok
          have hmt_imp := bMul_ok_imp ht2_imp.1
          have ht2 : (bSub (bMul b2x t1) t0).contains (chebT (m + 2) x) := by
            change (bSub (bMul b2x t1) t0).contains (2 * x * chebT (m + 1) x - chebT m x)
            exact bSub_sound (bMul_sound (hx hmt_imp.1) ht1_c ht2_imp.1) (ht0 ht2_imp.2) ht2_ok
          have hp2_imp := bSub_ok_imp hp2_ok
          have hpa := bAdd_ok_imp hp2_imp.1
          have hmp_imp := bMul_ok_imp hpa.2
          have hp2 : (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0).contains (chebTp (m + 2) x) := by
            change (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0).contains
              (2 * chebT (m + 1) x + 2 * x * chebTp (m + 1) x - chebTp m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound b2_sound ht1_c hpa.1) (bMul_sound (hx hmp_imp.1) hp1_c hpa.2) hp2_imp.1)
              (hp0 hp2_imp.2) hp2_ok
          have hpp2_imp := bSub_ok_imp hpp2_ok
          have hppa := bAdd_ok_imp hpp2_imp.1
          have hmpp_imp := bMul_ok_imp hppa.2
          have hpp2 : (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0).contains (chebTpp (m + 2) x) := by
            change (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0).contains
              (4 * chebTp (m + 1) x + 2 * x * chebTpp (m + 1) x - chebTpp m x)
            exact bSub_sound
              (bAdd_sound (bMul_sound b4_sound hp1_c hppa.1) (bMul_sound (hx hmpp_imp.1) hpp1_c hppa.2) hpp2_imp.1)
              (hpp0 hpp2_imp.2) hpp2_ok
          have ih' := ih (rhd2 :: rtl2) (List.Forall₂.cons hhd2 htl2) (m + 1) t1 (bSub (bMul b2x t1) t0)
            p1 (bSub (bAdd (bMul b2 t1) (bMul b2x p1)) p0)
            pp1 (bSub (bAdd (bMul b4 p1) (bMul b2x pp1)) pp0)
            (bAdd acc (bMul th (bAdd (bAdd (bMul ba t1) (bMul bb p1)) (bMul bd pp1))))
            (racc + rhd * (a * chebT (m + 1) x + b * chebTp (m + 1) x + d * chebTpp (m + 1) x))
            (fun _ => ht1_c) (fun _ => ht2) (fun _ => hp1_c) (fun _ => hp2)
            (fun _ => hpp1_c) (fun _ => hpp2) hacc' hok
          have hsum_eq :
              racc + rhd * (a * chebT (m + 1) x + b * chebTp (m + 1) x + d * chebTpp (m + 1) x) +
                (((List.range (hd2 :: tl2).length).map (· + (m + 2))).zip (rhd2 :: rtl2) |>.map
                  (fun p => p.2 * (a * chebT p.1 x + b * chebTp p.1 x + d * chebTpp p.1 x))).sum =
              racc + (((List.range (hd2 :: tl2).length.succ).map (· + (m + 1))).zip (rhd :: rhd2 :: rtl2) |>.map
                (fun p => p.2 * (a * chebT p.1 x + b * chebTp p.1 x + d * chebTpp p.1 x))).sum := by
            rw [range_shift_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
            ring
          simpa only [List.length_cons, Nat.succ_eq_add_one] using hsum_eq ▸ ih'

/-- Dyadic rational `p.1 / 2^p.2` as a `Ball48`. -/
def bOfDyadic (p : Nat × Nat) : Ball48 :=
  bOfRat (p.1 : Int) (2 ^ p.2)

theorem bOfDyadic_sound (p : Nat × Nat) (hok : (bOfDyadic p).ok = true) :
    (bOfDyadic p).contains (dyadicToReal p) := by
  have h := (bOfRat_sound (p.1 : Int) (2 ^ p.2) hok).2
  simpa [bOfDyadic, dyadicToReal] using h

/-- `c ^ (p1 - p0)` in `Ball48` for dyadic exponents `p1, p0 : Nat × Nat`. -/
def bPowDyadicDiff (bc : Ball48) (p1 p0 : Nat × Nat) : Ball48 :=
  let k := Nat.max p1.2 p0.2
  let m1 := p1.1 * (2 ^ (k - p1.2))
  let m0 := p0.1 * (2 ^ (k - p0.2))
  if m0 ≤ m1 then bPowDyadic bc (m1 - m0) k
  else bInv (bPowDyadic bc (m0 - m1) k)

private lemma bInv_ok_imp {a : Ball48} (h : (bInv a).ok = true) : a.ok = true := by
  cases ha : a.ok
  · simp [bInv, ha] at h
  · rfl

theorem bPowDyadicDiff_sound (p1 p0 : Nat × Nat) {bc : Ball48} {c : ℝ}
    (hbc : bc.contains c) (hc_nn : 0 ≤ c) (hok : (bPowDyadicDiff bc p1 p0).ok = true) :
    (bPowDyadicDiff bc p1 p0).contains (c ^ (dyadicToReal p1 - dyadicToReal p0)) := by
  unfold bPowDyadicDiff at hok ⊢
  dsimp only at hok ⊢
  set k := Nat.max p1.2 p0.2
  set m1 := p1.1 * (2 ^ (k - p1.2))
  set m0 := p0.1 * (2 ^ (k - p0.2))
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
  by_cases hle : m0 ≤ m1
  · simp only [hle, ↓reduceIte] at hok ⊢
    have hpow := bPowDyadic_sound (m1 - m0) k hbc hc_nn hok
    have hexp : ((m1 - m0 : Nat) : ℝ) / (2 : ℝ) ^ k = dyadicToReal p1 - dyadicToReal p0 := by
      rw [Nat.cast_sub hle, hdy1, hdy0]; ring
    rwa [hexp] at hpow
  · simp only [hle, ↓reduceIte] at hok ⊢
    have hlt : m1 < m0 := Nat.lt_of_not_le hle
    have hpow_ok : (bPowDyadic bc (m0 - m1) k).ok = true := bInv_ok_imp hok
    have hpow := bPowDyadic_sound (m0 - m1) k hbc hc_nn hpow_ok
    have ⟨_, hinv⟩ := bInv_sound hpow hok
    have hexp : -(((m0 - m1 : Nat) : ℝ) / (2 : ℝ) ^ k) = dyadicToReal p1 - dyadicToReal p0 := by
      rw [Nat.cast_sub hlt.le, hdy1, hdy0]; ring
    rwa [← Real.rpow_neg hc_nn, hexp] at hinv

private lemma s48_pos' : (0 : ℝ) < (S48 : ℝ) := by unfold S48; norm_num
private lemma s48_ne_zero' : (S48 : ℝ) ≠ 0 := ne_of_gt s48_pos'

private lemma bSqrtIter_ok_imp_u : ∀ (k : Nat) {a : Ball48}, (bSqrtIter k a).ok = true → a.ok = true
  | 0, _a, h => h
  | k + 1, _a, h => bSqrtNonneg_ok_imp (bSqrtIter_ok_imp_u k h)

private lemma bPowNat_ok_imp_u : ∀ (n : Nat) {a : Ball48}, n ≠ 0 → (bPowNat a n).ok = true → a.ok = true := by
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

/-- Exact-point upper endpoint `hi` of a nonnegative `Ball48` (`0 ≤ hi`). -/
def bUpperPoint (b : Ball48) : Ball48 :=
  if !(Bool.and b.ok (Nat.ble O48 (Nat.add b.mid b.rad))) then { mid := 0, rad := 0, ok := false }
  else { mid := Nat.add b.mid b.rad, rad := 0, ok := true }

lemma bUpperPoint_sound {b : Ball48} {x : ℝ}
    (hb : b.contains x) (_hx_nn : 0 ≤ x) (hok : (bUpperPoint b).ok = true) :
    ∃ hi : ℝ, x ≤ hi ∧ (bUpperPoint b).contains hi := by
  unfold bUpperPoint at hok ⊢
  split_ifs at hok ⊢ with hbad
  have h1 : Bool.and b.ok (Nat.ble O48 (Nat.add b.mid b.rad)) = true := by
    simpa [Bool.not_eq_true'] using hbad
  have h2 := (Bool.and_eq_true _ _).mp h1
  have hbS := (Ball48.contains_iff_scaled b x).mp hb
  refine ⟨(((b.mid + b.rad : Nat) : ℝ) - (O48 : ℝ)) / (S48 : ℝ), ?_, ?_⟩
  · rw [le_div_iff₀ s48_pos']
    push_cast; linarith [hbS.2.2]
  · rw [Ball48.contains_iff_scaled]
    refine ⟨rfl, ?_, ?_⟩ <;>
      · dsimp only
        rw [div_mul_cancel₀ _ s48_ne_zero']
        rw [show Nat.add b.mid b.rad = b.mid + b.rad from rfl]
        push_cast; linarith

/-- Monotone nonnegative `[0, cHi]` enclosure of `c ^ (p1 - p0)` for `p1 ≥ p0`.
    Avoids centered-ball subtraction blowup on `[0, cHi]` and handles tiny `cHi`
    (e.g. `2^-48`, `2^-60`) safely via `bUpperPoint`. -/
def bPowDyadicDiffZero (cHi : ℚ) (p1 p0 : Nat × Nat) : Ball48 :=
  let k := Nat.max p1.2 p0.2
  let m1 := p1.1 * (2 ^ (k - p1.2))
  let m0 := p0.1 * (2 ^ (k - p0.2))
  if m1 == m0 then b1
  else if m0 < m1 then
    bPowZeroHi (bPowDyadic (bUpperPoint (bOfRat cHi.num cHi.den)) (m1 - m0) k)
  else
    { mid := 0, rad := 0, ok := false }

theorem bPowDyadicDiffZero_sound (cHi : ℚ) (p1 p0 : Nat × Nat) {c : ℝ}
    (hc_nn : 0 ≤ c) (hc_le : c ≤ (cHi : ℝ))
    (hok : (bPowDyadicDiffZero cHi p1 p0).ok = true) :
    (bPowDyadicDiffZero cHi p1 p0).contains (c ^ (dyadicToReal p1 - dyadicToReal p0)) := by
  unfold bPowDyadicDiffZero at hok ⊢
  dsimp only at hok ⊢
  set k := Nat.max p1.2 p0.2
  set m1 := p1.1 * (2 ^ (k - p1.2))
  set m0 := p0.1 * (2 ^ (k - p0.2))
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
    by_cases hlt : m0 < m1
    · simp only [hlt, ↓reduceIte] at hok ⊢
      have h0Hi : 0 ≤ (cHi : ℝ) := le_trans hc_nn hc_le
      have hpow_ok : (bPowDyadic (bUpperPoint (bOfRat cHi.num cHi.den)) (m1 - m0) k).ok = true := by
        unfold bPowZeroHi at hok
        split_ifs at hok with hbad
        set p := bPowDyadic (bUpperPoint (bOfRat cHi.num cHi.den)) (m1 - m0) k
        have h1 : Bool.and p.ok (Nat.ble O48 (Nat.add p.mid p.rad)) = true := by
          simpa [Bool.not_eq_true'] using hbad
        exact ((Bool.and_eq_true _ _).mp h1).1
      have hup_ok : (bUpperPoint (bOfRat cHi.num cHi.den)).ok = true := by
        unfold bPowDyadic at hpow_ok
        exact bSqrtIter_ok_imp_u k (bPowNat_ok_imp_u (m1 - m0) (by omega) hpow_ok)
      have hb_ok : (bOfRat cHi.num cHi.den).ok = true := by
        unfold bUpperPoint at hup_ok
        split_ifs at hup_ok with hbad
        set r := bOfRat cHi.num cHi.den
        have h1 : Bool.and r.ok (Nat.ble O48 (Nat.add r.mid r.rad)) = true := by
          simpa [Bool.not_eq_true'] using hbad
        exact ((Bool.and_eq_true _ _).mp h1).1
      have hrat := (bOfRat_sound cHi.num cHi.den hb_ok).2
      rw [← Rat.cast_def] at hrat
      obtain ⟨hi, hhi_ge, hup_c⟩ := bUpperPoint_sound hrat h0Hi hup_ok
      have hhi_nn : 0 ≤ hi := le_trans h0Hi hhi_ge
      have hpow := bPowDyadic_sound (m1 - m0) k hup_c hhi_nn hpow_ok
      have hexp : ((m1 - m0 : Nat) : ℝ) / (2 : ℝ) ^ k = dyadicToReal p1 - dyadicToReal p0 := by
        rw [Nat.cast_sub hlt.le, hdy1, hdy0]; ring
      rw [hexp] at hpow
      have hexp_nn : 0 ≤ dyadicToReal p1 - dyadicToReal p0 := by
        rw [← hexp]; positivity
      exact bPowZeroHi_sound hpow (Real.rpow_nonneg hc_nn _)
        (Real.rpow_le_rpow hc_nn (le_trans hc_le hhi_ge) hexp_nn) hok
    · simp only [hlt, ↓reduceIte] at hok
      exact absurd hok (by decide)

/-- Interval-aware `c ^ (p1 - p0)` enclosure: uses `bPowDyadicDiffZero` when `cBox.loN == 0`
    and `p1 ≥ p0`, and `bPowDyadicDiff bc p1 p0` otherwise. -/
def bPowDyadicDiffIv (cBox : RatInterval) (bc : Ball48) (p1 p0 : Nat × Nat) : Ball48 :=
  if cBox.loN == 0 then bPowDyadicDiffZero ((cBox.hiN : ℚ) / (cBox.hiD : ℚ)) p1 p0
  else bPowDyadicDiff bc p1 p0

theorem bPowDyadicDiffIv_sound (cBox : RatInterval) (p1 p0 : Nat × Nat) {bc : Ball48} {c : ℝ}
    (hc_mem : cBox.mem c) (hbc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bPowDyadicDiffIv cBox bc p1 p0).ok = true) :
    (bPowDyadicDiffIv cBox bc p1 p0).contains (c ^ (dyadicToReal p1 - dyadicToReal p0)) := by
  unfold bPowDyadicDiffIv at hok ⊢
  by_cases hz : cBox.loN = 0
  · have hbeq : (cBox.loN == 0) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte] at hok ⊢
    have hc_le : c ≤ (((cBox.hiN : ℚ) / (cBox.hiD : ℚ) : ℚ) : ℝ) := by
      unfold RatInterval.mem at hc_mem
      push_cast; exact hc_mem.2
    exact bPowDyadicDiffZero_sound ((cBox.hiN : ℚ) / (cBox.hiD : ℚ)) p1 p0 hc_nn hc_le hok
  · have hbeq : (cBox.loN == 0) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact bPowDyadicDiff_sound p1 p0 hbc hc_nn hok

private lemma bListSum_foldl_ok_imp' : ∀ (l : List Ball48) (z : Ball48),
    (l.foldl bAdd z).ok = true → z.ok = true
  | [], _z, h => h
  | hd :: tl, z, h => (bAdd_ok_imp (bListSum_foldl_ok_imp' tl (bAdd z hd) h)).1

private lemma bListSum_foldl_ok_forall : ∀ (l : List Ball48) (z : Ball48),
    (l.foldl bAdd z).ok = true → ∀ x ∈ l, x.ok = true
  | [], _z, _ => fun _ hx => by simp at hx
  | hd :: tl, z, h => fun x hx => by
    simp only [List.foldl_cons] at h
    rcases List.mem_cons.mp hx with hxeq | htl
    · rw [hxeq]
      exact (bAdd_ok_imp (bListSum_foldl_ok_imp' tl (bAdd z hd) h)).2
    · exact bListSum_foldl_ok_forall tl (bAdd z hd) h x htl

private lemma bListSum_ok_forall {xs : List Ball48} (h : (bListSum xs).ok = true) :
    ∀ x ∈ xs, x.ok = true :=
  bListSum_foldl_ok_forall xs b0 h

private lemma bZipSum_sound (powers : List (Nat × Nat)) (bTh : List Ball48) (rTh : List ℝ)
    (hTh : List.Forall₂ Ball48.contains bTh rTh)
    (f : (Nat × Nat) → Ball48) (g : ℚ → ℝ)
    (hf : ∀ p ∈ powers, (f p).ok = true → (f p).contains (g (dyadicToRat p)))
    (hok : (bListSum ((powers.zip bTh).map (fun pt => bMul pt.2 (f pt.1)))).ok = true) :
    (bListSum ((powers.zip bTh).map (fun pt => bMul pt.2 (f pt.1)))).contains
      (((powers.map dyadicToRat).zip rTh).map (fun pt => pt.2 * g pt.1)).sum := by
  have hall_ok := bListSum_ok_forall hok
  have hfa_aux : ∀ (l : List (Nat × Nat)) (bL : List Ball48) (rL : List ℝ),
      List.Forall₂ Ball48.contains bL rL →
      (∀ p ∈ l, (f p).ok = true → (f p).contains (g (dyadicToRat p))) →
      (∀ x ∈ (l.zip bL).map (fun pt => bMul pt.2 (f pt.1)), x.ok = true) →
      List.Forall₂ Ball48.contains
        ((l.zip bL).map (fun pt => bMul pt.2 (f pt.1)))
        (((l.map dyadicToRat).zip rL).map (fun pt => pt.2 * g pt.1)) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _; simp
    | cons p ps ih =>
      intro bL rL hL hfl hall
      match bL, rL, hL with
      | [], [], List.Forall₂.nil => simp
      | bhd :: btl, rhd :: rtl, List.Forall₂.cons hbh hbt =>
        simp only [List.map_cons, List.zip_cons_cons, List.forall₂_cons]
        have hmul_ok : (bMul bhd (f p)).ok = true := hall _ (by simp)
        have hm_imp := bMul_ok_imp hmul_ok
        have hf_p := hfl p (by simp) hm_imp.2
        refine ⟨bMul_sound hbh hf_p hmul_ok, ih btl rtl hbt ?_ ?_⟩
        · intro q hq hqok; exact hfl q (by simp [hq]) hqok
        · intro x hx; exact hall x (by simp [hx])
  exact bListSum_sound (hfa_aux powers bTh rTh hTh hf hall_ok) hok

/-- `Ball48` enclosure of `evalUT2`. -/
def bEvalUT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bH : Ball48) : Ball48 :=
  let pwSum := bListSum ((powers.zip bTh).map fun pt =>
    bMul pt.2 (bSub (bPowDyadic b1_2 pt.1.1 pt.1.2) b1_2))
  let chTh := (bTh.drop powers.length).take mMax
  let chSum := bChebWeightedSum b0 b1_4 chTh b1 b0 b0
  bSub (bMul b4 (bSub bH b1_2)) (bMul b4 (bAdd pwSum chSum))

private lemma bEvalUT2_core_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {c0 c1 c4 c1_2 c1_4 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc4 : c4.contains 4)
    (hc1_2 : c1_2.contains (1 / 2)) (hc1_4 : c1_4.contains (1 / 4))
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    {pwSum chSum res : Ball48}
    (hpw_eq : pwSum = bListSum ((powers.zip bTh).map fun pt =>
      bMul pt.2 (bSub (bPowDyadic c1_2 pt.1.1 pt.1.2) c1_2)))
    (hch_eq' : chSum = bChebWeightedSum c0 c1_4 ((bTh.drop powers.length).take mMax) c1 c0 c0)
    (hres_eq : res = bSub (bMul c4 (bSub bH c1_2)) (bMul c4 (bAdd pwSum chSum)))
    (hok : res.ok = true) :
    res.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal) := by
  subst hres_eq hpw_eq hch_eq'
  have hs := bSub_ok_imp hok
  have hmL := bMul_ok_imp hs.1
  have hmR := bMul_ok_imp hs.2
  have ha := bAdd_ok_imp hmR.2
  have h1 := bSub_sound hh hc1_2 hmL.2
  have hL := bMul_sound hc4 h1 hs.1
  have hpw := bZipSum_sound powers bTh rTh hTh
    (fun p => bSub (bPowDyadic c1_2 p.1 p.2) c1_2) phiHalfPower
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hp := bPowDyadic_sound p.1 p.2 hc1_2 (by norm_num) hs'.1
      have hres := bSub_sound hp hc1_2 hpok
      simpa [phiHalfPower, dyadicToRat_cast, dyadicToReal] using hres)
    ha.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) :=
    forall₂_take mMax (forall₂_drop powers.length hTh)
  have hch := bChebWeightedSum_sound
    (fun _ => by rw [mul_zero]; exact hc0)
    (fun _ => hc1_4)
    ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) hch_fa
    0 c1 c0 c0 0
    (fun _ => by simpa [chebT] using hc1)
    (fun _ => by simpa [chebT] using hc0)
    hc0 ha.2
  have hch_eq :
      0 + (((List.range ((bTh.drop powers.length).take mMax).length).map (· + 1)).zip
        ((rTh.drop powers.length).take mMax) |>.map
        (fun p => p.2 * ((1 / 4 : ℝ) * chebT p.1 0))).sum =
      ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
        (fun p => p.2 * phiHalfCheb p.1)).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take mMax 1]
    simp [phiHalfCheb]
  rw [hch_eq] at hch
  have hR := bMul_sound hc4 (bAdd_sound hpw hch hmR.2) hs.2
  have hres := bSub_sound hL hR hok
  unfold evalUT2
  convert hres using 1

theorem bEvalUT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    (hok : (bEvalUT2 powers mMax bTh bH).ok = true) :
    (bEvalUT2 powers mMax bTh bH).contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal) :=
  bEvalUT2_core_sound powers mMax b0_sound b1_sound b4_sound b1_2_sound b1_4_sound hTh hh
    rfl rfl rfl hok

/-- `Ball48` enclosure of `evalU` given `bt2` enclosing `evalUT2`. -/
def bEvalUOfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bt2 bc : Ball48) : Ball48 :=
  let bc1m := bSub b1 bc
  let bcc := bMul bc bc1m
  let pwSum := bListSum ((powers.zip bTh).map fun pt =>
    bMul pt.2 (bSub (bPowDyadic bc pt.1.1 pt.1.2) bc))
  let chTh := (bTh.drop powers.length).take mMax
  let bx := bSub b1 (bMul b2 bc)
  let b2x := bMul b2 bx
  let chSum := bChebWeightedSum b2x bcc chTh b1 bx b0
  bAdd (bAdd bc (bMul bt2 bcc)) (bAdd pwSum chSum)

/-- `Ball48` enclosure of `evalU`. -/
def bEvalU (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bH bc : Ball48) : Ball48 :=
  bEvalUOfT2 powers mMax bTh (bEvalUT2 powers mMax bTh bH) bc

theorem bEvalUOfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalUOfT2 powers mMax bTh bt2 bc).ok = true) :
    (bEvalUOfT2 powers mMax bTh bt2 bc).contains
      (evalU (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalUOfT2 at hok ⊢
  dsimp only at hok ⊢
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have hmT2 := bMul_ok_imp haL.2
  have haR := bAdd_ok_imp ha.2
  have hcc_ok : (bMul bc (bSub b1 bc)).ok = true := hmT2.2
  have h1m_ok : (bSub b1 bc).ok = true := (bMul_ok_imp hcc_ok).2
  have h1mc : (bSub b1 bc).contains (1 - c) := bSub_sound b1_sound hc h1m_ok
  have hcc : (bMul bc (bSub b1 bc)).contains (c * (1 - c)) := bMul_sound hc h1mc hcc_ok
  have hL := bAdd_sound hc (bMul_sound ht2 hcc haL.2) ha.1
  have hpw := bZipSum_sound powers bTh rTh hTh
    (fun p => bSub (bPowDyadic bc p.1 p.2) bc) (fun q => phiBasisPower q c)
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hp := bPowDyadic_sound p.1 p.2 hc hc_nn hs'.1
      have hres := bSub_sound hp hc hpok
      simpa [phiBasisPower, dyadicToRat_cast, dyadicToReal] using hres)
    haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) :=
    forall₂_take mMax (forall₂_drop powers.length hTh)
  have hbx : (bSub b1 (bMul b2 bc)).ok = true → (bSub b1 (bMul b2 bc)).contains (1 - 2 * c) := by
    intro hbx_ok
    exact bSub_sound b1_sound (bMul_sound b2_sound hc (bSub_ok_imp hbx_ok).2) hbx_ok
  have hb2x : (bMul b2 (bSub b1 (bMul b2 bc))).ok = true →
      (bMul b2 (bSub b1 (bMul b2 bc))).contains (2 * (1 - 2 * c)) := by
    intro hb2x_ok
    exact bMul_sound b2_sound (hbx (bMul_ok_imp hb2x_ok).2) hb2x_ok
  have hch := bChebWeightedSum_sound hb2x (fun _ => hcc)
    ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) hch_fa
    0 b1 (bSub b1 (bMul b2 bc)) b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun hbx_ok => by simpa [chebT] using hbx hbx_ok)
    b0_sound haR.2
  have hch_eq :
      0 + (((List.range ((bTh.drop powers.length).take mMax).length).map (· + 1)).zip
        ((rTh.drop powers.length).take mMax) |>.map
        (fun p => p.2 * ((c * (1 - c)) * chebT p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
        (fun p => p.2 * phiBasisCheb p.1 c)).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take mMax 1]
    simp [phiBasisCheb, mul_comm, mul_left_comm, mul_assoc]
  rw [hch_eq] at hch
  have hres := bAdd_sound hL (bAdd_sound hpw hch ha.2) hok
  have heq : evalU (powers.map dyadicToRat) mMax rTh hVal c =
      c + evalUT2 (powers.map dyadicToRat) mMax rTh hVal * (c * (1 - c)) +
      ((((powers.map dyadicToRat).zip rTh).map (fun p => p.2 * phiBasisPower p.1 c)).sum +
       ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
         (fun p => p.2 * phiBasisCheb p.1 c)).sum) := by
    rw [evalU_eq_evalUT2]; ring
  rw [heq]
  exact hres

theorem bEvalU_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU powers mMax bTh bH bc).ok = true) :
    (bEvalU powers mMax bTh bH bc).contains
      (evalU (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalU at hok ⊢
  have ht2_ok : (bEvalUT2 powers mMax bTh bH).ok = true := by
    unfold bEvalUOfT2 at hok
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hok).1).2).1
  exact bEvalUOfT2_sound powers mMax hTh (bEvalUT2_sound powers mMax hTh hh ht2_ok) hc hc_nn hok

/-- `Ball48` enclosure of `evalU'` given `bt2` enclosing `evalUT2`. -/
def bEvalU'OfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bt2 bc : Ball48) : Ball48 :=
  let bc1m := bSub b1 bc
  let bcc := bMul bc bc1m
  let b1m2c := bSub b1 (bMul b2 bc)
  let b2x := bMul b2 b1m2c
  let pwSum := bListSum ((powers.zip bTh).map fun pt =>
    bMul pt.2 (bSub (bMul (bOfDyadic pt.1) (bPowDyadicDiff bc pt.1 (1, 0))) b1))
  let chTh := (bTh.drop powers.length).take mMax
  let chSum := bChebDerivSum b2x b1m2c (bNeg (bMul b2 bcc)) b0 chTh b1 b1m2c b0 b1 b0 b0 b0
  bAdd (bAdd b1 (bMul bt2 b1m2c)) (bAdd pwSum chSum)

/-- `Ball48` enclosure of `evalU'`. -/
def bEvalU' (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bH bc : Ball48) : Ball48 :=
  bEvalU'OfT2 powers mMax bTh (bEvalUT2 powers mMax bTh bH) bc

private lemma bEvalU'OfT2_core_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {c0 c1 c2 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {pwSum chSum res : Ball48}
    (hpw_eq : pwSum = bListSum ((powers.zip bTh).map fun pt =>
      bMul pt.2 (bSub (bMul (bOfDyadic pt.1) (bPowDyadicDiff bc pt.1 (1, 0))) c1)))
    (hch_eq' : chSum = bChebDerivSum (bMul c2 (bSub c1 (bMul c2 bc))) (bSub c1 (bMul c2 bc))
      (bNeg (bMul c2 (bMul bc (bSub c1 bc)))) c0 ((bTh.drop powers.length).take mMax)
      c1 (bSub c1 (bMul c2 bc)) c0 c1 c0 c0 c0)
    (hres_eq : res = bAdd (bAdd c1 (bMul bt2 (bSub c1 (bMul c2 bc)))) (bAdd pwSum chSum))
    (hok : res.ok = true) :
    res.contains (evalU' (powers.map dyadicToRat) mMax rTh hVal c) := by
  subst hres_eq hpw_eq hch_eq'
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have hmT2 := bMul_ok_imp haL.2
  have haR := bAdd_ok_imp ha.2
  have h1m2c_ok : (bSub c1 (bMul c2 bc)).ok = true := hmT2.2
  have h1m2c : (bSub c1 (bMul c2 bc)).contains (1 - 2 * c) :=
    bSub_sound hc1 (bMul_sound hc2 hc (bSub_ok_imp h1m2c_ok).2) h1m2c_ok
  have hL := bAdd_sound hc1 (bMul_sound ht2 h1m2c haL.2) ha.1
  have hpw := bZipSum_sound powers bTh rTh hTh
    (fun p => bSub (bMul (bOfDyadic p) (bPowDyadicDiff bc p (1, 0))) c1)
    (fun q => (q : ℝ) * c ^ ((q : ℝ) - 1) - 1)
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hm' := bMul_ok_imp hs'.1
      have hq := bOfDyadic_sound p hm'.1
      have hp := bPowDyadicDiff_sound p (1, 0) hc hc_nn hm'.2
      have hres := bSub_sound (bMul_sound hq hp hs'.1) hc1 hpok
      have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
      simpa [dyadicToRat_cast, hdy1] using hres)
    haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) :=
    forall₂_take mMax (forall₂_drop powers.length hTh)
  have hbb : (bNeg (bMul c2 (bMul bc (bSub c1 bc)))).ok = true →
      (bNeg (bMul c2 (bMul bc (bSub c1 bc)))).contains (-(2 * (c * (1 - c)))) := by
    intro hok_b
    have hm1 := bNeg_ok_imp hok_b
    have hm2 := bMul_ok_imp hm1
    have hm3 := bMul_ok_imp hm2.2
    have h1m := bSub_sound hc1 hc hm3.2
    exact bNeg_sound (bMul_sound hc2 (bMul_sound hc h1m hm2.2) hm1) hok_b
  have hch := bChebDerivSum_sound
    (fun h2x_ok => bMul_sound hc2 h1m2c h2x_ok)
    (fun _ => h1m2c)
    hbb
    (fun _ => hc0)
    ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) hch_fa
    0 c1 (bSub c1 (bMul c2 bc)) c0 c1 c0 c0 c0 0
    (fun _ => by simpa [chebT] using hc1)
    (fun _ => by simpa [chebT] using h1m2c)
    (fun _ => by simpa [chebTp] using hc0)
    (fun _ => by simpa [chebTp] using hc1)
    (fun _ => by simpa [chebTpp] using hc0)
    (fun _ => by simpa [chebTpp] using hc0)
    hc0 haR.2
  have hch_eq :
      0 + (((List.range ((bTh.drop powers.length).take mMax).length).map (· + 1)).zip
        ((rTh.drop powers.length).take mMax) |>.map
        (fun p => p.2 * ((1 - 2 * c) * chebT p.1 (1 - 2 * c) +
          -(2 * (c * (1 - c))) * chebTp p.1 (1 - 2 * c) +
          0 * chebTpp p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
        (fun p => p.2 * ((1 - 2 * c) * chebT p.1 (1 - 2 * c) -
          2 * (c * (1 - c)) * chebTp p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take mMax 1]
    simp only [zero_add, zero_mul, add_zero]
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [hch_eq] at hch
  have hres := bAdd_sound hL (bAdd_sound hpw hch ha.2) hok
  unfold evalU'
  convert hres using 1
  ring

theorem bEvalU'OfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU'OfT2 powers mMax bTh bt2 bc).ok = true) :
    (bEvalU'OfT2 powers mMax bTh bt2 bc).contains
      (evalU' (powers.map dyadicToRat) mMax rTh hVal c) :=
  bEvalU'OfT2_core_sound powers mMax b0_sound b1_sound b2_sound hTh ht2 hc hc_nn
    rfl rfl rfl hok

theorem bEvalU'_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU' powers mMax bTh bH bc).ok = true) :
    (bEvalU' powers mMax bTh bH bc).contains
      (evalU' (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalU' at hok ⊢
  have ht2_ok : (bEvalUT2 powers mMax bTh bH).ok = true := by
    unfold bEvalU'OfT2 at hok
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hok).1).2).1
  exact bEvalU'OfT2_sound powers mMax hTh (bEvalUT2_sound powers mMax hTh hh ht2_ok) hc hc_nn hok

/-- `Ball48` enclosure of `evalU''` given `bt2` enclosing `evalUT2`. -/
def bEvalU''OfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bt2 bc : Ball48) : Ball48 :=
  let bc1m := bSub b1 bc
  let bcc := bMul bc bc1m
  let b1m2c := bSub b1 (bMul b2 bc)
  let b2x := bMul b2 b1m2c
  let pwSum := bListSum ((powers.zip bTh).map fun pt =>
    let bq := bOfDyadic pt.1
    bMul pt.2 (bMul (bMul bq (bSub bq b1)) (bPowDyadicDiff bc pt.1 (2, 0))))
  let chTh := (bTh.drop powers.length).take mMax
  let chSum := bChebDerivSum b2x (bNeg b2) (bNeg (bMul b4 b1m2c)) (bMul b4 bcc)
    chTh b1 b1m2c b0 b1 b0 b0 b0
  bAdd (bAdd (bMul (bNeg b2) bt2) pwSum) chSum

/-- `Ball48` enclosure of `evalU''`. -/
def bEvalU'' (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bH bc : Ball48) : Ball48 :=
  bEvalU''OfT2 powers mMax bTh (bEvalUT2 powers mMax bTh bH) bc

private lemma bEvalU''OfT2_core_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {c0 c1 c2 c4 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2) (hc4 : c4.contains 4)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {pwSum chSum res : Ball48}
    (hpw_eq : pwSum = bListSum ((powers.zip bTh).map fun pt =>
      let bq := bOfDyadic pt.1
      bMul pt.2 (bMul (bMul bq (bSub bq c1)) (bPowDyadicDiff bc pt.1 (2, 0)))))
    (hch_eq' : chSum = bChebDerivSum (bMul c2 (bSub c1 (bMul c2 bc))) (bNeg c2)
      (bNeg (bMul c4 (bSub c1 (bMul c2 bc)))) (bMul c4 (bMul bc (bSub c1 bc)))
      ((bTh.drop powers.length).take mMax) c1 (bSub c1 (bMul c2 bc)) c0 c1 c0 c0 c0)
    (hres_eq : res = bAdd (bAdd (bMul (bNeg c2) bt2) pwSum) chSum)
    (hok : res.ok = true) :
    res.contains (evalU'' (powers.map dyadicToRat) mMax rTh hVal c) := by
  subst hres_eq hpw_eq hch_eq'
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have hmT2 := bMul_ok_imp haL.1
  have hn2 : (bNeg c2).contains (-2 : ℝ) := bNeg_sound hc2 hmT2.1
  have hT2 := bMul_sound hn2 ht2 haL.1
  have hpw := bZipSum_sound powers bTh rTh hTh
    (fun p => bMul (bMul (bOfDyadic p) (bSub (bOfDyadic p) c1)) (bPowDyadicDiff bc p (2, 0)))
    (fun q => (q : ℝ) * ((q : ℝ) - 1) * c ^ ((q : ℝ) - 2))
    (fun p _ hpok => by
      have hm := bMul_ok_imp hpok
      have hm1 := bMul_ok_imp hm.1
      have hs1 := bSub_ok_imp hm1.2
      have hq := bOfDyadic_sound p hm1.1
      have hq1 := bSub_sound (bOfDyadic_sound p hs1.1) hc1 hm1.2
      have hp := bPowDyadicDiff_sound p (2, 0) hc hc_nn hm.2
      have hres := bMul_sound (bMul_sound hq hq1 hm.1) hp hpok
      have hdy2 : dyadicToReal (2, 0) = (2 : ℝ) := by unfold dyadicToReal; norm_num
      simpa [dyadicToRat_cast, hdy2] using hres)
    haL.2
  have hch_fa : List.Forall₂ Ball48.contains
      ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) :=
    forall₂_take mMax (forall₂_drop powers.length hTh)
  have h1m2c : (bSub c1 (bMul c2 bc)).ok = true →
      (bSub c1 (bMul c2 bc)).contains (1 - 2 * c) := by
    intro hok_x
    exact bSub_sound hc1 (bMul_sound hc2 hc (bSub_ok_imp hok_x).2) hok_x
  have hb2x : (bMul c2 (bSub c1 (bMul c2 bc))).ok = true →
      (bMul c2 (bSub c1 (bMul c2 bc))).contains (2 * (1 - 2 * c)) := by
    intro hok_2x
    exact bMul_sound hc2 (h1m2c (bMul_ok_imp hok_2x).2) hok_2x
  have hbb : (bNeg (bMul c4 (bSub c1 (bMul c2 bc)))).ok = true →
      (bNeg (bMul c4 (bSub c1 (bMul c2 bc)))).contains (-(4 * (1 - 2 * c))) := by
    intro hok_b
    have hn := bNeg_ok_imp hok_b
    have hm := bMul_ok_imp hn
    exact bNeg_sound (bMul_sound hc4 (h1m2c hm.2) hn) hok_b
  have hbd : (bMul c4 (bMul bc (bSub c1 bc))).ok = true →
      (bMul c4 (bMul bc (bSub c1 bc))).contains (4 * (c * (1 - c))) := by
    intro hok_d
    have hm := bMul_ok_imp hok_d
    have hm1 := bMul_ok_imp hm.2
    exact bMul_sound hc4 (bMul_sound hc (bSub_sound hc1 hc hm1.2) hm.2) hok_d
  have hch := bChebDerivSum_sound hb2x
    (fun hok_a => bNeg_sound hc2 hok_a)
    hbb hbd
    ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) hch_fa
    0 c1 (bSub c1 (bMul c2 bc)) c0 c1 c0 c0 c0 0
    (fun _ => by simpa [chebT] using hc1)
    (fun hok_t1 => by simpa [chebT] using h1m2c hok_t1)
    (fun _ => by simpa [chebTp] using hc0)
    (fun _ => by simpa [chebTp] using hc1)
    (fun _ => by simpa [chebTpp] using hc0)
    (fun _ => by simpa [chebTpp] using hc0)
    hc0 ha.2
  have hch_eq :
      0 + (((List.range ((bTh.drop powers.length).take mMax).length).map (· + 1)).zip
        ((rTh.drop powers.length).take mMax) |>.map
        (fun p => p.2 * ((-2 : ℝ) * chebT p.1 (1 - 2 * c) +
          -(4 * (1 - 2 * c)) * chebTp p.1 (1 - 2 * c) +
          (4 * (c * (1 - c))) * chebTpp p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
        (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) -
          4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
          4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take mMax 1]
    simp only [zero_add]
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [hch_eq] at hch
  have hres := bAdd_sound (bAdd_sound hT2 hpw ha.1) hch hok
  unfold evalU''
  convert hres using 1

theorem bEvalU''OfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU''OfT2 powers mMax bTh bt2 bc).ok = true) :
    (bEvalU''OfT2 powers mMax bTh bt2 bc).contains
      (evalU'' (powers.map dyadicToRat) mMax rTh hVal c) :=
  bEvalU''OfT2_core_sound powers mMax b0_sound b1_sound b2_sound b4_sound hTh ht2 hc hc_nn
    rfl rfl rfl hok

theorem bEvalU''_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU'' powers mMax bTh bH bc).ok = true) :
    (bEvalU'' powers mMax bTh bH bc).contains
      (evalU'' (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalU'' at hok ⊢
  have ht2_ok : (bEvalUT2 powers mMax bTh bH).ok = true := by
    unfold bEvalU''OfT2 at hok
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hok).1).1).2
  exact bEvalU''OfT2_sound powers mMax hTh (bEvalUT2_sound powers mMax hTh hh ht2_ok) hc hc_nn hok

/-! #### Centered-Form (Mean-Value) Evaluators, `bPDivC`, and Factored Bin-0 `evalU''` -/

private lemma mvt_interval_bound {f f' : ℝ → ℝ} {bF0 bFp bΔ : Ball48} {cLo cHi c0 c : ℝ}
    (hf0 : bF0.contains (f c0))
    (hfp : ∀ ξ, cLo ≤ ξ → ξ ≤ cHi → bFp.contains (f' ξ))
    (hΔ : bΔ.contains (c - c0))
    (hc0 : cLo ≤ c0 ∧ c0 ≤ cHi) (hc : cLo ≤ c ∧ c ≤ cHi)
    (hd : ∀ ξ, cLo ≤ ξ → ξ ≤ cHi → HasDerivAt f (f' ξ) ξ)
    (hok : (bAdd bF0 (bMul bFp bΔ)).ok = true) :
    (bAdd bF0 (bMul bFp bΔ)).contains (f c) := by
  have hm_ok := (bAdd_ok_imp hok).2
  rcases lt_trichotomy c0 c with hlt | heq | hgt
  · have hcont : ContinuousOn f (Set.Icc c0 c) := fun y hy =>
      (hd y (le_trans hc0.1 hy.1) (le_trans hy.2 hc.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo c0 c, HasDerivAt f (f' y) y := fun y hy =>
      hd y (le_trans hc0.1 hy.1.le) (le_trans hy.2.le hc.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hval : f c = f c0 + f' ξ * (c - c0) := by
      have hne : c - c0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hslope, div_mul_cancel₀ _ hne]; ring
    rw [hval]
    exact bAdd_sound hf0 (bMul_sound (hfp ξ (le_trans hc0.1 hξ.1.le) (le_trans hξ.2.le hc.2)) hΔ hm_ok) hok
  · subst heq
    have hval : f c0 = f c0 + f' c0 * (c0 - c0) := by ring
    rw [hval]
    exact bAdd_sound hf0 (bMul_sound (hfp c0 hc0.1 hc0.2) hΔ hm_ok) hok
  · have hcont : ContinuousOn f (Set.Icc c c0) := fun y hy =>
      (hd y (le_trans hc.1 hy.1) (le_trans hy.2 hc0.2)).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo c c0, HasDerivAt f (f' y) y := fun y hy =>
      hd y (le_trans hc.1 hy.1.le) (le_trans hy.2.le hc0.2)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hderiv
    have hval : f c = f c0 + f' ξ * (c - c0) := by
      have hne : c0 - c ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have hmul : f' ξ * (c0 - c) = f c0 - f c := by
        rw [hslope, div_mul_cancel₀ _ hne]
      linarith
    rw [hval]
    exact bAdd_sound hf0 (bMul_sound (hfp ξ (le_trans hc.1 hξ.1.le) (le_trans hξ.2.le hc0.2)) hΔ hm_ok) hok

/-- Centered-form (mean-value) `Ball48` enclosure of `evalU` given `bt2`. -/
def bEvalUMVTOfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48)
    (bt2 bcMid bΔc bc : Ball48) : Ball48 :=
  bAdd (bEvalUOfT2 powers mMax bTh bt2 bcMid)
    (bMul (bEvalU'OfT2 powers mMax bTh bt2 bc) bΔc)

/-- Centered-form (mean-value) `Ball48` enclosure of `evalU`. -/
def bEvalUMVT (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48)
    (bH bcMid bΔc bc : Ball48) : Ball48 :=
  bEvalUMVTOfT2 powers mMax bTh (bEvalUT2 powers mMax bTh bH) bcMid bΔc bc

theorem bEvalUMVTOfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal cLo cHi cMid c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bcMid bΔc bc : Ball48}
    (hcMid_b : bcMid.contains cMid) (hcLo_b : bc.contains cLo) (hcHi_b : bc.contains cHi)
    (hΔ : bΔc.contains (c - cMid))
    (hcLo_pos : 0 < cLo) (hcMid : cLo ≤ cMid ∧ cMid ≤ cHi) (hc : cLo ≤ c ∧ c ≤ cHi)
    (hok : (bEvalUMVTOfT2 powers mMax bTh bt2 bcMid bΔc bc).ok = true) :
    (bEvalUMVTOfT2 powers mMax bTh bt2 bcMid bΔc bc).contains
      (evalU (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalUMVTOfT2 at hok ⊢
  have ha := bAdd_ok_imp hok
  have hm := bMul_ok_imp ha.2
  have hf0 := bEvalUOfT2_sound powers mMax hTh ht2 hcMid_b (le_trans hcLo_pos.le hcMid.1) ha.1
  have hfp : ∀ ξ, cLo ≤ ξ → ξ ≤ cHi →
      (bEvalU'OfT2 powers mMax bTh bt2 bc).contains
        (evalU' (powers.map dyadicToRat) mMax rTh hVal ξ) := fun ξ h1 h2 =>
    bEvalU'OfT2_sound powers mMax hTh ht2 (Ball48.contains_of_between hcLo_b hcHi_b h1 h2)
      (le_trans hcLo_pos.le h1) hm.1
  exact mvt_interval_bound hf0 hfp hΔ hcMid hc
    (fun ξ h1 _ => hasDerivAt_evalU _ _ _ _ (lt_of_lt_of_le hcLo_pos h1)) hok

theorem bEvalUMVT_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal cLo cHi cMid c : ℝ} (hh : bH.contains hVal)
    {bcMid bΔc bc : Ball48}
    (hcMid_b : bcMid.contains cMid) (hcLo_b : bc.contains cLo) (hcHi_b : bc.contains cHi)
    (hΔ : bΔc.contains (c - cMid))
    (hcLo_pos : 0 < cLo) (hcMid : cLo ≤ cMid ∧ cMid ≤ cHi) (hc : cLo ≤ c ∧ c ≤ cHi)
    (hok : (bEvalUMVT powers mMax bTh bH bcMid bΔc bc).ok = true) :
    (bEvalUMVT powers mMax bTh bH bcMid bΔc bc).contains
      (evalU (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalUMVT at hok ⊢
  have ht2_ok : (bEvalUT2 powers mMax bTh bH).ok = true := by
    unfold bEvalUMVTOfT2 bEvalUOfT2 at hok
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp (bAdd_ok_imp hok).1).1).2).1
  exact bEvalUMVTOfT2_sound powers mMax hTh (bEvalUT2_sound powers mMax hTh hh ht2_ok)
    hcMid_b hcLo_b hcHi_b hΔ hcLo_pos hcMid hc hok

/-- Centered-form (mean-value) `Ball48` enclosure of `evalU'` given `bt2`. -/
def bEvalU'MVTOfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48)
    (bt2 bcMid bΔc bc : Ball48) : Ball48 :=
  bAdd (bEvalU'OfT2 powers mMax bTh bt2 bcMid)
    (bMul (bEvalU''OfT2 powers mMax bTh bt2 bc) bΔc)

/-- Centered-form (mean-value) `Ball48` enclosure of `evalU'`. -/
def bEvalU'MVT (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48)
    (bH bcMid bΔc bc : Ball48) : Ball48 :=
  bEvalU'MVTOfT2 powers mMax bTh (bEvalUT2 powers mMax bTh bH) bcMid bΔc bc

theorem bEvalU'MVTOfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal cLo cHi cMid c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bcMid bΔc bc : Ball48}
    (hcMid_b : bcMid.contains cMid) (hcLo_b : bc.contains cLo) (hcHi_b : bc.contains cHi)
    (hΔ : bΔc.contains (c - cMid))
    (hcLo_pos : 0 < cLo) (hcMid : cLo ≤ cMid ∧ cMid ≤ cHi) (hc : cLo ≤ c ∧ c ≤ cHi)
    (hok : (bEvalU'MVTOfT2 powers mMax bTh bt2 bcMid bΔc bc).ok = true) :
    (bEvalU'MVTOfT2 powers mMax bTh bt2 bcMid bΔc bc).contains
      (evalU' (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalU'MVTOfT2 at hok ⊢
  have ha := bAdd_ok_imp hok
  have hm := bMul_ok_imp ha.2
  have hf0 := bEvalU'OfT2_sound powers mMax hTh ht2 hcMid_b (le_trans hcLo_pos.le hcMid.1) ha.1
  have hfp : ∀ ξ, cLo ≤ ξ → ξ ≤ cHi →
      (bEvalU''OfT2 powers mMax bTh bt2 bc).contains
        (evalU'' (powers.map dyadicToRat) mMax rTh hVal ξ) := fun ξ h1 h2 =>
    bEvalU''OfT2_sound powers mMax hTh ht2 (Ball48.contains_of_between hcLo_b hcHi_b h1 h2)
      (le_trans hcLo_pos.le h1) hm.1
  exact mvt_interval_bound hf0 hfp hΔ hcMid hc
    (fun ξ h1 _ => hasDerivAt_evalU' _ _ _ _ (lt_of_lt_of_le hcLo_pos h1)) hok

theorem bEvalU'MVT_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal cLo cHi cMid c : ℝ} (hh : bH.contains hVal)
    {bcMid bΔc bc : Ball48}
    (hcMid_b : bcMid.contains cMid) (hcLo_b : bc.contains cLo) (hcHi_b : bc.contains cHi)
    (hΔ : bΔc.contains (c - cMid))
    (hcLo_pos : 0 < cLo) (hcMid : cLo ≤ cMid ∧ cMid ≤ cHi) (hc : cLo ≤ c ∧ c ≤ cHi)
    (hok : (bEvalU'MVT powers mMax bTh bH bcMid bΔc bc).ok = true) :
    (bEvalU'MVT powers mMax bTh bH bcMid bΔc bc).contains
      (evalU' (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bEvalU'MVT at hok ⊢
  have ht2_ok : (bEvalUT2 powers mMax bTh bH).ok = true := by
    unfold bEvalU'MVTOfT2 bEvalU'OfT2 at hok
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp (bAdd_ok_imp hok).1).1).2).1
  exact bEvalU'MVTOfT2_sound powers mMax hTh (bEvalUT2_sound powers mMax hTh hh ht2_ok)
    hcMid_b hcLo_b hcHi_b hΔ hcLo_pos hcMid hc hok

/-- Algebraic quotient `evalU / c` valid cleanly down to `c = 0`. -/
noncomputable def pDivC (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) : ℝ :=
  let pwIdx := powers.zip theta
  let chIdx := ((List.range mMax).map (· + 1)).zip (theta.drop powers.length)
  let t2 := evalUT2 powers mMax theta hVal
  1 + t2 * (1 - c) +
    (pwIdx.map (fun p => p.2 * (c ^ ((p.1 : ℝ) - 1) - 1))).sum +
    (chIdx.map (fun p => p.2 * ((1 - c) * chebT p.1 (1 - 2 * c)))).sum

private lemma sum_map_const_mul {α : Type*} (l : List α) (a : ℝ) (f : α → ℝ) :
    (l.map (fun x => a * f x)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, mul_add]

lemma evalU_eq_c_mul_pDivC (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal : ℝ)
    {c : ℝ} (hc : 0 < c) :
    evalU powers mMax theta hVal c = c * pDivC powers mMax theta hVal c := by
  rw [evalU_eq_evalUT2]
  unfold pDivC
  dsimp only
  have hmul : ∀ a b d e : ℝ, c * (a + b + d + e) = c * a + c * b + c * d + c * e := fun _ _ _ _ => by ring
  rw [hmul, ← sum_map_const_mul, ← sum_map_const_mul]
  have hpw :
      ((powers.zip theta).map (fun p => c * (p.2 * (c ^ ((p.1 : ℝ) - 1) - 1)))).sum =
      ((powers.zip theta).map (fun p => p.2 * phiBasisPower p.1 c)).sum := by
    congr 1; apply List.map_congr_left; intro p _
    unfold phiBasisPower
    have hr : c * c ^ ((p.1 : ℝ) - 1) = c ^ (p.1 : ℝ) := by
      calc c * c ^ ((p.1 : ℝ) - 1)
          = c ^ (1 : ℝ) * c ^ ((p.1 : ℝ) - 1) := by rw [Real.rpow_one]
        _ = c ^ (1 + ((p.1 : ℝ) - 1)) := (Real.rpow_add hc _ _).symm
        _ = c ^ (p.1 : ℝ) := by ring_nf
    calc c * (p.2 * (c ^ ((p.1 : ℝ) - 1) - 1))
        = p.2 * (c * c ^ ((p.1 : ℝ) - 1) - c) := by ring
      _ = p.2 * (c ^ (p.1 : ℝ) - c) := by rw [hr]
  have hch :
      ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
        (fun p => c * (p.2 * ((1 - c) * chebT p.1 (1 - 2 * c))))).sum =
      ((((List.range mMax).map (· + 1)).zip (theta.drop powers.length)).map
        (fun p => p.2 * phiBasisCheb p.1 c)).sum := by
    congr 1; apply List.map_congr_left; intro p _
    unfold phiBasisCheb; ring
  rw [hpw, hch]; ring

/-- `Ball48` enclosure of `pDivC` (`evalU / c`) given `bt2`. -/
def bPDivCOfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bt2 bc : Ball48) : Ball48 :=
  let bc1m := bSub b1 bc
  let pwSum := bListSum ((powers.zip bTh).map fun pt =>
    bMul pt.2 (bSub (bPowDyadicDiff bc pt.1 (1, 0)) b1))
  let chTh := (bTh.drop powers.length).take mMax
  let bx := bSub b1 (bMul b2 bc)
  let b2x := bMul b2 bx
  let chSum := bChebWeightedSum b2x bc1m chTh b1 bx b0
  bAdd (bAdd b1 (bMul bt2 bc1m)) (bAdd pwSum chSum)

/-- `Ball48` enclosure of `pDivC` (`evalU / c`). -/
def bPDivC (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bH bc : Ball48) : Ball48 :=
  bPDivCOfT2 powers mMax bTh (bEvalUT2 powers mMax bTh bH) bc

private lemma bPDivCOfT2_core_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {c0 c1 c2 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {pwSum chSum res : Ball48}
    (hpw_eq : pwSum = bListSum ((powers.zip bTh).map fun pt =>
      bMul pt.2 (bSub (bPowDyadicDiff bc pt.1 (1, 0)) c1)))
    (hch_eq' : chSum = bChebWeightedSum (bMul c2 (bSub c1 (bMul c2 bc))) (bSub c1 bc)
      ((bTh.drop powers.length).take mMax) c1 (bSub c1 (bMul c2 bc)) c0)
    (hres_eq : res = bAdd (bAdd c1 (bMul bt2 (bSub c1 bc))) (bAdd pwSum chSum))
    (hok : res.ok = true) :
    res.contains (pDivC (powers.map dyadicToRat) mMax rTh hVal c) := by
  subst hres_eq hpw_eq hch_eq'
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have hmT2 := bMul_ok_imp haL.2
  have haR := bAdd_ok_imp ha.2
  have h1mc : (bSub c1 bc).contains (1 - c) := bSub_sound hc1 hc hmT2.2
  have hL := bAdd_sound hc1 (bMul_sound ht2 h1mc haL.2) ha.1
  have hpw := bZipSum_sound powers bTh rTh hTh
    (fun p => bSub (bPowDyadicDiff bc p (1, 0)) c1)
    (fun q => c ^ ((q : ℝ) - 1) - 1)
    (fun p _ hpok => by
      have hs' := bSub_ok_imp hpok
      have hp := bPowDyadicDiff_sound p (1, 0) hc hc_nn hs'.1
      have hres := bSub_sound hp hc1 hpok
      have hdy1 : dyadicToReal (1, 0) = (1 : ℝ) := by unfold dyadicToReal; norm_num
      simpa [dyadicToRat_cast, hdy1] using hres)
    haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) :=
    forall₂_take mMax (forall₂_drop powers.length hTh)
  have hbx : (bSub c1 (bMul c2 bc)).ok = true → (bSub c1 (bMul c2 bc)).contains (1 - 2 * c) := by
    intro hbx_ok
    exact bSub_sound hc1 (bMul_sound hc2 hc (bSub_ok_imp hbx_ok).2) hbx_ok
  have hb2x : (bMul c2 (bSub c1 (bMul c2 bc))).ok = true →
      (bMul c2 (bSub c1 (bMul c2 bc))).contains (2 * (1 - 2 * c)) := by
    intro hb2x_ok
    exact bMul_sound hc2 (hbx (bMul_ok_imp hb2x_ok).2) hb2x_ok
  have hch := bChebWeightedSum_sound hb2x (fun _ => h1mc)
    ((bTh.drop powers.length).take mMax) ((rTh.drop powers.length).take mMax) hch_fa
    0 c1 (bSub c1 (bMul c2 bc)) c0 0
    (fun _ => by simpa [chebT] using hc1)
    (fun hbx_ok => by simpa [chebT] using hbx hbx_ok)
    hc0 haR.2
  have hch_eq :
      0 + (((List.range ((bTh.drop powers.length).take mMax).length).map (· + 1)).zip
        ((rTh.drop powers.length).take mMax) |>.map
        (fun p => p.2 * ((1 - c) * chebT p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip (rTh.drop (powers.map dyadicToRat).length)).map
        (fun p => p.2 * ((1 - c) * chebT p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, ← zip_range_shift_take mMax 1]
    simp
  rw [hch_eq] at hch
  have hres := bAdd_sound hL (bAdd_sound hpw hch ha.2) hok
  unfold pDivC
  convert hres using 1
  ring

theorem bPDivCOfT2_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 (powers.map dyadicToRat) mMax rTh hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bPDivCOfT2 powers mMax bTh bt2 bc).ok = true) :
    (bPDivCOfT2 powers mMax bTh bt2 bc).contains
      (pDivC (powers.map dyadicToRat) mMax rTh hVal c) :=
  bPDivCOfT2_core_sound powers mMax b0_sound b1_sound b2_sound hTh ht2 hc hc_nn
    rfl rfl rfl hok

theorem bPDivC_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bPDivC powers mMax bTh bH bc).ok = true) :
    (bPDivC powers mMax bTh bH bc).contains
      (pDivC (powers.map dyadicToRat) mMax rTh hVal c) := by
  unfold bPDivC at hok ⊢
  have ht2_ok : (bEvalUT2 powers mMax bTh bH).ok = true := by
    unfold bPDivCOfT2 at hok
    exact (bMul_ok_imp (bAdd_ok_imp (bAdd_ok_imp hok).1).2).1
  exact bPDivCOfT2_sound powers mMax hTh (bEvalUT2_sound powers mMax hTh hh ht2_ok) hc hc_nn hok

theorem bPDivC_div_sound (powers : List (Nat × Nat)) (mMax : Nat)
    {bTh : List Ball48} {rTh : List ℝ} (hTh : List.Forall₂ Ball48.contains bTh rTh)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_pos : 0 < c)
    (hok : (bPDivC powers mMax bTh bH bc).ok = true) :
    (bPDivC powers mMax bTh bH bc).contains
      (evalU (powers.map dyadicToRat) mMax rTh hVal c / c) := by
  have h := bPDivC_sound powers mMax hTh hh hc hc_pos.le hok
  rw [evalU_eq_c_mul_pDivC _ _ _ _ hc_pos, mul_div_cancel_left₀ _ hc_pos.ne']
  exact h

/-- Factored `evalU''` with leading `c^(q0 - 2)` pulled out for bin 0 `[0, cHi]`. -/
noncomputable def evalU''Factored (powers : List ℚ) (mMax : ℕ) (theta : List ℝ) (hVal c : ℝ) : ℝ :=
  match powers, theta with
  | q0 :: qrest, th0 :: thRest =>
    let t2 := evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal
    let chIdx := ((List.range mMax).map (· + 1)).zip ((th0 :: thRest).drop (q0 :: qrest).length)
    th0 * ((q0 : ℝ) * ((q0 : ℝ) - 1)) +
      ((qrest.zip thRest).map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - (q0 : ℝ))))).sum +
      c ^ (2 - (q0 : ℝ)) *
        (-2 * t2 +
          (chIdx.map (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) -
            4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
            4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum)
  | _, _ => evalU'' powers mMax theta hVal c

lemma evalU''_eq_factored (q0 : ℚ) (qrest : List ℚ) (mMax : ℕ) (th0 : ℝ) (thRest : List ℝ)
    (hVal : ℝ) {c : ℝ} (hc : 0 < c) :
    evalU'' (q0 :: qrest) mMax (th0 :: thRest) hVal c =
      c ^ ((q0 : ℝ) - 2) * evalU''Factored (q0 :: qrest) mMax (th0 :: thRest) hVal c := by
  unfold evalU'' evalU''Factored
  dsimp only
  have hmul : ∀ a b d : ℝ, c ^ ((q0 : ℝ) - 2) * (a + b + d) =
      c ^ ((q0 : ℝ) - 2) * a + c ^ ((q0 : ℝ) - 2) * b + c ^ ((q0 : ℝ) - 2) * d := fun _ _ _ => by ring
  rw [hmul, ← sum_map_const_mul]
  have hlead : c ^ ((q0 : ℝ) - 2) * (th0 * ((q0 : ℝ) * ((q0 : ℝ) - 1))) =
      th0 * ((q0 : ℝ) * ((q0 : ℝ) - 1) * c ^ ((q0 : ℝ) - 2)) := by ring
  have hrest :
      ((qrest.zip thRest).map (fun p => c ^ ((q0 : ℝ) - 2) *
        (p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - (q0 : ℝ)))))).sum =
      ((qrest.zip thRest).map (fun p => p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - 2)))).sum := by
    congr 1; apply List.map_congr_left; intro p _
    have hr : c ^ ((q0 : ℝ) - 2) * c ^ ((p.1 : ℝ) - (q0 : ℝ)) = c ^ ((p.1 : ℝ) - 2) := by
      rw [← Real.rpow_add hc]; ring_nf
    calc c ^ ((q0 : ℝ) - 2) * (p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - (q0 : ℝ))))
        = p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * (c ^ ((q0 : ℝ) - 2) * c ^ ((p.1 : ℝ) - (q0 : ℝ)))) := by ring
      _ = p.2 * ((p.1 : ℝ) * ((p.1 : ℝ) - 1) * c ^ ((p.1 : ℝ) - 2)) := by rw [hr]
  have hc2 : c ^ ((q0 : ℝ) - 2) * c ^ (2 - (q0 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc]
    have hexp : ((q0 : ℝ) - 2) + (2 - (q0 : ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have htail :
      c ^ ((q0 : ℝ) - 2) * (c ^ (2 - (q0 : ℝ)) *
        (-2 * evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal +
          ((((List.range mMax).map (· + 1)).zip ((th0 :: thRest).drop (q0 :: qrest).length)).map
            (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) -
              4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
              4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum)) =
      -2 * evalUT2 (q0 :: qrest) mMax (th0 :: thRest) hVal +
        ((((List.range mMax).map (· + 1)).zip ((th0 :: thRest).drop (q0 :: qrest).length)).map
          (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) -
            4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
            4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum := by
    rw [← mul_assoc, hc2, one_mul]
  rw [hlead, hrest, htail]
  simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
  ring

lemma evalU''_nonpos_of_factored (q0 : ℚ) (qrest : List ℚ) (mMax : ℕ) (th0 : ℝ) (thRest : List ℝ)
    (hVal : ℝ) {c : ℝ} (hc : 0 < c)
    (hfac : evalU''Factored (q0 :: qrest) mMax (th0 :: thRest) hVal c ≤ 0) :
    evalU'' (q0 :: qrest) mMax (th0 :: thRest) hVal c ≤ 0 := by
  rw [evalU''_eq_factored q0 qrest mMax th0 thRest hVal hc]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hc.le _) hfac

/-- `Ball48` enclosure of `evalU''Factored` given `bt2`. -/
def bEvalU''FactoredOfT2 (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bt2 bc : Ball48) : Ball48 :=
  match powers, bTh with
  | p0 :: prest, bth0 :: bthRest =>
    let bq0 := bOfDyadic p0
    let lead := bMul bth0 (bMul bq0 (bSub bq0 b1))
    let pwRest := bListSum ((prest.zip bthRest).map fun pt =>
      let bq := bOfDyadic pt.1
      bMul pt.2 (bMul (bMul bq (bSub bq b1)) (bPowDyadicDiff bc pt.1 p0)))
    let bc1m := bSub b1 bc
    let bcc := bMul bc bc1m
    let b1m2c := bSub b1 (bMul b2 bc)
    let b2x := bMul b2 b1m2c
    let chTh := (bthRest.drop prest.length).take mMax
    let chSum := bChebDerivSum b2x (bNeg b2) (bNeg (bMul b4 b1m2c)) (bMul b4 bcc)
      chTh b1 b1m2c b0 b1 b0 b0 b0
    let c2mq0 := bPowDyadicDiff bc (2, 0) p0
    let restCheb := bMul c2mq0 (bAdd (bMul (bNeg b2) bt2) chSum)
    bAdd (bAdd lead pwRest) restCheb
  | _, _ => bEvalU''OfT2 powers mMax bTh bt2 bc

/-- `Ball48` enclosure of `evalU''Factored`. -/
def bEvalU''Factored (powers : List (Nat × Nat)) (mMax : Nat) (bTh : List Ball48) (bH bc : Ball48) : Ball48 :=
  bEvalU''FactoredOfT2 powers mMax bTh (bEvalUT2 powers mMax bTh bH) bc

private lemma bEvalU''FactoredOfT2_core_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {c0 c1 c2 c4 : Ball48}
    (hc0 : c0.contains 0) (hc1 : c1.contains 1) (hc2 : c2.contains 2) (hc4 : c4.contains 4)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    {lead pwRest chSum restCheb res : Ball48}
    (hlead_eq : lead = bMul bth0 (bMul (bOfDyadic p0) (bSub (bOfDyadic p0) c1)))
    (hpw_eq : pwRest = bListSum ((prest.zip bthRest).map fun pt =>
      let bq := bOfDyadic pt.1
      bMul pt.2 (bMul (bMul bq (bSub bq c1)) (bPowDyadicDiff bc pt.1 p0))))
    (hch_eq' : chSum = bChebDerivSum (bMul c2 (bSub c1 (bMul c2 bc))) (bNeg c2)
      (bNeg (bMul c4 (bSub c1 (bMul c2 bc)))) (bMul c4 (bMul bc (bSub c1 bc)))
      ((bthRest.drop prest.length).take mMax) c1 (bSub c1 (bMul c2 bc)) c0 c1 c0 c0 c0)
    (hrc_eq : restCheb = bMul (bPowDyadicDiff bc (2, 0) p0) (bAdd (bMul (bNeg c2) bt2) chSum))
    (hres_eq : res = bAdd (bAdd lead pwRest) restCheb)
    (hok : res.ok = true) :
    res.contains (evalU''Factored ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal c) := by
  subst hres_eq hrc_eq hlead_eq hpw_eq hch_eq'
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have hmL := bMul_ok_imp haL.1
  have hmLq := bMul_ok_imp hmL.2
  have hsLq := bSub_ok_imp hmLq.2
  have hq0 := bOfDyadic_sound p0 hmLq.1
  have hq0_1 := bSub_sound (bOfDyadic_sound p0 hsLq.1) hc1 hmLq.2
  have hlead_raw := bMul_sound hth0 (bMul_sound hq0 hq0_1 hmL.2) haL.1
  have hlead : (bMul bth0 (bMul (bOfDyadic p0) (bSub (bOfDyadic p0) c1))).contains
      (th0 * ((dyadicToRat p0 : ℝ) * ((dyadicToRat p0 : ℝ) - 1))) := by
    simpa [dyadicToRat_cast] using hlead_raw
  have hpw := bZipSum_sound prest bthRest thRest hthRest
    (fun p => bMul (bMul (bOfDyadic p) (bSub (bOfDyadic p) c1)) (bPowDyadicDiff bc p p0))
    (fun q => (q : ℝ) * ((q : ℝ) - 1) * c ^ ((q : ℝ) - (dyadicToRat p0 : ℝ)))
    (fun p _ hpok => by
      have hm := bMul_ok_imp hpok
      have hm1 := bMul_ok_imp hm.1
      have hs1 := bSub_ok_imp hm1.2
      have hq := bOfDyadic_sound p hm1.1
      have hq1 := bSub_sound (bOfDyadic_sound p hs1.1) hc1 hm1.2
      have hp := bPowDyadicDiff_sound p p0 hc hc_nn hm.2
      have hres := bMul_sound (bMul_sound hq hq1 hm.1) hp hpok
      simpa [dyadicToRat_cast] using hres)
    haL.2
  have hmR := bMul_ok_imp ha.2
  have haR := bAdd_ok_imp hmR.2
  have hmT2 := bMul_ok_imp haR.1
  have hc2mq0 := bPowDyadicDiff_sound (2, 0) p0 hc hc_nn hmR.1
  have hT2 := bMul_sound (bNeg_sound hc2 hmT2.1) ht2 haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) :=
    forall₂_take mMax (forall₂_drop prest.length hthRest)
  have h1m2c : (bSub c1 (bMul c2 bc)).ok = true →
      (bSub c1 (bMul c2 bc)).contains (1 - 2 * c) := by
    intro hok_x
    exact bSub_sound hc1 (bMul_sound hc2 hc (bSub_ok_imp hok_x).2) hok_x
  have hb2x : (bMul c2 (bSub c1 (bMul c2 bc))).ok = true →
      (bMul c2 (bSub c1 (bMul c2 bc))).contains (2 * (1 - 2 * c)) := by
    intro hok_2x
    exact bMul_sound hc2 (h1m2c (bMul_ok_imp hok_2x).2) hok_2x
  have hbb : (bNeg (bMul c4 (bSub c1 (bMul c2 bc)))).ok = true →
      (bNeg (bMul c4 (bSub c1 (bMul c2 bc)))).contains (-(4 * (1 - 2 * c))) := by
    intro hok_b
    have hn := bNeg_ok_imp hok_b
    have hm := bMul_ok_imp hn
    exact bNeg_sound (bMul_sound hc4 (h1m2c hm.2) hn) hok_b
  have hbd : (bMul c4 (bMul bc (bSub c1 bc))).ok = true →
      (bMul c4 (bMul bc (bSub c1 bc))).contains (4 * (c * (1 - c))) := by
    intro hok_d
    have hm := bMul_ok_imp hok_d
    have hm1 := bMul_ok_imp hm.2
    exact bMul_sound hc4 (bMul_sound hc (bSub_sound hc1 hc hm1.2) hm.2) hok_d
  have hch := bChebDerivSum_sound hb2x
    (fun hok_a => bNeg_sound hc2 hok_a)
    hbb hbd
    ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) hch_fa
    0 c1 (bSub c1 (bMul c2 bc)) c0 c1 c0 c0 c0 0
    (fun _ => by simpa [chebT] using hc1)
    (fun hok_t1 => by simpa [chebT] using h1m2c hok_t1)
    (fun _ => by simpa [chebTp] using hc0)
    (fun _ => by simpa [chebTp] using hc1)
    (fun _ => by simpa [chebTpp] using hc0)
    (fun _ => by simpa [chebTpp] using hc0)
    hc0 haR.2
  have hch_eq :
      0 + (((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1)).zip
        ((thRest.drop prest.length).take mMax) |>.map
        (fun p => p.2 * ((-2 : ℝ) * chebT p.1 (1 - 2 * c) +
          -(4 * (1 - 2 * c)) * chebTp p.1 (1 - 2 * c) +
          (4 * (c * (1 - c))) * chebTpp p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip ((th0 :: thRest).drop ((p0 :: prest).map dyadicToRat).length)).map
        (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) -
          4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
          4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, List.length_cons, List.drop_succ_cons,
      ← zip_range_shift_take mMax 1]
    simp only [zero_add]
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [hch_eq] at hch
  have hdy2 : dyadicToReal (2, 0) - dyadicToReal p0 = 2 - (dyadicToRat p0 : ℝ) := by
    have h2 : dyadicToReal (2, 0) = (2 : ℝ) := by unfold dyadicToReal; norm_num
    rw [h2, dyadicToRat_cast]
  rw [hdy2] at hc2mq0
  have hrestCheb := bMul_sound hc2mq0 (bAdd_sound hT2 hch hmR.2) ha.2
  have hres := bAdd_sound (bAdd_sound hlead hpw ha.1) hrestCheb hok
  unfold evalU''Factored
  simpa only [List.map_cons] using hres

theorem bEvalU''FactoredOfT2_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal c : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {bc : Ball48} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU''FactoredOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc).ok = true) :
    (bEvalU''FactoredOfT2 (p0 :: prest) mMax (bth0 :: bthRest) bt2 bc).contains
      (evalU''Factored ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal c) :=
  bEvalU''FactoredOfT2_core_sound p0 prest mMax b0_sound b1_sound b2_sound b4_sound
    hth0 hthRest ht2 hc hc_nn rfl rfl rfl rfl rfl hok

theorem bEvalU''Factored_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bH : Ball48} {hVal : ℝ} (hh : bH.contains hVal)
    {bc : Ball48} {c : ℝ} (hc : bc.contains c) (hc_nn : 0 ≤ c)
    (hok : (bEvalU''Factored (p0 :: prest) mMax (bth0 :: bthRest) bH bc).ok = true) :
    (bEvalU''Factored (p0 :: prest) mMax (bth0 :: bthRest) bH bc).contains
      (evalU''Factored ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal c) := by
  unfold bEvalU''Factored at hok ⊢
  have ht2_ok : (bEvalUT2 (p0 :: prest) mMax (bth0 :: bthRest) bH).ok = true := by
    unfold bEvalU''FactoredOfT2 at hok
    exact (bMul_ok_imp (bAdd_ok_imp (bMul_ok_imp (bAdd_ok_imp hok).2).2).1).2
  exact bEvalU''FactoredOfT2_sound p0 prest mMax hth0 hthRest
    (bEvalUT2_sound (p0 :: prest) mMax (List.Forall₂.cons hth0 hthRest) hh ht2_ok) hc hc_nn hok

/-- Interval-aware `Ball48` enclosure of `evalU''Factored` given `bt2`, using
    `bPowDyadicDiffIv` (zero-lower monotone enclosure when `cBox.loN == 0`) and `bClamp01`. -/
def bEvalU''FactoredOfT2Iv (powers : List (Nat × Nat)) (mMax : Nat)
    (bTh : List Ball48) (bt2 : Ball48) (cBox : RatInterval) : Ball48 :=
  let bc := bClamp01 cBox.toBall
  match powers, bTh with
  | p0 :: prest, bth0 :: bthRest =>
    let bq0 := bOfDyadic p0
    let lead := bMul bth0 (bMul bq0 (bSub bq0 b1))
    let pwRest := bListSum ((prest.zip bthRest).map fun pt =>
      let bq := bOfDyadic pt.1
      bMul pt.2 (bMul (bMul bq (bSub bq b1)) (bPowDyadicDiffIv cBox bc pt.1 p0)))
    let bc1m := bSub b1 bc
    let bcc := bMul bc bc1m
    let b1m2c := bSub b1 (bMul b2 bc)
    let b2x := bMul b2 b1m2c
    let chTh := (bthRest.drop prest.length).take mMax
    let chSum := bChebDerivSum b2x (bNeg b2) (bNeg (bMul b4 b1m2c)) (bMul b4 bcc)
      chTh b1 b1m2c b0 b1 b0 b0 b0
    let c2mq0 := bPowDyadicDiffIv cBox bc (2, 0) p0
    let restCheb := bMul c2mq0 (bAdd (bMul (bNeg b2) bt2) chSum)
    bAdd (bAdd lead pwRest) restCheb
  | _, _ => bEvalU''OfT2 powers mMax bTh bt2 bc

theorem bEvalU''FactoredOfT2Iv_sound (p0 : Nat × Nat) (prest : List (Nat × Nat)) (mMax : Nat)
    {bth0 : Ball48} {bthRest : List Ball48} {th0 : ℝ} {thRest : List ℝ}
    (hth0 : bth0.contains th0) (hthRest : List.Forall₂ Ball48.contains bthRest thRest)
    {bt2 : Ball48} {hVal : ℝ}
    (ht2 : bt2.contains (evalUT2 ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal))
    {cBox : RatInterval} {c : ℝ} (hc_mem : cBox.mem c) (hc_nn : 0 ≤ c) (hc_le1 : c ≤ 1)
    (hcBox_ok : cBox.toBall.ok = true)
    (hok : (bEvalU''FactoredOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox).ok = true) :
    (bEvalU''FactoredOfT2Iv (p0 :: prest) mMax (bth0 :: bthRest) bt2 cBox).contains
      (evalU''Factored ((p0 :: prest).map dyadicToRat) mMax (th0 :: thRest) hVal c) := by
  unfold bEvalU''FactoredOfT2Iv at hok ⊢
  dsimp only at hok ⊢
  set bc := bClamp01 cBox.toBall
  have hc : bc.contains c := bClamp01_sound (cBox.toBall_sound hc_mem hcBox_ok) hc_nn hc_le1
  have ha := bAdd_ok_imp hok
  have haL := bAdd_ok_imp ha.1
  have hmL := bMul_ok_imp haL.1
  have hmLq := bMul_ok_imp hmL.2
  have hsLq := bSub_ok_imp hmLq.2
  have hq0 := bOfDyadic_sound p0 hmLq.1
  have hq0_1 := bSub_sound (bOfDyadic_sound p0 hsLq.1) b1_sound hmLq.2
  have hlead_raw := bMul_sound hth0 (bMul_sound hq0 hq0_1 hmL.2) haL.1
  have hlead : (bMul bth0 (bMul (bOfDyadic p0) (bSub (bOfDyadic p0) b1))).contains
      (th0 * ((dyadicToRat p0 : ℝ) * ((dyadicToRat p0 : ℝ) - 1))) := by
    simpa [dyadicToRat_cast] using hlead_raw
  have hpw := bZipSum_sound prest bthRest thRest hthRest
    (fun p => bMul (bMul (bOfDyadic p) (bSub (bOfDyadic p) b1)) (bPowDyadicDiffIv cBox bc p p0))
    (fun q => (q : ℝ) * ((q : ℝ) - 1) * c ^ ((q : ℝ) - (dyadicToRat p0 : ℝ)))
    (fun p _ hpok => by
      have hm := bMul_ok_imp hpok
      have hm1 := bMul_ok_imp hm.1
      have hs1 := bSub_ok_imp hm1.2
      have hq := bOfDyadic_sound p hm1.1
      have hq1 := bSub_sound (bOfDyadic_sound p hs1.1) b1_sound hm1.2
      have hp := bPowDyadicDiffIv_sound cBox p p0 hc_mem hc hc_nn hm.2
      have hres := bMul_sound (bMul_sound hq hq1 hm.1) hp hpok
      simpa [dyadicToRat_cast] using hres)
    haL.2
  have hmR := bMul_ok_imp ha.2
  have haR := bAdd_ok_imp hmR.2
  have hmT2 := bMul_ok_imp haR.1
  have hc2mq0 := bPowDyadicDiffIv_sound cBox (2, 0) p0 hc_mem hc hc_nn hmR.1
  have hT2 := bMul_sound (bNeg_sound b2_sound hmT2.1) ht2 haR.1
  have hch_fa : List.Forall₂ Ball48.contains
      ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) :=
    forall₂_take mMax (forall₂_drop prest.length hthRest)
  have h1m2c : (bSub b1 (bMul b2 bc)).ok = true →
      (bSub b1 (bMul b2 bc)).contains (1 - 2 * c) := fun hok_x =>
    bSub_sound b1_sound (bMul_sound b2_sound hc (bSub_ok_imp hok_x).2) hok_x
  have hb2x : (bMul b2 (bSub b1 (bMul b2 bc))).ok = true →
      (bMul b2 (bSub b1 (bMul b2 bc))).contains (2 * (1 - 2 * c)) := fun hok_2x =>
    bMul_sound b2_sound (h1m2c (bMul_ok_imp hok_2x).2) hok_2x
  have hbb : (bNeg (bMul b4 (bSub b1 (bMul b2 bc)))).ok = true →
      (bNeg (bMul b4 (bSub b1 (bMul b2 bc)))).contains (-(4 * (1 - 2 * c))) := by
    intro hok_b
    have hn := bNeg_ok_imp hok_b
    have hm := bMul_ok_imp hn
    exact bNeg_sound (bMul_sound b4_sound (h1m2c hm.2) hn) hok_b
  have hbd : (bMul b4 (bMul bc (bSub b1 bc))).ok = true →
      (bMul b4 (bMul bc (bSub b1 bc))).contains (4 * (c * (1 - c))) := by
    intro hok_d
    have hm := bMul_ok_imp hok_d
    have hm1 := bMul_ok_imp hm.2
    exact bMul_sound b4_sound (bMul_sound hc (bSub_sound b1_sound hc hm1.2) hm.2) hok_d
  have hch := bChebDerivSum_sound hb2x (fun hok_a => bNeg_sound b2_sound hok_a) hbb hbd
    ((bthRest.drop prest.length).take mMax) ((thRest.drop prest.length).take mMax) hch_fa
    0 b1 (bSub b1 (bMul b2 bc)) b0 b1 b0 b0 b0 0
    (fun _ => by simpa [chebT] using b1_sound)
    (fun hok_t1 => by simpa [chebT] using h1m2c hok_t1)
    (fun _ => by simpa [chebTp] using b0_sound)
    (fun _ => by simpa [chebTp] using b1_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    (fun _ => by simpa [chebTpp] using b0_sound)
    b0_sound haR.2
  have hch_eq :
      0 + (((List.range ((bthRest.drop prest.length).take mMax).length).map (· + 1)).zip
        ((thRest.drop prest.length).take mMax) |>.map
        (fun p => p.2 * ((-2 : ℝ) * chebT p.1 (1 - 2 * c) +
          -(4 * (1 - 2 * c)) * chebTp p.1 (1 - 2 * c) +
          (4 * (c * (1 - c))) * chebTpp p.1 (1 - 2 * c)))).sum =
      ((((List.range mMax).map (· + 1)).zip ((th0 :: thRest).drop ((p0 :: prest).map dyadicToRat).length)).map
        (fun p => p.2 * (-2 * chebT p.1 (1 - 2 * c) -
          4 * (1 - 2 * c) * chebTp p.1 (1 - 2 * c) +
          4 * (c * (1 - c)) * chebTpp p.1 (1 - 2 * c)))).sum := by
    rw [hch_fa.length_eq, List.length_map, List.length_cons, List.drop_succ_cons,
      ← zip_range_shift_take mMax 1]
    simp only [zero_add]
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [hch_eq] at hch
  have hdy2 : dyadicToReal (2, 0) - dyadicToReal p0 = 2 - (dyadicToRat p0 : ℝ) := by
    have h2 : dyadicToReal (2, 0) = (2 : ℝ) := by unfold dyadicToReal; norm_num
    rw [h2, dyadicToRat_cast]
  rw [hdy2] at hc2mq0
  have hrestCheb := bMul_sound hc2mq0 (bAdd_sound hT2 hch hmR.2) ha.2
  have hres := bAdd_sound (bAdd_sound hlead hpw ha.1) hrestCheb hok
  unfold evalU''Factored
  simpa only [List.map_cons] using hres

end EvaluatorsU

end MflConj39MidRhoEval
