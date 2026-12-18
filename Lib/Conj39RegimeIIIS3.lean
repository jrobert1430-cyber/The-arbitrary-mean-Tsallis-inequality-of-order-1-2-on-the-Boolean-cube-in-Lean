/-
  Conjecture 3.9 Regime III — `(S3)` Closure Soundness.

  Contains:
    1. `BCoefsSound` and `bCoefsSound_buildBCoefsList` bridging `cp.bCoefs` (`buildBCoefsList`)
       to `bcoefIII c`.
    2. Soundness of `shiftStepList`, `taylorShiftList`, `hornerBList`, `hornerH1`,
       `derivList`, `accumS3Center`, `accumS3Box`, `accumS3A2V7`, `b4mB`, and `b4mA2`.
    3. `predS3TrapDirectV7_sound`, `predS3TrapV7_sound`, computable `s3LeafOk`,
       `trapBoxS3_sound`, `closureEndpointsIII_of_traps`, `closureIII_of_trees`,
       and `closureIII_of_mkCP_trees`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIFastHelpers
import Lib.Conj39RegimeIIIS1Case1

namespace MflConj39RegimeIIIS3

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIFastHelpers
open MflConj39RegimeIIIStep1 MflConj39RegimeIIIS1Case1
open QStab QStab.Sec9

private lemma s48_ne_zero : (S48 : ℝ) ≠ 0 := by norm_num [S48]

private lemma continuous_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t => ∑ i ∈ Finset.range n, f i t) := by
  induction n with
  | zero => simp; exact continuous_const
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (hf n)

/-! ### 1. List Polynomials, `BCoefsSound`, and `buildBCoefsList` -/

/-- Evaluate a coefficient list `[c₀, c₁, ...]` at `x` by Horner's rule: `∑ k, cₖ xᵏ`. -/
def evalPolyL : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyL cs x

lemma evalPolyL_eq_sum (cs : List ℝ) (x : ℝ) :
    evalPolyL cs x = ∑ k ∈ Finset.range cs.length, cs.getD k 0 * x ^ k := by
  induction cs with
  | nil => simp [evalPolyL]
  | cons c cs ih =>
    simp only [evalPolyL, List.length_cons, ih]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have h0 : (c :: cs).getD 0 0 = c := rfl
    rw [h0, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (c :: cs).getD (k + 1) 0 = cs.getD k 0 := rfl
    rw [hk, pow_succ']
    ring

lemma evalPolyL_eq_polyEval {cs : List ℝ} {n : ℕ} (hlen : cs.length = n + 1) (x : ℝ) :
    evalPolyL cs x = polyEval (fun k => cs.getD k 0) n x := by
  rw [evalPolyL_eq_sum, hlen]
  rfl

lemma hornerBList_ok {cs : List Ball48} {x : Ball48}
    (hok : (hornerBList cs x).ok = true) : ∀ b ∈ cs, b.ok = true := by
  induction cs with
  | nil => intro _ hb; simp at hb
  | cons c cs ih =>
    simp only [hornerBList, List.foldr_cons] at hok ⊢
    have hadd := bAdd_ok hok
    have hmul := bMul_ok hadd.1
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hadd.2
    · exact ih hmul.1 b hb'

lemma hornerBList_sound {cs : List Ball48} {rs : List ℝ} {xb : Ball48} {x : ℝ}
    (hcs : List.Forall₂ Ball48.contains cs rs) (hx : xb.contains x)
    (hok : (hornerBList cs xb).ok = true) :
    (hornerBList cs xb).contains (evalPolyL rs x) := by
  induction hcs with
  | nil => simpa [hornerBList, evalPolyL] using b0_contains
  | cons hhead htail ih =>
    simp only [hornerBList, List.foldr_cons] at hok ⊢
    have hadd := bAdd_ok hok
    have hmul := bMul_ok hadd.1
    have hrec := bAdd_sound (bMul_sound (ih hmul.1) hx hadd.1) hhead hok
    simpa [hornerBList, evalPolyL, mul_comm, add_comm] using hrec

/-- Real `B̂` coefficient list `[b₀, ..., b₁₆]`. -/
noncomputable def bCoefsReal (c : CellIII) : List ℝ :=
  List.ofFn fun k : Fin 17 => bcoefIII c k.val

/-- Soundness invariant for `cp.bCoefs` relative to `c : CellIII`. -/
def BCoefsSound (bCoefs : List Ball48) (c : CellIII) : Prop :=
  List.Forall₂ Ball48.contains bCoefs (bCoefsReal c)

lemma bCoefsSound_length {bCoefs : List Ball48} {c : CellIII}
    (hb : BCoefsSound bCoefs c) : bCoefs.length = 17 := by
  rw [hb.length_eq, bCoefsReal, List.length_ofFn]

lemma evalPolyL_bCoefsReal (c : CellIII) (m : ℝ) :
    evalPolyL (bCoefsReal c) m = BhatIII c m := by
  have hlen : (bCoefsReal c).length = 16 + 1 := by simp [bCoefsReal]
  rw [evalPolyL_eq_polyEval hlen, BhatIII_eq_polyEval]
  unfold polyEval
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk17 : k < 17 := Finset.mem_range.mp hk
  have hget : (bCoefsReal c).getD k 0 = bcoefIII c k := by
    simp only [bCoefsReal, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk17, ↓reduceDIte,
      Option.getD_some]
  dsimp only
  rw [hget]

private def zipAddR : List ℝ → List ℝ → List ℝ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddR xs ys

private lemma zipAdd_ok {xs ys : List Ball48}
    (hok : ∀ b ∈ buildBCoefsList.zipAdd xs ys, b.ok = true) :
    (∀ x ∈ xs, x.ok = true) ∧ (∀ y ∈ ys, y.ok = true) := by
  match xs, ys with
  | [], ys =>
    exact ⟨fun _ h => by simp at h, fun y hy => hok y (by simpa [buildBCoefsList.zipAdd] using hy)⟩
  | xs, [] =>
    refine ⟨fun x hx => hok x ?_, fun _ h => by simp at h⟩
    cases xs
    · simp at hx
    · simpa [buildBCoefsList.zipAdd] using hx
  | x :: xs, y :: ys =>
    have hhead := bAdd_ok (hok (bAdd x y) (by simp [buildBCoefsList.zipAdd]))
    have htail := zipAdd_ok (xs := xs) (ys := ys) fun b hb =>
      hok b (by simp [buildBCoefsList.zipAdd, hb])
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hhead.1
      · exact htail.1 z hz'
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hhead.2
      · exact htail.2 z hz'

private lemma zipAdd_sound {xs ys : List Ball48} {xsR ysR : List ℝ}
    (hxs : List.Forall₂ Ball48.contains xs xsR)
    (hys : List.Forall₂ Ball48.contains ys ysR)
    (hok : ∀ b ∈ buildBCoefsList.zipAdd xs ys, b.ok = true) :
    List.Forall₂ Ball48.contains (buildBCoefsList.zipAdd xs ys) (zipAddR xsR ysR) := by
  induction hxs generalizing ys ysR with
  | nil =>
    cases hys with
    | nil => simp [buildBCoefsList.zipAdd, zipAddR]
    | cons h1 h2 =>
      simpa [buildBCoefsList.zipAdd, zipAddR] using List.Forall₂.cons h1 h2
  | @cons x1 r1 xs1 rs1 hx1 hx2 ih =>
    cases hys with
    | nil =>
      simpa [buildBCoefsList.zipAdd, zipAddR] using List.Forall₂.cons hx1 hx2
    | @cons y1 s1 ys1 ss1 hy1 hy2 =>
      simp only [buildBCoefsList.zipAdd, zipAddR]
      have haddOk := hok (bAdd x1 y1) (by simp [buildBCoefsList.zipAdd])
      have htailOk : ∀ b ∈ buildBCoefsList.zipAdd xs1 ys1, b.ok = true := fun b hb =>
        hok b (by simp [buildBCoefsList.zipAdd, hb])
      exact List.Forall₂.cons (bAdd_sound hx1 hy1 haddOk) (ih hy2 htailOk)

private lemma map_bNeg_sound {xs : List Ball48} {rs : List ℝ}
    (hxs : List.Forall₂ Ball48.contains xs rs)
    (hok : ∀ b ∈ xs.map bNeg, b.ok = true) :
    List.Forall₂ Ball48.contains (xs.map bNeg) (rs.map Neg.neg) := by
  induction hxs with
  | nil => simp
  | @cons x r xs' rs' hx _ ih =>
    simp only [List.map_cons]
    have h1 := hok (bNeg x) (by simp)
    have h2 : ∀ b ∈ xs'.map bNeg, b.ok = true := fun b hb => hok b (by simp [hb])
    exact List.Forall₂.cons (bNeg_sound hx h1) (ih h2)

private lemma zipAddR_length (as bs : List ℝ) :
    (zipAddR as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [zipAddR]
  | cons a as ih =>
    cases bs with
    | nil => simp [zipAddR]
    | cons b bs => simp [zipAddR, ih]

private lemma zipAddR_getElem? (as bs : List ℝ) (k : ℕ) :
    (zipAddR as bs)[k]? =
      if k < as.length ∧ k < bs.length then some ((as[k]?).getD 0 + (bs[k]?).getD 0)
      else if k < as.length then as[k]?
      else bs[k]? := by
  induction as generalizing bs k with
  | nil =>
    simp [zipAddR]
  | cons a as ih =>
    cases bs with
    | nil =>
      simp [zipAddR]
    | cons b bs =>
      cases k with
      | zero => simp [zipAddR]
      | succ k =>
        simp only [zipAddR, List.getElem?_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
        exact ih bs k

theorem bCoefsSound_buildBCoefsList {coefs : List Ball48} {c : CellIII}
    (hlen : coefs.length = 14)
    (hcoefs : ∀ j : Fin 14, (coefs[j.val]'(by rw [hlen]; exact j.isLt)).contains (c.coefs j))
    (hok : ∀ b ∈ buildBCoefsList coefs, b.ok = true) :
    BCoefsSound (buildBCoefsList coefs) c := by
  let p := b1 :: coefs
  let pR : List ℝ := List.ofFn fun j : Fin 15 => pcoefIII c j.val
  have hp : List.Forall₂ Ball48.contains p pR := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [p, pR, hlen], ?_⟩
    intro i hi1 hi2
    rcases i with _ | i
    · simp [p, pR, pcoefIII]
      exact b1_contains
    · have hi14 : i < 14 := by simp [p, hlen] at hi1; omega
      have hc := hcoefs ⟨i, hi14⟩
      have hpc : pcoefIII c (i + 1) = c.coefs ⟨i, hi14⟩ := by
        simp [pcoefIII, Nat.succ_le_of_lt hi14]
      simp only [p, pR, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_ofFn, hpc]
      exact hc
  have hz := zipAdd_ok (xs := p) (ys := b0 :: b0 :: p.map bNeg) hok
  have hnegOk : ∀ b ∈ p.map bNeg, b.ok = true := fun b hb =>
    hz.2 b (by simp [hb])
  have hys : List.Forall₂ Ball48.contains (b0 :: b0 :: p.map bNeg) (0 :: 0 :: pR.map Neg.neg) :=
    List.Forall₂.cons b0_contains (List.Forall₂.cons b0_contains (map_bNeg_sound hp hnegOk))
  have hres := zipAdd_sound hp hys hok
  have hzip_eq : zipAddR pR (0 :: 0 :: pR.map Neg.neg) = bCoefsReal c := by
    apply List.ext_getElem
    · simp [pR, bCoefsReal, zipAddR_length]
    · intro i hi1 hi2
      have hi17 : i < 17 := by simpa [bCoefsReal] using hi2
      have hget? : (zipAddR pR (0 :: 0 :: pR.map Neg.neg))[i]? =
          some ((zipAddR pR (0 :: 0 :: pR.map Neg.neg))[i]) := List.getElem?_eq_getElem hi1
      rw [zipAddR_getElem?] at hget?
      have hpR_len : pR.length = 15 := by simp [pR]
      have hys_len : (0 :: 0 :: pR.map Neg.neg).length = 17 := by simp [pR]
      rw [hpR_len, hys_len] at hget?
      rcases i with _ | _ | i
      · simp [pR, bCoefsReal, bcoefIII, pcoefIII] at hget? ⊢
        exact hget?.symm
      · simp [pR, bCoefsReal, bcoefIII, pcoefIII] at hget? ⊢
        exact hget?.symm
      · by_cases h13 : i + 2 < 15
        · have hi_lt : i < 15 := by omega
          have hle14 : i + 2 ≤ 14 := by omega
          simp only [h13, show i + 2 < 17 by omega, and_self, ↓reduceIte,
            List.getElem?_cons_succ, List.getElem?_map, pR, List.getElem?_ofFn,
            hi_lt, ↓reduceDIte, Option.map_some, Option.getD_some] at hget?
          injection hget? with hval
          have hgoal : (zipAddR pR (0 :: 0 :: pR.map Neg.neg))[i + 1 + 1]'hi1 =
              pcoefIII c (i + 2) - pcoefIII c i := by
            simpa [pR, sub_eq_add_neg] using hval.symm
          rw [hgoal]
          simp only [bCoefsReal, List.getElem_ofFn, bcoefIII, show 2 ≤ i + 1 + 1 by omega,
            ↓reduceIte, show i + 1 + 1 - 2 = i by omega, show i + 1 + 1 = i + 2 by omega]
        · have hi_lt : i < 15 := by omega
          have hnot14 : ¬ (i + 2 ≤ 14) := by omega
          simp only [h13, false_and, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_map,
            pR, List.getElem?_ofFn, hi_lt, ↓reduceDIte, Option.map_some] at hget?
          injection hget? with hval
          have hgoal : (zipAddR pR (0 :: 0 :: pR.map Neg.neg))[i + 1 + 1]'hi1 =
              -pcoefIII c i := by
            simpa [pR] using hval.symm
          rw [hgoal]
          simp only [bCoefsReal, List.getElem_ofFn, bcoefIII, show 2 ≤ i + 1 + 1 by omega,
            ↓reduceIte, show i + 1 + 1 - 2 = i by omega, show i + 1 + 1 = i + 2 by omega,
            pcoefIII, show i + 2 ≠ 0 by omega, hnot14, ↓reduceDIte, zero_sub]
  simpa [BCoefsSound, buildBCoefsList, p, hzip_eq] using hres

lemma bCoefsSound_mkCP {cell : CellParams} {r0 r1 d0 d1 : ℝ}
    (hlen : cell.coefs.length = 14)
    (hc_ok : ∀ b ∈ cell.coefs, b.ok = true)
    (hb_ok : ∀ b ∈ (mkCP cell).bCoefs, b.ok = true) :
    BCoefsSound (mkCP cell).bCoefs (toCellIII cell r0 r1 d0 d1) := by
  have hb : (mkCP cell).bCoefs = buildBCoefsList cell.coefs := rfl
  rw [hb]
  refine bCoefsSound_buildBCoefsList hlen (fun j => ?_) (hb ▸ hb_ok)
  have hmem : cell.coefs[j.val]'(by rw [hlen]; exact j.isLt) ∈ cell.coefs := List.getElem_mem _
  have hok := hc_ok _ hmem
  have hget : cell.coefs.getD j.val b0 = cell.coefs[j.val]'(by rw [hlen]; exact j.isLt) := by
    simp [List.getD_eq_getElem?_getD, hlen, j.isLt]
  dsimp only [toCellIII]
  rw [hget]
  rw [Ball48.contains_iff_abs]
  refine ⟨hok, ?_⟩
  have hzero : (cell.coefs[j.val]'(by rw [hlen]; exact j.isLt)).centerVal * (S48 : ℝ) -
      (((cell.coefs[j.val]'(by rw [hlen]; exact j.isLt)).mid : ℝ) - (O48 : ℝ)) = 0 := by
    unfold Ball48.centerVal
    rw [div_mul_cancel₀ _ s48_ne_zero]
    ring
  rw [hzero, abs_zero]
  exact Nat.cast_nonneg _

/-! ### 2. `shiftStepList`, `taylorShiftList`, `derivList`, `accumS3Center`, `accumS3Box` -/

private noncomputable def shiftStepR (mc : ℝ) : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x :: rest =>
    match shiftStepR mc rest with
    | [] => [x]
    | y :: ys => (x + y * mc) :: y :: ys

private noncomputable def taylorShiftGoR : ℕ → ℝ → List ℝ → List ℝ
  | 0, _, _ => []
  | fuel + 1, mc, xs =>
    match shiftStepR mc xs with
    | [] => []
    | c :: tail => c :: taylorShiftGoR fuel mc tail

private noncomputable def taylorShiftR (mc : ℝ) (xs : List ℝ) : List ℝ :=
  taylorShiftGoR xs.length mc xs

private lemma shiftStepR_length (mc : ℝ) (rs : List ℝ) :
    (shiftStepR mc rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons z zs =>
      simp only [shiftStepR]
      cases h : shiftStepR mc (z :: zs) with
      | nil => simp [h] at ih
      | cons y ys =>
        rw [h, List.length_cons, List.length_cons] at ih
        simp only [List.length_cons]
        omega

private lemma shiftStepR_cons (mc : ℝ) {r : ℝ} {rs : List ℝ} :
    ∃ y ys, shiftStepR mc (r :: rs) = y :: ys ∧
      ∀ x : ℝ, evalPolyL (r :: rs) x = y + (x - mc) * evalPolyL ys x := by
  induction rs generalizing r with
  | nil =>
    refine ⟨r, [], rfl, fun x => ?_⟩
    simp [evalPolyL]
  | cons z zs ih =>
    obtain ⟨y', ys', hrec, heval⟩ := ih (r := z)
    refine ⟨r + y' * mc, y' :: ys', ?_, fun x => ?_⟩
    · simp [shiftStepR, hrec]
    · simp only [evalPolyL] at heval ⊢
      rw [heval x]
      ring

private lemma taylorShiftGoR_length (fuel : ℕ) (mc : ℝ) (rs : List ℝ) (hle : rs.length ≤ fuel) :
    (taylorShiftGoR fuel mc rs).length = rs.length := by
  induction fuel generalizing rs with
  | zero =>
    cases rs with
    | nil => rfl
    | cons _ _ => simp at hle
  | succ fuel ih =>
    cases rs with
    | nil => simp [taylorShiftGoR, shiftStepR]
    | cons r rs =>
      obtain ⟨c, tail, hstep, _⟩ := shiftStepR_cons mc (r := r) (rs := rs)
      have hlen : (c :: tail).length = (r :: rs).length := hstep ▸ shiftStepR_length mc (r :: rs)
      have htail : tail.length ≤ fuel := by simp only [List.length_cons] at hlen hle; omega
      simp only [taylorShiftGoR, hstep, List.length_cons]
      rw [ih tail htail]
      simp only [List.length_cons] at hlen
      exact hlen

private lemma taylorShiftR_length (mc : ℝ) (rs : List ℝ) :
    (taylorShiftR mc rs).length = rs.length :=
  taylorShiftGoR_length rs.length mc rs le_rfl

private lemma evalPolyL_taylorShiftGoR (fuel : ℕ) (mc : ℝ) (rs : List ℝ)
    (hle : rs.length ≤ fuel) (h : ℝ) :
    evalPolyL (taylorShiftGoR fuel mc rs) h = evalPolyL rs (mc + h) := by
  induction fuel generalizing rs with
  | zero =>
    cases rs with
    | nil => simp [taylorShiftGoR, evalPolyL]
    | cons _ _ => simp at hle
  | succ fuel ih =>
    cases rs with
    | nil => simp [taylorShiftGoR, shiftStepR, evalPolyL]
    | cons r rs =>
      obtain ⟨c, tail, hstep, heval⟩ := shiftStepR_cons mc (r := r) (rs := rs)
      have hlen : (c :: tail).length = (r :: rs).length := hstep ▸ shiftStepR_length mc (r :: rs)
      have htail : tail.length ≤ fuel := by simp only [List.length_cons] at hlen hle; omega
      simp only [taylorShiftGoR, hstep, evalPolyL]
      rw [ih tail htail]
      have hev := heval (mc + h)
      simp only [evalPolyL] at hev
      linarith

private lemma evalPolyL_taylorShiftR (mc : ℝ) (rs : List ℝ) (h : ℝ) :
    evalPolyL (taylorShiftR mc rs) h = evalPolyL rs (mc + h) :=
  evalPolyL_taylorShiftGoR rs.length mc rs le_rfl h

private lemma shiftStepList_length (mc : Ball48) (xs : List Ball48) :
    (shiftStepList mc xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons z zs =>
      simp only [shiftStepList]
      cases h : shiftStepList mc (z :: zs) with
      | nil => simp [h] at ih
      | cons y ys => simp [← h, ih]

private lemma shiftStepList_ok {mc : Ball48} {xs : List Ball48}
    (hok : ∀ b ∈ shiftStepList mc xs, b.ok = true) :
    (xs = [] ∨ xs.length = 1 ∨ mc.ok = true) ∧ ∀ b ∈ xs, b.ok = true := by
  induction xs with
  | nil => exact ⟨Or.inl rfl, fun _ h => by simp at h⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      exact ⟨Or.inr (Or.inl rfl), fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact hok _ (by simp [shiftStepList])⟩
    | cons z zs =>
      simp only [shiftStepList] at hok
      cases hst : shiftStepList mc (z :: zs) with
      | nil =>
        have hlen := shiftStepList_length mc (z :: zs)
        simp [hst] at hlen
      | cons y ys =>
        rw [hst] at hok
        have hadd := bAdd_ok (hok _ List.mem_cons_self)
        have hmul := bMul_ok hadd.2
        have hrec := ih fun b hb => by rw [hst] at hb; exact hok b (by simp [hb])
        refine ⟨Or.inr (Or.inr hmul.2), fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hadd.1
        · exact hrec.2 b hb'

private lemma shiftStepList_sound {mb : Ball48} {mc : ℝ} {xs : List Ball48} {rs : List ℝ}
    (hm : mb.contains mc) (hxs : List.Forall₂ Ball48.contains xs rs)
    (hok : ∀ b ∈ shiftStepList mb xs, b.ok = true) :
    List.Forall₂ Ball48.contains (shiftStepList mb xs) (shiftStepR mc rs) := by
  induction hxs with
  | nil => simp [shiftStepList, shiftStepR]
  | @cons x r rest rs' hx hrest ih =>
    cases hrest with
    | nil =>
      simpa [shiftStepList, shiftStepR] using List.Forall₂.cons hx List.Forall₂.nil
    | @cons z r2 zs rs2 hz hzs =>
      have hrecOk : ∀ b ∈ shiftStepList mb (z :: zs), b.ok = true := by
        simp only [shiftStepList] at hok
        cases hst : shiftStepList mb (z :: zs) with
        | nil => intro b hb; simp at hb
        | cons y ys =>
          rw [hst] at hok
          intro b hb
          exact hok b (by simp [hb])
      have hrec := ih hrecOk
      simp only [shiftStepList, shiftStepR] at hok ⊢
      cases hst : shiftStepList mb (z :: zs) with
      | nil =>
        have hlen := shiftStepList_length mb (z :: zs)
        simp [hst] at hlen
      | cons y ys =>
        rw [hst] at hrec hok
        cases hstR : shiftStepR mc (r2 :: rs2) with
        | nil =>
          have hlen := shiftStepR_length mc (r2 :: rs2)
          simp [hstR] at hlen
        | cons yR ysR =>
          rw [hstR] at hrec
          cases hrec with
          | cons hy hys =>
            have haddOk := hok _ List.mem_cons_self
            have hmulOk := (bAdd_ok haddOk).2
            exact List.Forall₂.cons (bAdd_sound hx (bMul_sound hy hm hmulOk) haddOk)
              (List.Forall₂.cons hy hys)

private lemma taylorShiftGo_ok {fuel : ℕ} {mc : Ball48} {xs : List Ball48}
    (hle : xs.length ≤ fuel)
    (hok : ∀ b ∈ taylorShiftGo fuel mc xs, b.ok = true) :
    ∀ b ∈ xs, b.ok = true := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => intro _ h; simp at h
    | cons _ _ => simp at hle
  | succ fuel ih =>
    cases xs with
    | nil => intro _ h; simp at h
    | cons x xs' =>
      simp only [taylorShiftGo] at hok
      have hstep_len := shiftStepList_length mc (x :: xs')
      cases hst : shiftStepList mc (x :: xs') with
      | nil => simp [hst] at hstep_len
      | cons c tail =>
        rw [hst] at hok hstep_len
        have htail_le : tail.length ≤ fuel := by simp only [List.length_cons] at hle hstep_len; omega
        have htail_ok := ih htail_le fun b hb => hok b (by simp [hb])
        have hc_ok : c.ok = true := hok c (by simp)
        have hstep_ok : ∀ b ∈ shiftStepList mc (x :: xs'), b.ok = true := by
          rw [hst]
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hc_ok
          · exact htail_ok b hb'
        exact (shiftStepList_ok hstep_ok).2

private lemma taylorShiftGo_sound {fuel : ℕ} {mb : Ball48} {mc : ℝ}
    {xs : List Ball48} {rs : List ℝ}
    (hm : mb.contains mc) (hxs : List.Forall₂ Ball48.contains xs rs)
    (hle : xs.length ≤ fuel)
    (hok : ∀ b ∈ taylorShiftGo fuel mb xs, b.ok = true) :
    List.Forall₂ Ball48.contains (taylorShiftGo fuel mb xs) (taylorShiftGoR fuel mc rs) := by
  induction fuel generalizing xs rs with
  | zero =>
    cases hxs with
    | nil => simp [taylorShiftGo, taylorShiftGoR]
    | cons _ _ => simp at hle
  | succ fuel ih =>
    cases hxs with
    | nil => simp [taylorShiftGo, taylorShiftGoR, shiftStepList, shiftStepR]
    | @cons x r xs' rs' hx hxs' =>
      have hstep_len := shiftStepList_length mb (x :: xs')
      simp only [taylorShiftGo, taylorShiftGoR] at hok ⊢
      cases hst : shiftStepList mb (x :: xs') with
      | nil => simp [hst] at hstep_len
      | cons c tail =>
        rw [hst] at hok hstep_len
        have htail_le : tail.length ≤ fuel := by simp only [List.length_cons] at hle hstep_len; omega
        have hc_ok : c.ok = true := hok c (by simp)
        have htail_ok := taylorShiftGo_ok htail_le fun b hb => hok b (List.mem_cons_of_mem c hb)
        have hstep_ok : ∀ b ∈ shiftStepList mb (x :: xs'), b.ok = true := by
          rw [hst]
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hc_ok
          · exact htail_ok b hb'
        have hstep := shiftStepList_sound hm (List.Forall₂.cons hx hxs') hstep_ok
        rw [hst] at hstep
        cases hstR : shiftStepR mc (r :: rs') with
        | nil =>
          have hlen := shiftStepR_length mc (r :: rs')
          simp [hstR] at hlen
        | cons cR tailR =>
          rw [hstR] at hstep
          cases hstep with
          | cons hc htail =>
            exact List.Forall₂.cons hc (ih htail htail_le fun b hb => hok b (List.mem_cons_of_mem c hb))

lemma taylorShiftList_ok {mc : Ball48} {xs : List Ball48}
    (hok : ∀ b ∈ taylorShiftList mc xs, b.ok = true) :
    ∀ b ∈ xs, b.ok = true :=
  taylorShiftGo_ok le_rfl hok

lemma taylorShiftList_sound {mb : Ball48} {mc : ℝ} {xs : List Ball48} {rs : List ℝ}
    (hm : mb.contains mc) (hxs : List.Forall₂ Ball48.contains xs rs)
    (hok : ∀ b ∈ taylorShiftList mb xs, b.ok = true) :
    List.Forall₂ Ball48.contains (taylorShiftList mb xs) (taylorShiftR mc rs) := by
  have hlen : xs.length = rs.length := hxs.length_eq
  unfold taylorShiftList taylorShiftR
  rw [← hlen]
  exact taylorShiftGo_sound hm hxs le_rfl hok

/-! #### `derivList` and Binomial Identities -/

private noncomputable def derivListR (k idx : ℕ) : List ℝ → List ℝ
  | [] => []
  | x :: xs => (x * ((idx : ℝ) / (k : ℝ))) :: derivListR k (idx + 1) xs

private lemma derivList_sound {k idx : ℕ} {xs : List Ball48} {rs : List ℝ}
    (hxs : List.Forall₂ Ball48.contains xs rs)
    (hok : ∀ b ∈ derivList k idx xs, b.ok = true) :
    List.Forall₂ Ball48.contains (derivList k idx xs) (derivListR k idx rs) := by
  induction hxs generalizing idx with
  | nil => simp [derivList, derivListR]
  | cons hx hxs' ih =>
    simp only [derivList, derivListR] at hok ⊢
    have hmok := hok _ List.mem_cons_self
    have hrat := bOfRat_sound (Int.ofNat idx) k (bMul_ok hmok).2
    have hrat' : (bOfRat (Int.ofNat idx) k).contains ((idx : ℝ) / (k : ℝ)) := by
      simpa using hrat.2
    exact List.Forall₂.cons (bMul_sound hx hrat' hmok)
      (ih fun b hb => hok b (by simp [hb]))

private lemma derivListR_length (k idx : ℕ) (rs : List ℝ) :
    (derivListR k idx rs).length = rs.length := by
  induction rs generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp [derivListR, ih]

private lemma derivListR_getD (k idx : ℕ) (rs : List ℝ) (j : ℕ) (hj : j < rs.length) :
    (derivListR k idx rs).getD j 0 = rs.getD j 0 * (((idx + j : ℕ) : ℝ) / (k : ℝ)) := by
  induction rs generalizing idx j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero => simp [derivListR]
    | succ j =>
      simp only [derivListR, List.getD_cons_succ]
      rw [ih (idx + 1) j (by simpa using hj)]
      ring_nf

private lemma choose_mul_succ_eq (r k : ℕ) (hk : 1 ≤ k) :
    (r + 1) * (r + k).choose (k - 1) = k * (r + k).choose k := by
  rcases k with _ | k
  · omega
  · have h := Nat.choose_succ_right_eq (r + (k + 1)) k
    have hsub : r + (k + 1) - k = r + 1 := by omega
    rw [hsub] at h
    simpa [Nat.mul_comm] using h.symm

private lemma derivStep_coeff {a : ℕ → ℝ} {c0 : ℝ} {tail : List ℝ} {n k : ℕ}
    (hk : 1 ≤ k) (hcur_len : (c0 :: tail).length = n + 2 - k)
    (hcur : ∀ j < (c0 :: tail).length,
      (c0 :: tail).getD j 0 = ((j + k - 1).choose (k - 1) : ℝ) * a (j + k - 1)) :
    (derivListR k 1 tail).length = n + 1 - k ∧
    ∀ j < (derivListR k 1 tail).length,
      (derivListR k 1 tail).getD j 0 = ((j + k).choose k : ℝ) * a (j + k) := by
  have hlen_cs : tail.length = n + 1 - k := by simp only [List.length_cons] at hcur_len; omega
  refine ⟨by rw [derivListR_length, hlen_cs], fun j hj => ?_⟩
  rw [derivListR_length] at hj
  rw [derivListR_getD k 1 tail j hj]
  have hj_cs : j + 1 < (c0 :: tail).length := by simp; omega
  have hprev := hcur (j + 1) hj_cs
  have hcs_eq : tail.getD j 0 = (c0 :: tail).getD (j + 1) 0 := rfl
  rw [hcs_eq, hprev]
  have hidx : j + 1 + k - 1 = j + k := by omega
  rw [hidx]
  have hchoose : (((j + k).choose (k - 1) : ℕ) : ℝ) * ((1 + j : ℕ) : ℝ) =
      (k : ℝ) * (((j + k).choose k : ℕ) : ℝ) := by
    exact_mod_cast (by
      have hc := choose_mul_succ_eq j k hk
      linarith)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (((j + k).choose (k - 1) : ℕ) : ℝ) * a (j + k) * (((1 + j : ℕ) : ℝ) / (k : ℝ))
        = ((((j + k).choose (k - 1) : ℕ) : ℝ) * ((1 + j : ℕ) : ℝ)) / (k : ℝ) * a (j + k) := by ring
    _ = ((k : ℝ) * (((j + k).choose k : ℕ) : ℝ)) / (k : ℝ) * a (j + k) := by rw [hchoose]
    _ = (((j + k).choose k : ℕ) : ℝ) * a (j + k) := by field_simp [hk0]

private lemma evalPolyL_deriv_eq_sum {a : ℕ → ℝ} {nxt : List ℝ} {n k : ℕ}
    (hlen : nxt.length = n + 1 - k)
    (hnxt : ∀ j < nxt.length, nxt.getD j 0 = ((j + k).choose k : ℝ) * a (j + k))
    (h : ℝ) :
    evalPolyL nxt h =
      ∑ m ∈ Finset.range (n + 1),
        if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k)) else 0 := by
  rw [evalPolyL_eq_sum, hlen]
  have hrhs :
      (∑ m ∈ Finset.range (n + 1),
        if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k)) else 0) =
      ∑ j ∈ Finset.range (n + 1 - k), ((j + k).choose k : ℝ) * a (j + k) * h ^ j := by
    by_cases hkn : k ≤ n + 1
    · have hsplit : Finset.range (n + 1) =
          Finset.range k ∪ (Finset.range (n + 1 - k)).image (· + k) := by
        ext m
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · intro hm
          by_cases hmk : m < k
          · exact Or.inl hmk
          · right; refine ⟨m - k, by omega, by omega⟩
        · rintro (hm | ⟨j, hj, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.range k) ((Finset.range (n + 1 - k)).image (· + k)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_range, Finset.mem_image] at hm1 hm2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hz : ∑ m ∈ Finset.range k,
          (if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmk : ¬ (k ≤ m) := by simp at hm; omega
        simp [hmk]
      rw [hz, zero_add, Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      ring
    · have hsub : n + 1 - k = 0 := by omega
      rw [hsub, Finset.range_zero, Finset.sum_empty]
      refine Finset.sum_eq_zero fun m hm => ?_
      have : ¬ (k ≤ m) := by simp at hm; omega
      simp [this]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < nxt.length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [hnxt j hj']

/-! #### `accumS3Box` and `accumS3Center` -/

private noncomputable def accumS3BoxR : ℕ → ℕ → List ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ
  | 0, _, _, _, _, _, _, cmid, amid => (cmid, amid)
  | fuel + 1, k, cur, h, xOdd, xEven, x2, cmid, amid =>
    match cur with
    | [] => (cmid, amid)
    | _ :: [] => (cmid, amid)
    | _ :: tail =>
      let nxt := derivListR k 1 tail
      let val := evalPolyL nxt h
      if k % 2 == 1 then
        accumS3BoxR fuel (k + 1) nxt h (xOdd * x2) xEven x2 (cmid + val * xOdd) amid
      else
        accumS3BoxR fuel (k + 1) nxt h xOdd (xEven * x2) x2 cmid (amid - val * xEven)

private lemma accumS3Box_ok {fuel k : ℕ} {cur : List Ball48} {hB xOdd xEven x2B cmid amid : Ball48}
    (hok : (accumS3Box fuel k cur hB xOdd xEven x2B cmid amid).1.ok = true ∧
      (accumS3Box fuel k cur hB xOdd xEven x2B cmid amid).2.ok = true) :
    cmid.ok = true ∧ amid.ok = true := by
  induction fuel generalizing k cur xOdd xEven cmid amid with
  | zero => exact hok
  | succ fuel ih =>
    cases cur with
    | nil => exact hok
    | cons _ cur' =>
      cases cur' with
      | nil => exact hok
      | cons z zs =>
        simp only [accumS3Box] at hok
        by_cases hodd : (k % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at hok
          have hrec := ih hok
          exact ⟨(bAdd_ok hrec.1).1, hrec.2⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok
          have hrec := ih hok
          exact ⟨hrec.1, (bSub_ok hrec.2).1⟩

private lemma accumS3Box_sound {fuel k : ℕ} {cur : List Ball48} {curR : List ℝ}
    {hB xOddB xEvenB x2B cmidB amidB : Ball48}
    {h xOdd xEven x2 cmid amid : ℝ}
    (hcur : List.Forall₂ Ball48.contains cur curR)
    (hh : hB.contains h)
    (hxo : xOddB.ok = true → xOddB.contains xOdd)
    (hxe : xEvenB.ok = true → xEvenB.contains xEven)
    (hx2 : x2B.contains x2) (hcm : cmidB.contains cmid) (ham : amidB.contains amid)
    (hok : (accumS3Box fuel k cur hB xOddB xEvenB x2B cmidB amidB).1.ok = true ∧
      (accumS3Box fuel k cur hB xOddB xEvenB x2B cmidB amidB).2.ok = true) :
    (accumS3Box fuel k cur hB xOddB xEvenB x2B cmidB amidB).1.contains
      (accumS3BoxR fuel k curR h xOdd xEven x2 cmid amid).1 ∧
    (accumS3Box fuel k cur hB xOddB xEvenB x2B cmidB amidB).2.contains
      (accumS3BoxR fuel k curR h xOdd xEven x2 cmid amid).2 := by
  induction fuel generalizing k cur curR xOddB xEvenB cmidB amidB xOdd xEven cmid amid with
  | zero => exact ⟨hcm, ham⟩
  | succ fuel ih =>
    cases hcur with
    | nil => exact ⟨hcm, ham⟩
    | @cons c0 r0 cur' rs' _ hcur' =>
      cases hcur' with
      | nil => exact ⟨hcm, ham⟩
      | @cons c1 r1 cs rs'' hc1 hcs =>
        simp only [accumS3Box, accumS3BoxR] at hok ⊢
        have htail : List.Forall₂ Ball48.contains (c1 :: cs) (r1 :: rs'') :=
          List.Forall₂.cons hc1 hcs
        by_cases hodd : (k % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at hok ⊢
          have hrecOk := accumS3Box_ok hok
          have hadd := bAdd_ok hrecOk.1
          have hmul := bMul_ok hadd.2
          have hval_ok : ∀ b ∈ derivList k 1 (c1 :: cs), b.ok = true :=
            hornerBList_ok hmul.1
          have hnxt := derivList_sound htail hval_ok
          have hval := hornerBList_sound hnxt hh hmul.1
          have hcm' := bAdd_sound hcm (bMul_sound hval (hxo hmul.2) hadd.2) hrecOk.1
          have hxo' : (bMul xOddB x2B).ok = true → (bMul xOddB x2B).contains (xOdd * x2) :=
            fun hm => bMul_sound (hxo (bMul_ok hm).1) hx2 hm
          exact ih hnxt hxo' hxe hcm' ham hok
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have hrecOk := accumS3Box_ok hok
          have hsub := bSub_ok hrecOk.2
          have hmul := bMul_ok hsub.2
          have hval_ok : ∀ b ∈ derivList k 1 (c1 :: cs), b.ok = true :=
            hornerBList_ok hmul.1
          have hnxt := derivList_sound htail hval_ok
          have hval := hornerBList_sound hnxt hh hmul.1
          have ham' := bSub_sound ham (bMul_sound hval (hxe hmul.2) hsub.2) hrecOk.2
          have hxe' : (bMul xEvenB x2B).ok = true → (bMul xEvenB x2B).contains (xEven * x2) :=
            fun hm => bMul_sound (hxe (bMul_ok hm).1) hx2 hm
          exact ih hnxt hxo hxe' hcm ham' hok

private lemma accumS3BoxR_eq_sum {a : ℕ → ℝ} {n fuel k : ℕ} {cur : List ℝ}
    {h x cmid amid : ℝ}
    (hk : 1 ≤ k) (hfuel : n + 1 ≤ k + fuel)
    (hcur_len : cur.length = n + 2 - k)
    (hcur : ∀ j < cur.length, cur.getD j 0 = ((j + k - 1).choose (k - 1) : ℝ) * a (j + k - 1)) :
    ((accumS3BoxR fuel k cur h (x ^ (2 * (k / 2))) (x ^ (2 * ((k - 1) / 2))) (x ^ 2) cmid amid).1 =
      cmid + ∑ j ∈ Finset.range (n + 1),
        if k ≤ j ∧ j % 2 = 1 then
          ∑ m ∈ Finset.range (n + 1),
            if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
        else 0) ∧
    ((accumS3BoxR fuel k cur h (x ^ (2 * (k / 2))) (x ^ (2 * ((k - 1) / 2))) (x ^ 2) cmid amid).2 =
      amid - ∑ j ∈ Finset.range (n + 1),
        if k ≤ j ∧ j % 2 = 0 then
          ∑ m ∈ Finset.range (n + 1),
            if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
        else 0) := by
  induction fuel generalizing k cur cmid amid with
  | zero =>
    have hkn : n + 1 ≤ k := by omega
    have hle1 : cur.length ≤ 1 := by omega
    have hbase : accumS3BoxR 0 k cur h (x ^ (2 * (k / 2))) (x ^ (2 * ((k - 1) / 2))) (x ^ 2) cmid amid =
        (cmid, amid) := rfl
    rw [hbase]
    have hz1 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.range (n + 1),
        if k ≤ j ∧ j % 2 = 1 then f j else 0) = 0 := fun f => by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : ¬ (k ≤ j) := by simp at hj; omega
      simp [hj']
    have hz2 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.range (n + 1),
        if k ≤ j ∧ j % 2 = 0 then f j else 0) = 0 := fun f => by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : ¬ (k ≤ j) := by simp at hj; omega
      simp [hj']
    simp [hz1, hz2]
  | succ fuel ih =>
    cases cur with
    | nil =>
      simp at hcur_len
      have hkn : n + 1 < k := by omega
      have hz1 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.range (n + 1), if k ≤ j ∧ j % 2 = 1 then f j else 0) = 0 := fun f => by
        refine Finset.sum_eq_zero fun j hj => ?_; simp at hj; simp [show ¬ (k ≤ j) by omega]
      have hz2 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.range (n + 1), if k ≤ j ∧ j % 2 = 0 then f j else 0) = 0 := fun f => by
        refine Finset.sum_eq_zero fun j hj => ?_; simp at hj; simp [show ¬ (k ≤ j) by omega]
      simp [accumS3BoxR, hz1, hz2]
    | cons c0 cur' =>
      cases cur' with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hcur_len
        have hkn : n + 1 ≤ k := by omega
        have hz1 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.range (n + 1), if k ≤ j ∧ j % 2 = 1 then f j else 0) = 0 := fun f => by
          refine Finset.sum_eq_zero fun j hj => ?_; simp at hj; simp [show ¬ (k ≤ j) by omega]
        have hz2 : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.range (n + 1), if k ≤ j ∧ j % 2 = 0 then f j else 0) = 0 := fun f => by
          refine Finset.sum_eq_zero fun j hj => ?_; simp at hj; simp [show ¬ (k ≤ j) by omega]
        simp [accumS3BoxR, hz1, hz2]
      | cons c1 cs =>
        have hkn : k ≤ n := by simp only [List.length_cons] at hcur_len; omega
        have ⟨hnxt_len, hnxt⟩ := derivStep_coeff hk hcur_len hcur
        have heval := evalPolyL_deriv_eq_sum hnxt_len hnxt h
        simp only [accumS3BoxR]
        by_cases hodd : k % 2 = 1
        · have hoddB : (k % 2 == 1) = true := by simp [hodd]
          simp only [hoddB, ↓reduceIte]
          have hxOdd_pow : x ^ (2 * (k / 2)) * x ^ 2 = x ^ (2 * ((k + 1) / 2)) := by
            rw [← pow_add]
            congr 1
            omega
          have hxEven_pow : x ^ (2 * ((k - 1) / 2)) = x ^ (2 * (((k + 1) - 1) / 2)) := by
            congr 1
            omega
          have hxk : 2 * (k / 2) = k - 1 := by omega
          rw [hxOdd_pow, hxEven_pow]
          have hrec := ih (k := k + 1) (cur := derivListR k 1 (c1 :: cs))
            (cmid := cmid + evalPolyL (derivListR k 1 (c1 :: cs)) h * x ^ (2 * (k / 2)))
            (amid := amid)
            (by omega) (by omega) (by rw [hnxt_len]; omega)
            (fun j hj => by simpa [Nat.add_sub_cancel] using hnxt j hj)
          have hstep_sum :
              evalPolyL (derivListR k 1 (c1 :: cs)) h * x ^ (2 * (k / 2)) =
              ∑ m ∈ Finset.range (n + 1),
                if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 1)) else 0 := by
            rw [heval, hxk, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> ring
          have hsplit_odd :
              (∑ j ∈ Finset.range (n + 1),
                if k ≤ j ∧ j % 2 = 1 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
                else 0) =
              (∑ m ∈ Finset.range (n + 1),
                if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 1)) else 0) +
              (∑ j ∈ Finset.range (n + 1),
                if k + 1 ≤ j ∧ j % 2 = 1 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
                else 0) := by
            have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ hk_mem]
            have hterm : (if k ≤ k ∧ k % 2 = 1 then
                ∑ m ∈ Finset.range (n + 1),
                  if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 1)) else 0
                else 0) =
                ∑ m ∈ Finset.range (n + 1),
                  if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 1)) else 0 := by
              simp [hodd]
            rw [hterm]
            congr 1
            have hk0 : (if k + 1 ≤ k ∧ k % 2 = 1 then
                ∑ m ∈ Finset.range (n + 1),
                  if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 1)) else 0
                else 0) = 0 := by simp
            rw [← Finset.add_sum_erase _ _ hk_mem, hk0, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            by_cases h1 : k + 1 ≤ j
            · have h2 : k ≤ j := by omega
              simp [h1, h2]
            · have h2 : ¬ (k ≤ j) := by omega
              simp [h1, h2]
          have hsplit_even :
              (∑ j ∈ Finset.range (n + 1),
                if k ≤ j ∧ j % 2 = 0 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
                else 0) =
              (∑ j ∈ Finset.range (n + 1),
                if k + 1 ≤ j ∧ j % 2 = 0 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
                else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = k
            · subst hj; simp [hodd]
            · have : (k ≤ j ↔ k + 1 ≤ j) := by omega
              simp [this]
          refine ⟨?_, ?_⟩
          · rw [hrec.1, hstep_sum, hsplit_odd]; ring
          · rw [hrec.2, hsplit_even]
        · have heven : k % 2 = 0 := by omega
          have hoddB : (k % 2 == 1) = false := by simp [heven]
          simp only [hoddB, Bool.false_eq_true, ↓reduceIte]
          have hxOdd_pow : x ^ (2 * (k / 2)) = x ^ (2 * ((k + 1) / 2)) := by
            congr 1; omega
          have hxEven_pow : x ^ (2 * ((k - 1) / 2)) * x ^ 2 = x ^ (2 * (((k + 1) - 1) / 2)) := by
            rw [← pow_add]; congr 1; omega
          have hxk : 2 * ((k - 1) / 2) = k - 2 := by omega
          rw [hxOdd_pow, hxEven_pow]
          have hrec := ih (k := k + 1) (cur := derivListR k 1 (c1 :: cs))
            (cmid := cmid)
            (amid := amid - evalPolyL (derivListR k 1 (c1 :: cs)) h * x ^ (2 * ((k - 1) / 2)))
            (by omega) (by omega) (by rw [hnxt_len]; omega)
            (fun j hj => by simpa [Nat.add_sub_cancel] using hnxt j hj)
          have hstep_sum :
              evalPolyL (derivListR k 1 (c1 :: cs)) h * x ^ (2 * ((k - 1) / 2)) =
              ∑ m ∈ Finset.range (n + 1),
                if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 2)) else 0 := by
            rw [heval, hxk, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> ring
          have hsplit_odd :
              (∑ j ∈ Finset.range (n + 1),
                if k ≤ j ∧ j % 2 = 1 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
                else 0) =
              (∑ j ∈ Finset.range (n + 1),
                if k + 1 ≤ j ∧ j % 2 = 1 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
                else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = k
            · subst hj; simp [heven]
            · have : (k ≤ j ↔ k + 1 ≤ j) := by omega
              simp [this]
          have hsplit_even :
              (∑ j ∈ Finset.range (n + 1),
                if k ≤ j ∧ j % 2 = 0 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
                else 0) =
              (∑ m ∈ Finset.range (n + 1),
                if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 2)) else 0) +
              (∑ j ∈ Finset.range (n + 1),
                if k + 1 ≤ j ∧ j % 2 = 0 then
                  ∑ m ∈ Finset.range (n + 1),
                    if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
                else 0) := by
            have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ hk_mem]
            have hterm : (if k ≤ k ∧ k % 2 = 0 then
                ∑ m ∈ Finset.range (n + 1),
                  if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 2)) else 0
                else 0) =
                ∑ m ∈ Finset.range (n + 1),
                  if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 2)) else 0 := by
              simp [heven]
            rw [hterm]
            congr 1
            have hk0 : (if k + 1 ≤ k ∧ k % 2 = 0 then
                ∑ m ∈ Finset.range (n + 1),
                  if k ≤ m then a m * ((m.choose k : ℝ) * h ^ (m - k) * x ^ (k - 2)) else 0
                else 0) = 0 := by simp
            rw [← Finset.add_sum_erase _ _ hk_mem, hk0, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            by_cases h1 : k + 1 ≤ j
            · have h2 : k ≤ j := by omega
              simp [h1, h2]
            · have h2 : ¬ (k ≤ j) := by omega
              simp [h1, h2]
          refine ⟨?_, ?_⟩
          · rw [hrec.1, hsplit_odd]
          · rw [hrec.2, hstep_sum, hsplit_even]; ring

private lemma accumS3BoxR_eq_dd {rs : List ℝ} {n : ℕ} (hlen : rs.length = n + 1) (h x : ℝ) :
    let a := fun k => rs.getD k 0
    accumS3BoxR rs.length 1 rs h 1 1 (x ^ 2) 0 0 = (ddC a n h x, ddA a n h x) := by
  intro a
  have hcur : ∀ j < rs.length, rs.getD j 0 = ((j + 1 - 1).choose (1 - 1) : ℝ) * a (j + 1 - 1) := by
    intro j _
    simp [a]
  have heq := accumS3BoxR_eq_sum (a := a) (n := n) (fuel := rs.length) (k := 1) (cur := rs)
    (h := h) (x := x) (cmid := 0) (amid := 0) le_rfl (by omega) (by omega) hcur
  simp only [show 2 * (1 / 2) = 0 by decide, pow_zero] at heq
  apply Prod.ext
  · rw [heq.1, zero_add]
    unfold ddC
    have hpush :
        (∑ j ∈ Finset.range (n + 1),
          if 1 ≤ j ∧ j % 2 = 1 then
            ∑ m ∈ Finset.range (n + 1),
              if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
          else 0) =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          if 1 ≤ j ∧ j % 2 = 1 then
            if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
          else 0 := Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpull :
        (∑ j ∈ Finset.range (n + 1),
          if 1 ≤ j ∧ j % 2 = 1 then
            if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1)) else 0
          else 0) =
        ∑ j ∈ Finset.range (n + 1),
          a m * (if 1 ≤ j ∧ j % 2 = 1 ∧ j ≤ m then (m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 1) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : 1 ≤ j ∧ j % 2 = 1 <;> by_cases h2 : j ≤ m
      · simp [h1, h2]; try ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hodd : j % 2 = 1
      · have hj1 : 1 ≤ j := by omega
        simp [hj1, hodd, hjm]
      · simp [hodd]
    · intro j _ hjnot
      have hjm : ¬ (j ≤ m) := by simp only [Finset.mem_range, not_lt] at hjnot; exact not_le.mpr hjnot
      simp [hjm]
  · rw [heq.2, zero_sub]
    unfold ddA
    congr 1
    have hpush :
        (∑ j ∈ Finset.range (n + 1),
          if 1 ≤ j ∧ j % 2 = 0 then
            ∑ m ∈ Finset.range (n + 1),
              if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
          else 0) =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          if 1 ≤ j ∧ j % 2 = 0 then
            if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
          else 0 := Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpull :
        (∑ j ∈ Finset.range (n + 1),
          if 1 ≤ j ∧ j % 2 = 0 then
            if j ≤ m then a m * ((m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2)) else 0
          else 0) =
        ∑ j ∈ Finset.range (n + 1),
          a m * (if 2 ≤ j ∧ j % 2 = 0 ∧ j ≤ m then (m.choose j : ℝ) * h ^ (m - j) * x ^ (j - 2) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : 1 ≤ j <;> by_cases h0 : j % 2 = 0
      · have h2 : 2 ≤ j := by omega
        by_cases hm : j ≤ m
        · simp [h1, h0, h2, hm]; try ring
        · simp [h1, h0, h2, hm]
      · simp [h0]
      · simp [show ¬ (2 ≤ j) by omega, h1]
      · simp [h0]
    rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hjm]
    · intro j _ hjnot
      have hjm : ¬ (j ≤ m) := by simp only [Finset.mem_range, not_lt] at hjnot; exact not_le.mpr hjnot
      simp [hjm]

/-! #### `accumS3Center` Soundness -/

private noncomputable def accumS3CenterR : ℕ → List ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ
  | _, [], _, _, _, cmid, amid => (cmid, amid)
  | k, c :: rest, xOdd, xEven, x2, cmid, amid =>
    if k % 2 == 1 then
      accumS3CenterR (k + 1) rest (xOdd * x2) xEven x2 (cmid + c * xOdd) amid
    else
      accumS3CenterR (k + 1) rest xOdd (xEven * x2) x2 cmid (amid - c * xEven)

private lemma accumS3Center_ok {k : ℕ} {cs : List Ball48} {xOdd xEven x2 cmid amid : Ball48}
    (hok : (accumS3Center k cs xOdd xEven x2 cmid amid).1.ok = true ∧
      (accumS3Center k cs xOdd xEven x2 cmid amid).2.ok = true) :
    cmid.ok = true ∧ amid.ok = true := by
  induction cs generalizing k xOdd xEven cmid amid with
  | nil => exact hok
  | cons c rest ih =>
    simp only [accumS3Center] at hok
    by_cases hodd : (k % 2 == 1) = true
    · simp only [hodd, ↓reduceIte] at hok
      have hrec := ih hok
      exact ⟨(bAdd_ok hrec.1).1, hrec.2⟩
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok
      have hrec := ih hok
      exact ⟨hrec.1, (bSub_ok hrec.2).1⟩

private lemma accumS3Center_sound {k : ℕ} {cs : List Ball48} {rs : List ℝ}
    {xOddB xEvenB x2B cmidB amidB : Ball48} {xOdd xEven x2 cmid amid : ℝ}
    (hcs : List.Forall₂ Ball48.contains cs rs)
    (hxo : xOddB.ok = true → xOddB.contains xOdd)
    (hxe : xEvenB.ok = true → xEvenB.contains xEven)
    (hx2 : x2B.contains x2) (hcm : cmidB.contains cmid) (ham : amidB.contains amid)
    (hok : (accumS3Center k cs xOddB xEvenB x2B cmidB amidB).1.ok = true ∧
      (accumS3Center k cs xOddB xEvenB x2B cmidB amidB).2.ok = true) :
    (accumS3Center k cs xOddB xEvenB x2B cmidB amidB).1.contains
      (accumS3CenterR k rs xOdd xEven x2 cmid amid).1 ∧
    (accumS3Center k cs xOddB xEvenB x2B cmidB amidB).2.contains
      (accumS3CenterR k rs xOdd xEven x2 cmid amid).2 ∧
    (∀ b ∈ cs, b.ok = true) := by
  induction hcs generalizing k xOddB xEvenB cmidB amidB xOdd xEven cmid amid with
  | nil => exact ⟨hcm, ham, fun _ h => by simp at h⟩
  | @cons c r rest rs' hc hrest ih =>
    simp only [accumS3Center, accumS3CenterR] at hok ⊢
    by_cases hodd : (k % 2 == 1) = true
    · simp only [hodd, ↓reduceIte] at hok ⊢
      have hrecOk := accumS3Center_ok hok
      have hadd := bAdd_ok hrecOk.1
      have hmul := bMul_ok hadd.2
      have hcm' := bAdd_sound hcm (bMul_sound hc (hxo hmul.2) hadd.2) hrecOk.1
      have hxo' : (bMul xOddB x2B).ok = true → (bMul xOddB x2B).contains (xOdd * x2) :=
        fun hm => bMul_sound (hxo (bMul_ok hm).1) hx2 hm
      have hrec := ih hxo' hxe hcm' ham hok
      refine ⟨hrec.1, hrec.2.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hmul.1
      · exact hrec.2.2 b hb'
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hrecOk := accumS3Center_ok hok
      have hsub := bSub_ok hrecOk.2
      have hmul := bMul_ok hsub.2
      have ham' := bSub_sound ham (bMul_sound hc (hxe hmul.2) hsub.2) hrecOk.2
      have hxe' : (bMul xEvenB x2B).ok = true → (bMul xEvenB x2B).contains (xEven * x2) :=
        fun hm => bMul_sound (hxe (bMul_ok hm).1) hx2 hm
      have hrec := ih hxo hxe' hcm ham' hok
      refine ⟨hrec.1, hrec.2.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hmul.1
      · exact hrec.2.2 b hb'

private lemma accumS3CenterR_eq_sum {a : ℕ → ℝ} {k : ℕ} {rest : List ℝ} {x cmid amid : ℝ}
    (hk : 1 ≤ k) (hrest : ∀ j < rest.length, rest.getD j 0 = a (k + j)) :
    ((accumS3CenterR k rest (x ^ (2 * (k / 2))) (x ^ (2 * ((k - 1) / 2))) (x ^ 2) cmid amid).1 =
      cmid + ∑ j ∈ Finset.range rest.length,
        if (k + j) % 2 = 1 then a (k + j) * x ^ (k + j - 1) else 0) ∧
    ((accumS3CenterR k rest (x ^ (2 * (k / 2))) (x ^ (2 * ((k - 1) / 2))) (x ^ 2) cmid amid).2 =
      amid - ∑ j ∈ Finset.range rest.length,
        if (k + j) % 2 = 0 then a (k + j) * x ^ (k + j - 2) else 0) := by
  induction rest generalizing k cmid amid with
  | nil => simp [accumS3CenterR]
  | cons c rest ih =>
    simp only [accumS3CenterR, List.length_cons]
    have hc : c = a k := by simpa using hrest 0 (by simp)
    have hrest' : ∀ j < rest.length, rest.getD j 0 = a ((k + 1) + j) := fun j hj => by
      have h := hrest (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
    by_cases hodd : k % 2 = 1
    · have hoddB : (k % 2 == 1) = true := by simp [hodd]
      simp only [hoddB, ↓reduceIte]
      have hxOdd_pow : x ^ (2 * (k / 2)) * x ^ 2 = x ^ (2 * ((k + 1) / 2)) := by
        rw [← pow_add]; congr 1; omega
      have hxEven_pow : x ^ (2 * ((k - 1) / 2)) = x ^ (2 * (((k + 1) - 1) / 2)) := by
        congr 1; omega
      have hxk : 2 * (k / 2) = k - 1 := by omega
      rw [hxOdd_pow, hxEven_pow]
      have hrec := ih (k := k + 1) (cmid := cmid + c * x ^ (2 * (k / 2))) (amid := amid)
        (by omega) hrest'
      refine ⟨?_, ?_⟩
      · rw [hrec.1, Finset.sum_range_succ', hxk, hc]
        simp only [Nat.add_zero, hodd, ↓reduceIte]
        have heq : ∑ j ∈ Finset.range rest.length,
            (if (k + 1 + j) % 2 = 1 then a (k + 1 + j) * x ^ (k + 1 + j - 1) else 0) =
            ∑ j ∈ Finset.range rest.length,
            (if (k + (j + 1)) % 2 = 1 then a (k + (j + 1)) * x ^ (k + (j + 1) - 1) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [show k + 1 + j = k + (j + 1) by omega]
        rw [heq]; ring
      · rw [hrec.2, Finset.sum_range_succ']
        simp only [Nat.add_zero, hodd, one_ne_zero, ↓reduceIte, add_zero]
        have heq : ∑ j ∈ Finset.range rest.length,
            (if (k + 1 + j) % 2 = 0 then a (k + 1 + j) * x ^ (k + 1 + j - 2) else 0) =
            ∑ j ∈ Finset.range rest.length,
            (if (k + (j + 1)) % 2 = 0 then a (k + (j + 1)) * x ^ (k + (j + 1) - 2) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [show k + 1 + j = k + (j + 1) by omega]
        rw [heq]
    · have heven : k % 2 = 0 := by omega
      have hoddB : (k % 2 == 1) = false := by simp [heven]
      simp only [hoddB, Bool.false_eq_true, ↓reduceIte]
      have hxOdd_pow : x ^ (2 * (k / 2)) = x ^ (2 * ((k + 1) / 2)) := by
        congr 1; omega
      have hxEven_pow : x ^ (2 * ((k - 1) / 2)) * x ^ 2 = x ^ (2 * (((k + 1) - 1) / 2)) := by
        rw [← pow_add]; congr 1; omega
      have hxk : 2 * ((k - 1) / 2) = k - 2 := by omega
      rw [hxOdd_pow, hxEven_pow]
      have hrec := ih (k := k + 1) (cmid := cmid) (amid := amid - c * x ^ (2 * ((k - 1) / 2)))
        (by omega) hrest'
      refine ⟨?_, ?_⟩
      · rw [hrec.1, Finset.sum_range_succ']
        simp only [Nat.add_zero, heven, zero_ne_one, ↓reduceIte, add_zero]
        apply congrArg (fun t : ℝ => cmid + t)
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [show k + 1 + j = k + (j + 1) by omega]
      · rw [hrec.2, Finset.sum_range_succ', hxk, hc]
        simp only [Nat.add_zero, heven, ↓reduceIte]
        have heq : ∑ j ∈ Finset.range rest.length,
            (if (k + 1 + j) % 2 = 0 then a (k + 1 + j) * x ^ (k + 1 + j - 2) else 0) =
            ∑ j ∈ Finset.range rest.length,
            (if (k + (j + 1)) % 2 = 0 then a (k + (j + 1)) * x ^ (k + (j + 1) - 2) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [show k + 1 + j = k + (j + 1) by omega]
        rw [heq]; ring

private lemma accumS3CenterR_eq_dd {c0 : ℝ} {tail : List ℝ} {n : ℕ}
    (hlen : (c0 :: tail).length = n + 1) (x : ℝ) :
    let a := fun k => (c0 :: tail).getD k 0
    accumS3CenterR 1 tail 1 1 (x ^ 2) 0 0 = (ddC a n 0 x, ddA a n 0 x) := by
  intro a
  have htlen : tail.length = n := by simp only [List.length_cons] at hlen; omega
  have hrest : ∀ j < tail.length, tail.getD j 0 = a (1 + j) := fun j _ => by
    simp [a, Nat.add_comm 1 j]
  have heq := accumS3CenterR_eq_sum (a := a) (k := 1) (rest := tail) (x := x) (cmid := 0) (amid := 0)
    le_rfl hrest
  simp only [show 2 * (1 / 2) = 0 by decide, pow_zero] at heq
  apply Prod.ext
  · rw [heq.1, zero_add, htlen]
    unfold ddC
    have hshift :
        (∑ j ∈ Finset.range n, if (1 + j) % 2 = 1 then a (1 + j) * x ^ (1 + j - 1) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n + 1),
            a m * (if k % 2 = 1 ∧ k ≤ m then (m.choose k : ℝ) * (0 : ℝ) ^ (m - k) * x ^ (k - 1) else 0) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mod, zero_ne_one, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hj1 : j + 1 = 1 + j := by omega
      rw [hj1]
      have hsingle : ∀ m ∈ Finset.range (n + 1),
          a m * (if (1 + j) % 2 = 1 ∧ 1 + j ≤ m then (m.choose (1 + j) : ℝ) * (0 : ℝ) ^ (m - (1 + j)) * x ^ (1 + j - 1) else 0) =
          if m = 1 + j then (if (1 + j) % 2 = 1 then a (1 + j) * x ^ (1 + j - 1) else 0) else 0 := by
        intro m _
        by_cases hm : m = 1 + j
        · subst hm; simp [Nat.choose_self]
        · by_cases hle : 1 + j ≤ m
          · have hpos : m - (1 + j) ≠ 0 := by omega
            simp [hm, hle, zero_pow hpos]
          · simp [hm, hle]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
      simp [show 1 + j < n + 1 by omega]
    rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hkm]
    · intro k _ hknot
      have hkm : ¬ (k ≤ m) := by simp only [Finset.mem_range, not_lt] at hknot; exact not_le.mpr hknot
      simp [hkm]
  · rw [heq.2, zero_sub, htlen]
    unfold ddA
    congr 1
    have hshift :
        (∑ j ∈ Finset.range n, if (1 + j) % 2 = 0 then a (1 + j) * x ^ (1 + j - 2) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n + 1),
            a m * (if (2 ≤ k ∧ k % 2 = 0) ∧ k ≤ m then (m.choose k : ℝ) * (0 : ℝ) ^ (m - k) * x ^ (k - 2) else 0) := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by omega, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hj1 : j + 1 = 1 + j := by omega
      rw [hj1]
      rcases j with _ | j
      · simp
      · have h2 : 2 ≤ 1 + (j + 1) := by omega
        have hsingle : ∀ m ∈ Finset.range (n + 1),
            a m * (if (2 ≤ 1 + (j + 1) ∧ (1 + (j + 1)) % 2 = 0) ∧ 1 + (j + 1) ≤ m then
              (m.choose (1 + (j + 1)) : ℝ) * (0 : ℝ) ^ (m - (1 + (j + 1))) * x ^ (1 + (j + 1) - 2) else 0) =
            if m = 1 + (j + 1) then (if (1 + (j + 1)) % 2 = 0 then a (1 + (j + 1)) * x ^ (1 + (j + 1) - 2) else 0) else 0 := by
          intro m _
          by_cases hm : m = 1 + (j + 1)
          · subst hm; simp [h2, Nat.choose_self]
          · by_cases hle : 1 + (j + 1) ≤ m
            · have hpos : m - (1 + (j + 1)) ≠ 0 := by omega
              simp [hm, hle, zero_pow hpos]
            · simp [hm, hle]
        rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
        simp [show 1 + (j + 1) < n + 1 by omega]
    rw [hshift, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hkm]
    · intro k _ hknot
      have hkm : ¬ (k ≤ m) := by simp only [Finset.mem_range, not_lt] at hknot; exact not_le.mpr hknot
      simp [hkm]

/-! #### Equivalence of Shifted `ddC`/`ddA` with `CcIII`/`AcIII` -/

private lemma continuous_ddC (a : ℕ → ℝ) (n : ℕ) (h : ℝ) : Continuous (ddC a n h) := by
  unfold ddC
  refine continuous_sum_range fun m => continuous_const.mul (continuous_sum_range fun j => ?_)
  split_ifs
  · exact continuous_const.mul (continuous_pow _)
  · exact continuous_const

private lemma continuous_ddA (a : ℕ → ℝ) (n : ℕ) (h : ℝ) : Continuous (ddA a n h) := by
  unfold ddA
  refine Continuous.neg (continuous_sum_range fun m => continuous_const.mul (continuous_sum_range fun j => ?_))
  split_ifs
  · exact continuous_const.mul (continuous_pow _)
  · exact continuous_const

private lemma ddC_taylorShift_eq_CcIII (c : CellIII) (mc h x : ℝ) :
    let tbR := taylorShiftR mc (bCoefsReal c)
    ddC (fun k => tbR.getD k 0) 16 h x = CcIII c (mc + h) x := by
  intro tbR
  have hlen : tbR.length = 16 + 1 := by
    simp [tbR, taylorShiftR_length, bCoefsReal]
  have hQ : ∀ u : ℝ, polyEval (fun k => tbR.getD k 0) 16 u = BhatIII c (mc + u) := by
    intro u
    rw [← evalPolyL_eq_polyEval hlen, evalPolyL_taylorShiftR, evalPolyL_bCoefsReal]
  have h2x : ∀ t : ℝ, 2 * t * ddC (fun k => tbR.getD k 0) 16 h t = 2 * t * CcIII c (mc + h) t := by
    intro t
    have h1 := (polyEval_add_and_sub (fun k => tbR.getD k 0) 16 h t).1
    have h2 := (polyEval_add_and_sub (fun k => tbR.getD k 0) 16 h t).2
    have h3 := Bhat_addIII c (mc + h) t
    have h4 := Bhat_subIII c (mc + h) t
    rw [hQ (h + t)] at h1
    rw [hQ (h - t)] at h2
    rw [show mc + (h + t) = mc + h + t by ring] at h1
    rw [show mc + (h - t) = mc + h - t by ring] at h2
    linarith
  by_cases hx0 : x = 0
  · subst hx0
    let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hne : ∀ k : ℕ, 2 * seq k ≠ 0 := fun k => by positivity
    have hseq : ∀ k : ℕ, ddC (fun j => tbR.getD j 0) 16 h (seq k) = CcIII c (mc + h) (seq k) :=
      fun k => mul_left_cancel₀ (hne k) (h2x (seq k))
    have htend : Filter.Tendsto seq Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcontL : Continuous (ddC (fun j => tbR.getD j 0) 16 h) := continuous_ddC _ 16 h
    have hcontR : Continuous (CcIII c (mc + h)) := by
      change Continuous (ddC (fun j => bcoefIII c j) 16 (mc + h))
      exact continuous_ddC _ 16 (mc + h)
    have hl : Filter.Tendsto (fun k => CcIII c (mc + h) (seq k)) Filter.atTop
        (nhds (ddC (fun j => tbR.getD j 0) 16 h 0)) :=
      ((hcontL.continuousAt.tendsto).comp htend).congr (fun k => hseq k)
    have hr : Filter.Tendsto (fun k => CcIII c (mc + h) (seq k)) Filter.atTop
        (nhds (CcIII c (mc + h) 0)) :=
      (hcontR.continuousAt.tendsto).comp htend
    exact tendsto_nhds_unique hl hr
  · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hx0) (h2x x)

private lemma ddA_taylorShift_eq_AcIII (c : CellIII) (mc h x : ℝ) :
    let tbR := taylorShiftR mc (bCoefsReal c)
    ddA (fun k => tbR.getD k 0) 16 h x = AcIII c (mc + h) x := by
  intro tbR
  have hlen : tbR.length = 16 + 1 := by
    simp [tbR, taylorShiftR_length, bCoefsReal]
  have hQ : ∀ u : ℝ, polyEval (fun k => tbR.getD k 0) 16 u = BhatIII c (mc + u) := by
    intro u
    rw [← evalPolyL_eq_polyEval hlen, evalPolyL_taylorShiftR, evalPolyL_bCoefsReal]
  have h2x : ∀ t : ℝ, 2 * t ^ 2 * ddA (fun k => tbR.getD k 0) 16 h t = 2 * t ^ 2 * AcIII c (mc + h) t := by
    intro t
    have h1 := (polyEval_add_and_sub (fun k => tbR.getD k 0) 16 h t).1
    have h2 := (polyEval_add_and_sub (fun k => tbR.getD k 0) 16 h t).2
    have h3 := Bhat_addIII c (mc + h) t
    have h4 := Bhat_subIII c (mc + h) t
    rw [hQ (h + t), hQ h] at h1
    rw [hQ (h - t), hQ h] at h2
    rw [show mc + (h + t) = mc + h + t by ring] at h1
    rw [show mc + (h - t) = mc + h - t by ring] at h2
    linarith
  by_cases hx0 : x = 0
  · subst hx0
    let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hne : ∀ k : ℕ, 2 * (seq k) ^ 2 ≠ 0 := fun k => by positivity
    have hseq : ∀ k : ℕ, ddA (fun j => tbR.getD j 0) 16 h (seq k) = AcIII c (mc + h) (seq k) :=
      fun k => mul_left_cancel₀ (hne k) (h2x (seq k))
    have htend : Filter.Tendsto seq Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcontL : Continuous (ddA (fun j => tbR.getD j 0) 16 h) := continuous_ddA _ 16 h
    have hcontR : Continuous (AcIII c (mc + h)) := by
      change Continuous (ddA (fun j => bcoefIII c j) 16 (mc + h))
      exact continuous_ddA _ 16 (mc + h)
    have hl : Filter.Tendsto (fun k => AcIII c (mc + h) (seq k)) Filter.atTop
        (nhds (ddA (fun j => tbR.getD j 0) 16 h 0)) :=
      ((hcontL.continuousAt.tendsto).comp htend).congr (fun k => hseq k)
    have hr : Filter.Tendsto (fun k => AcIII c (mc + h) (seq k)) Filter.atTop
        (nhds (AcIII c (mc + h) 0)) :=
      (hcontR.continuousAt.tendsto).comp htend
    exact tendsto_nhds_unique hl hr
  · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx0)) (h2x x)

/-! ### 3. `A2SoundVal`, `hornerH1`, `accumS3A2V7`, `b4mB`, `b4mA2` -/

/-- Existential-derivative wrapper for `A2Sound` so nested AD composition avoids manual derivative formulas. -/
def A2SoundVal (a : A2) (B : ℝ × ℝ → Prop) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ fx fy, A2Sound a B f fx fy

private lemma A2SoundVal.const {c : Ball48} {B : ℝ × ℝ → Prop} {k : ℝ} (hc : c.contains k) :
    A2SoundVal (A2.const c) B (fun _ => k) :=
  ⟨_, _, A2Sound.const hc⟩

private lemma A2SoundVal.varX {bx : Ball48} :
    A2SoundVal (A2.varX bx) (fun p => bx.contains p.1) Prod.fst :=
  ⟨_, _, A2Sound.varX⟩

private lemma A2SoundVal.varY {by_ : Ball48} :
    A2SoundVal (A2.varY by_) (fun p => by_.contains p.2) Prod.snd :=
  ⟨_, _, A2Sound.varY⟩

private lemma A2SoundVal.mono {a : A2} {B B' : ℝ × ℝ → Prop} {f : ℝ × ℝ → ℝ}
    (ha : A2SoundVal a B' f) (hsub : ∀ p, B p → B' p) : A2SoundVal a B f :=
  let ⟨_, _, h⟩ := ha
  ⟨_, _, h.mono hsub⟩

private lemma A2SoundVal.congr {a : A2} {B : ℝ × ℝ → Prop} {f f' : ℝ × ℝ → ℝ}
    (ha : A2SoundVal a B f) (hf : ∀ p, B p → f p = f' p) : A2SoundVal a B f' :=
  let ⟨fx, fy, h⟩ := ha
  ⟨fx, fy, h.congr hf (fun _ _ => rfl) (fun _ _ => rfl)⟩

private lemma A2SoundVal.add {a b : A2} {B : ℝ × ℝ → Prop} {f g : ℝ × ℝ → ℝ}
    (ha : A2SoundVal a B f) (hb : A2SoundVal b B g)
    (hdx : (A2.add a b).dx.ok = true) (hdy : (A2.add a b).dy.ok = true) :
    A2SoundVal (A2.add a b) B (fun p => f p + g p) :=
  let ⟨_, _, ha'⟩ := ha
  let ⟨_, _, hb'⟩ := hb
  ⟨_, _, ha'.add hb' hdx hdy⟩

private lemma A2SoundVal.sub {a b : A2} {B : ℝ × ℝ → Prop} {f g : ℝ × ℝ → ℝ}
    (ha : A2SoundVal a B f) (hb : A2SoundVal b B g)
    (hdx : (A2.sub a b).dx.ok = true) (hdy : (A2.sub a b).dy.ok = true) :
    A2SoundVal (A2.sub a b) B (fun p => f p - g p) :=
  let ⟨_, _, ha'⟩ := ha
  let ⟨_, _, hb'⟩ := hb
  ⟨_, _, ha'.sub hb' hdx hdy⟩

private lemma A2SoundVal.addBall {a : A2} {c : Ball48} {B : ℝ × ℝ → Prop} {f : ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A2SoundVal a B f) (hc : c.contains k) :
    A2SoundVal (A2.addBall a c) B (fun p => f p + k) :=
  let ⟨_, _, ha'⟩ := ha
  ⟨_, _, ha'.addBall hc⟩

private lemma A2SoundVal.subBall {c : Ball48} {a : A2} {B : ℝ × ℝ → Prop} {f : ℝ × ℝ → ℝ} {k : ℝ}
    (hc : c.contains k) (ha : A2SoundVal a B f)
    (hdx : (A2.subBall c a).dx.ok = true) (hdy : (A2.subBall c a).dy.ok = true) :
    A2SoundVal (A2.subBall c a) B (fun p => k - f p) :=
  let ⟨_, _, ha'⟩ := ha
  ⟨_, _, ha'.subBall hc hdx hdy⟩

private lemma A2SoundVal.scaleBall {a : A2} {c : Ball48} {B : ℝ × ℝ → Prop} {f : ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A2SoundVal a B f) (hc : c.contains k)
    (hdx : (A2.scaleBall a c).dx.ok = true) (hdy : (A2.scaleBall a c).dy.ok = true) :
    A2SoundVal (A2.scaleBall a c) B (fun p => f p * k) :=
  let ⟨_, _, ha'⟩ := ha
  ⟨_, _, ha'.scaleBall hc hdx hdy⟩

private lemma A2SoundVal.mul {a b : A2} {B : ℝ × ℝ → Prop} {f g : ℝ × ℝ → ℝ}
    (ha : A2SoundVal a B f) (hb : A2SoundVal b B g)
    (hdx : (A2.mul a b).dx.ok = true) (hdy : (A2.mul a b).dy.ok = true) :
    A2SoundVal (A2.mul a b) B (fun p => f p * g p) :=
  let ⟨_, _, ha'⟩ := ha
  let ⟨_, _, hb'⟩ := hb
  ⟨_, _, ha'.mul hb' hdx hdy⟩

private lemma A2SoundVal.sq {a : A2} {B : ℝ × ℝ → Prop} {f : ℝ × ℝ → ℝ}
    (ha : A2SoundVal a B f)
    (hdx : (A2.sq a).dx.ok = true) (hdy : (A2.sq a).dy.ok = true) :
    A2SoundVal (A2.sq a) B (fun p => f p * f p) :=
  let ⟨_, _, ha'⟩ := ha
  ⟨_, _, ha'.sq hdx hdy⟩

private lemma hv_contains {m : Ball48} {x : ℝ} (hm : m.contains x) :
    ({ mid := O48, rad := m.rad, ok := true } : Ball48).contains (x - m.centerVal) := by
  rw [Ball48.contains_iff_abs]
  refine ⟨rfl, ?_⟩
  have hS : (S48 : ℝ) ≠ 0 := s48_ne_zero
  have hrad := ((Ball48.contains_iff_abs m x).mp hm).2
  have hEq : (x - m.centerVal) * (S48 : ℝ) - (((O48 : ℕ) : ℝ) - ((O48 : ℕ) : ℝ)) =
      x * (S48 : ℝ) - ((m.mid : ℝ) - ((O48 : ℕ) : ℝ)) := by
    unfold Ball48.centerVal
    field_simp [hS]
    ring
  change |((x - m.centerVal) * (S48 : ℝ) - (((O48 : ℕ) : ℝ) - ((O48 : ℕ) : ℝ)))| ≤ (m.rad : ℝ)
  rw [hEq]
  exact hrad

private lemma hornerH1_ok {cs : List Ball48} {hv hdx : Ball48}
    (hvok : (hornerH1 cs hv hdx).v.ok = true)
    (hdxok : (hornerH1 cs hv hdx).dx.ok = true) :
    ∀ b ∈ cs, b.ok = true := by
  induction cs with
  | nil => intro _ h; simp at h
  | cons c cs ih =>
    simp only [hornerH1, List.foldr_cons, A1.mulH] at hvok hdxok
    have hadd := bAdd_ok hvok
    have hmul1 := bMul_ok hadd.1
    have hdx_add := bAdd_ok hdxok
    have hmul2 := bMul_ok hdx_add.1
    have hrec := ih hmul1.1 hmul2.1
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hadd.2
    · exact hrec b hb'

private lemma hornerH1_sound {cs : List Ball48} {rs : List ℝ} {mBox : Ball48}
    {B : ℝ × ℝ → Prop} (hBm : ∀ p, B p → mBox.contains p.1)
    (hcs : List.Forall₂ Ball48.contains cs rs)
    (hvok : (hornerH1 cs { mid := O48, rad := mBox.rad, ok := true } b1).v.ok = true)
    (hdxok : (hornerH1 cs { mid := O48, rad := mBox.rad, ok := true } b1).dx.ok = true) :
    A2SoundVal (hornerH1 cs { mid := O48, rad := mBox.rad, ok := true } b1) B
      (fun p => evalPolyL rs (p.1 - mBox.centerVal)) := by
  let hv : Ball48 := { mid := O48, rad := mBox.rad, ok := true }
  change A2SoundVal (hornerH1 cs hv b1) B (fun p => evalPolyL rs (p.1 - mBox.centerVal))
  induction hcs with
  | nil =>
    change A2SoundVal (A2.const b0) B (fun _ => 0)
    exact A2SoundVal.const b0_contains
  | @cons c r cs' rs' hc hcs' ih =>
    simp only [hornerH1, List.foldr_cons, A1.mulH] at hvok hdxok ⊢
    have hadd := bAdd_ok hvok
    have hmul1 := bMul_ok hadd.1
    have hdx_add := bAdd_ok hdxok
    have hmul2 := bMul_ok hdx_add.1
    obtain ⟨fx, fy, ih'⟩ := ih hmul1.1 hmul2.1
    refine ⟨fun p => fx p * (p.1 - mBox.centerVal) + evalPolyL rs' (p.1 - mBox.centerVal) * 1,
      fun _ => 0, ?_⟩
    refine {
      dxOk  := hdxok
      dyOk  := rfl
      val   := fun hv' p hp => by
        have hv1 := (bAdd_ok hv').1
        have hv2 := (bMul_ok hv1).1
        have hs := bAdd_sound
          (bMul_sound (ih'.val hv2 p hp) (hv_contains (hBm p hp)) hv1) hc hv'
        change (bAdd (bMul (hornerH1 cs' hv b1).v hv) c).contains
          (evalPolyL (r :: rs') (p.1 - mBox.centerVal))
        rw [evalPolyL, add_comm, mul_comm]
        exact hs
      dx    := fun p hp =>
        bAdd_sound
          (bMul_sound (ih'.dx p hp) (hv_contains (hBm p hp)) hdx_add.1)
          (bMul_sound (ih'.val hmul1.1 p hp) b1_contains hdx_add.2)
          hdxok
      dy    := fun _ _ => b0_contains
      cont  := fun p0 p1 hseg => by
        have hlin : ContinuousOn (fun s => (seg2 p0 p1 s).1 - mBox.centerVal) (Set.Icc 0 1) := by
          dsimp [seg2]; fun_prop
        exact continuousOn_const.add (hlin.mul (ih'.cont p0 p1 hseg))
      deriv := fun p0 p1 hseg t ht => by
        have hfy0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, fy (seg2 p0 p1 s) = 0 := fun s hs =>
          b0_contains_iff.mp (ih'.dy _ (hseg s hs))
        have hd_ih := ih'.deriv p0 p1 hseg t ht
        have hqt := hseg t (Set.Ioo_subset_Icc_self ht)
        have hfy_t := hfy0 t (Set.Ioo_subset_Icc_self ht)
        rw [hfy_t, zero_mul, add_zero] at hd_ih
        have hlin : HasDerivAt (fun s => (seg2 p0 p1 s).1 - mBox.centerVal) (1 * (p1.1 - p0.1)) t := by
          dsimp [seg2]
          have h := ((hasDerivAt_const t p0.1).add ((hasDerivAt_id t).mul_const (p1.1 - p0.1))).sub_const
            mBox.centerVal
          exact h.congr_deriv (by ring)
        have hmul_d := hlin.mul hd_ih
        have hsum_d := (hasDerivAt_const t r).add hmul_d
        refine hsum_d.congr_deriv ?_
        ring
    }

private lemma accumS3A2V7_ok {fuel k : ℕ} {cur : List Ball48} {hv hdx : Ball48}
    {xOdd xEven x2Ad cmid amid : A2}
    (hok : (accumS3A2V7 fuel k cur hv hdx xOdd xEven x2Ad cmid amid).1.v.ok = true ∧
      (accumS3A2V7 fuel k cur hv hdx xOdd xEven x2Ad cmid amid).1.dx.ok = true ∧
      (accumS3A2V7 fuel k cur hv hdx xOdd xEven x2Ad cmid amid).1.dy.ok = true ∧
      (accumS3A2V7 fuel k cur hv hdx xOdd xEven x2Ad cmid amid).2.v.ok = true ∧
      (accumS3A2V7 fuel k cur hv hdx xOdd xEven x2Ad cmid amid).2.dx.ok = true ∧
      (accumS3A2V7 fuel k cur hv hdx xOdd xEven x2Ad cmid amid).2.dy.ok = true) :
    cmid.v.ok = true ∧ cmid.dx.ok = true ∧ cmid.dy.ok = true ∧
    amid.v.ok = true ∧ amid.dx.ok = true ∧ amid.dy.ok = true := by
  induction fuel generalizing k cur xOdd xEven cmid amid with
  | zero => exact hok
  | succ fuel ih =>
    cases cur with
    | nil => exact hok
    | cons _ cur' =>
      cases cur' with
      | nil => exact hok
      | cons z zs =>
        simp only [accumS3A2V7] at hok
        by_cases hodd : (k % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at hok
          have hrec := ih hok
          exact ⟨(bAdd_ok hrec.1).1, (bAdd_ok hrec.2.1).1, (bAdd_ok hrec.2.2.1).1,
            hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok
          have hrec := ih hok
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1,
            (bSub_ok hrec.2.2.2.1).1, (bSub_ok hrec.2.2.2.2.1).1, (bSub_ok hrec.2.2.2.2.2).1⟩

private lemma A2_mul_ok_inv {a b : A2}
    (hv : (A2.mul a b).v.ok = true) (hdx : (A2.mul a b).dx.ok = true) (hdy : (A2.mul a b).dy.ok = true) :
    (a.v.ok = true ∧ a.dx.ok = true ∧ a.dy.ok = true) ∧
    (b.v.ok = true ∧ b.dx.ok = true ∧ b.dy.ok = true) := by
  have h1 := bMul_ok hv
  have h2 := bAdd_ok hdx
  have h3 := bMul_ok h2.1
  have h4 := bMul_ok h2.2
  have h5 := bAdd_ok hdy
  have h6 := bMul_ok h5.1
  have h7 := bMul_ok h5.2
  exact ⟨⟨h1.1, h3.1, h6.1⟩, ⟨h1.2, h4.2, h7.2⟩⟩

private lemma accumS3A2V7_sound {fuel k : ℕ} {cur : List Ball48} {curR : List ℝ}
    {mBox : Ball48} {B : ℝ × ℝ → Prop} (hBm : ∀ p, B p → mBox.contains p.1)
    {xOddB xEvenB x2Ad cmidB amidB : A2}
    {xOdd xEven x2 cmid amid : ℝ × ℝ → ℝ}
    (hcur : List.Forall₂ Ball48.contains cur curR)
    (hxo : xOddB.v.ok = true → xOddB.dx.ok = true → xOddB.dy.ok = true → A2SoundVal xOddB B xOdd)
    (hxe : xEvenB.v.ok = true → xEvenB.dx.ok = true → xEvenB.dy.ok = true → A2SoundVal xEvenB B xEven)
    (hx2 : A2SoundVal x2Ad B x2)
    (hcm : A2SoundVal cmidB B cmid) (ham : A2SoundVal amidB B amid)
    (hok : (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).1.v.ok = true ∧
      (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).1.dx.ok = true ∧
      (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).1.dy.ok = true ∧
      (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).2.v.ok = true ∧
      (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).2.dx.ok = true ∧
      (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).2.dy.ok = true) :
    A2SoundVal (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).1 B
      (fun p => (accumS3BoxR fuel k curR (p.1 - mBox.centerVal)
        (xOdd p) (xEven p) (x2 p) (cmid p) (amid p)).1) ∧
    A2SoundVal (accumS3A2V7 fuel k cur { mid := O48, rad := mBox.rad, ok := true } b1
        xOddB xEvenB x2Ad cmidB amidB).2 B
      (fun p => (accumS3BoxR fuel k curR (p.1 - mBox.centerVal)
        (xOdd p) (xEven p) (x2 p) (cmid p) (amid p)).2) := by
  induction fuel generalizing k cur curR xOddB xEvenB cmidB amidB xOdd xEven cmid amid with
  | zero => exact ⟨hcm, ham⟩
  | succ fuel ih =>
    cases hcur with
    | nil => exact ⟨hcm, ham⟩
    | @cons c0 r0 cur' rs' _ hcur' =>
      cases hcur' with
      | nil => exact ⟨hcm, ham⟩
      | @cons c1 r1 cs rs'' hc1 hcs =>
        simp only [accumS3A2V7, accumS3BoxR] at hok ⊢
        have htail : List.Forall₂ Ball48.contains (c1 :: cs) (r1 :: rs'') :=
          List.Forall₂.cons hc1 hcs
        by_cases hodd : (k % 2 == 1) = true
        · simp only [hodd, ↓reduceIte] at hok ⊢
          have hrecOk := accumS3A2V7_ok hok
          have hadd_v := bAdd_ok hrecOk.1
          have hadd_dx := bAdd_ok hrecOk.2.1
          have hadd_dy := bAdd_ok hrecOk.2.2.1
          have hmul_ok := A2_mul_ok_inv hadd_v.2 hadd_dx.2 hadd_dy.2
          have hval_list_ok := hornerH1_ok hmul_ok.1.1 hmul_ok.1.2.1
          have hnxt := derivList_sound htail hval_list_ok
          have hval := hornerH1_sound hBm hnxt hmul_ok.1.1 hmul_ok.1.2.1
          have hxo_val := hxo hmul_ok.2.1 hmul_ok.2.2.1 hmul_ok.2.2.2
          have hcm' := A2SoundVal.add hcm (A2SoundVal.mul hval hxo_val hadd_dx.2 hadd_dy.2)
            hrecOk.2.1 hrecOk.2.2.1
          have hxo' : (A2.mul xOddB x2Ad).v.ok = true → (A2.mul xOddB x2Ad).dx.ok = true →
              (A2.mul xOddB x2Ad).dy.ok = true → A2SoundVal (A2.mul xOddB x2Ad) B (fun p => xOdd p * x2 p) :=
            fun hv hd hx =>
              let ho := A2_mul_ok_inv hv hd hx
              A2SoundVal.mul (hxo ho.1.1 ho.1.2.1 ho.1.2.2) hx2 hd hx
          exact ih hnxt hxo' hxe hcm' ham hok
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have hrecOk := accumS3A2V7_ok hok
          have hsub_v := bSub_ok hrecOk.2.2.2.1
          have hsub_dx := bSub_ok hrecOk.2.2.2.2.1
          have hsub_dy := bSub_ok hrecOk.2.2.2.2.2
          have hmul_ok := A2_mul_ok_inv hsub_v.2 hsub_dx.2 hsub_dy.2
          have hval_list_ok := hornerH1_ok hmul_ok.1.1 hmul_ok.1.2.1
          have hnxt := derivList_sound htail hval_list_ok
          have hval := hornerH1_sound hBm hnxt hmul_ok.1.1 hmul_ok.1.2.1
          have hxe_val := hxe hmul_ok.2.1 hmul_ok.2.2.1 hmul_ok.2.2.2
          have ham' := A2SoundVal.sub ham (A2SoundVal.mul hval hxe_val hsub_dx.2 hsub_dy.2)
            hrecOk.2.2.2.2.1 hrecOk.2.2.2.2.2
          have hxe' : (A2.mul xEvenB x2Ad).v.ok = true → (A2.mul xEvenB x2Ad).dx.ok = true →
              (A2.mul xEvenB x2Ad).dy.ok = true → A2SoundVal (A2.mul xEvenB x2Ad) B (fun p => xEven p * x2 p) :=
            fun hv hd hx =>
              let ho := A2_mul_ok_inv hv hd hx
              A2SoundVal.mul (hxe ho.1.1 ho.1.2.1 ho.1.2.2) hx2 hd hx
          exact ih hnxt hxo hxe' hcm ham' hok

/-! #### `b4mReal`, `b4mB`, `b4mA2` -/

/-- Piece-wise linear cap function for the 5 traps covering `[-1, 1]`. -/
noncomputable def b4mReal (trapId : ℕ) (m : ℝ) : ℝ :=
  if trapId == 0 then 1 + m
  else if trapId == 1 then 9 / 16 + m / 2
  else if trapId == 2 then 3 / 8
  else if trapId == 3 then 9 / 16 - m / 2
  else 1 - m

lemma b4mB_sound (trapId : ℕ) {mb : Ball48} {m : ℝ} (hm : mb.contains m)
    (hok : (b4mB trapId mb).ok = true) :
    (b4mB trapId mb).contains (b4mReal trapId m) := by
  rcases trapId with _ | _ | _ | _ | k
  · dsimp only [b4mB, b4mReal] at hok ⊢
    simpa [add_comm] using bAdd_sound b1_contains hm hok
  · dsimp only [b4mB, b4mReal] at hok ⊢
    have hadd := bAdd_ok hok
    have hr := bOfRat_sound 9 16 hadd.1
    have hr' : (bOfRat 9 16).contains (9 / 16 : ℝ) := by simpa using hr.2
    have hmul := bMul_sound hm b1_2_contains hadd.2
    simpa [div_eq_mul_inv] using bAdd_sound hr' hmul hok
  · dsimp only [b4mB, b4mReal] at hok ⊢
    simpa using (bOfRat_sound 3 8 hok).2
  · dsimp only [b4mB, b4mReal] at hok ⊢
    have hsub := bSub_ok hok
    have hr := bOfRat_sound 9 16 hsub.1
    have hr' : (bOfRat 9 16).contains (9 / 16 : ℝ) := by simpa using hr.2
    have hmul := bMul_sound hm b1_2_contains hsub.2
    simpa [div_eq_mul_inv] using bSub_sound hr' hmul hok
  · dsimp only [b4mB, b4mReal] at hok ⊢
    exact bSub_sound b1_contains hm hok

lemma b4mA2_sound (trapId : ℕ) {mAd : A2} {B : ℝ × ℝ → Prop} {fm : ℝ × ℝ → ℝ}
    (hm : A2SoundVal mAd B fm)
    (hdx : (b4mA2 trapId mAd).dx.ok = true)
    (hdy : (b4mA2 trapId mAd).dy.ok = true) :
    A2SoundVal (b4mA2 trapId mAd) B (fun p => b4mReal trapId (fm p)) := by
  rcases trapId with _ | _ | _ | _ | k
  · dsimp only [b4mA2, b4mReal]
    exact (hm.addBall b1_contains).congr fun p _ => by simp [b4mReal]; ring
  · dsimp only [b4mA2, b4mReal] at hdx hdy ⊢
    have h916 : (bOfRat 9 16).ok = true := by decide
    have hr : (bOfRat 9 16).contains (9 / 16 : ℝ) := by simpa using (bOfRat_sound 9 16 h916).2
    exact ((hm.scaleBall b1_2_contains hdx hdy).addBall hr).congr fun p _ => by simp [b4mReal]; ring
  · dsimp only [b4mA2, b4mReal]
    have h38 : (bOfRat 3 8).ok = true := by decide
    have hr : (bOfRat 3 8).contains (3 / 8 : ℝ) := by simpa using (bOfRat_sound 3 8 h38).2
    exact (A2SoundVal.const hr).congr fun p _ => by simp [b4mReal]
  · dsimp only [b4mA2, b4mReal] at hdx hdy ⊢
    have h916 : (bOfRat 9 16).ok = true := by decide
    have hr : (bOfRat 9 16).contains (9 / 16 : ℝ) := by simpa using (bOfRat_sound 9 16 h916).2
    have hsx : (A2.scaleBall mAd b1_2).dx.ok = true := bNeg_ok hdx
    have hsy : (A2.scaleBall mAd b1_2).dy.ok = true := bNeg_ok hdy
    exact (A2SoundVal.subBall hr (hm.scaleBall b1_2_contains hsx hsy) hdx hdy).congr
      fun p _ => by simp [b4mReal]; ring
  · dsimp only [b4mA2, b4mReal] at hdx hdy ⊢
    exact (A2SoundVal.subBall b1_contains hm hdx hdy).congr fun p _ => by simp [b4mReal]

/-! ### 4. `predS3TrapDirectV7_sound`, `predS3TrapV7_sound`, and Closure Theorems -/

private lemma chkR_direct_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hs : CellSaneIII c)
    {rB invLG cmid lhs : Ball48} {r m x : ℝ}
    (hr : rB.contains r) (hinv : invLG.contains c.LG⁻¹)
    (hcm : cmid.contains (CcIII c m x)) (hlhs : lhs.contains (closureLHSIII c m x))
    (hchk : (let kVal := bMul (bSub rB b1) invLG
             let lin := bSub b1 (bMul cmid kVal)
             let rhs := bMul (bSq lin) (bMul cp.mu (bSq (bAdd b1 rB)))
             Bool.and (bIsPos lin) (bIsPos (bSub rhs lhs))) = true) :
    0 < 1 - (r - 1) / c.LG * CcIII c m x ∧ 0 < VendIII c r m x := by
  rcases Bool.and_eq_true_iff.mp hchk with ⟨hlinP, hgapP⟩
  have hsubOk := bSub_ok (bIsPos_ok hgapP)
  have hrhsMul := bMul_ok hsubOk.1
  have hmuMul := bMul_ok hrhsMul.2
  have hlinOk := bIsPos_ok hlinP
  have hcmMul := bMul_ok (bSub_ok hlinOk).2
  have hk : (bMul (bSub rB b1) invLG).contains ((r - 1) * c.LG⁻¹) :=
    bMul_sound (bSub_sound hr b1_contains (bMul_ok hcmMul.2).1) hinv hcmMul.2
  have hcm_k : (bMul cmid (bMul (bSub rB b1) invLG)).contains (CcIII c m x * ((r - 1) * c.LG⁻¹)) :=
    bMul_sound hcm hk (bSub_ok hlinOk).2
  have hlinOk' : (bSub b1 (bMul cmid (bMul (bSub rB b1) invLG))).ok = true := hlinOk
  have hlin := bSub_sound b1_contains hcm_k hlinOk'
  have h1pr := bAdd_sound b1_contains hr (bSq_ok hmuMul.2)
  have h1prSq := bSq_sound h1pr hmuMul.2
  have hmuSq := bMul_sound hcp.mu h1prSq hrhsMul.2
  have hrhs := bMul_sound (bSq_sound hlin hrhsMul.1) hmuSq hsubOk.1
  have hgap := bSub_sound hrhs hlhs (bIsPos_ok hgapP)
  have hlinR := bIsPos_sound hlinP hlin
  have hgapR := bIsPos_sound hgapP hgap
  have hlin_eq : 1 - CcIII c m x * ((r - 1) * c.LG⁻¹) = 1 - (r - 1) / c.LG * CcIII c m x := by
    ring
  have hgap_eq : (1 - CcIII c m x * ((r - 1) * c.LG⁻¹)) * (1 - CcIII c m x * ((r - 1) * c.LG⁻¹)) *
      (c.mu * ((1 + r) * (1 + r))) - closureLHSIII c m x = VendIII c r m x := by
    unfold VendIII closureRHSIII
    ring
  rw [hlin_eq] at hlinR
  rw [hgap_eq] at hgapR
  exact ⟨hlinR, hgapR⟩

theorem predS3TrapDirectV7_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hb : BCoefsSound cp.bCoefs c) (hs : CellSaneIII c)
    (trapId : ℕ) {mb tb_ : Ball48} {m t : ℝ}
    (hm : mb.contains m) (ht : tb_.contains t)
    (hpred : predS3TrapDirectV7 cp trapId cp.rLo cp.rHi mb tb_ = true) :
    let x := t * b4mReal trapId m
    0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x := by
  dsimp only [predS3TrapDirectV7] at hpred
  rcases Bool.and_eq_true_iff.mp hpred with ⟨hLo, hHi⟩
  have hLo_gap := (Bool.and_eq_true_iff.mp hLo).2
  have hlhs_ok := (bSub_ok (bIsPos_ok hLo_gap)).2
  have hm_lhs := bMul_ok hlhs_ok
  have hq_ok := hm_lhs.2
  have hq1 := bAdd_ok hq_ok
  have hq2 := bAdd_ok hq1.1
  have hbhat_ok := hq2.1
  have htb_ok := hornerBList_ok hbhat_ok
  have hcp_ok := taylorShiftList_ok htb_ok
  have hmc : (bCenter mb).contains mb.centerVal := bCenter_contains hm.1
  have htb : List.Forall₂ Ball48.contains (taylorShiftList (bCenter mb) cp.bCoefs)
      (taylorShiftR mb.centerVal (bCoefsReal c)) :=
    taylorShiftList_sound hmc hb htb_ok
  have hxB_ok := (bMul_ok (bMul_ok hq2.2).1).1
  have h4m_ok := (bMul_ok hxB_ok).2
  have hxB := bMul_sound ht (b4mB_sound trapId hm h4m_ok) hxB_ok
  have hh := hv_contains hm
  have hbhat := hornerBList_sound htb hh hbhat_ok
  have htbR_len : (taylorShiftR mb.centerVal (bCoefsReal c)).length = 16 + 1 := by
    simp [taylorShiftR_length, bCoefsReal]
  have hbhat_eq : evalPolyL (taylorShiftR mb.centerVal (bCoefsReal c)) (m - mb.centerVal) =
      BhatIII c m := by
    rw [evalPolyL_taylorShiftR, evalPolyL_bCoefsReal]
    ring_nf
  rw [hbhat_eq] at hbhat
  have hx2B_ok := (bMul_ok (bMul_ok hq1.2).1).1
  let x2B := bSq (bMul tb_ (b4mB trapId mb))
  have hx2B := bSq_sound hxB hx2B_ok
  cases hacc : accumS3Box (taylorShiftList (bCenter mb) cp.bCoefs).length 1
      (taylorShiftList (bCenter mb) cp.bCoefs)
      { mid := O48, rad := mb.rad, ok := true } b1 b1 x2B b0 b0 with
  | mk cmid amid =>
    rw [hacc] at hLo hHi hLo_gap hlhs_ok hm_lhs hq_ok hq1 hq2
    have hacc_ok : cmid.ok = true ∧ amid.ok = true :=
      ⟨(bMul_ok (bMul_ok hq2.2).1).2, hm_lhs.1⟩
    have hacc_s := accumS3Box_sound htb hh
      (fun _ => b1_contains) (fun _ => b1_contains) hx2B b0_contains b0_contains
      (by rw [hacc]; exact hacc_ok)
    rw [hacc] at hacc_s
    have hlen_tb : (taylorShiftList (bCenter mb) cp.bCoefs).length =
        (taylorShiftR mb.centerVal (bCoefsReal c)).length := htb.length_eq
    have heq_dd := accumS3BoxR_eq_dd htbR_len (m - mb.centerVal) (t * b4mReal trapId m)
    rw [← hlen_tb] at heq_dd
    have hcm_eq : (accumS3BoxR (taylorShiftList (bCenter mb) cp.bCoefs).length 1
        (taylorShiftR mb.centerVal (bCoefsReal c)) (m - mb.centerVal) 1 1
        ((t * b4mReal trapId m) * (t * b4mReal trapId m)) 0 0).1 =
        CcIII c m (t * b4mReal trapId m) := by
      have hsq : (t * b4mReal trapId m) * (t * b4mReal trapId m) = (t * b4mReal trapId m) ^ 2 := by ring
      rw [hsq, heq_dd]
      simpa [add_sub_cancel] using ddC_taylorShift_eq_CcIII c mb.centerVal (m - mb.centerVal)
        (t * b4mReal trapId m)
    have ham_eq : (accumS3BoxR (taylorShiftList (bCenter mb) cp.bCoefs).length 1
        (taylorShiftR mb.centerVal (bCoefsReal c)) (m - mb.centerVal) 1 1
        ((t * b4mReal trapId m) * (t * b4mReal trapId m)) 0 0).2 =
        AcIII c m (t * b4mReal trapId m) := by
      have hsq : (t * b4mReal trapId m) * (t * b4mReal trapId m) = (t * b4mReal trapId m) ^ 2 := by ring
      rw [hsq, heq_dd]
      simpa [add_sub_cancel] using ddA_taylorShift_eq_AcIII c mb.centerVal (m - mb.centerVal)
        (t * b4mReal trapId m)
    have hcmid : cmid.contains (CcIII c m (t * b4mReal trapId m)) := hcm_eq ▸ hacc_s.1
    have hamid : amid.contains (AcIII c m (t * b4mReal trapId m)) := ham_eq ▸ hacc_s.2
    have hqB := bAdd_sound
      (bAdd_sound hbhat
        (bMul_sound (bMul_sound hxB hcmid (bMul_ok hq2.2).1) hcp.twoAlphaM1 hq2.2) hq1.1)
      (bMul_sound (bMul_sound hx2B hamid (bMul_ok hq1.2).1) hcp.lamM1 hq1.2) hq_ok
    have hlhs := bMul_sound hamid hqB hlhs_ok
    have hlhs_eq : AcIII c m (t * b4mReal trapId m) *
        (BhatIII c m + t * b4mReal trapId m * CcIII c m (t * b4mReal trapId m) * (2 * c.alpha - 1) +
         t * b4mReal trapId m * (t * b4mReal trapId m) * AcIII c m (t * b4mReal trapId m) * (c.Lam - 1)) =
        closureLHSIII c m (t * b4mReal trapId m) := by
      unfold closureLHSIII
      ring
    rw [hlhs_eq] at hlhs
    have hinv_ok : (bInv cp.LG).ok = true :=
      (bMul_ok (bMul_ok (bSub_ok (bIsPos_ok (Bool.and_eq_true_iff.mp hLo).1)).2).2).2
    have hinv := (bInv_sound hcp.LG hinv_ok).2
    have hR0 := chkR_direct_sound hcp hs hcp.rLo hinv hcmid hlhs hLo
    have hR1 := chkR_direct_sound hcp hs hcp.rHi hinv hcmid hlhs hHi
    exact ⟨by unfold J1III; exact hR1.1, hR0.2, hR1.2⟩

/-- Computable 4-tuple `(linCLo, gapCLo, linCHi, gapCHi)` matching `predS3TrapV7` center checks. -/
def s3CenterVals (cell : CP) (trapId : ℕ) (rLo rHi m t : Ball48) :
    Ball48 × Ball48 × Ball48 × Ball48 :=
  let mc := bCenter m
  let tc := bCenter t
  let tb := taylorShiftList mc cell.bCoefs
  let xC := bMul tc (b4mB trapId mc)
  let x2C := bSq xC
  let (bhatC, tbTail) := match tb with | [] => (b0, []) | c :: rest => (c, rest)
  let (cmidC, amidC) := accumS3Center 1 tbTail b1 b1 x2C b0 b0
  let qC := bAdd (bAdd bhatC (bMul (bMul xC cmidC) cell.twoAlphaM1))
                 (bMul (bMul x2C amidC) cell.lamM1)
  let lhsC := bMul amidC qC
  let invLG := bInv cell.LG
  let kLo := bMul (bSub rLo b1) invLG
  let kHi := bMul (bSub rHi b1) invLG
  let linCLo := bSub b1 (bMul cmidC kLo)
  let gapCLo := bSub (bMul (bSq linCLo) (bMul cell.mu (bSq (bAdd b1 rLo)))) lhsC
  let linCHi := bSub b1 (bMul cmidC kHi)
  let gapCHi := bSub (bMul (bSq linCHi) (bMul cell.mu (bSq (bAdd b1 rHi)))) lhsC
  (linCLo, gapCLo, linCHi, gapCHi)

/-- Computable per-leaf min-radius check for `predS3TrapV7` relative to its center values. -/
def s3LeafOk (cell : CP) (trapId : ℕ) (rLo rHi m t : Ball48) : Bool :=
  let c := s3CenterVals cell trapId rLo rHi m t
  let mMax := Nat.max (Nat.max c.1.mid c.2.1.mid) (Nat.max c.2.2.1.mid c.2.2.2.mid)
  let bv := if mMax ≤ O48 then 0 else (mMax - O48 + S48 - 1) / S48
  let bvS := bv * S48
  let okR (b : Ball48) := Nat.beq b.rad 0 || Nat.ble bvS (((O48 / 2) * b.rad) / S48)
  Bool.and (okR m) (okR t)

private lemma s3LeafOk_bounds {cell : CP} {trapId : ℕ} {rLo rHi m t : Ball48}
    (hok : s3LeafOk cell trapId rLo rHi m t = true) :
    let c := s3CenterVals cell trapId rLo rHi m t
    ∃ bv : ℕ,
      c.1.mid ≤ O48 + bv * S48 ∧ c.2.1.mid ≤ O48 + bv * S48 ∧
      c.2.2.1.mid ≤ O48 + bv * S48 ∧ c.2.2.2.mid ≤ O48 + bv * S48 ∧
      (m.rad = 0 ∨ bv * S48 ≤ ((O48 / 2) * m.rad) / S48) ∧
      (t.rad = 0 ∨ bv * S48 ≤ ((O48 / 2) * t.rad) / S48) := by
  dsimp only [s3LeafOk] at hok ⊢
  set c := s3CenterVals cell trapId rLo rHi m t
  set mMax := Nat.max (Nat.max c.1.mid c.2.1.mid) (Nat.max c.2.2.1.mid c.2.2.2.mid)
  set bv := if mMax ≤ O48 then 0 else (mMax - O48 + S48 - 1) / S48
  have hmax : c.1.mid ≤ mMax ∧ c.2.1.mid ≤ mMax ∧ c.2.2.1.mid ≤ mMax ∧ c.2.2.2.mid ≤ mMax := by
    refine ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hS : 0 < S48 := by unfold S48; omega
  have hbv : mMax ≤ O48 + bv * S48 := by
    by_cases hm : mMax ≤ O48
    · simp [bv, hm]
    · have hbv_eq : bv = (mMax - O48 + S48 - 1) / S48 := by simp [bv, hm]
      rw [hbv_eq]
      have hdiv := Nat.div_add_mod (mMax - O48 + S48 - 1) S48
      have hmod := Nat.mod_lt (mMax - O48 + S48 - 1) hS
      rw [Nat.mul_comm] at hdiv
      omega
  rcases Bool.and_eq_true_iff.mp hok with ⟨hmok, htok⟩
  have hrad_dec : ∀ b : Ball48, (Nat.beq b.rad 0 || Nat.ble (bv * S48) (((O48 / 2) * b.rad) / S48)) = true →
      b.rad = 0 ∨ bv * S48 ≤ ((O48 / 2) * b.rad) / S48 := by
    intro b hb
    rcases Bool.or_eq_true _ _ |>.mp hb with h0 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.le_of_ble_eq_true hle)
  exact ⟨bv, le_trans hmax.1 hbv, le_trans hmax.2.1 hbv, le_trans hmax.2.2.1 hbv, le_trans hmax.2.2.2 hbv,
    hrad_dec m hmok, hrad_dec t htok⟩

private lemma accumS3Center_tail_ok {k : ℕ} {cs : List Ball48} {xOdd xEven x2 cmid amid : Ball48}
    (hok : (accumS3Center k cs xOdd xEven x2 cmid amid).1.ok = true ∧
      (accumS3Center k cs xOdd xEven x2 cmid amid).2.ok = true) :
    ∀ b ∈ cs, b.ok = true := by
  induction cs generalizing k xOdd xEven cmid amid with
  | nil => intro _ h; simp at h
  | cons c rest ih =>
    simp only [accumS3Center] at hok
    by_cases hodd : (k % 2 == 1) = true
    · simp only [hodd, ↓reduceIte] at hok
      have hrecOk := accumS3Center_ok hok
      have hc := (bMul_ok (bAdd_ok hrecOk.1).2).1
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hc
      · exact ih hok b hb'
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hok
      have hrecOk := accumS3Center_ok hok
      have hc := (bMul_ok (bSub_ok hrecOk.2).2).1
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hc
      · exact ih hok b hb'

private lemma predS3TrapV7_center_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hb : BCoefsSound cp.bCoefs c)
    (trapId : ℕ) {mb tb_ : Ball48} (hmOk : mb.ok = true) (htOk : tb_.ok = true)
    (hcent :
      let mc := bCenter mb
      let tc := bCenter tb_
      let tb := taylorShiftList mc cp.bCoefs
      let xC := bMul tc (b4mB trapId mc)
      let x2C := bSq xC
      let (bhatC, tbTail) := match tb with | [] => (b0, []) | c :: rest => (c, rest)
      let (cmidC, amidC) := accumS3Center 1 tbTail b1 b1 x2C b0 b0
      let qC := bAdd (bAdd bhatC (bMul (bMul xC cmidC) cp.twoAlphaM1))
                     (bMul (bMul x2C amidC) cp.lamM1)
      let lhsC := bMul amidC qC
      let invLG := bInv cp.LG
      let kLo := bMul (bSub cp.rLo b1) invLG
      let kHi := bMul (bSub cp.rHi b1) invLG
      let linCLo := bSub b1 (bMul cmidC kLo)
      let gapCLo := bSub (bMul (bSq linCLo) (bMul cp.mu (bSq (bAdd b1 cp.rLo)))) lhsC
      let linCHi := bSub b1 (bMul cmidC kHi)
      let gapCHi := bSub (bMul (bSq linCHi) (bMul cp.mu (bSq (bAdd b1 cp.rHi)))) lhsC
      Bool.and (Bool.and (bIsPos linCLo) (bIsPos gapCLo))
               (Bool.and (bIsPos linCHi) (bIsPos gapCHi)) = true) :
    let vals := s3CenterVals cp trapId cp.rLo cp.rHi mb tb_
    let xc := tb_.centerVal * b4mReal trapId mb.centerVal
    (∀ b ∈ taylorShiftList (bCenter mb) cp.bCoefs, b.ok = true) ∧
    (bInv cp.LG).contains c.LG⁻¹ ∧
    (bMul (bSub cp.rLo b1) (bInv cp.LG)).contains ((c.r0 - 1) / c.LG) ∧
    (bMul (bSub cp.rHi b1) (bInv cp.LG)).contains ((c.r1 - 1) / c.LG) ∧
    vals.1.contains (1 - (c.r0 - 1) / c.LG * CcIII c mb.centerVal xc) ∧
    vals.2.1.contains (VendIII c c.r0 mb.centerVal xc) ∧
    vals.2.2.1.contains (J1III c mb.centerVal xc) ∧
    vals.2.2.2.contains (VendIII c c.r1 mb.centerVal xc) := by
  dsimp only at hcent
  have hmc : (bCenter mb).contains mb.centerVal := bCenter_contains hmOk
  have htc : (bCenter tb_).contains tb_.centerVal := bCenter_contains htOk
  set tb := taylorShiftList (bCenter mb) cp.bCoefs
  have htb_len_raw : tb.length = 17 := by
    rw [show tb = taylorShiftList (bCenter mb) cp.bCoefs from rfl]
    unfold taylorShiftList
    have hlen_cp := bCoefsSound_length hb
    clear hcent hmc htc
    have hgo : ∀ fuel (mc : Ball48) (xs : List Ball48), xs.length ≤ fuel →
        (taylorShiftGo fuel mc xs).length = xs.length := by
      intro fuel
      induction fuel with
      | zero => intro mc xs hle; cases xs with | nil => rfl | cons _ _ => simp at hle
      | succ fuel ih =>
        intro mc xs hle
        cases xs with
        | nil => simp [taylorShiftGo, shiftStepList]
        | cons x xs' =>
          have hstep_len := shiftStepList_length mc (x :: xs')
          simp only [taylorShiftGo]
          cases hst : shiftStepList mc (x :: xs') with
          | nil => simp [hst] at hstep_len
          | cons c tail =>
            rw [hst, List.length_cons] at hstep_len
            have htail : tail.length ≤ fuel := by simp only [List.length_cons] at hle hstep_len; omega
            simp only [List.length_cons, ih mc tail htail, hstep_len]
    rw [hgo _ _ _ le_rfl, hlen_cp]
  cases htb_eq : tb with
  | nil => simp [htb_eq] at htb_len_raw
  | cons bhatC tbTail =>
    rw [htb_eq] at hcent
    dsimp only at hcent
    cases hacc_eq : accumS3Center 1 tbTail b1 b1 (bSq (bMul (bCenter tb_) (b4mB trapId (bCenter mb)))) b0 b0 with
    | mk cmidC amidC =>
      rw [hacc_eq] at hcent
      dsimp only at hcent
      rcases Bool.and_eq_true_iff.mp hcent with ⟨hLo, hHi⟩
      rcases Bool.and_eq_true_iff.mp hLo with ⟨hlinLoP, hgapLoP⟩
      rcases Bool.and_eq_true_iff.mp hHi with ⟨hlinHiP, hgapHiP⟩
      have hgapLo_sub := bSub_ok (bIsPos_ok hgapLoP)
      have hlhs_ok := hgapLo_sub.2
      have hm_lhs := bMul_ok hlhs_ok
      have hq_ok := hm_lhs.2
      have hq1 := bAdd_ok hq_ok
      have hq2 := bAdd_ok hq1.1
      have hbhat_ok := hq2.1
      have hcmidC_ok := (bMul_ok (bMul_ok hq2.2).1).2
      have hamidC_ok := hm_lhs.1
      have hacc_ok : (accumS3Center 1 tbTail b1 b1
          (bSq (bMul (bCenter tb_) (b4mB trapId (bCenter mb)))) b0 b0).1.ok = true ∧
          (accumS3Center 1 tbTail b1 b1
          (bSq (bMul (bCenter tb_) (b4mB trapId (bCenter mb)))) b0 b0).2.ok = true := by
        rw [hacc_eq]; exact ⟨hcmidC_ok, hamidC_ok⟩
      have htail_ok := accumS3Center_tail_ok hacc_ok
      have htb_ok : ∀ b ∈ taylorShiftList (bCenter mb) cp.bCoefs, b.ok = true := by
        intro b hb_mem
        change b ∈ tb at hb_mem
        rw [htb_eq] at hb_mem
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact hbhat_ok
        · exact htail_ok b hb'
      have htb := taylorShiftList_sound hmc hb htb_ok
      change List.Forall₂ Ball48.contains tb (taylorShiftR mb.centerVal (bCoefsReal c)) at htb
      rw [htb_eq] at htb
      have htbR_len : (taylorShiftR mb.centerVal (bCoefsReal c)).length = 16 + 1 := by
        simp [taylorShiftR_length, bCoefsReal]
      cases htbR_eq : taylorShiftR mb.centerVal (bCoefsReal c) with
      | nil => simp [htbR_eq] at htbR_len
      | cons bhatR tbTailR =>
        rw [htbR_eq] at htb
        cases htb with
        | cons hbhat_c htail_c =>
          have hxC_ok := (bMul_ok (bMul_ok hq2.2).1).1
          have h4m_ok := (bMul_ok hxC_ok).2
          have hxC := bMul_sound htc (b4mB_sound trapId hmc h4m_ok) hxC_ok
          have hx2C_ok := (bMul_ok (bMul_ok hq1.2).1).1
          have hx2C := bSq_sound hxC hx2C_ok
          have hacc_s := accumS3Center_sound htail_c (fun _ => b1_contains) (fun _ => b1_contains)
            hx2C b0_contains b0_contains hacc_ok
          rw [hacc_eq] at hacc_s
          have heq_dd := accumS3CenterR_eq_dd (c0 := bhatR) (tail := tbTailR) (n := 16)
            (htbR_eq ▸ htbR_len) (tb_.centerVal * b4mReal trapId mb.centerVal)
          have hsq : (tb_.centerVal * b4mReal trapId mb.centerVal) *
              (tb_.centerVal * b4mReal trapId mb.centerVal) =
              (tb_.centerVal * b4mReal trapId mb.centerVal) ^ 2 := by ring
          have hddC_eq : ddC (fun k => (bhatR :: tbTailR).getD k 0) 16 0
              (tb_.centerVal * b4mReal trapId mb.centerVal) =
              CcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) := by
            rw [← htbR_eq]
            simpa [add_zero] using ddC_taylorShift_eq_CcIII c mb.centerVal 0
              (tb_.centerVal * b4mReal trapId mb.centerVal)
          have hddA_eq : ddA (fun k => (bhatR :: tbTailR).getD k 0) 16 0
              (tb_.centerVal * b4mReal trapId mb.centerVal) =
              AcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) := by
            rw [← htbR_eq]
            simpa [add_zero] using ddA_taylorShift_eq_AcIII c mb.centerVal 0
              (tb_.centerVal * b4mReal trapId mb.centerVal)
          have hcmid : cmidC.contains (CcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) := by
            have h1 := hacc_s.1
            rw [hsq, heq_dd] at h1
            rwa [hddC_eq] at h1
          have hamid : amidC.contains (AcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) := by
            have h1 := hacc_s.2.1
            rw [hsq, heq_dd] at h1
            rwa [hddA_eq] at h1
          have hbhatR_eq : bhatR = BhatIII c mb.centerVal := by
            have he0 : evalPolyL (taylorShiftR mb.centerVal (bCoefsReal c)) 0 = BhatIII c mb.centerVal := by
              rw [evalPolyL_taylorShiftR, evalPolyL_bCoefsReal, add_zero]
            rw [htbR_eq] at he0
            simpa [evalPolyL] using he0
          rw [hbhatR_eq] at hbhat_c
          have hqC := bAdd_sound
            (bAdd_sound hbhat_c
              (bMul_sound (bMul_sound hxC hcmid (bMul_ok hq2.2).1) hcp.twoAlphaM1 hq2.2) hq1.1)
            (bMul_sound (bMul_sound hx2C hamid (bMul_ok hq1.2).1) hcp.lamM1 hq1.2) hq_ok
          have hlhsC := bMul_sound hamid hqC hlhs_ok
          have hlhs_eq : AcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) *
              (BhatIII c mb.centerVal +
               tb_.centerVal * b4mReal trapId mb.centerVal *
                 CcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) * (2 * c.alpha - 1) +
               tb_.centerVal * b4mReal trapId mb.centerVal *
                 (tb_.centerVal * b4mReal trapId mb.centerVal) *
                 AcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) * (c.Lam - 1)) =
              closureLHSIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) := by
            unfold closureLHSIII; ring
          rw [hlhs_eq] at hlhsC
          have hkLo_ok := (bMul_ok (bSub_ok (bIsPos_ok hlinLoP)).2).2
          have hkHi_ok := (bMul_ok (bSub_ok (bIsPos_ok hlinHiP)).2).2
          have hinv_ok := (bMul_ok hkLo_ok).2
          have hinv := (bInv_sound hcp.LG hinv_ok).2
          have hkLo : (bMul (bSub cp.rLo b1) (bInv cp.LG)).contains ((c.r0 - 1) / c.LG) := by
            simpa [div_eq_mul_inv] using
              bMul_sound (bSub_sound hcp.rLo b1_contains (bMul_ok hkLo_ok).1) hinv hkLo_ok
          have hkHi : (bMul (bSub cp.rHi b1) (bInv cp.LG)).contains ((c.r1 - 1) / c.LG) := by
            simpa [div_eq_mul_inv] using
              bMul_sound (bSub_sound hcp.rHi b1_contains (bMul_ok hkHi_ok).1) hinv hkHi_ok
          have hlinLo : (bSub b1 (bMul cmidC (bMul (bSub cp.rLo b1) (bInv cp.LG)))).contains
              (1 - (c.r0 - 1) / c.LG * CcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) := by
            simpa [mul_comm] using
              bSub_sound b1_contains (bMul_sound hcmid hkLo (bSub_ok (bIsPos_ok hlinLoP)).2) (bIsPos_ok hlinLoP)
          have hlinHi : (bSub b1 (bMul cmidC (bMul (bSub cp.rHi b1) (bInv cp.LG)))).contains
              (J1III c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) := by
            simpa [J1III, mul_comm] using
              bSub_sound b1_contains (bMul_sound hcmid hkHi (bSub_ok (bIsPos_ok hlinHiP)).2) (bIsPos_ok hlinHiP)
          have hgapHi_sub := bSub_ok (bIsPos_ok hgapHiP)
          have hrhsLo_mul := bMul_ok hgapLo_sub.1
          have hmuLo_mul := bMul_ok hrhsLo_mul.2
          have hrhsHi_mul := bMul_ok hgapHi_sub.1
          have hmuHi_mul := bMul_ok hrhsHi_mul.2
          have hrhsLo := bMul_sound (bSq_sound hlinLo hrhsLo_mul.1)
            (bMul_sound hcp.mu (bSq_sound (bAdd_sound b1_contains hcp.rLo (bSq_ok hmuLo_mul.2)) hmuLo_mul.2)
              hrhsLo_mul.2) hgapLo_sub.1
          have hrhsHi := bMul_sound (bSq_sound hlinHi hrhsHi_mul.1)
            (bMul_sound hcp.mu (bSq_sound (bAdd_sound b1_contains hcp.rHi (bSq_ok hmuHi_mul.2)) hmuHi_mul.2)
              hrhsHi_mul.2) hgapHi_sub.1
          have hgapLo := bSub_sound hrhsLo hlhsC (bIsPos_ok hgapLoP)
          have hgapHi := bSub_sound hrhsHi hlhsC (bIsPos_ok hgapHiP)
          have hgapLo_eq :
              (1 - (c.r0 - 1) / c.LG * CcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) *
              (1 - (c.r0 - 1) / c.LG * CcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) *
              (c.mu * ((1 + c.r0) * (1 + c.r0))) -
              closureLHSIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) =
              VendIII c c.r0 mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) := by
            unfold VendIII closureRHSIII; ring
          have hgapHi_eq :
              J1III c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) *
              J1III c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) *
              (c.mu * ((1 + c.r1) * (1 + c.r1))) -
              closureLHSIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) =
              VendIII c c.r1 mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal) := by
            unfold VendIII closureRHSIII J1III; ring
          rw [hgapLo_eq] at hgapLo
          rw [hgapHi_eq] at hgapHi
          have hvals_eq : s3CenterVals cp trapId cp.rLo cp.rHi mb tb_ =
              (bSub b1 (bMul cmidC (bMul (bSub cp.rLo b1) (bInv cp.LG))),
               bSub (bMul (bSq (bSub b1 (bMul cmidC (bMul (bSub cp.rLo b1) (bInv cp.LG)))))
                          (bMul cp.mu (bSq (bAdd b1 cp.rLo))))
                    (bMul amidC (bAdd (bAdd bhatC (bMul (bMul (bMul (bCenter tb_) (b4mB trapId (bCenter mb))) cmidC) cp.twoAlphaM1))
                                      (bMul (bMul (bSq (bMul (bCenter tb_) (b4mB trapId (bCenter mb)))) amidC) cp.lamM1))),
               bSub b1 (bMul cmidC (bMul (bSub cp.rHi b1) (bInv cp.LG))),
               bSub (bMul (bSq (bSub b1 (bMul cmidC (bMul (bSub cp.rHi b1) (bInv cp.LG)))))
                          (bMul cp.mu (bSq (bAdd b1 cp.rHi))))
                    (bMul amidC (bAdd (bAdd bhatC (bMul (bMul (bMul (bCenter tb_) (b4mB trapId (bCenter mb))) cmidC) cp.twoAlphaM1))
                                      (bMul (bMul (bSq (bMul (bCenter tb_) (b4mB trapId (bCenter mb)))) amidC) cp.lamM1)))) := by
            dsimp only [s3CenterVals]
            rw [show taylorShiftList (bCenter mb) cp.bCoefs = bhatC :: tbTail from htb_eq]
            dsimp only
            rw [hacc_eq]
          refine ⟨by rw [← htb_eq]; exact htb_ok, hinv, hkLo, hkHi, ?_⟩
          rw [hvals_eq]
          exact ⟨hlinLo, hgapLo, hlinHi, hgapHi⟩

private lemma mvf2_dx_dy_ok {valC : Ball48} {valAd : A2} {dxRad dyRad : Ball48}
    (hmvf : mvf2 valC valAd dxRad dyRad = true) :
    valAd.dx.ok = true ∧ valAd.dy.ok = true := by
  unfold mvf2 at hmvf
  cases hpos : bIsPos valC
  · simp [hpos] at hmvf
  · simp only [hpos] at hmvf
    have herr := (bSub_ok (bIsPos_ok hmvf)).2
    have hadd := bAdd_ok herr
    exact ⟨bAbs_ok (bMul_ok hadd.1).1, bAbs_ok (bMul_ok hadd.2).1⟩

private lemma A2_sq_ok_inv {a : A2}
    (hdx : (A2.sq a).dx.ok = true) (hdy : (A2.sq a).dy.ok = true) :
    a.v.ok = true ∧ a.dx.ok = true ∧ a.dy.ok = true := by
  have h1 := bMul_ok hdx
  have h2 := bMul_ok h1.1
  have h3 := bMul_ok hdy
  exact ⟨h2.2, h1.2, h3.2⟩

private lemma bool_casesOn_false_eq_true {b t : Bool}
    (h : Bool.casesOn b false t = true) : b = true ∧ t = true := by
  cases b with
  | false => simp at h
  | true => exact ⟨rfl, h⟩

private lemma predS3TrapV7_eq_true_iff (cell : CP) (trapId : ℕ) (rLo rHi m t : Ball48)
    (hpred : predS3TrapV7 cell trapId rLo rHi m t = true) :
    (let mc := bCenter m
     let tc := bCenter t
     let tb := taylorShiftList mc cell.bCoefs
     let xC := bMul tc (b4mB trapId mc)
     let x2C := bSq xC
     let (bhatC, tbTail) := match tb with | [] => (b0, []) | c :: rest => (c, rest)
     let (cmidC, amidC) := accumS3Center 1 tbTail b1 b1 x2C b0 b0
     let qC := bAdd (bAdd bhatC (bMul (bMul xC cmidC) cell.twoAlphaM1))
                    (bMul (bMul x2C amidC) cell.lamM1)
     let lhsC := bMul amidC qC
     let invLG := bInv cell.LG
     let kLo := bMul (bSub rLo b1) invLG
     let kHi := bMul (bSub rHi b1) invLG
     let linCLo := bSub b1 (bMul cmidC kLo)
     let gapCLo := bSub (bMul (bSq linCLo) (bMul cell.mu (bSq (bAdd b1 rLo)))) lhsC
     let linCHi := bSub b1 (bMul cmidC kHi)
     let gapCHi := bSub (bMul (bSq linCHi) (bMul cell.mu (bSq (bAdd b1 rHi)))) lhsC
     Bool.and (Bool.and (bIsPos linCLo) (bIsPos gapCLo))
              (Bool.and (bIsPos linCHi) (bIsPos gapCHi)) = true) ∧
    (let mc := bCenter m
     let tb := taylorShiftList mc cell.bCoefs
     let hv : Ball48 := { mid := O48, rad := m.rad, ok := true }
     let xAd := A2.mul (A2.varY t) (b4mA2 trapId (A2.varX m))
     let bhat := hornerH1 tb hv b1
     let x2Ad := A2.sq xAd
     let (cmid, amid) := accumS3A2V7 tb.length 1 tb hv b1 (A2.const b1) (A2.const b1)
       x2Ad (A2.const b0) (A2.const b0)
     let qAd := A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cell.twoAlphaM1))
                       (A2.scaleBall (A2.mul x2Ad amid) cell.lamM1)
     let lhs := A2.mul amid qAd
     let invLG := bInv cell.LG
     let kLo := bMul (bSub rLo b1) invLG
     let kHi := bMul (bSub rHi b1) invLG
     let c := s3CenterVals cell trapId rLo rHi m t
     let chkR (rB kVal linC gapC : Ball48) : Bool :=
       let lin := A2.subBall b1 (A2.scaleBall cmid kVal)
       let rhs := A2.scaleBall (A2.sq lin) (bMul cell.mu (bSq (bAdd b1 rB)))
       let gap := A2.sub rhs lhs
       Bool.and (mvf2 linC lin (bRad m.rad) (bRad t.rad)) (mvf2 gapC gap (bRad m.rad) (bRad t.rad))
     Bool.and (chkR rLo kLo c.1 c.2.1) (chkR rHi kHi c.2.2.1 c.2.2.2) = true) := by
  unfold predS3TrapV7 at hpred
  dsimp only at hpred
  generalize htb_eq : taylorShiftList (bCenter m) cell.bCoefs = tb0 at hpred
  cases tb0 with
  | nil =>
    dsimp only at hpred
    generalize hacc_eq :
      accumS3Center 1 [] b1 b1 (bSq (bMul (bCenter t) (b4mB trapId (bCenter m)))) b0 b0 = acc0 at hpred
    rcases acc0 with ⟨cmidC, amidC⟩
    dsimp only at hpred
    have hbc := bool_casesOn_false_eq_true hpred
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [htb_eq]; dsimp only
      rw [hacc_eq]; exact hbc.1
    · dsimp only [s3CenterVals]
      rw [htb_eq]; dsimp only
      rw [hacc_eq]; exact hbc.2
  | cons bhatC tbTail =>
    dsimp only at hpred
    generalize hacc_eq :
      accumS3Center 1 tbTail b1 b1 (bSq (bMul (bCenter t) (b4mB trapId (bCenter m)))) b0 b0 = acc0 at hpred
    rcases acc0 with ⟨cmidC, amidC⟩
    dsimp only at hpred
    have hbc := bool_casesOn_false_eq_true hpred
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [htb_eq]; dsimp only
      rw [hacc_eq]; exact hbc.1
    · dsimp only [s3CenterVals]
      rw [htb_eq]; dsimp only
      rw [hacc_eq]; exact hbc.2

theorem predS3TrapV7_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hb : BCoefsSound cp.bCoefs c) (hs : CellSaneIII c)
    (trapId : ℕ) {mb tb_ : Ball48} (hmOk : mb.ok = true) (htOk : tb_.ok = true)
    (hleaf : s3LeafOk cp trapId cp.rLo cp.rHi mb tb_ = true)
    (hpred : predS3TrapV7 cp trapId cp.rLo cp.rHi mb tb_ = true) :
    ∀ m t : ℝ, mb.contains m → tb_.contains t →
      let x := t * b4mReal trapId m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x := by
  obtain ⟨hcent, hpred⟩ := predS3TrapV7_eq_true_iff cp trapId cp.rLo cp.rHi mb tb_ hpred
  have hcs := predS3TrapV7_center_sound hcp hb trapId hmOk htOk hcent
  rcases hcs with ⟨htb_ok, _, hkLo, hkHi, hlinCLo, hgapCLo, hlinCHi, hgapCHi⟩
  have hleafB := s3LeafOk_bounds hleaf
  dsimp only at hleafB hlinCLo hgapCLo hlinCHi hgapCHi
  rcases hleafB with ⟨bv, hbv1, hbv2, hbv3, hbv4, hrx, hry⟩
  set hv : Ball48 := { mid := O48, rad := mb.rad, ok := true }
  set tb := taylorShiftList (bCenter mb) cp.bCoefs
  set xAd := A2.mul (A2.varY tb_) (b4mA2 trapId (A2.varX mb))
  set bhat := hornerH1 tb hv b1
  set x2Ad := A2.sq xAd
  set acc := accumS3A2V7 tb.length 1 tb hv b1 (A2.const b1) (A2.const b1) x2Ad (A2.const b0) (A2.const b0)
  cases hacc_eq : acc with
  | mk cmid amid =>
      change Bool.and _ _ = true at hpred
      dsimp only at hpred
      rw [show accumS3A2V7 tb.length 1 tb hv b1 (A2.const b1) (A2.const b1) x2Ad (A2.const b0) (A2.const b0) =
          (cmid, amid) from hacc_eq] at hpred
      dsimp only at hpred
      rcases Bool.and_eq_true_iff.mp hpred with ⟨hchkLo, hchkHi⟩
      rcases Bool.and_eq_true_iff.mp hchkLo with ⟨hmvf_linLo, hmvf_gapLo⟩
      rcases Bool.and_eq_true_iff.mp hchkHi with ⟨hmvf_linHi, hmvf_gapHi⟩
      have hgapLo_ok := mvf2_dx_dy_ok hmvf_gapLo
      have hlhs_dx_ok : (A2.mul amid (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
          (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1))).dx.ok = true := (bSub_ok hgapLo_ok.1).2
      have hlhs_dy_ok : (A2.mul amid (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
          (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1))).dy.ok = true := (bSub_ok hgapLo_ok.2).2
      -- Extract `.v.ok, .dx.ok, .dy.ok` from `hlhs_dx_ok` and `hlhs_dy_ok`:
      have hlhs_dx := bAdd_ok hlhs_dx_ok
      have hlhs_dy := bAdd_ok hlhs_dy_ok
      have hamid_v_ok : amid.v.ok = true := (bMul_ok hlhs_dx.2).1
      have hamid_dx_ok : amid.dx.ok = true := (bMul_ok hlhs_dx.1).1
      have hamid_dy_ok : amid.dy.ok = true := (bMul_ok hlhs_dy.1).1
      have hq_v_ok : (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
          (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1)).v.ok = true := (bMul_ok hlhs_dx.1).2
      have hq_dx_ok : (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
          (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1)).dx.ok = true := (bMul_ok hlhs_dx.2).2
      have hq_dy_ok : (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
          (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1)).dy.ok = true := (bMul_ok hlhs_dy.2).2
      have hq1_v := bAdd_ok hq_v_ok
      have hq1_dx := bAdd_ok hq_dx_ok
      have hq1_dy := bAdd_ok hq_dy_ok
      have hq2_v := bAdd_ok hq1_v.1
      have hq2_dx := bAdd_ok hq1_dx.1
      have hq2_dy := bAdd_ok hq1_dy.1
      have hbhat_v_ok : bhat.v.ok = true := hq2_v.1
      have hbhat_dx_ok : bhat.dx.ok = true := hq2_dx.1
      have hsc1_v := bMul_ok hq2_v.2
      have hsc1_dx := bMul_ok hq2_dx.2
      have hsc1_dy := bMul_ok hq2_dy.2
      have hxcm := A2_mul_ok_inv hsc1_v.1 hsc1_dx.1 hsc1_dy.1
      have hsc2_v := bMul_ok hq1_v.2
      have hsc2_dx := bMul_ok hq1_dx.2
      have hsc2_dy := bMul_ok hq1_dy.2
      have hx2am := A2_mul_ok_inv hsc2_v.1 hsc2_dx.1 hsc2_dy.1
      let B : ℝ × ℝ → Prop := fun p => mb.contains p.1 ∧ tb_.contains p.2
      have hBm : ∀ p, B p → mb.contains p.1 := fun _ hp => hp.1
      have hmAd : A2SoundVal (A2.varX mb) B Prod.fst := A2SoundVal.varX.mono hBm
      have htAd : A2SoundVal (A2.varY tb_) B Prod.snd := A2SoundVal.varY.mono fun _ hp => hp.2
      have h4mAd : A2SoundVal (b4mA2 trapId (A2.varX mb)) B (fun p => b4mReal trapId p.1) := by
        have hxAd_dx := bAdd_ok hxcm.1.2.1
        have hxAd_dy := bAdd_ok hxcm.1.2.2
        exact b4mA2_sound trapId hmAd (bMul_ok hxAd_dx.2).2 (bMul_ok hxAd_dy.2).2
      have hxAd_s : A2SoundVal xAd B (fun p => p.2 * b4mReal trapId p.1) :=
        A2SoundVal.mul htAd h4mAd hxcm.1.2.1 hxcm.1.2.2
      have hx2Ad_s : A2SoundVal x2Ad B (fun p => (p.2 * b4mReal trapId p.1) ^ 2) :=
        (A2SoundVal.sq hxAd_s hx2am.1.2.1 hx2am.1.2.2).congr fun p _ => by ring
      have hmc : (bCenter mb).contains mb.centerVal := bCenter_contains hmOk
      have htb_s : List.Forall₂ Ball48.contains tb (taylorShiftR mb.centerVal (bCoefsReal c)) :=
        taylorShiftList_sound hmc hb htb_ok
      have hbhat_s : A2SoundVal bhat B (fun p => BhatIII c p.1) :=
        (hornerH1_sound hBm htb_s hbhat_v_ok hbhat_dx_ok).congr fun p _ => by
          rw [evalPolyL_taylorShiftR, evalPolyL_bCoefsReal]; ring_nf
      have hacc_eq' : accumS3A2V7 tb.length 1 tb hv b1 (A2.const b1) (A2.const b1) x2Ad
          (A2.const b0) (A2.const b0) = (cmid, amid) := hacc_eq
      have hacc_s := accumS3A2V7_sound (fuel := tb.length) (k := 1) hBm htb_s
        (fun _ _ _ => A2SoundVal.const b1_contains)
        (fun _ _ _ => A2SoundVal.const b1_contains)
        hx2Ad_s (A2SoundVal.const b0_contains) (A2SoundVal.const b0_contains)
        (by rw [hacc_eq']; exact ⟨hxcm.2.1, hxcm.2.2.1, hxcm.2.2.2, hamid_v_ok, hamid_dx_ok, hamid_dy_ok⟩)
      rw [hacc_eq'] at hacc_s
      have htb_len : tb.length = (taylorShiftR mb.centerVal (bCoefsReal c)).length := htb_s.length_eq
      have htbR_len : (taylorShiftR mb.centerVal (bCoefsReal c)).length = 16 + 1 := by
        simp [taylorShiftR_length, bCoefsReal]
      have hcmid_s : A2SoundVal cmid B (fun p => CcIII c p.1 (p.2 * b4mReal trapId p.1)) := by
        refine hacc_s.1.congr fun p _ => ?_
        rw [htb_len]
        have heq := accumS3BoxR_eq_dd htbR_len (p.1 - mb.centerVal) (p.2 * b4mReal trapId p.1)
        rw [heq]
        simpa [add_sub_cancel] using ddC_taylorShift_eq_CcIII c mb.centerVal (p.1 - mb.centerVal)
          (p.2 * b4mReal trapId p.1)
      have hamid_s : A2SoundVal amid B (fun p => AcIII c p.1 (p.2 * b4mReal trapId p.1)) := by
        refine hacc_s.2.congr fun p _ => ?_
        rw [htb_len]
        have heq := accumS3BoxR_eq_dd htbR_len (p.1 - mb.centerVal) (p.2 * b4mReal trapId p.1)
        rw [heq]
        simpa [add_sub_cancel] using ddA_taylorShift_eq_AcIII c mb.centerVal (p.1 - mb.centerVal)
          (p.2 * b4mReal trapId p.1)
      have hqAd_s : A2SoundVal
          (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
                  (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1)) B
          (fun p => BhatIII c p.1 +
            (2 * c.alpha - 1) * (p.2 * b4mReal trapId p.1) * CcIII c p.1 (p.2 * b4mReal trapId p.1) +
            (c.Lam - 1) * (p.2 * b4mReal trapId p.1) ^ 2 * AcIII c p.1 (p.2 * b4mReal trapId p.1)) := by
        have ht1 := ((hxAd_s.mul hcmid_s hsc1_dx.1 hsc1_dy.1).scaleBall hcp.twoAlphaM1 hq2_dx.2 hq2_dy.2)
        have ht2 := ((hx2Ad_s.mul hamid_s hsc2_dx.1 hsc2_dy.1).scaleBall hcp.lamM1 hq1_dx.2 hq1_dy.2)
        exact ((hbhat_s.add ht1 hq1_dx.1 hq1_dy.1).add ht2 hq_dx_ok hq_dy_ok).congr
          fun p _ => by ring
      have hlhs_s : A2SoundVal
          (A2.mul amid (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
                               (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1))) B
          (fun p => closureLHSIII c p.1 (p.2 * b4mReal trapId p.1)) :=
        (hamid_s.mul hqAd_s hlhs_dx_ok hlhs_dy_ok).congr fun p _ => by unfold closureLHSIII; rfl
      -- Soundness for `chkR` at `rLo` and `rHi`:
      have chkR_sound : ∀ {rB kVal linC gapC : Ball48} {r : ℝ},
          rB.contains r → kVal.contains ((r - 1) / c.LG) →
          linC.contains (1 - (r - 1) / c.LG * CcIII c mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) →
          gapC.contains (VendIII c r mb.centerVal (tb_.centerVal * b4mReal trapId mb.centerVal)) →
          linC.mid ≤ O48 + bv * S48 → gapC.mid ≤ O48 + bv * S48 →
          mvf2 linC (A2.subBall b1 (A2.scaleBall cmid kVal)) (bRad mb.rad) (bRad tb_.rad) = true →
          mvf2 gapC (A2.sub (A2.scaleBall (A2.sq (A2.subBall b1 (A2.scaleBall cmid kVal)))
                                          (bMul cp.mu (bSq (bAdd b1 rB))))
                            (A2.mul amid (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
                                                 (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1))))
               (bRad mb.rad) (bRad tb_.rad) = true →
          ∀ m t : ℝ, mb.contains m → tb_.contains t →
            0 < 1 - (r - 1) / c.LG * CcIII c m (t * b4mReal trapId m) ∧
            0 < VendIII c r m (t * b4mReal trapId m) := by
        intro rB kVal linC gapC r hr hk hlinC hgapC hlinM hgapM hmvfL hmvfG
        have hLok := mvf2_dx_dy_ok hmvfL
        have hGok := mvf2_dx_dy_ok hmvfG
        have hscL_dx := bNeg_ok hLok.1
        have hscL_dy := bNeg_ok hLok.2
        have hlin_s : A2SoundVal (A2.subBall b1 (A2.scaleBall cmid kVal)) B
            (fun p => 1 - (r - 1) / c.LG * CcIII c p.1 (p.2 * b4mReal trapId p.1)) :=
          (A2SoundVal.subBall b1_contains (hcmid_s.scaleBall hk hscL_dx hscL_dy) hLok.1 hLok.2).congr
            fun p _ => by ring
        have hrhs_dx_ok := (bSub_ok hGok.1).1
        have hrhs_dy_ok := (bSub_ok hGok.2).1
        have hsq_dx_ok := (bMul_ok hrhs_dx_ok).1
        have hsq_dy_ok := (bMul_ok hrhs_dy_ok).1
        have hmu_ok := (bMul_ok hrhs_dx_ok).2
        have h1pr_ok := (bSq_ok (bMul_ok hmu_ok).2)
        have hmu_c := bMul_sound hcp.mu (bSq_sound (bAdd_sound b1_contains hr h1pr_ok) (bMul_ok hmu_ok).2) hmu_ok
        have hrhs_s : A2SoundVal
            (A2.scaleBall (A2.sq (A2.subBall b1 (A2.scaleBall cmid kVal))) (bMul cp.mu (bSq (bAdd b1 rB)))) B
            (fun p => closureRHSIII c r p.1 (p.2 * b4mReal trapId p.1)) :=
          ((hlin_s.sq hsq_dx_ok hsq_dy_ok).scaleBall hmu_c hrhs_dx_ok hrhs_dy_ok).congr
            fun p _ => by unfold closureRHSIII; ring
        have hgap_s : A2SoundVal
            (A2.sub (A2.scaleBall (A2.sq (A2.subBall b1 (A2.scaleBall cmid kVal))) (bMul cp.mu (bSq (bAdd b1 rB))))
                    (A2.mul amid (A2.add (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cp.twoAlphaM1))
                                         (A2.scaleBall (A2.mul x2Ad amid) cp.lamM1)))) B
            (fun p => VendIII c r p.1 (p.2 * b4mReal trapId p.1)) :=
          (hrhs_s.sub hlhs_s hGok.1 hGok.2).congr fun p _ => by unfold VendIII; rfl
        have hradL := mvf2_rad_le_mid_of_valC_ub hmvfL hlinM hrx hry
        have hradG := mvf2_rad_le_mid_of_valC_ub hmvfG hgapM hrx hry
        obtain ⟨_, _, hlin_ad⟩ := hlin_s
        obtain ⟨_, _, hgap_ad⟩ := hgap_s
        have hL_res := mvf2_box_sound hlin_ad hmvfL hlinC
          (hradL.1.imp id Or.inl) (hradL.2.imp id Or.inl)
        have hG_res := mvf2_box_sound hgap_ad hmvfG hgapC
          (hradG.1.imp id Or.inl) (hradG.2.imp id Or.inl)
        intro m t hm ht
        exact ⟨hL_res m t hm ht, hG_res m t hm ht⟩
      have hresLo := chkR_sound hcp.rLo hkLo hlinCLo hgapCLo hbv1 hbv2 hmvf_linLo hmvf_gapLo
      have hresHi := chkR_sound hcp.rHi hkHi hlinCHi hgapCHi hbv3 hbv4 hmvf_linHi hmvf_gapHi
      intro m t hm ht
      exact ⟨(hresHi m t hm ht).1, (hresLo m t hm ht).2, (hresHi m t hm ht).2⟩

/-- Combine `predS3TrapDirectV7_sound` and `predS3TrapV7_sound` over any `SplitTree2DFast`. -/
theorem trapBoxS3_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hb : BCoefsSound cp.bCoefs c) (hs : CellSaneIII c)
    (trapId : ℕ)
    (m0n : ℤ) (m0d : ℕ) (m1n : ℤ) (m1d : ℕ)
    (t0n : ℤ) (t0d : ℕ) (t1n : ℤ) (t1d : ℕ)
    (tree : SplitTree2DFast)
    (ht : verifySplitTree2DFast (predS3TrapDirectV7 cp trapId cp.rLo cp.rHi)
      (predS3TrapV7 cp trapId cp.rLo cp.rHi) m0n m0d m1n m1d t0n t0d t1n t1d tree = true)
    (hleaf : treeLeafCheck2D (s3LeafOk cp trapId cp.rLo cp.rHi)
      m0n m0d m1n m1d t0n t0d t1n t1d tree = true) :
    ∀ m t : ℝ,
      (m0n : ℝ) / (m0d : ℝ) ≤ m → m ≤ (m1n : ℝ) / (m1d : ℝ) →
      (t0n : ℝ) / (t0d : ℝ) ≤ t → t ≤ (t1n : ℝ) / (t1d : ℝ) →
      let x := t * b4mReal trapId m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x :=
  verifySplitTree2DFast_sound_with
    (predS3TrapDirectV7 cp trapId cp.rLo cp.rHi)
    (predS3TrapV7 cp trapId cp.rLo cp.rHi)
    (s3LeafOk cp trapId cp.rLo cp.rHi)
    (fun m t =>
      let x := t * b4mReal trapId m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x)
    (fun _ _ _ _ hp m t hm ht => predS3TrapDirectV7_sound hcp hb hs trapId hm ht hp)
    (fun _ _ hmOk htOk hlf hp m t hm ht => predS3TrapV7_sound hcp hb hs trapId hmOk htOk hlf hp m t hm ht)
    m0n m0d m1n m1d t0n t0d t1n t1d tree ht hleaf

private lemma bcap_eq_b4mReal_0 {m : ℝ} (hm0 : -1 ≤ m) (hm1 : m ≤ -7 / 8) :
    bcap m = b4mReal 0 m := by
  have habs : |m| = -m := abs_of_nonpos (by linarith)
  simp only [bcap, b4mReal, beq_self_eq_true, ↓reduceIte, habs]
  have h1 : 1 - -m ≤ 9 / 16 - -m / 2 := by linarith
  have h2 : 1 - -m ≤ 3 / 8 := by linarith
  rw [min_eq_right (le_min h2 h1)]
  ring

private lemma bcap_eq_b4mReal_1 {m : ℝ} (hm0 : -7 / 8 ≤ m) (hm1 : m ≤ -3 / 8) :
    bcap m = b4mReal 1 m := by
  have habs : |m| = -m := abs_of_nonpos (by linarith)
  simp only [bcap, b4mReal, habs]
  have h1 : 9 / 16 - -m / 2 ≤ 3 / 8 := by linarith
  have h2 : 9 / 16 - -m / 2 ≤ 1 - -m := by linarith
  rw [min_eq_right h1, min_eq_left h2]
  norm_num
  ring

private lemma bcap_eq_b4mReal_2 {m : ℝ} (hm0 : -3 / 8 ≤ m) (hm1 : m ≤ 3 / 8) :
    bcap m = b4mReal 2 m := by
  have habs : |m| ≤ 3 / 8 := abs_le.mpr ⟨by linarith, hm1⟩
  simp only [bcap, b4mReal]
  have h1 : 3 / 8 ≤ 9 / 16 - |m| / 2 := by linarith
  have h2 : 3 / 8 ≤ 1 - |m| := by linarith
  rw [min_eq_left h1, min_eq_left h2]
  norm_num

private lemma bcap_eq_b4mReal_3 {m : ℝ} (hm0 : 3 / 8 ≤ m) (hm1 : m ≤ 7 / 8) :
    bcap m = b4mReal 3 m := by
  have habs : |m| = m := abs_of_nonneg (by linarith)
  simp only [bcap, b4mReal, habs]
  have h1 : 9 / 16 - m / 2 ≤ 3 / 8 := by linarith
  have h2 : 9 / 16 - m / 2 ≤ 1 - m := by linarith
  rw [min_eq_right h1, min_eq_left h2]
  norm_num

private lemma bcap_eq_b4mReal_4 {m : ℝ} (hm0 : 7 / 8 ≤ m) (hm1 : m ≤ 1) :
    bcap m = b4mReal 4 m := by
  have habs : |m| = m := abs_of_nonneg (by linarith)
  simp only [bcap, b4mReal, habs]
  have h1 : 1 - m ≤ 9 / 16 - m / 2 := by linarith
  have h2 : 1 - m ≤ 3 / 8 := by linarith
  rw [min_eq_right (le_min h2 h1)]
  norm_num

private lemma exists_t_of_le_b4m {x b : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * b = x := by
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hbpos : 0 < b := lt_of_le_of_ne (le_trans hx0 hxb) (Ne.symm hb0)
    refine ⟨x / b, div_nonneg hx0 hbpos.le, (div_le_one hbpos).mpr hxb, div_mul_cancel₀ x hb0⟩

theorem closureEndpointsIII_of_traps {c : CellIII}
    (h0 : ∀ m t : ℝ, -1 ≤ m → m ≤ -7 / 8 → 0 ≤ t → t ≤ 1 →
      let x := t * b4mReal 0 m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x)
    (h1 : ∀ m t : ℝ, -7 / 8 ≤ m → m ≤ -3 / 8 → 0 ≤ t → t ≤ 1 →
      let x := t * b4mReal 1 m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x)
    (h2 : ∀ m t : ℝ, -3 / 8 ≤ m → m ≤ 3 / 8 → 0 ≤ t → t ≤ 1 →
      let x := t * b4mReal 2 m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x)
    (h3 : ∀ m t : ℝ, 3 / 8 ≤ m → m ≤ 7 / 8 → 0 ≤ t → t ≤ 1 →
      let x := t * b4mReal 3 m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x)
    (h4 : ∀ m t : ℝ, 7 / 8 ≤ m → m ≤ 1 → 0 ≤ t → t ≤ 1 →
      let x := t * b4mReal 4 m
      0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x) :
    ClosureEndpointsIII c := by
  intro m x ⟨hm0, hm1, hx0, hxb⟩
  by_cases c0 : m ≤ -7 / 8
  · rw [bcap_eq_b4mReal_0 hm0 c0] at hxb
    obtain ⟨t, ht0, ht1, rfl⟩ := exists_t_of_le_b4m hx0 hxb
    exact h0 m t hm0 c0 ht0 ht1
  · by_cases c1 : m ≤ -3 / 8
    · have hm0' : -7 / 8 ≤ m := by linarith
      rw [bcap_eq_b4mReal_1 hm0' c1] at hxb
      obtain ⟨t, ht0, ht1, rfl⟩ := exists_t_of_le_b4m hx0 hxb
      exact h1 m t hm0' c1 ht0 ht1
    · by_cases c2 : m ≤ 3 / 8
      · have hm0' : -3 / 8 ≤ m := by linarith
        rw [bcap_eq_b4mReal_2 hm0' c2] at hxb
        obtain ⟨t, ht0, ht1, rfl⟩ := exists_t_of_le_b4m hx0 hxb
        exact h2 m t hm0' c2 ht0 ht1
      · by_cases c3 : m ≤ 7 / 8
        · have hm0' : 3 / 8 ≤ m := by linarith
          rw [bcap_eq_b4mReal_3 hm0' c3] at hxb
          obtain ⟨t, ht0, ht1, rfl⟩ := exists_t_of_le_b4m hx0 hxb
          exact h3 m t hm0' c3 ht0 ht1
        · have hm0' : 7 / 8 ≤ m := by linarith
          rw [bcap_eq_b4mReal_4 hm0' hm1] at hxb
          obtain ⟨t, ht0, ht1, rfl⟩ := exists_t_of_le_b4m hx0 hxb
          exact h4 m t hm0' hm1 ht0 ht1

/-- Prove `ClosureIII c` from the 5 trap `SplitTree2DFast` certificates and `s3LeafOk` checks. -/
theorem closureIII_of_trees {cp : CP} {c : CellIII}
    (hs : CellSaneIII c) (hcp : CPSound cp c) (hb : BCoefsSound cp.bCoefs c)
    (t0 t1 t2 t3 t4 : SplitTree2DFast)
    (ht0 : verifySplitTree2DFast (predS3TrapDirectV7 cp 0 cp.rLo cp.rHi)
      (predS3TrapV7 cp 0 cp.rLo cp.rHi) (-1) 1 (-7) 8 0 1 1 1 t0 = true)
    (hl0 : treeLeafCheck2D (s3LeafOk cp 0 cp.rLo cp.rHi) (-1) 1 (-7) 8 0 1 1 1 t0 = true)
    (ht1 : verifySplitTree2DFast (predS3TrapDirectV7 cp 1 cp.rLo cp.rHi)
      (predS3TrapV7 cp 1 cp.rLo cp.rHi) (-7) 8 (-3) 8 0 1 1 1 t1 = true)
    (hl1 : treeLeafCheck2D (s3LeafOk cp 1 cp.rLo cp.rHi) (-7) 8 (-3) 8 0 1 1 1 t1 = true)
    (ht2 : verifySplitTree2DFast (predS3TrapDirectV7 cp 2 cp.rLo cp.rHi)
      (predS3TrapV7 cp 2 cp.rLo cp.rHi) (-3) 8 3 8 0 1 1 1 t2 = true)
    (hl2 : treeLeafCheck2D (s3LeafOk cp 2 cp.rLo cp.rHi) (-3) 8 3 8 0 1 1 1 t2 = true)
    (ht3 : verifySplitTree2DFast (predS3TrapDirectV7 cp 3 cp.rLo cp.rHi)
      (predS3TrapV7 cp 3 cp.rLo cp.rHi) 3 8 7 8 0 1 1 1 t3 = true)
    (hl3 : treeLeafCheck2D (s3LeafOk cp 3 cp.rLo cp.rHi) 3 8 7 8 0 1 1 1 t3 = true)
    (ht4 : verifySplitTree2DFast (predS3TrapDirectV7 cp 4 cp.rLo cp.rHi)
      (predS3TrapV7 cp 4 cp.rLo cp.rHi) 7 8 1 1 0 1 1 1 t4 = true)
    (hl4 : treeLeafCheck2D (s3LeafOk cp 4 cp.rLo cp.rHi) 7 8 1 1 0 1 1 1 t4 = true) :
    ClosureIII c := by
  refine closure_of_endpointsIII hs (closureEndpointsIII_of_traps ?_ ?_ ?_ ?_ ?_)
  · intro m t hm0 hm1 ht0' ht1'
    exact trapBoxS3_sound hcp hb hs 0 (-1) 1 (-7) 8 0 1 1 1 t0 ht0 hl0 m t
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
  · intro m t hm0 hm1 ht0' ht1'
    exact trapBoxS3_sound hcp hb hs 1 (-7) 8 (-3) 8 0 1 1 1 t1 ht1 hl1 m t
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
  · intro m t hm0 hm1 ht0' ht1'
    exact trapBoxS3_sound hcp hb hs 2 (-3) 8 3 8 0 1 1 1 t2 ht2 hl2 m t
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
  · intro m t hm0 hm1 ht0' ht1'
    exact trapBoxS3_sound hcp hb hs 3 3 8 7 8 0 1 1 1 t3 ht3 hl3 m t
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
  · intro m t hm0 hm1 ht0' ht1'
    exact trapBoxS3_sound hcp hb hs 4 7 8 1 1 0 1 1 1 t4 ht4 hl4 m t
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)

private lemma bCoefs_ok_of_tree {cp : CP} {trapId : ℕ}
    {m0n : ℤ} {m0d : ℕ} {m1n : ℤ} {m1d : ℕ}
    {t0n : ℤ} {t0d : ℕ} {t1n : ℤ} {t1d : ℕ} {tree : SplitTree2DFast}
    (ht : verifySplitTree2DFast (predS3TrapDirectV7 cp trapId cp.rLo cp.rHi)
      (predS3TrapV7 cp trapId cp.rLo cp.rHi) m0n m0d m1n m1d t0n t0d t1n t1d tree = true) :
    ∀ b ∈ cp.bCoefs, b.ok = true := by
  induction tree generalizing m0n m0d m1n m1d t0n t0d t1n t1d with
  | leaf direct =>
    unfold verifySplitTree2DFast at ht
    dsimp only at ht
    set bx := bOfInterval m0n m0d m1n m1d
    set by_ := bOfInterval t0n t0d t1n t1d
    cases hok : Bool.and bx.ok by_.ok
    · simp [hok] at ht
    · simp only [hok] at ht
      cases direct
      · simp only at ht
        obtain ⟨hcent, _⟩ := predS3TrapV7_eq_true_iff cp trapId cp.rLo cp.rHi bx by_ ht
        dsimp only at hcent
        cases htb : taylorShiftList (bCenter bx) cp.bCoefs with
        | nil =>
          intro b hb
          have : ∀ x ∈ cp.bCoefs, x.ok = true := taylorShiftList_ok (by rw [htb]; intro _ h; simp at h)
          exact this b hb
        | cons bhatC tbTail =>
          rw [htb] at hcent
          dsimp only at hcent
          cases hacc : accumS3Center 1 tbTail b1 b1 (bSq (bMul (bCenter by_) (b4mB trapId (bCenter bx)))) b0 b0 with
          | mk cmidC amidC =>
            rw [hacc] at hcent
            dsimp only at hcent
            have hLo := (Bool.and_eq_true_iff.mp hcent).1
            have hgapLo := (Bool.and_eq_true_iff.mp hLo).2
            have hm_lhs := bMul_ok (bSub_ok (bIsPos_ok hgapLo)).2
            have hq1 := bAdd_ok hm_lhs.2
            have hq2 := bAdd_ok hq1.1
            have hbhat_ok := hq2.1
            have hcmidC_ok := (bMul_ok (bMul_ok hq2.2).1).2
            have hamidC_ok := hm_lhs.1
            have hacc_ok : (accumS3Center 1 tbTail b1 b1
                (bSq (bMul (bCenter by_) (b4mB trapId (bCenter bx)))) b0 b0).1.ok = true ∧
                (accumS3Center 1 tbTail b1 b1
                (bSq (bMul (bCenter by_) (b4mB trapId (bCenter bx)))) b0 b0).2.ok = true := by
              rw [hacc]; exact ⟨hcmidC_ok, hamidC_ok⟩
            have htail_ok := accumS3Center_tail_ok hacc_ok
            refine taylorShiftList_ok (mc := bCenter bx) ?_
            rw [htb]
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hbhat_ok
            · exact htail_ok b hb'
      · simp only at ht
        unfold predS3TrapDirectV7 at ht
        dsimp only at ht
        have hLo := (Bool.and_eq_true_iff.mp ht).1
        have hgap := (Bool.and_eq_true_iff.mp hLo).2
        have hm_lhs := bMul_ok (bSub_ok (bIsPos_ok hgap)).2
        have hq1 := bAdd_ok hm_lhs.2
        have hq2 := bAdd_ok hq1.1
        exact taylorShiftList_ok (hornerBList_ok hq2.1)
  | splitX mn md l r ihl _ =>
    unfold verifySplitTree2DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      exact ihl (Bool.and_eq_true_iff.mp ht).1
    · simp [hmd] at ht
  | splitY mn md l r ihl _ =>
    unfold verifySplitTree2DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      exact ihl (Bool.and_eq_true_iff.mp ht).1
    · simp [hmd] at ht

/-- Convenience wrapper for `cp = mkCP cell` deriving `BCoefsSound` automatically. -/
theorem closureIII_of_mkCP_trees {cell : CellParams} {r0 r1 d0 d1 : ℝ}
    (hs : CellSaneIII (toCellIII cell r0 r1 d0 d1))
    (hcp : CPSound (mkCP cell) (toCellIII cell r0 r1 d0 d1))
    (hlen : cell.coefs.length = 14)
    (hc_ok : ∀ b ∈ cell.coefs, b.ok = true)
    (t0 t1 t2 t3 t4 : SplitTree2DFast)
    (ht0 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi) (-1) 1 (-7) 8 0 1 1 1 t0 = true)
    (hl0 : treeLeafCheck2D (s3LeafOk (mkCP cell) 0 (mkCP cell).rLo (mkCP cell).rHi)
      (-1) 1 (-7) 8 0 1 1 1 t0 = true)
    (ht1 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi) (-7) 8 (-3) 8 0 1 1 1 t1 = true)
    (hl1 : treeLeafCheck2D (s3LeafOk (mkCP cell) 1 (mkCP cell).rLo (mkCP cell).rHi)
      (-7) 8 (-3) 8 0 1 1 1 t1 = true)
    (ht2 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi) (-3) 8 3 8 0 1 1 1 t2 = true)
    (hl2 : treeLeafCheck2D (s3LeafOk (mkCP cell) 2 (mkCP cell).rLo (mkCP cell).rHi)
      (-3) 8 3 8 0 1 1 1 t2 = true)
    (ht3 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi) 3 8 7 8 0 1 1 1 t3 = true)
    (hl3 : treeLeafCheck2D (s3LeafOk (mkCP cell) 3 (mkCP cell).rLo (mkCP cell).rHi)
      3 8 7 8 0 1 1 1 t3 = true)
    (ht4 : verifySplitTree2DFast (predS3TrapDirectV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi)
      (predS3TrapV7 (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi) 7 8 1 1 0 1 1 1 t4 = true)
    (hl4 : treeLeafCheck2D (s3LeafOk (mkCP cell) 4 (mkCP cell).rLo (mkCP cell).rHi)
      7 8 1 1 0 1 1 1 t4 = true) :
    ClosureIII (toCellIII cell r0 r1 d0 d1) :=
  closureIII_of_trees hs hcp (bCoefsSound_mkCP hlen hc_ok (bCoefs_ok_of_tree ht0))
    t0 t1 t2 t3 t4 ht0 hl0 ht1 hl1 ht2 hl2 ht3 hl3 ht4 hl4

end MflConj39RegimeIIIS3
