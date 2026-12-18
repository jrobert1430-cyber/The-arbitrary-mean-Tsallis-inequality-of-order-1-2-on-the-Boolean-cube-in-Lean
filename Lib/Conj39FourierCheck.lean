import Lib.Conj39W1Bounds
import Lib.Conj39CosineMesh
import Lib.Conj39CosineGrid

/- The first test in Ky Appendix E.2.1 bounds a positive part by a
   quadratic plus a cosine polynomial. On each interval the endpoint
   slack covers the curvature error. For the second test, evaluate a
   lower Taylor sum to bound exp(-x) by a reciprocal.
   All executable checks use kernel integers. -/
namespace Conj39WeightProofs

open QStab Conj39W1Bounds Conj39CosineMesh

/-! ## 1. Fixed-Point Integer Interval Arithmetic and Soundness -/

section Checker

def S : ℤ := 1000000000


lemma S_pos : (0 : ℤ) < S := by decide
lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by norm_num [S]

lemma ediv_le_div (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have h1 : (a / b) * b ≤ a := by
    have h2 := Int.ediv_mul_add_emod a b
    have h3 := Int.emod_nonneg a hb.ne'
    linarith
  have h1r : ((a / b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  exact (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr h1r

lemma div_le_ediv_ceil (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℤ) : ℝ) := by
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have h2 := Int.ediv_mul_add_emod (a + b - 1) b
    have h3 := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have h1r : (a : ℝ) ≤ (((a + b - 1) / b : ℤ) : ℝ) * (b : ℝ) := by exact_mod_cast h1
  exact (div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr h1r

def memI (x : ℝ) (I : ℤ × ℤ) : Prop :=
  (I.1 : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) / (S : ℝ)

open Conj39CosineGrid

def center (n : ℕ) : ℤ :=
  ((approx n:ℤ)*S)/(scale:ℤ) - S

def cosAngleI (t : ℤ) (a : ℕ) : ℤ × ℤ :=
  if 0 ≤ t ∧ t.toNat * a ≤ 26214400 then
    let u := center (t.toNat*a)
    (u-21,u+21)
  else (-S,S)

lemma center_ok (n : ℕ) (hn : n ≤ 26214400) :
    memI (Real.cos ((n:ℝ)/256000)) (center n-21, center n+21) := by
  have ha := abs_le.mp (approx_spec n hn)
  have hq : (0:ℤ) < (scale:ℤ) := by decide
  have lo := ediv_le_div ((approx n:ℤ)*S) hq
  have hi : ((approx n:ℤ)*S:ℝ) < (((((approx n:ℤ)*S)/(scale:ℤ) : ℤ):ℝ)+1)*(scale:ℝ) := by
    have ht := Int.emod_lt_of_pos ((approx n:ℤ)*S) hq
    have he := Int.ediv_mul_add_emod ((approx n:ℤ)*S) (scale:ℤ)
    have hx : (approx n:ℤ)*S < (((approx n:ℤ)*S)/(scale:ℤ)+1)*(scale:ℤ) := by
      linarith
    exact_mod_cast hx
  unfold memI center
  norm_num [scale,S] at ha lo hi ⊢
  constructor <;> linarith only [ha.1,ha.2,lo,hi]

lemma memI_cosAngleI (t : ℤ) (a : ℕ) :
    memI (Real.cos (((t : ℝ) / 1000) * ((a : ℝ) / 256))) (cosAngleI t a) := by
  unfold cosAngleI
  split
  next h =>
    have hr : (t.toNat:ℝ) = (t:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h.1
    have he : (((t.toNat*a:ℕ):ℝ)/256000) = ((t:ℝ)/1000)*(a/256) := by
      rw [Nat.cast_mul,hr]; ring
    rw [← he]
    exact center_ok _ h.2
  next =>
    unfold memI
    norm_num [S]
    constructor
    · linarith only [Real.neg_one_le_cos (((t:ℝ)/1000)*(a/256))]
    · linarith only [Real.cos_le_one (((t:ℝ)/1000)*(a/256))]

/-! ### Mesh Checker for `hE12` -/

def toRatTerms (terms : List (ℤ × ℤ)) : List (ℚ × ℚ) :=
  terms.map (fun p => ((p.1 : ℚ) / 1000, (p.2 : ℚ)))

noncomputable def toRealTerms (terms : List (ℤ × ℤ)) : List (ℝ × ℝ) :=
  terms.map (fun p => ((p.1 : ℝ) / 1000, (p.2 : ℝ)))

def waveLo (terms : List (ℤ × ℤ)) (a : ℕ) : ℤ :=
  (terms.map (fun p =>
    let ci := cosAngleI p.1 a
    if 0 ≤ p.2 then p.2 * ci.1 else p.2 * ci.2)).sum

lemma waveLo_le_wave (terms : List (ℤ × ℤ)) (a : ℕ) :
    (waveLo terms a : ℝ) / (S : ℝ) ≤ wave (toRealTerms terms) ((a : ℝ) / 256) := by
  induction terms with
  | nil => simp [waveLo, wave, toRealTerms]
  | cons p ps ih =>
      simp only [waveLo, wave, toRealTerms, List.map_cons, List.sum_cons] at *
      have hcos := memI_cosAngleI p.1 a
      unfold memI at hcos
      have hterm : ((if 0 ≤ p.2 then p.2 * (cosAngleI p.1 a).1 else p.2 * (cosAngleI p.1 a).2 : ℤ) : ℝ) / (S : ℝ) ≤
          (p.2 : ℝ) * Real.cos (((p.1 : ℝ) / 1000) * ((a : ℝ) / 256)) := by
        split_ifs with hp
        · have hpR : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp
          have := mul_le_mul_of_nonneg_left hcos.1 hpR
          push_cast; linarith [show (p.2 : ℝ) * ((cosAngleI p.1 a).1 : ℝ) / (S : ℝ) =
            (p.2 : ℝ) * (((cosAngleI p.1 a).1 : ℝ) / (S : ℝ)) by ring]
        · have hpR : (p.2 : ℝ) ≤ 0 := by
            have : p.2 < 0 := not_le.mp hp
            exact_mod_cast this.le
          have := mul_le_mul_of_nonpos_left hcos.2 hpR
          push_cast; linarith [show (p.2 : ℝ) * ((cosAngleI p.1 a).2 : ℝ) / (S : ℝ) =
            (p.2 : ℝ) * (((cosAngleI p.1 a).2 : ℝ) / (S : ℝ)) by ring]
      rw [Int.cast_add,add_div]
      exact add_le_add hterm ih

def bendNum (terms : List (ℤ × ℤ)) : ℤ :=
  (terms.map (fun p => |p.2| * p.1 * p.1)).sum

lemma bend_eq_bendNum (terms : List (ℤ × ℤ)) :
    bend (toRealTerms terms) = (bendNum terms : ℝ) / 1000000 := by
  induction terms with
  | nil => simp [bend, bendNum, toRealTerms]
  | cons p ps ih =>
      simp only [bend, bendNum, toRealTerms, List.map_cons, List.sum_cons] at *
      rw [ih]
      push_cast
      ring

def sizeInt (terms : List (ℤ × ℤ)) : ℤ :=
  (terms.map (fun p => |p.2|)).sum

lemma size_eq_sizeInt (terms : List (ℤ × ℤ)) :
    size (toRealTerms terms) = (sizeInt terms : ℝ) := by
  induction terms with
  | nil => simp [size, sizeInt, toRealTerms]
  | cons p ps ih =>
      simp only [size, sizeInt, toRealTerms, List.map_cons, List.sum_cons] at *
      rw [ih]; push_cast; rfl

def cellPtOk (M l z b : ℤ) (terms : List (ℤ × ℤ)) (bn : ℤ) (a d : ℕ) : Bool :=
  let lhs1 : ℤ := max 0 (M * (a : ℤ) * 256 - l * 65536) * 8000000 * S
  let lhs2 : ℤ := (2 * b * 1000000 + bn) * ((d : ℤ) * (d : ℤ)) * S
  let rhsPoly : ℤ := (z * 65536 + b * ((a : ℤ) * (a : ℤ))) * 8000000 * S
  let rhsWave : ℤ := waveLo terms a * 524288000000
  decide (lhs1 + lhs2 ≤ rhsPoly + rhsWave)

lemma cellPt_of_ok {M l z b : ℤ} {terms : List (ℤ × ℤ)} {a d : ℕ}
    (hok : cellPtOk M l z b terms (bendNum terms) a d = true) :
    max 0 ((M : ℝ) * ((a : ℝ) / 256) - (l : ℝ)) +
      (2 * (b : ℝ) + bend (toRealTerms terms)) * (((d : ℝ) / 256) ^ 2) / 8 ≤
      env (toRealTerms terms) (z : ℝ) (b : ℝ) ((a : ℝ) / 256) := by
  have hI := of_decide_eq_true hok
  have hR : ((max 0 (M * (a : ℤ) * 256 - l * 65536) * 8000000 * S +
      (2 * b * 1000000 + bendNum terms) * ((d : ℤ) * (d : ℤ)) * S : ℤ) : ℝ) ≤
      (((z * 65536 + b * ((a : ℤ) * (a : ℤ))) * 8000000 * S +
        waveLo terms a * 524288000000 : ℤ) : ℝ) := by exact_mod_cast hI
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hD : (0 : ℝ) < 524288000000 * (S : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hR hD.le
  have hwave := waveLo_le_wave terms a
  have hbend := bend_eq_bendNum terms
  have hmax : (max (0 : ℤ) (M * (a : ℤ) * 256 - l * 65536) : ℝ) * 8000000 * (S : ℝ) /
      (524288000000 * (S : ℝ)) = max 0 ((M : ℝ) * ((a : ℝ) / 256) - (l : ℝ)) := by
    push_cast
    rcases le_total (0 : ℝ) ((M : ℝ) * ((a : ℝ) / 256) - (l : ℝ)) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : (0 : ℝ) ≤ (M : ℝ) * (a : ℝ) * 256 - (l : ℝ) * 65536)]
      field_simp; ring
    · rw [max_eq_left h, max_eq_left (by linarith : (M : ℝ) * (a : ℝ) * 256 - (l : ℝ) * 65536 ≤ 0)]
      ring
  unfold env
  rw [hbend]
  push_cast at hdiv
  have hrew1 : ((max (0 : ℤ) (M * (a : ℤ) * 256 - l * 65536) : ℝ) * 8000000 * (S : ℝ) +
      (2 * (b : ℝ) * 1000000 + (bendNum terms : ℝ)) * ((d : ℝ) * (d : ℝ)) * (S : ℝ)) /
      (524288000000 * (S : ℝ)) =
      max 0 ((M : ℝ) * ((a : ℝ) / 256) - (l : ℝ)) +
        (2 * (b : ℝ) + (bendNum terms : ℝ) / 1000000) * (((d : ℝ) / 256) ^ 2) / 8 := by
    rw [add_div, hmax]
    congr 1
    field_simp
    ring
  have hrew2 : (((z : ℝ) * 65536 + (b : ℝ) * ((a : ℝ) * (a : ℝ))) * 8000000 * (S : ℝ) +
      (waveLo terms a : ℝ) * 524288000000) / (524288000000 * (S : ℝ)) =
      (z : ℝ) + (b : ℝ) * ((a : ℝ) / 256) ^ 2 + (waveLo terms a : ℝ) / (S : ℝ) := by
    field_simp
    ring
  push_cast at hrew1
  rw [hrew1, hrew2] at hdiv
  linarith

def checkPairs (M l z b : ℤ) (terms : List (ℤ × ℤ)) (bn : ℤ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, a' :: rest =>
      decide (a < a') &&
      cellPtOk M l z b terms bn a (a' - a) &&
      cellPtOk M l z b terms bn a' (a' - a) &&
      checkPairs M l z b terms bn a' rest

def lastKnot : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, a' :: rest => lastKnot a' rest

lemma mesh_pairs_sound {M l z b : ℤ} {terms : List (ℤ × ℤ)}
    (hb : (0 : ℝ) ≤ (b : ℝ)) :
    ∀ (rest : List ℕ) (a : ℕ),
      checkPairs M l z b terms (bendNum terms) a rest = true →
      ∀ t : ℝ, (a : ℝ) / 256 ≤ t → t < (lastKnot a rest : ℝ) / 256 →
        max 0 ((M : ℝ) * t - (l : ℝ)) ≤ env (toRealTerms terms) (z : ℝ) (b : ℝ) t
  | [], a, _, t, hlo, hhi => by
      simp only [lastKnot] at hhi
      linarith
  | a' :: rest, a, hok, t, hlo, hhi => by
      simp only [checkPairs, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨hlt, hp1⟩, hp2⟩, hrest⟩
      have hltN : a < a' := of_decide_eq_true hlt
      have hltR : (a : ℝ) / 256 < (a' : ℝ) / 256 := by
        have : (a : ℝ) < (a' : ℝ) := by exact_mod_cast hltN
        linarith
      have hdR : ((a' - a : ℕ) : ℝ) / 256 = (a' : ℝ) / 256 - (a : ℝ) / 256 := by
        rw [Nat.cast_sub hltN.le]; ring
      rcases le_or_gt t ((a' : ℝ) / 256) with hle | hgt
      · have hc1 := cellPt_of_ok hp1
        have hc2 := cellPt_of_ok hp2
        have hsq : ((a : ℝ) / 256 - (a' : ℝ) / 256) ^ 2 = (((a' - a : ℕ) : ℝ) / 256) ^ 2 := by
          rw [hdR]; ring
        refine cell hb hltR hlo hle ?_ ?_
        · rw [hsq]; exact hc1
        · rw [hsq]; exact hc2
      · exact mesh_pairs_sound hb rest a' hrest t hgt.le hhi


def checkMesh (M l z b : ℤ) (terms : List (ℤ × ℤ)) (Xt : ℕ) (knots : List ℕ) : Bool :=
  decide (0 ≤ b) &&
  decide (M ≤ 2 * b * (Xt : ℤ)) &&
  decide (max 0 (M * (Xt : ℤ) - l) ≤ z + b * ((Xt : ℤ) * (Xt : ℤ)) - sizeInt terms) &&
  decide (lastKnot 0 knots = 256 * Xt) &&
  checkPairs M l z b terms (bendNum terms) 0 knots

lemma hE12_of_checkMesh {M l z b : ℤ} {terms : List (ℤ × ℤ)} {Xt : ℕ} {knots : List ℕ}
    (hok : checkMesh M l z b terms Xt knots = true) :
    ∀ x : ℝ, 0 ≤ x →
      max 0 (((M : ℚ) : ℝ) * x - ((l : ℚ) : ℝ)) ≤
        ((z : ℚ) : ℝ) + ((b : ℚ) : ℝ) * x ^ 2 +
          ((toRatTerms terms).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum := by
  simp only [checkMesh, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hbI, hsI⟩, htailI⟩, hlastI⟩, hpairs⟩
  have hb : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast of_decide_eq_true hbI
  have hs : (M : ℝ) ≤ 2 * (b : ℝ) * (Xt : ℝ) := by exact_mod_cast of_decide_eq_true hsI
  have htailZ := of_decide_eq_true htailI
  have htail : max 0 ((M : ℝ) * (Xt : ℝ) - (l : ℝ)) ≤
      (z : ℝ) + (b : ℝ) * (Xt : ℝ) ^ 2 - size (toRealTerms terms) := by
    rw [size_eq_sizeInt]
    have hR : ((max 0 (M * (Xt : ℤ) - l) : ℤ) : ℝ) ≤
        ((z + b * ((Xt : ℤ) * (Xt : ℤ)) - sizeInt terms : ℤ) : ℝ) := by exact_mod_cast htailZ
    push_cast at hR
    linarith [show (Xt : ℝ) ^ 2 = (Xt : ℝ) * (Xt : ℝ) by ring]
  have hlast : lastKnot 0 knots = 256 * Xt := of_decide_eq_true hlastI
  have hmap : ∀ x : ℝ,
      ((toRatTerms terms).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum =
        wave (toRealTerms terms) x := by
    intro x
    unfold toRatTerms toRealTerms wave
    rw [List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp]
    push_cast
    rfl
  intro x hx
  push_cast
  rw [hmap x]
  change max 0 ((M : ℝ) * x - (l : ℝ)) ≤ env (toRealTerms terms) (z : ℝ) (b : ℝ) x
  rcases le_or_gt (Xt : ℝ) x with hge | hlt
  · have hh := lower (toRealTerms terms) x
    have hp : 0 ≤ (b : ℝ) * (x - (Xt : ℝ)) ^ 2 := by positivity
    have ht2 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hge)
    have hb2 := mul_nonneg (mul_nonneg hb (Nat.cast_nonneg (α := ℝ) Xt)) (sub_nonneg.mpr hge)
    unfold env
    apply max_le
    · linarith only [hh, hp, hb2, (le_max_left _ _).trans htail]
    · linarith only [hh, hp, ht2, (le_max_right _ _).trans htail]
  · refine mesh_pairs_sound hb knots 0 hpairs x (by norm_num; exact hx) ?_
    rw [hlast]
    push_cast
    linarith

/-! ### Fixed-Point Checker for `hE13` -/

def expLoLoop (t2 : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | n + 1, i, term, acc =>
      let next := (term * t2) / (2000000 * (i : ℤ))
      expLoLoop t2 n (i + 1) next (acc + next)

def expLoS (t : ℤ) : ℤ :=
  expLoLoop (t * t) 27 1 S S

lemma expLoLoop_sound (t : ℤ) :
    ∀ (n i : ℕ) (term acc : ℤ),
      0 ≤ term →
      (term : ℝ) / (S : ℝ) ≤ (((t : ℝ) / 1000) ^ 2 / 2) ^ (i - 1) / ((i - 1).factorial : ℝ) →
      1 ≤ i →
      (acc : ℝ) / (S : ℝ) ≤
        ∑ j ∈ Finset.range i, (((t : ℝ) / 1000) ^ 2 / 2) ^ j / (j.factorial : ℝ) →
      (expLoLoop (t * t) n i term acc : ℝ) / (S : ℝ) ≤
        ∑ j ∈ Finset.range (i + n), (((t : ℝ) / 1000) ^ 2 / 2) ^ j / (j.factorial : ℝ)
  | 0, i, _, acc, _, _, _, hacc => by simpa [expLoLoop] using hacc
  | n + 1, i, term, acc, hterm0, hterm, hi1, hacc => by
      simp only [expLoLoop]
      set v : ℝ := ((t : ℝ) / 1000) ^ 2 / 2
      have hv0 : 0 ≤ v := by positivity
      have hden : (0 : ℤ) < 2000000 * (i : ℤ) := by positivity
      have hnext0 : 0 ≤ (term * (t * t)) / (2000000 * (i : ℤ)) :=
        Int.ediv_nonneg (mul_nonneg hterm0 (mul_self_nonneg t)) hden.le
      have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
      have hnext_le : (((term * (t * t)) / (2000000 * (i : ℤ)) : ℤ) : ℝ) / (S : ℝ) ≤
          v ^ i / (i.factorial : ℝ) := by
        have h1 := div_le_div_of_nonneg_right (ediv_le_div (term * (t * t)) hden) hS.le
        have hrew : ((term * (t * t) : ℤ) : ℝ) / ((2000000 * (i : ℤ) : ℤ) : ℝ) / (S : ℝ) =
            ((term : ℝ) / (S : ℝ)) * v / (i : ℝ) := by
          unfold v; push_cast; field_simp; ring
        rw [hrew] at h1
        have h2 : ((term : ℝ) / (S : ℝ)) * v / (i : ℝ) ≤
            (v ^ (i - 1) / ((i - 1).factorial : ℝ)) * v / (i : ℝ) := by
          gcongr
        have hfac : (v ^ (i - 1) / ((i - 1).factorial : ℝ)) * v / (i : ℝ) =
            v ^ i / (i.factorial : ℝ) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          simp only [Nat.succ_sub_one, Nat.factorial_succ, pow_succ]
          push_cast
          field_simp
        exact h1.trans (h2.trans hfac.le)
      have hacc' : ((acc + (term * (t * t)) / (2000000 * (i : ℤ)) : ℤ) : ℝ) / (S : ℝ) ≤
          ∑ j ∈ Finset.range (i + 1), v ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_succ]
        push_cast
        linarith [show ((acc : ℝ) + (((term * (t * t)) / (2000000 * (i : ℤ)) : ℤ) : ℝ)) / (S : ℝ) =
          (acc : ℝ) / (S : ℝ) + (((term * (t * t)) / (2000000 * (i : ℤ)) : ℤ) : ℝ) / (S : ℝ) by ring]
      have hstep := expLoLoop_sound t n (i + 1) ((term * (t * t)) / (2000000 * (i : ℤ)))
        (acc + (term * (t * t)) / (2000000 * (i : ℤ))) hnext0 (by simpa using hnext_le) (by omega) hacc'
      have hidx : i + 1 + n = i + (n + 1) := by omega
      rwa [hidx] at hstep

lemma expLoLoop_ge_acc (t2 : ℤ) (ht2 : 0 ≤ t2) :
    ∀ (n i : ℕ) (term acc : ℤ), 0 ≤ term → 1 ≤ i → acc ≤ expLoLoop t2 n i term acc
  | 0, _, _, _, _, _ => le_rfl
  | n + 1, i, term, acc, hterm0, hi1 => by
      simp only [expLoLoop]
      have hden : (0 : ℤ) < 2000000 * (i : ℤ) := by positivity
      have hnext0 : 0 ≤ (term * t2) / (2000000 * (i : ℤ)) :=
        Int.ediv_nonneg (mul_nonneg hterm0 ht2) hden.le
      exact (le_add_of_nonneg_right hnext0).trans
        (expLoLoop_ge_acc t2 ht2 n (i + 1) _ _ hnext0 (by omega))

lemma expLoS_pos (t : ℤ) : 0 < expLoS t := by
  have h := expLoLoop_ge_acc (t * t) (mul_self_nonneg t) 27 1 S S S_pos.le (by omega)
  exact lt_of_lt_of_le S_pos h

lemma expLoS_le_exp (t : ℤ) :
    (expLoS t : ℝ) / (S : ℝ) ≤ Real.exp (((t : ℝ) / 1000) ^ 2 / 2) := by
  have h1 := expLoLoop_sound t 27 1 S S S_pos.le
    (by simp [div_self S_pos_real.ne']) (by omega)
    (by simp [div_self S_pos_real.ne'])
  have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ ((t : ℝ) / 1000) ^ 2 / 2) 28
  exact h1.trans h2

def e13TermUb (M k : ℤ) (p : ℤ × ℤ) : ℤ :=
  if p.2 < 0 ∧ p.1 * M ≤ 1570 * k then 0
  else
    let el := expLoS p.1
    (|p.2| * S * S + el - 1) / el

def checkE13 (M k y z b : ℤ) (terms : List (ℤ × ℤ)) : Bool :=
  decide ((z + b) * S + (terms.map (e13TermUb M k)).sum ≤ y * S)

lemma e13TermUb_sound (M k : ℤ) (p : ℤ × ℤ) :
    charfunTermBound ((M : ℚ) : ℝ) ((k : ℚ) : ℝ) (((p.1 : ℚ) / 1000 : ℚ) : ℝ) ((p.2 : ℚ) : ℝ) ≤
      (e13TermUb M k p : ℝ) / (S : ℝ) := by
  unfold charfunTermBound e13TermUb
  push_cast
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2
    have hc : p.2 < 0 := by exact_mod_cast h1.1
    have ht : p.1 * M ≤ 1570 * k := by
      have hr : (p.1 : ℝ) * (M : ℝ) ≤ 1570 * (k : ℝ) := by linarith [h1.2]
      exact_mod_cast hr
    exact ⟨hc, ht⟩
  · exfalso; apply h1
    refine ⟨by exact_mod_cast h2.1, ?_⟩
    have hr : (p.1 : ℝ) * (M : ℝ) ≤ 1570 * (k : ℝ) := by exact_mod_cast h2.2
    linarith
  · set el := expLoS p.1
    have hel_pos : 0 < el := expLoS_pos p.1
    have hel_posR : (0 : ℝ) < (el : ℝ) := by exact_mod_cast hel_pos
    have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
    have hexp := expLoS_le_exp p.1
    have hexp_neg : Real.exp (-(((p.1 : ℝ) / 1000) ^ 2) / 2) ≤ (S : ℝ) / (el : ℝ) := by
      rw [show -(((p.1 : ℝ) / 1000) ^ 2) / 2 = -(((p.1 : ℝ) / 1000) ^ 2 / 2) by ring, Real.exp_neg]
      have hpos : (0 : ℝ) < (el : ℝ) / (S : ℝ) := div_pos hel_posR hS
      have hinv := inv_anti₀ hpos hexp
      simpa [inv_div] using hinv
    have hceil := div_le_ediv_ceil (|p.2| * S * S) hel_pos
    have hmul := mul_le_mul_of_nonneg_left hexp_neg (abs_nonneg (p.2 : ℝ))
    have h2 : |(p.2 : ℝ)| * ((S : ℝ) / (el : ℝ)) ≤
        (((|p.2| * S * S + el - 1) / el : ℤ) : ℝ) / (S : ℝ) := by
      have hd := div_le_div_of_nonneg_right hceil hS.le
      push_cast at hd
      linarith [show |(p.2 : ℝ)| * (S : ℝ) * (S : ℝ) / (el : ℝ) / (S : ℝ) =
        |(p.2 : ℝ)| * ((S : ℝ) / (el : ℝ)) by field_simp]
    exact hmul.trans h2

lemma hE13_of_checkE13 {M k y z b : ℤ} {terms : List (ℤ × ℤ)}
    (hok : checkE13 M k y z b terms = true) :
    ((z : ℚ) : ℝ) + ((b : ℚ) : ℝ) +
      ((toRatTerms terms).map (fun p =>
        charfunTermBound ((M : ℚ) : ℝ) ((k : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((y : ℚ) : ℝ) := by
  have hI := of_decide_eq_true hok
  have hR : (((z + b) * S + (terms.map (e13TermUb M k)).sum : ℤ) : ℝ) ≤ ((y * S : ℤ) : ℝ) := by
    exact_mod_cast hI
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hsum_le :
      ((toRatTerms terms).map (fun p =>
        charfunTermBound ((M : ℚ) : ℝ) ((k : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤
      ((terms.map (e13TermUb M k)).sum : ℝ) / (S : ℝ) := by
    clear hR hI hok
    induction terms with
    | nil => simp [toRatTerms]
    | cons p ps ih =>
        simp only [toRatTerms, List.map_cons, List.sum_cons] at *
        have ht := e13TermUb_sound M k p
        rw [Int.cast_add, add_div]
        exact add_le_add ht ih
  have hdiv := div_le_div_of_nonneg_right hR hS.le
  simp only [Int.cast_add,Int.cast_mul] at hdiv
  have hrew1 : (((z : ℝ) + (b : ℝ)) * (S : ℝ) + ((terms.map (e13TermUb M k)).sum : ℝ)) / (S : ℝ) =
      (z : ℝ) + (b : ℝ) + ((terms.map (e13TermUb M k)).sum : ℝ) / (S : ℝ) := by
    field_simp
  have hrew2 : (y : ℝ) * (S : ℝ) / (S : ℝ) = (y : ℝ) := mul_div_cancel_right₀ _ hS.ne'
  rw [hrew1, hrew2] at hdiv
  simp only [Rat.cast_intCast] at hsum_le ⊢
  exact (add_le_add_right hsum_le _).trans hdiv

end Checker

end Conj39WeightProofs
