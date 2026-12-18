/-
  Generalized Linear-Curvature Origin Certification (`Conj39LinearCurvature`):
    1. Linear Curvature & `hRho` Concavity (`L`, `linear_to_curvature`, `corrected_curvature`,
       `hRho_chord`).
    2. Generalized Horner Evaluator (`hornerAux`, `horner`, `checkP`, `checkP_sound`) and
       4-Bernstein Endpoint-Chord Projection (`proj`, `allP`, `gridTerms`, `grid`, `grid_sound`).
    3. Midpoint-Pinned Curve Jet & Curvature (`curveP`, `dcurveP`, `ddcurveP`, `pinned`,
       `pinned_curvature`, `pin`, `pin_sound`).
    4. Arbitrary `MidRhoBasis` → `Curve` Expansion (`basisToCurve`, `evalUBasis_eq_pinned`)
       supporting arbitrary `powers`, `mMax`, `.lin` / zero-`d` `.quad` bases, and arbitrary
       `(rLo, rHi, cMax, q)` without hardcoded `r ≤ 3/10` or `q ∈ [1/2, 54/100]` caps.
    5. Decidable Origin Checker & Soundness (`linearCurvatureGrid_ok`,
       `linearCurvatureGrid_sound`).

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39MidRhoBase
import Lib.Conj39MidRhoEval
import Lib.Conj39MidRhoU
import Lib.Conj39PowerConvex

namespace MflConj39LinearCurvature

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39PowerConvex

/-! ### 1. Linear Curvature Condition & `hRho` Chord Concavity -/

section LinearCurvature

/-- Linear sufficient condition in value `u`, first derivative `v`, and second derivative `w`. -/
def L (k q c u v w : ℝ) : ℝ :=
  c ^ 2 * w + k * (2 * q * c * v - q ^ 2 * u)

theorem linear_to_curvature {k q c u v w ρ : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hk : 0 ≤ k) (hr : k ≤ 1 - ρ ^ 2)
    (hl : 0 ≤ L k q c u v w) :
    0 ≤ u * w + (1 - ρ ^ 2) * v ^ 2 := by
  have he : c ^ 2 * (u * w + (1 - ρ ^ 2) * v ^ 2) =
      u * L k q c u v w + k * (c * v - q * u) ^ 2 + (1 - ρ ^ 2 - k) * (c * v) ^ 2 := by
    unfold L
    ring
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hc)
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg hu hl) (mul_nonneg hk (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

theorem hRho_chord {r s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    a * hRho r + b * hRho s ≤ hRho (a * r + b * s) := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
    apply Real.le_sqrt_of_sq_le
    have eq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 + a * b * (Real.sqrt x - Real.sqrt y) ^ 2 =
        (a + b) * (a * (Real.sqrt x) ^ 2 + b * (Real.sqrt y) ^ 2) := by ring
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy, hab, one_mul] at eq
    exact le_trans (le_add_of_nonneg_right (by positivity)) eq.le
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hp := aux ((1 + r) / 2) ((1 + s) / 2) (by linarith) (by linarith)
  have hm := aux ((1 - r) / 2) ((1 - s) / 2) (by linarith) (by linarith)
  rw [show a * ((1 + r) / 2) + b * ((1 + s) / 2) = (1 + (a * r + b * s)) / 2 by linarith] at hp
  rw [show a * ((1 - r) / 2) + b * ((1 - s) / 2) = (1 - (a * r + b * s)) / 2 by linarith] at hm
  unfold hRho
  linarith only [hp, hm]

end LinearCurvature

/-! ### 2. Generalized Horner Evaluator & 4-Bernstein Projection -/

section HornerAndBernstein

abbrev ExpQ := Nat × Nat
abbrev Terms := List (ExpQ × ℚ)
abbrev Curve := List (ExpQ × ℚ × ℚ)

noncomputable def evalP (c : ℝ) : Terms → ℝ
  | [] => 0
  | (p, a) :: tl => (a : ℝ) * c ^ dyadicToReal p + evalP c tl

def hornerAux (box : RatInterval) (bc : Ball48) (p : ExpQ) : Terms → Ball48
  | [] => b0
  | (e, a) :: tl =>
    bMul (bPowDyadicDiffIv box bc e p)
      (bAdd (bOfRat a.num a.den) (hornerAux box bc e tl))

def horner (box : RatInterval) (p : ExpQ) (xs : Terms) : Ball48 :=
  hornerAux box box.toBall p xs

theorem hornerAux_sound {box : RatInterval} {bc : Ball48} {c : ℝ} (hc : 0 < c)
    (hm : box.mem c) (hbc : bc.contains c) (p : ExpQ) (xs : Terms)
    (h : (hornerAux box bc p xs).ok = true) :
    (hornerAux box bc p xs).contains (evalP c xs / c ^ dyadicToReal p) := by
  induction xs generalizing p with
  | nil => simpa [hornerAux, evalP] using b0_sound
  | cons t tl ih =>
    rcases t with ⟨e, a⟩
    rw [hornerAux] at h ⊢
    obtain ⟨h1, h2⟩ := bMul_ok_imp h
    obtain ⟨h3, h4⟩ := bAdd_ok_imp h2
    have he := bPowDyadicDiffIv_sound box e p hm hbc hc.le h1
    have hf := bMul_sound he (bAdd_sound (bOfRat_rat_sound a h3) (ih e h4) h2) h
    rw [evalP]
    rw [Real.rpow_sub hc] at hf
    have hne := (Real.rpow_pos_of_pos hc (dyadicToReal e)).ne'
    have hne' := (Real.rpow_pos_of_pos hc (dyadicToReal p)).ne'
    convert hf using 1
    field_simp

theorem horner_sound {box : RatInterval} {c : ℝ} (hc : 0 < c)
    (hm : box.mem c) (hb : box.toBall.ok = true) (p : ExpQ) (xs : Terms)
    (h : (horner box p xs).ok = true) :
    (horner box p xs).contains (evalP c xs / c ^ dyadicToReal p) :=
  hornerAux_sound hc hm (RatInterval.toBall_sound hm hb) p xs h

def checkP (box : RatInterval) (p : ExpQ) (xs : Terms) : Bool :=
  let bc := box.toBall
  bc.ok &&
    let h := hornerAux box bc p xs
    h.ok && bIsPos h

theorem checkP_sound {box : RatInterval} {c : ℝ} (hc : 0 < c)
    (hm : box.mem c) {p : ExpQ} {xs : Terms} (h : checkP box p xs = true) :
    0 < evalP c xs := by
  simp only [checkP, Bool.and_eq_true] at h
  have hbc := RatInterval.toBall_sound hm h.1
  have hp := bIsPos_sound h.2.2 (hornerAux_sound hc hm hbc p xs h.2.1)
  simpa using (lt_div_iff₀ (Real.rpow_pos_of_pos hc (dyadicToReal p))).mp hp

def coef (q k p : ℚ) : ℚ :=
  p * (p - 1) + k * (2 * q * p - q ^ 2)

def proj (j : Nat) (q l r : ℚ) (xs : Curve) : Terms :=
  xs.map fun (e, u, v) =>
    let p := dyadicToRat e
    let cL := coef q (1 - l * l) p
    let cM := coef q (1 - l * r) p
    let cR := coef q (1 - r * r) p
    (e, match j with
      | 0 => cL * u
      | 1 => cL * v + 2 * cM * u
      | 2 => cR * u + 2 * cM * v
      | _ => cR * v)

noncomputable def linP (c a b k q : ℝ) : Curve → ℝ
  | [] => 0
  | (e, u, v) :: tl =>
    let p := dyadicToReal e
    (a * (u : ℝ) + b * (v : ℝ)) * (p * (p - 1) + k * (2 * q * p - q ^ 2)) * c ^ p +
      linP c a b k q tl

theorem bernstein (c a b : ℝ) (q l r : ℚ) (xs : Curve) :
    linP c a b ((a + b) ^ 2 - (a * (l : ℝ) + b * (r : ℝ)) ^ 2) q xs =
      a ^ 3 * evalP c (proj 0 q l r xs) +
      a ^ 2 * b * evalP c (proj 1 q l r xs) +
      a * b ^ 2 * evalP c (proj 2 q l r xs) +
      b ^ 3 * evalP c (proj 3 q l r xs) +
      (1 - (a + b) ^ 2) * linP c a b 0 q xs := by
  induction xs with
  | nil => simp [linP, proj, evalP]
  | cons t tl ih =>
    rcases t with ⟨e, u, v⟩
    simp only [linP, ih, proj, List.map_cons, evalP, coef]
    push_cast
    simp only [dyadicToRat_cast]
    ring

def allPTerms (box : RatInterval) (p : ExpQ) (p0 p1 p2 p3 : Terms) : Bool :=
  checkP box p p0 && checkP box p p1 && checkP box p p2 && checkP box p p3

def allP (box : RatInterval) (p : ExpQ) (q l r : ℚ) (xs : Curve) : Bool :=
  allPTerms box p (proj 0 q l r xs) (proj 1 q l r xs) (proj 2 q l r xs) (proj 3 q l r xs)

theorem allPTerms_sound {c a b : ℝ} {q l r : ℚ} {xs : Curve} {p : ExpQ} {box : RatInterval}
    (hc : 0 < c) (hm : box.mem c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : allPTerms box p (proj 0 q l r xs) (proj 1 q l r xs) (proj 2 q l r xs) (proj 3 q l r xs) = true) :
    0 ≤ linP c a b (1 - (a * (l : ℝ) + b * (r : ℝ)) ^ 2) q xs := by
  have e := bernstein c a b q l r xs
  rw [hab, one_pow, sub_self, zero_mul, add_zero] at e
  rw [e]
  simp only [allPTerms, Bool.and_eq_true] at h
  have h0 := checkP_sound hc hm h.1.1.1
  have h1 := checkP_sound hc hm h.1.1.2
  have h2 := checkP_sound hc hm h.1.2
  have h3 := checkP_sound hc hm h.2
  positivity

abbrev Terms4B := List (ExpQ × Ball48 × Ball48 × Ball48 × Ball48)

@[inline] private def bOfRatQ (q : ℚ) : Ball48 := bOfRat q.num q.den

private def proj4BGo (q kL kM kR : ℚ) : Curve → Terms4B
  | [] => []
  | (e, u, v) :: tl =>
    let p := dyadicToRat e
    let cL := coef q kL p
    let cM := coef q kM p
    let cR := coef q kR p
    (e, bOfRatQ (cL * u), bOfRatQ (cL * v + 2 * cM * u),
        bOfRatQ (cR * u + 2 * cM * v), bOfRatQ (cR * v)) :: proj4BGo q kL kM kR tl

/-- Fused 4-channel Bernstein projection: traverses `xs` once and precomputes `Ball48` entries. -/
def proj4B (q l r : ℚ) (xs : Curve) : Terms4B :=
  proj4BGo q (1 - l * l) (1 - l * r) (1 - r * r) xs

/-- Fused 4-channel Horner evaluation sharing `bPowDyadicDiffIv` across all 4 projections. -/
def horner4Aux (box : RatInterval) (bc : Ball48) (p : ExpQ) :
    Terms4B → Ball48 × Ball48 × Ball48 × Ball48
  | [] => (b0, b0, b0, b0)
  | (e, c0, c1, c2, c3) :: tl =>
    let pw := bPowDyadicDiffIv box bc e p
    let r := horner4Aux box bc e tl
    (bMul pw (bAdd c0 r.1), bMul pw (bAdd c1 r.2.1),
     bMul pw (bAdd c2 r.2.2.1), bMul pw (bAdd c3 r.2.2.2))

theorem horner4Aux_proj4B (box : RatInterval) (bc : Ball48) (p : ExpQ)
    (q l r : ℚ) (xs : Curve) :
    horner4Aux box bc p (proj4B q l r xs) =
      (hornerAux box bc p (proj 0 q l r xs),
       hornerAux box bc p (proj 1 q l r xs),
       hornerAux box bc p (proj 2 q l r xs),
       hornerAux box bc p (proj 3 q l r xs)) := by
  unfold proj4B
  induction xs generalizing p with
  | nil => rfl
  | cons t tl ih =>
    rcases t with ⟨e, u, v⟩
    have h0 : proj 0 q l r ((e, u, v) :: tl) =
        (e, coef q (1 - l * l) (dyadicToRat e) * u) :: proj 0 q l r tl := rfl
    have h1 : proj 1 q l r ((e, u, v) :: tl) =
        (e, coef q (1 - l * l) (dyadicToRat e) * v +
          2 * coef q (1 - l * r) (dyadicToRat e) * u) :: proj 1 q l r tl := rfl
    have h2 : proj 2 q l r ((e, u, v) :: tl) =
        (e, coef q (1 - r * r) (dyadicToRat e) * u +
          2 * coef q (1 - l * r) (dyadicToRat e) * v) :: proj 2 q l r tl := rfl
    have h3 : proj 3 q l r ((e, u, v) :: tl) =
        (e, coef q (1 - r * r) (dyadicToRat e) * v) :: proj 3 q l r tl := rfl
    rw [proj4BGo, horner4Aux, h0, h1, h2, h3, hornerAux, hornerAux, hornerAux, hornerAux, ih e]
    rfl

def allP4B (box : RatInterval) (p : ExpQ) (xs4 : Terms4B) : Bool :=
  let bc := box.toBall
  bc.ok &&
    let h := horner4Aux box bc p xs4
    h.1.ok && bIsPos h.1 && h.2.1.ok && bIsPos h.2.1 &&
      h.2.2.1.ok && bIsPos h.2.2.1 && h.2.2.2.ok && bIsPos h.2.2.2

theorem allP4B_sound {c a b : ℝ} {q l r : ℚ} {xs : Curve} {p : ExpQ} {box : RatInterval}
    (hc : 0 < c) (hm : box.mem c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : allP4B box p (proj4B q l r xs) = true) :
    0 ≤ linP c a b (1 - (a * (l : ℝ) + b * (r : ℝ)) ^ 2) q xs := by
  apply allPTerms_sound hc hm ha hb hab (p := p) (box := box)
  simp only [allP4B, horner4Aux_proj4B, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hbc, h0o, h0p, h1o, h1p, h2o, h2p, h3o, h3p⟩
  simp only [allPTerms, checkP, Bool.and_eq_true, hbc, h0o, h0p, h1o, h1p, h2o, h2p, h3o, h3p,
    and_self]

end HornerAndBernstein

/-! ### 3. Midpoint-Pinned Curve Jet & Grid Soundness -/

section PinnedCurvature

noncomputable def curveP (c a b : ℝ) : Curve → ℝ
  | [] => 0
  | (e, u, v) :: tl => (a * (u : ℝ) + b * (v : ℝ)) * c ^ dyadicToReal e + curveP c a b tl

noncomputable def dcurveP (c a b : ℝ) : Curve → ℝ
  | [] => 0
  | (e, u, v) :: tl =>
    let p := dyadicToReal e
    (a * (u : ℝ) + b * (v : ℝ)) * p * c ^ (p - 1) + dcurveP c a b tl

noncomputable def ddcurveP (c a b : ℝ) : Curve → ℝ
  | [] => 0
  | (e, u, v) :: tl =>
    let p := dyadicToReal e
    (a * (u : ℝ) + b * (v : ℝ)) * p * (p - 1) * c ^ (p - 1 - 1) + ddcurveP c a b tl

theorem jet (c a b : ℝ) (hc : 0 < c) (xs : Curve) :
    HasDerivAt (fun x => curveP x a b xs) (dcurveP c a b xs) c ∧
    HasDerivAt (fun x => dcurveP x a b xs) (ddcurveP c a b xs) c := by
  induction xs with
  | nil =>
    simp only [curveP, dcurveP, ddcurveP]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | cons t tl ih =>
    rcases t with ⟨e, u, v⟩
    let p := dyadicToReal e
    let w := a * (u : ℝ) + b * (v : ℝ)
    have dp (s : ℝ) : HasDerivAt (fun x : ℝ => x ^ s) (s * c ^ (s - 1)) c := by
      simpa using (hasDerivAt_id' c).rpow_const (p := s) (Or.inl hc.ne')
    simp only [curveP, dcurveP, ddcurveP]
    constructor
    · simpa only [mul_assoc, w, p] using ((dp p).const_mul w).fun_add ih.1
    · simpa only [mul_assoc, w, p] using ((dp (p - 1)).const_mul (w * p)).fun_add ih.2

theorem linP_eq (c a b k q : ℝ) (hc : 0 < c) (xs : Curve) :
    linP c a b k q xs =
    L k q c (curveP c a b xs) (dcurveP c a b xs) (ddcurveP c a b xs) := by
  induction xs with
  | nil => simp [linP, L, curveP, dcurveP, ddcurveP]
  | cons t tl ih =>
    rcases t with ⟨e, u, v⟩
    simp only [curveP, dcurveP, ddcurveP, linP, ih, L, Real.rpow_sub hc, Real.rpow_one]
    field_simp; ring

theorem corrected_curvature {c a b ρ d : ℝ} {xs : Curve} {q : ℝ}
    (hc : 0 < c) (hk : 0 ≤ 1 - ρ ^ 2)
    (hu : 0 ≤ curveP c a b xs + d * c * (1 - c))
    (hd : 0 ≤ d)
    (hφ : c * (2 + (1 - ρ ^ 2) * (4 * q - q ^ 2)) ≤ (1 - ρ ^ 2) * (2 * q - q ^ 2))
    (hp : 0 ≤ linP c a b (1 - ρ ^ 2) q xs) :
    0 ≤ (curveP c a b xs + d * c * (1 - c)) * (ddcurveP c a b xs - 2 * d) +
      (1 - ρ ^ 2) * (dcurveP c a b xs + d * (1 - 2 * c)) ^ 2 := by
  rw [linP_eq _ _ _ _ _ hc] at hp
  apply linear_to_curvature hc hu hk le_rfl (q := q)
  have h := add_nonneg hp (mul_nonneg (mul_nonneg hd hc.le) (sub_nonneg.mpr hφ))
  unfold L at h ⊢
  linarith only [h]

def iv (l r : ℚ) : RatInterval := ⟨l.num, l.den, r.num, r.den⟩

theorem mem_iv {l r : ℚ} {c : ℝ} (hl : (l : ℝ) ≤ c) (hr : c ≤ (r : ℝ)) : (iv l r).mem c := by
  unfold RatInterval.mem iv
  simpa only [Rat.cast_def] using And.intro hl hr

def gridTerms (p : ExpQ) (p0 p1 p2 p3 : Terms) (lo hi : ℚ) : List ℚ → Bool
  | [] => allPTerms (iv lo hi) p p0 p1 p2 p3
  | m :: ms => allPTerms (iv lo m) p p0 p1 p2 p3 && gridTerms p p0 p1 p2 p3 m hi ms

theorem gridTerms_sound {p : ExpQ} {q l r : ℚ} {xs : Curve} {lo hi : ℚ} {cuts : List ℚ}
    {c a b : ℝ} (hc : 0 < c) (hl : (lo : ℝ) ≤ c) (hh : c ≤ (hi : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : gridTerms p (proj 0 q l r xs) (proj 1 q l r xs) (proj 2 q l r xs) (proj 3 q l r xs) lo hi cuts = true) :
    0 ≤ linP c a b (1 - (a * (l : ℝ) + b * (r : ℝ)) ^ 2) q xs := by
  induction cuts generalizing lo with
  | nil =>
    exact allPTerms_sound hc (mem_iv hl hh) ha hb hab
      (by simpa [gridTerms] using h :
        allPTerms (iv lo hi) p (proj 0 q l r xs) (proj 1 q l r xs) (proj 2 q l r xs) (proj 3 q l r xs) = true)
  | cons m ms ih =>
    rw [gridTerms, Bool.and_eq_true] at h
    rcases le_total c (m : ℝ) with hm | hm
    · exact allPTerms_sound hc (mem_iv hl hm) ha hb hab h.1
    · exact ih hm h.2

def gridTerms4B (p : ExpQ) (xs4 : Terms4B) (lo hi : ℚ) : List ℚ → Bool
  | [] => allP4B (iv lo hi) p xs4
  | m :: ms => allP4B (iv lo m) p xs4 && gridTerms4B p xs4 m hi ms

theorem gridTerms4B_sound {p : ExpQ} {q l r : ℚ} {xs : Curve} {lo hi : ℚ} {cuts : List ℚ}
    {c a b : ℝ} (hc : 0 < c) (hl : (lo : ℝ) ≤ c) (hh : c ≤ (hi : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : gridTerms4B p (proj4B q l r xs) lo hi cuts = true) :
    0 ≤ linP c a b (1 - (a * (l : ℝ) + b * (r : ℝ)) ^ 2) q xs := by
  induction cuts generalizing lo with
  | nil => exact allP4B_sound hc (mem_iv hl hh) ha hb hab h
  | cons m ms ih =>
    rw [gridTerms4B, Bool.and_eq_true] at h
    rcases le_total c (m : ℝ) with hm | hm
    · exact allP4B_sound hc (mem_iv hl hm) ha hb hab h.1
    · exact ih hm h.2

def grid (p : ExpQ) (q l r : ℚ) (xs : Curve) (lo hi : ℚ) (cuts : List ℚ) : Bool :=
  gridTerms4B p (proj4B q l r xs) lo hi cuts

theorem grid_sound {p : ExpQ} {q l r : ℚ} {xs : Curve} {lo hi : ℚ} {cuts : List ℚ}
    {c a b : ℝ} (hc : 0 < c) (hl : (lo : ℝ) ≤ c) (hh : c ≤ (hi : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : grid p q l r xs lo hi cuts = true) :
    0 ≤ linP c a b (1 - (a * (l : ℝ) + b * (r : ℝ)) ^ 2) q xs :=
  gridTerms4B_sound hc hl hh ha hb hab h

def endP (xs : Curve) (s : Bool) : Terms :=
  xs.map fun (e, u, v) => (e, if s then v else u)

def pin (r : ℚ) (xs : Terms) : Bool :=
  let box := iv (1 / 2) (1 / 2)
  let z := bOfRat r.num r.den
  let diff := bSub (bHRho z) (horner box (0, 0) xs)
  z.ok && box.toBall.ok && diff.ok && bIsPos diff

theorem pin_sound {r : ℚ} {xs : Terms} (hr : |(r : ℝ)| ≤ 1) (h : pin r xs = true) :
    evalP (1 / 2) xs ≤ hRho (r : ℝ) := by
  simp only [pin, Bool.and_eq_true] at h
  have hh := bHRho_sound (bOfRat_rat_sound r h.1.1.1) hr (bSub_ok_imp h.1.2).1
  have hm : (iv (1 / 2) (1 / 2)).mem (1 / 2) := mem_iv (by norm_num) (by norm_num)
  have he := horner_sound (by norm_num) hm h.1.1.2 (0, 0) xs (bSub_ok_imp h.1.2).2
  have hp := bIsPos_sound h.2 (bSub_sound hh he h.1.2)
  simp [dyadicToReal] at hp
  linarith

theorem endP_interp (xs : Curve) (a b c : ℝ) :
    curveP c a b xs = a * evalP c (endP xs false) + b * evalP c (endP xs true) := by
  induction xs with
  | nil => simp [curveP, evalP, endP]
  | cons t tl ih =>
    rcases t with ⟨e, u, v⟩
    simp only [curveP, ih, endP]
    simp [evalP]
    ring

noncomputable def pinned (xs : Curve) (a b ρ c : ℝ) : ℝ :=
  curveP c a b xs + 4 * (hRho ρ - curveP (1 / 2) a b xs) * c * (1 - c)

theorem pinned_curvature {p : ExpQ} {q l r hi : ℚ} {xs : Curve} {cuts : List ℚ}
    {c a b ρ : ℝ} (hc : 0 < c) (hh : c ≤ (hi : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hρ : ρ = a * (l : ℝ) + b * (r : ℝ))
    (hl0 : 0 ≤ (l : ℝ)) (hlr : (l : ℝ) ≤ (r : ℝ)) (hr1 : (r : ℝ) ≤ 1)
    (hq0 : 0 ≤ (q : ℝ)) (hq2 : (q : ℝ) ≤ 2)
    (hphi : (hi : ℝ) * (2 + (1 - (l : ℝ) ^ 2) * (4 * q - q ^ 2)) ≤
      (1 - (r : ℝ) ^ 2) * (2 * q - q ^ 2))
    (h : (pin l (endP xs false) && pin r (endP xs true) &&
      grid p q l r xs 0 hi cuts) = true)
    (hu : 0 ≤ pinned xs a b ρ c) :
    0 ≤ pinned xs a b ρ c * deriv (deriv (pinned xs a b ρ)) c +
      (1 - ρ ^ 2) * (deriv (pinned xs a b ρ) c) ^ 2 := by
  simp only [Bool.and_eq_true] at h
  have hl_abs : |(l : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, le_trans hlr hr1⟩
  have hr_abs : |(r : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hρ_lo : (l : ℝ) ≤ ρ := by nlinarith
  have hρ_hi : ρ ≤ (r : ℝ) := by nlinarith
  have hρ0 : 0 ≤ ρ := le_trans hl0 hρ_lo
  have hρ1 : ρ ≤ 1 := le_trans hρ_hi hr1
  have hk_nn : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hk_ub : 1 - ρ ^ 2 ≤ 1 - (l : ℝ) ^ 2 := by nlinarith
  have hk_lb : 1 - (r : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith
  let d := 4 * (hRho ρ - curveP (1 / 2) a b xs)
  have hd : 0 ≤ d := by
    apply mul_nonneg (by norm_num)
    apply sub_nonneg.mpr
    rw [endP_interp, hρ]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (pin_sound hl_abs h.1.1) ha)
      (mul_le_mul_of_nonneg_left (pin_sound hr_abs h.1.2) hb)) (hRho_chord ha hb hab hl_abs hr_abs)
  have hp := grid_sound hc (by simpa using hc.le) hh ha hb hab h.2
  rw [← hρ] at hp
  have hv : ∀ x : ℝ, 0 < x → deriv (pinned xs a b ρ) x = dcurveP x a b xs + d * (1 - 2 * x) := by
    intro x hx
    have hg : HasDerivAt (fun t : ℝ => d * t * (1 - t)) (d * (1 - 2 * x)) x := by
      convert ((hasDerivAt_id' x).const_mul d).mul ((hasDerivAt_id' x).const_sub 1) using 1
      ring
    exact ((jet x a b hx xs).1.add hg).deriv
  have he : deriv (pinned xs a b ρ) =ᶠ[nhds c] (fun x => dcurveP x a b xs + d * (1 - 2 * x)) :=
    Filter.eventually_of_mem (lt_mem_nhds hc) hv
  have hw : HasDerivAt (fun t : ℝ => d * (1 - 2 * t)) (-(2 * d)) c := by
    convert (((hasDerivAt_id' c).const_mul 2).const_sub 1).const_mul d using 1
    ring
  rw [he.deriv_eq, ((jet c a b hc xs).2.fun_add hw).deriv, hv c hc, ← sub_eq_add_neg]
  apply corrected_curvature hc hk_nn hu hd _ hp
  have hq4 : 0 ≤ 4 * (q : ℝ) - (q : ℝ) ^ 2 := by nlinarith
  have hq2' : 0 ≤ 2 * (q : ℝ) - (q : ℝ) ^ 2 := by nlinarith
  have hcoeff_nn : 0 ≤ 2 + (1 - ρ ^ 2) * (4 * (q : ℝ) - (q : ℝ) ^ 2) :=
    add_nonneg (by norm_num) (mul_nonneg hk_nn hq4)
  have hcoeff_ub : 2 + (1 - ρ ^ 2) * (4 * (q : ℝ) - (q : ℝ) ^ 2) ≤
      2 + (1 - (l : ℝ) ^ 2) * (4 * (q : ℝ) - (q : ℝ) ^ 2) :=
    add_le_add_right (mul_le_mul_of_nonneg_right hk_ub hq4) 2
  have h1 : c * (2 + (1 - ρ ^ 2) * (4 * (q : ℝ) - (q : ℝ) ^ 2)) ≤
      (hi : ℝ) * (2 + (1 - (l : ℝ) ^ 2) * (4 * (q : ℝ) - (q : ℝ) ^ 2)) :=
    mul_le_mul hh hcoeff_ub hcoeff_nn (le_trans hc.le hh)
  have h2 : (1 - (r : ℝ) ^ 2) * (2 * (q : ℝ) - (q : ℝ) ^ 2) ≤
      (1 - ρ ^ 2) * (2 * (q : ℝ) - (q : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hk_lb hq2'
  exact le_trans h1 (le_trans hphi h2)

end PinnedCurvature

/-! ### 4. General `MidRhoBasis` → `Curve` Expansion (`basisToCurve`) -/

section BasisExpansion

def polyScale (s : ℤ) (p : List ℤ) : List ℤ :=
  p.map (s * ·)

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polySub (p q : List ℤ) : List ℤ :=
  polyAdd p (polyScale (-1) q)

noncomputable def polyEval (p : List ℤ) (c : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: tl => (a : ℝ) + c * polyEval tl c

private lemma polyEval_scale (s : ℤ) (p : List ℤ) (c : ℝ) :
    polyEval (polyScale s p) c = (s : ℝ) * polyEval p c := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a tl ih =>
    simp only [polyScale, List.map_cons, polyEval] at ih ⊢
    rw [ih]
    push_cast
    ring

private lemma polyEval_add (p q : List ℤ) (c : ℝ) :
    polyEval (polyAdd p q) c = polyEval p c + polyEval q c := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, ih]
      push_cast
      ring

private lemma polyEval_sub (p q : List ℤ) (c : ℝ) :
    polyEval (polySub p q) c = polyEval p c - polyEval q c := by
  unfold polySub
  rw [polyEval_add, polyEval_scale]
  push_cast
  ring

def chebShiftPair : ℕ → List ℤ × List ℤ
  | 0 => ([1], [1, -2])
  | m + 1 =>
    let (prev, cur) := chebShiftPair m
    (cur, polySub (polySub (polyScale 2 cur) (polyScale 4 (0 :: cur))) prev)

def chebShiftPoly (m : ℕ) : List ℤ :=
  (chebShiftPair m).1

private lemma polyEval_chebShiftPair (m : ℕ) (c : ℝ) :
    polyEval (chebShiftPair m).1 c = chebT m (1 - 2 * c) ∧
    polyEval (chebShiftPair m).2 c = chebT (m + 1) (1 - 2 * c) := by
  induction m with
  | zero =>
    simp [chebShiftPair, polyEval, chebT]
    ring
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [chebShiftPair]
    constructor
    · exact ih2
    · rw [polyEval_sub, polyEval_sub, polyEval_scale, polyEval_scale]
      have hz : polyEval (0 :: (chebShiftPair m).2) c = c * polyEval (chebShiftPair m).2 c := by
        simp [polyEval]
      rw [hz, ih1, ih2]
      change 2 * chebT (m + 1) (1 - 2 * c) - 4 * (c * chebT (m + 1) (1 - 2 * c)) - chebT m (1 - 2 * c) =
        2 * (1 - 2 * c) * chebT (m + 1) (1 - 2 * c) - chebT m (1 - 2 * c)
      ring

private lemma polyEval_chebShiftPoly (m : ℕ) (c : ℝ) :
    polyEval (chebShiftPoly m) c = chebT m (1 - 2 * c) :=
  (polyEval_chebShiftPair m c).1

def insertCurveTerm (e : ExpQ) (u v : ℚ) : Curve → Curve
  | [] => [(e, u, v)]
  | (e', u', v') :: tl =>
    let r := dyadicToRat e
    let r' := dyadicToRat e'
    if r < r' then (e, u, v) :: (e', u', v') :: tl
    else if r == r' then (e', u' + u, v' + v) :: tl
    else (e', u', v') :: insertCurveTerm e u v tl

private lemma curveP_insertCurveTerm (c a b : ℝ) (e : ExpQ) (u v : ℚ) (xs : Curve) :
    curveP c a b (insertCurveTerm e u v xs) =
      (a * (u : ℝ) + b * (v : ℝ)) * c ^ dyadicToReal e + curveP c a b xs := by
  induction xs with
  | nil => simp [insertCurveTerm, curveP]
  | cons t tl ih =>
    rcases t with ⟨e', u', v'⟩
    unfold insertCurveTerm
    dsimp only
    split_ifs with hlt heq
    · simp only [curveP]
    · have hrat : dyadicToRat e = dyadicToRat e' := beq_iff_eq.mp heq
      have hreal : dyadicToReal e = dyadicToReal e' := by
        rw [← dyadicToRat_cast, ← dyadicToRat_cast, hrat]
      simp only [curveP, hreal]
      push_cast
      ring
    · simp only [curveP, ih]
      ring

def addPowerTerms : List ExpQ → List (ℚ × ℚ) → Curve → Curve
  | [], _, acc => acc
  | _, [], acc => acc
  | p :: ps, (u, v) :: ts, acc =>
    let acc1 := insertCurveTerm p u v acc
    let acc2 := insertCurveTerm (1, 0) (-u) (-v) acc1
    addPowerTerms ps ts acc2

private lemma curveP_addPowerTerms (c a b : ℝ) (ps : List ExpQ) (ts : List (ℚ × ℚ)) (acc : Curve) :
    curveP c a b (addPowerTerms ps ts acc) =
      ((ps.zip ts).map (fun x => (a * (x.2.1 : ℝ) + b * (x.2.2 : ℝ)) * phiBasisPower (dyadicToRat x.1) c)).sum +
        curveP c a b acc := by
  induction ps generalizing ts acc with
  | nil => simp [addPowerTerms]
  | cons p ps ih =>
    cases ts with
    | nil => simp [addPowerTerms]
    | cons uv ts =>
      rcases uv with ⟨u, v⟩
      simp only [addPowerTerms, List.zip_cons_cons, List.map_cons, List.sum_cons, ih]
      rw [curveP_insertCurveTerm, curveP_insertCurveTerm]
      have h1 : dyadicToReal (1, 0) = 1 := by simp [dyadicToReal]
      have hp : dyadicToReal p = ((dyadicToRat p : ℚ) : ℝ) := (dyadicToRat_cast p).symm
      rw [h1, hp, Real.rpow_one]
      unfold phiBasisPower
      push_cast
      ring

def addChebAux (u v : ℚ) (k : ℕ) (cs : List ℤ) (acc : Curve) : Curve :=
  match cs with
  | [] => acc
  | a :: tl =>
    let acc1 := insertCurveTerm (k + 1, 0) (u * (a : ℚ)) (v * (a : ℚ)) acc
    let acc2 := insertCurveTerm (k + 2, 0) (-(u * (a : ℚ))) (-(v * (a : ℚ))) acc1
    addChebAux u v (k + 1) tl acc2

private lemma rpow_dyadic_nat (c : ℝ) (n : ℕ) :
    c ^ dyadicToReal (n, 0) = c ^ n := by
  simp [dyadicToReal]

private lemma curveP_addChebAux (c a b : ℝ) (u v : ℚ) (k : ℕ) (cs : List ℤ) (acc : Curve) :
    curveP c a b (addChebAux u v k cs acc) =
      (a * (u : ℝ) + b * (v : ℝ)) * c ^ (k + 1) * (1 - c) * polyEval cs c + curveP c a b acc := by
  induction cs generalizing k acc with
  | nil => simp [addChebAux, polyEval]
  | cons coeff tl ih =>
    simp only [addChebAux, ih, polyEval]
    rw [curveP_insertCurveTerm, curveP_insertCurveTerm, rpow_dyadic_nat, rpow_dyadic_nat]
    push_cast
    simp only [pow_succ]
    ring

def addChebTerms : List ℕ → List (ℚ × ℚ) → Curve → Curve
  | [], _, acc => acc
  | _, [], acc => acc
  | m :: ms, (u, v) :: ts, acc =>
    addChebTerms ms ts (addChebAux u v 0 (chebShiftPoly m) acc)

private lemma curveP_addChebTerms (c a b : ℝ) (ms : List ℕ) (ts : List (ℚ × ℚ)) (acc : Curve) :
    curveP c a b (addChebTerms ms ts acc) =
      ((ms.zip ts).map (fun x => (a * (x.2.1 : ℝ) + b * (x.2.2 : ℝ)) * phiBasisCheb x.1 c)).sum +
        curveP c a b acc := by
  induction ms generalizing ts acc with
  | nil => simp [addChebTerms]
  | cons m ms ih =>
    cases ts with
    | nil => simp [addChebTerms]
    | cons uv ts =>
      rcases uv with ⟨u, v⟩
      simp only [addChebTerms, List.zip_cons_cons, List.map_cons, List.sum_cons, ih]
      rw [curveP_addChebAux, polyEval_chebShiftPoly]
      simp only [phiBasisCheb]
      ring

/-- Build a sorted, merged `Curve` from `powers`, `mMax`, endpoint `thLo`/`thHi`, and
    quadratic `c(1 - c)` shifts `(mLo, mHi)`. -/
def rawCurve (powers : List ExpQ) (mMax : ℕ) (thLo thHi : List ℚ) (mLo mHi : ℚ) : Curve :=
  let acc0 := insertCurveTerm (2, 0) (-mLo) (-mHi)
    (insertCurveTerm (1, 0) (1 + mLo) (1 + mHi) [])
  let acc1 := addPowerTerms powers (thLo.zip thHi) acc0
  addChebTerms ((List.range mMax).map (· + 1)) ((thLo.drop powers.length).zip (thHi.drop powers.length)) acc1

private lemma zip_drop_eq {α β : Type*} (n : ℕ) (xs : List α) (ys : List β) :
    (xs.zip ys).drop n = (xs.drop n).zip (ys.drop n) := by
  induction n generalizing xs ys with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases ys with
      | nil => simp
      | cons y ys => simp [ih]

private lemma curveP_rawCurve (c a b : ℝ) (hab : a + b = 1)
    (powers : List ExpQ) (mMax : ℕ) (thLo thHi : List ℚ) (mLo mHi : ℚ) :
    curveP c a b (rawCurve powers mMax thLo thHi mLo mHi) =
      c + (a * (mLo : ℝ) + b * (mHi : ℝ)) * (c * (1 - c)) +
        ((powers.zip ((thLo.zip thHi).map (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ)))).map
          (fun p => p.2 * phiBasisPower (dyadicToRat p.1) c)).sum +
        ((((List.range mMax).map (· + 1)).zip
            (((thLo.zip thHi).map (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ))).drop powers.length)).map
          (fun p => p.2 * phiBasisCheb p.1 c)).sum := by
  unfold rawCurve
  rw [curveP_addChebTerms, curveP_addPowerTerms, curveP_insertCurveTerm, curveP_insertCurveTerm]
  simp only [curveP, add_zero, rpow_dyadic_nat, pow_one]
  have hacc0 :
      (a * ((-mLo : ℚ) : ℝ) + b * ((-mHi : ℚ) : ℝ)) * c ^ 2 +
        (a * ((1 + mLo : ℚ) : ℝ) + b * ((1 + mHi : ℚ) : ℝ)) * c =
      c + (a * (mLo : ℝ) + b * (mHi : ℝ)) * (c * (1 - c)) := by
    push_cast
    calc
      (a * -(mLo : ℝ) + b * -(mHi : ℝ)) * c ^ 2 +
          (a * (1 + (mLo : ℝ)) + b * (1 + (mHi : ℝ))) * c
          = (a + b) * c + (a * (mLo : ℝ) + b * (mHi : ℝ)) * (c * (1 - c)) := by ring
      _ = c + (a * (mLo : ℝ) + b * (mHi : ℝ)) * (c * (1 - c)) := by rw [hab, one_mul]
  have hpw_map :
      ((powers.zip (thLo.zip thHi)).map
          (fun x => (a * (x.2.1 : ℝ) + b * (x.2.2 : ℝ)) * phiBasisPower (dyadicToRat x.1) c)).sum =
        ((powers.zip ((thLo.zip thHi).map (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ)))).map
          (fun p => p.2 * phiBasisPower (dyadicToRat p.1) c)).sum := by
    congr 1
    clear hacc0
    induction powers generalizing thLo thHi with
    | nil => simp
    | cons p ps ih =>
      cases thLo with
      | nil => simp
      | cons u thLo =>
        cases thHi with
        | nil => simp
        | cons v thHi => simp [ih]
  have hch_map :
      ((((List.range mMax).map (· + 1)).zip ((thLo.drop powers.length).zip (thHi.drop powers.length))).map
          (fun x => (a * (x.2.1 : ℝ) + b * (x.2.2 : ℝ)) * phiBasisCheb x.1 c)).sum =
        ((((List.range mMax).map (· + 1)).zip
            (((thLo.zip thHi).map (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ))).drop powers.length)).map
          (fun p => p.2 * phiBasisCheb p.1 c)).sum := by
    congr 1
    rw [← zip_drop_eq, ← List.map_drop]
    generalize ((thLo.zip thHi).drop powers.length) = rem
    generalize ((List.range mMax).map (· + 1)) = ms
    induction ms generalizing rem with
    | nil => simp
    | cons m ms ih =>
      cases rem with
      | nil => simp
      | cons uv rem => simp [ih]
  rw [hacc0, hpw_map, hch_map]
  ring

private lemma pinned_rawCurve (c a b ρ : ℝ) (hab : a + b = 1)
    (powers : List ExpQ) (mMax : ℕ) (thLo thHi : List ℚ) (mLo mHi : ℚ) :
    pinned (rawCurve powers mMax thLo thHi mLo mHi) a b ρ c =
      evalU (powers.map dyadicToRat) mMax
        ((thLo.zip thHi).map (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ))) (hRho ρ) c := by
  unfold pinned
  rw [curveP_rawCurve c a b hab, curveP_rawCurve (1 / 2) a b hab]
  unfold evalU
  dsimp only
  simp only [List.length_map]
  have hpw_map : ∀ (th : List ℝ) (f : ℚ → ℝ),
      ((powers.map dyadicToRat).zip th).map (fun p => p.2 * f p.1) =
        (powers.zip th).map (fun p => p.2 * f (dyadicToRat p.1)) := by
    intro th f
    induction powers generalizing th with
    | nil => simp
    | cons p ps ih =>
      cases th with
      | nil => simp
      | cons t ts => simp [ih]
  rw [hpw_map _ (fun q => phiBasisPower q c), hpw_map _ phiHalfPower]
  have hhalf : ∀ p : ℚ, phiBasisPower p (1 / 2 : ℝ) = phiHalfPower p := fun _ => rfl
  have hcheb : ∀ m : ℕ, phiBasisCheb m (1 / 2 : ℝ) = phiHalfCheb m := fun m => by
    unfold phiBasisCheb phiHalfCheb
    have h1 : (1 - 2 * (1 / 2 : ℝ)) = 0 := by ring
    rw [h1]
    ring
  simp only [hhalf, hcheb]
  ring

/-- Affine rational interpolation on `[ρLo, ρHi]`. -/
def interpLinQ (ρLo ρHi r a b : ℚ) : ℚ :=
  let t := (r - ρLo) / (ρHi - ρLo)
  (1 - t) * a + t * b

def subbandThetas (bLo bHi rLo rHi : ℚ) (ls rs : List ℚ) : List ℚ × List ℚ :=
  if rLo == bLo && rHi == bHi then (ls, rs)
  else
    ((ls.zip rs).map (fun p => interpLinQ bLo bHi rLo p.1 p.2),
     (ls.zip rs).map (fun p => interpLinQ bLo bHi rHi p.1 p.2))

/-- Extract rational endpoint `θ` lists on `[rLo, rHi]` from any affine `MidRhoBasis`
    (`.lin`, or `.quad` with all-zero quadratic terms). -/
def basisEndThetas (B : MidRhoBasis) (rLo rHi : ℚ) : Option (List ℚ × List ℚ) :=
  let bLo := B.rhoLoQ
  let bHi := B.rhoHiQ
  if B.rhoLoD == 0 || B.rhoHiD == 0 || !(decide (bLo < bHi)) then none
  else match B.coefs with
  | .lin thLo thHi =>
    if thLo.any (fun p => p.2 == 0) || thHi.any (fun p => p.2 == 0) ||
       thLo.length != thHi.length || thLo.length < B.powers.length + B.mMax then none
    else
      some (subbandThetas bLo bHi rLo rHi (thLo.map pairToRat) (thHi.map pairToRat))
  | .quad a b d =>
    if a.any (fun p => p.2 == 0) || b.any (fun p => p.2 == 0) ||
       !(d.all (fun p => p.1 == 0 && p.2 != 0)) ||
       a.length != b.length || a.length != d.length ||
       a.length < B.powers.length + B.mMax then none
    else
      let ls := (a.zip b).map (fun p => pairToRat p.1 - pairToRat p.2)
      let rs := (a.zip b).map (fun p => pairToRat p.1 + pairToRat p.2)
      some (subbandThetas bLo bHi rLo rHi ls rs)

/-- Build the certified `Curve` representation of `B` on `[rLo, rHi]` with quadratic shift
    parameters `(mLo, mHi)`. -/
def basisToCurve (B : MidRhoBasis) (rLo rHi mLo mHi : ℚ) : Option Curve :=
  match basisEndThetas B rLo rHi with
  | none => none
  | some (thLo, thHi) => some (rawCurve B.powers B.mMax thLo thHi mLo mHi)

private lemma interpLin_subband {L R lo hi ρ x y : ℝ}
    (hLR : L ≠ R) (hlh : lo ≠ hi) :
    (1 - (ρ - lo) / (hi - lo)) * interpLin L R lo x y +
      ((ρ - lo) / (hi - lo)) * interpLin L R hi x y =
    interpLin L R ρ x y := by
  unfold interpLin
  have h1 : R - L ≠ 0 := sub_ne_zero.mpr (Ne.symm hLR)
  have h2 : hi - lo ≠ 0 := sub_ne_zero.mpr (Ne.symm hlh)
  field_simp
  ring

private lemma interpLinQ_cast {L R r a b : ℚ} :
    ((interpLinQ L R r a b : ℚ) : ℝ) = interpLin (L : ℝ) (R : ℝ) (r : ℝ) (a : ℝ) (b : ℝ) := by
  unfold interpLinQ interpLin
  push_cast
  rfl

private lemma subbandThetas_interp (bLo bHi rLo rHi : ℚ) (bLoR bHiR : ℝ)
    (hbLo : (bLo : ℝ) = bLoR) (hbHi : (bHi : ℝ) = bHiR) (hbandR : bLoR < bHiR)
    (hlr : (rLo : ℝ) < (rHi : ℝ)) (ρ : ℝ) (ls rs thLo thHi : List ℚ)
    (hSameLen : ls.length = rs.length)
    (hSt : subbandThetas bLo bHi rLo rHi ls rs = (thLo, thHi)) :
    let a := 1 - (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    let b := (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    (ls.zip rs).map (fun p => interpLin bLoR bHiR ρ (p.1 : ℝ) (p.2 : ℝ)) =
      (thLo.zip thHi).map (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ)) := by
  intro a b
  unfold subbandThetas at hSt
  split_ifs at hSt with hEq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hSt
    have he1 : rLo = bLo := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hEq).1
    have he2 : rHi = bHi := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hEq).2
    have hr1 : (rLo : ℝ) = bLoR := by rw [he1, hbLo]
    have hr2 : (rHi : ℝ) = bHiR := by rw [he2, hbHi]
    congr 1; ext ⟨x, y⟩
    simp only [a, b, interpLin, hr1, hr2]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hSt
    induction ls generalizing rs with
    | nil => simp
    | cons x ls ih =>
      cases rs with
      | nil => simp at hSameLen
      | cons y rs =>
        simp only [List.length_cons, Nat.succ.injEq] at hSameLen
        simp only [List.zip_cons_cons, List.map_cons]
        congr 1
        · rw [interpLinQ_cast, interpLinQ_cast, hbLo, hbHi]
          exact (interpLin_subband hbandR.ne hlr.ne).symm
        · exact ih rs hSameLen rfl

private lemma basisEndThetas_interp (B : MidRhoBasis) {rLo rHi : ℚ} {thLo thHi : List ℚ}
    (h : basisEndThetas B rLo rHi = some (thLo, thHi)) (hlr : (rLo : ℝ) < (rHi : ℝ)) (ρ : ℝ) :
    let a := 1 - (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    let b := (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    B.thetaAt ρ = (thLo.zip thHi).map (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ)) := by
  intro a b
  unfold basisEndThetas at h
  dsimp only at h
  by_cases hbad : (B.rhoLoD == 0 || B.rhoHiD == 0 || !(decide (B.rhoLoQ < B.rhoHiQ))) = true
  · simp [hbad] at h
  · have hbandQ : B.rhoLoQ < B.rhoHiQ := by
      by_contra hlt
      exact hbad (by simp [hlt])
    have hbandR : B.rhoLoR < B.rhoHiR := by
      have hR : (B.rhoLoQ : ℝ) < (B.rhoHiQ : ℝ) := by exact_mod_cast hbandQ
      unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoHiQ at hR
      unfold MidRhoBasis.rhoLoR MidRhoBasis.rhoHiR
      push_cast at hR
      exact hR
    have hbLo_cast : (B.rhoLoQ : ℝ) = B.rhoLoR := by
      unfold MidRhoBasis.rhoLoQ MidRhoBasis.rhoLoR; push_cast; rfl
    have hbHi_cast : (B.rhoHiQ : ℝ) = B.rhoHiR := by
      unfold MidRhoBasis.rhoHiQ MidRhoBasis.rhoHiR; push_cast; rfl
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    cases hcoefs : B.coefs with
    | lin bLo bHi =>
      rw [hcoefs] at h
      dsimp only at h
      split_ifs at h with hbad2
      have hSt := Option.some.inj h
      have hlen : bLo.length = bHi.length := by
        by_contra hne
        apply hbad2
        simp [bne_iff_ne, hne]
      have hEq := subbandThetas_interp B.rhoLoQ B.rhoHiQ rLo rHi B.rhoLoR B.rhoHiR
        hbLo_cast hbHi_cast hbandR hlr ρ (bLo.map pairToRat) (bHi.map pairToRat) thLo thHi (by simp [hlen]) hSt
      dsimp only at hEq
      unfold MidRhoBasis.thetaAt
      rw [hcoefs, ← hEq]
      clear h hEq hSt hbad2 hcoefs
      induction bLo generalizing bHi with
      | nil => simp
      | cons x xs ih =>
        cases bHi with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, List.map_cons, pairToRat_cast]
          congr 1
          exact ih ys hlen
    | quad qa qb qd =>
      rw [hcoefs] at h
      dsimp only at h
      split_ifs at h with hbad2
      have hSt := Option.some.inj h
      have hlen_ab : qa.length = qb.length := by
        by_contra hne; apply hbad2; simp [bne_iff_ne, hne]
      have hlen_ad : qa.length = qd.length := by
        by_contra hne; apply hbad2; simp [bne_iff_ne, hne]
      have hd0 : ∀ p ∈ qd, p.1 = 0 := by
        intro p hp
        have hall : qd.all (fun x => x.1 == 0 && x.2 != 0) = true := by
          by_contra hfal
          apply hbad2
          simp only [Bool.or_eq_true, Bool.not_eq_true']
          left; left; left; right; exact Bool.eq_false_iff.mpr hfal
        exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hall) p hp)).1
      have hEq := subbandThetas_interp B.rhoLoQ B.rhoHiQ rLo rHi B.rhoLoR B.rhoHiR
        hbLo_cast hbHi_cast hbandR hlr ρ
        ((qa.zip qb).map (fun p => pairToRat p.1 - pairToRat p.2))
        ((qa.zip qb).map (fun p => pairToRat p.1 + pairToRat p.2))
        thLo thHi (by simp) hSt
      dsimp only at hEq
      unfold MidRhoBasis.thetaAt
      rw [hcoefs, ← hEq]
      clear h hEq hSt hbad2 hcoefs
      induction qa generalizing qb qd with
      | nil => simp
      | cons x xs ih =>
        cases qb with
        | nil => simp at hlen_ab
        | cons y ys =>
          cases qd with
          | nil => simp at hlen_ad
          | cons z zs =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen_ab hlen_ad
            simp only [List.zip_cons_cons, List.map_cons]
            congr 1
            · have hz0 : z.1 = 0 := hd0 z (by simp)
              have hzr : pairToReal z = 0 := by unfold pairToReal; simp [hz0]
              rw [hzr]
              push_cast
              rw [pairToRat_cast, pairToRat_cast]
              unfold interpQuad interpLin
              have hband_ne : B.rhoHiR - B.rhoLoR ≠ 0 := sub_ne_zero.mpr hbandR.ne'
              field_simp
              ring
            · exact ih ys zs hlen_ab hlen_ad (fun p hp => hd0 p (List.mem_cons_of_mem _ hp))

theorem evalUBasis_eq_pinned {B : MidRhoBasis} {rLo rHi mLo mHi : ℚ} {xs : Curve}
    (hcurve : basisToCurve B rLo rHi mLo mHi = some xs)
    (hlr : (rLo : ℝ) < (rHi : ℝ)) (ρ c : ℝ) :
    let a := 1 - (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    let b := (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    evalUBasis B ρ c = pinned xs a b ρ c := by
  intro a b
  unfold basisToCurve at hcurve
  cases hthetas : basisEndThetas B rLo rHi with
  | none => simp [hthetas] at hcurve
  | some th =>
    rcases th with ⟨thLo, thHi⟩
    simp only [hthetas] at hcurve
    rcases Option.some.inj hcurve with rfl
    have hth := basisEndThetas_interp B hthetas hlr ρ
    unfold evalUBasis MidRhoBasis.powersQ
    rw [hth]
    exact (pinned_rawCurve c a b ρ (by ring) B.powers B.mMax thLo thHi mLo mHi).symm

end BasisExpansion

/-! ### 5. Decidable Linear-Curvature Grid Checker & Soundness -/

section Checker

/-- Decidable certificate checker proving `0 ≤ U U'' + (1 - ρ^2) (U')^2` and `0 < U`
    on `[rLo, rHi] × (0, cMax]` for an arbitrary affine `MidRhoBasis`. -/
def linearCurvatureGrid_ok
    (B : MidRhoBasis) (rLo rHi cMax q mLo mHi : ℚ) (cuts : List ℚ) : Bool :=
  decide (0 < rLo ∧ rLo < rHi ∧ rHi < 1 ∧ 0 < cMax ∧ cMax ≤ 1 ∧ 0 ≤ q ∧ q ≤ 2) &&
    decide (B.rhoLoD ≠ 0 ∧ B.rhoHiD ≠ 0 ∧ B.rhoLoQ < B.rhoHiQ) &&
    B.powers.all (fun p => decide (0 < p.1)) &&
    decide (cMax * (2 + (1 - rLo * rLo) * (4 * q - q * q)) ≤ (1 - rHi * rHi) * (2 * q - q * q)) &&
    match basisToCurve B rLo rHi mLo mHi with
    | none => false
    | some xs =>
      let p0 := (xs.head?.map (·.1)).getD (1, 0)
      let endLo := endP xs false
      let endHi := endP xs true
      pin rLo endLo && pin rHi endHi &&
        checkP (iv 0 cMax) p0 endLo && checkP (iv 0 cMax) p0 endHi &&
        grid p0 q rLo rHi xs 0 cMax cuts

/-- Soundness of `linearCurvatureGrid_ok`: emits `BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ false`
    for all `ρ ∈ [rLo, rHi]` and `0 ≤ c₀ < c₁ ≤ cMax`. -/
theorem linearCurvatureGrid_sound
    (B : MidRhoBasis) (rLo rHi cMax q mLo mHi : ℚ) (cuts : List ℚ)
    (hok : linearCurvatureGrid_ok B rLo rHi cMax q mLo mHi cuts = true)
    {ρ : ℝ} (hρ_lo : (rLo : ℝ) ≤ ρ) (hρ_hi : ρ ≤ (rHi : ℝ))
    {c₀ c₁ : ℝ} (hc0_0 : 0 ≤ c₀) (hc01 : c₀ < c₁) (hc1_max : c₁ ≤ (cMax : ℝ)) :
    BellmanDualCert (evalUBasis B ρ) ρ c₀ c₁ false := by
  unfold linearCurvatureGrid_ok at hok
  dsimp only at hok
  have hp1 := (Bool.and_eq_true _ _).mp hok
  have hp2 := (Bool.and_eq_true _ _).mp hp1.1
  have hp3 := (Bool.and_eq_true _ _).mp hp2.1
  have hp4 := (Bool.and_eq_true _ _).mp hp3.1
  have hQ := of_decide_eq_true hp4.1
  have hq_pos : ∀ p ∈ B.powers, 0 < p.1 := fun p hp =>
    of_decide_eq_true ((List.all_eq_true.mp hp3.2) p hp)
  have hphiQ := of_decide_eq_true hp2.2
  cases hcurve : basisToCurve B rLo rHi mLo mHi with
  | none =>
    simp [hcurve] at hp1
  | some xs =>
    have hrest := hp1.2
    simp only [hcurve] at hrest
    have hr1 := (Bool.and_eq_true _ _).mp hrest
    have hr2 := (Bool.and_eq_true _ _).mp hr1.1
    have hr3 := (Bool.and_eq_true _ _).mp hr2.1
    have hpins : pin rLo (endP xs false) = true ∧ pin rHi (endP xs true) = true :=
      (Bool.and_eq_true _ _).mp hr3.1
    have hpos_lo : checkP (iv 0 cMax) ((xs.head?.map (·.1)).getD (1, 0)) (endP xs false) = true := hr3.2
    have hpos_hi : checkP (iv 0 cMax) ((xs.head?.map (·.1)).getD (1, 0)) (endP xs true) = true := hr2.2
    have hgrid : grid ((xs.head?.map (·.1)).getD (1, 0)) q rLo rHi xs 0 cMax cuts = true := hr1.2
    have hpin_grid : (pin rLo (endP xs false) && pin rHi (endP xs true) &&
        grid ((xs.head?.map (·.1)).getD (1, 0)) q rLo rHi xs 0 cMax cuts) = true := by
      simp [hpins.1, hpins.2, hgrid]
    have hl0 : (0 : ℝ) < (rLo : ℝ) := by exact_mod_cast hQ.1
    have hlr : (rLo : ℝ) < (rHi : ℝ) := by exact_mod_cast hQ.2.1
    have hr_lt1 : (rHi : ℝ) < 1 := by exact_mod_cast hQ.2.2.1
    have hcmax_pos : (0 : ℝ) < (cMax : ℝ) := by exact_mod_cast hQ.2.2.2.1
    have hcmax_le1 : (cMax : ℝ) ≤ 1 := by exact_mod_cast hQ.2.2.2.2.1
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQ.2.2.2.2.2.1
    have hq2 : (q : ℝ) ≤ 2 := by exact_mod_cast hQ.2.2.2.2.2.2
    have hphiR : (cMax : ℝ) * (2 + (1 - (rLo : ℝ) ^ 2) * (4 * (q : ℝ) - (q : ℝ) ^ 2)) ≤
        (1 - (rHi : ℝ) ^ 2) * (2 * (q : ℝ) - (q : ℝ) ^ 2) := by
      have hR : ((cMax * (2 + (1 - rLo * rLo) * (4 * q - q * q)) : ℚ) : ℝ) ≤
          (((1 - rHi * rHi) * (2 * q - q * q) : ℚ) : ℝ) := by exact_mod_cast hphiQ
      push_cast at hR
      linarith only [hR]
    have hρ0 : 0 < ρ := lt_of_lt_of_le hl0 hρ_lo
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_hi hr_lt1
    have hden : (0 : ℝ) < (rHi : ℝ) - (rLo : ℝ) := sub_pos.mpr hlr
    let b : ℝ := (ρ - (rLo : ℝ)) / ((rHi : ℝ) - (rLo : ℝ))
    let a : ℝ := 1 - b
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hρ_lo) hden.le
    have hb_le1 : b ≤ 1 := (div_le_one hden).2 (by linarith)
    have ha : 0 ≤ a := sub_nonneg.mpr hb_le1
    have hab : a + b = 1 := by simp [a]
    have hρ_eq : ρ = a * (rLo : ℝ) + b * (rHi : ℝ) := by
      dsimp [a, b]
      field_simp
      ring
    have heq_U : ∀ c : ℝ, evalUBasis B ρ c = pinned xs a b ρ c :=
      fun c => evalUBasis_eq_pinned hcurve hlr ρ c
    have hl_abs : |(rLo : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hr_abs : |(rHi : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd0 : curveP (1 / 2) a b xs ≤ hRho ρ := by
      rw [endP_interp, hρ_eq]
      exact le_trans
        (add_le_add (mul_le_mul_of_nonneg_left (pin_sound hl_abs hpins.1) ha)
          (mul_le_mul_of_nonneg_left (pin_sound hr_abs hpins.2) hb))
        (hRho_chord ha hb hab hl_abs hr_abs)
    have hpos : ∀ c : ℝ, 0 < c → c ≤ (cMax : ℝ) → 0 < evalUBasis B ρ c := by
      intro c hc hcc
      have hmem := mem_iv (l := 0) (by simpa using hc.le) hcc
      have hp_lo := checkP_sound hc hmem hpos_lo
      have hp_hi := checkP_sound hc hmem hpos_hi
      have hbase : 0 < curveP c a b xs := by
        rw [endP_interp]
        rcases hb.eq_or_lt with hbz | hbp
        · have ha1 : a = 1 := by linarith
          rw [← hbz, ha1, one_mul, zero_mul, add_zero]
          exact hp_lo
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hp_lo.le) (mul_pos hbp hp_hi)
      rw [heq_U c]
      exact add_pos_of_pos_of_nonneg hbase
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd0)) hc.le)
          (sub_nonneg.mpr (hcc.trans hcmax_le1)))
    have hcont : ContinuousOn (evalUBasis B ρ) (Set.Icc 0 (cMax : ℝ)) := by
      refine (continuousOn_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) ?_).mono
        (fun z hz => ⟨hz.1, hz.2.trans hcmax_le1⟩)
      intro z hz
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hz
      rw [dyadicToRat_cast]
      unfold dyadicToReal
      exact div_pos (by exact_mod_cast hq_pos e he') (by positivity)
    have hU0 : evalUBasis B ρ 0 = 0 := evalUBasis_zero B hq_pos ρ
    have hdiff1 : ∀ c ∈ Set.Ioo 0 (cMax : ℝ), DifferentiableAt ℝ (evalUBasis B ρ) c :=
      fun c hc => (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).differentiableAt
    have hdiff2 : ∀ c ∈ Set.Ioo 0 (cMax : ℝ),
        DifferentiableAt ℝ (deriv (evalUBasis B ρ)) c := by
      intro c hc
      have hev : deriv (evalUBasis B ρ) =ᶠ[nhds c]
          evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hc.1] with y hy
        exact (hasDerivAt_evalU B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hy).deriv
      exact ((hasDerivAt_evalU' B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ) hc.1).differentiableAt).congr_of_eventuallyEq hev
    have hcurv : ∀ c ∈ Set.Ioo 0 (cMax : ℝ),
        0 ≤ evalUBasis B ρ c * deriv (deriv (evalUBasis B ρ)) c +
          (1 - ρ ^ 2) * (deriv (evalUBasis B ρ) c) ^ 2 := by
      intro c hc
      have heq_fn : evalUBasis B ρ = pinned xs a b ρ := funext heq_U
      rw [heq_fn]
      exact pinned_curvature hc.1 hc.2.le ha hb hab hρ_eq hl0.le hlr.le hr_lt1.le hq0 hq2 hphiR
        hpin_grid (by rw [← heq_U c]; exact (hpos c hc.1 hc.2.le).le)
    exact powerConvex_dualCert_exists hρ0 hρ1 hcmax_pos hcont hU0
      (hpos (cMax : ℝ) hcmax_pos le_rfl) (fun c hc => hpos c hc.1 hc.2.le)
      hdiff1 hdiff2 hcurv hc0_0 hc01 hc1_max

end Checker

end MflConj39LinearCurvature
