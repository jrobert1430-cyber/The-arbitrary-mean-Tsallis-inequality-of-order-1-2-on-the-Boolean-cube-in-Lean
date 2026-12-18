import Mathlib

/- Algebraic replacement for lower bounds on the primitive in
   Ky, arXiv:2612.22557, Appendix E.3. No numerical hypotheses. -/
namespace Conj39KyChord

noncomputable def fourth (x : ℝ) := Real.sqrt (Real.sqrt x)

noncomputable def force (x : ℝ) : ℝ :=
  1 / (4 * Real.sqrt (1-x)) - 1 / (4 * Real.sqrt (1+x))

noncomputable def chord (x y : ℝ) : ℝ :=
  Real.sqrt (2 * (fourth (1+x) - fourth (1+y))^2 +
    2 * (fourth (1-x) - fourth (1-y))^2)

theorem side (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * (a-b)^2 ≤ (a^4-b^4) * (1/(4*b^2) - 1/(4*a^2)) := by
  have h : 0 ≤ (a-b)^4 * (a^2 + 4*a*b + b^2) := by positivity
  have hid : (a^4-b^4) * (1/(4*b^2) - 1/(4*a^2)) - 2*(a-b)^2 =
      (a-b)^4 * (a^2 + 4*a*b + b^2) / (4*a^2*b^2) := by
    field_simp
    <;> ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg h (by positivity)

theorem half (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2 * (fourth x - fourth y)^2 ≤
      (x-y) * (1/(4*Real.sqrt y) - 1/(4*Real.sqrt x)) := by
  have hs (t : ℝ) : fourth t ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have h4 (t : ℝ) (ht : 0 < t) : fourth t ^ 4 = t := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hs, Real.sq_sqrt ht.le]
  have h := side (fourth x) (fourth y)
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy))
  rw [h4 x hx, h4 y hy, hs x, hs y] at h
  exact h

theorem chord_sq_le {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    chord x y ^ 2 ≤ (x-y) * (force x - force y) := by
  rw [abs_lt] at hx hy
  unfold chord force
  rw [Real.sq_sqrt (by positivity)]
  linarith only [half (1+x) (1+y) (by linarith) (by linarith),
    half (1-x) (1-y) (by linarith) (by linarith)]

/-- Directional Cauchy estimate for concatenating two adjacent chords. -/
theorem concatenate {x y z a b : ℝ} (hxy : x < y) (hyz : y < z)
    (ha : a^2 ≤ (y-x) * (force y-force x))
    (hb : b^2 ≤ (z-y) * (force z-force y)) :
    (a+b)^2 ≤ (z-x) * (force z-force x) := by
  have hu := sub_pos.mpr hxy
  have hv := sub_pos.mpr hyz
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (mul_pos hu hv).le
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (mul_pos hu hv).le
  have h₃ := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (z-y))
  have h₄ := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (y-x))
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  linarith only [h₁, h₂, h₃, h₄, sq_nonneg ((z-y)*a-(y-x)*b)]

/-- A partition of [x,y] carrying an algebraic lower estimate for arc length. -/
inductive Chain : ℝ → ℝ → ℝ → Prop
| single {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hlt : x < y) :
    Chain x y (chord y x)
| join {x y z a b : ℝ} (left : Chain x y a) (right : Chain y z b) :
    Chain x z (a+b)

theorem Chain.bound {x y a : ℝ} (p : Chain x y a) :
    x < y ∧ a^2 ≤ (y-x)*(force y-force x) := by
  induction p with
  | single hx hy hlt => exact ⟨hlt, chord_sq_le hy hx⟩
  | join _ _ hl hr => exact ⟨hl.1.trans hr.1, concatenate hl.1 hr.1 hl.2 hr.2⟩

lemma chord_nonneg (x y : ℝ) : 0 ≤ chord x y := Real.sqrt_nonneg _

lemma chord_sq (x y : ℝ) : chord x y ^ 2 =
    2 * (fourth (1+x) - fourth (1+y))^2 +
    2 * (fourth (1-x) - fourth (1-y))^2 :=
  Real.sq_sqrt (by positivity)

lemma chord_tri (x y z : ℝ) : chord z x ≤ chord y x + chord z y := by
  let a := fourth (1+y) - fourth (1+x)
  let b := fourth (1-y) - fourth (1-x)
  let c := fourth (1+z) - fourth (1+y)
  let d := fourth (1-z) - fourth (1-y)
  have hcross : 2*(a*c+b*d) ≤ chord y x * chord z y := by
    have hs : (2*(a*c+b*d))^2 ≤ (chord y x * chord z y)^2 := by
      rw [mul_pow (chord y x) (chord z y), chord_sq, chord_sq]
      change _ ≤ (2*a^2 + 2*b^2)*(2*c^2 + 2*d^2)
      linarith only [sq_nonneg (a*d - b*c)]
    nlinarith only [hs, mul_nonneg (chord_nonneg y x) (chord_nonneg z y)]
  have hsq : chord z x ^ 2 ≤ (chord y x + chord z y)^2 := by
    rw [chord_sq, add_sq, chord_sq, chord_sq]
    dsimp only [a,b,c,d] at hcross
    linarith only [hcross]
  nlinarith only [hsq, add_nonneg (chord_nonneg y x) (chord_nonneg z y)]

theorem Chain.split {x z t : ℝ} (p : Chain x z t) {y : ℝ} (hy : |y| < 1)
    (hxy : x < y) (hyz : y < z) :
    ∃ a b, Chain x y a ∧ Chain y z b ∧ t ≤ a+b := by
  induction p with
  | @single x z hx hz _ =>
    exact ⟨_, _, .single hx hy hxy, .single hy hz hyz, chord_tri x y z⟩
  | @join x w z u v left right ihl ihr =>
    rcases lt_trichotomy y w with h | e | h
    · obtain ⟨a,b,pa,pb,ht⟩ := ihl hxy h
      exact ⟨a,b+v,pa,.join pb right,by linarith⟩
    · subst w
      exact ⟨_,_,left,right,le_rfl⟩
    · obtain ⟨a,b,pa,pb,ht⟩ := ihr h hyz
      exact ⟨u+a,b,.join left pa,pb,by linarith⟩

noncomputable def arc (x y : ℝ) := sSup {t | Chain x y t}

lemma Chain.le_arc {x y t : ℝ} (p : Chain x y t) : t ≤ arc x y := by
  have hb : BddAbove {r | Chain x y r} := by
    refine ⟨Real.sqrt ((y-x)*(force y-force x)), ?_⟩
    intro r hr
    have hp : Chain x y r := hr
    have hh := Real.sqrt_le_sqrt hp.bound.2
    rw [Real.sqrt_sq_eq_abs] at hh
    exact (le_abs_self r).trans hh
  exact le_csSup hb p

/-- A single potential supplies lower chord estimates and upper derivative
    estimates simultaneously at every pair of points to the right of a. -/
theorem arc_bounds {a x y : ℝ} (ha : |a| < 1) (hx : |x| < 1) (hy : |y| < 1)
    (hax : a < x) (hxy : x < y) :
    (∀ t, Chain x y t → t ≤ arc a y - arc a x) ∧
    (arc a y - arc a x)^2 ≤ (y-x)*(force y-force x) := by
  have p := Chain.single ha hx hax
  have q := Chain.single hx hy hxy
  have lo : ∀ t, Chain x y t → t ≤ arc a y - arc a x := by
    intro t ht
    rw [le_sub_comm]
    unfold arc
    refine csSup_le ⟨_,p⟩ ?_
    intro s hs
    have ps : Chain a x s := hs
    exact le_sub_iff_add_le.mpr (ps.join ht).le_arc
  refine ⟨lo, ?_⟩
  have hn := (chord_nonneg y x).trans (lo _ q)
  have hu : arc a y ≤ Real.sqrt ((y-x)*(force y-force x)) + arc a x := by
    unfold arc
    refine csSup_le ⟨_,p.join q⟩ ?_
    intro t ht
    have pt : Chain a y t := ht
    obtain ⟨u,v,pu,pv,h⟩ := pt.split hx hax hxy
    have hv : v ≤ Real.sqrt ((y-x)*(force y-force x)) := by
      have hh := Real.sqrt_le_sqrt pv.bound.2
      rw [Real.sqrt_sq_eq_abs] at hh
      exact (le_abs_self v).trans hh
    have hp := pu.le_arc
    unfold arc at hp
    linarith only [h,hv,hp]
  have hh := pow_le_pow_left₀ hn (sub_le_iff_le_add.mpr hu) 2
  rwa [Real.sq_sqrt ((sq_nonneg _).trans q.bound.2)] at hh

end Conj39KyChord

#print axioms Conj39KyChord.arc_bounds
