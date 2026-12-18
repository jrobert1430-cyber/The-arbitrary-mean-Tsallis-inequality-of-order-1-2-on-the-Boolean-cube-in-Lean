import Mathlib

/- A finite secant test for the cosine majorants used in the first-level bound.
   Frequencies and coefficients are real here so any exact numerical
   enclosure method can supply the grid inequalities. -/
namespace Conj39CosineMesh
noncomputable section

def wave (ps : List (ℝ × ℝ)) (x : ℝ) :=
  (ps.map (fun p => p.2 * Real.cos (p.1*x))).sum

def bend (ps : List (ℝ × ℝ)) :=
  (ps.map (fun p => |p.2| * p.1^2)).sum

def size (ps : List (ℝ × ℝ)) :=
  (ps.map (fun p => |p.2|)).sum

lemma term (t c : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => c*Real.cos (t*x) - |c| *t^2*x^2/2) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => c*(-Real.sin (t*x)*t) - |c| *t^2*x)
    (f'' := fun x => -c*Real.cos (t*x)*t^2 - |c| *t^2) convex_univ
  · fun_prop
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert (((Real.hasDerivAt_cos (t*x)).comp x ((hasDerivAt_id' x).const_mul t)).const_mul c).sub
      ((((hasDerivAt_id' x).pow 2).const_mul (|c| *t^2)).div_const 2) using 1
    <;> first | rfl | (simp; ring)
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert (((((Real.hasDerivAt_sin (t*x)).comp x ((hasDerivAt_id' x).const_mul t)).neg).mul_const t).const_mul c).sub
      ((hasDerivAt_id' x).const_mul (|c| *t^2)) using 1
    <;> first | rfl | (simp; ring)
  · intro x _
    have h : -c*Real.cos (t*x) ≤ |c| := calc
      _ ≤ |-c*Real.cos (t*x)| := le_abs_self _
      _ ≤ |c| := by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg t))

lemma concave (ps : List (ℝ × ℝ)) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => wave ps x - bend ps*x^2/2) := by
  induction ps with
  | nil =>
    simpa [wave,bend] using (concaveOn_const (c := (0:ℝ)) (𝕜 := ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ)))
  | cons p ps ih =>
    convert (term p.1 p.2).add ih using 1
    funext x
    simp [wave,bend]
    ring

lemma lower (ps : List (ℝ × ℝ)) (x : ℝ) : -size ps ≤ wave ps x := by
  induction ps with
  | nil => simp [wave,size]
  | cons p ps ih =>
    have h : -(p.2 * Real.cos (p.1*x)) ≤ |p.2| := calc
      _ ≤ |p.2 * Real.cos (p.1*x)| := neg_le_abs _
      _ ≤ |p.2| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    simp only [size,wave,List.map_cons,List.sum_cons] at *
    linarith

def env (ps : List (ℝ × ℝ)) (z b x : ℝ) := z+b*x^2+wave ps x

lemma segment {ps : List (ℝ × ℝ)} {z b x y a d M l : ℝ} (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a+d=1)
    (hx : M*x-l + (2*b+bend ps)*(x-y)^2/8 ≤ env ps z b x)
    (hy : M*y-l + (2*b+bend ps)*(x-y)^2/8 ≤ env ps z b y) :
    M*(a*x+d*y)-l ≤ env ps z b (a*x+d*y) := by
  have h := (concave ps).2 (Set.mem_univ x) (Set.mem_univ y) ha hd had
  simp only [smul_eq_mul] at h
  have hbend : 0 ≤ bend ps := by
    unfold bend
    exact List.sum_nonneg (by intro v hv; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv; positivity)
  have he : 0 ≤ (2*b+bend ps)*(x-y)^2*(a-d)^2 := by positivity
  unfold env at *
  rw [show d = 1-a by linarith only [had]] at h he hd ⊢
  linear_combination a*hx + (1-a)*hy + h + he/8


lemma cell {ps : List (ℝ × ℝ)} {z b x y t M l : ℝ} (hb : 0 ≤ b)
    (hxy : x < y) (htx : x ≤ t) (hty : t ≤ y)
    (hx : max 0 (M*x-l) + (2*b+bend ps)*(x-y)^2/8 ≤ env ps z b x)
    (hy : max 0 (M*y-l) + (2*b+bend ps)*(x-y)^2/8 ≤ env ps z b y) :
    max 0 (M*t-l) ≤ env ps z b t := by
  let a := (y-t)/(y-x)
  let d := (t-x)/(y-x)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hd : 0 ≤ d := div_nonneg (by linarith) (by linarith)
  have had : a+d = 1 := by unfold a d; field_simp; ring
  have ht : a*x+d*y=t := by unfold a d; field_simp; ring
  have h := segment (M := M) (l := l) hb ha hd had
    ((add_le_add_left (le_max_right _ _) _).trans hx)
    ((add_le_add_left (le_max_right _ _) _).trans hy)
  have h0 := segment (M := 0) (l := 0) (x := x) (y := y) (z := z) (ps := ps) hb ha hd had
    (by simpa only [zero_mul,sub_zero] using ((add_le_add_left (le_max_left _ _) _).trans hx))
    (by simpa only [zero_mul,sub_zero] using ((add_le_add_left (le_max_left _ _) _).trans hy))
  rw [ht] at h h0
  exact max_le (by simpa using h0) h

theorem mesh {ps : List (ℝ × ℝ)} {z b M l : ℝ}
    (hb : 0 ≤ b) (hs : M ≤ 2*b*16)
    (htail : max 0 (M*16-l) ≤ z+b*16^2-size ps)
    (hgrid : ∀ i : ℕ, i ≤ 4096 →
      max 0 (M*(i/256)-l) + (2*b+bend ps)/(8*256^2) ≤ env ps z b (i/256)) :
    ∀ t : ℝ, 0 ≤ t → max 0 (M*t-l) ≤ env ps z b t := by
  intro t ht
  rcases le_or_gt 16 t with h|h
  · have hh := lower ps t
    have hp : 0 ≤ b*(t-16)^2 := by positivity
    have ht2 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)
    have hb2 := mul_nonneg hb (sub_nonneg.mpr h)
    unfold env
    apply max_le
    · linarith only [hh,hp,hb2,(le_max_left _ _).trans htail]
    · linarith only [hh,hp,ht2,(le_max_right _ _).trans htail]
  let i := ⌊256*t⌋₊
  have hi : (i:ℝ) ≤ 256*t := Nat.floor_le (by positivity)
  have hi' : 256*t < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hi2 : i < 4096 := by exact_mod_cast (show (i:ℝ) < 4096 by linarith)
  have h1 := hgrid i hi2.le
  have h2 := hgrid (i+1) hi2
  push_cast at h2
  refine cell (x := i/256) (y := ((i:ℝ)+1)/256) hb (by linarith)
    (by linarith) (by linarith) ?_ ?_
  · linarith only [h1]
  · linarith only [h2]

end
end Conj39CosineMesh
#print axioms Conj39CosineMesh.mesh
