import Mathlib

/- Fixed-point cosine enclosure for the grid in Conj39CosineMesh.
   Inputs are integer multiples of 1/256000. The offset encoding of
   cosine keeps every kernel reduction in Nat. -/
namespace Conj39CosineGrid

def scale : ℕ := 2*(256000*2^24)^2

def dist0 (q a : ℕ) := a-q+(q-a)

def step (q a : ℕ) : ℕ := 2*(dist0 q a)^2/q

def iterate (q a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => step q (iterate q a n)

def approx (n : ℕ) : ℕ := iterate scale (2*scale-n^2) 24

lemma taylor (x : ℝ) (hx : 0 ≤ x) :
    |1-x^2/2-Real.cos x| ≤ x^4/24 := by
  rw [abs_of_nonpos (sub_nonpos.mpr Real.one_sub_sq_div_two_le_cos)]
  have h := Real.sin_ge_sub_cube (show 0 ≤ x/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left h hx
  have h3 := sq_nonneg (Real.sin (x/2)-x/2)
  rw [show Real.cos x = 1-2*Real.sin (x/2)^2 by
    have h := Real.cos_two_mul (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith only [h, Real.sin_sq_add_cos_sq (x/2)]]
  linarith only [h2,h3]

lemma step_spec {q a : ℕ} (hq : 0 < q) (ha : a ≤ 2*q) :
    step q a ≤ 2*q ∧
    |(step q a:ℝ)/q-2*((a:ℝ)/q-1)^2| ≤ 1/(q:ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hdist : dist0 q a ≤ q := by unfold dist0; omega
  have hval : (dist0 q a:ℝ)^2=((a:ℝ)-q)^2 := by
    unfold dist0
    rcases le_total a q with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h];ring
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  constructor
  · unfold step
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    nlinarith [Nat.pow_le_pow_left hdist 2]
  have lo : (step q a:ℝ)*q ≤ 2*(dist0 q a:ℝ)^2 := by
    unfold step
    exact_mod_cast Nat.div_mul_le_self (2*dist0 q a^2) q
  have hi : 2*(dist0 q a:ℝ)^2 < ((step q a:ℝ)+1)*q := by
    unfold step
    exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (2*dist0 q a^2/q))
  rw [hval] at lo hi
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith only [lo,hi,hq']

lemma iterate_spec {q a : ℕ} (hq : 0 < q) (ha : a ≤ 2*q) (x : ℝ) (e : ℝ)
    (he : |(a:ℝ)/q-1-Real.cos x| ≤ e) (n : ℕ) :
    iterate q a n ≤ 2*q ∧
    |(iterate q a n:ℝ)/q-1-Real.cos (2^n*x)| ≤ 4^n*e+(4^n-1)/q := by
  induction n with
  | zero => simpa [iterate] using And.intro ha he
  | succ n ih =>
    obtain ⟨hs,hr⟩ := step_spec hq ih.1
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    let y := (iterate q a n:ℝ)/q-1
    let z := Real.cos (2^n*x)
    have hy : |y| ≤ 1 := by
      have h : (iterate q a n:ℝ) ≤ 2*q := by exact_mod_cast ih.1
      unfold y
      rw [abs_le]
      constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (iterate q a n)]
    have hsum : |y+z| ≤ 2 := by
      linarith only [abs_add_le y z,hy,show |z| ≤ 1 from Real.abs_cos_le_one _]
    have hprod := mul_le_mul ih.2 hsum (abs_nonneg _) (le_trans (abs_nonneg _) ih.2)
    change |y-z| *|y+z| ≤ _ at hprod
    rw [← abs_mul,show (y-z)*(y+z)=y^2-z^2 by ring] at hprod
    refine ⟨hs,?_⟩
    rw [iterate, pow_succ',mul_assoc, Real.cos_two_mul]
    change |(step q (iterate q a n):ℝ)/q-1-(2*z^2-1)| ≤ _
    change |(step q (iterate q a n):ℝ)/q-2*y^2| ≤ _ at hr
    rw [abs_le] at hr hprod ⊢
    rw [pow_succ]
    have hp : 0 ≤ 1/(q:ℝ) := by positivity
    constructor
    · linear_combination hr.1 + 2*hprod.1 + 2*hp
    · linear_combination hr.2 + 2*hprod.2 + 2*hp

theorem approx_spec (n : ℕ) (hn : n ≤ 26214400) :
    |(approx n:ℝ)/scale-1-Real.cos ((n:ℝ)/256000)| ≤ 1/50000000 := by
  let x := (n:ℝ)/(256000*2^24)
  have hnn : n^2 ≤ 2*scale := by
    exact (Nat.pow_le_pow_left hn 2).trans (by decide)
  have hseed : ((2*scale-n^2:ℕ):ℝ)/scale-1 = 1-x^2/2 := by
    rw [Nat.cast_sub hnn]
    unfold x scale
    push_cast
    ring
  have h := iterate_spec (q := scale) (a := 2*scale-n^2) (by decide) (by omega)
    x (x^4/24) (by rw [hseed]; exact taylor _ (by unfold x;positivity)) 24
  rw [show 2^24*x=(n:ℝ)/256000 by unfold x;ring] at h
  refine h.2.trans ?_
  have hmax : x ≤ 26214400/(256000*2^24) := by
    unfold x
    gcongr
    exact_mod_cast hn
  have h4 := pow_le_pow_left₀ (show 0 ≤ x by unfold x;positivity) hmax 4
  unfold scale
  push_cast
  linarith only [h4]

end Conj39CosineGrid
#print axioms Conj39CosineGrid.approx_spec
