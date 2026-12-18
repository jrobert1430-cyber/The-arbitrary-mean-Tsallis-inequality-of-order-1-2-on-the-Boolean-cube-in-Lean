import Lib.Conj39ThinTail

namespace Conj39ThinTail
open SmallRhoV2HC QStab

/-- Signed residual. The polynomial keeps the odd moments intact. -/
noncomputable def residual (u : ℝ) : ℝ :=
  1 - Real.sqrt (1-u) - (u/2 + u^2/8 + u^3/16 + 5*u^4/128 + 7*u^5/256 + u^6/32)

variable {n : ℕ} {g : (Fin n → Bool) → ℝ} {ρ : ℝ}

private def Budget (g : (Fin n → Bool) → ℝ) (ρ q cost : ℝ) : Prop :=
  E g * E (fun x => max 0 (residual (1 - T ρ g x / E g) - q)) ≤ cost

private lemma start (hc : 0 < E g) (ht : ∀ x, 0 ≤ T ρ g x) : Budget g ρ (1/2) 0 := by
  unfold Budget
  have he : (fun x => max 0 (residual (1 - T ρ g x / E g) - 1/2)) = fun _ => 0 := by
    funext x
    apply max_eq_left
    let u := 1 - T ρ g x / E g
    have hu : u ≤ 1 := sub_le_self _ (div_nonneg (ht x) hc.le)
    change residual u - 1/2 ≤ 0
    unfold residual
    rcases le_total 0 u with h|h
    · linarith only [deep_layer h hu]
    have hs : 1 ≤ Real.sqrt (1-u) := by
      nlinarith [Real.sqrt_nonneg (1-u), Real.sq_sqrt (show 0 ≤ 1-u by linarith)]
    have hl := layer hu (show (5:ℝ)/12 ≤ 1 by norm_num) hs
    norm_num [charge] at hl
    linarith only [hl]
  rw [he, E_const, mul_zero]

/-- Lowering a cap from p to q costs at most (p-q) times the mass
of the lower tail. This counts only the increment on nested events. -/
private lemma step (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9) (hg : IsZeroOne g) (hc : 0 < E g)
    {p a : ℝ} (old : Budget g ρ p a) (s q b : ℝ)
    (hs : 5/12 ≤ s) (hq : charge s ≤ q) (hp : q ≤ p)
    (hb : a + (p-q)*s^16 ≤ b) : Budget g ρ q b := by
  let h := fun x => if T ρ g x ≤ E g * s^2 then (1:ℝ) else 0
  have hh : IsZeroOne h := by intro x; unfold h; split <;> simp
  have hm := thin_tail_at (s^2) hr hr' hg hh (by
    intro x hx
    by_contra hn
    simp [h,hn] at hx)
  rw [← pow_mul, show 2*8 = (16:ℕ) by decide] at hm
  let f := fun x => residual (1 - T ρ g x / E g)
  have he : E (fun x => max 0 (f x - q)) ≤
      E (fun x => max 0 (f x - p) + (p-q)*h x) := by
    apply E_mono
    intro x
    dsimp only [h]
    split
    · exact max_le (by linarith [le_max_left 0 (f x - p)])
        (by linarith [le_max_right 0 (f x - p)])
    · rename_i hn
      have hx : s^2 < T ρ g x / E g := (lt_div_iff₀ hc).mpr (by linarith)
      have hu : 1 - T ρ g x / E g ≤ 1 := by nlinarith
      have ht : s ≤ Real.sqrt (1 - (1 - T ρ g x / E g)) := by
        rw [sub_sub_cancel]
        exact (Real.le_sqrt (by linarith) ((sq_nonneg _).trans hx.le)).mpr hx.le
      have hf : f x ≤ q := by
        unfold f residual
        linarith only [layer hu hs ht, hq]
      rw [mul_zero, add_zero, max_eq_left (sub_nonpos.mpr hf)]
      exact le_max_left _ _
  rw [E_add, E_smul] at he
  unfold Budget at old ⊢
  unfold f at he
  linarith only [old, hb, mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp)]

/-- Dimension-free, uniform in 0 ≤ ρ ≤ 1/9. The cutoffs are rational
and each rounded charge and cumulative cost is checked independently. -/
theorem expected_positive_residual (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9) (hg : IsZeroOne g) (hc : 0 < E g) :
    E g * E (fun x => max 0 (residual (1 - T ρ g x / E g))) ≤ 228 / 100000000 := by
  have ht : ∀ x, 0 ≤ T ρ g x := by
    intro x
    unfold T
    exact Finset.sum_nonneg fun y _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => Compression.kfac_nonneg (by linarith) (by linarith) _ _)
      (by rcases hg y with h|h <;> simp [h])
  have h0 := start hc ht
  have h1 := step hr hr' hg hc h0 (5/12) (53961529/5000000000) (403751/1000000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h2 := step hr hr' hg hc h1 (119/240) (20687037/5000000000) (123143/250000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h3 := step hr hr' hg hc h2 (131/240) (19976071/10000000000) (312707/500000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h4 := step hr hr' hg hc h3 (7/12) (5312271/5000000000) (198377/250000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h5 := step hr hr' hg hc h4 (37/60) (5584257/10000000000) (506967/500000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h6 := step hr hr' hg hc h5 (31/48) (2919043/10000000000) (629043/500000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h7 := step hr hr' hg hc h6 (27/40) (169843/1250000000) (773933/500000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h8 := step hr hr' hg hc h7 (7/10) (121687/2000000000) (56163/31250000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h9 := step hr hr' hg hc h8 (35/48) (163423/10000000000) (2081401/1000000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  have h10 := step hr hr' hg hc h9 (91/120) (0) (2276869/1000000000000)
    (by norm_num) (by norm_num [charge, loss, max_def]) (by norm_num) (by norm_num)
  unfold Budget at h10
  simp only [sub_zero] at h10
  exact h10.trans (by norm_num)

theorem expected_residual (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9) (hg : IsZeroOne g) (hc : 0 < E g) :
    E g * E (fun x => residual (1 - T ρ g x / E g)) ≤ 228 / 100000000 := by
  exact le_trans (mul_le_mul_of_nonneg_left (E_mono fun _ => le_max_right 0 _) hc.le)
    (expected_positive_residual hr hr' hg hc)

end Conj39ThinTail
