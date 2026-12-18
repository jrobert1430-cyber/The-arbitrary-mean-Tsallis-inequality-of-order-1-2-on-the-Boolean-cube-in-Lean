/- Reverse hypercontractivity for two events up to correlation 1/9, and
   one-sided sixth-order bounds for the square-root deficit. -/
import Lib.SmallRhoV2HC
namespace Conj39ThinTail
open SmallRhoV2HC QStab

noncomputable def P (a : ℝ) := a ^ (9/8:ℝ)

lemma pn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ P a := Real.rpow_nonneg ha _
lemma pp {a : ℝ} (ha : 0 ≤ a) : P a ^ 8 = a ^ 9 := by
  unfold P
  rw [← Real.rpow_mul_natCast ha]
  norm_num

set_option maxHeartbeats 2000000 in
private lemma poly (x : ℝ) (hx : 1 ≤ x) :
    ((x^8+1)/2)^9 ≤ ((2*x^18+5*x^9+2)/9)^4 := by
  let f := fun t : ℝ => (2*t^18+5*t^9+2)^4/(t^8+1)^9
  have hd (t : ℝ) : HasDerivAt f
      ((4*(2*t^18+5*t^9+2)^3*(36*t^17+45*t^8)*(t^8+1)^9 -
        (2*t^18+5*t^9+2)^4*(9*(t^8+1)^8*(8*t^7)))/((t^8+1)^9)^2) t := by
    have hA : HasDerivAt (fun y : ℝ => 2*y^18+5*y^9+2) (36*t^17+45*t^8) t := by
      convert ((((hasDerivAt_id' t).pow 18).const_mul 2).add
        (((hasDerivAt_id' t).pow 9).const_mul 5)).add_const 2 using 1; norm_num; ring
    have hB : HasDerivAt (fun y : ℝ => y^8+1) (8*t^7) t := by
      convert ((hasDerivAt_id' t).pow 8).add_const 1 using 1; norm_num
    convert (hA.pow 4).div (hB.pow 9) (by dsimp; positivity) using 1
  have mono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    have ht1 : 1 ≤ t := interior_subset ht
    have ht0 : 0 ≤ t := by linarith
    have h : 0 ≤ 4*t^10-5*t^9+5*t-4 := by
      let v := t-1
      have hv : 0 ≤ v := by unfold v; linarith
      rw [show 4*t^10-5*t^9+5*t-4 =
        4*v^10+35*v^9+135*v^8+300*v^7+420*v^6+378*v^5+210*v^4+60*v^3 by unfold v; ring]
      positivity
    rw [(hd t).deriv]
    apply div_nonneg _ (sq_nonneg _)
    convert mul_nonneg (show 0 ≤ 36*t^7*(2*t^18+5*t^9+2)^3*(t^8+1)^8 by positivity) h using 1; ring
  have h := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  unfold f at h
  rw [le_div_iff₀ (by positivity)] at h
  norm_num at h
  rw [div_pow,div_pow]
  linarith

private lemma ordered {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    ((a^8+b^8)/2)^9 ≤ ((2*a^18+5*a^9*b^9+2*b^18)/9)^4 := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    norm_num
    have h72 : 0 ≤ a^72 := by positivity
    linarith
  have H := poly (a/b) ((le_div_iff₀ hp).mpr (by simpa))
  field_simp at H
  field_simp
  linarith only [H]

private lemma diag {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    P ((u+v)/2)^2 ≤ ((P u + P v)/2)^2 - (1/9:ℝ)*((P u - P v)/2)^2 := by
  let a := u^(1/8:ℝ)
  let b := v^(1/8:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hu _
  have hb : 0 ≤ b := Real.rpow_nonneg hv _
  have ha8 : a^8 = u := by unfold a; rw [← Real.rpow_mul_natCast hu]; norm_num
  have hb8 : b^8 = v := by unfold b; rw [← Real.rpow_mul_natCast hv]; norm_num
  have ha9 : P u = a^9 := by unfold a P; rw [← Real.rpow_mul_natCast hu]; norm_num
  have hb9 : P v = b^9 := by unfold b P; rw [← Real.rpow_mul_natCast hv]; norm_num
  rw [ha9,hb9,show ((a^9+b^9)/2)^2 - (1/9:ℝ)*((a^9-b^9)/2)^2 =
      (2*a^18+5*a^9*b^9+2*b^18)/9 by ring]
  by_contra! hh
  have ht := pow_lt_pow_left₀ hh (by positivity) (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul, show 2*4 = (8:ℕ) by decide, pp (by positivity), ← ha8, ← hb8] at ht
  rcases le_total b a with h|h
  · exact ht.not_ge (ordered hb h)
  · rw [add_comm (a^8), show 2*a^18+5*a^9*b^9+2*b^18 = 2*b^18+5*b^9*a^9+2*a^18 by ring] at ht
    exact ht.not_ge (ordered ha h)

private lemma pair {ρ a b c d : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    P ((a+b)/2) * P ((c+d)/2) ≤
    ((1+ρ)*P a*P c+(1-ρ)*P a*P d+(1-ρ)*P b*P c+(1+ρ)*P b*P d)/4 := by
  let A := (P a+P b)/2
  let B := (P a-P b)/2
  let C := (P c+P d)/2
  let D := (P c-P d)/2
  have h1 : P ((a+b)/2)^2 ≤ A^2-ρ*B^2 :=
    (diag ha hb).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hr' (sq_nonneg B)) _)
  have h2 : P ((c+d)/2)^2 ≤ C^2-ρ*D^2 :=
    (diag hc hd).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hr' (sq_nonneg D)) _)
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) ((sq_nonneg _).trans h1)
  have h4 : 0 ≤ A*C+ρ*B*D := by
    have h := pn ha
    have i := pn hb
    have j := pn hc
    have k := pn hd
    have l : 0 ≤ 1-ρ := by linarith
    rw [show A*C+ρ*B*D =
      ((1+ρ)*P a*P c+(1-ρ)*P a*P d+(1-ρ)*P b*P c+(1+ρ)*P b*P d)/4 by unfold A B C D; ring]
    positivity
  rw [show ((1+ρ)*P a*P c+(1-ρ)*P a*P d+(1-ρ)*P b*P c+(1+ρ)*P b*P d)/4 =
      A*C+ρ*B*D by unfold A B C D; ring]
  by_contra! h
  have hn := pow_lt_pow_left₀ h h4 (by decide : (2:ℕ) ≠ 0)
  linarith only [hn, h3, mul_nonneg hr (sq_nonneg (A*D+B*C))]

private lemma avg_nn {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) : 0 ≤ E g := by
  rw [← E_const (ι := Fin n) 0]
  exact E_mono fun x => by rcases hg x with h|h <;> simp [h]

theorem bilinear {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9)
    {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hh : IsZeroOne h) :
    P (E g) * P (E h) ≤ E (fun x => h x * T ρ g x) := by
  induction n with
  | zero =>
    let x : Fin 0 → Bool := fun _ => false
    have gg : g = fun _ => g x := funext fun y => congrArg g (Subsingleton.elim y x)
    have eh : h = fun _ => h x := funext fun y => congrArg h (Subsingleton.elim y x)
    rw [gg, eh, E_const, E_const]
    simp only [T_const, E_const]
    rcases hg x with i|i <;> rcases hh x with j|j <;> norm_num [P,i,j]
  | succ n ih =>
    have ga : IsZeroOne (sliceT g) := fun x => hg (Fin.cons true x)
    have gb : IsZeroOne (sliceF g) := fun x => hg (Fin.cons false x)
    have hc : IsZeroOne (sliceT h) := fun x => hh (Fin.cons true x)
    have hd : IsZeroOne (sliceF h) := fun x => hh (Fin.cons false x)
    rw [E_eq_half_slices g, E_eq_half_slices h, E_eq_half_slices (fun x => h x * T ρ g x)]
    refine (pair hr hr' (avg_nn ga) (avg_nn gb) (avg_nn hc) (avg_nn hd)).trans ?_
    have et : sliceT (fun x => h x * T ρ g x) = fun x =>
        ((1+ρ)/2)*(sliceT h x*T ρ (sliceT g) x) + ((1-ρ)/2)*(sliceT h x*T ρ (sliceF g) x) := by
      funext x; unfold sliceT; dsimp only; rw [T_cons_eq]; simp [kfac]; unfold sliceT; ring
    have ef : sliceF (fun x => h x * T ρ g x) = fun x =>
        ((1-ρ)/2)*(sliceF h x*T ρ (sliceT g) x) + ((1+ρ)/2)*(sliceF h x*T ρ (sliceF g) x) := by
      funext x; unfold sliceF; dsimp only; rw [T_cons_eq]; simp [kfac]; unfold sliceF; ring
    rw [et, ef, E_add, E_add, E_smul, E_smul, E_smul, E_smul]
    have hp : 0 ≤ 1+ρ := by linarith
    have hm : 0 ≤ 1-ρ := by linarith
    linarith only [mul_le_mul_of_nonneg_left (ih ga hc) hp, mul_le_mul_of_nonneg_left (ih gb hc) hm,
      mul_le_mul_of_nonneg_left (ih ga hd) hm, mul_le_mul_of_nonneg_left (ih gb hd) hp]

theorem thin_tail_at (s : ℝ) {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9)
    {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hh : IsZeroOne h)
    (ht : ∀ x, h x = 1 → T ρ g x ≤ E g * s) :
    E g * E h ≤ s^8 := by
  have h1 : P (E g) * P (E h) ≤ (E g * s)* E h := by
    refine (bilinear hr hr' hg hh).trans ?_
    rw [← E_smul]
    exact E_mono fun x => by rcases hh x with hx|hx <;> simp [hx,ht x]
  have a := avg_nn hg
  have b := avg_nn hh
  have h2 := pow_le_pow_left₀ (mul_nonneg (pn a) (pn b)) h1 8
  rw [mul_pow,pp a,pp b,← mul_pow] at h2
  rcases (mul_nonneg a b).eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_right _ (pow_pos h 8)
  convert h2 using 1 <;> ring

theorem thin_tail {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/9)
    {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hg : IsZeroOne g) (hh : IsZeroOne h)
    (ht : ∀ x, h x = 1 → T ρ g x ≤ E g / 5) :
    E g * E h ≤ (1/5:ℝ)^8 := by
  exact thin_tail_at (1/5) hr hr' hg hh fun x hx => by linarith [ht x hx]

/-- The sixth-order bound only pays a fixed penalty below one fifth. -/
theorem sqrt_remainder {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    1 - Real.sqrt (1-u) ≤ u/2 + u^2/8 + u^3/16 + 5*u^4/128 + 7*u^5/256 +
      u^6/16 + (if 1-u ≤ 1/5 then (1:ℝ)/4 else 0) := by
  let t := Real.sqrt (1-u)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs : t^2 = 1-u := Real.sq_sqrt (by linarith)
  let q := 16*t^6+96*t^5+233*t^4+278*t^3+138*t^2-26*t-47
  have hid : 256*(u/2 + u^2/8 + u^3/16 + 5*u^4/128 + 7*u^5/256 +
      u^6/16 - (1-t)) = (t-1)^6*q := by
    rw [show u = 1-t^2 by linarith]; unfold q; ring
  change 1-t ≤ _
  split
  · have hq : -64 ≤ q := by
      unfold q
      nlinarith [sq_nonneg (t-1/10), pow_nonneg ht 3, pow_nonneg ht 5,
        sq_nonneg (t^2),sq_nonneg (t^3)]
    have hh : (t-1)^6 ≤ 1 := by
      rw [show (t-1)^6 = (1-t)^6 by ring]
      exact pow_le_one₀ (by nlinarith) (by linarith)
    linarith only [hid,hh,mul_le_mul_of_nonneg_left hq (show 0 ≤ (t-1)^6 by positivity)]
  · rename_i h
    have hx : 4/9 ≤ t := by push Not at h; nlinarith
    let x := t-4/9
    have hx0 : 0 ≤ x := by unfold x; linarith
    have hq : 0 ≤ q := by
      rw [show q = 16*x^6+416*x^5/3+13331*x^4/27+663350*x^3/729+
        1921190*x^2/2187+7157186*x/19683+2119993/531441 by unfold q x; ring]
      positivity
    linarith only [hid,mul_nonneg (show 0 ≤ (t-1)^6 by positivity) hq]

/-- Shifted form of the residual after taking the sixth coefficient 1/32. -/
noncomputable def loss (x : ℝ) :=
  8*x^6 + 68*x^5 + 1403*x^4/6 + 21667*x^3/54 + 277817*x^2/864 + 222869*x/5184

noncomputable def charge (s : ℝ) :=
  (1-s)^6 * max 0 (26172845/373248 - loss (s-5/12)) / 256

theorem layer {u s : ℝ} (hu' : u ≤ 1) (hs : 5/12 ≤ s)
    (hst : s ≤ Real.sqrt (1-u)) :
    1 - Real.sqrt (1-u) ≤ u/2 + u^2/8 + u^3/16 + 5*u^4/128 + 7*u^5/256 +
      u^6/32 + charge s := by
  let t := Real.sqrt (1-u)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 1-u := Real.sq_sqrt (by linarith)
  change s ≤ t at hst
  have hx : 0 ≤ s-5/12 := by linarith
  have hmono : loss (s-5/12) ≤ loss (t-5/12) := by
    unfold loss
    gcongr
  have hq : 26172845/373248 - loss (t-5/12) ≤ max 0 (26172845/373248 - loss (s-5/12)) :=
    le_trans (sub_le_sub_left hmono _) (le_max_right _ _)
  have hid : 256*(1-t-(u/2+u^2/8+u^3/16+5*u^4/128+7*u^5/256+u^6/32)) =
      (1-t)^6*(26172845/373248 - loss (t-5/12)) := by
    rw [show u = 1-t^2 by linarith]; unfold loss; ring
  change 1-t ≤ _
  unfold charge
  by_cases ht1 : t ≤ 1
  · have hp : (1-t)^6 ≤ (1-s)^6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ (1-t)^6 by positivity)
    have hm' := mul_le_mul_of_nonneg_right hp (le_max_left 0 (26172845/373248 - loss (s-5/12)))
    linarith only [hid,hm,hm']
  have hn : 26172845/373248 - loss (t-5/12) ≤ 0 := by
    have hlo : loss (1-5/12) ≤ loss (t-5/12) := by unfold loss; gcongr <;> linarith
    norm_num [loss] at hlo ⊢
    linarith
  have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1-t)^6 by positivity) hn
  have hc := mul_nonneg (show 0 ≤ (1-s)^6 by positivity)
    (le_max_left 0 (26172845/373248 - loss (s-5/12)))
  linarith only [hid,hp,hc]
theorem deep_layer {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 - Real.sqrt (1-u) ≤ u/2 + u^2/8 + u^3/16 + 5*u^4/128 + 7*u^5/256 +
      u^6/32 + 1/2 := by
  have h : 1-u ≤ Real.sqrt (1-u) := by
    nlinarith [Real.sqrt_nonneg (1-u), Real.sq_sqrt (show 0 ≤ 1-u by linarith)]
  linarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5, pow_nonneg hu 6]

end Conj39ThinTail
