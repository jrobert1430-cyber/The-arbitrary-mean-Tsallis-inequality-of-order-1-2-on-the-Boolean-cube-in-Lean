import Lib.SmallRhoV2F2Bellman
import Lib.SmallRhoV2F1Cert
import Lib.Conj39SmallRhoCert

namespace SmallRhoV2Bellman

open MflKernelCert MflRegimeCertSound SmallRhoV2Log SmallRhoV2F2Bellman

/-! ## `f1Real` Definition, Basic Properties, and `Ball48` Evaluators -/

noncomputable def f1Real (t : ℝ) : ℝ :=
  (7 / 5 : ℝ) * t ^ ((3 : ℝ) / 4) - (2 / 5 : ℝ) * t ^ 2

noncomputable def f1Deriv (t : ℝ) : ℝ :=
  (21 / 20 : ℝ) * t ^ (-(1 : ℝ) / 4) - (4 / 5 : ℝ) * t

noncomputable def nf1pp (t : ℝ) : ℝ :=
  (21 / 80 : ℝ) * t ^ (-(5 : ℝ) / 4) + (4 / 5 : ℝ)

noncomputable def nf1ppDeriv (t : ℝ) : ℝ :=
  -(21 / 64 : ℝ) * t ^ (-(9 : ℝ) / 4)

@[simp] theorem f1Real_zero : f1Real 0 = 0 := by
  unfold f1Real
  have h1 : (0 : ℝ) ^ ((3 : ℝ) / 4) = 0 := Real.zero_rpow (by norm_num)
  rw [h1]
  norm_num

@[simp] theorem f1Real_one : f1Real 1 = 1 := by
  unfold f1Real
  norm_num

lemma pow4_rpow_34 {a : ℝ} (ha : 0 ≤ a) : (a ^ (4 : ℕ)) ^ ((3 : ℝ) / 4) = a ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha]
  norm_num

lemma rpow_14_pow4 {t : ℝ} (ht : 0 ≤ t) : (t ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = t := by
  rw [← Real.rpow_natCast (t ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul ht]
  norm_num

lemma rpow_34_eq {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt (Real.sqrt t)) ^ 3 = t ^ ((3 : ℝ) / 4) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul ht, ← Real.rpow_natCast _ 3, ← Real.rpow_mul ht]
  norm_num

lemma rpow_54_eq {t : ℝ} (ht : 0 ≤ t) :
    t * Real.sqrt (Real.sqrt t) = t ^ ((5 : ℝ) / 4) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul ht]
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add' ht (by norm_num)]
  norm_num

theorem f1Real_pow4 {a : ℝ} (ha : 0 ≤ a) :
    f1Real (a ^ 4) = (7 / 5 : ℝ) * a ^ 3 - (2 / 5 : ℝ) * a ^ 8 := by
  unfold f1Real
  rw [pow4_rpow_34 ha]
  ring

theorem f1Real_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ f1Real t := by
  set a := t ^ ((1 : ℝ) / 4)
  have ha0 : 0 ≤ a := Real.rpow_nonneg ht0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one ht0 ht1 (by norm_num)
  rw [← rpow_14_pow4 ht0, f1Real_pow4 ha0]
  have h1 : a ^ 8 ≤ a ^ 3 := pow_le_pow_of_le_one ha0 ha1 (by decide)
  nlinarith [pow_nonneg ha0 3]

theorem f1Real_le_upper {t : ℝ} (_ht0 : 0 ≤ t) : f1Real t ≤ (7 / 5 : ℝ) * t ^ ((3 : ℝ) / 4) := by
  unfold f1Real
  have h1 : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

theorem hasDerivAt_f1Real {t : ℝ} (ht : 0 < t) : HasDerivAt f1Real (f1Deriv t) t := by
  unfold f1Real f1Deriv
  have h1 : HasDerivAt (fun x => (7 / 5 : ℝ) * x ^ ((3 : ℝ) / 4))
      ((7 / 5 : ℝ) * (1 * ((3 : ℝ) / 4) * t ^ ((3 : ℝ) / 4 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (7 / 5 : ℝ)
  have h2 : HasDerivAt (fun x => (2 / 5 : ℝ) * x ^ 2)
      ((2 / 5 : ℝ) * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul (2 / 5 : ℝ)
  convert h1.sub h2 using 1
  norm_num
  ring

theorem hasDerivAt_f1Deriv {t : ℝ} (ht : 0 < t) : HasDerivAt f1Deriv (-nf1pp t) t := by
  unfold f1Deriv nf1pp
  have h1 : HasDerivAt (fun x => (21 / 20 : ℝ) * x ^ (-(1 : ℝ) / 4))
      ((21 / 20 : ℝ) * (1 * (-(1 : ℝ) / 4) * t ^ (-(1 : ℝ) / 4 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (21 / 20 : ℝ)
  have h2 : HasDerivAt (fun x => (4 / 5 : ℝ) * x) ((4 / 5 : ℝ) * 1) t :=
    (hasDerivAt_id t).const_mul (4 / 5 : ℝ)
  convert h1.sub h2 using 1
  norm_num
  ring

theorem hasDerivAt_nf1pp {t : ℝ} (ht : 0 < t) : HasDerivAt nf1pp (nf1ppDeriv t) t := by
  unfold nf1pp nf1ppDeriv
  have h1 : HasDerivAt (fun x => (21 / 80 : ℝ) * x ^ (-(5 : ℝ) / 4))
      ((21 / 80 : ℝ) * (1 * (-(5 : ℝ) / 4) * t ^ (-(5 : ℝ) / 4 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (21 / 80 : ℝ)
  have h2 : HasDerivAt (fun _ => (4 / 5 : ℝ)) 0 t := hasDerivAt_const t _
  convert h1.add h2 using 1
  norm_num
  ring

theorem hasDerivAt_nf1ppDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt nf1ppDeriv ((189 / 256 : ℝ) * t ^ (-(13 : ℝ) / 4)) t := by
  unfold nf1ppDeriv
  have h1 : HasDerivAt (fun x => -(21 / 64 : ℝ) * x ^ (-(9 : ℝ) / 4))
      (-(21 / 64 : ℝ) * (1 * (-(9 : ℝ) / 4) * t ^ (-(9 : ℝ) / 4 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (-(21 / 64 : ℝ))
  convert h1 using 1
  norm_num
  ring

theorem f1Ball_sound {bt : Ball48} {t : ℝ}
    (ht : bt.contains t)
    (hok : (MflConj39SmallRhoV2Cert.f1Ball bt).ok = true) :
    0 ≤ t ∧ (MflConj39SmallRhoV2Cert.f1Ball bt).contains (f1Real t) := by
  unfold MflConj39SmallRhoV2Cert.f1Ball at hok ⊢
  dsimp only at hok ⊢
  set b1 := Ball48.sqrt bt
  set u := Ball48.sqrt b1
  set u3 := Ball48.mul (Ball48.sq u) u
  have hterm1 := (Ball48.ok_of_sub hok).1
  have hterm2 := (Ball48.ok_of_sub hok).2
  have hu3Ok := (Ball48.ok_of_mul hterm1).2
  have hu2Ok := (Ball48.ok_of_mul hu3Ok).1
  have huOk := Ball48.ok_of_sq hu2Ok
  have hb1Ok := Ball48.ok_of_sqrt huOk
  have ht2Ok := (Ball48.ok_of_mul hterm2).2
  have hs1 := Ball48.sqrt_sound ht hb1Ok
  have hs2 := Ball48.sqrt_sound hs1.2 huOk
  set uR := Real.sqrt (Real.sqrt t)
  have hu2 : (Ball48.sq u).contains (uR ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hs2.2 hu2Ok
  have hu3 : u3.contains (t ^ ((3 : ℝ) / 4)) := by
    have h := Ball48.mul_sound hu2 hs2.2 hu3Ok
    rw [show uR ^ 2 * uR = uR ^ 3 by ring, rpow_34_eq hs1.1] at h
    exact h
  have ht2 : (Ball48.sq bt).contains (t ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound ht ht2Ok
  have hc1 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul hterm1).1).2
  have hc2 := (Ball48.ofRat_sound 2 5 (Ball48.ok_of_mul hterm2).1).2
  have hm1 := Ball48.mul_sound hc1 hu3 hterm1
  have hm2 := Ball48.mul_sound hc2 ht2 hterm2
  have hball := Ball48.sub_sound hm1 hm2 hok
  refine ⟨hs1.1, ?_⟩
  convert hball using 1
  unfold f1Real
  norm_num

theorem f1Poly_v1_sound {ba : Ball48} {a : ℝ}
    (ha : ba.contains a)
    (hok : (MflConj39SmallRhoCert.fPoly ba).ok = true) :
    (MflConj39SmallRhoCert.fPoly ba).contains ((7 / 5 : ℝ) * a ^ 3 - (2 / 5 : ℝ) * a ^ 8) := by
  unfold MflConj39SmallRhoCert.fPoly at hok ⊢
  dsimp only at hok ⊢
  set a2 := Ball48.sq ba
  set a3 := Ball48.mul a2 ba
  set a8 := Ball48.sq (Ball48.sq a2)
  have hterm1 := (Ball48.ok_of_sub hok).1
  have hterm2 := (Ball48.ok_of_sub hok).2
  have ha3Ok := (Ball48.ok_of_mul hterm1).2
  have ha2Ok := (Ball48.ok_of_mul ha3Ok).1
  have ha8Ok := (Ball48.ok_of_mul hterm2).2
  have ha4Ok := Ball48.ok_of_sq ha8Ok
  have ha2 : a2.contains (a ^ 2) := by simpa [pow_two] using Ball48.sq_sound ha ha2Ok
  have ha3 : a3.contains (a ^ 3) := by
    simpa [show a ^ 2 * a = a ^ 3 by ring] using Ball48.mul_sound ha2 ha ha3Ok
  have ha4 : (Ball48.sq a2).contains (a ^ 4) := by
    simpa [show a ^ 2 * a ^ 2 = a ^ 4 by ring] using Ball48.sq_sound ha2 ha4Ok
  have ha8 : a8.contains (a ^ 8) := by
    simpa [show a ^ 4 * a ^ 4 = a ^ 8 by ring] using Ball48.sq_sound ha4 ha8Ok
  have hc1 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul hterm1).1).2
  have hc2 := (Ball48.ofRat_sound 2 5 (Ball48.ok_of_mul hterm2).1).2
  have hm1 := Ball48.mul_sound hc1 ha3 hterm1
  have hm2 := Ball48.mul_sound hc2 ha8 hterm2
  have hball := Ball48.sub_sound hm1 hm2 hok
  convert hball using 1

theorem f1Poly_v1_sound_pow4 {ba : Ball48} {a : ℝ}
    (ha0 : 0 ≤ a) (ha : ba.contains a)
    (hok : (MflConj39SmallRhoCert.fPoly ba).ok = true) :
    (MflConj39SmallRhoCert.fPoly ba).contains (f1Real (a ^ 4)) := by
  rw [f1Real_pow4 ha0]
  exact f1Poly_v1_sound ha hok

/-! ## Subcase A Scaled Functions `G1_fn` and Derivatives -/

noncomputable def A1_fn (u : ℝ) : ℝ := (1 + u ^ 4) / 2

lemma A1_fn_ge_half (u : ℝ) : (1 / 2 : ℝ) ≤ A1_fn u := by
  unfold A1_fn
  have h : 0 ≤ u ^ 4 := by positivity
  linarith

lemma A1_fn_pos (u : ℝ) : 0 < A1_fn u := by
  linarith [A1_fn_ge_half u]

lemma A1_fn_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : A1_fn u ≤ 1 := by
  unfold A1_fn
  have h : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
  linarith

lemma hasDerivAt_A1_fn (u : ℝ) : HasDerivAt A1_fn (2 * u ^ 3) u := by
  unfold A1_fn
  have h := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 4 u)).div_const 2
  convert h using 1
  norm_num
  ring

lemma A1_fn_rpow_m14_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 : ℝ) ≤ (A1_fn u) ^ (-(1 : ℝ) / 4) ∧ (A1_fn u) ^ (-(1 : ℝ) / 4) ≤ 119 / 100 := by
  have hA_lo := A1_fn_ge_half u
  have hA_pos := A1_fn_pos u
  have hA_hi := A1_fn_le_one hu0 hu1
  refine ⟨?_, ?_⟩
  · have h := Real.rpow_le_rpow_of_nonpos hA_pos hA_hi (by norm_num : -(1 : ℝ) / 4 ≤ 0)
    simpa using h
  · have hpow : (100 / 119 : ℝ) ^ (4 : ℕ) ≤ A1_fn u := by
      have hnum : (100 / 119 : ℝ) ^ (4 : ℕ) ≤ 1 / 2 := by norm_num
      linarith
    have h14 : (100 / 119 : ℝ) ≤ (A1_fn u) ^ ((1 : ℝ) / 4) := by
      have heq : (100 / 119 : ℝ) = ((100 / 119 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast (100 / 119 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 100 / 119) h14
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hA_pos.le]
    have h119 : (100 / 119 : ℝ)⁻¹ = 119 / 100 := by norm_num
    linarith

noncomputable def fA1_fn (u b : ℝ) : ℝ :=
  (7 / 5 : ℝ) * (A1_fn u) ^ ((3 : ℝ) / 4) - (2 / 5 : ℝ) * b ^ 5 * (A1_fn u) ^ 2

noncomputable def fAvg1_fn (u b : ℝ) : ℝ :=
  (7 / 10 : ℝ) * (1 + u ^ 3) - (1 / 5 : ℝ) * b ^ 5 * (1 + u ^ 8)

noncomputable def rhs1_fn (u b : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (1 - u ^ 4) * b) ^ 2

noncomputable def G1_fn (u b : ℝ) : ℝ :=
  (fA1_fn u b) ^ 2 - (fAvg1_fn u b) ^ 2 - rhs1_fn u b

noncomputable def dfA1Du_fn (u b : ℝ) : ℝ :=
  u ^ 3 * ((21 / 10 : ℝ) * (A1_fn u) ^ (-(1 : ℝ) / 4) - (8 / 5 : ℝ) * b ^ 5 * A1_fn u)

noncomputable def dfA1Db_fn (u b : ℝ) : ℝ :=
  -(2 : ℝ) * b ^ 4 * (A1_fn u) ^ 2

noncomputable def dfAvg1Du_fn (u b : ℝ) : ℝ :=
  (21 / 10 : ℝ) * u ^ 2 - (8 / 5 : ℝ) * b ^ 5 * u ^ 7

noncomputable def dfAvg1Db_fn (u b : ℝ) : ℝ :=
  -(1 : ℝ) * b ^ 4 * (1 + u ^ 8)

noncomputable def drhs1Du_fn (u b : ℝ) : ℝ :=
  -(2 : ℝ) * (1 - u ^ 4) * u ^ 3 * b ^ 2

noncomputable def drhs1Db_fn (u b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - u ^ 4) ^ 2 * b

noncomputable def dG1Du_fn (u b : ℝ) : ℝ :=
  2 * fA1_fn u b * dfA1Du_fn u b - 2 * fAvg1_fn u b * dfAvg1Du_fn u b - drhs1Du_fn u b

noncomputable def dG1Db_fn (u b : ℝ) : ℝ :=
  2 * fA1_fn u b * dfA1Db_fn u b - 2 * fAvg1_fn u b * dfAvg1Db_fn u b - drhs1Db_fn u b

private lemma hasDerivAt_eq_deriv {f : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h : HasDerivAt f d₁ x) (heq : d₁ = d₂) : HasDerivAt f d₂ x :=
  heq ▸ h

lemma hasDerivAt_line_G1 (u₀ b₀ du db t : ℝ) :
    let u := u₀ + t * du
    let b := b₀ + t * db
    HasDerivAt (fun s => G1_fn (u₀ + s * du) (b₀ + s * db))
      (dG1Du_fn u b * du + dG1Db_fn u b * db) t := by
  intro u b
  have hu : HasDerivAt (fun s => u₀ + s * du) du t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t u₀).add ((hasDerivAt_id t).mul_const du)) (by ring)
  have hb : HasDerivAt (fun s => b₀ + s * db) db t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t b₀).add ((hasDerivAt_id t).mul_const db)) (by ring)
  have hu_eq : u₀ + t * du = u := rfl
  have hb_eq : b₀ + t * db = b := rfl
  have hA : HasDerivAt (fun s => A1_fn (u₀ + s * du)) (2 * u ^ 3 * du) t := by
    have h := (hasDerivAt_A1_fn u).comp t hu
    simpa only [Function.comp_def] using h
  have hApos : 0 < A1_fn u := A1_fn_pos u
  have hA34 : HasDerivAt (fun s => (A1_fn (u₀ + s * du)) ^ ((3 : ℝ) / 4))
      (((3 : ℝ) / 4) * (A1_fn u) ^ (-(1 : ℝ) / 4) * (2 * u ^ 3 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by norm_num; ring)
  have hA2 : HasDerivAt (fun s => (A1_fn (u₀ + s * du)) ^ 2) (2 * A1_fn u * (2 * u ^ 3 * du)) t :=
    hasDerivAt_eq_deriv (hA.fun_pow 2) (by rw [hu_eq]; norm_num)
  have hb5 : HasDerivAt (fun s => (b₀ + s * db) ^ 5) (5 * b ^ 4 * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 5) (by rw [hb_eq]; norm_num)
  have hfA : HasDerivAt (fun s => fA1_fn (u₀ + s * du) (b₀ + s * db))
      (dfA1Du_fn u b * du + dfA1Db_fn u b * db) t := by
    unfold fA1_fn dfA1Du_fn dfA1Db_fn
    have t1 := hA34.const_mul (7 / 5 : ℝ)
    have t2 := (hb5.const_mul (2 / 5 : ℝ)).mul hA2
    exact hasDerivAt_eq_deriv (t1.sub t2) (by rw [hu_eq, hb_eq]; ring)
  have hu3 : HasDerivAt (fun s => (u₀ + s * du) ^ 3) (3 * u ^ 2 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 3) (by rw [hu_eq]; norm_num)
  have hu4 : HasDerivAt (fun s => (u₀ + s * du) ^ 4) (4 * u ^ 3 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 4) (by rw [hu_eq]; norm_num)
  have hu8 : HasDerivAt (fun s => (u₀ + s * du) ^ 8) (8 * u ^ 7 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 8) (by rw [hu_eq]; norm_num)
  have hfAvg : HasDerivAt (fun s => fAvg1_fn (u₀ + s * du) (b₀ + s * db))
      (dfAvg1Du_fn u b * du + dfAvg1Db_fn u b * db) t := by
    unfold fAvg1_fn dfAvg1Du_fn dfAvg1Db_fn
    have t1 := ((hasDerivAt_const t (1 : ℝ)).add hu3).const_mul (7 / 10 : ℝ)
    have t2 := (hb5.const_mul (1 / 5 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).add hu8)
    exact hasDerivAt_eq_deriv (t1.sub t2)
      (by simp only [Pi.add_apply]; rw [hu_eq, hb_eq]; ring)
  have hrhs : HasDerivAt (fun s => rhs1_fn (u₀ + s * du) (b₀ + s * db))
      (drhs1Du_fn u b * du + drhs1Db_fn u b * db) t := by
    unfold rhs1_fn drhs1Du_fn drhs1Db_fn
    have hinner := (((hasDerivAt_const t (1 : ℝ)).sub hu4).const_mul (1 / 2 : ℝ)).mul hb
    exact hasDerivAt_eq_deriv (hinner.fun_pow 2)
      (by simp only [Pi.sub_apply, Pi.mul_apply]; rw [hu_eq, hb_eq]; norm_num; ring)
  have hfAsq : HasDerivAt (fun s => (fA1_fn (u₀ + s * du) (b₀ + s * db)) ^ 2)
      (2 * fA1_fn u b * (dfA1Du_fn u b * du + dfA1Db_fn u b * db)) t :=
    hasDerivAt_eq_deriv (hfA.fun_pow 2) (by rw [hu_eq, hb_eq]; norm_num)
  have hfAvgsq : HasDerivAt (fun s => (fAvg1_fn (u₀ + s * du) (b₀ + s * db)) ^ 2)
      (2 * fAvg1_fn u b * (dfAvg1Du_fn u b * du + dfAvg1Db_fn u b * db)) t :=
    hasDerivAt_eq_deriv (hfAvg.fun_pow 2) (by rw [hu_eq, hb_eq]; norm_num)
  have hG := (hfAsq.sub hfAvgsq).sub hrhs
  unfold G1_fn dG1Du_fn dG1Db_fn
  exact hasDerivAt_eq_deriv hG (by ring)

lemma G1_fn_eq_scaled {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    let y := b ^ 4
    let x := (u * b) ^ 4
    (f1Real ((x + y) / 2)) ^ 2 - ((f1Real x + f1Real y) / 2) ^ 2 - ((y - x) / 2) ^ 2 =
      b ^ 6 * G1_fn u b := by
  intro y x
  have hm : (x + y) / 2 = b ^ 4 * A1_fn u := by
    dsimp [x, y, A1_fn]
    ring
  have hApos : 0 ≤ A1_fn u := (A1_fn_pos u).le
  have hb4 : 0 ≤ b ^ 4 := pow_nonneg hb 4
  have hf1m : f1Real ((x + y) / 2) = b ^ 3 * fA1_fn u b := by
    rw [hm]
    unfold f1Real fA1_fn
    rw [Real.mul_rpow hb4 hApos, pow4_rpow_34 hb]
    ring
  have hfx : f1Real x = (7 / 5 : ℝ) * (u * b) ^ 3 - (2 / 5 : ℝ) * (u * b) ^ 8 :=
    f1Real_pow4 (mul_nonneg hu hb)
  have hfy : f1Real y = (7 / 5 : ℝ) * b ^ 3 - (2 / 5 : ℝ) * b ^ 8 :=
    f1Real_pow4 hb
  have hfavg : (f1Real x + f1Real y) / 2 = b ^ 3 * fAvg1_fn u b := by
    rw [hfx, hfy]
    unfold fAvg1_fn
    ring
  have hdiff : (y - x) / 2 = b ^ 3 * ((1 / 2 : ℝ) * (1 - u ^ 4) * b) := by
    dsimp [x, y]
    ring
  rw [hf1m, hfavg, hdiff]
  unfold G1_fn rhs1_fn
  ring

private lemma abs_ok_rad_guard {x : ℝ} (hx : |x| ≤ 10000) :
    0 ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
  have h1 : (-10000 : ℝ) ≤ x := (abs_le.mp hx).1
  have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
  have hO : (10000 : ℝ) * (S48 : ℝ) ≤ (O48 : ℝ) := by norm_num [S48, O48]
  nlinarith

private lemma my_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha1).trans hb1

private lemma unit_box_bounds_G1_partials {u b : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |dG1Du_fn u b| ≤ 10000 ∧ |dG1Db_fn u b| ≤ 10000 := by
  have hA0 : 0 ≤ A1_fn u := (A1_fn_pos u).le
  have hA1 : A1_fn u ≤ 1 := A1_fn_le_one hu0 hu1
  have hA34_0 : 0 ≤ (A1_fn u) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hA0 _
  have hA34_1 : (A1_fn u) ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hA0 hA1 (by norm_num)
  have hAm14 := A1_fn_rpow_m14_bounds hu0 hu1
  have hu2_1 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu3_1 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu4_1 : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu7_1 : u ^ 7 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu8_1 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  have hb4_1 : b ^ 4 ≤ 1 := pow_le_one₀ hb0 hb1
  have hb5_1 : b ^ 5 ≤ 1 := pow_le_one₀ hb0 hb1
  have hfA : |fA1_fn u b| ≤ 5 := by
    unfold fA1_fn
    rw [abs_le]
    have h2 : (A1_fn u) ^ 2 ≤ 1 := pow_le_one₀ hA0 hA1
    have hp0 : 0 ≤ b ^ 5 * (A1_fn u) ^ 2 := by positivity
    have hp : b ^ 5 * (A1_fn u) ^ 2 ≤ 1 := my_mul_le_one hb5_1 (by positivity) h2
    constructor <;> linarith only [hA34_0, hA34_1, hp0, hp]
  have hfavg : |fAvg1_fn u b| ≤ 5 := by
    unfold fAvg1_fn
    rw [abs_le]
    have hu3_0 : 0 ≤ u ^ 3 := by positivity
    have h1u8_0 : 0 ≤ 1 + u ^ 8 := by positivity
    have h1u8_2 : 1 + u ^ 8 ≤ 2 := by linarith only [hu8_1]
    have hp0 : 0 ≤ b ^ 5 * (1 + u ^ 8) := by positivity
    have hp : b ^ 5 * (1 + u ^ 8) ≤ 2 := by nlinarith only [hb5_1, h1u8_2, h1u8_0, pow_nonneg hb0 5]
    constructor <;> linarith only [hu3_0, hu3_1, hp0, hp]
  have hdfADu : |dfA1Du_fn u b| ≤ 20 := by
    unfold dfA1Du_fn
    have hp0 : 0 ≤ b ^ 5 * A1_fn u := by positivity
    have hp : b ^ 5 * A1_fn u ≤ 1 := my_mul_le_one hb5_1 hA0 hA1
    have hz : |(21 / 10 : ℝ) * (A1_fn u) ^ (-(1 : ℝ) / 4) - (8 / 5 : ℝ) * b ^ 5 * A1_fn u| ≤ 5 := by
      rw [abs_le]
      constructor <;> linarith only [hAm14.1, hAm14.2, hp0, hp]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 3)]
    calc u ^ 3 * |(21 / 10 : ℝ) * (A1_fn u) ^ (-(1 : ℝ) / 4) - (8 / 5 : ℝ) * b ^ 5 * A1_fn u|
        ≤ 1 * 5 := mul_le_mul hu3_1 hz (abs_nonneg _) (by norm_num)
      _ ≤ 20 := by norm_num
  have hdfAvgDu : |dfAvg1Du_fn u b| ≤ 20 := by
    unfold dfAvg1Du_fn
    rw [abs_le]
    have hu2_0 : 0 ≤ u ^ 2 := by positivity
    have hp0 : 0 ≤ b ^ 5 * u ^ 7 := by positivity
    have hp : b ^ 5 * u ^ 7 ≤ 1 := my_mul_le_one hb5_1 (by positivity) hu7_1
    constructor <;> linarith only [hu2_0, hu2_1, hp0, hp]
  have hdrhsDu : |drhs1Du_fn u b| ≤ 20 := by
    unfold drhs1Du_fn
    rw [abs_le]
    have h1 : 0 ≤ (1 - u ^ 4) * u ^ 3 := by nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4]
    have h2 : (1 - u ^ 4) * u ^ 3 ≤ 1 := by nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4]
    have h3 : 0 ≤ b ^ 2 := sq_nonneg b
    have h4 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
    have hp0 : 0 ≤ (1 - u ^ 4) * u ^ 3 * b ^ 2 := mul_nonneg h1 h3
    have hp : (1 - u ^ 4) * u ^ 3 * b ^ 2 ≤ 1 := my_mul_le_one h2 h3 h4
    constructor <;> linarith only [hp0, hp]
  have hdfADb : |dfA1Db_fn u b| ≤ 20 := by
    unfold dfA1Db_fn
    rw [abs_le]
    have h2 : (A1_fn u) ^ 2 ≤ 1 := pow_le_one₀ hA0 hA1
    have hp0 : 0 ≤ b ^ 4 * (A1_fn u) ^ 2 := by positivity
    have hp : b ^ 4 * (A1_fn u) ^ 2 ≤ 1 := my_mul_le_one hb4_1 (by positivity) h2
    constructor <;> linarith only [hp0, hp]
  have hdfAvgDb : |dfAvg1Db_fn u b| ≤ 20 := by
    unfold dfAvg1Db_fn
    rw [abs_le]
    have h1u8_0 : 0 ≤ 1 + u ^ 8 := by positivity
    have h1u8_2 : 1 + u ^ 8 ≤ 2 := by linarith only [hu8_1]
    have hp0 : 0 ≤ b ^ 4 * (1 + u ^ 8) := by positivity
    have hp : b ^ 4 * (1 + u ^ 8) ≤ 2 := by nlinarith only [hb4_1, h1u8_2, h1u8_0, pow_nonneg hb0 4]
    constructor <;> linarith only [hp0, hp]
  have hdrhsDb : |drhs1Db_fn u b| ≤ 20 := by
    unfold drhs1Db_fn
    rw [abs_le]
    have h1_0 : 0 ≤ (1 - u ^ 4) ^ 2 := sq_nonneg _
    have h1 : (1 - u ^ 4) ^ 2 ≤ 1 := by nlinarith [pow_nonneg hu0 4]
    have hp0 : 0 ≤ (1 - u ^ 4) ^ 2 * b := mul_nonneg h1_0 hb0
    have hp : (1 - u ^ 4) ^ 2 * b ≤ 1 := my_mul_le_one h1 hb0 hb1
    constructor <;> linarith only [hp0, hp]
  refine ⟨?_, ?_⟩
  · unfold dG1Du_fn
    have h1 : |2 * fA1_fn u b * dfA1Du_fn u b| ≤ 200 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hfA, hdfADu, abs_nonneg (fA1_fn u b), abs_nonneg (dfA1Du_fn u b)]
    have h2 : |2 * fAvg1_fn u b * dfAvg1Du_fn u b| ≤ 200 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hfavg, hdfAvgDu, abs_nonneg (fAvg1_fn u b), abs_nonneg (dfAvg1Du_fn u b)]
    have h12 : |2 * fA1_fn u b * dfA1Du_fn u b - 2 * fAvg1_fn u b * dfAvg1Du_fn u b| ≤ 400 :=
      (abs_sub _ _).trans (by linarith only [h1, h2])
    exact (abs_sub _ _).trans (by linarith only [h12, hdrhsDu])
  · unfold dG1Db_fn
    have h1 : |2 * fA1_fn u b * dfA1Db_fn u b| ≤ 200 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hfA, hdfADb, abs_nonneg (fA1_fn u b), abs_nonneg (dfA1Db_fn u b)]
    have h2 : |2 * fAvg1_fn u b * dfAvg1Db_fn u b| ≤ 200 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hfavg, hdfAvgDb, abs_nonneg (fAvg1_fn u b), abs_nonneg (dfAvg1Db_fn u b)]
    have h12 : |2 * fA1_fn u b * dfA1Db_fn u b - 2 * fAvg1_fn u b * dfAvg1Db_fn u b| ≤ 400 :=
      (abs_sub _ _).trans (by linarith only [h1, h2])
    exact (abs_sub _ _).trans (by linarith only [h12, hdrhsDb])

/-! ## Subcase A MVT (`cert_f1_subcase_a_mvt` on `[0, 3/4] × [0, 1]`) -/

private lemma evalGF1a_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hok : (MflSmallRhoV2F1Cert.evalGF1a bu bb).ok = true) :
    (MflSmallRhoV2F1Cert.evalGF1a bu bb).contains (G1_fn u b) := by
  unfold MflSmallRhoV2F1Cert.evalGF1a at hok ⊢
  dsimp only at hok ⊢
  set one := Ball48.ofInt 1
  set half := Ball48.ofRat 1 2
  set u2 := Ball48.sq bu
  set u3 := Ball48.mul u2 bu
  set u4 := Ball48.sq u2
  set u8 := Ball48.sq u4
  set b2 := Ball48.sq bb
  set b4 := Ball48.sq b2
  set b5 := Ball48.mul b4 bb
  set A := Ball48.mul (Ball48.add one u4) half
  set A14 := Ball48.sqrt (Ball48.sqrt A)
  set A34 := Ball48.mul (Ball48.sq A14) A14
  set fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                       (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
  set favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
  set rhs := Ball48.sq (Ball48.mul (Ball48.mul half (Ball48.sub one u4)) bb)
  have hsubOk := (Ball48.ok_of_sub hok).1
  have hrhsOk := (Ball48.ok_of_sub hok).2
  have hfAsqOk := (Ball48.ok_of_sub hsubOk).1
  have hfavgsqOk := (Ball48.ok_of_sub hsubOk).2
  have hfAOk := Ball48.ok_of_sq hfAsqOk
  have hfAt1Ok := (Ball48.ok_of_sub hfAOk).1
  have hfAt2Ok := (Ball48.ok_of_sub hfAOk).2
  have hA34Ok := (Ball48.ok_of_mul hfAt1Ok).2
  have hA12Ok := (Ball48.ok_of_mul hA34Ok).1
  have hA14Ok := Ball48.ok_of_sq hA12Ok
  have hA12sOk := Ball48.ok_of_sqrt hA14Ok
  have hAOk := Ball48.ok_of_sqrt hA12sOk
  have h1u4Ok := (Ball48.ok_of_mul hAOk).1
  have hu4Ok := (Ball48.ok_of_add h1u4Ok).2
  have hu2Ok := Ball48.ok_of_sq hu4Ok
  have hfavgOk := Ball48.ok_of_sq hfavgsqOk
  have hfavgt1Ok := (Ball48.ok_of_sub hfavgOk).1
  have hfavgt2Ok := (Ball48.ok_of_sub hfavgOk).2
  have h1u3Ok := (Ball48.ok_of_mul hfavgt1Ok).2
  have hu3Ok := (Ball48.ok_of_add h1u3Ok).2
  have h1u8Ok := (Ball48.ok_of_mul hfavgt2Ok).2
  have hu8Ok := (Ball48.ok_of_add h1u8Ok).2
  have hb5Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hfAt2Ok).1).2
  have hb4Ok := (Ball48.ok_of_mul hb5Ok).1
  have hb2Ok := Ball48.ok_of_sq hb4Ok
  have hASqOk := (Ball48.ok_of_mul hfAt2Ok).2
  have hrhsInOk := Ball48.ok_of_sq hrhsOk
  have hrhsM1Ok := (Ball48.ok_of_mul hrhsInOk).1
  have h1mu4Ok := (Ball48.ok_of_mul hrhsM1Ok).2
  have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_add h1u4Ok).1
  have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hAOk).2).2
  have cu2 : u2.contains (u ^ 2) := by simpa [pow_two] using Ball48.sq_sound hu hu2Ok
  have cu3 : u3.contains (u ^ 3) := by
    simpa [show u ^ 2 * u = u ^ 3 by ring] using Ball48.mul_sound cu2 hu hu3Ok
  have cu4 : u4.contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound cu2 hu4Ok
  have cu8 : u8.contains (u ^ 8) := by
    simpa [show u ^ 4 * u ^ 4 = u ^ 8 by ring] using Ball48.sq_sound cu4 hu8Ok
  have cb2 : b2.contains (b ^ 2) := by simpa [pow_two] using Ball48.sq_sound hb hb2Ok
  have cb4 : b4.contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound cb2 hb4Ok
  have cb5 : b5.contains (b ^ 5) := by
    simpa [show b ^ 4 * b = b ^ 5 by ring] using Ball48.mul_sound cb4 hb hb5Ok
  have cA : A.contains (A1_fn u) := by
    have h := Ball48.mul_sound (Ball48.add_sound cOne cu4 h1u4Ok) cHalf hAOk
    simpa [A1_fn, div_eq_mul_inv] using h
  have hs1 := Ball48.sqrt_sound cA hA12sOk
  have hs2 := Ball48.sqrt_sound hs1.2 hA14Ok
  set a14 := Real.sqrt (Real.sqrt (A1_fn u))
  have cA12 : (Ball48.sq A14).contains (a14 ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hs2.2 hA12Ok
  have cA34 : A34.contains ((A1_fn u) ^ ((3 : ℝ) / 4)) := by
    have h := Ball48.mul_sound cA12 hs2.2 hA34Ok
    rw [show a14 ^ 2 * a14 = a14 ^ 3 by ring, rpow_34_eq hs1.1] at h
    exact h
  have cASq : (Ball48.sq A).contains ((A1_fn u) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cA hASqOk
  have c75 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul hfAt1Ok).1).2
  have c25 := (Ball48.ofRat_sound 2 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfAt2Ok).1).1).2
  have cfA : fA.contains (fA1_fn u b) := by
    have t1 := Ball48.mul_sound c75 cA34 hfAt1Ok
    have t2 := Ball48.mul_sound (Ball48.mul_sound c25 cb5 (Ball48.ok_of_mul hfAt2Ok).1) cASq hfAt2Ok
    have h := Ball48.sub_sound t1 t2 hfAOk
    convert h using 1
    unfold fA1_fn; norm_num
  have c710 := (Ball48.ofRat_sound 7 10 (Ball48.ok_of_mul hfavgt1Ok).1).2
  have c15 := (Ball48.ofRat_sound 1 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfavgt2Ok).1).1).2
  have cfavg : favg.contains (fAvg1_fn u b) := by
    have t1 := Ball48.mul_sound c710 (Ball48.add_sound cOne cu3 h1u3Ok) hfavgt1Ok
    have t2 := Ball48.mul_sound (Ball48.mul_sound c15 cb5 (Ball48.ok_of_mul hfavgt2Ok).1)
      (Ball48.add_sound cOne cu8 h1u8Ok) hfavgt2Ok
    have h := Ball48.sub_sound t1 t2 hfavgOk
    convert h using 1
    unfold fAvg1_fn; norm_num
  have crhs : rhs.contains (rhs1_fn u b) := by
    have h := Ball48.sq_sound
      (Ball48.mul_sound (Ball48.mul_sound cHalf (Ball48.sub_sound cOne cu4 h1mu4Ok) hrhsM1Ok) hb hrhsInOk)
      hrhsOk
    rw [← pow_two] at h
    convert h using 1
    unfold rhs1_fn; norm_num
  have cfAsq := Ball48.sq_sound cfA hfAsqOk
  have cfavgsq := Ball48.sq_sound cfavg hfavgsqOk
  rw [← pow_two] at cfAsq cfavgsq
  have hG := Ball48.sub_sound (Ball48.sub_sound cfAsq cfavgsq hsubOk) crhs hok
  convert hG using 1
  rfl

private lemma predF1aMvt_leaf_sound {bu bb : Ball48}
    (hpred : MflSmallRhoV2F1Cert.predF1aMvt bu bb = true)
    (hu0 : 0 ≤ bu.centerVal) (hu1 : bu.centerVal ≤ 1)
    (hb0 : 0 ≤ bb.centerVal) (hb1 : bb.centerVal ≤ 1)
    {u b : ℝ} (hu : bu.contains u) (hb : bb.contains b)
    (hru0 : 0 ≤ u) (hru1 : u ≤ 1) (hrb0 : 0 ≤ b) (hrb1 : b ≤ 1) :
    0 < G1_fn u b := by
  unfold MflSmallRhoV2F1Cert.predF1aMvt at hpred
  dsimp only at hpred
  set valC := MflSmallRhoV2F1Cert.evalGF1a (MflConj39SmallRhoV2Cert.ballCenter bu)
    (MflConj39SmallRhoV2Cert.ballCenter bb)
  by_cases hvalPos : valC.isPos = true
  · simp only [hvalPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpred
    have herrSubOk := Ball48.ok_of_isPos hpred
    have hvalCOk := (Ball48.ok_of_sub herrSubOk).1
    have herrOk := (Ball48.ok_of_sub herrSubOk).2
    have hduTermOk := (Ball48.ok_of_add herrOk).1
    have hdbTermOk := (Ball48.ok_of_add herrOk).2
    have hdGDuAbsOk := (Ball48.ok_of_mul hduTermOk).1
    have hdGDbAbsOk := (Ball48.ok_of_mul hdbTermOk).1
    have hdGDuAbsOk' : (Ball48.abs _).ok = true := hdGDuAbsOk
    have hdGDbAbsOk' : (Ball48.abs _).ok = true := hdGDbAbsOk
    have hdGDuOk := Ball48.ok_of_abs hdGDuAbsOk'
    have hdGDbOk := Ball48.ok_of_abs hdGDbAbsOk'
    have hbuOk : bu.ok = true := ((Ball48.contains_iff_abs bu u).mp hu).1
    have hbbOk : bb.ok = true := ((Ball48.contains_iff_abs bb b).mp hb).1
    have huc := ballCenter_sound hbuOk
    have hbc := ballCenter_sound hbbOk
    have hvalC := evalGF1a_sound huc hbc hvalCOk
    set u₀ := bu.centerVal
    set b₀ := bb.centerVal
    have hmvt := exists_hasDerivAt_eq_slope
      (fun t => G1_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)))
      (fun t => dG1Du_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (u - u₀) +
                dG1Db_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (b - b₀))
      (by norm_num : (0 : ℝ) < 1)
      (fun t _ => (hasDerivAt_line_G1 u₀ b₀ (u - u₀) (b - b₀) t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_line_G1 u₀ b₀ (u - u₀) (b - b₀) t)
    rcases hmvt with ⟨c, hc, hslope⟩
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, div_one] at hslope
    set uc := u₀ + c * (u - u₀)
    set bc := b₀ + c * (b - b₀)
    have hc0 : 0 ≤ c := hc.1.le
    have hc1 : c ≤ 1 := hc.2.le
    have huc0 : 0 ≤ uc := by nlinarith
    have huc1 : uc ≤ 1 := by nlinarith
    have hbc0 : 0 ≤ bc := by nlinarith
    have hbc1 : bc ≤ 1 := by nlinarith
    have huc_cont : bu.contains uc := by
      rw [Ball48.contains_iff_abs]; refine ⟨hbuOk, ?_⟩
      have hdist := ballCenter_dist hu
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have h1 : |uc - u₀| ≤ bu.radVal := by
        rw [show uc - u₀ = c * (u - u₀) by ring, abs_mul, abs_of_nonneg hc0]
        exact (mul_le_mul hc1 hdist (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
      dsimp only [u₀] at h1
      unfold Ball48.centerVal Ball48.radVal at h1
      have h2 : |uc * (S48 : ℝ) - ((bu.mid : ℝ) - (O48 : ℝ))| =
          |uc - (((bu.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))| * (S48 : ℝ) := by
        rw [show uc * (S48 : ℝ) - ((bu.mid : ℝ) - (O48 : ℝ)) =
            (uc - (((bu.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))) * (S48 : ℝ) by field_simp [hS.ne'],
            abs_mul, abs_of_pos hS]
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    have hbc_cont : bb.contains bc := by
      rw [Ball48.contains_iff_abs]; refine ⟨hbbOk, ?_⟩
      have hdist := ballCenter_dist hb
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have h1 : |bc - b₀| ≤ bb.radVal := by
        rw [show bc - b₀ = c * (b - b₀) by ring, abs_mul, abs_of_nonneg hc0]
        exact (mul_le_mul hc1 hdist (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
      dsimp only [b₀] at h1
      unfold Ball48.centerVal Ball48.radVal at h1
      have h2 : |bc * (S48 : ℝ) - ((bb.mid : ℝ) - (O48 : ℝ))| =
          |bc - (((bb.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))| * (S48 : ℝ) := by
        rw [show bc * (S48 : ℝ) - ((bb.mid : ℝ) - (O48 : ℝ)) =
            (bc - (((bb.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))) * (S48 : ℝ) by field_simp [hS.ne'],
            abs_mul, abs_of_pos hS]
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    set one := Ball48.ofInt 1
    set half := Ball48.ofRat 1 2
    set u2 := Ball48.sq bu
    set u3 := Ball48.mul u2 bu
    set u4 := Ball48.sq u2
    set u7 := Ball48.mul u4 u3
    set u8 := Ball48.sq u4
    set b2 := Ball48.sq bb
    set b4 := Ball48.sq b2
    set b5 := Ball48.mul b4 bb
    set A := Ball48.mul (Ball48.add one u4) half
    set A14 := Ball48.sqrt (Ball48.sqrt A)
    set A34 := Ball48.mul (Ball48.sq A14) A14
    set fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
    set favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                           (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
    set am14 := MflConj39SmallRhoV2Cert.ballOfInterval 1 1 119 100
    set dfADu := Ball48.mul u3
      (Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) am14)
                  (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) A))
    set dfavgDu := Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) u2)
                              (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) u7)
    set drhsDu := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt (-2)) (Ball48.sub one u4)) u3) b2
    set dGDu := Ball48.sub
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2) fA) dfADu)
                  (Ball48.mul (Ball48.mul (Ball48.ofInt 2) favg) dfavgDu))
      drhsDu
    set dfADb := Ball48.mul (Ball48.mul (Ball48.ofInt (-2)) b4) (Ball48.sq A)
    set dfavgDb := Ball48.mul (Ball48.mul (Ball48.ofInt (-1)) b4) (Ball48.add one u8)
    set drhsDb := Ball48.mul (Ball48.mul half (Ball48.sq (Ball48.sub one u4))) bb
    set dGDb := Ball48.sub
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2) fA) dfADb)
                  (Ball48.mul (Ball48.mul (Ball48.ofInt 2) favg) dfavgDb))
      drhsDb
    have hdGDu12 := (Ball48.ok_of_sub hdGDuOk).1
    have hdrhsDuOk := (Ball48.ok_of_sub hdGDuOk).2
    have hdGDu1 := (Ball48.ok_of_sub hdGDu12).1
    have hdGDu2 := (Ball48.ok_of_sub hdGDu12).2
    have hfAOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hdGDu1).1).2
    have hdfADuOk := (Ball48.ok_of_mul hdGDu1).2
    have hfavgOk := (Ball48.ok_of_mul (Ball48.ok_of_mul hdGDu2).1).2
    have hdfavgDuOk := (Ball48.ok_of_mul hdGDu2).2
    have hu3Ok := (Ball48.ok_of_mul hdfADuOk).1
    have hu2Ok := (Ball48.ok_of_mul hu3Ok).1
    have hu7Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hdfavgDuOk).2).2
    have hu4Ok := (Ball48.ok_of_mul hu7Ok).1
    have hb5Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_sub (Ball48.ok_of_mul hdfADuOk).2).2).1).2
    have hb4Ok := (Ball48.ok_of_mul hb5Ok).1
    have hb2Ok := Ball48.ok_of_sq hb4Ok
    have hAOk := (Ball48.ok_of_mul (Ball48.ok_of_sub (Ball48.ok_of_mul hdfADuOk).2).2).2
    have h1u4Ok := (Ball48.ok_of_mul hAOk).1
    have hfAt1Ok := (Ball48.ok_of_sub hfAOk).1
    have hfAt2Ok := (Ball48.ok_of_sub hfAOk).2
    have hA34Ok := (Ball48.ok_of_mul hfAt1Ok).2
    have hA12Ok := (Ball48.ok_of_mul hA34Ok).1
    have hA14Ok := Ball48.ok_of_sq hA12Ok
    have hA12sOk := Ball48.ok_of_sqrt hA14Ok
    have hASqOk := (Ball48.ok_of_mul hfAt2Ok).2
    have hfavgt1Ok := (Ball48.ok_of_sub hfavgOk).1
    have hfavgt2Ok := (Ball48.ok_of_sub hfavgOk).2
    have h1u3Ok := (Ball48.ok_of_mul hfavgt1Ok).2
    have h1u8Ok := (Ball48.ok_of_mul hfavgt2Ok).2
    have hu8Ok := (Ball48.ok_of_add h1u8Ok).2
    have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_add h1u4Ok).1
    have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hAOk).2).2
    have cu2 : u2.contains (uc ^ 2) := by simpa [pow_two] using Ball48.sq_sound huc_cont hu2Ok
    have cu3 : u3.contains (uc ^ 3) := by
      simpa [show uc ^ 2 * uc = uc ^ 3 by ring] using Ball48.mul_sound cu2 huc_cont hu3Ok
    have cu4 : u4.contains (uc ^ 4) := by
      simpa [show uc ^ 2 * uc ^ 2 = uc ^ 4 by ring] using Ball48.sq_sound cu2 hu4Ok
    have cu7 : u7.contains (uc ^ 7) := by
      simpa [show uc ^ 4 * uc ^ 3 = uc ^ 7 by ring] using Ball48.mul_sound cu4 cu3 hu7Ok
    have cu8 : u8.contains (uc ^ 8) := by
      simpa [show uc ^ 4 * uc ^ 4 = uc ^ 8 by ring] using Ball48.sq_sound cu4 hu8Ok
    have cb2 : b2.contains (bc ^ 2) := by simpa [pow_two] using Ball48.sq_sound hbc_cont hb2Ok
    have cb4 : b4.contains (bc ^ 4) := by
      simpa [show bc ^ 2 * bc ^ 2 = bc ^ 4 by ring] using Ball48.sq_sound cb2 hb4Ok
    have cb5 : b5.contains (bc ^ 5) := by
      simpa [show bc ^ 4 * bc = bc ^ 5 by ring] using Ball48.mul_sound cb4 hbc_cont hb5Ok
    have cA : A.contains (A1_fn uc) := by
      have h := Ball48.mul_sound (Ball48.add_sound cOne cu4 h1u4Ok) cHalf hAOk
      simpa [A1_fn, div_eq_mul_inv] using h
    have hs1 := Ball48.sqrt_sound cA hA12sOk
    have hs2 := Ball48.sqrt_sound hs1.2 hA14Ok
    set a14 := Real.sqrt (Real.sqrt (A1_fn uc))
    have cA12 : (Ball48.sq A14).contains (a14 ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound hs2.2 hA12Ok
    have cA34 : A34.contains ((A1_fn uc) ^ ((3 : ℝ) / 4)) := by
      have h := Ball48.mul_sound cA12 hs2.2 hA34Ok
      rw [show a14 ^ 2 * a14 = a14 ^ 3 by ring, rpow_34_eq hs1.1] at h
      exact h
    have cASq : (Ball48.sq A).contains ((A1_fn uc) ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound cA hASqOk
    have cfA : fA.contains (fA1_fn uc bc) := by
      have c75 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul hfAt1Ok).1).2
      have c25 := (Ball48.ofRat_sound 2 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfAt2Ok).1).1).2
      have t1 := Ball48.mul_sound c75 cA34 hfAt1Ok
      have t2 := Ball48.mul_sound (Ball48.mul_sound c25 cb5 (Ball48.ok_of_mul hfAt2Ok).1) cASq hfAt2Ok
      convert Ball48.sub_sound t1 t2 hfAOk using 1
      unfold fA1_fn; norm_num
    have cfavg : favg.contains (fAvg1_fn uc bc) := by
      have c710 := (Ball48.ofRat_sound 7 10 (Ball48.ok_of_mul hfavgt1Ok).1).2
      have c15 := (Ball48.ofRat_sound 1 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfavgt2Ok).1).1).2
      have t1 := Ball48.mul_sound c710 (Ball48.add_sound cOne cu3 h1u3Ok) hfavgt1Ok
      have t2 := Ball48.mul_sound (Ball48.mul_sound c15 cb5 (Ball48.ok_of_mul hfavgt2Ok).1)
        (Ball48.add_sound cOne cu8 h1u8Ok) hfavgt2Ok
      convert Ball48.sub_sound t1 t2 hfavgOk using 1
      unfold fAvg1_fn; norm_num
    have cam14 : am14.contains ((A1_fn uc) ^ (-(1 : ℝ) / 4)) := by
      have hAm := A1_fn_rpow_m14_bounds huc0 huc1
      norm_num at hAm
      have hokAm : am14.ok = true := by decide
      exact smallRho_ballOfInterval_sound hokAm (by norm_num; exact hAm.1) (by norm_num; exact hAm.2)
    have cdfADu : dfADu.contains (dfA1Du_fn uc bc) := by
      have hsub := (Ball48.ok_of_mul hdfADuOk).2
      have ht1 := (Ball48.ok_of_sub hsub).1
      have ht2 := (Ball48.ok_of_sub hsub).2
      have c2110 := (Ball48.ofRat_sound 21 10 (Ball48.ok_of_mul ht1).1).2
      have c85 := (Ball48.ofRat_sound 8 5 (Ball48.ok_of_mul (Ball48.ok_of_mul ht2).1).1).2
      have m1 := Ball48.mul_sound c2110 cam14 ht1
      have m2 := Ball48.mul_sound (Ball48.mul_sound c85 cb5 (Ball48.ok_of_mul ht2).1) cA ht2
      convert Ball48.mul_sound cu3 (Ball48.sub_sound m1 m2 hsub) hdfADuOk using 1
      unfold dfA1Du_fn; norm_num
    have cdfAvgDu : dfavgDu.contains (dfAvg1Du_fn uc bc) := by
      have ht1 := (Ball48.ok_of_sub hdfavgDuOk).1
      have ht2 := (Ball48.ok_of_sub hdfavgDuOk).2
      have c2110 := (Ball48.ofRat_sound 21 10 (Ball48.ok_of_mul ht1).1).2
      have c85 := (Ball48.ofRat_sound 8 5 (Ball48.ok_of_mul (Ball48.ok_of_mul ht2).1).1).2
      have m1 := Ball48.mul_sound c2110 cu2 ht1
      have m2 := Ball48.mul_sound (Ball48.mul_sound c85 cb5 (Ball48.ok_of_mul ht2).1) cu7 ht2
      convert Ball48.sub_sound m1 m2 hdfavgDuOk using 1
      unfold dfAvg1Du_fn; norm_num
    have cdrhsDu : drhsDu.contains (drhs1Du_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdrhsDuOk).1
      have hm2 := (Ball48.ok_of_mul hm1).1
      have h1mu4 := (Ball48.ok_of_mul hm2).2
      have cm2 := Ball48.ofInt_sound (-2) (Ball48.ok_of_mul hm2).1
      have c1mu4 := Ball48.sub_sound cOne cu4 h1mu4
      have h := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound cm2 c1mu4 hm2) cu3 hm1) cb2 hdrhsDuOk
      convert h using 1
      unfold drhs1Du_fn; norm_num
    have cdGDu : dGDu.contains (dG1Du_fn uc bc) := by
      have c2a := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul hdGDu1).1).1
      have c2b := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul hdGDu2).1).1
      have t1 := Ball48.mul_sound (Ball48.mul_sound c2a cfA (Ball48.ok_of_mul hdGDu1).1) cdfADu hdGDu1
      have t2 := Ball48.mul_sound (Ball48.mul_sound c2b cfavg (Ball48.ok_of_mul hdGDu2).1) cdfAvgDu hdGDu2
      convert Ball48.sub_sound (Ball48.sub_sound t1 t2 hdGDu12) cdrhsDu hdGDuOk using 1
      unfold dG1Du_fn; norm_num
    have hdGDb12 := (Ball48.ok_of_sub hdGDbOk).1
    have hdrhsDbOk := (Ball48.ok_of_sub hdGDbOk).2
    have hdGDb1 := (Ball48.ok_of_sub hdGDb12).1
    have hdGDb2 := (Ball48.ok_of_sub hdGDb12).2
    have hdfADbOk := (Ball48.ok_of_mul hdGDb1).2
    have hdfAvgDbOk := (Ball48.ok_of_mul hdGDb2).2
    have cdfADb : dfADb.contains (dfA1Db_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdfADbOk).1
      have cm2 := Ball48.ofInt_sound (-2) (Ball48.ok_of_mul hm1).1
      convert Ball48.mul_sound (Ball48.mul_sound cm2 cb4 hm1) cASq hdfADbOk using 1
      unfold dfA1Db_fn; norm_num
    have cdfAvgDb : dfavgDb.contains (dfAvg1Db_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdfAvgDbOk).1
      have cm1 := Ball48.ofInt_sound (-1) (Ball48.ok_of_mul hm1).1
      convert Ball48.mul_sound (Ball48.mul_sound cm1 cb4 hm1)
        (Ball48.add_sound cOne cu8 h1u8Ok) hdfAvgDbOk using 1
      unfold dfAvg1Db_fn; norm_num
    have cdrhsDb : drhsDb.contains (drhs1Db_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdrhsDbOk).1
      have hsq1mu4 := (Ball48.ok_of_mul hm1).2
      have h1mu4 := Ball48.ok_of_sq hsq1mu4
      have c1mu4sq := Ball48.sq_sound (Ball48.sub_sound cOne cu4 h1mu4) hsq1mu4
      rw [← pow_two] at c1mu4sq
      convert Ball48.mul_sound (Ball48.mul_sound cHalf c1mu4sq hm1) hbc_cont hdrhsDbOk using 1
      unfold drhs1Db_fn; norm_num
    have cdGDb : dGDb.contains (dG1Db_fn uc bc) := by
      have c2a := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul hdGDb1).1).1
      have c2b := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul hdGDb2).1).1
      have t1 := Ball48.mul_sound (Ball48.mul_sound c2a cfA (Ball48.ok_of_mul hdGDb1).1) cdfADb hdGDb1
      have t2 := Ball48.mul_sound (Ball48.mul_sound c2b cfavg (Ball48.ok_of_mul hdGDb2).1) cdfAvgDb hdGDb2
      convert Ball48.sub_sound (Ball48.sub_sound t1 t2 hdGDb12) cdrhsDb hdGDbOk using 1
      unfold dG1Db_fn; norm_num
    have hpb := unit_box_bounds_G1_partials huc0 huc1 hbc0 hbc1
    have cabsU := smallRho_ballAbs_sound cdGDu (Or.inr (abs_ok_rad_guard hpb.1)) hdGDuAbsOk
    have cabsB := smallRho_ballAbs_sound cdGDb (Or.inr (abs_ok_rad_guard hpb.2)) hdGDbAbsOk
    have cdu := ballNonnegRad_sound bu.rad
    have cdb := ballNonnegRad_sound bb.rad
    have cerr := Ball48.add_sound
      (Ball48.mul_sound cabsU cdu hduTermOk)
      (Ball48.mul_sound cabsB cdb hdbTermOk)
      herrOk
    have hpos := Ball48.isPos_sound hpred (Ball48.sub_sound hvalC cerr herrSubOk)
    have hdistU : |u - u₀| ≤ (bu.rad : ℝ) / (S48 : ℝ) := by
      simpa [u₀, Ball48.radVal] using ballCenter_dist hu
    have hdistB : |b - b₀| ≤ (bb.rad : ℝ) / (S48 : ℝ) := by
      simpa [b₀, Ball48.radVal] using ballCenter_dist hb
    have herr_ge : |dG1Du_fn uc bc * (u - u₀) + dG1Db_fn uc bc * (b - b₀)| ≤
        |dG1Du_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dG1Db_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      have h1 := abs_add_le (dG1Du_fn uc bc * (u - u₀)) (dG1Db_fn uc bc * (b - b₀))
      rw [abs_mul, abs_mul] at h1
      have hmulU := mul_le_mul_of_nonneg_left hdistU (abs_nonneg (dG1Du_fn uc bc))
      have hmulB := mul_le_mul_of_nonneg_left hdistB (abs_nonneg (dG1Db_fn uc bc))
      linarith only [h1, hmulU, hmulB]
    have hdiff_le : |G1_fn u b - G1_fn u₀ b₀| ≤
        |dG1Du_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dG1Db_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      rw [← hslope]
      exact herr_ge
    linarith [(abs_le.mp hdiff_le).1]
  · simp [hvalPos] at hpred

theorem subcase_a_mvt :
    ∀ u b : ℝ, 0 ≤ u → u ≤ 3 / 4 → 0 ≤ b → b ≤ 1 → 0 < G1_fn u b := by
  have h := verifySplitTree2D_sound_unit_box MflSmallRhoV2F1Cert.predF1aMvt
    (fun u b => 0 ≤ u → u ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < G1_fn u b)
    (fun _ _ hp _ _ _ _ hu0 hu1 hb0 hb1 u b hu hb hru0 hru1 hrb0 hrb1 =>
      predF1aMvt_leaf_sound hp hu0 hu1 hb0 hb1 hu hb hru0 hru1 hrb0 hrb1)
    0 1 3 4 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
    MflSmallRhoV2F1Cert.treeF1aMvt MflSmallRhoV2F1Cert.cert_f1_subcase_a_mvt
  intro u b hu0 hu34 hb0 hb1
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat, div_one] at h
  exact h u b hu0 hu34 hb0 hb1 hu0 (by linarith) hb0 hb1

/-! ## Subcase A Jensen (`cert_f1_subcase_a_jensen` on `[3/4, 1] × [0, 1]`) -/

noncomputable def nf1ppA54_fn (u b : ℝ) : ℝ :=
  (21 / 80 : ℝ) + (4 / 5 : ℝ) * b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4)

noncomputable def J1_fn (u b : ℝ) : ℝ :=
  nf1ppA54_fn u b * (fA1_fn u b + fAvg1_fn u b) - 2 * (A1_fn u) ^ ((5 : ℝ) / 4) * b ^ 2

noncomputable def dnf1Du_fn (u b : ℝ) : ℝ :=
  2 * u ^ 3 * b ^ 5 * (A1_fn u) ^ ((1 : ℝ) / 4)

noncomputable def dJ1Du_fn (u b : ℝ) : ℝ :=
  dnf1Du_fn u b * (fA1_fn u b + fAvg1_fn u b) +
  nf1ppA54_fn u b * (dfA1Du_fn u b + dfAvg1Du_fn u b) -
  5 * u ^ 3 * (A1_fn u) ^ ((1 : ℝ) / 4) * b ^ 2

noncomputable def dnf1Db_fn (u b : ℝ) : ℝ :=
  4 * b ^ 4 * (A1_fn u) ^ ((5 : ℝ) / 4)

noncomputable def dJ1Db_fn (u b : ℝ) : ℝ :=
  dnf1Db_fn u b * (fA1_fn u b + fAvg1_fn u b) +
  nf1ppA54_fn u b * (dfA1Db_fn u b + dfAvg1Db_fn u b) -
  4 * (A1_fn u) ^ ((5 : ℝ) / 4) * b

lemma hasDerivAt_line_J1 (u₀ b₀ du db t : ℝ) :
    let u := u₀ + t * du
    let b := b₀ + t * db
    HasDerivAt (fun s => J1_fn (u₀ + s * du) (b₀ + s * db))
      (dJ1Du_fn u b * du + dJ1Db_fn u b * db) t := by
  intro u b
  have hu : HasDerivAt (fun s => u₀ + s * du) du t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t u₀).add ((hasDerivAt_id t).mul_const du)) (by ring)
  have hb : HasDerivAt (fun s => b₀ + s * db) db t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t b₀).add ((hasDerivAt_id t).mul_const db)) (by ring)
  have hu_eq : u₀ + t * du = u := rfl
  have hb_eq : b₀ + t * db = b := rfl
  have hA : HasDerivAt (fun s => A1_fn (u₀ + s * du)) (2 * u ^ 3 * du) t := by
    have h := (hasDerivAt_A1_fn u).comp t hu
    simpa only [Function.comp_def] using h
  have hApos : 0 < A1_fn u := A1_fn_pos u
  have hA34 : HasDerivAt (fun s => (A1_fn (u₀ + s * du)) ^ ((3 : ℝ) / 4))
      (((3 : ℝ) / 4) * (A1_fn u) ^ (-(1 : ℝ) / 4) * (2 * u ^ 3 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by norm_num; ring)
  have hA54 : HasDerivAt (fun s => (A1_fn (u₀ + s * du)) ^ ((5 : ℝ) / 4))
      (((5 : ℝ) / 4) * (A1_fn u) ^ ((1 : ℝ) / 4) * (2 * u ^ 3 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by norm_num; ring)
  have hA2 : HasDerivAt (fun s => (A1_fn (u₀ + s * du)) ^ 2) (2 * A1_fn u * (2 * u ^ 3 * du)) t :=
    hasDerivAt_eq_deriv (hA.fun_pow 2) (by rw [hu_eq]; norm_num)
  have hb2 : HasDerivAt (fun s => (b₀ + s * db) ^ 2) (2 * b * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 2) (by rw [hb_eq]; norm_num)
  have hb5 : HasDerivAt (fun s => (b₀ + s * db) ^ 5) (5 * b ^ 4 * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 5) (by rw [hb_eq]; norm_num)
  have hfA : HasDerivAt (fun s => fA1_fn (u₀ + s * du) (b₀ + s * db))
      (dfA1Du_fn u b * du + dfA1Db_fn u b * db) t := by
    unfold fA1_fn dfA1Du_fn dfA1Db_fn
    have t1 := hA34.const_mul (7 / 5 : ℝ)
    have t2 := (hb5.const_mul (2 / 5 : ℝ)).mul hA2
    exact hasDerivAt_eq_deriv (t1.sub t2) (by rw [hu_eq, hb_eq]; ring)
  have hu3 : HasDerivAt (fun s => (u₀ + s * du) ^ 3) (3 * u ^ 2 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 3) (by rw [hu_eq]; norm_num)
  have hu8 : HasDerivAt (fun s => (u₀ + s * du) ^ 8) (8 * u ^ 7 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 8) (by rw [hu_eq]; norm_num)
  have hfAvg : HasDerivAt (fun s => fAvg1_fn (u₀ + s * du) (b₀ + s * db))
      (dfAvg1Du_fn u b * du + dfAvg1Db_fn u b * db) t := by
    unfold fAvg1_fn dfAvg1Du_fn dfAvg1Db_fn
    have t1 := ((hasDerivAt_const t (1 : ℝ)).add hu3).const_mul (7 / 10 : ℝ)
    have t2 := (hb5.const_mul (1 / 5 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).add hu8)
    exact hasDerivAt_eq_deriv (t1.sub t2)
      (by simp only [Pi.add_apply]; rw [hu_eq, hb_eq]; ring)
  have hnf : HasDerivAt (fun s => nf1ppA54_fn (u₀ + s * du) (b₀ + s * db))
      (dnf1Du_fn u b * du + dnf1Db_fn u b * db) t := by
    unfold nf1ppA54_fn dnf1Du_fn dnf1Db_fn
    have t1 := hasDerivAt_const t (21 / 80 : ℝ)
    have t2 := (hb5.const_mul (4 / 5 : ℝ)).mul hA54
    exact hasDerivAt_eq_deriv (t1.add t2) (by rw [hu_eq, hb_eq]; ring)
  have hterm1 := hnf.mul (hfA.add hfAvg)
  have hterm2 := (hA54.const_mul 2).mul hb2
  unfold J1_fn dJ1Du_fn dJ1Db_fn
  exact hasDerivAt_eq_deriv (hterm1.sub hterm2)
    (by simp only [Pi.add_apply]; rw [hu_eq, hb_eq]; ring)

private lemma unit_box_bounds_J1_partials {u b : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |dJ1Du_fn u b| ≤ 10000 ∧ |dJ1Db_fn u b| ≤ 10000 := by
  have hA0 : 0 ≤ A1_fn u := (A1_fn_pos u).le
  have hA1 : A1_fn u ≤ 1 := A1_fn_le_one hu0 hu1
  have hA14_0 : 0 ≤ (A1_fn u) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hA0 _
  have hA14_1 : (A1_fn u) ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hA0 hA1 (by norm_num)
  have hA34_0 : 0 ≤ (A1_fn u) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hA0 _
  have hA34_1 : (A1_fn u) ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hA0 hA1 (by norm_num)
  have hA54_0 : 0 ≤ (A1_fn u) ^ ((5 : ℝ) / 4) := Real.rpow_nonneg hA0 _
  have hA54_1 : (A1_fn u) ^ ((5 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hA0 hA1 (by norm_num)
  have hAm14 := A1_fn_rpow_m14_bounds hu0 hu1
  have hu2_1 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu3_1 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu7_1 : u ^ 7 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu8_1 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  have hb4_1 : b ^ 4 ≤ 1 := pow_le_one₀ hb0 hb1
  have hb5_1 : b ^ 5 ≤ 1 := pow_le_one₀ hb0 hb1
  have hfA : |fA1_fn u b| ≤ 5 := by
    unfold fA1_fn; rw [abs_le]
    have h2 : (A1_fn u) ^ 2 ≤ 1 := pow_le_one₀ hA0 hA1
    have hp0 : 0 ≤ b ^ 5 * (A1_fn u) ^ 2 := by positivity
    have hp : b ^ 5 * (A1_fn u) ^ 2 ≤ 1 := my_mul_le_one hb5_1 (by positivity) h2
    constructor <;> linarith only [hA34_0, hA34_1, hp0, hp]
  have hfavg : |fAvg1_fn u b| ≤ 5 := by
    unfold fAvg1_fn; rw [abs_le]
    have hu3_0 : 0 ≤ u ^ 3 := by positivity
    have h1u8_0 : 0 ≤ 1 + u ^ 8 := by positivity
    have h1u8_2 : 1 + u ^ 8 ≤ 2 := by linarith only [hu8_1]
    have hp0 : 0 ≤ b ^ 5 * (1 + u ^ 8) := by positivity
    have hp : b ^ 5 * (1 + u ^ 8) ≤ 2 := by nlinarith only [hb5_1, h1u8_2, h1u8_0, pow_nonneg hb0 5]
    constructor <;> linarith only [hu3_0, hu3_1, hp0, hp]
  have hnf : |nf1ppA54_fn u b| ≤ 5 := by
    unfold nf1ppA54_fn; rw [abs_le]
    have hp0 : 0 ≤ b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4) := by positivity
    have hp : b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4) ≤ 1 := my_mul_le_one hb5_1 hA54_0 hA54_1
    constructor <;> linarith only [hp0, hp]
  have hdnfDu : |dnf1Du_fn u b| ≤ 5 := by
    unfold dnf1Du_fn; rw [abs_le]
    have hp1 : u ^ 3 * b ^ 5 ≤ 1 := my_mul_le_one hu3_1 (by positivity) hb5_1
    have hp0 : 0 ≤ u ^ 3 * b ^ 5 * (A1_fn u) ^ ((1 : ℝ) / 4) := by positivity
    have hp2 : u ^ 3 * b ^ 5 * (A1_fn u) ^ ((1 : ℝ) / 4) ≤ 1 := my_mul_le_one hp1 hA14_0 hA14_1
    constructor <;> linarith only [hp0, hp2]
  have hdnfDb : |dnf1Db_fn u b| ≤ 5 := by
    unfold dnf1Db_fn; rw [abs_le]
    have hp0 : 0 ≤ b ^ 4 * (A1_fn u) ^ ((5 : ℝ) / 4) := by positivity
    have hp : b ^ 4 * (A1_fn u) ^ ((5 : ℝ) / 4) ≤ 1 := my_mul_le_one hb4_1 hA54_0 hA54_1
    constructor <;> linarith only [hp0, hp]
  have hdfADu : |dfA1Du_fn u b| ≤ 20 := by
    unfold dfA1Du_fn
    have hp0 : 0 ≤ b ^ 5 * A1_fn u := by positivity
    have hp : b ^ 5 * A1_fn u ≤ 1 := my_mul_le_one hb5_1 hA0 hA1
    have hz : |(21 / 10 : ℝ) * (A1_fn u) ^ (-(1 : ℝ) / 4) - (8 / 5 : ℝ) * b ^ 5 * A1_fn u| ≤ 5 := by
      rw [abs_le]
      constructor <;> linarith only [hAm14.1, hAm14.2, hp0, hp]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 3)]
    calc u ^ 3 * |(21 / 10 : ℝ) * (A1_fn u) ^ (-(1 : ℝ) / 4) - (8 / 5 : ℝ) * b ^ 5 * A1_fn u|
        ≤ 1 * 5 := mul_le_mul hu3_1 hz (abs_nonneg _) (by norm_num)
      _ ≤ 20 := by norm_num
  have hdfAvgDu : |dfAvg1Du_fn u b| ≤ 20 := by
    unfold dfAvg1Du_fn; rw [abs_le]
    have hu2_0 : 0 ≤ u ^ 2 := by positivity
    have hp0 : 0 ≤ b ^ 5 * u ^ 7 := by positivity
    have hp : b ^ 5 * u ^ 7 ≤ 1 := my_mul_le_one hb5_1 (by positivity) hu7_1
    constructor <;> linarith only [hu2_0, hu2_1, hp0, hp]
  have hdfADb : |dfA1Db_fn u b| ≤ 20 := by
    unfold dfA1Db_fn; rw [abs_le]
    have h2 : (A1_fn u) ^ 2 ≤ 1 := pow_le_one₀ hA0 hA1
    have hp0 : 0 ≤ b ^ 4 * (A1_fn u) ^ 2 := by positivity
    have hp : b ^ 4 * (A1_fn u) ^ 2 ≤ 1 := my_mul_le_one hb4_1 (by positivity) h2
    constructor <;> linarith only [hp0, hp]
  have hdfAvgDb : |dfAvg1Db_fn u b| ≤ 20 := by
    unfold dfAvg1Db_fn; rw [abs_le]
    have h1u8_0 : 0 ≤ 1 + u ^ 8 := by positivity
    have h1u8_2 : 1 + u ^ 8 ≤ 2 := by linarith only [hu8_1]
    have hp0 : 0 ≤ b ^ 4 * (1 + u ^ 8) := by positivity
    have hp : b ^ 4 * (1 + u ^ 8) ≤ 2 := by nlinarith only [hb4_1, h1u8_2, h1u8_0, pow_nonneg hb0 4]
    constructor <;> linarith only [hp0, hp]
  have hremU : 0 ≤ u ^ 3 * (A1_fn u) ^ ((1 : ℝ) / 4) * b ^ 2 ∧
      u ^ 3 * (A1_fn u) ^ ((1 : ℝ) / 4) * b ^ 2 ≤ 1 := by
    have hp1 : u ^ 3 * (A1_fn u) ^ ((1 : ℝ) / 4) ≤ 1 := my_mul_le_one hu3_1 hA14_0 hA14_1
    have hb2_1 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
    exact ⟨by positivity, my_mul_le_one hp1 (sq_nonneg b) hb2_1⟩
  have hremB : 0 ≤ (A1_fn u) ^ ((5 : ℝ) / 4) * b ∧ (A1_fn u) ^ ((5 : ℝ) / 4) * b ≤ 1 :=
    ⟨by positivity, my_mul_le_one hA54_1 hb0 hb1⟩
  refine ⟨?_, ?_⟩
  · unfold dJ1Du_fn
    have ht1 : |dnf1Du_fn u b * (fA1_fn u b + fAvg1_fn u b)| ≤ 5 * 10 := by
      rw [abs_mul]
      have hsum : |fA1_fn u b + fAvg1_fn u b| ≤ 10 := (abs_add_le _ _).trans (by linarith only [hfA, hfavg])
      exact mul_le_mul hdnfDu hsum (abs_nonneg _) (by norm_num)
    have ht2 : |nf1ppA54_fn u b * (dfA1Du_fn u b + dfAvg1Du_fn u b)| ≤ 5 * 40 := by
      rw [abs_mul]
      have hsum : |dfA1Du_fn u b + dfAvg1Du_fn u b| ≤ 40 := (abs_add_le _ _).trans (by linarith only [hdfADu, hdfAvgDu])
      exact mul_le_mul hnf hsum (abs_nonneg _) (by norm_num)
    have ht3 : |5 * u ^ 3 * (A1_fn u) ^ ((1 : ℝ) / 4) * b ^ 2| ≤ 5 := by
      rw [abs_le]
      constructor <;> linarith only [hremU.1, hremU.2]
    have h12 : |dnf1Du_fn u b * (fA1_fn u b + fAvg1_fn u b) +
        nf1ppA54_fn u b * (dfA1Du_fn u b + dfAvg1Du_fn u b)| ≤ 250 :=
      (abs_add_le _ _).trans (by linarith only [ht1, ht2])
    exact (abs_sub _ _).trans (by linarith only [h12, ht3])
  · unfold dJ1Db_fn
    have ht1 : |dnf1Db_fn u b * (fA1_fn u b + fAvg1_fn u b)| ≤ 5 * 10 := by
      rw [abs_mul]
      have hsum : |fA1_fn u b + fAvg1_fn u b| ≤ 10 := (abs_add_le _ _).trans (by linarith only [hfA, hfavg])
      exact mul_le_mul hdnfDb hsum (abs_nonneg _) (by norm_num)
    have ht2 : |nf1ppA54_fn u b * (dfA1Db_fn u b + dfAvg1Db_fn u b)| ≤ 5 * 40 := by
      rw [abs_mul]
      have hsum : |dfA1Db_fn u b + dfAvg1Db_fn u b| ≤ 40 := (abs_add_le _ _).trans (by linarith only [hdfADb, hdfAvgDb])
      exact mul_le_mul hnf hsum (abs_nonneg _) (by norm_num)
    have ht3 : |4 * (A1_fn u) ^ ((5 : ℝ) / 4) * b| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith only [hremB.1, hremB.2]
    have h12 : |dnf1Db_fn u b * (fA1_fn u b + fAvg1_fn u b) +
        nf1ppA54_fn u b * (dfA1Db_fn u b + dfAvg1Db_fn u b)| ≤ 250 :=
      (abs_add_le _ _).trans (by linarith only [ht1, ht2])
    exact (abs_sub _ _).trans (by linarith only [h12, ht3])

private lemma evalJF1a_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hok : (MflSmallRhoV2F1Cert.evalJF1a bu bb).ok = true) :
    (MflSmallRhoV2F1Cert.evalJF1a bu bb).contains (J1_fn u b) := by
  unfold MflSmallRhoV2F1Cert.evalJF1a at hok ⊢
  dsimp only at hok ⊢
  set one := Ball48.ofInt 1
  set half := Ball48.ofRat 1 2
  set u2 := Ball48.sq bu
  set u3 := Ball48.mul u2 bu
  set u4 := Ball48.sq u2
  set u8 := Ball48.sq u4
  set b2 := Ball48.sq bb
  set b4 := Ball48.sq b2
  set b5 := Ball48.mul b4 bb
  set A := Ball48.mul (Ball48.add one u4) half
  set A14 := Ball48.sqrt (Ball48.sqrt A)
  set A34 := Ball48.mul (Ball48.sq A14) A14
  set A54 := Ball48.mul A A14
  set fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                       (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
  set favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
  set sSc := Ball48.add fA favg
  set nf1ppA54 := Ball48.add (Ball48.ofRat 21 80) (Ball48.mul (Ball48.mul (Ball48.ofRat 4 5) b5) A54)
  have ht1Ok := (Ball48.ok_of_sub hok).1
  have ht2Ok := (Ball48.ok_of_sub hok).2
  have hnfOk := (Ball48.ok_of_mul ht1Ok).1
  have hsScOk := (Ball48.ok_of_mul ht1Ok).2
  have hfAOk := (Ball48.ok_of_add hsScOk).1
  have hfavgOk := (Ball48.ok_of_add hsScOk).2
  have hfAt1Ok := (Ball48.ok_of_sub hfAOk).1
  have hfAt2Ok := (Ball48.ok_of_sub hfAOk).2
  have hA34Ok := (Ball48.ok_of_mul hfAt1Ok).2
  have hA12Ok := (Ball48.ok_of_mul hA34Ok).1
  have hA14Ok := Ball48.ok_of_sq hA12Ok
  have hA12sOk := Ball48.ok_of_sqrt hA14Ok
  have hA54Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hnfOk).2).2
  have hAOk := (Ball48.ok_of_mul hA54Ok).1
  have h1u4Ok := (Ball48.ok_of_mul hAOk).1
  have hu4Ok := (Ball48.ok_of_add h1u4Ok).2
  have hu2Ok := Ball48.ok_of_sq hu4Ok
  have hfavgt1Ok := (Ball48.ok_of_sub hfavgOk).1
  have hfavgt2Ok := (Ball48.ok_of_sub hfavgOk).2
  have h1u3Ok := (Ball48.ok_of_mul hfavgt1Ok).2
  have hu3Ok := (Ball48.ok_of_add h1u3Ok).2
  have h1u8Ok := (Ball48.ok_of_mul hfavgt2Ok).2
  have hu8Ok := (Ball48.ok_of_add h1u8Ok).2
  have hb5Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hfAt2Ok).1).2
  have hb4Ok := (Ball48.ok_of_mul hb5Ok).1
  have hb2Ok := Ball48.ok_of_sq hb4Ok
  have hASqOk := (Ball48.ok_of_mul hfAt2Ok).2
  have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_add h1u4Ok).1
  have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hAOk).2).2
  have cu2 : u2.contains (u ^ 2) := by simpa [pow_two] using Ball48.sq_sound hu hu2Ok
  have cu3 : u3.contains (u ^ 3) := by
    simpa [show u ^ 2 * u = u ^ 3 by ring] using Ball48.mul_sound cu2 hu hu3Ok
  have cu4 : u4.contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound cu2 hu4Ok
  have cu8 : u8.contains (u ^ 8) := by
    simpa [show u ^ 4 * u ^ 4 = u ^ 8 by ring] using Ball48.sq_sound cu4 hu8Ok
  have cb2 : b2.contains (b ^ 2) := by simpa [pow_two] using Ball48.sq_sound hb hb2Ok
  have cb4 : b4.contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound cb2 hb4Ok
  have cb5 : b5.contains (b ^ 5) := by
    simpa [show b ^ 4 * b = b ^ 5 by ring] using Ball48.mul_sound cb4 hb hb5Ok
  have cA : A.contains (A1_fn u) := by
    have h := Ball48.mul_sound (Ball48.add_sound cOne cu4 h1u4Ok) cHalf hAOk
    simpa [A1_fn, div_eq_mul_inv] using h
  have hs1 := Ball48.sqrt_sound cA hA12sOk
  have hs2 := Ball48.sqrt_sound hs1.2 hA14Ok
  set a14 := Real.sqrt (Real.sqrt (A1_fn u))
  have cA12 : (Ball48.sq A14).contains (a14 ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hs2.2 hA12Ok
  have cA34 : A34.contains ((A1_fn u) ^ ((3 : ℝ) / 4)) := by
    have h := Ball48.mul_sound cA12 hs2.2 hA34Ok
    rw [show a14 ^ 2 * a14 = a14 ^ 3 by ring, rpow_34_eq hs1.1] at h
    exact h
  have cA54 : A54.contains ((A1_fn u) ^ ((5 : ℝ) / 4)) := by
    have h := Ball48.mul_sound cA hs2.2 hA54Ok
    rw [rpow_54_eq hs1.1] at h
    exact h
  have cASq : (Ball48.sq A).contains ((A1_fn u) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cA hASqOk
  have cfA : fA.contains (fA1_fn u b) := by
    have c75 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul hfAt1Ok).1).2
    have c25 := (Ball48.ofRat_sound 2 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfAt2Ok).1).1).2
    have t1 := Ball48.mul_sound c75 cA34 hfAt1Ok
    have t2 := Ball48.mul_sound (Ball48.mul_sound c25 cb5 (Ball48.ok_of_mul hfAt2Ok).1) cASq hfAt2Ok
    convert Ball48.sub_sound t1 t2 hfAOk using 1
    unfold fA1_fn; norm_num
  have cfavg : favg.contains (fAvg1_fn u b) := by
    have c710 := (Ball48.ofRat_sound 7 10 (Ball48.ok_of_mul hfavgt1Ok).1).2
    have c15 := (Ball48.ofRat_sound 1 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfavgt2Ok).1).1).2
    have t1 := Ball48.mul_sound c710 (Ball48.add_sound cOne cu3 h1u3Ok) hfavgt1Ok
    have t2 := Ball48.mul_sound (Ball48.mul_sound c15 cb5 (Ball48.ok_of_mul hfavgt2Ok).1)
      (Ball48.add_sound cOne cu8 h1u8Ok) hfavgt2Ok
    convert Ball48.sub_sound t1 t2 hfavgOk using 1
    unfold fAvg1_fn; norm_num
  have cnf : nf1ppA54.contains (nf1ppA54_fn u b) := by
    have hadd2 := (Ball48.ok_of_add hnfOk).2
    have c2180 := (Ball48.ofRat_sound 21 80 (Ball48.ok_of_add hnfOk).1).2
    have c45 := (Ball48.ofRat_sound 4 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hadd2).1).1).2
    have hm := Ball48.mul_sound (Ball48.mul_sound c45 cb5 (Ball48.ok_of_mul hadd2).1) cA54 hadd2
    convert Ball48.add_sound c2180 hm hnfOk using 1
    unfold nf1ppA54_fn; norm_num
  have ht1 := Ball48.mul_sound cnf (Ball48.add_sound cfA cfavg hsScOk) ht1Ok
  have c2 := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul ht2Ok).1).1
  have ht2 := Ball48.mul_sound (Ball48.mul_sound c2 cA54 (Ball48.ok_of_mul ht2Ok).1) cb2 ht2Ok
  convert Ball48.sub_sound ht1 ht2 hok using 1
  unfold J1_fn; norm_num

private lemma predF1aJensen_leaf_sound {bu bb : Ball48}
    (hpred : MflSmallRhoV2F1Cert.predF1aJensen bu bb = true)
    (hu0 : 0 ≤ bu.centerVal) (hu1 : bu.centerVal ≤ 1)
    (hb0 : 0 ≤ bb.centerVal) (hb1 : bb.centerVal ≤ 1)
    {u b : ℝ} (hu : bu.contains u) (hb : bb.contains b)
    (hru0 : 0 ≤ u) (hru1 : u ≤ 1) (hrb0 : 0 ≤ b) (hrb1 : b ≤ 1) :
    0 < J1_fn u b := by
  unfold MflSmallRhoV2F1Cert.predF1aJensen at hpred
  dsimp only at hpred
  set valC := MflSmallRhoV2F1Cert.evalJF1a (MflConj39SmallRhoV2Cert.ballCenter bu)
    (MflConj39SmallRhoV2Cert.ballCenter bb)
  by_cases hvalPos : valC.isPos = true
  · simp only [hvalPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpred
    have herrSubOk := Ball48.ok_of_isPos hpred
    have hvalCOk := (Ball48.ok_of_sub herrSubOk).1
    have herrOk := (Ball48.ok_of_sub herrSubOk).2
    have hduTermOk := (Ball48.ok_of_add herrOk).1
    have hdbTermOk := (Ball48.ok_of_add herrOk).2
    have hdJDuAbsOk := (Ball48.ok_of_mul hduTermOk).1
    have hdJDbAbsOk := (Ball48.ok_of_mul hdbTermOk).1
    have hdJDuAbsOk' : (Ball48.abs _).ok = true := hdJDuAbsOk
    have hdJDbAbsOk' : (Ball48.abs _).ok = true := hdJDbAbsOk
    have hdJDuOk := Ball48.ok_of_abs hdJDuAbsOk'
    have hdJDbOk := Ball48.ok_of_abs hdJDbAbsOk'
    have hbuOk : bu.ok = true := ((Ball48.contains_iff_abs bu u).mp hu).1
    have hbbOk : bb.ok = true := ((Ball48.contains_iff_abs bb b).mp hb).1
    have huc := ballCenter_sound hbuOk
    have hbc := ballCenter_sound hbbOk
    have hvalC := evalJF1a_sound huc hbc hvalCOk
    set u₀ := bu.centerVal
    set b₀ := bb.centerVal
    have hmvt := exists_hasDerivAt_eq_slope
      (fun t => J1_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)))
      (fun t => dJ1Du_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (u - u₀) +
                dJ1Db_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (b - b₀))
      (by norm_num : (0 : ℝ) < 1)
      (fun t _ => (hasDerivAt_line_J1 u₀ b₀ (u - u₀) (b - b₀) t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_line_J1 u₀ b₀ (u - u₀) (b - b₀) t)
    rcases hmvt with ⟨c, hc, hslope⟩
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, div_one] at hslope
    set uc := u₀ + c * (u - u₀)
    set bc := b₀ + c * (b - b₀)
    have hc0 : 0 ≤ c := hc.1.le
    have hc1 : c ≤ 1 := hc.2.le
    have huc0 : 0 ≤ uc := by nlinarith
    have huc1 : uc ≤ 1 := by nlinarith
    have hbc0 : 0 ≤ bc := by nlinarith
    have hbc1 : bc ≤ 1 := by nlinarith
    have huc_cont : bu.contains uc := by
      rw [Ball48.contains_iff_abs]; refine ⟨hbuOk, ?_⟩
      have hdist := ballCenter_dist hu
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have h1 : |uc - u₀| ≤ bu.radVal := by
        rw [show uc - u₀ = c * (u - u₀) by ring, abs_mul, abs_of_nonneg hc0]
        exact (mul_le_mul hc1 hdist (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
      dsimp only [u₀] at h1
      unfold Ball48.centerVal Ball48.radVal at h1
      have h2 : |uc * (S48 : ℝ) - ((bu.mid : ℝ) - (O48 : ℝ))| =
          |uc - (((bu.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))| * (S48 : ℝ) := by
        rw [show uc * (S48 : ℝ) - ((bu.mid : ℝ) - (O48 : ℝ)) =
            (uc - (((bu.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))) * (S48 : ℝ) by field_simp [hS.ne'],
            abs_mul, abs_of_pos hS]
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    have hbc_cont : bb.contains bc := by
      rw [Ball48.contains_iff_abs]; refine ⟨hbbOk, ?_⟩
      have hdist := ballCenter_dist hb
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have h1 : |bc - b₀| ≤ bb.radVal := by
        rw [show bc - b₀ = c * (b - b₀) by ring, abs_mul, abs_of_nonneg hc0]
        exact (mul_le_mul hc1 hdist (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
      dsimp only [b₀] at h1
      unfold Ball48.centerVal Ball48.radVal at h1
      have h2 : |bc * (S48 : ℝ) - ((bb.mid : ℝ) - (O48 : ℝ))| =
          |bc - (((bb.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))| * (S48 : ℝ) := by
        rw [show bc * (S48 : ℝ) - ((bb.mid : ℝ) - (O48 : ℝ)) =
            (bc - (((bb.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))) * (S48 : ℝ) by field_simp [hS.ne'],
            abs_mul, abs_of_pos hS]
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    set one := Ball48.ofInt 1
    set half := Ball48.ofRat 1 2
    set u2 := Ball48.sq bu
    set u3 := Ball48.mul u2 bu
    set u4 := Ball48.sq u2
    set u7 := Ball48.mul u4 u3
    set u8 := Ball48.sq u4
    set b2 := Ball48.sq bb
    set b4 := Ball48.sq b2
    set b5 := Ball48.mul b4 bb
    set A := Ball48.mul (Ball48.add one u4) half
    set A14 := Ball48.sqrt (Ball48.sqrt A)
    set A34 := Ball48.mul (Ball48.sq A14) A14
    set A54 := Ball48.mul A A14
    set am14 := MflConj39SmallRhoV2Cert.ballOfInterval 1 1 119 100
    set fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
    set favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                           (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
    set sSc := Ball48.add fA favg
    set nf1ppA54 := Ball48.add (Ball48.ofRat 21 80) (Ball48.mul (Ball48.mul (Ball48.ofRat 4 5) b5) A54)
    set dnfDu := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) u3) b5) A14
    set dfADu := Ball48.mul u3
      (Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) am14)
                  (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) A))
    set dfavgDu := Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) u2)
                              (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) u7)
    set dJDu := Ball48.sub
      (Ball48.add (Ball48.mul dnfDu sSc) (Ball48.mul nf1ppA54 (Ball48.add dfADu dfavgDu)))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 5) u3) A14) b2)
    set dnfDb := Ball48.mul (Ball48.mul (Ball48.ofInt 4) b4) A54
    set dfADb := Ball48.mul (Ball48.mul (Ball48.ofInt (-2)) b4) (Ball48.sq A)
    set dfavgDb := Ball48.mul (Ball48.mul (Ball48.ofInt (-1)) b4) (Ball48.add one u8)
    set dJDb := Ball48.sub
      (Ball48.add (Ball48.mul dnfDb sSc) (Ball48.mul nf1ppA54 (Ball48.add dfADb dfavgDb)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) A54) bb)
    have hdJDu1 := (Ball48.ok_of_sub hdJDuOk).1
    have hremUOk := (Ball48.ok_of_sub hdJDuOk).2
    have htermU1 := (Ball48.ok_of_add hdJDu1).1
    have htermU2 := (Ball48.ok_of_add hdJDu1).2
    have hdnfDuOk := (Ball48.ok_of_mul htermU1).1
    have hsScOk := (Ball48.ok_of_mul htermU1).2
    have hnfOk := (Ball48.ok_of_mul htermU2).1
    have hdsScDuOk := (Ball48.ok_of_mul htermU2).2
    have hdfADuOk := (Ball48.ok_of_add hdsScDuOk).1
    have hdfavgDuOk := (Ball48.ok_of_add hdsScDuOk).2
    have hfAOk := (Ball48.ok_of_add hsScOk).1
    have hfavgOk := (Ball48.ok_of_add hsScOk).2
    have hfAt1Ok := (Ball48.ok_of_sub hfAOk).1
    have hfAt2Ok := (Ball48.ok_of_sub hfAOk).2
    have hA34Ok := (Ball48.ok_of_mul hfAt1Ok).2
    have hA12Ok := (Ball48.ok_of_mul hA34Ok).1
    have hA14Ok := Ball48.ok_of_sq hA12Ok
    have hA12sOk := Ball48.ok_of_sqrt hA14Ok
    have hA54Ok := (Ball48.ok_of_mul (Ball48.ok_of_add hnfOk).2).2
    have hAOk := (Ball48.ok_of_mul hA54Ok).1
    have h1u4Ok := (Ball48.ok_of_mul hAOk).1
    have hASqOk := (Ball48.ok_of_mul hfAt2Ok).2
    have hfavgt1Ok := (Ball48.ok_of_sub hfavgOk).1
    have hfavgt2Ok := (Ball48.ok_of_sub hfavgOk).2
    have h1u3Ok := (Ball48.ok_of_mul hfavgt1Ok).2
    have h1u8Ok := (Ball48.ok_of_mul hfavgt2Ok).2
    have hu8Ok := (Ball48.ok_of_add h1u8Ok).2
    have hu3Ok := (Ball48.ok_of_mul hdfADuOk).1
    have hu2Ok := (Ball48.ok_of_mul hu3Ok).1
    have hu7Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hdfavgDuOk).2).2
    have hu4Ok := (Ball48.ok_of_mul hu7Ok).1
    have hb5Ok := (Ball48.ok_of_mul (Ball48.ok_of_mul hdnfDuOk).1).2
    have hb4Ok := (Ball48.ok_of_mul hb5Ok).1
    have hb2Ok := Ball48.ok_of_sq hb4Ok
    have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_add h1u4Ok).1
    have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hAOk).2).2
    have cu2 : u2.contains (uc ^ 2) := by simpa [pow_two] using Ball48.sq_sound huc_cont hu2Ok
    have cu3 : u3.contains (uc ^ 3) := by
      simpa [show uc ^ 2 * uc = uc ^ 3 by ring] using Ball48.mul_sound cu2 huc_cont hu3Ok
    have cu4 : u4.contains (uc ^ 4) := by
      simpa [show uc ^ 2 * uc ^ 2 = uc ^ 4 by ring] using Ball48.sq_sound cu2 hu4Ok
    have cu7 : u7.contains (uc ^ 7) := by
      simpa [show uc ^ 4 * uc ^ 3 = uc ^ 7 by ring] using Ball48.mul_sound cu4 cu3 hu7Ok
    have cu8 : u8.contains (uc ^ 8) := by
      simpa [show uc ^ 4 * uc ^ 4 = uc ^ 8 by ring] using Ball48.sq_sound cu4 hu8Ok
    have cb2 : b2.contains (bc ^ 2) := by simpa [pow_two] using Ball48.sq_sound hbc_cont hb2Ok
    have cb4 : b4.contains (bc ^ 4) := by
      simpa [show bc ^ 2 * bc ^ 2 = bc ^ 4 by ring] using Ball48.sq_sound cb2 hb4Ok
    have cb5 : b5.contains (bc ^ 5) := by
      simpa [show bc ^ 4 * bc = bc ^ 5 by ring] using Ball48.mul_sound cb4 hbc_cont hb5Ok
    have cA : A.contains (A1_fn uc) := by
      have h := Ball48.mul_sound (Ball48.add_sound cOne cu4 h1u4Ok) cHalf hAOk
      simpa [A1_fn, div_eq_mul_inv] using h
    have hs1 := Ball48.sqrt_sound cA hA12sOk
    have hs2 := Ball48.sqrt_sound hs1.2 hA14Ok
    set a14 := Real.sqrt (Real.sqrt (A1_fn uc))
    have ha14eq : a14 = (A1_fn uc) ^ ((1 : ℝ) / 4) := by
      dsimp [a14]; simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hs1.1]; norm_num
    have cA14 : A14.contains ((A1_fn uc) ^ ((1 : ℝ) / 4)) := ha14eq ▸ hs2.2
    have cA12 : (Ball48.sq A14).contains (a14 ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound hs2.2 hA12Ok
    have cA34 : A34.contains ((A1_fn uc) ^ ((3 : ℝ) / 4)) := by
      have h := Ball48.mul_sound cA12 hs2.2 hA34Ok
      rw [show a14 ^ 2 * a14 = a14 ^ 3 by ring, rpow_34_eq hs1.1] at h
      exact h
    have cA54 : A54.contains ((A1_fn uc) ^ ((5 : ℝ) / 4)) := by
      have h := Ball48.mul_sound cA hs2.2 hA54Ok
      rw [rpow_54_eq hs1.1] at h
      exact h
    have cASq : (Ball48.sq A).contains ((A1_fn uc) ^ 2) := by
      simpa [pow_two] using Ball48.sq_sound cA hASqOk
    have cfA : fA.contains (fA1_fn uc bc) := by
      have c75 := (Ball48.ofRat_sound 7 5 (Ball48.ok_of_mul hfAt1Ok).1).2
      have c25 := (Ball48.ofRat_sound 2 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfAt2Ok).1).1).2
      have t1 := Ball48.mul_sound c75 cA34 hfAt1Ok
      have t2 := Ball48.mul_sound (Ball48.mul_sound c25 cb5 (Ball48.ok_of_mul hfAt2Ok).1) cASq hfAt2Ok
      convert Ball48.sub_sound t1 t2 hfAOk using 1
      unfold fA1_fn; norm_num
    have cfavg : favg.contains (fAvg1_fn uc bc) := by
      have c710 := (Ball48.ofRat_sound 7 10 (Ball48.ok_of_mul hfavgt1Ok).1).2
      have c15 := (Ball48.ofRat_sound 1 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hfavgt2Ok).1).1).2
      have t1 := Ball48.mul_sound c710 (Ball48.add_sound cOne cu3 h1u3Ok) hfavgt1Ok
      have t2 := Ball48.mul_sound (Ball48.mul_sound c15 cb5 (Ball48.ok_of_mul hfavgt2Ok).1)
        (Ball48.add_sound cOne cu8 h1u8Ok) hfavgt2Ok
      convert Ball48.sub_sound t1 t2 hfavgOk using 1
      unfold fAvg1_fn; norm_num
    have csSc := Ball48.add_sound cfA cfavg hsScOk
    have cnf : nf1ppA54.contains (nf1ppA54_fn uc bc) := by
      have hadd2 := (Ball48.ok_of_add hnfOk).2
      have c2180 := (Ball48.ofRat_sound 21 80 (Ball48.ok_of_add hnfOk).1).2
      have c45 := (Ball48.ofRat_sound 4 5 (Ball48.ok_of_mul (Ball48.ok_of_mul hadd2).1).1).2
      have hm := Ball48.mul_sound (Ball48.mul_sound c45 cb5 (Ball48.ok_of_mul hadd2).1) cA54 hadd2
      convert Ball48.add_sound c2180 hm hnfOk using 1
      unfold nf1ppA54_fn; norm_num
    have cam14 : am14.contains ((A1_fn uc) ^ (-(1 : ℝ) / 4)) := by
      have hAm := A1_fn_rpow_m14_bounds huc0 huc1
      norm_num at hAm
      have hokAm : am14.ok = true := by decide
      exact smallRho_ballOfInterval_sound hokAm (by norm_num; exact hAm.1) (by norm_num; exact hAm.2)
    have cdfADu : dfADu.contains (dfA1Du_fn uc bc) := by
      have hsub := (Ball48.ok_of_mul hdfADuOk).2
      have ht1 := (Ball48.ok_of_sub hsub).1
      have ht2 := (Ball48.ok_of_sub hsub).2
      have c2110 := (Ball48.ofRat_sound 21 10 (Ball48.ok_of_mul ht1).1).2
      have c85 := (Ball48.ofRat_sound 8 5 (Ball48.ok_of_mul (Ball48.ok_of_mul ht2).1).1).2
      have m1 := Ball48.mul_sound c2110 cam14 ht1
      have m2 := Ball48.mul_sound (Ball48.mul_sound c85 cb5 (Ball48.ok_of_mul ht2).1) cA ht2
      convert Ball48.mul_sound cu3 (Ball48.sub_sound m1 m2 hsub) hdfADuOk using 1
      unfold dfA1Du_fn; norm_num
    have cdfAvgDu : dfavgDu.contains (dfAvg1Du_fn uc bc) := by
      have ht1 := (Ball48.ok_of_sub hdfavgDuOk).1
      have ht2 := (Ball48.ok_of_sub hdfavgDuOk).2
      have c2110 := (Ball48.ofRat_sound 21 10 (Ball48.ok_of_mul ht1).1).2
      have c85 := (Ball48.ofRat_sound 8 5 (Ball48.ok_of_mul (Ball48.ok_of_mul ht2).1).1).2
      have m1 := Ball48.mul_sound c2110 cu2 ht1
      have m2 := Ball48.mul_sound (Ball48.mul_sound c85 cb5 (Ball48.ok_of_mul ht2).1) cu7 ht2
      convert Ball48.sub_sound m1 m2 hdfavgDuOk using 1
      unfold dfAvg1Du_fn; norm_num
    have cdnfDu : dnfDu.contains (dnf1Du_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdnfDuOk).1
      have hm2 := (Ball48.ok_of_mul hm1).1
      have c2 := Ball48.ofInt_sound 2 (Ball48.ok_of_mul hm2).1
      convert Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound c2 cu3 hm2) cb5 hm1) cA14 hdnfDuOk using 1
      unfold dnf1Du_fn; norm_num
    have cdJDu : dJDu.contains (dJ1Du_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hremUOk).1
      have hm2 := (Ball48.ok_of_mul hm1).1
      have c5 := Ball48.ofInt_sound 5 (Ball48.ok_of_mul hm2).1
      have t1 := Ball48.mul_sound cdnfDu csSc htermU1
      have t2 := Ball48.mul_sound cnf (Ball48.add_sound cdfADu cdfAvgDu hdsScDuOk) htermU2
      have t3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound c5 cu3 hm2) cA14 hm1) cb2 hremUOk
      convert Ball48.sub_sound (Ball48.add_sound t1 t2 hdJDu1) t3 hdJDuOk using 1
      unfold dJ1Du_fn; norm_num
    have hdJDb1 := (Ball48.ok_of_sub hdJDbOk).1
    have hremBOk := (Ball48.ok_of_sub hdJDbOk).2
    have htermB1 := (Ball48.ok_of_add hdJDb1).1
    have htermB2 := (Ball48.ok_of_add hdJDb1).2
    have hdnfDbOk := (Ball48.ok_of_mul htermB1).1
    have hdsScDbOk := (Ball48.ok_of_mul htermB2).2
    have hdfADbOk := (Ball48.ok_of_add hdsScDbOk).1
    have hdfAvgDbOk := (Ball48.ok_of_add hdsScDbOk).2
    have cdnfDb : dnfDb.contains (dnf1Db_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdnfDbOk).1
      have c4 := Ball48.ofInt_sound 4 (Ball48.ok_of_mul hm1).1
      convert Ball48.mul_sound (Ball48.mul_sound c4 cb4 hm1) cA54 hdnfDbOk using 1
      unfold dnf1Db_fn; norm_num
    have cdfADb : dfADb.contains (dfA1Db_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdfADbOk).1
      have cm2 := Ball48.ofInt_sound (-2) (Ball48.ok_of_mul hm1).1
      convert Ball48.mul_sound (Ball48.mul_sound cm2 cb4 hm1) cASq hdfADbOk using 1
      unfold dfA1Db_fn; norm_num
    have cdfAvgDb : dfavgDb.contains (dfAvg1Db_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hdfAvgDbOk).1
      have cm1 := Ball48.ofInt_sound (-1) (Ball48.ok_of_mul hm1).1
      convert Ball48.mul_sound (Ball48.mul_sound cm1 cb4 hm1)
        (Ball48.add_sound cOne cu8 h1u8Ok) hdfAvgDbOk using 1
      unfold dfAvg1Db_fn; norm_num
    have cdJDb : dJDb.contains (dJ1Db_fn uc bc) := by
      have hm1 := (Ball48.ok_of_mul hremBOk).1
      have c4 := Ball48.ofInt_sound 4 (Ball48.ok_of_mul hm1).1
      have t1 := Ball48.mul_sound cdnfDb csSc htermB1
      have t2 := Ball48.mul_sound cnf (Ball48.add_sound cdfADb cdfAvgDb hdsScDbOk) htermB2
      have t3 := Ball48.mul_sound (Ball48.mul_sound c4 cA54 hm1) hbc_cont hremBOk
      convert Ball48.sub_sound (Ball48.add_sound t1 t2 hdJDb1) t3 hdJDbOk using 1
      unfold dJ1Db_fn; norm_num
    have hpb := unit_box_bounds_J1_partials huc0 huc1 hbc0 hbc1
    have cabsU := smallRho_ballAbs_sound cdJDu (Or.inr (abs_ok_rad_guard hpb.1)) hdJDuAbsOk
    have cabsB := smallRho_ballAbs_sound cdJDb (Or.inr (abs_ok_rad_guard hpb.2)) hdJDbAbsOk
    have cdu := ballNonnegRad_sound bu.rad
    have cdb := ballNonnegRad_sound bb.rad
    have cerr := Ball48.add_sound
      (Ball48.mul_sound cabsU cdu hduTermOk)
      (Ball48.mul_sound cabsB cdb hdbTermOk)
      herrOk
    have hpos := Ball48.isPos_sound hpred (Ball48.sub_sound hvalC cerr herrSubOk)
    have hdistU : |u - u₀| ≤ (bu.rad : ℝ) / (S48 : ℝ) := by
      simpa [u₀, Ball48.radVal] using ballCenter_dist hu
    have hdistB : |b - b₀| ≤ (bb.rad : ℝ) / (S48 : ℝ) := by
      simpa [b₀, Ball48.radVal] using ballCenter_dist hb
    have herr_ge : |dJ1Du_fn uc bc * (u - u₀) + dJ1Db_fn uc bc * (b - b₀)| ≤
        |dJ1Du_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dJ1Db_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      have h1 := abs_add_le (dJ1Du_fn uc bc * (u - u₀)) (dJ1Db_fn uc bc * (b - b₀))
      rw [abs_mul, abs_mul] at h1
      have hmulU := mul_le_mul_of_nonneg_left hdistU (abs_nonneg (dJ1Du_fn uc bc))
      have hmulB := mul_le_mul_of_nonneg_left hdistB (abs_nonneg (dJ1Db_fn uc bc))
      linarith only [h1, hmulU, hmulB]
    have hdiff_le : |J1_fn u b - J1_fn u₀ b₀| ≤
        |dJ1Du_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dJ1Db_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      rw [← hslope]
      exact herr_ge
    linarith [(abs_le.mp hdiff_le).1]
  · simp [hvalPos] at hpred

theorem subcase_a_jensen :
    ∀ u b : ℝ, 3 / 4 ≤ u → u ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < J1_fn u b := by
  have h := verifySplitTree2D_sound_unit_box MflSmallRhoV2F1Cert.predF1aJensen
    (fun u b => 0 ≤ u → u ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < J1_fn u b)
    (fun _ _ hp _ _ _ _ hu0 hu1 hb0 hb1 u b hu hb hru0 hru1 hrb0 hrb1 =>
      predF1aJensen_leaf_sound hp hu0 hu1 hb0 hb1 hu hb hru0 hru1 hrb0 hrb1)
    3 4 1 1 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
    MflSmallRhoV2F1Cert.treeF1aJensen MflSmallRhoV2F1Cert.cert_f1_subcase_a_jensen
  intro u b hu34 hu1 hb0 hb1
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat, div_one] at h
  exact h u b hu34 hu1 hb0 hb1 (by linarith) hu1 hb0 hb1

theorem f1Real_jensen {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ((y - x) / 2) ^ 2 / 2 * nf1pp ((x + y) / 2) ≤
      f1Real ((x + y) / 2) - (f1Real x + f1Real y) / 2 := by
  set m := (x + y) / 2
  set d := (y - x) / 2
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hm_sub : m - d = x := by dsimp [m, d]; ring
  have hm_add : m + d = y := by dsimp [m, d]; ring
  have hm_pos : 0 < m := by linarith
  have hmono_nf1ppDeriv : MonotoneOn nf1ppDeriv (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro t ht; exact (hasDerivAt_nf1ppDeriv ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hasDerivAt_nf1ppDeriv (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hpos : 0 < t := interior_subset ht
      rw [(hasDerivAt_nf1ppDeriv hpos).deriv]
      positivity
  let ψ : ℝ → ℝ := fun s =>
    f1Real m - (f1Real (m - s) + f1Real (m + s)) / 2 - s ^ 2 / 2 * nf1pp m
  let ψ' : ℝ → ℝ := fun s =>
    (f1Deriv (m - s) - f1Deriv (m + s)) / 2 - s * nf1pp m
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hderiv_ψ' : ∀ s ∈ Set.Icc (0 : ℝ) d,
      HasDerivAt ψ' ((nf1pp (m + s) + nf1pp (m - s)) / 2 - nf1pp m) s := by
    intro s hs
    have hms : 0 < m - s := by linarith [hs.2, hm_sub]
    have hps : 0 < m + s := by linarith [hs.1, hm_pos]
    have hm_d : HasDerivAt (fun r => f1Deriv (m - r)) (-nf1pp (m - s) * (-1)) s := by
      have hc : HasDerivAt (fun r => m - r) (-1) s := by
        convert (hasDerivAt_const s m).sub (hasDerivAt_id s) using 1
        · ext r; simp
        · norm_num
      exact (hasDerivAt_f1Deriv hms).comp s hc
    have hp_d : HasDerivAt (fun r => f1Deriv (m + r)) (-nf1pp (m + s) * 1) s := by
      have hc : HasDerivAt (fun r => m + r) 1 s := by
        convert (hasDerivAt_const s m).add (hasDerivAt_id s) using 1
        · ext r; simp
        · norm_num
      exact (hasDerivAt_f1Deriv hps).comp s hc
    have h1 := ((hm_d.sub hp_d).div_const 2).sub ((hasDerivAt_id s).mul_const (nf1pp m))
    convert h1 using 1
    · ext r; dsimp [ψ']
    · ring
  have hψ'_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) d, 0 ≤ ψ' s := by
    have hmono : MonotoneOn ψ' (Set.Icc (0 : ℝ) d) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 d)
      · intro s hs; exact (hderiv_ψ' s hs).continuousAt.continuousWithinAt
      · intro s hs; exact (hderiv_ψ' s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hderiv_ψ' s hs').deriv]
        let φ : ℝ → ℝ := fun r => nf1pp (m + r) + nf1pp (m - r) - 2 * nf1pp m
        have hφ0 : φ 0 = 0 := by simp [φ]; ring
        have hφd : ∀ r ∈ Set.Icc (0 : ℝ) s,
            HasDerivAt φ (nf1ppDeriv (m + r) - nf1ppDeriv (m - r)) r := by
          intro r hr
          have hmr : 0 < m - r := by linarith [hr.2, hs'.2, hm_sub]
          have hpr : 0 < m + r := by linarith [hr.1, hm_pos]
          have hc1 : HasDerivAt (fun z => m + z) 1 r := by
            convert (hasDerivAt_const r m).add (hasDerivAt_id r) using 1
            · ext z; simp
            · norm_num
          have hd1 : HasDerivAt (fun z => nf1pp (m + z)) (nf1ppDeriv (m + r) * 1) r :=
            (hasDerivAt_nf1pp hpr).comp r hc1
          have hc2 : HasDerivAt (fun z => m - z) (-1) r := by
            convert (hasDerivAt_const r m).sub (hasDerivAt_id r) using 1
            · ext z; simp
            · norm_num
          have hd2 : HasDerivAt (fun z => nf1pp (m - z)) (nf1ppDeriv (m - r) * (-1)) r :=
            (hasDerivAt_nf1pp hmr).comp r hc2
          have hd3 := (hd1.add hd2).sub (hasDerivAt_const r (2 * nf1pp m))
          convert hd3 using 1; ring
        have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) s) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          · intro r hr; exact (hφd r hr).continuousAt.continuousWithinAt
          · intro r hr; exact (hφd r (interior_subset hr)).differentiableAt.differentiableWithinAt
          · intro r hr
            have hr' := interior_subset hr
            rw [(hφd r hr').deriv]
            have hmr : 0 < m - r := by linarith [hr'.2, hs'.2, hm_sub]
            have hpr : 0 < m + r := by linarith [hr'.1, hm_pos]
            exact sub_nonneg.mpr (hmono_nf1ppDeriv hmr hpr (by
              change m - r ≤ m + r
              rw [sub_eq_add_neg]
              exact add_le_add_right (neg_le_self hr'.1) m))
        have hφs : 0 ≤ φ s := by
          have := hφ_mono (Set.left_mem_Icc.mpr hs'.1) (Set.right_mem_Icc.mpr hs'.1) hs'.1
          linarith [hφ0]
        dsimp [φ] at hφs
        linarith
    intro s hs
    have := hmono (Set.left_mem_Icc.mpr hd0) hs hs.1
    linarith [hψ'0]
  have hderiv_ψ : ∀ s ∈ Set.Icc (0 : ℝ) d, HasDerivAt ψ (ψ' s) s := by
    intro s hs
    have hms : 0 < m - s := by linarith [hs.2, hm_sub]
    have hps : 0 < m + s := by linarith [hs.1, hm_pos]
    have hc1 : HasDerivAt (fun r => m - r) (-1) s := by
      convert (hasDerivAt_const s m).sub (hasDerivAt_id s) using 1
      · ext r; simp
      · norm_num
    have hm_d : HasDerivAt (fun r => f1Real (m - r)) (f1Deriv (m - s) * (-1)) s :=
      (hasDerivAt_f1Real hms).comp s hc1
    have hc2 : HasDerivAt (fun r => m + r) 1 s := by
      convert (hasDerivAt_const s m).add (hasDerivAt_id s) using 1
      · ext r; simp
      · norm_num
    have hp_d : HasDerivAt (fun r => f1Real (m + r)) (f1Deriv (m + s) * 1) s :=
      (hasDerivAt_f1Real hps).comp s hc2
    have hsq : HasDerivAt (fun r => r ^ 2 / 2 * nf1pp m) (s * nf1pp m) s := by
      have h := (((hasDerivAt_pow 2 s).div_const 2).mul_const (nf1pp m))
      convert h using 1; ring
    have hfull := ((hasDerivAt_const s (f1Real m)).sub ((hm_d.add hp_d).div_const 2)).sub hsq
    convert hfull using 1
    dsimp [ψ']
    ring
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 d)
    · intro s hs; exact (hderiv_ψ s hs).continuousAt.continuousWithinAt
    · intro s hs; exact (hderiv_ψ s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hderiv_ψ s hs').deriv]
      exact hψ'_nonneg s hs'
  have hψd : 0 ≤ ψ d := by
    have := hψ_mono (Set.left_mem_Icc.mpr hd0) (Set.right_mem_Icc.mpr hd0) hd0
    linarith [hψ0]
  dsimp [ψ] at hψd
  rw [hm_sub, hm_add] at hψd
  linarith

lemma J1_fn_eq_scaled {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    let y := b ^ 4
    let x := (u * b) ^ 4
    b ^ 2 * (A1_fn u) ^ ((5 : ℝ) / 4) *
        (nf1pp ((x + y) / 2) * (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2) - 2) =
      J1_fn u b := by
  intro y x
  have hm : (x + y) / 2 = b ^ 4 * A1_fn u := by
    dsimp [x, y, A1_fn]
    ring
  have hApos : 0 < A1_fn u := A1_fn_pos u
  have hb4_pos : 0 < b ^ 4 := pow_pos hb 4
  have hf1m : f1Real ((x + y) / 2) = b ^ 3 * fA1_fn u b := by
    rw [hm]
    unfold f1Real fA1_fn
    rw [Real.mul_rpow hb4_pos.le hApos.le, pow4_rpow_34 hb.le]
    ring
  have hfx : f1Real x = (7 / 5 : ℝ) * (u * b) ^ 3 - (2 / 5 : ℝ) * (u * b) ^ 8 :=
    f1Real_pow4 (mul_nonneg hu.le hb.le)
  have hfy : f1Real y = (7 / 5 : ℝ) * b ^ 3 - (2 / 5 : ℝ) * b ^ 8 :=
    f1Real_pow4 hb.le
  have hfavg : (f1Real x + f1Real y) / 2 = b ^ 3 * fAvg1_fn u b := by
    rw [hfx, hfy]
    unfold fAvg1_fn
    ring
  have hnf : b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4) * nf1pp ((x + y) / 2) = nf1ppA54_fn u b := by
    rw [hm]
    unfold nf1pp nf1ppA54_fn
    have hm54 : (b ^ 4 * A1_fn u) ^ (-(5 : ℝ) / 4) = b ^ (-5 : ℤ) * (A1_fn u) ^ (-(5 : ℝ) / 4) := by
      rw [Real.mul_rpow hb4_pos.le hApos.le]
      have hb_m5 : (b ^ 4) ^ (-(5 : ℝ) / 4) = b ^ (-5 : ℤ) := by
        rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb.le]
        rw [show ((4 : ℕ) : ℝ) * (-(5 : ℝ) / 4) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      rw [hb_m5]
    rw [hm54]
    have hb_cancel : (b : ℝ) ^ 5 * b ^ (-5 : ℤ) = 1 := by
      rw [← zpow_natCast b 5, ← zpow_add₀ hb.ne']
      norm_num
    have hA_cancel : (A1_fn u) ^ ((5 : ℝ) / 4) * (A1_fn u) ^ (-(5 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hApos]
      norm_num
    calc b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4) *
          ((21 / 80 : ℝ) * (b ^ (-5 : ℤ) * (A1_fn u) ^ (-(5 : ℝ) / 4)) + (4 / 5 : ℝ))
        = (21 / 80 : ℝ) * (b ^ 5 * b ^ (-5 : ℤ)) *
            ((A1_fn u) ^ ((5 : ℝ) / 4) * (A1_fn u) ^ (-(5 : ℝ) / 4)) +
          (4 / 5 : ℝ) * b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4) := by ring
      _ = (21 / 80 : ℝ) + (4 / 5 : ℝ) * b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4) := by
          rw [hb_cancel, hA_cancel]; ring
  calc b ^ 2 * (A1_fn u) ^ ((5 : ℝ) / 4) *
        (nf1pp ((x + y) / 2) * (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2) - 2)
      = (b ^ 5 * (A1_fn u) ^ ((5 : ℝ) / 4) * nf1pp ((x + y) / 2)) * (fA1_fn u b + fAvg1_fn u b) -
        2 * (A1_fn u) ^ ((5 : ℝ) / 4) * b ^ 2 := by
        rw [hf1m, hfavg]; ring
    _ = nf1ppA54_fn u b * (fA1_fn u b + fAvg1_fn u b) - 2 * (A1_fn u) ^ ((5 : ℝ) / 4) * b ^ 2 := by
        rw [hnf]

private lemma f1_bellman_subcase_a_ordered {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ((f1Real x + f1Real y) / 2) ^ 2 + ((y - x) / 2) ^ 2 ≤ (f1Real ((x + y) / 2)) ^ 2 := by
  by_cases hy0 : y = 0
  · have hx : x = 0 := by linarith
    subst hx; subst hy0
    simp
  · have hy_pos : 0 < y := lt_of_le_of_ne (by linarith) (Ne.symm hy0)
    set b := y ^ ((1 : ℝ) / 4)
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hy_pos _
    have hb1 : b ≤ 1 := Real.rpow_le_one hy_pos.le hy1 (by norm_num)
    have hb4 : b ^ 4 = y := rpow_14_pow4 hy_pos.le
    set u := (x / y) ^ ((1 : ℝ) / 4)
    have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg hx0 hy_pos.le) _
    have hu1 : u ≤ 1 := Real.rpow_le_one (div_nonneg hx0 hy_pos.le)
      ((div_le_one hy_pos).mpr hxy) (by norm_num)
    have hub4 : (u * b) ^ 4 = x := by
      rw [mul_pow, rpow_14_pow4 (div_nonneg hx0 hy_pos.le), hb4]
      exact div_mul_cancel₀ x hy_pos.ne'
    by_cases hu34 : u ≤ 3 / 4
    · have hG := subcase_a_mvt u b hu0 hu34 hb_pos.le hb1
      have hsc := G1_fn_eq_scaled hu0 hb_pos.le
      dsimp only at hsc
      rw [hb4, hub4] at hsc
      have hb6 : 0 < b ^ 6 := pow_pos hb_pos 6
      have hpos : 0 < b ^ 6 * G1_fn u b := mul_pos hb6 hG
      linarith
    · have hu34' : 3 / 4 ≤ u := le_of_not_ge hu34
      have hu_pos : 0 < u := by linarith
      have hx_pos : 0 < x := by rw [← hub4]; positivity
      have hJ := subcase_a_jensen u b hu34' hu1 hb_pos.le hb1
      have hsc := J1_fn_eq_scaled hu_pos hb_pos
      dsimp only at hsc
      rw [hb4, hub4] at hsc
      have hApos : 0 < A1_fn u := A1_fn_pos u
      have hfac : 0 < b ^ 2 * (A1_fn u) ^ ((5 : ℝ) / 4) := by positivity
      have hprod : 2 ≤ nf1pp ((x + y) / 2) * (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2) := by
        have hpos : 0 < nf1pp ((x + y) / 2) * (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2) - 2 := by
          by_contra hle
          push Not at hle
          have h1 := mul_nonpos_of_nonneg_of_nonpos hfac.le hle
          linarith
        linarith
      have hjen := f1Real_jensen hx_pos hxy
      have hsum_nn : 0 ≤ f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2 := by
        have hx1 : x ≤ 1 := le_trans hxy hy1
        have hm0 : 0 ≤ (x + y) / 2 := by linarith
        have hm1 : (x + y) / 2 ≤ 1 := by linarith
        linarith [f1Real_nonneg hx0 hx1, f1Real_nonneg hy_pos.le hy1, f1Real_nonneg hm0 hm1]
      have hsqdiff : ((y - x) / 2) ^ 2 ≤
          (f1Real ((x + y) / 2)) ^ 2 - ((f1Real x + f1Real y) / 2) ^ 2 := by
        have heq : (f1Real ((x + y) / 2)) ^ 2 - ((f1Real x + f1Real y) / 2) ^ 2 =
            (f1Real ((x + y) / 2) - (f1Real x + f1Real y) / 2) *
            (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2) := by ring
        rw [heq]
        calc ((y - x) / 2) ^ 2
            = ((y - x) / 2) ^ 2 / 2 * 2 := by ring
          _ ≤ ((y - x) / 2) ^ 2 / 2 *
              (nf1pp ((x + y) / 2) * (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (((y - x) / 2) ^ 2 / 2 * nf1pp ((x + y) / 2)) *
              (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2) := by ring
          _ ≤ (f1Real ((x + y) / 2) - (f1Real x + f1Real y) / 2) *
              (f1Real ((x + y) / 2) + (f1Real x + f1Real y) / 2) :=
              mul_le_mul_of_nonneg_right hjen hsum_nn
      linarith

theorem f1_bellman_subcase_a :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (f1Real ((x + y) / 2)) ^ 2 ≥ ((f1Real x + f1Real y) / 2) ^ 2 + ((y - x) / 2) ^ 2 := by
  intro x y hx0 hx1 hy0 hy1
  rcases le_total x y with hxy | hyx
  · exact f1_bellman_subcase_a_ordered hx0 hxy hy1
  · have h := f1_bellman_subcase_a_ordered hy0 hyx hx1
    have h1 : (x + y) / 2 = (y + x) / 2 := by ring
    have h2 : (f1Real x + f1Real y) / 2 = (f1Real y + f1Real x) / 2 := by ring
    have h3 : ((y - x) / 2) ^ 2 = ((x - y) / 2) ^ 2 := by ring
    rw [h1, h2, h3]
    exact h

/-! ## Subcase B (`cert_bellman_subcase_b_low/high`, and `[0, 1/16]` Corner) -/

noncomputable def B1_fn (x y : ℝ) : ℝ :=
  (f1Real (1 - (y - x) / 2)) ^ 2 - (1 - (x + y) / 2) ^ 2 - ((f1Real x + f1Real y) / 2) ^ 2

private lemma smallRhoV1_verifySplitTree2D_sound
    (pred : Ball48 → Ball48 → Bool) (P : ℝ → ℝ → Prop)
    (hpred : ∀ bx by_ : Ball48, pred bx by_ = true →
      ∀ x y : ℝ, bx.contains x → by_.contains y → P x y)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : MflConj39SmallRhoCert.SplitTree2D)
    (ht : MflConj39SmallRhoCert.verifySplitTree2D pred x0n x0d x1n x1d y0n y0d y1n y1d t = true) :
    ∀ x y : ℝ,
      (x0n : ℝ) / (x0d : ℝ) ≤ x → x ≤ (x1n : ℝ) / (x1d : ℝ) →
      (y0n : ℝ) / (y0d : ℝ) ≤ y → y ≤ (y1n : ℝ) / (y1d : ℝ) →
      P x y := by
  induction t generalizing x0n x0d x1n x1d y0n y0d y1n y1d with
  | leaf =>
    unfold MflConj39SmallRhoCert.verifySplitTree2D at ht
    dsimp only at ht
    set bx := MflConj39SmallRhoCert.ballOfInterval x0n x0d x1n x1d
    set by_ := MflConj39SmallRhoCert.ballOfInterval y0n y0d y1n y1d
    split_ifs at ht with hbad
    have hok : bx.ok = true ∧ by_.ok = true := by
      simpa [Bool.not_eq_true'] using hbad
    have hbeq : MflConj39SmallRhoCert.ballOfInterval = Ball48.ofInterval := rfl
    intro x y hx0 hx1 hy0 hy1
    exact hpred bx by_ ht x y
      (by simpa [bx, hbeq] using Ball48.ofInterval_sound hok.1 hx0 hx1)
      (by simpa [by_, hbeq] using Ball48.ofInterval_sound hok.2 hy0 hy1)
  | splitX mn md l r ihl ihr =>
    unfold MflConj39SmallRhoCert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hxm : x ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d mn md y0n y0d y1n y1d hlr.1 x y hx0 hxm hy0 hy1
    · exact ihr mn md x1n x1d y0n y0d y1n y1d hlr.2 x y (le_of_not_ge hxm) hx1 hy0 hy1
  | splitY mn md l r ihl ihr =>
    unfold MflConj39SmallRhoCert.verifySplitTree2D at ht
    split_ifs at ht with hmd
    have hlr := (Bool.and_eq_true _ _).mp ht
    intro x y hx0 hx1 hy0 hy1
    by_cases hym : y ≤ (mn : ℝ) / (md : ℝ)
    · exact ihl x0n x0d x1n x1d y0n y0d mn md hlr.1 x y hx0 hx1 hy0 hym
    · exact ihr x0n x0d x1n x1d mn md y1n y1d hlr.2 x y hx0 hx1 (le_of_not_ge hym) hy1

private lemma predBellmanSubcaseBLow_leaf_sound {bu by_ : Ball48}
    (hpred : MflConj39SmallRhoCert.predBellmanSubcaseBLow bu by_ = true)
    {u y : ℝ} (hu : bu.contains u) (hy : by_.contains y)
    (hu0 : 0 ≤ u) :
    0 < B1_fn (u ^ 4 * y) y := by
  unfold MflConj39SmallRhoCert.predBellmanSubcaseBLow at hpred
  dsimp only at hpred
  set one := Ball48.ofInt 1
  set half := Ball48.ofRat 1 2
  set b := Ball48.sqrt (Ball48.sqrt by_)
  set a := Ball48.mul bu b
  set x := Ball48.sq (Ball48.sq a)
  set t := Ball48.sub one (Ball48.mul half (Ball48.sub by_ x))
  set s := Ball48.sub one (Ball48.mul half (Ball48.add x by_))
  set avg := Ball48.mul half (Ball48.add (MflConj39SmallRhoCert.fPoly a) (MflConj39SmallRhoCert.fPoly b))
  have hsub1 := (Ball48.ok_of_sub (Ball48.ok_of_isPos hpred)).1
  have havgSqOk := (Ball48.ok_of_sub (Ball48.ok_of_isPos hpred)).2
  have hftSqOk := (Ball48.ok_of_sub hsub1).1
  have hsSqOk := (Ball48.ok_of_sub hsub1).2
  have hftOk := Ball48.ok_of_sq hftSqOk
  have hsOk := Ball48.ok_of_sq hsSqOk
  have havgOk := Ball48.ok_of_sq havgSqOk
  have haddPolyOk := (Ball48.ok_of_mul havgOk).2
  have hPolyAOk := (Ball48.ok_of_add haddPolyOk).1
  have hPolyBOk := (Ball48.ok_of_add haddPolyOk).2
  have hmulHalfSOk := (Ball48.ok_of_sub hsOk).2
  have hxyAddOk := (Ball48.ok_of_mul hmulHalfSOk).2
  have hxOk := (Ball48.ok_of_add hxyAddOk).1
  have ha2Ok := Ball48.ok_of_sq hxOk
  have haOk := Ball48.ok_of_sq ha2Ok
  have hbOk := (Ball48.ok_of_mul haOk).2
  have hb12Ok := Ball48.ok_of_sqrt hbOk
  have hs1 := Ball48.sqrt_sound hy hb12Ok
  have hs2 := Ball48.sqrt_sound hs1.2 hbOk
  set bR := Real.sqrt (Real.sqrt y)
  have hbR0 : 0 ≤ bR := Real.sqrt_nonneg _
  have hbR4 : bR ^ 4 = y := by
    have h : bR = y ^ ((1 : ℝ) / 4) := by
      dsimp [bR]; simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hs1.1]; norm_num
    rw [h]; exact rpow_14_pow4 hs1.1
  have ca := Ball48.mul_sound hu hs2.2 haOk
  set aR := u * bR
  have haR0 : 0 ≤ aR := mul_nonneg hu0 hbR0
  have haR4 : aR ^ 4 = u ^ 4 * y := by dsimp [aR]; rw [mul_pow, hbR4]
  have ca2 : (Ball48.sq a).contains (aR ^ 2) := by simpa [pow_two] using Ball48.sq_sound ca ha2Ok
  have cx : x.contains (u ^ 4 * y) := by
    simpa [show aR ^ 2 * aR ^ 2 = aR ^ 4 by ring, haR4] using Ball48.sq_sound ca2 hxOk
  have hftOk' : (MflConj39SmallRhoV2Cert.f1Ball t).ok = true := hftOk
  have hf1term1 := (Ball48.ok_of_sub hftOk').1
  have hf1u3Ok := (Ball48.ok_of_mul hf1term1).2
  have hf1u2Ok := (Ball48.ok_of_mul hf1u3Ok).1
  have hf1uOk := Ball48.ok_of_sq hf1u2Ok
  have htOk : t.ok = true := Ball48.ok_of_sqrt (Ball48.ok_of_sqrt hf1uOk)
  have hmulHalfTOk := (Ball48.ok_of_sub htOk).2
  have hyxSubOk := (Ball48.ok_of_mul hmulHalfTOk).2
  have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_sub hsOk).1
  have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hmulHalfSOk).1).2
  have ct : t.contains (1 - (y - u ^ 4 * y) / 2) := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.sub_sound hy cx hyxSubOk) hmulHalfTOk) htOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have cs : s.contains (1 - (u ^ 4 * y + y) / 2) := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.add_sound cx hy hxyAddOk) hmulHalfSOk) hsOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have cft : (MflConj39SmallRhoCert.fBall t).contains (f1Real (1 - (y - u ^ 4 * y) / 2)) :=
    (f1Ball_sound ct hftOk').2
  have cfa : (MflConj39SmallRhoCert.fPoly a).contains (f1Real (u ^ 4 * y)) := by
    rw [← haR4]; exact f1Poly_v1_sound_pow4 haR0 ca hPolyAOk
  have cfb : (MflConj39SmallRhoCert.fPoly b).contains (f1Real y) := by
    rw [← hbR4]; exact f1Poly_v1_sound_pow4 hbR0 hs2.2 hPolyBOk
  have cavg : avg.contains ((f1Real (u ^ 4 * y) + f1Real y) / 2) := by
    have h := Ball48.mul_sound cHalf (Ball48.add_sound cfa cfb haddPolyOk) havgOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have cft2 : (Ball48.sq (MflConj39SmallRhoCert.fBall t)).contains
      ((f1Real (1 - (y - u ^ 4 * y) / 2)) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cft hftSqOk
  have cs2 : (Ball48.sq s).contains ((1 - (u ^ 4 * y + y) / 2) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cs hsSqOk
  have cavg2 : (Ball48.sq avg).contains (((f1Real (u ^ 4 * y) + f1Real y) / 2) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cavg havgSqOk
  have hB1 := Ball48.sub_sound (Ball48.sub_sound cft2 cs2 hsub1) cavg2 (Ball48.ok_of_isPos hpred)
  exact Ball48.isPos_sound hpred hB1

theorem subcase_b_low :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → 1 / 16 ≤ y → y ≤ 1 / 2 → 0 < B1_fn x y := by
  have htree := smallRhoV1_verifySplitTree2D_sound MflConj39SmallRhoCert.predBellmanSubcaseBLow
    (fun u y => 0 ≤ u → 0 < B1_fn (u ^ 4 * y) y)
    (fun _ _ hp _ _ hu hy hu0 => predBellmanSubcaseBLow_leaf_sound hp hu hy hu0)
    0 1 1 1 1 16 1 2 MflConj39SmallRhoCert.treeBellmanSubcaseBLow
    MflConj39SmallRhoCert.cert_bellman_subcase_b_low
  intro x y hx0 hxy hy16 hy12
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_one, Nat.cast_ofNat, div_one] at htree
  have hy_pos : 0 < y := by linarith
  set u := (x / y) ^ ((1 : ℝ) / 4)
  have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg hx0 hy_pos.le) _
  have hu1 : u ≤ 1 := Real.rpow_le_one (div_nonneg hx0 hy_pos.le) ((div_le_one hy_pos).mpr hxy) (by norm_num)
  have huxy : u ^ 4 * y = x := by
    dsimp [u]
    rw [rpow_14_pow4 (div_nonneg hx0 hy_pos.le)]
    exact div_mul_cancel₀ x hy_pos.ne'
  have hres := htree u y (by linarith) hu1 hy16 hy12 hu0
  rwa [huxy] at hres

noncomputable def B1negDerivY (x y : ℝ) : ℝ :=
  let t := 1 - (y - x) / 2
  f1Real t * f1Deriv t + ((f1Real x + f1Real y) / 2) * f1Deriv y - (1 - (x + y) / 2)

lemma hasDerivAt_neg_B1_y {x y : ℝ} (ht : 0 < 1 - (y - x) / 2) (hy : 0 < y) :
    HasDerivAt (fun y' => -B1_fn x y') (B1negDerivY x y) y := by
  have ht_d : HasDerivAt (fun y' => 1 - (y' - x) / 2) (-(1 / 2 : ℝ)) y :=
    hasDerivAt_eq_deriv
      ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).sub (hasDerivAt_const y x)).div_const 2))
      (by ring)
  have hft_d : HasDerivAt (fun y' => f1Real (1 - (y' - x) / 2))
      (f1Deriv (1 - (y - x) / 2) * (-(1 / 2 : ℝ))) y := by
    have h := (hasDerivAt_f1Real ht).comp y ht_d
    simpa only [Function.comp_def] using h
  have hftsq_d : HasDerivAt (fun y' => (f1Real (1 - (y' - x) / 2)) ^ 2)
      (2 * f1Real (1 - (y - x) / 2) * (f1Deriv (1 - (y - x) / 2) * (-(1 / 2 : ℝ)))) y :=
    hasDerivAt_eq_deriv (hft_d.fun_pow 2) (by norm_num)
  have hs_d : HasDerivAt (fun y' => 1 - (x + y') / 2) (-(1 / 2 : ℝ)) y :=
    hasDerivAt_eq_deriv
      ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_const y x).add (hasDerivAt_id y)).div_const 2))
      (by ring)
  have hssq_d : HasDerivAt (fun y' => (1 - (x + y') / 2) ^ 2)
      (2 * (1 - (x + y) / 2) * (-(1 / 2 : ℝ))) y :=
    hasDerivAt_eq_deriv (hs_d.fun_pow 2) (by norm_num)
  have havg_d : HasDerivAt (fun y' => (f1Real x + f1Real y') / 2) ((1 / 2 : ℝ) * f1Deriv y) y :=
    hasDerivAt_eq_deriv (((hasDerivAt_const y (f1Real x)).add (hasDerivAt_f1Real hy)).div_const 2) (by ring)
  have havgsq_d : HasDerivAt (fun y' => ((f1Real x + f1Real y') / 2) ^ 2)
      (2 * ((f1Real x + f1Real y) / 2) * ((1 / 2 : ℝ) * f1Deriv y)) y :=
    hasDerivAt_eq_deriv (havg_d.fun_pow 2) (by norm_num)
  have hB1 := (hftsq_d.sub hssq_d).sub havgsq_d
  have hneg := hB1.neg
  unfold B1_fn B1negDerivY
  exact hasDerivAt_eq_deriv hneg (by ring)

private lemma f1Deriv_scaled_20 {z : ℝ} (hz : 0 < z) :
    20 * z ^ ((1 : ℝ) / 4) * f1Deriv z = 21 - 16 * z ^ ((5 : ℝ) / 4) := by
  unfold f1Deriv
  have h0 : z ^ ((1 : ℝ) / 4) * z ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hz]; norm_num
  have h5 : z ^ ((1 : ℝ) / 4) * z = z ^ ((5 : ℝ) / 4) := by
    conv_lhs => rhs; rw [← Real.rpow_one z]
    rw [← Real.rpow_add hz]; norm_num
  calc 20 * z ^ ((1 : ℝ) / 4) * ((21 / 20 : ℝ) * z ^ (-(1 : ℝ) / 4) - (4 / 5 : ℝ) * z)
      = 21 * (z ^ ((1 : ℝ) / 4) * z ^ (-(1 : ℝ) / 4)) - 16 * (z ^ ((1 : ℝ) / 4) * z) := by ring
    _ = 21 - 16 * z ^ ((5 : ℝ) / 4) := by rw [h0, h5]; ring

private lemma predBellmanSubcaseBHigh_leaf_sound {bu by_ : Ball48}
    (hpred : MflConj39SmallRhoCert.predBellmanSubcaseBHigh bu by_ = true)
    {u y : ℝ} (hu : bu.contains u) (hy : by_.contains y)
    (hu0 : 0 ≤ u) (hy_pos : 0 < y) (ht_pos : 0 < 1 - (y - u ^ 4 * y) / 2) :
    0 < B1negDerivY (u ^ 4 * y) y := by
  unfold MflConj39SmallRhoCert.predBellmanSubcaseBHigh at hpred
  dsimp only at hpred
  set one := Ball48.ofInt 1
  set half := Ball48.ofRat 1 2
  set b := Ball48.sqrt (Ball48.sqrt by_)
  set a := Ball48.mul bu b
  set x := Ball48.sq (Ball48.sq a)
  set t := Ball48.sub one (Ball48.mul half (Ball48.sub by_ x))
  set s := Ball48.sub one (Ball48.mul half (Ball48.add x by_))
  set t14 := Ball48.sqrt (Ball48.sqrt t)
  set t54 := Ball48.mul t t14
  set y54 := Ball48.mul by_ b
  set ft := MflConj39SmallRhoCert.fPoly t14
  set avg := Ball48.mul half (Ball48.add (MflConj39SmallRhoCert.fPoly a) (MflConj39SmallRhoCert.fPoly b))
  set term1 := Ball48.mul (Ball48.mul b ft) (Ball48.sub (Ball48.ofInt 21) (Ball48.mul (Ball48.ofInt 16) t54))
  set term2 := Ball48.mul (Ball48.mul t14 avg) (Ball48.sub (Ball48.ofInt 21) (Ball48.mul (Ball48.ofInt 16) y54))
  set term3 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 20) t14) b) s
  have hsubOk := Ball48.ok_of_isPos hpred
  have hadd12Ok := (Ball48.ok_of_sub hsubOk).1
  have hterm3Ok := (Ball48.ok_of_sub hsubOk).2
  have hterm1Ok := (Ball48.ok_of_add hadd12Ok).1
  have hterm2Ok := (Ball48.ok_of_add hadd12Ok).2
  have hbftOk := (Ball48.ok_of_mul hterm1Ok).1
  have hfac1Ok := (Ball48.ok_of_mul hterm1Ok).2
  have ht14avgOk := (Ball48.ok_of_mul hterm2Ok).1
  have hfac2Ok := (Ball48.ok_of_mul hterm2Ok).2
  have hsOk := (Ball48.ok_of_mul hterm3Ok).2
  have hmulHalfSOk := (Ball48.ok_of_sub hsOk).2
  have hxyAddOk := (Ball48.ok_of_mul hmulHalfSOk).2
  have hxOk := (Ball48.ok_of_add hxyAddOk).1
  have ha2Ok := Ball48.ok_of_sq hxOk
  have haOk := Ball48.ok_of_sq ha2Ok
  have hbOk := (Ball48.ok_of_mul haOk).2
  have hb12Ok := Ball48.ok_of_sqrt hbOk
  have ht54Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hfac1Ok).2).2
  have htOk := (Ball48.ok_of_mul ht54Ok).1
  have ht14Ok := (Ball48.ok_of_mul ht54Ok).2
  have ht12Ok := Ball48.ok_of_sqrt ht14Ok
  have hy54Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hfac2Ok).2).2
  have hftOk := (Ball48.ok_of_mul hbftOk).2
  have havgOk := (Ball48.ok_of_mul ht14avgOk).2
  have haddPolyOk := (Ball48.ok_of_mul havgOk).2
  have hPolyAOk := (Ball48.ok_of_add haddPolyOk).1
  have hPolyBOk := (Ball48.ok_of_add haddPolyOk).2
  have hmulHalfTOk := (Ball48.ok_of_sub htOk).2
  have hyxSubOk := (Ball48.ok_of_mul hmulHalfTOk).2
  have hs1 := Ball48.sqrt_sound hy hb12Ok
  have hs2 := Ball48.sqrt_sound hs1.2 hbOk
  set bR := Real.sqrt (Real.sqrt y)
  have hbR0 : 0 ≤ bR := Real.sqrt_nonneg _
  have hbR_eq : bR = y ^ ((1 : ℝ) / 4) := by
    dsimp [bR]; simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hs1.1]; norm_num
  have hbR4 : bR ^ 4 = y := by rw [hbR_eq]; exact rpow_14_pow4 hs1.1
  have ca := Ball48.mul_sound hu hs2.2 haOk
  set aR := u * bR
  have haR0 : 0 ≤ aR := mul_nonneg hu0 hbR0
  have haR4 : aR ^ 4 = u ^ 4 * y := by dsimp [aR]; rw [mul_pow, hbR4]
  have ca2 : (Ball48.sq a).contains (aR ^ 2) := by simpa [pow_two] using Ball48.sq_sound ca ha2Ok
  have cx : x.contains (u ^ 4 * y) := by
    simpa [show aR ^ 2 * aR ^ 2 = aR ^ 4 by ring, haR4] using Ball48.sq_sound ca2 hxOk
  have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_sub hsOk).1
  have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hmulHalfSOk).1).2
  set tR := 1 - (y - u ^ 4 * y) / 2
  set sR := 1 - (u ^ 4 * y + y) / 2
  have ct : t.contains tR := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.sub_sound hy cx hyxSubOk) hmulHalfTOk) htOk
    simpa [tR, div_eq_mul_inv, mul_comm] using h
  have cs : s.contains sR := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.add_sound cx hy hxyAddOk) hmulHalfSOk) hsOk
    simpa [sR, div_eq_mul_inv, mul_comm] using h
  have hts1 := Ball48.sqrt_sound ct ht12Ok
  have hts2 := Ball48.sqrt_sound hts1.2 ht14Ok
  set t14R := Real.sqrt (Real.sqrt tR)
  have ht14R0 : 0 ≤ t14R := Real.sqrt_nonneg _
  have ht14R_eq : t14R = tR ^ ((1 : ℝ) / 4) := by
    dsimp [t14R]; simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hts1.1]; norm_num
  have ht14R4 : t14R ^ 4 = tR := by rw [ht14R_eq]; exact rpow_14_pow4 hts1.1
  have ct54 : t54.contains (tR ^ ((5 : ℝ) / 4)) := by
    have h := Ball48.mul_sound ct hts2.2 ht54Ok
    rw [rpow_54_eq hts1.1] at h
    exact h
  have cy54 : y54.contains (y ^ ((5 : ℝ) / 4)) := by
    have h := Ball48.mul_sound hy hs2.2 hy54Ok
    rw [rpow_54_eq hs1.1] at h
    exact h
  have cft : ft.contains (f1Real tR) := by
    rw [← ht14R4]; exact f1Poly_v1_sound_pow4 ht14R0 hts2.2 hftOk
  have cfa : (MflConj39SmallRhoCert.fPoly a).contains (f1Real (u ^ 4 * y)) := by
    rw [← haR4]; exact f1Poly_v1_sound_pow4 haR0 ca hPolyAOk
  have cfb : (MflConj39SmallRhoCert.fPoly b).contains (f1Real y) := by
    rw [← hbR4]; exact f1Poly_v1_sound_pow4 hbR0 hs2.2 hPolyBOk
  have cavg : avg.contains ((f1Real (u ^ 4 * y) + f1Real y) / 2) := by
    have h := Ball48.mul_sound cHalf (Ball48.add_sound cfa cfb haddPolyOk) havgOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have c21a := Ball48.ofInt_sound 21 (Ball48.ok_of_sub hfac1Ok).1
  have c16a := Ball48.ofInt_sound 16 (Ball48.ok_of_mul (Ball48.ok_of_sub hfac1Ok).2).1
  have c21b := Ball48.ofInt_sound 21 (Ball48.ok_of_sub hfac2Ok).1
  have c16b := Ball48.ofInt_sound 16 (Ball48.ok_of_mul (Ball48.ok_of_sub hfac2Ok).2).1
  have c20 := Ball48.ofInt_sound 20 (Ball48.ok_of_mul (Ball48.ok_of_mul (Ball48.ok_of_mul hterm3Ok).1).1).1
  have cterm1 : term1.contains (bR * f1Real tR * (21 - 16 * tR ^ ((5 : ℝ) / 4))) := by
    have h1 := Ball48.mul_sound hs2.2 cft hbftOk
    have h2 := Ball48.sub_sound c21a (Ball48.mul_sound c16a ct54 (Ball48.ok_of_sub hfac1Ok).2) hfac1Ok
    have h := Ball48.mul_sound h1 h2 hterm1Ok
    convert h using 1
  have cterm2 : term2.contains (t14R * ((f1Real (u ^ 4 * y) + f1Real y) / 2) * (21 - 16 * y ^ ((5 : ℝ) / 4))) := by
    have h1 := Ball48.mul_sound hts2.2 cavg ht14avgOk
    have h2 := Ball48.sub_sound c21b (Ball48.mul_sound c16b cy54 (Ball48.ok_of_sub hfac2Ok).2) hfac2Ok
    have h := Ball48.mul_sound h1 h2 hterm2Ok
    convert h using 1
  have cterm3 : term3.contains (20 * t14R * bR * sR) := by
    have hm1 := (Ball48.ok_of_mul hterm3Ok).1
    have hm2 := (Ball48.ok_of_mul hm1).1
    have h := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound c20 hts2.2 hm2) hs2.2 hm1) cs hterm3Ok
    convert h using 1
  have hpos := Ball48.isPos_sound hpred
    (Ball48.sub_sound (Ball48.add_sound cterm1 cterm2 hadd12Ok) cterm3 hsubOk)
  have ht_d : 20 * t14R * f1Deriv tR = 21 - 16 * tR ^ ((5 : ℝ) / 4) := by
    rw [ht14R_eq]; exact f1Deriv_scaled_20 ht_pos
  have hy_d : 20 * bR * f1Deriv y = 21 - 16 * y ^ ((5 : ℝ) / 4) := by
    rw [hbR_eq]; exact f1Deriv_scaled_20 hy_pos
  have hscale : bR * f1Real tR * (21 - 16 * tR ^ ((5 : ℝ) / 4)) +
      t14R * ((f1Real (u ^ 4 * y) + f1Real y) / 2) * (21 - 16 * y ^ ((5 : ℝ) / 4)) -
      20 * t14R * bR * sR =
      (20 * t14R * bR) * B1negDerivY (u ^ 4 * y) y := by
    rw [← ht_d, ← hy_d]
    unfold B1negDerivY
    dsimp only [tR, sR]
    ring
  rw [hscale] at hpos
  have ht14R_pos : 0 < t14R := by rw [ht14R_eq]; positivity
  have hbR_pos : 0 < bR := by rw [hbR_eq]; positivity
  have hfac_pos : 0 < 20 * t14R * bR := by positivity
  by_contra hle
  push Not at hle
  have h1 := mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hle
  linarith

theorem subcase_b_high_deriv :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → 1 / 2 ≤ y → y ≤ 1 → 0 < B1negDerivY x y := by
  have htree := smallRhoV1_verifySplitTree2D_sound MflConj39SmallRhoCert.predBellmanSubcaseBHigh
    (fun u y => 0 ≤ u → 0 < y → 0 < 1 - (y - u ^ 4 * y) / 2 → 0 < B1negDerivY (u ^ 4 * y) y)
    (fun _ _ hp _ _ hu hy hu0 hypos htpos => predBellmanSubcaseBHigh_leaf_sound hp hu hy hu0 hypos htpos)
    0 1 1 1 1 2 1 1 MflConj39SmallRhoCert.treeBellmanSubcaseBHigh
    MflConj39SmallRhoCert.cert_bellman_subcase_b_high
  intro x y hx0 hxy hy12 hy1
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_one, Nat.cast_ofNat, div_one] at htree
  have hy_pos : 0 < y := by linarith
  set u := (x / y) ^ ((1 : ℝ) / 4)
  have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg hx0 hy_pos.le) _
  have hu1 : u ≤ 1 := Real.rpow_le_one (div_nonneg hx0 hy_pos.le) ((div_le_one hy_pos).mpr hxy) (by norm_num)
  have huxy : u ^ 4 * y = x := by
    dsimp [u]
    rw [rpow_14_pow4 (div_nonneg hx0 hy_pos.le)]
    exact div_mul_cancel₀ x hy_pos.ne'
  have ht_pos : 0 < 1 - (y - x) / 2 := by linarith
  have hres := htree u y (by linarith) hu1 hy12 hy1 hu0 hy_pos (by rwa [huxy])
  rwa [huxy] at hres

theorem subcase_b_high :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → 1 / 2 ≤ y → y ≤ 1 → 0 ≤ B1_fn x y := by
  intro x y₀ hx0 hxy₀ hy12 hy1
  have hmono : MonotoneOn (fun y => -B1_fn x y) (Set.Icc y₀ 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc y₀ 1)
    · intro y hy
      have hy_pos : 0 < y := by linarith [hy.1]
      have ht_pos : 0 < 1 - (y - x) / 2 := by linarith [hy.2]
      exact (hasDerivAt_neg_B1_y ht_pos hy_pos).continuousAt.continuousWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hy_pos : 0 < y := by linarith [hy'.1]
      have ht_pos : 0 < 1 - (y - x) / 2 := by linarith [hy'.2]
      exact (hasDerivAt_neg_B1_y ht_pos hy_pos).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hy_pos : 0 < y := by linarith [hy'.1]
      have ht_pos : 0 < 1 - (y - x) / 2 := by linarith [hy'.2]
      rw [(hasDerivAt_neg_B1_y ht_pos hy_pos).deriv]
      exact (subcase_b_high_deriv x y hx0 (by linarith [hy'.1]) (by linarith [hy'.1]) hy'.2).le
  have hle : -B1_fn x y₀ ≤ -B1_fn x 1 :=
    hmono (Set.left_mem_Icc.mpr hy1) (Set.right_mem_Icc.mpr hy1) hy1
  have hB1_1 : 0 ≤ B1_fn x 1 := by
    have hsubA := f1_bellman_subcase_a x 1 hx0 (by linarith [hxy₀]) (by norm_num) (by norm_num)
    unfold B1_fn
    have h1 : 1 - (1 - x) / 2 = (x + 1) / 2 := by ring
    have h2 : (1 - (x + 1) / 2) ^ 2 = ((1 - x) / 2) ^ 2 := by ring
    rw [h1, h2]
    linarith
  linarith

private lemma f1Real_ge_one_minus_third_on_tail {t : ℝ} (htlo : 31 / 32 ≤ t) (hthi : t ≤ 1) :
    1 - (1 - t) / 3 ≤ f1Real t := by
  let g : ℝ → ℝ := fun s => 1 - (1 - s) / 3 - f1Real s
  have hg1 : g 1 = 0 := by dsimp [g]; norm_num
  have hderiv : ∀ s ∈ Set.Icc (31 / 32 : ℝ) 1, HasDerivAt g (1 / 3 - f1Deriv s) s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 : HasDerivAt (fun r => 1 - (1 - r) / 3) (1 / 3 : ℝ) s := by
      have h := (hasDerivAt_const s (1 : ℝ)).sub
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const 3)
      convert h using 1
      · ext r; simp
      · norm_num
    exact h1.sub (hasDerivAt_f1Real hs0)
  have hmono : MonotoneOn g (Set.Icc (31 / 32 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (31 / 32 : ℝ) 1)
    · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs; exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hs0 : 0 < s := by linarith [hs'.1]
      rw [(hderiv s hs').deriv]
      have hsm14 : s ^ (-(1 : ℝ) / 4) ≤ 33 / 32 := by
        have hs14_lo : (32 / 33 : ℝ) ≤ s ^ ((1 : ℝ) / 4) := by
          have hpow : (32 / 33 : ℝ) ^ (4 : ℕ) ≤ 31 / 32 := by norm_num
          have hle : (32 / 33 : ℝ) ^ (4 : ℕ) ≤ s := by linarith [hs'.1]
          have heq : (32 / 33 : ℝ) = ((32 / 33 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast (32 / 33 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [heq]
          exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 32 / 33) hs14_lo
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hs0.le]
        have h33 : (32 / 33 : ℝ)⁻¹ = 33 / 32 := by norm_num
        linarith
      unfold f1Deriv
      linarith [hs'.1]
  have hle : g t ≤ g 1 := hmono ⟨htlo, hthi⟩ (Set.right_mem_Icc.mpr (by norm_num)) hthi
  dsimp [g] at hle hg1
  linarith [hg1]

theorem subcase_b_corner :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 16 → 0 ≤ B1_fn x y := by
  intro x y hx0 hxy hy16
  set t := 1 - (y - x) / 2
  set s := 1 - (x + y) / 2
  have htlo : 31 / 32 ≤ t := by dsimp [t]; linarith
  have hthi : t ≤ 1 := by dsimp [t]; linarith
  have hft : 1 - (1 - t) / 3 ≤ f1Real t := f1Real_ge_one_minus_third_on_tail htlo hthi
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hfts_sum : 15 / 8 ≤ f1Real t + s := by dsimp [t, s] at hft ⊢; linarith
  have hfts_diff : y / 3 ≤ f1Real t - s := by dsimp [t, s] at hft ⊢; linarith
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hsq_diff : 5 / 8 * y ≤ (f1Real t) ^ 2 - s ^ 2 := by
    have hmul := mul_le_mul hfts_sum hfts_diff (by positivity) (by linarith [hfts_sum])
    have hsq : (f1Real t + s) * (f1Real t - s) = (f1Real t) ^ 2 - s ^ 2 := by ring
    linarith
  have hfx_nn : 0 ≤ f1Real x := f1Real_nonneg hx0 (by linarith)
  have hfy_nn : 0 ≤ f1Real y := f1Real_nonneg hy0 (by linarith)
  have hfx_ub : f1Real x ≤ (7 / 5 : ℝ) * y ^ ((3 : ℝ) / 4) := by
    have h1 := f1Real_le_upper hx0
    have h2 : x ^ ((3 : ℝ) / 4) ≤ y ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hxy (by norm_num)
    linarith
  have hfy_ub : f1Real y ≤ (7 / 5 : ℝ) * y ^ ((3 : ℝ) / 4) := f1Real_le_upper hy0
  have havg_nn : 0 ≤ (f1Real x + f1Real y) / 2 := by linarith
  have havg_ub : (f1Real x + f1Real y) / 2 ≤ (7 / 5 : ℝ) * y ^ ((3 : ℝ) / 4) := by linarith
  have hy12 : y ^ ((1 : ℝ) / 2) ≤ 1 / 4 := by
    have h12 : y ^ ((1 : ℝ) / 2) = Real.sqrt y := (Real.sqrt_eq_rpow y).symm
    rw [h12]
    calc Real.sqrt y ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  have havg2_ub : ((f1Real x + f1Real y) / 2) ^ 2 ≤ 5 / 8 * y := by
    have hsq : ((f1Real x + f1Real y) / 2) ^ 2 ≤ ((7 / 5 : ℝ) * y ^ ((3 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ havg_nn havg_ub 2
    have hpow32 : ((7 / 5 : ℝ) * y ^ ((3 : ℝ) / 4)) ^ 2 = (49 / 25 : ℝ) * (y * y ^ ((1 : ℝ) / 2)) := by
      have h34 : (y ^ ((3 : ℝ) / 4)) ^ 2 = y ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy0]; norm_num
      have hsplit : y ^ ((3 : ℝ) / 2) = y * y ^ ((1 : ℝ) / 2) := by
        conv_rhs => lhs; rw [← Real.rpow_one y]
        rcases eq_or_lt_of_le hy0 with rfl | hy_pos
        · simp [Real.zero_rpow]
        · rw [← Real.rpow_add hy_pos]; norm_num
      rw [mul_pow, h34, hsplit]; norm_num
    have h1 : (49 / 25 : ℝ) * (y * y ^ ((1 : ℝ) / 2)) ≤ (49 / 25 : ℝ) * (y * (1 / 4)) := by
      gcongr
    linarith
  unfold B1_fn
  change 0 ≤ (f1Real t) ^ 2 - s ^ 2 - ((f1Real x + f1Real y) / 2) ^ 2
  linarith

theorem f1_bellman_subcase_b :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      (f1Real (1 - (y - x) / 2)) ^ 2 ≥ (1 - (x + y) / 2) ^ 2 + ((f1Real x + f1Real y) / 2) ^ 2 := by
  intro x y hx0 hxy hy1
  have hB : 0 ≤ B1_fn x y := by
    by_cases hy16 : y ≤ 1 / 16
    · exact subcase_b_corner x y hx0 hxy hy16
    · by_cases hy12 : y ≤ 1 / 2
      · exact (subcase_b_low x y hx0 hxy (le_of_not_ge hy16) hy12).le
      · exact subcase_b_high x y hx0 hxy (le_of_not_ge hy12) hy1
  unfold B1_fn at hB
  linarith

theorem f1_bellman_two_point :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ((f1Real ((x + y) / 2)) / 2) ^ 2 ≥
        (((f1Real x / 2 + f1Real y / 2) / 2)) ^ 2 + ((y - x) / 4) ^ 2 := by
  intro x y hx0 hx1 hy0 hy1
  have h := f1_bellman_subcase_a x y hx0 hx1 hy0 hy1
  have h1 : ((f1Real ((x + y) / 2)) / 2) ^ 2 = (f1Real ((x + y) / 2)) ^ 2 / 4 := by ring
  have h2 : (((f1Real x / 2 + f1Real y / 2) / 2)) ^ 2 + ((y - x) / 4) ^ 2 =
      (((f1Real x + f1Real y) / 2) ^ 2 + ((y - x) / 2) ^ 2) / 4 := by ring
  rw [h1, h2]
  linarith

/-! ## Composite Bellman Supersolution `psiAlg` -/

noncomputable def psiAlg1 (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f1Real (2 * min c (1 - c))

noncomputable def psiAlg2 (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f2Real (2 * min c (1 - c))

noncomputable def psiAlg (c : ℝ) : ℝ :=
  min (psiAlg1 c) (psiAlg2 c)

lemma psiAlg1_symm (c : ℝ) : psiAlg1 (1 - c) = psiAlg1 c := by
  unfold psiAlg1
  rw [sub_sub_cancel, min_comm]

lemma psiAlg2_symm (c : ℝ) : psiAlg2 (1 - c) = psiAlg2 c := by
  unfold psiAlg2
  rw [sub_sub_cancel, min_comm]

theorem psiAlg_symm (c : ℝ) : psiAlg (1 - c) = psiAlg c := by
  unfold psiAlg
  rw [psiAlg1_symm, psiAlg2_symm]

@[simp] theorem psiAlg_zero : psiAlg 0 = 0 := by
  unfold psiAlg psiAlg1 psiAlg2
  norm_num

@[simp] theorem psiAlg_one : psiAlg 1 = 0 := by
  rw [show (1 : ℝ) = 1 - 0 by norm_num, psiAlg_symm, psiAlg_zero]

@[simp] theorem psiAlg_half : psiAlg (1 / 2) = 1 / 2 := by
  unfold psiAlg psiAlg1 psiAlg2
  norm_num

lemma psiAlg1_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ psiAlg1 c := by
  unfold psiAlg1
  have hm0 : 0 ≤ 2 * min c (1 - c) := by
    have : 0 ≤ min c (1 - c) := le_min hc0 (by linarith)
    linarith
  have hm1 : 2 * min c (1 - c) ≤ 1 := by
    rcases le_total c (1 - c) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  exact mul_nonneg (by norm_num) (f1Real_nonneg hm0 hm1)

lemma psiAlg2_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ psiAlg2 c := by
  unfold psiAlg2
  have hm0 : 0 ≤ 2 * min c (1 - c) := by
    have : 0 ≤ min c (1 - c) := le_min hc0 (by linarith)
    linarith
  have hm1 : 2 * min c (1 - c) ≤ 1 := by
    rcases le_total c (1 - c) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  exact mul_nonneg (by norm_num) (f2Real_nonneg hm0 hm1)

theorem psiAlg_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ psiAlg c :=
  le_min (psiAlg1_nonneg hc0 hc1) (psiAlg2_nonneg hc0 hc1)

private lemma f1Real_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (f1Real t) ^ 2 ≤ t * (2 - t) := by
  set a := t ^ ((1 : ℝ) / 4)
  have ha0 : 0 ≤ a := Real.rpow_nonneg ht0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one ht0 ht1 (by norm_num)
  rw [← rpow_14_pow4 ht0, f1Real_pow4 ha0]
  have h1ma : 0 ≤ 1 - a := by linarith
  have h1ma4 : 0 ≤ 1 - a ^ 4 := by
    have : a ^ 4 ≤ 1 := pow_le_one₀ ha0 ha1
    linarith
  have h1ma5 : 0 ≤ 1 - a ^ 5 := by
    have : a ^ 5 ≤ 1 := pow_le_one₀ ha0 ha1
    linarith
  have ha_poly : 0 ≤ (1 - a) * (24 * (1 - a ^ 4) + 24 * (1 - a ^ 5) + 24 * a * (1 - a ^ 5) +
      2 + 26 * a + a ^ 2 + a ^ 3 + 4 * a ^ 7 + 4 * a ^ 8 + 4 * a ^ 9 + 4 * a ^ 10 + 4 * a ^ 11) := by
    have hq : 0 ≤ 24 * (1 - a ^ 4) + 24 * (1 - a ^ 5) + 24 * a * (1 - a ^ 5) +
        2 + 26 * a + a ^ 2 + a ^ 3 + 4 * a ^ 7 + 4 * a ^ 8 + 4 * a ^ 9 + 4 * a ^ 10 + 4 * a ^ 11 := by
      have h7 : 0 ≤ a ^ 7 := pow_nonneg ha0 7
      have h8 : 0 ≤ a ^ 8 := pow_nonneg ha0 8
      have h9 : 0 ≤ a ^ 9 := pow_nonneg ha0 9
      have h10 : 0 ≤ a ^ 10 := pow_nonneg ha0 10
      have h11 : 0 ≤ a ^ 11 := pow_nonneg ha0 11
      have ha6 : 0 ≤ a * (1 - a ^ 5) := mul_nonneg ha0 h1ma5
      nlinarith [sq_nonneg a, pow_nonneg ha0 3]
    exact mul_nonneg h1ma hq
  have ha4 : 0 ≤ a ^ 4 := pow_nonneg ha0 4
  have hprod : 0 ≤ a ^ 4 * (50 - 25 * a ^ 4 - 49 * a ^ 2 + 28 * a ^ 7 - 4 * a ^ 12) := by
    have heq : 50 - 25 * a ^ 4 - 49 * a ^ 2 + 28 * a ^ 7 - 4 * a ^ 12 =
        (1 - a) * (24 * (1 - a ^ 4) + 24 * (1 - a ^ 5) + 24 * a * (1 - a ^ 5) +
        2 + 26 * a + a ^ 2 + a ^ 3 + 4 * a ^ 7 + 4 * a ^ 8 + 4 * a ^ 9 + 4 * a ^ 10 + 4 * a ^ 11) := by
      ring
    rw [heq]
    exact mul_nonneg ha4 ha_poly
  linarith

theorem psiAlg_sq_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (psiAlg c) ^ 2 ≤ c * (1 - c) := by
  have hle1 : (psiAlg c) ^ 2 ≤ (psiAlg1 c) ^ 2 :=
    pow_le_pow_left₀ (psiAlg_nonneg hc0 hc1) (min_le_left _ _) 2
  suffices h1 : (psiAlg1 c) ^ 2 ≤ c * (1 - c) from hle1.trans h1
  rcases le_total c (1 / 2) with hc12 | hc12
  · unfold psiAlg1
    rw [min_eq_left (by linarith)]
    have ht0 : 0 ≤ 2 * c := by linarith
    have ht1 : 2 * c ≤ 1 := by linarith
    have hf := f1Real_sq_le ht0 ht1
    have hsq : ((1 / 2 : ℝ) * f1Real (2 * c)) ^ 2 = (f1Real (2 * c)) ^ 2 / 4 := by ring
    have hrhs : 2 * c * (2 - 2 * c) / 4 = c * (1 - c) := by ring
    linarith
  · rw [← psiAlg1_symm]
    unfold psiAlg1
    rw [min_eq_left (by linarith)]
    have ht0 : 0 ≤ 2 * (1 - c) := by linarith
    have ht1 : 2 * (1 - c) ≤ 1 := by linarith
    have hf := f1Real_sq_le ht0 ht1
    have hsq : ((1 / 2 : ℝ) * f1Real (2 * (1 - c))) ^ 2 = (f1Real (2 * (1 - c))) ^ 2 / 4 := by ring
    have hrhs : 2 * (1 - c) * (2 - 2 * (1 - c)) / 4 = c * (1 - c) := by ring
    linarith

private lemma psiAlg1_bellman_ordered {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ((psiAlg1 x + psiAlg1 y) / 2) ^ 2 + ((y - x) / 2) ^ 2 ≤ (psiAlg1 ((x + y) / 2)) ^ 2 := by
  by_cases hy12 : y ≤ 1 / 2
  · have hsub := f1_bellman_subcase_a (2 * x) (2 * y) (by linarith) (by linarith) (by linarith) (by linarith)
    have hx_eq : psiAlg1 x = (1 / 2 : ℝ) * f1Real (2 * x) := by
      unfold psiAlg1; rw [min_eq_left (by linarith)]
    have hy_eq : psiAlg1 y = (1 / 2 : ℝ) * f1Real (2 * y) := by
      unfold psiAlg1; rw [min_eq_left (by linarith)]
    have hm_eq : psiAlg1 ((x + y) / 2) = (1 / 2 : ℝ) * f1Real ((2 * x + 2 * y) / 2) := by
      unfold psiAlg1
      rw [min_eq_left (by linarith)]
      congr 2; ring
    rw [hx_eq, hy_eq, hm_eq]
    have h1 : ((1 / 2 : ℝ) * f1Real ((2 * x + 2 * y) / 2)) ^ 2 =
        (f1Real ((2 * x + 2 * y) / 2)) ^ 2 / 4 := by ring
    have h2 : (((1 / 2 : ℝ) * f1Real (2 * x) + (1 / 2 : ℝ) * f1Real (2 * y)) / 2) ^ 2 +
        ((y - x) / 2) ^ 2 =
        (((f1Real (2 * x) + f1Real (2 * y)) / 2) ^ 2 + ((2 * y - 2 * x) / 2) ^ 2) / 4 := by ring
    rw [h1, h2]
    linarith
  · by_cases hx12 : 1 / 2 ≤ x
    · have hsub := f1_bellman_subcase_a (2 * (1 - x)) (2 * (1 - y))
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hx_eq : psiAlg1 x = (1 / 2 : ℝ) * f1Real (2 * (1 - x)) := by
        unfold psiAlg1; rw [min_eq_right (by linarith)]
      have hy_eq : psiAlg1 y = (1 / 2 : ℝ) * f1Real (2 * (1 - y)) := by
        unfold psiAlg1; rw [min_eq_right (by linarith)]
      have hm_eq : psiAlg1 ((x + y) / 2) = (1 / 2 : ℝ) * f1Real ((2 * (1 - x) + 2 * (1 - y)) / 2) := by
        unfold psiAlg1
        rw [min_eq_right (by linarith)]
        congr 2; ring
      rw [hx_eq, hy_eq, hm_eq]
      have h1 : ((1 / 2 : ℝ) * f1Real ((2 * (1 - x) + 2 * (1 - y)) / 2)) ^ 2 =
          (f1Real ((2 * (1 - x) + 2 * (1 - y)) / 2)) ^ 2 / 4 := by ring
      have h2 : (((1 / 2 : ℝ) * f1Real (2 * (1 - x)) + (1 / 2 : ℝ) * f1Real (2 * (1 - y))) / 2) ^ 2 +
          ((y - x) / 2) ^ 2 =
          (((f1Real (2 * (1 - x)) + f1Real (2 * (1 - y))) / 2) ^ 2 +
            ((2 * (1 - y) - 2 * (1 - x)) / 2) ^ 2) / 4 := by ring
      rw [h1, h2]
      linarith
    · have hx12' : x ≤ 1 / 2 := le_of_not_ge hx12
      have hy12' : 1 / 2 ≤ y := le_of_not_ge hy12
      have hx_eq : psiAlg1 x = (1 / 2 : ℝ) * f1Real (2 * x) := by
        unfold psiAlg1; rw [min_eq_left (by linarith)]
      have hy_eq : psiAlg1 y = (1 / 2 : ℝ) * f1Real (2 * (1 - y)) := by
        unfold psiAlg1; rw [min_eq_right (by linarith)]
      rcases le_total (x + y) 1 with hsum | hsum
      · have hsub := f1_bellman_subcase_b (2 * x) (2 * (1 - y))
          (by linarith) (by linarith) (by linarith)
        have hm_eq : psiAlg1 ((x + y) / 2) =
            (1 / 2 : ℝ) * f1Real (1 - (2 * (1 - y) - 2 * x) / 2) := by
          unfold psiAlg1
          rw [min_eq_left (by linarith)]
          congr 2; ring
        rw [hx_eq, hy_eq, hm_eq]
        have h1 : ((1 / 2 : ℝ) * f1Real (1 - (2 * (1 - y) - 2 * x) / 2)) ^ 2 =
            (f1Real (1 - (2 * (1 - y) - 2 * x) / 2)) ^ 2 / 4 := by ring
        have h2 : (((1 / 2 : ℝ) * f1Real (2 * x) + (1 / 2 : ℝ) * f1Real (2 * (1 - y))) / 2) ^ 2 +
            ((y - x) / 2) ^ 2 =
            ((1 - (2 * x + 2 * (1 - y)) / 2) ^ 2 +
              ((f1Real (2 * x) + f1Real (2 * (1 - y))) / 2) ^ 2) / 4 := by ring
        rw [h1, h2]
        linarith
      · have hsub := f1_bellman_subcase_b (2 * (1 - y)) (2 * x)
          (by linarith) (by linarith) (by linarith)
        have hm_eq : psiAlg1 ((x + y) / 2) =
            (1 / 2 : ℝ) * f1Real (1 - (2 * x - 2 * (1 - y)) / 2) := by
          unfold psiAlg1
          rw [min_eq_right (by linarith)]
          congr 2; ring
        rw [hx_eq, hy_eq, hm_eq]
        have h1 : ((1 / 2 : ℝ) * f1Real (1 - (2 * x - 2 * (1 - y)) / 2)) ^ 2 =
            (f1Real (1 - (2 * x - 2 * (1 - y)) / 2)) ^ 2 / 4 := by ring
        have h2 : (((1 / 2 : ℝ) * f1Real (2 * x) + (1 / 2 : ℝ) * f1Real (2 * (1 - y))) / 2) ^ 2 +
            ((y - x) / 2) ^ 2 =
            ((1 - (2 * (1 - y) + 2 * x) / 2) ^ 2 +
              ((f1Real (2 * (1 - y)) + f1Real (2 * x)) / 2) ^ 2) / 4 := by ring
        rw [h1, h2]
        linarith

private lemma psiAlg2_bellman_ordered {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ((psiAlg2 x + psiAlg2 y) / 2) ^ 2 + ((y - x) / 2) ^ 2 ≤ (psiAlg2 ((x + y) / 2)) ^ 2 := by
  by_cases hy12 : y ≤ 1 / 2
  · have hsub := f2_bellman_subcase_a (2 * x) (2 * y) (by linarith) (by linarith) (by linarith) (by linarith)
    have hx_eq : psiAlg2 x = (1 / 2 : ℝ) * f2Real (2 * x) := by
      unfold psiAlg2; rw [min_eq_left (by linarith)]
    have hy_eq : psiAlg2 y = (1 / 2 : ℝ) * f2Real (2 * y) := by
      unfold psiAlg2; rw [min_eq_left (by linarith)]
    have hm_eq : psiAlg2 ((x + y) / 2) = (1 / 2 : ℝ) * f2Real ((2 * x + 2 * y) / 2) := by
      unfold psiAlg2
      rw [min_eq_left (by linarith)]
      congr 2; ring
    rw [hx_eq, hy_eq, hm_eq]
    have h1 : ((1 / 2 : ℝ) * f2Real ((2 * x + 2 * y) / 2)) ^ 2 =
        (f2Real ((2 * x + 2 * y) / 2)) ^ 2 / 4 := by ring
    have h2 : (((1 / 2 : ℝ) * f2Real (2 * x) + (1 / 2 : ℝ) * f2Real (2 * y)) / 2) ^ 2 +
        ((y - x) / 2) ^ 2 =
        (((f2Real (2 * x) + f2Real (2 * y)) / 2) ^ 2 + ((2 * y - 2 * x) / 2) ^ 2) / 4 := by ring
    rw [h1, h2]
    linarith
  · by_cases hx12 : 1 / 2 ≤ x
    · have hsub := f2_bellman_subcase_a (2 * (1 - x)) (2 * (1 - y))
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hx_eq : psiAlg2 x = (1 / 2 : ℝ) * f2Real (2 * (1 - x)) := by
        unfold psiAlg2; rw [min_eq_right (by linarith)]
      have hy_eq : psiAlg2 y = (1 / 2 : ℝ) * f2Real (2 * (1 - y)) := by
        unfold psiAlg2; rw [min_eq_right (by linarith)]
      have hm_eq : psiAlg2 ((x + y) / 2) = (1 / 2 : ℝ) * f2Real ((2 * (1 - x) + 2 * (1 - y)) / 2) := by
        unfold psiAlg2
        rw [min_eq_right (by linarith)]
        congr 2; ring
      rw [hx_eq, hy_eq, hm_eq]
      have h1 : ((1 / 2 : ℝ) * f2Real ((2 * (1 - x) + 2 * (1 - y)) / 2)) ^ 2 =
          (f2Real ((2 * (1 - x) + 2 * (1 - y)) / 2)) ^ 2 / 4 := by ring
      have h2 : (((1 / 2 : ℝ) * f2Real (2 * (1 - x)) + (1 / 2 : ℝ) * f2Real (2 * (1 - y))) / 2) ^ 2 +
          ((y - x) / 2) ^ 2 =
          (((f2Real (2 * (1 - x)) + f2Real (2 * (1 - y))) / 2) ^ 2 +
            ((2 * (1 - y) - 2 * (1 - x)) / 2) ^ 2) / 4 := by ring
      rw [h1, h2]
      linarith
    · have hx12' : x ≤ 1 / 2 := le_of_not_ge hx12
      have hy12' : 1 / 2 ≤ y := le_of_not_ge hy12
      have hx_eq : psiAlg2 x = (1 / 2 : ℝ) * f2Real (2 * x) := by
        unfold psiAlg2; rw [min_eq_left (by linarith)]
      have hy_eq : psiAlg2 y = (1 / 2 : ℝ) * f2Real (2 * (1 - y)) := by
        unfold psiAlg2; rw [min_eq_right (by linarith)]
      rcases le_total (x + y) 1 with hsum | hsum
      · have hsub := f2_bellman_subcase_b (2 * x) (2 * (1 - y))
          (by linarith) (by linarith) (by linarith)
        have hm_eq : psiAlg2 ((x + y) / 2) =
            (1 / 2 : ℝ) * f2Real (1 - (2 * (1 - y) - 2 * x) / 2) := by
          unfold psiAlg2
          rw [min_eq_left (by linarith)]
          congr 2; ring
        rw [hx_eq, hy_eq, hm_eq]
        have h1 : ((1 / 2 : ℝ) * f2Real (1 - (2 * (1 - y) - 2 * x) / 2)) ^ 2 =
            (f2Real (1 - (2 * (1 - y) - 2 * x) / 2)) ^ 2 / 4 := by ring
        have h2 : (((1 / 2 : ℝ) * f2Real (2 * x) + (1 / 2 : ℝ) * f2Real (2 * (1 - y))) / 2) ^ 2 +
            ((y - x) / 2) ^ 2 =
            ((1 - (2 * x + 2 * (1 - y)) / 2) ^ 2 +
              ((f2Real (2 * x) + f2Real (2 * (1 - y))) / 2) ^ 2) / 4 := by ring
        rw [h1, h2]
        linarith
      · have hsub := f2_bellman_subcase_b (2 * (1 - y)) (2 * x)
          (by linarith) (by linarith) (by linarith)
        have hm_eq : psiAlg2 ((x + y) / 2) =
            (1 / 2 : ℝ) * f2Real (1 - (2 * x - 2 * (1 - y)) / 2) := by
          unfold psiAlg2
          rw [min_eq_right (by linarith)]
          congr 2; ring
        rw [hx_eq, hy_eq, hm_eq]
        have h1 : ((1 / 2 : ℝ) * f2Real (1 - (2 * x - 2 * (1 - y)) / 2)) ^ 2 =
            (f2Real (1 - (2 * x - 2 * (1 - y)) / 2)) ^ 2 / 4 := by ring
        have h2 : (((1 / 2 : ℝ) * f2Real (2 * x) + (1 / 2 : ℝ) * f2Real (2 * (1 - y))) / 2) ^ 2 +
            ((y - x) / 2) ^ 2 =
            ((1 - (2 * (1 - y) + 2 * x) / 2) ^ 2 +
              ((f2Real (2 * (1 - y)) + f2Real (2 * x)) / 2) ^ 2) / 4 := by ring
        rw [h1, h2]
        linarith

private lemma psiAlg_bellman_ordered {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ((psiAlg x + psiAlg y) / 2) ^ 2 + ((y - x) / 2) ^ 2 ≤ (psiAlg ((x + y) / 2)) ^ 2 := by
  have hx1 : x ≤ 1 := le_trans hxy hy1
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have havg_nn : 0 ≤ (psiAlg x + psiAlg y) / 2 :=
    div_nonneg (add_nonneg (psiAlg_nonneg hx0 hx1) (psiAlg_nonneg hy0 hy1)) (by norm_num)
  have h1_le : ((psiAlg x + psiAlg y) / 2) ^ 2 + ((y - x) / 2) ^ 2 ≤ (psiAlg1 ((x + y) / 2)) ^ 2 := by
    have havg1 : (psiAlg x + psiAlg y) / 2 ≤ (psiAlg1 x + psiAlg1 y) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (min_le_left _ _) (min_le_left _ _)) (by norm_num)
    have hsq1 : ((psiAlg x + psiAlg y) / 2) ^ 2 ≤ ((psiAlg1 x + psiAlg1 y) / 2) ^ 2 :=
      pow_le_pow_left₀ havg_nn havg1 2
    linarith [psiAlg1_bellman_ordered hx0 hxy hy1]
  have h2_le : ((psiAlg x + psiAlg y) / 2) ^ 2 + ((y - x) / 2) ^ 2 ≤ (psiAlg2 ((x + y) / 2)) ^ 2 := by
    have havg2 : (psiAlg x + psiAlg y) / 2 ≤ (psiAlg2 x + psiAlg2 y) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (min_le_right _ _) (min_le_right _ _)) (by norm_num)
    have hsq2 : ((psiAlg x + psiAlg y) / 2) ^ 2 ≤ ((psiAlg2 x + psiAlg2 y) / 2) ^ 2 :=
      pow_le_pow_left₀ havg_nn havg2 2
    linarith [psiAlg2_bellman_ordered hx0 hxy hy1]
  unfold psiAlg
  rcases min_cases (psiAlg1 ((x + y) / 2)) (psiAlg2 ((x + y) / 2)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; exact h1_le
  · rw [hmin]; exact h2_le

theorem psiAlg_bellman_two_point :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (psiAlg ((x + y) / 2)) ^ 2 ≥ ((psiAlg x + psiAlg y) / 2) ^ 2 + ((y - x) / 2) ^ 2 := by
  intro x y hx0 hx1 hy0 hy1
  rcases le_total x y with hxy | hyx
  · exact psiAlg_bellman_ordered hx0 hxy hy1
  · have h := psiAlg_bellman_ordered hy0 hyx hx1
    have h1 : (x + y) / 2 = (y + x) / 2 := by ring
    have h2 : (psiAlg x + psiAlg y) / 2 = (psiAlg y + psiAlg x) / 2 := by ring
    have h3 : ((y - x) / 2) ^ 2 = ((x - y) / 2) ^ 2 := by ring
    rw [h1, h2, h3]
    exact h

theorem psiAlgBall_sound {b : Ball48} {c : ℝ}
    (hc0 : 0 ≤ c) (hc12 : c ≤ 1 / 2) (hc : b.contains c)
    (hok : (MflConj39SmallRhoV2Cert.psiAlgBall b).ok = true) :
    (MflConj39SmallRhoV2Cert.psiAlgBall b).contains (psiAlg c) := by
  unfold MflConj39SmallRhoV2Cert.psiAlgBall at hok ⊢
  dsimp only at hok ⊢
  set twoC := Ball48.mul (Ball48.ofInt 2) b
  set p1 := Ball48.mul (Ball48.ofRat 1 2) (MflConj39SmallRhoV2Cert.f1Ball twoC)
  set p2 := Ball48.mul (Ball48.ofRat 1 2) (MflConj39SmallRhoV2Cert.f2Ball twoC)
  have hminOk : (Ball48.min p1 p2).ok = true := hok
  have ⟨hp1Ok, hp2Ok⟩ := Ball48.ok_of_min hminOk
  have hf1Ok := (Ball48.ok_of_mul hp1Ok).2
  have hf2Ok := (Ball48.ok_of_mul hp2Ok).2
  have htwoCOk : twoC.ok = true := by
    unfold MflConj39SmallRhoV2Cert.f1Ball at hf1Ok
    have ht1 := (Ball48.ok_of_sub hf1Ok).1
    have hu3 := (Ball48.ok_of_mul ht1).2
    have hu2 := (Ball48.ok_of_mul hu3).1
    exact Ball48.ok_of_sqrt (Ball48.ok_of_sqrt (Ball48.ok_of_sq hu2))
  have c2 := Ball48.ofInt_sound 2 (Ball48.ok_of_mul htwoCOk).1
  have ctwoC : twoC.contains (2 * c) := by
    convert Ball48.mul_sound c2 hc htwoCOk using 1
  have cf1 := (f1Ball_sound ctwoC hf1Ok).2
  have cf2 := (f2Ball_sound ctwoC hf2Ok).2
  have ch1 := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hp1Ok).1).2
  have ch2 := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hp2Ok).1).2
  have cp1 : p1.contains (psiAlg1 c) := by
    have h := Ball48.mul_sound ch1 cf1 hp1Ok
    unfold psiAlg1
    rw [min_eq_left (by linarith)]
    convert h using 1
    norm_num
  have cp2 : p2.contains (psiAlg2 c) := by
    have h := Ball48.mul_sound ch2 cf2 hp2Ok
    unfold psiAlg2
    rw [min_eq_left (by linarith)]
    convert h using 1
    norm_num
  have hp1nn : 0 ≤ psiAlg1 c := psiAlg1_nonneg hc0 (by linarith)
  have hp2nn : 0 ≤ psiAlg2 c := psiAlg2_nonneg hc0 (by linarith)
  have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
  have hO : (0 : ℝ) ≤ (O48 : ℝ) := by norm_num [O48]
  have hsc1 : 0 ≤ psiAlg1 c * (S48 : ℝ) + (O48 : ℝ) := by positivity
  have hsc2 : 0 ≤ psiAlg2 c * (S48 : ℝ) + (O48 : ℝ) := by positivity
  exact smallRho_ballMin_sound cp1 cp2 (Or.inr hsc1) (Or.inr hsc2) hok

end SmallRhoV2Bellman
