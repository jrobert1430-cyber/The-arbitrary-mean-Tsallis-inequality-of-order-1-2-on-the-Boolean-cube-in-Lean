import Lib.SmallRhoV2Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace SmallRhoV2F2Bellman

open MflKernelCert MflRegimeCertSound SmallRhoV2Log

/-! ## `f2Real` Definition, Basic Properties, and Ball48 Evaluators -/

noncomputable def f2Real (t : ℝ) : ℝ :=
  (37 / 20 : ℝ) * t ^ ((7 : ℝ) / 8) - (18 / 25 : ℝ) * t ^ ((3 : ℝ) / 2) - (13 / 100 : ℝ) * t ^ 2

noncomputable def f2Deriv (t : ℝ) : ℝ :=
  (259 / 160 : ℝ) * t ^ (-(1 : ℝ) / 8) - (27 / 25 : ℝ) * t ^ ((1 : ℝ) / 2) - (13 / 50 : ℝ) * t

noncomputable def nf2pp (t : ℝ) : ℝ :=
  (259 / 1280 : ℝ) * t ^ (-(9 : ℝ) / 8) + (27 / 50 : ℝ) * t ^ (-(1 : ℝ) / 2) + (13 / 50 : ℝ)

noncomputable def nf2ppDeriv (t : ℝ) : ℝ :=
  -(2331 / 10240 : ℝ) * t ^ (-(17 : ℝ) / 8) - (27 / 100 : ℝ) * t ^ (-(3 : ℝ) / 2)

@[simp] theorem f2Real_zero : f2Real 0 = 0 := by
  unfold f2Real
  have h1 : (0 : ℝ) ^ ((7 : ℝ) / 8) = 0 := Real.zero_rpow (by norm_num)
  have h2 : (0 : ℝ) ^ ((3 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
  rw [h1, h2]
  norm_num

@[simp] theorem f2Real_one : f2Real 1 = 1 := by
  unfold f2Real
  norm_num

lemma pow8_rpow_78 {a : ℝ} (ha : 0 ≤ a) : (a ^ (8 : ℕ)) ^ ((7 : ℝ) / 8) = a ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast a 8, ← Real.rpow_mul ha]
  norm_num

lemma pow8_rpow_32 {a : ℝ} (ha : 0 ≤ a) : (a ^ (8 : ℕ)) ^ ((3 : ℝ) / 2) = a ^ (12 : ℕ) := by
  rw [← Real.rpow_natCast a 8, ← Real.rpow_mul ha]
  norm_num

lemma rpow_18_pow8 {t : ℝ} (ht : 0 ≤ t) : (t ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = t := by
  rw [← Real.rpow_natCast (t ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul ht]
  norm_num

lemma rpow_78_eq {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt (Real.sqrt (Real.sqrt t))) ^ 7 = t ^ ((7 : ℝ) / 8) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul ht, ← Real.rpow_mul ht, ← Real.rpow_natCast _ 7, ← Real.rpow_mul ht]
  norm_num

lemma mul_sqrt_eq_rpow_32 {t : ℝ} (ht : 0 ≤ t) : t * Real.sqrt t = t ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow]
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add' ht (by norm_num)]
  norm_num

theorem f2Real_pow8 {a : ℝ} (ha : 0 ≤ a) :
    f2Real (a ^ 8) = (37 / 20 : ℝ) * a ^ 7 - (18 / 25 : ℝ) * a ^ 12 - (13 / 100 : ℝ) * a ^ 16 := by
  unfold f2Real
  rw [pow8_rpow_78 ha, pow8_rpow_32 ha]
  ring

theorem f2Real_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ f2Real t := by
  set a := t ^ ((1 : ℝ) / 8)
  have ha0 : 0 ≤ a := Real.rpow_nonneg ht0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one ht0 ht1 (by norm_num)
  rw [← rpow_18_pow8 ht0, f2Real_pow8 ha0]
  have h1 : a ^ 12 ≤ a ^ 7 := pow_le_pow_of_le_one ha0 ha1 (by decide)
  have h2 : a ^ 16 ≤ a ^ 7 := pow_le_pow_of_le_one ha0 ha1 (by decide)
  nlinarith [pow_nonneg ha0 7]

theorem f2Real_le_upper {t : ℝ} (ht0 : 0 ≤ t) : f2Real t ≤ (37 / 20 : ℝ) * t ^ ((7 : ℝ) / 8) := by
  unfold f2Real
  have h1 : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht0 _
  have h2 : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

theorem hasDerivAt_f2Real {t : ℝ} (ht : 0 < t) : HasDerivAt f2Real (f2Deriv t) t := by
  unfold f2Real f2Deriv
  have h1 : HasDerivAt (fun x => (37 / 20 : ℝ) * x ^ ((7 : ℝ) / 8))
      ((37 / 20 : ℝ) * (1 * ((7 : ℝ) / 8) * t ^ ((7 : ℝ) / 8 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (37 / 20 : ℝ)
  have h2 : HasDerivAt (fun x => (18 / 25 : ℝ) * x ^ ((3 : ℝ) / 2))
      ((18 / 25 : ℝ) * (1 * ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (18 / 25 : ℝ)
  have h3 : HasDerivAt (fun x => (13 / 100 : ℝ) * x ^ 2)
      ((13 / 100 : ℝ) * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul (13 / 100 : ℝ)
  have hsub := (h1.sub h2).sub h3
  convert hsub using 1
  norm_num
  ring

theorem hasDerivAt_f2Deriv {t : ℝ} (ht : 0 < t) : HasDerivAt f2Deriv (-nf2pp t) t := by
  unfold f2Deriv nf2pp
  have h1 : HasDerivAt (fun x => (259 / 160 : ℝ) * x ^ (-(1 : ℝ) / 8))
      ((259 / 160 : ℝ) * (1 * (-(1 : ℝ) / 8) * t ^ (-(1 : ℝ) / 8 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (259 / 160 : ℝ)
  have h2 : HasDerivAt (fun x => (27 / 25 : ℝ) * x ^ ((1 : ℝ) / 2))
      ((27 / 25 : ℝ) * (1 * ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (27 / 25 : ℝ)
  have h3 : HasDerivAt (fun x => (13 / 50 : ℝ) * x) ((13 / 50 : ℝ) * 1) t :=
    (hasDerivAt_id t).const_mul (13 / 50 : ℝ)
  have hsub := (h1.sub h2).sub h3
  convert hsub using 1
  norm_num
  ring

theorem hasDerivAt_nf2pp {t : ℝ} (ht : 0 < t) : HasDerivAt nf2pp (nf2ppDeriv t) t := by
  unfold nf2pp nf2ppDeriv
  have h1 : HasDerivAt (fun x => (259 / 1280 : ℝ) * x ^ (-(9 : ℝ) / 8))
      ((259 / 1280 : ℝ) * (1 * (-(9 : ℝ) / 8) * t ^ (-(9 : ℝ) / 8 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (259 / 1280 : ℝ)
  have h2 : HasDerivAt (fun x => (27 / 50 : ℝ) * x ^ (-(1 : ℝ) / 2))
      ((27 / 50 : ℝ) * (1 * (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (27 / 50 : ℝ)
  have h3 : HasDerivAt (fun _ => (13 / 50 : ℝ)) 0 t := hasDerivAt_const t _
  have hadd := (h1.add h2).add h3
  convert hadd using 1
  norm_num
  ring

theorem hasDerivAt_nf2ppDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt nf2ppDeriv
      ((39627 / 81920 : ℝ) * t ^ (-(25 : ℝ) / 8) + (81 / 200 : ℝ) * t ^ (-(5 : ℝ) / 2)) t := by
  unfold nf2ppDeriv
  have h1 : HasDerivAt (fun x => -(2331 / 10240 : ℝ) * x ^ (-(17 : ℝ) / 8))
      (-(2331 / 10240 : ℝ) * (1 * (-(17 : ℝ) / 8) * t ^ (-(17 : ℝ) / 8 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (-(2331 / 10240 : ℝ))
  have h2 : HasDerivAt (fun x => (27 / 100 : ℝ) * x ^ (-(3 : ℝ) / 2))
      ((27 / 100 : ℝ) * (1 * (-(3 : ℝ) / 2) * t ^ (-(3 : ℝ) / 2 - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul (27 / 100 : ℝ)
  have hsub := h1.sub h2
  convert hsub using 1
  norm_num
  ring

theorem f2Ball_sound {bt : Ball48} {t : ℝ}
    (ht : bt.contains t)
    (hok : (MflConj39SmallRhoV2Cert.f2Ball bt).ok = true) :
    0 ≤ t ∧ (MflConj39SmallRhoV2Cert.f2Ball bt).contains (f2Real t) := by
  unfold MflConj39SmallRhoV2Cert.f2Ball at hok ⊢
  dsimp only at hok ⊢
  set b1 := Ball48.sqrt bt
  set b2 := Ball48.sqrt b1
  set u := Ball48.sqrt b2
  set u2 := Ball48.sq u
  set u3 := Ball48.mul u2 u
  set u7 := Ball48.mul (Ball48.sq u3) u
  set t32 := Ball48.mul bt (Ball48.sqrt bt)
  have hsub1 := (Ball48.ok_of_sub hok).1
  have hterm3 := (Ball48.ok_of_sub hok).2
  have hterm1 := (Ball48.ok_of_sub hsub1).1
  have hterm2 := (Ball48.ok_of_sub hsub1).2
  have hu7Ok := (Ball48.ok_of_mul hterm1).2
  have hu6Ok := (Ball48.ok_of_mul hu7Ok).1
  have hu3Ok := Ball48.ok_of_sq hu6Ok
  have hu2Ok := (Ball48.ok_of_mul hu3Ok).1
  have huOk := Ball48.ok_of_sq hu2Ok
  have hb2Ok := Ball48.ok_of_sqrt huOk
  have hb1Ok := Ball48.ok_of_sqrt hb2Ok
  have ht32Ok := (Ball48.ok_of_mul hterm2).2
  have hsqtOk := (Ball48.ok_of_mul hterm3).2
  have hs1 := Ball48.sqrt_sound ht hb1Ok
  have hs2 := Ball48.sqrt_sound hs1.2 hb2Ok
  have hs3 := Ball48.sqrt_sound hs2.2 huOk
  set uR := Real.sqrt (Real.sqrt (Real.sqrt t))
  have hu2 : u2.contains (uR ^ 2) := by simpa [pow_two] using Ball48.sq_sound hs3.2 hu2Ok
  have hu3 : u3.contains (uR ^ 3) := by
    simpa [show uR ^ 2 * uR = uR ^ 3 by ring] using Ball48.mul_sound hu2 hs3.2 hu3Ok
  have hu6 : (Ball48.sq u3).contains (uR ^ 6) := by
    simpa [show uR ^ 3 * uR ^ 3 = uR ^ 6 by ring] using Ball48.sq_sound hu3 hu6Ok
  have hu7 : u7.contains (t ^ ((7 : ℝ) / 8)) := by
    have h := Ball48.mul_sound hu6 hs3.2 hu7Ok
    rw [show uR ^ 6 * uR = uR ^ 7 by ring, rpow_78_eq hs1.1] at h
    exact h
  have ht32 : t32.contains (t ^ ((3 : ℝ) / 2)) := by
    have h := Ball48.mul_sound ht hs1.2 ht32Ok
    simpa [mul_sqrt_eq_rpow_32 hs1.1] using h
  have ht2 : (Ball48.sq bt).contains (t ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound ht hsqtOk
  have hc1 := (Ball48.ofRat_sound 37 20 (Ball48.ok_of_mul hterm1).1).2
  have hc2 := (Ball48.ofRat_sound 18 25 (Ball48.ok_of_mul hterm2).1).2
  have hc3 := (Ball48.ofRat_sound 13 100 (Ball48.ok_of_mul hterm3).1).2
  have hm1 := Ball48.mul_sound hc1 hu7 hterm1
  have hm2 := Ball48.mul_sound hc2 ht32 hterm2
  have hm3 := Ball48.mul_sound hc3 ht2 hterm3
  have hball := Ball48.sub_sound (Ball48.sub_sound hm1 hm2 hsub1) hm3 hok
  refine ⟨hs1.1, ?_⟩
  convert hball using 1
  unfold f2Real
  norm_num

theorem f2Poly_sound {ba : Ball48} {a : ℝ}
    (ha : ba.contains a)
    (hok : (MflConj39SmallRhoV2Cert.f2Poly ba).ok = true) :
    (MflConj39SmallRhoV2Cert.f2Poly ba).contains
      ((37 / 20 : ℝ) * a ^ 7 - (18 / 25 : ℝ) * a ^ 12 - (13 / 100 : ℝ) * a ^ 16) := by
  unfold MflConj39SmallRhoV2Cert.f2Poly at hok ⊢
  dsimp only at hok ⊢
  set a2 := Ball48.sq ba
  set a3 := Ball48.mul a2 ba
  set a4 := Ball48.sq a2
  set a7 := Ball48.mul a3 a4
  set a12 := Ball48.mul (Ball48.sq a4) a4
  set a16 := Ball48.mul a12 a4
  have hsub1 := (Ball48.ok_of_sub hok).1
  have hterm3 := (Ball48.ok_of_sub hok).2
  have hterm1 := (Ball48.ok_of_sub hsub1).1
  have hterm2 := (Ball48.ok_of_sub hsub1).2
  have ha7Ok := (Ball48.ok_of_mul hterm1).2
  have ha3Ok := (Ball48.ok_of_mul ha7Ok).1
  have ha4Ok := (Ball48.ok_of_mul ha7Ok).2
  have ha2Ok := (Ball48.ok_of_mul ha3Ok).1
  have ha12Ok := (Ball48.ok_of_mul hterm2).2
  have ha8Ok := (Ball48.ok_of_mul ha12Ok).1
  have ha16Ok := (Ball48.ok_of_mul hterm3).2
  have ca2 : a2.contains (a ^ 2) := by simpa [pow_two] using Ball48.sq_sound ha ha2Ok
  have ca3 : a3.contains (a ^ 3) := by
    simpa [show a ^ 2 * a = a ^ 3 by ring] using Ball48.mul_sound ca2 ha ha3Ok
  have ca4 : a4.contains (a ^ 4) := by
    simpa [show a ^ 2 * a ^ 2 = a ^ 4 by ring] using Ball48.sq_sound ca2 ha4Ok
  have ca7 : a7.contains (a ^ 7) := by
    simpa [show a ^ 3 * a ^ 4 = a ^ 7 by ring] using Ball48.mul_sound ca3 ca4 ha7Ok
  have ca8 : (Ball48.sq a4).contains (a ^ 8) := by
    simpa [show a ^ 4 * a ^ 4 = a ^ 8 by ring] using Ball48.sq_sound ca4 ha8Ok
  have ca12 : a12.contains (a ^ 12) := by
    simpa [show a ^ 8 * a ^ 4 = a ^ 12 by ring] using Ball48.mul_sound ca8 ca4 ha12Ok
  have ca16 : a16.contains (a ^ 16) := by
    simpa [show a ^ 12 * a ^ 4 = a ^ 16 by ring] using Ball48.mul_sound ca12 ca4 ha16Ok
  have hc1 := (Ball48.ofRat_sound 37 20 (Ball48.ok_of_mul hterm1).1).2
  have hc2 := (Ball48.ofRat_sound 18 25 (Ball48.ok_of_mul hterm2).1).2
  have hc3 := (Ball48.ofRat_sound 13 100 (Ball48.ok_of_mul hterm3).1).2
  have hm1 := Ball48.mul_sound hc1 ca7 hterm1
  have hm2 := Ball48.mul_sound hc2 ca12 hterm2
  have hm3 := Ball48.mul_sound hc3 ca16 hterm3
  have hball := Ball48.sub_sound (Ball48.sub_sound hm1 hm2 hsub1) hm3 hok
  convert hball using 1

theorem f2Poly_sound_pow8 {ba : Ball48} {a : ℝ}
    (ha0 : 0 ≤ a) (ha : ba.contains a)
    (hok : (MflConj39SmallRhoV2Cert.f2Poly ba).ok = true) :
    (MflConj39SmallRhoV2Cert.f2Poly ba).contains (f2Real (a ^ 8)) := by
  rw [f2Real_pow8 ha0]
  exact f2Poly_sound ha hok

/-! ## Common Subcase A Functions, Derivatives, and Shared Ball48 Evaluators -/

noncomputable def A_fn (u : ℝ) : ℝ := (1 + u ^ 8) / 2

lemma A_fn_ge_half (u : ℝ) : (1 / 2 : ℝ) ≤ A_fn u := by
  unfold A_fn
  have h : 0 ≤ u ^ 8 := by positivity
  linarith

lemma A_fn_pos (u : ℝ) : 0 < A_fn u := by
  linarith [A_fn_ge_half u]

lemma A_fn_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : A_fn u ≤ 1 := by
  unfold A_fn
  have h : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  linarith

lemma hasDerivAt_A_fn (u : ℝ) : HasDerivAt A_fn (4 * u ^ 7) u := by
  unfold A_fn
  have h := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 8 u)).div_const 2
  convert h using 1
  ring

lemma A_fn_rpow_m18_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ (A_fn u) ^ (-(1 : ℝ) / 8) ∧ (A_fn u) ^ (-(1 : ℝ) / 8) ≤ (1091 : ℝ) / 1000 := by
  have hlo : (1 / 2 : ℝ) ≤ A_fn u := A_fn_ge_half u
  have hhi : A_fn u ≤ 1 := A_fn_le_one hu0 hu1
  have hpos : 0 < A_fn u := A_fn_pos u
  have hinv_lo : 1 ≤ (A_fn u)⁻¹ := one_le_inv₀ hpos |>.mpr hhi
  have hinv_hi : (A_fn u)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by norm_num, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
  constructor
  · calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 8) := by norm_num
      _ ≤ (A_fn u)⁻¹ ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hinv_lo (by norm_num)
  · have h2 : (2 : ℝ) ≤ ((1091 : ℝ) / 1000) ^ (8 : ℕ) := by norm_num
    calc (A_fn u)⁻¹ ^ ((1 : ℝ) / 8)
        ≤ (2 : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hinv_hi (by norm_num)
      _ ≤ (((1091 : ℝ) / 1000) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
      _ = (1091 : ℝ) / 1000 := by
          rw [← Real.rpow_natCast ((1091 : ℝ) / 1000) 8, ← Real.rpow_mul (by norm_num)]
          norm_num

lemma A_fn_rpow_m38_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ (A_fn u) ^ (-(3 : ℝ) / 8) ∧ (A_fn u) ^ (-(3 : ℝ) / 8) ≤ (1300 : ℝ) / 1000 := by
  have hlo : (1 / 2 : ℝ) ≤ A_fn u := A_fn_ge_half u
  have hhi : A_fn u ≤ 1 := A_fn_le_one hu0 hu1
  have hpos : 0 < A_fn u := A_fn_pos u
  have hinv_lo : 1 ≤ (A_fn u)⁻¹ := one_le_inv₀ hpos |>.mpr hhi
  have hinv_hi : (A_fn u)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [show (-(3 : ℝ) / 8) = -((3 : ℝ) / 8) by norm_num, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
  constructor
  · calc (1 : ℝ) = (1 : ℝ) ^ ((3 : ℝ) / 8) := by norm_num
      _ ≤ (A_fn u)⁻¹ ^ ((3 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) hinv_lo (by norm_num)
  · have h8 : (8 : ℝ) ≤ ((1300 : ℝ) / 1000) ^ (8 : ℕ) := by norm_num
    have h23 : (2 : ℝ) ^ ((3 : ℝ) / 8) = (8 : ℝ) ^ ((1 : ℝ) / 8) := by
      have hmul : (2 : ℝ) ^ ((3 : ℝ) / 8) = ((2 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hmul]
      norm_num
    calc (A_fn u)⁻¹ ^ ((3 : ℝ) / 8)
        ≤ (2 : ℝ) ^ ((3 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hinv_hi (by norm_num)
      _ = (8 : ℝ) ^ ((1 : ℝ) / 8) := h23
      _ ≤ (((1300 : ℝ) / 1000) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
      _ = (1300 : ℝ) / 1000 := by
          rw [← Real.rpow_natCast ((1300 : ℝ) / 1000) 8, ← Real.rpow_mul (by norm_num)]
          norm_num

noncomputable def fA_fn (u b : ℝ) : ℝ :=
  (37 / 20 : ℝ) * (A_fn u) ^ ((7 : ℝ) / 8) -
  (18 / 25 : ℝ) * b ^ 5 * (A_fn u) ^ ((3 : ℝ) / 2) -
  (13 / 100 : ℝ) * b ^ 9 * (A_fn u) ^ 2

noncomputable def fAvg_fn (u b : ℝ) : ℝ :=
  (37 / 40 : ℝ) * (1 + u ^ 7) -
  (9 / 25 : ℝ) * b ^ 5 * (1 + u ^ 12) -
  (13 / 200 : ℝ) * b ^ 9 * (1 + u ^ 16)

noncomputable def rhs_fn (u b : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (1 - u ^ 8) * b) ^ 2

noncomputable def G_fn (u b : ℝ) : ℝ :=
  (fA_fn u b) ^ 2 - (fAvg_fn u b) ^ 2 - rhs_fn u b

noncomputable def dfADu_fn (u b : ℝ) : ℝ :=
  u ^ 7 * ((259 / 40 : ℝ) * (A_fn u) ^ (-(1 : ℝ) / 8) -
    (108 / 25 : ℝ) * b ^ 5 * Real.sqrt (A_fn u) -
    (26 / 25 : ℝ) * b ^ 9 * A_fn u)

noncomputable def dfAvgDu_fn (u b : ℝ) : ℝ :=
  (259 / 40 : ℝ) * u ^ 6 - (108 / 25 : ℝ) * b ^ 5 * u ^ 11 - (26 / 25 : ℝ) * b ^ 9 * u ^ 15

noncomputable def drhsDu_fn (u b : ℝ) : ℝ :=
  (-4 : ℝ) * (1 - u ^ 8) * u ^ 7 * b ^ 2

noncomputable def dGDu_fn (u b : ℝ) : ℝ :=
  2 * fA_fn u b * dfADu_fn u b - 2 * fAvg_fn u b * dfAvgDu_fn u b - drhsDu_fn u b

noncomputable def dfADb_fn (u b : ℝ) : ℝ :=
  (-18 / 5 : ℝ) * b ^ 4 * (A_fn u) ^ ((3 : ℝ) / 2) - (117 / 100 : ℝ) * b ^ 8 * (A_fn u) ^ 2

noncomputable def dfAvgDb_fn (u b : ℝ) : ℝ :=
  (-9 / 5 : ℝ) * b ^ 4 * (1 + u ^ 12) - (117 / 200 : ℝ) * b ^ 8 * (1 + u ^ 16)

noncomputable def drhsDb_fn (u b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - u ^ 8) ^ 2 * b

noncomputable def dGDb_fn (u b : ℝ) : ℝ :=
  2 * fA_fn u b * dfADb_fn u b - 2 * fAvg_fn u b * dfAvgDb_fn u b - drhsDb_fn u b

lemma A_fn_rpow_identities (u : ℝ) :
    let A := A_fn u
    let A18 := Real.sqrt (Real.sqrt (Real.sqrt A))
    A18 ^ 5 = A ^ ((5 : ℝ) / 8) ∧
    A18 ^ 7 = A ^ ((7 : ℝ) / 8) ∧
    A * A18 = A ^ ((9 : ℝ) / 8) ∧
    A * Real.sqrt A = A ^ ((3 : ℝ) / 2) := by
  intro A A18
  have hA : 0 ≤ A := (A_fn_pos u).le
  have h18 : A18 = A ^ ((1 : ℝ) / 8) := by
    dsimp [A18]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hA, ← Real.rpow_mul hA]
    norm_num
  refine ⟨?_, ?_, ?_, mul_sqrt_eq_rpow_32 hA⟩
  · rw [h18, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hA]; norm_num
  · rw [h18, ← Real.rpow_natCast _ 7, ← Real.rpow_mul hA]; norm_num
  · rw [h18]
    conv_lhs => lhs; rw [← Real.rpow_one A]
    rw [← Real.rpow_add' hA (by norm_num)]
    norm_num

private lemma hasDerivAt_eq_deriv {f : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h : HasDerivAt f d₁ x) (heq : d₁ = d₂) : HasDerivAt f d₂ x :=
  heq ▸ h

lemma hasDerivAt_line_G (u₀ b₀ du db t : ℝ) :
    let u := u₀ + t * du
    let b := b₀ + t * db
    HasDerivAt (fun s => G_fn (u₀ + s * du) (b₀ + s * db))
      (dGDu_fn u b * du + dGDb_fn u b * db) t := by
  intro u b
  have hu : HasDerivAt (fun s => u₀ + s * du) du t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t u₀).add ((hasDerivAt_id t).mul_const du)) (by ring)
  have hb : HasDerivAt (fun s => b₀ + s * db) db t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t b₀).add ((hasDerivAt_id t).mul_const db)) (by ring)
  have hu_eq : u₀ + t * du = u := rfl
  have hb_eq : b₀ + t * db = b := rfl
  have hA : HasDerivAt (fun s => A_fn (u₀ + s * du)) (4 * u ^ 7 * du) t := by
    have h := (hasDerivAt_A_fn u).comp t hu
    simpa only [Function.comp_def] using h
  have hApos : 0 < A_fn u := A_fn_pos u
  have hA78 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ ((7 : ℝ) / 8))
      (((7 : ℝ) / 8) * (A_fn u) ^ (-(1 : ℝ) / 8) * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by norm_num; ring)
  have hA32 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * Real.sqrt (A_fn u) * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by rw [Real.sqrt_eq_rpow]; norm_num; ring)
  have hA2 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ 2) (2 * A_fn u * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.fun_pow 2) (by rw [hu_eq]; norm_num)
  have hb5 : HasDerivAt (fun s => (b₀ + s * db) ^ 5) (5 * b ^ 4 * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 5) (by rw [hb_eq]; norm_num)
  have hb9 : HasDerivAt (fun s => (b₀ + s * db) ^ 9) (9 * b ^ 8 * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 9) (by rw [hb_eq]; norm_num)
  have hfA : HasDerivAt (fun s => fA_fn (u₀ + s * du) (b₀ + s * db))
      (dfADu_fn u b * du + dfADb_fn u b * db) t := by
    unfold fA_fn dfADu_fn dfADb_fn
    have t1 := hA78.const_mul (37 / 20 : ℝ)
    have t2 := (hb5.const_mul (18 / 25 : ℝ)).mul hA32
    have t3 := (hb9.const_mul (13 / 100 : ℝ)).mul hA2
    exact hasDerivAt_eq_deriv ((t1.sub t2).sub t3)
      (by rw [hu_eq, hb_eq]; ring)
  have hu7 : HasDerivAt (fun s => (u₀ + s * du) ^ 7) (7 * u ^ 6 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 7) (by rw [hu_eq]; norm_num)
  have hu8 : HasDerivAt (fun s => (u₀ + s * du) ^ 8) (8 * u ^ 7 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 8) (by rw [hu_eq]; norm_num)
  have hu12 : HasDerivAt (fun s => (u₀ + s * du) ^ 12) (12 * u ^ 11 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 12) (by rw [hu_eq]; norm_num)
  have hu16 : HasDerivAt (fun s => (u₀ + s * du) ^ 16) (16 * u ^ 15 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 16) (by rw [hu_eq]; norm_num)
  have hfAvg : HasDerivAt (fun s => fAvg_fn (u₀ + s * du) (b₀ + s * db))
      (dfAvgDu_fn u b * du + dfAvgDb_fn u b * db) t := by
    unfold fAvg_fn dfAvgDu_fn dfAvgDb_fn
    have t1 := ((hasDerivAt_const t (1 : ℝ)).add hu7).const_mul (37 / 40 : ℝ)
    have t2 := (hb5.const_mul (9 / 25 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).add hu12)
    have t3 := (hb9.const_mul (13 / 200 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).add hu16)
    exact hasDerivAt_eq_deriv ((t1.sub t2).sub t3)
      (by simp only [Pi.add_apply]; rw [hu_eq, hb_eq]; ring)
  have hrhs : HasDerivAt (fun s => rhs_fn (u₀ + s * du) (b₀ + s * db))
      (drhsDu_fn u b * du + drhsDb_fn u b * db) t := by
    unfold rhs_fn drhsDu_fn drhsDb_fn
    have hinner := (((hasDerivAt_const t (1 : ℝ)).sub hu8).const_mul (1 / 2 : ℝ)).mul hb
    exact hasDerivAt_eq_deriv (hinner.fun_pow 2)
      (by simp only [Pi.sub_apply, Pi.mul_apply]; rw [hu_eq, hb_eq]; norm_num; ring)
  have hfAsq : HasDerivAt (fun s => (fA_fn (u₀ + s * du) (b₀ + s * db)) ^ 2)
      (2 * fA_fn u b * (dfADu_fn u b * du + dfADb_fn u b * db)) t :=
    hasDerivAt_eq_deriv (hfA.fun_pow 2) (by rw [hu_eq, hb_eq]; norm_num)
  have hfAvgsq : HasDerivAt (fun s => (fAvg_fn (u₀ + s * du) (b₀ + s * db)) ^ 2)
      (2 * fAvg_fn u b * (dfAvgDu_fn u b * du + dfAvgDb_fn u b * db)) t :=
    hasDerivAt_eq_deriv (hfAvg.fun_pow 2) (by rw [hu_eq, hb_eq]; norm_num)
  have hG := (hfAsq.sub hfAvgsq).sub hrhs
  unfold G_fn dGDu_fn dGDb_fn
  exact hasDerivAt_eq_deriv hG (by ring)

lemma G_fn_eq_scaled {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    let y := b ^ 8
    let x := (u * b) ^ 8
    (f2Real ((x + y) / 2)) ^ 2 - ((f2Real x + f2Real y) / 2) ^ 2 - ((y - x) / 2) ^ 2 =
      b ^ 14 * G_fn u b := by
  intro y x
  have hm : (x + y) / 2 = b ^ 8 * A_fn u := by
    dsimp [x, y, A_fn]
    ring
  have hApos : 0 ≤ A_fn u := (A_fn_pos u).le
  have hb8 : 0 ≤ b ^ 8 := pow_nonneg hb 8
  have hf2m : f2Real ((x + y) / 2) = b ^ 7 * fA_fn u b := by
    rw [hm]
    unfold f2Real fA_fn
    rw [Real.mul_rpow hb8 hApos, Real.mul_rpow hb8 hApos, pow8_rpow_78 hb, pow8_rpow_32 hb]
    ring
  have hfx : f2Real x = (37 / 20 : ℝ) * (u * b) ^ 7 - (18 / 25 : ℝ) * (u * b) ^ 12 -
      (13 / 100 : ℝ) * (u * b) ^ 16 := f2Real_pow8 (mul_nonneg hu hb)
  have hfy : f2Real y = (37 / 20 : ℝ) * b ^ 7 - (18 / 25 : ℝ) * b ^ 12 -
      (13 / 100 : ℝ) * b ^ 16 := f2Real_pow8 hb
  have hfavg : (f2Real x + f2Real y) / 2 = b ^ 7 * fAvg_fn u b := by
    rw [hfx, hfy]
    unfold fAvg_fn
    ring
  have hdiff : (y - x) / 2 = b ^ 7 * ((1 / 2 : ℝ) * (1 - u ^ 8) * b) := by
    dsimp [x, y]
    ring
  rw [hf2m, hfavg, hdiff]
  unfold G_fn rhs_fn
  ring

private lemma abs_ok_rad_guard {x : ℝ} (hx : |x| ≤ 10000) :
    0 ≤ x * (S48 : ℝ) + (O48 : ℝ) := by
  have h1 : (-10000 : ℝ) ≤ x := (abs_le.mp hx).1
  have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
  have hO : (10000 : ℝ) * (S48 : ℝ) ≤ (O48 : ℝ) := by norm_num [S48, O48]
  nlinarith

private lemma my_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha1).trans hb1

private lemma unit_box_bounds_G_partials {u b : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |dGDu_fn u b| ≤ 10000 ∧ |dGDb_fn u b| ≤ 10000 := by
  have hA1 : A_fn u ≤ 1 := A_fn_le_one hu0 hu1
  have hApos : 0 ≤ A_fn u := (A_fn_pos u).le
  have hA78 : (A_fn u) ^ ((7 : ℝ) / 8) ≤ 1 := Real.rpow_le_one hApos hA1 (by norm_num)
  have hA32 : (A_fn u) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hApos hA1 (by norm_num)
  have hA78_nn : 0 ≤ (A_fn u) ^ ((7 : ℝ) / 8) := Real.rpow_nonneg hApos _
  have hA32_nn : 0 ≤ (A_fn u) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hApos _
  have hAsqrt_nn : 0 ≤ Real.sqrt (A_fn u) := Real.sqrt_nonneg _
  have hAsqrt_le : Real.sqrt (A_fn u) ≤ 1 := Real.sqrt_le_one.mpr hA1
  have hm18 := A_fn_rpow_m18_bounds hu0 hu1
  have hp : ∀ n : ℕ, 0 ≤ u ^ n ∧ u ^ n ≤ 1 := fun n => ⟨pow_nonneg hu0 n, pow_le_one₀ hu0 hu1⟩
  have hbp : ∀ n : ℕ, 0 ≤ b ^ n ∧ b ^ n ≤ 1 := fun n => ⟨pow_nonneg hb0 n, pow_le_one₀ hb0 hb1⟩
  have hfA : |fA_fn u b| ≤ 3 := by
    unfold fA_fn
    rw [abs_le]
    have h2 : 0 ≤ b ^ 5 * (A_fn u) ^ ((3 : ℝ) / 2) := mul_nonneg (hbp 5).1 hA32_nn
    have h2' : b ^ 5 * (A_fn u) ^ ((3 : ℝ) / 2) ≤ 1 := my_mul_le_one (hbp 5).2 hA32_nn hA32
    have h3 : 0 ≤ b ^ 9 * (A_fn u) ^ 2 := mul_nonneg (hbp 9).1 (sq_nonneg _)
    have h3' : b ^ 9 * (A_fn u) ^ 2 ≤ 1 := my_mul_le_one (hbp 9).2 (sq_nonneg _) (by nlinarith)
    constructor <;> linarith
  have hfavg : |fAvg_fn u b| ≤ 3 := by
    unfold fAvg_fn
    rw [abs_le]
    have h2 : 0 ≤ b ^ 5 * (1 + u ^ 12) := by nlinarith [(hbp 5).1, (hp 12).1]
    have h2' : b ^ 5 * (1 + u ^ 12) ≤ 2 := by nlinarith [(hbp 5).1, (hbp 5).2, (hp 12).1, (hp 12).2]
    have h3 : 0 ≤ b ^ 9 * (1 + u ^ 16) := by nlinarith [(hbp 9).1, (hp 16).1]
    have h3' : b ^ 9 * (1 + u ^ 16) ≤ 2 := by nlinarith [(hbp 9).1, (hbp 9).2, (hp 16).1, (hp 16).2]
    constructor <;> linarith [(hp 7).1, (hp 7).2]
  have hdfADu : |dfADu_fn u b| ≤ 20 := by
    unfold dfADu_fn
    have h1 : |(259 / 40 : ℝ) * (A_fn u) ^ (-(1 : ℝ) / 8) -
        (108 / 25 : ℝ) * b ^ 5 * Real.sqrt (A_fn u) -
        (26 / 25 : ℝ) * b ^ 9 * A_fn u| ≤ 20 := by
      rw [abs_le]
      have ha : 0 ≤ b ^ 5 * Real.sqrt (A_fn u) := mul_nonneg (hbp 5).1 hAsqrt_nn
      have ha' : b ^ 5 * Real.sqrt (A_fn u) ≤ 1 := my_mul_le_one (hbp 5).2 hAsqrt_nn hAsqrt_le
      have hb' : 0 ≤ b ^ 9 * A_fn u := mul_nonneg (hbp 9).1 hApos
      have hb'' : b ^ 9 * A_fn u ≤ 1 := my_mul_le_one (hbp 9).2 hApos hA1
      constructor <;> linarith [hm18.1, hm18.2]
    rw [abs_mul, abs_of_nonneg (hp 7).1]
    exact (mul_le_of_le_one_left (by positivity) (hp 7).2).trans h1
  have hdfAvgDu : |dfAvgDu_fn u b| ≤ 20 := by
    unfold dfAvgDu_fn
    rw [abs_le]
    have ha : 0 ≤ b ^ 5 * u ^ 11 := mul_nonneg (hbp 5).1 (hp 11).1
    have ha' : b ^ 5 * u ^ 11 ≤ 1 := my_mul_le_one (hbp 5).2 (hp 11).1 (hp 11).2
    have hb' : 0 ≤ b ^ 9 * u ^ 15 := mul_nonneg (hbp 9).1 (hp 15).1
    have hb'' : b ^ 9 * u ^ 15 ≤ 1 := my_mul_le_one (hbp 9).2 (hp 15).1 (hp 15).2
    constructor <;> linarith [(hp 6).1, (hp 6).2]
  have hdrhsDu : |drhsDu_fn u b| ≤ 10 := by
    unfold drhsDu_fn
    rw [abs_le]
    have h1mu_nn : 0 ≤ 1 - u ^ 8 := by linarith [(hp 8).2]
    have h1mu : 1 - u ^ 8 ≤ 1 := by linarith [(hp 8).1]
    have h1 : 0 ≤ (1 - u ^ 8) * u ^ 7 * b ^ 2 :=
      mul_nonneg (mul_nonneg h1mu_nn (hp 7).1) (hbp 2).1
    have h2 : (1 - u ^ 8) * u ^ 7 * b ^ 2 ≤ 1 :=
      my_mul_le_one (my_mul_le_one h1mu (hp 7).1 (hp 7).2) (hbp 2).1 (hbp 2).2
    constructor <;> linarith
  have hdfADb : |dfADb_fn u b| ≤ 10 := by
    unfold dfADb_fn
    rw [abs_le]
    have h1 : 0 ≤ b ^ 4 * (A_fn u) ^ ((3 : ℝ) / 2) := mul_nonneg (hbp 4).1 hA32_nn
    have h1' : b ^ 4 * (A_fn u) ^ ((3 : ℝ) / 2) ≤ 1 := my_mul_le_one (hbp 4).2 hA32_nn hA32
    have h2 : 0 ≤ b ^ 8 * (A_fn u) ^ 2 := mul_nonneg (hbp 8).1 (sq_nonneg _)
    have h2' : b ^ 8 * (A_fn u) ^ 2 ≤ 1 := my_mul_le_one (hbp 8).2 (sq_nonneg _) (by nlinarith)
    constructor <;> linarith
  have hdfAvgDb : |dfAvgDb_fn u b| ≤ 10 := by
    unfold dfAvgDb_fn
    rw [abs_le]
    have h1 : 0 ≤ b ^ 4 * (1 + u ^ 12) := by nlinarith [(hbp 4).1, (hp 12).1]
    have h1' : b ^ 4 * (1 + u ^ 12) ≤ 2 := by nlinarith [(hbp 4).1, (hbp 4).2, (hp 12).1, (hp 12).2]
    have h2 : 0 ≤ b ^ 8 * (1 + u ^ 16) := by nlinarith [(hbp 8).1, (hp 16).1]
    have h2' : b ^ 8 * (1 + u ^ 16) ≤ 2 := by nlinarith [(hbp 8).1, (hbp 8).2, (hp 16).1, (hp 16).2]
    constructor <;> linarith
  have hdrhsDb : |drhsDb_fn u b| ≤ 2 := by
    unfold drhsDb_fn
    rw [abs_le]
    have h1mu : 0 ≤ (1 - u ^ 8) ^ 2 := sq_nonneg _
    have h1mu' : (1 - u ^ 8) ^ 2 ≤ 1 := by
      have : 0 ≤ 1 - u ^ 8 ∧ 1 - u ^ 8 ≤ 1 := ⟨by linarith [(hp 8).2], by linarith [(hp 8).1]⟩
      nlinarith
    have h2 : 0 ≤ (1 - u ^ 8) ^ 2 * b := mul_nonneg h1mu hb0
    have h2' : (1 - u ^ 8) ^ 2 * b ≤ 1 := my_mul_le_one h1mu' hb0 hb1
    constructor <;> linarith
  constructor
  · unfold dGDu_fn
    calc |2 * fA_fn u b * dfADu_fn u b - 2 * fAvg_fn u b * dfAvgDu_fn u b - drhsDu_fn u b|
        ≤ |2 * fA_fn u b * dfADu_fn u b| + |2 * fAvg_fn u b * dfAvgDu_fn u b| + |drhsDu_fn u b| := by
          have := abs_sub (2 * fA_fn u b * dfADu_fn u b - 2 * fAvg_fn u b * dfAvgDu_fn u b) (drhsDu_fn u b)
          have := abs_sub (2 * fA_fn u b * dfADu_fn u b) (2 * fAvg_fn u b * dfAvgDu_fn u b)
          linarith
      _ = 2 * |fA_fn u b| * |dfADu_fn u b| + 2 * |fAvg_fn u b| * |dfAvgDu_fn u b| + |drhsDu_fn u b| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * 3 * 20 + 2 * 3 * 20 + 10 := by gcongr
      _ ≤ 10000 := by norm_num
  · unfold dGDb_fn
    calc |2 * fA_fn u b * dfADb_fn u b - 2 * fAvg_fn u b * dfAvgDb_fn u b - drhsDb_fn u b|
        ≤ |2 * fA_fn u b * dfADb_fn u b| + |2 * fAvg_fn u b * dfAvgDb_fn u b| + |drhsDb_fn u b| := by
          have := abs_sub (2 * fA_fn u b * dfADb_fn u b - 2 * fAvg_fn u b * dfAvgDb_fn u b) (drhsDb_fn u b)
          have := abs_sub (2 * fA_fn u b * dfADb_fn u b) (2 * fAvg_fn u b * dfAvgDb_fn u b)
          linarith
      _ = 2 * |fA_fn u b| * |dfADb_fn u b| + 2 * |fAvg_fn u b| * |dfAvgDb_fn u b| + |drhsDb_fn u b| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * 3 * 10 + 2 * 3 * 10 + 2 := by gcongr
      _ ≤ 10000 := by norm_num

-- Shared Ball48 sub-expression evaluators matching predB2aMvt and predB2aJensen
def bU7 (bu : Ball48) : Ball48 :=
  let u2 := Ball48.sq bu
  let u4 := Ball48.sq u2
  Ball48.mul (Ball48.mul u4 u2) bu

def bU8 (bu : Ball48) : Ball48 := Ball48.sq (Ball48.sq (Ball48.sq bu))

def bU12 (bu : Ball48) : Ball48 := Ball48.mul (bU8 bu) (Ball48.sq (Ball48.sq bu))

def bU16 (bu : Ball48) : Ball48 := Ball48.sq (bU8 bu)

def bB5 (bb : Ball48) : Ball48 := Ball48.mul (Ball48.sq (Ball48.sq bb)) bb

def bB9 (bb : Ball48) : Ball48 := Ball48.mul (bB5 bb) (Ball48.sq (Ball48.sq bb))

def bB9Alt (bb : Ball48) : Ball48 := Ball48.mul (Ball48.sq (Ball48.sq (Ball48.sq bb))) bb

def bABall (bu : Ball48) : Ball48 :=
  Ball48.mul (Ball48.add (Ball48.ofInt 1) (bU8 bu)) (Ball48.ofRat 1 2)

def bA78Mvt (bu : Ball48) : Ball48 :=
  let A := bABall bu
  let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  Ball48.mul (Ball48.mul (Ball48.sq (Ball48.sq A18)) (Ball48.sq A18)) A18

def bA78J (bu : Ball48) : Ball48 :=
  let A := bABall bu
  let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  let A58 := Ball48.mul (Ball48.sq (Ball48.sq A18)) A18
  Ball48.mul A58 (Ball48.sq A18)

def bFABallWith (bu bb b9 A78 : Ball48) : Ball48 :=
  let A := bABall bu
  let A32 := Ball48.mul A (Ball48.sqrt A)
  Ball48.sub
    (Ball48.sub (Ball48.mul (Ball48.ofRat 37 20) A78)
      (Ball48.mul (Ball48.mul (Ball48.ofRat 18 25) (bB5 bb)) A32))
    (Ball48.mul (Ball48.mul (Ball48.ofRat 13 100) b9) (Ball48.sq A))

def bFABall (bu bb : Ball48) : Ball48 := bFABallWith bu bb (bB9 bb) (bA78Mvt bu)

def bFAvgBallWith (bu bb b9 : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  Ball48.sub
    (Ball48.sub (Ball48.mul (Ball48.ofRat 37 40) (Ball48.add one (bU7 bu)))
      (Ball48.mul (Ball48.mul (Ball48.ofRat 9 25) (bB5 bb)) (Ball48.add one (bU12 bu))))
    (Ball48.mul (Ball48.mul (Ball48.ofRat 13 200) b9) (Ball48.add one (bU16 bu)))

def bFAvgBall (bu bb : Ball48) : Ball48 := bFAvgBallWith bu bb (bB9 bb)

def bDfADuBallWith (bu bb b9 : Ball48) : Ball48 :=
  let u2 := Ball48.sq bu
  let u4 := Ball48.sq u2
  let u6 := Ball48.mul u4 u2
  let u7 := Ball48.mul u6 bu
  let A := bABall bu
  let am18 := MflConj39SmallRhoV2Cert.ballOfInterval 1 1 1091 1000
  Ball48.mul u7
    (Ball48.sub
      (Ball48.sub (Ball48.mul (Ball48.ofRat 259 40) am18)
        (Ball48.mul (Ball48.mul (Ball48.ofRat 108 25) (bB5 bb)) (Ball48.sqrt A)))
      (Ball48.mul (Ball48.mul (Ball48.ofRat 26 25) b9) A))

def bDfADuBall (bu bb : Ball48) : Ball48 := bDfADuBallWith bu bb (bB9 bb)

def bDfAvgDuBallWith (bu bb b9 : Ball48) : Ball48 :=
  let u2 := Ball48.sq bu
  let u4 := Ball48.sq u2
  let u6 := Ball48.mul u4 u2
  let u7 := Ball48.mul u6 bu
  let u11 := Ball48.mul u7 u4
  let u15 := Ball48.mul u11 u4
  Ball48.sub
    (Ball48.sub (Ball48.mul (Ball48.ofRat 259 40) u6)
      (Ball48.mul (Ball48.mul (Ball48.ofRat 108 25) (bB5 bb)) u11))
    (Ball48.mul (Ball48.mul (Ball48.ofRat 26 25) b9) u15)

def bDfAvgDuBall (bu bb : Ball48) : Ball48 := bDfAvgDuBallWith bu bb (bB9 bb)

def bDfADbBall (bu bb : Ball48) : Ball48 :=
  let b2 := Ball48.sq bb
  let b4 := Ball48.sq b2
  let b8 := Ball48.sq b4
  let A := bABall bu
  let A32 := Ball48.mul A (Ball48.sqrt A)
  Ball48.sub
    (Ball48.mul (Ball48.mul (Ball48.ofRat (-18) 5) b4) A32)
    (Ball48.mul (Ball48.mul (Ball48.ofRat 117 100) b8) (Ball48.sq A))

def bDfAvgDbBall (bu bb : Ball48) : Ball48 :=
  let b2 := Ball48.sq bb
  let b4 := Ball48.sq b2
  let b8 := Ball48.sq b4
  let one := Ball48.ofInt 1
  Ball48.sub
    (Ball48.mul (Ball48.mul (Ball48.ofRat (-9) 5) b4) (Ball48.add one (bU12 bu)))
    (Ball48.mul (Ball48.mul (Ball48.ofRat 117 200) b8) (Ball48.add one (bU16 bu)))

private lemma bU7_sound {bu : Ball48} {u : ℝ} (hu : bu.contains u) (hok : (bU7 bu).ok = true) :
    (bU7 bu).contains (u ^ 7) := by
  unfold bU7 at hok ⊢
  have h6Ok := (Ball48.ok_of_mul hok).1
  have h4Ok := (Ball48.ok_of_mul h6Ok).1
  have h2Ok := Ball48.ok_of_sq h4Ok
  have c2 : (Ball48.sq bu).contains (u ^ 2) := by simpa [pow_two] using Ball48.sq_sound hu h2Ok
  have c4 : (Ball48.sq (Ball48.sq bu)).contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound c2 h4Ok
  have c6 := Ball48.mul_sound c4 c2 h6Ok
  simpa [show u ^ 4 * u ^ 2 * u = u ^ 7 by ring] using Ball48.mul_sound c6 hu hok

private lemma bU8_sound {bu : Ball48} {u : ℝ} (hu : bu.contains u) (hok : (bU8 bu).ok = true) :
    (bU8 bu).contains (u ^ 8) := by
  unfold bU8 at hok ⊢
  have h4Ok := Ball48.ok_of_sq hok
  have h2Ok := Ball48.ok_of_sq h4Ok
  have c2 : (Ball48.sq bu).contains (u ^ 2) := by simpa [pow_two] using Ball48.sq_sound hu h2Ok
  have c4 : (Ball48.sq (Ball48.sq bu)).contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound c2 h4Ok
  simpa [show u ^ 4 * u ^ 4 = u ^ 8 by ring] using Ball48.sq_sound c4 hok

private lemma bU12_sound {bu : Ball48} {u : ℝ} (hu : bu.contains u) (hok : (bU12 bu).ok = true) :
    (bU12 bu).contains (u ^ 12) := by
  unfold bU12 at hok ⊢
  have c8 := bU8_sound hu (Ball48.ok_of_mul hok).1
  have h4Ok := (Ball48.ok_of_mul hok).2
  have c2 : (Ball48.sq bu).contains (u ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hu (Ball48.ok_of_sq h4Ok)
  have c4 : (Ball48.sq (Ball48.sq bu)).contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound c2 h4Ok
  simpa [show u ^ 8 * u ^ 4 = u ^ 12 by ring] using Ball48.mul_sound c8 c4 hok

private lemma bU16_sound {bu : Ball48} {u : ℝ} (hu : bu.contains u) (hok : (bU16 bu).ok = true) :
    (bU16 bu).contains (u ^ 16) := by
  unfold bU16 at hok ⊢
  have c8 := bU8_sound hu (Ball48.ok_of_sq hok)
  simpa [show u ^ 8 * u ^ 8 = u ^ 16 by ring] using Ball48.sq_sound c8 hok

private lemma bB5_sound {bb : Ball48} {b : ℝ} (hb : bb.contains b) (hok : (bB5 bb).ok = true) :
    (bB5 bb).contains (b ^ 5) := by
  unfold bB5 at hok ⊢
  have h4Ok := (Ball48.ok_of_mul hok).1
  have c2 : (Ball48.sq bb).contains (b ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hb (Ball48.ok_of_sq h4Ok)
  have c4 : (Ball48.sq (Ball48.sq bb)).contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound c2 h4Ok
  simpa [show b ^ 4 * b = b ^ 5 by ring] using Ball48.mul_sound c4 hb hok

private lemma bB9_sound {bb : Ball48} {b : ℝ} (hb : bb.contains b) (hok : (bB9 bb).ok = true) :
    (bB9 bb).contains (b ^ 9) := by
  unfold bB9 at hok ⊢
  have c5 := bB5_sound hb (Ball48.ok_of_mul hok).1
  have h4Ok := (Ball48.ok_of_mul hok).2
  have c2 : (Ball48.sq bb).contains (b ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hb (Ball48.ok_of_sq h4Ok)
  have c4 : (Ball48.sq (Ball48.sq bb)).contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound c2 h4Ok
  simpa [show b ^ 5 * b ^ 4 = b ^ 9 by ring] using Ball48.mul_sound c5 c4 hok

private lemma bB9Alt_sound {bb : Ball48} {b : ℝ} (hb : bb.contains b) (hok : (bB9Alt bb).ok = true) :
    (bB9Alt bb).contains (b ^ 9) := by
  unfold bB9Alt at hok ⊢
  have h8Ok := (Ball48.ok_of_mul hok).1
  have h4Ok := Ball48.ok_of_sq h8Ok
  have h2Ok := Ball48.ok_of_sq h4Ok
  have c2 : (Ball48.sq bb).contains (b ^ 2) := by simpa [pow_two] using Ball48.sq_sound hb h2Ok
  have c4 : (Ball48.sq (Ball48.sq bb)).contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound c2 h4Ok
  have c8 : (Ball48.sq (Ball48.sq (Ball48.sq bb))).contains (b ^ 8) := by
    simpa [show b ^ 4 * b ^ 4 = b ^ 8 by ring] using Ball48.sq_sound c4 h8Ok
  simpa [show b ^ 8 * b = b ^ 9 by ring] using Ball48.mul_sound c8 hb hok

private lemma bABall_sound {bu : Ball48} {u : ℝ} (hu : bu.contains u) (hok : (bABall bu).ok = true) :
    (bABall bu).contains (A_fn u) := by
  unfold bABall at hok ⊢
  have haddOk := (Ball48.ok_of_mul hok).1
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_add haddOk).1
  have cu8 := bU8_sound hu (Ball48.ok_of_add haddOk).2
  have ch := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hok).2).2
  have h := Ball48.mul_sound (Ball48.add_sound c1 cu8 haddOk) ch hok
  simpa [A_fn, div_eq_mul_inv] using h

private lemma bA78Mvt_sound {bu : Ball48} {u : ℝ} (hu : bu.contains u) (hok : (bA78Mvt bu).ok = true) :
    (bA78Mvt bu).contains ((A_fn u) ^ ((7 : ℝ) / 8)) := by
  unfold bA78Mvt at hok ⊢
  dsimp only at hok ⊢
  set A := bABall bu
  set A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  have h68 := (Ball48.ok_of_mul hok).1
  have h48 := (Ball48.ok_of_mul h68).1
  have h28 := (Ball48.ok_of_mul h68).2
  have h18 := Ball48.ok_of_sq h28
  have h14 := Ball48.ok_of_sqrt h18
  have h12s := Ball48.ok_of_sqrt h14
  have hA := Ball48.ok_of_sqrt h12s
  have cA := bABall_sound hu hA
  have c14 := (Ball48.sqrt_sound cA h12s).2
  have c12 := (Ball48.sqrt_sound c14 h14).2
  have c18 := (Ball48.sqrt_sound c12 h18).2
  set A18R := Real.sqrt (Real.sqrt (Real.sqrt (A_fn u)))
  have hid := A_fn_rpow_identities u
  have c28 : (Ball48.sq A18).contains (A18R ^ 2) := by simpa [pow_two] using Ball48.sq_sound c18 h28
  have c48 : (Ball48.sq (Ball48.sq A18)).contains (A18R ^ 4) := by
    simpa [show A18R ^ 2 * A18R ^ 2 = A18R ^ 4 by ring] using Ball48.sq_sound c28 h48
  have c68 : (Ball48.mul (Ball48.sq (Ball48.sq A18)) (Ball48.sq A18)).contains (A18R ^ 6) := by
    simpa [show A18R ^ 4 * A18R ^ 2 = A18R ^ 6 by ring] using Ball48.mul_sound c48 c28 h68
  have h := Ball48.mul_sound c68 c18 hok
  rw [show A18R ^ 6 * A18R = A18R ^ 7 by ring, hid.2.1] at h
  exact h

private lemma bA78J_sound {bu : Ball48} {u : ℝ} (hu : bu.contains u) (hok : (bA78J bu).ok = true) :
    (bA78J bu).contains ((A_fn u) ^ ((7 : ℝ) / 8)) := by
  unfold bA78J at hok ⊢
  dsimp only at hok ⊢
  set A := bABall bu
  set A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  have h58 := (Ball48.ok_of_mul hok).1
  have h28 := (Ball48.ok_of_mul hok).2
  have h48 := (Ball48.ok_of_mul h58).1
  have h18 := Ball48.ok_of_sq h28
  have h14 := Ball48.ok_of_sqrt h18
  have h12s := Ball48.ok_of_sqrt h14
  have hA := Ball48.ok_of_sqrt h12s
  have cA := bABall_sound hu hA
  have c14 := (Ball48.sqrt_sound cA h12s).2
  have c12 := (Ball48.sqrt_sound c14 h14).2
  have c18 := (Ball48.sqrt_sound c12 h18).2
  set A18R := Real.sqrt (Real.sqrt (Real.sqrt (A_fn u)))
  have hid := A_fn_rpow_identities u
  have c28 : (Ball48.sq A18).contains (A18R ^ 2) := by simpa [pow_two] using Ball48.sq_sound c18 h28
  have c48 : (Ball48.sq (Ball48.sq A18)).contains (A18R ^ 4) := by
    simpa [show A18R ^ 2 * A18R ^ 2 = A18R ^ 4 by ring] using Ball48.sq_sound c28 h48
  have c58 : (Ball48.mul (Ball48.sq (Ball48.sq A18)) A18).contains (A18R ^ 5) := by
    simpa [show A18R ^ 4 * A18R = A18R ^ 5 by ring] using Ball48.mul_sound c48 c18 h58
  have h := Ball48.mul_sound c58 c28 hok
  rw [show A18R ^ 5 * A18R ^ 2 = A18R ^ 7 by ring, hid.2.1] at h
  exact h

private lemma bFABallWith_sound {bu bb b9 A78 : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hb9 : b9.ok = true → b9.contains (b ^ 9))
    (hA78 : A78.ok = true → A78.contains ((A_fn u) ^ ((7 : ℝ) / 8)))
    (hok : (bFABallWith bu bb b9 A78).ok = true) :
    (bFABallWith bu bb b9 A78).contains (fA_fn u b) := by
  unfold bFABallWith at hok ⊢
  dsimp only at hok ⊢
  set A := bABall bu
  set A32 := Ball48.mul A (Ball48.sqrt A)
  have h12 := (Ball48.ok_of_sub hok).1
  have h3 := (Ball48.ok_of_sub hok).2
  have h1 := (Ball48.ok_of_sub h12).1
  have h2 := (Ball48.ok_of_sub h12).2
  have h78 := (Ball48.ok_of_mul h1).2
  have h32 := (Ball48.ok_of_mul h2).2
  have hAs := (Ball48.ok_of_mul h32).2
  have hA := (Ball48.ok_of_mul h32).1
  have hAsq := (Ball48.ok_of_mul h3).2
  have cA := bABall_sound hu hA
  have hid := A_fn_rpow_identities u
  have c78 := hA78 h78
  have c32 : A32.contains ((A_fn u) ^ ((3 : ℝ) / 2)) := by
    simpa [hid.2.2.2] using Ball48.mul_sound cA (Ball48.sqrt_sound cA hAs).2 h32
  have cAsq : (Ball48.sq A).contains ((A_fn u) ^ 2) := by simpa [pow_two] using Ball48.sq_sound cA hAsq
  have cb5 := bB5_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
  have cb9 := hb9 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).2
  have c37 := (Ball48.ofRat_sound 37 20 (Ball48.ok_of_mul h1).1).2
  have c18r := (Ball48.ofRat_sound 18 25 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1).2
  have c13 := (Ball48.ofRat_sound 13 100 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).1).2
  have t1 := Ball48.mul_sound c37 c78 h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c18r cb5 (Ball48.ok_of_mul h2).1) c32 h2
  have t3 := Ball48.mul_sound (Ball48.mul_sound c13 cb9 (Ball48.ok_of_mul h3).1) cAsq h3
  exact Ball48.sub_sound (Ball48.sub_sound t1 t2 h12) t3 hok

private lemma bFABall_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b) (hok : (bFABall bu bb).ok = true) :
    (bFABall bu bb).contains (fA_fn u b) :=
  bFABallWith_sound hu hb (bB9_sound hb) (bA78Mvt_sound hu) hok

private lemma bFAvgBallWith_sound {bu bb b9 : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hb9 : b9.ok = true → b9.contains (b ^ 9))
    (hok : (bFAvgBallWith bu bb b9).ok = true) :
    (bFAvgBallWith bu bb b9).contains (fAvg_fn u b) := by
  unfold bFAvgBallWith at hok ⊢
  dsimp only at hok ⊢
  have h12 := (Ball48.ok_of_sub hok).1
  have h3 := (Ball48.ok_of_sub hok).2
  have h1 := (Ball48.ok_of_sub h12).1
  have h2 := (Ball48.ok_of_sub h12).2
  have h1u7 := (Ball48.ok_of_mul h1).2
  have h1u12 := (Ball48.ok_of_mul h2).2
  have h1u16 := (Ball48.ok_of_mul h3).2
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_add h1u7).1
  have cu7 := bU7_sound hu (Ball48.ok_of_add h1u7).2
  have cu12 := bU12_sound hu (Ball48.ok_of_add h1u12).2
  have cu16 := bU16_sound hu (Ball48.ok_of_add h1u16).2
  have cb5 := bB5_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
  have cb9 := hb9 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).2
  have c37 := (Ball48.ofRat_sound 37 40 (Ball48.ok_of_mul h1).1).2
  have c9 := (Ball48.ofRat_sound 9 25 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1).2
  have c13 := (Ball48.ofRat_sound 13 200 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).1).2
  have t1 := Ball48.mul_sound c37 (Ball48.add_sound c1 cu7 h1u7) h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c9 cb5 (Ball48.ok_of_mul h2).1)
    (Ball48.add_sound c1 cu12 h1u12) h2
  have t3 := Ball48.mul_sound (Ball48.mul_sound c13 cb9 (Ball48.ok_of_mul h3).1)
    (Ball48.add_sound c1 cu16 h1u16) h3
  exact Ball48.sub_sound (Ball48.sub_sound t1 t2 h12) t3 hok

private lemma bFAvgBall_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b) (hok : (bFAvgBall bu bb).ok = true) :
    (bFAvgBall bu bb).contains (fAvg_fn u b) :=
  bFAvgBallWith_sound hu hb (bB9_sound hb) hok

private lemma bDfADuBallWith_sound {bu bb b9 : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hb9 : b9.ok = true → b9.contains (b ^ 9))
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hok : (bDfADuBallWith bu bb b9).ok = true) :
    (bDfADuBallWith bu bb b9).contains (dfADu_fn u b) := by
  unfold bDfADuBallWith at hok ⊢
  dsimp only at hok ⊢
  have hu7Ok := (Ball48.ok_of_mul hok).1
  have hsubOk := (Ball48.ok_of_mul hok).2
  have hu6Ok := (Ball48.ok_of_mul hu7Ok).1
  have hu4Ok := (Ball48.ok_of_mul hu6Ok).1
  have hu2Ok := (Ball48.ok_of_mul hu6Ok).2
  have cu2 : (Ball48.sq bu).contains (u ^ 2) := by simpa [pow_two] using Ball48.sq_sound hu hu2Ok
  have cu4 : (Ball48.sq (Ball48.sq bu)).contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound cu2 hu4Ok
  have cu6 : (Ball48.mul (Ball48.sq (Ball48.sq bu)) (Ball48.sq bu)).contains (u ^ 6) := by
    simpa [show u ^ 4 * u ^ 2 = u ^ 6 by ring] using Ball48.mul_sound cu4 cu2 hu6Ok
  have cu7 : (Ball48.mul (Ball48.mul (Ball48.sq (Ball48.sq bu)) (Ball48.sq bu)) bu).contains (u ^ 7) := by
    simpa [show u ^ 6 * u = u ^ 7 by ring] using Ball48.mul_sound cu6 hu hu7Ok
  have h12 := (Ball48.ok_of_sub hsubOk).1
  have h3 := (Ball48.ok_of_sub hsubOk).2
  have h1 := (Ball48.ok_of_sub h12).1
  have h2 := (Ball48.ok_of_sub h12).2
  have ham18 := A_fn_rpow_m18_bounds hu0 hu1
  have cam18 := smallRho_ballOfInterval_sound (Ball48.ok_of_mul h1).2
    (by simpa using ham18.1) (by simpa using ham18.2)
  have cA := bABall_sound hu (Ball48.ok_of_mul h3).2
  have cAs := (Ball48.sqrt_sound cA (Ball48.ok_of_mul h2).2).2
  have cb5 := bB5_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
  have cb9 := hb9 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).2
  have c259 := (Ball48.ofRat_sound 259 40 (Ball48.ok_of_mul h1).1).2
  have c108 := (Ball48.ofRat_sound 108 25 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1).2
  have c26 := (Ball48.ofRat_sound 26 25 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).1).2
  have t1 := Ball48.mul_sound c259 cam18 h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c108 cb5 (Ball48.ok_of_mul h2).1) cAs h2
  have t3 := Ball48.mul_sound (Ball48.mul_sound c26 cb9 (Ball48.ok_of_mul h3).1) cA h3
  have hdiff := Ball48.sub_sound (Ball48.sub_sound t1 t2 h12) t3 hsubOk
  exact Ball48.mul_sound cu7 hdiff hok

private lemma bDfAvgDuBallWith_sound {bu bb b9 : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hb9 : b9.ok = true → b9.contains (b ^ 9))
    (hok : (bDfAvgDuBallWith bu bb b9).ok = true) :
    (bDfAvgDuBallWith bu bb b9).contains (dfAvgDu_fn u b) := by
  unfold bDfAvgDuBallWith at hok ⊢
  dsimp only at hok ⊢
  have h12 := (Ball48.ok_of_sub hok).1
  have h3 := (Ball48.ok_of_sub hok).2
  have h1 := (Ball48.ok_of_sub h12).1
  have h2 := (Ball48.ok_of_sub h12).2
  have hu6Ok := (Ball48.ok_of_mul h1).2
  have hu4Ok := (Ball48.ok_of_mul hu6Ok).1
  have hu2Ok := (Ball48.ok_of_mul hu6Ok).2
  have hu11Ok := (Ball48.ok_of_mul h2).2
  have hu7Ok := (Ball48.ok_of_mul hu11Ok).1
  have hu15Ok := (Ball48.ok_of_mul h3).2
  have cu2 : (Ball48.sq bu).contains (u ^ 2) := by simpa [pow_two] using Ball48.sq_sound hu hu2Ok
  have cu4 : (Ball48.sq (Ball48.sq bu)).contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound cu2 hu4Ok
  have cu6 : (Ball48.mul (Ball48.sq (Ball48.sq bu)) (Ball48.sq bu)).contains (u ^ 6) := by
    simpa [show u ^ 4 * u ^ 2 = u ^ 6 by ring] using Ball48.mul_sound cu4 cu2 hu6Ok
  have cu7 : (Ball48.mul (Ball48.mul (Ball48.sq (Ball48.sq bu)) (Ball48.sq bu)) bu).contains (u ^ 7) := by
    simpa [show u ^ 6 * u = u ^ 7 by ring] using Ball48.mul_sound cu6 hu hu7Ok
  have cu11 := Ball48.mul_sound cu7 cu4 hu11Ok
  rw [show u ^ 7 * u ^ 4 = u ^ 11 by ring] at cu11
  have cu15 := Ball48.mul_sound cu11 cu4 hu15Ok
  rw [show u ^ 11 * u ^ 4 = u ^ 15 by ring] at cu15
  have cb5 := bB5_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
  have cb9 := hb9 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).2
  have c259 := (Ball48.ofRat_sound 259 40 (Ball48.ok_of_mul h1).1).2
  have c108 := (Ball48.ofRat_sound 108 25 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1).2
  have c26 := (Ball48.ofRat_sound 26 25 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).1).2
  have t1 := Ball48.mul_sound c259 cu6 h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c108 cb5 (Ball48.ok_of_mul h2).1) cu11 h2
  have t3 := Ball48.mul_sound (Ball48.mul_sound c26 cb9 (Ball48.ok_of_mul h3).1) cu15 h3
  exact Ball48.sub_sound (Ball48.sub_sound t1 t2 h12) t3 hok

private lemma bDfADbBall_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b) (hok : (bDfADbBall bu bb).ok = true) :
    (bDfADbBall bu bb).contains (dfADb_fn u b) := by
  unfold bDfADbBall at hok ⊢
  dsimp only at hok ⊢
  have h1 := (Ball48.ok_of_sub hok).1
  have h2 := (Ball48.ok_of_sub hok).2
  have h32 := (Ball48.ok_of_mul h1).2
  have hAs := (Ball48.ok_of_mul h32).2
  have hAsq := (Ball48.ok_of_mul h2).2
  have h1m := (Ball48.ok_of_mul h1).1
  have h2m := (Ball48.ok_of_mul h2).1
  have hb4Ok := (Ball48.ok_of_mul h1m).2
  have hb2Ok := Ball48.ok_of_sq hb4Ok
  have hb8Ok := (Ball48.ok_of_mul h2m).2
  have cb2 : (Ball48.sq bb).contains (b ^ 2) := by simpa [pow_two] using Ball48.sq_sound hb hb2Ok
  have cb4 : (Ball48.sq (Ball48.sq bb)).contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound cb2 hb4Ok
  have cb8 : (Ball48.sq (Ball48.sq (Ball48.sq bb))).contains (b ^ 8) := by
    simpa [show b ^ 4 * b ^ 4 = b ^ 8 by ring] using Ball48.sq_sound cb4 hb8Ok
  have cA := bABall_sound hu (Ball48.ok_of_sq hAsq)
  have hid := A_fn_rpow_identities u
  have c32 : (Ball48.mul (bABall bu) (Ball48.sqrt (bABall bu))).contains ((A_fn u) ^ ((3 : ℝ) / 2)) := by
    simpa [hid.2.2.2] using Ball48.mul_sound cA (Ball48.sqrt_sound cA hAs).2 h32
  have cAsq : (Ball48.sq (bABall bu)).contains ((A_fn u) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cA hAsq
  have cm18 := (Ball48.ofRat_sound (-18) 5 (Ball48.ok_of_mul h1m).1).2
  have c117 := (Ball48.ofRat_sound 117 100 (Ball48.ok_of_mul h2m).1).2
  have t1 := Ball48.mul_sound (Ball48.mul_sound cm18 cb4 h1m) c32 h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c117 cb8 h2m) cAsq h2
  have hres := Ball48.sub_sound t1 t2 hok
  convert hres using 1
  unfold dfADb_fn
  norm_num

private lemma bDfAvgDbBall_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b) (hok : (bDfAvgDbBall bu bb).ok = true) :
    (bDfAvgDbBall bu bb).contains (dfAvgDb_fn u b) := by
  unfold bDfAvgDbBall at hok ⊢
  dsimp only at hok ⊢
  have h1 := (Ball48.ok_of_sub hok).1
  have h2 := (Ball48.ok_of_sub hok).2
  have h1u12 := (Ball48.ok_of_mul h1).2
  have h1u16 := (Ball48.ok_of_mul h2).2
  have h1m := (Ball48.ok_of_mul h1).1
  have h2m := (Ball48.ok_of_mul h2).1
  have hb4Ok := (Ball48.ok_of_mul h1m).2
  have hb2Ok := Ball48.ok_of_sq hb4Ok
  have hb8Ok := (Ball48.ok_of_mul h2m).2
  have cb2 : (Ball48.sq bb).contains (b ^ 2) := by simpa [pow_two] using Ball48.sq_sound hb hb2Ok
  have cb4 : (Ball48.sq (Ball48.sq bb)).contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound cb2 hb4Ok
  have cb8 : (Ball48.sq (Ball48.sq (Ball48.sq bb))).contains (b ^ 8) := by
    simpa [show b ^ 4 * b ^ 4 = b ^ 8 by ring] using Ball48.sq_sound cb4 hb8Ok
  have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_add h1u12).1
  have cu12 := bU12_sound hu (Ball48.ok_of_add h1u12).2
  have cu16 := bU16_sound hu (Ball48.ok_of_add h1u16).2
  have cm9 := (Ball48.ofRat_sound (-9) 5 (Ball48.ok_of_mul h1m).1).2
  have c117 := (Ball48.ofRat_sound 117 200 (Ball48.ok_of_mul h2m).1).2
  have t1 := Ball48.mul_sound (Ball48.mul_sound cm9 cb4 h1m) (Ball48.add_sound c1 cu12 h1u12) h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c117 cb8 h2m) (Ball48.add_sound c1 cu16 h1u16) h2
  have hres := Ball48.sub_sound t1 t2 hok
  convert hres using 1
  unfold dfAvgDb_fn
  norm_num

/-! ## Subcase A MVT (`cert_bellman2_subcase_a_mvt` on `[0, 9/10] × [0, 1]`) -/

private lemma evalGB2a_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hok : (MflConj39SmallRhoV2Cert.evalGB2a bu bb).ok = true) :
    (MflConj39SmallRhoV2Cert.evalGB2a bu bb).contains (G_fn u b) := by
  change (Ball48.sub (Ball48.sub (Ball48.sq (bFABall bu bb)) (Ball48.sq (bFAvgBall bu bb)))
    (Ball48.sq (Ball48.mul (Ball48.mul (Ball48.ofRat 1 2) (Ball48.sub (Ball48.ofInt 1) (bU8 bu))) bb))).ok = true at hok
  change (Ball48.sub (Ball48.sub (Ball48.sq (bFABall bu bb)) (Ball48.sq (bFAvgBall bu bb)))
    (Ball48.sq (Ball48.mul (Ball48.mul (Ball48.ofRat 1 2) (Ball48.sub (Ball48.ofInt 1) (bU8 bu))) bb))).contains (G_fn u b)
  have hsubOk := (Ball48.ok_of_sub hok).1
  have hrhsOk := (Ball48.ok_of_sub hok).2
  have hfAsqOk := (Ball48.ok_of_sub hsubOk).1
  have hfavgsqOk := (Ball48.ok_of_sub hsubOk).2
  have cfA := bFABall_sound hu hb (Ball48.ok_of_sq hfAsqOk)
  have cfavg := bFAvgBall_sound hu hb (Ball48.ok_of_sq hfavgsqOk)
  have hrhsInOk := Ball48.ok_of_sq hrhsOk
  have hmul1Ok := (Ball48.ok_of_mul hrhsInOk).1
  have h1mu8Ok := (Ball48.ok_of_mul hmul1Ok).2
  have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hmul1Ok).1).2
  have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mu8Ok).1
  have cu8 := bU8_sound hu (Ball48.ok_of_sub h1mu8Ok).2
  have crhsIn := Ball48.mul_sound (Ball48.mul_sound cHalf (Ball48.sub_sound cOne cu8 h1mu8Ok) hmul1Ok) hb hrhsInOk
  have crhs := Ball48.sq_sound crhsIn hrhsOk
  rw [← pow_two] at crhs
  have cfAsq := Ball48.sq_sound cfA hfAsqOk
  have cfavgsq := Ball48.sq_sound cfavg hfavgsqOk
  have hG := Ball48.sub_sound (Ball48.sub_sound cfAsq cfavgsq hsubOk) crhs hok
  convert hG using 1
  unfold G_fn rhs_fn
  norm_num
  ring

private lemma predB2aMvt_leaf_sound {bu bb : Ball48}
    (hpred : MflConj39SmallRhoV2Cert.predB2aMvt bu bb = true)
    (hu0 : 0 ≤ bu.centerVal) (hu1 : bu.centerVal ≤ 1)
    (hb0 : 0 ≤ bb.centerVal) (hb1 : bb.centerVal ≤ 1)
    {u b : ℝ} (hu : bu.contains u) (hb : bb.contains b)
    (hru0 : 0 ≤ u) (hru1 : u ≤ 1) (hrb0 : 0 ≤ b) (hrb1 : b ≤ 1) :
    0 < G_fn u b := by
  unfold MflConj39SmallRhoV2Cert.predB2aMvt at hpred
  set valC := MflConj39SmallRhoV2Cert.evalGB2a (MflConj39SmallRhoV2Cert.ballCenter bu)
    (MflConj39SmallRhoV2Cert.ballCenter bb)
  by_cases hvalPos : valC.isPos = true
  · simp only [hvalPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpred
    have herrSubOk := Ball48.ok_of_isPos hpred
    have hvalCOk := (Ball48.ok_of_sub herrSubOk).1
    have herrOk := (Ball48.ok_of_sub herrSubOk).2
    have hduTermOk := (Ball48.ok_of_add herrOk).1
    have hdbTermOk := (Ball48.ok_of_add herrOk).2
    have hdGDuAbsOk := (Ball48.ok_of_mul hduTermOk).1
    have hdGDuAbsOk' := hdGDuAbsOk
    rw [smallRho_ballAbs_eq] at hdGDuAbsOk'
    have hdGDuOk : (Ball48.sub (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2)
        (bFABallWith bu bb (bB9Alt bb) (bA78Mvt bu))) (bDfADuBallWith bu bb (bB9Alt bb)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 2) (bFAvgBallWith bu bb (bB9Alt bb)))
        (bDfAvgDuBallWith bu bb (bB9Alt bb)))) (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt (-4))
        (Ball48.sub (Ball48.ofInt 1) (bU8 bu))) (bU7 bu)) (Ball48.sq bb))).ok = true :=
      Ball48.ok_of_abs hdGDuAbsOk'
    have hdGDbAbsOk := (Ball48.ok_of_mul hdbTermOk).1
    have hdGDbAbsOk' := hdGDbAbsOk
    rw [smallRho_ballAbs_eq] at hdGDbAbsOk'
    have hdGDbOk : (Ball48.sub (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2)
        (bFABallWith bu bb (bB9Alt bb) (bA78Mvt bu))) (bDfADbBall bu bb))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 2) (bFAvgBallWith bu bb (bB9Alt bb)))
        (bDfAvgDbBall bu bb))) (Ball48.mul (Ball48.mul (Ball48.ofRat 1 2)
        (Ball48.sq (Ball48.sub (Ball48.ofInt 1) (bU8 bu)))) bb)).ok = true :=
      Ball48.ok_of_abs hdGDbAbsOk'
    have hbuOk : bu.ok = true := ((Ball48.contains_iff_abs bu u).mp hu).1
    have hbbOk : bb.ok = true := ((Ball48.contains_iff_abs bb b).mp hb).1
    have huc : (MflConj39SmallRhoV2Cert.ballCenter bu).contains bu.centerVal := ballCenter_sound hbuOk
    have hbc : (MflConj39SmallRhoV2Cert.ballCenter bb).contains bb.centerVal := ballCenter_sound hbbOk
    have hvalC : valC.contains (G_fn bu.centerVal bb.centerVal) := evalGB2a_sound huc hbc hvalCOk
    -- MVT along segment from (u₀, b₀) to (u, b)
    set u₀ := bu.centerVal
    set b₀ := bb.centerVal
    have hmvt := exists_hasDerivAt_eq_slope
      (fun t => G_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)))
      (fun t => dGDu_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (u - u₀) +
                dGDb_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (b - b₀))
      (by norm_num : (0 : ℝ) < 1)
      (fun t _ => (hasDerivAt_line_G u₀ b₀ (u - u₀) (b - b₀) t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_line_G u₀ b₀ (u - u₀) (b - b₀) t)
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
      rw [Ball48.contains_iff_abs]
      refine ⟨hbuOk, ?_⟩
      have hdist := ballCenter_dist hu
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have h1 : |uc - u₀| ≤ bu.radVal := by
        have heq : uc - u₀ = c * (u - u₀) := by ring
        rw [heq, abs_mul, abs_of_nonneg hc0]
        calc c * |u - u₀| ≤ 1 * bu.radVal := mul_le_mul hc1 hdist (abs_nonneg _) (by norm_num)
          _ = bu.radVal := one_mul _
      dsimp only [u₀] at h1
      unfold Ball48.centerVal Ball48.radVal at h1
      have h2 : |uc * (S48 : ℝ) - ((bu.mid : ℝ) - (O48 : ℝ))| =
          |uc - (((bu.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))| * (S48 : ℝ) := by
        have heq : uc * (S48 : ℝ) - ((bu.mid : ℝ) - (O48 : ℝ)) =
            (uc - (((bu.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))) * (S48 : ℝ) := by
          field_simp [hS.ne']
        rw [heq, abs_mul, abs_of_pos hS]
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    have hbc_cont : bb.contains bc := by
      rw [Ball48.contains_iff_abs]
      refine ⟨hbbOk, ?_⟩
      have hdist := ballCenter_dist hb
      have hS : (0 : ℝ) < (S48 : ℝ) := by norm_num [S48]
      have h1 : |bc - b₀| ≤ bb.radVal := by
        have heq : bc - b₀ = c * (b - b₀) := by ring
        rw [heq, abs_mul, abs_of_nonneg hc0]
        calc c * |b - b₀| ≤ 1 * bb.radVal := mul_le_mul hc1 hdist (abs_nonneg _) (by norm_num)
          _ = bb.radVal := one_mul _
      dsimp only [b₀] at h1
      unfold Ball48.centerVal Ball48.radVal at h1
      have h2 : |bc * (S48 : ℝ) - ((bb.mid : ℝ) - (O48 : ℝ))| =
          |bc - (((bb.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))| * (S48 : ℝ) := by
        have heq : bc * (S48 : ℝ) - ((bb.mid : ℝ) - (O48 : ℝ)) =
            (bc - (((bb.mid : ℝ) - (O48 : ℝ)) / (S48 : ℝ))) * (S48 : ℝ) := by
          field_simp [hS.ne']
        rw [heq, abs_mul, abs_of_pos hS]
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 hS.le).trans_eq (div_mul_cancel₀ _ hS.ne')
    -- Evaluate dGDu and dGDb at (uc, bc)
    have cdGDu : (Ball48.sub (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2)
        (bFABallWith bu bb (bB9Alt bb) (bA78Mvt bu))) (bDfADuBallWith bu bb (bB9Alt bb)))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 2) (bFAvgBallWith bu bb (bB9Alt bb)))
        (bDfAvgDuBallWith bu bb (bB9Alt bb)))) (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt (-4))
        (Ball48.sub (Ball48.ofInt 1) (bU8 bu))) (bU7 bu)) (Ball48.sq bb))).contains (dGDu_fn uc bc) := by
      have h12 := (Ball48.ok_of_sub hdGDuOk).1
      have h3 := (Ball48.ok_of_sub hdGDuOk).2
      have h1 := (Ball48.ok_of_sub h12).1
      have h2 := (Ball48.ok_of_sub h12).2
      have cfA := bFABallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (bA78Mvt_sound huc_cont)
        (Ball48.ok_of_mul (Ball48.ok_of_mul h1).1).2
      have cfavg := bFAvgBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont)
        (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
      have cdfA := bDfADuBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) huc0 huc1
        (Ball48.ok_of_mul h1).2
      have cdfavg := bDfAvgDuBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont)
        (Ball48.ok_of_mul h2).2
      have h3m1 := (Ball48.ok_of_mul h3).1
      have h3m2 := (Ball48.ok_of_mul h3m1).1
      have h1mu8 := (Ball48.ok_of_mul h3m2).2
      have c2a := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul h1).1).1
      have c2b := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1
      have cm4 := Ball48.ofInt_sound (-4) (Ball48.ok_of_mul h3m2).1
      have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mu8).1
      have cu8 := bU8_sound huc_cont (Ball48.ok_of_sub h1mu8).2
      have cu7 := bU7_sound huc_cont (Ball48.ok_of_mul h3m1).2
      have cb2 : (Ball48.sq bb).contains (bc ^ 2) := by
        simpa [pow_two] using Ball48.sq_sound hbc_cont (Ball48.ok_of_mul h3).2
      have t1 := Ball48.mul_sound (Ball48.mul_sound c2a cfA (Ball48.ok_of_mul h1).1) cdfA h1
      have t2 := Ball48.mul_sound (Ball48.mul_sound c2b cfavg (Ball48.ok_of_mul h2).1) cdfavg h2
      have t3 := Ball48.mul_sound (Ball48.mul_sound
        (Ball48.mul_sound cm4 (Ball48.sub_sound c1 cu8 h1mu8) h3m2) cu7 h3m1) cb2 h3
      have hres := Ball48.sub_sound (Ball48.sub_sound t1 t2 h12) t3 hdGDuOk
      convert hres using 1
      unfold dGDu_fn drhsDu_fn
      norm_num
    have cdGDb : (Ball48.sub (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2)
        (bFABallWith bu bb (bB9Alt bb) (bA78Mvt bu))) (bDfADbBall bu bb))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 2) (bFAvgBallWith bu bb (bB9Alt bb)))
        (bDfAvgDbBall bu bb))) (Ball48.mul (Ball48.mul (Ball48.ofRat 1 2)
        (Ball48.sq (Ball48.sub (Ball48.ofInt 1) (bU8 bu)))) bb)).contains (dGDb_fn uc bc) := by
      have h12 := (Ball48.ok_of_sub hdGDbOk).1
      have h3 := (Ball48.ok_of_sub hdGDbOk).2
      have h1 := (Ball48.ok_of_sub h12).1
      have h2 := (Ball48.ok_of_sub h12).2
      have cfA := bFABallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (bA78Mvt_sound huc_cont)
        (Ball48.ok_of_mul (Ball48.ok_of_mul h1).1).2
      have cfavg := bFAvgBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont)
        (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
      have cdfA := bDfADbBall_sound huc_cont hbc_cont (Ball48.ok_of_mul h1).2
      have cdfavg := bDfAvgDbBall_sound huc_cont hbc_cont (Ball48.ok_of_mul h2).2
      have h3m1 := (Ball48.ok_of_mul h3).1
      have hsq1mu8 := (Ball48.ok_of_mul h3m1).2
      have h1mu8 := Ball48.ok_of_sq hsq1mu8
      have c2a := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul h1).1).1
      have c2b := Ball48.ofInt_sound 2 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1
      have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul h3m1).1).2
      have c1 := Ball48.ofInt_sound 1 (Ball48.ok_of_sub h1mu8).1
      have cu8 := bU8_sound huc_cont (Ball48.ok_of_sub h1mu8).2
      have c1mu8sq := Ball48.sq_sound (Ball48.sub_sound c1 cu8 h1mu8) hsq1mu8
      rw [← pow_two] at c1mu8sq
      have t1 := Ball48.mul_sound (Ball48.mul_sound c2a cfA (Ball48.ok_of_mul h1).1) cdfA h1
      have t2 := Ball48.mul_sound (Ball48.mul_sound c2b cfavg (Ball48.ok_of_mul h2).1) cdfavg h2
      have t3 := Ball48.mul_sound (Ball48.mul_sound cHalf c1mu8sq h3m1) hbc_cont h3
      have hres := Ball48.sub_sound (Ball48.sub_sound t1 t2 h12) t3 hdGDbOk
      convert hres using 1
      unfold dGDb_fn drhsDb_fn
      norm_num
    have hpb := unit_box_bounds_G_partials huc0 huc1 hbc0 hbc1
    have cabsU := smallRho_ballAbs_sound cdGDu (Or.inr (abs_ok_rad_guard hpb.1)) hdGDuAbsOk
    have cabsB := smallRho_ballAbs_sound cdGDb (Or.inr (abs_ok_rad_guard hpb.2)) hdGDbAbsOk
    have cdu := ballNonnegRad_sound bu.rad
    have cdb := ballNonnegRad_sound bb.rad
    have cerr := Ball48.add_sound
      (Ball48.mul_sound cabsU cdu hduTermOk)
      (Ball48.mul_sound cabsB cdb hdbTermOk)
      herrOk
    have hpos := Ball48.isPos_sound hpred (Ball48.sub_sound hvalC cerr herrSubOk)
    have hdistU := ballCenter_dist hu
    have hdistB := ballCenter_dist hb
    have herr_ge : |dGDu_fn uc bc * (u - u₀) + dGDb_fn uc bc * (b - b₀)| ≤
        |dGDu_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dGDb_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      have h1 := abs_add_le (dGDu_fn uc bc * (u - u₀)) (dGDb_fn uc bc * (b - b₀))
      rw [abs_mul, abs_mul] at h1
      have huR : |u - u₀| ≤ (bu.rad : ℝ) / (S48 : ℝ) := hdistU
      have hbR : |b - b₀| ≤ (bb.rad : ℝ) / (S48 : ℝ) := hdistB
      have hmulU := mul_le_mul_of_nonneg_left huR (abs_nonneg (dGDu_fn uc bc))
      have hmulB := mul_le_mul_of_nonneg_left hbR (abs_nonneg (dGDb_fn uc bc))
      linarith
    have hdiff_le : |G_fn u b - G_fn u₀ b₀| ≤
        |dGDu_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dGDb_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      rw [← hslope]
      exact herr_ge
    linarith [(abs_le.mp hdiff_le).1]
  · simp [hvalPos] at hpred

theorem subcase_a_mvt :
    ∀ u b : ℝ, 0 ≤ u → u ≤ 9 / 10 → 0 ≤ b → b ≤ 1 → 0 < G_fn u b := by
  have h := verifySplitTree2D_sound_unit_box MflConj39SmallRhoV2Cert.predB2aMvt
    (fun u b => 0 ≤ u → u ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < G_fn u b)
    (fun bu bb hp _ _ _ _ hu0 hu1 hb0 hb1 u b hu hb hru0 hru1 hrb0 hrb1 =>
      predB2aMvt_leaf_sound hp hu0 hu1 hb0 hb1 hu hb hru0 hru1 hrb0 hrb1)
    0 1 9 10 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
    MflConj39SmallRhoV2Cert.treeB2aMvt MflConj39SmallRhoV2Cert.cert_bellman2_subcase_a_mvt
  intro u b hu0 hu9 hb0 hb1
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat, div_one] at h
  exact h u b hu0 hu9 hb0 hb1 hu0 (by linarith) hb0 hb1

/-! ## Subcase A Jensen (`cert_bellman2_subcase_a_jensen` on `[9/10, 1] × [0, 1]`) -/

noncomputable def nf2ppA98_fn (u b : ℝ) : ℝ :=
  (259 / 1280 : ℝ) +
  (27 / 50 : ℝ) * b ^ 5 * (A_fn u) ^ ((5 : ℝ) / 8) +
  (13 / 50 : ℝ) * b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8)

noncomputable def J_fn (u b : ℝ) : ℝ :=
  nf2ppA98_fn u b * (fA_fn u b + fAvg_fn u b) - 2 * (A_fn u) ^ ((9 : ℝ) / 8) * b ^ 2

noncomputable def dnfDu_fn (u b : ℝ) : ℝ :=
  u ^ 7 * ((27 / 20 : ℝ) * b ^ 5 * (A_fn u) ^ (-(3 : ℝ) / 8) +
    (117 / 100 : ℝ) * b ^ 9 * (A_fn u) ^ ((1 : ℝ) / 8))

noncomputable def dJDu_fn (u b : ℝ) : ℝ :=
  dnfDu_fn u b * (fA_fn u b + fAvg_fn u b) +
  nf2ppA98_fn u b * (dfADu_fn u b + dfAvgDu_fn u b) -
  9 * u ^ 7 * (A_fn u) ^ ((1 : ℝ) / 8) * b ^ 2

noncomputable def dnfDb_fn (u b : ℝ) : ℝ :=
  (27 / 10 : ℝ) * b ^ 4 * (A_fn u) ^ ((5 : ℝ) / 8) +
  (117 / 50 : ℝ) * b ^ 8 * (A_fn u) ^ ((9 : ℝ) / 8)

noncomputable def dJDb_fn (u b : ℝ) : ℝ :=
  dnfDb_fn u b * (fA_fn u b + fAvg_fn u b) +
  nf2ppA98_fn u b * (dfADb_fn u b + dfAvgDb_fn u b) -
  4 * (A_fn u) ^ ((9 : ℝ) / 8) * b

lemma hasDerivAt_line_J (u₀ b₀ du db t : ℝ) :
    let u := u₀ + t * du
    let b := b₀ + t * db
    HasDerivAt (fun s => J_fn (u₀ + s * du) (b₀ + s * db))
      (dJDu_fn u b * du + dJDb_fn u b * db) t := by
  intro u b
  have hu : HasDerivAt (fun s => u₀ + s * du) du t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t u₀).add ((hasDerivAt_id t).mul_const du)) (by ring)
  have hb : HasDerivAt (fun s => b₀ + s * db) db t :=
    hasDerivAt_eq_deriv ((hasDerivAt_const t b₀).add ((hasDerivAt_id t).mul_const db)) (by ring)
  have hu_eq : u₀ + t * du = u := rfl
  have hb_eq : b₀ + t * db = b := rfl
  have hA : HasDerivAt (fun s => A_fn (u₀ + s * du)) (4 * u ^ 7 * du) t := by
    have h := (hasDerivAt_A_fn u).comp t hu
    simpa only [Function.comp_def] using h
  have hApos : 0 < A_fn u := A_fn_pos u
  have hA78 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ ((7 : ℝ) / 8))
      (((7 : ℝ) / 8) * (A_fn u) ^ (-(1 : ℝ) / 8) * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by norm_num; ring)
  have hA32 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * Real.sqrt (A_fn u) * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by rw [Real.sqrt_eq_rpow]; norm_num; ring)
  have hA2 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ 2) (2 * A_fn u * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.fun_pow 2) (by rw [hu_eq]; norm_num)
  have hA58 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ ((5 : ℝ) / 8))
      (((5 : ℝ) / 8) * (A_fn u) ^ (-(3 : ℝ) / 8) * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by norm_num; ring)
  have hA98 : HasDerivAt (fun s => (A_fn (u₀ + s * du)) ^ ((9 : ℝ) / 8))
      (((9 : ℝ) / 8) * (A_fn u) ^ ((1 : ℝ) / 8) * (4 * u ^ 7 * du)) t :=
    hasDerivAt_eq_deriv (hA.rpow_const (Or.inl hApos.ne')) (by norm_num; ring)
  have hb2 : HasDerivAt (fun s => (b₀ + s * db) ^ 2) (2 * b * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 2) (by rw [hb_eq]; norm_num)
  have hb5 : HasDerivAt (fun s => (b₀ + s * db) ^ 5) (5 * b ^ 4 * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 5) (by rw [hb_eq]; norm_num)
  have hb9 : HasDerivAt (fun s => (b₀ + s * db) ^ 9) (9 * b ^ 8 * db) t :=
    hasDerivAt_eq_deriv (hb.fun_pow 9) (by rw [hb_eq]; norm_num)
  have hfA : HasDerivAt (fun s => fA_fn (u₀ + s * du) (b₀ + s * db))
      (dfADu_fn u b * du + dfADb_fn u b * db) t := by
    unfold fA_fn dfADu_fn dfADb_fn
    have t1 := hA78.const_mul (37 / 20 : ℝ)
    have t2 := (hb5.const_mul (18 / 25 : ℝ)).mul hA32
    have t3 := (hb9.const_mul (13 / 100 : ℝ)).mul hA2
    exact hasDerivAt_eq_deriv ((t1.sub t2).sub t3)
      (by rw [hu_eq, hb_eq]; ring)
  have hu7 : HasDerivAt (fun s => (u₀ + s * du) ^ 7) (7 * u ^ 6 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 7) (by rw [hu_eq]; norm_num)
  have hu12 : HasDerivAt (fun s => (u₀ + s * du) ^ 12) (12 * u ^ 11 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 12) (by rw [hu_eq]; norm_num)
  have hu16 : HasDerivAt (fun s => (u₀ + s * du) ^ 16) (16 * u ^ 15 * du) t :=
    hasDerivAt_eq_deriv (hu.fun_pow 16) (by rw [hu_eq]; norm_num)
  have hfAvg : HasDerivAt (fun s => fAvg_fn (u₀ + s * du) (b₀ + s * db))
      (dfAvgDu_fn u b * du + dfAvgDb_fn u b * db) t := by
    unfold fAvg_fn dfAvgDu_fn dfAvgDb_fn
    have t1 := ((hasDerivAt_const t (1 : ℝ)).add hu7).const_mul (37 / 40 : ℝ)
    have t2 := (hb5.const_mul (9 / 25 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).add hu12)
    have t3 := (hb9.const_mul (13 / 200 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).add hu16)
    exact hasDerivAt_eq_deriv ((t1.sub t2).sub t3)
      (by simp only [Pi.add_apply]; rw [hu_eq, hb_eq]; ring)
  have hnf : HasDerivAt (fun s => nf2ppA98_fn (u₀ + s * du) (b₀ + s * db))
      (dnfDu_fn u b * du + dnfDb_fn u b * db) t := by
    unfold nf2ppA98_fn dnfDu_fn dnfDb_fn
    have t1 := hasDerivAt_const t (259 / 1280 : ℝ)
    have t2 := (hb5.const_mul (27 / 50 : ℝ)).mul hA58
    have t3 := (hb9.const_mul (13 / 50 : ℝ)).mul hA98
    exact hasDerivAt_eq_deriv ((t1.add t2).add t3)
      (by rw [hu_eq, hb_eq]; ring)
  have hprod := hnf.mul (hfA.add hfAvg)
  have hsub := ((hA98.const_mul 2).mul hb2)
  have hJ := hprod.sub hsub
  unfold J_fn dJDu_fn dJDb_fn
  exact hasDerivAt_eq_deriv hJ
    (by simp only [Pi.add_apply]; rw [hu_eq, hb_eq]; ring)

private lemma unit_box_bounds_J_partials {u b : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |dJDu_fn u b| ≤ 10000 ∧ |dJDb_fn u b| ≤ 10000 := by
  have hA1 : A_fn u ≤ 1 := A_fn_le_one hu0 hu1
  have hApos : 0 ≤ A_fn u := (A_fn_pos u).le
  have hA18 : (A_fn u) ^ ((1 : ℝ) / 8) ≤ 1 := Real.rpow_le_one hApos hA1 (by norm_num)
  have hA58 : (A_fn u) ^ ((5 : ℝ) / 8) ≤ 1 := Real.rpow_le_one hApos hA1 (by norm_num)
  have hA98 : (A_fn u) ^ ((9 : ℝ) / 8) ≤ 1 := Real.rpow_le_one hApos hA1 (by norm_num)
  have hA78 : (A_fn u) ^ ((7 : ℝ) / 8) ≤ 1 := Real.rpow_le_one hApos hA1 (by norm_num)
  have hA32 : (A_fn u) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hApos hA1 (by norm_num)
  have hA18_nn : 0 ≤ (A_fn u) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hApos _
  have hA58_nn : 0 ≤ (A_fn u) ^ ((5 : ℝ) / 8) := Real.rpow_nonneg hApos _
  have hA98_nn : 0 ≤ (A_fn u) ^ ((9 : ℝ) / 8) := Real.rpow_nonneg hApos _
  have hA32_nn : 0 ≤ (A_fn u) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hApos _
  have hAsqrt_nn : 0 ≤ Real.sqrt (A_fn u) := Real.sqrt_nonneg _
  have hAsqrt_le : Real.sqrt (A_fn u) ≤ 1 := Real.sqrt_le_one.mpr hA1
  have hm18 := A_fn_rpow_m18_bounds hu0 hu1
  have hm38 := A_fn_rpow_m38_bounds hu0 hu1
  have hp : ∀ n : ℕ, 0 ≤ u ^ n ∧ u ^ n ≤ 1 := fun n => ⟨pow_nonneg hu0 n, pow_le_one₀ hu0 hu1⟩
  have hbp : ∀ n : ℕ, 0 ≤ b ^ n ∧ b ^ n ≤ 1 := fun n => ⟨pow_nonneg hb0 n, pow_le_one₀ hb0 hb1⟩
  have hfA : |fA_fn u b| ≤ 3 := by
    unfold fA_fn; rw [abs_le]
    have h2 : 0 ≤ b ^ 5 * (A_fn u) ^ ((3 : ℝ) / 2) := mul_nonneg (hbp 5).1 hA32_nn
    have h2' : b ^ 5 * (A_fn u) ^ ((3 : ℝ) / 2) ≤ 1 := my_mul_le_one (hbp 5).2 hA32_nn hA32
    have h3 : 0 ≤ b ^ 9 * (A_fn u) ^ 2 := mul_nonneg (hbp 9).1 (sq_nonneg _)
    have h3' : b ^ 9 * (A_fn u) ^ 2 ≤ 1 := my_mul_le_one (hbp 9).2 (sq_nonneg _) (by nlinarith)
    have h78_nn : 0 ≤ (A_fn u) ^ ((7 : ℝ) / 8) := Real.rpow_nonneg hApos _
    constructor <;> linarith only [hA78, h78_nn, h2, h2', h3, h3']
  have hfavg : |fAvg_fn u b| ≤ 3 := by
    unfold fAvg_fn; rw [abs_le]
    have h2 : 0 ≤ b ^ 5 * (1 + u ^ 12) := by nlinarith [(hbp 5).1, (hp 12).1]
    have h2' : b ^ 5 * (1 + u ^ 12) ≤ 2 := by nlinarith [(hbp 5).1, (hbp 5).2, (hp 12).1, (hp 12).2]
    have h3 : 0 ≤ b ^ 9 * (1 + u ^ 16) := by nlinarith [(hbp 9).1, (hp 16).1]
    have h3' : b ^ 9 * (1 + u ^ 16) ≤ 2 := by nlinarith [(hbp 9).1, (hbp 9).2, (hp 16).1, (hp 16).2]
    constructor <;> linarith only [(hp 7).1, (hp 7).2, h2, h2', h3, h3']
  have hnf : |nf2ppA98_fn u b| ≤ 2 := by
    unfold nf2ppA98_fn; rw [abs_le]
    have h2 : 0 ≤ b ^ 5 * (A_fn u) ^ ((5 : ℝ) / 8) := mul_nonneg (hbp 5).1 hA58_nn
    have h2' : b ^ 5 * (A_fn u) ^ ((5 : ℝ) / 8) ≤ 1 := my_mul_le_one (hbp 5).2 hA58_nn hA58
    have h3 : 0 ≤ b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8) := mul_nonneg (hbp 9).1 hA98_nn
    have h3' : b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8) ≤ 1 := my_mul_le_one (hbp 9).2 hA98_nn hA98
    constructor <;> linarith only [h2, h2', h3, h3']
  have hdfADu : |dfADu_fn u b| ≤ 20 := by
    unfold dfADu_fn
    have h1 : |(259 / 40 : ℝ) * (A_fn u) ^ (-(1 : ℝ) / 8) -
        (108 / 25 : ℝ) * b ^ 5 * Real.sqrt (A_fn u) -
        (26 / 25 : ℝ) * b ^ 9 * A_fn u| ≤ 20 := by
      rw [abs_le]
      have ha : 0 ≤ b ^ 5 * Real.sqrt (A_fn u) := mul_nonneg (hbp 5).1 hAsqrt_nn
      have ha' : b ^ 5 * Real.sqrt (A_fn u) ≤ 1 := my_mul_le_one (hbp 5).2 hAsqrt_nn hAsqrt_le
      have hb' : 0 ≤ b ^ 9 * A_fn u := mul_nonneg (hbp 9).1 hApos
      have hb'' : b ^ 9 * A_fn u ≤ 1 := my_mul_le_one (hbp 9).2 hApos hA1
      constructor <;> linarith only [hm18.1, hm18.2, ha, ha', hb', hb'']
    rw [abs_mul, abs_of_nonneg (hp 7).1]
    exact (mul_le_of_le_one_left (by positivity) (hp 7).2).trans h1
  have hdfAvgDu : |dfAvgDu_fn u b| ≤ 20 := by
    unfold dfAvgDu_fn; rw [abs_le]
    have ha : 0 ≤ b ^ 5 * u ^ 11 := mul_nonneg (hbp 5).1 (hp 11).1
    have ha' : b ^ 5 * u ^ 11 ≤ 1 := my_mul_le_one (hbp 5).2 (hp 11).1 (hp 11).2
    have hb' : 0 ≤ b ^ 9 * u ^ 15 := mul_nonneg (hbp 9).1 (hp 15).1
    have hb'' : b ^ 9 * u ^ 15 ≤ 1 := my_mul_le_one (hbp 9).2 (hp 15).1 (hp 15).2
    constructor <;> linarith only [(hp 6).1, (hp 6).2, ha, ha', hb', hb'']
  have hdfADb : |dfADb_fn u b| ≤ 10 := by
    unfold dfADb_fn; rw [abs_le]
    have h1 : 0 ≤ b ^ 4 * (A_fn u) ^ ((3 : ℝ) / 2) := mul_nonneg (hbp 4).1 hA32_nn
    have h1' : b ^ 4 * (A_fn u) ^ ((3 : ℝ) / 2) ≤ 1 := my_mul_le_one (hbp 4).2 hA32_nn hA32
    have h2 : 0 ≤ b ^ 8 * (A_fn u) ^ 2 := mul_nonneg (hbp 8).1 (sq_nonneg _)
    have h2' : b ^ 8 * (A_fn u) ^ 2 ≤ 1 := my_mul_le_one (hbp 8).2 (sq_nonneg _) (by nlinarith only [hApos, hA1])
    constructor <;> linarith only [h1, h1', h2, h2']
  have hdfAvgDb : |dfAvgDb_fn u b| ≤ 10 := by
    unfold dfAvgDb_fn; rw [abs_le]
    have h1 : 0 ≤ b ^ 4 * (1 + u ^ 12) := by nlinarith [(hbp 4).1, (hp 12).1]
    have h1' : b ^ 4 * (1 + u ^ 12) ≤ 2 := by nlinarith [(hbp 4).1, (hbp 4).2, (hp 12).1, (hp 12).2]
    have h2 : 0 ≤ b ^ 8 * (1 + u ^ 16) := by nlinarith [(hbp 8).1, (hp 16).1]
    have h2' : b ^ 8 * (1 + u ^ 16) ≤ 2 := by nlinarith [(hbp 8).1, (hbp 8).2, (hp 16).1, (hp 16).2]
    constructor <;> linarith only [h1, h1', h2, h2']
  have hdnfDu : |dnfDu_fn u b| ≤ 5 := by
    unfold dnfDu_fn
    have h1 : |(27 / 20 : ℝ) * b ^ 5 * (A_fn u) ^ (-(3 : ℝ) / 8) +
        (117 / 100 : ℝ) * b ^ 9 * (A_fn u) ^ ((1 : ℝ) / 8)| ≤ 5 := by
      rw [abs_le]
      have ha : 0 ≤ b ^ 5 * (A_fn u) ^ (-(3 : ℝ) / 8) :=
        mul_nonneg (hbp 5).1 (by linarith only [hm38.1])
      have ha' : b ^ 5 * (A_fn u) ^ (-(3 : ℝ) / 8) ≤ (1300 : ℝ) / 1000 :=
        (mul_le_of_le_one_left (by linarith only [hm38.1]) (hbp 5).2).trans hm38.2
      have hb' : 0 ≤ b ^ 9 * (A_fn u) ^ ((1 : ℝ) / 8) := mul_nonneg (hbp 9).1 hA18_nn
      have hb'' : b ^ 9 * (A_fn u) ^ ((1 : ℝ) / 8) ≤ 1 := my_mul_le_one (hbp 9).2 hA18_nn hA18
      constructor <;> linarith only [ha, ha', hb', hb'']
    rw [abs_mul, abs_of_nonneg (hp 7).1]
    exact (mul_le_of_le_one_left (by positivity) (hp 7).2).trans h1
  have hdnfDb : |dnfDb_fn u b| ≤ 10 := by
    unfold dnfDb_fn; rw [abs_le]
    have ha : 0 ≤ b ^ 4 * (A_fn u) ^ ((5 : ℝ) / 8) := mul_nonneg (hbp 4).1 hA58_nn
    have ha' : b ^ 4 * (A_fn u) ^ ((5 : ℝ) / 8) ≤ 1 := my_mul_le_one (hbp 4).2 hA58_nn hA58
    have hb' : 0 ≤ b ^ 8 * (A_fn u) ^ ((9 : ℝ) / 8) := mul_nonneg (hbp 8).1 hA98_nn
    have hb'' : b ^ 8 * (A_fn u) ^ ((9 : ℝ) / 8) ≤ 1 := my_mul_le_one (hbp 8).2 hA98_nn hA98
    constructor <;> linarith only [ha, ha', hb', hb'']
  constructor
  · unfold dJDu_fn
    have hrem : |9 * u ^ 7 * (A_fn u) ^ ((1 : ℝ) / 8) * b ^ 2| ≤ 9 := by
      rw [abs_le]
      have h0 : 0 ≤ u ^ 7 * (A_fn u) ^ ((1 : ℝ) / 8) * b ^ 2 :=
        mul_nonneg (mul_nonneg (hp 7).1 hA18_nn) (hbp 2).1
      have h1 : u ^ 7 * (A_fn u) ^ ((1 : ℝ) / 8) * b ^ 2 ≤ 1 :=
        my_mul_le_one (my_mul_le_one (hp 7).2 hA18_nn hA18) (hbp 2).1 (hbp 2).2
      constructor <;> linarith only [h0, h1]
    have hs := abs_sub (dnfDu_fn u b * (fA_fn u b + fAvg_fn u b) +
      nf2ppA98_fn u b * (dfADu_fn u b + dfAvgDu_fn u b)) (9 * u ^ 7 * (A_fn u) ^ ((1 : ℝ) / 8) * b ^ 2)
    have ha := abs_add_le (dnfDu_fn u b * (fA_fn u b + fAvg_fn u b))
      (nf2ppA98_fn u b * (dfADu_fn u b + dfAvgDu_fn u b))
    have hm1 : |dnfDu_fn u b * (fA_fn u b + fAvg_fn u b)| ≤ 5 * (3 + 3) := by
      rw [abs_mul]
      exact mul_le_mul hdnfDu (le_trans (abs_add_le _ _) (by linarith only [hfA, hfavg])) (abs_nonneg _) (by norm_num)
    have hm2 : |nf2ppA98_fn u b * (dfADu_fn u b + dfAvgDu_fn u b)| ≤ 2 * (20 + 20) := by
      rw [abs_mul]
      exact mul_le_mul hnf (le_trans (abs_add_le _ _) (by linarith only [hdfADu, hdfAvgDu])) (abs_nonneg _) (by norm_num)
    linarith only [hs, ha, hm1, hm2, hrem]
  · unfold dJDb_fn
    have hrem : |4 * (A_fn u) ^ ((9 : ℝ) / 8) * b| ≤ 4 := by
      rw [abs_le]
      have h0 : 0 ≤ (A_fn u) ^ ((9 : ℝ) / 8) * b := mul_nonneg hA98_nn hb0
      have h1 : (A_fn u) ^ ((9 : ℝ) / 8) * b ≤ 1 := my_mul_le_one hA98 hb0 hb1
      constructor <;> linarith only [h0, h1]
    have hs := abs_sub (dnfDb_fn u b * (fA_fn u b + fAvg_fn u b) +
      nf2ppA98_fn u b * (dfADb_fn u b + dfAvgDb_fn u b)) (4 * (A_fn u) ^ ((9 : ℝ) / 8) * b)
    have ha := abs_add_le (dnfDb_fn u b * (fA_fn u b + fAvg_fn u b))
      (nf2ppA98_fn u b * (dfADb_fn u b + dfAvgDb_fn u b))
    have hm1 : |dnfDb_fn u b * (fA_fn u b + fAvg_fn u b)| ≤ 10 * (3 + 3) := by
      rw [abs_mul]
      exact mul_le_mul hdnfDb (le_trans (abs_add_le _ _) (by linarith only [hfA, hfavg])) (abs_nonneg _) (by norm_num)
    have hm2 : |nf2ppA98_fn u b * (dfADb_fn u b + dfAvgDb_fn u b)| ≤ 2 * (10 + 10) := by
      rw [abs_mul]
      exact mul_le_mul hnf (le_trans (abs_add_le _ _) (by linarith only [hdfADb, hdfAvgDb])) (abs_nonneg _) (by norm_num)
    linarith only [hs, ha, hm1, hm2, hrem]

def bNf2ppA98Ball (bu bb : Ball48) : Ball48 :=
  let A := bABall bu
  let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  let A58 := Ball48.mul (Ball48.sq (Ball48.sq A18)) A18
  let A98 := Ball48.mul A A18
  Ball48.add
    (Ball48.add (Ball48.ofRat 259 1280) (Ball48.mul (Ball48.mul (Ball48.ofRat 27 50) (bB5 bb)) A58))
    (Ball48.mul (Ball48.mul (Ball48.ofRat 13 50) (bB9 bb)) A98)

private lemma bNf2ppA98Ball_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b) (hok : (bNf2ppA98Ball bu bb).ok = true) :
    (bNf2ppA98Ball bu bb).contains (nf2ppA98_fn u b) := by
  unfold bNf2ppA98Ball at hok ⊢
  dsimp only at hok ⊢
  set A := bABall bu
  set A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  set A58 := Ball48.mul (Ball48.sq (Ball48.sq A18)) A18
  set A98 := Ball48.mul A A18
  have h12 := (Ball48.ok_of_add hok).1
  have h3 := (Ball48.ok_of_add hok).2
  have h1 := (Ball48.ok_of_add h12).1
  have h2 := (Ball48.ok_of_add h12).2
  have h58 := (Ball48.ok_of_mul h2).2
  have h48 := (Ball48.ok_of_mul h58).1
  have h28 := Ball48.ok_of_sq h48
  have h18 := Ball48.ok_of_sq h28
  have h14 := Ball48.ok_of_sqrt h18
  have h12s := Ball48.ok_of_sqrt h14
  have hA := Ball48.ok_of_sqrt h12s
  have h98 := (Ball48.ok_of_mul h3).2
  have cA := bABall_sound hu hA
  have c14 := (Ball48.sqrt_sound cA h12s).2
  have c12 := (Ball48.sqrt_sound c14 h14).2
  have c18 := (Ball48.sqrt_sound c12 h18).2
  set A18R := Real.sqrt (Real.sqrt (Real.sqrt (A_fn u)))
  have hid := A_fn_rpow_identities u
  have c28 : (Ball48.sq A18).contains (A18R ^ 2) := by simpa [pow_two] using Ball48.sq_sound c18 h28
  have c48 : (Ball48.sq (Ball48.sq A18)).contains (A18R ^ 4) := by
    simpa [show A18R ^ 2 * A18R ^ 2 = A18R ^ 4 by ring] using Ball48.sq_sound c28 h48
  have c58 : A58.contains ((A_fn u) ^ ((5 : ℝ) / 8)) := by
    have h := Ball48.mul_sound c48 c18 h58
    rw [show A18R ^ 4 * A18R = A18R ^ 5 by ring, hid.1] at h
    exact h
  have c98 : A98.contains ((A_fn u) ^ ((9 : ℝ) / 8)) := by
    have h := Ball48.mul_sound cA c18 h98
    rw [hid.2.2.1] at h
    exact h
  have cb5 := bB5_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
  have cb9 := bB9_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).2
  have c259 := (Ball48.ofRat_sound 259 1280 h1).2
  have c27 := (Ball48.ofRat_sound 27 50 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1).2
  have c13 := (Ball48.ofRat_sound 13 50 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).1).2
  have t2 := Ball48.mul_sound (Ball48.mul_sound c27 cb5 (Ball48.ok_of_mul h2).1) c58 h2
  have t3 := Ball48.mul_sound (Ball48.mul_sound c13 cb9 (Ball48.ok_of_mul h3).1) c98 h3
  exact Ball48.add_sound (Ball48.add_sound c259 t2 h12) t3 hok

def bNf2ppA98BallWith (bu bb b9 : Ball48) : Ball48 :=
  let A := bABall bu
  let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  let A58 := Ball48.mul (Ball48.sq (Ball48.sq A18)) A18
  let A98 := Ball48.mul A A18
  Ball48.add
    (Ball48.add (Ball48.ofRat 259 1280) (Ball48.mul (Ball48.mul (Ball48.ofRat 27 50) (bB5 bb)) A58))
    (Ball48.mul (Ball48.mul (Ball48.ofRat 13 50) b9) A98)

private lemma bNf2ppA98BallWith_sound {bu bb b9 : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hb9 : b9.ok = true → b9.contains (b ^ 9))
    (hok : (bNf2ppA98BallWith bu bb b9).ok = true) :
    (bNf2ppA98BallWith bu bb b9).contains (nf2ppA98_fn u b) := by
  unfold bNf2ppA98BallWith at hok ⊢
  dsimp only at hok ⊢
  set A := bABall bu
  set A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  set A58 := Ball48.mul (Ball48.sq (Ball48.sq A18)) A18
  set A98 := Ball48.mul A A18
  have h12 := (Ball48.ok_of_add hok).1
  have h3 := (Ball48.ok_of_add hok).2
  have h1 := (Ball48.ok_of_add h12).1
  have h2 := (Ball48.ok_of_add h12).2
  have h58 := (Ball48.ok_of_mul h2).2
  have h48 := (Ball48.ok_of_mul h58).1
  have h28 := Ball48.ok_of_sq h48
  have h18 := Ball48.ok_of_sq h28
  have h14 := Ball48.ok_of_sqrt h18
  have h12s := Ball48.ok_of_sqrt h14
  have hA := Ball48.ok_of_sqrt h12s
  have h98 := (Ball48.ok_of_mul h3).2
  have cA := bABall_sound hu hA
  have c14 := (Ball48.sqrt_sound cA h12s).2
  have c12 := (Ball48.sqrt_sound c14 h14).2
  have c18 := (Ball48.sqrt_sound c12 h18).2
  set A18R := Real.sqrt (Real.sqrt (Real.sqrt (A_fn u)))
  have hid := A_fn_rpow_identities u
  have c28 : (Ball48.sq A18).contains (A18R ^ 2) := by simpa [pow_two] using Ball48.sq_sound c18 h28
  have c48 : (Ball48.sq (Ball48.sq A18)).contains (A18R ^ 4) := by
    simpa [show A18R ^ 2 * A18R ^ 2 = A18R ^ 4 by ring] using Ball48.sq_sound c28 h48
  have c58 : A58.contains ((A_fn u) ^ ((5 : ℝ) / 8)) := by
    have h := Ball48.mul_sound c48 c18 h58
    rw [show A18R ^ 4 * A18R = A18R ^ 5 by ring, hid.1] at h
    exact h
  have c98 : A98.contains ((A_fn u) ^ ((9 : ℝ) / 8)) := by
    have h := Ball48.mul_sound cA c18 h98
    rw [hid.2.2.1] at h
    exact h
  have cb5 := bB5_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
  have cb9 := hb9 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).2
  have c259 := (Ball48.ofRat_sound 259 1280 h1).2
  have c27 := (Ball48.ofRat_sound 27 50 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1).2
  have c13 := (Ball48.ofRat_sound 13 50 (Ball48.ok_of_mul (Ball48.ok_of_mul h3).1).1).2
  have t2 := Ball48.mul_sound (Ball48.mul_sound c27 cb5 (Ball48.ok_of_mul h2).1) c58 h2
  have t3 := Ball48.mul_sound (Ball48.mul_sound c13 cb9 (Ball48.ok_of_mul h3).1) c98 h3
  exact Ball48.add_sound (Ball48.add_sound c259 t2 h12) t3 hok

private lemma evalJB2a_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hok : (MflConj39SmallRhoV2Cert.evalJB2a bu bb).ok = true) :
    (MflConj39SmallRhoV2Cert.evalJB2a bu bb).contains (J_fn u b) := by
  unfold MflConj39SmallRhoV2Cert.evalJB2a at hok ⊢
  let A := bABall bu
  let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  let A98 := Ball48.mul A A18
  change (Ball48.sub (Ball48.mul (bNf2ppA98Ball bu bb)
      (Ball48.add (bFABallWith bu bb (bB9 bb) (bA78J bu)) (bFAvgBall bu bb)))
    (Ball48.mul (Ball48.mul (Ball48.ofInt 2) A98) (Ball48.sq bb))).ok = true at hok
  change (Ball48.sub (Ball48.mul (bNf2ppA98Ball bu bb)
      (Ball48.add (bFABallWith bu bb (bB9 bb) (bA78J bu)) (bFAvgBall bu bb)))
    (Ball48.mul (Ball48.mul (Ball48.ofInt 2) A98) (Ball48.sq bb))).contains (J_fn u b)
  have h1 := (Ball48.ok_of_sub hok).1
  have h2 := (Ball48.ok_of_sub hok).2
  have hnfOk := (Ball48.ok_of_mul h1).1
  have hsScOk := (Ball48.ok_of_mul h1).2
  have cnf := bNf2ppA98Ball_sound hu hb hnfOk
  have csSc := Ball48.add_sound
    (bFABallWith_sound hu hb (bB9_sound hb) (bA78J_sound hu) (Ball48.ok_of_add hsScOk).1)
    (bFAvgBall_sound hu hb (Ball48.ok_of_add hsScOk).2) hsScOk
  have h2A98Ok := (Ball48.ok_of_mul h2).1
  have h98Ok := (Ball48.ok_of_mul h2A98Ok).2
  have h18Ok := (Ball48.ok_of_mul h98Ok).2
  have h14Ok := Ball48.ok_of_sqrt h18Ok
  have h12Ok := Ball48.ok_of_sqrt h14Ok
  have cA := bABall_sound hu (Ball48.ok_of_sqrt h12Ok)
  have c18 := (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.sqrt_sound cA h12Ok).2 h14Ok).2 h18Ok).2
  have hid := A_fn_rpow_identities u
  have c98 : A98.contains ((A_fn u) ^ ((9 : ℝ) / 8)) := by
    simpa [hid.2.2.1] using Ball48.mul_sound cA c18 h98Ok
  have c2 := Ball48.ofInt_sound 2 (Ball48.ok_of_mul h2A98Ok).1
  have cb2 : (Ball48.sq bb).contains (b ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound hb (Ball48.ok_of_mul h2).2
  have t1 := Ball48.mul_sound cnf csSc h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c2 c98 h2A98Ok) cb2 h2
  exact Ball48.sub_sound t1 t2 hok

def bDnfDuBallWith (bu bb b9 : Ball48) : Ball48 :=
  let u2 := Ball48.sq bu
  let u4 := Ball48.sq u2
  let u6 := Ball48.mul u4 u2
  let u7 := Ball48.mul u6 bu
  let A := bABall bu
  let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  let am38 := MflConj39SmallRhoV2Cert.ballOfInterval 1 1 1300 1000
  Ball48.mul u7
    (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofRat 27 20) (bB5 bb)) am38)
                (Ball48.mul (Ball48.mul (Ball48.ofRat 117 100) b9) A18))

def bDnfDuBall (bu bb : Ball48) : Ball48 := bDnfDuBallWith bu bb (bB9 bb)

def bDnfDbBall (bu bb : Ball48) : Ball48 :=
  let b2 := Ball48.sq bb
  let b4 := Ball48.sq b2
  let b8 := Ball48.sq b4
  let A := bABall bu
  let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  let A58 := Ball48.mul (Ball48.sq (Ball48.sq A18)) A18
  let A98 := Ball48.mul A A18
  Ball48.add
    (Ball48.mul (Ball48.mul (Ball48.ofRat 27 10) b4) A58)
    (Ball48.mul (Ball48.mul (Ball48.ofRat 117 50) b8) A98)

private lemma bDnfDuBallWith_sound {bu bb b9 : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b)
    (hb9 : b9.ok = true → b9.contains (b ^ 9))
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hok : (bDnfDuBallWith bu bb b9).ok = true) :
    (bDnfDuBallWith bu bb b9).contains (dnfDu_fn u b) := by
  unfold bDnfDuBallWith at hok ⊢
  dsimp only at hok ⊢
  have hu7Ok := (Ball48.ok_of_mul hok).1
  have haddOk := (Ball48.ok_of_mul hok).2
  have hu6Ok := (Ball48.ok_of_mul hu7Ok).1
  have hu4Ok := (Ball48.ok_of_mul hu6Ok).1
  have hu2Ok := (Ball48.ok_of_mul hu6Ok).2
  have cu2 : (Ball48.sq bu).contains (u ^ 2) := by simpa [pow_two] using Ball48.sq_sound hu hu2Ok
  have cu4 : (Ball48.sq (Ball48.sq bu)).contains (u ^ 4) := by
    simpa [show u ^ 2 * u ^ 2 = u ^ 4 by ring] using Ball48.sq_sound cu2 hu4Ok
  have cu6 : (Ball48.mul (Ball48.sq (Ball48.sq bu)) (Ball48.sq bu)).contains (u ^ 6) := by
    simpa [show u ^ 4 * u ^ 2 = u ^ 6 by ring] using Ball48.mul_sound cu4 cu2 hu6Ok
  have cu7 := Ball48.mul_sound cu6 hu hu7Ok
  rw [show u ^ 6 * u = u ^ 7 by ring] at cu7
  have h1 := (Ball48.ok_of_add haddOk).1
  have h2 := (Ball48.ok_of_add haddOk).2
  have hm38 := A_fn_rpow_m38_bounds hu0 hu1
  have cam38 := smallRho_ballOfInterval_sound (Ball48.ok_of_mul h1).2
    (by simpa using hm38.1) (by simpa using hm38.2)
  have h18Ok := (Ball48.ok_of_mul h2).2
  have h14Ok := Ball48.ok_of_sqrt h18Ok
  have h12Ok := Ball48.ok_of_sqrt h14Ok
  have cA := bABall_sound hu (Ball48.ok_of_sqrt h12Ok)
  have c18 : (Ball48.sqrt (Ball48.sqrt (Ball48.sqrt (bABall bu)))).contains ((A_fn u) ^ ((1 : ℝ) / 8)) := by
    have h := (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.sqrt_sound cA h12Ok).2 h14Ok).2 h18Ok).2
    have hA : 0 ≤ A_fn u := (A_fn_pos u).le
    have h18eq : Real.sqrt (Real.sqrt (Real.sqrt (A_fn u))) = (A_fn u) ^ ((1 : ℝ) / 8) := by
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hA, ← Real.rpow_mul hA]
      norm_num
    rwa [h18eq] at h
  have cb5 := bB5_sound hb (Ball48.ok_of_mul (Ball48.ok_of_mul h1).1).2
  have cb9 := hb9 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).2
  have c27 := (Ball48.ofRat_sound 27 20 (Ball48.ok_of_mul (Ball48.ok_of_mul h1).1).1).2
  have c117 := (Ball48.ofRat_sound 117 100 (Ball48.ok_of_mul (Ball48.ok_of_mul h2).1).1).2
  have t1 := Ball48.mul_sound (Ball48.mul_sound c27 cb5 (Ball48.ok_of_mul h1).1) cam38 h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c117 cb9 (Ball48.ok_of_mul h2).1) c18 h2
  exact Ball48.mul_sound cu7 (Ball48.add_sound t1 t2 haddOk) hok

private lemma bDnfDbBall_sound {bu bb : Ball48} {u b : ℝ}
    (hu : bu.contains u) (hb : bb.contains b) (hok : (bDnfDbBall bu bb).ok = true) :
    (bDnfDbBall bu bb).contains (dnfDb_fn u b) := by
  unfold bDnfDbBall at hok ⊢
  dsimp only at hok ⊢
  set A := bABall bu
  set A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
  set A58 := Ball48.mul (Ball48.sq (Ball48.sq A18)) A18
  set A98 := Ball48.mul A A18
  have h1 := (Ball48.ok_of_add hok).1
  have h2 := (Ball48.ok_of_add hok).2
  have h58 := (Ball48.ok_of_mul h1).2
  have h48 := (Ball48.ok_of_mul h58).1
  have h28 := Ball48.ok_of_sq h48
  have h18 := Ball48.ok_of_sq h28
  have h14 := Ball48.ok_of_sqrt h18
  have h12 := Ball48.ok_of_sqrt h14
  have hA := Ball48.ok_of_sqrt h12
  have h98 := (Ball48.ok_of_mul h2).2
  have h1m := (Ball48.ok_of_mul h1).1
  have h2m := (Ball48.ok_of_mul h2).1
  have hb4Ok := (Ball48.ok_of_mul h1m).2
  have hb2Ok := Ball48.ok_of_sq hb4Ok
  have hb8Ok := (Ball48.ok_of_mul h2m).2
  have cb2 : (Ball48.sq bb).contains (b ^ 2) := by simpa [pow_two] using Ball48.sq_sound hb hb2Ok
  have cb4 : (Ball48.sq (Ball48.sq bb)).contains (b ^ 4) := by
    simpa [show b ^ 2 * b ^ 2 = b ^ 4 by ring] using Ball48.sq_sound cb2 hb4Ok
  have cb8 : (Ball48.sq (Ball48.sq (Ball48.sq bb))).contains (b ^ 8) := by
    simpa [show b ^ 4 * b ^ 4 = b ^ 8 by ring] using Ball48.sq_sound cb4 hb8Ok
  have cA := bABall_sound hu hA
  have c14 := (Ball48.sqrt_sound cA h12).2
  have c12 := (Ball48.sqrt_sound c14 h14).2
  have c18 := (Ball48.sqrt_sound c12 h18).2
  set A18R := Real.sqrt (Real.sqrt (Real.sqrt (A_fn u)))
  have hid := A_fn_rpow_identities u
  have c28 : (Ball48.sq A18).contains (A18R ^ 2) := by simpa [pow_two] using Ball48.sq_sound c18 h28
  have c48 : (Ball48.sq (Ball48.sq A18)).contains (A18R ^ 4) := by
    simpa [show A18R ^ 2 * A18R ^ 2 = A18R ^ 4 by ring] using Ball48.sq_sound c28 h48
  have c58 : A58.contains ((A_fn u) ^ ((5 : ℝ) / 8)) := by
    have h := Ball48.mul_sound c48 c18 h58
    rw [show A18R ^ 4 * A18R = A18R ^ 5 by ring, hid.1] at h
    exact h
  have c98 : A98.contains ((A_fn u) ^ ((9 : ℝ) / 8)) := by
    have h := Ball48.mul_sound cA c18 h98
    rw [hid.2.2.1] at h
    exact h
  have c27 := (Ball48.ofRat_sound 27 10 (Ball48.ok_of_mul h1m).1).2
  have c117 := (Ball48.ofRat_sound 117 50 (Ball48.ok_of_mul h2m).1).2
  have t1 := Ball48.mul_sound (Ball48.mul_sound c27 cb4 h1m) c58 h1
  have t2 := Ball48.mul_sound (Ball48.mul_sound c117 cb8 h2m) c98 h2
  exact Ball48.add_sound t1 t2 hok

private lemma predB2aJensen_leaf_sound {bu bb : Ball48}
    (hpred : MflConj39SmallRhoV2Cert.predB2aJensen bu bb = true)
    (hu0 : 0 ≤ bu.centerVal) (hu1 : bu.centerVal ≤ 1)
    (hb0 : 0 ≤ bb.centerVal) (hb1 : bb.centerVal ≤ 1)
    {u b : ℝ} (hu : bu.contains u) (hb : bb.contains b)
    (hru0 : 0 ≤ u) (hru1 : u ≤ 1) (hrb0 : 0 ≤ b) (hrb1 : b ≤ 1) :
    0 < J_fn u b := by
  unfold MflConj39SmallRhoV2Cert.predB2aJensen at hpred
  set valC := MflConj39SmallRhoV2Cert.evalJB2a (MflConj39SmallRhoV2Cert.ballCenter bu)
    (MflConj39SmallRhoV2Cert.ballCenter bb)
  by_cases hvalPos : valC.isPos = true
  · simp only [hvalPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpred
    have herrSubOk := Ball48.ok_of_isPos hpred
    have hvalCOk := (Ball48.ok_of_sub herrSubOk).1
    have herrOk := (Ball48.ok_of_sub herrSubOk).2
    have hduTermOk := (Ball48.ok_of_add herrOk).1
    have hdbTermOk := (Ball48.ok_of_add herrOk).2
    have hdJDuAbsOk := (Ball48.ok_of_mul hduTermOk).1
    have hdJDuAbsOk' := hdJDuAbsOk
    rw [smallRho_ballAbs_eq] at hdJDuAbsOk'
    have hdJDbAbsOk := (Ball48.ok_of_mul hdbTermOk).1
    have hdJDbAbsOk' := hdJDbAbsOk
    rw [smallRho_ballAbs_eq] at hdJDbAbsOk'
    let sSc := Ball48.add (bFABallWith bu bb (bB9Alt bb) (bA78J bu)) (bFAvgBallWith bu bb (bB9Alt bb))
    let nf2pp := bNf2ppA98BallWith bu bb (bB9Alt bb)
    let A := bABall bu
    let A18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt A))
    let A98 := Ball48.mul A A18
    have hdJDuOk : (Ball48.sub (Ball48.add (Ball48.mul (bDnfDuBallWith bu bb (bB9Alt bb)) sSc)
        (Ball48.mul nf2pp (Ball48.add (bDfADuBallWith bu bb (bB9Alt bb)) (bDfAvgDuBallWith bu bb (bB9Alt bb)))))
        (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (bU7 bu)) A18) (Ball48.sq bb))).ok = true :=
      Ball48.ok_of_abs hdJDuAbsOk'
    have hdJDbOk : (Ball48.sub (Ball48.add (Ball48.mul (bDnfDbBall bu bb) sSc)
        (Ball48.mul nf2pp (Ball48.add (bDfADbBall bu bb) (bDfAvgDbBall bu bb))))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 4) A98) bb)).ok = true :=
      Ball48.ok_of_abs hdJDbAbsOk'
    have hbuOk : bu.ok = true := ((Ball48.contains_iff_abs bu u).mp hu).1
    have hbbOk : bb.ok = true := ((Ball48.contains_iff_abs bb b).mp hb).1
    have huc := ballCenter_sound hbuOk
    have hbc := ballCenter_sound hbbOk
    have hvalC := evalJB2a_sound huc hbc hvalCOk
    set u₀ := bu.centerVal
    set b₀ := bb.centerVal
    have hmvt := exists_hasDerivAt_eq_slope
      (fun t => J_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)))
      (fun t => dJDu_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (u - u₀) +
                dJDb_fn (u₀ + t * (u - u₀)) (b₀ + t * (b - b₀)) * (b - b₀))
      (by norm_num : (0 : ℝ) < 1)
      (fun t _ => (hasDerivAt_line_J u₀ b₀ (u - u₀) (b - b₀) t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_line_J u₀ b₀ (u - u₀) (b - b₀) t)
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
    have cdJDu : (Ball48.sub (Ball48.add (Ball48.mul (bDnfDuBallWith bu bb (bB9Alt bb)) sSc)
        (Ball48.mul nf2pp (Ball48.add (bDfADuBallWith bu bb (bB9Alt bb)) (bDfAvgDuBallWith bu bb (bB9Alt bb)))))
        (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (bU7 bu)) A18) (Ball48.sq bb))).contains
        (dJDu_fn uc bc) := by
      have hadd := (Ball48.ok_of_sub hdJDuOk).1
      have h3 := (Ball48.ok_of_sub hdJDuOk).2
      have h1 := (Ball48.ok_of_add hadd).1
      have h2 := (Ball48.ok_of_add hadd).2
      have hsScOk := (Ball48.ok_of_mul h1).2
      have hdfOk := (Ball48.ok_of_mul h2).2
      have csSc := Ball48.add_sound
        (bFABallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (bA78J_sound huc_cont) (Ball48.ok_of_add hsScOk).1)
        (bFAvgBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (Ball48.ok_of_add hsScOk).2) hsScOk
      have cnf := bNf2ppA98BallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (Ball48.ok_of_mul h2).1
      have cdnf := bDnfDuBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) huc0 huc1 (Ball48.ok_of_mul h1).1
      have cdf := Ball48.add_sound
        (bDfADuBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) huc0 huc1 (Ball48.ok_of_add hdfOk).1)
        (bDfAvgDuBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (Ball48.ok_of_add hdfOk).2) hdfOk
      have h3m1 := (Ball48.ok_of_mul h3).1
      have h3m2 := (Ball48.ok_of_mul h3m1).1
      have h18Ok := (Ball48.ok_of_mul h3m1).2
      have h14Ok := Ball48.ok_of_sqrt h18Ok
      have h12Ok := Ball48.ok_of_sqrt h14Ok
      have cA := bABall_sound huc_cont (Ball48.ok_of_sqrt h12Ok)
      have c18 : A18.contains ((A_fn uc) ^ ((1 : ℝ) / 8)) := by
        have h := (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.sqrt_sound cA h12Ok).2 h14Ok).2 h18Ok).2
        have hA : 0 ≤ A_fn uc := (A_fn_pos uc).le
        have h18eq : Real.sqrt (Real.sqrt (Real.sqrt (A_fn uc))) = (A_fn uc) ^ ((1 : ℝ) / 8) := by
          simp only [Real.sqrt_eq_rpow]
          rw [← Real.rpow_mul hA, ← Real.rpow_mul hA]; norm_num
        rwa [h18eq] at h
      have c9 := Ball48.ofInt_sound 9 (Ball48.ok_of_mul h3m2).1
      have cu7 := bU7_sound huc_cont (Ball48.ok_of_mul h3m2).2
      have cb2 : (Ball48.sq bb).contains (bc ^ 2) := by
        simpa [pow_two] using Ball48.sq_sound hbc_cont (Ball48.ok_of_mul h3).2
      have t1 := Ball48.mul_sound cdnf csSc h1
      have t2 := Ball48.mul_sound cnf cdf h2
      have t3 := Ball48.mul_sound (Ball48.mul_sound (Ball48.mul_sound c9 cu7 h3m2) c18 h3m1) cb2 h3
      have hres := Ball48.sub_sound (Ball48.add_sound t1 t2 hadd) t3 hdJDuOk
      convert hres using 1
      unfold dJDu_fn; norm_num
    have cdJDb : (Ball48.sub (Ball48.add (Ball48.mul (bDnfDbBall bu bb) sSc)
        (Ball48.mul nf2pp (Ball48.add (bDfADbBall bu bb) (bDfAvgDbBall bu bb))))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 4) A98) bb)).contains (dJDb_fn uc bc) := by
      have hadd := (Ball48.ok_of_sub hdJDbOk).1
      have h3 := (Ball48.ok_of_sub hdJDbOk).2
      have h1 := (Ball48.ok_of_add hadd).1
      have h2 := (Ball48.ok_of_add hadd).2
      have hsScOk := (Ball48.ok_of_mul h1).2
      have hdfOk := (Ball48.ok_of_mul h2).2
      have csSc := Ball48.add_sound
        (bFABallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (bA78J_sound huc_cont) (Ball48.ok_of_add hsScOk).1)
        (bFAvgBallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (Ball48.ok_of_add hsScOk).2) hsScOk
      have cnf := bNf2ppA98BallWith_sound huc_cont hbc_cont (bB9Alt_sound hbc_cont) (Ball48.ok_of_mul h2).1
      have cdnf := bDnfDbBall_sound huc_cont hbc_cont (Ball48.ok_of_mul h1).1
      have cdf := Ball48.add_sound
        (bDfADbBall_sound huc_cont hbc_cont (Ball48.ok_of_add hdfOk).1)
        (bDfAvgDbBall_sound huc_cont hbc_cont (Ball48.ok_of_add hdfOk).2) hdfOk
      have h3m1 := (Ball48.ok_of_mul h3).1
      have h98Ok := (Ball48.ok_of_mul h3m1).2
      have h18Ok := (Ball48.ok_of_mul h98Ok).2
      have h14Ok := Ball48.ok_of_sqrt h18Ok
      have h12Ok := Ball48.ok_of_sqrt h14Ok
      have cA := bABall_sound huc_cont (Ball48.ok_of_sqrt h12Ok)
      have c18 := (Ball48.sqrt_sound (Ball48.sqrt_sound (Ball48.sqrt_sound cA h12Ok).2 h14Ok).2 h18Ok).2
      have hid := A_fn_rpow_identities uc
      have c98 : A98.contains ((A_fn uc) ^ ((9 : ℝ) / 8)) := by
        simpa [hid.2.2.1] using Ball48.mul_sound cA c18 h98Ok
      have c4 := Ball48.ofInt_sound 4 (Ball48.ok_of_mul h3m1).1
      have t1 := Ball48.mul_sound cdnf csSc h1
      have t2 := Ball48.mul_sound cnf cdf h2
      have t3 := Ball48.mul_sound (Ball48.mul_sound c4 c98 h3m1) hbc_cont h3
      have hres := Ball48.sub_sound (Ball48.add_sound t1 t2 hadd) t3 hdJDbOk
      convert hres using 1
      unfold dJDb_fn; norm_num
    have hpb := unit_box_bounds_J_partials huc0 huc1 hbc0 hbc1
    have cabsU := smallRho_ballAbs_sound cdJDu (Or.inr (abs_ok_rad_guard hpb.1)) hdJDuAbsOk
    have cabsB := smallRho_ballAbs_sound cdJDb (Or.inr (abs_ok_rad_guard hpb.2)) hdJDbAbsOk
    have cerr := Ball48.add_sound
      (Ball48.mul_sound cabsU (ballNonnegRad_sound bu.rad) hduTermOk)
      (Ball48.mul_sound cabsB (ballNonnegRad_sound bb.rad) hdbTermOk)
      herrOk
    have hpos := Ball48.isPos_sound hpred (Ball48.sub_sound hvalC cerr herrSubOk)
    have herr_ge : |dJDu_fn uc bc * (u - u₀) + dJDb_fn uc bc * (b - b₀)| ≤
        |dJDu_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dJDb_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      have h1 := abs_add_le (dJDu_fn uc bc * (u - u₀)) (dJDb_fn uc bc * (b - b₀))
      rw [abs_mul, abs_mul] at h1
      have hmulU := mul_le_mul_of_nonneg_left (ballCenter_dist hu) (abs_nonneg (dJDu_fn uc bc))
      have hmulB := mul_le_mul_of_nonneg_left (ballCenter_dist hb) (abs_nonneg (dJDb_fn uc bc))
      dsimp only [u₀, b₀] at h1
      unfold Ball48.radVal at hmulU hmulB
      linarith only [h1, hmulU, hmulB]
    have hdiff_le : |J_fn u b - J_fn u₀ b₀| ≤
        |dJDu_fn uc bc| * ((bu.rad : ℝ) / (S48 : ℝ)) +
        |dJDb_fn uc bc| * ((bb.rad : ℝ) / (S48 : ℝ)) := by
      rw [← hslope]
      exact herr_ge
    linarith [(abs_le.mp hdiff_le).1]
  · simp [hvalPos] at hpred

theorem subcase_a_jensen :
    ∀ u b : ℝ, 9 / 10 ≤ u → u ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < J_fn u b := by
  have h := verifySplitTree2D_sound_unit_box MflConj39SmallRhoV2Cert.predB2aJensen
    (fun u b => 0 ≤ u → u ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < J_fn u b)
    (fun bu bb hp _ _ _ _ hu0 hu1 hb0 hb1 u b hu hb hru0 hru1 hrb0 hrb1 =>
      predB2aJensen_leaf_sound hp hu0 hu1 hb0 hb1 hu hb hru0 hru1 hrb0 hrb1)
    9 10 1 1 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
    MflConj39SmallRhoV2Cert.treeB2aJensen MflConj39SmallRhoV2Cert.cert_bellman2_subcase_a_jensen
  intro u b hu9 hu1 hb0 hb1
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat, div_one] at h
  exact h u b hu9 hu1 hb0 hb1 (by linarith) hu1 hb0 hb1

/-- Jensen midpoint lower bound for `f2Real`:
    for `0 < x ≤ y`, `f2Real ((x+y)/2) - (f2Real x + f2Real y)/2 ≥ ((y-x)/2)^2 / 2 * (-f2''((x+y)/2))`. -/
theorem f2Real_jensen {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ((y - x) / 2) ^ 2 / 2 * nf2pp ((x + y) / 2) ≤
      f2Real ((x + y) / 2) - (f2Real x + f2Real y) / 2 := by
  set m := (x + y) / 2
  set d := (y - x) / 2
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hm_sub : m - d = x := by dsimp [m, d]; ring
  have hm_add : m + d = y := by dsimp [m, d]; ring
  have hm_pos : 0 < m := by linarith
  -- Step 1: `nf2ppDeriv` is monotone on `(0, ∞)` since its derivative is positive
  have hmono_nf2ppDeriv : MonotoneOn nf2ppDeriv (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro t ht
      exact (hasDerivAt_nf2ppDeriv ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_nf2ppDeriv (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hpos : 0 < t := interior_subset ht
      rw [(hasDerivAt_nf2ppDeriv hpos).deriv]
      positivity
  -- Step 2: `ψ'(s) := (f2Deriv (m - s) - f2Deriv (m + s)) / 2 - s * nf2pp m`
  let ψ : ℝ → ℝ := fun s =>
    f2Real m - (f2Real (m - s) + f2Real (m + s)) / 2 - s ^ 2 / 2 * nf2pp m
  let ψ' : ℝ → ℝ := fun s =>
    (f2Deriv (m - s) - f2Deriv (m + s)) / 2 - s * nf2pp m
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hderiv_ψ' : ∀ s ∈ Set.Icc (0 : ℝ) d,
      HasDerivAt ψ' ((nf2pp (m + s) + nf2pp (m - s)) / 2 - nf2pp m) s := by
    intro s hs
    have hms : 0 < m - s := by linarith [hs.2, hm_sub]
    have hps : 0 < m + s := by linarith [hs.1, hm_pos]
    have hm_d : HasDerivAt (fun r => f2Deriv (m - r)) (-nf2pp (m - s) * (-1)) s := by
      have hc : HasDerivAt (fun r => m - r) (-1) s := by
        convert (hasDerivAt_const s m).sub (hasDerivAt_id s) using 1
        · ext r; simp
        · norm_num
      exact (hasDerivAt_f2Deriv hms).comp s hc
    have hp_d : HasDerivAt (fun r => f2Deriv (m + r)) (-nf2pp (m + s) * 1) s := by
      have hc : HasDerivAt (fun r => m + r) 1 s := by
        convert (hasDerivAt_const s m).add (hasDerivAt_id s) using 1
        · ext r; simp
        · norm_num
      exact (hasDerivAt_f2Deriv hps).comp s hc
    have h1 := ((hm_d.sub hp_d).div_const 2).sub ((hasDerivAt_id s).mul_const (nf2pp m))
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
        -- Show `nf2pp (m + s) + nf2pp (m - s) - 2 * nf2pp m ≥ 0` via `monotoneOn_of_deriv_nonneg`
        let φ : ℝ → ℝ := fun r => nf2pp (m + r) + nf2pp (m - r) - 2 * nf2pp m
        have hφ0 : φ 0 = 0 := by simp [φ]; ring
        have hφd : ∀ r ∈ Set.Icc (0 : ℝ) s,
            HasDerivAt φ (nf2ppDeriv (m + r) - nf2ppDeriv (m - r)) r := by
          intro r hr
          have hmr : 0 < m - r := by linarith [hr.2, hs'.2, hm_sub]
          have hpr : 0 < m + r := by linarith [hr.1, hm_pos]
          have hc1 : HasDerivAt (fun z => m + z) 1 r := by
            convert (hasDerivAt_const r m).add (hasDerivAt_id r) using 1
            · ext z; simp
            · norm_num
          have hd1 : HasDerivAt (fun z => nf2pp (m + z)) (nf2ppDeriv (m + r) * 1) r :=
            (hasDerivAt_nf2pp hpr).comp r hc1
          have hc2 : HasDerivAt (fun z => m - z) (-1) r := by
            convert (hasDerivAt_const r m).sub (hasDerivAt_id r) using 1
            · ext z; simp
            · norm_num
          have hd2 : HasDerivAt (fun z => nf2pp (m - z)) (nf2ppDeriv (m - r) * (-1)) r :=
            (hasDerivAt_nf2pp hmr).comp r hc2
          have hd3 := (hd1.add hd2).sub (hasDerivAt_const r (2 * nf2pp m))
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
            have hle : m - r ≤ m + r := by linarith [hr'.1]
            exact sub_nonneg.mpr (hmono_nf2ppDeriv hmr hpr hle)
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
    have hm_d : HasDerivAt (fun r => f2Real (m - r)) (f2Deriv (m - s) * (-1)) s :=
      (hasDerivAt_f2Real hms).comp s hc1
    have hc2 : HasDerivAt (fun r => m + r) 1 s := by
      convert (hasDerivAt_const s m).add (hasDerivAt_id s) using 1
      · ext r; simp
      · norm_num
    have hp_d : HasDerivAt (fun r => f2Real (m + r)) (f2Deriv (m + s) * 1) s :=
      (hasDerivAt_f2Real hps).comp s hc2
    have hsq : HasDerivAt (fun r => r ^ 2 / 2 * nf2pp m) (s * nf2pp m) s := by
      have h := (((hasDerivAt_pow 2 s).div_const 2).mul_const (nf2pp m))
      convert h using 1; ring
    have hfull := ((hasDerivAt_const s (f2Real m)).sub ((hm_d.add hp_d).div_const 2)).sub hsq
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

lemma J_fn_eq_scaled {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    let y := b ^ 8
    let x := (u * b) ^ 8
    b ^ 2 * (A_fn u) ^ ((9 : ℝ) / 8) *
        (nf2pp ((x + y) / 2) * (f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2) - 2) =
      J_fn u b := by
  intro y x
  have hm : (x + y) / 2 = b ^ 8 * A_fn u := by
    dsimp [x, y, A_fn]; ring
  have hApos : 0 < A_fn u := A_fn_pos u
  have hb8 : 0 < b ^ 8 := pow_pos hb 8
  have hm_pos : 0 < (x + y) / 2 := by rw [hm]; positivity
  have hf2m : f2Real ((x + y) / 2) = b ^ 7 * fA_fn u b := by
    rw [hm]
    unfold f2Real fA_fn
    rw [Real.mul_rpow hb8.le hApos.le, Real.mul_rpow hb8.le hApos.le,
        pow8_rpow_78 hb.le, pow8_rpow_32 hb.le]
    ring
  have hfx : f2Real x = (37 / 20 : ℝ) * (u * b) ^ 7 - (18 / 25 : ℝ) * (u * b) ^ 12 -
      (13 / 100 : ℝ) * (u * b) ^ 16 := f2Real_pow8 (mul_nonneg hu.le hb.le)
  have hfy : f2Real y = (37 / 20 : ℝ) * b ^ 7 - (18 / 25 : ℝ) * b ^ 12 -
      (13 / 100 : ℝ) * b ^ 16 := f2Real_pow8 hb.le
  have hfavg : (f2Real x + f2Real y) / 2 = b ^ 7 * fAvg_fn u b := by
    rw [hfx, hfy]; unfold fAvg_fn; ring
  have hnf : b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8) * nf2pp ((x + y) / 2) = nf2ppA98_fn u b := by
    rw [hm]
    unfold nf2pp nf2ppA98_fn
    have hm98 : (b ^ 8 * A_fn u) ^ (-(9 : ℝ) / 8) = (b ^ 9)⁻¹ * (A_fn u) ^ (-(9 : ℝ) / 8) := by
      rw [Real.mul_rpow hb8.le hApos.le,
          show (-(9 : ℝ) / 8) = -((9 : ℝ) / 8) by norm_num,
          Real.rpow_neg hb8.le, Real.rpow_neg hApos.le,
          ← Real.rpow_natCast b 8, ← Real.rpow_mul hb.le]
      norm_num
    have hm12 : (b ^ 8 * A_fn u) ^ (-(1 : ℝ) / 2) = (b ^ 4)⁻¹ * (A_fn u) ^ (-(1 : ℝ) / 2) := by
      rw [Real.mul_rpow hb8.le hApos.le,
          show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by norm_num,
          Real.rpow_neg hb8.le, Real.rpow_neg hApos.le,
          ← Real.rpow_natCast b 8, ← Real.rpow_mul hb.le]
      norm_num
    have hA98 : (A_fn u) ^ ((9 : ℝ) / 8) * (A_fn u) ^ (-(9 : ℝ) / 8) = 1 := by
      rw [← Real.rpow_add hApos]; norm_num
    have hA58 : (A_fn u) ^ ((9 : ℝ) / 8) * (A_fn u) ^ (-(1 : ℝ) / 2) = (A_fn u) ^ ((5 : ℝ) / 8) := by
      rw [← Real.rpow_add hApos]; norm_num
    have hb9nz : b ^ 9 ≠ 0 := pow_ne_zero 9 hb.ne'
    have hb4nz : b ^ 4 ≠ 0 := pow_ne_zero 4 hb.ne'
    rw [hm98, hm12]
    calc b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8) *
          ((259 / 1280 : ℝ) * ((b ^ 9)⁻¹ * (A_fn u) ^ (-(9 : ℝ) / 8)) +
           (27 / 50 : ℝ) * ((b ^ 4)⁻¹ * (A_fn u) ^ (-(1 : ℝ) / 2)) + 13 / 50)
        = (259 / 1280 : ℝ) * (b ^ 9 * (b ^ 9)⁻¹) * ((A_fn u) ^ ((9 : ℝ) / 8) * (A_fn u) ^ (-(9 : ℝ) / 8)) +
          (27 / 50 : ℝ) * (b ^ 9 * (b ^ 4)⁻¹) * ((A_fn u) ^ ((9 : ℝ) / 8) * (A_fn u) ^ (-(1 : ℝ) / 2)) +
          (13 / 50 : ℝ) * b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8) := by ring
      _ = (259 / 1280 : ℝ) + (27 / 50 : ℝ) * b ^ 5 * (A_fn u) ^ ((5 : ℝ) / 8) +
          (13 / 50 : ℝ) * b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8) := by
          rw [mul_inv_cancel₀ hb9nz, hA98, hA58, show b ^ 9 * (b ^ 4)⁻¹ = b ^ 5 by field_simp [hb4nz]]
          ring
  rw [hf2m, hfavg]
  unfold J_fn
  calc b ^ 2 * (A_fn u) ^ ((9 : ℝ) / 8) * (nf2pp ((x + y) / 2) * (b ^ 7 * fA_fn u b + b ^ 7 * fAvg_fn u b) - 2)
      = (b ^ 9 * (A_fn u) ^ ((9 : ℝ) / 8) * nf2pp ((x + y) / 2)) * (fA_fn u b + fAvg_fn u b) -
        2 * (A_fn u) ^ ((9 : ℝ) / 8) * b ^ 2 := by ring
    _ = nf2ppA98_fn u b * (fA_fn u b + fAvg_fn u b) - 2 * (A_fn u) ^ ((9 : ℝ) / 8) * b ^ 2 := by
        rw [hnf]

private lemma f2_bellman_subcase_a_ordered {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ((f2Real x + f2Real y) / 2) ^ 2 + ((y - x) / 2) ^ 2 ≤ (f2Real ((x + y) / 2)) ^ 2 := by
  by_cases hy0 : y = 0
  · have hx : x = 0 := by linarith
    subst hx; subst hy0
    simp
  · have hy_pos : 0 < y := lt_of_le_of_ne (by linarith) (Ne.symm hy0)
    set b := y ^ ((1 : ℝ) / 8)
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hy_pos _
    have hb1 : b ≤ 1 := Real.rpow_le_one hy_pos.le hy1 (by norm_num)
    have hb8 : b ^ 8 = y := rpow_18_pow8 hy_pos.le
    set u := (x / y) ^ ((1 : ℝ) / 8)
    have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg hx0 hy_pos.le) _
    have hu1 : u ≤ 1 := Real.rpow_le_one (div_nonneg hx0 hy_pos.le)
      ((div_le_one hy_pos).mpr hxy) (by norm_num)
    have hub8 : (u * b) ^ 8 = x := by
      rw [mul_pow, rpow_18_pow8 (div_nonneg hx0 hy_pos.le), hb8]
      exact div_mul_cancel₀ x hy_pos.ne'
    by_cases hu9 : u ≤ 9 / 10
    · have hG := subcase_a_mvt u b hu0 hu9 hb_pos.le hb1
      have hsc := G_fn_eq_scaled hu0 hb_pos.le
      dsimp only at hsc
      rw [hb8, hub8] at hsc
      have hb14 : 0 < b ^ 14 := pow_pos hb_pos 14
      have hpos : 0 < b ^ 14 * G_fn u b := mul_pos hb14 hG
      linarith
    · have hu9' : 9 / 10 ≤ u := le_of_not_ge hu9
      have hu_pos : 0 < u := by linarith
      have hx_pos : 0 < x := by rw [← hub8]; positivity
      have hJ := subcase_a_jensen u b hu9' hu1 hb_pos.le hb1
      have hsc := J_fn_eq_scaled hu_pos hb_pos
      dsimp only at hsc
      rw [hb8, hub8] at hsc
      have hApos : 0 < A_fn u := A_fn_pos u
      have hfac : 0 < b ^ 2 * (A_fn u) ^ ((9 : ℝ) / 8) := by positivity
      have hprod : 2 ≤ nf2pp ((x + y) / 2) * (f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2) := by
        have hpos : 0 < nf2pp ((x + y) / 2) * (f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2) - 2 := by
          by_contra hle
          push Not at hle
          have h1 := mul_nonpos_of_nonneg_of_nonpos hfac.le hle
          linarith
        linarith
      have hjen := f2Real_jensen hx_pos hxy
      have hsum_nn : 0 ≤ f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2 := by
        have hx1 : x ≤ 1 := le_trans hxy hy1
        have hm0 : 0 ≤ (x + y) / 2 := by linarith
        have hm1 : (x + y) / 2 ≤ 1 := by linarith
        linarith [f2Real_nonneg hx0 hx1, f2Real_nonneg hy_pos.le hy1, f2Real_nonneg hm0 hm1]
      have hd2 : 0 ≤ ((y - x) / 2) ^ 2 := sq_nonneg _
      have hsqdiff : ((y - x) / 2) ^ 2 ≤
          (f2Real ((x + y) / 2)) ^ 2 - ((f2Real x + f2Real y) / 2) ^ 2 := by
        have heq : (f2Real ((x + y) / 2)) ^ 2 - ((f2Real x + f2Real y) / 2) ^ 2 =
            (f2Real ((x + y) / 2) - (f2Real x + f2Real y) / 2) *
            (f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2) := by ring
        rw [heq]
        calc ((y - x) / 2) ^ 2
            = ((y - x) / 2) ^ 2 / 2 * 2 := by ring
          _ ≤ ((y - x) / 2) ^ 2 / 2 *
              (nf2pp ((x + y) / 2) * (f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (((y - x) / 2) ^ 2 / 2 * nf2pp ((x + y) / 2)) *
              (f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2) := by ring
          _ ≤ (f2Real ((x + y) / 2) - (f2Real x + f2Real y) / 2) *
              (f2Real ((x + y) / 2) + (f2Real x + f2Real y) / 2) :=
              mul_le_mul_of_nonneg_right hjen hsum_nn
      linarith

theorem f2_bellman_subcase_a :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (f2Real ((x + y) / 2)) ^ 2 ≥ ((f2Real x + f2Real y) / 2) ^ 2 + ((y - x) / 2) ^ 2 := by
  intro x y hx0 hx1 hy0 hy1
  rcases le_total x y with hxy | hyx
  · exact f2_bellman_subcase_a_ordered hx0 hxy hy1
  · have h := f2_bellman_subcase_a_ordered hy0 hyx hx1
    have h1 : (x + y) / 2 = (y + x) / 2 := by ring
    have h2 : (f2Real x + f2Real y) / 2 = (f2Real y + f2Real x) / 2 := by ring
    have h3 : ((y - x) / 2) ^ 2 = ((x - y) / 2) ^ 2 := by ring
    rw [h1, h2, h3]
    exact h

/-! ## Subcase B (`subcase_b_low`, `subcase_b_high`, and `[0, 1/16]` Corner) -/

noncomputable def B2_fn (x y : ℝ) : ℝ :=
  (f2Real (1 - (y - x) / 2)) ^ 2 - (1 - (x + y) / 2) ^ 2 - ((f2Real x + f2Real y) / 2) ^ 2

private lemma predBellman2BLow_leaf_sound {bu by_ : Ball48}
    (hpred : MflConj39SmallRhoV2Cert.predBellman2BLow bu by_ = true)
    {u y : ℝ} (hu : bu.contains u) (hy : by_.contains y)
    (hu0 : 0 ≤ u) :
    0 < B2_fn (u ^ 8 * y) y := by
  unfold MflConj39SmallRhoV2Cert.predBellman2BLow at hpred
  set one := Ball48.ofInt 1
  set half := Ball48.ofRat 1 2
  set b := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt by_))
  set a := Ball48.mul bu b
  set x := Ball48.sq (Ball48.sq (Ball48.sq a))
  set t := Ball48.sub one (Ball48.mul half (Ball48.sub by_ x))
  set s := Ball48.sub one (Ball48.mul half (Ball48.add x by_))
  set avg := Ball48.mul half (Ball48.add (MflConj39SmallRhoV2Cert.f2Poly a) (MflConj39SmallRhoV2Cert.f2Poly b))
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
  have ha4Ok := Ball48.ok_of_sq hxOk
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have haOk := Ball48.ok_of_sq ha2Ok
  have hbOk := (Ball48.ok_of_mul haOk).2
  have hb14Ok := Ball48.ok_of_sqrt hbOk
  have hb12Ok := Ball48.ok_of_sqrt hb14Ok
  have hs1 := Ball48.sqrt_sound hy hb12Ok
  have hs2 := Ball48.sqrt_sound hs1.2 hb14Ok
  have hs3 := Ball48.sqrt_sound hs2.2 hbOk
  set bR := Real.sqrt (Real.sqrt (Real.sqrt y))
  have hbR0 : 0 ≤ bR := Real.sqrt_nonneg _
  have hbR8 : bR ^ 8 = y := by
    have h : bR = y ^ ((1 : ℝ) / 8) := by
      dsimp [bR]; simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hs1.1, ← Real.rpow_mul hs1.1]; norm_num
    rw [h]; exact rpow_18_pow8 hs1.1
  have ca := Ball48.mul_sound hu hs3.2 haOk
  set aR := u * bR
  have haR0 : 0 ≤ aR := mul_nonneg hu0 hbR0
  have haR8 : aR ^ 8 = u ^ 8 * y := by dsimp [aR]; rw [mul_pow, hbR8]
  have ca2 : (Ball48.sq a).contains (aR ^ 2) := by simpa [pow_two] using Ball48.sq_sound ca ha2Ok
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (aR ^ 4) := by
    simpa [show aR ^ 2 * aR ^ 2 = aR ^ 4 by ring] using Ball48.sq_sound ca2 ha4Ok
  have cx : x.contains (u ^ 8 * y) := by
    simpa [show aR ^ 4 * aR ^ 4 = aR ^ 8 by ring, haR8] using Ball48.sq_sound ca4 hxOk
  have hf2sub1 := (Ball48.ok_of_sub hftOk).1
  have hf2term1 := (Ball48.ok_of_sub hf2sub1).1
  have hf2u7Ok := (Ball48.ok_of_mul hf2term1).2
  have hf2u6Ok := (Ball48.ok_of_mul hf2u7Ok).1
  have hf2u3Ok := Ball48.ok_of_sq hf2u6Ok
  have hf2u2Ok := (Ball48.ok_of_mul hf2u3Ok).1
  have hf2uOk := Ball48.ok_of_sq hf2u2Ok
  have htOk : t.ok = true :=
    Ball48.ok_of_sqrt (Ball48.ok_of_sqrt (Ball48.ok_of_sqrt hf2uOk))
  have hmulHalfTOk := (Ball48.ok_of_sub htOk).2
  have hyxSubOk := (Ball48.ok_of_mul hmulHalfTOk).2
  have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_sub hsOk).1
  have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hmulHalfSOk).1).2
  have ct : t.contains (1 - (y - u ^ 8 * y) / 2) := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.sub_sound hy cx hyxSubOk) hmulHalfTOk) htOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have cs : s.contains (1 - (u ^ 8 * y + y) / 2) := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.add_sound cx hy hxyAddOk) hmulHalfSOk) hsOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have cft := (f2Ball_sound ct hftOk).2
  have cfa : (MflConj39SmallRhoV2Cert.f2Poly a).contains (f2Real (u ^ 8 * y)) := by
    rw [← haR8]; exact f2Poly_sound_pow8 haR0 ca hPolyAOk
  have cfb : (MflConj39SmallRhoV2Cert.f2Poly b).contains (f2Real y) := by
    rw [← hbR8]; exact f2Poly_sound_pow8 hbR0 hs3.2 hPolyBOk
  have cavg : avg.contains ((f2Real (u ^ 8 * y) + f2Real y) / 2) := by
    have h := Ball48.mul_sound cHalf (Ball48.add_sound cfa cfb haddPolyOk) havgOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have cft2 : (Ball48.sq (MflConj39SmallRhoV2Cert.f2Ball t)).contains
      ((f2Real (1 - (y - u ^ 8 * y) / 2)) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cft hftSqOk
  have cs2 : (Ball48.sq s).contains ((1 - (u ^ 8 * y + y) / 2) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cs hsSqOk
  have cavg2 : (Ball48.sq avg).contains (((f2Real (u ^ 8 * y) + f2Real y) / 2) ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cavg havgSqOk
  have hB2 := Ball48.sub_sound (Ball48.sub_sound cft2 cs2 hsub1) cavg2 (Ball48.ok_of_isPos hpred)
  exact Ball48.isPos_sound hpred hB2

theorem subcase_b_low :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → 1 / 16 ≤ y → y ≤ 1 / 2 → 0 < B2_fn x y := by
  have htree := smallRho_verifySplitTree2D_sound MflConj39SmallRhoV2Cert.predBellman2BLow
    (fun u y => 0 ≤ u → 0 < B2_fn (u ^ 8 * y) y)
    (fun _ _ hp _ _ hu hy hu0 => predBellman2BLow_leaf_sound hp hu hy hu0)
    0 1 1 1 1 16 1 2 MflConj39SmallRhoV2Cert.treeB2bLow MflConj39SmallRhoV2Cert.cert_bellman2_subcase_b_low
  intro x y hx0 hxy hy16 hy12
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_one, Nat.cast_ofNat, div_one] at htree
  have hy_pos : 0 < y := by linarith
  set u := (x / y) ^ ((1 : ℝ) / 8)
  have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg hx0 hy_pos.le) _
  have hu1 : u ≤ 1 := Real.rpow_le_one (div_nonneg hx0 hy_pos.le) ((div_le_one hy_pos).mpr hxy) (by norm_num)
  have huxy : u ^ 8 * y = x := by
    dsimp [u]
    rw [rpow_18_pow8 (div_nonneg hx0 hy_pos.le)]
    exact div_mul_cancel₀ x hy_pos.ne'
  have hres := htree u y (by linarith) hu1 hy16 hy12 hu0
  rwa [huxy] at hres

noncomputable def B2negDerivY (x y : ℝ) : ℝ :=
  let t := 1 - (y - x) / 2
  f2Real t * f2Deriv t + ((f2Real x + f2Real y) / 2) * f2Deriv y - (1 - (x + y) / 2)

lemma hasDerivAt_neg_B2_y {x y : ℝ} (ht : 0 < 1 - (y - x) / 2) (hy : 0 < y) :
    HasDerivAt (fun y' => -B2_fn x y') (B2negDerivY x y) y := by
  have ht_d : HasDerivAt (fun y' => 1 - (y' - x) / 2) (-(1 / 2 : ℝ)) y :=
    hasDerivAt_eq_deriv
      ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).sub (hasDerivAt_const y x)).div_const 2))
      (by ring)
  have hft_d : HasDerivAt (fun y' => f2Real (1 - (y' - x) / 2))
      (f2Deriv (1 - (y - x) / 2) * (-(1 / 2 : ℝ))) y := by
    have h := (hasDerivAt_f2Real ht).comp y ht_d
    simpa only [Function.comp_def] using h
  have hftsq_d : HasDerivAt (fun y' => (f2Real (1 - (y' - x) / 2)) ^ 2)
      (2 * f2Real (1 - (y - x) / 2) * (f2Deriv (1 - (y - x) / 2) * (-(1 / 2 : ℝ)))) y :=
    hasDerivAt_eq_deriv (hft_d.fun_pow 2) (by norm_num)
  have hs_d : HasDerivAt (fun y' => 1 - (x + y') / 2) (-(1 / 2 : ℝ)) y :=
    hasDerivAt_eq_deriv
      ((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_const y x).add (hasDerivAt_id y)).div_const 2))
      (by ring)
  have hssq_d : HasDerivAt (fun y' => (1 - (x + y') / 2) ^ 2)
      (2 * (1 - (x + y) / 2) * (-(1 / 2 : ℝ))) y :=
    hasDerivAt_eq_deriv (hs_d.fun_pow 2) (by norm_num)
  have havg_d : HasDerivAt (fun y' => (f2Real x + f2Real y') / 2) ((1 / 2 : ℝ) * f2Deriv y) y :=
    hasDerivAt_eq_deriv (((hasDerivAt_const y (f2Real x)).add (hasDerivAt_f2Real hy)).div_const 2) (by ring)
  have havgsq_d : HasDerivAt (fun y' => ((f2Real x + f2Real y') / 2) ^ 2)
      (2 * ((f2Real x + f2Real y) / 2) * ((1 / 2 : ℝ) * f2Deriv y)) y :=
    hasDerivAt_eq_deriv (havg_d.fun_pow 2) (by norm_num)
  have hB2 := (hftsq_d.sub hssq_d).sub havgsq_d
  have hneg := hB2.neg
  unfold B2_fn B2negDerivY
  exact hasDerivAt_eq_deriv hneg (by ring)

private lemma f2Deriv_scaled_800 {z : ℝ} (hz : 0 < z) :
    800 * z ^ ((1 : ℝ) / 8) * f2Deriv z =
      1295 - 864 * z ^ ((5 : ℝ) / 8) - 208 * z ^ ((9 : ℝ) / 8) := by
  unfold f2Deriv
  have h0 : z ^ ((1 : ℝ) / 8) * z ^ (-(1 : ℝ) / 8) = 1 := by
    rw [← Real.rpow_add hz]; norm_num
  have h5 : z ^ ((1 : ℝ) / 8) * z ^ ((1 : ℝ) / 2) = z ^ ((5 : ℝ) / 8) := by
    rw [← Real.rpow_add hz]; norm_num
  have h9 : z ^ ((1 : ℝ) / 8) * z = z ^ ((9 : ℝ) / 8) := by
    conv_lhs => rhs; rw [← Real.rpow_one z]
    rw [← Real.rpow_add hz]; norm_num
  calc 800 * z ^ ((1 : ℝ) / 8) *
        ((259 / 160 : ℝ) * z ^ (-(1 : ℝ) / 8) - (27 / 25 : ℝ) * z ^ ((1 : ℝ) / 2) - (13 / 50 : ℝ) * z)
      = 1295 * (z ^ ((1 : ℝ) / 8) * z ^ (-(1 : ℝ) / 8)) -
        864 * (z ^ ((1 : ℝ) / 8) * z ^ ((1 : ℝ) / 2)) -
        208 * (z ^ ((1 : ℝ) / 8) * z) := by ring
    _ = 1295 - 864 * z ^ ((5 : ℝ) / 8) - 208 * z ^ ((9 : ℝ) / 8) := by
        rw [h0, h5, h9]; ring

private lemma predBellman2BHigh_leaf_sound {bu by_ : Ball48}
    (hpred : MflConj39SmallRhoV2Cert.predBellman2BHigh bu by_ = true)
    {u y : ℝ} (hu : bu.contains u) (hy : by_.contains y)
    (hu0 : 0 ≤ u) (hy_pos : 0 < y) (ht_pos : 0 < 1 - (y - u ^ 8 * y) / 2) :
    0 < B2negDerivY (u ^ 8 * y) y := by
  unfold MflConj39SmallRhoV2Cert.predBellman2BHigh at hpred
  dsimp only at hpred
  set one := Ball48.ofInt 1
  set half := Ball48.ofRat 1 2
  set b := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt by_))
  set a := Ball48.mul bu b
  set x := Ball48.sq (Ball48.sq (Ball48.sq a))
  set t := Ball48.sub one (Ball48.mul half (Ball48.sub by_ x))
  set s := Ball48.sub one (Ball48.mul half (Ball48.add x by_))
  set t18 := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt t))
  set t58 := Ball48.mul (Ball48.sq (Ball48.sq t18)) t18
  set t98 := Ball48.mul t t18
  set y58 := Ball48.mul (Ball48.sq (Ball48.sq b)) b
  set y98 := Ball48.mul by_ b
  set ft := MflConj39SmallRhoV2Cert.f2Poly t18
  set avg := Ball48.mul half (Ball48.add (MflConj39SmallRhoV2Cert.f2Poly a) (MflConj39SmallRhoV2Cert.f2Poly b))
  set c1295 := Ball48.ofInt 1295
  set c864 := Ball48.ofInt 864
  set c208 := Ball48.ofInt 208
  set term1 := Ball48.mul (Ball48.mul b ft)
    (Ball48.sub (Ball48.sub c1295 (Ball48.mul c864 t58)) (Ball48.mul c208 t98))
  set term2 := Ball48.mul (Ball48.mul t18 avg)
    (Ball48.sub (Ball48.sub c1295 (Ball48.mul c864 y58)) (Ball48.mul c208 y98))
  set term3 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 800) t18) b) s
  have hsubOk := Ball48.ok_of_isPos hpred
  have hadd12Ok := (Ball48.ok_of_sub hsubOk).1
  have hterm3Ok := (Ball48.ok_of_sub hsubOk).2
  have hterm1Ok := (Ball48.ok_of_add hadd12Ok).1
  have hterm2Ok := (Ball48.ok_of_add hadd12Ok).2
  have hbftOk := (Ball48.ok_of_mul hterm1Ok).1
  have hftOk := (Ball48.ok_of_mul hbftOk).2
  have hfac1Ok := (Ball48.ok_of_mul hterm1Ok).2
  have hfac1aOk := (Ball48.ok_of_sub hfac1Ok).1
  have ht98Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hfac1Ok).2).2
  have ht58Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hfac1aOk).2).2
  have ht48Ok := (Ball48.ok_of_mul ht58Ok).1
  have ht28Ok := Ball48.ok_of_sq ht48Ok
  have ht18Ok := Ball48.ok_of_sq ht28Ok
  have ht14Ok := Ball48.ok_of_sqrt ht18Ok
  have ht12Ok := Ball48.ok_of_sqrt ht14Ok
  have htOk := Ball48.ok_of_sqrt ht12Ok
  have ht18avgOk := (Ball48.ok_of_mul hterm2Ok).1
  have havgOk := (Ball48.ok_of_mul ht18avgOk).2
  have hfac2Ok := (Ball48.ok_of_mul hterm2Ok).2
  have hfac2aOk := (Ball48.ok_of_sub hfac2Ok).1
  have hy98Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hfac2Ok).2).2
  have hy58Ok := (Ball48.ok_of_mul (Ball48.ok_of_sub hfac2aOk).2).2
  have hy48Ok := (Ball48.ok_of_mul hy58Ok).1
  have hy28Ok := Ball48.ok_of_sq hy48Ok
  have hbOk := Ball48.ok_of_sq hy28Ok
  have hb14Ok := Ball48.ok_of_sqrt hbOk
  have hb12Ok := Ball48.ok_of_sqrt hb14Ok
  have haddPolyOk := (Ball48.ok_of_mul havgOk).2
  have hPolyAOk := (Ball48.ok_of_add haddPolyOk).1
  have hPolyBOk := (Ball48.ok_of_add haddPolyOk).2
  have h800tbOk := (Ball48.ok_of_mul hterm3Ok).1
  have hsOk := (Ball48.ok_of_mul hterm3Ok).2
  have h800tOk := (Ball48.ok_of_mul h800tbOk).1
  have hmulHalfTOk := (Ball48.ok_of_sub htOk).2
  have hyxSubOk := (Ball48.ok_of_mul hmulHalfTOk).2
  have hmulHalfSOk := (Ball48.ok_of_sub hsOk).2
  have hxyAddOk := (Ball48.ok_of_mul hmulHalfSOk).2
  have hxOk := (Ball48.ok_of_add hxyAddOk).1
  have ha4Ok := Ball48.ok_of_sq hxOk
  have ha2Ok := Ball48.ok_of_sq ha4Ok
  have haOk := Ball48.ok_of_sq ha2Ok
  -- Real evaluations for b, a, x, t, s
  have hs1 := Ball48.sqrt_sound hy hb12Ok
  have hs2 := Ball48.sqrt_sound hs1.2 hb14Ok
  have hs3 := Ball48.sqrt_sound hs2.2 hbOk
  set bR := y ^ ((1 : ℝ) / 8)
  have hbR0 : 0 < bR := Real.rpow_pos_of_pos hy_pos _
  have hbReq : Real.sqrt (Real.sqrt (Real.sqrt y)) = bR := by
    dsimp [bR]; simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_mul hy_pos.le]; norm_num
  have cb : b.contains bR := hbReq ▸ hs3.2
  have hbR8 : bR ^ 8 = y := rpow_18_pow8 hy_pos.le
  have ca := Ball48.mul_sound hu cb haOk
  set aR := u * bR
  have haR0 : 0 ≤ aR := mul_nonneg hu0 hbR0.le
  have haR8 : aR ^ 8 = u ^ 8 * y := by dsimp [aR]; rw [mul_pow, hbR8]
  have ca2 : (Ball48.sq a).contains (aR ^ 2) := by simpa [pow_two] using Ball48.sq_sound ca ha2Ok
  have ca4 : (Ball48.sq (Ball48.sq a)).contains (aR ^ 4) := by
    simpa [show aR ^ 2 * aR ^ 2 = aR ^ 4 by ring] using Ball48.sq_sound ca2 ha4Ok
  have cx : x.contains (u ^ 8 * y) := by
    simpa [show aR ^ 4 * aR ^ 4 = aR ^ 8 by ring, haR8] using Ball48.sq_sound ca4 hxOk
  have cOne := Ball48.ofInt_sound 1 (Ball48.ok_of_sub htOk).1
  have cHalf := (Ball48.ofRat_sound 1 2 (Ball48.ok_of_mul hmulHalfTOk).1).2
  set tR := 1 - (y - u ^ 8 * y) / 2
  set sR := 1 - (u ^ 8 * y + y) / 2
  have ct : t.contains tR := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.sub_sound hy cx hyxSubOk) hmulHalfTOk) htOk
    simpa [tR, div_eq_mul_inv, mul_comm] using h
  have cs : s.contains sR := by
    have h := Ball48.sub_sound cOne
      (Ball48.mul_sound cHalf (Ball48.add_sound cx hy hxyAddOk) hmulHalfSOk) hsOk
    simpa [sR, div_eq_mul_inv, mul_comm] using h
  -- t^(1/8), t^(5/8), t^(9/8)
  have hts1 := Ball48.sqrt_sound ct ht12Ok
  have hts2 := Ball48.sqrt_sound hts1.2 ht14Ok
  have hts3 := Ball48.sqrt_sound hts2.2 ht18Ok
  set t18R := tR ^ ((1 : ℝ) / 8)
  have ht18R0 : 0 < t18R := Real.rpow_pos_of_pos ht_pos _
  have ht18Req : Real.sqrt (Real.sqrt (Real.sqrt tR)) = t18R := by
    dsimp [t18R]; simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le]; norm_num
  have ct18 : t18.contains t18R := ht18Req ▸ hts3.2
  have ht18R8 : t18R ^ 8 = tR := rpow_18_pow8 ht_pos.le
  have ct28 : (Ball48.sq t18).contains (t18R ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound ct18 ht28Ok
  have ct48 : (Ball48.sq (Ball48.sq t18)).contains (t18R ^ 4) := by
    simpa [show t18R ^ 2 * t18R ^ 2 = t18R ^ 4 by ring] using Ball48.sq_sound ct28 ht48Ok
  have ct58 : t58.contains (tR ^ ((5 : ℝ) / 8)) := by
    have hpow : t18R ^ 4 * t18R = tR ^ ((5 : ℝ) / 8) := by
      dsimp [t18R]
      rw [show (tR ^ ((1 : ℝ) / 8)) ^ 4 * tR ^ ((1 : ℝ) / 8) = (tR ^ ((1 : ℝ) / 8)) ^ (5 : ℕ) by ring,
          ← Real.rpow_natCast _ 5, ← Real.rpow_mul ht_pos.le]
      norm_num
    simpa [hpow] using Ball48.mul_sound ct48 ct18 ht58Ok
  have ct98 : t98.contains (tR ^ ((9 : ℝ) / 8)) := by
    have hpow : tR * t18R = tR ^ ((9 : ℝ) / 8) := by
      dsimp [t18R]
      conv_lhs => lhs; rw [← Real.rpow_one tR]
      rw [← Real.rpow_add ht_pos]; norm_num
    simpa [hpow] using Ball48.mul_sound ct ct18 ht98Ok
  -- y^(5/8), y^(9/8)
  have cy28 : (Ball48.sq b).contains (bR ^ 2) := by
    simpa [pow_two] using Ball48.sq_sound cb hy28Ok
  have cy48 : (Ball48.sq (Ball48.sq b)).contains (bR ^ 4) := by
    simpa [show bR ^ 2 * bR ^ 2 = bR ^ 4 by ring] using Ball48.sq_sound cy28 hy48Ok
  have cy58 : y58.contains (y ^ ((5 : ℝ) / 8)) := by
    have hpow : bR ^ 4 * bR = y ^ ((5 : ℝ) / 8) := by
      dsimp [bR]
      rw [show (y ^ ((1 : ℝ) / 8)) ^ 4 * y ^ ((1 : ℝ) / 8) = (y ^ ((1 : ℝ) / 8)) ^ (5 : ℕ) by ring,
          ← Real.rpow_natCast _ 5, ← Real.rpow_mul hy_pos.le]
      norm_num
    simpa [hpow] using Ball48.mul_sound cy48 cb hy58Ok
  have cy98 : y98.contains (y ^ ((9 : ℝ) / 8)) := by
    have hpow : y * bR = y ^ ((9 : ℝ) / 8) := by
      dsimp [bR]
      conv_lhs => lhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy_pos]; norm_num
    simpa [hpow] using Ball48.mul_sound hy cb hy98Ok
  -- ft, avg, term1, term2, term3
  have cft : ft.contains (f2Real tR) := by
    rw [← ht18R8]; exact f2Poly_sound_pow8 ht18R0.le ct18 hftOk
  have cfa : (MflConj39SmallRhoV2Cert.f2Poly a).contains (f2Real (u ^ 8 * y)) := by
    rw [← haR8]; exact f2Poly_sound_pow8 haR0 ca hPolyAOk
  have cfb : (MflConj39SmallRhoV2Cert.f2Poly b).contains (f2Real y) := by
    rw [← hbR8]; exact f2Poly_sound_pow8 hbR0.le cb hPolyBOk
  have cavg : avg.contains ((f2Real (u ^ 8 * y) + f2Real y) / 2) := by
    have h := Ball48.mul_sound cHalf (Ball48.add_sound cfa cfb haddPolyOk) havgOk
    simpa [div_eq_mul_inv, mul_comm] using h
  have c1295a := Ball48.ofInt_sound 1295 (Ball48.ok_of_sub hfac1aOk).1
  have c864a := Ball48.ofInt_sound 864 (Ball48.ok_of_mul (Ball48.ok_of_sub hfac1aOk).2).1
  have c208a := Ball48.ofInt_sound 208 (Ball48.ok_of_mul (Ball48.ok_of_sub hfac1Ok).2).1
  have cfac1 := Ball48.sub_sound
    (Ball48.sub_sound c1295a (Ball48.mul_sound c864a ct58 (Ball48.ok_of_sub hfac1aOk).2) hfac1aOk)
    (Ball48.mul_sound c208a ct98 (Ball48.ok_of_sub hfac1Ok).2) hfac1Ok
  have cterm1 := Ball48.mul_sound (Ball48.mul_sound cb cft hbftOk) cfac1 hterm1Ok
  have c1295b := Ball48.ofInt_sound 1295 (Ball48.ok_of_sub hfac2aOk).1
  have c864b := Ball48.ofInt_sound 864 (Ball48.ok_of_mul (Ball48.ok_of_sub hfac2aOk).2).1
  have c208b := Ball48.ofInt_sound 208 (Ball48.ok_of_mul (Ball48.ok_of_sub hfac2Ok).2).1
  have cfac2 := Ball48.sub_sound
    (Ball48.sub_sound c1295b (Ball48.mul_sound c864b cy58 (Ball48.ok_of_sub hfac2aOk).2) hfac2aOk)
    (Ball48.mul_sound c208b cy98 (Ball48.ok_of_sub hfac2Ok).2) hfac2Ok
  have cterm2 := Ball48.mul_sound (Ball48.mul_sound ct18 cavg ht18avgOk) cfac2 hterm2Ok
  have c800 := Ball48.ofInt_sound 800 (Ball48.ok_of_mul h800tOk).1
  have cterm3 := Ball48.mul_sound
    (Ball48.mul_sound (Ball48.mul_sound c800 ct18 h800tOk) cb h800tbOk) cs hterm3Ok
  have hfinal := Ball48.sub_sound (Ball48.add_sound cterm1 cterm2 hadd12Ok) cterm3 hsubOk
  have hpos := Ball48.isPos_sound hpred hfinal
  norm_num at hpos
  have hsc_t := f2Deriv_scaled_800 ht_pos
  have hsc_y := f2Deriv_scaled_800 hy_pos
  have heq : 800 * t18R * bR * B2negDerivY (u ^ 8 * y) y =
      bR * f2Real tR * (1295 - 864 * tR ^ ((5 : ℝ) / 8) - 208 * tR ^ ((9 : ℝ) / 8)) +
      t18R * ((f2Real (u ^ 8 * y) + f2Real y) / 2) *
        (1295 - 864 * y ^ ((5 : ℝ) / 8) - 208 * y ^ ((9 : ℝ) / 8)) -
      800 * t18R * bR * sR := by
    unfold B2negDerivY
    dsimp only
    change 800 * t18R * bR *
        (f2Real tR * f2Deriv tR + (f2Real (u ^ 8 * y) + f2Real y) / 2 * f2Deriv y - sR) = _
    rw [← hsc_t, ← hsc_y]
    ring
  have hmul_pos : 0 < 800 * t18R * bR * B2negDerivY (u ^ 8 * y) y := by
    rw [heq]; linarith
  have h800pos : 0 < 800 * t18R * bR := by positivity
  exact (mul_pos_iff_of_pos_left h800pos).mp hmul_pos

theorem subcase_b_high_deriv :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → 1 / 2 ≤ y → y ≤ 1 → 0 < B2negDerivY x y := by
  have htree := smallRho_verifySplitTree2D_sound MflConj39SmallRhoV2Cert.predBellman2BHigh
    (fun u y => 0 ≤ u → 0 < y → 0 < 1 - (y - u ^ 8 * y) / 2 → 0 < B2negDerivY (u ^ 8 * y) y)
    (fun _ _ hp _ _ hu hy hu0 hypos htpos => predBellman2BHigh_leaf_sound hp hu hy hu0 hypos htpos)
    0 1 1 1 1 2 1 1 MflConj39SmallRhoV2Cert.treeB2bHigh MflConj39SmallRhoV2Cert.cert_bellman2_subcase_b_high
  intro x y hx0 hxy hy12 hy1
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_one, Nat.cast_ofNat, div_one] at htree
  have hy_pos : 0 < y := by linarith
  set u := (x / y) ^ ((1 : ℝ) / 8)
  have hu0 : 0 ≤ u := Real.rpow_nonneg (div_nonneg hx0 hy_pos.le) _
  have hu1 : u ≤ 1 := Real.rpow_le_one (div_nonneg hx0 hy_pos.le) ((div_le_one hy_pos).mpr hxy) (by norm_num)
  have huxy : u ^ 8 * y = x := by
    dsimp [u]
    rw [rpow_18_pow8 (div_nonneg hx0 hy_pos.le)]
    exact div_mul_cancel₀ x hy_pos.ne'
  have ht_pos : 0 < 1 - (y - x) / 2 := by linarith
  have hres := htree u y (by linarith) hu1 hy12 hy1 hu0 hy_pos (by rwa [huxy])
  rwa [huxy] at hres

theorem subcase_b_high :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → 1 / 2 ≤ y → y ≤ 1 → 0 ≤ B2_fn x y := by
  intro x y₀ hx0 hxy₀ hy12 hy1
  have hmono : MonotoneOn (fun y => -B2_fn x y) (Set.Icc y₀ 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc y₀ 1)
    · intro y hy
      have hy_pos : 0 < y := by linarith [hy.1]
      have ht_pos : 0 < 1 - (y - x) / 2 := by linarith [hy.2]
      exact (hasDerivAt_neg_B2_y ht_pos hy_pos).continuousAt.continuousWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hy_pos : 0 < y := by linarith [hy'.1]
      have ht_pos : 0 < 1 - (y - x) / 2 := by linarith [hy'.2]
      exact (hasDerivAt_neg_B2_y ht_pos hy_pos).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hy_pos : 0 < y := by linarith [hy'.1]
      have ht_pos : 0 < 1 - (y - x) / 2 := by linarith [hy'.2]
      rw [(hasDerivAt_neg_B2_y ht_pos hy_pos).deriv]
      exact (subcase_b_high_deriv x y hx0 (by linarith [hy'.1]) (by linarith [hy'.1]) hy'.2).le
  have hle : -B2_fn x y₀ ≤ -B2_fn x 1 :=
    hmono (Set.left_mem_Icc.mpr hy1) (Set.right_mem_Icc.mpr hy1) hy1
  have hB2_1 : 0 ≤ B2_fn x 1 := by
    have hsubA := f2_bellman_subcase_a x 1 hx0 (by linarith [hxy₀]) (by norm_num) (by norm_num)
    unfold B2_fn
    have h1 : 1 - (1 - x) / 2 = (x + 1) / 2 := by ring
    have h2 : (1 - (x + 1) / 2) ^ 2 = ((1 - x) / 2) ^ 2 := by ring
    rw [h1, h2]
    linarith
  linarith

private lemma f2Real_ge_one_plus_half_on_tail {t : ℝ} (htlo : 31 / 32 ≤ t) (hthi : t ≤ 1) :
    (1 + t) / 2 ≤ f2Real t := by
  let g : ℝ → ℝ := fun s => (1 + s) / 2 - f2Real s
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ s ∈ Set.Icc (31 / 32 : ℝ) 1, HasDerivAt g (1 / 2 - f2Deriv s) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have h1 : HasDerivAt (fun r => (1 + r) / 2) (1 / 2 : ℝ) s := by
      have h := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).div_const 2
      convert h using 1
      · ext r; simp [div_eq_mul_inv]
      · norm_num
    exact h1.sub (hasDerivAt_f2Real hs_pos)
  have hmono : MonotoneOn g (Set.Icc (31 / 32 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (31 / 32 : ℝ) 1)
    · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs; exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hderiv s hs').deriv]
      have hs0 : 0 < s := by linarith [hs'.1]
      have hs1 : s ≤ 1 := hs'.2
      have hm18 : s ^ (-(1 : ℝ) / 8) ≤ (105 : ℝ) / 100 := by
        have hinv : s⁻¹ ≤ (32 : ℝ) / 31 := by
          rw [inv_le_comm₀ hs0 (by norm_num)]
          linarith [hs'.1]
        have hpow8 : (32 : ℝ) / 31 ≤ ((105 : ℝ) / 100) ^ (8 : ℕ) := by norm_num
        rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by norm_num, Real.rpow_neg hs0.le, ← Real.inv_rpow hs0.le]
        calc s⁻¹ ^ ((1 : ℝ) / 8)
            ≤ ((32 : ℝ) / 31) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hinv (by norm_num)
          _ ≤ (((105 : ℝ) / 100) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
              Real.rpow_le_rpow (by norm_num) hpow8 (by norm_num)
          _ = (105 : ℝ) / 100 := by
              rw [← Real.rpow_natCast ((105 : ℝ) / 100) 8, ← Real.rpow_mul (by norm_num)]; norm_num
      have hsqrt : (31 : ℝ) / 32 ≤ s ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : s ≤ Real.sqrt s := by
          have : s ^ 2 ≤ s := by nlinarith [hs0, hs1]
          calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0.le).symm
            _ ≤ Real.sqrt s := Real.sqrt_le_sqrt this
        linarith [hs'.1]
      unfold f2Deriv
      linarith [hs'.1]
  have hle : g t ≤ g 1 := hmono ⟨htlo, hthi⟩ (Set.right_mem_Icc.mpr (by norm_num)) hthi
  dsimp [g] at hle hg1
  linarith [hg1]

theorem subcase_b_corner :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 16 → 0 ≤ B2_fn x y := by
  intro x y hx0 hxy hy16
  set t := 1 - (y - x) / 2
  set s := 1 - (x + y) / 2
  have htlo : 31 / 32 ≤ t := by dsimp [t]; linarith
  have hthi : t ≤ 1 := by dsimp [t]; linarith
  have hft : (1 + t) / 2 ≤ f2Real t := f2Real_ge_one_plus_half_on_tail htlo hthi
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hfts_sum : 31 / 16 ≤ f2Real t + s := by dsimp [t, s] at hft ⊢; linarith
  have hfts_diff : y / 4 ≤ f2Real t - s := by dsimp [t, s] at hft ⊢; linarith
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hsq_diff : 31 / 64 * y ≤ (f2Real t) ^ 2 - s ^ 2 := by
    have hmul := mul_le_mul hfts_sum hfts_diff (by positivity) (by linarith [hfts_sum])
    have hsq : (f2Real t + s) * (f2Real t - s) = (f2Real t) ^ 2 - s ^ 2 := by ring
    linarith
  have hfx_nn : 0 ≤ f2Real x := f2Real_nonneg hx0 (by linarith)
  have hfy_nn : 0 ≤ f2Real y := f2Real_nonneg hy0 (by linarith)
  have hfx_ub : f2Real x ≤ (37 / 20 : ℝ) * y ^ ((7 : ℝ) / 8) := by
    have h1 := f2Real_le_upper hx0
    have h2 : x ^ ((7 : ℝ) / 8) ≤ y ^ ((7 : ℝ) / 8) := Real.rpow_le_rpow hx0 hxy (by norm_num)
    linarith
  have hfy_ub : f2Real y ≤ (37 / 20 : ℝ) * y ^ ((7 : ℝ) / 8) := f2Real_le_upper hy0
  have havg_nn : 0 ≤ (f2Real x + f2Real y) / 2 := by linarith
  have havg_ub : (f2Real x + f2Real y) / 2 ≤ (37 / 20 : ℝ) * y ^ ((7 : ℝ) / 8) := by linarith
  have hy34 : y ^ ((3 : ℝ) / 4) ≤ 1 / 8 := by
    have hpow : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    have h14 : y ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
      calc y ^ ((1 : ℝ) / 4) ≤ ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hy0 (by linarith) (by norm_num)
        _ = 1 / 2 := by rw [← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    have h34eq : y ^ ((3 : ℝ) / 4) = (y ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hy0]; norm_num
    rw [h34eq]
    calc (y ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Real.rpow_nonneg hy0 _) h14 3
      _ = 1 / 8 := by norm_num
  have havg2_ub : ((f2Real x + f2Real y) / 2) ^ 2 ≤ 31 / 64 * y := by
    have hsq : ((f2Real x + f2Real y) / 2) ^ 2 ≤ ((37 / 20 : ℝ) * y ^ ((7 : ℝ) / 8)) ^ 2 :=
      pow_le_pow_left₀ havg_nn havg_ub 2
    have hpow74 : ((37 / 20 : ℝ) * y ^ ((7 : ℝ) / 8)) ^ 2 = (1369 / 400 : ℝ) * (y * y ^ ((3 : ℝ) / 4)) := by
      have h78 : (y ^ ((7 : ℝ) / 8)) ^ 2 = y ^ ((7 : ℝ) / 4) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy0]; norm_num
      have hsplit : y ^ ((7 : ℝ) / 4) = y * y ^ ((3 : ℝ) / 4) := by
        conv_rhs => lhs; rw [← Real.rpow_one y]
        rcases eq_or_lt_of_le hy0 with rfl | hy_pos
        · simp [Real.zero_rpow]
        · rw [← Real.rpow_add hy_pos]; norm_num
      rw [mul_pow, h78, hsplit]; norm_num
    have h1 : (1369 / 400 : ℝ) * (y * y ^ ((3 : ℝ) / 4)) ≤ (1369 / 400 : ℝ) * (y * (1 / 8)) := by
      gcongr
    linarith
  unfold B2_fn
  change 0 ≤ (f2Real t) ^ 2 - s ^ 2 - ((f2Real x + f2Real y) / 2) ^ 2
  linarith

theorem f2_bellman_subcase_b :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      (f2Real (1 - (y - x) / 2)) ^ 2 ≥ (1 - (x + y) / 2) ^ 2 + ((f2Real x + f2Real y) / 2) ^ 2 := by
  intro x y hx0 hxy hy1
  have hB : 0 ≤ B2_fn x y := by
    by_cases hy16 : y ≤ 1 / 16
    · exact subcase_b_corner x y hx0 hxy hy16
    · by_cases hy12 : y ≤ 1 / 2
      · exact (subcase_b_low x y hx0 hxy (le_of_not_ge hy16) hy12).le
      · exact subcase_b_high x y hx0 hxy (le_of_not_ge hy12) hy1
  unfold B2_fn at hB
  linarith

/-! ## Final Two-Point Bellman Inequality Export -/

theorem f2_bellman_two_point :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ((f2Real ((x + y) / 2)) / 2) ^ 2 ≥
        (((f2Real x / 2 + f2Real y / 2) / 2)) ^ 2 + ((y - x) / 4) ^ 2 := by
  intro x y hx0 hx1 hy0 hy1
  have h := f2_bellman_subcase_a x y hx0 hx1 hy0 hy1
  have h1 : ((f2Real ((x + y) / 2)) / 2) ^ 2 = (f2Real ((x + y) / 2)) ^ 2 / 4 := by ring
  have h2 : (((f2Real x / 2 + f2Real y / 2) / 2)) ^ 2 + ((y - x) / 4) ^ 2 =
      (((f2Real x + f2Real y) / 2) ^ 2 + ((y - x) / 2) ^ 2) / 4 := by ring
  rw [h1, h2]
  linarith

end SmallRhoV2F2Bellman

