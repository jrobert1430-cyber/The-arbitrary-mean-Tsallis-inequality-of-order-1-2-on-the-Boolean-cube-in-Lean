/-
  Parameterized Algebraic & Induction Engine for Conjecture 3.9 Regime III (`33/50 ≤ |ρ| ≤ 9/10`).

  Adapted from `Lib.QStab.Stage2.{Defs,Splitting,Conditions,Induction}` to support:
    1. Arbitrary cell parameters `CellIII` (`rhoLo, rhoHi, r0, r1, d0, d1, LG, UG, VG, g0, alpha, Lam, mu : ℝ`,
       `coefs : Fin 14 → ℝ`) matching `MflConj39RegimeIII.CellParams`.
    2. Degree-14 profile `PhatIII` and degree-16 `BhatIII m = (1 - m^2) * PhatIII m`,
       with divided-difference identities `Bhat_addIII`, `Bhat_subIII`, `Bhat_avgIII`, `Bhat_diffIII`, `Bhat_weightedIII`.
    3. Scalar conditions `(S1)-(S6)` (`CellCondsIII`), endpoint closure reduction (`closure_of_endpointsIII`),
       three-coordinate base reduction (`baseCase_of_reducedIII`), and dimension induction (`prop96III`).
    4. Arbitrary-mean `Conj39At` bridge (`conj39At_of_cellCondsIII` and `conj39At_neg_of_cellCondsIII`)
       combining `prop96III`, `g*` antipodal duality, `predConj39` (`Conj39BridgeIII`), and `QStab.compression_main`.
-/

import Lib.Conj39Statement
import Lib.Conj39QStabBridge
import Lib.QStab.Stage2.Conditions
import Lib.QStab.Stage2.Coordinate

namespace MflConj39RegimeIIIStep1

open Finset MflConj39 MflConj39Bridge QStab QStab.Sec9

universe u

/-! ### 1. Parameterized Cell, Splitting `GMid`, and Degree-14/16 Profiles -/

/-- Parameterized Regime III cell matching `MflConj39RegimeIII.CellParams` + rational `(r0, r1, d0, d1)`. -/
structure CellIII where
  rhoLo : ℝ
  rhoHi : ℝ
  r0    : ℝ
  r1    : ℝ
  d0    : ℝ
  d1    : ℝ
  LG    : ℝ
  UG    : ℝ
  VG    : ℝ
  g0    : ℝ
  alpha : ℝ
  Lam   : ℝ
  mu    : ℝ
  coefs : Fin 14 → ℝ

/-- Cell membership: `0 < ρ < 1`, `rhoLo ≤ ρ ≤ rhoHi`, and `r0 ≤ D(ρ) ≤ r1`. -/
def InCellIII (c : CellIII) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ c.rhoLo ≤ ρ ∧ ρ ≤ c.rhoHi ∧ c.r0 ≤ Spec.D ρ ∧ Spec.D ρ ≤ c.r1

/-- Quadratic splitting multiplier `λ_G(h) = L_G + h (U_G + h V_G)`. -/
noncomputable def lamIII (LG UG VG h : ℝ) : ℝ :=
  LG + h * (UG + h * VG)

/-- Parameterized asymmetric splitting `GMid`:
    `s1(p) * (1 + (2p - 1) / (1 + h_G(p) * λ_G(h_G(p))))` matching `GMidBall`. -/
noncomputable def GMid (LG UG VG p : ℝ) : ℝ :=
  psi (2 * p - 1) * (1 + (2 * p - 1) / (1 + hfun p * lamIII LG UG VG (hfun p)))

/-- Basic parameter sanity for a Regime III cell. -/
def CellSaneIII (c : CellIII) : Prop :=
  0 < c.rhoLo ∧ c.rhoLo < c.rhoHi ∧ c.rhoHi < 1 ∧
  1 < c.r0 ∧ c.r0 < c.r1 ∧
  0 < c.LG ∧ c.g0 = 2 * c.LG ∧
  0 < c.alpha ∧ c.alpha < 1 ∧ 0 < c.Lam ∧ 0 < c.mu ∧
  0 < c.d0 ∧ c.d0 < c.d1 ∧ c.d1 < 1 / 2 ∧
  (∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII c.LG c.UG c.VG h)

/-- Degree-14 polynomial `P̂(m) = 1 + ∑_{j=1}^{14} c_j m^j`. -/
noncomputable def PhatIII (c : CellIII) (m : ℝ) : ℝ :=
  1 + ∑ j : Fin 14, c.coefs j * m ^ (j.val + 1)

/-- Degree-16 profile `B̂(m) = (1 - m²) P̂(m)`. -/
noncomputable def BhatIII (c : CellIII) (m : ℝ) : ℝ :=
  (1 - m ^ 2) * PhatIII c m

/-- Coefficients of `P̂`: `c₀ = 1`, `c_j = coefs(j-1)` for `1 ≤ j ≤ 14`, `0` otherwise. -/
noncomputable def pcoefIII (c : CellIII) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if h : j ≤ 14 then c.coefs ⟨j - 1, by omega⟩ else 0

/-- Power coefficients `b_k = c_k - c_{k-2}` of `B̂(m) = ∑_{k=0}^{16} b_k m^k`. -/
noncomputable def bcoefIII (c : CellIII) (k : ℕ) : ℝ :=
  pcoefIII c k - if 2 ≤ k then pcoefIII c (k - 2) else 0

/-- Divided-difference polynomial `C(m, x)` for `B̂`. -/
noncomputable def CcIII (c : CellIII) (m x : ℝ) : ℝ :=
  ddC (bcoefIII c) 16 m x

/-- Divided-difference polynomial `A(m, x)` for `B̂`. -/
noncomputable def AcIII (c : CellIII) (m x : ℝ) : ℝ :=
  ddA (bcoefIII c) 16 m x

/-- Closure LHS: `A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A]`. -/
noncomputable def closureLHSIII (c : CellIII) (m x : ℝ) : ℝ :=
  AcIII c m x *
    (BhatIII c m + (2 * c.alpha - 1) * x * CcIII c m x + (c.Lam - 1) * x ^ 2 * AcIII c m x)

/-- Closure RHS: `μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
noncomputable def closureRHSIII (c : CellIII) (r m x : ℝ) : ℝ :=
  c.mu * (1 + r) ^ 2 * (1 - (r - 1) / c.LG * CcIII c m x) ^ 2

/-- Endpoint closure gap `V(r, m, x) = closureRHS - closureLHS`. -/
noncomputable def VendIII (c : CellIII) (r m x : ℝ) : ℝ :=
  closureRHSIII c r m x - closureLHSIII c m x

/-- Linear factor `J₁(m, x) = 1 - ((r₁ - 1)/L_G) C(m, x)`. -/
noncomputable def J1III (c : CellIII) (m x : ℝ) : ℝ :=
  1 - (c.r1 - 1) / c.LG * CcIII c m x

/-- Pair second-difference `D = (G(p_δ) + G(p_{1-δ}) - G(p₀) - G(p₁))/2`. -/
noncomputable def pairDIII (c : CellIII) (δ p0 p1 : ℝ) : ℝ :=
  (GMid c.LG c.UG c.VG (p0 + δ * (p1 - p0)) +
    GMid c.LG c.UG c.VG (p0 + (1 - δ) * (p1 - p0)) -
    GMid c.LG c.UG c.VG p0 -
    GMid c.LG c.UG c.VG p1) / 2

/-- Pair weighted sum `S = α G(p₁) + (1 - α) G(p₀)`. -/
noncomputable def pairSIII (c : CellIII) (p0 p1 : ℝ) : ℝ :=
  c.alpha * GMid c.LG c.UG c.VG p1 + (1 - c.alpha) * GMid c.LG c.UG c.VG p0

/-- Pair first-difference remainder `w = (p₁ - p₀) - (G(p₁) - G(p₀))/g₀`. -/
noncomputable def pairWIII (c : CellIII) (p0 p1 : ℝ) : ℝ :=
  (p1 - p0) - (GMid c.LG c.UG c.VG p1 - GMid c.LG c.UG c.VG p0) / c.g0

/-- Quadratic-root lower bound `R_x(y, t)` for `CellIII`. -/
noncomputable def RxIII (c : CellIII) (ρ x y t : ℝ) : ℝ :=
  let r := Spec.D ρ
  let k := (r - 1) / c.LG
  let mup := c.mu * (r + 1) ^ 2
  let Q := c.alpha * y + (1 - c.alpha) * t
  let v := x - (k / 2) * (y - t)
  (y + t) / 2 + (Real.sqrt (Q ^ 2 + 4 * c.Lam * mup * v ^ 2) - Q) / (2 * c.Lam)

/-! ### 2. Properties of `GMid` and Profile Identities for `PhatIII` / `BhatIII` -/

theorem one_le_one_add_hfun_lamIII {LG UG VG : ℝ}
    (hlam : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII LG UG VG h)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ 1 + hfun p * lamIII LG UG VG (hfun p) := by
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hl := (hlam (hfun p) hh0 hh1).le
  nlinarith

theorem GMid_zero (LG UG VG : ℝ) : GMid LG UG VG 0 = 0 := by
  unfold GMid hfun
  simp [psi_neg_one]

theorem GMid_one (LG UG VG : ℝ) : GMid LG UG VG 1 = 0 := by
  unfold GMid hfun
  norm_num [psi_one]

theorem GMid_nonneg {LG UG VG : ℝ}
    (hlam : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII LG UG VG h)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ GMid LG UG VG p := by
  unfold GMid
  have hpsi := psi_nonneg (2 * p - 1)
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hl := (hlam (hfun p) hh0 hh1).le
  have hden : 0 < 1 + hfun p * lamIII LG UG VG (hfun p) := by nlinarith
  have hfrac : 1 + (2 * p - 1) / (1 + hfun p * lamIII LG UG VG (hfun p)) =
      (2 * p + hfun p * lamIII LG UG VG (hfun p)) / (1 + hfun p * lamIII LG UG VG (hfun p)) := by
    field_simp [hden.ne']
    ring
  rw [hfrac]
  exact mul_nonneg hpsi (div_nonneg (by nlinarith) hden.le)

theorem GMid_add_symm {LG UG VG : ℝ}
    (hlam : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII LG UG VG h)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    GMid LG UG VG p + GMid LG UG VG (1 - p) = 2 * psi (2 * p - 1) := by
  have hden : 0 < 1 + hfun p * lamIII LG UG VG (hfun p) := by
    linarith [one_le_one_add_hfun_lamIII hlam hp0 hp1]
  have hpsi : psi (2 * (1 - p) - 1) = psi (2 * p - 1) := by
    rw [show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, psi_neg]
  unfold GMid
  rw [hfun_symm, hpsi]
  field_simp [hden.ne']
  ring

theorem PhatIII_zero (c : CellIII) : PhatIII c 0 = 1 := by
  unfold PhatIII
  simp

theorem BhatIII_zero (c : CellIII) : BhatIII c 0 = 1 := by
  unfold BhatIII
  rw [PhatIII_zero]
  ring

theorem BhatIII_one (c : CellIII) : BhatIII c 1 = 0 := by
  unfold BhatIII
  ring

theorem BhatIII_neg_one (c : CellIII) : BhatIII c (-1) = 0 := by
  unfold BhatIII
  ring

theorem BhatIII_eq_polyEval (c : CellIII) (m : ℝ) :
    BhatIII c m = polyEval (bcoefIII c) 16 m := by
  have hp : ∀ j : Fin 14, c.coefs j * m ^ (j.val + 1) =
      pcoefIII c (j.val + 1) * m ^ (j.val + 1) := by
    intro j
    congr 1
    unfold pcoefIII
    have hj1 : j.val + 1 ≠ 0 := by omega
    have hj2 : j.val + 1 ≤ 14 := by omega
    rw [if_neg hj1, dif_pos hj2]
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin 14) = j := by ext; simp
    rw [hfin]
  unfold BhatIII PhatIII polyEval
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun k => pcoefIII c (k + 1) * m ^ (k + 1)) 14]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  unfold bcoefIII
  have hp0 : pcoefIII c 0 = 1 := rfl
  have hp15 : pcoefIII c 15 = 0 := by simp [pcoefIII]
  have hp16 : pcoefIII c 16 = 0 := by simp [pcoefIII]
  norm_num [hp0, hp15, hp16]
  ring

theorem Bhat_addIII (c : CellIII) (m x : ℝ) :
    BhatIII c (m + x) = BhatIII c m + x * CcIII c m x - x ^ 2 * AcIII c m x := by
  rw [BhatIII_eq_polyEval c (m + x), BhatIII_eq_polyEval c m]
  exact (polyEval_add_and_sub (bcoefIII c) 16 m x).1

theorem Bhat_subIII (c : CellIII) (m x : ℝ) :
    BhatIII c (m - x) = BhatIII c m - x * CcIII c m x - x ^ 2 * AcIII c m x := by
  rw [BhatIII_eq_polyEval c (m - x), BhatIII_eq_polyEval c m]
  exact (polyEval_add_and_sub (bcoefIII c) 16 m x).2

theorem Bhat_avgIII (c : CellIII) (m x : ℝ) :
    (BhatIII c (m + x) + BhatIII c (m - x)) / 2 = BhatIII c m - x ^ 2 * AcIII c m x := by
  rw [Bhat_addIII, Bhat_subIII]
  ring

theorem Bhat_diffIII (c : CellIII) (m x : ℝ) :
    BhatIII c (m + x) - BhatIII c (m - x) = 2 * x * CcIII c m x := by
  rw [Bhat_addIII, Bhat_subIII]
  ring

theorem Bhat_weightedIII (c : CellIII) (m x : ℝ) :
    c.alpha * BhatIII c (m + x) + (1 - c.alpha) * BhatIII c (m - x) =
      BhatIII c m - x ^ 2 * AcIII c m x + (2 * c.alpha - 1) * x * CcIII c m x := by
  rw [Bhat_addIII, Bhat_subIII]
  ring

/-! ### 3. Scalar Conditions (S1)-(S6) and Endpoint / Base Reductions -/

/-- **(S1) Pair inequality**. -/
def PairInequalityIII (c : CellIII) : Prop :=
  ∀ (δ p0 p1 : ℝ), c.d0 ≤ δ → δ ≤ c.d1 → 0 ≤ p0 → p0 < p1 → p1 ≤ 1 →
    0 < pairDIII c δ p0 p1 ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c p0 p1 ^ 2 <
        pairDIII c δ p0 p1 * (pairSIII c p0 p1 + c.Lam * pairDIII c δ p0 p1)

/-- **(S2) Profile positivity**. -/
def ProfilePosIII (c : CellIII) : Prop :=
  ∀ m : ℝ, -1 ≤ m → m ≤ 1 → 0 < PhatIII c m

theorem BhatIII_nonneg {c : CellIII} (hP : ProfilePosIII c) {m : ℝ} (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ BhatIII c m := by
  unfold BhatIII
  have hm2 : 0 ≤ 1 - m ^ 2 := by nlinarith
  exact mul_nonneg hm2 (hP m hm0 hm1).le

/-- **(S3) Closure**. -/
def ClosureIII (c : CellIII) : Prop :=
  ∀ (r m x : ℝ), c.r0 ≤ r → r ≤ c.r1 → InOmega m x →
    closureLHSIII c m x ≤ closureRHSIII c r m x

/-- **(S4) Base case** for `n ≤ 3` active coordinates. -/
def BaseCaseIII (c : CellIII) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (ρ : ℝ),
    InCellIII c ρ → IsBoolean f → Monotone f → (activeSet f).card ≤ 3 →
      psi ρ * BhatIII c (E f) ≤ E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) ∧
        (¬ IsConst f → ¬ IsDictator f →
          psi ρ * BhatIII c (E f) < E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)))

/-- **(S5) Root monotonicity** on `[0, D(rhoLo)^2 - 1]`. -/
def RootMonoIII (c : CellIII) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ (Spec.D c.rhoLo) ^ 2 - 1 →
    0 < 1 - max c.alpha (1 - c.alpha) / c.Lam -
      (s / c.LG) * Real.sqrt (c.mu / c.Lam)

/-- Helper: `predS5` (single check at `sStar = D(rhoLo)^2 - 1`) implies `RootMonoIII`. -/
theorem rootMonoIII_of_sStar {c : CellIII} (hLG : 0 < c.LG) (hLam : 0 < c.Lam) (hmu : 0 ≤ c.mu)
    (hgap : 0 < c.LG * (c.Lam - max c.alpha (1 - c.alpha)) -
      ((Spec.D c.rhoLo) ^ 2 - 1) * Real.sqrt (c.Lam * c.mu)) :
    RootMonoIII c := by
  intro s hs0 hs1
  have hsqrt : Real.sqrt (c.Lam * c.mu) = c.Lam * Real.sqrt (c.mu / c.Lam) := by
    have e : c.Lam * c.mu = c.Lam ^ 2 * (c.mu / c.Lam) := by
      field_simp [hLam.ne']
    rw [e, Real.sqrt_mul (sq_nonneg c.Lam), Real.sqrt_sq hLam.le]
  have hs_le : s * Real.sqrt (c.mu / c.Lam) ≤
      ((Spec.D c.rhoLo) ^ 2 - 1) * Real.sqrt (c.mu / c.Lam) :=
    mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _)
  have hdiv : 0 < c.LG * (c.Lam - max c.alpha (1 - c.alpha)) -
      ((Spec.D c.rhoLo) ^ 2 - 1) * c.Lam * Real.sqrt (c.mu / c.Lam) := by
    rw [hsqrt] at hgap
    linarith
  have hdiv2 : 0 < 1 - max c.alpha (1 - c.alpha) / c.Lam -
      (((Spec.D c.rhoLo) ^ 2 - 1) / c.LG) * Real.sqrt (c.mu / c.Lam) := by
    have hpos : 0 < c.LG * c.Lam := mul_pos hLG hLam
    have e : (1 - max c.alpha (1 - c.alpha) / c.Lam -
        (((Spec.D c.rhoLo) ^ 2 - 1) / c.LG) * Real.sqrt (c.mu / c.Lam)) =
        (c.LG * (c.Lam - max c.alpha (1 - c.alpha)) -
          ((Spec.D c.rhoLo) ^ 2 - 1) * c.Lam * Real.sqrt (c.mu / c.Lam)) / (c.LG * c.Lam) := by
      field_simp [hLG.ne', hLam.ne']
    rw [e]
    exact div_pos hdiv hpos
  have hmono : (s / c.LG) * Real.sqrt (c.mu / c.Lam) ≤
      (((Spec.D c.rhoLo) ^ 2 - 1) / c.LG) * Real.sqrt (c.mu / c.Lam) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hs_le hLG.le
  linarith

/-- **(S6) Cell linkage**. -/
def LinkageCellIII (c : CellIII) : Prop :=
  ∀ ρ : ℝ, InCellIII c ρ → c.d0 ≤ (1 - ρ) / 2 ∧ (1 - ρ) / 2 ≤ c.d1

/-- All scalar hypotheses `(S1)-(S6)` for `CellIII`. -/
structure CellCondsIII (c : CellIII) : Prop where
  sane : CellSaneIII c
  s1   : PairInequalityIII c
  s2   : ProfilePosIII c
  s3   : ClosureIII c
  s4   : BaseCaseIII.{u} c
  s5   : RootMonoIII c
  s6   : LinkageCellIII c

/-- Polynomial endpoint conditions for `(S3)` on `Ω`. -/
def ClosureEndpointsIII (c : CellIII) : Prop :=
  ∀ (m x : ℝ), InOmega m x →
    0 < J1III c m x ∧ 0 < VendIII c c.r0 m x ∧ 0 < VendIII c c.r1 m x

/-- Endpoint reduction of closure (Lemma 9.9) for `CellIII`. -/
theorem closure_of_endpointsIII {c : CellIII} (hs : CellSaneIII c) (he : ClosureEndpointsIII c) :
    ClosureIII c := by
  rcases hs with ⟨_, _, _, hr0, hr01, hLG, _, _, _, _, hmu, _⟩
  intro r m x hrr0 hrr1 hΩ
  obtain ⟨hJ1, hV0, hV1⟩ := he m x hΩ
  unfold VendIII at hV0 hV1
  unfold J1III at hJ1
  set r0 := c.r0
  set r1 := c.r1
  set C := CcIII c m x
  set γ : ℝ → ℝ := fun u => (1 + u) * (1 - (u - 1) / c.LG * C)
  have hdiff_sq : 0 < r1 ^ 2 - r0 ^ 2 := by nlinarith
  set t := (r ^ 2 - r0 ^ 2) / (r1 ^ 2 - r0 ^ 2)
  have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hdiff_sq.le
  have ht1 : 0 ≤ 1 - t := by
    have e : 1 - t = (r1 ^ 2 - r ^ 2) / (r1 ^ 2 - r0 ^ 2) := by
      dsimp [t]; field_simp [hdiff_sq.ne']; ring
    rw [e]
    exact div_nonneg (by nlinarith) hdiff_sq.le
  have hconv_sq : (1 - t) * r0 ^ 2 + t * r1 ^ 2 = r ^ 2 := by
    dsimp [t]; field_simp [hdiff_sq.ne']; ring
  have hconv_r : (1 - t) * r0 + t * r1 ≤ r := by
    have hsq : ((1 - t) * r0 + t * r1) ^ 2 ≤ r ^ 2 := by
      have e : r ^ 2 - ((1 - t) * r0 + t * r1) ^ 2 = (1 - t) * t * (r1 - r0) ^ 2 := by
        linear_combination -hconv_sq
      have hnn : 0 ≤ (1 - t) * t * (r1 - r0) ^ 2 := by positivity
      linarith
    nlinarith
  have hγ_conc : (1 - t) * γ r0 + t * γ r1 ≤ γ r := by
    have e : γ r - ((1 - t) * γ r0 + t * γ r1) =
        (r - ((1 - t) * r0 + t * r1)) - (r ^ 2 - ((1 - t) * r0 ^ 2 + t * r1 ^ 2)) * (C / c.LG) := by
      dsimp [γ]; ring
    rw [hconv_sq] at e
    linarith
  have hJ0 : 0 < 1 - (r0 - 1) / c.LG * C := by
    have hr1_sub : 0 < r1 - 1 := by linarith
    have e : 1 - (r0 - 1) / c.LG * C =
        ((r1 - r0) / (r1 - 1)) * 1 + ((r0 - 1) / (r1 - 1)) * (1 - (r1 - 1) / c.LG * C) := by
      field_simp [hr1_sub.ne']; ring
    rw [e]
    have h1 : 0 < (r1 - r0) / (r1 - 1) := div_pos (by linarith) hr1_sub
    have h2 : 0 < (r0 - 1) / (r1 - 1) := div_pos (by linarith) hr1_sub
    nlinarith
  have hγ0_pos : 0 < γ r0 := mul_pos (by linarith) hJ0
  have hγ1_pos : 0 < γ r1 := mul_pos (by linarith) hJ1
  have hRHS_eq : ∀ u, closureRHSIII c u m x = c.mu * γ u ^ 2 := by
    intro u; unfold closureRHSIII; dsimp [γ, C]; ring
  rcases le_total (γ r0) (γ r1) with hle | hle
  · have hγ_ge : γ r0 ≤ γ r := by
      have : γ r0 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r0 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHSIII c r0 m x ≤ closureRHSIII c r m x := by
      rw [hRHS_eq r0, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmu.le
    linarith
  · have hγ_ge : γ r1 ≤ γ r := by
      have : γ r1 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r1 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHSIII c r1 m x ≤ closureRHSIII c r m x := by
      rw [hRHS_eq r1, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmu.le
    linarith

/-! ### 4. Three-Coordinate Base Reduction (`BaseReducedIII` → `BaseCaseIII`) -/

/-- Reduced 3-coordinate base condition: strict inequality for every non-constant, non-dictator
    monotone Boolean function on `Fin 3 → Bool`. -/
def BaseReducedIII (c : CellIII) : Prop :=
  ∀ (ρ : ℝ), InCellIII c ρ →
    ∀ f : (Fin 3 → Bool) → ℝ, IsBoolean f → Monotone f → ¬ IsConst f → ¬ IsDictator f →
      psi ρ * BhatIII c (E f) < E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2))

private lemma fc_eq_zero_of_not_mem_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Finset ι} {i : ι} (hiS : i ∈ S) (hi : i ∉ activeSet f) :
    fc f S = 0 := by
  have hna : ∀ x, f (Function.update x i true) = f (Function.update x i false) := by
    intro x
    by_contra hne
    apply hi
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hne⟩
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi S x)]
  have hzero : secS i (fun x => f x * chi S x) = fun _ => 0 := by
    funext x
    unfold secS
    dsimp only
    have hchi : ∀ b : Bool, chi S (Function.update x i b) =
        sgn b * ∏ j ∈ S.erase i, sgn (x j) := by
      intro b
      unfold chi
      rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hna x, hchi true, hchi false]
    simp [sgn]
  rw [hzero, E_const]

private lemma eq_of_eq_on_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : ∀ i ∈ activeSet f, x i = y i) :
    f x = f y := by
  rw [fourier_expansion f x, fourier_expansion f y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ⊆ activeSet f
  · congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hS hi)]
  · obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
    rw [fc_eq_zero_of_not_mem_activeSet hiS hiA, zero_mul, zero_mul]

private lemma chi_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (U : Finset α) (x : β → Bool) :
    chi U (fun a => x (emb a)) = chi (U.map emb) x := by
  unfold chi
  rw [Finset.prod_map]

private lemma E_chi_eq {β : Type*} [Fintype β] [DecidableEq β] (S : Finset β) :
    E (chi S) = if S = ∅ then 1 else 0 := by
  have h := E_chi_mul_chi S ∅
  simpa only [chi_empty, mul_one] using h

private lemma E_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (g : (α → Bool) → ℝ) :
    E (fun x : β → Bool => g (fun a => x (emb a))) = E g := by
  have hg : (fun x : β → Bool => g (fun a => x (emb a))) =
      fun x => ∑ U : Finset α, fc g U * chi (U.map emb) x := by
    funext x
    rw [fourier_expansion g (fun a => x (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, E_sum]
  simp_rw [E_smul, E_chi_eq, Finset.map_eq_empty]
  simp [fc_empty]

private lemma T_sum {ι γ : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (s : Finset γ)
    (F : γ → (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => ∑ c ∈ s, F c y) x = ∑ c ∈ s, T ρ (F c) x := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma T_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (ρ : ℝ) (g : (α → Bool) → ℝ) (x : β → Bool) :
    T ρ (fun y : β → Bool => g (fun a => y (emb a))) x = T ρ g (fun a => x (emb a)) := by
  have hg : (fun y : β → Bool => g (fun a => y (emb a))) =
      fun y => ∑ U : Finset α, fc g U * chi (U.map emb) y := by
    funext y
    rw [fourier_expansion g (fun a => y (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, T_sum, T_eq_sum_fc]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [T_smul, T_chi, Finset.card_map, ← chi_comp_proj]
  ring

private lemma E_GMid_dictator_fin3 {LG UG VG : ℝ}
    (hlam : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 0 < lamIII LG UG VG h)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (i : Fin 3) :
    E (fun x : Fin 3 → Bool => GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) x) / 2)) = psi ρ := by
  have hcomp := E_comp_not (fun x : Fin 3 → Bool => GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) x) / 2))
  have hsum := E_add (fun x : Fin 3 → Bool => GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) x) / 2))
    (fun x : Fin 3 → Bool => GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2))
  obtain ⟨hρl, hρu⟩ := abs_le.mp hρ
  have hpt : ∀ x : Fin 3 → Bool,
      GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2) = 2 * psi ρ := by
    intro x
    rw [T_sgn, T_sgn]
    have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith
    have hp1 : (1 + ρ) / 2 ≤ 1 := by linarith
    have hG := GMid_add_symm hlam hp0 hp1
    have h1 : 1 - (1 + ρ) / 2 = (1 - ρ) / 2 := by ring
    have h2 : 2 * ((1 + ρ) / 2) - 1 = ρ := by ring
    rw [h1, h2] at hG
    cases hx : x i <;> simp only [Bool.not_true, Bool.not_false, sgn, if_true, Bool.false_eq_true,
      if_false, mul_one, mul_neg]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, add_comm, hG]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, hG]
  have hfun_eq : (fun x : Fin 3 → Bool =>
      GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        GMid LG UG VG ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2)) = fun _ => 2 * psi ρ :=
    funext hpt
  rw [hfun_eq, E_const, hcomp] at hsum
  linarith

private lemma isConst_bool_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → ℝ} (hB : IsBoolean g) (hc : IsConst g) :
    (∀ x, g x = -1) ∨ (∀ x, g x = 1) := by
  by_cases hne : Nonempty (ι → Bool)
  · obtain ⟨x0⟩ := hne
    rcases hB x0 with h0 | h0
    · right; intro x; rw [hc x x0, h0]
    · left; intro x; rw [hc x x0, h0]
  · left; intro x; exact absurd ⟨x⟩ hne

private lemma dictator_mono_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → ℝ}
    (hmono : Monotone g) (hd : IsDictator g) :
    ∃ i : ι, ∀ x, g x = sgn (x i) := by
  obtain ⟨i, hi | hi⟩ := hd
  · exact ⟨i, hi⟩
  · exfalso
    let x0 : ι → Bool := fun _ => false
    let x1 : ι → Bool := Function.update x0 i true
    have hle : x0 ≤ x1 := fun j => by
      dsimp [x1, x0]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hgle := hmono hle
    have h0 : g x0 = 1 := by rw [hi x0]; simp [x0, sgn]
    have h1 : g x1 = -1 := by rw [hi x1]; simp [x1, sgn]
    linarith

/-- Base-case reduction: `BaseReducedIII` implies `BaseCaseIII`. -/
theorem baseCase_of_reducedIII {c : CellIII} (hs : CellSaneIII c) (hb : BaseReducedIII c) :
    BaseCaseIII.{u} c := by
  have hlam := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro ι _ _ f ρ hρ hB hmono hcard
  have hρ0 := hρ.1
  have hρ1 := hρ.2.1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  classical
  let α := {i : ι // i ∈ activeSet f}
  have hcard_α : Fintype.card α ≤ Fintype.card (Fin 3) := by
    simpa [α, Fintype.card_coe] using hcard
  obtain ⟨emb3⟩ := Function.Embedding.nonempty_of_card_le hcard_α
  let emb_ι : α ↪ ι := Function.Embedding.subtype _
  let lift_ι (y : α → Bool) : ι → Bool :=
    fun i => if h : i ∈ activeSet f then y ⟨i, h⟩ else false
  let f_α (y : α → Bool) : ℝ := f (lift_ι y)
  have hf_eq : f = fun x : ι → Bool => f_α (fun a => x (emb_ι a)) := by
    funext x
    apply eq_of_eq_on_activeSet
    intro i hi
    simp [lift_ι, hi, emb_ι]
    rfl
  let f3 (z : Fin 3 → Bool) : ℝ := f_α (fun a => z (emb3 a))
  have hB3 : IsBoolean f3 := fun z => hB (lift_ι (fun a => z (emb3 a)))
  have hmono3 : Monotone f3 := by
    intro z1 z2 hz
    apply hmono
    intro i
    dsimp [lift_ι]
    split_ifs with hi
    · exact hz (emb3 ⟨i, hi⟩)
    · exact le_rfl
  have hEf : E f = E f3 := by
    rw [hf_eq, E_comp_proj emb_ι f_α, ← E_comp_proj emb3 f_α]
  have hEG : E (fun x : ι → Bool => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) =
      E (fun z : Fin 3 → Bool => GMid c.LG c.UG c.VG ((1 + T ρ f3 z) / 2)) := by
    have hTf : ∀ x : ι → Bool, T ρ f x = T ρ f_α (fun a => x (emb_ι a)) := by
      intro x
      conv_lhs => rw [hf_eq]
      exact T_comp_proj emb_ι ρ f_α x
    have hTf3 : ∀ z : Fin 3 → Bool, T ρ f3 z = T ρ f_α (fun a => z (emb3 a)) :=
      fun z => T_comp_proj emb3 ρ f_α z
    simp_rw [hTf, hTf3]
    rw [E_comp_proj emb_ι (fun y => GMid c.LG c.UG c.VG ((1 + T ρ f_α y) / 2)),
      E_comp_proj emb3 (fun y => GMid c.LG c.UG c.VG ((1 + T ρ f_α y) / 2))]
  let lift3 (y : α → Bool) : Fin 3 → Bool :=
    fun k => if h : ∃ a : α, emb3 a = k then y (Classical.choose h) else false
  have hproj_lift3 : ∀ y : α → Bool, (fun a => lift3 y (emb3 a)) = y := by
    intro y
    funext a
    have hex : ∃ a' : α, emb3 a' = emb3 a := ⟨a, rfl⟩
    dsimp [lift3]
    rw [dif_pos hex, emb3.injective (Classical.choose_spec hex)]
  have hf_via_f3 : ∀ x : ι → Bool, f x = f3 (lift3 (fun a => x (emb_ι a))) := by
    intro x
    conv_lhs => rw [hf_eq]
    exact congr_arg f_α (hproj_lift3 (fun a => x (emb_ι a))).symm
  by_cases hconst3 : IsConst f3
  · rcases isConst_bool_cases hB3 hconst3 with hneg1 | hpos1
    · have hf3_eq : f3 = fun _ => -1 := funext hneg1
      have hconst : IsConst f := by
        intro x y; rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
      have hle : psi ρ * BhatIII c (E f) ≤
          E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) := by
        rw [hEf, hEG, hf3_eq, E_const, BhatIII_neg_one, mul_zero]
        simp_rw [T_const, show (1 + (-1 : ℝ)) / 2 = 0 by ring, GMid_zero, E_const]
        exact le_rfl
      exact ⟨hle, fun h _ => absurd hconst h⟩
    · have hf3_eq : f3 = fun _ => 1 := funext hpos1
      have hconst : IsConst f := by
        intro x y; rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
      have hle : psi ρ * BhatIII c (E f) ≤
          E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) := by
        rw [hEf, hEG, hf3_eq, E_const, BhatIII_one, mul_zero]
        simp_rw [T_const, show (1 + (1 : ℝ)) / 2 = 1 by ring, GMid_one, E_const]
        exact le_rfl
      exact ⟨hle, fun h _ => absurd hconst h⟩
  · by_cases hdict3 : IsDictator f3
    · obtain ⟨k, hk⟩ := dictator_mono_pos hmono3 hdict3
      have hf3_eq : f3 = fun z => sgn (z k) := funext hk
      have hk_range : ∃ a : α, emb3 a = k := by
        by_contra hno
        have hz : (fun a => (Function.update (fun _ : Fin 3 => false) k true) (emb3 a)) =
            (fun a => (fun _ : Fin 3 => false) (emb3 a)) := by
          funext a
          exact Function.update_of_ne (fun h => hno ⟨a, h⟩) true (fun _ : Fin 3 => false)
        have heq : f3 (Function.update (fun _ : Fin 3 => false) k true) = f3 (fun _ => false) := by
          dsimp [f3]; rw [hz]
        rw [hf3_eq] at heq
        norm_num [sgn] at heq
      obtain ⟨a, rfl⟩ := hk_range
      have hdict : IsDictator f := by
        refine ⟨a.val, Or.inl fun x => ?_⟩
        rw [hf_via_f3 x, hf3_eq]
        dsimp only
        have h1 := congr_fun (hproj_lift3 (fun a' => x (emb_ι a'))) a
        rw [h1]
        rfl
      have hle : psi ρ * BhatIII c (E f) ≤
          E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) := by
        rw [hEf, hEG, hf3_eq, E_sgn, BhatIII_zero, mul_one, E_GMid_dictator_fin3 hlam hρ_abs]
      exact ⟨hle, fun _ h => absurd hdict h⟩
    · have hred := hb ρ hρ f3 hB3 hmono3 hconst3 hdict3
      rw [← hEf, ← hEG] at hred
      exact ⟨hred.le, fun _ _ => hred⟩

/-! ### 5. Inductive Step (`E_G_gt_RxIII`, `Rx_monoIII`, `Bhat_le_RxIII`) and `prop96III` -/

section Induction

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private lemma E_pos_of_ptwise {g : (ι → Bool) → ℝ} (hg : ∀ z, 0 < g z) : 0 < E g := by
  rw [← E_const (ι := ι) 0]
  exact E_lt_of_le_of_lt (fun z => (hg z).le) (fun _ => false) (hg _)

private lemma T_parent_probs (ρ : ℝ) (i : ι) (f : (ι → Bool) → ℝ) (z : ι → Bool) :
    let δ := (1 - ρ) / 2
    let p0 := (1 + T ρ (secMinus i f) z) / 2
    let p1 := (1 + T ρ (secPlus i f) z) / 2
    (1 + T ρ f (Function.update z i true)) / 2 = p0 + (1 - δ) * (p1 - p0) ∧
      (1 + T ρ f (Function.update z i false)) / 2 = p0 + δ * (p1 - p0) := by
  have hS : secS i f = fun w => (1 / 2 : ℝ) * (secPlus i f w + secMinus i f w) := by
    funext w; unfold secS secPlus secMinus; ring
  have hD : secD i f = fun w => (1 / 2 : ℝ) * (secPlus i f w - secMinus i f w) := by
    funext w; unfold secD secPlus secMinus; ring
  have hsub : T ρ (fun w => secPlus i f w - secMinus i f w) z =
      T ρ (secPlus i f) z - T ρ (secMinus i f) z := by
    have e : (fun w => secPlus i f w - secMinus i f w) =
        fun w => secPlus i f w + (-1 : ℝ) * secMinus i f w := by funext w; ring
    rw [e, T_add, T_smul]
    ring
  have hTS : T ρ (secS i f) z = (T ρ (secPlus i f) z + T ρ (secMinus i f) z) / 2 := by
    rw [hS, T_smul, T_add]; ring
  have hTD : T ρ (secD i f) z = (T ρ (secPlus i f) z - T ρ (secMinus i f) z) / 2 := by
    rw [hD, T_smul, hsub]; ring
  dsimp only
  rw [Compression.T_update_true, Compression.T_update_false, hTS, hTD]
  constructor <;> ring

private lemma E_GMid_parent_eq (c : CellIII) (ρ : ℝ) (i : ι) (f : (ι → Bool) → ℝ) :
    let δ := (1 - ρ) / 2
    let p0 := fun z => (1 + T ρ (secMinus i f) z) / 2
    let p1 := fun z => (1 + T ρ (secPlus i f) z) / 2
    E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ f z) / 2)) =
      (E (fun z => GMid c.LG c.UG c.VG (p0 z)) + E (fun z => GMid c.LG c.UG c.VG (p1 z))) / 2 +
        E (fun z => pairDIII c δ (p0 z) (p1 z)) := by
  dsimp only
  have h1 := Compression.E_comp_T_eq (fun u => GMid c.LG c.UG c.VG ((1 + u) / 2)) ρ i f
  have h2 : (fun z => (GMid c.LG c.UG c.VG ((1 + (T ρ (secS i f) z + ρ * T ρ (secD i f) z)) / 2) +
        GMid c.LG c.UG c.VG ((1 + (T ρ (secS i f) z - ρ * T ρ (secD i f) z)) / 2)) / 2) =
      fun z => (1 / 2 : ℝ) * (GMid c.LG c.UG c.VG ((1 + T ρ (secMinus i f) z) / 2) +
          GMid c.LG c.UG c.VG ((1 + T ρ (secPlus i f) z) / 2)) +
        pairDIII c ((1 - ρ) / 2) ((1 + T ρ (secMinus i f) z) / 2) ((1 + T ρ (secPlus i f) z) / 2) := by
    funext z
    have hp := T_parent_probs ρ i f z
    dsimp only at hp
    rw [Compression.T_update_true, Compression.T_update_false] at hp
    rw [hp.1, hp.2]
    unfold pairDIII
    ring
  rw [h1, h2, E_add, E_smul, E_add]
  ring

open Classical in
private lemma isActive_of_mem_activeSet {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f) :
    IsActive f i :=
  (Finset.mem_filter.mp hi).2

private lemma p0_lt_p1_of_active {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {f : (ι → Bool) → ℝ}
    (hB : IsBoolean f) (hmono : Monotone f) {i : ι} (hact : IsActive f i) (z : ι → Bool) :
    0 ≤ (1 + T ρ (secMinus i f) z) / 2 ∧
      (1 + T ρ (secMinus i f) z) / 2 < (1 + T ρ (secPlus i f) z) / 2 ∧
      (1 + T ρ (secPlus i f) z) / 2 ≤ 1 := by
  have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  have hbm : IsBounded (secMinus i f) := fun x => by
    rcases isBoolean_secMinus i hB x with h | h <;> simp [h]
  have hbp : IsBounded (secPlus i f) := fun x => by
    rcases isBoolean_secPlus i hB x with h | h <;> simp [h]
  have hTm := abs_le.mp (abs_T_le_one hρabs hbm z)
  have hTp := abs_le.mp (abs_T_le_one hρabs hbp z)
  obtain ⟨w₀, hw₀⟩ := hact
  have hw₀_lt : secMinus i f w₀ < secPlus i f w₀ :=
    lt_of_le_of_ne (secMinus_le_secPlus i hmono w₀) hw₀.symm
  have hdiff_pos : 0 < T ρ (secPlus i f) z - T ρ (secMinus i f) z := by
    unfold T
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_pos' (fun w _ => ?_) ⟨w₀, Finset.mem_univ w₀, ?_⟩
    · rw [← mul_sub]
      refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (sub_nonneg.mpr (secMinus_le_secPlus i hmono w))
      unfold kfac; split_ifs <;> linarith
    · rw [← mul_sub]
      refine mul_pos (Finset.prod_pos fun j _ => ?_) (sub_pos.mpr hw₀_lt)
      unfold kfac; split_ifs <;> linarith
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma E_mul_E_gt_of_ptwise {c0 : ℝ} (hc0 : 0 < c0) {D U W : (ι → Bool) → ℝ}
    (hD : ∀ z, 0 < D z) (hU : ∀ z, 0 < U z) (hpt : ∀ z, c0 * (W z) ^ 2 < D z * U z) :
    c0 * (E W) ^ 2 < E D * E U := by
  have z0 : ι → Bool := fun _ => false
  have hED : 0 < E D := E_pos_of_ptwise hD
  have hEU : 0 < E U := E_pos_of_ptwise hU
  set A := E D
  set B := E U
  set K := 2 * Real.sqrt (A * B * c0)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hK2 : K ^ 2 = 4 * A * B * c0 := by
    dsimp [K]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpt_abs : ∀ z, K * |W z| < B * D z + A * U z := by
    intro z
    have hDz := hD z
    have hUz := hU z
    have hRHS_pos : 0 < B * D z + A * U z := by positivity
    have hsq : (K * |W z|) ^ 2 < (B * D z + A * U z) ^ 2 := by
      rw [mul_pow, sq_abs, hK2]
      have h1 : 4 * A * B * (c0 * W z ^ 2) < 4 * A * B * (D z * U z) :=
        mul_lt_mul_of_pos_left (hpt z) (by positivity)
      have h2 : 0 ≤ (B * D z - A * U z) ^ 2 := sq_nonneg _
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hRHS_pos.le hsq
  have hpos : K * E W < 2 * A * B := by
    have h := E_lt_of_le_of_lt (f := fun z => K * W z) (g := fun z => B * D z + A * U z)
      (fun z => (mul_le_mul_of_nonneg_left (le_abs_self (W z)) hK0).trans (hpt_abs z).le)
      z0 ((mul_le_mul_of_nonneg_left (le_abs_self (W z0)) hK0).trans_lt (hpt_abs z0))
    rw [E_smul, E_add, E_smul, E_smul] at h
    dsimp [A, B] at h ⊢
    linarith
  have hneg : K * (-E W) < 2 * A * B := by
    have h := E_lt_of_le_of_lt (f := fun z => K * (-W z)) (g := fun z => B * D z + A * U z)
      (fun z => (mul_le_mul_of_nonneg_left (neg_le_abs (W z)) hK0).trans (hpt_abs z).le)
      z0 ((mul_le_mul_of_nonneg_left (neg_le_abs (W z0)) hK0).trans_lt (hpt_abs z0))
    have hEneg : E (fun z => K * (-W z)) = K * (-E W) := by
      have e : (fun z => K * (-W z)) = fun z => (-K) * W z := by funext z; ring
      rw [e, E_smul]; ring
    rw [hEneg, E_add, E_smul, E_smul] at h
    dsimp [A, B] at h ⊢
    linarith
  have habs : K * |E W| < 2 * A * B := by
    rcases le_or_gt 0 (E W) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact hneg
  have hsq : (K * |E W|) ^ 2 < (2 * A * B) ^ 2 :=
    pow_lt_pow_left₀ habs (by positivity) (by norm_num)
  rw [mul_pow, sq_abs, hK2] at hsq
  nlinarith [mul_pos hED hEU]

private lemma sqrt_sq_add_sq_sub_le {Q0 Q1 w0 w1 : ℝ} (hQ0 : 0 ≤ Q0) (hQ : Q0 ≤ Q1) :
    Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Real.sqrt (Q1 ^ 2 + w1 ^ 2) ≤ |w1 - w0| := by
  have h1 : Real.sqrt (Q0 ^ 2 + w1 ^ 2) ≤ Real.sqrt (Q1 ^ 2 + w1 ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have h2 : Real.sqrt (Q0 ^ 2 + w0 ^ 2) ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0|)]
    apply Real.sqrt_le_sqrt
    have h3 : |w1| ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg w1), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Q0])
    have h4 : |w1| * |w1 - w0| ≤ Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h5 : w1 * (w0 - w1) ≤ |w1| * |w1 - w0| := by
      calc w1 * (w0 - w1) ≤ |w1 * (w0 - w1)| := le_abs_self _
        _ = |w1| * |w1 - w0| := by rw [abs_mul, abs_sub_comm]
    have h6 : (Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0|) ^ 2 =
        Q0 ^ 2 + w1 ^ 2 + (w1 - w0) ^ 2 + 2 * (Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0|) := by
      calc (Real.sqrt (Q0 ^ 2 + w1 ^ 2) + |w1 - w0|) ^ 2
          = Real.sqrt (Q0 ^ 2 + w1 ^ 2) ^ 2 + |w1 - w0| ^ 2 +
              2 * (Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0|) := by ring
        _ = Q0 ^ 2 + w1 ^ 2 + (w1 - w0) ^ 2 + 2 * (Real.sqrt (Q0 ^ 2 + w1 ^ 2) * |w1 - w0|) := by
              rw [Real.sq_sqrt (by positivity), sq_abs]
    nlinarith
  linarith

/-- Step 1: `R_x(y, t) < E[GMid((1 + T_ρ f)/2)] / ψ(ρ)` via Cauchy–Schwarz and (S1)+(S6). -/
theorem E_G_gt_RxIII {c : CellIII} (hs : CellSaneIII c) (hs1 : PairInequalityIII c)
    (hs6 : LinkageCellIII c) {ρ : ℝ} (hρ : InCellIII c ρ) {f : (ι → Bool) → ℝ}
    (hB : IsBoolean f) (hmono : Monotone f) {i : ι} (hi : i ∈ activeSet f) :
    let y := E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ (secPlus i f) z) / 2)) / psi ρ
    let t := E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ (secMinus i f) z) / 2)) / psi ρ
    RxIII c ρ (fc f {i}) y t < E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ f z) / 2)) / psi ρ := by
  have hact : IsActive f i := isActive_of_mem_activeSet hi
  clear hi
  intro y t
  rcases hs with ⟨_, _, _, _, _, hLG, hg0_eq, hal0, hal1, hLam, hmu, hd0, _, hd1, hlam⟩
  have hρ0 := hρ.1
  have hρ1 := hρ.2.1
  obtain ⟨hδ0, hδ1⟩ := hs6 ρ hρ
  set δ := (1 - ρ) / 2
  set p0 : (ι → Bool) → ℝ := fun z => (1 + T ρ (secMinus i f) z) / 2
  set p1 : (ι → Bool) → ℝ := fun z => (1 + T ρ (secPlus i f) z) / 2
  set Dz : (ι → Bool) → ℝ := fun z => pairDIII c δ (p0 z) (p1 z)
  set Uz : (ι → Bool) → ℝ := fun z => pairSIII c (p0 z) (p1 z) + c.Lam * Dz z
  set Wz : (ι → Bool) → ℝ := fun z => pairWIII c (p0 z) (p1 z)
  have hpsi : 0 < psi ρ := psi_pos (by rw [abs_of_pos hρ0]; exact hρ1)
  have hδ_pos : 0 < 4 * δ * (1 - δ) * c.mu := by
    have h1 : 0 < δ := by dsimp [δ]; linarith
    have h2 : 0 < 1 - δ := by dsimp [δ]; linarith
    positivity
  have hpt : ∀ z, 0 < Dz z ∧ 0 < Uz z ∧ 4 * δ * (1 - δ) * c.mu * (Wz z) ^ 2 < Dz z * Uz z := by
    intro z
    obtain ⟨hp0, hp01, hp1⟩ := p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z
    obtain ⟨hD_pos, hDS⟩ := hs1 δ (p0 z) (p1 z) hδ0 hδ1 hp0 hp01 hp1
    have hGp0 : 0 ≤ GMid c.LG c.UG c.VG (p0 z) := GMid_nonneg hlam hp0 (hp01.le.trans hp1)
    have hGp1 : 0 ≤ GMid c.LG c.UG c.VG (p1 z) := GMid_nonneg hlam (hp0.trans hp01.le) hp1
    have hS_nonneg : 0 ≤ pairSIII c (p0 z) (p1 z) := by
      unfold pairSIII
      have : 0 ≤ 1 - c.alpha := by linarith
      positivity
    refine ⟨hD_pos, by dsimp [Uz]; positivity, hDS⟩
  have hcs := E_mul_E_gt_of_ptwise hδ_pos (fun z => (hpt z).1) (fun z => (hpt z).2.1)
    (fun z => (hpt z).2.2)
  set r := Spec.D ρ
  set cρ := psi ρ
  set k := (r - 1) / c.LG
  set mup := c.mu * (r + 1) ^ 2
  set e := E Dz / cρ
  set Q := c.alpha * y + (1 - c.alpha) * t
  set v := fc f {i} - (k / 2) * (y - t)
  have hcρ_eq : cρ = r - 1 := rfl
  have he_mul : cρ * e = E Dz := mul_div_cancel₀ _ hpsi.ne'
  have hy_mul : cρ * y = E (fun z => GMid c.LG c.UG c.VG (p1 z)) := mul_div_cancel₀ _ hpsi.ne'
  have ht_mul : cρ * t = E (fun z => GMid c.LG c.UG c.VG (p0 z)) := mul_div_cancel₀ _ hpsi.ne'
  have hEU : E Uz = cρ * (Q + c.Lam * e) := by
    have e1 : Uz = fun z => c.alpha * GMid c.LG c.UG c.VG (p1 z) +
        (1 - c.alpha) * GMid c.LG c.UG c.VG (p0 z) + c.Lam * Dz z := by
      funext z; dsimp [Uz, pairSIII]
    rw [e1, E_add, E_add, E_smul, E_smul, E_smul, ← hy_mul, ← ht_mul, ← he_mul]
    dsimp [Q]; ring
  have hEp10 : E (fun z => p1 z - p0 z) = fc f {i} := by
    have e1 : (fun z => p1 z - p0 z) =
        fun z => (1 / 2 : ℝ) * T ρ (secPlus i f) z + (-1 / 2 : ℝ) * T ρ (secMinus i f) z := by
      funext z; dsimp [p1, p0]; ring
    obtain ⟨hEm, hEp⟩ := E_secMinus_and_secPlus i f
    rw [e1, E_add, E_smul, E_smul, E_T, E_T, hEp, hEm]
    ring
  have hEW : E Wz = v := by
    have e1 : Wz = fun z => (p1 z - p0 z) + (-(1 / c.g0)) * GMid c.LG c.UG c.VG (p1 z) +
        (1 / c.g0) * GMid c.LG c.UG c.VG (p0 z) := by
      funext z; dsimp [Wz, pairWIII]; ring
    rw [e1, E_add, E_add, E_smul, E_smul, hEp10, ← hy_mul, ← ht_mul]
    dsimp [v, k]
    rw [hg0_eq, ← hcρ_eq]
    field_simp [hLG.ne']
    ring
  have hs2_eq : 4 * δ * (1 - δ) * c.mu = cρ ^ 2 * mup := by
    have h1 : 4 * δ * (1 - δ) = 1 - ρ ^ 2 := four_delta_mul_one_sub ρ
    have h2 : (r ^ 2 - 1) ^ 2 = 1 - ρ ^ 2 := by
      dsimp [r]
      rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith)]
    rw [h1, ← h2]
    dsimp [mup, cρ, psi, r]
    ring
  rw [hs2_eq, hEW, ← he_mul, hEU] at hcs
  have heQ : mup * v ^ 2 < e * (Q + c.Lam * e) := by
    have : cρ ^ 2 * (mup * v ^ 2) < cρ ^ 2 * (e * (Q + c.Lam * e)) := by
      linear_combination hcs
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hQ_nonneg : 0 ≤ Q := by
    have hy0 : 0 ≤ y := div_nonneg (by
      rw [← E_const (ι := ι) 0]
      exact E_mono fun z => GMid_nonneg hlam ((p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).1.trans
        (p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).2.1.le) (p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).2.2) hpsi.le
    have ht0 : 0 ≤ t := div_nonneg (by
      rw [← E_const (ι := ι) 0]
      exact E_mono fun z => GMid_nonneg hlam (p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).1
        ((p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).2.1.le.trans (p0_lt_p1_of_active hρ0 hρ1 hB hmono hact z).2.2)) hpsi.le
    dsimp [Q]
    have : 0 ≤ 1 - c.alpha := by linarith
    positivity
  have he_pos : 0 < e := div_pos (E_pos_of_ptwise (fun z => (hpt z).1)) hpsi
  have hsqrt_lt : Real.sqrt (Q ^ 2 + 4 * c.Lam * mup * v ^ 2) < Q + 2 * c.Lam * e := by
    rw [Real.sqrt_lt' (by positivity)]
    have : 4 * c.Lam * (mup * v ^ 2) < 4 * c.Lam * (e * (Q + c.Lam * e)) :=
      mul_lt_mul_of_pos_left heQ (by positivity)
    linear_combination this
  have hroot_lt : (Real.sqrt (Q ^ 2 + 4 * c.Lam * mup * v ^ 2) - Q) / (2 * c.Lam) < e := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hparent := E_GMid_parent_eq c ρ i f
  have hparent_div : E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ f z) / 2)) / cρ = (y + t) / 2 + e := by
    rw [hparent, ← hy_mul, ← ht_mul, ← he_mul]
    field_simp [hpsi.ne']
    ring
  rw [hparent_div]
  unfold RxIII
  change (y + t) / 2 + (Real.sqrt (Q ^ 2 + 4 * c.Lam * mup * v ^ 2) - Q) / (2 * c.Lam) <
    (y + t) / 2 + e
  linarith [hroot_lt]

/-- Step 2: `RxIII` is nondecreasing in `(y, t) ∈ [0, ∞)²` under (S5). -/
theorem Rx_monoIII {c : CellIII} (hs : CellSaneIII c) (hs5 : RootMonoIII c) {ρ : ℝ}
    (hρ : InCellIII c ρ) (x : ℝ) {y0 y1 t0 t1 : ℝ}
    (hy0 : 0 ≤ y0) (hy : y0 ≤ y1) (ht0 : 0 ≤ t0) (ht : t0 ≤ t1) :
    RxIII c ρ x y0 t0 ≤ RxIII c ρ x y1 t1 := by
  rcases hs with ⟨hrhoLo0, hrhoLoHi, hrhoHi1, _, _, hLG, _, hal0, hal1, hLam, hmu, _⟩
  rcases hρ with ⟨hρ0, hρ1, hρlo, _, _, _⟩
  have hpsi : 0 < psi ρ := psi_pos (by rw [abs_of_pos hρ0]; exact hρ1)
  have hr1_lt : 1 < Spec.D ρ := by unfold psi at hpsi; linarith
  set r := Spec.D ρ
  set s := r ^ 2 - 1
  have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
  have hD_le : r ≤ Spec.D c.rhoLo := by
    apply D_antitoneOn
    · exact ⟨hrhoLo0.le, (hrhoLoHi.trans hrhoHi1).le⟩
    · exact ⟨hρ0.le, hρ1.le⟩
    · exact hρlo
  have hs1 : s ≤ (Spec.D c.rhoLo) ^ 2 - 1 := by
    dsimp [s]; nlinarith [D_nonneg ρ, D_nonneg c.rhoLo]
  have hroot := hs5 s hs0 hs1
  set k := (r - 1) / c.LG
  set mup := c.mu * (r + 1) ^ 2
  set Q0 := c.alpha * y0 + (1 - c.alpha) * t0
  set Q1 := c.alpha * y1 + (1 - c.alpha) * t1
  set v0 := x - (k / 2) * (y0 - t0)
  set v1 := x - (k / 2) * (y1 - t1)
  set γ := 2 * Real.sqrt (c.Lam * mup)
  set w0 := γ * v0
  set w1 := γ * v1
  have hQ0 : 0 ≤ Q0 := by
    dsimp [Q0]; have : 0 ≤ 1 - c.alpha := by linarith
    positivity
  have hQ01 : Q0 ≤ Q1 := by dsimp [Q0, Q1]; nlinarith
  have hw0_sq : 4 * c.Lam * mup * v0 ^ 2 = w0 ^ 2 := by
    dsimp [w0, γ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hw1_sq : 4 * c.Lam * mup * v1 ^ 2 = w1 ^ 2 := by
    dsimp [w1, γ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hlip := sqrt_sq_add_sq_sub_le (w0 := w0) (w1 := w1) hQ0 hQ01
  set dy := y1 - y0
  set dt := t1 - t0
  have hdy : 0 ≤ dy := sub_nonneg.mpr hy
  have hdt : 0 ≤ dt := sub_nonneg.mpr ht
  have hk_nonneg : 0 ≤ k := by dsimp [k]; exact div_nonneg (by linarith) hLG.le
  have hγ_nonneg : 0 ≤ γ := by dsimp [γ]; positivity
  have hw_diff : |w1 - w0| ≤ γ * (k / 2) * (dy + dt) := by
    have e : w1 - w0 = -(γ * (k / 2)) * (dy - dt) := by dsimp [w1, w0, v1, v0, dy, dt]; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hγk : (γ * (k / 2)) / (2 * c.Lam) =
      (1 / 2) * ((s / c.LG) * Real.sqrt (c.mu / c.Lam)) := by
    dsimp [γ, k, mup, s]
    have hr1 : 0 ≤ r + 1 := by linarith
    have hsqrt_split : Real.sqrt (c.Lam * (c.mu * (r + 1) ^ 2)) =
        (r + 1) * c.Lam * Real.sqrt (c.mu / c.Lam) := by
      have e : c.Lam * (c.mu * (r + 1) ^ 2) =
          ((r + 1) * c.Lam) ^ 2 * (c.mu / c.Lam) := by
        field_simp [hLam.ne']
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt_split]
    field_simp [hLG.ne', hLam.ne']
    ring
  have hQ_diff : Q1 - Q0 ≤ max c.alpha (1 - c.alpha) * (dy + dt) := by
    have e : Q1 - Q0 = c.alpha * dy + (1 - c.alpha) * dt := by dsimp [Q1, Q0, dy, dt]; ring
    rw [e, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hdy)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hdt)
  have hdiv1 : (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Real.sqrt (Q1 ^ 2 + w1 ^ 2)) / (2 * c.Lam) ≤
      (1 / 2) * ((s / c.LG) * Real.sqrt (c.mu / c.Lam)) * (dy + dt) := by
    calc (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Real.sqrt (Q1 ^ 2 + w1 ^ 2)) / (2 * c.Lam)
        ≤ (γ * (k / 2) * (dy + dt)) / (2 * c.Lam) :=
          div_le_div_of_nonneg_right (hlip.trans hw_diff) (by positivity)
      _ = ((γ * (k / 2)) / (2 * c.Lam)) * (dy + dt) := by ring
      _ = (1 / 2) * ((s / c.LG) * Real.sqrt (c.mu / c.Lam)) * (dy + dt) := by rw [hγk]
  have hdiv2 : (Q1 - Q0) / (2 * c.Lam) ≤
      (1 / 2) * (max c.alpha (1 - c.alpha) / c.Lam) * (dy + dt) := by
    calc (Q1 - Q0) / (2 * c.Lam)
        ≤ (max c.alpha (1 - c.alpha) * (dy + dt)) / (2 * c.Lam) :=
          div_le_div_of_nonneg_right hQ_diff (by positivity)
      _ = (1 / 2) * (max c.alpha (1 - c.alpha) / c.Lam) * (dy + dt) := by ring
  have hpos_prod : 0 ≤ (1 / 2) * (1 - max c.alpha (1 - c.alpha) / c.Lam -
      (s / c.LG) * Real.sqrt (c.mu / c.Lam)) * (dy + dt) :=
    mul_nonneg (mul_nonneg (by norm_num) hroot.le) (add_nonneg hdy hdt)
  have hcomb : (y0 + t0) / 2 + (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Q0) / (2 * c.Lam) ≤
      (y1 + t1) / 2 + (Real.sqrt (Q1 ^ 2 + w1 ^ 2) - Q1) / (2 * c.Lam) := by
    have hyt : (y1 + t1) / 2 - (y0 + t0) / 2 = (1 / 2) * (dy + dt) := by dsimp [dy, dt]; ring
    linear_combination hdiv1 + hdiv2 + hpos_prod - hyt
  have hRx0 : RxIII c ρ x y0 t0 =
      (y0 + t0) / 2 + (Real.sqrt (Q0 ^ 2 + w0 ^ 2) - Q0) / (2 * c.Lam) := by
    unfold RxIII; dsimp [Q0, v0, k, mup, r]; rw [hw0_sq]
  have hRx1 : RxIII c ρ x y1 t1 =
      (y1 + t1) / 2 + (Real.sqrt (Q1 ^ 2 + w1 ^ 2) - Q1) / (2 * c.Lam) := by
    unfold RxIII; dsimp [Q1, v1, k, mup, r]; rw [hw1_sq]
  rw [hRx0, hRx1]
  exact hcomb

/-- Step 3: `B̂(m) ≤ R_x(B̂(m + x), B̂(m - x))` on `Ω` under (S2)+(S3). -/
theorem Bhat_le_RxIII {c : CellIII} (hs : CellSaneIII c) (_hs2 : ProfilePosIII c)
    (hs3 : ClosureIII c) {ρ : ℝ} (hρ : InCellIII c ρ) {m x : ℝ} (hΩ : InOmega m x) :
    BhatIII c m ≤ RxIII c ρ x (BhatIII c (m + x)) (BhatIII c (m - x)) := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, hLam, hmu, _⟩
  rcases hρ with ⟨_, _, _, _, hDr0, hDr1⟩
  set r := Spec.D ρ
  set k := (r - 1) / c.LG
  set mup := c.mu * (r + 1) ^ 2
  set y := BhatIII c (m + x)
  set t := BhatIII c (m - x)
  set Q := c.alpha * y + (1 - c.alpha) * t
  set v := x - (k / 2) * (y - t)
  set u := x ^ 2 * AcIII c m x
  have havg : (y + t) / 2 = BhatIII c m - u := Bhat_avgIII c m x
  have hdiff : y - t = 2 * x * CcIII c m x := Bhat_diffIII c m x
  have hQ_eq : Q = BhatIII c m - u + (2 * c.alpha - 1) * x * CcIII c m x := Bhat_weightedIII c m x
  have hv_eq : v = x * (1 - k * CcIII c m x) := by
    dsimp [v]; rw [hdiff]; ring
  have hclos := hs3 r m x hDr0 hDr1 hΩ
  have hquad : (Q + 2 * c.Lam * u) ^ 2 ≤ Q ^ 2 + 4 * c.Lam * mup * v ^ 2 := by
    have h1 : x ^ 2 * closureLHSIII c m x ≤ x ^ 2 * closureRHSIII c r m x :=
      mul_le_mul_of_nonneg_left hclos (sq_nonneg x)
    have eL : (Q + 2 * c.Lam * u) ^ 2 - Q ^ 2 = 4 * c.Lam * (x ^ 2 * closureLHSIII c m x) := by
      rw [hQ_eq]; dsimp [u, closureLHSIII]; ring
    have eR : 4 * c.Lam * mup * v ^ 2 = 4 * c.Lam * (x ^ 2 * closureRHSIII c r m x) := by
      rw [hv_eq]; dsimp [mup, k, closureRHSIII]; ring
    nlinarith
  have hle_sqrt : Q + 2 * c.Lam * u ≤ Real.sqrt (Q ^ 2 + 4 * c.Lam * mup * v ^ 2) := by
    rcases le_or_gt (Q + 2 * c.Lam * u) 0 with hnp | hpos
    · exact hnp.trans (Real.sqrt_nonneg _)
    · rw [Real.le_sqrt hpos.le (by positivity)]
      exact hquad
  have hu_le : u ≤ (Real.sqrt (Q ^ 2 + 4 * c.Lam * mup * v ^ 2) - Q) / (2 * c.Lam) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold RxIII
  change BhatIII c m ≤ (y + t) / 2 + (Real.sqrt (Q ^ 2 + 4 * c.Lam * mup * v ^ 2) - Q) / (2 * c.Lam)
  linarith

private lemma abs_E_le_one_of_isBoolean {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : |E f| ≤ 1 := by
  have hbd : IsBounded f := fun x => by rcases hB x with h | h <;> simp [h]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [← E_const (ι := ι) (-1)]
    exact E_mono fun x => (abs_le.mp (hbd x)).1
  · rw [← E_const (ι := ι) 1]
    exact E_mono fun x => (abs_le.mp (hbd x)).2

/-- Main dimension induction (`prop96III`): for any `c` satisfying `CellCondsIII c`, `ρ` in `c`,
    and monotone Boolean `f : (ι → Bool) → ℝ`:
    `ψ(ρ) * B̂(E f) ≤ E[GMid((1 + T_ρ f)/2)]`, with strict inequality unless `f` is constant or a dictator. -/
theorem prop96III {c : CellIII} (hc : CellCondsIII.{u} c) {ρ : ℝ} (hρ : InCellIII c ρ)
    {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) :
    psi ρ * BhatIII c (E f) ≤ E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) ∧
      (¬ IsConst f → ¬ IsDictator f →
        psi ρ * BhatIII c (E f) < E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2))) := by
  have hpsi : 0 < psi ρ := by
    apply psi_pos
    rw [abs_of_pos hρ.1]
    exact hρ.2.1
  suffices H : ∀ n : ℕ, ∀ g : (ι → Bool) → ℝ, (activeSet g).card = n → IsBoolean g → Monotone g →
      psi ρ * BhatIII c (E g) ≤ E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ g x) / 2)) ∧
        (¬ IsConst g → ¬ IsDictator g →
          psi ρ * BhatIII c (E g) < E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ g x) / 2))) from
    H (activeSet f).card f rfl hB hmono
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro g hcard hgB hgmono
  by_cases h3 : n ≤ 3
  · rw [← hcard] at h3
    exact hc.s4 g ρ hρ hgB hgmono h3
  · have h4 : 4 ≤ n := Nat.lt_of_not_ge h3
    rw [← hcard] at h4
    obtain ⟨i, hi, hx0, hxb, hEm, hEp⟩ := exists_active_coord_le_bcap hgB hgmono h4
    obtain ⟨hcard_m, hcard_p⟩ := card_activeSet_sec_lt hi
    rw [hcard] at hcard_m hcard_p
    have ihm := (ih (activeSet (secMinus i g)).card hcard_m (secMinus i g) rfl
      (isBoolean_secMinus i hgB) (monotone_secMinus i hgmono)).1
    have ihp := (ih (activeSet (secPlus i g)).card hcard_p (secPlus i g) rfl
      (isBoolean_secPlus i hgB) (monotone_secPlus i hgmono)).1
    rw [hEm] at ihm
    rw [hEp] at ihp
    have hm_abs : |E g| ≤ 1 := abs_E_le_one_of_isBoolean hgB
    obtain ⟨hΩ, hmp_abs, hmm_abs⟩ := inOmega_of_le_bcap hm_abs hx0.le hxb
    obtain ⟨hmp_lo, hmp_hi⟩ := abs_le.mp hmp_abs
    obtain ⟨hmm_lo, hmm_hi⟩ := abs_le.mp hmm_abs
    have hBp0 : 0 ≤ BhatIII c (E g + fc g {i}) := BhatIII_nonneg hc.s2 hmp_lo hmp_hi
    have hBm0 : 0 ≤ BhatIII c (E g - fc g {i}) := BhatIII_nonneg hc.s2 hmm_lo hmm_hi
    set y := E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ (secPlus i g) z) / 2)) / psi ρ
    set t := E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ (secMinus i g) z) / 2)) / psi ρ
    have hy : BhatIII c (E g + fc g {i}) ≤ y := (le_div_iff₀' hpsi).mpr ihp
    have ht : BhatIII c (E g - fc g {i}) ≤ t := (le_div_iff₀' hpsi).mpr ihm
    have hstep1 := E_G_gt_RxIII hc.sane hc.s1 hc.s6 hρ hgB hgmono hi
    have hstep2 := Rx_monoIII hc.sane hc.s5 hρ (fc g {i}) hBp0 hy hBm0 ht
    have hstep3 := Bhat_le_RxIII hc.sane hc.s2 hc.s3 hρ hΩ
    have hlt_div : BhatIII c (E g) < E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ g z) / 2)) / psi ρ :=
      (hstep3.trans hstep2).trans_lt hstep1
    have hlt : psi ρ * BhatIII c (E g) < E (fun z => GMid c.LG c.UG c.VG ((1 + T ρ g z) / 2)) :=
      (lt_div_iff₀' hpsi).mp hlt_div
    exact ⟨hlt.le, fun _ _ => hlt⟩

end Induction

/-! ### 6. Even Profile `QPolyIII`, `predConj39`, Antipodal Duality `g*`, and `Conj39At` Bridge -/

/-- Coefficients `[1 - c₂, c₂ - c₄, ..., c₁₂ - c₁₄, c₁₄]` matching `buildQCoefs (evenCoefs cell.coefs)`. -/
noncomputable def qcoefIII (c : CellIII) (k : Fin 8) : ℝ :=
  match k.val with
  | 0 => 1 - c.coefs ⟨1, by omega⟩
  | 1 => c.coefs ⟨1, by omega⟩ - c.coefs ⟨3, by omega⟩
  | 2 => c.coefs ⟨3, by omega⟩ - c.coefs ⟨5, by omega⟩
  | 3 => c.coefs ⟨5, by omega⟩ - c.coefs ⟨7, by omega⟩
  | 4 => c.coefs ⟨7, by omega⟩ - c.coefs ⟨9, by omega⟩
  | 5 => c.coefs ⟨9, by omega⟩ - c.coefs ⟨11, by omega⟩
  | 6 => c.coefs ⟨11, by omega⟩ - c.coefs ⟨13, by omega⟩
  | _ => c.coefs ⟨13, by omega⟩

/-- Polynomial `Q(u) = ∑_{k=0}^7 q_k u^k` such that `1 - (B̂(m) + B̂(-m))/2 = m² Q(m²)`. -/
noncomputable def QPolyIII (c : CellIII) (u : ℝ) : ℝ :=
  ∑ k : Fin 8, qcoefIII c k * u ^ k.val

theorem BhatIII_even_eq_QPolyIII (c : CellIII) (m : ℝ) :
    (BhatIII c m + BhatIII c (-m)) / 2 = 1 - m ^ 2 * QPolyIII c (m ^ 2) := by
  unfold BhatIII PhatIII QPolyIII
  simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num [qcoefIII]
  ring

/-- Arbitrary-mean `predConj39` condition over `ℝ`:
    `1 - ψ(ρ) * Q(1 - w²) * (1 + w) * (√2 + √(1 + w)) > 0` for all `ρ ∈ [rhoLo, rhoHi]` and `w ∈ [0, 1]`. -/
def Conj39BridgeIII (c : CellIII) : Prop :=
  ∀ (ρ w : ℝ), c.rhoLo ≤ ρ → ρ ≤ c.rhoHi → 0 ≤ w → w ≤ 1 →
    0 < 1 - psi ρ * QPolyIII c (1 - w ^ 2) * (1 + w) * (Real.sqrt 2 + Real.sqrt (1 + w))

/-- Algebraic reduction from `Conj39BridgeIII` to the arbitrary-mean even-profile lower bound:
    `ψ(ρ) * ((B̂(m) + B̂(-m))/2) ≥ ψ(ρ) - ((√2 - 1) - ψ(m))` for `|m| ≤ 1`,
    with strict inequality whenever `m ≠ 0`. -/
theorem even_bhat_bound_of_bridge {c : CellIII} (hb : Conj39BridgeIII c)
    {ρ m : ℝ} (hρ0 : c.rhoLo ≤ ρ) (hρ1 : ρ ≤ c.rhoHi) (hm : |m| ≤ 1) :
    psi ρ - (Real.sqrt 2 - 1 - psi m) ≤ psi ρ * ((BhatIII c m + BhatIII c (-m)) / 2) ∧
      (m ≠ 0 → psi ρ - (Real.sqrt 2 - 1 - psi m) < psi ρ * ((BhatIII c m + BhatIII c (-m)) / 2)) := by
  have hm2 : m ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg m]
  set w : ℝ := Real.sqrt (1 - m ^ 2)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w ≤ 1 := by
    calc w = Real.sqrt (1 - m ^ 2) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
      _ = 1 := Real.sqrt_one
  have hw2 : w ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by linarith)
  have hm2_eq : m ^ 2 = 1 - w ^ 2 := by linarith
  have hpsi_m : Real.sqrt 2 - 1 - psi m = (1 - w) / (Real.sqrt 2 + Real.sqrt (1 + w)) := by
    have hden_pos : 0 < Real.sqrt 2 + Real.sqrt (1 + w) := by positivity
    have hpsi_eq : psi m = Real.sqrt (1 + w) - 1 := by
      unfold psi Spec.D; dsimp [w]
    rw [hpsi_eq, eq_div_iff hden_pos.ne']
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs1w : Real.sqrt (1 + w) ^ 2 = 1 + w := Real.sq_sqrt (by linarith)
    nlinarith [hs2, hs1w]
  have hBeven : 1 - (BhatIII c m + BhatIII c (-m)) / 2 = (1 - w ^ 2) * QPolyIII c (1 - w ^ 2) := by
    rw [BhatIII_even_eq_QPolyIII, ← hm2_eq]; ring
  have hgap : psi ρ * ((BhatIII c m + BhatIII c (-m)) / 2) - (psi ρ - (Real.sqrt 2 - 1 - psi m)) =
      (1 - w) / (Real.sqrt 2 + Real.sqrt (1 + w)) *
        (1 - psi ρ * QPolyIII c (1 - w ^ 2) * (1 + w) * (Real.sqrt 2 + Real.sqrt (1 + w))) := by
    have h1 : psi ρ * ((BhatIII c m + BhatIII c (-m)) / 2) - psi ρ =
        -psi ρ * (1 - (BhatIII c m + BhatIII c (-m)) / 2) := by ring
    have hden_pos : 0 < Real.sqrt 2 + Real.sqrt (1 + w) := by positivity
    rw [show psi ρ * ((BhatIII c m + BhatIII c (-m)) / 2) - (psi ρ - (Real.sqrt 2 - 1 - psi m)) =
        (Real.sqrt 2 - 1 - psi m) - psi ρ * (1 - (BhatIII c m + BhatIII c (-m)) / 2) by ring]
    rw [hpsi_m, hBeven]
    field_simp [hden_pos.ne']
    ring
  have hbr := hb ρ w hρ0 hρ1 hw0 hw1
  have hden_pos : 0 < Real.sqrt 2 + Real.sqrt (1 + w) := by positivity
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (1 - w) / (Real.sqrt 2 + Real.sqrt (1 + w)) *
        (1 - psi ρ * QPolyIII c (1 - w ^ 2) * (1 + w) * (Real.sqrt 2 + Real.sqrt (1 + w))) :=
      mul_nonneg (div_nonneg (by linarith) hden_pos.le) hbr.le
    linarith
  · intro hm_ne
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_ne
    have hw_lt : w < 1 := by
      calc w = Real.sqrt (1 - m ^ 2) := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        _ = 1 := Real.sqrt_one
    have hpos : 0 < (1 - w) / (Real.sqrt 2 + Real.sqrt (1 + w)) *
        (1 - psi ρ * QPolyIII c (1 - w ^ 2) * (1 + w) * (Real.sqrt 2 + Real.sqrt (1 + w))) :=
      mul_pos (div_pos (by linarith) hden_pos) hbr
    linarith

/-- Antipodal dual `f*(x) = -f(!x)` for `{-1, 1}`-valued functions. -/
private def antipodalDual {ι : Type*} (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  -f (fun i => !x i)

private lemma isBoolean_antipodalDual {ι : Type*} {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    IsBoolean (antipodalDual f) := by
  intro x
  rcases hB (fun i => !x i) with h | h <;> simp [antipodalDual, h]

private lemma monotone_antipodalDual {ι : Type*} {f : (ι → Bool) → ℝ} (hmono : Monotone f) :
    Monotone (antipodalDual f) := by
  intro x y hxy
  unfold antipodalDual
  have hflip : (fun i => !y i) ≤ (fun i => !x i) := by
    intro i
    have hxi := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all
  linarith [hmono hflip]

private lemma E_antipodalDual {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    E (antipodalDual f) = -E f := by
  have he : antipodalDual f = fun x => (-1 : ℝ) * f (fun i => !x i) := by
    funext x; unfold antipodalDual; ring
  rw [he, E_smul, E_comp_not]
  ring

private lemma T_antipodalDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (antipodalDual f) x = -T ρ f (fun i => !x i) := by
  have hm : ∀ y : ι → Bool, reflectMask (fun _ : ι => true) y = fun i => !y i := by
    intro y; funext i; simp [reflectMask]
  have h1 := T_comp_reflectMask ρ (fun _ : ι => true) f x
  have h2 : antipodalDual f = fun y => (-1 : ℝ) * f (reflectMask (fun _ : ι => true) y) := by
    funext y; unfold antipodalDual; rw [hm y]; ring
  rw [h2, T_smul, h1, hm x]
  ring

private lemma not_isConst_antipodalDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hnc : ¬ IsConst f) :
    ¬ IsConst (antipodalDual f) := by
  intro hc
  apply hnc
  intro x y
  have h := hc (fun i => !x i) (fun i => !y i)
  unfold antipodalDual at h
  simp only [Bool.not_not] at h
  linarith

private lemma not_isDictator_antipodalDual {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} (hnd : ¬ IsDictator f) :
    ¬ IsDictator (antipodalDual f) := by
  rintro ⟨i, hi | hi⟩
  · apply hnd
    refine ⟨i, Or.inl fun x => ?_⟩
    have h := hi (fun j => !x j)
    have hfun : (fun j => !(!x j)) = x := funext fun j => Bool.not_not (x j)
    unfold antipodalDual at h
    rw [hfun] at h
    cases hxi : x i <;> simp [sgn, hxi] at h ⊢ <;> linarith
  · apply hnd
    refine ⟨i, Or.inr fun x => ?_⟩
    have h := hi (fun j => !x j)
    have hfun : (fun j => !(!x j)) = x := funext fun j => Bool.not_not (x j)
    unfold antipodalDual at h
    rw [hfun] at h
    cases hxi : x i <;> simp [sgn, hxi] at h ⊢ <;> linarith

/-- Combine `prop96III` on `f` and its antipodal dual `f*` to bound `E[ψ(T_ρ f)]`
    by `ψ(ρ) * (B̂(E f) + B̂(-E f)) / 2`. -/
theorem E_psi_T_ge_Bhat_even {c : CellIII} (hc : CellCondsIII.{0} c) {ρ : ℝ} (hρ : InCellIII c ρ)
    {n : ℕ} {f : (Fin n → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) :
    psi ρ * ((BhatIII c (E f) + BhatIII c (-E f)) / 2) ≤ E (fun x => psi (T ρ f x)) ∧
      (¬ IsConst f → ¬ IsDictator f →
        psi ρ * ((BhatIII c (E f) + BhatIII c (-E f)) / 2) < E (fun x => psi (T ρ f x))) := by
  have hlam := hc.sane.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [hρ.1], hρ.2.1.le⟩
  have hbd : IsBounded f := fun x => by rcases hB x with h | h <;> simp [h]
  have hf_res := prop96III hc hρ hB hmono
  have hfs_res := prop96III hc hρ (isBoolean_antipodalDual hB) (monotone_antipodalDual hmono)
  rw [E_antipodalDual] at hfs_res
  have hsum_eq :
      E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) +
        E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ (antipodalDual f) x) / 2)) =
      2 * E (fun x => psi (T ρ f x)) := by
    have hcomp := E_comp_not (fun x : Fin n → Bool => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2))
    have hdual : (fun x : Fin n → Bool => GMid c.LG c.UG c.VG ((1 + T ρ (antipodalDual f) x) / 2)) =
        fun x => GMid c.LG c.UG c.VG (1 - (1 + T ρ f (fun i => !x i)) / 2) := by
      funext x
      rw [T_antipodalDual]
      congr 1; ring
    have hcomp2 : E (fun x : Fin n → Bool => GMid c.LG c.UG c.VG (1 - (1 + T ρ f (fun i => !x i)) / 2)) =
        E (fun x => GMid c.LG c.UG c.VG (1 - (1 + T ρ f x) / 2)) :=
      E_comp_not (fun x => GMid c.LG c.UG c.VG (1 - (1 + T ρ f x) / 2))
    rw [hdual, hcomp2, ← E_add]
    have hpt : (fun x : Fin n → Bool =>
        GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2) +
          GMid c.LG c.UG c.VG (1 - (1 + T ρ f x) / 2)) =
        fun x => 2 * psi (T ρ f x) := by
      funext x
      have hTx := abs_le.mp (abs_T_le_one hρ_abs hbd x)
      have hG := GMid_add_symm hlam (p := (1 + T ρ f x) / 2) (by linarith) (by linarith)
      rw [show 2 * ((1 + T ρ f x) / 2) - 1 = T ρ f x by ring] at hG
      exact hG
    rw [hpt, E_smul]
  refine ⟨?_, ?_⟩
  · linarith [hf_res.1, hfs_res.1, hsum_eq]
  · intro hnc hnd
    have h1 := hf_res.2 hnc hnd
    have h2 := hfs_res.2 (not_isConst_antipodalDual hnc) (not_isDictator_antipodalDual hnd)
    linarith [hsum_eq]

private lemma tsallisHalfMI_dictator_eq {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {g : (Fin n → Bool) → Bool} (hd : isDictator g ∨ isAntiDictator g) :
    tsallisHalfMI ρ g = bFun (1 / 2) - bFun ((1 - |ρ|) / 2) := by
  have hq : QStab.IsDictator (boolToSigned g) := (isDictator_iff_qstab g).mp hd
  obtain ⟨i, hi | hi⟩ := hq
  · have hE : E (boolToSigned g) = 0 := by
      have e : boolToSigned g = fun x => sgn (x i) := funext hi
      rw [e, E_sgn]
    have hT : ∀ x, T ρ (boolToSigned g) x = ρ * sgn (x i) := by
      intro x
      have e : boolToSigned g = fun y => sgn (y i) := funext hi
      rw [e, T_sgn]
    have hED : E (fun x => Spec.D (T ρ (boolToSigned g) x)) = Spec.D |ρ| := by
      have e : (fun x : Fin n → Bool => Spec.D (T ρ (boolToSigned g) x)) = fun _ => Spec.D |ρ| := by
        funext x
        rw [hT x]
        cases x i <;> simp [sgn, D_neg, D_abs]
      rw [e, E_const]
    have hgap := conj39_gap_eq_D hρ g
    rw [hE, hED, D_zero] at hgap
    linarith
  · have hE : E (boolToSigned g) = 0 := by
      have e : boolToSigned g = fun x => (-1 : ℝ) * sgn (x i) := by
        funext x; rw [hi x]; ring
      rw [e, E_smul, E_sgn, mul_zero]
    have hT : ∀ x, T ρ (boolToSigned g) x = -(ρ * sgn (x i)) := by
      intro x
      have e : boolToSigned g = fun y => (-1 : ℝ) * sgn (y i) := by
        funext y; rw [hi y]; ring
      rw [e, T_smul, T_sgn]
      ring
    have hED : E (fun x => Spec.D (T ρ (boolToSigned g) x)) = Spec.D |ρ| := by
      have e : (fun x : Fin n → Bool => Spec.D (T ρ (boolToSigned g) x)) = fun _ => Spec.D |ρ| := by
        funext x
        rw [hT x, D_neg]
        cases x i <;> simp [sgn, D_neg, D_abs]
      rw [e, E_const]
    have hgap := conj39_gap_eq_D hρ g
    rw [hE, hED, D_zero] at hgap
    linarith

private lemma isDictator_comp_reflectMask {ι : Type*} [Fintype ι]
    {f g : (ι → Bool) → ℝ} (m : ι → Bool) (hfg : ∀ x, g x = f (reflectMask m x))
    (hg : IsDictator g) : IsDictator f := by
  obtain ⟨i, hi | hi⟩ := hg
  · by_cases hm : m i
    · refine ⟨i, Or.inr fun x => ?_⟩
      have h := hi (reflectMask m x)
      rw [hfg (reflectMask m x)] at h
      have hinv : reflectMask m (reflectMask m x) = x := by
        funext j; simp [reflectMask]
      rw [hinv] at h
      have hs : sgn (reflectMask m x i) = -sgn (x i) := by
        simp [reflectMask, hm]; cases x i <;> simp [sgn]
      linarith
    · refine ⟨i, Or.inl fun x => ?_⟩
      have h := hi (reflectMask m x)
      rw [hfg (reflectMask m x)] at h
      have hinv : reflectMask m (reflectMask m x) = x := by
        funext j; simp [reflectMask]
      rw [hinv] at h
      have hs : sgn (reflectMask m x i) = sgn (x i) := by
        simp [reflectMask, hm]
      linarith
  · by_cases hm : m i
    · refine ⟨i, Or.inl fun x => ?_⟩
      have h := hi (reflectMask m x)
      rw [hfg (reflectMask m x)] at h
      have hinv : reflectMask m (reflectMask m x) = x := by
        funext j; simp [reflectMask]
      rw [hinv] at h
      have hs : sgn (reflectMask m x i) = -sgn (x i) := by
        simp [reflectMask, hm]; cases x i <;> simp [sgn]
      linarith
    · refine ⟨i, Or.inr fun x => ?_⟩
      have h := hi (reflectMask m x)
      rw [hfg (reflectMask m x)] at h
      have hinv : reflectMask m (reflectMask m x) = x := by
        funext j; simp [reflectMask]
      rw [hinv] at h
      have hs : sgn (reflectMask m x i) = sgn (x i) := by
        simp [reflectMask, hm]
      linarith

/-- Full arbitrary-mean Conjecture 3.9 theorem (`Conj39At n ρ`) for any cell `c`
    satisfying `CellCondsIII c` and `Conj39BridgeIII c`. -/
theorem conj39At_of_cellCondsIII {c : CellIII} (hc : CellCondsIII.{0} c)
    (hb : Conj39BridgeIII c) {n : ℕ} {ρ : ℝ} (hρ : InCellIII c ρ) :
    Conj39At n ρ := by
  have hρ0 := hρ.1
  have hρ1 := hρ.2.1
  have hρlo := hρ.2.2.1
  have hρhi := hρ.2.2.2.1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  have hineq : Conj39IneqAt n ρ := by
    intro g
    set f := boolToSigned g
    have hfB : IsBoolean f := isBoolean_boolToSigned g
    obtain ⟨g_mon, hgB, hgmono, hgE, hgD, _⟩ :=
      compression_main hfB hρ0.le hρ1.le
    have hEm : |E g_mon| ≤ 1 := abs_E_le_one_of_isBoolean hgB
    have hEpsi := (E_psi_T_ge_Bhat_even hc hρ hgB hgmono).1
    have heven := (even_bhat_bound_of_bridge hb hρlo hρhi hEm).1
    have hED_diff : E (fun x => Spec.D (T ρ g_mon x)) - Spec.D ρ =
        E (fun x => psi (T ρ g_mon x)) - psi ρ := by
      have e : (fun x : Fin n → Bool => Spec.D (T ρ g_mon x)) =
          fun x => psi (T ρ g_mon x) + 1 := by funext x; unfold psi; ring
      rw [e, E_add, E_const]
      unfold psi; ring
    have hDm_diff : Spec.D (E f) - Real.sqrt 2 = -(Real.sqrt 2 - 1 - psi (E g_mon)) := by
      rw [hgE]; unfold psi; ring
    have hgap := conj39_gap_eq_D hρ_abs g
    rw [abs_of_pos hρ0] at hgap ⊢
    have hineq_D : Spec.D (E f) - Real.sqrt 2 ≤ E (fun x => Spec.D (T ρ f x)) - Spec.D ρ := by
      linarith [hgD, hEpsi, heven, hED_diff, hDm_diff]
    linarith [hgap, hineq_D]
  refine ⟨hineq, fun _ _ _ => ?_⟩
  intro g
  constructor
  · intro heq
    set f := boolToSigned g
    have hfB : IsBoolean f := isBoolean_boolToSigned g
    obtain ⟨g_mon, hgB, hgmono, hgE, hgD, hg_eq⟩ :=
      compression_main hfB hρ0.le hρ1.le
    have hgap := conj39_gap_eq_D hρ_abs g
    rw [abs_of_pos hρ0] at hgap heq
    have hED_eq : E (fun x => Spec.D (T ρ f x)) - Spec.D ρ = Spec.D (E f) - Real.sqrt 2 := by
      linarith [hgap, heq]
    have hEm : |E g_mon| ≤ 1 := abs_E_le_one_of_isBoolean hgB
    have hEpsi_res := E_psi_T_ge_Bhat_even hc hρ hgB hgmono
    have heven_res := even_bhat_bound_of_bridge hb hρlo hρhi hEm
    have hED_diff : E (fun x => Spec.D (T ρ g_mon x)) - Spec.D ρ =
        E (fun x => psi (T ρ g_mon x)) - psi ρ := by
      have e : (fun x : Fin n → Bool => Spec.D (T ρ g_mon x)) =
          fun x => psi (T ρ g_mon x) + 1 := by funext x; unfold psi; ring
      rw [e, E_add, E_const]
      unfold psi; ring
    have hDm_diff : Spec.D (E f) - Real.sqrt 2 = -(Real.sqrt 2 - 1 - psi (E g_mon)) := by
      rw [hgE]; unfold psi; ring
    have hm_zero : E g_mon = 0 := by
      by_contra hne
      have hstrict := heven_res.2 hne
      linarith [hgD, hEpsi_res.1, hstrict, hED_diff, hDm_diff, hED_eq]
    have hED_chain : E (fun x => Spec.D (T ρ g_mon x)) = E (fun x => Spec.D (T ρ f x)) := by
      have hB0 : (BhatIII c (E g_mon) + BhatIII c (-E g_mon)) / 2 = 1 := by
        rw [hm_zero, neg_zero, BhatIII_zero]; ring
      have hpsi_ge : psi ρ ≤ E (fun x => psi (T ρ g_mon x)) := by
        have h1 := hEpsi_res.1
        rw [hB0, mul_one] at h1
        exact h1
      have hDm0 : Spec.D (E f) = Real.sqrt 2 := by
        rw [← hgE, hm_zero, D_zero]
      linarith [hgD, hED_diff, hED_eq, hDm0, hpsi_ge]
    have hdict_mon : IsDictator g_mon := by
      by_contra hnd
      have hnc : ¬ IsConst g_mon := by
        intro hc_mon
        rcases isConst_bool_cases hgB hc_mon with hneg1 | hpos1
        · have he : g_mon = fun _ => -1 := funext hneg1
          rw [he, E_const] at hm_zero
          norm_num at hm_zero
        · have he : g_mon = fun _ => 1 := funext hpos1
          rw [he, E_const] at hm_zero
          norm_num at hm_zero
      have hstrict := hEpsi_res.2 hnc hnd
      have hB0 : (BhatIII c (E g_mon) + BhatIII c (-E g_mon)) / 2 = 1 := by
        rw [hm_zero, neg_zero, BhatIII_zero]; ring
      rw [hB0, mul_one] at hstrict
      have hDm0 : Spec.D (E f) = Real.sqrt 2 := by
        rw [← hgE, hm_zero, D_zero]
      linarith [hED_diff, hED_chain, hED_eq, hDm0, hstrict]
    obtain ⟨mask, hmask⟩ := hg_eq hρ0 hρ1 hED_chain
    exact (isDictator_iff_qstab g).mpr (isDictator_comp_reflectMask mask hmask hdict_mon)
  · intro hd
    exact tsallisHalfMI_dictator_eq hρ_abs hd

/-- Symmetry-extended `Conj39At` for `-ρ` from `InCellIII c ρ`. -/
theorem conj39At_neg_of_cellCondsIII {c : CellIII} (hc : CellCondsIII.{0} c)
    (hb : Conj39BridgeIII c) {n : ℕ} {ρ : ℝ} (hρ : InCellIII c ρ) :
    Conj39At n (-ρ) :=
  (conj39At_neg_iff n ρ).mpr (conj39At_of_cellCondsIII hc hb hρ)

end MflConj39RegimeIIIStep1
