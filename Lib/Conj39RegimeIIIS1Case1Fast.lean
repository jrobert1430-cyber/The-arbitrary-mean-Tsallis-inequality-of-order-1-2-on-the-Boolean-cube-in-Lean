/-
  Conjecture 3.9 Regime III — `(S1)` Case 1 Fast 3D-AD Soundness (`p₁ ≤ 169/256`).

  Contains:
    1. `A3`/`T3A3`/`T4A3` `.ok` propagation helpers and `CellParamsBoundedIII`.
    2. Derivative-free existential wrappers (`A3Ex`, `T3A3Ex`, `T4A3Ex`) and
       `eval1A3V7` soundness (`buildMidM3A3V7_sound`, `evalMidM4Bot2A3V7_sound`,
       `eval1A3V7_sound`).
    3. `pred1Fast3DV7_sound`, `case1FastLeafPred`, and `s1_case1_sound`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIS1Case1
import Lib.Conj39RegimeIIIFastHelpers

/-! ### 1. `A3`, `T3A3`, `T4A3` `.ok` Extraction Helpers -/

namespace MflConj39RegimeIII

open MflKernelCert MflRegimeCertSound MflConj39RegimeIIIADSound MflConj39RegimeIIIS1Case1

private def A3.Ok (a : A3) : Prop := a.dx.ok = true ∧ a.dy.ok = true ∧ a.dz.ok = true
private def T3A3.Ok (a : T3A3) : Prop := a.c0.Ok ∧ a.c2.Ok ∧ a.c02.Ok
private def T4A3.Ok (a : T4A3) : Prop := a.c1.Ok ∧ a.c01.Ok ∧ a.c12.Ok ∧ a.c012.Ok
private def T4A3.Bot2Ok (a : T4A3) : Prop := a.c12.Ok ∧ a.c012.Ok

private lemma A3.ok_addConst {a : A3} {c : Ball48} (h : (A3.addBall a c).Ok) : a.Ok := h
private lemma A3.ok_subBall {c : Ball48} {a : A3} (h : (A3.subBall c a).Ok) : a.Ok :=
  ⟨bNeg_ok h.1, bNeg_ok h.2.1, bNeg_ok h.2.2⟩
private lemma A3.ok_neg {a : A3} (h : (A3.neg a).Ok) : a.Ok :=
  ⟨bNeg_ok h.1, bNeg_ok h.2.1, bNeg_ok h.2.2⟩
private lemma A3.ok_scaleBall {a : A3} {c : Ball48} (h : (A3.scaleBall a c).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).1, (bMul_ok h.2.1).1, (bMul_ok h.2.2).1⟩
private lemma A3.ok_add {a b : A3} (h : (A3.add a b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(bAdd_ok h.1).1, (bAdd_ok h.2.1).1, (bAdd_ok h.2.2).1⟩,
   ⟨(bAdd_ok h.1).2, (bAdd_ok h.2.1).2, (bAdd_ok h.2.2).2⟩⟩
private lemma A3.ok_sub {a b : A3} (h : (A3.sub a b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(bSub_ok h.1).1, (bSub_ok h.2.1).1, (bSub_ok h.2.2).1⟩,
   ⟨(bSub_ok h.1).2, (bSub_ok h.2.1).2, (bSub_ok h.2.2).2⟩⟩
private lemma A3.ok_mul {a b : A3} (h : (A3.mul a b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(bMul_ok (bAdd_ok h.1).1).1, (bMul_ok (bAdd_ok h.2.1).1).1, (bMul_ok (bAdd_ok h.2.2).1).1⟩,
   ⟨(bMul_ok (bAdd_ok h.1).2).2, (bMul_ok (bAdd_ok h.2.1).2).2, (bMul_ok (bAdd_ok h.2.2).2).2⟩⟩
private lemma A3.ok_sq {a : A3} (h : (A3.sq a).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok h.2.2).2⟩
private lemma A3.ok_inv {a : A3} (h : (A3.inv a).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok h.2.2).2⟩
private lemma A3.ok_sqrt {a : A3} (h : (A3.sqrt a).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok h.2.2).2⟩
private lemma A3.ok_div {a b : A3} (h : (A3.div a b).Ok) : a.Ok ∧ b.Ok :=
  have hm := A3.ok_mul h
  ⟨hm.1, A3.ok_inv hm.2⟩

private lemma T3A3.ok_addConst {a : T3A3} {c : Ball48} (h : (a.addConst c).Ok) : a.Ok := h
private lemma T3A3.ok_oneSub {a : T3A3} (h : a.oneSub.Ok) : a.Ok :=
  ⟨A3.ok_subBall h.1, A3.ok_subBall h.2.1, A3.ok_neg h.2.2⟩
private lemma T3A3.ok_add {a b : T3A3} (h : (a.add b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(A3.ok_add h.1).1, (A3.ok_add h.2.1).1, (A3.ok_add h.2.2).1⟩,
   ⟨(A3.ok_add h.1).2, (A3.ok_add h.2.1).2, (A3.ok_add h.2.2).2⟩⟩
private lemma T3A3.ok_scaleBall {a : T3A3} {c : Ball48} (h : (a.scaleBall c).Ok) : a.Ok :=
  ⟨A3.ok_scaleBall h.1, A3.ok_scaleBall h.2.1, A3.ok_scaleBall h.2.2⟩
private lemma T3A3.ok_mul {a b : T3A3} (h : (a.mul b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(A3.ok_mul h.1).1, (A3.ok_mul h.2.1).1, (A3.ok_mul (A3.ok_add h.2.2).2).1⟩,
   ⟨(A3.ok_mul h.1).2, (A3.ok_mul h.2.1).2, (A3.ok_mul (A3.ok_add h.2.2).1).2⟩⟩
private lemma T3A3.ok_sq {a : T3A3} (h : a.sq.Ok) : a.Ok :=
  ⟨A3.ok_sq h.1, A3.ok_sq h.2.1, (A3.ok_mul h.2.2).2⟩
private lemma T3A3.ok_inv {a : T3A3} (h : a.inv.Ok) : a.Ok :=
  ⟨A3.ok_inv h.1, A3.ok_inv h.2.1, A3.ok_neg (A3.ok_mul (A3.ok_mul h.2.2).1).1⟩
private lemma T3A3.ok_sqrt {a : T3A3} (h : a.sqrt.1.Ok) : a.Ok :=
  ⟨A3.ok_sqrt h.1, A3.ok_sqrt h.2.1, (A3.ok_mul h.2.2).1⟩

private lemma T4A3.ok_addConst {a : T4A3} {c : Ball48} (h : (a.addConst c).Ok) : a.Ok := h
private lemma T4A3.ok_addConst_bot2 {a : T4A3} {c : Ball48} (h : (a.addConst c).Bot2Ok) : a.Bot2Ok := h
private lemma T4A3.ok_add {a b : T4A3} (h : (a.add b).Ok) : a.Ok ∧ b.Ok :=
  ⟨⟨(A3.ok_add h.1).1, (A3.ok_add h.2.1).1, (A3.ok_add h.2.2.1).1, (A3.ok_add h.2.2.2).1⟩,
   ⟨(A3.ok_add h.1).2, (A3.ok_add h.2.1).2, (A3.ok_add h.2.2.1).2, (A3.ok_add h.2.2.2).2⟩⟩
private lemma T4A3.ok_add_bot2 {a b : T4A3} (h : (a.add b).Bot2Ok) : a.Bot2Ok ∧ b.Bot2Ok :=
  ⟨⟨(A3.ok_add h.1).1, (A3.ok_add h.2).1⟩, ⟨(A3.ok_add h.1).2, (A3.ok_add h.2).2⟩⟩
private lemma T4A3.ok_scaleBall {a : T4A3} {c : Ball48} (h : (a.scaleBall c).Ok) : a.Ok :=
  ⟨A3.ok_scaleBall h.1, A3.ok_scaleBall h.2.1, A3.ok_scaleBall h.2.2.1, A3.ok_scaleBall h.2.2.2⟩
private lemma T4A3.ok_scaleBall_bot2 {a : T4A3} {c : Ball48} (h : (a.scaleBall c).Bot2Ok) : a.Bot2Ok :=
  ⟨A3.ok_scaleBall h.1, A3.ok_scaleBall h.2⟩
private lemma T4A3.ok_oneSub {a : T4A3} (h : a.oneSub.Ok) : a.Ok :=
  ⟨A3.ok_subBall h.1, A3.ok_neg h.2.1, A3.ok_neg h.2.2.1, A3.ok_neg h.2.2.2⟩
private lemma T4A3.ok_mul {a3 : T3A3} {a4 : T4A3} {b3 : T3A3} {b4 : T4A3}
    (h : (T4A3.mul a3 a4 b3 b4).Ok) : a4.Ok ∧ b4.Ok := by
  dsimp only [T4A3.mul] at h
  exact ⟨⟨(A3.ok_mul h.1).1, (A3.ok_mul (A3.ok_add h.2.1).2).1,
    (A3.ok_mul (A3.ok_add h.2.2.1).2).1, (A3.ok_mul (A3.ok_add h.2.2.2).2).1⟩,
   ⟨(A3.ok_mul h.1).2, (A3.ok_mul (A3.ok_add h.2.1).1).2,
    (A3.ok_mul (A3.ok_add h.2.2.1).1).2, (A3.ok_mul (A3.ok_add (A3.ok_add h.2.2.2).1).1).2⟩⟩
private lemma T4A3.ok_sq {a3 : T3A3} {a4 : T4A3} (h : (T4A3.sq a3 a4).Ok) : a4.Ok := by
  dsimp only [T4A3.sq] at h
  exact ⟨A3.ok_sq h.1, (A3.ok_mul h.2.1).2, (A3.ok_mul h.2.2.1).2, (A3.ok_mul (A3.ok_add h.2.2.2).1).2⟩
private lemma T4A3.ok_inv {c4 : T4A3} {i3 : T3A3} (h : (T4A3.inv c4 i3).Ok) : c4.Ok := by
  dsimp only [T4A3.inv] at h
  exact ⟨A3.ok_inv h.1,
   A3.ok_neg (A3.ok_mul (A3.ok_mul h.2.1).1).1,
   A3.ok_neg (A3.ok_mul (A3.ok_mul h.2.2.1).1).1,
   (A3.ok_mul (A3.ok_add (A3.ok_mul h.2.2.2).2).2).1⟩
private lemma T4A3.ok_sqrt {c4 : T4A3} {s3 : T3A3} {inv02 : A3} (h : (T4A3.sqrt c4 s3 inv02).Ok) :
    c4.Ok := by
  dsimp only [T4A3.sqrt] at h
  exact ⟨A3.ok_sqrt h.1, (A3.ok_div h.2.1).1, (A3.ok_div h.2.2.1).1, (A3.ok_sub (A3.ok_mul h.2.2.2).1).1⟩
private lemma T4A3.ok_invBot2 {c4 : T4A3} {i3 : T3A3}
    (h12 : (T4A3.invBot2 c4 i3).1.Ok) (h012 : (T4A3.invBot2 c4 i3).2.Ok) : c4.Ok := by
  dsimp only [T4A3.invBot2] at h12 h012
  exact ⟨A3.ok_inv (A3.ok_mul (A3.ok_mul h12).1).2,
   (A3.ok_mul (A3.ok_add (A3.ok_mul h012).2).1).1,
   A3.ok_neg (A3.ok_mul (A3.ok_mul h12).1).1,
   (A3.ok_mul (A3.ok_add (A3.ok_mul h012).2).2).1⟩
private lemma T4A3.ok_mulBot2 {a3 : T3A3} {a4 : T4A3} {b3 : T3A3} {b4 : T4A3}
    (h12 : (T4A3.mulBot2 a3 a4 b3 b4).1.Ok) (h012 : (T4A3.mulBot2 a3 a4 b3 b4).2.Ok) :
    a4.Ok ∧ b4.Bot2Ok := by
  dsimp only [T4A3.mulBot2] at h12 h012
  exact ⟨⟨(A3.ok_mul (A3.ok_add h12).1).1, (A3.ok_mul (A3.ok_add (A3.ok_add h012).1).2).1,
    (A3.ok_mul (A3.ok_add h12).2).1, (A3.ok_mul (A3.ok_add h012).2).1⟩,
   ⟨(A3.ok_mul (A3.ok_add h12).1).2, (A3.ok_mul (A3.ok_add (A3.ok_add h012).1).1).2⟩⟩
private lemma T4A3.ok_mulBot2C {a3 : T3A3} {a4 : T4A3} {b3c2 b4c12 b4c012 : A3}
    (h12 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).1.Ok)
    (h012 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).2.Ok) :
    a4.Ok ∧ b4c12.Ok ∧ b4c012.Ok := by
  dsimp only [T4A3.mulBot2C] at h12 h012
  exact ⟨⟨(A3.ok_mul (A3.ok_add h12).1).1, (A3.ok_mul (A3.ok_add (A3.ok_add h012).1).2).1,
    (A3.ok_mul (A3.ok_add h12).2).1, (A3.ok_mul (A3.ok_add h012).2).1⟩,
   (A3.ok_mul (A3.ok_add h12).1).2,
   (A3.ok_mul (A3.ok_add (A3.ok_add h012).1).1).2⟩

end MflConj39RegimeIII

namespace MflConj39RegimeIIIS1Case1Fast

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIStep1 MflConj39RegimeIIIS1Case1
open MflConj39RegimeIIIFastHelpers QStab QStab.Sec9

def CellParamsBoundedIII (c : CellIII) : Prop :=
  1 / 20 ≤ c.d0 ∧
  |c.LG| ≤ 16 ∧ |c.UG| ≤ 16 ∧ |c.VG| ≤ 16 ∧
  |c.g0| ≤ 32 ∧ |c.g0⁻¹| ≤ 2 ∧
  |c.alpha| ≤ 1 ∧ |1 - c.alpha| ≤ 1 ∧
  |c.Lam| ≤ 16 ∧ |c.mu| ≤ 16

/-! ### 2. Existential AD Wrappers (`A3Ex`, `T3A3Ex`, `T4A3Ex`) -/

private structure A3Ex (a : A3) (B : ℝ × ℝ × ℝ → Prop) (f : ℝ × ℝ × ℝ → ℝ) : Prop where
  ex : ∃ fx fy fz, A3Sound a B f fx fy fz

private structure T3A3Ex (a : T3A3) (B : ℝ × ℝ × ℝ → Prop)
    (Δ02 f0 f2 f02 : ℝ × ℝ × ℝ → ℝ) : Prop where
  ex : ∃ f0x f0y f0z f2x f2y f2z f02x f02y f02z,
    T3A3Sound a B Δ02 f0 f2 f02 f0x f0y f0z f2x f2y f2z f02x f02y f02z

private structure T4A3Ex (a : T4A3) (B : ℝ × ℝ × ℝ → Prop)
    (Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ × ℝ × ℝ → ℝ) : Prop where
  ex : ∃ f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z,
    T4A3Sound a B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z

private lemma A3Sound.inv_ne_zero {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) (hdx : (A3.inv a).dx.ok = true) :
    ∀ p, B p → f p ≠ 0 := by
  have hdx' := bMul_ok hdx
  have hinv := bSq_ok (bNeg_ok hdx'.1)
  have hav := bInv_ok hinv
  exact fun p hp => (bInv_sound (ha.val hav p hp) hinv).1

private lemma A3Sound.sqrt_nonneg {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f fx fy fz : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Sound a B f fx fy fz) (hdx : (A3.sqrt a).dx.ok = true) :
    ∀ p, B p → 0 ≤ f p := by
  have hdx' := bMul_ok hdx
  have h2s := bInv_ok hdx'.1
  have hsv := (bMul_ok h2s).2
  have hav := bSqrt_ok hsv
  exact fun p hp => (bSqrt_sound (ha.val hav p hp) hsv).1

private lemma A3Ex.mono {a : A3} {B B' : ℝ × ℝ × ℝ → Prop} {f : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B' f) (hsub : ∀ p, B p → B' p) : A3Ex a B f := by
  rcases ha.ex with ⟨fx, fy, fz, h⟩
  exact ⟨fx, fy, fz, h.mono hsub⟩

private lemma A3Ex.congr {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f f' : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hf : ∀ p, B p → f p = f' p) : A3Ex a B f' := by
  rcases ha.ex with ⟨fx, fy, fz, h⟩
  exact ⟨fx, fy, fz, h.congr hf (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩

private lemma A3Ex.add {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f g : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hb : A3Ex b B g) (hok : (A3.add a b).Ok) :
    A3Ex (A3.add a b) B (fun p => f p + g p) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  rcases hb.ex with ⟨gx, gy, gz, hsb⟩
  exact ⟨_, _, _, hsa.add hsb hok.1 hok.2.1 hok.2.2⟩

private lemma A3Ex.sub {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f g : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hb : A3Ex b B g) (hok : (A3.sub a b).Ok) :
    A3Ex (A3.sub a b) B (fun p => f p - g p) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  rcases hb.ex with ⟨gx, gy, gz, hsb⟩
  exact ⟨_, _, _, hsa.sub hsb hok.1 hok.2.1 hok.2.2⟩

private lemma A3Ex.neg {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hok : (A3.neg a).Ok) :
    A3Ex (A3.neg a) B (fun p => -f p) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨_, _, _, hsa.neg hok.1 hok.2.1 hok.2.2⟩

private lemma A3Ex.addBall {a : A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {f : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A3Ex a B f) (hc : c.contains k) :
    A3Ex (A3.addBall a c) B (fun p => f p + k) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨_, _, _, hsa.addBall hc⟩

private lemma A3Ex.subBall {c : Ball48} {a : A3} {B : ℝ × ℝ × ℝ → Prop}
    {f : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (hc : c.contains k) (ha : A3Ex a B f) (hok : (A3.subBall c a).Ok) :
    A3Ex (A3.subBall c a) B (fun p => k - f p) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨_, _, _, A3Sound.subBall hc hsa hok.1 hok.2.1 hok.2.2⟩

private lemma A3Ex.scaleBall {a : A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {f : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : A3Ex a B f) (hc : c.contains k) (hok : (A3.scaleBall a c).Ok) :
    A3Ex (A3.scaleBall a c) B (fun p => f p * k) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨_, _, _, hsa.scaleBall hc hok.1 hok.2.1 hok.2.2⟩

private lemma A3Ex.mul {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f g : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hb : A3Ex b B g) (hok : (A3.mul a b).Ok) :
    A3Ex (A3.mul a b) B (fun p => f p * g p) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  rcases hb.ex with ⟨gx, gy, gz, hsb⟩
  exact ⟨_, _, _, hsa.mul hsb hok.1 hok.2.1 hok.2.2⟩

private lemma A3Ex.sq {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hok : (A3.sq a).Ok) :
    A3Ex (A3.sq a) B (fun p => f p * f p) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨_, _, _, hsa.sq hok.1 hok.2.1 hok.2.2⟩

private lemma A3Ex.inv {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hok : (A3.inv a).Ok) :
    (∀ p, B p → f p ≠ 0) ∧ A3Ex (A3.inv a) B (fun p => (f p)⁻¹) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨A3Sound.inv_ne_zero hsa hok.1, ⟨_, _, _, hsa.inv hok.1 hok.2.1 hok.2.2⟩⟩

private lemma A3Ex.sqrt {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hok : (A3.sqrt a).Ok) :
    (∀ p, B p → 0 ≤ f p) ∧ A3Ex (A3.sqrt a) B (fun p => Real.sqrt (f p)) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨A3Sound.sqrt_nonneg hsa hok.1, ⟨_, _, _, hsa.sqrt hok.1 hok.2.1 hok.2.2⟩⟩

private lemma T3A3Ex.addConst {a : T3A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {Δ02 f0 f2 f02 : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T3A3Ex a B Δ02 f0 f2 f02) (hc : c.contains k) :
    T3A3Ex (a.addConst c) B Δ02 (fun p => f0 p + k) (fun p => f2 p + k) f02 := by
  rcases ha.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, h⟩
  exact ⟨_, _, _, _, _, _, _, _, _, h.addConst hc⟩

private lemma T3A3Ex.add {a b : T3A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ02 f0 f2 f02 g0 g2 g02 : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Ex a B Δ02 f0 f2 f02) (hb : T3A3Ex b B Δ02 g0 g2 g02) (hok : (a.add b).Ok) :
    T3A3Ex (a.add b) B Δ02 (fun p => f0 p + g0 p) (fun p => f2 p + g2 p) (fun p => f02 p + g02 p) := by
  rcases ha.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, hsa⟩
  rcases hb.ex with ⟨g0x, g0y, g0z, g2x, g2y, g2z, g02x, g02y, g02z, hsb⟩
  exact ⟨_, _, _, _, _, _, _, _, _,
    hsa.add hsb hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2⟩

private lemma T3A3Ex.scaleBall {a : T3A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {Δ02 f0 f2 f02 : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T3A3Ex a B Δ02 f0 f2 f02) (hc : c.contains k) (hok : (a.scaleBall c).Ok) :
    T3A3Ex (a.scaleBall c) B Δ02 (fun p => f0 p * k) (fun p => f2 p * k) (fun p => f02 p * k) := by
  rcases ha.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, h⟩
  exact ⟨_, _, _, _, _, _, _, _, _,
    h.scaleBall hc hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2⟩

private lemma T3A3Ex.mul {a b : T3A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ02 f0 f2 f02 g0 g2 g02 : ℝ × ℝ × ℝ → ℝ}
    (ha : T3A3Ex a B Δ02 f0 f2 f02) (hb : T3A3Ex b B Δ02 g0 g2 g02) (hok : (a.mul b).Ok) :
    T3A3Ex (a.mul b) B Δ02 (fun p => f0 p * g0 p) (fun p => f2 p * g2 p)
      (fun p => f0 p * g02 p + f02 p * g2 p) := by
  rcases ha.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, hsa⟩
  rcases hb.ex with ⟨g0x, g0y, g0z, g2x, g2y, g2z, g02x, g02y, g02z, hsb⟩
  exact ⟨_, _, _, _, _, _, _, _, _,
    hsa.mul hsb hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2⟩

private lemma T4A3Ex.addConst {a4 : T4A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) (hc : c.contains k) :
    T4A3Ex (a4.addConst c) B Δ01 Δ12 Δ02
      (fun p => f0 p + k) (fun p => f2 p + k) (fun p => f1 p + k) f01 f12 f012 := by
  rcases ha.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, h⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, h.addConst hc⟩

private lemma T4A3Ex.oneSub {a4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ × ℝ × ℝ → ℝ}
    (ha : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012) (hok : a4.oneSub.Ok) :
    T4A3Ex a4.oneSub B Δ01 Δ12 Δ02
      (fun p => 1 - f0 p) (fun p => 1 - f2 p) (fun p => 1 - f1 p)
      (fun p => -f01 p) (fun p => -f12 p) (fun p => -f012 p) := by
  rcases ha.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, h⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    h.oneSub hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1.1 hok.2.2.1.2.1 hok.2.2.1.2.2 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2⟩

private lemma T4A3Ex.add {a4 b4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 g0 g2 g1 g01 g12 g012 : ℝ × ℝ × ℝ → ℝ}
    (ha : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb : T4A3Ex b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012) (hok : (a4.add b4).Ok) :
    T4A3Ex (a4.add b4) B Δ01 Δ12 Δ02
      (fun p => f0 p + g0 p) (fun p => f2 p + g2 p) (fun p => f1 p + g1 p)
      (fun p => f01 p + g01 p) (fun p => f12 p + g12 p) (fun p => f012 p + g012 p) := by
  rcases ha.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, hsa⟩
  rcases hb.ex with ⟨g1x, g1y, g1z, g01x, g01y, g01z, g12x, g12y, g12z, g012x, g012y, g012z, hsb⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    hsa.add hsb hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1.1 hok.2.2.1.2.1 hok.2.2.1.2.2 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2⟩

private lemma T4A3Ex.scaleBall {a4 : T4A3} {c : Ball48} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 : ℝ × ℝ × ℝ → ℝ} {k : ℝ}
    (ha : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hc : c.contains k) (hok : (a4.scaleBall c).Ok) :
    T4A3Ex (a4.scaleBall c) B Δ01 Δ12 Δ02
      (fun p => f0 p * k) (fun p => f2 p * k) (fun p => f1 p * k)
      (fun p => f01 p * k) (fun p => f12 p * k) (fun p => f012 p * k) := by
  rcases ha.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, h⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    h.scaleBall hc hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1.1 hok.2.2.1.2.1 hok.2.2.1.2.2 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2⟩

private lemma T4A3Ex.mul {a3 : T3A3} {a4 : T4A3} {b3 : T3A3} {b4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 g0 g2 g02 g1 g01 g12 g012 : ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Ex a3 B Δ02 f0 f2 f02) (ha4 : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb3 : T3A3Ex b3 B Δ02 g0 g2 g02) (hb4 : T4A3Ex b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012)
    (hok : (T4A3.mul a3 a4 b3 b4).Ok) :
    T4A3Ex (T4A3.mul a3 a4 b3 b4) B Δ01 Δ12 Δ02
      (fun p => f0 p * g0 p) (fun p => f2 p * g2 p) (fun p => f1 p * g1 p)
      (fun p => f0 p * g01 p + f01 p * g1 p)
      (fun p => f1 p * g12 p + f12 p * g2 p)
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) := by
  rcases ha3.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, hsa3⟩
  rcases ha4.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, hsa4⟩
  rcases hb3.ex with ⟨g0x, g0y, g0z, g2x, g2y, g2z, g02x, g02y, g02z, hsb3⟩
  rcases hb4.ex with ⟨g1x, g1y, g1z, g01x, g01y, g01z, g12x, g12y, g12z, g012x, g012y, g012z, hsb4⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    T4A3Sound.mul hΔ hsa3 hsa4 hsb3 hsb4
      hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1.1 hok.2.2.1.2.1 hok.2.2.1.2.2 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2⟩

private lemma T4A3Ex.sq {a3 : T3A3} {a4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 : ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Ex a3 B Δ02 f0 f2 f02) (ha4 : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hok : (T4A3.sq a3 a4).Ok) :
    T4A3Ex (T4A3.sq a3 a4) B Δ01 Δ12 Δ02
      (fun p => f0 p * f0 p) (fun p => f2 p * f2 p) (fun p => f1 p * f1 p)
      (fun p => (f0 p + f1 p) * f01 p)
      (fun p => (f1 p + f2 p) * f12 p)
      (fun p => (f0 p + f2 p) * f012 p + f01 p * f12 p) := by
  rcases ha3.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, hsa3⟩
  rcases ha4.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, hsa4⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    T4A3Sound.sq hΔ hsa3 hsa4
      hok.1.1 hok.1.2.1 hok.1.2.2 hok.2.1.1 hok.2.1.2.1 hok.2.1.2.2
      hok.2.2.1.1 hok.2.2.1.2.1 hok.2.2.1.2.2 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2⟩

private lemma T4A3Ex.mulBot2 {a3 : T3A3} {a4 : T4A3} {b3 : T3A3} {b4 : T4A3}
    {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 g0 g2 g02 g1 g01 g12 g012 : ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Ex a3 B Δ02 f0 f2 f02) (ha4 : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb3 : T3A3Ex b3 B Δ02 g0 g2 g02) (hb4 : T4A3Ex b4 B Δ01 Δ12 Δ02 g0 g2 g1 g01 g12 g012)
    (h12 : (T4A3.mulBot2 a3 a4 b3 b4).1.Ok) (h012 : (T4A3.mulBot2 a3 a4 b3 b4).2.Ok) :
    A3Ex (T4A3.mulBot2 a3 a4 b3 b4).1 B (fun p => f1 p * g12 p + f12 p * g2 p) ∧
    A3Ex (T4A3.mulBot2 a3 a4 b3 b4).2 B (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) ∧
    (∀ p, B p → f2 p * g2 p - f1 p * g1 p = (f1 p * g12 p + f12 p * g2 p) * Δ12 p) ∧
    (∀ p, B p → (f1 p * g12 p + f12 p * g2 p) - (f0 p * g01 p + f01 p * g1 p) =
      ((f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) * Δ02 p) := by
  rcases ha3.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, hsa3⟩
  rcases ha4.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, hsa4⟩
  rcases hb3.ex with ⟨g0x, g0y, g0z, g2x, g2y, g2z, g02x, g02y, g02z, hsb3⟩
  rcases hb4.ex with ⟨g1x, g1y, g1z, g01x, g01y, g01z, g12x, g12y, g12z, g012x, g012y, g012z, hsb4⟩
  have h := T4A3.mulBot2_sound hΔ hsa3 hsa4 hsb3 hsb4 h12.1 h12.2.1 h12.2.2 h012.1 h012.2.1 h012.2.2
  exact ⟨⟨_, _, _, h.1⟩, ⟨_, _, _, h.2.1⟩, h.2.2.1, h.2.2.2⟩

private lemma T4A3Ex.mulBot2C {a3 : T3A3} {a4 : T4A3} {b3c2 b4c12 b4c012 : A3}
    {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f02 f1 f01 f12 f012 g0 g1 g01 g2 g12 g012 : ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (ha3 : T3A3Ex a3 B Δ02 f0 f2 f02) (ha4 : T4A3Ex a4 B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012)
    (hb3c2 : A3Ex b3c2 B g2) (hb4c12 : A3Ex b4c12 B g12) (hb4c012 : A3Ex b4c012 B g012)
    (hg01 : ∀ p, B p → g1 p - g0 p = g01 p * Δ01 p)
    (hg12 : ∀ p, B p → g2 p - g1 p = g12 p * Δ12 p)
    (hg012 : ∀ p, B p → g12 p - g01 p = g012 p * Δ02 p)
    (h12 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).1.Ok)
    (h012 : (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).2.Ok) :
    A3Ex (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).1 B (fun p => f1 p * g12 p + f12 p * g2 p) ∧
    A3Ex (T4A3.mulBot2C a3 a4 b3c2 b4c12 b4c012).2 B
      (fun p => (f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) ∧
    (∀ p, B p → f2 p * g2 p - f1 p * g1 p = (f1 p * g12 p + f12 p * g2 p) * Δ12 p) ∧
    (∀ p, B p → (f1 p * g12 p + f12 p * g2 p) - (f0 p * g01 p + f01 p * g1 p) =
      ((f0 p * g012 p + f01 p * g12 p) + f012 p * g2 p) * Δ02 p) := by
  rcases ha3.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, hsa3⟩
  rcases ha4.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, hsa4⟩
  rcases hb3c2.ex with ⟨g2x, g2y, g2z, hsb3c2⟩
  rcases hb4c12.ex with ⟨g12x, g12y, g12z, hsb4c12⟩
  rcases hb4c012.ex with ⟨g012x, g012y, g012z, hsb4c012⟩
  have h := T4A3.mulBot2C_sound hΔ hsa3 hsa4 hsb3c2 hsb4c12 hsb4c012 hg01 hg12 hg012
    h12.1 h12.2.1 h12.2.2 h012.1 h012.2.1 h012.2.2
  exact ⟨⟨_, _, _, h.1⟩, ⟨_, _, _, h.2.1⟩, h.2.2.1, h.2.2.2⟩

/-! ### 3. `eval1A3V7` Soundness (`buildMidM3A3V7`, `evalMidM4Bot2A3V7`, `eval1A3V7`) -/

private structure MidM3A3Sound (m3 : MidM3A3V7) (B : ℝ × ℝ × ℝ → Prop)
    (Δ02 : ℝ × ℝ × ℝ → ℝ) (y0 y2 y02 : ℝ × ℝ × ℝ → ℝ) (LG UG VG : ℝ) : Prop where
  y        : T3A3Ex m3.y B Δ02 y0 y2 y02
  gamma2   : T3A3Ex m3.gamma2 B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma2.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma2.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma2.c02)
  gammaInv : ∃ (g2_0x g2_0y g2_0z g2_2x g2_2y g2_2z g02x g02y g02z inv02x inv02y inv02z : ℝ × ℝ × ℝ → ℝ),
               T3A3Sound m3.gamma B Δ02
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma.c0)
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma.c2)
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma.c02)
                 (fun p => (2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0x p)
                 (fun p => (2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0y p)
                 (fun p => (2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0z p)
                 (fun p => (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2x p)
                 (fun p => (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2y p)
                 (fun p => (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2z p)
                 g02x g02y g02z ∧
               A3Sound m3.inv02Gam B
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).inv02Gam)
                 inv02x inv02y inv02z ∧
               (∀ p, inv02x p = -(((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹) *
                   ((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹)) *
                   ((2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0x p +
                    (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2x p)) ∧
               (∀ p, inv02y p = -(((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹) *
                   ((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹)) *
                   ((2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0y p +
                    (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2y p)) ∧
               (∀ p, inv02z p = -(((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹) *
                   ((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹)) *
                   ((2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0z p +
                    (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2z p))
  hg0      : ∀ p, B p → 0 ≤ 1 - y0 p * y0 p
  hg2      : ∀ p, B p → 0 ≤ 1 - y2 p * y2 p
  hgs02    : ∀ p, B p → Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p) ≠ 0
  gamma    : T3A3Ex m3.gamma B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).gamma.c02)
  inv1pgInv : ∃ (g0x g0y g0z g2x g2y g2z g02x g02y g02z : ℝ × ℝ × ℝ → ℝ),
               T3A3Sound m3.inv1pg B Δ02
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).inv1pg.c0)
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).inv1pg.c2)
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).inv1pg.c02)
                 (fun p => -(((Real.sqrt (1 - y0 p * y0 p) + 1)⁻¹) * ((Real.sqrt (1 - y0 p * y0 p) + 1)⁻¹)) * g0x p)
                 (fun p => -(((Real.sqrt (1 - y0 p * y0 p) + 1)⁻¹) * ((Real.sqrt (1 - y0 p * y0 p) + 1)⁻¹)) * g0y p)
                 (fun p => -(((Real.sqrt (1 - y0 p * y0 p) + 1)⁻¹) * ((Real.sqrt (1 - y0 p * y0 p) + 1)⁻¹)) * g0z p)
                 (fun p => -(((Real.sqrt (1 - y2 p * y2 p) + 1)⁻¹) * ((Real.sqrt (1 - y2 p * y2 p) + 1)⁻¹)) * g2x p)
                 (fun p => -(((Real.sqrt (1 - y2 p * y2 p) + 1)⁻¹) * ((Real.sqrt (1 - y2 p * y2 p) + 1)⁻¹)) * g2y p)
                 (fun p => -(((Real.sqrt (1 - y2 p * y2 p) + 1)⁻¹) * ((Real.sqrt (1 - y2 p * y2 p) + 1)⁻¹)) * g2z p)
                 g02x g02y g02z
  h1pg_ne  : ∀ p, B p →
               Real.sqrt (1 - y0 p * y0 p) + 1 ≠ 0 ∧ Real.sqrt (1 - y2 p * y2 p) + 1 ≠ 0
  inv1pg   : T3A3Ex m3.inv1pg B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).inv1pg.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).inv1pg.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).inv1pg.c02)
  h        : T3A3Ex m3.h B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c02)
  lam      : T3A3Ex m3.lam B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c02)
  etaInv   : ∃ (d0x d0y d0z d2x d2y d2z d02x d02y d02z : ℝ × ℝ × ℝ → ℝ),
               T3A3Sound m3.eta B Δ02
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).eta.c0)
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).eta.c2)
                 (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).eta.c02)
                 (fun p => -(((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0 + 1)⁻¹ *
                     ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0 + 1)⁻¹) * d0x p)
                 (fun p => -(((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0 + 1)⁻¹ *
                     ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0 + 1)⁻¹) * d0y p)
                 (fun p => -(((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0 + 1)⁻¹ *
                     ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0 + 1)⁻¹) * d0z p)
                 (fun p => -(((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2 + 1)⁻¹ *
                     ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2 + 1)⁻¹) * d2x p)
                 (fun p => -(((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2 + 1)⁻¹ *
                     ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2 + 1)⁻¹) * d2y p)
                 (fun p => -(((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2 + 1)⁻¹ *
                     ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2 *
                     (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2 + 1)⁻¹) * d2z p)
                 d02x d02y d02z
  heta_ne  : ∀ p, B p →
               (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c0 *
                 (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c0 + 1 ≠ 0 ∧
               (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).h.c2 *
                 (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).lam.c2 + 1 ≠ 0
  eta      : T3A3Ex m3.eta B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).eta.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).eta.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).eta.c02)
  u2vyg    : T3A3Ex m3.u2vyg B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).u2vyg.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).u2vyg.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).u2vyg.c02)
  yGL      : T3A3Ex m3.yGL B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).yGL.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).yGL.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).yGL.c02)
  term     : T3A3Ex m3.term B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).term.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).term.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).term.c02)
  midM     : T3A3Ex m3.midM B Δ02
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).midM.c0)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).midM.c2)
               (fun p => (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ LG UG VG).midM.c02)

private lemma buildMidM3A3V7_y_ok {y3 : T3A3} {cp : CP}
    (h : (buildMidM3A3V7 y3 cp).midM.Ok) : y3.Ok :=
  T3A3.ok_scaleBall
    (T3A3.ok_add
      (T3A3.ok_mul
        (T3A3.ok_scaleBall (T3A3.ok_add (T3A3.ok_addConst (T3A3.ok_mul h).2)).1)).1).1

private lemma evalMidM4Bot2A3V7_y4_ok {m3 : MidM3A3V7} {y4 : T4A3} {cp : CP}
    (h1 : (evalMidM4Bot2A3V7 m3 y4 cp).1.Ok)
    (h2 : (evalMidM4Bot2A3V7 m3 y4 cp).2.Ok) : y4.Ok := by
  dsimp only [evalMidM4Bot2A3V7] at h1 h2
  have hb := (T4A3.ok_mulBot2C h1 h2).1
  have h_h := (T4A3.ok_mul (T4A3.ok_addConst (T4A3.ok_inv hb))).1
  have h_yg := T4A3.ok_scaleBall h_h
  exact (T4A3.ok_mul h_yg).1

set_option maxHeartbeats 800000 in
private lemma buildMidM3A3V7_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {y3 : T3A3} {B : ℝ × ℝ × ℝ → Prop} {Δ02 y0 y2 y02 : ℝ × ℝ × ℝ → ℝ}
    (hy3 : T3A3Ex y3 B Δ02 y0 y2 y02)
    (hok : (buildMidM3A3V7 y3 cp).midM.Ok) :
    MidM3A3Sound (buildMidM3A3V7 y3 cp) B Δ02 y0 y2 y02 c.LG c.UG c.VG := by
  dsimp only [buildMidM3A3V7] at hok
  have hm_eta_term := T3A3.ok_mul hok
  have hm_eta_ok := hm_eta_term.1
  have hm_term_ok := hm_eta_term.2
  have hm_term_a := T3A3.ok_add (T3A3.ok_addConst hm_term_ok)
  have hm_t1 := hm_term_a.1
  have hm_t2 := T3A3.ok_add hm_term_a.2
  have hm_t3 := hm_t2.1
  have hm_t4 := hm_t2.2
  have hm_yGL_inv := T3A3.ok_mul (T3A3.ok_scaleBall hm_t1)
  have hm_yGL_ok := hm_yGL_inv.1
  have hm_inv1pg_ok := hm_yGL_inv.2
  have hm_g2_u2 := T3A3.ok_mul (T3A3.ok_scaleBall hm_t3)
  have hm_u2vyg_ok := hm_g2_u2.2
  have hm_gl_ok := T3A3.ok_scaleBall hm_t4
  have hm_eta_hl_mul := T3A3.ok_addConst (T3A3.ok_inv hm_eta_ok)
  have hm_eta_hl := T3A3.ok_mul hm_eta_hl_mul
  have hm_h_ok := hm_eta_hl.1
  have hm_lam_ok := hm_eta_hl.2
  have hm_lam_a := T3A3.ok_add (T3A3.ok_addConst hm_lam_ok)
  have hm_h2_ok := T3A3.ok_scaleBall hm_lam_a.2
  have hm_yg_ok := T3A3.ok_scaleBall hm_h_ok
  have hm_gam_ok := (T3A3.ok_mul hm_yg_ok).2
  have hm_gam2_ok := T3A3.ok_sqrt hm_gam_ok
  have hm_sq_ok := T3A3.ok_oneSub hm_gam2_ok
  have hm_lam_add_ok := T3A3.ok_addConst hm_lam_ok
  have hm_yGL_a := T3A3.ok_add hm_yGL_ok
  rcases hy3.ex with ⟨y0x, y0y, y0z, y2x, y2y, y2z, y02x, y02y, y02z, hy3s⟩
  have sg2 := (hy3s.sq hm_sq_ok.1.1 hm_sq_ok.1.2.1 hm_sq_ok.1.2.2
    hm_sq_ok.2.1.1 hm_sq_ok.2.1.2.1 hm_sq_ok.2.1.2.2
    hm_sq_ok.2.2.1 hm_sq_ok.2.2.2.1 hm_sq_ok.2.2.2.2).oneSub
    hm_gam2_ok.1.1 hm_gam2_ok.1.2.1 hm_gam2_ok.1.2.2
    hm_gam2_ok.2.1.1 hm_gam2_ok.2.1.2.1 hm_gam2_ok.2.1.2.2
    hm_gam2_ok.2.2.1 hm_gam2_ok.2.2.2.1 hm_gam2_ok.2.2.2.2
  have sgs := sg2.sqrt hm_gam_ok.1.1 hm_gam_ok.1.2.1 hm_gam_ok.1.2.2
    hm_gam_ok.2.1.1 hm_gam_ok.2.1.2.1 hm_gam_ok.2.1.2.2
    hm_gam_ok.2.2.1 hm_gam_ok.2.2.2.1 hm_gam_ok.2.2.2.2
  have sg := sgs.2.1
  have sinv02 := sgs.2.2
  have s1g_inv := (sg.addConst b1_contains).inv
    hm_inv1pg_ok.1.1 hm_inv1pg_ok.1.2.1 hm_inv1pg_ok.1.2.2
    hm_inv1pg_ok.2.1.1 hm_inv1pg_ok.2.1.2.1 hm_inv1pg_ok.2.1.2.2
    hm_inv1pg_ok.2.2.1 hm_inv1pg_ok.2.2.2.1 hm_inv1pg_ok.2.2.2.2
  have s1g := s1g_inv.2
  have syg := hy3s.mul sg hm_yg_ok.1.1 hm_yg_ok.1.2.1 hm_yg_ok.1.2.2
    hm_yg_ok.2.1.1 hm_yg_ok.2.1.2.1 hm_yg_ok.2.1.2.2
    hm_yg_ok.2.2.1 hm_yg_ok.2.2.2.1 hm_yg_ok.2.2.2.2
  have sh := syg.scaleBall b2_contains hm_h_ok.1.1 hm_h_ok.1.2.1 hm_h_ok.1.2.2
    hm_h_ok.2.1.1 hm_h_ok.2.1.2.1 hm_h_ok.2.1.2.2
    hm_h_ok.2.2.1 hm_h_ok.2.2.2.1 hm_h_ok.2.2.2.2
  have sh2 := sh.sq hm_h2_ok.1.1 hm_h2_ok.1.2.1 hm_h2_ok.1.2.2
    hm_h2_ok.2.1.1 hm_h2_ok.2.1.2.1 hm_h2_ok.2.1.2.2
    hm_h2_ok.2.2.1 hm_h2_ok.2.2.2.1 hm_h2_ok.2.2.2.2
  have slam := ((sh.scaleBall hcp.UG hm_lam_a.1.1.1 hm_lam_a.1.1.2.1 hm_lam_a.1.1.2.2
      hm_lam_a.1.2.1.1 hm_lam_a.1.2.1.2.1 hm_lam_a.1.2.1.2.2
      hm_lam_a.1.2.2.1 hm_lam_a.1.2.2.2.1 hm_lam_a.1.2.2.2.2).add
    (sh2.scaleBall hcp.VG hm_lam_a.2.1.1 hm_lam_a.2.1.2.1 hm_lam_a.2.1.2.2
      hm_lam_a.2.2.1.1 hm_lam_a.2.2.1.2.1 hm_lam_a.2.2.1.2.2
      hm_lam_a.2.2.2.1 hm_lam_a.2.2.2.2.1 hm_lam_a.2.2.2.2.2)
    hm_lam_add_ok.1.1 hm_lam_add_ok.1.2.1 hm_lam_add_ok.1.2.2
    hm_lam_add_ok.2.1.1 hm_lam_add_ok.2.1.2.1 hm_lam_add_ok.2.1.2.2
    hm_lam_add_ok.2.2.1 hm_lam_add_ok.2.2.2.1 hm_lam_add_ok.2.2.2.2).addConst hcp.LG
  have seta_inv := ((sh.mul slam hm_eta_hl_mul.1.1 hm_eta_hl_mul.1.2.1 hm_eta_hl_mul.1.2.2
      hm_eta_hl_mul.2.1.1 hm_eta_hl_mul.2.1.2.1 hm_eta_hl_mul.2.1.2.2
      hm_eta_hl_mul.2.2.1 hm_eta_hl_mul.2.2.2.1 hm_eta_hl_mul.2.2.2.2).addConst b1_contains).inv
    hm_eta_ok.1.1 hm_eta_ok.1.2.1 hm_eta_ok.1.2.2
    hm_eta_ok.2.1.1 hm_eta_ok.2.1.2.1 hm_eta_ok.2.1.2.2
    hm_eta_ok.2.2.1 hm_eta_ok.2.2.2.1 hm_eta_ok.2.2.2.2
  have seta := seta_inv.2
  have eg2 : T3A3Ex (T3A3.oneSub (T3A3.sq y3)) B Δ02 _ _ _ := ⟨_, _, _, _, _, _, _, _, _, sg2⟩
  have eg : T3A3Ex (T3A3.sqrt (T3A3.oneSub (T3A3.sq y3))).1 B Δ02 _ _ _ := ⟨_, _, _, _, _, _, _, _, _, sg⟩
  have e1g : T3A3Ex (T3A3.inv ((T3A3.sqrt (T3A3.oneSub (T3A3.sq y3))).1.addConst b1)) B Δ02 _ _ _ :=
    ⟨_, _, _, _, _, _, _, _, _, s1g⟩
  have eyg : T3A3Ex (T3A3.mul y3 (T3A3.sqrt (T3A3.oneSub (T3A3.sq y3))).1) B Δ02 _ _ _ :=
    ⟨_, _, _, _, _, _, _, _, _, syg⟩
  have eh : T3A3Ex (T3A3.scaleBall (T3A3.mul y3 (T3A3.sqrt (T3A3.oneSub (T3A3.sq y3))).1) b2) B Δ02 _ _ _ :=
    ⟨_, _, _, _, _, _, _, _, _, sh⟩
  have elam : T3A3Ex ((T3A3.add (T3A3.scaleBall _ cp.UG) (T3A3.scaleBall _ cp.VG)).addConst cp.LG) B Δ02 _ _ _ :=
    ⟨_, _, _, _, _, _, _, _, _, slam⟩
  have eeta : T3A3Ex (T3A3.inv _) B Δ02 _ _ _ := ⟨_, _, _, _, _, _, _, _, _, seta⟩
  have egl := eg.mul elam hm_gl_ok
  have eyGL := (hy3.scaleBall hcp.LGp1 hm_yGL_a.1).add egl hm_yGL_ok
  have eu2vyg := (eyg.scaleBall hcp.twoVG (T3A3.ok_addConst hm_u2vyg_ok)).addConst hcp.UG
  have ep1 := (eyGL.mul e1g (T3A3.ok_scaleBall hm_t1)).scaleBall b2_contains hm_t1
  have ep2 := (eg2.mul eu2vyg (T3A3.ok_scaleBall hm_t3)).scaleBall bm4_contains hm_t3
  have egl4 := egl.scaleBall hcp.fourLG hm_t4
  have eterm := (ep1.add (ep2.add egl4 hm_term_a.2) (T3A3.ok_addConst hm_term_ok)).addConst bm2_contains
  have emidM := eeta.mul eterm hok
  exact
    { y := hy3
      gamma2 := eg2
      gammaInv := ⟨_, _, _, _, _, _, _, _, _, _, _, _, sg, sinv02,
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      hg0 := fun p hp => (sgs.1 p hp).1
      hg2 := fun p hp => (sgs.1 p hp).2.1
      hgs02 := fun p hp => (sgs.1 p hp).2.2
      gamma := eg
      inv1pgInv := ⟨_, _, _, _, _, _, _, _, _, s1g⟩
      h1pg_ne := s1g_inv.1
      inv1pg := e1g
      h := eh
      lam := elam
      etaInv := ⟨_, _, _, _, _, _, _, _, _, seta⟩
      heta_ne := seta_inv.1
      eta := eeta
      u2vyg := eu2vyg
      yGL := eyGL
      term := eterm
      midM := emidM }

private lemma T4A3Sound.congr {a : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012 f1' f01' f12' f012'
     f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z : ℝ × ℝ × ℝ → ℝ}
    (ha : T4A3Sound a B Δ01 Δ12 Δ02 f0 f2 f1 f01 f12 f012
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z)
    (h1 : ∀ p, B p → f1 p = f1' p) (h01 : ∀ p, B p → f01 p = f01' p)
    (h12 : ∀ p, B p → f12 p = f12' p) (h012 : ∀ p, B p → f012 p = f012' p) :
    T4A3Sound a B Δ01 Δ12 Δ02 f0 f2 f1' f01' f12' f012'
      f1x f1y f1z f01x f01y f01z f12x f12y f12z f012x f012y f012z where
  c1   := ha.c1.congr h1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  c01  := ha.c01.congr h01 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  c12  := ha.c12.congr h12 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  c012 := ha.c012.congr h012 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  r01  := fun p hp => by rw [← h1 p hp, ← h01 p hp]; exact ha.r01 p hp
  r12  := fun p hp => by rw [← h1 p hp, ← h12 p hp]; exact ha.r12 p hp
  r012 := fun p hp => by rw [← h12 p hp, ← h01 p hp, ← h012 p hp]; exact ha.r012 p hp

private lemma mul_r01 {a0 a1 a01 b0 b1 b01 d : ℝ}
    (ha : a1 - a0 = a01 * d) (hb : b1 - b0 = b01 * d) :
    a1 * b1 - a0 * b0 = (a0 * b01 + a01 * b1) * d := by
  linear_combination a0 * hb + b1 * ha

private lemma buildMidM3R_c0_eq (y : T3R) (LG UG VG : ℝ) :
    let c3 := buildMidM3R y LG UG VG
    c3.gamma.c0 = Real.sqrt (1 - y.c0 * y.c0) ∧
    c3.inv1pg.c0 = (c3.gamma.c0 + 1)⁻¹ ∧
    c3.u2vyg.c0 = (y.c0 * c3.gamma.c0) * (2 * VG) + UG ∧
    c3.u2vyg.c2 = (y.c2 * c3.gamma.c2) * (2 * VG) + UG ∧
    c3.yGL.c0 = y.c0 * (LG + 1) + c3.gamma.c0 * c3.lam.c0 ∧
    c3.term.c0 =
      ((c3.yGL.c0 * c3.inv1pg.c0) * 2 +
        ((c3.gamma2.c0 * c3.u2vyg.c0) * (-4) +
          (c3.gamma.c0 * c3.lam.c0) * (4 * LG))) + (-2) ∧
    c3.term.c2 =
      ((c3.yGL.c2 * c3.inv1pg.c2) * 2 +
        ((c3.gamma2.c2 * c3.u2vyg.c2) * (-4) +
          (c3.gamma.c2 * c3.lam.c2) * (4 * LG))) + (-2) := by
  dsimp only [buildMidM3R, T3R.addConst, T3R.add, T3R.scale, T3R.mul, T3R.inv,
    T3R.sqrt, T3R.oneSub, T3R.sq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
private lemma evalMidM4Bot2A3V7_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {m3 : MidM3A3V7} {y4 : T4A3} {B : ℝ × ℝ × ℝ → Prop}
    {Δ01 Δ12 Δ02 y0 y2 y02 y1 y01 y12 y012 : ℝ × ℝ × ℝ → ℝ}
    (hΔ : ∀ p, B p → Δ02 p = Δ01 p + Δ12 p)
    (hm3 : MidM3A3Sound m3 B Δ02 y0 y2 y02 c.LG c.UG c.VG)
    (hy4 : T4A3Ex y4 B Δ01 Δ12 Δ02 y0 y2 y1 y01 y12 y012)
    (h12 : (evalMidM4Bot2A3V7 m3 y4 cp).1.Ok)
    (h012 : (evalMidM4Bot2A3V7 m3 y4 cp).2.Ok) :
    A3Ex (evalMidM4Bot2A3V7 m3 y4 cp).1 B
      (fun p => (evalMidM4Bot2R (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG)
        ⟨y1 p, y01 p, y12 p, y012 p⟩ c.LG c.UG c.VG).1) ∧
    A3Ex (evalMidM4Bot2A3V7 m3 y4 cp).2 B
      (fun p => (evalMidM4Bot2R (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG)
        ⟨y1 p, y01 p, y12 p, y012 p⟩ c.LG c.UG c.VG).2) := by
  dsimp only [evalMidM4Bot2A3V7] at h12 h012 ⊢
  have hm_eta_term := T4A3.ok_mulBot2C h12 h012
  have hm_eta_ok := hm_eta_term.1
  have hm_term12_ok := hm_eta_term.2.1
  have hm_term012_ok := hm_eta_term.2.2
  have hm_term12_a := A3.ok_add hm_term12_ok
  have hm_term12_b := A3.ok_add hm_term12_a.2
  have hm_term012_a := A3.ok_add hm_term012_ok
  have hm_term012_b := A3.ok_add hm_term012_a.2
  have hm_p1_12 := A3.ok_scaleBall hm_term12_a.1
  have hm_p1_012 := A3.ok_scaleBall hm_term012_a.1
  have hm_p2_12 := A3.ok_scaleBall hm_term12_b.1
  have hm_p2_012 := A3.ok_scaleBall hm_term012_b.1
  have hm_gl12 := A3.ok_scaleBall hm_term12_b.2
  have hm_gl012 := A3.ok_scaleBall hm_term012_b.2
  have hm_eta_hl := T4A3.ok_mul (T4A3.ok_addConst (T4A3.ok_inv hm_eta_ok))
  have hm_h_ok := hm_eta_hl.1
  have hm_lam_ok := hm_eta_hl.2
  have hm_lam_a := T4A3.ok_add (T4A3.ok_addConst hm_lam_ok)
  have hm_h2_ok := T4A3.ok_scaleBall hm_lam_a.2
  have hm_yg_ok := T4A3.ok_scaleBall hm_h_ok
  have hm_gam_ok := (T4A3.ok_mul hm_yg_ok).2
  have hm_gam2_ok := T4A3.ok_sqrt hm_gam_ok
  have hm_sq_ok := T4A3.ok_oneSub hm_gam2_ok
  have hm_yGL_ok := (T4A3.ok_mulBot2C hm_p1_12 hm_p1_012).1
  have hm_u2vyg_ok := (T4A3.ok_mulBot2 hm_p2_12 hm_p2_012).2
  have hm_gl_ok : (T4A3.mul m3.gamma _ m3.lam _).Ok :=
    ⟨(T4A3.ok_add hm_yGL_ok).2.1, (T4A3.ok_add hm_yGL_ok).2.2.1, hm_gl12, hm_gl012⟩
  have hm_inv1pg_ok : (T4A3.invBot2 (T4A3.addConst _ b1) m3.inv1pg).1.Ok ∧
      (T4A3.invBot2 (T4A3.addConst _ b1) m3.inv1pg).2.Ok :=
    ⟨(T4A3.ok_mulBot2C hm_p1_12 hm_p1_012).2.1, (T4A3.ok_mulBot2C hm_p1_12 hm_p1_012).2.2⟩
  let c3 : ℝ × ℝ × ℝ → MidM3R := fun p => buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG
  let y4R : ℝ × ℝ × ℝ → T4R := fun p => ⟨y1 p, y01 p, y12 p, y012 p⟩
  let g2R : ℝ × ℝ × ℝ → T4R := fun p => T4R.oneSub (T4R.sq (c3 p).y (y4R p))
  let gR : ℝ × ℝ × ℝ → T4R := fun p => T4R.sqrt (g2R p) (c3 p).gamma (c3 p).inv02Gam
  let inv1pgR : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => T4R.invBot2 (T4R.addConst (gR p) 1) (c3 p).inv1pg
  let ygR : ℝ × ℝ × ℝ → T4R := fun p => T4R.mul (c3 p).y (y4R p) (c3 p).gamma (gR p)
  let hR : ℝ × ℝ × ℝ → T4R := fun p => T4R.scale (ygR p) 2
  let h2R : ℝ × ℝ × ℝ → T4R := fun p => T4R.sq (c3 p).h (hR p)
  let lamR : ℝ × ℝ × ℝ → T4R := fun p =>
    T4R.addConst (T4R.add (T4R.scale (hR p) c.UG) (T4R.scale (h2R p) c.VG)) c.LG
  let glR : ℝ × ℝ × ℝ → T4R := fun p => T4R.mul (c3 p).gamma (gR p) (c3 p).lam (lamR p)
  let yGLR : ℝ × ℝ × ℝ → T4R := fun p => T4R.add (T4R.scale (y4R p) (c.LG + 1)) (glR p)
  let u2R : ℝ × ℝ × ℝ → T4R := fun p => T4R.addConst (T4R.scale (ygR p) (2 * c.VG)) c.UG
  let p1R : ℝ × ℝ × ℝ → ℝ × ℝ := fun p =>
    T4R.mulBot2C (c3 p).yGL (yGLR p) (c3 p).inv1pg.c2 (inv1pgR p).1 (inv1pgR p).2
  let p2R : ℝ × ℝ × ℝ → ℝ × ℝ := fun p =>
    T4R.mulBot2C (c3 p).gamma2 (g2R p) (c3 p).u2vyg.c2 (u2R p).c12 (u2R p).c012
  have sg2 := (hy4.sq hΔ hm3.y hm_sq_ok).oneSub hm_gam2_ok
  rcases hm3.gammaInv with ⟨g2_0x, g2_0y, g2_0z, g2_2x, g2_2y, g2_2z, g02x, g02y, g02z,
    inv02x, inv02y, inv02z, hsg3, hsinv02, hix, hiy, hiz⟩
  have hinv02' : A3Sound m3.inv02Gam B
      (fun p => (Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹)
      (fun p => -(((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹) *
        ((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹)) *
        ((2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0x p +
         (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2x p))
      (fun p => -(((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹) *
        ((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹)) *
        ((2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0y p +
         (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2y p))
      (fun p => -(((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹) *
        ((Real.sqrt (1 - y0 p * y0 p) + Real.sqrt (1 - y2 p * y2 p))⁻¹)) *
        ((2 * Real.sqrt (1 - y0 p * y0 p))⁻¹ * g2_0z p +
         (2 * Real.sqrt (1 - y2 p * y2 p))⁻¹ * g2_2z p)) :=
    hsinv02.congr (fun _ _ => rfl) (fun p _ => hix p) (fun p _ => hiy p) (fun p _ => hiz p)
  rcases sg2.ex with ⟨f1x, f1y, f1z, f01x, f01y, f01z, f12x, f12y, f12z, f012x, f012y, f012z, sg2s⟩
  have sgs := T4A3Sound.sqrt hΔ hsg3 hinv02' sg2s hm3.hg0 hm3.hg2 hm3.hgs02
    hm_gam_ok.1.1 hm_gam_ok.1.2.1 hm_gam_ok.1.2.2
    hm_gam_ok.2.1.1 hm_gam_ok.2.1.2.1 hm_gam_ok.2.1.2.2
    hm_gam_ok.2.2.1.1 hm_gam_ok.2.2.1.2.1 hm_gam_ok.2.2.1.2.2
    hm_gam_ok.2.2.2.1 hm_gam_ok.2.2.2.2.1 hm_gam_ok.2.2.2.2.2
  have sg4s := T4A3Sound.congr
    (f1' := fun p => (gR p).c1) (f01' := fun p => (gR p).c01)
    (f12' := fun p => (gR p).c12) (f012' := fun p => (gR p).c012)
    sgs.2
    (fun _ _ => rfl)
    (fun _ _ => div_eq_mul_inv _ _)
    (fun _ _ => div_eq_mul_inv _ _)
    (fun _ _ => by simp only [div_eq_mul_inv]; rfl)
  have sg4 : T4A3Ex (T4A3.sqrt _ m3.gamma m3.inv02Gam) B Δ01 Δ12 Δ02
      (fun p => (c3 p).gamma.c0) (fun p => (c3 p).gamma.c2)
      (fun p => (gR p).c1) (fun p => (gR p).c01) (fun p => (gR p).c12) (fun p => (gR p).c012) :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, sg4s⟩
  rcases hm3.inv1pgInv with ⟨i0x, i0y, i0z, i2x, i2y, i2z, i02x, i02y, i02z, hsi3⟩
  have sinv1pg := T4A3.invBot2_sound hΔ
    (by simpa only [buildMidM3R, T3R.inv, T3R.addConst, T3R.sqrt, T3R.oneSub, T3R.sq] using hsi3)
    (sg4s.addConst b1_contains)
    (fun p hp => (hm3.h1pg_ne p hp).1) (fun p hp => (hm3.h1pg_ne p hp).2)
    hm_inv1pg_ok.1.1 hm_inv1pg_ok.1.2.1 hm_inv1pg_ok.1.2.2
    hm_inv1pg_ok.2.1 hm_inv1pg_ok.2.2.1 hm_inv1pg_ok.2.2.2
  have syg := T4A3Ex.mul hΔ hm3.y hy4 hm3.gamma sg4 hm_yg_ok
  have sh := syg.scaleBall b2_contains hm_h_ok
  have sh2 := T4A3Ex.sq hΔ hm3.h sh hm_h2_ok
  have slam := ((sh.scaleBall hcp.UG hm_lam_a.1).add
    (sh2.scaleBall hcp.VG hm_lam_a.2) (T4A3.ok_addConst hm_lam_ok)).addConst hcp.LG
  rcases hm3.etaInv with ⟨e0x, e0y, e0z, e2x, e2y, e2z, e02x, e02y, e02z, hse3⟩
  rcases (T4A3Ex.mul hΔ hm3.h sh hm3.lam slam (T4A3.ok_addConst (T4A3.ok_inv hm_eta_ok))).addConst b1_contains |>.ex with
    ⟨hl1x, hl1y, hl1z, hl01x, hl01y, hl01z, hl12x, hl12y, hl12z, hl012x, hl012y, hl012z, shl⟩
  have seta_s := T4A3Sound.inv hΔ
    (by simpa only [buildMidM3R, T3R.addConst, T3R.add, T3R.scale, T3R.mul,
      T3R.inv, T3R.sqrt, T3R.oneSub, T3R.sq] using hse3)
    shl (fun p hp => (hm3.heta_ne p hp).1) (fun p hp => (hm3.heta_ne p hp).2)
    hm_eta_ok.1.1 hm_eta_ok.1.2.1 hm_eta_ok.1.2.2
    hm_eta_ok.2.1.1 hm_eta_ok.2.1.2.1 hm_eta_ok.2.1.2.2
    hm_eta_ok.2.2.1.1 hm_eta_ok.2.2.1.2.1 hm_eta_ok.2.2.1.2.2
    hm_eta_ok.2.2.2.1 hm_eta_ok.2.2.2.2.1 hm_eta_ok.2.2.2.2.2
  have seta : T4A3Ex (T4A3.inv _ m3.eta) B Δ01 Δ12 Δ02
      (fun p => (c3 p).eta.c0) (fun p => (c3 p).eta.c2)
      (fun p => (T4R.inv (T4R.addConst (T4R.mul (c3 p).h (hR p) (c3 p).lam (lamR p)) 1) (c3 p).eta).c1)
      (fun p => (T4R.inv (T4R.addConst (T4R.mul (c3 p).h (hR p) (c3 p).lam (lamR p)) 1) (c3 p).eta).c01)
      (fun p => (T4R.inv (T4R.addConst (T4R.mul (c3 p).h (hR p) (c3 p).lam (lamR p)) 1) (c3 p).eta).c12)
      (fun p => (T4R.inv (T4R.addConst (T4R.mul (c3 p).h (hR p) (c3 p).lam (lamR p)) 1) (c3 p).eta).c012) :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, seta_s.2⟩
  have sgl := T4A3Ex.mul hΔ hm3.gamma sg4 hm3.lam slam hm_gl_ok
  have syGL := (hy4.scaleBall hcp.LGp1 (T4A3.ok_add hm_yGL_ok).1).add sgl hm_yGL_ok
  rcases syg.ex with ⟨yg1x, yg1y, yg1z, yg01x, yg01y, yg01z, yg12x, yg12y, yg12z, yg012x, yg012y, yg012z, sygs⟩
  have hm_u2_b2 := T4A3.ok_addConst_bot2 hm_u2vyg_ok
  have su2_12 : A3Ex (T4A3.addConst (T4A3.scaleBall _ cp.twoVG) cp.UG).c12 B
      (fun p => (u2R p).c12) :=
    ⟨_, _, _, sygs.c12.scaleBall hcp.twoVG hm_u2_b2.1.1 hm_u2_b2.1.2.1 hm_u2_b2.1.2.2⟩
  have su2_012 : A3Ex (T4A3.addConst (T4A3.scaleBall _ cp.twoVG) cp.UG).c012 B
      (fun p => (u2R p).c012) :=
    ⟨_, _, _, sygs.c012.scaleBall hcp.twoVG hm_u2_b2.2.1 hm_u2_b2.2.2.1 hm_u2_b2.2.2.2⟩
  rcases hm3.u2vyg.ex with ⟨_, _, _, u2_2x, u2_2y, u2_2z, _, _, _, hu2_s⟩
  have su2_c2 : A3Ex m3.u2vyg.c2 B (fun p => (c3 p).u2vyg.c2) := ⟨_, _, _, hu2_s.c2⟩
  have hinv1pg_r01 : ∀ p, B p →
      ((gR p).c1 + 1)⁻¹ - (c3 p).inv1pg.c0 =
        (-(gR p).c01 * (c3 p).inv1pg.c0 * ((gR p).c1 + 1)⁻¹) * Δ01 p := by
    intro p hp
    have hf1 := sinv1pg.1 p hp
    have hf0 := (hm3.h1pg_ne p hp).1
    have hr := (sg4s.addConst b1_contains).r01 p hp
    have hceq := buildMidM3R_c0_eq ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG
    have hgam0 : (c3 p).gamma.c0 = Real.sqrt (⟨y0 p, y2 p, y02 p⟩ : T3R).sq.oneSub.c0 := rfl
    have hf0' : (c3 p).gamma.c0 + 1 ≠ 0 := by
      simpa only [c3, hceq.1] using hf0
    have hc0 : (c3 p).inv1pg.c0 = ((c3 p).gamma.c0 + 1)⁻¹ := hceq.2.1
    rw [hc0]
    field_simp [hf0', hf1] at hr ⊢
    rw [hgam0]
    linear_combination -hr
  have sp1 := T4A3Ex.mulBot2C hΔ hm3.yGL syGL
    (by rcases hm3.inv1pg.ex with ⟨_, _, _, f2x, f2y, f2z, _, _, _, hi⟩; exact ⟨_, _, _, hi.c2⟩)
    ⟨_, _, _, sinv1pg.2.1⟩ ⟨_, _, _, sinv1pg.2.2.1⟩
    (g0 := fun p => (c3 p).inv1pg.c0)
    (g1 := fun p => ((gR p).c1 + 1)⁻¹)
    (g01 := fun p => -(gR p).c01 * (c3 p).inv1pg.c0 * ((gR p).c1 + 1)⁻¹)
    hinv1pg_r01
    sinv1pg.2.2.2.1 sinv1pg.2.2.2.2
    hm_p1_12 hm_p1_012
  have hy0_eq : ∀ p, (c3 p).y.c0 = y0 p := fun _ => rfl
  have hy2_eq : ∀ p, (c3 p).y.c2 = y2 p := fun _ => rfl
  have hu2_r01 : ∀ p, B p →
      (u2R p).c1 - (c3 p).u2vyg.c0 = (u2R p).c01 * Δ01 p := by
    intro p hp
    have hr := sygs.r01 p hp
    have hc0 := (buildMidM3R_c0_eq ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).2.2.1
    dsimp only [c3, u2R, ygR, T4R.addConst, T4R.scale, T4R.mul] at hc0 ⊢
    rw [hc0]
    rw [hy0_eq p]
    linear_combination (2 * c.VG) * hr
  have sp2 := T4A3Ex.mulBot2C hΔ hm3.gamma2 sg2 su2_c2 su2_12 su2_012
    (g0 := fun p => (c3 p).u2vyg.c0)
    (g1 := fun p => (u2R p).c1)
    (g01 := fun p => (u2R p).c01)
    hu2_r01
    (fun p hp => by
      have hr := sygs.r12 p hp
      have hc2 := (buildMidM3R_c0_eq ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).2.2.2.1
      dsimp only [c3, u2R, ygR, T4R.addConst, T4R.scale, T4R.mul] at hc2 ⊢
      rw [hc2]
      linear_combination (2 * c.VG) * hr)
    (fun p hp => by
      have hr := sygs.r012 p hp
      dsimp only [u2R, ygR, T4R.addConst, T4R.scale, T4R.mul]
      rw [hy0_eq p]
      linear_combination (2 * c.VG) * hr)
    hm_p2_12 hm_p2_012
  rcases sgl.ex with ⟨_, _, _, _, _, _, f12x, f12y, f12z, f012x, f012y, f012z, sgls⟩
  have sgl12 : A3Ex _ B (fun p => (glR p).c12) := ⟨_, _, _, sgls.c12⟩
  have sgl012 : A3Ex _ B (fun p => (glR p).c012) := ⟨_, _, _, sgls.c012⟩
  have sterm12 := (sp1.1.scaleBall b2_contains hm_term12_a.1).add
    ((sp2.1.scaleBall bm4_contains hm_term12_b.1).add
      (sgl12.scaleBall hcp.fourLG hm_term12_b.2) hm_term12_a.2) hm_term12_ok
  have sterm012 := (sp1.2.1.scaleBall b2_contains hm_term012_a.1).add
    ((sp2.2.1.scaleBall bm4_contains hm_term012_b.1).add
      (sgl012.scaleBall hcp.fourLG hm_term012_b.2) hm_term012_a.2) hm_term012_ok
  rcases hm3.term.ex with ⟨_, _, _, f2x, f2y, f2z, _, _, _, hterm_s⟩
  have sterm_c2 : A3Ex m3.term.c2 B (fun p => (c3 p).term.c2) := ⟨_, _, _, hterm_s.c2⟩
  rcases syGL.ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, syGLs⟩
  rcases sg2.ex with ⟨_, _, _, _, _, _, _, _, _, _, _, _, sg2s'⟩
  let p1_1 : ℝ × ℝ × ℝ → ℝ := fun p => (yGLR p).c1 * ((gR p).c1 + 1)⁻¹
  let p1_01 : ℝ × ℝ × ℝ → ℝ := fun p =>
    (c3 p).yGL.c0 * (-(gR p).c01 * (c3 p).inv1pg.c0 * ((gR p).c1 + 1)⁻¹) +
      (yGLR p).c01 * ((gR p).c1 + 1)⁻¹
  let p2_1 : ℝ × ℝ × ℝ → ℝ := fun p => (g2R p).c1 * (u2R p).c1
  let p2_01 : ℝ × ℝ × ℝ → ℝ := fun p =>
    (c3 p).gamma2.c0 * (u2R p).c01 + (g2R p).c01 * (u2R p).c1
  have hc3_y0 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).y.c0 = y0 p := fun _ => rfl
  have hc3_y2 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).y.c2 = y2 p := fun _ => rfl
  have hc3_g2_0 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma2.c0 = 1 - y0 p * y0 p :=
    fun _ => rfl
  have hc3_g2_2 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma2.c2 = 1 - y2 p * y2 p :=
    fun _ => rfl
  have hc3_i0 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).inv1pg.c0 =
      (Real.sqrt (1 - y0 p * y0 p) + 1)⁻¹ := fun _ => rfl
  have hc3_i2 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).inv1pg.c2 =
      (Real.sqrt (1 - y2 p * y2 p) + 1)⁻¹ := fun _ => rfl
  have hc3_yGL_0 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).yGL.c0 =
      y0 p * (c.LG + 1) +
        (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma.c0 *
          (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).lam.c0 := fun _ => rfl
  have hc3_yGL_2 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).yGL.c2 =
      y2 p * (c.LG + 1) +
        (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma.c2 *
          (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).lam.c2 := fun _ => rfl
  have hc3_u2_0 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).u2vyg.c0 =
      y0 p * (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma.c0 * (2 * c.VG) + c.UG :=
    fun _ => rfl
  have hc3_u2_2 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).u2vyg.c2 =
      y2 p * (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma.c2 * (2 * c.VG) + c.UG :=
    fun _ => rfl
  have hc3_t0 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).term.c0 =
      ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).yGL.c0 *
          (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).inv1pg.c0) * 2 +
        ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma2.c0 *
            (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).u2vyg.c0 * (-4) +
          (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma.c0 *
            (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).lam.c0 * (4 * c.LG)) + (-2) :=
    fun _ => rfl
  have hc3_t2 : ∀ p, (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).term.c2 =
      ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).yGL.c2 *
          (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).inv1pg.c2) * 2 +
        ((buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma2.c2 *
            (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).u2vyg.c2 * (-4) +
          (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).gamma.c2 *
            (buildMidM3R ⟨y0 p, y2 p, y02 p⟩ c.LG c.UG c.VG).lam.c2 * (4 * c.LG)) + (-2) :=
    fun _ => rfl
  have hres := T4A3Ex.mulBot2C hΔ hm3.eta seta sterm_c2 sterm12 sterm012
    (g0 := fun p => (c3 p).term.c0)
    (g1 := fun p => (p1_1 p * 2 + (p2_1 p * (-4) + (glR p).c1 * (4 * c.LG))) + (-2))
    (g01 := fun p => p1_01 p * 2 + (p2_01 p * (-4) + (glR p).c01 * (4 * c.LG)))
    (g2 := fun p => (c3 p).term.c2)
    (fun p hp => by
      have hp1 := mul_r01 (syGLs.r01 p hp) (hinv1pg_r01 p hp)
      have hp2 := mul_r01 (sg2s'.r01 p hp) (hu2_r01 p hp)
      have hgl_r := sgls.r01 p hp
      dsimp only [p1_1, p2_1, p1_01, p2_01, c3, yGLR, glR, u2R, g2R, lamR, h2R, hR, ygR, y4R,
        T4R.addConst, T4R.oneSub, T4R.add, T4R.scale, T4R.mul, T4R.sq, T3R.oneSub, T3R.sq] at hp1 hp2 hgl_r ⊢
      simp only [hc3_t0 p, hc3_yGL_0 p, hc3_g2_0 p, hc3_i0 p, hc3_u2_0 p, hc3_y0 p] at hp1 hp2 hgl_r ⊢
      linear_combination 2 * hp1 + (-4) * hp2 + 4 * c.LG * hgl_r)
    (fun p hp => by
      have hp1 := sp1.2.2.1 p hp
      have hp2 := sp2.2.2.1 p hp
      have hgl_r := sgls.r12 p hp
      dsimp only [p1_1, p2_1, c3, yGLR, glR, u2R, g2R, lamR, h2R, hR, ygR, y4R,
        T4R.addConst, T4R.oneSub, T4R.add, T4R.scale, T4R.mul, T4R.sq, T3R.oneSub, T3R.sq] at hp1 hp2 hgl_r ⊢
      simp only [hc3_t2 p, hc3_yGL_2 p, hc3_g2_2 p, hc3_i2 p, hc3_u2_2 p] at hp1 hp2 hgl_r ⊢
      linear_combination 2 * hp1 + (-4) * hp2 + 4 * c.LG * hgl_r)
    (fun p hp => by
      have hp1 := sp1.2.2.2 p hp
      have hp2 := sp2.2.2.2 p hp
      have hgl_r := sgls.r012 p hp
      dsimp only [p1_01, p2_01, c3, yGLR, glR, u2R, g2R, lamR, h2R, hR, ygR, y4R,
        T4R.addConst, T4R.oneSub, T4R.add, T4R.scale, T4R.mul, T4R.sq, T3R.oneSub, T3R.sq] at hp1 hp2 hgl_r ⊢
      simp only [hc3_yGL_0 p, hc3_g2_0 p, hc3_i0 p, hc3_u2_2 p, hc3_y0 p] at hp1 hp2 hgl_r ⊢
      linear_combination 2 * hp1 + (-4) * hp2 + 4 * c.LG * hgl_r)
    h12 h012
  exact ⟨hres.1, hres.2.1⟩

set_option maxRecDepth 32768 in
private lemma eval1A3V7_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bu bv bd : Ball48}
    (hzOk : (eval1A3V7 cp (A3.varX bu) (A3.varY bv) (A3.varZ bd)).1.Ok)
    (heOk : (eval1A3V7 cp (A3.varX bu) (A3.varY bv) (A3.varZ bd)).2.Ok) :
    let B := fun p : ℝ × ℝ × ℝ => bu.contains p.1 ∧ bv.contains p.2.1 ∧ bd.contains p.2.2
    A3Ex (eval1A3V7 cp (A3.varX bu) (A3.varY bv) (A3.varZ bd)).1 B
      (fun p => (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu p.1 p.2.1 p.2.2).1) ∧
    A3Ex (eval1A3V7 cp (A3.varX bu) (A3.varY bv) (A3.varZ bd)).2 B
      (fun p => (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu p.1 p.2.1 p.2.2).2) := by
  intro B
  dsimp only [eval1A3V7] at hzOk heOk ⊢
  have he_sub := A3.ok_sub heOk
  have he_mul := A3.ok_mul he_sub.1
  have hden_ok := A3.ok_scaleBall he_sub.2
  have hf1_sq := (A3.ok_mul hden_ok).2
  have hf1_sc := A3.ok_sq hf1_sq
  have hf1_ok := A3.ok_scaleBall hf1_sc
  have hf1_a := A3.ok_add hf1_ok
  have hu3_ok := (A3.ok_mul hf1_a.1).1
  have hm3_c02 := (A3.ok_mul hf1_a.1).2
  have hbsw02_ok := (A3.ok_mul hf1_a.2).1
  have hm3_c2 := (A3.ok_mul hf1_a.2).2
  have he_add1 := A3.ok_add he_mul.2
  have he_add0 := A3.ok_add he_add1.1
  have ht1_ok := A3.ok_scaleBall he_add0.1
  have ht0_ok := A3.ok_scaleBall he_add0.2
  have hlamT_ok := A3.ok_scaleBall he_add1.2
  have hlamT_a := A3.ok_mul hlamT_ok
  have hlamT_b := A3.ok_mul hlamT_a.1
  have hlamT_c := A3.ok_mul hlamT_b.1
  have hsRho2_ok := hlamT_c.1
  have homU_sq_ok := hlamT_b.2
  have ht0_m := A3.ok_mul ht0_ok
  have hvu_m0 := A3.ok_mul (A3.ok_subBall ht0_m.2)
  have hm3_c0 := hvu_m0.2
  have hvu_ok := hvu_m0.1
  have hm3_ok : (buildMidM3A3V7 _ cp).midM.Ok := ⟨hm3_c0, hm3_c2, hm3_c02⟩
  have hz_sc := A3.ok_scaleBall hzOk
  have hz_a := A3.ok_add hz_sc
  have hphiW_a := A3.ok_add hz_a.1
  have hphiW_b := A3.ok_add hphiW_a.1
  have hmw_ok1 := (A3.ok_mul hphiW_b.2).2
  have hmw_ok2 := (A3.ok_mul hphiW_b.1).2
  have hphiT_a := A3.ok_add hz_a.2
  have hphiT_b := A3.ok_add hphiT_a.1
  have hmt_ok1 := (A3.ok_mul hphiT_b.2).2
  have hmt_ok2 := (A3.ok_mul hphiT_b.1).2
  have hbsw012_ok := (A3.ok_mul hphiW_a.2).1
  have hsw012_ok := (A3.ok_mul (A3.ok_add hbsw012_ok).1).2
  have hsw012_a := A3.ok_mul hsw012_ok
  have hsw02_ok := hsw012_a.2
  have hsw0112 := A3.ok_mul (A3.ok_neg hsw012_a.1)
  have hsw01_ok := hsw0112.1
  have hsw12_ok := hsw0112.2
  have hsw_ok := (A3.ok_add (A3.ok_inv hsw01_ok)).2
  have hw2_ok := A3.ok_sqrt hsw_ok
  have hdOmU_ok := (A3.ok_add hw2_ok).2
  have homU_ok := (A3.ok_mul hdOmU_ok).2
  have hu2_ok := (A3.ok_add hw2_ok).1
  have hbst012_ok := (A3.ok_mul hphiT_a.2).1
  have hst012_ok := (A3.ok_mul (A3.ok_add hbst012_ok).1).2
  have hst0112 := A3.ok_mul (A3.ok_neg (A3.ok_mul hst012_ok).1)
  have hst01_ok := hst0112.1
  have hst12_ok := hst0112.2
  have hst_ok := (A3.ok_add (A3.ok_inv hst01_ok)).2
  have ht2_ok := A3.ok_sqrt hst_ok
  have eu : A3Ex (A3.varX bu) B (fun p => p.1) := ⟨_, _, _, A3Sound.varX.mono fun _ h => h.1⟩
  have ev : A3Ex (A3.varY bv) B (fun p => p.2.1) := ⟨_, _, _, A3Sound.varY.mono fun _ h => h.2.1⟩
  have ed : A3Ex (A3.varZ bd) B (fun p => p.2.2) := ⟨_, _, _, A3Sound.varZ.mono fun _ h => h.2.2⟩
  have esRho2 : A3Ex _ B (fun p => 4 * p.2.2 * (1 - p.2.2)) :=
    ((ed.scaleBall b4_contains (A3.ok_mul hsRho2_ok).1).mul
      (A3Ex.subBall b1_contains ed (A3.ok_mul hsRho2_ok).2) hsRho2_ok).congr
      (fun p _ => by ring)
  have eu2 := eu.sq hu2_ok
  have eomU := A3Ex.subBall b1_contains eu2 homU_ok
  have edOmU := ed.mul eomU hdOmU_ok
  have ew2 := eu2.add edOmU hw2_ok
  have et2 := A3Ex.subBall b1_contains edOmU ht2_ok
  have esw_res := ew2.sqrt hsw_ok
  have hw2_nn := esw_res.1
  have esw := esw_res.2
  have esw01_res := (eu.add esw (A3.ok_inv hsw01_ok)).inv hsw01_ok
  have hsw01_ne := esw01_res.1
  have esw01 := esw01_res.2
  have esw02_res := (eu.addBall b1_contains).inv hsw02_ok
  have hsw02_ne := esw02_res.1
  have esw02 := esw02_res.2
  have esw12_res := (esw.addBall b1_contains).inv hsw12_ok
  have hsw12_ne := esw12_res.1
  have esw12 := esw12_res.2
  have esw012 := ((esw01.mul esw12 (A3.ok_neg hsw012_a.1)).neg hsw012_a.1).mul esw02 hsw012_ok
  have est_res := et2.sqrt hst_ok
  have ht2_nn := est_res.1
  have est := est_res.2
  have est01_res := (eu.add est (A3.ok_inv hst01_ok)).inv hst01_ok
  have hst01_ne := est01_res.1
  have est01 := est01_res.2
  have est12_res := (est.addBall b1_contains).inv hst12_ok
  have hst12_ne := est12_res.1
  have est12 := est12_res.2
  have est012 := ((est01.mul est12 (A3.ok_neg (A3.ok_mul hst012_ok).1)).neg
    (A3.ok_mul hst012_ok).1).mul esw02 hst012_ok
  have evu := ev.mul eu hvu_ok
  have hy3_ok := buildMidM3A3V7_y_ok hm3_ok
  have hyw4_ok := evalMidM4Bot2A3V7_y4_ok hmw_ok1 hmw_ok2
  have hyt4_ok := evalMidM4Bot2A3V7_y4_ok hmt_ok1 hmt_ok2
  let y0 : ℝ × ℝ × ℝ → ℝ := fun p => p.2.1 * p.1
  let y2 : ℝ × ℝ × ℝ → ℝ := fun p => p.2.1
  let y02 : ℝ × ℝ × ℝ → ℝ := fun p => (p.1 + 1)⁻¹ * p.2.1
  let Δ02 : ℝ × ℝ × ℝ → ℝ := fun p => 1 - p.1 * p.1
  let Δw01 : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 * (1 - p.1 * p.1)
  let Δw12 : ℝ × ℝ × ℝ → ℝ := fun p => (1 - p.2.2) * (1 - p.1 * p.1)
  rcases evu.ex with ⟨vux, vuy, vuz, hvu_s⟩
  rcases ev.ex with ⟨vx, vy, vz, hv_s⟩
  rcases (esw02.mul ev hy3_ok.2.2).ex with ⟨y02x, y02y, y02z, hy02_s⟩
  have ey3 : T3A3Ex { c0 := _, c2 := _, c02 := _ } B Δ02 y0 y2 y02 :=
    ⟨_, _, _, _, _, _, _, _, _,
      { c0 := hvu_s, c2 := hv_s, c02 := hy02_s
        rel := fun p hp => by
          have hne := hsw02_ne p hp
          dsimp only [y0, y2, y02, Δ02]
          field_simp [hne]
          ring }⟩
  have hm3 := buildMidM3A3V7_sound hcp ey3 hm3_ok
  rcases (esw.mul ev hyw4_ok.1).ex with ⟨w1x, w1y, w1z, hw1_s⟩
  rcases (esw01.mul ev hyw4_ok.2.1).ex with ⟨w01x, w01y, w01z, hw01_s⟩
  rcases (esw12.mul ev hyw4_ok.2.2.1).ex with ⟨w12x, w12y, w12z, hw12_s⟩
  rcases (esw012.mul ev hyw4_ok.2.2.2).ex with ⟨w012x, w012y, w012z, hw012_s⟩
  have eyw4 : T4A3Ex { c1 := _, c01 := _, c12 := _, c012 := _ } B Δw01 Δw12 Δ02 y0 y2
      (fun p => Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1)) * p.2.1)
      (fun p => (p.1 + Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1)))⁻¹ * p.2.1)
      (fun p => (Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1)) + 1)⁻¹ * p.2.1)
      (fun p => (-((p.1 + Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1)))⁻¹ *
          (Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1)) + 1)⁻¹) * (p.1 + 1)⁻¹) * p.2.1) :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      { c1 := hw1_s, c01 := hw01_s, c12 := hw12_s, c012 := hw012_s
        r01 := fun p hp => by
          have hne := hsw01_ne p hp
          set w := Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1))
          have hsq : w * w = p.1 * p.1 + p.2.2 * (1 - p.1 * p.1) := Real.mul_self_sqrt (hw2_nn p hp)
          dsimp only [y0, Δw01]
          field_simp [hne]
          linear_combination p.2.1 * hsq
        r12 := fun p hp => by
          have hne := hsw12_ne p hp
          set w := Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1))
          have hsq : w * w = p.1 * p.1 + p.2.2 * (1 - p.1 * p.1) := Real.mul_self_sqrt (hw2_nn p hp)
          dsimp only [y2, Δw12]
          field_simp [hne]
          linear_combination -p.2.1 * hsq
        r012 := fun p hp => by
          have hne1 := hsw01_ne p hp
          have hne2 := hsw12_ne p hp
          have hne0 := hsw02_ne p hp
          set w := Real.sqrt (p.1 * p.1 + p.2.2 * (1 - p.1 * p.1))
          dsimp only [Δ02]
          field_simp [hne1, hne2, hne0]
          ring }⟩
  rcases (est.mul ev hyt4_ok.1).ex with ⟨t1x, t1y, t1z, ht1_s⟩
  rcases (est01.mul ev hyt4_ok.2.1).ex with ⟨t01x, t01y, t01z, ht01_s⟩
  rcases (est12.mul ev hyt4_ok.2.2.1).ex with ⟨t12x, t12y, t12z, ht12_s⟩
  rcases (est012.mul ev hyt4_ok.2.2.2).ex with ⟨t012x, t012y, t012z, ht012_s⟩
  have eyt4 : T4A3Ex { c1 := _, c01 := _, c12 := _, c012 := _ } B Δw12 Δw01 Δ02 y0 y2
      (fun p => Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1)) * p.2.1)
      (fun p => (p.1 + Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1)))⁻¹ * p.2.1)
      (fun p => (Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1)) + 1)⁻¹ * p.2.1)
      (fun p => (-((p.1 + Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1)))⁻¹ *
          (Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1)) + 1)⁻¹) * (p.1 + 1)⁻¹) * p.2.1) :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      { c1 := ht1_s, c01 := ht01_s, c12 := ht12_s, c012 := ht012_s
        r01 := fun p hp => by
          have hne := hst01_ne p hp
          set t := Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1))
          have hsq : t * t = 1 - p.2.2 * (1 - p.1 * p.1) := Real.mul_self_sqrt (ht2_nn p hp)
          dsimp only [y0, Δw12]
          field_simp [hne]
          linear_combination p.2.1 * hsq
        r12 := fun p hp => by
          have hne := hst12_ne p hp
          set t := Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1))
          have hsq : t * t = 1 - p.2.2 * (1 - p.1 * p.1) := Real.mul_self_sqrt (ht2_nn p hp)
          dsimp only [y2, Δw01]
          field_simp [hne]
          linear_combination -p.2.1 * hsq
        r012 := fun p hp => by
          have hne1 := hst01_ne p hp
          have hne2 := hst12_ne p hp
          have hne0 := hsw02_ne p hp
          set t := Real.sqrt (1 - p.2.2 * (1 - p.1 * p.1))
          dsimp only [Δ02]
          field_simp [hne1, hne2, hne0]
          ring }⟩
  have emw := evalMidM4Bot2A3V7_sound hcp (fun p _ => by dsimp only [Δ02, Δw01, Δw12]; ring)
    hm3 eyw4 hmw_ok1 hmw_ok2
  have emt := evalMidM4Bot2A3V7_sound hcp (fun p _ => by dsimp only [Δ02, Δw01, Δw12]; ring)
    hm3 eyt4 hmt_ok1 hmt_ok2
  have eu3 := eu2.mul eu hu3_ok
  have ebsw02 := (eu2.mul esw02 (A3.ok_addConst hbsw02_ok)).addBall b1_contains
  have ebsw01 := (eu2.mul esw01 (A3.ok_add (A3.ok_mul hphiW_b.2).1).1).add esw (A3.ok_mul hphiW_b.2).1
  have ebsw012 := (eu2.mul esw012 (A3.ok_add hbsw012_ok).1).add esw12 hbsw012_ok
  have ebst01 := (eu2.mul est01 (A3.ok_add (A3.ok_mul hphiT_b.2).1).1).add est (A3.ok_mul hphiT_b.2).1
  have ebst012 := (eu2.mul est012 (A3.ok_add hbst012_ok).1).add est12 hbst012_ok
  rcases hm3.midM.ex with ⟨f0x, f0y, f0z, f2x, f2y, f2z, f02x, f02y, f02z, hm3_mid⟩
  have em0 : A3Ex _ B _ := ⟨_, _, _, hm3_mid.c0⟩
  have em2 : A3Ex _ B _ := ⟨_, _, _, hm3_mid.c2⟩
  have em02 : A3Ex _ B _ := ⟨_, _, _, hm3_mid.c02⟩
  have ef1 := (eu3.mul em02 hf1_a.1).add (ebsw02.mul em2 hf1_a.2) hf1_ok
  have ephiW012 := ((eu3.mul emw.2 hphiW_b.1).add (ebsw01.mul emw.1 hphiW_b.2) hphiW_a.1).add
    (ebsw012.mul em2 hphiW_a.2) hz_a.1
  have ephiT012 := ((eu3.mul emt.2 hphiT_b.1).add (ebst01.mul emt.1 hphiT_b.2) hphiT_a.1).add
    (ebst012.mul em2 hphiT_a.2) hz_a.2
  have ez1 := (ephiW012.add ephiT012 hz_sc).scaleBall b1_8_contains hzOk
  have et1 := A3Ex.subBall hcp.g0 (ev.mul em2 (A3.ok_subBall ht1_ok)) ht1_ok
  have et0 := eu2.mul (A3Ex.subBall hcp.g0 (evu.mul em0 (A3.ok_subBall ht0_m.2)) ht0_m.2) ht0_ok
  have elamTerm := (((esRho2.mul ev hlamT_b.1).mul (eomU.sq homU_sq_ok) hlamT_a.1).mul ez1 hlamT_ok)
  have eden := ev.mul ((ef1.scaleBall hcp.invG0 hf1_sc).sq hf1_sq) hden_ok
  have ee1 := (ez1.mul
    (((et1.scaleBall hcp.alpha he_add0.1).add (et0.scaleBall hcp.omAlpha he_add0.2) he_add1.1).add
      (elamTerm.scaleBall hcp.Lambda he_add1.2) he_mul.2) he_sub.1).sub
    (eden.scaleBall hcp.mu he_sub.2) heOk
  exact ⟨ez1.congr (fun p _ => rfl), ee1.congr (fun p _ => rfl)⟩

/-! ### 4. `pred1Fast3DV7_sound`, `case1FastLeafPred`, and `s1_case1_sound` -/

private lemma mvf3_ok {valC : Ball48} {valAd : A3} {dx dy dz : Ball48}
    (h : mvf3 valC valAd dx dy dz = true) :
    valC.ok = true ∧ valAd.dx.ok = true ∧ valAd.dy.ok = true ∧ valAd.dz.ok = true := by
  unfold mvf3 at h
  cases hposC : bIsPos valC
  · simp [hposC] at h
  · simp only [hposC] at h
    have herr_ok := (bSub_ok (bIsPos_ok h)).2
    have hxyz := bAdd_ok herr_ok
    have hxy := bAdd_ok hxyz.1
    exact ⟨bIsPos_ok hposC,
      bAbs_ok (bMul_ok hxy.1).1, bAbs_ok (bMul_ok hxy.2).1, bAbs_ok (bMul_ok hxyz.2).1⟩

private lemma eval1B_sRho2_ok {cp : CP} {bsRho2 bu bv bd : Ball48}
    (heOk : (eval1B cp bsRho2 bu bv bd).2.ok = true) : bsRho2.ok = true := by
  dsimp only [eval1B] at heOk
  have he1 := bSub_ok heOk
  have hmul_z1 := bMul_ok he1.1
  have hadd_sig_lam := bAdd_ok hmul_z1.2
  have hlamT := (bMul_ok hadd_sig_lam.2).2
  have hlamT_a := bMul_ok hlamT
  have hlamT_b := bMul_ok hlamT_a.1
  exact (bMul_ok hlamT_b.1).1


/-- Computable leaf predicate for `treeLeafCheck2D` ensuring `mvf3` center-ball cap and
    radius floors on every `leaf false` node of `SplitTree2DFast`. -/
def case1FastLeafPred (cp : CP) (bd : Ball48) (B : Nat) (bu bv : Ball48) : Bool :=
  let dc := bCenter bd
  let sRho2C := bMul (bMul b4 dc) (bSub b1 dc)
  let p := eval1B cp sRho2C (bCenter bu) (bCenter bv) dc
  let z1C := p.1
  let e1C := p.2
  Bool.and (Nat.ble z1C.mid (O48 + B * S48))
    (Bool.and (Nat.ble e1C.mid (O48 + B * S48))
      (Bool.and (Bool.or (Nat.beq bu.rad 0) (Nat.ble (B * S48) (((O48 / 2) * bu.rad) / S48)))
        (Bool.and (Bool.or (Nat.beq bv.rad 0) (Nat.ble (B * S48) (((O48 / 2) * bv.rad) / S48)))
          (Bool.or (Nat.beq bd.rad 0) (Nat.ble (B * S48) (((O48 / 2) * bd.rad) / S48))))))

private def pred1Fast_h0 : Unit := ()
private def pred1Fast_h1 : Unit := let _ := pred1Fast_h0; ()
private def pred1Fast_h2 : Unit := let _ := pred1Fast_h1; ()
private def pred1Fast_h3 : Unit := let _ := pred1Fast_h2; ()
private def pred1Fast_h4 : Unit := let _ := pred1Fast_h3; ()
private def pred1Fast_h5 : Unit := let _ := pred1Fast_h4; ()
private def pred1Fast_h6 : Unit := let _ := pred1Fast_h5; ()
private def pred1Fast_h7 : Unit := let _ := pred1Fast_h6; ()
private def pred1Fast_h8 : Unit := let _ := pred1Fast_h7; ()
private def pred1Fast_h9 : Unit := let _ := pred1Fast_h8; ()
private def pred1Fast_h10 : Unit := let _ := pred1Fast_h9; ()
private def pred1Fast_h11 : Unit := let _ := pred1Fast_h10; ()
private def pred1Fast_h12 : Unit := let _ := pred1Fast_h11; ()
private def pred1Fast_h13 : Unit := let _ := pred1Fast_h12; ()
private def pred1Fast_h14 : Unit := let _ := pred1Fast_h13; ()
private def pred1Fast_h15 : Unit := let _ := pred1Fast_h14; ()
private def pred1Fast_h16 : Unit := let _ := pred1Fast_h15; ()

-- Height-matched (`regular 18`) wrapper so kernel `is_def_eq` unfolds both sides together
-- before reducing `match_1` into `eval1B`/`eval1A3V7`.
set_option linter.auxLemma false in
private def pred1Fast3DV7_body
    (fB : CP → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 × Ball48)
    (fA : CP → A3 → A3 → A3 → A3 × A3)
    (cell : CP) (u v d : Ball48) : Bool :=
  let _ := pred1Fast_h16
  let dc := bCenter d
  let sRho2C := bMul (bMul b4 dc) (bSub b1 dc)
  predS1Case1.match_1 (fun _ => Bool)
    (fB cell sRho2C (bCenter u) (bCenter v) dc)
    (fun z1C e1C =>
      Bool.casesOn (Bool.and (bIsPos z1C) (bIsPos e1C)) false
        (evalMidM4Bot2A3V7.match_1 (fun _ => Bool)
          (fA cell (A3.varX u) (A3.varY v) (A3.varZ d))
          (fun z1A e1A =>
            let du := bRad u.rad
            let dv := bRad v.rad
            let dd := bRad d.rad
            Bool.and (mvf3 z1C z1A du dv dd) (mvf3 e1C e1A du dv dd))))

private lemma pred1Fast3DV7_helper
    (fB : CP → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 × Ball48)
    (fA : CP → A3 → A3 → A3 → A3 × A3)
    {cell : CP} {u v d : Ball48}
    (h : pred1Fast3DV7_body fB fA cell u v d = true) :
    let dc := bCenter d
    let sRho2C := bMul (bMul b4 dc) (bSub b1 dc)
    let z1C := (fB cell sRho2C (bCenter u) (bCenter v) dc).1
    let e1C := (fB cell sRho2C (bCenter u) (bCenter v) dc).2
    let z1A := (fA cell (A3.varX u) (A3.varY v) (A3.varZ d)).1
    let e1A := (fA cell (A3.varX u) (A3.varY v) (A3.varZ d)).2
    bIsPos z1C = true ∧ bIsPos e1C = true ∧
      mvf3 z1C z1A (bRad u.rad) (bRad v.rad) (bRad d.rad) = true ∧
      mvf3 e1C e1A (bRad u.rad) (bRad v.rad) (bRad d.rad) = true := by
  delta pred1Fast3DV7_body at h
  dsimp only at h ⊢
  generalize fB cell (bMul (bMul b4 (bCenter d)) (bSub b1 (bCenter d))) (bCenter u) (bCenter v) (bCenter d) = pB at h ⊢
  generalize fA cell (A3.varX u) (A3.varY v) (A3.varZ d) = pA at h ⊢
  rcases pB with ⟨b1, b2⟩
  rcases pA with ⟨a1, a2⟩
  cases h1 : bIsPos b1
  · simp [h1] at h
  · cases h2 : bIsPos b2
    · simp [h1, h2] at h
    · simp only [h1, h2, Bool.true_and, Bool.and_eq_true] at h
      exact ⟨rfl, rfl, h.1, h.2⟩

private lemma pred1Fast3DV7_extract {cell : CP} {u v d : Ball48}
    (h : pred1Fast3DV7 cell u v d = true) :
    let dc := bCenter d
    let sRho2C := bMul (bMul b4 dc) (bSub b1 dc)
    let z1C := (eval1B cell sRho2C (bCenter u) (bCenter v) dc).1
    let e1C := (eval1B cell sRho2C (bCenter u) (bCenter v) dc).2
    let z1A := (eval1A3V7 cell (A3.varX u) (A3.varY v) (A3.varZ d)).1
    let e1A := (eval1A3V7 cell (A3.varX u) (A3.varY v) (A3.varZ d)).2
    bIsPos z1C = true ∧ bIsPos e1C = true ∧
      mvf3 z1C z1A (bRad u.rad) (bRad v.rad) (bRad d.rad) = true ∧
      mvf3 e1C e1A (bRad u.rad) (bRad v.rad) (bRad d.rad) = true := by
  have h' : pred1Fast3DV7_body eval1B eval1A3V7 cell u v d = true := by
    delta pred1Fast3DV7 at h
    delta pred1Fast3DV7_body
    exact h
  exact pred1Fast3DV7_helper eval1B eval1A3V7 h'

set_option maxRecDepth 32768 in
/-- Soundness of `pred1Fast3DV7` on `(δ, u, v) ∈ [c.d0, c.d1] × [0, 1) × (0, 1)`
    when `case1FastLeafPred` holds on the leaf box. -/
theorem pred1Fast3DV7_sound {c2 : CP2D} {c : CellIII}
    (hc2 : CP2DSound c2 c) (hs : CellSaneIII c)
    {bu bv : Ball48} {B : Nat} {δ u v : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hu_ok : bu.ok = true) (hv_ok : bv.ok = true) (hd_ok : c2.d.ok = true)
    (hu : bu.contains u) (hv : bv.contains v)
    (hleaf : case1FastLeafPred c2.cell c2.d B bu bv = true)
    (hpred : pred1Fast3DV7 c2.cell bu bv c2.d = true) :
    0 < pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (v ^ 2 * u ^ 2) (v ^ 2) ^ 2 <
        pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) *
          (pairSIII c (v ^ 2 * u ^ 2) (v ^ 2) + c.Lam * pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2)) := by
  dsimp only [case1FastLeafPred] at hleaf
  set dc := bCenter c2.d
  set sRho2C := bMul (bMul b4 dc) (bSub b1 dc)
  set z1C := (eval1B c2.cell sRho2C (bCenter bu) (bCenter bv) dc).1
  set e1C := (eval1B c2.cell sRho2C (bCenter bu) (bCenter bv) dc).2
  rcases pred1Fast3DV7_extract hpred with ⟨hzPos, hePos, hzMvf, heMvf⟩
  rcases Bool.and_eq_true_iff.mp hleaf with ⟨hzCapB, hleaf1⟩
  rcases Bool.and_eq_true_iff.mp hleaf1 with ⟨heCapB, hleaf2⟩
  rcases Bool.and_eq_true_iff.mp hleaf2 with ⟨hruB, hleaf3⟩
  rcases Bool.and_eq_true_iff.mp hleaf3 with ⟨hrvB, hrdB⟩
  have hzCap : z1C.mid ≤ O48 + B * S48 := Nat.le_of_ble_eq_true hzCapB
  have heCap : e1C.mid ≤ O48 + B * S48 := Nat.le_of_ble_eq_true heCapB
  have hru : bu.rad = 0 ∨ B * S48 ≤ ((O48 / 2) * bu.rad) / S48 := by
    rcases Bool.or_eq_true_iff.mp hruB with h0 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.le_of_ble_eq_true hle)
  have hrv : bv.rad = 0 ∨ B * S48 ≤ ((O48 / 2) * bv.rad) / S48 := by
    rcases Bool.or_eq_true_iff.mp hrvB with h0 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.le_of_ble_eq_true hle)
  have hrd : c2.d.rad = 0 ∨ B * S48 ≤ ((O48 / 2) * c2.d.rad) / S48 := by
    rcases Bool.or_eq_true_iff.mp hrdB with h0 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.le_of_ble_eq_true hle)
  have hzCOk : z1C.ok = true := bIsPos_ok hzPos
  have heCOk : e1C.ok = true := bIsPos_ok hePos
  have hsRho2_ok : sRho2C.ok = true := eval1B_sRho2_ok heCOk
  have hsRho2_mul := bMul_ok hsRho2_ok
  have hsRho2 : sRho2C.contains (4 * c2.d.centerVal * (1 - c2.d.centerVal)) :=
    bMul_sound (bMul_sound b4_contains (bCenter_contains hd_ok) hsRho2_mul.1)
      (bSub_sound b1_contains (bCenter_contains hd_ok) hsRho2_mul.2) hsRho2_ok
  have h1C := eval1B_sound hc2.cpSound (bCenter_contains hu_ok) (bCenter_contains hv_ok)
    (bCenter_contains hd_ok) hsRho2 hzCOk heCOk
  have hzMvf_ok := mvf3_ok hzMvf
  have heMvf_ok := mvf3_ok heMvf
  have hAD := eval1A3V7_sound hc2.cpSound
    ⟨hzMvf_ok.2.1, hzMvf_ok.2.2.1, hzMvf_ok.2.2.2⟩
    ⟨heMvf_ok.2.1, heMvf_ok.2.2.1, heMvf_ok.2.2.2⟩
  rcases hAD.1.ex with ⟨z1x, z1y, z1z, hz1_sound⟩
  rcases hAD.2.ex with ⟨e1x, e1y, e1z, he1_sound⟩
  have hz_rad := mvf3_rad_le_mid_of_valC_ub hzMvf hzCap hru hrv hrd
  have he_rad := mvf3_rad_le_mid_of_valC_ub heMvf heCap hru hrv hrd
  have hzAll := mvf3_box_sound hz1_sound hzMvf h1C.1
    (hz_rad.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (hz_rad.2.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (hz_rad.2.2.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have heAll := mvf3_box_sound he1_sound heMvf h1C.2
    (he_rad.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (he_rad.2.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (he_rad.2.2.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hzR : 0 < (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v δ).1 :=
    hzAll u v δ hu hv (hc2.dSound δ hd0 hd1)
  have heR : 0 < (eval1R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu u v δ).2 :=
    heAll u v δ hu hv (hc2.dSound δ hd0 hd1)
  rw [eval1R_eq_real hs hd0 hd1 hu0 hu1 hv0 hv1] at hzR heR
  exact pairIneqIII_case1_of_z1_e1 hs hd0 hd1 hu0 hu1 hv0 hv1 hzR heR

/-- Soundness of `verifySplitTree2DFast` + `treeLeafCheck2D` for `(S1)` Case 1. -/
theorem s1_case1_sound {c2 : CP2D} {c : CellIII}
    (hc2 : CP2DSound c2 c) (hs : CellSaneIII c) (hd_ok : c2.d.ok = true)
    (B : Nat)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : SplitTree2DFast)
    (ht : verifySplitTree2DFast (pred1Direct2D c2) (fun u v => pred1Fast3DV7 c2.cell u v c2.d)
      x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (hleaf : treeLeafCheck2D (case1FastLeafPred c2.cell c2.d B)
      x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    {δ u v : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hux0 : (x0n : ℝ) / (x0d : ℝ) ≤ u) (hux1 : u ≤ (x1n : ℝ) / (x1d : ℝ))
    (hvy0 : (y0n : ℝ) / (y0d : ℝ) ≤ v) (hvy1 : v ≤ (y1n : ℝ) / (y1d : ℝ)) :
    0 < pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (v ^ 2 * u ^ 2) (v ^ 2) ^ 2 <
        pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2) *
          (pairSIII c (v ^ 2 * u ^ 2) (v ^ 2) + c.Lam * pairDIII c δ (v ^ 2 * u ^ 2) (v ^ 2)) := by
  have hTree := verifySplitTree2DFast_sound_with
    (pred1Direct2D c2)
    (fun u v => pred1Fast3DV7 c2.cell u v c2.d)
    (case1FastLeafPred c2.cell c2.d B)
    (fun u' v' => ∀ δ' : ℝ, c.d0 ≤ δ' → δ' ≤ c.d1 → 0 ≤ u' → u' < 1 → 0 < v' → v' < 1 →
      0 < pairDIII c δ' (v' ^ 2 * u' ^ 2) (v' ^ 2) ∧
        4 * δ' * (1 - δ') * c.mu * pairWIII c (v' ^ 2 * u' ^ 2) (v' ^ 2) ^ 2 <
          pairDIII c δ' (v' ^ 2 * u' ^ 2) (v' ^ 2) *
            (pairSIII c (v' ^ 2 * u' ^ 2) (v' ^ 2) + c.Lam * pairDIII c δ' (v' ^ 2 * u' ^ 2) (v' ^ 2)))
    (fun bu bv _ _ hp u' v' hbu hbv δ' hd0' hd1' hu0' hu1' hv0' hv1' =>
      pred1Direct2D_sound hc2 hs hd0' hd1' hu0' hu1' hv0' hv1' hbu hbv hp)
    (fun bu bv hu_ok hv_ok hl hp u' v' hbu hbv δ' hd0' hd1' hu0' hu1' hv0' hv1' =>
      pred1Fast3DV7_sound hc2 hs hd0' hd1' hu0' hu1' hv0' hv1' hu_ok hv_ok hd_ok hbu hbv hl hp)
    x0n x0d x1n x1d y0n y0d y1n y1d t ht hleaf
  exact hTree u v hux0 hux1 hvy0 hvy1 δ hd0 hd1 hu0 hu1 hv0 hv1

end MflConj39RegimeIIIS1Case1Fast
