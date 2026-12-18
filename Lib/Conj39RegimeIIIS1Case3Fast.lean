/-
  Conjecture 3.9 Regime III — `(S1)` Case 3 Fast 3D-AD Soundness
  (`0 ≤ p₀ < p₁ ≤ 1`, `l = √p₀`, `u = √(1 - p₁)`).

  Contains:
    1. `A3` `.ok` extraction helpers (including `A3.ok_div`).
    2. Derivative-free existential wrappers (`A3Ex`) and staged `eval3A3` soundness
       (`bt3A3MidNFast_sound`, `bt3A3MidRFast_sound`, `eval3A3_sound`).
    3. `case3FastLeafPred`, `pred3Fast3D_sound_3d`, `pred3Fast3D_sound`,
       `s1_case3_sound`, and `s1_case3_sound_3d`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIS1Case3
import Lib.Conj39RegimeIIIFastHelpers

/-! ### 1. `A3` `.ok` Extraction Helpers -/

namespace MflConj39RegimeIII

open MflKernelCert MflRegimeCertSound MflConj39RegimeIIIADSound

private def A3.Ok (a : A3) : Prop := a.dx.ok = true ∧ a.dy.ok = true ∧ a.dz.ok = true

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
  ⟨⟨(bAdd_ok h.1).1 |> bMul_ok |>.1, (bAdd_ok h.2.1).1 |> bMul_ok |>.1,
    (bAdd_ok h.2.2).1 |> bMul_ok |>.1⟩,
   ⟨(bAdd_ok h.1).2 |> bMul_ok |>.2, (bAdd_ok h.2.1).2 |> bMul_ok |>.2,
    (bAdd_ok h.2.2).2 |> bMul_ok |>.2⟩⟩
private lemma A3.ok_sq {a : A3} (h : (A3.sq a).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok h.2.2).2⟩
private lemma A3.ok_inv {a : A3} (h : (A3.inv a).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok h.2.2).2⟩
private lemma A3.ok_sqrt {a : A3} (h : (A3.sqrt a).Ok) : a.Ok :=
  ⟨(bMul_ok h.1).2, (bMul_ok h.2.1).2, (bMul_ok h.2.2).2⟩
private lemma A3.ok_div {a b : A3} (h : (A3.div a b).Ok) : a.Ok ∧ b.Ok :=
  ⟨(A3.ok_mul h).1, A3.ok_inv (A3.ok_mul h).2⟩

end MflConj39RegimeIII

namespace MflConj39RegimeIIIS1Case3Fast

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIStep1 MflConj39RegimeIIIFastHelpers
open MflConj39RegimeIIIS1Case1 MflConj39RegimeIIIS1Case2 MflConj39RegimeIIIS1Case3

/-! ### 2. Existential `A3` Wrappers (`A3Ex`) -/

private structure A3Ex (a : A3) (B : ℝ × ℝ × ℝ → Prop) (f : ℝ × ℝ × ℝ → ℝ) : Prop where
  ex : ∃ fx fy fz, A3Sound a B f fx fy fz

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

private lemma A3Ex.div {a b : A3} {B : ℝ × ℝ × ℝ → Prop} {f g : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hb : A3Ex b B g) (hok : (A3.div a b).Ok) :
    (∀ p, B p → g p ≠ 0) ∧ A3Ex (A3.div a b) B (fun p => f p / g p) := by
  have hb_inv := hb.inv (A3.ok_mul hok).2
  exact ⟨hb_inv.1, (ha.mul hb_inv.2 hok).congr (fun p _ => (div_eq_mul_inv (f p) (g p)).symm)⟩

private lemma A3Ex.sqrt {a : A3} {B : ℝ × ℝ × ℝ → Prop} {f : ℝ × ℝ × ℝ → ℝ}
    (ha : A3Ex a B f) (hok : (A3.sqrt a).Ok) :
    (∀ p, B p → 0 ≤ f p) ∧ A3Ex (A3.sqrt a) B (fun p => Real.sqrt (f p)) := by
  rcases ha.ex with ⟨fx, fy, fz, hsa⟩
  exact ⟨A3Sound.sqrt_nonneg hsa hok.1, ⟨_, _, _, hsa.sqrt hok.1 hok.2.1 hok.2.2⟩⟩

/-! ### 3. Staged `bt3A3MidNFast`, `bt3A3MidRFast`, and `eval3A3` Soundness -/

private structure BT3A3Stage1G where
  g0    : A3
  g1    : A3
  gam01 : A3

private structure BT3A3Stage1GR where
  g0    : ℝ
  g1    : ℝ
  gam01 : ℝ

private structure BT3A3Stage1GEx (s : BT3A3Stage1G) (B : ℝ × ℝ × ℝ → Prop)
    (r : ℝ × ℝ × ℝ → BT3A3Stage1GR) : Prop where
  g0    : A3Ex s.g0 B (fun p => (r p).g0)
  g1    : A3Ex s.g1 B (fun p => (r p).g1)
  gam01 : A3Ex s.gam01 B (fun p => (r p).gam01)

private def bt3A3MidStage1G (ax axp : A3) : BT3A3Stage1G :=
  let g20 := A3.subBall b1 (A3.sq ax)
  let g21 := A3.subBall b1 (A3.sq axp)
  let g0 := A3.sqrt g20
  let g1 := A3.sqrt g21
  let gam01 := A3.div (A3.neg (A3.add ax axp)) (A3.add g0 g1)
  { g0 := g0, g1 := g1, gam01 := gam01 }

private noncomputable def bt3RMidStage1G (x xp : ℝ) : BT3A3Stage1GR :=
  let g20 := 1 - x * x
  let g21 := 1 - xp * xp
  let g0 := Real.sqrt g20
  let g1 := Real.sqrt g21
  let gam01 := -(x + xp) / (g0 + g1)
  { g0 := g0, g1 := g1, gam01 := gam01 }

private lemma bt3A3MidStage1G_sound {ax axp : A3} {B : ℝ × ℝ × ℝ → Prop}
    {x xp : ℝ × ℝ × ℝ → ℝ}
    (hx : A3Ex ax B x) (hxp : A3Ex axp B xp)
    (hgam01_ok : (bt3A3MidStage1G ax axp).gam01.Ok) :
    BT3A3Stage1GEx (bt3A3MidStage1G ax axp) B (fun p => bt3RMidStage1G (x p) (xp p)) := by
  dsimp only [bt3A3MidStage1G, bt3RMidStage1G] at hgam01_ok ⊢
  have hdiv := A3.ok_div hgam01_ok
  have hadd_gg := A3.ok_add hdiv.2
  have hg0_ok := hadd_gg.1
  have hg1_ok := hadd_gg.2
  have hg20_ok := A3.ok_sqrt hg0_ok
  have hg21_ok := A3.ok_sqrt hg1_ok
  have hx2_ok := A3.ok_subBall hg20_ok
  have hxp2_ok := A3.ok_subBall hg21_ok
  have hadd_xxp := A3.ok_neg hdiv.1
  have eg0 := (A3Ex.subBall b1_contains (hx.sq hx2_ok) hg20_ok).sqrt hg0_ok
  have eg1 := (A3Ex.subBall b1_contains (hxp.sq hxp2_ok) hg21_ok).sqrt hg1_ok
  have eneg := (hx.add hxp hadd_xxp).neg hdiv.1
  have egam := (eneg.div (eg0.2.add eg1.2 hdiv.2) hgam01_ok).2
  exact ⟨eg0.2, eg1.2, egam⟩

private structure BT3A3Stage1A where
  g0    : A3
  g1    : A3
  gam01 : A3
  ay0   : A3
  ay1   : A3
  ay01  : A3

private structure BT3A3Stage1AR where
  g0    : ℝ
  g1    : ℝ
  gam01 : ℝ
  ay0   : ℝ
  ay1   : ℝ
  ay01  : ℝ

private structure BT3A3Stage1AEx (s : BT3A3Stage1A) (B : ℝ × ℝ × ℝ → Prop)
    (r : ℝ × ℝ × ℝ → BT3A3Stage1AR) : Prop where
  g0    : A3Ex s.g0 B (fun p => (r p).g0)
  g1    : A3Ex s.g1 B (fun p => (r p).g1)
  gam01 : A3Ex s.gam01 B (fun p => (r p).gam01)
  ay0   : A3Ex s.ay0 B (fun p => (r p).ay0)
  ay1   : A3Ex s.ay1 B (fun p => (r p).ay1)
  ay01  : A3Ex s.ay01 B (fun p => (r p).ay01)

private def bt3A3MidStage1A (ax axp : A3) : BT3A3Stage1A :=
  let sg := bt3A3MidStage1G ax axp
  let inv1pg0 := A3.inv (A3.addBall sg.g0 b1)
  let inv1pg1 := A3.inv (A3.addBall sg.g1 b1)
  let inv1pg01 := A3.mul (A3.mul (A3.neg sg.gam01) inv1pg0) inv1pg1
  let ay0 := A3.subBall b1 (A3.mul ax inv1pg0)
  let ay1 := A3.subBall b1 (A3.mul axp inv1pg1)
  let ay01 := A3.neg (A3.add (A3.mul ax inv1pg01) inv1pg1)
  { g0 := sg.g0, g1 := sg.g1, gam01 := sg.gam01
    ay0 := ay0, ay1 := ay1, ay01 := ay01 }

private noncomputable def bt3RMidStage1A (x xp : ℝ) : BT3A3Stage1AR :=
  let sg := bt3RMidStage1G x xp
  let inv1pg0 := (1 + sg.g0)⁻¹
  let inv1pg1 := (1 + sg.g1)⁻¹
  let inv1pg01 := (-sg.gam01 * inv1pg0) * inv1pg1
  let ay0 := 1 - x * inv1pg0
  let ay1 := 1 - xp * inv1pg1
  let ay01 := -(x * inv1pg01 + inv1pg1)
  { g0 := sg.g0, g1 := sg.g1, gam01 := sg.gam01
    ay0 := ay0, ay1 := ay1, ay01 := ay01 }

private lemma bt3A3MidStage1A_sound {ax axp : A3} {B : ℝ × ℝ × ℝ → Prop}
    {x xp : ℝ × ℝ × ℝ → ℝ}
    (hx : A3Ex ax B x) (hxp : A3Ex axp B xp)
    (hay0_ok : (bt3A3MidStage1A ax axp).ay0.Ok)
    (hay1_ok : (bt3A3MidStage1A ax axp).ay1.Ok)
    (hay01_ok : (bt3A3MidStage1A ax axp).ay01.Ok) :
    BT3A3Stage1AEx (bt3A3MidStage1A ax axp) B (fun p => bt3RMidStage1A (x p) (xp p)) := by
  dsimp only [bt3A3MidStage1A, bt3RMidStage1A] at hay0_ok hay1_ok hay01_ok ⊢
  have hay0_m := A3.ok_subBall hay0_ok
  have hinv0_ok := (A3.ok_mul hay0_m).2
  have hay1_m := A3.ok_subBall hay1_ok
  have hinv1_ok := (A3.ok_mul hay1_m).2
  have hay01_a := A3.ok_add (A3.ok_neg hay01_ok)
  have hinv01_ok := (A3.ok_mul hay01_a.1).2
  have hinv01_a := A3.ok_mul hinv01_ok
  have hinv01_b := A3.ok_mul hinv01_a.1
  have hgam01_ok := A3.ok_neg hinv01_b.1
  have hsg := bt3A3MidStage1G_sound hx hxp hgam01_ok
  have einv0 := ((hsg.g0.addBall b1_contains).inv hinv0_ok).2.congr (fun p _ => by rw [add_comm])
  have einv1 := ((hsg.g1.addBall b1_contains).inv hinv1_ok).2.congr (fun p _ => by rw [add_comm])
  have einv01 := ((hsg.gam01.neg hinv01_b.1).mul einv0 hinv01_a.1).mul einv1 hinv01_ok
  have eay0 := A3Ex.subBall b1_contains (hx.mul einv0 hay0_m) hay0_ok
  have eay1 := A3Ex.subBall b1_contains (hxp.mul einv1 hay1_m) hay1_ok
  have eay01 := ((hx.mul einv01 hay01_a.1).add einv1 (A3.ok_neg hay01_ok)).neg hay01_ok
  exact ⟨hsg.g0, hsg.g1, hsg.gam01, eay0, eay1, eay01⟩

private structure BT3A3Stage1 where
  g0    : A3
  g1    : A3
  gam01 : A3
  ay0   : A3
  ay1   : A3
  ay01  : A3
  h0    : A3
  h1    : A3
  h01   : A3
  lam0  : A3
  lam1  : A3
  lam01 : A3

private structure BT3A3Stage1R where
  g0    : ℝ
  g1    : ℝ
  gam01 : ℝ
  ay0   : ℝ
  ay1   : ℝ
  ay01  : ℝ
  h0    : ℝ
  h1    : ℝ
  h01   : ℝ
  lam0  : ℝ
  lam1  : ℝ
  lam01 : ℝ

private structure BT3A3Stage1Ex (s : BT3A3Stage1) (B : ℝ × ℝ × ℝ → Prop)
    (r : ℝ × ℝ × ℝ → BT3A3Stage1R) : Prop where
  g0    : A3Ex s.g0 B (fun p => (r p).g0)
  g1    : A3Ex s.g1 B (fun p => (r p).g1)
  gam01 : A3Ex s.gam01 B (fun p => (r p).gam01)
  ay0   : A3Ex s.ay0 B (fun p => (r p).ay0)
  ay1   : A3Ex s.ay1 B (fun p => (r p).ay1)
  ay01  : A3Ex s.ay01 B (fun p => (r p).ay01)
  h0    : A3Ex s.h0 B (fun p => (r p).h0)
  h1    : A3Ex s.h1 B (fun p => (r p).h1)
  h01   : A3Ex s.h01 B (fun p => (r p).h01)
  lam0  : A3Ex s.lam0 B (fun p => (r p).lam0)
  lam1  : A3Ex s.lam1 B (fun p => (r p).lam1)
  lam01 : A3Ex s.lam01 B (fun p => (r p).lam01)

private def bt3A3MidStage1 (cell : CP) (ax axp : A3) : BT3A3Stage1 :=
  let sa := bt3A3MidStage1A ax axp
  let lg0 := A3.mul ax sa.g0
  let lg1 := A3.mul axp sa.g1
  let lg01 := A3.add (A3.mul ax sa.gam01) sa.g1
  let h0 := A3.scaleBall lg0 b2
  let h1 := A3.scaleBall lg1 b2
  let h01 := A3.scaleBall lg01 b2
  let h20 := A3.sq h0
  let h21 := A3.sq h1
  let h201 := A3.mul (A3.add h0 h1) h01
  let lam0 := A3.addBall (A3.add (A3.scaleBall h0 cell.UG) (A3.scaleBall h20 cell.VG)) cell.LG
  let lam1 := A3.addBall (A3.add (A3.scaleBall h1 cell.UG) (A3.scaleBall h21 cell.VG)) cell.LG
  let lam01 := A3.add (A3.scaleBall h01 cell.UG) (A3.scaleBall h201 cell.VG)
  { g0 := sa.g0, g1 := sa.g1, gam01 := sa.gam01
    ay0 := sa.ay0, ay1 := sa.ay1, ay01 := sa.ay01
    h0 := h0, h1 := h1, h01 := h01
    lam0 := lam0, lam1 := lam1, lam01 := lam01 }

private noncomputable def bt3RMidStage1 (LG UG VG x xp : ℝ) : BT3A3Stage1R :=
  let sa := bt3RMidStage1A x xp
  let lg0 := x * sa.g0
  let lg1 := xp * sa.g1
  let lg01 := x * sa.gam01 + sa.g1
  let h0 := 2 * lg0
  let h1 := 2 * lg1
  let h01 := 2 * lg01
  let h20 := h0 * h0
  let h21 := h1 * h1
  let h201 := (h0 + h1) * h01
  let lam0 := LG + (h0 * UG + h20 * VG)
  let lam1 := LG + (h1 * UG + h21 * VG)
  let lam01 := h01 * UG + h201 * VG
  { g0 := sa.g0, g1 := sa.g1, gam01 := sa.gam01
    ay0 := sa.ay0, ay1 := sa.ay1, ay01 := sa.ay01
    h0 := h0, h1 := h1, h01 := h01
    lam0 := lam0, lam1 := lam1, lam01 := lam01 }

private lemma bt3A3MidStage1_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {ax axp : A3} {B : ℝ × ℝ × ℝ → Prop} {x xp : ℝ × ℝ × ℝ → ℝ}
    (hx : A3Ex ax B x) (hxp : A3Ex axp B xp)
    (hay0_ok : (bt3A3MidStage1 cp ax axp).ay0.Ok)
    (hay1_ok : (bt3A3MidStage1 cp ax axp).ay1.Ok)
    (hay01_ok : (bt3A3MidStage1 cp ax axp).ay01.Ok)
    (hh0_ok : (bt3A3MidStage1 cp ax axp).h0.Ok)
    (hh1_ok : (bt3A3MidStage1 cp ax axp).h1.Ok)
    (hh01_ok : (bt3A3MidStage1 cp ax axp).h01.Ok)
    (hlam0_ok : (bt3A3MidStage1 cp ax axp).lam0.Ok)
    (hlam1_ok : (bt3A3MidStage1 cp ax axp).lam1.Ok)
    (hlam01_ok : (bt3A3MidStage1 cp ax axp).lam01.Ok) :
    BT3A3Stage1Ex (bt3A3MidStage1 cp ax axp) B
      (fun p => bt3RMidStage1 c.LG c.UG c.VG (x p) (xp p)) := by
  dsimp only [bt3A3MidStage1, bt3RMidStage1] at hay0_ok hay1_ok hay01_ok hh0_ok hh1_ok hh01_ok hlam0_ok hlam1_ok hlam01_ok ⊢
  have hsa := bt3A3MidStage1A_sound hx hxp hay0_ok hay1_ok hay01_ok
  have hlg0_ok := A3.ok_scaleBall hh0_ok
  have hlg1_ok := A3.ok_scaleBall hh1_ok
  have hlg01_ok := A3.ok_scaleBall hh01_ok
  have hlam0_a := A3.ok_add (A3.ok_addConst hlam0_ok)
  have hlam1_a := A3.ok_add (A3.ok_addConst hlam1_ok)
  have hlam01_a := A3.ok_add hlam01_ok
  have hh20_ok := A3.ok_scaleBall hlam0_a.2
  have hh21_ok := A3.ok_scaleBall hlam1_a.2
  have hh201_ok := A3.ok_scaleBall hlam01_a.2
  have eh0 : A3Ex _ B (fun p => 2 * (x p * (bt3RMidStage1A (x p) (xp p)).g0)) :=
    ((hx.mul hsa.g0 hlg0_ok).scaleBall b2_contains hh0_ok).congr
      (fun p _ => mul_comm _ 2)
  have eh1 : A3Ex _ B (fun p => 2 * (xp p * (bt3RMidStage1A (x p) (xp p)).g1)) :=
    ((hxp.mul hsa.g1 hlg1_ok).scaleBall b2_contains hh1_ok).congr
      (fun p _ => mul_comm _ 2)
  have eh01 : A3Ex _ B (fun p =>
      2 * (x p * (bt3RMidStage1A (x p) (xp p)).gam01 + (bt3RMidStage1A (x p) (xp p)).g1)) :=
    (((hx.mul hsa.gam01 (A3.ok_add hlg01_ok).1).add hsa.g1 hlg01_ok).scaleBall
      b2_contains hh01_ok).congr (fun p _ => mul_comm _ 2)
  have eh20 := eh0.sq hh20_ok
  have eh21 := eh1.sq hh21_ok
  have eh201 := (eh0.add eh1 (A3.ok_mul hh201_ok).1).mul eh01 hh201_ok
  have elam0 : A3Ex _ B (fun p =>
      c.LG + (2 * (x p * (bt3RMidStage1A (x p) (xp p)).g0) * c.UG +
        2 * (x p * (bt3RMidStage1A (x p) (xp p)).g0) *
          (2 * (x p * (bt3RMidStage1A (x p) (xp p)).g0)) * c.VG)) :=
    (((eh0.scaleBall hcp.UG hlam0_a.1).add
      (eh20.scaleBall hcp.VG hlam0_a.2) (A3.ok_addConst hlam0_ok)).addBall hcp.LG).congr
      (fun p _ => add_comm _ c.LG)
  have elam1 : A3Ex _ B (fun p =>
      c.LG + (2 * (xp p * (bt3RMidStage1A (x p) (xp p)).g1) * c.UG +
        2 * (xp p * (bt3RMidStage1A (x p) (xp p)).g1) *
          (2 * (xp p * (bt3RMidStage1A (x p) (xp p)).g1)) * c.VG)) :=
    (((eh1.scaleBall hcp.UG hlam1_a.1).add
      (eh21.scaleBall hcp.VG hlam1_a.2) (A3.ok_addConst hlam1_ok)).addBall hcp.LG).congr
      (fun p _ => add_comm _ c.LG)
  have elam01 := (eh01.scaleBall hcp.UG hlam01_a.1).add
    (eh201.scaleBall hcp.VG hlam01_a.2) hlam01_ok
  exact ⟨hsa.g0, hsa.g1, hsa.gam01, hsa.ay0, hsa.ay1, hsa.ay01,
    eh0, eh1, eh01, elam0, elam1, elam01⟩

private def bt3A3MidNStage2 (al alp : A3) (s : BT3A3Stage1) : A3 × A3 × A3 :=
  let d0 := A3.addBall (A3.mul s.h0 s.lam0) b1
  let d1 := A3.addBall (A3.mul s.h1 s.lam1) b1
  let d01 := A3.add (A3.mul s.h0 s.lam01) (A3.mul s.h01 s.lam1)
  let eta0 := A3.inv d0
  let eta1 := A3.inv d1
  let eta01 := A3.mul (A3.mul (A3.neg d01) eta0) eta1
  let num0 := A3.add al (A3.mul s.g0 s.lam0)
  let num1 := A3.add alp (A3.mul s.g1 s.lam1)
  let num01 := A3.addBall (A3.add (A3.mul s.g0 s.lam01) (A3.mul s.gam01 s.lam1)) b1
  let ne0 := A3.mul num0 eta0
  let ne1 := A3.mul num1 eta1
  let ne01 := A3.add (A3.mul num0 eta01) (A3.mul num01 eta1)
  (A3.scaleBall (A3.mul s.ay0 ne0) b2,
   A3.scaleBall (A3.mul s.ay1 ne1) b2,
   A3.scaleBall (A3.add (A3.mul s.ay0 ne01) (A3.mul s.ay01 ne1)) b2)

private noncomputable def bt3RMidNStage2 (l lp : ℝ) (s : BT3A3Stage1R) : BT3R :=
  let d0 := 1 + s.h0 * s.lam0
  let d1 := 1 + s.h1 * s.lam1
  let d01 := s.h0 * s.lam01 + s.h01 * s.lam1
  let eta0 := d0⁻¹
  let eta1 := d1⁻¹
  let eta01 := (-d01 * eta0) * eta1
  let num0 := l + s.g0 * s.lam0
  let num1 := lp + s.g1 * s.lam1
  let num01 := 1 + (s.g0 * s.lam01 + s.gam01 * s.lam1)
  let ne0 := num0 * eta0
  let ne1 := num1 * eta1
  let ne01 := num0 * eta01 + num01 * eta1
  { c0 := (s.ay0 * ne0) * 2
   , c1 := (s.ay1 * ne1) * 2
   , c01 := (s.ay0 * ne01 + s.ay01 * ne1) * 2 }

private lemma bt3A3MidNFast_eq (cp : CP) (al alp : A3) :
    bt3A3MidNFast cp al alp = bt3A3MidNStage2 al alp (bt3A3MidStage1 cp al alp) := by
  dsimp only [bt3A3MidNFast, bt3A3MidNStage2, bt3A3MidStage1, bt3A3MidStage1A, bt3A3MidStage1G]

private lemma bt3RMidNFast_eq (LG UG VG l lp : ℝ) :
    bt3RMidNFast LG UG VG l lp = bt3RMidNStage2 l lp (bt3RMidStage1 LG UG VG l lp) := by
  dsimp only [bt3RMidNFast, bt3RMidNStage2, bt3RMidStage1, bt3RMidStage1A, bt3RMidStage1G]

private lemma bt3A3MidNStage2_ok {al alp : A3} {s : BT3A3Stage1}
    (h0 : (bt3A3MidNStage2 al alp s).1.Ok)
    (h1 : (bt3A3MidNStage2 al alp s).2.1.Ok)
    (h01 : (bt3A3MidNStage2 al alp s).2.2.Ok) :
    s.ay0.Ok ∧ s.ay1.Ok ∧ s.ay01.Ok ∧
      s.h0.Ok ∧ s.h1.Ok ∧ s.h01.Ok ∧
      s.lam0.Ok ∧ s.lam1.Ok ∧ s.lam01.Ok := by
  dsimp only [bt3A3MidNStage2] at h0 h1 h01
  have hc0 := A3.ok_mul (A3.ok_scaleBall h0)
  have hc1 := A3.ok_mul (A3.ok_scaleBall h1)
  have hc01 := A3.ok_add (A3.ok_scaleBall h01)
  have heta0_ok := (A3.ok_mul hc0.2).2
  have heta1_ok := (A3.ok_mul hc1.2).2
  have heta01_ok := (A3.ok_mul (A3.ok_add (A3.ok_mul hc01.1).2).1).2
  have hd0_m := A3.ok_mul (A3.ok_addConst (A3.ok_inv heta0_ok))
  have hd1_m := A3.ok_mul (A3.ok_addConst (A3.ok_inv heta1_ok))
  have hd01_a := A3.ok_add (A3.ok_neg (A3.ok_mul (A3.ok_mul heta01_ok).1).1)
  have hd01_m1 := A3.ok_mul hd01_a.1
  have hd01_m2 := A3.ok_mul hd01_a.2
  exact ⟨hc0.1, hc1.1, (A3.ok_mul hc01.2).1,
    hd0_m.1, hd1_m.1, hd01_m2.1, hd0_m.2, hd1_m.2, hd01_m1.2⟩

private lemma bt3A3MidNStage2_sound {al alp : A3} {B : ℝ × ℝ × ℝ → Prop}
    {l lp : ℝ × ℝ × ℝ → ℝ} {s : BT3A3Stage1} {sr : ℝ × ℝ × ℝ → BT3A3Stage1R}
    (hl : A3Ex al B l) (hlp : A3Ex alp B lp) (hs : BT3A3Stage1Ex s B sr)
    (h0 : (bt3A3MidNStage2 al alp s).1.Ok)
    (h1 : (bt3A3MidNStage2 al alp s).2.1.Ok)
    (h01 : (bt3A3MidNStage2 al alp s).2.2.Ok) :
    A3Ex (bt3A3MidNStage2 al alp s).1 B (fun p => (bt3RMidNStage2 (l p) (lp p) (sr p)).c0) ∧
    A3Ex (bt3A3MidNStage2 al alp s).2.1 B (fun p => (bt3RMidNStage2 (l p) (lp p) (sr p)).c1) ∧
    A3Ex (bt3A3MidNStage2 al alp s).2.2 B (fun p => (bt3RMidNStage2 (l p) (lp p) (sr p)).c01) := by
  dsimp only [bt3A3MidNStage2, bt3RMidNStage2] at h0 h1 h01 ⊢
  have hc0 := A3.ok_mul (A3.ok_scaleBall h0)
  have hc1 := A3.ok_mul (A3.ok_scaleBall h1)
  have hc01 := A3.ok_add (A3.ok_scaleBall h01)
  have hne01_a := A3.ok_add (A3.ok_mul hc01.1).2
  have heta01_ok := (A3.ok_mul hne01_a.1).2
  have heta01_a := A3.ok_mul heta01_ok
  have hd01_ok := A3.ok_neg (A3.ok_mul heta01_a.1).1
  have hd01_a := A3.ok_add hd01_ok
  have heta0_ok := (A3.ok_mul hc0.2).2
  have heta1_ok := (A3.ok_mul hc1.2).2
  have hd0_ok := A3.ok_inv heta0_ok
  have hd1_ok := A3.ok_inv heta1_ok
  have hnum0_ok := (A3.ok_mul hc0.2).1
  have hnum1_ok := (A3.ok_mul hc1.2).1
  have hnum01_ok := (A3.ok_mul hne01_a.2).1
  have hnum01_a := A3.ok_add (A3.ok_addConst hnum01_ok)
  have ed0 : A3Ex _ B (fun p => 1 + (sr p).h0 * (sr p).lam0) :=
    ((hs.h0.mul hs.lam0 (A3.ok_addConst hd0_ok)).addBall b1_contains).congr
      (fun p _ => add_comm _ 1)
  have ed1 : A3Ex _ B (fun p => 1 + (sr p).h1 * (sr p).lam1) :=
    ((hs.h1.mul hs.lam1 (A3.ok_addConst hd1_ok)).addBall b1_contains).congr
      (fun p _ => add_comm _ 1)
  have ed01 := (hs.h0.mul hs.lam01 hd01_a.1).add (hs.h01.mul hs.lam1 hd01_a.2) hd01_ok
  have eeta0 := (ed0.inv heta0_ok).2
  have eeta1 := (ed1.inv heta1_ok).2
  have eeta01 := ((ed01.neg (A3.ok_mul heta01_a.1).1).mul eeta0 heta01_a.1).mul eeta1 heta01_ok
  have enum0 := hl.add (hs.g0.mul hs.lam0 (A3.ok_add hnum0_ok).2) hnum0_ok
  have enum1 := hlp.add (hs.g1.mul hs.lam1 (A3.ok_add hnum1_ok).2) hnum1_ok
  have enum01 : A3Ex _ B (fun p => 1 + ((sr p).g0 * (sr p).lam01 + (sr p).gam01 * (sr p).lam1)) :=
    (((hs.g0.mul hs.lam01 hnum01_a.1).add
      (hs.gam01.mul hs.lam1 hnum01_a.2) (A3.ok_addConst hnum01_ok)).addBall b1_contains).congr
      (fun p _ => add_comm _ 1)
  have ene0 := enum0.mul eeta0 hc0.2
  have ene1 := enum1.mul eeta1 hc1.2
  have ene01 := (enum0.mul eeta01 hne01_a.1).add (enum01.mul eeta1 hne01_a.2) (A3.ok_mul hc01.1).2
  have ec0 := (hs.ay0.mul ene0 (A3.ok_scaleBall h0)).scaleBall b2_contains h0
  have ec1 := (hs.ay1.mul ene1 (A3.ok_scaleBall h1)).scaleBall b2_contains h1
  have ec01 := ((hs.ay0.mul ene01 hc01.1).add (hs.ay01.mul ene1 hc01.2)
    (A3.ok_scaleBall h01)).scaleBall b2_contains h01
  exact ⟨ec0, ec1, ec01⟩

lemma bt3A3MidNFast_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {al alp : A3} {B : ℝ × ℝ × ℝ → Prop} {l lp : ℝ × ℝ × ℝ → ℝ}
    (hl : A3Ex al B l) (hlp : A3Ex alp B lp)
    (h0 : (bt3A3MidNFast cp al alp).1.Ok)
    (h1 : (bt3A3MidNFast cp al alp).2.1.Ok)
    (h01 : (bt3A3MidNFast cp al alp).2.2.Ok) :
    A3Ex (bt3A3MidNFast cp al alp).1 B (fun p => (bt3RMidNFast c.LG c.UG c.VG (l p) (lp p)).c0) ∧
    A3Ex (bt3A3MidNFast cp al alp).2.1 B (fun p => (bt3RMidNFast c.LG c.UG c.VG (l p) (lp p)).c1) ∧
    A3Ex (bt3A3MidNFast cp al alp).2.2 B (fun p => (bt3RMidNFast c.LG c.UG c.VG (l p) (lp p)).c01) := by
  rw [bt3A3MidNFast_eq] at h0 h1 h01 ⊢
  simp_rw [bt3RMidNFast_eq]
  have hok := bt3A3MidNStage2_ok h0 h1 h01
  have hs1 := bt3A3MidStage1_sound hcp hl hlp hok.1 hok.2.1 hok.2.2.1
    hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2.1
    hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2
  exact bt3A3MidNStage2_sound hl hlp hs1 h0 h1 h01

private def bt3A3MidRStage2 (au aup : A3) (s : BT3A3Stage1) : A3 × A3 × A3 :=
  let d0 := A3.addBall (A3.mul s.h0 s.lam0) b1
  let d1 := A3.addBall (A3.mul s.h1 s.lam1) b1
  let d01 := A3.add (A3.mul s.h0 s.lam01) (A3.mul s.h01 s.lam1)
  let eta0 := A3.inv d0
  let eta1 := A3.inv d1
  let eta01 := A3.mul (A3.mul (A3.neg d01) eta0) eta1
  let num0 := A3.add s.g0 (A3.mul au s.lam0)
  let num1 := A3.add s.g1 (A3.mul aup s.lam1)
  let num01 := A3.add s.gam01 (A3.add (A3.mul au s.lam01) s.lam1)
  let ne0 := A3.mul num0 eta0
  let ne1 := A3.mul num1 eta1
  let ne01 := A3.add (A3.mul num0 eta01) (A3.mul num01 eta1)
  let ga0 := A3.mul s.g0 s.ay0
  let ga1 := A3.mul s.g1 s.ay1
  let ga01 := A3.add (A3.mul s.g0 s.ay01) (A3.mul s.gam01 s.ay1)
  (A3.scaleBall (A3.mul ga0 ne0) b2,
   A3.scaleBall (A3.mul ga1 ne1) b2,
   A3.scaleBall (A3.add (A3.mul ga0 ne01) (A3.mul ga01 ne1)) b2)

private noncomputable def bt3RMidRStage2 (u up : ℝ) (s : BT3A3Stage1R) : BT3R :=
  let d0 := 1 + s.h0 * s.lam0
  let d1 := 1 + s.h1 * s.lam1
  let d01 := s.h0 * s.lam01 + s.h01 * s.lam1
  let eta0 := d0⁻¹
  let eta1 := d1⁻¹
  let eta01 := (-d01 * eta0) * eta1
  let num0 := s.g0 + u * s.lam0
  let num1 := s.g1 + up * s.lam1
  let num01 := s.gam01 + (u * s.lam01 + s.lam1)
  let ne0 := num0 * eta0
  let ne1 := num1 * eta1
  let ne01 := num0 * eta01 + num01 * eta1
  let ga0 := s.g0 * s.ay0
  let ga1 := s.g1 * s.ay1
  let ga01 := s.g0 * s.ay01 + s.gam01 * s.ay1
  { c0 := (ga0 * ne0) * 2
   , c1 := (ga1 * ne1) * 2
   , c01 := (ga0 * ne01 + ga01 * ne1) * 2 }

private lemma bt3A3MidRFast_eq (cp : CP) (au aup : A3) :
    bt3A3MidRFast cp au aup = bt3A3MidRStage2 au aup (bt3A3MidStage1 cp au aup) := by
  dsimp only [bt3A3MidRFast, bt3A3MidRStage2, bt3A3MidStage1, bt3A3MidStage1A, bt3A3MidStage1G]

private lemma bt3RMidRFast_eq (LG UG VG u up : ℝ) :
    bt3RMidRFast LG UG VG u up = bt3RMidRStage2 u up (bt3RMidStage1 LG UG VG u up) := by
  dsimp only [bt3RMidRFast, bt3RMidRStage2, bt3RMidStage1, bt3RMidStage1A, bt3RMidStage1G]

private lemma bt3A3MidRStage2_ok {au aup : A3} {s : BT3A3Stage1}
    (h0 : (bt3A3MidRStage2 au aup s).1.Ok)
    (h1 : (bt3A3MidRStage2 au aup s).2.1.Ok)
    (h01 : (bt3A3MidRStage2 au aup s).2.2.Ok) :
    s.ay0.Ok ∧ s.ay1.Ok ∧ s.ay01.Ok ∧
      s.h0.Ok ∧ s.h1.Ok ∧ s.h01.Ok ∧
      s.lam0.Ok ∧ s.lam1.Ok ∧ s.lam01.Ok := by
  dsimp only [bt3A3MidRStage2] at h0 h1 h01
  have hc0 := A3.ok_mul (A3.ok_scaleBall h0)
  have hc1 := A3.ok_mul (A3.ok_scaleBall h1)
  have hc01 := A3.ok_add (A3.ok_scaleBall h01)
  have hga0_m := A3.ok_mul hc0.1
  have hga1_m := A3.ok_mul hc1.1
  have hga01_a := A3.ok_add (A3.ok_mul hc01.2).1
  have heta0_ok := (A3.ok_mul hc0.2).2
  have heta1_ok := (A3.ok_mul hc1.2).2
  have heta01_ok := (A3.ok_mul (A3.ok_add (A3.ok_mul hc01.1).2).1).2
  have hd0_m := A3.ok_mul (A3.ok_addConst (A3.ok_inv heta0_ok))
  have hd1_m := A3.ok_mul (A3.ok_addConst (A3.ok_inv heta1_ok))
  have hd01_a := A3.ok_add (A3.ok_neg (A3.ok_mul (A3.ok_mul heta01_ok).1).1)
  have hd01_m1 := A3.ok_mul hd01_a.1
  have hd01_m2 := A3.ok_mul hd01_a.2
  exact ⟨hga0_m.2, hga1_m.2, (A3.ok_mul hga01_a.1).2,
    hd0_m.1, hd1_m.1, hd01_m2.1, hd0_m.2, hd1_m.2, hd01_m1.2⟩

private lemma bt3A3MidRStage2_sound {au aup : A3} {B : ℝ × ℝ × ℝ → Prop}
    {u up : ℝ × ℝ × ℝ → ℝ} {s : BT3A3Stage1} {sr : ℝ × ℝ × ℝ → BT3A3Stage1R}
    (hu : A3Ex au B u) (hup : A3Ex aup B up) (hs : BT3A3Stage1Ex s B sr)
    (h0 : (bt3A3MidRStage2 au aup s).1.Ok)
    (h1 : (bt3A3MidRStage2 au aup s).2.1.Ok)
    (h01 : (bt3A3MidRStage2 au aup s).2.2.Ok) :
    A3Ex (bt3A3MidRStage2 au aup s).1 B (fun p => (bt3RMidRStage2 (u p) (up p) (sr p)).c0) ∧
    A3Ex (bt3A3MidRStage2 au aup s).2.1 B (fun p => (bt3RMidRStage2 (u p) (up p) (sr p)).c1) ∧
    A3Ex (bt3A3MidRStage2 au aup s).2.2 B (fun p => (bt3RMidRStage2 (u p) (up p) (sr p)).c01) := by
  dsimp only [bt3A3MidRStage2, bt3RMidRStage2] at h0 h1 h01 ⊢
  have hc0 := A3.ok_mul (A3.ok_scaleBall h0)
  have hc1 := A3.ok_mul (A3.ok_scaleBall h1)
  have hc01 := A3.ok_add (A3.ok_scaleBall h01)
  have hga01_ok := (A3.ok_mul hc01.2).1
  have hga01_a := A3.ok_add hga01_ok
  have hne01_a := A3.ok_add (A3.ok_mul hc01.1).2
  have heta01_ok := (A3.ok_mul hne01_a.1).2
  have heta01_a := A3.ok_mul heta01_ok
  have hd01_ok := A3.ok_neg (A3.ok_mul heta01_a.1).1
  have hd01_a := A3.ok_add hd01_ok
  have heta0_ok := (A3.ok_mul hc0.2).2
  have heta1_ok := (A3.ok_mul hc1.2).2
  have hd0_ok := A3.ok_inv heta0_ok
  have hd1_ok := A3.ok_inv heta1_ok
  have hnum0_ok := (A3.ok_mul hc0.2).1
  have hnum1_ok := (A3.ok_mul hc1.2).1
  have hnum01_ok := (A3.ok_mul hne01_a.2).1
  have hnum01_a := A3.ok_add hnum01_ok
  have ed0 : A3Ex _ B (fun p => 1 + (sr p).h0 * (sr p).lam0) :=
    ((hs.h0.mul hs.lam0 (A3.ok_addConst hd0_ok)).addBall b1_contains).congr
      (fun p _ => add_comm _ 1)
  have ed1 : A3Ex _ B (fun p => 1 + (sr p).h1 * (sr p).lam1) :=
    ((hs.h1.mul hs.lam1 (A3.ok_addConst hd1_ok)).addBall b1_contains).congr
      (fun p _ => add_comm _ 1)
  have ed01 := (hs.h0.mul hs.lam01 hd01_a.1).add (hs.h01.mul hs.lam1 hd01_a.2) hd01_ok
  have eeta0 := (ed0.inv heta0_ok).2
  have eeta1 := (ed1.inv heta1_ok).2
  have eeta01 := ((ed01.neg (A3.ok_mul heta01_a.1).1).mul eeta0 heta01_a.1).mul eeta1 heta01_ok
  have enum0 := hs.g0.add (hu.mul hs.lam0 (A3.ok_add hnum0_ok).2) hnum0_ok
  have enum1 := hs.g1.add (hup.mul hs.lam1 (A3.ok_add hnum1_ok).2) hnum1_ok
  have enum01 := hs.gam01.add ((hu.mul hs.lam01 (A3.ok_add hnum01_a.2).1).add hs.lam1 hnum01_a.2)
    hnum01_ok
  have ene0 := enum0.mul eeta0 hc0.2
  have ene1 := enum1.mul eeta1 hc1.2
  have ene01 := (enum0.mul eeta01 hne01_a.1).add (enum01.mul eeta1 hne01_a.2) (A3.ok_mul hc01.1).2
  have ega0 := hs.g0.mul hs.ay0 hc0.1
  have ega1 := hs.g1.mul hs.ay1 hc1.1
  have ega01 := (hs.g0.mul hs.ay01 hga01_a.1).add (hs.gam01.mul hs.ay1 hga01_a.2) hga01_ok
  have ec0 := (ega0.mul ene0 (A3.ok_scaleBall h0)).scaleBall b2_contains h0
  have ec1 := (ega1.mul ene1 (A3.ok_scaleBall h1)).scaleBall b2_contains h1
  have ec01 := ((ega0.mul ene01 hc01.1).add (ega01.mul ene1 hc01.2)
    (A3.ok_scaleBall h01)).scaleBall b2_contains h01
  exact ⟨ec0, ec1, ec01⟩

lemma bt3A3MidRFast_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {au aup : A3} {B : ℝ × ℝ × ℝ → Prop} {u up : ℝ × ℝ × ℝ → ℝ}
    (hu : A3Ex au B u) (hup : A3Ex aup B up)
    (h0 : (bt3A3MidRFast cp au aup).1.Ok)
    (h1 : (bt3A3MidRFast cp au aup).2.1.Ok)
    (h01 : (bt3A3MidRFast cp au aup).2.2.Ok) :
    A3Ex (bt3A3MidRFast cp au aup).1 B (fun p => (bt3RMidRFast c.LG c.UG c.VG (u p) (up p)).c0) ∧
    A3Ex (bt3A3MidRFast cp au aup).2.1 B (fun p => (bt3RMidRFast c.LG c.UG c.VG (u p) (up p)).c1) ∧
    A3Ex (bt3A3MidRFast cp au aup).2.2 B (fun p => (bt3RMidRFast c.LG c.UG c.VG (u p) (up p)).c01) := by
  rw [bt3A3MidRFast_eq] at h0 h1 h01 ⊢
  simp_rw [bt3RMidRFast_eq]
  have hok := bt3A3MidRStage2_ok h0 h1 h01
  have hs1 := bt3A3MidStage1_sound hcp hu hup hok.1 hok.2.1 hok.2.2.1
    hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2.1
    hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2
  exact bt3A3MidRStage2_sound hu hup hs1 h0 h1 h01

set_option maxHeartbeats 800000 in
private lemma eval3A3_sound {cp : CP} {c : CellIII} (hcp : CPSound cp c)
    {bl bu bd : Ball48}
    (hyOk : (eval3A3 cp (A3.varX bl) (A3.varY bu) (A3.varZ bd)).1.Ok)
    (heOk : (eval3A3 cp (A3.varX bl) (A3.varY bu) (A3.varZ bd)).2.Ok) :
    let B := fun p : ℝ × ℝ × ℝ => bl.contains p.1 ∧ bu.contains p.2.1 ∧ bd.contains p.2.2
    A3Ex (eval3A3 cp (A3.varX bl) (A3.varY bu) (A3.varZ bd)).1 B
      (fun p => (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu p.1 p.2.1 p.2.2).1) ∧
    A3Ex (eval3A3 cp (A3.varX bl) (A3.varY bu) (A3.varZ bd)).2 B
      (fun p => (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu p.1 p.2.1 p.2.2).2) := by
  intro B
  dsimp only [eval3A3] at hyOk heOk ⊢
  revert hyOk heOk
  set al := A3.varX bl
  set au := A3.varY bu
  set ad := A3.varZ bd
  set omD := A3.subBall b1 ad
  set sRho2 := A3.mul (A3.scaleBall ad b4) omD
  set l2 := A3.sq al
  set u2 := A3.sq au
  set z3 := A3.sub (A3.subBall b1 l2) u2
  set dz := A3.mul ad z3
  set lp := A3.sqrt (A3.add l2 dz)
  set up := A3.sqrt (A3.add u2 dz)
  set nTup := bt3A3MidNFast cp al lp
  set rTup := bt3A3MidRFast cp au up
  set y3 := A3.add (A3.add nTup.2.1 (A3.div (A3.mul l2 nTup.2.2) (A3.add al lp)))
                   (A3.div (A3.add rTup.2.1 (A3.mul au rTup.2.2)) (A3.add au up))
  set invZ3 := A3.inv z3
  set k3 := A3.mul (A3.div y3 (A3.scaleBall omD b8)) invZ3
  set t1 := A3.mul au rTup.1
  set t0 := A3.mul l2 nTup.1
  set lamTerm := A3.mul (A3.mul sRho2 (A3.sq z3)) k3
  set theta := A3.subBall b1 (A3.mul (A3.scaleBall (A3.sub t1 t0) cp.invG0) invZ3)
  intro hyOk heOk
  have he_sub := A3.ok_sub heOk
  have he_mul := A3.ok_mul he_sub.1
  have hk3_ok := he_mul.1
  have hsig_lam := A3.ok_add he_mul.2
  have hsig := A3.ok_add hsig_lam.1
  have ht1_sc := A3.ok_scaleBall hsig.1
  have ht0_sc := A3.ok_scaleBall hsig.2
  have hr0_ok := (A3.ok_mul ht1_sc).2
  have hn0_ok := (A3.ok_mul ht0_sc).2
  have hlamT_sc := A3.ok_scaleBall hsig_lam.2
  have hlamT_a := A3.ok_mul hlamT_sc
  have hlamT_b := A3.ok_mul hlamT_a.1
  have hsRho2_ok := hlamT_b.1
  have hz3sq_ok := hlamT_b.2
  have htheta_sc := A3.ok_scaleBall he_sub.2
  have htheta_sq := A3.ok_sq htheta_sc
  have htheta_m := A3.ok_mul (A3.ok_subBall htheta_sq)
  have hinvZ3_ok := htheta_m.2
  have hz3_ok := A3.ok_inv hinvZ3_ok
  have hk3_m := A3.ok_mul hk3_ok
  have hk3_div := A3.ok_div hk3_m.1
  have homD8_ok := hk3_div.2
  have hy3_add := A3.ok_add hyOk
  have hy3_n := A3.ok_add hy3_add.1
  have hn1_ok := hy3_n.1
  have hnDiv_ok := hy3_n.2
  have hnDiv_d := A3.ok_div hnDiv_ok
  have hn01_ok := (A3.ok_mul hnDiv_d.1).2
  have hlp_ok := (A3.ok_add hnDiv_d.2).2
  have hrDiv_ok := hy3_add.2
  have hrDiv_d := A3.ok_div hrDiv_ok
  have hrDiv_add := A3.ok_add hrDiv_d.1
  have hr1_ok := hrDiv_add.1
  have hr01_ok := (A3.ok_mul hrDiv_add.2).2
  have hup_ok := (A3.ok_add hrDiv_d.2).2
  have hlp_add := A3.ok_add (A3.ok_sqrt hlp_ok)
  have hl2_ok := hlp_add.1
  have hdz_ok := hlp_add.2
  have hup_add := A3.ok_add (A3.ok_sqrt hup_ok)
  have hz3_a := A3.ok_sub hz3_ok
  have el : A3Ex al B (fun p => p.1) := ⟨_, _, _, A3Sound.varX.mono fun _ h => h.1⟩
  have eu : A3Ex au B (fun p => p.2.1) := ⟨_, _, _, A3Sound.varY.mono fun _ h => h.2.1⟩
  have ed : A3Ex ad B (fun p => p.2.2) := ⟨_, _, _, A3Sound.varZ.mono fun _ h => h.2.2⟩
  have eomD := A3Ex.subBall b1_contains ed (A3.ok_scaleBall homD8_ok)
  have esRho2 : A3Ex sRho2 B (fun p => (4 * p.2.2) * (1 - p.2.2)) :=
    ((ed.scaleBall b4_contains (A3.ok_mul hsRho2_ok).1).mul eomD hsRho2_ok).congr
      (fun p _ => by ring)
  have el2 := el.sq hl2_ok
  have eu2 := eu.sq hz3_a.2
  have ez3 := (A3Ex.subBall b1_contains el2 hz3_a.1).sub eu2 hz3_ok
  have edz := ed.mul ez3 hdz_ok
  have elp := ((el2.add edz (A3.ok_sqrt hlp_ok)).sqrt hlp_ok).2
  have eup := ((eu2.add edz (A3.ok_sqrt hup_ok)).sqrt hup_ok).2
  have enT := bt3A3MidNFast_sound hcp el elp hn0_ok hn1_ok hn01_ok
  have erT := bt3A3MidRFast_sound hcp eu eup hr0_ok hr1_ok hr01_ok
  have ey3 : A3Ex y3 B
      (fun p => (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu p.1 p.2.1 p.2.2).1) := by
    have ep1 := ((el2.mul enT.2.2 hnDiv_d.1).div (el.add elp hnDiv_d.2) hnDiv_ok).2
    have ep2 := (((erT.2.1.add (eu.mul erT.2.2 hrDiv_add.2) hrDiv_d.1).div
      (eu.add eup hrDiv_d.2) hrDiv_ok).2)
    exact ((enT.2.1.add ep1 hy3_add.1).add ep2 hyOk).congr (fun p _ => rfl)
  have einvZ3 := (ez3.inv hinvZ3_ok).2
  have ek3 : A3Ex k3 B
      (fun p => ((eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu p.1 p.2.1 p.2.2).1 *
        (8 * (1 - p.2.2))⁻¹) * ((1 - p.1 * p.1) - p.2.1 * p.2.1)⁻¹) :=
    (((ey3.div (eomD.scaleBall b8_contains homD8_ok) hk3_m.1).2).mul einvZ3 hk3_ok).congr
      (fun p _ => by dsimp only [eval3R]; rw [div_eq_mul_inv, mul_comm (1 - p.2.2) 8])
  have et1 := eu.mul erT.1 ht1_sc
  have et0 := el2.mul enT.1 ht0_sc
  have elamTerm := (esRho2.mul (ez3.sq hz3sq_ok) hlamT_a.1).mul ek3 hlamT_sc
  have etheta := A3Ex.subBall b1_contains
    (((et1.sub et0 (A3.ok_scaleBall htheta_m.1)).scaleBall hcp.invG0
      htheta_m.1).mul einvZ3 (A3.ok_subBall htheta_sq)) htheta_sq
  have ee3 : A3Ex _ B
      (fun p => (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu p.1 p.2.1 p.2.2).2) :=
    ((ek3.mul
      (((et1.scaleBall hcp.alpha hsig.1).add (et0.scaleBall hcp.omAlpha hsig.2) hsig_lam.1).add
        (elamTerm.scaleBall hcp.Lambda hsig_lam.2) he_mul.2) he_sub.1).sub
      ((etheta.sq htheta_sc).scaleBall hcp.mu he_sub.2) heOk).congr (fun p _ => by
        dsimp only [eval3R]
        rw [mul_comm _ c.alpha, mul_comm _ (1 - c.alpha), mul_comm _ c.Lam, mul_comm _ c.mu])
  exact ⟨ey3, ee3⟩

/-! ### 4. `case3FastLeafPred`, `pred3Fast3D_sound{_3d}`, and `s1_case3_sound{_3d}` -/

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

private lemma eval3B_sRho2_inv8omD_ok {cp : CP} {bsRho2 binv8omD bl bu bd : Ball48}
    (heOk : (eval3B cp bsRho2 binv8omD bl bu bd).2.ok = true) :
    bsRho2.ok = true ∧ binv8omD.ok = true := by
  dsimp only [eval3B] at heOk
  have he3 := bSub_ok heOk
  have hk3_m := bMul_ok he3.1
  have hinv8_ok := (bMul_ok (bMul_ok hk3_m.1).1).2
  have hlamT_ok := (bMul_ok (bAdd_ok hk3_m.2).2).2
  have hsRho2_ok := (bMul_ok (bMul_ok hlamT_ok).1).1
  exact ⟨hsRho2_ok, hinv8_ok⟩

/-- Computable leaf predicate for `treeLeafCheck2D`/`treeLeafCheck3D` ensuring `mvf3`
    center-ball cap and radius floors on every `leaf false` node of `SplitTree{2D,3D}Fast`. -/
def case3FastLeafPred (cp : CP) (B : Nat) (bl bu bd : Ball48) : Bool :=
  let dc := bCenter bd
  let omDC := bSub b1 dc
  let sRho2C := bMul (bMul b4 dc) omDC
  let inv8omDC := bInv (bMul b8 omDC)
  let p := eval3B cp sRho2C inv8omDC (bCenter bl) (bCenter bu) dc
  let y3C := p.1
  let e3C := p.2
  Bool.and (Nat.ble y3C.mid (O48 + B * S48))
    (Bool.and (Nat.ble e3C.mid (O48 + B * S48))
      (Bool.and (Bool.or (Nat.beq bl.rad 0) (Nat.ble (B * S48) (((O48 / 2) * bl.rad) / S48)))
        (Bool.and (Bool.or (Nat.beq bu.rad 0) (Nat.ble (B * S48) (((O48 / 2) * bu.rad) / S48)))
          (Bool.or (Nat.beq bd.rad 0) (Nat.ble (B * S48) (((O48 / 2) * bd.rad) / S48))))))

private def pred3Fast_h0 : Unit := ()
private def pred3Fast_h1 : Unit := let _ := pred3Fast_h0; ()
private def pred3Fast_h2 : Unit := let _ := pred3Fast_h1; ()
private def pred3Fast_h3 : Unit := let _ := pred3Fast_h2; ()
private def pred3Fast_h4 : Unit := let _ := pred3Fast_h3; ()
private def pred3Fast_h5 : Unit := let _ := pred3Fast_h4; ()
private def pred3Fast_h6 : Unit := let _ := pred3Fast_h5; ()
private def pred3Fast_h7 : Unit := let _ := pred3Fast_h6; ()
private def pred3Fast_h8 : Unit := let _ := pred3Fast_h7; ()
private def pred3Fast_h9 : Unit := let _ := pred3Fast_h8; ()
private def pred3Fast_h10 : Unit := let _ := pred3Fast_h9; ()
private def pred3Fast_h11 : Unit := let _ := pred3Fast_h10; ()
private def pred3Fast_h12 : Unit := let _ := pred3Fast_h11; ()
private def pred3Fast_h13 : Unit := let _ := pred3Fast_h12; ()
private def pred3Fast_h14 : Unit := let _ := pred3Fast_h13; ()
private def pred3Fast_h15 : Unit := let _ := pred3Fast_h14; ()

-- Height-matched (`regular 17`) wrapper so kernel `is_def_eq` unfolds both sides together
-- before reducing `match_1` into `eval3B`/`eval3A3`.
set_option linter.auxLemma false in
private def pred3Fast3D_body
    (fB : CP → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 × Ball48)
    (fA : CP → A3 → A3 → A3 → A3 × A3)
    (cell : CP) (l u d : Ball48) : Bool :=
  let _ := pred3Fast_h15
  let dc := bCenter d
  let omDC := bSub b1 dc
  let sRho2C := bMul (bMul b4 dc) omDC
  let inv8omDC := bInv (bMul b8 omDC)
  predS1Case1.match_1 (fun _ => Bool)
    (fB cell sRho2C inv8omDC (bCenter l) (bCenter u) dc)
    (fun y3C e3C =>
      Bool.casesOn (Bool.and (bIsPos y3C) (bIsPos e3C)) false
        (evalMidM4Bot2A3V7.match_1 (fun _ => Bool)
          (fA cell (A3.varX l) (A3.varY u) (A3.varZ d))
          (fun y3A e3A =>
            let dl := bRad l.rad
            let du := bRad u.rad
            let dd := bRad d.rad
            Bool.and (mvf3 y3C y3A dl du dd) (mvf3 e3C e3A dl du dd))))

private lemma pred3Fast3D_helper
    (fB : CP → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 × Ball48)
    (fA : CP → A3 → A3 → A3 → A3 × A3)
    {cell : CP} {l u d : Ball48}
    (h : pred3Fast3D_body fB fA cell l u d = true) :
    let dc := bCenter d
    let omDC := bSub b1 dc
    let sRho2C := bMul (bMul b4 dc) omDC
    let inv8omDC := bInv (bMul b8 omDC)
    let y3C := (fB cell sRho2C inv8omDC (bCenter l) (bCenter u) dc).1
    let e3C := (fB cell sRho2C inv8omDC (bCenter l) (bCenter u) dc).2
    let y3A := (fA cell (A3.varX l) (A3.varY u) (A3.varZ d)).1
    let e3A := (fA cell (A3.varX l) (A3.varY u) (A3.varZ d)).2
    bIsPos y3C = true ∧ bIsPos e3C = true ∧
      mvf3 y3C y3A (bRad l.rad) (bRad u.rad) (bRad d.rad) = true ∧
      mvf3 e3C e3A (bRad l.rad) (bRad u.rad) (bRad d.rad) = true := by
  delta pred3Fast3D_body at h
  dsimp only at h ⊢
  generalize fB cell (bMul (bMul b4 (bCenter d)) (bSub b1 (bCenter d)))
    (bInv (bMul b8 (bSub b1 (bCenter d)))) (bCenter l) (bCenter u) (bCenter d) = pB at h ⊢
  generalize fA cell (A3.varX l) (A3.varY u) (A3.varZ d) = pA at h ⊢
  rcases pB with ⟨b1, b2⟩
  rcases pA with ⟨a1, a2⟩
  cases h1 : bIsPos b1
  · simp [h1] at h
  · cases h2 : bIsPos b2
    · simp [h1, h2] at h
    · simp only [h1, h2, Bool.true_and, Bool.and_eq_true] at h
      exact ⟨rfl, rfl, h.1, h.2⟩

private lemma pred3Fast3D_extract {cell : CP} {l u d : Ball48}
    (h : pred3Fast3D cell l u d = true) :
    let dc := bCenter d
    let omDC := bSub b1 dc
    let sRho2C := bMul (bMul b4 dc) omDC
    let inv8omDC := bInv (bMul b8 omDC)
    let y3C := (eval3B cell sRho2C inv8omDC (bCenter l) (bCenter u) dc).1
    let e3C := (eval3B cell sRho2C inv8omDC (bCenter l) (bCenter u) dc).2
    let y3A := (eval3A3 cell (A3.varX l) (A3.varY u) (A3.varZ d)).1
    let e3A := (eval3A3 cell (A3.varX l) (A3.varY u) (A3.varZ d)).2
    bIsPos y3C = true ∧ bIsPos e3C = true ∧
      mvf3 y3C y3A (bRad l.rad) (bRad u.rad) (bRad d.rad) = true ∧
      mvf3 e3C e3A (bRad l.rad) (bRad u.rad) (bRad d.rad) = true := by
  have h' : pred3Fast3D_body eval3B eval3A3 cell l u d = true := by
    delta pred3Fast3D at h
    delta pred3Fast3D_body
    exact h
  exact pred3Fast3D_helper eval3B eval3A3 h'

set_option maxRecDepth 32768 in
/-- Soundness of `pred3Fast3D` on `(l, u, d)` with `c.d0 ≤ d ≤ c.d1`, `0 ≤ l`, `0 ≤ u`,
    `l² + u² < 1`, when `case3FastLeafPred` holds on the leaf box. -/
theorem pred3Fast3D_sound_3d {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hs : CellSaneIII c)
    {bl bu bd : Ball48} {B : Nat} {l u d : ℝ}
    (hd0 : c.d0 ≤ d) (hd1 : d ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1)
    (hl_ok : bl.ok = true) (hu_ok : bu.ok = true) (hd_ok : bd.ok = true)
    (hl : bl.contains l) (hu : bu.contains u) (hd : bd.contains d)
    (hleaf : case3FastLeafPred cp B bl bu bd = true)
    (hpred : pred3Fast3D cp bl bu bd = true) :
    0 < pairDIII c d (l ^ 2) (1 - u ^ 2) ∧
      4 * d * (1 - d) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
        pairDIII c d (l ^ 2) (1 - u ^ 2) *
          (pairSIII c (l ^ 2) (1 - u ^ 2) +
            c.Lam * pairDIII c d (l ^ 2) (1 - u ^ 2)) := by
  dsimp only [case3FastLeafPred] at hleaf
  set dc := bCenter bd
  set omDC := bSub b1 dc
  set sRho2C := bMul (bMul b4 dc) omDC
  set inv8omDC := bInv (bMul b8 omDC)
  set y3C := (eval3B cp sRho2C inv8omDC (bCenter bl) (bCenter bu) dc).1
  set e3C := (eval3B cp sRho2C inv8omDC (bCenter bl) (bCenter bu) dc).2
  rcases pred3Fast3D_extract hpred with ⟨hyPos, hePos, hyMvf, heMvf⟩
  rcases Bool.and_eq_true_iff.mp hleaf with ⟨hyCapB, hleaf1⟩
  rcases Bool.and_eq_true_iff.mp hleaf1 with ⟨heCapB, hleaf2⟩
  rcases Bool.and_eq_true_iff.mp hleaf2 with ⟨hrlB, hleaf3⟩
  rcases Bool.and_eq_true_iff.mp hleaf3 with ⟨hruB, hrdB⟩
  have hyCap : y3C.mid ≤ O48 + B * S48 := Nat.le_of_ble_eq_true hyCapB
  have heCap : e3C.mid ≤ O48 + B * S48 := Nat.le_of_ble_eq_true heCapB
  have hrl : bl.rad = 0 ∨ B * S48 ≤ ((O48 / 2) * bl.rad) / S48 := by
    rcases Bool.or_eq_true_iff.mp hrlB with h0 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.le_of_ble_eq_true hle)
  have hru : bu.rad = 0 ∨ B * S48 ≤ ((O48 / 2) * bu.rad) / S48 := by
    rcases Bool.or_eq_true_iff.mp hruB with h0 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.le_of_ble_eq_true hle)
  have hrd : bd.rad = 0 ∨ B * S48 ≤ ((O48 / 2) * bd.rad) / S48 := by
    rcases Bool.or_eq_true_iff.mp hrdB with h0 | hle
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.le_of_ble_eq_true hle)
  have hyCOk : y3C.ok = true := bIsPos_ok hyPos
  have heCOk : e3C.ok = true := bIsPos_ok hePos
  have h3B_ok := eval3B_sRho2_inv8omD_ok heCOk
  have hsRho2_ok : sRho2C.ok = true := h3B_ok.1
  have hinv8_ok : inv8omDC.ok = true := h3B_ok.2
  have hsRho2_mul := bMul_ok hsRho2_ok
  have hsRho2 : sRho2C.contains (4 * bd.centerVal * (1 - bd.centerVal)) :=
    bMul_sound (bMul_sound b4_contains (bCenter_contains hd_ok) hsRho2_mul.1)
      (bSub_sound b1_contains (bCenter_contains hd_ok) hsRho2_mul.2) hsRho2_ok
  have hinv8omD : inv8omDC.contains (8 * (1 - bd.centerVal))⁻¹ :=
    (bInv_sound (bMul_sound b8_contains (bSub_sound b1_contains (bCenter_contains hd_ok)
      (bMul_ok (bInv_ok hinv8_ok)).2) (bInv_ok hinv8_ok)) hinv8_ok).2
  have h3C := eval3B_sound hcp hsRho2 hinv8omD (bCenter_contains hl_ok) (bCenter_contains hu_ok)
    (bCenter_contains hd_ok) hyCOk heCOk
  have hyMvf_ok := mvf3_ok hyMvf
  have heMvf_ok := mvf3_ok heMvf
  have hAD := eval3A3_sound hcp
    ⟨hyMvf_ok.2.1, hyMvf_ok.2.2.1, hyMvf_ok.2.2.2⟩
    ⟨heMvf_ok.2.1, heMvf_ok.2.2.1, heMvf_ok.2.2.2⟩
  rcases hAD.1.ex with ⟨y3x, y3y, y3z, hy3_sound⟩
  rcases hAD.2.ex with ⟨e3x, e3y, e3z, he3_sound⟩
  have hy_rad := mvf3_rad_le_mid_of_valC_ub hyMvf hyCap hrl hru hrd
  have he_rad := mvf3_rad_le_mid_of_valC_ub heMvf heCap hrl hru hrd
  have hyAll := mvf3_box_sound hy3_sound hyMvf h3C.1
    (hy_rad.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (hy_rad.2.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (hy_rad.2.2.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have heAll := mvf3_box_sound he3_sound heMvf h3C.2
    (he_rad.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (he_rad.2.1.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (he_rad.2.2.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hyR : 0 < (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u d).1 :=
    hyAll l u d hl hu hd
  have heR : 0 < (eval3R c.LG c.UG c.VG c.g0 c.alpha c.Lam c.mu l u d).2 :=
    heAll l u d hl hu hd
  rw [eval3R_eq_real hs hd0 hd1 hl0 hu0 hlu] at hyR heR
  exact pairIneqIII_case3_of_z3_e3 hs hd0 hd1 hl0 hu0 hlu hyR heR

/-- 2D specialization of `pred3Fast3D_sound_3d` for `CP2D` leaf boxes. -/
theorem pred3Fast3D_sound {c2 : CP2D} {c : CellIII}
    (hc2 : CP2DSound c2 c) (hs : CellSaneIII c)
    {bl bu : Ball48} {B : Nat} {δ l u : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1)
    (hl_ok : bl.ok = true) (hu_ok : bu.ok = true) (hd_ok : c2.d.ok = true)
    (hl : bl.contains l) (hu : bu.contains u)
    (hleaf : case3FastLeafPred c2.cell B bl bu c2.d = true)
    (hpred : pred3Fast3D c2.cell bl bu c2.d = true) :
    0 < pairDIII c δ (l ^ 2) (1 - u ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
        pairDIII c δ (l ^ 2) (1 - u ^ 2) *
          (pairSIII c (l ^ 2) (1 - u ^ 2) +
            c.Lam * pairDIII c δ (l ^ 2) (1 - u ^ 2)) :=
  pred3Fast3D_sound_3d hc2.cpSound hs hd0 hd1 hl0 hu0 hlu hl_ok hu_ok hd_ok hl hu
    (hc2.dSound δ hd0 hd1) hleaf hpred

/-- Soundness of `verifySplitTree2DFast` + `treeLeafCheck2D` for `(S1)` Case 3 (Cells 0–5). -/
theorem s1_case3_sound {c2 : CP2D} {c : CellIII}
    (hc2 : CP2DSound c2 c) (hs : CellSaneIII c) (hd_ok : c2.d.ok = true)
    (B : Nat)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (t : SplitTree2DFast)
    (ht : verifySplitTree2DFast (pred3Direct2D c2) (fun u v => pred3Fast3D c2.cell u v c2.d)
      x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    (hleaf : treeLeafCheck2D (fun u v => case3FastLeafPred c2.cell B u v c2.d)
      x0n x0d x1n x1d y0n y0d y1n y1d t = true)
    {δ l u : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1)
    (hlx0 : (x0n : ℝ) / (x0d : ℝ) ≤ l) (hlx1 : l ≤ (x1n : ℝ) / (x1d : ℝ))
    (huy0 : (y0n : ℝ) / (y0d : ℝ) ≤ u) (huy1 : u ≤ (y1n : ℝ) / (y1d : ℝ)) :
    0 < pairDIII c δ (l ^ 2) (1 - u ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
        pairDIII c δ (l ^ 2) (1 - u ^ 2) *
          (pairSIII c (l ^ 2) (1 - u ^ 2) +
            c.Lam * pairDIII c δ (l ^ 2) (1 - u ^ 2)) := by
  have hTree := verifySplitTree2DFast_sound_with
    (pred3Direct2D c2)
    (fun u v => pred3Fast3D c2.cell u v c2.d)
    (fun u v => case3FastLeafPred c2.cell B u v c2.d)
    (fun l' u' => ∀ δ' : ℝ, c.d0 ≤ δ' → δ' ≤ c.d1 → 0 ≤ l' → 0 ≤ u' → l' ^ 2 + u' ^ 2 < 1 →
      0 < pairDIII c δ' (l' ^ 2) (1 - u' ^ 2) ∧
        4 * δ' * (1 - δ') * c.mu * pairWIII c (l' ^ 2) (1 - u' ^ 2) ^ 2 <
          pairDIII c δ' (l' ^ 2) (1 - u' ^ 2) *
            (pairSIII c (l' ^ 2) (1 - u' ^ 2) +
              c.Lam * pairDIII c δ' (l' ^ 2) (1 - u' ^ 2)))
    (fun bl bu _ _ hp l' u' hbl hbu δ' hd0' hd1' hl0' hu0' hlu' =>
      pred3Direct2D_sound hc2 hs hd0' hd1' hl0' hu0' hlu' hbl hbu hp)
    (fun bl bu hl_ok hu_ok hl hp l' u' hbl hbu δ' hd0' hd1' hl0' hu0' hlu' =>
      pred3Fast3D_sound hc2 hs hd0' hd1' hl0' hu0' hlu' hl_ok hu_ok hd_ok hbl hbu hl hp)
    x0n x0d x1n x1d y0n y0d y1n y1d t ht hleaf
  exact hTree l u hlx0 hlx1 huy0 huy1 δ hd0 hd1 hl0 hu0 hlu

/-- Soundness of `verifySplitTree3DFast` + `treeLeafCheck3D` for `(S1)` Case 3 (Cells 6–7). -/
theorem s1_case3_sound_3d {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hs : CellSaneIII c)
    (B : Nat)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (t : SplitTree3DFast)
    (ht : verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp)
      x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true)
    (hleaf : treeLeafCheck3D (case3FastLeafPred cp B)
      x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t = true)
    {δ l u : ℝ}
    (hd0 : c.d0 ≤ δ) (hd1 : δ ≤ c.d1)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hlu : l ^ 2 + u ^ 2 < 1)
    (hlx0 : (x0n : ℝ) / (x0d : ℝ) ≤ l) (hlx1 : l ≤ (x1n : ℝ) / (x1d : ℝ))
    (huy0 : (y0n : ℝ) / (y0d : ℝ) ≤ u) (huy1 : u ≤ (y1n : ℝ) / (y1d : ℝ))
    (hdz0 : (z0n : ℝ) / (z0d : ℝ) ≤ δ) (hdz1 : δ ≤ (z1n : ℝ) / (z1d : ℝ)) :
    0 < pairDIII c δ (l ^ 2) (1 - u ^ 2) ∧
      4 * δ * (1 - δ) * c.mu * pairWIII c (l ^ 2) (1 - u ^ 2) ^ 2 <
        pairDIII c δ (l ^ 2) (1 - u ^ 2) *
          (pairSIII c (l ^ 2) (1 - u ^ 2) +
            c.Lam * pairDIII c δ (l ^ 2) (1 - u ^ 2)) := by
  have hTree := verifySplitTree3DFast_sound_with
    (pred3Direct3D cp)
    (pred3Fast3D cp)
    (case3FastLeafPred cp B)
    (fun l' u' δ' => c.d0 ≤ δ' → δ' ≤ c.d1 → 0 ≤ l' → 0 ≤ u' → l' ^ 2 + u' ^ 2 < 1 →
      0 < pairDIII c δ' (l' ^ 2) (1 - u' ^ 2) ∧
        4 * δ' * (1 - δ') * c.mu * pairWIII c (l' ^ 2) (1 - u' ^ 2) ^ 2 <
          pairDIII c δ' (l' ^ 2) (1 - u' ^ 2) *
            (pairSIII c (l' ^ 2) (1 - u' ^ 2) +
              c.Lam * pairDIII c δ' (l' ^ 2) (1 - u' ^ 2)))
    (fun bl bu bd _ _ _ hp l' u' δ' hbl hbu hbd hd0' hd1' hl0' hu0' hlu' =>
      pred3Direct3D_sound hcp hs hd0' hd1' hl0' hu0' hlu' hbl hbu hbd hp)
    (fun bl bu bd hl_ok hu_ok hd_ok hl hp l' u' δ' hbl hbu hbd hd0' hd1' hl0' hu0' hlu' =>
      pred3Fast3D_sound_3d hcp hs hd0' hd1' hl0' hu0' hlu' hl_ok hu_ok hd_ok hbl hbu hbd hl hp)
    x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d t ht hleaf
  exact hTree l u δ hlx0 hlx1 huy0 huy1 hdz0 hdz1 hd0 hd1 hl0 hu0 hlu

end MflConj39RegimeIIIS1Case3Fast
