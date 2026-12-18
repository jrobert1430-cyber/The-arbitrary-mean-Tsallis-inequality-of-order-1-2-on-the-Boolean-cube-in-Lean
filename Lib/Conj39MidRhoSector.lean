import Lib.Conj39MidRhoRay

/- Some duals require subdivision of the angular coordinate s as well as
the radius y. A leaf can either pass the global quadratic test or use the
three Bernstein coefficients on its s interval. -/
namespace MflConj39Sector
open MflConj39MidRhoBase MflConj39MidRhoDual
open private norm_lower tangent bernstein psd_sound from Lib.Conj39MidRhoRay
set_option maxHeartbeats 2000000

def restricted (l h a b c : ℚ) : Bool :=
  MflConj39Ray.psd a b c || decide (0 ≤ a*l*l+b*l+c ∧ 0 ≤ a*l*h+b*((l+h)/2)+c ∧ 0 ≤ a*h*h+b*h+c)

private theorem restricted_sound {l h a b c : ℚ} (ok : restricted l h a b c = true)
    {s : ℝ} (hl : l ≤ s) (hh : s ≤ h) :
    0 ≤ (a : ℝ)*s^2 + (b : ℝ)*s + (c : ℝ) := by
  simp only [restricted, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with hp|⟨h0,h1,h2⟩
  · exact psd_sound hp s
  have h0' : 0 ≤ (a : ℝ)*l*l+b*l+c := by exact_mod_cast h0
  have h1' : 0 ≤ (a : ℝ)*l*h+b*(((l : ℝ)+h)/2)+c := by exact_mod_cast h1
  have h2' : 0 ≤ (a : ℝ)*h*h+b*h+c := by exact_mod_cast h2
  have h' := bernstein (a:=(b : ℝ)) (b:=-(a : ℝ)) (c:=-(c : ℝ)) hl hh
    (by linarith only [h0']) (by linarith only [h1']) (by linarith only [h2'])
  linarith only [h']

inductive Region where
  | leaf (a b c d t w : ℚ)
  | radial (left right : Region)
  | angular (left right : Region)

def tileOK (r : ℚ) (v : DualVec7) (lo L H : ℚ) (z : MflConj39Ray.Tile) : Bool :=
  let p := (1+r)/2
  let q := (1-r)/2
  let u := (1-z.a^2-z.c^2)/4
  let j := (z.a*(1-z.b)+z.c*(1-z.d))/2-v.e0A
  let k := (z.b+z.d)/2+(1-z.b^2-z.d^2)/4-v.e1A
  let x := v.a0-v.e0A+v.e0B*(1-1/(2*z.t))
  let y := v.a1-v.e1A+v.e1B*(1-1/(2*z.w))
  let m := v.b + v.e0B*((1-z.t)^2/(2*z.t)) + v.e1B*((1-z.w)^2/(2*z.w))
  let test := fun (i f : ℚ) => restricted L H (i*u-x*f) (i*j) (i*k-y*f-m)
  decide (0 < z.t ∧ 0 < z.w ∧ z.a^2*q+z.b^2*p ≤ p*q ∧ z.c^2*p+z.d^2*q ≤ q*p) &&
    test lo (lo*lo) && test ((lo+z.hi)/2) (lo*z.hi) && test z.hi (z.hi*z.hi)


def regionOK (r : ℚ) (v : DualVec7) (lo hi L H : ℚ) : Region → Bool
  | .leaf a b c d t w => tileOK r v lo L H ⟨hi,a,b,c,d,t,w⟩
  | .radial x y => regionOK r v lo ((lo+hi)/2) L H x && regionOK r v ((lo+hi)/2) hi L H y
  | .angular x y => regionOK r v lo hi L ((L+H)/2) x && regionOK r v lo hi ((L+H)/2) H y

def sectorOK (r : ℚ) (v : DualVec7) (zs : Region) : Bool :=
  decide (0 ≤ r ∧ r < 1 ∧ v.b ≤ 0 ∧ 0 ≤ v.e0B ∧ 0 ≤ v.e1B) && regionOK r v 0 1 0 1 zs

private theorem find_tile {r : ℚ} {v : DualVec7} {lo hi L H : ℚ} {zs : Region}
    (ok : regionOK r v lo hi L H zs = true) {y s : ℝ} (hl : lo ≤ y) (hh : y ≤ hi)
    (hs : L ≤ s) (ht : s ≤ H) :
    ∃ l p q z, tileOK r v l p q z = true ∧ (l : ℝ) ≤ y ∧ y ≤ (z.hi : ℝ) ∧ (p : ℝ) ≤ s ∧ s ≤ (q : ℝ) := by
  induction zs generalizing lo hi L H with
  | leaf a b c d t w => exact ⟨lo,L,H,⟨hi,a,b,c,d,t,w⟩,ok,hl,hh,hs,ht⟩
  | radial a b ha hb =>
    simp only [regionOK,Bool.and_eq_true] at ok
    rcases le_total y (((lo+hi)/2 : ℚ) : ℝ) with h|h
    · exact ha ok.1 hl h hs ht
    · exact hb ok.2 h hh hs ht
  | angular a b ha hb =>
    simp only [regionOK,Bool.and_eq_true] at ok
    rcases le_total s (((L+H)/2 : ℚ) : ℝ) with h|h
    · exact ha ok.1 hl hh hs h
    · exact hb ok.2 hl hh h ht

private theorem tile_sound {r : ℚ} {v : DualVec7} {lo L H : ℚ} {z : MflConj39Ray.Tile}
    (ok : tileOK r v lo L H z = true) (hr : 0 ≤ (r : ℝ)) (hr1 : (r : ℝ) < 1)
    (hf : 0 ≤ (v.e0B : ℝ)) (hg : 0 ≤ (v.e1B : ℝ))
    {s y : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hL : L ≤ s) (hH : s ≤ H) (hl : lo ≤ y) (hh : y ≤ z.hi) :
    dualEval v (s^2*y^2) (y^2) ≤ bellmanK r (s^2*y^2) (y^2) := by
  simp only [tileOK,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨hc,h0⟩,h1⟩,h2⟩
  let p := (1+(r : ℝ))/2
  let q := (1-(r : ℝ))/2
  have hp : 0 < p := by unfold p; linarith
  have hq : 0 < q := by unfold q; linarith
  have hpq : p+q = 1 := by unfold p q; ring
  have hb : 0 < (z.t : ℝ) ∧ 0 < (z.w : ℝ) ∧
      (z.a : ℝ)^2*q+(z.b : ℝ)^2*p ≤ p*q ∧ (z.c : ℝ)^2*p+(z.d : ℝ)^2*q ≤ q*p := by
    unfold p q
    exact_mod_cast of_decide_eq_true hc
  rcases hb with ⟨ht,hw,hab,hcd⟩
  have hn := mul_le_mul_of_nonneg_left (norm_lower hp hq hs hs1 hpq hab) hy
  have hn' := mul_le_mul_of_nonneg_left (norm_lower hq hp hs hs1 (by linarith only [hpq]) hcd) hy
  have ht0 := mul_le_mul_of_nonneg_left (tangent ht (show s^2*y^2 ≤ 1 from
    le_trans (mul_le_mul_of_nonneg_right (show s^2 ≤ 1 by nlinarith) (sq_nonneg y)) (by nlinarith))) hf
  have ht1 := mul_le_mul_of_nonneg_left (tangent hw (show y^2 ≤ 1 by nlinarith)) hg
  have h0' := restricted_sound h0 hL hH
  have h1' := restricted_sound h1 hL hH
  have h2' := restricted_sound h2 hL hH
  push_cast at h0' h1' h2'
  let A := (1-(z.a : ℝ)^2-(z.c : ℝ)^2)/4*s^2 +
    ((z.a*(1-(z.b : ℝ))+z.c*(1-(z.d : ℝ)))/2-v.e0A)*s +
    ((z.b+(z.d : ℝ))/2+(1-(z.b : ℝ)^2-(z.d : ℝ)^2)/4-v.e1A)
  let B := (v.a0-(v.e0A : ℝ)+v.e0B*(1-1/(2*(z.t : ℝ))))*s^2 +
    (v.a1-(v.e1A : ℝ)+v.e1B*(1-1/(2*(z.w : ℝ))))
  let C := (v.b : ℝ) + v.e0B*((1-(z.t : ℝ))^2/(2*z.t)) + v.e1B*((1-(z.w : ℝ))^2/(2*z.w))
  have h := bernstein (a:=A) (b:=B) (c:=C) hl hh
    (by unfold A B C; linarith only [h0']) (by unfold A B C; linarith only [h1'])
    (by unfold A B C; linarith only [h2'])
  unfold A B C at h
  unfold dualEval bellmanK
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, Real.sqrt_sq hy,
    show (1+(r : ℝ))/2*(s^2*y^2)+(1-(r : ℝ))/2*y^2 = y^2*(p*s^2+q) by unfold p q; ring,
    show (1-(r : ℝ))/2*(s^2*y^2)+(1+(r : ℝ))/2*y^2 = y^2*(q*s^2+p) by unfold p q; ring,
    Real.sqrt_mul (sq_nonneg y), Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy]
  linarith only [hn,hn',ht0,ht1,h,congrArg (fun x => y*(s^2+1)*x) hpq]


theorem sector_sound {r : ℚ} {dv : DualVec7} {zs : Region} (ok : sectorOK r dv zs = true) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (r : ℝ) → dualEval dv u v ≤ bellmanK ρ u v := by
  intro u v hu huv hv ρ hρ hρr
  simp only [sectorOK, Bool.and_eq_true] at ok
  have hb : 0 ≤ (r : ℝ) ∧ (r : ℝ) < 1 ∧ (dv.b : ℝ) ≤ 0 ∧ 0 ≤ (dv.e0B : ℝ) ∧ 0 ≤ (dv.e1B : ℝ) := by
    exact_mod_cast of_decide_eq_true ok.1
  rcases hb with ⟨hr,hr1,hd,hf,hg⟩
  apply le_trans _ (bellmanK_antitone_rho_nonneg hρ hρr hr1.le hu huv hv)
  rcases (hu.trans huv).eq_or_lt with hz|hp
  · have : u = 0 := by linarith
    simp [dualEval,bellmanK,← hz,this,hd]
  let y := Real.sqrt v
  let s := Real.sqrt u / y
  have hy : 0 < y := Real.sqrt_pos.2 hp
  have hy2 : y^2 = v := Real.sq_sqrt hp.le
  have hy1 : y ≤ 1 := by nlinarith
  have hs : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) hy.le
  have hs1 : s ≤ 1 := by
    unfold s
    exact (div_le_one hy).2 (Real.sqrt_le_sqrt huv)
  have he : s^2*y^2 = u := by
    rw [← mul_pow, show s*y = Real.sqrt u from div_mul_cancel₀ _ hy.ne', Real.sq_sqrt hu]

  obtain ⟨l,p,q,z,hz,hl,hh,hL,hH⟩ := find_tile (y:=y) (s:=s) ok.2
    (by simpa using hy.le) (by simpa using hy1) (by simpa using hs) (by simpa using hs1)
  have ht := tile_sound hz hr hr1 hf hg hs hs1 hy.le hy1 hL hH hl hh
  rw [he, hy2] at ht
  exact ht

open MflConj39MidRhoBase MflConj39MidRhoDual MflConj39MidRhoBandGlue MflConj39MidRhoFastShard

/-- Preserve the original bank indices, allowing either certificate at each leaf. -/
inductive Bank where
  | empty
  | leaf (spec : DualFeasSpec)
  | ray (dv : DualVec7) (tiles : List MflConj39Ray.Tile)
  | sector (dv : DualVec7) (r : Region)
  | node (lo hi : Bank)

def Bank.toDualBankTree : Bank → DualBankTree
  | .empty => .empty
  | .leaf e => .leaf e.dv
  | .sector v _ => .leaf v
  | .ray v _ => .leaf v
  | .node a b => .node a.toDualBankTree b.toDualBankTree

def bankOK (r : ℚ) : Bank → Bool
  | .empty => true
  | .leaf e => dualFeasSmallOrigin_ok r e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree
  | .sector v zs => sectorOK r v zs
  | .ray v zs => MflConj39Ray.rayOK r v zs
  | .node a b => bankOK r a && bankOK r b

theorem bank_sound {r : ℚ} (hr0 : 0 ≤ (r : ℝ)) (hr1 : (r : ℝ) ≤ 1)
    {t : Bank} (hok : bankOK r t = true) :
    t.toDualBankTree.All (fun dv =>
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → dualEval dv u v ≤ bellmanK (r : ℝ) u v) := by
  induction t with
  | empty => trivial
  | leaf e =>
    exact fun u v hu huv hv => dualVec7_smallOrigin_feasible_of_tree
      hr0 hr1 (dv:=e.dv) (sBoxes:=e.sBoxes) (tree:=e.tree) (vCut:=e.vCut)
        (vCutSqrtHi:=e.vCutSqrtHi) hok u v hu huv hv r hr0 le_rfl
  | sector v zs =>
    exact fun u w hu huw hw => sector_sound (dv:=v) (zs:=zs) (r:=r) hok u w hu huw hw r hr0 le_rfl
  | ray v zs =>
    exact fun u w hu huw hw => MflConj39Ray.ray_sound (dv:=v) (zs:=zs) (r:=r) hok u w hu huw hw r hr0 le_rfl
  | node a b ha hb =>
    simp only [bankOK,Bool.and_eq_true] at hok
    exact ⟨ha hok.1,hb hok.2⟩

end MflConj39Sector

