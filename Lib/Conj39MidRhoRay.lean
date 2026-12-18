import Lib.Conj39MidRhoFastShard

/- A rational, one-dimensional certificate for Bellman dual feasibility.
Write y = √v, s = √u / y. Each norm in K is bounded below by a
support line plus a quadratic remainder. A tangent upper bound on
√(1-u) and √(1-v) then leaves a biquadratic. Check its three Bernstein
coefficients in y as positive semidefinite quadratics in s. -/
namespace MflConj39Ray
open MflConj39MidRhoBase MflConj39MidRhoDual

set_option maxHeartbeats 2000000

private theorem norm_lower {p q a b s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hpq : p + q = 1)
    (hab : a^2*q + b^2*p ≤ p*q) :
    a*s+b + (p*s^2+q-(a*s+b)^2)/2 ≤ Real.sqrt (p*s^2+q) := by
  have h := mul_le_mul_of_nonneg_right hab (show 0 ≤ p*s^2+q by positivity)
  have hsq : (a*s+b)^2 ≤ p*s^2+q := by
    apply le_of_mul_le_mul_left _ (show 0 < p*q by positivity)
    nlinarith only [h, sq_nonneg (a*q-b*p*s)]
  have hr := Real.sq_sqrt (show 0 ≤ p*s^2+q by positivity)
  have hl : a*s+b ≤ Real.sqrt (p*s^2+q) := by
    nlinarith only [hsq, hr, Real.sqrt_nonneg (p*s^2+q)]
  have hu : Real.sqrt (p*s^2+q) ≤ 1 := by
    nlinarith only [hr, hpq, mul_nonneg hp.le (show 0 ≤ 1-s^2 by nlinarith)]
  nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 2-Real.sqrt (p*s^2+q)-(a*s+b) by linarith only [hl,hu])]

private theorem tangent {t x : ℝ} (ht : 0 < t) (hx : x ≤ 1) :
    Real.sqrt (1-x) - (1-x) ≤ (1-t)^2/(2*t) + (1-1/(2*t))*x := by
  have hr := Real.sq_sqrt (sub_nonneg.mpr hx)
  field_simp
  nlinarith only [hr, sq_nonneg (Real.sqrt (1-x)-t)]

def psd (a b c : ℚ) : Bool := decide (0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ 4*a*c)

private theorem psd_sound {a b c : ℚ} (h : psd a b c = true) (s : ℝ) :
    0 ≤ (a : ℝ)*s^2 + (b : ℝ)*s + (c : ℝ) := by
  unfold psd at h
  have hh : 0 ≤ (a : ℝ) ∧ 0 ≤ (c : ℝ) ∧ (b : ℝ)^2 ≤ 4*(a : ℝ)*(c : ℝ) := by
    exact_mod_cast of_decide_eq_true h
  rcases hh with ⟨ha,hc,hb⟩
  rcases ha.eq_or_lt with he|hp
  · rw [← he] at hb ⊢
    have : (b : ℝ) = 0 := by nlinarith
    simpa [this] using hc
  apply nonneg_of_mul_nonneg_right _ hp
  nlinarith only [hb,sq_nonneg (2*(a : ℝ)*s+b)]

private theorem bernstein {l h y a b c : ℝ} (hl : l ≤ y) (hh : y ≤ h)
    (h0 : 0 ≤ l*a - l*l*b - c) (h1 : 0 ≤ (l+h)/2*a - l*h*b - c)
    (h2 : 0 ≤ h*a - h*h*b - c) : 0 ≤ y*a - y*y*b - c := by
  rcases hl.eq_or_lt with he|hp
  · rwa [← he]
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (show 0 < h-l by linarith))
  have h01 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)) h1
  linarith only [mul_nonneg (sq_nonneg (h-y)) h0, h01, mul_nonneg (sq_nonneg (y-l)) h2]

structure Tile where
  hi : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  t : ℚ
  w : ℚ

def tileOK (r : ℚ) (v : DualVec7) (lo : ℚ) (z : Tile) : Bool :=
  let p := (1+r)/2
  let q := (1-r)/2
  let u := (1-z.a^2-z.c^2)/4
  let j := (z.a*(1-z.b)+z.c*(1-z.d))/2-v.e0A
  let k := (z.b+z.d)/2+(1-z.b^2-z.d^2)/4-v.e1A
  let x := v.a0-v.e0A+v.e0B*(1-1/(2*z.t))
  let y := v.a1-v.e1A+v.e1B*(1-1/(2*z.w))
  let m := v.b + v.e0B*((1-z.t)^2/(2*z.t)) + v.e1B*((1-z.w)^2/(2*z.w))
  let test := fun (i f : ℚ) => psd (i*u-x*f) (i*j) (i*k-y*f-m)
  decide (0 < z.t ∧ 0 < z.w ∧ z.a^2*q+z.b^2*p ≤ p*q ∧ z.c^2*p+z.d^2*q ≤ q*p) &&
    test lo (lo*lo) && test ((lo+z.hi)/2) (lo*z.hi) && test z.hi (z.hi*z.hi)

def chainOK (r : ℚ) (v : DualVec7) (lo : ℚ) : List Tile → Bool
  | [] => false
  | z :: zs => tileOK r v lo z && (decide (1 ≤ z.hi) || chainOK r v z.hi zs)

def rayOK (r : ℚ) (v : DualVec7) (zs : List Tile) : Bool :=
  decide (0 ≤ r ∧ r < 1 ∧ v.b ≤ 0 ∧ 0 ≤ v.e0B ∧ 0 ≤ v.e1B) && chainOK r v 0 zs

private theorem chain_sound {r : ℚ} {v : DualVec7} {lo : ℚ} {zs : List Tile}
    (ok : chainOK r v lo zs = true) {y : ℝ} (hl : lo ≤ y) (hy : y ≤ 1) :
    ∃ l z, tileOK r v l z = true ∧ (l : ℝ) ≤ y ∧ y ≤ (z.hi : ℝ) := by
  induction zs generalizing lo with
  | nil => simp [chainOK] at ok
  | cons z zs ih =>
    simp only [chainOK,Bool.and_eq_true] at ok
    rcases le_total y (z.hi : ℝ) with h|h
    · exact ⟨lo,z,ok.1,hl,h⟩
    · rcases (Bool.or_eq_true _ _).mp ok.2 with he|he
      · have : (1 : ℝ) ≤ z.hi := by exact_mod_cast of_decide_eq_true he
        exact ⟨lo,z,ok.1,hl,le_trans hy this⟩
      · exact ih he h

private theorem tile_sound {r : ℚ} {v : DualVec7} {lo : ℚ} {z : Tile}
    (ok : tileOK r v lo z = true) (hr : 0 ≤ (r : ℝ)) (hr1 : (r : ℝ) < 1)
    (hf : 0 ≤ (v.e0B : ℝ)) (hg : 0 ≤ (v.e1B : ℝ))
    {s y : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hl : lo ≤ y) (hh : y ≤ z.hi) :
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
  have h0' := psd_sound h0 s
  have h1' := psd_sound h1 s
  have h2' := psd_sound h2 s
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


theorem ray_sound {r : ℚ} {dv : DualVec7} {zs : List Tile} (ok : rayOK r dv zs = true) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (r : ℝ) → dualEval dv u v ≤ bellmanK ρ u v := by
  intro u v hu huv hv ρ hρ hρr
  simp only [rayOK, Bool.and_eq_true] at ok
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
  obtain ⟨l,z,hz,hl,hh⟩ := chain_sound ok.2 (by simpa using hy.le) hy1
  have ht := tile_sound hz hr hr1 hf hg hs hs1 hy.le hy1 hl hh
  rw [he, hy2] at ht
  exact ht

end MflConj39Ray

namespace MflConj39Ray
open MflConj39MidRhoBase MflConj39MidRhoDual MflConj39MidRhoBandGlue MflConj39MidRhoFastShard

/-- Preserve the original bank indices, allowing either certificate at each leaf. -/
inductive Bank where
  | empty
  | leaf (spec : DualFeasSpec)
  | ray (dv : DualVec7) (tiles : List Tile)
  | node (lo hi : Bank)

def Bank.toDualBankTree : Bank → DualBankTree
  | .empty => .empty
  | .leaf e => .leaf e.dv
  | .ray v _ => .leaf v
  | .node a b => .node a.toDualBankTree b.toDualBankTree

def bankOK (r : ℚ) : Bank → Bool
  | .empty => true
  | .leaf e => dualFeasSmallOrigin_ok r e.vCut e.vCutSqrtHi e.dv e.sBoxes e.tree
  | .ray v zs => rayOK r v zs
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
  | ray v zs =>
    exact fun u w hu huw hw => ray_sound (dv:=v) (zs:=zs) (r:=r) hok u w hu huw hw r hr0 le_rfl
  | node a b ha hb =>
    simp only [bankOK,Bool.and_eq_true] at hok
    exact ⟨ha hok.1,hb hok.2⟩

end MflConj39Ray
