import Lib.Conj39MidRhoFastShard

/- Quadratic diagonal duals. Put w=(√u+√v)/2, z=(√v-√u)/2 and G=K-w.
The two Bellman bounds give 2G ≥ k z² and G(2w+G) ≥ k z².
A tangent bound on the symmetric term gives -A(w)+Cz². Reserve
(1-L)G for the Cz² term. The remaining inequality follows by squaring
and completing the square (H G - d² A)². -/
namespace MflConj39QuadRay
open MflKernelCert MflConj39RegimeIII MflRegimeCertSound MflConj39MidRhoBase
open MflConj39MidRhoEval MflConj39MidRhoDual MflConj39MidRho1D MflConj39MidRhoSound
open private monotone_Q_rho_bound dv0DiagBaseCheck dv0DiagBaseCheck_sound
  dv1DiagSkewCheck dv1DiagSkewCheck_sound dv2SymmSignCheckAny
  quadNonnegOnInterval quadNonnegOnInterval_sound from Lib.Conj39MidRhoSound

set_option maxHeartbeats 3000000

private lemma core {w z G k A C M L H D d : ℝ}
    (hg : 0 ≤ G) (hk : 0 < k) (hd : 0 ≤ d) (hdD : d ≤ D)
    (hgap : k*z^2 ≤ G*(2*w+G)) (hgap' : k*z^2 ≤ 2*G)
    (hl : 0 < L) (hl1 : L ≤ 1) (_hh : 0 ≤ H) (ha : 0 ≤ A)
    (hc : 2*D^2*C ≤ k*(1-L))
    (hm : 4*D^2*M^2 ≤ k*(L^2-H^2))
    (hw : 4*w*M^2 ≤ k*(L+H)*A) :
    d*(2*z*M)+d^2*(-A+C*z^2) ≤ G := by
  have hd2 : d^2 ≤ D^2 := by nlinarith
  have hcz : d^2*C*z^2 ≤ (1-L)*G := by
    have hc' : 2*d^2*C ≤ k*(1-L) := by
      rcases le_total 0 C with h|h
      · nlinarith only [hc,mul_le_mul_of_nonneg_right hd2 h]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
          (mul_nonneg hk.le (sub_nonneg.mpr hl1))
    linarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg z),
      mul_le_mul_of_nonneg_left hgap' (sub_nonneg.mpr hl1)]
  have hm' : 4*d^2*M^2 ≤ k*(L^2-H^2) := by
    linarith only [hm,mul_le_mul_of_nonneg_right hd2 (sq_nonneg M)]
  have hsq : (d*(2*z*M))^2 ≤ (L*G+d^2*A)^2 := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [mul_le_mul_of_nonneg_right hgap (show 0 ≤ 4*d^2*M^2 by positivity),
      mul_le_mul_of_nonneg_right hm' (sq_nonneg G),
      mul_le_mul_of_nonneg_right hw (show 0 ≤ d^2*G by positivity),
      mul_nonneg hk.le (sq_nonneg (H*G-d^2*A))]
  have h : d*(2*z*M) ≤ L*G+d^2*A :=
    le_of_sq_le_sq hsq (by positivity)
  linarith only [h,hcz]

private lemma bern3 {l h x a b c d : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (h0 : 0 ≤ 3*a+b*(l+l+l)+c*(l*l+l*l+l*l)+3*d*l*l*l)
    (h1 : 0 ≤ 3*a+b*(l+l+h)+c*(l*l+l*h+l*h)+3*d*l*l*h)
    (h2 : 0 ≤ 3*a+b*(l+h+h)+c*(l*h+l*h+h*h)+3*d*l*h*h)
    (h3 : 0 ≤ 3*a+b*(h+h+h)+c*(h*h+h*h+h*h)+3*d*h*h*h) :
    0 ≤ a+b*x+c*x^2+d*x^3 := by
  rcases hl.eq_or_lt with he|hp
  · rw [← he]; linarith only [h0]
  have hu := sub_nonneg.mpr hl
  have hv := sub_nonneg.mpr hh
  apply nonneg_of_mul_nonneg_right _ (pow_pos (show 0 < h-l by linarith) 3)
  linarith only [mul_nonneg (pow_nonneg hv 3) h0, mul_nonneg (mul_nonneg hu (sq_nonneg (h-x))) h1,
    mul_nonneg (mul_nonneg (sq_nonneg (x-l)) hv) h2, mul_nonneg (pow_nonneg hu 3) h3]

structure Tile where
  hi : ℚ
  t : ℚ
  L : ℚ
  H : ℚ

def tileOK (k D a g b e m f lo : ℚ) (z : Tile) : Bool :=
  let C := 2*(m-e+f*(1-1/(2*z.t)))
  let p := k*(z.L+z.H)
  let c0 := -p*(b+f*(1-z.t)^2/z.t)
  let c1 := -2*p*e-4*a^2
  let c2 := -p*C-8*a*g
  let c3 := -4*g*g
  let test := fun x y w => 3*c0+c1*(x+y+w)+c2*(x*y+x*w+y*w)+3*c3*x*y*w
  decide (0 < z.t ∧ 0 < z.L ∧ z.L ≤ 1 ∧ 0 ≤ z.H ∧ 2*D^2*C ≤ k*(1-z.L) ∧
    4*D^2*(a+g*lo)^2 ≤ k*(z.L^2-z.H^2) ∧ 4*D^2*(a+g*z.hi)^2 ≤ k*(z.L^2-z.H^2) ∧
    0 ≤ test lo lo lo ∧ 0 ≤ test lo lo z.hi ∧ 0 ≤ test lo z.hi z.hi ∧ 0 ≤ test z.hi z.hi z.hi)

def chain (k D a g b e m f lo : ℚ) : List Tile → Bool
  | [] => false
  | z :: zs => tileOK k D a g b e m f lo z &&
    (decide (1 ≤ z.hi) || chain k D a g b e m f z.hi zs)

private lemma interval {k D a g b e m f lo : ℚ} {zs : List Tile}
    (ok : chain k D a g b e m f lo zs = true) {w : ℝ} (hl : lo ≤ w) (hw : w ≤ 1) :
    ∃ l z, tileOK k D a g b e m f l z = true ∧ (l : ℝ) ≤ w ∧ w ≤ (z.hi : ℝ) := by
  induction zs generalizing lo with
  | nil => simp [chain] at ok
  | cons z zs ih =>
    simp only [chain,Bool.and_eq_true] at ok
    rcases le_total w (z.hi : ℝ) with h|h
    · exact ⟨lo,z,ok.1,hl,h⟩
    · rcases (Bool.or_eq_true _ _).mp ok.2 with he|he
      · have : (1 : ℝ) ≤ z.hi := by exact_mod_cast of_decide_eq_true he
        exact ⟨lo,z,ok.1,hl,le_trans hw this⟩
      · exact ih he h

private lemma on_tile {k D a g b e m f lo : ℚ} {t : Tile}
    (ok : tileOK k D a g b e m f lo t = true) {w z G d : ℝ}
    (hl : lo ≤ w) (hh : w ≤ t.hi) (hw : 0 ≤ w)
    (hg : 0 ≤ G) (hk : 0 < (k : ℝ)) (hd : 0 ≤ d) (hdD : d ≤ D)
    (hgap : (k : ℝ)*z^2 ≤ G*(2*w+G)) (hgap' : (k : ℝ)*z^2 ≤ 2*G) :
    0 < (t.t : ℝ) ∧ d*(2*z*(a+g*w))+d^2*((b : ℝ)+f*(1-(t.t : ℝ))^2/t.t+2*e*w+
      2*(m-(e : ℝ)+f*(1-1/(2*(t.t : ℝ))))*(w^2+z^2)) ≤ G := by
  simp only [tileOK,decide_eq_true_eq] at ok
  rcases ok with ⟨ht,hL,hL1,hH,hc,hml,hmh,h0,h1,h2,h3⟩
  have ht' : 0 < (t.t : ℝ) := by exact_mod_cast ht
  have hL' : 0 < (t.L : ℝ) := by exact_mod_cast hL
  have hH' : 0 ≤ (t.H : ℝ) := by exact_mod_cast hH
  refine ⟨ht',?_⟩
  let C := 2*(m-(e : ℝ)+f*(1-1/(2*(t.t : ℝ))))
  let p := (k : ℝ)*(t.L+(t.H : ℝ))
  let A := -((b : ℝ)+f*(1-(t.t : ℝ))^2/t.t+2*e*w+C*w^2)
  have hp : 0 < p := by unfold p; positivity
  have hb := bern3 (a:= -p*(b+f*(1-(t.t : ℝ))^2/t.t)) (b:= -2*p*e-4*(a : ℝ)^2)
    (c:= -p*C-8*a*g) (d:= -4*(g : ℝ)*g) hl hh
    (by unfold p C; exact_mod_cast h0) (by unfold p C; exact_mod_cast h1)
    (by unfold p C; exact_mod_cast h2) (by unfold p C; exact_mod_cast h3)
  have hw' : 4*w*(a+g*w)^2 ≤ p*A := by unfold A; linarith only [hb]
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_right (le_trans (by positivity) hw') hp
  have hm : 4*(D : ℝ)^2*(a+g*w)^2 ≤ (k : ℝ)*((t.L : ℝ)^2-(t.H : ℝ)^2) := by
    have h' : (a+g*w)^2 ≤ max (((a : ℝ)+g*(lo : ℝ))^2) (((a : ℝ)+g*(t.hi : ℝ))^2) := by
      rcases le_total 0 (g : ℝ) with h|h
      · rcases le_total 0 ((a : ℝ)+g*w) with hs|hs
        · exact le_max_of_le_right (pow_le_pow_left₀ hs (by gcongr) 2)
        · apply le_max_of_le_left; nlinarith only [mul_le_mul_of_nonneg_left hl h,hs]
      · rcases le_total 0 ((a : ℝ)+g*w) with hs|hs
        · exact le_max_of_le_left (pow_le_pow_left₀ hs (by linarith only [mul_le_mul_of_nonpos_left hl h]) 2)
        · apply le_max_of_le_right; nlinarith only [mul_le_mul_of_nonpos_left hh h,hs]
    apply le_trans (mul_le_mul_of_nonneg_left h' (show 0 ≤ 4*(D : ℝ)^2 by positivity))
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le (by exact_mod_cast hml) (by exact_mod_cast hmh)
  have H := core (C:=C) hg hk hd hdD hgap hgap' hL' (by exact_mod_cast hL1) hH' ha
    (by unfold C; exact_mod_cast hc) hm hw'
  unfold A C at H
  linarith only [H]

private lemma tangent {t x : ℝ} (ht : 0 < t) (hx : x ≤ 1) :
    Real.sqrt (1-x) - (1-x) ≤ (1-t)^2/(2*t) + (1-1/(2*t))*x := by
  have hr := Real.sq_sqrt (sub_nonneg.mpr hx)
  field_simp
  nlinarith only [hr, sq_nonneg (Real.sqrt (1-x)-t)]

def quadOK (r D : ℚ) (v₁ v₂ : DualVec7) (zs : List Tile) : Bool :=
  decide (r < 1) && chain (1-r^2) D v₁.e1A (2*(v₁.a1-v₁.e1A)) v₂.b v₂.e1A v₂.a1 v₂.e1B 0 zs

private theorem quad_sound {r D : ℚ} {v₀ v₁ v₂ : DualVec7} {zs : List Tile}
    (hr : 0 ≤ (r : ℝ)) (h0 : dv0DiagBaseCheck v₀ = true)
    (h1 : dv1DiagSkewCheck v₁ = true) (h2 : dv2SymmSignCheckAny v₂ = true)
    (hok : quadOK r D v₁ v₂ zs = true)
    {d : ℝ} (hd : 0 < d) (hdD : d ≤ D)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    dualEvalR (diagQuadDual v₀.toR v₁.toR v₂.toR d) u v ≤ bellmanK r u v := by
  simp only [quadOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hok.1
  have hv0 := hu.trans huv
  have hu1 := huv.trans hv
  let w := (Real.sqrt u + Real.sqrt v)/2
  let z := (Real.sqrt v - Real.sqrt u)/2
  let G := bellmanK r u v - w
  let k := 1-r^2
  have hk : 0 < (k : ℝ) := by unfold k; push_cast; nlinarith
  have hw : 0 ≤ w := by unfold w; positivity
  have hw1 : w ≤ 1 := by
    unfold w
    nlinarith only [Real.sq_sqrt hu,Real.sq_sqrt hv0,hu1,hv,sq_nonneg (Real.sqrt u-1),
      sq_nonneg (Real.sqrt v-1)]
  have hgap' : (k : ℝ)*z^2 ≤ 2*G := by
    unfold k z G w
    push_cast
    linarith only [bellmanK_diag_lower_bound hr hr1.le hu huv hv]
  have hg : 0 ≤ G := by linarith only [hgap',mul_nonneg hk.le (sq_nonneg z)]
  have hgap : (k : ℝ)*z^2 ≤ G*(2*w+G) := by
    rcases hv0.eq_or_lt with he|hp
    · have hz : z = 0 := by
        have : u = 0 := by linarith
        simp [z,this,← he]
      rw [hz]
      simpa using (mul_nonneg hg (show 0 ≤ 2*w+G by positivity))
    have hwpos : 0 < w := by unfold w; positivity
    have hden : 0 < 4*(bellmanK r u v + (Real.sqrt u+Real.sqrt v)/2) := by
      unfold G w at hg
      unfold w at hwpos
      linarith
    have hm := monotone_Q_rho_bound hr hr1.le hu huv hp hv
    rw [div_mul_eq_mul_div] at hm
    have hh := (div_le_iff₀ hden).mp hm
    unfold k z G w
    push_cast
    linarith only [hh]
  obtain ⟨l,t,ht,hl,hh⟩ := interval hok.2 (by simpa using hw) hw1
  have htile := on_tile ht hl hh hw hg hk hd.le hdD hgap hgap'
  push_cast at htile
  have hb := dv0DiagBaseCheck_sound h0 hu huv hv
  have hs := dv1DiagSkewCheck_sound h1 hu huv hv
  have hq := of_decide_eq_true h2
  have hf : 0 ≤ (v₂.e1B : ℝ) := by exact_mod_cast hq.2.2.2
  have ht0 := mul_le_mul_of_nonneg_left (tangent htile.1 hu1) hf
  have ht1 := mul_le_mul_of_nonneg_left (tangent htile.1 hv) hf
  have hsym : dualEval v₂ u v ≤ (v₂.b : ℝ)+v₂.e1B*(1-(t.t : ℝ))^2/t.t+2*v₂.e1A*w+
      2*(v₂.a1-(v₂.e1A : ℝ)+v₂.e1B*(1-1/(2*(t.t : ℝ))))*(w^2+z^2) := by
    unfold dualEval
    rw [hq.1,hq.2.1,hq.2.2.1,show w^2+z^2=(u+v)/2 by
      unfold w z; linarith only [Real.sq_sqrt hu,Real.sq_sqrt hv0]]
    unfold w
    field_simp [htile.1] at ht0 ht1 ⊢
    simp only [div_eq_mul_inv] at ht0 ht1 ⊢
    linarith only [ht0,ht1]
  unfold diagQuadDual
  rw [dualEvalR_add,dualEvalR_add,dualEvalR_smul,dualEvalR_smul,
    dualEvalR_toR,dualEvalR_toR,dualEvalR_toR]
  have hs' : dualEval v₁ u v ≤ 2*z*(v₁.e1A+2*((v₁.a1 : ℝ)-v₁.e1A)*w) := by
    unfold z w
    linarith only [hs]
  unfold G at htile
  change dualEval v₀ u v ≤ w at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hs' hd.le,
    mul_le_mul_of_nonneg_left hsym (sq_nonneg d),htile.2]

-- Keep the existing eight-level rho and margin checks identical to Conj39MidRhoSound.
open private bIsNonneg_ok_imp bIsPos_ok_imp bSymmCollarRem bSymmCollarRem_sound bSymmEvalF bSymmEvalFp bool_if_not_false diagQuadCollarSymm_checkR diagQuadCollarSymm_checkR_extract diagQuadCollarSymm_margin diagQuadCollarSymm_rSlice_ok ptRatInterval subRatInterval subRatInterval_covers subRatInterval_den_ne_zero from Lib.Conj39MidRhoSound

def collarOK (B : MidRhoBasis) (rBox mBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tiles : List Tile)
    (nCSplit nMSplit : Nat) (strict : Bool) : Bool :=
  let ml := (mBox.loN : ℚ) / (mBox.loD : ℚ)
  let mh := (mBox.hiN : ℚ) / (mBox.hiD : ℚ)
  let cLo := ml - dMax
  let cHi := mh + dMax
  if !(dv0DiagBaseCheck dv₀ && dv1DiagSkewCheck dv₁ && dv2SymmSignCheckAny dv₂ &&
      !(Nat.beq mBox.loD 0) && !(Nat.beq mBox.hiD 0) &&
      decide (0 < dMax ∧ ml ≤ mh ∧ 0 < cLo ∧ cHi < 1 ∧ 0 ≤ ρHi ∧ ρHi ≤ 1 ∧
        0 < nCSplit ∧ 0 < nMSplit) &&
      quadNonnegOnInterval dv₀.e0A dv₁.e0A dv₂.e0A dMax &&
      quadNonnegOnInterval dv₀.e0B dv₁.e0B dv₂.e0B dMax &&
      quadNonnegOnInterval dv₀.e1A dv₁.e1A dv₂.e1A dMax &&
      quadNonnegOnInterval dv₀.e1B dv₁.e1B dv₂.e1B dMax) then false
  else
    quadOK ρHi dMax dv₁ dv₂ tiles &&
    diagQuadCollarSymm_checkR B rBox ml mh cLo cHi dMax dv₁ dv₂ nCSplit nMSplit strict 8

theorem collar_sound
    (B : MidRhoBasis) (rBox mBox : RatInterval)
    (dMax ρHi : ℚ) (dv₀ dv₁ dv₂ : DualVec7) (tiles : List Tile)
    (nCSplit nMSplit : Nat) (strict : Bool)
    (hok : collarOK B rBox mBox dMax ρHi dv₀ dv₁ dv₂ tiles nCSplit nMSplit strict = true)
    {ρ m d : ℝ} (hband : B.rhoLoR < B.rhoHiR)
    (hρ_mem : rBox.mem ρ) (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ (ρHi : ℝ))
    (hm_mem : mBox.mem m) (hd0 : 0 < d) (hd_le : d ≤ (dMax : ℝ)) :
    BellmanDualCert (evalUBasis B ρ) ρ (m - d) (m + d) strict := by
  unfold collarOK at hok
  dsimp only at hok
  obtain ⟨hhdr, hok⟩ := bool_if_not_false hok
  have hd9 := (Bool.and_eq_true _ _).mp hhdr
  have hd8 := (Bool.and_eq_true _ _).mp hd9.1
  have hd7 := (Bool.and_eq_true _ _).mp hd8.1
  have hd6 := (Bool.and_eq_true _ _).mp hd7.1
  have hd5 := (Bool.and_eq_true _ _).mp hd6.1
  have hd4 := (Bool.and_eq_true _ _).mp hd5.1
  have hd3 := (Bool.and_eq_true _ _).mp hd4.1
  have hd2 := (Bool.and_eq_true _ _).mp hd3.1
  have hd1 := (Bool.and_eq_true _ _).mp hd2.1
  have hbds := of_decide_eq_true hd5.2
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := by exact_mod_cast hbds.1
  have hml_le_mh : ((mBox.loN : ℚ) / (mBox.loD : ℚ)) ≤ ((mBox.hiN : ℚ) / (mBox.hiD : ℚ)) :=
    hbds.2.1
  have hcLo_pos : (0 : ℝ) < (((mBox.loN : ℚ) / (mBox.loD : ℚ) - dMax : ℚ) : ℝ) := by
    exact_mod_cast hbds.2.2.1
  have hcHi_lt1 : (((mBox.hiN : ℚ) / (mBox.hiD : ℚ) + dMax : ℚ) : ℝ) < 1 := by
    exact_mod_cast hbds.2.2.2.1
  have hρHi0 : (0 : ℝ) ≤ (ρHi : ℝ) := by exact_mod_cast hbds.2.2.2.2.1
  have hρHi1 : (ρHi : ℝ) ≤ 1 := by exact_mod_cast hbds.2.2.2.2.2.1
  have hnC : 0 < nCSplit := hbds.2.2.2.2.2.2.1
  have hnM : 0 < nMSplit := hbds.2.2.2.2.2.2.2
  have hρ1 : ρ ≤ 1 := le_trans hρ_le hρHi1
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith only [hρ0], hρ1⟩
  have hp := (Bool.and_eq_true _ _).mp hok
  let dv := diagQuadDual dv₀.toR dv₁.toR dv₂.toR d
  have he0A_nn : 0 ≤ dv.e0A := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hd6.2 hd0.le hd_le hdMax_pos
  have he0B_nn : 0 ≤ dv.e0B := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hd7.2 hd0.le hd_le hdMax_pos
  have he1A_nn : 0 ≤ dv.e1A := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hd8.2 hd0.le hd_le hdMax_pos
  have he1B_nn : 0 ≤ dv.e1B := by
    simpa [dv, diagQuadDual, DualVec7R.add, DualVec7R.smul, DualVec7.toR] using
      quadNonnegOnInterval_sound hd9.2 hd0.le hd_le hdMax_pos

  have hfeas_tree : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      dualEvalR dv u v ≤ bellmanK ρ u v := by
    intro u v hu huv hv
    exact le_trans (quad_sound hρHi0 hd1.1 hd1.2 hd2.2 hp.1 hd0 hd_le hu huv hv)
      (bellmanK_antitone_rho_nonneg hρ0 hρ_le hρHi1 hu huv hv)
  set ml : ℚ := (mBox.loN : ℚ) / (mBox.loD : ℚ)
  set mh : ℚ := (mBox.hiN : ℚ) / (mBox.hiD : ℚ)
  set cLo : ℚ := ml - dMax
  set cHi : ℚ := mh + dMax
  have hrSlice_ex : ∃ rIv : RatInterval, rIv.mem ρ ∧
      diagQuadCollarSymm_rSlice_ok B rIv ml mh cLo cHi dMax dv₁ dv₂
        nCSplit nMSplit strict = true :=
    diagQuadCollarSymm_checkR_extract 8 hρ_mem hp.2
  obtain ⟨rIv, hrIv_mem, hrIv_ok⟩ := hrSlice_ex
  unfold diagQuadCollarSymm_rSlice_ok at hrIv_ok
  dsimp only at hrIv_ok
  obtain ⟨hcond2, hmAll_ok⟩ := bool_if_not_false hrIv_ok
  have hct4 := (Bool.and_eq_true _ _).mp hcond2
  have hct3 := (Bool.and_eq_true _ _).mp hct4.1
  have hct2 := (Bool.and_eq_true _ _).mp hct3.1
  have hct1 := (Bool.and_eq_true _ _).mp hct2.1
  have hTh : List.Forall₂ Ball48.contains (B.thetaBall rIv) (B.thetaAt ρ) :=
    thetaEnclosure_sound B rIv hrIv_mem hband hct1.1
  have hH : (bHRho rIv.toBall).contains (hRho ρ) :=
    bHRho_sound (rIv.toBall_sound hrIv_mem hct1.2) hρ_abs hct2.2
  have ht2 : (bEvalUT2 B.powers B.mMax (B.thetaBall rIv) (bHRho rIv.toBall)).contains
      (evalUT2 B.powersQ B.mMax (B.thetaAt ρ) (hRho ρ)) := by
    simpa [MidRhoBasis.powersQ] using bEvalUT2_sound B.powers B.mMax hTh hH hct3.2
  have hcLo_le_hi : cLo ≤ cHi := by dsimp [cLo, cHi]; linarith [hbds.1, hml_le_mh]
  have hm_lo_c : (cLo : ℝ) ≤ m - d := by
    unfold RatInterval.mem at hm_mem
    have h1 : (cLo : ℝ) = (ml : ℝ) - (dMax : ℝ) := by dsimp [cLo]; push_cast; rfl
    have h2 : (ml : ℝ) ≤ m := by dsimp [ml]; push_cast; exact hm_mem.1
    linarith only [h1, h2, hd_le]
  have hm_hi_c : m + d ≤ (cHi : ℝ) := by
    unfold RatInterval.mem at hm_mem
    have h1 : (cHi : ℝ) = (mh : ℝ) + (dMax : ℝ) := by dsimp [cHi]; push_cast; rfl
    have h2 : m ≤ (mh : ℝ) := by dsimp [mh]; push_cast; exact hm_mem.2
    linarith only [h1, h2, hd_le]
  have hm_lo_r : (ml : ℝ) ≤ m := by unfold RatInterval.mem at hm_mem; dsimp [ml]; push_cast; exact hm_mem.1
  have hm_hi_r : m ≤ (mh : ℝ) := by unfold RatInterval.mem at hm_mem; dsimp [mh]; push_cast; exact hm_mem.2
  obtain ⟨j, hj_mem, hmIv_mem⟩ := subRatInterval_covers hnM hml_le_mh hm_lo_r hm_hi_r
  have hm_sub_ok := List.all_eq_true.mp hmAll_ok j hj_mem
  have hms2 := (Bool.and_eq_true _ _).mp hm_sub_ok
  have hms1 := (Bool.and_eq_true _ _).mp hms2.1
  set bTh := B.thetaBall rIv
  set bt2 := bEvalUT2 B.powers B.mMax bTh (bHRho rIv.toBall)
  set bRem := bSymmCollarRem B bTh bt2 cLo cHi dMax dv₁ dv₂ nCSplit
  set mIv := subRatInterval ml mh nMSplit j
  set ma : ℚ := (mIv.loN : ℚ) / (mIv.loD : ℚ)
  set mb : ℚ := (mIv.hiN : ℚ) / (mIv.hiD : ℚ)
  set mm : ℚ := (ma + mb) / 2
  set mmIv := ptRatInterval mm
  set bDir := bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mIv) bRem
  set bMvt := bAdd (bAdd (bSymmEvalF B bTh bt2 dv₁ dv₂ mmIv)
    (bMul (bSymmEvalFp B bTh bt2 dv₁ dv₂ mIv) (bSub mIv.toBall (bOfRatQ mm)))) bRem
  have hmIv_dens := subRatInterval_den_ne_zero ml mh nMSplit j
  have hc₀_pos : 0 < m - d := lt_of_lt_of_le hcLo_pos hm_lo_c
  have hc₁_lt1 : m + d < 1 := lt_of_le_of_lt hm_hi_c hcHi_lt1
  have hm0 : 0 < m := by linarith only [hc₀_pos, hd0]
  have hm1 : m < 1 := by linarith only [hc₁_lt1, hd0]
  have hmIv_lo_pos : (0 : ℝ) < (((mIv.loN : ℚ) / (mIv.loD : ℚ) : ℚ) : ℝ) := by
    have hma_ge : cLo ≤ ma := by
      dsimp [ma, mIv, subRatInterval]
      rw [Rat.num_div_den]
      have h0 : 0 ≤ (j : ℚ) / (nMSplit : ℚ) := by positivity
      have h1 : 0 ≤ (mh - ml) * (j : ℚ) / (nMSplit : ℚ) := by
        have := sub_nonneg.mpr hml_le_mh
        positivity
      dsimp [cLo]; linarith [hbds.1]
    have hma_r : (cLo : ℝ) ≤ (ma : ℝ) := by exact_mod_cast hma_ge
    linarith only [hcLo_pos, hma_r]
  have hmIv_hi_lt1 : (((mIv.hiN : ℚ) / (mIv.hiD : ℚ) : ℚ) : ℝ) < 1 := by
    have hmb_le : mb ≤ cHi := by
      dsimp [mb, mIv, subRatInterval]
      rw [Rat.num_div_den]
      have hj1 : ((j + 1 : ℕ) : ℚ) / (nMSplit : ℚ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hnM)]
        exact_mod_cast Nat.succ_le_of_lt (List.mem_range.mp hj_mem)
      have h1 : (mh - ml) * ((j + 1 : ℕ) : ℚ) / (nMSplit : ℚ) ≤ mh - ml := by
        have hdiff : 0 ≤ mh - ml := sub_nonneg.mpr hml_le_mh
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right hdiff hj1
      dsimp [cHi]; linarith [hbds.1]
    have hmb_r : (mb : ℝ) ≤ (cHi : ℝ) := by exact_mod_cast hmb_le
    linarith only [hcHi_lt1, hmb_r]
  have hor : (if strict then bIsPos bDir || bIsPos bMvt else bIsNonneg bDir || bIsNonneg bMvt) = true := hms2.2
  have hbRem_ok : bRem.ok = true := by
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hor
      rcases hor with h | h
      · exact (bAdd_ok_imp (bIsNonneg_ok_imp h)).2
      · exact (bAdd_ok_imp (bIsNonneg_ok_imp h)).2
    · simp only [↓reduceIte, Bool.or_eq_true] at hor
      rcases hor with h | h
      · exact (bAdd_ok_imp (bIsPos_ok_imp h)).2
      · exact (bAdd_ok_imp (bIsPos_ok_imp h)).2
  obtain ⟨r, hr_c, hr_le⟩ := bSymmCollarRem_sound B hd1.1 hd1.2 hd2.2 hTh ht2
    hnC hcLo_pos hcLo_le_hi hcHi_lt1 hd0 hd_le hm_lo_c hm_hi_c hct4.2 hbRem_ok
  have hmargin := diagQuadCollarSymm_margin B dv₁ dv₂ bTh bt2 bRem mIv strict
    hTh ht2 hr_c hmIv_mem hmIv_dens hm0 hm1 hmIv_lo_pos hmIv_hi_lt1 hms1 hor
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd0
  refine bellmanDualCert_of_dualVec7R (diagQuadDual dv₀.toR dv₁.toR dv₂.toR d)
    he0A_nn he0B_nn he1A_nn he1B_nn hfeas_tree ?_
  rw [show ((m - d) + (m + d)) / 2 = m by ring]
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmargin ⊢
    nlinarith only [hr_le, hmargin, hd2_pos]
  · simp only [↓reduceIte] at hmargin ⊢
    nlinarith only [hr_le, hmargin, hd2_pos]


end MflConj39QuadRay
