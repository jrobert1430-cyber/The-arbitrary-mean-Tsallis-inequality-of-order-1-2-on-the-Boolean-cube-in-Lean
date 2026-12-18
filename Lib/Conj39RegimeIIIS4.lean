/-
  Conjecture 3.9 Regime III — `(S4)` Base-Case (`n ≤ 3`) Soundness.

  Contains:
    1. Soundness of `bPsi0OfRho` and `bGMid` relative to `psi` and `GMid`.
    2. Soundness of the 3-stage `B8` butterfly (`bf1`, `bf2`, `bf4`) and `sumGMid8`
       relative to `T ρ` and `E (GMid c.LG c.UG c.VG ((1 + T ρ f ·) / 2))`.
    3. Exact 15-function classification of non-constant, non-dictator monotone Boolean
       functions on `Fin 3 → Bool` matching `mono3B8`.
    4. `S4MonoSound`, `predS4Fast_sound`, `baseReducedIII_of_tree`, `baseCaseIII_of_tree`,
       and `baseCaseIII_of_mkCP_tree` bridging `verifySplitTree1DFast (predS4Fast cp)`
       to `BaseCaseIII`.

  Zero `sorry`, zero `native_decide`, standard axioms only.
-/

import Lib.Conj39RegimeIIIS3

namespace MflConj39RegimeIIIS4

open MflKernelCert MflConj39RegimeIII MflRegimeCertSound
open MflConj39RegimeIIIADSound MflConj39RegimeIIIStep1
open MflConj39RegimeIIIS1Case1 MflConj39RegimeIIIS3
open QStab QStab.Sec9

universe u

/-! ### 1. `bPsi0OfRho` and `bGMid` Soundness -/

theorem bPsi0OfRho_sound {rho : Ball48} {ρ : ℝ}
    (hrho : rho.contains ρ) (hok : (bPsi0OfRho rho).ok = true) :
    (bPsi0OfRho rho).contains (psi ρ) := by
  unfold bPsi0OfRho bROfRho at hok ⊢
  have hsub1 := bSub_ok hok
  have hsqrt1 := bSqrt_ok hsub1.1
  have hadd1 := bAdd_ok hsqrt1
  have hsqrt2 := bSqrt_ok hadd1.2
  have hsub2 := bSub_ok hsqrt2
  have e_sq : (bSq rho).contains (ρ ^ 2) := by
    rw [sq]
    exact bSq_sound hrho hsub2.2
  have e_sub2 : (bSub b1 (bSq rho)).contains (1 - ρ ^ 2) :=
    bSub_sound b1_contains e_sq hsqrt2
  have e_sqrt2 := (bSqrt_sound e_sub2 hadd1.2).2
  have e_add1 := bAdd_sound b1_contains e_sqrt2 hsqrt1
  have e_sqrt1 := (bSqrt_sound e_add1 hsub1.1).2
  have e_sub1 := bSub_sound e_sqrt1 b1_contains hok
  unfold psi Spec.D
  exact e_sub1

private lemma bGMid_v_ok {pb LGb UGb VGb : Ball48}
    (hok : (bGMid pb LGb UGb VGb).ok = true) : pb.ok = true := by
  unfold bGMid at hok
  dsimp only at hok
  have hmul := bMul_ok hok
  have hs1 := bSub_ok hmul.1
  have hadd := bAdd_ok hs1.1
  exact bSqrt_ok hadd.1

theorem bGMid_sound {pb LGb UGb VGb : Ball48} {p LG UG VG : ℝ}
    (hp : pb.contains p) (hLG : LGb.contains LG) (hUG : UGb.contains UG) (hVG : VGb.contains VG)
    (hok : (bGMid pb LGb UGb VGb).ok = true) :
    (bGMid pb LGb UGb VGb).contains (GMid LG UG VG p) := by
  unfold bGMid at hok ⊢
  dsimp only at hok ⊢
  have hmulOut := bMul_ok hok
  have hs1pSub := bSub_ok hmulOut.1
  have hs1pAdd := bAdd_ok hs1pSub.1
  have hnumAdd := bAdd_ok hmulOut.2
  have hdiv := bDiv_ok hnumAdd.2
  have hnumSub := bSub_ok hdiv.1
  have hdenAdd := bAdd_ok hdiv.2.2
  have hhLam := bMul_ok hdenAdd.2
  have hlamAdd1 := bAdd_ok hhLam.2
  have hlamMul1 := bMul_ok hlamAdd1.2
  have hlamAdd2 := bAdd_ok hlamMul1.2
  have hhMul := bMul_ok hhLam.1
  have hpOmMul := bSqrt_ok hhMul.2
  have homSub : (bSub b1 pb).ok = true := (bMul_ok hpOmMul).2
  -- First factor: s1p = √p + √(1 - p) - 1 = psi (2p - 1)
  have e_om : (bSub b1 pb).contains (1 - p) := bSub_sound b1_contains hp homSub
  have hp_sq := bSqrt_sound hp hs1pAdd.1
  have hom_sq := bSqrt_sound e_om hs1pAdd.2
  have hp0 : 0 ≤ p := hp_sq.1
  have hp1 : p ≤ 1 := by linarith [hom_sq.1]
  have e_s1p : (bSub (bAdd (bSqrt pb) (bSqrt (bSub b1 pb))) b1).contains (psi (2 * p - 1)) := by
    rw [psi_two_mul_sub_one hp0 hp1]
    exact bSub_sound (bAdd_sound hp_sq.2 hom_sq.2 hs1pSub.1) b1_contains hmulOut.1
  -- Second factor: 1 + (2p - 1) / (1 + h * lam)
  have e_pOm := bMul_sound hp e_om hpOmMul
  have e_h : (bMul b2 (bSqrt (bMul pb (bSub b1 pb)))).contains (hfun p) := by
    unfold hfun
    exact bMul_sound b2_contains (bSqrt_sound e_pOm hhMul.2).2 hhLam.1
  have e_lam : (bAdd LGb (bMul (bMul b2 (bSqrt (bMul pb (bSub b1 pb))))
      (bAdd UGb (bMul (bMul b2 (bSqrt (bMul pb (bSub b1 pb)))) VGb)))).contains
      (lamIII LG UG VG (hfun p)) := by
    unfold lamIII
    exact bAdd_sound hLG
      (bMul_sound e_h
        (bAdd_sound hUG (bMul_sound e_h hVG hlamAdd2.2) hlamMul1.2)
        hlamAdd1.2)
      hhLam.2
  have e_2pm1 : (bSub (bMul b2 pb) b1).contains (2 * p - 1) :=
    bSub_sound (bMul_sound b2_contains hp hnumSub.1) b1_contains hdiv.1
  have e_den : (bAdd b1 (bMul _ _)).contains (1 + hfun p * lamIII LG UG VG (hfun p)) :=
    bAdd_sound b1_contains (bMul_sound e_h e_lam hdenAdd.2) hdiv.2.2
  have e_div := (bDiv_sound e_2pm1 e_den hnumAdd.2).2
  have e_num := bAdd_sound b1_contains e_div hmulOut.2
  exact bMul_sound e_s1p e_num hok

/-! ### 2. `B8` Butterfly and `sumGMid8` Soundness -/

private def b8Get (v : B8) (x : Fin 3 → Bool) : Ball48 :=
  match x 0, x 1, x 2 with
  | false, false, false => v.x0
  | true,  false, false => v.x1
  | false, true,  false => v.x2
  | true,  true,  false => v.x3
  | false, false, true  => v.x4
  | true,  false, true  => v.x5
  | false, true,  true  => v.x6
  | true,  true,  true  => v.x7

private def B8Sound (v : B8) (g : (Fin 3 → Bool) → ℝ) : Prop :=
  ∀ x : Fin 3 → Bool, (b8Get v x).contains (g x)

private def B8Ok (v : B8) : Prop :=
  v.x0.ok = true ∧ v.x1.ok = true ∧ v.x2.ok = true ∧ v.x3.ok = true ∧
  v.x4.ok = true ∧ v.x5.ok = true ∧ v.x6.ok = true ∧ v.x7.ok = true

private lemma bfPair_ok {pb db a b : Ball48}
    (h1 : (bfPair pb db a b).1.ok = true) :
    pb.ok = true ∧ db.ok = true ∧ a.ok = true ∧ b.ok = true := by
  unfold bfPair at h1
  dsimp only at h1
  have hadd := bAdd_ok h1
  have hm1 := bMul_ok hadd.1
  have hm2 := bMul_ok hadd.2
  exact ⟨hm1.1, hm2.1, hm1.2, hm2.2⟩

private lemma bfPair_sound {pb db a b : Ball48} {p d va vb : ℝ}
    (hp : pb.contains p) (hd : db.contains d) (ha : a.contains va) (hb : b.contains vb)
    (h1 : (bfPair pb db a b).1.ok = true) (h2 : (bfPair pb db a b).2.ok = true) :
    (bfPair pb db a b).1.contains (p * va + d * vb) ∧
    (bfPair pb db a b).2.contains (d * va + p * vb) := by
  unfold bfPair at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  have hadd1 := bAdd_ok h1
  have hadd2 := bAdd_ok h2
  exact ⟨bAdd_sound (bMul_sound hp ha hadd1.1) (bMul_sound hd hb hadd1.2) h1,
         bAdd_sound (bMul_sound hd ha hadd2.1) (bMul_sound hp hb hadd2.2) h2⟩

private lemma bf4_ok_back {pb db : Ball48} {v : B8} (hok : B8Ok (bf4 pb db v)) :
    B8Ok v ∧ pb.ok = true ∧ db.ok = true := by
  rcases hok with ⟨h0, h1, h2, h3, _, _, _, _⟩
  unfold bf4 at h0 h1 h2 h3
  dsimp only at h0 h1 h2 h3
  have p0 := bfPair_ok h0
  have p1 := bfPair_ok h1
  have p2 := bfPair_ok h2
  have p3 := bfPair_ok h3
  exact ⟨⟨p0.2.2.1, p1.2.2.1, p2.2.2.1, p3.2.2.1, p0.2.2.2, p1.2.2.2, p2.2.2.2, p3.2.2.2⟩,
    p0.1, p0.2.1⟩

private lemma bf2_ok_back {pb db : Ball48} {v : B8} (hok : B8Ok (bf2 pb db v)) : B8Ok v := by
  rcases hok with ⟨h0, h1, _, _, h4, h5, _, _⟩
  unfold bf2 at h0 h1 h4 h5
  dsimp only at h0 h1 h4 h5
  have p0 := bfPair_ok h0
  have p1 := bfPair_ok h1
  have p4 := bfPair_ok h4
  have p5 := bfPair_ok h5
  exact ⟨p0.2.2.1, p1.2.2.1, p0.2.2.2, p1.2.2.2, p4.2.2.1, p5.2.2.1, p4.2.2.2, p5.2.2.2⟩

private lemma sumGMid8_ok_back {v : B8} {LGb UGb VGb : Ball48}
    (hok : (sumGMid8 v LGb UGb VGb).ok = true) : B8Ok v := by
  unfold sumGMid8 at hok
  have h1 := bAdd_ok hok
  have h11 := bAdd_ok h1.1
  have h111 := bAdd_ok h11.1
  have h112 := bAdd_ok h11.2
  have h12 := bAdd_ok h1.2
  have h121 := bAdd_ok h12.1
  have h122 := bAdd_ok h12.2
  exact ⟨bGMid_v_ok h111.1, bGMid_v_ok h111.2, bGMid_v_ok h112.1, bGMid_v_ok h112.2,
    bGMid_v_ok h121.1, bGMid_v_ok h121.2, bGMid_v_ok h122.1, bGMid_v_ok h122.2⟩

private noncomputable def stepNoise (i : Fin 3) (ρ : ℝ) (g : (Fin 3 → Bool) → ℝ)
    (x : Fin 3 → Bool) : ℝ :=
  kfac ρ (x i) false * g (Function.update x i false) +
  kfac ρ (x i) true * g (Function.update x i true)

private lemma fin3_eq_vec (x : Fin 3 → Bool) : x = ![x 0, x 1, x 2] := by
  funext i; fin_cases i <;> rfl

private lemma update0_vec (b0 b1 b2 a : Bool) :
    Function.update ![b0, b1, b2] 0 a = ![a, b1, b2] := by
  funext i; fin_cases i <;> rfl

private lemma update1_vec (b0 b1 b2 a : Bool) :
    Function.update ![b0, b1, b2] 1 a = ![b0, a, b2] := by
  funext i; fin_cases i <;> rfl

private lemma update2_vec (b0 b1 b2 a : Bool) :
    Function.update ![b0, b1, b2] 2 a = ![b0, b1, a] := by
  funext i; fin_cases i <;> rfl

private lemma bf1_sound {pb db : Ball48} {v : B8} {ρ : ℝ} {g : (Fin 3 → Bool) → ℝ}
    (hp : pb.contains ((1 + ρ) / 2)) (hd : db.contains ((1 - ρ) / 2))
    (hv : B8Sound v g) (hok : B8Ok (bf1 pb db v)) :
    B8Sound (bf1 pb db v) (stepNoise 0 ρ g) := by
  rcases hok with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold bf1 at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  have p01 := bfPair_sound hp hd (hv ![false, false, false]) (hv ![true, false, false]) h0 h1
  have p23 := bfPair_sound hp hd (hv ![false, true, false]) (hv ![true, true, false]) h2 h3
  have p45 := bfPair_sound hp hd (hv ![false, false, true]) (hv ![true, false, true]) h4 h5
  have p67 := bfPair_sound hp hd (hv ![false, true, true]) (hv ![true, true, true]) h6 h7
  intro x
  conv_rhs => rw [fin3_eq_vec x]
  unfold b8Get stepNoise
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [update0_vec, kfac, Matrix.cons_val_zero,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · exact p01.1
  · exact p45.1
  · exact p23.1
  · exact p67.1
  · exact p01.2
  · exact p45.2
  · exact p23.2
  · exact p67.2

private lemma bf2_sound {pb db : Ball48} {v : B8} {ρ : ℝ} {g : (Fin 3 → Bool) → ℝ}
    (hp : pb.contains ((1 + ρ) / 2)) (hd : db.contains ((1 - ρ) / 2))
    (hv : B8Sound v g) (hok : B8Ok (bf2 pb db v)) :
    B8Sound (bf2 pb db v) (stepNoise 1 ρ g) := by
  rcases hok with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold bf2 at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  have p02 := bfPair_sound hp hd (hv ![false, false, false]) (hv ![false, true, false]) h0 h2
  have p13 := bfPair_sound hp hd (hv ![true, false, false]) (hv ![true, true, false]) h1 h3
  have p46 := bfPair_sound hp hd (hv ![false, false, true]) (hv ![false, true, true]) h4 h6
  have p57 := bfPair_sound hp hd (hv ![true, false, true]) (hv ![true, true, true]) h5 h7
  intro x
  conv_rhs => rw [fin3_eq_vec x]
  unfold b8Get stepNoise
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [update1_vec, kfac, Matrix.cons_val_one, Matrix.cons_val_zero,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · exact p02.1
  · exact p46.1
  · exact p02.2
  · exact p46.2
  · exact p13.1
  · exact p57.1
  · exact p13.2
  · exact p57.2

private lemma bf4_sound {pb db : Ball48} {v : B8} {ρ : ℝ} {g : (Fin 3 → Bool) → ℝ}
    (hp : pb.contains ((1 + ρ) / 2)) (hd : db.contains ((1 - ρ) / 2))
    (hv : B8Sound v g) (hok : B8Ok (bf4 pb db v)) :
    B8Sound (bf4 pb db v) (stepNoise 2 ρ g) := by
  rcases hok with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold bf4 at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  have p04 := bfPair_sound hp hd (hv ![false, false, false]) (hv ![false, false, true]) h0 h4
  have p15 := bfPair_sound hp hd (hv ![true, false, false]) (hv ![true, false, true]) h1 h5
  have p26 := bfPair_sound hp hd (hv ![false, true, false]) (hv ![false, true, true]) h2 h6
  have p37 := bfPair_sound hp hd (hv ![true, true, false]) (hv ![true, true, true]) h3 h7
  intro x
  conv_rhs => rw [fin3_eq_vec x]
  unfold b8Get stepNoise
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp only [update2_vec, kfac, Matrix.cons_val,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · exact p04.1
  · exact p04.2
  · exact p26.1
  · exact p26.2
  · exact p15.1
  · exact p15.2
  · exact p37.1
  · exact p37.2

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := (fin3_eq_vec x).symm
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

private lemma sum_fin3_bool (F : (Fin 3 → Bool) → ℝ) :
    ∑ x : Fin 3 → Bool, F x =
      ((F ![false, false, false] + F ![true, false, false]) +
       (F ![false, true, false] + F ![true, true, false])) +
      ((F ![false, false, true] + F ![true, false, true]) +
       (F ![false, true, true] + F ![true, true, true])) := by
  rw [Fintype.sum_equiv fin3BoolEquiv F (fun t => F ![t.1, t.2.1, t.2.2])
    (fun x => congrArg F (fin3_eq_vec x))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma stepNoise_comp (ρ : ℝ) (g : (Fin 3 → Bool) → ℝ) (x : Fin 3 → Bool) :
    stepNoise 2 ρ (stepNoise 1 ρ (stepNoise 0 ρ g)) x = T ρ g x := by
  unfold T
  rw [sum_fin3_bool]
  conv_lhs => rw [fin3_eq_vec x]
  unfold stepNoise
  simp only [update2_vec, update1_vec, update0_vec, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma E_fin3_eq (F : (Fin 3 → Bool) → ℝ) :
    E F = (1 / 8 : ℝ) *
      (((F ![false, false, false] + F ![true, false, false]) +
        (F ![false, true, false] + F ![true, true, false])) +
       ((F ![false, false, true] + F ![true, false, true]) +
        (F ![false, true, true] + F ![true, true, true]))) := by
  unfold E
  rw [sum_fin3_bool, Fintype.card_fin]
  norm_num
  ring

private lemma sumGMid8_mul_sound {v : B8} {LGb UGb VGb : Ball48} {h : (Fin 3 → Bool) → ℝ}
    {LG UG VG : ℝ}
    (hv : B8Sound v h) (hLG : LGb.contains LG) (hUG : UGb.contains UG) (hVG : VGb.contains VG)
    (hok : (bMul b1_8 (sumGMid8 v LGb UGb VGb)).ok = true) :
    (bMul b1_8 (sumGMid8 v LGb UGb VGb)).contains
      (E (fun x => GMid LG UG VG (h x))) := by
  have hsumOk := (bMul_ok hok).2
  unfold sumGMid8 at hsumOk ⊢
  have h1 := bAdd_ok hsumOk
  have h11 := bAdd_ok h1.1
  have h111 := bAdd_ok h11.1
  have h112 := bAdd_ok h11.2
  have h12 := bAdd_ok h1.2
  have h121 := bAdd_ok h12.1
  have h122 := bAdd_ok h12.2
  have g0 : (bGMid v.x0 LGb UGb VGb).contains _ := bGMid_sound (hv ![false, false, false]) hLG hUG hVG h111.1
  have g1 : (bGMid v.x1 LGb UGb VGb).contains _ := bGMid_sound (hv ![true, false, false]) hLG hUG hVG h111.2
  have g2 : (bGMid v.x2 LGb UGb VGb).contains _ := bGMid_sound (hv ![false, true, false]) hLG hUG hVG h112.1
  have g3 : (bGMid v.x3 LGb UGb VGb).contains _ := bGMid_sound (hv ![true, true, false]) hLG hUG hVG h112.2
  have g4 : (bGMid v.x4 LGb UGb VGb).contains _ := bGMid_sound (hv ![false, false, true]) hLG hUG hVG h121.1
  have g5 : (bGMid v.x5 LGb UGb VGb).contains _ := bGMid_sound (hv ![true, false, true]) hLG hUG hVG h121.2
  have g6 : (bGMid v.x6 LGb UGb VGb).contains _ := bGMid_sound (hv ![false, true, true]) hLG hUG hVG h122.1
  have g7 : (bGMid v.x7 LGb UGb VGb).contains _ := bGMid_sound (hv ![true, true, true]) hLG hUG hVG h122.2
  have hsum := bAdd_sound
    (bAdd_sound (bAdd_sound g0 g1 h11.1) (bAdd_sound g2 g3 h11.2) h1.1)
    (bAdd_sound (bAdd_sound g4 g5 h12.1) (bAdd_sound g6 g7 h12.2) h1.2)
    hsumOk
  rw [E_fin3_eq]
  exact bMul_sound b1_8_contains hsum hok

/-! ### 3. 15-Function Classification on `Fin 3 → Bool` -/

private def bitBall (b : Bool) : Ball48 := if b then b1 else b0

private def b8OfBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : B8 :=
  { x0 := bitBall b0, x1 := bitBall b1, x2 := bitBall b2, x3 := bitBall b3,
    x4 := bitBall b4, x5 := bitBall b5, x6 := bitBall b6, x7 := bitBall b7 }

private def ball48Eq (a b : Ball48) : Bool :=
  a.mid == b.mid && a.rad == b.rad && a.ok == b.ok

private lemma ball48Eq_iff (a b : Ball48) : ball48Eq a b = true ↔ a = b := by
  cases a; cases b
  simp [ball48Eq, Bool.and_eq_true, beq_iff_eq, and_assoc]

private def b8Eq (a b : B8) : Bool :=
  ball48Eq a.x0 b.x0 && ball48Eq a.x1 b.x1 && ball48Eq a.x2 b.x2 && ball48Eq a.x3 b.x3 &&
  ball48Eq a.x4 b.x4 && ball48Eq a.x5 b.x5 && ball48Eq a.x6 b.x6 && ball48Eq a.x7 b.x7

private lemma b8Eq_iff (a b : B8) : b8Eq a b = true ↔ a = b := by
  cases a; cases b
  simp [b8Eq, Bool.and_eq_true, ball48Eq_iff, and_assoc]

private def mono8B (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (!b0 || b1) && (!b0 || b2) && (!b0 || b4) &&
  (!b1 || b3) && (!b1 || b5) &&
  (!b2 || b3) && (!b2 || b6) &&
  (!b4 || b5) && (!b4 || b6) &&
  (!b3 || b7) && (!b5 || b7) && (!b6 || b7)

private def isTrivial8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (!b0 && !b1 && !b2 && !b3 && !b4 && !b5 && !b6 && !b7) ||
  (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7) ||
  (!b0 && b1 && !b2 && b3 && !b4 && b5 && !b6 && b7) ||
  (!b0 && !b1 && b2 && b3 && !b4 && !b5 && b6 && b7) ||
  (!b0 && !b1 && !b2 && !b3 && b4 && b5 && b6 && b7)

private def sumSgn8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Int :=
  (if b0 then 1 else -1) + (if b1 then 1 else -1) +
  (if b2 then 1 else -1) + (if b3 then 1 else -1) +
  (if b4 then 1 else -1) + (if b5 then 1 else -1) +
  (if b6 then 1 else -1) + (if b7 then 1 else -1)

private def matchesMono3 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  let v := b8OfBits b0 b1 b2 b3 b4 b5 b6 b7
  let s := sumSgn8 b0 b1 b2 b3 b4 b5 b6 b7
  mono3B8.any fun (v0, mn, md) =>
    b8Eq v v0 && (s * Int.ofNat md == 8 * mn) && (md != 0)

private lemma classify_mono8_15 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      mono8B b0 b1 b2 b3 b4 b5 b6 b7 = true →
      isTrivial8 b0 b1 b2 b3 b4 b5 b6 b7 = false →
      matchesMono3 b0 b1 b2 b3 b4 b5 b6 b7 = true := by
  decide

private lemma sgn_decide_eq_val {v : ℝ} (hv : v = 1 ∨ v = -1) :
    sgn (decide (v = 1)) = v := by
  classical
  rcases hv with rfl | rfl <;> norm_num [sgn]

private lemma imp_of_sgn_le_bool {a b : Bool} (h : sgn a ≤ sgn b) : (!a || b) = true := by
  cases a <;> cases b <;> first | rfl | norm_num [sgn] at h

private lemma bitBall_contains (b : Bool) : (bitBall b).contains ((1 + sgn b) / 2) := by
  cases b
  · simpa [bitBall, sgn] using b0_contains
  · simpa [bitBall, sgn] using b1_contains

private lemma classify_fin3_mono3B8 {f : (Fin 3 → Bool) → ℝ}
    (hB : IsBoolean f) (hmono : Monotone f) (hnc : ¬ IsConst f) (hnd : ¬ IsDictator f) :
    ∃ v0 : B8, ∃ mn : Int, ∃ md : Nat,
      (v0, mn, md) ∈ mono3B8 ∧ md ≠ 0 ∧
      B8Sound v0 (fun y => (1 + f y) / 2) ∧ E f = (mn : ℝ) / (md : ℝ) := by
  classical
  let b (b0 b1 b2 : Bool) : Bool := decide (f ![b0, b1, b2] = 1)
  have hb_sgn : ∀ b0 b1 b2, sgn (b b0 b1 b2) = f ![b0, b1, b2] :=
    fun b0 b1 b2 => sgn_decide_eq_val (hB ![b0, b1, b2])
  have h_edge : ∀ {b0 b1 b2 c0 c1 c2 : Bool}, b0 ≤ c0 → b1 ≤ c1 → b2 ≤ c2 →
      (!b b0 b1 b2 || b c0 c1 c2) = true := by
    intro b0 b1 b2 c0 c1 c2 h0 h1 h2
    apply imp_of_sgn_le_bool
    rw [hb_sgn, hb_sgn]
    apply hmono
    intro i
    fin_cases i <;> assumption
  have hmono8 : mono8B (b false false false) (b true false false) (b false true false)
      (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) = true := by
    unfold mono8B
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact h_edge (by decide) (by decide) (by decide)
  have hfx : ∀ x : Fin 3 → Bool, f x = sgn (b (x 0) (x 1) (x 2)) := by
    intro x
    rw [hb_sgn, ← fin3_eq_vec x]
  have hnt : isTrivial8 (b false false false) (b true false false) (b false true false)
      (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) = false := by
    by_contra htriv
    have htriv' : isTrivial8 (b false false false) (b true false false) (b false true false)
        (b true true false) (b false false true) (b true false true)
        (b false true true) (b true true true) = true := Bool.eq_true_of_not_eq_false htriv
    unfold isTrivial8 at htriv'
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at htriv'
    rcases htriv' with (((⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ |
        ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩) |
        ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩) |
        ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩) |
        ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    · apply hnc; intro x y
      rw [hfx x, hfx y]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;>
        simp [h0, h1, h2, h3, h4, h5, h6, h7]
    · apply hnc; intro x y
      rw [hfx x, hfx y]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;>
        simp [h0, h1, h2, h3, h4, h5, h6, h7]
    · apply hnd; refine ⟨0, Or.inl fun x => ?_⟩
      rw [hfx x]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        simp [h0, h1, h2, h3, h4, h5, h6, h7]
    · apply hnd; refine ⟨1, Or.inl fun x => ?_⟩
      rw [hfx x]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        simp [h0, h1, h2, h3, h4, h5, h6, h7]
    · apply hnd; refine ⟨2, Or.inl fun x => ?_⟩
      rw [hfx x]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        simp [h0, h1, h2, h3, h4, h5, h6, h7]
  have hmatch := classify_mono8_15 _ _ _ _ _ _ _ _ hmono8 hnt
  unfold matchesMono3 at hmatch
  rw [List.any_eq_true] at hmatch
  rcases hmatch with ⟨⟨v0, mn, md⟩, hmem, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq, b8Eq_iff] at hcond
  rcases hcond with ⟨⟨hv0, hsumEq⟩, hmd⟩
  have hmd' : md ≠ 0 := by simpa using hmd
  refine ⟨v0, mn, md, hmem, hmd', ?_, ?_⟩
  · subst hv0
    intro x
    dsimp only
    rw [hfx x]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [b8OfBits, b8Get, hx0, hx1, hx2, bitBall_contains]
  · rw [E_fin3_eq]
    have hsumR :
        (((f ![false, false, false] + f ![true, false, false]) +
          (f ![false, true, false] + f ![true, true, false])) +
         ((f ![false, false, true] + f ![true, false, true]) +
          (f ![false, true, true] + f ![true, true, true]))) =
        (sumSgn8 (b false false false) (b true false false) (b false true false)
          (b true true false) (b false false true) (b true false true)
          (b false true true) (b true true true) : ℝ) := by
      simp only [← hb_sgn, sumSgn8, sgn]
      push_cast
      cases b false false false <;> cases b true false false <;>
      cases b false true false <;> cases b true true false <;>
      cases b false false true <;> cases b true false true <;>
      cases b false true true <;> cases b true true true <;> norm_num
    rw [hsumR]
    have hmulR : (sumSgn8 (b false false false) (b true false false) (b false true false)
          (b true true false) (b false false true) (b true false true)
          (b false true true) (b true true true) : ℝ) * (md : ℝ) = 8 * (mn : ℝ) := by
      exact_mod_cast hsumEq
    have hmdR : (md : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmd'
    field_simp [hmdR]
    linarith

/-! ### 4. `S4MonoSound` and `(S4)` Tree Soundness -/

/-- Soundness invariant for `cp.s4Mono` relative to `c : CellIII`. -/
def S4MonoSound (s4Mono : List (B8 × Ball48)) (c : CellIII) : Prop :=
  ∀ v0 : B8, ∀ mn : Int, ∀ md : Nat,
    (v0, mn, md) ∈ mono3B8 →
    ∃ bhat : Ball48, (v0, bhat) ∈ s4Mono ∧ bhat.contains (BhatIII c ((mn : ℝ) / (md : ℝ)))

theorem predS4Fast_sound {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hs4 : S4MonoSound cp.s4Mono c)
    {rho : Ball48} {ρ : ℝ} (hrho : rho.contains ρ)
    (hpred : predS4Fast cp rho = true) :
    ∀ f : (Fin 3 → Bool) → ℝ, IsBoolean f → Monotone f → ¬ IsConst f → ¬ IsDictator f →
      psi ρ * BhatIII c (E f) < E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)) := by
  intro f hB hmono hnc hnd
  obtain ⟨v0, mn, md, hmem, _, hv0, hEf⟩ := classify_fin3_mono3B8 hB hmono hnc hnd
  obtain ⟨bhat, hmemS4, hbhat⟩ := hs4 v0 mn md hmem
  unfold predS4Fast at hpred
  dsimp only at hpred
  rw [List.all_eq_true] at hpred
  have hitem := hpred (v0, bhat) hmemS4
  dsimp only at hitem
  have hposOk := bIsPos_ok hitem
  have hsubOk := bSub_ok hposOk
  have hegMulOk := hsubOk.1
  have hpsiMulOk := hsubOk.2
  have hsumOk := (bMul_ok hegMulOk).2
  have hv3Ok := sumGMid8_ok_back hsumOk
  have hv2OkPair := bf4_ok_back hv3Ok
  have hv2Ok := hv2OkPair.1
  have hpOk := hv2OkPair.2.1
  have hdOk := hv2OkPair.2.2
  have hv1Ok := bf2_ok_back hv2Ok
  have hpAddOk := (bMul_ok hpOk).2
  have hdSubOk := (bMul_ok hdOk).2
  have ep : (bMul b1_2 (bAdd b1 rho)).contains ((1 + ρ) / 2) := by
    have h1 := bMul_sound b1_2_contains (bAdd_sound b1_contains hrho hpAddOk) hpOk
    rw [show (1 / 2 : ℝ) * (1 + ρ) = (1 + ρ) / 2 by ring] at h1
    exact h1
  have ed : (bMul b1_2 (bSub b1 rho)).contains ((1 - ρ) / 2) := by
    have h1 := bMul_sound b1_2_contains (bSub_sound b1_contains hrho hdSubOk) hdOk
    rw [show (1 / 2 : ℝ) * (1 - ρ) = (1 - ρ) / 2 by ring] at h1
    exact h1
  have ev1 := bf1_sound ep ed hv0 hv1Ok
  have ev2 := bf2_sound ep ed ev1 hv2Ok
  have ev3 := bf4_sound ep ed ev2 hv3Ok
  have eeg := sumGMid8_mul_sound ev3 hcp.LG hcp.UG hcp.VG hegMulOk
  have hT_eq : ∀ x : Fin 3 → Bool,
      stepNoise 2 ρ (stepNoise 1 ρ (stepNoise 0 ρ (fun y => (1 + f y) / 2))) x =
        (1 + T ρ f x) / 2 := by
    intro x
    rw [stepNoise_comp]
    have hlin : (fun y : Fin 3 → Bool => (1 + f y) / 2) =
        fun y => (1 / 2 : ℝ) + (1 / 2 : ℝ) * f y := by funext y; ring
    rw [hlin, T_add, T_const, T_smul]
    ring
  simp_rw [hT_eq] at eeg
  have epsi0 := bPsi0OfRho_sound hrho (bMul_ok hpsiMulOk).1
  have eprod := bMul_sound epsi0 hbhat hpsiMulOk
  have esub := bSub_sound eeg eprod hposOk
  have hdiff := bIsPos_sound hitem esub
  rw [hEf]
  linarith

theorem baseReducedIII_of_tree {cp : CP} {c : CellIII}
    (hcp : CPSound cp c) (hs4 : S4MonoSound cp.s4Mono c)
    {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    (hlo : (loNum : ℝ) / (loDen : ℝ) ≤ c.rhoLo)
    (hhi : c.rhoHi ≤ (hiNum : ℝ) / (hiDen : ℝ))
    (t : SplitTree1D)
    (ht : verifySplitTree1DFast (predS4Fast cp) loNum loDen hiNum hiDen t = true) :
    BaseReducedIII c := by
  have hall := verifySplitTree1DFast_sound (predS4Fast cp)
    (fun ρ => ∀ f : (Fin 3 → Bool) → ℝ, IsBoolean f → Monotone f → ¬ IsConst f → ¬ IsDictator f →
      psi ρ * BhatIII c (E f) < E (fun x => GMid c.LG c.UG c.VG ((1 + T ρ f x) / 2)))
    (fun bx hbx ρ hρ => predS4Fast_sound hcp hs4 hρ hbx)
    loNum loDen hiNum hiDen t ht
  intro ρ hρ
  exact hall ρ (le_trans hlo hρ.2.2.1) (le_trans hρ.2.2.2.1 hhi)

/-- Prove `BaseCaseIII.{u} c` from a `SplitTree1D` certificate for `predS4Fast cp`. -/
theorem baseCaseIII_of_tree {cp : CP} {c : CellIII}
    (hs : CellSaneIII c) (hcp : CPSound cp c) (hs4 : S4MonoSound cp.s4Mono c)
    {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    (hlo : (loNum : ℝ) / (loDen : ℝ) ≤ c.rhoLo)
    (hhi : c.rhoHi ≤ (hiNum : ℝ) / (hiDen : ℝ))
    (t : SplitTree1D)
    (ht : verifySplitTree1DFast (predS4Fast cp) loNum loDen hiNum hiDen t = true) :
    BaseCaseIII.{u} c :=
  baseCase_of_reducedIII hs (baseReducedIII_of_tree hcp hs4 hlo hhi t ht)

private lemma s4Mono_ok_of_tree {cp : CP}
    {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat} {t : SplitTree1D}
    (ht : verifySplitTree1DFast (predS4Fast cp) loNum loDen hiNum hiDen t = true) :
    ∀ p ∈ cp.s4Mono, p.2.ok = true := by
  induction t generalizing loNum loDen hiNum hiDen with
  | leaf =>
    unfold verifySplitTree1DFast at ht
    dsimp only at ht
    set bx := bOfInterval loNum loDen hiNum hiDen
    cases hok : bx.ok
    · simp [hok] at ht
    · simp only [hok] at ht
      unfold predS4Fast at ht
      dsimp only at ht
      rw [List.all_eq_true] at ht
      intro p hp
      exact (bMul_ok (bSub_ok (bIsPos_ok (ht p hp))).2).2
  | split mn md l r ihl _ =>
    unfold verifySplitTree1DFast at ht
    cases hmd : Nat.beq md 0
    · simp only [hmd] at ht
      exact ihl (Bool.and_eq_true _ _ |>.mp ht).1
    · simp [hmd] at ht

private lemma s48_ne_zero : (S48 : ℝ) ≠ 0 := by norm_num [S48]

private lemma PhatIII_eq_evalPolyL {cell : CellParams} {r0 r1 d0 d1 : ℝ}
    (_hlen : cell.coefs.length = 14) (m : ℝ) :
    evalPolyL (1 :: List.ofFn fun j : Fin 14 => (toCellIII cell r0 r1 d0 d1).coefs j) m =
      PhatIII (toCellIII cell r0 r1 d0 d1) m := by
  simp only [evalPolyL, evalPolyL_eq_sum, List.length_ofFn]
  have hsum : ∑ k ∈ Finset.range 14,
      (List.ofFn fun j : Fin 14 => (toCellIII cell r0 r1 d0 d1).coefs j).getD k 0 * m ^ k =
      ∑ j : Fin 14, (toCellIII cell r0 r1 d0 d1).coefs j * m ^ j.val := by
    symm
    refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
      (fun a _ b _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some]
  rw [hsum, Finset.mul_sum, PhatIII]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']
  ring

private lemma s4MonoSound_mkCP {cell : CellParams} {r0 r1 d0 d1 : ℝ}
    (hlen : cell.coefs.length = 14)
    (hs4Ok : ∀ p ∈ (mkCP cell).s4Mono, p.2.ok = true) :
    S4MonoSound (mkCP cell).s4Mono (toCellIII cell r0 r1 d0 d1) := by
  intro v0 mn md hmem
  let mB := bOfRat mn md
  let bhat := bMul (bSub b1 (bSq mB)) (hornerB (b1 :: cell.coefs) mB)
  have hmemMap : (v0, bhat) ∈ (mkCP cell).s4Mono :=
    List.mem_map.mpr ⟨(v0, mn, md), hmem, rfl⟩
  refine ⟨bhat, hmemMap, ?_⟩
  have hok := hs4Ok (v0, bhat) hmemMap
  have hmul := bMul_ok (a := bSub b1 (bSq mB)) (b := hornerB (b1 :: cell.coefs) mB) hok
  have hsub := bSub_ok (a := b1) (b := bSq mB) hmul.1
  have hsq := bSq_ok (a := mB) hsub.2
  have hm := bOfRat_sound mn md hsq
  have hhornerOk : (hornerBList (b1 :: cell.coefs) mB).ok = true := hmul.2
  have hcoefsOk : ∀ b ∈ cell.coefs, b.ok = true :=
    fun b hb => hornerBList_ok hhornerOk b (List.mem_cons_of_mem b1 hb)
  have hlist : List.Forall₂ Ball48.contains (b1 :: cell.coefs)
      (1 :: List.ofFn fun j : Fin 14 => (toCellIII cell r0 r1 d0 d1).coefs j) := by
    refine List.Forall₂.cons b1_contains ?_
    refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i h1 h2 => ?_⟩
    have hi14 : i < 14 := by simpa [hlen] using h1
    have hget : cell.coefs.getD i b0 = cell.coefs[i]'(by rw [hlen]; exact hi14) := by
      simp [List.getD_eq_getElem?_getD, hlen, hi14]
    simp only [List.get_eq_getElem, List.getElem_ofFn, toCellIII]
    rw [hget, Ball48.contains_iff_abs]
    refine ⟨hcoefsOk _ (List.getElem_mem _), ?_⟩
    have hzero : cell.coefs[i].centerVal * (S48 : ℝ) -
        ((cell.coefs[i].mid : ℝ) - (O48 : ℝ)) = 0 := by
      unfold Ball48.centerVal
      rw [div_mul_cancel₀ _ s48_ne_zero]
      ring
    rw [hzero, abs_zero]
    exact Nat.cast_nonneg _
  have hphat : (hornerB (b1 :: cell.coefs) mB).contains
      (PhatIII (toCellIII cell r0 r1 d0 d1) ((mn : ℝ) / (md : ℝ))) := by
    rw [← PhatIII_eq_evalPolyL hlen ((mn : ℝ) / (md : ℝ))]
    exact hornerBList_sound hlist hm.2 hhornerOk
  have hmSq : (bSq mB).contains (((mn : ℝ) / (md : ℝ)) ^ 2) := by
    rw [sq]
    exact bSq_sound hm.2 hsub.2
  have h1mSq : (bSub b1 (bSq mB)).contains (1 - ((mn : ℝ) / (md : ℝ)) ^ 2) :=
    bSub_sound b1_contains hmSq hmul.1
  unfold BhatIII
  exact bMul_sound h1mSq hphat hok

/-- Convenience wrapper for `cp = mkCP cell` proving `BaseCaseIII.{u}` from `treeS4`. -/
theorem baseCaseIII_of_mkCP_tree {cell : CellParams} {r0 r1 d0 d1 : ℝ}
    (hs : CellSaneIII (toCellIII cell r0 r1 d0 d1))
    (hcp : CPSound (mkCP cell) (toCellIII cell r0 r1 d0 d1))
    (hlen : cell.coefs.length = 14)
    {loNum : Int} {loDen : Nat} {hiNum : Int} {hiDen : Nat}
    (hlo : (loNum : ℝ) / (loDen : ℝ) ≤ (toCellIII cell r0 r1 d0 d1).rhoLo)
    (hhi : (toCellIII cell r0 r1 d0 d1).rhoHi ≤ (hiNum : ℝ) / (hiDen : ℝ))
    (t : SplitTree1D)
    (ht : verifySplitTree1DFast (predS4Fast (mkCP cell)) loNum loDen hiNum hiDen t = true) :
    BaseCaseIII.{u} (toCellIII cell r0 r1 d0 d1) :=
  baseCaseIII_of_tree hs hcp (s4MonoSound_mkCP hlen (s4Mono_ok_of_tree ht)) hlo hhi t ht

end MflConj39RegimeIIIS4
