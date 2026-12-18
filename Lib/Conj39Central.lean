/-
  A pointwise reformulation of the remaining inequality for positive correlation.
  The sign, ordering and bias restrictions are all conclusions of this reduction.
-/
import Lib.Conj39ExtremeBias

namespace Conj39Central

open MflConj39 MflConj39Bridge QStab

/-- Half the dictator advantage in the signed convention. -/
noncomputable def gap {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (E (fun x => Spec.D (T r f x)) - Spec.D r) - (Spec.D (E f) - Real.sqrt 2)

/-- After compression it suffices to rule out equality and failure on this class. -/
def CentralStrict (n : ℕ) (r : ℝ) : Prop :=
  ∀ f : (Fin n → Bool) → ℝ, IsBoolean f → Monotone f →
    0 ≤ E f → E f < 9/10 → ¬ IsDictator f → 0 < gap r f

lemma exists_bool {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) :
    ∃ g : (Fin n → Bool) → Bool, boolToSigned g = f := by
  classical
  refine ⟨fun x => decide (f x = 1), ?_⟩
  funext x
  rcases hf x with hx | hx <;> norm_num [boolToSigned, sgn, hx]

lemma bridge {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (g : (Fin n → Bool) → Bool) :
    bFun (1/2) - bFun ((1-|r|)/2) - tsallisHalfMI r g = 2 * gap r (boolToSigned g) := by
  have h := conj39_gap_eq_D (show |r| ≤ 1 by rw [abs_of_pos hr]; exact hr1.le) g
  unfold gap
  rw [abs_of_pos hr] at h ⊢
  exact h

lemma gap_dictator {n : ℕ} {r : ℝ} {f : (Fin n → Bool) → ℝ} (hd : IsDictator f) :
    gap r f = 0 := by
  have hbal := hd.isBoolean_and_balanced.2
  have heq (x : Fin n → Bool) : Spec.D (T r f x) = Spec.D r := by
    obtain ⟨i, hi | hi⟩ := hd
    · rw [show f = fun y => sgn (y i) from funext hi, T_sgn]
      rcases sgn_eq_or (x i) with hx | hx <;> simp [hx, D_neg]
    · have h : f = fun y => (-1 : ℝ) * sgn (y i) := by
        funext y; rw [hi y]; ring
      rw [h, T_smul, T_sgn]
      rcases sgn_eq_or (x i) with hx | hx <;> simp [hx, D_neg]
  unfold gap
  simp only [heq, E_const, hbal, D_zero, sub_self]

lemma gap_neg {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) :
    gap r (fun x => (-1:ℝ) * f x) = gap r f := by
  unfold gap
  simp only [T_smul, E_smul]
  simp only [neg_one_mul, D_neg]

lemma gap_high {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f) (hm : 9/10 ≤ E f) :
    0 < gap r f := by
  obtain ⟨g, rfl⟩ := exists_bool hf
  have h := Conj39ExtremeBias.strict_extreme g (ρ := r) (by rwa [abs_of_pos hr])
    (by rwa [abs_of_pos hr]) (by
      rw [boolExpect_boolToReal_eq]
      exact (min_le_right _ _).trans (by linarith))
  linarith only [h, bridge hr hr1 g]

-- Reflection rigidity from Lib.Conj39MidRhoBase.
private lemma isDictator_of_reflectMask {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → Bool) → ℝ} {m : ι → Bool}
    (hm : ∀ x, g x = f (QStab.reflectMask m x))
    (hd : QStab.IsDictator g) : QStab.IsDictator f := by
  have hfx : ∀ x, f x = g (QStab.reflectMask m x) := fun x => by
    have := hm (QStab.reflectMask m x)
    rw [QStab.reflectMask_reflectMask] at this
    exact this.symm
  have hsgn_xor : ∀ a b : Bool, QStab.sgn (xor a b) = if b then -QStab.sgn a else QStab.sgn a := by
    intro a b; cases a <;> cases b <;> simp [QStab.sgn]
  rcases hd with ⟨i, hi | hi⟩
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
  · refine ⟨i, ?_⟩
    cases hmi : m i
    · exact Or.inr fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp
    · exact Or.inl fun x => by rw [hfx x, hi, QStab.reflectMask, hsgn_xor, hmi]; simp

lemma strict_nonnegative {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hc : CentralStrict n r) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (hm : 0 ≤ E f) (hnd : ¬ IsDictator f) : 0 < gap r f := by
  rcases lt_or_ge (E f) (9/10) with hl | hh
  · obtain ⟨g,hb,hmono,he,hcomp,heq⟩ := compression_main hf hr.le hr1.le
    by_cases hd : IsDictator g
    · have hs := lt_of_le_of_ne hcomp (by
        intro h
        obtain ⟨m,hm'⟩ := heq hr hr1 h
        exact hnd (isDictator_of_reflectMask hm' hd))
      have hg := gap_dictator (r := r) hd
      unfold gap at hg ⊢
      rw [he] at hg
      linarith only [hs, hg]
    · have hg := hc g hb hmono (by rwa [he]) (by rwa [he]) hd
      unfold gap at hg ⊢
      rw [he] at hg
      linarith only [hcomp, hg]
  · exact gap_high hr hr1 hf hh

theorem strict_of_central {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hc : CentralStrict n r) {f : (Fin n → Bool) → ℝ} (hf : IsBoolean f)
    (hnd : ¬ IsDictator f) : 0 < gap r f := by
  rcases le_total 0 (E f) with hm | hm
  · exact strict_nonnegative hr hr1 hc hf hm hnd
  · rw [← gap_neg r f]
    apply strict_nonnegative hr hr1 hc
    · intro x
      rcases hf x with h | h <;> norm_num [h]
    · rw [E_smul]; linarith
    · rintro ⟨i, hi | hi⟩
      · exact hnd ⟨i, Or.inr fun x => by linarith only [hi x]⟩
      · exact hnd ⟨i, Or.inl fun x => by linarith only [hi x]⟩

/-- Equivalent at every positive interior correlation, with full equality characterization. -/
theorem conj39At_iff_central {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Conj39At n r ↔ CentralStrict n r := by
  constructor
  · intro H f hf _ _ _ hd
    obtain ⟨g,rfl⟩ := exists_bool hf
    have hne := (H.2 (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr]) hn g).not.mpr
      (mt (isDictator_iff_qstab g).mp hd)
    linarith only [lt_of_le_of_ne (H.1 g) hne, bridge hr hr1 g]
  intro h
  have hmain (g : (Fin n → Bool) → Bool) :
      tsallisHalfMI r g ≤ bFun (1/2) - bFun ((1-|r|)/2) ∧
      (tsallisHalfMI r g = bFun (1/2) - bFun ((1-|r|)/2) ↔
        isDictator g ∨ isAntiDictator g) := by
    rw [isDictator_iff_qstab]
    have hb := bridge hr hr1 g
    by_cases hd : IsDictator (boolToSigned g)
    · rw [gap_dictator hd] at hb
      exact ⟨by linarith, iff_of_true (by linarith) hd⟩
    · have hpos := strict_of_central hr hr1 h (isBoolean_boolToSigned g) hd
      exact ⟨by linarith, iff_of_false (by linarith) hd⟩
  exact ⟨fun g => (hmain g).1, fun _ _ _ g => (hmain g).2⟩

/-- Apply this equivalence to the result of any audited correlation reduction.
    No hypothesis about which bands are finished enters this theorem. -/
theorem open_iff_central {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, a < r → r < b → Conj39At n r) ↔
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, a < r → r < b → CentralStrict n r) := by
  constructor
  · intro H n hn r hr hl
    exact (conj39At_iff_central hn (ha.trans_lt hr) (hl.trans_le hb)).mp (H n hn r hr hl)
  · intro H n hn r hr hl
    exact (conj39At_iff_central hn (ha.trans_lt hr) (hl.trans_le hb)).mpr (H n hn r hr hl)

end Conj39Central
