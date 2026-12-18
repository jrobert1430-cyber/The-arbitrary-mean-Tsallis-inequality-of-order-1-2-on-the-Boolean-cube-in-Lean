import Lib.Conj39KyEnergy

/- Splitting lemmas for the pointwise inequality. Every leaf must pass a
   separate, sound box test. The checker propagates the parent endpoints
   so that the subtrees cannot silently omit a slab or a boundary. -/
namespace Conj39WitnessCover

open Conj39KyChord Conj39KyEnergy

def Point (b c α η m x : ℝ) : Prop :=
  |x| < 1 → x ≠ m → ∃ t, Chain (min x m) (max x m) t ∧
    α * dev m x + η * dev m x ^ 2 ≤ 2*b*|x-m| * t + c*(x-m)^2

def OnBox (P : ℝ → ℝ → Prop) (l h a d : ℚ) : Prop :=
  ∀ m x : ℝ, (l : ℝ) ≤ m → m ≤ (h : ℝ) → (a : ℝ) ≤ x → x ≤ (d : ℝ) → P m x

variable {P : ℝ → ℝ → Prop} {l h a d k : ℚ}

theorem joinM (left : OnBox P l k a d) (right : OnBox P k h a d) : OnBox P l h a d := by
  intro m x ml mh xa xd
  rcases le_total m (k : ℝ) with hmk|hkm
  · exact left m x ml hmk xa xd
  · exact right m x hkm mh xa xd

theorem joinX (left : OnBox P l h a k) (right : OnBox P l h k d) : OnBox P l h a d := by
  intro m x ml mh xa xd
  rcases le_total x (k : ℝ) with hxk|hkx
  · exact left m x ml mh xa hxk
  · exact right m x ml mh hkx xd

theorem witness {b c α η : ℝ} (proof : OnBox (Point b c α η) l h (-1) 1)
    (m : ℝ) (ml : (l : ℝ) ≤ m) (mh : m ≤ (h : ℝ)) : Witness m b c α η := by
  intro x hx hne
  obtain ⟨xa,xd⟩ := abs_lt.mp hx
  exact proof m x ml mh (by simpa using xa.le) (by simpa using xd.le) hx hne

inductive Tree (C : Type) where
  | leaf (payload : C)
  | splitM (mid : ℚ) (left right : Tree C)
  | splitX (mid : ℚ) (left right : Tree C)

variable {C : Type}
abbrev Test (C : Type) := ℚ → ℚ → ℚ → ℚ → C → Bool

def check (test : Test C) : Tree C → ℚ → ℚ → ℚ → ℚ → Bool
  | .leaf c, l, h, a, d => test l h a d c
  | .splitM k u v, l, h, a, d => check test u l k a d && check test v k h a d
  | .splitX k u v, l, h, a, d => check test u l h a k && check test v l h k d

def Sound (test : Test C) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ l h a d c, test l h a d c = true → OnBox P l h a d

theorem of_check {test : Test C} (hs : Sound test P) {t : Tree C}
    (hc : check test t l h a d = true) : OnBox P l h a d := by
  induction t generalizing l h a d with
  | leaf c => exact hs l h a d c hc
  | splitM k u v hu hv =>
    rw [check, Bool.and_eq_true] at hc
    exact joinM (hu hc.1) (hv hc.2)
  | splitX k u v hu hv =>
    rw [check, Bool.and_eq_true] at hc
    exact joinX (hu hc.1) (hv hc.2)

end Conj39WitnessCover
#print axioms Conj39WitnessCover.of_check
#print axioms Conj39WitnessCover.witness
