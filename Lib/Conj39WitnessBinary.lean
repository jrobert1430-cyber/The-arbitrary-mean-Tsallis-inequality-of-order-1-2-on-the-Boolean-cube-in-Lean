import Lib.Conj39WitnessCert
import Lib.Conj39WitnessCover

namespace Conj39WitnessBinary
open Conj39WitnessCert Conj39WitnessCover

theorem sound (S : ℕ) (b c α η : ℚ)
    (hS : 0 < S) (hb : 0 ≤ (b : ℝ)) (hα : 0 ≤ (α : ℝ)) (hη : 0 ≤ (η : ℝ)) :
    Sound (test S b c α η) (Point b c α η) := by
  intro l h a d payload hp m x hl hh ha hd hx hne
  exact checkRect_sound hS hb hα hη (rc := ⟨l, h, a, d, payload.1, payload.2⟩)
    hp hl hh ha hd hx hne

end Conj39WitnessBinary
#print axioms Conj39WitnessBinary.sound
