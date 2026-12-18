import Lib.YuHalf.Cert.Check4Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval

def bandC4_B1a : BandSpec :=
  { name := "B1a"
    dLo  := ⟨3, 10000⟩
    dHi  := ⟨6, 10000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8199, 10000⟩
    lam  := ⟨835, 1000⟩ }

abbrev fn4_B1a_s0_0 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s0_1 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s0_2 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s0_3 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s0_4 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s1_0 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s1_1 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s1_2 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s1_3 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s2_0 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B1a_s2_1 := checkC4Leaf (sArb bandC4_B1a.dLo.toB) (sArb bandC4_B1a.dHi.toB)
  bandC4_B1a.al.toB bandC4_B1a.mu.toB bandC4_B1a.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall

end YuHalf.Cert.Data
