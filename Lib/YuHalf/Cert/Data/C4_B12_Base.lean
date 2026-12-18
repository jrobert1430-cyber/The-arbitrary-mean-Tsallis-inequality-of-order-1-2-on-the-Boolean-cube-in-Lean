import Lib.YuHalf.Cert.Check4Eval

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval

def bandC4_B12 : BandSpec :=
  { name := "B12"
    dLo  := ⟨460, 10000⟩
    dHi  := ⟨485, 10000⟩
    al   := ⟨68, 100⟩
    mu   := ⟨9682, 10000⟩
    lam  := ⟨985, 1000⟩ }

abbrev fn4_B12_s0_0 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s0_1 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s0_2 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s0_3 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s0_4 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s1_0 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s1_1 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s1_2 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s1_3 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s2_0 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B12_s2_1 := checkC4Leaf (sArb bandC4_B12.dLo.toB) (sArb bandC4_B12.dHi.toB)
  bandC4_B12.al.toB bandC4_B12.mu.toB bandC4_B12.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall

end YuHalf.Cert.Data
