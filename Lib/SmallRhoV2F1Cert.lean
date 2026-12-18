/-
  Pure-`Init` Lean 4.36.0 `decide +kernel` certificates for `f1(t) = (7/5)*t^(3/4) - (2/5)*t^2`
  Bellman Subcase A on `[0, 1]^2`, split at `u = 3/4`:
    - `cert_f1_subcase_a_mvt`: `G1(u, b) > 0` on `[0, 3/4] x [0, 1]` (219 leaves)
    - `cert_f1_subcase_a_jensen`: `J1(u, b) > 0` on `[3/4, 1] x [0, 1]` (99 leaves)

  Zero Mathlib imports, zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import Lib.Conj39SmallRhoV2Cert

open MflKernelCert MflConj39SmallRhoV2Cert

namespace MflSmallRhoV2F1Cert

def evalGF1a (u b : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  let half := Ball48.ofRat 1 2
  let u2 := Ball48.sq u
  let u3 := Ball48.mul u2 u
  let u4 := Ball48.sq u2
  let u8 := Ball48.sq u4
  let b2 := Ball48.sq b
  let b4 := Ball48.sq b2
  let b5 := Ball48.mul b4 b
  let A := Ball48.mul (Ball48.add one u4) half
  let A14 := Ball48.sqrt (Ball48.sqrt A)
  let A34 := Ball48.mul (Ball48.sq A14) A14
  let fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                       (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
  let favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
  let rhs := Ball48.sq (Ball48.mul (Ball48.mul half (Ball48.sub one u4)) b)
  Ball48.sub (Ball48.sub (Ball48.sq fA) (Ball48.sq favg)) rhs

def predF1aMvt (u b : Ball48) : Bool :=
  let valC := evalGF1a (ballCenter u) (ballCenter b)
  if !valC.isPos then false
  else
    let du := ballNonnegRad u.rad
    let db := ballNonnegRad b.rad
    let one := Ball48.ofInt 1
    let half := Ball48.ofRat 1 2
    let u2 := Ball48.sq u
    let u3 := Ball48.mul u2 u
    let u4 := Ball48.sq u2
    let u7 := Ball48.mul u4 u3
    let u8 := Ball48.sq u4
    let b2 := Ball48.sq b
    let b4 := Ball48.sq b2
    let b5 := Ball48.mul b4 b
    let A := Ball48.mul (Ball48.add one u4) half
    let A14 := Ball48.sqrt (Ball48.sqrt A)
    let A34 := Ball48.mul (Ball48.sq A14) A14
    let fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
    let favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                           (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
    let am14 := ballOfInterval 1 1 119 100
    let dfADu := Ball48.mul u3
      (Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) am14)
                  (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) A))
    let dfavgDu := Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) u2)
                              (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) u7)
    let drhsDu := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt (-2)) (Ball48.sub one u4)) u3) b2
    let dGDu := Ball48.sub
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2) fA) dfADu)
                  (Ball48.mul (Ball48.mul (Ball48.ofInt 2) favg) dfavgDu))
      drhsDu
    let dfADb := Ball48.mul (Ball48.mul (Ball48.ofInt (-2)) b4) (Ball48.sq A)
    let dfavgDb := Ball48.mul (Ball48.mul (Ball48.ofInt (-1)) b4) (Ball48.add one u8)
    let drhsDb := Ball48.mul (Ball48.mul half (Ball48.sq (Ball48.sub one u4))) b
    let dGDb := Ball48.sub
      (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.ofInt 2) fA) dfADb)
                  (Ball48.mul (Ball48.mul (Ball48.ofInt 2) favg) dfavgDb))
      drhsDb
    let err := Ball48.add (Ball48.mul (ballAbs dGDu) du) (Ball48.mul (ballAbs dGDb) db)
    (Ball48.sub valC err).isPos

def evalJF1a (u b : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  let half := Ball48.ofRat 1 2
  let u2 := Ball48.sq u
  let u3 := Ball48.mul u2 u
  let u4 := Ball48.sq u2
  let u8 := Ball48.sq u4
  let b2 := Ball48.sq b
  let b4 := Ball48.sq b2
  let b5 := Ball48.mul b4 b
  let A := Ball48.mul (Ball48.add one u4) half
  let A14 := Ball48.sqrt (Ball48.sqrt A)
  let A34 := Ball48.mul (Ball48.sq A14) A14
  let A54 := Ball48.mul A A14
  let fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                       (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
  let favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
  let sSc := Ball48.add fA favg
  let nf1ppA54 := Ball48.add (Ball48.ofRat 21 80) (Ball48.mul (Ball48.mul (Ball48.ofRat 4 5) b5) A54)
  Ball48.sub (Ball48.mul nf1ppA54 sSc) (Ball48.mul (Ball48.mul (Ball48.ofInt 2) A54) b2)

def predF1aJensen (u b : Ball48) : Bool :=
  let valC := evalJF1a (ballCenter u) (ballCenter b)
  if !valC.isPos then false
  else
    let du := ballNonnegRad u.rad
    let db := ballNonnegRad b.rad
    let one := Ball48.ofInt 1
    let half := Ball48.ofRat 1 2
    let u2 := Ball48.sq u
    let u3 := Ball48.mul u2 u
    let u4 := Ball48.sq u2
    let u7 := Ball48.mul u4 u3
    let u8 := Ball48.sq u4
    let b2 := Ball48.sq b
    let b4 := Ball48.sq b2
    let b5 := Ball48.mul b4 b
    let A := Ball48.mul (Ball48.add one u4) half
    let A14 := Ball48.sqrt (Ball48.sqrt A)
    let A34 := Ball48.mul (Ball48.sq A14) A14
    let A54 := Ball48.mul A A14
    let am14 := ballOfInterval 1 1 119 100
    let fA := Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) A34)
                         (Ball48.mul (Ball48.mul (Ball48.ofRat 2 5) b5) (Ball48.sq A))
    let favg := Ball48.sub (Ball48.mul (Ball48.ofRat 7 10) (Ball48.add one u3))
                           (Ball48.mul (Ball48.mul (Ball48.ofRat 1 5) b5) (Ball48.add one u8))
    let sSc := Ball48.add fA favg
    let nf1ppA54 := Ball48.add (Ball48.ofRat 21 80) (Ball48.mul (Ball48.mul (Ball48.ofRat 4 5) b5) A54)
    let dnfDu := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) u3) b5) A14
    let dfADu := Ball48.mul u3
      (Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) am14)
                  (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) A))
    let dfavgDu := Ball48.sub (Ball48.mul (Ball48.ofRat 21 10) u2)
                              (Ball48.mul (Ball48.mul (Ball48.ofRat 8 5) b5) u7)
    let dJDu := Ball48.sub
      (Ball48.add (Ball48.mul dnfDu sSc) (Ball48.mul nf1ppA54 (Ball48.add dfADu dfavgDu)))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 5) u3) A14) b2)
    let dnfDb := Ball48.mul (Ball48.mul (Ball48.ofInt 4) b4) A54
    let dfADb := Ball48.mul (Ball48.mul (Ball48.ofInt (-2)) b4) (Ball48.sq A)
    let dfavgDb := Ball48.mul (Ball48.mul (Ball48.ofInt (-1)) b4) (Ball48.add one u8)
    let dJDb := Ball48.sub
      (Ball48.add (Ball48.mul dnfDb sSc) (Ball48.mul nf1ppA54 (Ball48.add dfADb dfavgDb)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) A54) b)
    let err := Ball48.add (Ball48.mul (ballAbs dJDu) du) (Ball48.mul (ballAbs dJDb) db)
    (Ball48.sub valC err).isPos

def treeF1aMvt : SplitTree2D :=
  (SplitTree2D.splitY 1 2 (SplitTree2D.splitX 3 8 (SplitTree2D.splitY 1 4 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 1 4 (SplitTree2D.splitX 9 16 SplitTree2D.leaf (SplitTree2D.splitY 1 8 (SplitTree2D.splitX 21 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 21 32 SplitTree2D.leaf (SplitTree2D.splitY 3 16 SplitTree2D.leaf (SplitTree2D.splitX 45 64 SplitTree2D.leaf SplitTree2D.leaf))))) (SplitTree2D.splitX 9 16 (SplitTree2D.splitY 3 8 SplitTree2D.leaf (SplitTree2D.splitX 15 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 3 8 (SplitTree2D.splitX 21 32 SplitTree2D.leaf (SplitTree2D.splitY 5 16 (SplitTree2D.splitX 45 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 45 64 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 21 32 SplitTree2D.leaf (SplitTree2D.splitY 7 16 (SplitTree2D.splitX 45 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 45 64 SplitTree2D.leaf SplitTree2D.leaf))))))) (SplitTree2D.splitX 3 8 (SplitTree2D.splitY 3 4 (SplitTree2D.splitX 3 16 SplitTree2D.leaf (SplitTree2D.splitY 5 8 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 3 16 (SplitTree2D.splitY 7 8 SplitTree2D.leaf (SplitTree2D.splitX 3 32 SplitTree2D.leaf (SplitTree2D.splitY 15 16 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 7 8 (SplitTree2D.splitX 9 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 9 32 (SplitTree2D.splitY 15 16 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 15 16 SplitTree2D.leaf (SplitTree2D.splitX 21 64 SplitTree2D.leaf SplitTree2D.leaf)))))) (SplitTree2D.splitY 3 4 (SplitTree2D.splitX 9 16 (SplitTree2D.splitY 5 8 (SplitTree2D.splitX 15 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 15 32 SplitTree2D.leaf (SplitTree2D.splitY 11 16 SplitTree2D.leaf (SplitTree2D.splitX 33 64 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitY 5 8 (SplitTree2D.splitX 21 32 (SplitTree2D.splitY 9 16 SplitTree2D.leaf (SplitTree2D.splitX 39 64 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 9 16 (SplitTree2D.splitX 45 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 45 64 SplitTree2D.leaf (SplitTree2D.splitY 19 32 SplitTree2D.leaf (SplitTree2D.splitX 93 128 SplitTree2D.leaf SplitTree2D.leaf))))) (SplitTree2D.splitX 21 32 (SplitTree2D.splitY 11 16 (SplitTree2D.splitX 39 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 39 64 SplitTree2D.leaf (SplitTree2D.splitY 23 32 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 11 16 (SplitTree2D.splitX 45 64 (SplitTree2D.splitY 21 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 21 32 (SplitTree2D.splitX 93 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 93 128 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 45 64 (SplitTree2D.splitY 23 32 (SplitTree2D.splitX 87 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 87 128 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 23 32 (SplitTree2D.splitX 93 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 93 128 SplitTree2D.leaf SplitTree2D.leaf))))))) (SplitTree2D.splitX 9 16 (SplitTree2D.splitY 7 8 (SplitTree2D.splitX 15 32 (SplitTree2D.splitY 13 16 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 13 16 (SplitTree2D.splitX 33 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 33 64 SplitTree2D.leaf (SplitTree2D.splitY 27 32 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitX 15 32 (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 27 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 27 64 SplitTree2D.leaf (SplitTree2D.splitY 31 32 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 33 64 (SplitTree2D.splitY 29 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 29 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 33 64 (SplitTree2D.splitY 31 32 SplitTree2D.leaf (SplitTree2D.splitX 63 128 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 69 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 69 128 SplitTree2D.leaf SplitTree2D.leaf)))))) (SplitTree2D.splitY 7 8 (SplitTree2D.splitX 21 32 (SplitTree2D.splitY 13 16 (SplitTree2D.splitX 39 64 (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 25 32 SplitTree2D.leaf (SplitTree2D.splitX 81 128 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 39 64 (SplitTree2D.splitY 27 32 SplitTree2D.leaf (SplitTree2D.splitX 75 128 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 27 32 (SplitTree2D.splitX 81 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 81 128 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitY 13 16 (SplitTree2D.splitX 45 64 (SplitTree2D.splitY 25 32 (SplitTree2D.splitX 87 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 87 128 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 25 32 (SplitTree2D.splitX 93 128 SplitTree2D.leaf (SplitTree2D.splitY 49 64 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 93 128 (SplitTree2D.splitY 51 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 51 64 SplitTree2D.leaf (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf))))) (SplitTree2D.splitX 45 64 (SplitTree2D.splitY 27 32 (SplitTree2D.splitX 87 128 SplitTree2D.leaf (SplitTree2D.splitY 53 64 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 87 128 SplitTree2D.leaf (SplitTree2D.splitY 55 64 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 27 32 (SplitTree2D.splitX 93 128 (SplitTree2D.splitY 53 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 53 64 (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 93 128 (SplitTree2D.splitY 55 64 (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 55 64 (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf))))))) (SplitTree2D.splitX 21 32 (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 39 64 (SplitTree2D.splitY 29 32 (SplitTree2D.splitX 75 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 75 128 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 29 32 (SplitTree2D.splitX 81 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 81 128 SplitTree2D.leaf (SplitTree2D.splitY 59 64 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitX 39 64 (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 75 128 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 75 128 (SplitTree2D.splitY 63 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 63 64 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 81 128 (SplitTree2D.splitY 61 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 61 64 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 81 128 (SplitTree2D.splitY 63 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 63 64 SplitTree2D.leaf (SplitTree2D.splitX 165 256 SplitTree2D.leaf SplitTree2D.leaf)))))) (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 45 64 (SplitTree2D.splitY 29 32 (SplitTree2D.splitX 87 128 (SplitTree2D.splitY 57 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 57 64 SplitTree2D.leaf (SplitTree2D.splitX 177 256 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 87 128 (SplitTree2D.splitY 59 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 59 64 (SplitTree2D.splitX 177 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 177 256 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitY 29 32 (SplitTree2D.splitX 93 128 (SplitTree2D.splitY 57 64 (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 57 64 (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 93 128 (SplitTree2D.splitY 59 64 (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 59 64 (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf))))) (SplitTree2D.splitX 45 64 (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 87 128 (SplitTree2D.splitY 61 64 SplitTree2D.leaf (SplitTree2D.splitX 171 256 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 61 64 (SplitTree2D.splitX 177 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 177 256 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 87 128 (SplitTree2D.splitY 63 64 (SplitTree2D.splitX 171 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 171 256 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 63 64 (SplitTree2D.splitX 177 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 177 256 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 93 128 (SplitTree2D.splitY 61 64 (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 61 64 (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 93 128 (SplitTree2D.splitY 63 64 (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 183 256 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 63 64 (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 189 256 SplitTree2D.leaf SplitTree2D.leaf))))))))))))

def treeF1aJensen : SplitTree2D :=
  (SplitTree2D.splitY 1 2 (SplitTree2D.splitY 1 4 SplitTree2D.leaf (SplitTree2D.splitX 7 8 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 3 4 (SplitTree2D.splitX 7 8 (SplitTree2D.splitY 5 8 SplitTree2D.leaf (SplitTree2D.splitX 13 16 (SplitTree2D.splitY 11 16 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 11 16 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 5 8 (SplitTree2D.splitX 15 16 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 15 16 (SplitTree2D.splitY 11 16 SplitTree2D.leaf (SplitTree2D.splitX 29 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 11 16 SplitTree2D.leaf (SplitTree2D.splitX 31 32 SplitTree2D.leaf SplitTree2D.leaf))))) (SplitTree2D.splitX 7 8 (SplitTree2D.splitY 7 8 (SplitTree2D.splitX 13 16 (SplitTree2D.splitY 13 16 (SplitTree2D.splitX 25 32 (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 25 32 (SplitTree2D.splitY 27 32 SplitTree2D.leaf (SplitTree2D.splitX 49 64 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 27 32 SplitTree2D.leaf (SplitTree2D.splitX 51 64 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitY 13 16 (SplitTree2D.splitX 27 32 (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 27 32 (SplitTree2D.splitY 27 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 27 32 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitX 13 16 (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 25 32 (SplitTree2D.splitY 29 32 (SplitTree2D.splitX 49 64 (SplitTree2D.splitY 57 64 SplitTree2D.leaf SplitTree2D.leaf) SplitTree2D.leaf) (SplitTree2D.splitX 49 64 (SplitTree2D.splitY 59 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 59 64 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 29 32 (SplitTree2D.splitX 51 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 51 64 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitX 25 32 (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 49 64 (SplitTree2D.splitY 61 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 61 64 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 49 64 (SplitTree2D.splitY 63 64 SplitTree2D.leaf SplitTree2D.leaf) SplitTree2D.leaf)) (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 51 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 51 64 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 27 32 (SplitTree2D.splitY 29 32 (SplitTree2D.splitX 53 64 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitX 53 64 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitY 29 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 27 32 (SplitTree2D.splitY 31 32 (SplitTree2D.splitX 53 64 SplitTree2D.leaf SplitTree2D.leaf) SplitTree2D.leaf) (SplitTree2D.splitY 31 32 SplitTree2D.leaf SplitTree2D.leaf))))) (SplitTree2D.splitY 7 8 (SplitTree2D.splitX 15 16 (SplitTree2D.splitY 13 16 (SplitTree2D.splitX 29 32 (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 29 32 (SplitTree2D.splitY 27 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 27 32 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 13 16 (SplitTree2D.splitX 31 32 (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 25 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 31 32 (SplitTree2D.splitY 27 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 27 32 SplitTree2D.leaf SplitTree2D.leaf)))) (SplitTree2D.splitX 15 16 (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 29 32 (SplitTree2D.splitY 29 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 29 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 29 32 (SplitTree2D.splitY 31 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 31 32 SplitTree2D.leaf SplitTree2D.leaf))) (SplitTree2D.splitY 15 16 (SplitTree2D.splitX 31 32 (SplitTree2D.splitY 29 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 29 32 SplitTree2D.leaf SplitTree2D.leaf)) (SplitTree2D.splitX 31 32 (SplitTree2D.splitY 31 32 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 31 32 SplitTree2D.leaf SplitTree2D.leaf))))))))

theorem cert_f1_subcase_a_mvt :
    verifySplitTree2D predF1aMvt 0 1 3 4 0 1 1 1 treeF1aMvt = true := by
  decide +kernel

theorem cert_f1_subcase_a_jensen :
    verifySplitTree2D predF1aJensen 3 4 1 1 0 1 1 1 treeF1aJensen = true := by
  decide +kernel

end MflSmallRhoV2F1Cert
