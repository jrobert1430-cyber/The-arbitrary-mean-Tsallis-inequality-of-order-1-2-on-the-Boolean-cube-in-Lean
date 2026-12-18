/-
  Pure-`Init` Lean 4.36.0 `decide +kernel` certificate for Conjecture 3.9
  simplified extension slab `1/16 <= |rho| <= 5/64`.

  Zero Mathlib imports, zero `sorry`, zero `native_decide`, zero extra axioms.
  Uses the simplified one-sided signed-cubic Zone 2 predicate (`Conj39CubicLower`):
    1. Zone 1 (`c in (0, 533/10000]`, Borell `q = 1/2` RHC):
       - `cert_zone1_borell_uniform`: uniform 2-pt Borell RHC on `[0, 25/4096]^2` (1 leaf)
       - `cert_zone1_low_c`: uniform closure on `c in (0, 52/1000]` at `r^2 = 25/4096`
       - `cert_zone1_high_c`: uniform closure on `c in [52/1000, 533/10000]`, `r^2 in [0, 25/4096]` (17 leaves)
    2. Zone 2a simplified (`c in [533/10000, 35/100]`, `rho = 5/64`):
       - `cert_zone2a_closure`: cleared-denominator signed-cubic closure (692 leaves)
    3. Zone 2b simplified (`c in [35/100, 29/64]`, `rho = 5/64`):
       - `cert_zone2b_closure`: cleared-denominator signed-cubic closure (84 leaves)
    4. Zone 3 (`c in [29/64, 1/2]`, `C = 12`, `mu_abs <= 3/32`, `rho <= 5/64`):
       - `cert_zone3_bulk`: 2D Bulk closure on `[0, 9/10] x [0, 1]` (8 leaves)
       - `cert_zone3_near_dictator`: Near-Dictator closure (`a in [9/10, 1]`, `C = 12`, `rho = 5/64`)
-/

import Lib.KernelCert

open MflKernelCert

namespace MflConj39SmallRhoExtCert

inductive SplitTree2D where
  | leaf
  | splitX (midNum : Int) (midDen : Nat) (left right : SplitTree2D)
  | splitY (midNum : Int) (midDen : Nat) (left right : SplitTree2D)
  deriving Repr

def ballOfInterval (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) : Ball48 :=
  let bLo := Ball48.ofRat loNum loDen
  let bHi := Ball48.ofRat hiNum hiDen
  if !(Bool.and bLo.ok bHi.ok) || bLo.mid > bHi.mid then
    { mid := 0, rad := 0, ok := false }
  else
    let mid := Nat.div (Nat.add bLo.mid bHi.mid) 2
    let halfSpan := Nat.add (Nat.div (Nat.add (Nat.sub bHi.mid bLo.mid) 1) 2)
                            (Nat.max bLo.rad bHi.rad)
    { mid := mid, rad := halfSpan, ok := true }

def verifySplitTree2D (pred : Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat) : SplitTree2D → Bool
  | SplitTree2D.leaf =>
      let bx := ballOfInterval x0n x0d x1n x1d
      let by_ := ballOfInterval y0n y0d y1n y1d
      if !(Bool.and bx.ok by_.ok) then false else pred bx by_
  | SplitTree2D.splitX mn md l r =>
      if md == 0 then false
      else Bool.and (verifySplitTree2D pred x0n x0d mn md y0n y0d y1n y1d l)
                    (verifySplitTree2D pred mn md x1n x1d y0n y0d y1n y1d r)
  | SplitTree2D.splitY mn md l r =>
      if md == 0 then false
      else Bool.and (verifySplitTree2D pred x0n x0d x1n x1d y0n y0d mn md l)
                    (verifySplitTree2D pred x0n x0d x1n x1d mn md y1n y1d r)

def ballMin (a b : Ball48) : Ball48 :=
  if !(Bool.and a.ok b.ok) then { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.min (Nat.sub a.mid a.rad) (Nat.sub b.mid b.rad)
    let hi := Nat.min (Nat.add a.mid a.rad) (Nat.add b.mid b.rad)
    if lo > hi then { mid := 0, rad := 0, ok := false }
    else
      { mid := Nat.div (Nat.add lo hi) 2
       , rad := Nat.div (Nat.add (Nat.sub hi lo) 1) 2
       , ok := true }

def ballMax (a b : Ball48) : Ball48 :=
  if !(Bool.and a.ok b.ok) then { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.max (Nat.sub a.mid a.rad) (Nat.sub b.mid b.rad)
    let hi := Nat.max (Nat.add a.mid a.rad) (Nat.add b.mid b.rad)
    if lo > hi then { mid := 0, rad := 0, ok := false }
    else
      { mid := Nat.div (Nat.add lo hi) 2
       , rad := Nat.div (Nat.add (Nat.sub hi lo) 1) 2
       , ok := true }

def ballSqrtUb (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else
    let hi := Nat.max O48 (Nat.add a.mid a.rad)
    if hi == O48 then Ball48.ofInt 0
    else Ball48.sqrt { mid := hi, rad := 0, ok := true }

def f1Ball (t : Ball48) : Ball48 :=
  let u := Ball48.sqrt (Ball48.sqrt t)
  let u3 := Ball48.mul (Ball48.sq u) u
  Ball48.sub (Ball48.mul (Ball48.ofRat 7 5) u3) (Ball48.mul (Ball48.ofRat 2 5) (Ball48.sq t))

def f2Ball (t : Ball48) : Ball48 :=
  let u := Ball48.sqrt (Ball48.sqrt (Ball48.sqrt t))
  let u2 := Ball48.sq u
  let u3 := Ball48.mul u2 u
  let u7 := Ball48.mul (Ball48.sq u3) u
  let t32 := Ball48.mul t (Ball48.sqrt t)
  Ball48.sub
    (Ball48.sub (Ball48.mul (Ball48.ofRat 37 20) u7) (Ball48.mul (Ball48.ofRat 18 25) t32))
    (Ball48.mul (Ball48.ofRat 13 100) (Ball48.sq t))

def psiAlgBall (c : Ball48) : Ball48 :=
  let twoC := Ball48.mul (Ball48.ofInt 2) c
  let p1 := Ball48.mul (Ball48.ofRat 1 2) (f1Ball twoC)
  let p2 := Ball48.mul (Ball48.ofRat 1 2) (f2Ball twoC)
  ballMin p1 p2

/-! ### 1. Zone 1: Borell RHC & Closure on `(0, 533/10000]` for `rho <= 5/64` -/

def predZone1BorellUniform (z r : Ball48) : Bool :=
  let one := Ball48.ofInt 1
  let p := Ball48.sub one (Ball48.mul (Ball48.ofRat 1 2) r)
  let denomSq := Ball48.sq (Ball48.add one (Ball48.sqrt (Ball48.sub one z)))
  let lhs := Ball48.mul (Ball48.mul (Ball48.mul p (Ball48.sub (Ball48.ofInt 2) p))
                                    (Ball48.sub (Ball48.ofInt 3) p)) denomSq
  let rhs := Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 12) p) r)
                        (Ball48.mul (Ball48.ofInt 6) (Ball48.sq r))
  (Ball48.sub lhs rhs).isPos

theorem cert_zone1_borell_uniform :
    predZone1BorellUniform (ballOfInterval 0 1 25 4096) (ballOfInterval 0 1 25 4096) = true := by
  decide +kernel

def zone1LowCGap : Ball48 :=
  let c := Ball48.ofRat 52 1000
  let lHi := Ball48.ofRat 2956512 1000000
  let r2Max := Ball48.ofRat 25 4096
  let sc := Ball48.sqrt c
  let omc := Ball48.sub (Ball48.ofInt 1) c
  let w1 := Ball48.sq (psiAlgBall c)
  let denR2 := Ball48.sub (Ball48.ofInt 2) r2Max
  let t1R2 := Ball48.mul (Ball48.mul sc lHi) (Ball48.ofRat 1 2)
  let v1R2 := Ball48.add (Ball48.mul (Ball48.sub (Ball48.ofInt 1) r2Max) w1)
                         (Ball48.mul (Ball48.mul r2Max c) omc)
  let sOmc := Ball48.mul omc (Ball48.sqrt omc)
  let lhs := Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmc) t1R2)
                        (Ball48.mul denR2 v1R2)
  let rhs := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmc) denR2)
                        (Ball48.mul (Ball48.ofRat 1 8) (Ball48.sqrt (Ball48.ofInt 2)))
  Ball48.sub rhs lhs

theorem cert_zone1_low_c :
    zone1LowCGap.isPos = true := by
  decide +kernel

def predZone1HighR2 (r2 : Ball48) : Bool :=
  let cLo := Ball48.ofRat 52 1000
  let cHi := Ball48.ofRat 533 10000
  let lLo := Ball48.ofRat 2931819 1000000
  let lHi := Ball48.ofRat 2956512 1000000
  let scLo := Ball48.sqrt cLo
  let scHi := Ball48.sqrt cHi
  let omcHi := Ball48.sub (Ball48.ofInt 1) cHi
  let w1Hi := Ball48.sq (psiAlgBall cHi)
  let den := Ball48.sub (Ball48.ofInt 2) r2
  let den2 := Ball48.sq den
  let den3 := Ball48.mul den2 den
  let t1Num := Ball48.add
    (Ball48.sub (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofRat 1 2) den2) scHi) lLo)
                (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofRat 1 8) den) r2) scLo) (Ball48.sq lLo)))
    (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofRat 1 48) (Ball48.sq r2)) scHi) (Ball48.mul (Ball48.sq lHi) lHi))
  let v1R2 := Ball48.add (Ball48.mul (Ball48.sub (Ball48.ofInt 1) r2) w1Hi)
                         (Ball48.mul (Ball48.mul r2 cHi) omcHi)
  let sOmc := Ball48.mul omcHi (Ball48.sqrt omcHi)
  let lhs := Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmc) t1Num)
                        (Ball48.mul den3 v1R2)
  let sq2 := Ball48.sqrt (Ball48.ofInt 2)
  let rhsR2 := Ball48.add (Ball48.mul (Ball48.ofRat 1 8) sq2)
                          (Ball48.mul (Ball48.mul (Ball48.ofRat 5 128) sq2) r2)
  let rhs := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 2) sOmc) den3) rhsR2
  (Ball48.sub rhs lhs).isPos

def treeZone1High : SplitTree1D :=
  (SplitTree1D.split 25 8192 (SplitTree1D.split 25 16384 (SplitTree1D.split 25 32768 (SplitTree1D.split 25 65536 (SplitTree1D.split 25 131072 SplitTree1D.leaf SplitTree1D.leaf) SplitTree1D.leaf) (SplitTree1D.split 75 65536 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 75 32768 (SplitTree1D.split 125 65536 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 175 65536 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 75 16384 (SplitTree1D.split 125 32768 (SplitTree1D.split 225 65536 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 275 65536 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 175 32768 (SplitTree1D.split 325 65536 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 375 65536 SplitTree1D.leaf SplitTree1D.leaf))))

theorem cert_zone1_high_c :
    verifySplitTree1D predZone1HighR2 0 1 25 4096 treeZone1High = true := by
  decide +kernel

/-! ### 2. Simplified Zone 2a & 2b (`[533/10000, 35/100]` & `[35/100, 29/64]`, `rho <= 5/64`) -/

def predZone2Simplified (c : Ball48) : Bool :=
  let one := Ball48.ofInt 1
  let omc := Ball48.sub one c
  let sc := Ball48.sqrt c
  let s1c := Ball48.sqrt omc
  let c2 := Ball48.sq c
  let c3 := Ball48.mul c2 c
  let c4 := Ball48.sq c2
  let c5 := Ball48.mul c4 c
  let c6 := Ball48.mul c4 c2
  let c7 := Ball48.mul c4 c3
  let omc2 := Ball48.sq omc
  let omc3 := Ball48.mul omc2 omc
  let omc4 := Ball48.sq omc2
  let omc5 := Ball48.mul omc4 omc
  let omc6 := Ball48.mul omc4 omc2
  let omc7 := Ball48.mul omc4 omc3
  let D := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 1280) c7) omc7) sc) s1c
  let DA2 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 160) c6) omc6)
    (Ball48.add (Ball48.mul omc s1c) (Ball48.mul c sc))
  let psi := psiAlgBall c
  let w1 := Ball48.sq psi
  let v := Ball48.mul c omc
  let remDelta := ballMax (Ball48.ofInt 0) (Ball48.sub v w1)
  let r := Ball48.ofRat 5 64
  let r2 := Ball48.sq r
  let r3 := Ball48.mul r2 r
  let r4 := Ball48.sq r2
  let v1R2 := Ball48.add w1 (Ball48.mul r2 remDelta)
  let l2 := Ball48.mul (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3))) psi
  let r2L := Ball48.mul (Ball48.mul (Ball48.ofInt 3) r) (Ball48.sqrt v)
  let w1Sq := Ball48.sq w1
  let m4NoR4 := Ball48.add
    (Ball48.add
      (Ball48.add
        (Ball48.add (Ball48.mul (Ball48.ofInt 3) w1Sq)
                    (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2)
                                (Ball48.sqrt (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.mul w1Sq w1)) v))))
        (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq l2)) (Ball48.sq r2L)))
      (Ball48.mul (Ball48.mul (Ball48.ofInt 4) l2) (Ball48.mul (Ball48.sq r2L) r2L)))
    (Ball48.sq (Ball48.sq r2L))
  let m4R2 := Ball48.mul r2 m4NoR4
  let signed := Ball48.add
    (Ball48.add
      (Ball48.mul (Ball48.mul (Ball48.ofInt 3) r2)
        (Ball48.sub (Ball48.mul c (Ball48.ofRat 1 16))
                    (Ball48.mul (Ball48.sub (Ball48.ofRat 1 2) c) w1)))
      (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9)
        (Ball48.sqrt (Ball48.sqrt (Ball48.ofInt 3)))) r3) psi) v))
    (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) r4) v) (Ball48.sqrt v))
  let b := Ball48.add (Ball48.mul (Ball48.ofRat 7 5) psi)
                      (Ball48.mul (Ball48.mul (Ball48.ofInt 5) r) (Ball48.sqrt v))
  let b2 := Ball48.sq b
  let b6 := Ball48.mul (Ball48.sq b2) b2
  let m6HalfR2 := Ball48.mul r4 b6
  let m5HalfR2 := Ball48.mul (Ball48.mul r2 (Ball48.sqrt m4NoR4)) (Ball48.sqrt (Ball48.mul r2 b6))
  let m8NegR2 := Ball48.mul c2 m6HalfR2
  let m8PosR2 := Ball48.mul omc2 m6HalfR2
  let Dt3 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 80) c5) omc5)
    (Ball48.sub (Ball48.mul omc2 s1c) (Ball48.mul c2 sc))) signed
  let Dt4 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 50) c4) omc4)
    (Ball48.add (Ball48.mul omc3 s1c) (Ball48.mul c3 sc))) m4R2
  let Dt5 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 35) c3) omc3)
    (Ball48.add (Ball48.mul omc4 s1c) (Ball48.mul c4 sc))) m5HalfR2
  let Dt6 := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 32) c2) omc2)
    (Ball48.add (Ball48.mul omc5 s1c) (Ball48.mul c5 sc))) m6HalfR2
  let Dt8 := Ball48.mul (Ball48.ofInt 283)
    (Ball48.add (Ball48.mul (Ball48.mul omc7 s1c) m8NegR2) (Ball48.mul (Ball48.mul c7 sc) m8PosR2))
  let lhs := Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.add (Ball48.mul DA2 v1R2) Dt3) Dt4) Dt5) Dt6) Dt8
  let rhs := Ball48.mul (Ball48.mul (Ball48.ofRat 4101 32768) (Ball48.sqrt (Ball48.ofInt 2))) D
  (Ball48.sub rhs (Ball48.mul DA2 w1)).isPos && (Ball48.sub rhs lhs).isPos

def treeZone2aClosure : SplitTree1D :=
  (SplitTree1D.split 4033 20000 (SplitTree1D.split 5099 40000 (SplitTree1D.split 7231 80000 (SplitTree1D.split 2299 32000 (SplitTree1D.split 20023 320000 (SplitTree1D.split 37079 640000 (SplitTree1D.split 71191 1280000 (SplitTree1D.split 27883 512000 (SplitTree1D.split 275863 5120000 (SplitTree1D.split 548759 10240000 (SplitTree1D.split 1094551 20480000 (SplitTree1D.split 437227 8192000 (SplitTree1D.split 4369303 81920000 (SplitTree1D.split 8735639 163840000 (SplitTree1D.split 17468311 327680000 (SplitTree1D.split 6986731 131072000 (SplitTree1D.split 69864343 1310720000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 69870277 1310720000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 34939589 655360000 (SplitTree1D.split 69876211 1310720000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 13976429 262144000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 3494849 65536000 (SplitTree1D.split 34945523 655360000 (SplitTree1D.split 69888079 1310720000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 69894013 1310720000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 34951457 655360000 (SplitTree1D.split 69899947 1310720000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 69905881 1310720000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 8741573 163840000 (SplitTree1D.split 17480179 327680000 (SplitTree1D.split 34957391 655360000 (SplitTree1D.split 13982363 262144000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 69917749 1310720000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1398533 26214400 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 17486113 327680000 (SplitTree1D.split 34969259 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 34975193 655360000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 4375237 81920000 (SplitTree1D.split 8747507 163840000 (SplitTree1D.split 17492047 327680000 (SplitTree1D.split 34981127 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 34987061 655360000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 17497981 327680000 (SplitTree1D.split 6998599 131072000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 34998929 655360000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 8753441 163840000 (SplitTree1D.split 3500783 65536000 (SplitTree1D.split 35004863 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35010797 655360000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 17509849 327680000 (SplitTree1D.split 35016731 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 7004533 131072000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 2192069 40960000 (SplitTree1D.split 4381171 81920000 (SplitTree1D.split 14015 262144 (SplitTree1D.split 17515783 327680000 (SplitTree1D.split 35028599 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35034533 655360000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 17521717 327680000 (SplitTree1D.split 35040467 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35046401 655360000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 8765309 163840000 (SplitTree1D.split 17527651 327680000 (SplitTree1D.split 7010467 131072000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35058269 655360000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 3506717 65536000 (SplitTree1D.split 35064203 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35070137 655360000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 877421 16384000 (SplitTree1D.split 8771243 163840000 (SplitTree1D.split 17539519 327680000 (SplitTree1D.split 35076071 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 7016401 131072000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 17545453 327680000 (SplitTree1D.split 35087939 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35093873 655360000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 8777177 163840000 (SplitTree1D.split 17551387 327680000 (SplitTree1D.split 35099807 655360000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35105741 655360000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 17557321 327680000 (SplitTree1D.split 1404467 26214400 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 35117609 655360000 SplitTree1D.leaf SplitTree1D.leaf)))))) (SplitTree1D.split 220097 4096000 (SplitTree1D.split 2198003 40960000 (SplitTree1D.split 4393039 81920000 (SplitTree1D.split 8783111 163840000 (SplitTree1D.split 3512651 65536000 (SplitTree1D.split 35123543 655360000 SplitTree1D.leaf SplitTree1D.leaf) SplitTree1D.leaf) (SplitTree1D.split 17569189 327680000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1757809 32768000 (SplitTree1D.split 17575123 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17581057 327680000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 4398973 81920000 (SplitTree1D.split 8794979 163840000 (SplitTree1D.split 17586991 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 703717 13107200 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8800913 163840000 (SplitTree1D.split 17598859 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17604793 327680000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 2203937 40960000 (SplitTree1D.split 4404907 81920000 (SplitTree1D.split 8806847 163840000 (SplitTree1D.split 17610727 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17616661 327680000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8812781 163840000 (SplitTree1D.split 3524519 65536000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17628529 327680000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 4410841 81920000 (SplitTree1D.split 1763743 32768000 (SplitTree1D.split 17634463 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17640397 327680000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8824649 163840000 (SplitTree1D.split 17646331 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 3530453 65536000 SplitTree1D.leaf SplitTree1D.leaf)))))) (SplitTree1D.split 554693 10240000 (SplitTree1D.split 1106419 20480000 (SplitTree1D.split 2209871 40960000 (SplitTree1D.split 176671 3276800 (SplitTree1D.split 8830583 163840000 (SplitTree1D.split 17658199 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17664133 327680000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8836517 163840000 (SplitTree1D.split 17670067 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17676001 327680000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 4422709 81920000 (SplitTree1D.split 8842451 163840000 (SplitTree1D.split 3536387 65536000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17687869 327680000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1769677 32768000 (SplitTree1D.split 17693803 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17699737 327680000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 443161 8192000 (SplitTree1D.split 4428643 81920000 (SplitTree1D.split 8854319 163840000 (SplitTree1D.split 17705671 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 3542321 65536000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8860253 163840000 (SplitTree1D.split 17717539 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17723473 327680000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 4434577 81920000 (SplitTree1D.split 8866187 163840000 (SplitTree1D.split 17729407 327680000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17735341 327680000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8872121 163840000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 1112353 20480000 (SplitTree1D.split 2221739 40960000 (SplitTree1D.split 4440511 81920000 (SplitTree1D.split 1775611 32768000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8883989 163840000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 889289 16384000 (SplitTree1D.split 8889923 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8895857 163840000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 2227673 40960000 (SplitTree1D.split 4452379 81920000 (SplitTree1D.split 8901791 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 356309 6553600 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4458313 81920000 (SplitTree1D.split 8913659 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8919593 163840000 SplitTree1D.leaf SplitTree1D.leaf)))))) (SplitTree1D.split 281797 5120000 (SplitTree1D.split 560627 10240000 (SplitTree1D.split 1118287 20480000 (SplitTree1D.split 2233607 40960000 (SplitTree1D.split 4464247 81920000 (SplitTree1D.split 8925527 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8931461 163840000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4470181 81920000 (SplitTree1D.split 1787479 32768000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8943329 163840000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 2239541 40960000 (SplitTree1D.split 895223 16384000 (SplitTree1D.split 8949263 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8955197 163840000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4482049 81920000 (SplitTree1D.split 8961131 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1793413 32768000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 1124221 20480000 (SplitTree1D.split 89819 1638400 (SplitTree1D.split 4487983 81920000 (SplitTree1D.split 8972999 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8978933 163840000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4493917 81920000 (SplitTree1D.split 8984867 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8990801 163840000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 2251409 40960000 (SplitTree1D.split 4499851 81920000 (SplitTree1D.split 1799347 32768000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 9002669 163840000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 901157 16384000 (SplitTree1D.split 9008603 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 9014537 163840000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 566561 10240000 (SplitTree1D.split 226031 4096000 (SplitTree1D.split 2257343 40960000 (SplitTree1D.split 4511719 81920000 (SplitTree1D.split 9020471 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1805281 32768000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4517653 81920000 (SplitTree1D.split 9032339 163840000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 9038273 163840000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 2263277 40960000 (SplitTree1D.split 4523587 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4529521 81920000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 1136089 20480000 (SplitTree1D.split 2269211 40960000 (SplitTree1D.split 907091 16384000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4541389 81920000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 455029 8192000 (SplitTree1D.split 4547323 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4553257 81920000 SplitTree1D.leaf SplitTree1D.leaf)))))) (SplitTree1D.split 145349 2560000 (SplitTree1D.split 287731 5120000 (SplitTree1D.split 114499 2048000 (SplitTree1D.split 1142023 20480000 (SplitTree1D.split 2281079 40960000 (SplitTree1D.split 4559191 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 36521 655360 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 2287013 40960000 (SplitTree1D.split 4571059 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4576993 81920000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 1147957 20480000 (SplitTree1D.split 2292947 40960000 (SplitTree1D.split 4582927 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4588861 81920000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 2298881 40960000 (SplitTree1D.split 918959 16384000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4600729 81920000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 578429 10240000 (SplitTree1D.split 1153891 20480000 (SplitTree1D.split 460963 8192000 (SplitTree1D.split 4606663 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4612597 81920000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 2310749 40960000 (SplitTree1D.split 4618531 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 924893 16384000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 46393 819200 (SplitTree1D.split 2316683 40960000 (SplitTree1D.split 4630399 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4636333 81920000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 2322617 40960000 (SplitTree1D.split 4642267 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4648201 81920000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 58733 1024000 (SplitTree1D.split 584363 10240000 (SplitTree1D.split 1165759 20480000 (SplitTree1D.split 2328551 40960000 (SplitTree1D.split 930827 16384000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4660069 81920000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 466897 8192000 (SplitTree1D.split 4666003 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4671937 81920000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 1171693 20480000 (SplitTree1D.split 2340419 40960000 (SplitTree1D.split 4677871 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 936761 16384000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 2346353 40960000 (SplitTree1D.split 4689739 81920000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4695673 81920000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 590297 10240000 (SplitTree1D.split 1177627 20480000 (SplitTree1D.split 2352287 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2358221 40960000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1183561 20480000 (SplitTree1D.split 472831 8192000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2370089 40960000 SplitTree1D.leaf SplitTree1D.leaf)))))) (SplitTree1D.split 617 10240 (SplitTree1D.split 151283 2560000 (SplitTree1D.split 299599 5120000 (SplitTree1D.split 596231 10240000 (SplitTree1D.split 237899 4096000 (SplitTree1D.split 2376023 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2381957 40960000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1195429 20480000 (SplitTree1D.split 2387891 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 95753 1638400 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 120433 2048000 (SplitTree1D.split 1201363 20480000 (SplitTree1D.split 2399759 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2405693 40960000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1207297 20480000 (SplitTree1D.split 2411627 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2417561 40960000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 305533 5120000 (SplitTree1D.split 608099 10240000 (SplitTree1D.split 1213231 20480000 (SplitTree1D.split 484699 8192000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2429429 40960000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 243833 4096000 (SplitTree1D.split 2435363 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2441297 40960000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 614033 10240000 (SplitTree1D.split 1225099 20480000 (SplitTree1D.split 2447231 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 490633 8192000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1231033 20480000 (SplitTree1D.split 2459099 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2465033 40960000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 157217 2560000 (SplitTree1D.split 311467 5120000 (SplitTree1D.split 619967 10240000 (SplitTree1D.split 1236967 20480000 (SplitTree1D.split 2470967 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2476901 40960000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1242901 20480000 (SplitTree1D.split 496567 8192000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2488769 40960000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 625901 10240000 (SplitTree1D.split 249767 4096000 (SplitTree1D.split 2494703 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2500637 40960000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1254769 20480000 (SplitTree1D.split 2506571 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 502501 8192000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 317401 5120000 (SplitTree1D.split 126367 2048000 (SplitTree1D.split 1260703 20480000 (SplitTree1D.split 2518439 40960000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 2524373 40960000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1266637 20480000 (SplitTree1D.split 2530307 40960000 SplitTree1D.leaf SplitTree1D.leaf) SplitTree1D.leaf)) (SplitTree1D.split 637769 10240000 (SplitTree1D.split 1272571 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 255701 4096000 SplitTree1D.leaf SplitTree1D.leaf)))))) (SplitTree1D.split 43013 640000 (SplitTree1D.split 83059 1280000 (SplitTree1D.split 163151 2560000 (SplitTree1D.split 64667 1024000 (SplitTree1D.split 643703 10240000 (SplitTree1D.split 1284439 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1290373 20480000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 649637 10240000 (SplitTree1D.split 1296307 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1302241 20480000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 329269 5120000 (SplitTree1D.split 655571 10240000 (SplitTree1D.split 52327 819200 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1314109 20480000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 132301 2048000 (SplitTree1D.split 1320043 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1325977 20480000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 33817 512000 (SplitTree1D.split 335203 5120000 (SplitTree1D.split 667439 10240000 (SplitTree1D.split 1331911 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 267569 4096000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 673373 10240000 (SplitTree1D.split 1343779 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1349713 20480000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 341137 5120000 (SplitTree1D.split 679307 10240000 (SplitTree1D.split 1355647 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1361581 20480000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 685241 10240000 (SplitTree1D.split 273503 4096000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1373449 20480000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 88993 1280000 (SplitTree1D.split 175019 2560000 (SplitTree1D.split 347071 5120000 (SplitTree1D.split 27647 409600 (SplitTree1D.split 1379383 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1385317 20480000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 697109 10240000 (SplitTree1D.split 1391251 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 279437 4096000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 70601 1024000 (SplitTree1D.split 703043 10240000 (SplitTree1D.split 1403119 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1409053 20480000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 708977 10240000 (SplitTree1D.split 1414987 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1420921 20480000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 180953 2560000 (SplitTree1D.split 358939 5120000 (SplitTree1D.split 714911 10240000 (SplitTree1D.split 285371 4096000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1432789 20480000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 144169 2048000 (SplitTree1D.split 1438723 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1444657 20480000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 364873 5120000 (SplitTree1D.split 726779 10240000 (SplitTree1D.split 1450591 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 58261 819200 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 732713 10240000 (SplitTree1D.split 1462459 20480000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1468393 20480000 SplitTree1D.leaf SplitTree1D.leaf))))))) (SplitTree1D.split 25957 320000 (SplitTree1D.split 48947 640000 (SplitTree1D.split 94927 1280000 (SplitTree1D.split 186887 2560000 (SplitTree1D.split 370807 5120000 (SplitTree1D.split 738647 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 744581 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 376741 5120000 (SplitTree1D.split 150103 2048000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 756449 10240000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 192821 2560000 (SplitTree1D.split 15307 204800 (SplitTree1D.split 762383 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 768317 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 388609 5120000 (SplitTree1D.split 774251 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 156037 2048000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 100861 1280000 (SplitTree1D.split 39751 512000 (SplitTree1D.split 394543 5120000 (SplitTree1D.split 786119 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 792053 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 400477 5120000 (SplitTree1D.split 797987 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 803921 10240000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 204689 2560000 (SplitTree1D.split 406411 5120000 (SplitTree1D.split 161971 2048000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 815789 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 82469 1024000 (SplitTree1D.split 821723 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 827657 10240000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 54881 640000 (SplitTree1D.split 21359 256000 (SplitTree1D.split 210623 2560000 (SplitTree1D.split 418279 5120000 (SplitTree1D.split 833591 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 33581 409600 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 424213 5120000 (SplitTree1D.split 845459 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 851393 10240000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 216557 2560000 (SplitTree1D.split 430147 5120000 (SplitTree1D.split 857327 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 863261 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 436081 5120000 (SplitTree1D.split 173839 2048000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 875129 10240000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 112729 1280000 (SplitTree1D.split 222491 2560000 (SplitTree1D.split 88403 1024000 (SplitTree1D.split 881063 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 886997 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 447949 5120000 (SplitTree1D.split 892931 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 179773 2048000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 9137 102400 (SplitTree1D.split 453883 5120000 (SplitTree1D.split 904799 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 910733 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 459817 5120000 (SplitTree1D.split 916667 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 922601 10240000 SplitTree1D.leaf SplitTree1D.leaf))))))) (SplitTree1D.split 17429 160000 (SplitTree1D.split 31891 320000 (SplitTree1D.split 12163 128000 (SplitTree1D.split 118663 1280000 (SplitTree1D.split 234359 2560000 (SplitTree1D.split 465751 5120000 (SplitTree1D.split 185707 2048000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 934469 10240000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 94337 1024000 (SplitTree1D.split 940403 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 946337 10240000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 240293 2560000 (SplitTree1D.split 477619 5120000 (SplitTree1D.split 952271 10240000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 191641 2048000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 483553 5120000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 124597 1280000 (SplitTree1D.split 246227 2560000 (SplitTree1D.split 489487 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 495421 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 252161 2560000 (SplitTree1D.split 100271 1024000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 507289 5120000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 66749 640000 (SplitTree1D.split 130531 1280000 (SplitTree1D.split 51619 512000 (SplitTree1D.split 513223 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 519157 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 264029 2560000 (SplitTree1D.split 525091 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 21241 204800 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 27293 256000 (SplitTree1D.split 269963 2560000 (SplitTree1D.split 536959 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 542893 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 275897 2560000 (SplitTree1D.split 548827 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 554761 5120000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 1513 12800 (SplitTree1D.split 72683 640000 (SplitTree1D.split 142399 1280000 (SplitTree1D.split 281831 2560000 (SplitTree1D.split 112139 1024000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 566629 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 57553 512000 (SplitTree1D.split 572563 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 578497 5120000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 148333 1280000 (SplitTree1D.split 293699 2560000 (SplitTree1D.split 584431 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 118073 1024000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 299633 2560000 (SplitTree1D.split 596299 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 602233 5120000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 78617 640000 (SplitTree1D.split 154267 1280000 (SplitTree1D.split 305567 2560000 (SplitTree1D.split 608167 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 614101 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 311501 2560000 (SplitTree1D.split 124007 1024000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 625969 5120000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 160201 1280000 (SplitTree1D.split 63487 512000 (SplitTree1D.split 631903 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 637837 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 323369 2560000 (SplitTree1D.split 643771 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 129941 1024000 SplitTree1D.leaf SplitTree1D.leaf))))))) (SplitTree1D.split 2633 16000 (SplitTree1D.split 23363 160000 (SplitTree1D.split 43759 320000 (SplitTree1D.split 84551 640000 (SplitTree1D.split 33227 256000 (SplitTree1D.split 329303 2560000 (SplitTree1D.split 655639 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 661573 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 335237 2560000 (SplitTree1D.split 667507 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 673441 5120000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 172069 1280000 (SplitTree1D.split 341171 2560000 (SplitTree1D.split 1087 8192 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 685309 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 69421 512000 (SplitTree1D.split 691243 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 697177 5120000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 18097 128000 (SplitTree1D.split 178003 1280000 (SplitTree1D.split 353039 2560000 (SplitTree1D.split 703111 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 141809 1024000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 358973 2560000 (SplitTree1D.split 714979 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 720913 5120000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 183937 1280000 (SplitTree1D.split 364907 2560000 (SplitTree1D.split 726847 5120000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 732781 5120000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 370841 2560000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 49693 320000 (SplitTree1D.split 96419 640000 (SplitTree1D.split 189871 1280000 (SplitTree1D.split 15071 102400 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 382709 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 39161 256000 (SplitTree1D.split 388643 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 394577 2560000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 102353 640000 (SplitTree1D.split 201739 1280000 (SplitTree1D.split 400511 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 81289 512000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 207673 1280000 (SplitTree1D.split 412379 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 418313 2560000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 29297 160000 (SplitTree1D.split 55627 320000 (SplitTree1D.split 108287 640000 (SplitTree1D.split 213607 1280000 (SplitTree1D.split 424247 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 430181 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 219541 1280000 (SplitTree1D.split 87223 512000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 442049 2560000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 114221 640000 (SplitTree1D.split 9019 51200 (SplitTree1D.split 447983 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 453917 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 231409 1280000 (SplitTree1D.split 459851 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 93157 512000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 61561 320000 (SplitTree1D.split 24031 128000 (SplitTree1D.split 237343 1280000 (SplitTree1D.split 471719 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 477653 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 243277 1280000 (SplitTree1D.split 483587 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 489521 2560000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 126089 640000 (SplitTree1D.split 249211 1280000 (SplitTree1D.split 99091 512000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 501389 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 51029 256000 (SplitTree1D.split 507323 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 513257 2560000 SplitTree1D.leaf SplitTree1D.leaf))))))) (SplitTree1D.split 11033 40000 (SplitTree1D.split 19099 80000 (SplitTree1D.split 35231 160000 (SplitTree1D.split 13499 64000 (SplitTree1D.split 132023 640000 (SplitTree1D.split 261079 1280000 (SplitTree1D.split 519191 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 4201 20480 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 267013 1280000 (SplitTree1D.split 531059 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 536993 2560000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 137957 640000 (SplitTree1D.split 272947 1280000 (SplitTree1D.split 542927 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 548861 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 278881 1280000 (SplitTree1D.split 110959 512000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 560729 2560000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 73429 320000 (SplitTree1D.split 143891 640000 (SplitTree1D.split 56963 256000 (SplitTree1D.split 566663 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 572597 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 290749 1280000 (SplitTree1D.split 578531 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 116893 512000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 5993 25600 (SplitTree1D.split 296683 1280000 (SplitTree1D.split 590399 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 596333 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 302617 1280000 (SplitTree1D.split 602267 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 608201 2560000 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 8233 32000 (SplitTree1D.split 79363 320000 (SplitTree1D.split 155759 640000 (SplitTree1D.split 308551 1280000 (SplitTree1D.split 122827 512000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 620069 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 62897 256000 (SplitTree1D.split 626003 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 631937 2560000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 161693 640000 (SplitTree1D.split 320419 1280000 (SplitTree1D.split 637871 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 128761 512000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 326353 1280000 (SplitTree1D.split 649739 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 655673 2560000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 85297 320000 (SplitTree1D.split 167627 640000 (SplitTree1D.split 332287 1280000 (SplitTree1D.split 661607 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 667541 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 338221 1280000 (SplitTree1D.split 26939 102400 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 679409 2560000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 173561 640000 (SplitTree1D.split 68831 256000 (SplitTree1D.split 685343 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 691277 2560000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 350089 1280000 (SplitTree1D.split 697211 2560000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 140629 512000 SplitTree1D.leaf SplitTree1D.leaf)))))) (SplitTree1D.split 25033 80000 (SplitTree1D.split 47099 160000 (SplitTree1D.split 91231 320000 (SplitTree1D.split 35899 128000 (SplitTree1D.split 356023 1280000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 361957 1280000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 185429 640000 (SplitTree1D.split 367891 1280000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 14953 51200 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 19433 64000 (SplitTree1D.split 191363 640000 (SplitTree1D.split 379759 1280000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 385693 1280000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 197297 640000 (SplitTree1D.split 391627 1280000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 397561 1280000 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 53033 160000 (SplitTree1D.split 103099 320000 (SplitTree1D.split 203231 640000 (SplitTree1D.split 80699 256000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 409429 1280000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 41833 128000 (SplitTree1D.split 415363 1280000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 421297 1280000 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 109033 320000 (SplitTree1D.split 215099 640000 (SplitTree1D.split 427231 1280000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 86633 256000 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 221033 640000 (SplitTree1D.split 439099 1280000 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 445033 1280000 SplitTree1D.leaf SplitTree1D.leaf)))))))

theorem cert_zone2a_closure :
    verifySplitTree1D predZone2Simplified 533 10000 35 100 treeZone2aClosure = true := by
  decide +kernel

def treeZone2bClosure : SplitTree1D :=
  (SplitTree1D.split 257 640 (SplitTree1D.split 481 1280 (SplitTree1D.split 929 2560 (SplitTree1D.split 365 1024 (SplitTree1D.split 3617 10240 (SplitTree1D.split 7201 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 7267 20480 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 3683 10240 (SplitTree1D.split 7333 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 7399 20480 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 1891 5120 (SplitTree1D.split 3749 10240 (SplitTree1D.split 1493 4096 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 7531 20480 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 763 2048 (SplitTree1D.split 7597 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 7663 20480 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 199 512 (SplitTree1D.split 1957 5120 (SplitTree1D.split 3881 10240 (SplitTree1D.split 7729 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1559 4096 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 3947 10240 (SplitTree1D.split 7861 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 7927 20480 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 2023 5120 (SplitTree1D.split 4013 10240 (SplitTree1D.split 7993 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8059 20480 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4079 10240 (SplitTree1D.split 1625 4096 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8191 20480 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 547 1280 (SplitTree1D.split 1061 2560 (SplitTree1D.split 2089 5120 (SplitTree1D.split 829 2048 (SplitTree1D.split 8257 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8323 20480 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4211 10240 (SplitTree1D.split 8389 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 1691 4096 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 431 1024 (SplitTree1D.split 4277 10240 (SplitTree1D.split 8521 20480 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 8587 20480 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 4343 10240 (SplitTree1D.split 8653 20480 (SplitTree1D.split 17273 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17339 40960 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8719 20480 (SplitTree1D.split 3481 8192 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17471 40960 SplitTree1D.leaf SplitTree1D.leaf))))) (SplitTree1D.split 1127 2560 (SplitTree1D.split 2221 5120 (SplitTree1D.split 4409 10240 (SplitTree1D.split 1757 4096 (SplitTree1D.split 17537 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17603 40960 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8851 20480 (SplitTree1D.split 17669 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 3547 8192 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 895 2048 (SplitTree1D.split 8917 20480 (SplitTree1D.split 17801 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17867 40960 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 8983 20480 (SplitTree1D.split 17933 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 17999 40960 SplitTree1D.leaf SplitTree1D.leaf)))) (SplitTree1D.split 2287 5120 (SplitTree1D.split 4541 10240 (SplitTree1D.split 9049 20480 (SplitTree1D.split 3613 8192 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 18131 40960 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 1823 4096 (SplitTree1D.split 18197 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 18263 40960 SplitTree1D.leaf SplitTree1D.leaf))) (SplitTree1D.split 4607 10240 (SplitTree1D.split 9181 20480 (SplitTree1D.split 18329 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 3679 8192 SplitTree1D.leaf SplitTree1D.leaf)) (SplitTree1D.split 9247 20480 (SplitTree1D.split 18461 40960 SplitTree1D.leaf SplitTree1D.leaf) (SplitTree1D.split 18527 40960 SplitTree1D.leaf SplitTree1D.leaf)))))))

theorem cert_zone2b_closure :
    verifySplitTree1D predZone2Simplified 35 100 29 64 treeZone2bClosure = true := by
  decide +kernel

/-! ### 3. Zone 3: Bulk (`[0, 9/10] x [0, 1]`) & Near-Dictator (`C = 12`, `rho <= 5/64`) -/

def predZone3Bulk (a W : Ball48) : Bool :=
  let one := Ball48.ofInt 1
  let aLo : Ball48 := { mid := Nat.sub a.mid a.rad, rad := 0, ok := a.ok }
  let aHi : Ball48 := { mid := Nat.add a.mid a.rad, rad := 0, ok := a.ok }
  let wLo : Ball48 := { mid := Nat.sub W.mid W.rad, rad := 0, ok := W.ok }
  let wHi : Ball48 := { mid := Nat.add W.mid W.rad, rad := 0, ok := W.ok }
  if (Ball48.sub (Ball48.sq aLo) wHi).isPos then true
  else
    let cap1Lo := Ball48.add (Ball48.sub one aLo) (Ball48.sq aLo)
    let cap1Hi := Ball48.add (Ball48.sub one aHi) (Ball48.sq aHi)
    if (Ball48.sub wLo (ballMax cap1Lo cap1Hi)).isPos then true
    else
      let omAlo := Ball48.sub one aLo
      let omAhi := Ball48.sub one aHi
      let sq3 := Ball48.sqrt (Ball48.ofInt 3)
      let cap2Lo := Ball48.add (Ball48.sq aLo) (Ball48.mul sq3 (Ball48.mul omAlo (Ball48.sqrt omAlo)))
      let cap2Hi := Ball48.add (Ball48.sq aHi) (Ball48.mul sq3 (Ball48.mul omAhi (Ball48.sqrt omAhi)))
      if (Ball48.sub wLo (ballMax cap2Lo cap2Hi)).isPos then true
      else
        let cFkn := Ball48.ofRat 1435 10000
        if (Ball48.sub wLo (Ball48.sq aHi)).isPos &&
           (Ball48.sub (Ball48.mul (Ball48.mul cFkn wLo) (Ball48.sub wLo (Ball48.sq aHi))) (Ball48.sub one wLo)).isPos
        then true
        else
          let wClipLo := ballMax wLo (Ball48.sq aLo)
          let wClipHi := ballMin wHi one
          if wClipLo.mid > wClipHi.mid then true
          else
            let Wc : Ball48 :=
              { mid := Nat.div (Nat.add wClipLo.mid wClipHi.mid) 2
               , rad := Nat.add (Nat.div (Nat.add (Nat.sub wClipHi.mid wClipLo.mid) 1) 2)
                                (Nat.max wClipLo.rad wClipHi.rad)
               , ok := true }
            let mu := ballOfInterval 0 1 3 32
            let mu2 := Ball48.sq mu
            let r := ballOfInterval 0 1 5 64
            let r2 := Ball48.sq r
            let rMax := Ball48.ofRat 5 64
            let r2Max := Ball48.sq rMax
            let deltaRem := ballMax (Ball48.ofInt 0) (Ball48.sub (Ball48.sub one mu2) Wc)
            let fknLb := Ball48.mul (Ball48.mul cFkn Wc) (ballMax (Ball48.ofInt 0) (Ball48.sub Wc (Ball48.sq a)))
            let deltaRemEff := ballMax deltaRem fknLb
            let gain := Ball48.mul (Ball48.ofRat 1 8)
              (Ball48.add (Ball48.mul (Ball48.sub one r2Max) deltaRemEff) (Ball48.mul r2 mu2))
            let w2 := Ball48.sq Wc
            let w3 := Ball48.mul w2 Wc
            let a4 := Ball48.sq (Ball48.sq a)
            let a6 := Ball48.mul a4 (Ball48.sq a)
            let E2 := ballMax (Ball48.ofInt 0)
              (Ball48.sub (Ball48.mul (Ball48.ofInt 3) w2) (Ball48.mul (Ball48.ofInt 2) a4))
            let E3 := ballMax (Ball48.ofInt 0)
              (Ball48.add (Ball48.sub (Ball48.mul (Ball48.ofInt 15) w3)
                                      (Ball48.mul (Ball48.mul (Ball48.ofInt 30) Wc) a4))
                          (Ball48.mul (Ball48.ofInt 16) a6))
            let sqDel := ballSqrtUb deltaRem
            let sqW := ballSqrtUb Wc
            let ell2 := Ball48.mul (Ball48.sqrt sq3) sqW
            let rk2 := Ball48.mul (Ball48.mul (Ball48.ofInt 3) rMax) sqDel
            let P2 := Ball48.add
              (Ball48.add
                (Ball48.add
                  (Ball48.add E2 (Ball48.mul (Ball48.mul (Ball48.ofInt 4) r2Max)
                                             (Ball48.mul (Ball48.mul (Ball48.mul sq3 Wc) sqW) sqDel)))
                  (Ball48.mul (Ball48.mul (Ball48.ofInt 6) (Ball48.sq ell2)) (Ball48.sq rk2)))
                (Ball48.mul (Ball48.mul (Ball48.ofInt 4) ell2) (Ball48.mul (Ball48.sq rk2) rk2)))
              (Ball48.sq (Ball48.sq rk2))
            let ell3 := Ball48.mul (Ball48.ofRat 1571 1000) sqW
            let rk3 := Ball48.mul (Ball48.mul (Ball48.ofInt 5) rMax) sqDel
            let e3_2 := Ball48.sq ell3
            let e3_3 := Ball48.mul e3_2 ell3
            let e3_4 := Ball48.sq e3_2
            let r3_2 := Ball48.sq rk3
            let r3_3 := Ball48.mul r3_2 rk3
            let r3_4 := Ball48.sq r3_2
            let r3_5 := Ball48.mul r3_4 rk3
            let r3_6 := Ball48.mul r3_4 r3_2
            let P3 := Ball48.add
              (Ball48.add
                (Ball48.add
                  (Ball48.add
                    (Ball48.add
                      (Ball48.add E3 (Ball48.mul (Ball48.mul (Ball48.ofInt 6) r2Max)
                                                 (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 15)) w2) sqW) sqDel)))
                      (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_4) r3_2))
                    (Ball48.mul (Ball48.mul (Ball48.ofInt 20) e3_3) r3_3))
                  (Ball48.mul (Ball48.mul (Ball48.ofInt 15) e3_2) r3_4))
                (Ball48.mul (Ball48.mul (Ball48.ofInt 6) ell3) r3_5))
              r3_6
            let eu2R2 := Ball48.add Wc (Ball48.mul r2Max deltaRem)
            let eu4R2 := Ball48.mul r2Max P2
            let eu6R2 := Ball48.mul (Ball48.sq r2Max) P3
            let eu3R2 := Ball48.add
              (Ball48.add
                (Ball48.mul (Ball48.mul (Ball48.ofInt 3) r2Max)
                            (Ball48.mul (Ball48.mul (Ball48.sqrt (Ball48.ofInt 2)) (ballSqrtUb (Ball48.sub w2 a4))) sqDel))
                (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sqrt sq3))
                                                    (Ball48.mul r2Max rMax)) sqW) deltaRem))
              (Ball48.mul (Ball48.mul (Ball48.ofInt 9) (Ball48.sq r2Max)) (Ball48.mul deltaRem sqDel))
            let eu5R2 := Ball48.mul (Ball48.mul (Ball48.mul r2Max rMax) (ballSqrtUb P2)) (ballSqrtUb P3)
            let eu4MR2 := Ball48.add (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 6) mu2) eu2R2)
                                                 (Ball48.mul (Ball48.mul (Ball48.ofInt 4) mu) eu3R2)) eu4R2
            let eu6MR2 := Ball48.add
              (Ball48.add
                (Ball48.add
                  (Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 15) (Ball48.sq mu2)) eu2R2)
                              (Ball48.mul (Ball48.mul (Ball48.ofInt 20) (Ball48.mul mu2 mu)) eu3R2))
                  (Ball48.mul (Ball48.mul (Ball48.ofInt 15) mu2) eu4R2))
                (Ball48.mul (Ball48.mul (Ball48.ofInt 6) mu) eu5R2))
              eu6R2
            let eu6R2Full := Ball48.add (Ball48.mul (Ball48.mul (Ball48.ofInt 576) (Ball48.sq mu2)) r2Max) eu6MR2
            let c2 := Ball48.ofRat 5 128
            let c3 := Ball48.ofRat 21 1024
            let tau3 := Ball48.sub (Ball48.sub (Ball48.sub (Ball48.sub one (Ball48.mul (Ball48.ofRat 1 2) (Ball48.sqrt (Ball48.ofInt 2))))
                                                           (Ball48.ofRat 1 8)) c2) c3
            let loss := Ball48.add (Ball48.add (Ball48.mul c2 eu4MR2) (Ball48.mul c3 eu6MR2)) (Ball48.mul tau3 eu6R2Full)
            (Ball48.sub gain loss).isPos

def treeZone3Bulk : SplitTree2D :=
  (SplitTree2D.splitY 1 2 SplitTree2D.leaf (SplitTree2D.splitX 9 20 (SplitTree2D.splitY 3 4 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 3 4 SplitTree2D.leaf (SplitTree2D.splitX 27 40 (SplitTree2D.splitY 7 8 SplitTree2D.leaf SplitTree2D.leaf) (SplitTree2D.splitY 7 8 SplitTree2D.leaf SplitTree2D.leaf)))))

theorem cert_zone3_bulk :
    verifySplitTree2D predZone3Bulk 0 1 9 10 0 1 1 1 treeZone3Bulk = true := by
  decide +kernel

def zone3NearDictatorGap : Ball48 :=
  let rho := Ball48.ofRat 5 64
  let r2 := Ball48.sq rho
  let sq2 := Ball48.sqrt (Ball48.ofInt 2)
  let alphaMax := Ball48.ofRat 1 10
  let xiMin := Ball48.sub (Ball48.ofRat 19 10) (Ball48.sqrt (Ball48.ofRat 3 10))
  let ndGain := Ball48.mul (Ball48.mul (Ball48.mul (Ball48.ofRat 1 8) sq2) (Ball48.sub (Ball48.ofInt 1) r2)) xiMin
  let varCoeff := Ball48.add
    (Ball48.add
      (Ball48.add (Ball48.ofInt 100) (Ball48.mul (Ball48.ofInt 36) alphaMax))
      (Ball48.mul (Ball48.ofInt 9216) (Ball48.sq r2)))
    (Ball48.mul (Ball48.ofInt 16) r2)
  let ndLoss := Ball48.mul (Ball48.add (Ball48.ofRat 24 5) (Ball48.mul (Ball48.ofRat 27 100) varCoeff)) r2
  Ball48.sub ndGain ndLoss

theorem cert_zone3_near_dictator :
    zone3NearDictatorGap.isPos = true := by
  decide +kernel

end MflConj39SmallRhoExtCert
