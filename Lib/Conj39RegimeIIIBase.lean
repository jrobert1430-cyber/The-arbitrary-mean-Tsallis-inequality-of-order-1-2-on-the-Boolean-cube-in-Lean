/-
  Shared pure-`Init` `Ball48` + `AD3` + divided-difference kernel verifier primitives
  for Conjecture 3.9 Regime III (`rho in [33/50, 9/10] = [0.66, 0.90]`).

  Zero Mathlib imports, zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import Lib.KernelCert

open MflKernelCert

namespace MflConj39RegimeIII

instance : Inhabited Ball48 := ⟨Ball48.ofInt 0⟩

def S48Sq : Nat := Nat.mul S48 S48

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

def ballInv (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else if a.mid > Nat.add O48 a.rad then
    let x := Nat.sub a.mid O48
    let lo := Nat.sub x a.rad
    let hi := Nat.add x a.rad
    let loInv := Nat.div S48Sq hi
    let hiInv := Nat.div (Nat.sub (Nat.add S48Sq lo) 1) lo
    let midInv := Nat.div (Nat.add loInv hiInv) 2
    let radInv := Nat.div (Nat.add (Nat.sub hiInv loInv) 1) 2
    { mid := Nat.add O48 midInv, rad := radInv, ok := true }
  else if Nat.add a.mid a.rad < O48 then
    let x := Nat.sub O48 a.mid
    let lo := Nat.sub x a.rad
    let hi := Nat.add x a.rad
    let loInv := Nat.div S48Sq hi
    let hiInv := Nat.div (Nat.sub (Nat.add S48Sq lo) 1) lo
    let midInv := Nat.div (Nat.add loInv hiInv) 2
    let radInv := Nat.div (Nat.add (Nat.sub hiInv loInv) 1) 2
    if midInv <= O48 then
      { mid := Nat.sub O48 midInv, rad := radInv, ok := true }
    else
      { mid := 0, rad := 0, ok := false }
  else
    { mid := 0, rad := 0, ok := false }

def ballDiv (a b : Ball48) : Ball48 := Ball48.mul a (ballInv b)

def ballAbs (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else
    let lo := Nat.sub a.mid a.rad
    let hi := Nat.add a.mid a.rad
    if lo >= O48 then a
    else if hi <= O48 then Ball48.neg a
    else
      let h := Nat.max (Nat.sub O48 lo) (Nat.sub hi O48)
      { mid := Nat.add O48 (Nat.div h 2), rad := Nat.div (Nat.add h 1) 2, ok := true }

def ballCenter (b : Ball48) : Ball48 := { mid := b.mid, rad := 0, ok := b.ok }
def ballRadNonneg (r : Nat) : Ball48 := { mid := Nat.add O48 r, rad := 0, ok := true }

/-! ### 2D & 3D BSP Trees -/

inductive SplitTree2D where
  | leaf
  | splitX (midNum : Int) (midDen : Nat) (left right : SplitTree2D)
  | splitY (midNum : Int) (midDen : Nat) (left right : SplitTree2D)
  deriving Repr

inductive SplitTree3D where
  | leaf
  | splitX (midNum : Int) (midDen : Nat) (left right : SplitTree3D)
  | splitY (midNum : Int) (midDen : Nat) (left right : SplitTree3D)
  | splitZ (midNum : Int) (midDen : Nat) (left right : SplitTree3D)
  deriving Repr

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

def verifySplitTree3D (pred : Ball48 → Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat) : SplitTree3D → Bool
  | SplitTree3D.leaf =>
      let bx := ballOfInterval x0n x0d x1n x1d
      let by_ := ballOfInterval y0n y0d y1n y1d
      let bz := ballOfInterval z0n z0d z1n z1d
      if !(Bool.and bx.ok (Bool.and by_.ok bz.ok)) then false else pred bx by_ bz
  | SplitTree3D.splitX mn md l r =>
      if md == 0 then false
      else Bool.and (verifySplitTree3D pred x0n x0d mn md y0n y0d y1n y1d z0n z0d z1n z1d l)
                    (verifySplitTree3D pred mn md x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d r)
  | SplitTree3D.splitY mn md l r =>
      if md == 0 then false
      else Bool.and (verifySplitTree3D pred x0n x0d x1n x1d y0n y0d mn md z0n z0d z1n z1d l)
                    (verifySplitTree3D pred x0n x0d x1n x1d mn md y1n y1d z0n z0d z1n z1d r)
  | SplitTree3D.splitZ mn md l r =>
      if md == 0 then false
      else Bool.and (verifySplitTree3D pred x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d mn md l)
                    (verifySplitTree3D pred x0n x0d x1n x1d y0n y0d y1n y1d mn md z1n z1d r)

/-! ### 3D Forward-Mode AD (`AD3`) -/

structure AD3 where
  v  : Ball48
  dx : Ball48
  dy : Ball48
  dz : Ball48

def AD3.const (c : Ball48) : AD3 :=
  let z := Ball48.ofInt 0
  { v := c, dx := z, dy := z, dz := z }

def AD3.varX (x : Ball48) : AD3 :=
  let z := Ball48.ofInt 0
  { v := x, dx := Ball48.ofInt 1, dy := z, dz := z }

def AD3.varY (y : Ball48) : AD3 :=
  let z := Ball48.ofInt 0
  { v := y, dx := z, dy := Ball48.ofInt 1, dz := z }

def AD3.varZ (w : Ball48) : AD3 :=
  let z := Ball48.ofInt 0
  { v := w, dx := z, dy := z, dz := Ball48.ofInt 1 }

def AD3.add (a b : AD3) : AD3 :=
  { v := Ball48.add a.v b.v, dx := Ball48.add a.dx b.dx, dy := Ball48.add a.dy b.dy, dz := Ball48.add a.dz b.dz }

def AD3.sub (a b : AD3) : AD3 :=
  { v := Ball48.sub a.v b.v, dx := Ball48.sub a.dx b.dx, dy := Ball48.sub a.dy b.dy, dz := Ball48.sub a.dz b.dz }

def AD3.neg (a : AD3) : AD3 :=
  { v := Ball48.neg a.v, dx := Ball48.neg a.dx, dy := Ball48.neg a.dy, dz := Ball48.neg a.dz }

def AD3.mul (a b : AD3) : AD3 :=
  { v  := Ball48.mul a.v b.v
   , dx := Ball48.add (Ball48.mul a.dx b.v) (Ball48.mul a.v b.dx)
   , dy := Ball48.add (Ball48.mul a.dy b.v) (Ball48.mul a.v b.dy)
   , dz := Ball48.add (Ball48.mul a.dz b.v) (Ball48.mul a.v b.dz) }

def AD3.sq (a : AD3) : AD3 :=
  let twoV := Ball48.mul (Ball48.ofInt 2) a.v
  { v := Ball48.sq a.v, dx := Ball48.mul twoV a.dx, dy := Ball48.mul twoV a.dy, dz := Ball48.mul twoV a.dz }

def AD3.inv (a : AD3) : AD3 :=
  let iv := ballInv a.v
  let negIv2 := Ball48.neg (Ball48.sq iv)
  { v := iv, dx := Ball48.mul negIv2 a.dx, dy := Ball48.mul negIv2 a.dy, dz := Ball48.mul negIv2 a.dz }

def AD3.div (a b : AD3) : AD3 := AD3.mul a (AD3.inv b)

def AD3.sqrt (a : AD3) : AD3 :=
  let sv := Ball48.sqrt a.v
  let inv2s := ballInv (Ball48.mul (Ball48.ofInt 2) sv)
  { v := sv, dx := Ball48.mul inv2s a.dx, dy := Ball48.mul inv2s a.dy, dz := Ball48.mul inv2s a.dz }

def mvf3Pos (valC : Ball48) (valAd : AD3) (dxRad dyRad dzRad : Ball48) : Bool :=
  if !valC.isPos then false
  else
    let err := Ball48.add (Ball48.add (Ball48.mul (ballAbs valAd.dx) dxRad)
                                      (Ball48.mul (ballAbs valAd.dy) dyRad))
                          (Ball48.mul (ballAbs valAd.dz) dzRad)
    (Ball48.sub valC err).isPos

/-! ### Cell Parameters & Scalar Functions -/

structure CellParams where
  rhoLo  : Ball48
  rhoHi  : Ball48
  rhoBox : Ball48
  LG     : Ball48
  UG     : Ball48
  VG     : Ball48
  g0     : Ball48
  alpha  : Ball48
  Lambda : Ball48
  mu     : Ball48
  coefs  : List Ball48

def rOfRho (rho : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  Ball48.sqrt (Ball48.add one (Ball48.sqrt (Ball48.sub one (Ball48.sq rho))))

def psi0OfRho (rho : Ball48) : Ball48 :=
  Ball48.sub (rOfRho rho) (Ball48.ofInt 1)

def GMidBall (p LG UG VG : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  let two := Ball48.ofInt 2
  let om := Ball48.sub one p
  let s1p := Ball48.sub (Ball48.add (Ball48.sqrt p) (Ball48.sqrt om)) one
  let h := Ball48.mul two (Ball48.sqrt (Ball48.mul p om))
  let lam := Ball48.add LG (Ball48.mul h (Ball48.add UG (Ball48.mul h VG)))
  let num := Ball48.add one (ballDiv (Ball48.sub (Ball48.mul two p) one) (Ball48.add one (Ball48.mul h lam)))
  Ball48.mul s1p num

def RMidB (y LG UG VG : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  let two := Ball48.ofInt 2
  let gamma := Ball48.sqrt (Ball48.sub one (Ball48.sq y))
  let h := Ball48.mul (Ball48.mul two y) gamma
  let lam := Ball48.add LG (Ball48.mul h (Ball48.add UG (Ball48.mul h VG)))
  let ay := Ball48.sub one (ballDiv y (Ball48.add one gamma))
  Ball48.mul (Ball48.mul (Ball48.mul (Ball48.mul two gamma) ay) (Ball48.add gamma (Ball48.mul y lam)))
             (ballInv (Ball48.add one (Ball48.mul h lam)))

def MMidB (y LG UG VG : Ball48) : Ball48 :=
  let one := Ball48.ofInt 1
  let two := Ball48.ofInt 2
  let four := Ball48.ofInt 4
  let y2 := Ball48.sq y
  let gamma2 := Ball48.sub one y2
  let gamma := Ball48.sqrt gamma2
  let opg := Ball48.add one gamma
  let h := Ball48.mul (Ball48.mul two y) gamma
  let lam := Ball48.add LG (Ball48.mul h (Ball48.add UG (Ball48.mul h VG)))
  let eta := ballInv (Ball48.add one (Ball48.mul h lam))
  let term := Ball48.add
    (Ball48.add
      (Ball48.sub
        (Ball48.add (Ball48.ofInt (-2)) (ballDiv (Ball48.mul (Ball48.mul two LG) y) opg))
        (Ball48.mul (Ball48.mul four gamma2) (Ball48.add UG (Ball48.mul (Ball48.mul (Ball48.mul two VG) y) gamma))))
      (ballDiv (Ball48.mul two (Ball48.add y (Ball48.mul gamma lam))) opg))
    (Ball48.mul (Ball48.mul (Ball48.mul four LG) gamma) lam)
  Ball48.mul eta term

def RMidA (y LG UG VG : AD3) : AD3 :=
  let one := AD3.const (Ball48.ofInt 1)
  let two := AD3.const (Ball48.ofInt 2)
  let gamma := AD3.sqrt (AD3.sub one (AD3.sq y))
  let h := AD3.mul (AD3.mul two y) gamma
  let lam := AD3.add LG (AD3.mul h (AD3.add UG (AD3.mul h VG)))
  let ay := AD3.sub one (AD3.div y (AD3.add one gamma))
  AD3.mul (AD3.mul (AD3.mul (AD3.mul two gamma) ay) (AD3.add gamma (AD3.mul y lam)))
          (AD3.inv (AD3.add one (AD3.mul h lam)))

def MMidA (y LG UG VG : AD3) : AD3 :=
  let one := AD3.const (Ball48.ofInt 1)
  let two := AD3.const (Ball48.ofInt 2)
  let four := AD3.const (Ball48.ofInt 4)
  let y2 := AD3.sq y
  let gamma2 := AD3.sub one y2
  let gamma := AD3.sqrt gamma2
  let opg := AD3.add one gamma
  let h := AD3.mul (AD3.mul two y) gamma
  let lam := AD3.add LG (AD3.mul h (AD3.add UG (AD3.mul h VG)))
  let eta := AD3.inv (AD3.add one (AD3.mul h lam))
  let term := AD3.add
    (AD3.add
      (AD3.sub
        (AD3.add (AD3.const (Ball48.ofInt (-2))) (AD3.div (AD3.mul (AD3.mul two LG) y) opg))
        (AD3.mul (AD3.mul four gamma2) (AD3.add UG (AD3.mul (AD3.mul (AD3.mul two VG) y) gamma))))
      (AD3.div (AD3.mul two (AD3.add y (AD3.mul gamma lam))) opg))
    (AD3.mul (AD3.mul (AD3.mul four LG) gamma) lam)
  AD3.mul eta term

/-! ### 7-Tuple & 3-Tuple Divided-Difference Algebras (Ball48 & AD3) -/

structure BT7B where
  c0 : Ball48
  c1 : Ball48
  c2 : Ball48
  c01 : Ball48
  c02 : Ball48
  c12 : Ball48
  c012 : Ball48

def BT7B.const (v : Ball48) : BT7B :=
  let z := Ball48.ofInt 0
  { c0 := v, c1 := v, c2 := v, c01 := z, c02 := z, c12 := z, c012 := z }

def BT7B.add (a b : BT7B) : BT7B :=
  { c0 := Ball48.add a.c0 b.c0, c1 := Ball48.add a.c1 b.c1, c2 := Ball48.add a.c2 b.c2
   , c01 := Ball48.add a.c01 b.c01, c02 := Ball48.add a.c02 b.c02, c12 := Ball48.add a.c12 b.c12
   , c012 := Ball48.add a.c012 b.c012 }

def BT7B.sub (a b : BT7B) : BT7B :=
  { c0 := Ball48.sub a.c0 b.c0, c1 := Ball48.sub a.c1 b.c1, c2 := Ball48.sub a.c2 b.c2
   , c01 := Ball48.sub a.c01 b.c01, c02 := Ball48.sub a.c02 b.c02, c12 := Ball48.sub a.c12 b.c12
   , c012 := Ball48.sub a.c012 b.c012 }

def BT7B.scale (a : BT7B) (s : Ball48) : BT7B :=
  { c0 := Ball48.mul a.c0 s, c1 := Ball48.mul a.c1 s, c2 := Ball48.mul a.c2 s
   , c01 := Ball48.mul a.c01 s, c02 := Ball48.mul a.c02 s, c12 := Ball48.mul a.c12 s
   , c012 := Ball48.mul a.c012 s }

def BT7B.mul (a b : BT7B) : BT7B :=
  { c0 := Ball48.mul a.c0 b.c0, c1 := Ball48.mul a.c1 b.c1, c2 := Ball48.mul a.c2 b.c2
   , c01 := Ball48.add (Ball48.mul a.c0 b.c01) (Ball48.mul a.c01 b.c1)
   , c02 := Ball48.add (Ball48.mul a.c0 b.c02) (Ball48.mul a.c02 b.c2)
   , c12 := Ball48.add (Ball48.mul a.c1 b.c12) (Ball48.mul a.c12 b.c2)
   , c012 := Ball48.add (Ball48.add (Ball48.mul a.c0 b.c012) (Ball48.mul a.c01 b.c12)) (Ball48.mul a.c012 b.c2) }

def BT7B.inv (c : BT7B) : BT7B :=
  let i0 := ballInv c.c0; let i1 := ballInv c.c1; let i2 := ballInv c.c2
  let i01 := Ball48.mul (Ball48.mul (Ball48.neg c.c01) i0) i1
  let i02 := Ball48.mul (Ball48.mul (Ball48.neg c.c02) i0) i2
  let i12 := Ball48.mul (Ball48.mul (Ball48.neg c.c12) i1) i2
  let i012 := Ball48.mul (Ball48.neg i0) (Ball48.add (Ball48.mul c.c01 i12) (Ball48.mul c.c012 i2))
  { c0 := i0, c1 := i1, c2 := i2, c01 := i01, c02 := i02, c12 := i12, c012 := i012 }

def BT7B.sqrt (c : BT7B) : BT7B :=
  let s0 := Ball48.sqrt c.c0; let s1 := Ball48.sqrt c.c1; let s2 := Ball48.sqrt c.c2
  let s01 := ballDiv c.c01 (Ball48.add s0 s1)
  let s02 := ballDiv c.c02 (Ball48.add s0 s2)
  let s12 := ballDiv c.c12 (Ball48.add s1 s2)
  let s012 := ballDiv (Ball48.sub c.c012 (Ball48.mul s01 s12)) (Ball48.add s0 s2)
  { c0 := s0, c1 := s1, c2 := s2, c01 := s01, c02 := s02, c12 := s12, c012 := s012 }

def bt7BMidM (y : BT7B) (LG UG VG : Ball48) : BT7B :=
  let one := BT7B.const (Ball48.ofInt 1)
  let y2 := BT7B.mul y y
  let gamma2 := BT7B.sub one y2
  let gamma := BT7B.sqrt gamma2
  let inv1pg := BT7B.inv (BT7B.add one gamma)
  let h := BT7B.scale (BT7B.mul y gamma) (Ball48.ofInt 2)
  let h2 := BT7B.mul h h
  let lam := BT7B.add (BT7B.const LG) (BT7B.add (BT7B.scale h UG) (BT7B.scale h2 VG))
  let eta := BT7B.inv (BT7B.add one (BT7B.mul h lam))
  let yGlam := BT7B.add y (BT7B.mul gamma lam)
  let u2vyg := BT7B.add (BT7B.const UG) (BT7B.scale (BT7B.mul y gamma) (Ball48.mul (Ball48.ofInt 2) VG))
  let term := BT7B.add (BT7B.const (Ball48.ofInt (-2)))
    (BT7B.add (BT7B.scale (BT7B.mul y inv1pg) (Ball48.mul (Ball48.ofInt 2) LG))
      (BT7B.add (BT7B.scale (BT7B.mul gamma2 u2vyg) (Ball48.ofInt (-4)))
        (BT7B.add (BT7B.scale (BT7B.mul yGlam inv1pg) (Ball48.ofInt 2))
                  (BT7B.scale (BT7B.mul gamma lam) (Ball48.mul (Ball48.ofInt 4) LG)))))
  BT7B.mul eta term

def bt7BMidR (y : BT7B) (LG UG VG : Ball48) : BT7B :=
  let one := BT7B.const (Ball48.ofInt 1)
  let y2 := BT7B.mul y y
  let gamma := BT7B.sqrt (BT7B.sub one y2)
  let inv1pg := BT7B.inv (BT7B.add one gamma)
  let ay := BT7B.sub one (BT7B.mul y inv1pg)
  let h := BT7B.scale (BT7B.mul y gamma) (Ball48.ofInt 2)
  let h2 := BT7B.mul h h
  let lam := BT7B.add (BT7B.const LG) (BT7B.add (BT7B.scale h UG) (BT7B.scale h2 VG))
  let eta := BT7B.inv (BT7B.add one (BT7B.mul h lam))
  BT7B.scale (BT7B.mul gamma (BT7B.mul ay (BT7B.mul (BT7B.add gamma (BT7B.mul y lam)) eta))) (Ball48.ofInt 2)

structure BT7A where
  c0 : AD3
  c1 : AD3
  c2 : AD3
  c01 : AD3
  c02 : AD3
  c12 : AD3
  c012 : AD3

def BT7A.const (v : AD3) : BT7A :=
  let z := AD3.const (Ball48.ofInt 0)
  { c0 := v, c1 := v, c2 := v, c01 := z, c02 := z, c12 := z, c012 := z }

def BT7A.add (a b : BT7A) : BT7A :=
  { c0 := AD3.add a.c0 b.c0, c1 := AD3.add a.c1 b.c1, c2 := AD3.add a.c2 b.c2
   , c01 := AD3.add a.c01 b.c01, c02 := AD3.add a.c02 b.c02, c12 := AD3.add a.c12 b.c12
   , c012 := AD3.add a.c012 b.c012 }

def BT7A.sub (a b : BT7A) : BT7A :=
  { c0 := AD3.sub a.c0 b.c0, c1 := AD3.sub a.c1 b.c1, c2 := AD3.sub a.c2 b.c2
   , c01 := AD3.sub a.c01 b.c01, c02 := AD3.sub a.c02 b.c02, c12 := AD3.sub a.c12 b.c12
   , c012 := AD3.sub a.c012 b.c012 }

def BT7A.scale (a : BT7A) (s : AD3) : BT7A :=
  { c0 := AD3.mul a.c0 s, c1 := AD3.mul a.c1 s, c2 := AD3.mul a.c2 s
   , c01 := AD3.mul a.c01 s, c02 := AD3.mul a.c02 s, c12 := AD3.mul a.c12 s
   , c012 := AD3.mul a.c012 s }

def BT7A.mul (a b : BT7A) : BT7A :=
  { c0 := AD3.mul a.c0 b.c0, c1 := AD3.mul a.c1 b.c1, c2 := AD3.mul a.c2 b.c2
   , c01 := AD3.add (AD3.mul a.c0 b.c01) (AD3.mul a.c01 b.c1)
   , c02 := AD3.add (AD3.mul a.c0 b.c02) (AD3.mul a.c02 b.c2)
   , c12 := AD3.add (AD3.mul a.c1 b.c12) (AD3.mul a.c12 b.c2)
   , c012 := AD3.add (AD3.add (AD3.mul a.c0 b.c012) (AD3.mul a.c01 b.c12)) (AD3.mul a.c012 b.c2) }

def BT7A.inv (c : BT7A) : BT7A :=
  let i0 := AD3.inv c.c0; let i1 := AD3.inv c.c1; let i2 := AD3.inv c.c2
  let i01 := AD3.mul (AD3.mul (AD3.neg c.c01) i0) i1
  let i02 := AD3.mul (AD3.mul (AD3.neg c.c02) i0) i2
  let i12 := AD3.mul (AD3.mul (AD3.neg c.c12) i1) i2
  let i012 := AD3.mul (AD3.neg i0) (AD3.add (AD3.mul c.c01 i12) (AD3.mul c.c012 i2))
  { c0 := i0, c1 := i1, c2 := i2, c01 := i01, c02 := i02, c12 := i12, c012 := i012 }

def BT7A.sqrt (c : BT7A) : BT7A :=
  let s0 := AD3.sqrt c.c0; let s1 := AD3.sqrt c.c1; let s2 := AD3.sqrt c.c2
  let s01 := AD3.div c.c01 (AD3.add s0 s1)
  let s02 := AD3.div c.c02 (AD3.add s0 s2)
  let s12 := AD3.div c.c12 (AD3.add s1 s2)
  let s012 := AD3.div (AD3.sub c.c012 (AD3.mul s01 s12)) (AD3.add s0 s2)
  { c0 := s0, c1 := s1, c2 := s2, c01 := s01, c02 := s02, c12 := s12, c012 := s012 }

def bt7AMidM (y : BT7A) (LG UG VG : AD3) : BT7A :=
  let one := BT7A.const (AD3.const (Ball48.ofInt 1))
  let y2 := BT7A.mul y y
  let gamma2 := BT7A.sub one y2
  let gamma := BT7A.sqrt gamma2
  let inv1pg := BT7A.inv (BT7A.add one gamma)
  let h := BT7A.scale (BT7A.mul y gamma) (AD3.const (Ball48.ofInt 2))
  let h2 := BT7A.mul h h
  let lam := BT7A.add (BT7A.const LG) (BT7A.add (BT7A.scale h UG) (BT7A.scale h2 VG))
  let eta := BT7A.inv (BT7A.add one (BT7A.mul h lam))
  let yGlam := BT7A.add y (BT7A.mul gamma lam)
  let u2vyg := BT7A.add (BT7A.const UG) (BT7A.scale (BT7A.mul y gamma) (AD3.mul (AD3.const (Ball48.ofInt 2)) VG))
  let term := BT7A.add (BT7A.const (AD3.const (Ball48.ofInt (-2))))
    (BT7A.add (BT7A.scale (BT7A.mul y inv1pg) (AD3.mul (AD3.const (Ball48.ofInt 2)) LG))
      (BT7A.add (BT7A.scale (BT7A.mul gamma2 u2vyg) (AD3.const (Ball48.ofInt (-4))))
        (BT7A.add (BT7A.scale (BT7A.mul yGlam inv1pg) (AD3.const (Ball48.ofInt 2)))
                  (BT7A.scale (BT7A.mul gamma lam) (AD3.mul (AD3.const (Ball48.ofInt 4)) LG)))))
  BT7A.mul eta term

def bt7AMidR (y : BT7A) (LG UG VG : AD3) : BT7A :=
  let one := BT7A.const (AD3.const (Ball48.ofInt 1))
  let y2 := BT7A.mul y y
  let gamma := BT7A.sqrt (BT7A.sub one y2)
  let inv1pg := BT7A.inv (BT7A.add one gamma)
  let ay := BT7A.sub one (BT7A.mul y inv1pg)
  let h := BT7A.scale (BT7A.mul y gamma) (AD3.const (Ball48.ofInt 2))
  let h2 := BT7A.mul h h
  let lam := BT7A.add (BT7A.const LG) (BT7A.add (BT7A.scale h UG) (BT7A.scale h2 VG))
  let eta := BT7A.inv (BT7A.add one (BT7A.mul h lam))
  BT7A.scale (BT7A.mul gamma (BT7A.mul ay (BT7A.mul (BT7A.add gamma (BT7A.mul y lam)) eta))) (AD3.const (Ball48.ofInt 2))

structure BT3B where
  c0 : Ball48
  c1 : Ball48
  c01 : Ball48

def BT3B.const (v : Ball48) : BT3B := { c0 := v, c1 := v, c01 := Ball48.ofInt 0 }
def BT3B.add (a b : BT3B) : BT3B := { c0 := Ball48.add a.c0 b.c0, c1 := Ball48.add a.c1 b.c1, c01 := Ball48.add a.c01 b.c01 }
def BT3B.sub (a b : BT3B) : BT3B := { c0 := Ball48.sub a.c0 b.c0, c1 := Ball48.sub a.c1 b.c1, c01 := Ball48.sub a.c01 b.c01 }
def BT3B.scale (a : BT3B) (s : Ball48) : BT3B := { c0 := Ball48.mul a.c0 s, c1 := Ball48.mul a.c1 s, c01 := Ball48.mul a.c01 s }
def BT3B.mul (a b : BT3B) : BT3B := { c0 := Ball48.mul a.c0 b.c0, c1 := Ball48.mul a.c1 b.c1, c01 := Ball48.add (Ball48.mul a.c0 b.c01) (Ball48.mul a.c01 b.c1) }
def BT3B.inv (c : BT3B) : BT3B :=
  let i0 := ballInv c.c0; let i1 := ballInv c.c1
  { c0 := i0, c1 := i1, c01 := Ball48.mul (Ball48.mul (Ball48.neg c.c01) i0) i1 }
def BT3B.sqrt (c : BT3B) : BT3B :=
  let s0 := Ball48.sqrt c.c0; let s1 := Ball48.sqrt c.c1
  { c0 := s0, c1 := s1, c01 := ballDiv c.c01 (Ball48.add s0 s1) }

def bt3BMidN (y : BT3B) (LG UG VG : Ball48) : BT3B :=
  let one := BT3B.const (Ball48.ofInt 1)
  let gamma := BT3B.sqrt (BT3B.sub one (BT3B.mul y y))
  let inv1pg := BT3B.inv (BT3B.add one gamma)
  let ay := BT3B.sub one (BT3B.mul y inv1pg)
  let h := BT3B.scale (BT3B.mul y gamma) (Ball48.ofInt 2)
  let lam := BT3B.add (BT3B.const LG) (BT3B.add (BT3B.scale h UG) (BT3B.scale (BT3B.mul h h) VG))
  let eta := BT3B.inv (BT3B.add one (BT3B.mul h lam))
  BT3B.scale (BT3B.mul ay (BT3B.mul (BT3B.add y (BT3B.mul gamma lam)) eta)) (Ball48.ofInt 2)

def bt3BMidR (y : BT3B) (LG UG VG : Ball48) : BT3B :=
  let one := BT3B.const (Ball48.ofInt 1)
  let gamma := BT3B.sqrt (BT3B.sub one (BT3B.mul y y))
  let inv1pg := BT3B.inv (BT3B.add one gamma)
  let ay := BT3B.sub one (BT3B.mul y inv1pg)
  let h := BT3B.scale (BT3B.mul y gamma) (Ball48.ofInt 2)
  let lam := BT3B.add (BT3B.const LG) (BT3B.add (BT3B.scale h UG) (BT3B.scale (BT3B.mul h h) VG))
  let eta := BT3B.inv (BT3B.add one (BT3B.mul h lam))
  BT3B.scale (BT3B.mul gamma (BT3B.mul ay (BT3B.mul (BT3B.add gamma (BT3B.mul y lam)) eta))) (Ball48.ofInt 2)

structure BT3A where
  c0 : AD3
  c1 : AD3
  c01 : AD3

def BT3A.const (v : AD3) : BT3A := { c0 := v, c1 := v, c01 := AD3.const (Ball48.ofInt 0) }
def BT3A.add (a b : BT3A) : BT3A := { c0 := AD3.add a.c0 b.c0, c1 := AD3.add a.c1 b.c1, c01 := AD3.add a.c01 b.c01 }
def BT3A.sub (a b : BT3A) : BT3A := { c0 := AD3.sub a.c0 b.c0, c1 := AD3.sub a.c1 b.c1, c01 := AD3.sub a.c01 b.c01 }
def BT3A.scale (a : BT3A) (s : AD3) : BT3A := { c0 := AD3.mul a.c0 s, c1 := AD3.mul a.c1 s, c01 := AD3.mul a.c01 s }
def BT3A.mul (a b : BT3A) : BT3A := { c0 := AD3.mul a.c0 b.c0, c1 := AD3.mul a.c1 b.c1, c01 := AD3.add (AD3.mul a.c0 b.c01) (AD3.mul a.c01 b.c1) }
def BT3A.inv (c : BT3A) : BT3A :=
  let i0 := AD3.inv c.c0; let i1 := AD3.inv c.c1
  { c0 := i0, c1 := i1, c01 := AD3.mul (AD3.mul (AD3.neg c.c01) i0) i1 }
def BT3A.sqrt (c : BT3A) : BT3A :=
  let s0 := AD3.sqrt c.c0; let s1 := AD3.sqrt c.c1
  { c0 := s0, c1 := s1, c01 := AD3.div c.c01 (AD3.add s0 s1) }

def bt3AMidN (y : BT3A) (LG UG VG : AD3) : BT3A :=
  let one := BT3A.const (AD3.const (Ball48.ofInt 1))
  let gamma := BT3A.sqrt (BT3A.sub one (BT3A.mul y y))
  let inv1pg := BT3A.inv (BT3A.add one gamma)
  let ay := BT3A.sub one (BT3A.mul y inv1pg)
  let h := BT3A.scale (BT3A.mul y gamma) (AD3.const (Ball48.ofInt 2))
  let lam := BT3A.add (BT3A.const LG) (BT3A.add (BT3A.scale h UG) (BT3A.scale (BT3A.mul h h) VG))
  let eta := BT3A.inv (BT3A.add one (BT3A.mul h lam))
  BT3A.scale (BT3A.mul ay (BT3A.mul (BT3A.add y (BT3A.mul gamma lam)) eta)) (AD3.const (Ball48.ofInt 2))

def bt3AMidR (y : BT3A) (LG UG VG : AD3) : BT3A :=
  let one := BT3A.const (AD3.const (Ball48.ofInt 1))
  let gamma := BT3A.sqrt (BT3A.sub one (BT3A.mul y y))
  let inv1pg := BT3A.inv (BT3A.add one gamma)
  let ay := BT3A.sub one (BT3A.mul y inv1pg)
  let h := BT3A.scale (BT3A.mul y gamma) (AD3.const (Ball48.ofInt 2))
  let lam := BT3A.add (BT3A.const LG) (BT3A.add (BT3A.scale h UG) (BT3A.scale (BT3A.mul h h) VG))
  let eta := BT3A.inv (BT3A.add one (BT3A.mul h lam))
  BT3A.scale (BT3A.mul gamma (BT3A.mul ay (BT3A.mul (BT3A.add gamma (BT3A.mul y lam)) eta))) (AD3.const (Ball48.ofInt 2))

/-! ### Predicates: S6 (lam > 0), S5, S2, S4, Conj39, S3, S1 Cases 1-3 -/

def predLamPos (cell : CellParams) (h : Ball48) : Bool :=
  (Ball48.add cell.LG (Ball48.mul h (Ball48.add cell.UG (Ball48.mul h cell.VG)))).isPos

def predS5 (cell : CellParams) (alphaGeHalf : Bool) : Bool :=
  let one := Ball48.ofInt 1
  let rHi := rOfRho cell.rhoLo
  let sStar := Ball48.sub (Ball48.sq rHi) one
  let aMax := if alphaGeHalf then cell.alpha else Ball48.sub one cell.alpha
  let gap := Ball48.sub (Ball48.mul cell.LG (Ball48.sub cell.Lambda aMax))
                        (Ball48.mul sStar (Ball48.sqrt (Ball48.mul cell.Lambda cell.mu)))
  gap.isPos

def hornerBall (cs : List Ball48) (x : Ball48) : Ball48 :=
  cs.foldr (fun c acc => Ball48.add (Ball48.mul acc x) c) (Ball48.ofInt 0)

def predS2 (cell : CellParams) (m : Ball48) : Bool :=
  (hornerBall (Ball48.ofInt 1 :: cell.coefs) m).isPos

def mono3List : List (List Nat × Int × Nat) :=
[
  ([0, 0, 0, 0, 0, 0, 0, 1], (-3), 4),
  ([0, 0, 0, 1, 0, 0, 0, 1], (-1), 2),
  ([0, 0, 0, 0, 0, 1, 0, 1], (-1), 2),
  ([0, 0, 0, 1, 0, 1, 0, 1], (-1), 4),
  ([0, 0, 0, 0, 0, 0, 1, 1], (-1), 2),
  ([0, 0, 0, 1, 0, 0, 1, 1], (-1), 4),
  ([0, 0, 0, 0, 0, 1, 1, 1], (-1), 4),
  ([0, 0, 0, 1, 0, 1, 1, 1], 0, 1),
  ([0, 1, 0, 1, 0, 1, 1, 1], 1, 4),
  ([0, 0, 1, 1, 0, 1, 1, 1], 1, 4),
  ([0, 1, 1, 1, 0, 1, 1, 1], 1, 2),
  ([0, 0, 0, 1, 1, 1, 1, 1], 1, 4),
  ([0, 1, 0, 1, 1, 1, 1, 1], 1, 2),
  ([0, 0, 1, 1, 1, 1, 1, 1], 1, 2),
  ([0, 1, 1, 1, 1, 1, 1, 1], 3, 4)
]

def butterflyStep (p d : Ball48) (stride : Nat) (vals : Array Ball48) : Array Ball48 :=
  Id.run do
    let mut nxt := vals
    let mut base := 0
    while base < 8 do
      let mut off := 0
      while off < stride do
        let av := vals[base + off]!
        let bv := vals[base + off + stride]!
        nxt := nxt.set! (base + off) (Ball48.add (Ball48.mul p av) (Ball48.mul d bv))
        nxt := nxt.set! (base + off + stride) (Ball48.add (Ball48.mul d av) (Ball48.mul p bv))
        off := off + 1
      base := base + 2 * stride
    return nxt

def predS4 (cell : CellParams) (rho : Ball48) : Bool :=
  let one := Ball48.ofInt 1
  let half := Ball48.ofRat 1 2
  let p := Ball48.mul half (Ball48.add one rho)
  let d := Ball48.mul half (Ball48.sub one rho)
  let psi0 := psi0OfRho rho
  let pCoefs := one :: cell.coefs
  mono3List.all fun (g, mn, md) =>
    let v0 := (g.map fun b => Ball48.ofInt (Int.ofNat b)).toArray
    let v1 := butterflyStep p d 1 v0
    let v2 := butterflyStep p d 2 v1
    let v3 := butterflyStep p d 4 v2
    let sumG := v3.foldl (fun acc v => Ball48.add acc (GMidBall v cell.LG cell.UG cell.VG)) (Ball48.ofInt 0)
    let eg := Ball48.mul (Ball48.ofRat 1 8) sumG
    let mB := Ball48.ofRat mn md
    let phat := hornerBall pCoefs mB
    let bhat := Ball48.mul (Ball48.sub one (Ball48.sq mB)) phat
    (Ball48.sub eg (Ball48.mul psi0 bhat)).isPos

def evenCoefs : List Ball48 → List Ball48
  | [] => []
  | [_] => []
  | _ :: e :: rest => e :: evenCoefs rest

def buildQCoefs (ce : List Ball48) : List Ball48 :=
  let rec go : List Ball48 → List Ball48
    | [] => []
    | [last] => [last]
    | a :: b :: rest => Ball48.sub a b :: go (b :: rest)
  match ce with
  | [] => []
  | c2 :: _ => Ball48.sub (Ball48.ofInt 1) c2 :: go ce

def predConj39 (cell : CellParams) (w : Ball48) : Bool :=
  let one := Ball48.ofInt 1
  let psi0 := psi0OfRho cell.rhoBox
  let u := Ball48.sub one (Ball48.sq w)
  let qVal := hornerBall (buildQCoefs (evenCoefs cell.coefs)) u
  let opw := Ball48.add one w
  let denomFac := Ball48.mul opw (Ball48.add (Ball48.sqrt (Ball48.ofInt 2)) (Ball48.sqrt opw))
  (Ball48.sub one (Ball48.mul (Ball48.mul psi0 qVal) denomFac)).isPos

/-! ### S3 Taylor-Shifted 2D AD (using AD3 with dz = 0) -/

def buildBCoefs (coefs : List Ball48) : Array Ball48 :=
  Id.run do
    let p := (Ball48.ofInt 1 :: coefs).toArray
    let n := p.size
    let mut b := Array.replicate (n + 2) (Ball48.ofInt 0)
    for i in [:n] do
      b := b.set! i (Ball48.add b[i]! p[i]!)
      b := b.set! (i + 2) (Ball48.sub b[i + 2]! p[i]!)
    return b

def taylorShiftPoly (coefs : Array Ball48) (mc : Ball48) : Array Ball48 :=
  Id.run do
    let n := coefs.size
    let mut a := coefs
    for k in [:n] do
      let mut i := n - 2
      while i >= k do
        a := a.set! i (Ball48.add a[i]! (Ball48.mul a[i + 1]! mc))
        if i == 0 then break
        i := i - 1
    return a

def hornerAD3 (tCoefs : Array Ball48) (hAd : AD3) : AD3 :=
  Id.run do
    let mut acc := AD3.const (Ball48.ofInt 0)
    let n := tCoefs.size
    let mut i := n
    while i > 0 do
      i := i - 1
      acc := AD3.add (AD3.mul acc hAd) (AD3.const tCoefs[i]!)
    return acc

def evalS3TaylorAD (cell : CellParams) (trapId : Nat) (rB m t : Ball48) (isCenter : Bool) : AD3 × AD3 :=
  Id.run do
    let one := Ball48.ofInt 1
    let z0 := Ball48.ofInt 0
    let mc := ballCenter m
    let hVal := if isCenter then z0 else { mid := O48, rad := m.rad, ok := true }
    let hAd : AD3 := { v := hVal, dx := if isCenter then z0 else one, dy := z0, dz := z0 }
    let mAd : AD3 := { v := if isCenter then mc else m, dx := if isCenter then z0 else one, dy := z0, dz := z0 }
    let tAd : AD3 := { v := if isCenter then ballCenter t else t, dx := z0, dy := if isCenter then z0 else one, dz := z0 }
    let b4m :=
      if trapId == 0 then AD3.add (AD3.const one) mAd
      else if trapId == 1 then AD3.add (AD3.const (Ball48.ofRat 9 16)) (AD3.mul mAd (AD3.const (Ball48.ofRat 1 2)))
      else if trapId == 2 then AD3.const (Ball48.ofRat 3 8)
      else if trapId == 3 then AD3.sub (AD3.const (Ball48.ofRat 9 16)) (AD3.mul mAd (AD3.const (Ball48.ofRat 1 2)))
      else AD3.sub (AD3.const one) mAd
    let xAd := AD3.mul tAd b4m
    let tb := taylorShiftPoly (buildBCoefs cell.coefs) mc
    let bhat := hornerAD3 tb hAd
    let mut cmid := AD3.const z0
    let mut amid := AD3.const z0
    let x2Ad := AD3.sq xAd
    let mut cur := tb
    let mut xOdd := AD3.const one
    let mut xEven := AD3.const one
    let lenTb := tb.size
    for k in [1:lenTb] do
      let mut nxt : Array Ball48 := #[]
      for idx in [1:cur.size] do
        nxt := nxt.push (Ball48.mul cur[idx]! (Ball48.ofRat (Int.ofNat idx) k))
      cur := nxt
      let val := hornerAD3 cur hAd
      if k % 2 == 1 then
        cmid := AD3.add cmid (AD3.mul val xOdd)
        xOdd := AD3.mul xOdd x2Ad
      else
        amid := AD3.sub amid (AD3.mul val xEven)
        xEven := AD3.mul xEven x2Ad
    let qAd := AD3.add
      (AD3.add bhat (AD3.mul (AD3.mul xAd cmid) (AD3.const (Ball48.sub (Ball48.mul (Ball48.ofInt 2) cell.alpha) one))))
      (AD3.mul (AD3.mul x2Ad amid) (AD3.const (Ball48.sub cell.Lambda one)))
    let lhs := AD3.mul amid qAd
    let kVal := ballDiv (Ball48.sub rB one) cell.LG
    let lin := AD3.sub (AD3.const one) (AD3.mul cmid (AD3.const kVal))
    let rhs := AD3.mul (AD3.sq lin) (AD3.const (Ball48.mul cell.mu (Ball48.sq (Ball48.add one rB))))
    return (lin, AD3.sub rhs lhs)

def predS3Trap (cell : CellParams) (trapId : Nat) (rLo rHi m t : Ball48) : Bool :=
  let dm := ballRadNonneg m.rad
  let dt := ballRadNonneg t.rad
  let z0 := Ball48.ofInt 0
  let chk (rB : Ball48) : Bool :=
    let (linC, gapC) := evalS3TaylorAD cell trapId rB m t true
    if !(Bool.and linC.v.isPos gapC.v.isPos) then false
    else
      let (linB, gapB) := evalS3TaylorAD cell trapId rB m t false
      Bool.and (mvf3Pos linC.v linB dm dt z0) (mvf3Pos gapC.v gapB dm dt z0)
  Bool.and (chk rLo) (chk rHi)

/-! ### S1 Cases 1, 2, 3 (Ball48 midpoint + AD3 Mean-Value Form) -/

def s1NodesB (u d : Ball48) : BT7B × BT7B × BT7B × BT7B :=
  let one := Ball48.ofInt 1
  let z0 := Ball48.ofInt 0
  let u2 := Ball48.sq u
  let omU := Ball48.sub one u2
  let w2 := Ball48.add u2 (Ball48.mul d omU)
  let t2 := Ball48.sub one (Ball48.mul d omU)
  let bw : BT7B := { c0 := u2, c1 := w2, c2 := one, c01 := one, c02 := one, c12 := one, c012 := z0 }
  let bt : BT7B := { c0 := u2, c1 := t2, c2 := one, c01 := one, c02 := one, c12 := one, c012 := z0 }
  let sw := Ball48.sqrt w2
  let sw01 := ballInv (Ball48.add u sw)
  let sw02 := ballInv (Ball48.add u one)
  let sw12 := ballInv (Ball48.add sw one)
  let sw012 := Ball48.mul (Ball48.neg (Ball48.mul sw01 sw12)) sw02
  let sbw : BT7B := { c0 := u, c1 := sw, c2 := one, c01 := sw01, c02 := sw02, c12 := sw12, c012 := sw012 }
  let st := Ball48.sqrt t2
  let st01 := ballInv (Ball48.add u st)
  let st12 := ballInv (Ball48.add st one)
  let st012 := Ball48.mul (Ball48.neg (Ball48.mul st01 st12)) sw02
  let sbt : BT7B := { c0 := u, c1 := st, c2 := one, c01 := st01, c02 := sw02, c12 := st12, c012 := st012 }
  (bw, sbw, bt, sbt)

def s1NodesA (u d : AD3) : BT7A × BT7A × BT7A × BT7A :=
  let one := AD3.const (Ball48.ofInt 1)
  let z0 := AD3.const (Ball48.ofInt 0)
  let u2 := AD3.sq u
  let omU := AD3.sub one u2
  let w2 := AD3.add u2 (AD3.mul d omU)
  let t2 := AD3.sub one (AD3.mul d omU)
  let bw : BT7A := { c0 := u2, c1 := w2, c2 := one, c01 := one, c02 := one, c12 := one, c012 := z0 }
  let bt : BT7A := { c0 := u2, c1 := t2, c2 := one, c01 := one, c02 := one, c12 := one, c012 := z0 }
  let sw := AD3.sqrt w2
  let sw01 := AD3.inv (AD3.add u sw)
  let sw02 := AD3.inv (AD3.add u one)
  let sw12 := AD3.inv (AD3.add sw one)
  let sw012 := AD3.mul (AD3.neg (AD3.mul sw01 sw12)) sw02
  let sbw : BT7A := { c0 := u, c1 := sw, c2 := one, c01 := sw01, c02 := sw02, c12 := sw12, c012 := sw012 }
  let st := AD3.sqrt t2
  let st01 := AD3.inv (AD3.add u st)
  let st12 := AD3.inv (AD3.add st one)
  let st012 := AD3.mul (AD3.neg (AD3.mul st01 st12)) sw02
  let sbt : BT7A := { c0 := u, c1 := st, c2 := one, c01 := st01, c02 := sw02, c12 := st12, c012 := st012 }
  (bw, sbw, bt, sbt)

def evalS1Case1B (cell : CellParams) (u v d : Ball48) : Ball48 × Ball48 :=
  let one := Ball48.ofInt 1
  let sRho2 := Ball48.mul (Ball48.mul (Ball48.ofInt 4) d) (Ball48.sub one d)
  let omU := Ball48.sub one (Ball48.sq u)
  let (bw, sbw, bt, sbt) := s1NodesB u d
  let phiW := BT7B.mul (BT7B.mul bw sbw) (bt7BMidM (BT7B.scale sbw v) cell.LG cell.UG cell.VG)
  let phiT := BT7B.mul (BT7B.mul bt sbt) (bt7BMidM (BT7B.scale sbt v) cell.LG cell.UG cell.VG)
  let z1 := Ball48.mul (Ball48.ofRat 1 8) (Ball48.add phiW.c012 phiT.c012)
  let f1 := phiW.c02
  let t1 := Ball48.sub cell.g0 (Ball48.mul v (MMidB v cell.LG cell.UG cell.VG))
  let vu := Ball48.mul v u
  let t0 := Ball48.mul (Ball48.sq u) (Ball48.sub cell.g0 (Ball48.mul vu (MMidB vu cell.LG cell.UG cell.VG)))
  let lamTerm := Ball48.mul (Ball48.mul (Ball48.mul sRho2 v) (Ball48.sq omU)) z1
  let den := Ball48.mul v (Ball48.sq (ballDiv f1 cell.g0))
  let e1 := Ball48.sub
    (Ball48.mul z1 (Ball48.add (Ball48.add (Ball48.mul cell.alpha t1)
                                           (Ball48.mul (Ball48.sub one cell.alpha) t0))
                               (Ball48.mul cell.Lambda lamTerm)))
    (Ball48.mul cell.mu den)
  (z1, e1)

def evalS1Case1A (cell : CellParams) (u v d : AD3) : AD3 × AD3 :=
  let one := AD3.const (Ball48.ofInt 1)
  let LG := AD3.const cell.LG; let UG := AD3.const cell.UG; let VG := AD3.const cell.VG
  let g0 := AD3.const cell.g0; let alpha := AD3.const cell.alpha
  let Lam := AD3.const cell.Lambda; let mu := AD3.const cell.mu
  let sRho2 := AD3.mul (AD3.mul (AD3.const (Ball48.ofInt 4)) d) (AD3.sub one d)
  let omU := AD3.sub one (AD3.sq u)
  let (bw, sbw, bt, sbt) := s1NodesA u d
  let phiW := BT7A.mul (BT7A.mul bw sbw) (bt7AMidM (BT7A.scale sbw v) LG UG VG)
  let phiT := BT7A.mul (BT7A.mul bt sbt) (bt7AMidM (BT7A.scale sbt v) LG UG VG)
  let z1 := AD3.mul (AD3.const (Ball48.ofRat 1 8)) (AD3.add phiW.c012 phiT.c012)
  let f1 := phiW.c02
  let t1 := AD3.sub g0 (AD3.mul v (MMidA v LG UG VG))
  let vu := AD3.mul v u
  let t0 := AD3.mul (AD3.sq u) (AD3.sub g0 (AD3.mul vu (MMidA vu LG UG VG)))
  let lamTerm := AD3.mul (AD3.mul (AD3.mul sRho2 v) (AD3.sq omU)) z1
  let den := AD3.mul v (AD3.sq (AD3.div f1 g0))
  let e1 := AD3.sub
    (AD3.mul z1 (AD3.add (AD3.add (AD3.mul alpha t1)
                                   (AD3.mul (AD3.sub one alpha) t0))
                         (AD3.mul Lam lamTerm)))
    (AD3.mul mu den)
  (z1, e1)

def predS1Case1 (cell : CellParams) (u v d : Ball48) : Bool :=
  let (z1C, e1C) := evalS1Case1B cell (ballCenter u) (ballCenter v) (ballCenter d)
  if !(Bool.and z1C.isPos e1C.isPos) then false
  else
    let (z1A, e1A) := evalS1Case1A cell (AD3.varX u) (AD3.varY v) (AD3.varZ d)
    let du := ballRadNonneg u.rad; let dv := ballRadNonneg v.rad; let dd := ballRadNonneg d.rad
    Bool.and (mvf3Pos z1C z1A du dv dd) (mvf3Pos e1C e1A du dv dd)

def evalS1Case2B (cell : CellParams) (u v d : Ball48) : Ball48 × Ball48 :=
  let one := Ball48.ofInt 1
  let sRho2 := Ball48.mul (Ball48.mul (Ball48.ofInt 4) d) (Ball48.sub one d)
  let omU := Ball48.sub one (Ball48.sq u)
  let (_, sbw, _, sbt) := s1NodesB u d
  let chiW := BT7B.mul sbw (bt7BMidR (BT7B.scale sbw v) cell.LG cell.UG cell.VG)
  let chiT := BT7B.mul sbt (bt7BMidR (BT7B.scale sbt v) cell.LG cell.UG cell.VG)
  let z2 := Ball48.mul (Ball48.ofRat (-1) 8) (Ball48.add chiW.c012 chiT.c012)
  let f2 := chiW.c02
  let t1 := Ball48.mul u (RMidB (Ball48.mul v u) cell.LG cell.UG cell.VG)
  let t0 := RMidB v cell.LG cell.UG cell.VG
  let lamTerm := Ball48.mul (Ball48.mul sRho2 (Ball48.sq omU)) z2
  let den := Ball48.sq (Ball48.add v (ballDiv f2 cell.g0))
  let e2 := Ball48.sub
    (Ball48.mul z2 (Ball48.add (Ball48.add (Ball48.mul cell.alpha t1)
                                           (Ball48.mul (Ball48.sub one cell.alpha) t0))
                               (Ball48.mul cell.Lambda lamTerm)))
    (Ball48.mul cell.mu den)
  (z2, e2)

def evalS1Case2A (cell : CellParams) (u v d : AD3) : AD3 × AD3 :=
  let one := AD3.const (Ball48.ofInt 1)
  let LG := AD3.const cell.LG; let UG := AD3.const cell.UG; let VG := AD3.const cell.VG
  let g0 := AD3.const cell.g0; let alpha := AD3.const cell.alpha
  let Lam := AD3.const cell.Lambda; let mu := AD3.const cell.mu
  let sRho2 := AD3.mul (AD3.mul (AD3.const (Ball48.ofInt 4)) d) (AD3.sub one d)
  let omU := AD3.sub one (AD3.sq u)
  let (_, sbw, _, sbt) := s1NodesA u d
  let chiW := BT7A.mul sbw (bt7AMidR (BT7A.scale sbw v) LG UG VG)
  let chiT := BT7A.mul sbt (bt7AMidR (BT7A.scale sbt v) LG UG VG)
  let z2 := AD3.mul (AD3.const (Ball48.ofRat (-1) 8)) (AD3.add chiW.c012 chiT.c012)
  let f2 := chiW.c02
  let t1 := AD3.mul u (RMidA (AD3.mul v u) LG UG VG)
  let t0 := RMidA v LG UG VG
  let lamTerm := AD3.mul (AD3.mul sRho2 (AD3.sq omU)) z2
  let den := AD3.sq (AD3.add v (AD3.div f2 g0))
  let e2 := AD3.sub
    (AD3.mul z2 (AD3.add (AD3.add (AD3.mul alpha t1)
                                   (AD3.mul (AD3.sub one alpha) t0))
                         (AD3.mul Lam lamTerm)))
    (AD3.mul mu den)
  (z2, e2)

def predS1Case2 (cell : CellParams) (u v d : Ball48) : Bool :=
  let (z2C, e2C) := evalS1Case2B cell (ballCenter u) (ballCenter v) (ballCenter d)
  if !(Bool.and z2C.isPos e2C.isPos) then false
  else
    let (z2A, e2A) := evalS1Case2A cell (AD3.varX u) (AD3.varY v) (AD3.varZ d)
    let du := ballRadNonneg u.rad; let dv := ballRadNonneg v.rad; let dd := ballRadNonneg d.rad
    Bool.and (mvf3Pos z2C z2A du dv dd) (mvf3Pos e2C e2A du dv dd)

def evalS1Case3B (cell : CellParams) (l u d : Ball48) : Ball48 × Ball48 :=
  let one := Ball48.ofInt 1
  let sRho2 := Ball48.mul (Ball48.mul (Ball48.ofInt 4) d) (Ball48.sub one d)
  let l2 := Ball48.sq l; let u2 := Ball48.sq u
  let z3 := Ball48.sub (Ball48.sub one l2) u2
  let lp := Ball48.sqrt (Ball48.add l2 (Ball48.mul d z3))
  let up := Ball48.sqrt (Ball48.add u2 (Ball48.mul d z3))
  let nTup := bt3BMidN { c0 := l, c1 := lp, c01 := one } cell.LG cell.UG cell.VG
  let rTup := bt3BMidR { c0 := u, c1 := up, c01 := one } cell.LG cell.UG cell.VG
  let y3 := Ball48.add (Ball48.add nTup.c1 (ballDiv (Ball48.mul l2 nTup.c01) (Ball48.add l lp)))
                       (ballDiv (Ball48.add rTup.c1 (Ball48.mul u rTup.c01)) (Ball48.add u up))
  let k3 := ballDiv y3 (Ball48.mul (Ball48.mul (Ball48.ofInt 8) (Ball48.sub one d)) z3)
  let t1 := Ball48.mul u rTup.c0
  let t0 := Ball48.mul l2 nTup.c0
  let lamTerm := Ball48.mul (Ball48.mul sRho2 (Ball48.sq z3)) k3
  let theta := Ball48.sub one (ballDiv (Ball48.sub t1 t0) (Ball48.mul cell.g0 z3))
  let e3 := Ball48.sub
    (Ball48.mul k3 (Ball48.add (Ball48.add (Ball48.mul cell.alpha t1)
                                           (Ball48.mul (Ball48.sub one cell.alpha) t0))
                               (Ball48.mul cell.Lambda lamTerm)))
    (Ball48.mul cell.mu (Ball48.sq theta))
  (y3, e3)

def evalS1Case3A (cell : CellParams) (l u d : AD3) : AD3 × AD3 :=
  let one := AD3.const (Ball48.ofInt 1)
  let LG := AD3.const cell.LG; let UG := AD3.const cell.UG; let VG := AD3.const cell.VG
  let g0 := AD3.const cell.g0; let alpha := AD3.const cell.alpha
  let Lam := AD3.const cell.Lambda; let mu := AD3.const cell.mu
  let sRho2 := AD3.mul (AD3.mul (AD3.const (Ball48.ofInt 4)) d) (AD3.sub one d)
  let l2 := AD3.sq l; let u2 := AD3.sq u
  let z3 := AD3.sub (AD3.sub one l2) u2
  let lp := AD3.sqrt (AD3.add l2 (AD3.mul d z3))
  let up := AD3.sqrt (AD3.add u2 (AD3.mul d z3))
  let nTup := bt3AMidN { c0 := l, c1 := lp, c01 := one } LG UG VG
  let rTup := bt3AMidR { c0 := u, c1 := up, c01 := one } LG UG VG
  let y3 := AD3.add (AD3.add nTup.c1 (AD3.div (AD3.mul l2 nTup.c01) (AD3.add l lp)))
                    (AD3.div (AD3.add rTup.c1 (AD3.mul u rTup.c01)) (AD3.add u up))
  let k3 := AD3.div y3 (AD3.mul (AD3.mul (AD3.const (Ball48.ofInt 8)) (AD3.sub one d)) z3)
  let t1 := AD3.mul u rTup.c0
  let t0 := AD3.mul l2 nTup.c0
  let lamTerm := AD3.mul (AD3.mul sRho2 (AD3.sq z3)) k3
  let theta := AD3.sub one (AD3.div (AD3.sub t1 t0) (AD3.mul g0 z3))
  let e3 := AD3.sub
    (AD3.mul k3 (AD3.add (AD3.add (AD3.mul alpha t1)
                                   (AD3.mul (AD3.sub one alpha) t0))
                         (AD3.mul Lam lamTerm)))
    (AD3.mul mu (AD3.sq theta))
  (y3, e3)

def predS1Case3 (cell : CellParams) (l u d : Ball48) : Bool :=
  let (y3C, e3C) := evalS1Case3B cell (ballCenter l) (ballCenter u) (ballCenter d)
  if !(Bool.and y3C.isPos e3C.isPos) then false
  else
    let (y3A, e3A) := evalS1Case3A cell (AD3.varX l) (AD3.varY u) (AD3.varZ d)
    let dl := ballRadNonneg l.rad; let du := ballRadNonneg u.rad; let dd := ballRadNonneg d.rad
    Bool.and (mvf3Pos y3C y3A dl du dd) (mvf3Pos e3C e3A dl du dd)

/-! ============================================================================
    Fast `v7` + `Direct` + `CP`/`CP2D` + `SplitTree*Fast` Stack
    ============================================================================ -/

def M48 : Nat := 281474976710655
def TwoO48 : Nat := 158456325028528675187087900672

def b0 : Ball48 := { mid := O48, rad := 0, ok := true }
def b1 : Ball48 := { mid := Nat.add O48 S48, rad := 0, ok := true }
def b2 : Ball48 := { mid := Nat.add O48 (Nat.mul 2 S48), rad := 0, ok := true }
def b4 : Ball48 := { mid := Nat.add O48 (Nat.mul 4 S48), rad := 0, ok := true }
def b8 : Ball48 := { mid := Nat.add O48 (Nat.mul 8 S48), rad := 0, ok := true }
def bm2 : Ball48 := { mid := Nat.sub O48 (Nat.mul 2 S48), rad := 0, ok := true }
def bm4 : Ball48 := { mid := Nat.sub O48 (Nat.mul 4 S48), rad := 0, ok := true }
def b1_8 : Ball48 := { mid := Nat.add O48 (Nat.div S48 8), rad := 0, ok := true }
def bm1_8 : Ball48 := { mid := Nat.sub O48 (Nat.div S48 8), rad := 0, ok := true }
def b1_2 : Ball48 := { mid := Nat.add O48 (Nat.div S48 2), rad := 0, ok := true }

def bOfRat (num : Int) (den : Nat) : Ball48 :=
  Bool.casesOn (Nat.beq den 0)
    (Bool.casesOn (decide (num >= 0))
      (let scaled := Nat.mul (-num).toNat S48
       let q := Nat.div scaled den
       let r := Bool.casesOn (Nat.beq (Nat.mod scaled den) 0) 1 0
       Bool.casesOn (Nat.ble q O48)
         { mid := 0, rad := 0, ok := false }
         { mid := Nat.sub O48 q, rad := r, ok := true })
      (let scaled := Nat.mul num.toNat S48
       let q := Nat.div scaled den
       let r := Bool.casesOn (Nat.beq (Nat.mod scaled den) 0) 1 0
       { mid := Nat.add O48 q, rad := r, ok := true }))
    { mid := 0, rad := 0, ok := false }

def bOfInterval (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) : Ball48 :=
  let bLo := bOfRat loNum loDen
  let bHi := bOfRat hiNum hiDen
  Bool.casesOn (Bool.or (Bool.not (Bool.and bLo.ok bHi.ok)) (Nat.blt bHi.mid bLo.mid))
    (let mid := Nat.shiftRight (Nat.add bLo.mid bHi.mid) 1
     let halfSpan := Nat.add (Nat.shiftRight (Nat.add (Nat.sub bHi.mid bLo.mid) 1) 1)
                             (Nat.max bLo.rad bHi.rad)
     { mid := mid, rad := halfSpan, ok := true })
    { mid := 0, rad := 0, ok := false }

@[inline] def bAdd (a b : Ball48) : Ball48 :=
  let sumM := Nat.add a.mid b.mid
  Bool.casesOn (Nat.ble O48 sumM)
    { mid := 0, rad := 0, ok := false }
    { mid := Nat.sub sumM O48, rad := Nat.add a.rad b.rad, ok := Bool.and a.ok b.ok }

@[inline] def bNeg (a : Ball48) : Ball48 :=
  Bool.casesOn (Nat.ble a.mid TwoO48)
    { mid := 0, rad := 0, ok := false }
    { mid := Nat.sub TwoO48 a.mid, rad := a.rad, ok := a.ok }

@[inline] def bSub (a b : Ball48) : Ball48 := bAdd a (bNeg b)

def bMul (a b : Ball48) : Ball48 :=
  let aPos := Nat.ble O48 a.mid
  let bPos := Nat.ble O48 b.mid
  let aAbs := Bool.casesOn aPos (Nat.sub O48 a.mid) (Nat.sub a.mid O48)
  let bAbs := Bool.casesOn bPos (Nat.sub O48 b.mid) (Nat.sub b.mid O48)
  let prod := Nat.mul aAbs bAbs
  let q := Nat.shiftRight prod 48
  let roundErr := Bool.casesOn (Nat.beq (Nat.land prod M48) 0) 1 0
  let hiProd := Nat.mul (Nat.add aAbs a.rad) (Nat.add bAbs b.rad)
  let errNum := Nat.sub hiProd prod
  let errQ := Nat.shiftRight errNum 48
  let errR := Bool.casesOn (Nat.beq (Nat.land errNum M48) 0) 1 0
  let radOut := Nat.add (Nat.add errQ errR) roundErr
  Bool.casesOn (Bool.beq aPos bPos)
    (Bool.casesOn (Nat.ble q O48)
      { mid := 0, rad := 0, ok := false }
      { mid := Nat.sub O48 q, rad := radOut, ok := Bool.and a.ok b.ok })
    { mid := Nat.add O48 q, rad := radOut, ok := Bool.and a.ok b.ok }

def bSq (a : Ball48) : Ball48 :=
  Bool.casesOn a.ok { mid := 0, rad := 0, ok := false }
    (let aAbs := Bool.casesOn (Nat.ble O48 a.mid) (Nat.sub O48 a.mid) (Nat.sub a.mid O48)
     let hiAbs := Nat.add aAbs a.rad
     let loAbs := Bool.casesOn (Nat.ble a.rad aAbs) 0 (Nat.sub aAbs a.rad)
     let loSq := Nat.shiftRight (Nat.mul loAbs loAbs) 48
     let hiProd := Nat.mul hiAbs hiAbs
     let hiSq := Nat.add (Nat.shiftRight hiProd 48) (Bool.casesOn (Nat.beq (Nat.land hiProd M48) 0) 1 0)
     let midSq := Nat.shiftRight (Nat.add loSq hiSq) 1
     let radSq := Nat.shiftRight (Nat.add (Nat.sub hiSq loSq) 1) 1
     { mid := Nat.add O48 midSq, rad := radSq, ok := true })

@[inline] def hStep (n s : Nat) : Nat :=
  Nat.shiftRight (Nat.add s (Nat.div n s)) 1

def s0Fast (n : Nat) : Nat :=
  Bool.casesOn (Nat.ble 18446744073709551616 n)
    (Bool.casesOn (Nat.ble 4294967296 n)
      (Bool.casesOn (Nat.ble 65536 n)
        (Bool.casesOn (Nat.ble 256 n)
          (Bool.casesOn (Nat.ble 16 n) 2 8)
          (Bool.casesOn (Nat.ble 4096 n) 32 128))
        (Bool.casesOn (Nat.ble 16777216 n)
          (Bool.casesOn (Nat.ble 1048576 n) 512 2048)
          (Bool.casesOn (Nat.ble 268435456 n) 8192 32768)))
      (Bool.casesOn (Nat.ble 281474976710656 n)
        (Bool.casesOn (Nat.ble 1099511627776 n)
          (Bool.casesOn (Nat.ble 68719476736 n) 131072 524288)
          (Bool.casesOn (Nat.ble 17592186044416 n) 2097152 8388608))
        (Bool.casesOn (Nat.ble 72057594037927936 n)
          (Bool.casesOn (Nat.ble 4503599627370496 n) 33554432 134217728)
          (Bool.casesOn (Nat.ble 1152921504606846976 n) 536870912 2147483648))))
    (Bool.casesOn (Nat.ble 79228162514264337593543950336 n)
      (Bool.casesOn (Nat.ble 1208925819614629174706176 n)
        (Bool.casesOn (Nat.ble 4722366482869645213696 n)
          (Bool.casesOn (Nat.ble 295147905179352825856 n) 8589934592 34359738368)
          (Bool.casesOn (Nat.ble 75557863725914323419136 n) 137438953472 549755813888))
        (Bool.casesOn (Nat.ble 309485009821345068724781056 n)
          (Bool.casesOn (Nat.ble 19342813113834066795298816 n) 2199023255552 8796093022208)
          (Bool.casesOn (Nat.ble 4951760157141521099596496896 n) 35184372088832 140737488355328)))
      (Bool.casesOn (Nat.ble 5192296858534827628530496329220096 n)
        (Bool.casesOn (Nat.ble 20282409603651670423947251286016 n)
          (Bool.casesOn (Nat.ble 1267650600228229401496703205376 n) 562949953421312 2251799813685248)
          (Bool.casesOn (Nat.ble 324518553658426726783156020576256 n) 9007199254740992 36028797018963968))
        (Bool.casesOn (Nat.ble 340282366920938463463374607431768211456 n)
          (Bool.casesOn (Nat.ble 83076749736557242056487941267521536 n) 144115188075855872 576460752303423488)
          (Nat.shiftLeft 1 (Nat.shiftRight (Nat.add n.log2 1) 1)))))

def hGuess (n : Nat) : Nat :=
  Bool.casesOn (Nat.beq n 0)
    (let s0 := s0Fast n
     let s1 := hStep n s0
     let s2 := hStep n s1
     let s3 := hStep n s2
     let s4 := hStep n s3
     hStep n s4)
    0

def bSqrt (a : Ball48) : Ball48 :=
  Bool.casesOn (Bool.and a.ok (Nat.ble (Nat.add O48 a.rad) a.mid))
    { mid := 0, rad := 0, ok := false }
    (let xScaled := Nat.sub a.mid O48
     let loScaled := Nat.sub xScaled a.rad
     let hiScaled := Nat.add xScaled a.rad
     let loN := Nat.shiftLeft loScaled 48
     let hiN := Nat.shiftLeft hiScaled 48
     let sLo := hGuess loN
     let sHi := Bool.casesOn (Nat.beq loN hiN) (hGuess hiN) sLo
     let loOut := Bool.casesOn (Nat.ble (Nat.mul sLo sLo) loN) (Nat.div loN sLo) sLo
     let hiOut := Bool.casesOn (Nat.ble hiN (Nat.mul sHi sHi))
       (Bool.casesOn (Nat.beq sHi 0) (Nat.add (Nat.div hiN sHi) 1) (Nat.add hiN 1))
       sHi
     let midOut := Nat.shiftRight (Nat.add loOut hiOut) 1
     let radOut := Nat.shiftRight (Nat.add (Nat.sub hiOut loOut) 1) 1
     { mid := Nat.add O48 midOut, rad := radOut, ok := true })

def bInv (a : Ball48) : Ball48 :=
  Bool.casesOn a.ok { mid := 0, rad := 0, ok := false }
    (Bool.casesOn (Nat.blt (Nat.add O48 a.rad) a.mid)
      (Bool.casesOn (Nat.blt (Nat.add a.mid a.rad) O48)
        { mid := 0, rad := 0, ok := false }
        (let x := Nat.sub O48 a.mid
         let lo := Nat.sub x a.rad
         let hi := Nat.add x a.rad
         let loInv := Nat.div S48Sq hi
         let hiInv := Nat.div (Nat.sub (Nat.add S48Sq lo) 1) lo
         let midInv := Nat.shiftRight (Nat.add loInv hiInv) 1
         let radInv := Nat.shiftRight (Nat.add (Nat.sub hiInv loInv) 1) 1
         Bool.casesOn (Nat.ble midInv O48)
           { mid := 0, rad := 0, ok := false }
           { mid := Nat.sub O48 midInv, rad := radInv, ok := true }))
      (let x := Nat.sub a.mid O48
       let lo := Nat.sub x a.rad
       let hi := Nat.add x a.rad
       let loInv := Nat.div S48Sq hi
       let hiInv := Nat.div (Nat.sub (Nat.add S48Sq lo) 1) lo
       let midInv := Nat.shiftRight (Nat.add loInv hiInv) 1
       let radInv := Nat.shiftRight (Nat.add (Nat.sub hiInv loInv) 1) 1
       { mid := Nat.add O48 midInv, rad := radInv, ok := true }))

@[inline] def bDiv (a b : Ball48) : Ball48 := bMul a (bInv b)

def bAbs (a : Ball48) : Ball48 :=
  Bool.casesOn a.ok { mid := 0, rad := 0, ok := false }
    (let lo := Nat.sub a.mid a.rad
     let hi := Nat.add a.mid a.rad
     Bool.casesOn (Nat.ble O48 lo)
       (Bool.casesOn (Nat.ble hi O48)
         (let h := Nat.max (Nat.sub O48 lo) (Nat.sub hi O48)
          { mid := Nat.add O48 (Nat.shiftRight h 1), rad := Nat.shiftRight (Nat.add h 1) 1, ok := true })
         (bNeg a))
       a)

@[inline] def bIsPos (a : Ball48) : Bool := Bool.and a.ok (Nat.blt (Nat.add O48 a.rad) a.mid)
@[inline] def bCenter (b : Ball48) : Ball48 := { mid := b.mid, rad := 0, ok := b.ok }
@[inline] def bRad (r : Nat) : Ball48 := { mid := Nat.add O48 r, rad := 0, ok := true }

def bROfRho (rho : Ball48) : Ball48 :=
  bSqrt (bAdd b1 (bSqrt (bSub b1 (bSq rho))))

def bPsi0OfRho (rho : Ball48) : Ball48 :=
  bSub (bROfRho rho) b1

/-! ### `B8` + `CP` + `CP2D` Precomputation -/

structure B8 where
  x0 : Ball48
  x1 : Ball48
  x2 : Ball48
  x3 : Ball48
  x4 : Ball48
  x5 : Ball48
  x6 : Ball48
  x7 : Ball48

def hornerB (cs : List Ball48) (x : Ball48) : Ball48 :=
  cs.foldr (fun c acc => bAdd (bMul acc x) c) b0

def buildBCoefsList (coefs : List Ball48) : List Ball48 :=
  let p := b1 :: coefs
  let rec zipAdd : List Ball48 → List Ball48 → List Ball48
    | [], ys => ys
    | xs, [] => xs
    | x :: xs, y :: ys => bAdd x y :: zipAdd xs ys
  let negP := p.map bNeg
  zipAdd p (b0 :: b0 :: negP)

def mkB8 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : B8 :=
  let bit (n : Nat) := Bool.casesOn (Nat.beq n 0) b1 b0
  { x0 := bit a0, x1 := bit a1, x2 := bit a2, x3 := bit a3,
    x4 := bit a4, x5 := bit a5, x6 := bit a6, x7 := bit a7 }

def mono3B8 : List (B8 × Int × Nat) :=
[
  (mkB8 0 0 0 0 0 0 0 1, (-3), 4),
  (mkB8 0 0 0 1 0 0 0 1, (-1), 2),
  (mkB8 0 0 0 0 0 1 0 1, (-1), 2),
  (mkB8 0 0 0 1 0 1 0 1, (-1), 4),
  (mkB8 0 0 0 0 0 0 1 1, (-1), 2),
  (mkB8 0 0 0 1 0 0 1 1, (-1), 4),
  (mkB8 0 0 0 0 0 1 1 1, (-1), 4),
  (mkB8 0 0 0 1 0 1 1 1, 0, 1),
  (mkB8 0 1 0 1 0 1 1 1, 1, 4),
  (mkB8 0 0 1 1 0 1 1 1, 1, 4),
  (mkB8 0 1 1 1 0 1 1 1, 1, 2),
  (mkB8 0 0 0 1 1 1 1 1, 1, 4),
  (mkB8 0 1 0 1 1 1 1 1, 1, 2),
  (mkB8 0 0 1 1 1 1 1 1, 1, 2),
  (mkB8 0 1 1 1 1 1 1 1, 3, 4)
]

structure CP where
  LG : Ball48
  LGp1 : Ball48
  UG : Ball48
  VG : Ball48
  g0 : Ball48
  invG0 : Ball48
  alpha : Ball48
  omAlpha : Ball48
  twoAlphaM1 : Ball48
  lamM1 : Ball48
  twoLG : Ball48
  fourLG : Ball48
  twoVG : Ball48
  Lambda : Ball48
  mu : Ball48
  rLo : Ball48
  rHi : Ball48
  bCoefs : List Ball48
  s4Mono : List (B8 × Ball48)

def mkCP (cell : CellParams) : CP :=
  let pCoefs := b1 :: cell.coefs
  let s4Mono := mono3B8.map fun (v0, mn, md) =>
    let mB := bOfRat mn md
    let phat := hornerB pCoefs mB
    (v0, bMul (bSub b1 (bSq mB)) phat)
  {
    LG := cell.LG, LGp1 := bAdd cell.LG b1, UG := cell.UG, VG := cell.VG,
    g0 := cell.g0, invG0 := bInv cell.g0,
    alpha := cell.alpha, omAlpha := bSub b1 cell.alpha,
    twoAlphaM1 := bSub (bMul b2 cell.alpha) b1,
    lamM1 := bSub cell.Lambda b1,
    twoLG := bMul b2 cell.LG, fourLG := bMul b4 cell.LG, twoVG := bMul b2 cell.VG,
    Lambda := cell.Lambda, mu := cell.mu,
    rLo := bROfRho cell.rhoHi, rHi := bROfRho cell.rhoLo,
    bCoefs := buildBCoefsList cell.coefs,
    s4Mono := s4Mono
  }

structure CP2D where
  cell : CP
  d : Ball48
  sRho2 : Ball48
  inv8omD : Ball48

def mkCP2D (cell : CP) (d : Ball48) : CP2D :=
  let omD := bSub b1 d
  { cell := cell
   , d := d
   , sRho2 := bMul (bMul b4 d) omD
   , inv8omD := bInv (bMul b8 omD) }

/-! ### Fast 2D & 3D AD (`A2`, `A3`) -/

structure A2 where
  v : Ball48
  dx : Ball48
  dy : Ball48

@[inline] def A2.const (c : Ball48) : A2 := { v := c, dx := b0, dy := b0 }
@[inline] def A2.varX (x : Ball48) : A2 := { v := x, dx := b1, dy := b0 }
@[inline] def A2.varY (y : Ball48) : A2 := { v := y, dx := b0, dy := b1 }
@[inline] def A2.add (a b : A2) : A2 := { v := bAdd a.v b.v, dx := bAdd a.dx b.dx, dy := bAdd a.dy b.dy }
@[inline] def A2.addBall (a : A2) (c : Ball48) : A2 := { v := bAdd a.v c, dx := a.dx, dy := a.dy }
@[inline] def A2.subBall (c : Ball48) (a : A2) : A2 := { v := bSub c a.v, dx := bNeg a.dx, dy := bNeg a.dy }
@[inline] def A2.sub (a b : A2) : A2 := { v := bSub a.v b.v, dx := bSub a.dx b.dx, dy := bSub a.dy b.dy }
@[inline] def A2.neg (a : A2) : A2 := { v := bNeg a.v, dx := bNeg a.dx, dy := bNeg a.dy }
@[inline] def A2.scaleBall (a : A2) (c : Ball48) : A2 := { v := bMul a.v c, dx := bMul a.dx c, dy := bMul a.dy c }
def A2.mul (a b : A2) : A2 :=
  { v := bMul a.v b.v
   , dx := bAdd (bMul a.dx b.v) (bMul a.v b.dx)
   , dy := bAdd (bMul a.dy b.v) (bMul a.v b.dy) }
def A2.sq (a : A2) : A2 :=
  let twoV := bMul b2 a.v
  { v := bSq a.v, dx := bMul twoV a.dx, dy := bMul twoV a.dy }
def A2.inv (a : A2) : A2 :=
  let iv := bInv a.v
  let negIv2 := bNeg (bSq iv)
  { v := iv, dx := bMul negIv2 a.dx, dy := bMul negIv2 a.dy }
@[inline] def A2.div (a b : A2) : A2 := A2.mul a (A2.inv b)
def A2.sqrt (a : A2) : A2 :=
  let sv := bSqrt a.v
  let inv2s := bInv (bMul b2 sv)
  { v := sv, dx := bMul inv2s a.dx, dy := bMul inv2s a.dy }

def mvf2 (valC : Ball48) (valAd : A2) (dxRad dyRad : Ball48) : Bool :=
  Bool.casesOn (bIsPos valC) false
    (let err := bAdd (bMul (bAbs valAd.dx) dxRad) (bMul (bAbs valAd.dy) dyRad)
     bIsPos (bSub valC err))

structure A3 where
  v : Ball48
  dx : Ball48
  dy : Ball48
  dz : Ball48

@[inline] def A3.const (c : Ball48) : A3 := { v := c, dx := b0, dy := b0, dz := b0 }
@[inline] def A3.varX (x : Ball48) : A3 := { v := x, dx := b1, dy := b0, dz := b0 }
@[inline] def A3.varY (y : Ball48) : A3 := { v := y, dx := b0, dy := b1, dz := b0 }
@[inline] def A3.varZ (z : Ball48) : A3 := { v := z, dx := b0, dy := b0, dz := b1 }
@[inline] def A3.add (a b : A3) : A3 :=
  { v := bAdd a.v b.v, dx := bAdd a.dx b.dx, dy := bAdd a.dy b.dy, dz := bAdd a.dz b.dz }
@[inline] def A3.addBall (a : A3) (c : Ball48) : A3 := { v := bAdd a.v c, dx := a.dx, dy := a.dy, dz := a.dz }
@[inline] def A3.subBall (c : Ball48) (a : A3) : A3 :=
  { v := bSub c a.v, dx := bNeg a.dx, dy := bNeg a.dy, dz := bNeg a.dz }
@[inline] def A3.sub (a b : A3) : A3 :=
  { v := bSub a.v b.v, dx := bSub a.dx b.dx, dy := bSub a.dy b.dy, dz := bSub a.dz b.dz }
@[inline] def A3.neg (a : A3) : A3 := { v := bNeg a.v, dx := bNeg a.dx, dy := bNeg a.dy, dz := bNeg a.dz }
@[inline] def A3.scaleBall (a : A3) (c : Ball48) : A3 :=
  { v := bMul a.v c, dx := bMul a.dx c, dy := bMul a.dy c, dz := bMul a.dz c }
def A3.mul (a b : A3) : A3 :=
  { v := bMul a.v b.v
   , dx := bAdd (bMul a.dx b.v) (bMul a.v b.dx)
   , dy := bAdd (bMul a.dy b.v) (bMul a.v b.dy)
   , dz := bAdd (bMul a.dz b.v) (bMul a.v b.dz) }
def A3.sq (a : A3) : A3 :=
  let twoV := bMul b2 a.v
  { v := bSq a.v, dx := bMul twoV a.dx, dy := bMul twoV a.dy, dz := bMul twoV a.dz }
def A3.inv (a : A3) : A3 :=
  let iv := bInv a.v
  let negIv2 := bNeg (bSq iv)
  { v := iv, dx := bMul negIv2 a.dx, dy := bMul negIv2 a.dy, dz := bMul negIv2 a.dz }
@[inline] def A3.div (a b : A3) : A3 := A3.mul a (A3.inv b)
def A3.sqrt (a : A3) : A3 :=
  let sv := bSqrt a.v
  let inv2s := bInv (bMul b2 sv)
  { v := sv, dx := bMul inv2s a.dx, dy := bMul inv2s a.dy, dz := bMul inv2s a.dz }

def mvf3 (valC : Ball48) (valAd : A3) (dxRad dyRad dzRad : Ball48) : Bool :=
  Bool.casesOn (bIsPos valC) false
    (let err := bAdd (bAdd (bMul (bAbs valAd.dx) dxRad) (bMul (bAbs valAd.dy) dyRad))
                     (bMul (bAbs valAd.dz) dzRad)
     bIsPos (bSub valC err))

/-! ### `T3` / `T4` for `Ball48`, `A2`, `A3` (`Bot2` + `invBot2` + `mulBot2C`) -/

structure T3B where
  c0 : Ball48
  c2 : Ball48
  c02 : Ball48
structure T4B where
  c1 : Ball48
  c01 : Ball48
  c12 : Ball48
  c012 : Ball48

def T3B.addConst (a : T3B) (c : Ball48) : T3B := { c0 := bAdd a.c0 c, c2 := bAdd a.c2 c, c02 := a.c02 }
def T3B.oneSub (a : T3B) : T3B := { c0 := bSub b1 a.c0, c2 := bSub b1 a.c2, c02 := bNeg a.c02 }
def T3B.add (a b : T3B) : T3B := { c0 := bAdd a.c0 b.c0, c2 := bAdd a.c2 b.c2, c02 := bAdd a.c02 b.c02 }
def T3B.scale (a : T3B) (c : Ball48) : T3B := { c0 := bMul a.c0 c, c2 := bMul a.c2 c, c02 := bMul a.c02 c }
def T3B.mul (a b : T3B) : T3B :=
  { c0 := bMul a.c0 b.c0, c2 := bMul a.c2 b.c2, c02 := bAdd (bMul a.c0 b.c02) (bMul a.c02 b.c2) }
def T3B.sq (a : T3B) : T3B :=
  { c0 := bSq a.c0, c2 := bSq a.c2, c02 := bMul (bAdd a.c0 a.c2) a.c02 }
def T3B.inv (a : T3B) : T3B :=
  let i0 := bInv a.c0; let i2 := bInv a.c2
  { c0 := i0, c2 := i2, c02 := bMul (bMul (bNeg a.c02) i0) i2 }
def T3B.sqrt (a : T3B) : T3B × Ball48 :=
  let s0 := bSqrt a.c0; let s2 := bSqrt a.c2
  let inv02 := bInv (bAdd s0 s2)
  ({ c0 := s0, c2 := s2, c02 := bMul a.c02 inv02 }, inv02)

def T4B.addConst (a : T4B) (c : Ball48) : T4B := { c1 := bAdd a.c1 c, c01 := a.c01, c12 := a.c12, c012 := a.c012 }
def T4B.oneSub (a : T4B) : T4B := { c1 := bSub b1 a.c1, c01 := bNeg a.c01, c12 := bNeg a.c12, c012 := bNeg a.c012 }
def T4B.add (a b : T4B) : T4B :=
  { c1 := bAdd a.c1 b.c1, c01 := bAdd a.c01 b.c01, c12 := bAdd a.c12 b.c12, c012 := bAdd a.c012 b.c012 }
def T4B.scale (a : T4B) (c : Ball48) : T4B :=
  { c1 := bMul a.c1 c, c01 := bMul a.c01 c, c12 := bMul a.c12 c, c012 := bMul a.c012 c }
def T4B.mul (a3 : T3B) (a4 : T4B) (b3 : T3B) (b4 : T4B) : T4B :=
  { c1 := bMul a4.c1 b4.c1
   , c01 := bAdd (bMul a3.c0 b4.c01) (bMul a4.c01 b4.c1)
   , c12 := bAdd (bMul a4.c1 b4.c12) (bMul a4.c12 b3.c2)
   , c012 := bAdd (bAdd (bMul a3.c0 b4.c012) (bMul a4.c01 b4.c12)) (bMul a4.c012 b3.c2) }
def T4B.sq (a3 : T3B) (a4 : T4B) : T4B :=
  { c1 := bSq a4.c1
   , c01 := bMul (bAdd a3.c0 a4.c1) a4.c01
   , c12 := bMul (bAdd a4.c1 a3.c2) a4.c12
   , c012 := bAdd (bMul (bAdd a3.c0 a3.c2) a4.c012) (bMul a4.c01 a4.c12) }
def T4B.inv (c4 : T4B) (i3 : T3B) : T4B :=
  let i1 := bInv c4.c1
  let i01 := bMul (bMul (bNeg c4.c01) i3.c0) i1
  let i12 := bMul (bMul (bNeg c4.c12) i1) i3.c2
  let i012 := bMul (bNeg i3.c0) (bAdd (bMul c4.c01 i12) (bMul c4.c012 i3.c2))
  { c1 := i1, c01 := i01, c12 := i12, c012 := i012 }
def T4B.sqrt (c4 : T4B) (s3 : T3B) (inv02 : Ball48) : T4B :=
  let s1 := bSqrt c4.c1
  let s01 := bDiv c4.c01 (bAdd s3.c0 s1)
  let s12 := bDiv c4.c12 (bAdd s1 s3.c2)
  let s012 := bMul (bSub c4.c012 (bMul s01 s12)) inv02
  { c1 := s1, c01 := s01, c12 := s12, c012 := s012 }
def T4B.mulBot2 (a3 : T3B) (a4 : T4B) (b3 : T3B) (b4 : T4B) : Ball48 × Ball48 :=
  let c12 := bAdd (bMul a4.c1 b4.c12) (bMul a4.c12 b3.c2)
  let c012 := bAdd (bAdd (bMul a3.c0 b4.c012) (bMul a4.c01 b4.c12)) (bMul a4.c012 b3.c2)
  (c12, c012)

structure T3A2 where
  c0 : A2
  c2 : A2
  c02 : A2
structure T4A2 where
  c1 : A2
  c01 : A2
  c12 : A2
  c012 : A2

def T3A2.addConst (a : T3A2) (c : Ball48) : T3A2 := { c0 := A2.addBall a.c0 c, c2 := A2.addBall a.c2 c, c02 := a.c02 }
def T3A2.oneSub (a : T3A2) : T3A2 := { c0 := A2.subBall b1 a.c0, c2 := A2.subBall b1 a.c2, c02 := A2.neg a.c02 }
def T3A2.add (a b : T3A2) : T3A2 := { c0 := A2.add a.c0 b.c0, c2 := A2.add a.c2 b.c2, c02 := A2.add a.c02 b.c02 }
def T3A2.scaleBall (a : T3A2) (c : Ball48) : T3A2 := { c0 := A2.scaleBall a.c0 c, c2 := A2.scaleBall a.c2 c, c02 := A2.scaleBall a.c02 c }
def T3A2.mul (a b : T3A2) : T3A2 :=
  { c0 := A2.mul a.c0 b.c0, c2 := A2.mul a.c2 b.c2, c02 := A2.add (A2.mul a.c0 b.c02) (A2.mul a.c02 b.c2) }
def T3A2.sq (a : T3A2) : T3A2 :=
  { c0 := A2.sq a.c0, c2 := A2.sq a.c2, c02 := A2.mul (A2.add a.c0 a.c2) a.c02 }
def T3A2.inv (a : T3A2) : T3A2 :=
  let i0 := A2.inv a.c0; let i2 := A2.inv a.c2
  { c0 := i0, c2 := i2, c02 := A2.mul (A2.mul (A2.neg a.c02) i0) i2 }
def T3A2.sqrt (a : T3A2) : T3A2 × A2 :=
  let s0 := A2.sqrt a.c0; let s2 := A2.sqrt a.c2
  let inv02 := A2.inv (A2.add s0 s2)
  ({ c0 := s0, c2 := s2, c02 := A2.mul a.c02 inv02 }, inv02)

def T4A2.addConst (a : T4A2) (c : Ball48) : T4A2 := { c1 := A2.addBall a.c1 c, c01 := a.c01, c12 := a.c12, c012 := a.c012 }
def T4A2.oneSub (a : T4A2) : T4A2 :=
  { c1 := A2.subBall b1 a.c1, c01 := A2.neg a.c01, c12 := A2.neg a.c12, c012 := A2.neg a.c012 }
def T4A2.add (a b : T4A2) : T4A2 :=
  { c1 := A2.add a.c1 b.c1, c01 := A2.add a.c01 b.c01, c12 := A2.add a.c12 b.c12, c012 := A2.add a.c012 b.c012 }
def T4A2.scaleBall (a : T4A2) (c : Ball48) : T4A2 :=
  { c1 := A2.scaleBall a.c1 c, c01 := A2.scaleBall a.c01 c, c12 := A2.scaleBall a.c12 c, c012 := A2.scaleBall a.c012 c }
def T4A2.mul (a3 : T3A2) (a4 : T4A2) (b3 : T3A2) (b4 : T4A2) : T4A2 :=
  { c1 := A2.mul a4.c1 b4.c1
   , c01 := A2.add (A2.mul a3.c0 b4.c01) (A2.mul a4.c01 b4.c1)
   , c12 := A2.add (A2.mul a4.c1 b4.c12) (A2.mul a4.c12 b3.c2)
   , c012 := A2.add (A2.add (A2.mul a3.c0 b4.c012) (A2.mul a4.c01 b4.c12)) (A2.mul a4.c012 b3.c2) }
def T4A2.sq (a3 : T3A2) (a4 : T4A2) : T4A2 :=
  { c1 := A2.sq a4.c1
   , c01 := A2.mul (A2.add a3.c0 a4.c1) a4.c01
   , c12 := A2.mul (A2.add a4.c1 a3.c2) a4.c12
   , c012 := A2.add (A2.mul (A2.add a3.c0 a3.c2) a4.c012) (A2.mul a4.c01 a4.c12) }
def T4A2.inv (c4 : T4A2) (i3 : T3A2) : T4A2 :=
  let i1 := A2.inv c4.c1
  let i01 := A2.mul (A2.mul (A2.neg c4.c01) i3.c0) i1
  let i12 := A2.mul (A2.mul (A2.neg c4.c12) i1) i3.c2
  let i012 := A2.mul (A2.neg i3.c0) (A2.add (A2.mul c4.c01 i12) (A2.mul c4.c012 i3.c2))
  { c1 := i1, c01 := i01, c12 := i12, c012 := i012 }
def T4A2.sqrt (c4 : T4A2) (s3 : T3A2) (inv02 : A2) : T4A2 :=
  let s1 := A2.sqrt c4.c1
  let s01 := A2.div c4.c01 (A2.add s3.c0 s1)
  let s12 := A2.div c4.c12 (A2.add s1 s3.c2)
  let s012 := A2.mul (A2.sub c4.c012 (A2.mul s01 s12)) inv02
  { c1 := s1, c01 := s01, c12 := s12, c012 := s012 }
def T4A2.mulBot2 (a3 : T3A2) (a4 : T4A2) (b3 : T3A2) (b4 : T4A2) : A2 × A2 :=
  let c12 := A2.add (A2.mul a4.c1 b4.c12) (A2.mul a4.c12 b3.c2)
  let c012 := A2.add (A2.add (A2.mul a3.c0 b4.c012) (A2.mul a4.c01 b4.c12)) (A2.mul a4.c012 b3.c2)
  (c12, c012)
def T4A2.invBot2 (c4 : T4A2) (i3 : T3A2) : A2 × A2 :=
  let i1 := A2.inv c4.c1
  let i12 := A2.mul (A2.mul (A2.neg c4.c12) i1) i3.c2
  let i012 := A2.mul (A2.neg i3.c0) (A2.add (A2.mul c4.c01 i12) (A2.mul c4.c012 i3.c2))
  (i12, i012)
def T4A2.mulBot2C (a3 : T3A2) (a4 : T4A2) (b3c2 : A2) (b4c12 b4c012 : A2) : A2 × A2 :=
  let c12 := A2.add (A2.mul a4.c1 b4c12) (A2.mul a4.c12 b3c2)
  let c012 := A2.add (A2.add (A2.mul a3.c0 b4c012) (A2.mul a4.c01 b4c12)) (A2.mul a4.c012 b3c2)
  (c12, c012)

structure T3A3 where
  c0 : A3
  c2 : A3
  c02 : A3
structure T4A3 where
  c1 : A3
  c01 : A3
  c12 : A3
  c012 : A3

def T3A3.addConst (a : T3A3) (c : Ball48) : T3A3 := { c0 := A3.addBall a.c0 c, c2 := A3.addBall a.c2 c, c02 := a.c02 }
def T3A3.oneSub (a : T3A3) : T3A3 := { c0 := A3.subBall b1 a.c0, c2 := A3.subBall b1 a.c2, c02 := A3.neg a.c02 }
def T3A3.add (a b : T3A3) : T3A3 := { c0 := A3.add a.c0 b.c0, c2 := A3.add a.c2 b.c2, c02 := A3.add a.c02 b.c02 }
def T3A3.scaleBall (a : T3A3) (c : Ball48) : T3A3 := { c0 := A3.scaleBall a.c0 c, c2 := A3.scaleBall a.c2 c, c02 := A3.scaleBall a.c02 c }
def T3A3.mul (a b : T3A3) : T3A3 :=
  { c0 := A3.mul a.c0 b.c0, c2 := A3.mul a.c2 b.c2, c02 := A3.add (A3.mul a.c0 b.c02) (A3.mul a.c02 b.c2) }
def T3A3.sq (a : T3A3) : T3A3 :=
  { c0 := A3.sq a.c0, c2 := A3.sq a.c2, c02 := A3.mul (A3.add a.c0 a.c2) a.c02 }
def T3A3.inv (a : T3A3) : T3A3 :=
  let i0 := A3.inv a.c0; let i2 := A3.inv a.c2
  { c0 := i0, c2 := i2, c02 := A3.mul (A3.mul (A3.neg a.c02) i0) i2 }
def T3A3.sqrt (a : T3A3) : T3A3 × A3 :=
  let s0 := A3.sqrt a.c0; let s2 := A3.sqrt a.c2
  let inv02 := A3.inv (A3.add s0 s2)
  ({ c0 := s0, c2 := s2, c02 := A3.mul a.c02 inv02 }, inv02)

def T4A3.addConst (a : T4A3) (c : Ball48) : T4A3 := { c1 := A3.addBall a.c1 c, c01 := a.c01, c12 := a.c12, c012 := a.c012 }
def T4A3.oneSub (a : T4A3) : T4A3 :=
  { c1 := A3.subBall b1 a.c1, c01 := A3.neg a.c01, c12 := A3.neg a.c12, c012 := A3.neg a.c012 }
def T4A3.add (a b : T4A3) : T4A3 :=
  { c1 := A3.add a.c1 b.c1, c01 := A3.add a.c01 b.c01, c12 := A3.add a.c12 b.c12, c012 := A3.add a.c012 b.c012 }
def T4A3.scaleBall (a : T4A3) (c : Ball48) : T4A3 :=
  { c1 := A3.scaleBall a.c1 c, c01 := A3.scaleBall a.c01 c, c12 := A3.scaleBall a.c12 c, c012 := A3.scaleBall a.c012 c }
def T4A3.mul (a3 : T3A3) (a4 : T4A3) (b3 : T3A3) (b4 : T4A3) : T4A3 :=
  { c1 := A3.mul a4.c1 b4.c1
   , c01 := A3.add (A3.mul a3.c0 b4.c01) (A3.mul a4.c01 b4.c1)
   , c12 := A3.add (A3.mul a4.c1 b4.c12) (A3.mul a4.c12 b3.c2)
   , c012 := A3.add (A3.add (A3.mul a3.c0 b4.c012) (A3.mul a4.c01 b4.c12)) (A3.mul a4.c012 b3.c2) }
def T4A3.sq (a3 : T3A3) (a4 : T4A3) : T4A3 :=
  { c1 := A3.sq a4.c1
   , c01 := A3.mul (A3.add a3.c0 a4.c1) a4.c01
   , c12 := A3.mul (A3.add a4.c1 a3.c2) a4.c12
   , c012 := A3.add (A3.mul (A3.add a3.c0 a3.c2) a4.c012) (A3.mul a4.c01 a4.c12) }
def T4A3.inv (c4 : T4A3) (i3 : T3A3) : T4A3 :=
  let i1 := A3.inv c4.c1
  let i01 := A3.mul (A3.mul (A3.neg c4.c01) i3.c0) i1
  let i12 := A3.mul (A3.mul (A3.neg c4.c12) i1) i3.c2
  let i012 := A3.mul (A3.neg i3.c0) (A3.add (A3.mul c4.c01 i12) (A3.mul c4.c012 i3.c2))
  { c1 := i1, c01 := i01, c12 := i12, c012 := i012 }
def T4A3.sqrt (c4 : T4A3) (s3 : T3A3) (inv02 : A3) : T4A3 :=
  let s1 := A3.sqrt c4.c1
  let s01 := A3.div c4.c01 (A3.add s3.c0 s1)
  let s12 := A3.div c4.c12 (A3.add s1 s3.c2)
  let s012 := A3.mul (A3.sub c4.c012 (A3.mul s01 s12)) inv02
  { c1 := s1, c01 := s01, c12 := s12, c012 := s012 }
def T4A3.mulBot2 (a3 : T3A3) (a4 : T4A3) (b3 : T3A3) (b4 : T4A3) : A3 × A3 :=
  let c12 := A3.add (A3.mul a4.c1 b4.c12) (A3.mul a4.c12 b3.c2)
  let c012 := A3.add (A3.add (A3.mul a3.c0 b4.c012) (A3.mul a4.c01 b4.c12)) (A3.mul a4.c012 b3.c2)
  (c12, c012)
def T4A3.invBot2 (c4 : T4A3) (i3 : T3A3) : A3 × A3 :=
  let i1 := A3.inv c4.c1
  let i12 := A3.mul (A3.mul (A3.neg c4.c12) i1) i3.c2
  let i012 := A3.mul (A3.neg i3.c0) (A3.add (A3.mul c4.c01 i12) (A3.mul c4.c012 i3.c2))
  (i12, i012)
def T4A3.mulBot2C (a3 : T3A3) (a4 : T4A3) (b3c2 : A3) (b4c12 b4c012 : A3) : A3 × A3 :=
  let c12 := A3.add (A3.mul a4.c1 b4c12) (A3.mul a4.c12 b3c2)
  let c012 := A3.add (A3.add (A3.mul a3.c0 b4c012) (A3.mul a4.c01 b4c12)) (A3.mul a4.c012 b3c2)
  (c12, c012)

/-! ### Case 1 (`MidM` V7): Direct + 2D & 3D Fast -/

structure MidM3B where
  y : T3B
  gamma2 : T3B
  gamma : T3B
  inv02Gam : Ball48
  inv1pg : T3B
  h : T3B
  lam : T3B
  u2vyg : T3B
  yGlam : T3B
  eta : T3B
  term : T3B
  midM : T3B

def buildMidM3B (y : T3B) (cell : CP) : MidM3B :=
  let gamma2 := T3B.oneSub (T3B.sq y)
  let (gamma, inv02Gam) := T3B.sqrt gamma2
  let inv1pg := T3B.inv (T3B.addConst gamma b1)
  let yg := T3B.mul y gamma
  let h := T3B.scale yg b2
  let h2 := T3B.sq h
  let lam := T3B.addConst (T3B.add (T3B.scale h cell.UG) (T3B.scale h2 cell.VG)) cell.LG
  let eta := T3B.inv (T3B.addConst (T3B.mul h lam) b1)
  let yGlam := T3B.add y (T3B.mul gamma lam)
  let u2vyg := T3B.addConst (T3B.scale yg cell.twoVG) cell.UG
  let term := T3B.addConst
    (T3B.add (T3B.scale (T3B.mul y inv1pg) cell.twoLG)
      (T3B.add (T3B.scale (T3B.mul gamma2 u2vyg) bm4)
        (T3B.add (T3B.scale (T3B.mul yGlam inv1pg) b2)
                  (T3B.scale (T3B.mul gamma lam) cell.fourLG))))
    bm2
  let midM := T3B.mul eta term
  { y, gamma2, gamma, inv02Gam, inv1pg, h, lam, u2vyg, yGlam, eta, term, midM }

def evalMidM4Bot2B (c3 : MidM3B) (y4 : T4B) (cell : CP) : Ball48 × Ball48 :=
  let gamma2 := T4B.oneSub (T4B.sq c3.y y4)
  let gamma := T4B.sqrt gamma2 c3.gamma c3.inv02Gam
  let inv1pg := T4B.inv (T4B.addConst gamma b1) c3.inv1pg
  let yg := T4B.mul c3.y y4 c3.gamma gamma
  let h := T4B.scale yg b2
  let h2 := T4B.sq c3.h h
  let lam := T4B.addConst (T4B.add (T4B.scale h cell.UG) (T4B.scale h2 cell.VG)) cell.LG
  let eta := T4B.inv (T4B.addConst (T4B.mul c3.h h c3.lam lam) b1) c3.eta
  let yGlam := T4B.add y4 (T4B.mul c3.gamma gamma c3.lam lam)
  let u2vyg := T4B.addConst (T4B.scale yg cell.twoVG) cell.UG
  let term := T4B.addConst
    (T4B.add (T4B.scale (T4B.mul c3.y y4 c3.inv1pg inv1pg) cell.twoLG)
      (T4B.add (T4B.scale (T4B.mul c3.gamma2 gamma2 c3.u2vyg u2vyg) bm4)
        (T4B.add (T4B.scale (T4B.mul c3.yGlam yGlam c3.inv1pg inv1pg) b2)
                  (T4B.scale (T4B.mul c3.gamma gamma c3.lam lam) cell.fourLG))))
    bm2
  T4B.mulBot2 c3.eta eta c3.term term

def eval1B (cell : CP) (sRho2 u v d : Ball48) : Ball48 × Ball48 :=
  let u2 := bSq u
  let omU := bSub b1 u2
  let dOmU := bMul d omU
  let w2 := bAdd u2 dOmU
  let t2 := bSub b1 dOmU
  let sw := bSqrt w2
  let sw01 := bInv (bAdd u sw)
  let sw02 := bInv (bAdd u b1)
  let sw12 := bInv (bAdd sw b1)
  let sw012 := bMul (bNeg (bMul sw01 sw12)) sw02
  let st := bSqrt t2
  let st01 := bInv (bAdd u st)
  let st12 := bInv (bAdd st b1)
  let st012 := bMul (bNeg (bMul st01 st12)) sw02
  let vu := bMul v u
  let y3 : T3B := { c0 := vu, c2 := v, c02 := bMul sw02 v }
  let m3 := buildMidM3B y3 cell
  let yw4 : T4B := { c1 := bMul sw v, c01 := bMul sw01 v, c12 := bMul sw12 v, c012 := bMul sw012 v }
  let yt4 : T4B := { c1 := bMul st v, c01 := bMul st01 v, c12 := bMul st12 v, c012 := bMul st012 v }
  let (mw12, mw012) := evalMidM4Bot2B m3 yw4 cell
  let (mt12, mt012) := evalMidM4Bot2B m3 yt4 cell
  let u3 := bMul u2 u
  let bsw02 := bAdd (bMul u2 sw02) b1
  let bsw01 := bAdd (bMul u2 sw01) sw
  let bsw012 := bAdd (bMul u2 sw012) sw12
  let bst01 := bAdd (bMul u2 st01) st
  let bst012 := bAdd (bMul u2 st012) st12
  let f1 := bAdd (bMul u3 m3.midM.c02) (bMul bsw02 m3.midM.c2)
  let phiW012 := bAdd (bAdd (bMul u3 mw012) (bMul bsw01 mw12)) (bMul bsw012 m3.midM.c2)
  let phiT012 := bAdd (bAdd (bMul u3 mt012) (bMul bst01 mt12)) (bMul bst012 m3.midM.c2)
  let z1 := bMul b1_8 (bAdd phiW012 phiT012)
  let t1 := bSub cell.g0 (bMul v m3.midM.c2)
  let t0 := bMul u2 (bSub cell.g0 (bMul vu m3.midM.c0))
  let lamTerm := bMul (bMul (bMul sRho2 v) (bSq omU)) z1
  let den := bMul v (bSq (bMul f1 cell.invG0))
  let e1 := bSub (bMul z1 (bAdd (bAdd (bMul cell.alpha t1) (bMul cell.omAlpha t0)) (bMul cell.Lambda lamTerm))) (bMul cell.mu den)
  (z1, e1)

def pred1Direct2D (c2 : CP2D) (u v : Ball48) : Bool :=
  let (z1, e1) := eval1B c2.cell c2.sRho2 u v c2.d
  Bool.and (bIsPos z1) (bIsPos e1)

def pred1Direct3D (cell : CP) (u v d : Ball48) : Bool :=
  let sRho2 := bMul (bMul b4 d) (bSub b1 d)
  let (z1, e1) := eval1B cell sRho2 u v d
  Bool.and (bIsPos z1) (bIsPos e1)

structure MidM3A2V7 where
  y : T3A2
  gamma2 : T3A2
  gamma : T3A2
  inv02Gam : A2
  inv1pg : T3A2
  h : T3A2
  lam : T3A2
  u2vyg : T3A2
  yGL : T3A2
  eta : T3A2
  term : T3A2
  midM : T3A2

def buildMidM3A2V7 (y : T3A2) (cell : CP) : MidM3A2V7 :=
  let gamma2 := T3A2.oneSub (T3A2.sq y)
  let (gamma, inv02Gam) := T3A2.sqrt gamma2
  let inv1pg := T3A2.inv (T3A2.addConst gamma b1)
  let yg := T3A2.mul y gamma
  let h := T3A2.scaleBall yg b2
  let h2 := T3A2.sq h
  let lam := T3A2.addConst (T3A2.add (T3A2.scaleBall h cell.UG) (T3A2.scaleBall h2 cell.VG)) cell.LG
  let eta := T3A2.inv (T3A2.addConst (T3A2.mul h lam) b1)
  let gl := T3A2.mul gamma lam
  let yGL := T3A2.add (T3A2.scaleBall y cell.LGp1) gl
  let u2vyg := T3A2.addConst (T3A2.scaleBall yg cell.twoVG) cell.UG
  let term := T3A2.addConst
    (T3A2.add (T3A2.scaleBall (T3A2.mul yGL inv1pg) b2)
      (T3A2.add (T3A2.scaleBall (T3A2.mul gamma2 u2vyg) bm4)
                (T3A2.scaleBall gl cell.fourLG)))
    bm2
  let midM := T3A2.mul eta term
  { y, gamma2, gamma, inv02Gam, inv1pg, h, lam, u2vyg, yGL, eta, term, midM }

def evalMidM4Bot2A2V7 (c3 : MidM3A2V7) (y4 : T4A2) (cell : CP) : A2 × A2 :=
  let gamma2 := T4A2.oneSub (T4A2.sq c3.y y4)
  let gamma := T4A2.sqrt gamma2 c3.gamma c3.inv02Gam
  let (inv1pg12, inv1pg012) := T4A2.invBot2 (T4A2.addConst gamma b1) c3.inv1pg
  let yg := T4A2.mul c3.y y4 c3.gamma gamma
  let h := T4A2.scaleBall yg b2
  let h2 := T4A2.sq c3.h h
  let lam := T4A2.addConst (T4A2.add (T4A2.scaleBall h cell.UG) (T4A2.scaleBall h2 cell.VG)) cell.LG
  let eta := T4A2.inv (T4A2.addConst (T4A2.mul c3.h h c3.lam lam) b1) c3.eta
  let gl := T4A2.mul c3.gamma gamma c3.lam lam
  let yGL := T4A2.add (T4A2.scaleBall y4 cell.LGp1) gl
  let u2vyg := T4A2.addConst (T4A2.scaleBall yg cell.twoVG) cell.UG
  let (p1_12, p1_012) := T4A2.mulBot2C c3.yGL yGL c3.inv1pg.c2 inv1pg12 inv1pg012
  let (p2_12, p2_012) := T4A2.mulBot2 c3.gamma2 gamma2 c3.u2vyg u2vyg
  let term12 := A2.add (A2.scaleBall p1_12 b2)
    (A2.add (A2.scaleBall p2_12 bm4) (A2.scaleBall gl.c12 cell.fourLG))
  let term012 := A2.add (A2.scaleBall p1_012 b2)
    (A2.add (A2.scaleBall p2_012 bm4) (A2.scaleBall gl.c012 cell.fourLG))
  T4A2.mulBot2C c3.eta eta c3.term.c2 term12 term012

def eval1A2V7 (c2 : CP2D) (u v : A2) : A2 × A2 :=
  let cell := c2.cell
  let u2 := A2.sq u
  let omU := A2.subBall b1 u2
  let dOmU := A2.scaleBall omU c2.d
  let w2 := A2.add u2 dOmU
  let t2 := A2.subBall b1 dOmU
  let sw := A2.sqrt w2
  let sw01 := A2.inv (A2.add u sw)
  let sw02 := A2.inv (A2.addBall u b1)
  let sw12 := A2.inv (A2.addBall sw b1)
  let sw012 := A2.mul (A2.neg (A2.mul sw01 sw12)) sw02
  let st := A2.sqrt t2
  let st01 := A2.inv (A2.add u st)
  let st12 := A2.inv (A2.addBall st b1)
  let st012 := A2.mul (A2.neg (A2.mul st01 st12)) sw02
  let vu := A2.mul v u
  let y3 : T3A2 := { c0 := vu, c2 := v, c02 := A2.mul sw02 v }
  let m3 := buildMidM3A2V7 y3 cell
  let yw4 : T4A2 := { c1 := A2.mul sw v, c01 := A2.mul sw01 v, c12 := A2.mul sw12 v, c012 := A2.mul sw012 v }
  let yt4 : T4A2 := { c1 := A2.mul st v, c01 := A2.mul st01 v, c12 := A2.mul st12 v, c012 := A2.mul st012 v }
  let (mw12, mw012) := evalMidM4Bot2A2V7 m3 yw4 cell
  let (mt12, mt012) := evalMidM4Bot2A2V7 m3 yt4 cell
  let u3 := A2.mul u2 u
  let bsw02 := A2.addBall (A2.mul u2 sw02) b1
  let bsw01 := A2.add (A2.mul u2 sw01) sw
  let bsw012 := A2.add (A2.mul u2 sw012) sw12
  let bst01 := A2.add (A2.mul u2 st01) st
  let bst012 := A2.add (A2.mul u2 st012) st12
  let f1 := A2.add (A2.mul u3 m3.midM.c02) (A2.mul bsw02 m3.midM.c2)
  let phiW012 := A2.add (A2.add (A2.mul u3 mw012) (A2.mul bsw01 mw12)) (A2.mul bsw012 m3.midM.c2)
  let phiT012 := A2.add (A2.add (A2.mul u3 mt012) (A2.mul bst01 mt12)) (A2.mul bst012 m3.midM.c2)
  let z1 := A2.scaleBall (A2.add phiW012 phiT012) b1_8
  let t1 := A2.subBall cell.g0 (A2.mul v m3.midM.c2)
  let t0 := A2.mul u2 (A2.subBall cell.g0 (A2.mul vu m3.midM.c0))
  let lamTerm := A2.mul (A2.mul (A2.scaleBall v c2.sRho2) (A2.sq omU)) z1
  let den := A2.mul v (A2.sq (A2.scaleBall f1 cell.invG0))
  let e1 := A2.sub
    (A2.mul z1 (A2.add (A2.add (A2.scaleBall t1 cell.alpha) (A2.scaleBall t0 cell.omAlpha))
                       (A2.scaleBall lamTerm cell.Lambda)))
    (A2.scaleBall den cell.mu)
  (z1, e1)

def pred1Fast2DV7 (c2 : CP2D) (u v : Ball48) : Bool :=
  let (z1C, e1C) := eval1B c2.cell c2.sRho2 (bCenter u) (bCenter v) c2.d
  Bool.casesOn (Bool.and (bIsPos z1C) (bIsPos e1C)) false
    (let (z1A, e1A) := eval1A2V7 c2 (A2.varX u) (A2.varY v)
     let du := bRad u.rad; let dv := bRad v.rad
     Bool.and (mvf2 z1C z1A du dv) (mvf2 e1C e1A du dv))

structure MidM3A3V7 where
  y : T3A3
  gamma2 : T3A3
  gamma : T3A3
  inv02Gam : A3
  inv1pg : T3A3
  h : T3A3
  lam : T3A3
  u2vyg : T3A3
  yGL : T3A3
  eta : T3A3
  term : T3A3
  midM : T3A3

def buildMidM3A3V7 (y : T3A3) (cell : CP) : MidM3A3V7 :=
  let gamma2 := T3A3.oneSub (T3A3.sq y)
  let (gamma, inv02Gam) := T3A3.sqrt gamma2
  let inv1pg := T3A3.inv (T3A3.addConst gamma b1)
  let yg := T3A3.mul y gamma
  let h := T3A3.scaleBall yg b2
  let h2 := T3A3.sq h
  let lam := T3A3.addConst (T3A3.add (T3A3.scaleBall h cell.UG) (T3A3.scaleBall h2 cell.VG)) cell.LG
  let eta := T3A3.inv (T3A3.addConst (T3A3.mul h lam) b1)
  let gl := T3A3.mul gamma lam
  let yGL := T3A3.add (T3A3.scaleBall y cell.LGp1) gl
  let u2vyg := T3A3.addConst (T3A3.scaleBall yg cell.twoVG) cell.UG
  let term := T3A3.addConst
    (T3A3.add (T3A3.scaleBall (T3A3.mul yGL inv1pg) b2)
      (T3A3.add (T3A3.scaleBall (T3A3.mul gamma2 u2vyg) bm4)
                (T3A3.scaleBall gl cell.fourLG)))
    bm2
  let midM := T3A3.mul eta term
  { y, gamma2, gamma, inv02Gam, inv1pg, h, lam, u2vyg, yGL, eta, term, midM }

def evalMidM4Bot2A3V7 (c3 : MidM3A3V7) (y4 : T4A3) (cell : CP) : A3 × A3 :=
  let gamma2 := T4A3.oneSub (T4A3.sq c3.y y4)
  let gamma := T4A3.sqrt gamma2 c3.gamma c3.inv02Gam
  let (inv1pg12, inv1pg012) := T4A3.invBot2 (T4A3.addConst gamma b1) c3.inv1pg
  let yg := T4A3.mul c3.y y4 c3.gamma gamma
  let h := T4A3.scaleBall yg b2
  let h2 := T4A3.sq c3.h h
  let lam := T4A3.addConst (T4A3.add (T4A3.scaleBall h cell.UG) (T4A3.scaleBall h2 cell.VG)) cell.LG
  let eta := T4A3.inv (T4A3.addConst (T4A3.mul c3.h h c3.lam lam) b1) c3.eta
  let gl := T4A3.mul c3.gamma gamma c3.lam lam
  let yGL := T4A3.add (T4A3.scaleBall y4 cell.LGp1) gl
  let u2vyg := T4A3.addConst (T4A3.scaleBall yg cell.twoVG) cell.UG
  let (p1_12, p1_012) := T4A3.mulBot2C c3.yGL yGL c3.inv1pg.c2 inv1pg12 inv1pg012
  let (p2_12, p2_012) := T4A3.mulBot2 c3.gamma2 gamma2 c3.u2vyg u2vyg
  let term12 := A3.add (A3.scaleBall p1_12 b2)
    (A3.add (A3.scaleBall p2_12 bm4) (A3.scaleBall gl.c12 cell.fourLG))
  let term012 := A3.add (A3.scaleBall p1_012 b2)
    (A3.add (A3.scaleBall p2_012 bm4) (A3.scaleBall gl.c012 cell.fourLG))
  T4A3.mulBot2C c3.eta eta c3.term.c2 term12 term012

def eval1A3V7 (cell : CP) (u v d : A3) : A3 × A3 :=
  let sRho2 := A3.mul (A3.scaleBall d b4) (A3.subBall b1 d)
  let u2 := A3.sq u
  let omU := A3.subBall b1 u2
  let dOmU := A3.mul d omU
  let w2 := A3.add u2 dOmU
  let t2 := A3.subBall b1 dOmU
  let sw := A3.sqrt w2
  let sw01 := A3.inv (A3.add u sw)
  let sw02 := A3.inv (A3.addBall u b1)
  let sw12 := A3.inv (A3.addBall sw b1)
  let sw012 := A3.mul (A3.neg (A3.mul sw01 sw12)) sw02
  let st := A3.sqrt t2
  let st01 := A3.inv (A3.add u st)
  let st12 := A3.inv (A3.addBall st b1)
  let st012 := A3.mul (A3.neg (A3.mul st01 st12)) sw02
  let vu := A3.mul v u
  let y3 : T3A3 := { c0 := vu, c2 := v, c02 := A3.mul sw02 v }
  let m3 := buildMidM3A3V7 y3 cell
  let yw4 : T4A3 := { c1 := A3.mul sw v, c01 := A3.mul sw01 v, c12 := A3.mul sw12 v, c012 := A3.mul sw012 v }
  let yt4 : T4A3 := { c1 := A3.mul st v, c01 := A3.mul st01 v, c12 := A3.mul st12 v, c012 := A3.mul st012 v }
  let (mw12, mw012) := evalMidM4Bot2A3V7 m3 yw4 cell
  let (mt12, mt012) := evalMidM4Bot2A3V7 m3 yt4 cell
  let u3 := A3.mul u2 u
  let bsw02 := A3.addBall (A3.mul u2 sw02) b1
  let bsw01 := A3.add (A3.mul u2 sw01) sw
  let bsw012 := A3.add (A3.mul u2 sw012) sw12
  let bst01 := A3.add (A3.mul u2 st01) st
  let bst012 := A3.add (A3.mul u2 st012) st12
  let f1 := A3.add (A3.mul u3 m3.midM.c02) (A3.mul bsw02 m3.midM.c2)
  let phiW012 := A3.add (A3.add (A3.mul u3 mw012) (A3.mul bsw01 mw12)) (A3.mul bsw012 m3.midM.c2)
  let phiT012 := A3.add (A3.add (A3.mul u3 mt012) (A3.mul bst01 mt12)) (A3.mul bst012 m3.midM.c2)
  let z1 := A3.scaleBall (A3.add phiW012 phiT012) b1_8
  let t1 := A3.subBall cell.g0 (A3.mul v m3.midM.c2)
  let t0 := A3.mul u2 (A3.subBall cell.g0 (A3.mul vu m3.midM.c0))
  let lamTerm := A3.mul (A3.mul (A3.mul sRho2 v) (A3.sq omU)) z1
  let den := A3.mul v (A3.sq (A3.scaleBall f1 cell.invG0))
  let e1 := A3.sub
    (A3.mul z1 (A3.add (A3.add (A3.scaleBall t1 cell.alpha) (A3.scaleBall t0 cell.omAlpha))
                       (A3.scaleBall lamTerm cell.Lambda)))
    (A3.scaleBall den cell.mu)
  (z1, e1)

def pred1Fast3DV7 (cell : CP) (u v d : Ball48) : Bool :=
  let dc := bCenter d
  let sRho2C := bMul (bMul b4 dc) (bSub b1 dc)
  let (z1C, e1C) := eval1B cell sRho2C (bCenter u) (bCenter v) dc
  Bool.casesOn (Bool.and (bIsPos z1C) (bIsPos e1C)) false
    (let (z1A, e1A) := eval1A3V7 cell (A3.varX u) (A3.varY v) (A3.varZ d)
     let du := bRad u.rad; let dv := bRad v.rad; let dd := bRad d.rad
     Bool.and (mvf3 z1C z1A du dv dd) (mvf3 e1C e1A du dv dd))

/-! ### Case 2 (`MidR` V7): Direct + 2D & 3D Fast -/

structure MidR3B where
  y : T3B
  gamma : T3B
  inv02Gam : Ball48
  inv1pg : T3B
  ay : T3B
  h : T3B
  lam : T3B
  eta : T3B
  gamYlam : T3B
  prod1 : T3B
  midR : T3B

def buildMidR3B (y : T3B) (cell : CP) : MidR3B :=
  let gamma2 := T3B.oneSub (T3B.sq y)
  let (gamma, inv02Gam) := T3B.sqrt gamma2
  let inv1pg := T3B.inv (T3B.addConst gamma b1)
  let ay := T3B.oneSub (T3B.mul y inv1pg)
  let h := T3B.scale (T3B.mul y gamma) b2
  let lam := T3B.addConst (T3B.add (T3B.scale h cell.UG) (T3B.scale (T3B.sq h) cell.VG)) cell.LG
  let eta := T3B.inv (T3B.addConst (T3B.mul h lam) b1)
  let gamYlam := T3B.add gamma (T3B.mul y lam)
  let prod1 := T3B.mul gamma (T3B.mul ay gamYlam)
  let midR := T3B.scale (T3B.mul prod1 eta) b2
  { y, gamma, inv02Gam, inv1pg, ay, h, lam, eta, gamYlam, prod1, midR }

def evalMidR4Bot2B (c3 : MidR3B) (y4 : T4B) (cell : CP) : Ball48 × Ball48 :=
  let gamma2 := T4B.oneSub (T4B.sq c3.y y4)
  let gamma := T4B.sqrt gamma2 c3.gamma c3.inv02Gam
  let inv1pg := T4B.inv (T4B.addConst gamma b1) c3.inv1pg
  let ay := T4B.oneSub (T4B.mul c3.y y4 c3.inv1pg inv1pg)
  let h := T4B.scale (T4B.mul c3.y y4 c3.gamma gamma) b2
  let lam := T4B.addConst (T4B.add (T4B.scale h cell.UG) (T4B.scale (T4B.sq c3.h h) cell.VG)) cell.LG
  let eta := T4B.inv (T4B.addConst (T4B.mul c3.h h c3.lam lam) b1) c3.eta
  let gamYlam := T4B.add gamma (T4B.mul c3.y y4 c3.lam lam)
  let ayG := T4B.mul c3.ay ay c3.gamYlam gamYlam
  let ayG3 := T3B.mul c3.ay c3.gamYlam
  let prod1 := T4B.mul c3.gamma gamma ayG3 ayG
  let (r12, r012) := T4B.mulBot2 c3.prod1 prod1 c3.eta eta
  (bMul r12 b2, bMul r012 b2)

def eval2B (cell : CP) (sRho2 u v d : Ball48) : Ball48 × Ball48 :=
  let u2 := bSq u
  let omU := bSub b1 u2
  let dOmU := bMul d omU
  let w2 := bAdd u2 dOmU
  let t2 := bSub b1 dOmU
  let sw := bSqrt w2
  let sw01 := bInv (bAdd u sw)
  let sw02 := bInv (bAdd u b1)
  let sw12 := bInv (bAdd sw b1)
  let sw012 := bMul (bNeg (bMul sw01 sw12)) sw02
  let st := bSqrt t2
  let st01 := bInv (bAdd u st)
  let st12 := bInv (bAdd st b1)
  let st012 := bMul (bNeg (bMul st01 st12)) sw02
  let vu := bMul v u
  let y3 : T3B := { c0 := vu, c2 := v, c02 := bMul sw02 v }
  let m3 := buildMidR3B y3 cell
  let yw4 : T4B := { c1 := bMul sw v, c01 := bMul sw01 v, c12 := bMul sw12 v, c012 := bMul sw012 v }
  let yt4 : T4B := { c1 := bMul st v, c01 := bMul st01 v, c12 := bMul st12 v, c012 := bMul st012 v }
  let (mw12, mw012) := evalMidR4Bot2B m3 yw4 cell
  let (mt12, mt012) := evalMidR4Bot2B m3 yt4 cell
  let f2 := bAdd (bMul u m3.midR.c02) (bMul sw02 m3.midR.c2)
  let chiW012 := bAdd (bAdd (bMul u mw012) (bMul sw01 mw12)) (bMul sw012 m3.midR.c2)
  let chiT012 := bAdd (bAdd (bMul u mt012) (bMul st01 mt12)) (bMul st012 m3.midR.c2)
  let z2 := bMul bm1_8 (bAdd chiW012 chiT012)
  let t1 := bMul u m3.midR.c0
  let t0 := m3.midR.c2
  let lamTerm := bMul (bMul sRho2 (bSq omU)) z2
  let den := bSq (bAdd v (bMul f2 cell.invG0))
  let e2 := bSub (bMul z2 (bAdd (bAdd (bMul cell.alpha t1) (bMul cell.omAlpha t0)) (bMul cell.Lambda lamTerm))) (bMul cell.mu den)
  (z2, e2)

def pred2Direct2D (c2 : CP2D) (u v : Ball48) : Bool :=
  let (z2, e2) := eval2B c2.cell c2.sRho2 u v c2.d
  Bool.and (bIsPos z2) (bIsPos e2)

def pred2Direct3D (cell : CP) (u v d : Ball48) : Bool :=
  let sRho2 := bMul (bMul b4 d) (bSub b1 d)
  let (z2, e2) := eval2B cell sRho2 u v d
  Bool.and (bIsPos z2) (bIsPos e2)

structure MidR3A2V7 where
  y : T3A2
  gamma : T3A2
  inv02Gam : A2
  inv1pg : T3A2
  ay : T3A2
  h : T3A2
  lam : T3A2
  eta : T3A2
  gamYlam : T3A2
  ayG : T3A2
  prod1 : T3A2
  midR : T3A2

def buildMidR3A2V7 (y : T3A2) (cell : CP) : MidR3A2V7 :=
  let gamma2 := T3A2.oneSub (T3A2.sq y)
  let (gamma, inv02Gam) := T3A2.sqrt gamma2
  let inv1pg := T3A2.inv (T3A2.addConst gamma b1)
  let ay := T3A2.oneSub (T3A2.mul y inv1pg)
  let h := T3A2.scaleBall (T3A2.mul y gamma) b2
  let lam := T3A2.addConst (T3A2.add (T3A2.scaleBall h cell.UG) (T3A2.scaleBall (T3A2.sq h) cell.VG)) cell.LG
  let eta := T3A2.inv (T3A2.addConst (T3A2.mul h lam) b1)
  let gamYlam := T3A2.add gamma (T3A2.mul y lam)
  let ayG := T3A2.mul ay gamYlam
  let prod1 := T3A2.mul gamma ayG
  let midR := T3A2.scaleBall (T3A2.mul prod1 eta) b2
  { y, gamma, inv02Gam, inv1pg, ay, h, lam, eta, gamYlam, ayG, prod1, midR }

def evalMidR4Bot2A2V7 (c3 : MidR3A2V7) (y4 : T4A2) (cell : CP) : A2 × A2 :=
  let gamma2 := T4A2.oneSub (T4A2.sq c3.y y4)
  let gamma := T4A2.sqrt gamma2 c3.gamma c3.inv02Gam
  let (inv1pg12, inv1pg012) := T4A2.invBot2 (T4A2.addConst gamma b1) c3.inv1pg
  let (yinv12, yinv012) := T4A2.mulBot2C c3.y y4 c3.inv1pg.c2 inv1pg12 inv1pg012
  let ay12 := A2.neg yinv12
  let ay012 := A2.neg yinv012
  let h := T4A2.scaleBall (T4A2.mul c3.y y4 c3.gamma gamma) b2
  let lam := T4A2.addConst (T4A2.add (T4A2.scaleBall h cell.UG) (T4A2.scaleBall (T4A2.sq c3.h h) cell.VG)) cell.LG
  let eta := T4A2.inv (T4A2.addConst (T4A2.mul c3.h h c3.lam lam) b1) c3.eta
  let gamYlam := T4A2.add gamma (T4A2.mul c3.y y4 c3.lam lam)
  let (ayG12, ayG012) := T4A2.mulBot2C c3.gamYlam gamYlam c3.ay.c2 ay12 ay012
  let (p1_12, p1_012) := T4A2.mulBot2C c3.gamma gamma c3.ayG.c2 ayG12 ayG012
  let (r12, r012) := T4A2.mulBot2C c3.eta eta c3.prod1.c2 p1_12 p1_012
  (A2.scaleBall r12 b2, A2.scaleBall r012 b2)

def eval2A2V7 (c2 : CP2D) (u v : A2) : A2 × A2 :=
  let cell := c2.cell
  let u2 := A2.sq u
  let omU := A2.subBall b1 u2
  let dOmU := A2.scaleBall omU c2.d
  let w2 := A2.add u2 dOmU
  let t2 := A2.subBall b1 dOmU
  let sw := A2.sqrt w2
  let sw01 := A2.inv (A2.add u sw)
  let sw02 := A2.inv (A2.addBall u b1)
  let sw12 := A2.inv (A2.addBall sw b1)
  let sw012 := A2.mul (A2.neg (A2.mul sw01 sw12)) sw02
  let st := A2.sqrt t2
  let st01 := A2.inv (A2.add u st)
  let st12 := A2.inv (A2.addBall st b1)
  let st012 := A2.mul (A2.neg (A2.mul st01 st12)) sw02
  let vu := A2.mul v u
  let y3 : T3A2 := { c0 := vu, c2 := v, c02 := A2.mul sw02 v }
  let m3 := buildMidR3A2V7 y3 cell
  let yw4 : T4A2 := { c1 := A2.mul sw v, c01 := A2.mul sw01 v, c12 := A2.mul sw12 v, c012 := A2.mul sw012 v }
  let yt4 : T4A2 := { c1 := A2.mul st v, c01 := A2.mul st01 v, c12 := A2.mul st12 v, c012 := A2.mul st012 v }
  let (mw12, mw012) := evalMidR4Bot2A2V7 m3 yw4 cell
  let (mt12, mt012) := evalMidR4Bot2A2V7 m3 yt4 cell
  let f2 := A2.add (A2.mul u m3.midR.c02) (A2.mul sw02 m3.midR.c2)
  let chiW012 := A2.add (A2.add (A2.mul u mw012) (A2.mul sw01 mw12)) (A2.mul sw012 m3.midR.c2)
  let chiT012 := A2.add (A2.add (A2.mul u mt012) (A2.mul st01 mt12)) (A2.mul st012 m3.midR.c2)
  let z2 := A2.scaleBall (A2.add chiW012 chiT012) bm1_8
  let t1 := A2.mul u m3.midR.c0
  let t0 := m3.midR.c2
  let lamTerm := A2.mul (A2.scaleBall (A2.sq omU) c2.sRho2) z2
  let den := A2.sq (A2.add v (A2.scaleBall f2 cell.invG0))
  let e2 := A2.sub
    (A2.mul z2 (A2.add (A2.add (A2.scaleBall t1 cell.alpha) (A2.scaleBall t0 cell.omAlpha))
                       (A2.scaleBall lamTerm cell.Lambda)))
    (A2.scaleBall den cell.mu)
  (z2, e2)

def pred2Fast2DV7 (c2 : CP2D) (u v : Ball48) : Bool :=
  let (z2C, e2C) := eval2B c2.cell c2.sRho2 (bCenter u) (bCenter v) c2.d
  Bool.casesOn (Bool.and (bIsPos z2C) (bIsPos e2C)) false
    (let (z2A, e2A) := eval2A2V7 c2 (A2.varX u) (A2.varY v)
     let du := bRad u.rad; let dv := bRad v.rad
     Bool.and (mvf2 z2C z2A du dv) (mvf2 e2C e2A du dv))

structure MidR3A3V7 where
  y : T3A3
  gamma : T3A3
  inv02Gam : A3
  inv1pg : T3A3
  ay : T3A3
  h : T3A3
  lam : T3A3
  eta : T3A3
  gamYlam : T3A3
  ayG : T3A3
  prod1 : T3A3
  midR : T3A3

def buildMidR3A3V7 (y : T3A3) (cell : CP) : MidR3A3V7 :=
  let gamma2 := T3A3.oneSub (T3A3.sq y)
  let (gamma, inv02Gam) := T3A3.sqrt gamma2
  let inv1pg := T3A3.inv (T3A3.addConst gamma b1)
  let ay := T3A3.oneSub (T3A3.mul y inv1pg)
  let h := T3A3.scaleBall (T3A3.mul y gamma) b2
  let lam := T3A3.addConst (T3A3.add (T3A3.scaleBall h cell.UG) (T3A3.scaleBall (T3A3.sq h) cell.VG)) cell.LG
  let eta := T3A3.inv (T3A3.addConst (T3A3.mul h lam) b1)
  let gamYlam := T3A3.add gamma (T3A3.mul y lam)
  let ayG := T3A3.mul ay gamYlam
  let prod1 := T3A3.mul gamma ayG
  let midR := T3A3.scaleBall (T3A3.mul prod1 eta) b2
  { y, gamma, inv02Gam, inv1pg, ay, h, lam, eta, gamYlam, ayG, prod1, midR }

def evalMidR4Bot2A3V7 (c3 : MidR3A3V7) (y4 : T4A3) (cell : CP) : A3 × A3 :=
  let gamma2 := T4A3.oneSub (T4A3.sq c3.y y4)
  let gamma := T4A3.sqrt gamma2 c3.gamma c3.inv02Gam
  let (inv1pg12, inv1pg012) := T4A3.invBot2 (T4A3.addConst gamma b1) c3.inv1pg
  let (yinv12, yinv012) := T4A3.mulBot2C c3.y y4 c3.inv1pg.c2 inv1pg12 inv1pg012
  let ay12 := A3.neg yinv12
  let ay012 := A3.neg yinv012
  let h := T4A3.scaleBall (T4A3.mul c3.y y4 c3.gamma gamma) b2
  let lam := T4A3.addConst (T4A3.add (T4A3.scaleBall h cell.UG) (T4A3.scaleBall (T4A3.sq c3.h h) cell.VG)) cell.LG
  let eta := T4A3.inv (T4A3.addConst (T4A3.mul c3.h h c3.lam lam) b1) c3.eta
  let gamYlam := T4A3.add gamma (T4A3.mul c3.y y4 c3.lam lam)
  let (ayG12, ayG012) := T4A3.mulBot2C c3.gamYlam gamYlam c3.ay.c2 ay12 ay012
  let (p1_12, p1_012) := T4A3.mulBot2C c3.gamma gamma c3.ayG.c2 ayG12 ayG012
  let (r12, r012) := T4A3.mulBot2C c3.eta eta c3.prod1.c2 p1_12 p1_012
  (A3.scaleBall r12 b2, A3.scaleBall r012 b2)

def eval2A3V7 (cell : CP) (u v d : A3) : A3 × A3 :=
  let sRho2 := A3.mul (A3.scaleBall d b4) (A3.subBall b1 d)
  let u2 := A3.sq u
  let omU := A3.subBall b1 u2
  let dOmU := A3.mul d omU
  let w2 := A3.add u2 dOmU
  let t2 := A3.subBall b1 dOmU
  let sw := A3.sqrt w2
  let sw01 := A3.inv (A3.add u sw)
  let sw02 := A3.inv (A3.addBall u b1)
  let sw12 := A3.inv (A3.addBall sw b1)
  let sw012 := A3.mul (A3.neg (A3.mul sw01 sw12)) sw02
  let st := A3.sqrt t2
  let st01 := A3.inv (A3.add u st)
  let st12 := A3.inv (A3.addBall st b1)
  let st012 := A3.mul (A3.neg (A3.mul st01 st12)) sw02
  let vu := A3.mul v u
  let y3 : T3A3 := { c0 := vu, c2 := v, c02 := A3.mul sw02 v }
  let m3 := buildMidR3A3V7 y3 cell
  let yw4 : T4A3 := { c1 := A3.mul sw v, c01 := A3.mul sw01 v, c12 := A3.mul sw12 v, c012 := A3.mul sw012 v }
  let yt4 : T4A3 := { c1 := A3.mul st v, c01 := A3.mul st01 v, c12 := A3.mul st12 v, c012 := A3.mul st012 v }
  let (mw12, mw012) := evalMidR4Bot2A3V7 m3 yw4 cell
  let (mt12, mt012) := evalMidR4Bot2A3V7 m3 yt4 cell
  let f2 := A3.add (A3.mul u m3.midR.c02) (A3.mul sw02 m3.midR.c2)
  let chiW012 := A3.add (A3.add (A3.mul u mw012) (A3.mul sw01 mw12)) (A3.mul sw012 m3.midR.c2)
  let chiT012 := A3.add (A3.add (A3.mul u mt012) (A3.mul st01 mt12)) (A3.mul st012 m3.midR.c2)
  let z2 := A3.scaleBall (A3.add chiW012 chiT012) bm1_8
  let t1 := A3.mul u m3.midR.c0
  let t0 := m3.midR.c2
  let lamTerm := A3.mul (A3.mul sRho2 (A3.sq omU)) z2
  let den := A3.sq (A3.add v (A3.scaleBall f2 cell.invG0))
  let e2 := A3.sub
    (A3.mul z2 (A3.add (A3.add (A3.scaleBall t1 cell.alpha) (A3.scaleBall t0 cell.omAlpha))
                       (A3.scaleBall lamTerm cell.Lambda)))
    (A3.scaleBall den cell.mu)
  (z2, e2)

def pred2Fast3DV7 (cell : CP) (u v d : Ball48) : Bool :=
  let dc := bCenter d
  let sRho2C := bMul (bMul b4 dc) (bSub b1 dc)
  let (z2C, e2C) := eval2B cell sRho2C (bCenter u) (bCenter v) dc
  Bool.casesOn (Bool.and (bIsPos z2C) (bIsPos e2C)) false
    (let (z2A, e2A) := eval2A3V7 cell (A3.varX u) (A3.varY v) (A3.varZ d)
     let du := bRad u.rad; let dv := bRad v.rad; let dd := bRad d.rad
     Bool.and (mvf3 z2C z2A du dv dd) (mvf3 e2C e2A du dv dd))

/-! ### Case 3 (`BT3` Fast): Direct + 2D & 3D Fast -/

structure BT3FastB where
  c0 : Ball48
  c1 : Ball48
  c01 : Ball48

def bt3BMidNFast (cell : CP) (l lp : Ball48) : BT3FastB :=
  let g20 := bSub b1 (bSq l)
  let g21 := bSub b1 (bSq lp)
  let g0 := bSqrt g20; let g1 := bSqrt g21
  let gam01 := bDiv (bNeg (bAdd l lp)) (bAdd g0 g1)
  let inv1pg0 := bInv (bAdd b1 g0); let inv1pg1 := bInv (bAdd b1 g1)
  let inv1pg01 := bMul (bMul (bNeg gam01) inv1pg0) inv1pg1
  let ay0 := bSub b1 (bMul l inv1pg0)
  let ay1 := bSub b1 (bMul lp inv1pg1)
  let ay01 := bNeg (bAdd (bMul l inv1pg01) inv1pg1)
  let lg0 := bMul l g0; let lg1 := bMul lp g1
  let lg01 := bAdd (bMul l gam01) g1
  let h0 := bMul b2 lg0; let h1 := bMul b2 lg1; let h01 := bMul b2 lg01
  let h20 := bSq h0; let h21 := bSq h1; let h201 := bMul (bAdd h0 h1) h01
  let lam0 := bAdd cell.LG (bAdd (bMul h0 cell.UG) (bMul h20 cell.VG))
  let lam1 := bAdd cell.LG (bAdd (bMul h1 cell.UG) (bMul h21 cell.VG))
  let lam01 := bAdd (bMul h01 cell.UG) (bMul h201 cell.VG)
  let d0 := bAdd b1 (bMul h0 lam0); let d1 := bAdd b1 (bMul h1 lam1)
  let d01 := bAdd (bMul h0 lam01) (bMul h01 lam1)
  let eta0 := bInv d0; let eta1 := bInv d1
  let eta01 := bMul (bMul (bNeg d01) eta0) eta1
  let num0 := bAdd l (bMul g0 lam0); let num1 := bAdd lp (bMul g1 lam1)
  let num01 := bAdd b1 (bAdd (bMul g0 lam01) (bMul gam01 lam1))
  let ne0 := bMul num0 eta0; let ne1 := bMul num1 eta1
  let ne01 := bAdd (bMul num0 eta01) (bMul num01 eta1)
  { c0 := bMul (bMul ay0 ne0) b2
   , c1 := bMul (bMul ay1 ne1) b2
   , c01 := bMul (bAdd (bMul ay0 ne01) (bMul ay01 ne1)) b2 }

def bt3BMidRFast (cell : CP) (u up : Ball48) : BT3FastB :=
  let g20 := bSub b1 (bSq u)
  let g21 := bSub b1 (bSq up)
  let g0 := bSqrt g20; let g1 := bSqrt g21
  let gam01 := bDiv (bNeg (bAdd u up)) (bAdd g0 g1)
  let inv1pg0 := bInv (bAdd b1 g0); let inv1pg1 := bInv (bAdd b1 g1)
  let inv1pg01 := bMul (bMul (bNeg gam01) inv1pg0) inv1pg1
  let ay0 := bSub b1 (bMul u inv1pg0)
  let ay1 := bSub b1 (bMul up inv1pg1)
  let ay01 := bNeg (bAdd (bMul u inv1pg01) inv1pg1)
  let lg0 := bMul u g0; let lg1 := bMul up g1
  let lg01 := bAdd (bMul u gam01) g1
  let h0 := bMul b2 lg0; let h1 := bMul b2 lg1; let h01 := bMul b2 lg01
  let h20 := bSq h0; let h21 := bSq h1; let h201 := bMul (bAdd h0 h1) h01
  let lam0 := bAdd cell.LG (bAdd (bMul h0 cell.UG) (bMul h20 cell.VG))
  let lam1 := bAdd cell.LG (bAdd (bMul h1 cell.UG) (bMul h21 cell.VG))
  let lam01 := bAdd (bMul h01 cell.UG) (bMul h201 cell.VG)
  let d0 := bAdd b1 (bMul h0 lam0); let d1 := bAdd b1 (bMul h1 lam1)
  let d01 := bAdd (bMul h0 lam01) (bMul h01 lam1)
  let eta0 := bInv d0; let eta1 := bInv d1
  let eta01 := bMul (bMul (bNeg d01) eta0) eta1
  let num0 := bAdd g0 (bMul u lam0); let num1 := bAdd g1 (bMul up lam1)
  let num01 := bAdd gam01 (bAdd (bMul u lam01) lam1)
  let ne0 := bMul num0 eta0; let ne1 := bMul num1 eta1
  let ne01 := bAdd (bMul num0 eta01) (bMul num01 eta1)
  let ga0 := bMul g0 ay0; let ga1 := bMul g1 ay1
  let ga01 := bAdd (bMul g0 ay01) (bMul gam01 ay1)
  { c0 := bMul (bMul ga0 ne0) b2
   , c1 := bMul (bMul ga1 ne1) b2
   , c01 := bMul (bAdd (bMul ga0 ne01) (bMul ga01 ne1)) b2 }

def eval3B (cell : CP) (sRho2 inv8omD l u d : Ball48) : Ball48 × Ball48 :=
  let l2 := bSq l; let u2 := bSq u
  let z3 := bSub (bSub b1 l2) u2
  let dz := bMul d z3
  let lp := bSqrt (bAdd l2 dz)
  let up := bSqrt (bAdd u2 dz)
  let nTup := bt3BMidNFast cell l lp
  let rTup := bt3BMidRFast cell u up
  let y3 := bAdd (bAdd nTup.c1 (bDiv (bMul l2 nTup.c01) (bAdd l lp)))
                 (bDiv (bAdd rTup.c1 (bMul u rTup.c01)) (bAdd u up))
  let invZ3 := bInv z3
  let k3 := bMul (bMul y3 inv8omD) invZ3
  let t1 := bMul u rTup.c0
  let t0 := bMul l2 nTup.c0
  let lamTerm := bMul (bMul sRho2 (bSq z3)) k3
  let theta := bSub b1 (bMul (bMul (bSub t1 t0) cell.invG0) invZ3)
  let e3 := bSub
    (bMul k3 (bAdd (bAdd (bMul cell.alpha t1) (bMul cell.omAlpha t0)) (bMul cell.Lambda lamTerm)))
    (bMul cell.mu (bSq theta))
  (y3, e3)

def pred3Direct2D (c2 : CP2D) (l u : Ball48) : Bool :=
  let (y3, e3) := eval3B c2.cell c2.sRho2 c2.inv8omD l u c2.d
  Bool.and (bIsPos y3) (bIsPos e3)

def pred3Direct3D (cell : CP) (l u d : Ball48) : Bool :=
  let omD := bSub b1 d
  let sRho2 := bMul (bMul b4 d) omD
  let inv8omD := bInv (bMul b8 omD)
  let (y3, e3) := eval3B cell sRho2 inv8omD l u d
  Bool.and (bIsPos y3) (bIsPos e3)

def bt3A2MidNFast (cell : CP) (l lp : A2) : A2 × A2 × A2 :=
  let g20 := A2.subBall b1 (A2.sq l)
  let g21 := A2.subBall b1 (A2.sq lp)
  let g0 := A2.sqrt g20; let g1 := A2.sqrt g21
  let gam01 := A2.div (A2.neg (A2.add l lp)) (A2.add g0 g1)
  let inv1pg0 := A2.inv (A2.addBall g0 b1); let inv1pg1 := A2.inv (A2.addBall g1 b1)
  let inv1pg01 := A2.mul (A2.mul (A2.neg gam01) inv1pg0) inv1pg1
  let ay0 := A2.subBall b1 (A2.mul l inv1pg0)
  let ay1 := A2.subBall b1 (A2.mul lp inv1pg1)
  let ay01 := A2.neg (A2.add (A2.mul l inv1pg01) inv1pg1)
  let lg0 := A2.mul l g0; let lg1 := A2.mul lp g1
  let lg01 := A2.add (A2.mul l gam01) g1
  let h0 := A2.scaleBall lg0 b2; let h1 := A2.scaleBall lg1 b2; let h01 := A2.scaleBall lg01 b2
  let h20 := A2.sq h0; let h21 := A2.sq h1; let h201 := A2.mul (A2.add h0 h1) h01
  let lam0 := A2.addBall (A2.add (A2.scaleBall h0 cell.UG) (A2.scaleBall h20 cell.VG)) cell.LG
  let lam1 := A2.addBall (A2.add (A2.scaleBall h1 cell.UG) (A2.scaleBall h21 cell.VG)) cell.LG
  let lam01 := A2.add (A2.scaleBall h01 cell.UG) (A2.scaleBall h201 cell.VG)
  let d0 := A2.addBall (A2.mul h0 lam0) b1; let d1 := A2.addBall (A2.mul h1 lam1) b1
  let d01 := A2.add (A2.mul h0 lam01) (A2.mul h01 lam1)
  let eta0 := A2.inv d0; let eta1 := A2.inv d1
  let eta01 := A2.mul (A2.mul (A2.neg d01) eta0) eta1
  let num0 := A2.add l (A2.mul g0 lam0); let num1 := A2.add lp (A2.mul g1 lam1)
  let num01 := A2.addBall (A2.add (A2.mul g0 lam01) (A2.mul gam01 lam1)) b1
  let ne0 := A2.mul num0 eta0; let ne1 := A2.mul num1 eta1
  let ne01 := A2.add (A2.mul num0 eta01) (A2.mul num01 eta1)
  (A2.scaleBall (A2.mul ay0 ne0) b2,
   A2.scaleBall (A2.mul ay1 ne1) b2,
   A2.scaleBall (A2.add (A2.mul ay0 ne01) (A2.mul ay01 ne1)) b2)

def bt3A2MidRFast (cell : CP) (u up : A2) : A2 × A2 × A2 :=
  let g20 := A2.subBall b1 (A2.sq u)
  let g21 := A2.subBall b1 (A2.sq up)
  let g0 := A2.sqrt g20; let g1 := A2.sqrt g21
  let gam01 := A2.div (A2.neg (A2.add u up)) (A2.add g0 g1)
  let inv1pg0 := A2.inv (A2.addBall g0 b1); let inv1pg1 := A2.inv (A2.addBall g1 b1)
  let inv1pg01 := A2.mul (A2.mul (A2.neg gam01) inv1pg0) inv1pg1
  let ay0 := A2.subBall b1 (A2.mul u inv1pg0)
  let ay1 := A2.subBall b1 (A2.mul up inv1pg1)
  let ay01 := A2.neg (A2.add (A2.mul u inv1pg01) inv1pg1)
  let lg0 := A2.mul u g0; let lg1 := A2.mul up g1
  let lg01 := A2.add (A2.mul u gam01) g1
  let h0 := A2.scaleBall lg0 b2; let h1 := A2.scaleBall lg1 b2; let h01 := A2.scaleBall lg01 b2
  let h20 := A2.sq h0; let h21 := A2.sq h1; let h201 := A2.mul (A2.add h0 h1) h01
  let lam0 := A2.addBall (A2.add (A2.scaleBall h0 cell.UG) (A2.scaleBall h20 cell.VG)) cell.LG
  let lam1 := A2.addBall (A2.add (A2.scaleBall h1 cell.UG) (A2.scaleBall h21 cell.VG)) cell.LG
  let lam01 := A2.add (A2.scaleBall h01 cell.UG) (A2.scaleBall h201 cell.VG)
  let d0 := A2.addBall (A2.mul h0 lam0) b1; let d1 := A2.addBall (A2.mul h1 lam1) b1
  let d01 := A2.add (A2.mul h0 lam01) (A2.mul h01 lam1)
  let eta0 := A2.inv d0; let eta1 := A2.inv d1
  let eta01 := A2.mul (A2.mul (A2.neg d01) eta0) eta1
  let num0 := A2.add g0 (A2.mul u lam0); let num1 := A2.add g1 (A2.mul up lam1)
  let num01 := A2.add gam01 (A2.add (A2.mul u lam01) lam1)
  let ne0 := A2.mul num0 eta0; let ne1 := A2.mul num1 eta1
  let ne01 := A2.add (A2.mul num0 eta01) (A2.mul num01 eta1)
  let ga0 := A2.mul g0 ay0; let ga1 := A2.mul g1 ay1
  let ga01 := A2.add (A2.mul g0 ay01) (A2.mul gam01 ay1)
  (A2.scaleBall (A2.mul ga0 ne0) b2,
   A2.scaleBall (A2.mul ga1 ne1) b2,
   A2.scaleBall (A2.add (A2.mul ga0 ne01) (A2.mul ga01 ne1)) b2)

def eval3A2 (c2 : CP2D) (l u : A2) : A2 × A2 :=
  let cell := c2.cell
  let l2 := A2.sq l; let u2 := A2.sq u
  let z3 := A2.sub (A2.subBall b1 l2) u2
  let dz := A2.scaleBall z3 c2.d
  let lp := A2.sqrt (A2.add l2 dz)
  let up := A2.sqrt (A2.add u2 dz)
  let (n0, _, n01) := bt3A2MidNFast cell l lp
  let (r0, r1, r01) := bt3A2MidRFast cell u up
  let (_, n1, _) := bt3A2MidNFast cell l lp
  let y3 := A2.add (A2.add n1 (A2.div (A2.mul l2 n01) (A2.add l lp)))
                   (A2.div (A2.add r1 (A2.mul u r01)) (A2.add u up))
  let invZ3 := A2.inv z3
  let k3 := A2.mul (A2.scaleBall y3 c2.inv8omD) invZ3
  let t1 := A2.mul u r0
  let t0 := A2.mul l2 n0
  let lamTerm := A2.mul (A2.scaleBall (A2.sq z3) c2.sRho2) k3
  let theta := A2.subBall b1 (A2.mul (A2.scaleBall (A2.sub t1 t0) cell.invG0) invZ3)
  let e3 := A2.sub
    (A2.mul k3 (A2.add (A2.add (A2.scaleBall t1 cell.alpha) (A2.scaleBall t0 cell.omAlpha))
                       (A2.scaleBall lamTerm cell.Lambda)))
    (A2.scaleBall (A2.sq theta) cell.mu)
  (y3, e3)

def pred3Fast2D (c2 : CP2D) (l u : Ball48) : Bool :=
  let (y3C, e3C) := eval3B c2.cell c2.sRho2 c2.inv8omD (bCenter l) (bCenter u) c2.d
  Bool.casesOn (Bool.and (bIsPos y3C) (bIsPos e3C)) false
    (let (y3A, e3A) := eval3A2 c2 (A2.varX l) (A2.varY u)
     let dl := bRad l.rad; let du := bRad u.rad
     Bool.and (mvf2 y3C y3A dl du) (mvf2 e3C e3A dl du))

def bt3A3MidNFast (cell : CP) (l lp : A3) : A3 × A3 × A3 :=
  let g20 := A3.subBall b1 (A3.sq l)
  let g21 := A3.subBall b1 (A3.sq lp)
  let g0 := A3.sqrt g20; let g1 := A3.sqrt g21
  let gam01 := A3.div (A3.neg (A3.add l lp)) (A3.add g0 g1)
  let inv1pg0 := A3.inv (A3.addBall g0 b1); let inv1pg1 := A3.inv (A3.addBall g1 b1)
  let inv1pg01 := A3.mul (A3.mul (A3.neg gam01) inv1pg0) inv1pg1
  let ay0 := A3.subBall b1 (A3.mul l inv1pg0)
  let ay1 := A3.subBall b1 (A3.mul lp inv1pg1)
  let ay01 := A3.neg (A3.add (A3.mul l inv1pg01) inv1pg1)
  let lg0 := A3.mul l g0; let lg1 := A3.mul lp g1
  let lg01 := A3.add (A3.mul l gam01) g1
  let h0 := A3.scaleBall lg0 b2; let h1 := A3.scaleBall lg1 b2; let h01 := A3.scaleBall lg01 b2
  let h20 := A3.sq h0; let h21 := A3.sq h1; let h201 := A3.mul (A3.add h0 h1) h01
  let lam0 := A3.addBall (A3.add (A3.scaleBall h0 cell.UG) (A3.scaleBall h20 cell.VG)) cell.LG
  let lam1 := A3.addBall (A3.add (A3.scaleBall h1 cell.UG) (A3.scaleBall h21 cell.VG)) cell.LG
  let lam01 := A3.add (A3.scaleBall h01 cell.UG) (A3.scaleBall h201 cell.VG)
  let d0 := A3.addBall (A3.mul h0 lam0) b1; let d1 := A3.addBall (A3.mul h1 lam1) b1
  let d01 := A3.add (A3.mul h0 lam01) (A3.mul h01 lam1)
  let eta0 := A3.inv d0; let eta1 := A3.inv d1
  let eta01 := A3.mul (A3.mul (A3.neg d01) eta0) eta1
  let num0 := A3.add l (A3.mul g0 lam0); let num1 := A3.add lp (A3.mul g1 lam1)
  let num01 := A3.addBall (A3.add (A3.mul g0 lam01) (A3.mul gam01 lam1)) b1
  let ne0 := A3.mul num0 eta0; let ne1 := A3.mul num1 eta1
  let ne01 := A3.add (A3.mul num0 eta01) (A3.mul num01 eta1)
  (A3.scaleBall (A3.mul ay0 ne0) b2,
   A3.scaleBall (A3.mul ay1 ne1) b2,
   A3.scaleBall (A3.add (A3.mul ay0 ne01) (A3.mul ay01 ne1)) b2)

def bt3A3MidRFast (cell : CP) (u up : A3) : A3 × A3 × A3 :=
  let g20 := A3.subBall b1 (A3.sq u)
  let g21 := A3.subBall b1 (A3.sq up)
  let g0 := A3.sqrt g20; let g1 := A3.sqrt g21
  let gam01 := A3.div (A3.neg (A3.add u up)) (A3.add g0 g1)
  let inv1pg0 := A3.inv (A3.addBall g0 b1); let inv1pg1 := A3.inv (A3.addBall g1 b1)
  let inv1pg01 := A3.mul (A3.mul (A3.neg gam01) inv1pg0) inv1pg1
  let ay0 := A3.subBall b1 (A3.mul u inv1pg0)
  let ay1 := A3.subBall b1 (A3.mul up inv1pg1)
  let ay01 := A3.neg (A3.add (A3.mul u inv1pg01) inv1pg1)
  let lg0 := A3.mul u g0; let lg1 := A3.mul up g1
  let lg01 := A3.add (A3.mul u gam01) g1
  let h0 := A3.scaleBall lg0 b2; let h1 := A3.scaleBall lg1 b2; let h01 := A3.scaleBall lg01 b2
  let h20 := A3.sq h0; let h21 := A3.sq h1; let h201 := A3.mul (A3.add h0 h1) h01
  let lam0 := A3.addBall (A3.add (A3.scaleBall h0 cell.UG) (A3.scaleBall h20 cell.VG)) cell.LG
  let lam1 := A3.addBall (A3.add (A3.scaleBall h1 cell.UG) (A3.scaleBall h21 cell.VG)) cell.LG
  let lam01 := A3.add (A3.scaleBall h01 cell.UG) (A3.scaleBall h201 cell.VG)
  let d0 := A3.addBall (A3.mul h0 lam0) b1; let d1 := A3.addBall (A3.mul h1 lam1) b1
  let d01 := A3.add (A3.mul h0 lam01) (A3.mul h01 lam1)
  let eta0 := A3.inv d0; let eta1 := A3.inv d1
  let eta01 := A3.mul (A3.mul (A3.neg d01) eta0) eta1
  let num0 := A3.add g0 (A3.mul u lam0); let num1 := A3.add g1 (A3.mul up lam1)
  let num01 := A3.add gam01 (A3.add (A3.mul u lam01) lam1)
  let ne0 := A3.mul num0 eta0; let ne1 := A3.mul num1 eta1
  let ne01 := A3.add (A3.mul num0 eta01) (A3.mul num01 eta1)
  let ga0 := A3.mul g0 ay0; let ga1 := A3.mul g1 ay1
  let ga01 := A3.add (A3.mul g0 ay01) (A3.mul gam01 ay1)
  (A3.scaleBall (A3.mul ga0 ne0) b2,
   A3.scaleBall (A3.mul ga1 ne1) b2,
   A3.scaleBall (A3.add (A3.mul ga0 ne01) (A3.mul ga01 ne1)) b2)

def eval3A3 (cell : CP) (l u d : A3) : A3 × A3 :=
  let omD := A3.subBall b1 d
  let sRho2 := A3.mul (A3.scaleBall d b4) omD
  let l2 := A3.sq l; let u2 := A3.sq u
  let z3 := A3.sub (A3.subBall b1 l2) u2
  let dz := A3.mul d z3
  let lp := A3.sqrt (A3.add l2 dz)
  let up := A3.sqrt (A3.add u2 dz)
  let (n0, n1, n01) := bt3A3MidNFast cell l lp
  let (r0, r1, r01) := bt3A3MidRFast cell u up
  let y3 := A3.add (A3.add n1 (A3.div (A3.mul l2 n01) (A3.add l lp)))
                   (A3.div (A3.add r1 (A3.mul u r01)) (A3.add u up))
  let invZ3 := A3.inv z3
  let k3 := A3.mul (A3.div y3 (A3.scaleBall omD b8)) invZ3
  let t1 := A3.mul u r0
  let t0 := A3.mul l2 n0
  let lamTerm := A3.mul (A3.mul sRho2 (A3.sq z3)) k3
  let theta := A3.subBall b1 (A3.mul (A3.scaleBall (A3.sub t1 t0) cell.invG0) invZ3)
  let e3 := A3.sub
    (A3.mul k3 (A3.add (A3.add (A3.scaleBall t1 cell.alpha) (A3.scaleBall t0 cell.omAlpha))
                       (A3.scaleBall lamTerm cell.Lambda)))
    (A3.scaleBall (A3.sq theta) cell.mu)
  (y3, e3)

def pred3Fast3D (cell : CP) (l u d : Ball48) : Bool :=
  let dc := bCenter d
  let omDC := bSub b1 dc
  let sRho2C := bMul (bMul b4 dc) omDC
  let inv8omDC := bInv (bMul b8 omDC)
  let (y3C, e3C) := eval3B cell sRho2C inv8omDC (bCenter l) (bCenter u) dc
  Bool.casesOn (Bool.and (bIsPos y3C) (bIsPos e3C)) false
    (let (y3A, e3A) := eval3A3 cell (A3.varX l) (A3.varY u) (A3.varZ d)
     let dl := bRad l.rad; let du := bRad u.rad; let dd := bRad d.rad
     Bool.and (mvf3 y3C y3A dl du dd) (mvf3 e3C e3A dl du dd))

/-! ### S3 `v7`: Pure-`Ball48` Center + Shared `tb` & `(cmid,amid)` + 1D-`h` Horner + Direct -/

def shiftStepList (mc : Ball48) : List Ball48 → List Ball48
  | [] => []
  | [x] => [x]
  | x :: rest =>
    match shiftStepList mc rest with
    | [] => [x]
    | y :: ys => bAdd x (bMul y mc) :: y :: ys

def taylorShiftGo : Nat → Ball48 → List Ball48 → List Ball48
  | 0, _, _ => []
  | fuel + 1, mc, xs =>
    match shiftStepList mc xs with
    | [] => []
    | c :: tail => c :: taylorShiftGo fuel mc tail

def taylorShiftList (mc : Ball48) (xs : List Ball48) : List Ball48 :=
  taylorShiftGo xs.length mc xs

def hornerBList (cs : List Ball48) (x : Ball48) : Ball48 :=
  cs.foldr (fun c acc => bAdd (bMul acc x) c) b0

@[inline] def A1.mulH (a : Ball48 × Ball48) (hv hdx : Ball48) : Ball48 × Ball48 :=
  (bMul a.1 hv, bAdd (bMul a.2 hv) (bMul a.1 hdx))

def hornerH1 (cs : List Ball48) (hv hdx : Ball48) : A2 :=
  let res := cs.foldr (fun c acc =>
    let p := A1.mulH acc hv hdx
    (bAdd p.1 c, p.2)) (b0, b0)
  { v := res.1, dx := res.2, dy := b0 }

def derivList (k idx : Nat) : List Ball48 → List Ball48
  | [] => []
  | x :: xs => bMul x (bOfRat (Int.ofNat idx) k) :: derivList k (idx + 1) xs

def accumS3Center : Nat → List Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 × Ball48
  | _, [], _, _, _, cmid, amid => (cmid, amid)
  | k, c :: rest, xOdd, xEven, x2, cmid, amid =>
    if k % 2 == 1 then
      accumS3Center (k + 1) rest (bMul xOdd x2) xEven x2 (bAdd cmid (bMul c xOdd)) amid
    else
      accumS3Center (k + 1) rest xOdd (bMul xEven x2) x2 cmid (bSub amid (bMul c xEven))

def accumS3Box : Nat → Nat → List Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 → Ball48 × Ball48
  | 0, _, _, _, _, _, _, cmid, amid => (cmid, amid)
  | fuel + 1, k, cur, hB, xOdd, xEven, x2B, cmid, amid =>
    match cur with
    | [] => (cmid, amid)
    | _ :: [] => (cmid, amid)
    | _ :: tail =>
      let nxt := derivList k 1 tail
      let val := hornerBList nxt hB
      if k % 2 == 1 then
        accumS3Box fuel (k + 1) nxt hB (bMul xOdd x2B) xEven x2B (bAdd cmid (bMul val xOdd)) amid
      else
        accumS3Box fuel (k + 1) nxt hB xOdd (bMul xEven x2B) x2B cmid (bSub amid (bMul val xEven))

def accumS3A2V7 : Nat → Nat → List Ball48 → Ball48 → Ball48 → A2 → A2 → A2 → A2 → A2 → A2 × A2
  | 0, _, _, _, _, _, _, _, cmid, amid => (cmid, amid)
  | fuel + 1, k, cur, hv, hdx, xOdd, xEven, x2Ad, cmid, amid =>
    match cur with
    | [] => (cmid, amid)
    | _ :: [] => (cmid, amid)
    | _ :: tail =>
      let nxt := derivList k 1 tail
      let val := hornerH1 nxt hv hdx
      if k % 2 == 1 then
        accumS3A2V7 fuel (k + 1) nxt hv hdx (A2.mul xOdd x2Ad) xEven x2Ad (A2.add cmid (A2.mul val xOdd)) amid
      else
        accumS3A2V7 fuel (k + 1) nxt hv hdx xOdd (A2.mul xEven x2Ad) x2Ad cmid (A2.sub amid (A2.mul val xEven))

def b4mB (trapId : Nat) (m : Ball48) : Ball48 :=
  if trapId == 0 then bAdd b1 m
  else if trapId == 1 then bAdd (bOfRat 9 16) (bMul m b1_2)
  else if trapId == 2 then bOfRat 3 8
  else if trapId == 3 then bSub (bOfRat 9 16) (bMul m b1_2)
  else bSub b1 m

def b4mA2 (trapId : Nat) (mAd : A2) : A2 :=
  if trapId == 0 then A2.addBall mAd b1
  else if trapId == 1 then A2.addBall (A2.scaleBall mAd b1_2) (bOfRat 9 16)
  else if trapId == 2 then A2.const (bOfRat 3 8)
  else if trapId == 3 then A2.subBall (bOfRat 9 16) (A2.scaleBall mAd b1_2)
  else A2.subBall b1 mAd

def predS3TrapV7 (cell : CP) (trapId : Nat) (rLo rHi m t : Ball48) : Bool :=
  let mc := bCenter m
  let tc := bCenter t
  let tb := taylorShiftList mc cell.bCoefs
  let xC := bMul tc (b4mB trapId mc)
  let x2C := bSq xC
  let (bhatC, tbTail) := match tb with | [] => (b0, []) | c :: rest => (c, rest)
  let (cmidC, amidC) := accumS3Center 1 tbTail b1 b1 x2C b0 b0
  let qC := bAdd (bAdd bhatC (bMul (bMul xC cmidC) cell.twoAlphaM1))
                 (bMul (bMul x2C amidC) cell.lamM1)
  let lhsC := bMul amidC qC
  let invLG := bInv cell.LG
  let kLo := bMul (bSub rLo b1) invLG
  let kHi := bMul (bSub rHi b1) invLG
  let linCLo := bSub b1 (bMul cmidC kLo)
  let gapCLo := bSub (bMul (bSq linCLo) (bMul cell.mu (bSq (bAdd b1 rLo)))) lhsC
  let linCHi := bSub b1 (bMul cmidC kHi)
  let gapCHi := bSub (bMul (bSq linCHi) (bMul cell.mu (bSq (bAdd b1 rHi)))) lhsC
  Bool.casesOn (Bool.and (Bool.and (bIsPos linCLo) (bIsPos gapCLo))
                         (Bool.and (bIsPos linCHi) (bIsPos gapCHi))) false
    (let hv : Ball48 := { mid := O48, rad := m.rad, ok := true }
     let mAd := A2.varX m
     let tAd := A2.varY t
     let xAd := A2.mul tAd (b4mA2 trapId mAd)
     let bhat := hornerH1 tb hv b1
     let x2Ad := A2.sq xAd
     let oneA := A2.const b1
     let z0A := A2.const b0
     let (cmid, amid) := accumS3A2V7 tb.length 1 tb hv b1 oneA oneA x2Ad z0A z0A
     let qAd := A2.add
       (A2.add bhat (A2.scaleBall (A2.mul xAd cmid) cell.twoAlphaM1))
       (A2.scaleBall (A2.mul x2Ad amid) cell.lamM1)
     let lhs := A2.mul amid qAd
     let dm := bRad m.rad
     let dt := bRad t.rad
     let chkR (rB kVal linC gapC : Ball48) : Bool :=
       let lin := A2.subBall b1 (A2.scaleBall cmid kVal)
       let rhs := A2.scaleBall (A2.sq lin) (bMul cell.mu (bSq (bAdd b1 rB)))
       let gap := A2.sub rhs lhs
       Bool.and (mvf2 linC lin dm dt) (mvf2 gapC gap dm dt)
     Bool.and (chkR rLo kLo linCLo gapCLo) (chkR rHi kHi linCHi gapCHi))

def predS3TrapDirectV7 (cell : CP) (trapId : Nat) (rLo rHi m t : Ball48) : Bool :=
  let mc := bCenter m
  let tb := taylorShiftList mc cell.bCoefs
  let hv : Ball48 := { mid := O48, rad := m.rad, ok := true }
  let xB := bMul t (b4mB trapId m)
  let bhat := hornerBList tb hv
  let x2B := bSq xB
  let (cmid, amid) := accumS3Box tb.length 1 tb hv b1 b1 x2B b0 b0
  let qB := bAdd (bAdd bhat (bMul (bMul xB cmid) cell.twoAlphaM1))
                 (bMul (bMul x2B amid) cell.lamM1)
  let lhs := bMul amid qB
  let invLG := bInv cell.LG
  let chkR (rB : Ball48) : Bool :=
    let kVal := bMul (bSub rB b1) invLG
    let lin := bSub b1 (bMul cmid kVal)
    let rhs := bMul (bSq lin) (bMul cell.mu (bSq (bAdd b1 rB)))
    Bool.and (bIsPos lin) (bIsPos (bSub rhs lhs))
  Bool.and (chkR rLo) (chkR rHi)

/-! ### S4 Fast 8-Tuple (`B8`) -/

@[inline] def bfPair (p d a b : Ball48) : Ball48 × Ball48 :=
  (bAdd (bMul p a) (bMul d b), bAdd (bMul d a) (bMul p b))

def bf1 (p d : Ball48) (v : B8) : B8 :=
  let (y0, y1) := bfPair p d v.x0 v.x1
  let (y2, y3) := bfPair p d v.x2 v.x3
  let (y4, y5) := bfPair p d v.x4 v.x5
  let (y6, y7) := bfPair p d v.x6 v.x7
  { x0 := y0, x1 := y1, x2 := y2, x3 := y3, x4 := y4, x5 := y5, x6 := y6, x7 := y7 }

def bf2 (p d : Ball48) (v : B8) : B8 :=
  let (y0, y2) := bfPair p d v.x0 v.x2
  let (y1, y3) := bfPair p d v.x1 v.x3
  let (y4, y6) := bfPair p d v.x4 v.x6
  let (y5, y7) := bfPair p d v.x5 v.x7
  { x0 := y0, x1 := y1, x2 := y2, x3 := y3, x4 := y4, x5 := y5, x6 := y6, x7 := y7 }

def bf4 (p d : Ball48) (v : B8) : B8 :=
  let (y0, y4) := bfPair p d v.x0 v.x4
  let (y1, y5) := bfPair p d v.x1 v.x5
  let (y2, y6) := bfPair p d v.x2 v.x6
  let (y3, y7) := bfPair p d v.x3 v.x7
  { x0 := y0, x1 := y1, x2 := y2, x3 := y3, x4 := y4, x5 := y5, x6 := y6, x7 := y7 }

def bGMid (p LG UG VG : Ball48) : Ball48 :=
  let om := bSub b1 p
  let s1p := bSub (bAdd (bSqrt p) (bSqrt om)) b1
  let h := bMul b2 (bSqrt (bMul p om))
  let lam := bAdd LG (bMul h (bAdd UG (bMul h VG)))
  let num := bAdd b1 (bDiv (bSub (bMul b2 p) b1) (bAdd b1 (bMul h lam)))
  bMul s1p num

def sumGMid8 (v : B8) (LG UG VG : Ball48) : Ball48 :=
  bAdd (bAdd (bAdd (bGMid v.x0 LG UG VG) (bGMid v.x1 LG UG VG))
             (bAdd (bGMid v.x2 LG UG VG) (bGMid v.x3 LG UG VG)))
       (bAdd (bAdd (bGMid v.x4 LG UG VG) (bGMid v.x5 LG UG VG))
             (bAdd (bGMid v.x6 LG UG VG) (bGMid v.x7 LG UG VG)))

def predS4Fast (cell : CP) (rho : Ball48) : Bool :=
  let p := bMul b1_2 (bAdd b1 rho)
  let d := bMul b1_2 (bSub b1 rho)
  let psi0 := bPsi0OfRho rho
  cell.s4Mono.all fun (v0, bhat) =>
    let v1 := bf1 p d v0
    let v2 := bf2 p d v1
    let v3 := bf4 p d v2
    let eg := bMul b1_8 (sumGMid8 v3 cell.LG cell.UG cell.VG)
    bIsPos (bSub eg (bMul psi0 bhat))

/-! ### Fast `SplitTree1DFast`, `SplitTree2DFast`, `SplitTree3DFast` + Chunking Lemmas -/

def verifySplitTree1DFast (pred : Ball48 → Bool)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat) : SplitTree1D → Bool
  | SplitTree1D.leaf =>
      let bx := bOfInterval loNum loDen hiNum hiDen
      Bool.casesOn bx.ok false (pred bx)
  | SplitTree1D.split mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (verifySplitTree1DFast pred loNum loDen mn md l)
                  (verifySplitTree1DFast pred mn md hiNum hiDen r))
        false

theorem verifySplitTree1DFast_split
    (pred : Ball48 → Bool)
    (loNum : Int) (loDen : Nat) (hiNum : Int) (hiDen : Nat)
    (mn : Int) (md : Nat) (l r : SplitTree1D)
    (hMd : Nat.beq md 0 = false)
    (hl : verifySplitTree1DFast pred loNum loDen mn md l = true)
    (hr : verifySplitTree1DFast pred mn md hiNum hiDen r = true) :
    verifySplitTree1DFast pred loNum loDen hiNum hiDen
      (SplitTree1D.split mn md l r) = true := by
  dsimp [verifySplitTree1DFast]; rw [hMd, hl, hr]; rfl

inductive SplitTree2DFast where
  | leaf (direct : Bool)
  | splitX (midNum : Int) (midDen : Nat) (left right : SplitTree2DFast)
  | splitY (midNum : Int) (midDen : Nat) (left right : SplitTree2DFast)
  deriving Repr

def verifySplitTree2DFast (predDirect predFast : Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat) : SplitTree2DFast → Bool
  | SplitTree2DFast.leaf direct =>
      let bx := bOfInterval x0n x0d x1n x1d
      let by_ := bOfInterval y0n y0d y1n y1d
      Bool.casesOn (Bool.and bx.ok by_.ok) false
        (Bool.casesOn direct (predFast bx by_) (predDirect bx by_))
  | SplitTree2DFast.splitX mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (verifySplitTree2DFast predDirect predFast x0n x0d mn md y0n y0d y1n y1d l)
                  (verifySplitTree2DFast predDirect predFast mn md x1n x1d y0n y0d y1n y1d r))
        false
  | SplitTree2DFast.splitY mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d mn md l)
                  (verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d mn md y1n y1d r))
        false

theorem verifySplitTree2DFast_splitX
    (predDirect predFast : Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (mn : Int) (md : Nat) (l r : SplitTree2DFast)
    (hMd : Nat.beq md 0 = false)
    (hl : verifySplitTree2DFast predDirect predFast x0n x0d mn md y0n y0d y1n y1d l = true)
    (hr : verifySplitTree2DFast predDirect predFast mn md x1n x1d y0n y0d y1n y1d r = true) :
    verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d
      (SplitTree2DFast.splitX mn md l r) = true := by
  dsimp [verifySplitTree2DFast]; rw [hMd, hl, hr]; rfl

theorem verifySplitTree2DFast_splitY
    (predDirect predFast : Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (mn : Int) (md : Nat) (l r : SplitTree2DFast)
    (hMd : Nat.beq md 0 = false)
    (hl : verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d mn md l = true)
    (hr : verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d mn md y1n y1d r = true) :
    verifySplitTree2DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d
      (SplitTree2DFast.splitY mn md l r) = true := by
  dsimp [verifySplitTree2DFast]; rw [hMd, hl, hr]; rfl

inductive SplitTree3DFast where
  | leaf (direct : Bool)
  | splitX (midNum : Int) (midDen : Nat) (left right : SplitTree3DFast)
  | splitY (midNum : Int) (midDen : Nat) (left right : SplitTree3DFast)
  | splitZ (midNum : Int) (midDen : Nat) (left right : SplitTree3DFast)
  deriving Repr

def verifySplitTree3DFast (predDirect predFast : Ball48 → Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat) : SplitTree3DFast → Bool
  | SplitTree3DFast.leaf direct =>
      let bx := bOfInterval x0n x0d x1n x1d
      let by_ := bOfInterval y0n y0d y1n y1d
      let bz := bOfInterval z0n z0d z1n z1d
      Bool.casesOn (Bool.and bx.ok (Bool.and by_.ok bz.ok)) false
        (Bool.casesOn direct (predFast bx by_ bz) (predDirect bx by_ bz))
  | SplitTree3DFast.splitX mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (verifySplitTree3DFast predDirect predFast x0n x0d mn md y0n y0d y1n y1d z0n z0d z1n z1d l)
                  (verifySplitTree3DFast predDirect predFast mn md x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d r))
        false
  | SplitTree3DFast.splitY mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d mn md z0n z0d z1n z1d l)
                  (verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d mn md y1n y1d z0n z0d z1n z1d r))
        false
  | SplitTree3DFast.splitZ mn md l r =>
      Bool.casesOn (Nat.beq md 0)
        (Bool.and (verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d mn md l)
                  (verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d mn md z1n z1d r))
        false

theorem verifySplitTree3DFast_splitX
    (predDirect predFast : Ball48 → Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (mn : Int) (md : Nat) (l r : SplitTree3DFast)
    (hMd : Nat.beq md 0 = false)
    (hl : verifySplitTree3DFast predDirect predFast x0n x0d mn md y0n y0d y1n y1d z0n z0d z1n z1d l = true)
    (hr : verifySplitTree3DFast predDirect predFast mn md x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d r = true) :
    verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d
      (SplitTree3DFast.splitX mn md l r) = true := by
  dsimp [verifySplitTree3DFast]; rw [hMd, hl, hr]; rfl

theorem verifySplitTree3DFast_splitY
    (predDirect predFast : Ball48 → Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (mn : Int) (md : Nat) (l r : SplitTree3DFast)
    (hMd : Nat.beq md 0 = false)
    (hl : verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d mn md z0n z0d z1n z1d l = true)
    (hr : verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d mn md y1n y1d z0n z0d z1n z1d r = true) :
    verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d
      (SplitTree3DFast.splitY mn md l r) = true := by
  dsimp [verifySplitTree3DFast]; rw [hMd, hl, hr]; rfl

theorem verifySplitTree3DFast_splitZ
    (predDirect predFast : Ball48 → Ball48 → Ball48 → Bool)
    (x0n : Int) (x0d : Nat) (x1n : Int) (x1d : Nat)
    (y0n : Int) (y0d : Nat) (y1n : Int) (y1d : Nat)
    (z0n : Int) (z0d : Nat) (z1n : Int) (z1d : Nat)
    (mn : Int) (md : Nat) (l r : SplitTree3DFast)
    (hMd : Nat.beq md 0 = false)
    (hl : verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d mn md l = true)
    (hr : verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d mn md z1n z1d r = true) :
    verifySplitTree3DFast predDirect predFast x0n x0d x1n x1d y0n y0d y1n y1d z0n z0d z1n z1d
      (SplitTree3DFast.splitZ mn md l r) = true := by
  dsimp [verifySplitTree3DFast]; rw [hMd, hl, hr]; rfl

end MflConj39RegimeIII
