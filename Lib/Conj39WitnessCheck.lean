import Lib.Conj39WitnessCover
namespace Conj39WitnessCert
def scaleRow (c : Int) (r : List Int) : List Int := r.map (c * ·)

def addRow : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addRow xs ys
  | xs, [] => xs
  | [], ys => ys

def mulRow (c0 c1 : Int) (r : List Int) : List Int :=
  addRow (scaleRow c0 r ++ [0]) (0 :: scaleRow c1 r)

def scalePoly (c : Int) (p : List (List Int)) : List (List Int) :=
  p.map (scaleRow c)

def addPoly : List (List Int) → List (List Int) → List (List Int)
  | r1 :: p1, r2 :: p2 => addRow r1 r2 :: addPoly p1 p2
  | p1, [] => p1
  | [], p2 => p2

def subPoly (p q : List (List Int)) : List (List Int) :=
  addPoly p (scalePoly (-1) q)

def zeroRow (n : Nat) : List Int := List.replicate n 0

def mulGrid (g : Int × Int × Int × Int) (p : List (List Int)) : List (List Int) :=
  let (a00, a01, a10, a11) := g
  let p0 := p.map (mulRow a00 a01)
  let p1 := p.map (mulRow a10 a11)
  let rowLen := match p with | r :: _ => r.length + 1 | [] => 1
  addPoly (p0 ++ [zeroRow rowLen]) (zeroRow rowLen :: p1)

def allNonnegPoly (p : List (List Int)) : Bool :=
  p.all (fun r => r.all (fun c => decide (0 ≤ c)))


def oneGrid : Int × Int × Int × Int := (1, 1, 1, 1)

def homog5 (g1 g2 g3 g4 g5 : Int × Int × Int × Int) : List (List Int) :=
  mulGrid g5 (mulGrid g4 (mulGrid g3 (mulGrid g2 (mulGrid g1 [[1]]))))


/-- Upper-root witnesses (all scaled by `S`) for a chord slope lower bound `sl / S`
    between `[pL, pR]` and `[qL, qR]`. -/
structure SlopeCert where
  s_ap : Nat
  f_ap : Nat
  s_bp : Nat
  f_bp : Nat
  s_am : Nat
  f_am : Nat
  s_bm : Nat
  f_bm : Nat
  sl : Nat
deriving Repr

/-- One interior segment `[kL, kR]` of a separated chain, with verified slope lower bound
    and scaled arc-length contribution `contrib / S ≤ (sl / S) * (kR - kL)`. -/
structure MidSegCert where
  kL : ℚ
  kR : ℚ
  slope : SlopeCert
  contrib : Nat
deriving Repr

/-- Lower-root witnesses (all scaled by `S`) for the four corners of `[mL, mR] × [xL, xR]`,
    and upper bounds `j00, j01, j10, j11` (scaled by `S`) on `J` at
    `(mL, xL), (mL, xR), (mR, xL), (mR, xR)`. -/
structure CornerRoots where
  uP_mL : Nat
  uM_mL : Nat
  uP_mR : Nat
  uM_mR : Nat
  vP_xL : Nat
  vM_xL : Nat
  vP_xR : Nat
  vM_xR : Nat
  j00 : Nat
  j01 : Nat
  j10 : Nat
  j11 : Nat
deriving Repr

inductive RectKind where
  | single (slope : SlopeCert)
  | chain (mLtX : Bool) (kFirst kLast : ℚ) (s0 s1 : SlopeCert) (segs : List MidSegCert)
deriving Repr

structure RectCert where
  mL : ℚ
  mR : ℚ
  xL : ℚ
  xR : ℚ
  corners : CornerRoots
  kind : RectKind
deriving Repr

structure StripCert where
  ell : ℚ
  h : ℚ
  b : ℚ
  c : ℚ
  alpha : ℚ
  eta : ℚ
  S : Nat
  mGrid : List ℚ
  rects : List RectCert
deriving Repr

/-- Integer check for `1 + q ≤ (s / S)^2` and `s / S ≤ (f / S)^2`. -/
def checkUpperRootPlus (S : Nat) (q : ℚ) (s f : Nat) : Bool :=
  decide (0 < s) && decide (0 < f) &&
  decide ((q.den : Int) + q.num ≤ 0 ||
    ((q.den : Int) + q.num) * ((S : Int) * (S : Int)) ≤ (s : Int) * (s : Int) * (q.den : Int)) &&
  decide ((s : Nat) * S ≤ f * f)

/-- Integer check for `1 - q ≤ (s / S)^2` and `s / S ≤ (f / S)^2`. -/
def checkUpperRootMinus (S : Nat) (q : ℚ) (s f : Nat) : Bool :=
  decide (0 < s) && decide (0 < f) &&
  decide ((q.den : Int) - q.num ≤ 0 ||
    ((q.den : Int) - q.num) * ((S : Int) * (S : Int)) ≤ (s : Int) * (s : Int) * (q.den : Int)) &&
  decide ((s : Nat) * S ≤ f * f)

/-- Integer check for `sl / S ≤ slope([pL, pR], [qL, qR])`. -/
def checkSlope (S : Nat) (pL pR qL qR : ℚ) (sc : SlopeCert) : Bool :=
  checkUpperRootPlus S pR sc.s_ap sc.f_ap &&
  checkUpperRootPlus S qR sc.s_bp sc.f_bp &&
  checkUpperRootMinus S pL sc.s_am sc.f_am &&
  checkUpperRootMinus S qL sc.s_bm sc.f_bm &&
  let Dp := (sc.s_ap + sc.s_bp) * (sc.f_ap + sc.f_bp)
  let Dm := (sc.s_am + sc.s_bm) * (sc.f_am + sc.f_bm)
  let S2 := S * S
  let S6 := S2 * S2 * S2
  decide (sc.sl * sc.sl * (Dp * Dp) * (Dm * Dm) ≤ 2 * S6 * (Dm * Dm + Dp * Dp))

/-- Integer check for `(u / S)^2 ≤ 1 + q`. -/
def checkLowerRootPlus (S : Nat) (q : ℚ) (u : Nat) : Bool :=
  decide ((u : Int) * (u : Int) * (q.den : Int) ≤ ((q.den : Int) + q.num) * ((S : Int) * (S : Int)))

/-- Integer check for `(u / S)^2 ≤ 1 - q`. -/
def checkLowerRootMinus (S : Nat) (q : ℚ) (u : Nat) : Bool :=
  decide ((u : Int) * (u : Int) * (q.den : Int) ≤ ((q.den : Int) - q.num) * ((S : Int) * (S : Int)))

/-- Integer check for `K(1+m, 1+x) + K(1-m, 1-x) ≤ j / S` from root lower bounds. -/
def checkCornerJ (S : Nat) (uP vP uM vM j : Nat) : Bool :=
  let sP := uP + vP
  let sM := uM + vM
  let dP := uP * (sP * sP)
  let dM := uM * (sM * sM)
  let S2 := S * S
  let S4 := S2 * S2
  decide (0 < uP) && decide (0 < uM) &&
  decide (S4 * (dM + dP) ≤ 4 * j * dP * dM)

def checkCorners (S : Nat) (mL mR xL xR : ℚ) (cr : CornerRoots) : Bool :=
  checkLowerRootPlus S mL cr.uP_mL && checkLowerRootMinus S mL cr.uM_mL &&
  checkLowerRootPlus S mR cr.uP_mR && checkLowerRootMinus S mR cr.uM_mR &&
  checkLowerRootPlus S xL cr.vP_xL && checkLowerRootMinus S xL cr.vM_xL &&
  checkLowerRootPlus S xR cr.vP_xR && checkLowerRootMinus S xR cr.vM_xR &&
  checkCornerJ S cr.uP_mL cr.vP_xL cr.uM_mL cr.vM_xL cr.j00 &&
  checkCornerJ S cr.uP_mL cr.vP_xR cr.uM_mL cr.vM_xR cr.j01 &&
  checkCornerJ S cr.uP_mR cr.vP_xL cr.uM_mR cr.vM_xL cr.j10 &&
  checkCornerJ S cr.uP_mR cr.vP_xR cr.uM_mR cr.vM_xR cr.j11

def checkMidSeg (S : Nat) (seg : MidSegCert) : Bool :=
  decide (seg.kL < seg.kR) &&
  checkSlope S seg.kL seg.kL seg.kR seg.kR seg.slope &&
  decide ((seg.contrib : Int) * ((seg.kL.den : Int) * (seg.kR.den : Int)) ≤
    (seg.slope.sl : Int) * (seg.kR.num * (seg.kL.den : Int) - seg.kL.num * (seg.kR.den : Int)))

def checkMidChain (S : Nat) : ℚ → ℚ → List MidSegCert → Bool
  | kStart, kEnd, [] => decide (kStart = kEnd)
  | kStart, kEnd, seg :: rest =>
      decide (seg.kL = kStart) && checkMidSeg S seg && checkMidChain S seg.kR kEnd rest

def sumMidContrib : List MidSegCert → Nat
  | [] => 0
  | seg :: rest => seg.contrib + sumMidContrib rest

def scaleQ (D : Nat) (q : ℚ) : Int :=
  q.num * ((D / q.den : Nat) : Int)

def lcm4 (a b c d : Nat) : Nat :=
  Nat.lcm (Nat.lcm a b) (Nat.lcm c d)

def checkRect (S : Nat) (b c alpha eta : ℚ) (rc : RectCert) : Bool :=
  let Dp := lcm4 b.den c.den alpha.den eta.den
  let bS := scaleQ Dp b
  let cS := scaleQ Dp c
  let aS := scaleQ Dp alpha
  let eS := scaleQ Dp eta
  decide ((-1 : ℚ) < rc.mL) && decide (rc.mL < rc.mR) && decide (rc.mR < 1) &&
  decide ((-1 : ℚ) ≤ rc.xL) && decide (rc.xL < rc.xR) && decide (rc.xR ≤ 1) &&
  checkCorners S rc.mL rc.mR rc.xL rc.xR rc.corners &&
  match rc.kind with
  | .single slc =>
      let Dx := lcm4 rc.mL.den rc.mR.den rc.xL.den rc.xR.den
      let mLs := scaleQ Dx rc.mL
      let mRs := scaleQ Dx rc.mR
      let xLs := scaleQ Dx rc.xL
      let xRs := scaleQ Dx rc.xR
      let wMax := max (xRs - mLs) (mRs - xLs)
      let jMax : Int := max (max rc.corners.j00 rc.corners.j01) (max rc.corners.j10 rc.corners.j11)
      let Si : Int := S
      let Dxi : Int := Dx
      let Dx2 := Dxi * Dxi
      checkSlope S rc.mL rc.mR rc.xL rc.xR slc &&
      decide (aS * jMax * Si * Dx2 + eS * (wMax * wMax) * (jMax * jMax) ≤
        2 * bS * (slc.sl : Int) * Si * Dx2 + cS * (Si * Si) * Dx2)
  | .chain mLtX kFirst kLast s0 s1 segs =>
      let sepOk :=
        if mLtX then
          decide (rc.mR < kFirst) && decide (kLast < rc.xL) &&
          checkSlope S rc.mL rc.mR kFirst kFirst s0 &&
          checkSlope S kLast kLast rc.xL rc.xR s1
        else
          decide (rc.xR < kFirst) && decide (kLast < rc.mL) &&
          checkSlope S rc.xL rc.xR kFirst kFirst s0 &&
          checkSlope S kLast kLast rc.mL rc.mR s1
      let Dx := Nat.lcm (lcm4 rc.mL.den rc.mR.den rc.xL.den rc.xR.den) (Nat.lcm kFirst.den kLast.den)
      let mLs := scaleQ Dx rc.mL
      let mRs := scaleQ Dx rc.mR
      let xLs := scaleQ Dx rc.xL
      let xRs := scaleQ Dx rc.xR
      let kFs := scaleQ Dx kFirst
      let kLs := scaleQ Dx kLast
      let Si : Int := S
      let Dxi : Int := Dx
      let midS : Int := (sumMidContrib segs : Int) * Dxi
      let s0i : Int := s0.sl
      let s1i : Int := s1.sl
      let w00 := if mLtX then xLs - mLs else mLs - xLs
      let w01 := if mLtX then xRs - mLs else mLs - xRs
      let w10 := if mLtX then xLs - mRs else mRs - xLs
      let w11 := if mLtX then xRs - mRs else mRs - xRs
      let t00 := if mLtX then s0i * (kFs - mLs) + midS + s1i * (xLs - kLs)
                 else s0i * (kFs - xLs) + midS + s1i * (mLs - kLs)
      let t01 := if mLtX then s0i * (kFs - mLs) + midS + s1i * (xRs - kLs)
                 else s0i * (kFs - xRs) + midS + s1i * (mLs - kLs)
      let t10 := if mLtX then s0i * (kFs - mRs) + midS + s1i * (xLs - kLs)
                 else s0i * (kFs - xLs) + midS + s1i * (mRs - kLs)
      let t11 := if mLtX then s0i * (kFs - mRs) + midS + s1i * (xRs - kLs)
                 else s0i * (kFs - xRs) + midS + s1i * (mRs - kLs)
      let gW : Int × Int × Int × Int := (w00, w01, w10, w11)
      let gJ : Int × Int × Int × Int :=
        (rc.corners.j00, rc.corners.j01, rc.corners.j10, rc.corners.j11)
      let gLin : Int × Int × Int × Int :=
        (2 * bS * t00 + cS * Si * w00,
         2 * bS * t01 + cS * Si * w01,
         2 * bS * t10 + cS * Si * w10,
         2 * bS * t11 + cS * Si * w11)
      let SDx2 := Si * (Dxi * Dxi)
      let pLin := scalePoly SDx2 (homog5 gLin oneGrid oneGrid oneGrid oneGrid)
      let pAlp := scalePoly (aS * SDx2) (homog5 gW gJ oneGrid oneGrid oneGrid)
      let pEta := scalePoly eS (homog5 gW gW gW gJ gJ)
      let pTotal := subPoly (subPoly pLin pAlp) pEta
      sepOk && checkMidChain S kFirst kLast segs && allNonnegPoly pTotal


end Conj39WitnessCert
namespace Conj39WitnessBinary
open Conj39WitnessCert Conj39WitnessCover

abbrev Payload := CornerRoots × RectKind

def test (S : ℕ) (b c α η : ℚ) : Test Payload :=
  fun l h a d p => checkRect S b c α η ⟨l, h, a, d, p.1, p.2⟩

end Conj39WitnessBinary
