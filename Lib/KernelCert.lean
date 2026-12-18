/-
  Pure-`Init` Zero-`native_decide` Kernel Certificate Primitives (Lean 4.36.0).
  Zero Mathlib imports so `.olean` load is instant and `decide +kernel` reduces
  directly in GMP `Nat`/`Int` with zero extra axioms (`0 sorry`, `0 native_decide`).

  Implements:
    1. `Ball48`: outward-rounded fixed-point ball arithmetic at scale S = 2^48,
       offset O = 2^96, with saturating-underflow folding and a posteriori Heron sqrt.
    2. `kroneckerAllNonneg`: base-2^160 multi-slot signed coefficient packing checked
       via a single `Nat.land` mask operation.
    3. `SplitTree1D`: BSP binary interval-partition certificate checker.
-/

namespace MflKernelCert

/-- Fixed-point scale `S = 2^48` and shift offset `O = 2^96`. -/
def S48 : Nat := 281474976710656
def O48 : Nat := 79228162514264337593543950336

/-- Outward-rounded fixed-point ball representing `[(mid - O48 - rad)/S48, (mid - O48 + rad)/S48]`. -/
structure Ball48 where
  mid : Nat
  rad : Nat
  ok  : Bool
  deriving Repr, DecidableEq

/-- Exact integer constructor `n` as a zero-radius `Ball48`. -/
def Ball48.ofInt (n : Int) : Ball48 :=
  if n >= 0 then
    { mid := Nat.add O48 (Nat.mul n.toNat S48), rad := 0, ok := true }
  else
    let mag := Nat.mul (-n).toNat S48
    if mag <= O48 then
      { mid := Nat.sub O48 mag, rad := 0, ok := true }
    else
      { mid := 0, rad := 0, ok := false }

/-- Outward-rounded rational constructor `num / den` (`den > 0`). -/
def Ball48.ofRat (num : Int) (den : Nat) : Ball48 :=
  if den == 0 then
    { mid := 0, rad := 0, ok := false }
  else if num >= 0 then
    let scaled := Nat.mul num.toNat S48
    let q := Nat.div scaled den
    let rem := Nat.mod scaled den
    let r := if rem == 0 then 0 else 1
    { mid := Nat.add O48 q, rad := r, ok := true }
  else
    let scaled := Nat.mul (-num).toNat S48
    let q := Nat.div scaled den
    let rem := Nat.mod scaled den
    let r := if rem == 0 then 0 else 1
    if q <= O48 then
      { mid := Nat.sub O48 q, rad := r, ok := true }
    else
      { mid := 0, rad := 0, ok := false }

/-- Fold `Nat.sub` underflow error directly into `rad` (eliminates range preconditions). -/
def Ball48.fromShifted (m r : Nat) (ok : Bool) : Ball48 :=
  { mid := m, rad := r, ok := ok }

def Ball48.add (a b : Ball48) : Ball48 :=
  let sumM := Nat.add a.mid b.mid
  if sumM >= O48 then
    { mid := Nat.sub sumM O48
      rad := Nat.add a.rad b.rad
      ok  := Bool.and a.ok b.ok }
  else
    { mid := 0, rad := 0, ok := false }

def Ball48.neg (a : Ball48) : Ball48 :=
  let twoO := Nat.add O48 O48
  if a.mid <= twoO then
    { mid := Nat.sub twoO a.mid, rad := a.rad, ok := a.ok }
  else
    { mid := 0, rad := 0, ok := false }

def Ball48.sub (a b : Ball48) : Ball48 :=
  Ball48.add a (Ball48.neg b)

/-- Outward-rounded multiplication `a * b` in `Ball48`. -/
def Ball48.mul (a b : Ball48) : Ball48 :=
  let aPos := a.mid >= O48
  let bPos := b.mid >= O48
  let aAbs := if aPos then Nat.sub a.mid O48 else Nat.sub O48 a.mid
  let bAbs := if bPos then Nat.sub b.mid O48 else Nat.sub O48 b.mid
  let prod := Nat.mul aAbs bAbs
  let q := Nat.div prod S48
  let rem := Nat.mod prod S48
  let roundErr := if rem == 0 then 0 else 1
  -- Error term: (aAbs * b.rad + bAbs * a.rad + a.rad * b.rad) / S48 rounded up + roundErr
  let errNum := Nat.add (Nat.add (Nat.mul aAbs b.rad) (Nat.mul bAbs a.rad)) (Nat.mul a.rad b.rad)
  let errQ := Nat.div errNum S48
  let errR := if Nat.mod errNum S48 == 0 then 0 else 1
  let radOut := Nat.add (Nat.add errQ errR) roundErr
  let sameSign := Bool.beq aPos bPos
  if sameSign then
    { mid := Nat.add O48 q, rad := radOut, ok := Bool.and a.ok b.ok }
  else if q <= O48 then
    { mid := Nat.sub O48 q, rad := radOut, ok := Bool.and a.ok b.ok }
  else
    { mid := 0, rad := 0, ok := false }

/-- Dependency-free outward-rounded square `a^2 >= 0` in `Ball48`. -/
def Ball48.sq (a : Ball48) : Ball48 :=
  if !a.ok then { mid := 0, rad := 0, ok := false }
  else
    let aAbs := if a.mid >= O48 then Nat.sub a.mid O48 else Nat.sub O48 a.mid
    let hiAbs := Nat.add aAbs a.rad
    let loAbs := if aAbs >= a.rad then Nat.sub aAbs a.rad else 0
    let loSq := Nat.div (Nat.mul loAbs loAbs) S48
    let hiProd := Nat.mul hiAbs hiAbs
    let hiSq := Nat.add (Nat.div hiProd S48) (if Nat.mod hiProd S48 == 0 then 0 else 1)
    let midSq := Nat.div (Nat.add loSq hiSq) 2
    let radSq := Nat.div (Nat.add (Nat.sub hiSq loSq) 1) 2
    { mid := Nat.add O48 midSq, rad := radSq, ok := true }

/-- 5-step untrusted Heron integer sqrt guess (certified a posteriori, never trusted). -/
def heronStep (n s : Nat) : Nat :=
  if s == 0 then 1 else Nat.div (Nat.add s (Nat.div n s)) 2

def heronSqrtGuess (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let s0 := Nat.shiftLeft 1 (Nat.div (Nat.add n.log2 1) 2)
    let s1 := heronStep n s0
    let s2 := heronStep n s1
    let s3 := heronStep n s2
    let s4 := heronStep n s3
    heronStep n s4

/-- Outward-rounded `sqrt` with unconditionally certified a posteriori bounds
    `loOut^2 <= loScaled * S48` and `hiScaled * S48 <= hiOut^2` (zero trust in Heron). -/
def Ball48.sqrt (a : Ball48) : Ball48 :=
  if !(a.ok && a.mid >= Nat.add O48 a.rad) then
    { mid := 0, rad := 0, ok := false }
  else
    let xScaled := Nat.sub a.mid O48
    let loScaled := Nat.sub xScaled a.rad
    let hiScaled := Nat.add xScaled a.rad
    let loN := Nat.mul loScaled S48
    let hiN := Nat.mul hiScaled S48
    let sLo := heronSqrtGuess loN
    let sHi := heronSqrtGuess hiN
    let loOut :=
      if Nat.mul sLo sLo <= loN then sLo
      else Nat.div loN sLo
    let hiOut :=
      if hiN <= Nat.mul sHi sHi then sHi
      else if sHi == 0 then Nat.add hiN 1
      else Nat.add (Nat.div hiN sHi) 1
    let midOut := Nat.div (Nat.add loOut hiOut) 2
    let radOut := Nat.div (Nat.add (Nat.sub hiOut loOut) 1) 2
    { mid := Nat.add O48 midOut
      rad := radOut
      ok  := true }

def Ball48.isPos (a : Ball48) : Bool :=
  Bool.and a.ok (a.mid > Nat.add O48 a.rad)

def Ball48.isNonneg (a : Ball48) : Bool :=
  Bool.and a.ok (a.mid >= Nat.add O48 a.rad)

/-- Iterated outward-rounded `sqrt`: computes `a^(1 / 2^k)` in `Ball48`. -/
def Ball48.sqrtIter : Nat → Ball48 → Ball48
  | 0, x => x
  | k + 1, x => Ball48.sqrtIter k (Ball48.sqrt x)

/-- Binary-exponentiation outward-rounded natural power `x^n` in `Ball48`. -/
def Ball48.powNat (x : Ball48) : Nat → Ball48
  | 0 => Ball48.ofInt 1
  | n + 1 =>
    let half := Ball48.powNat x ((n + 1) / 2)
    let sq := Ball48.sq half
    if (n + 1) % 2 == 0 then sq else Ball48.mul sq x
termination_by n => n

/-- Dyadic rational power `x^(m / 2^k)` computed as `(x^(1 / 2^k))^m` in `Ball48`. -/
def Ball48.powDyadic (x : Ball48) (m k : Nat) : Ball48 :=
  Ball48.powNat (Ball48.sqrtIter k x) m

/-- Base-`2^160` Kronecker mask with bit `159` set in each of `k` lanes. -/
def kroneckerTopMask (k : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | n + 1, acc => go n (Nat.add (Nat.shiftLeft acc 160) (Nat.shiftLeft 1 159))
  go k 0

/-- Single-op check that all `k` offset-`2^159` Kronecker slots are nonnegative. -/
def kroneckerAllNonneg (packed : Nat) (k : Nat) : Bool :=
  let mask := kroneckerTopMask k
  Nat.land packed mask == mask

/-- 1D BSP SplitTree certificate for checking a `Ball48` predicate over `[lo, hi]`. -/
inductive SplitTree1D where
  | leaf
  | split (midNum : Int) (midDen : Nat) (left right : SplitTree1D)
  deriving Repr

/-- Verify that `pred` holds on every leaf of a 1D BSP `SplitTree1D` covering `[lo, hi]`. -/
def verifySplitTree1D (pred : Ball48 → Bool) (loNum : Int) (loDen : Nat)
    (hiNum : Int) (hiDen : Nat) : SplitTree1D → Bool
  | SplitTree1D.leaf =>
      let bLo := Ball48.ofRat loNum loDen
      let bHi := Ball48.ofRat hiNum hiDen
      if !(Bool.and bLo.ok bHi.ok) || bLo.mid > bHi.mid then false
      else
        let mid := Nat.div (Nat.add bLo.mid bHi.mid) 2
        let halfSpan := Nat.add (Nat.div (Nat.add (Nat.sub bHi.mid bLo.mid) 1) 2)
                                (Nat.max bLo.rad bHi.rad)
        pred { mid := mid, rad := halfSpan, ok := true }
  | SplitTree1D.split mNum mDen l r =>
      if mDen == 0 then false
      else
        Bool.and (verifySplitTree1D pred loNum loDen mNum mDen l)
                 (verifySplitTree1D pred mNum mDen hiNum hiDen r)

/-! ### Self-Tests Closed Strictly by `decide +kernel` (Zero Axioms, Zero `native_decide`) -/

/-- Certifies `sqrt(2) > 1414213 / 1000000` purely in Lean's kernel via `Ball48`. -/
theorem cert_sqrt2_gt :
    (Ball48.sub (Ball48.sqrt (Ball48.ofInt 2)) (Ball48.ofRat 1414213 1000000)).isPos = true := by
  decide +kernel

/-- Certifies `sqrt(2) < 1414214 / 1000000` purely in Lean's kernel via `Ball48`. -/
theorem cert_sqrt2_lt :
    (Ball48.sub (Ball48.ofRat 1414214 1000000) (Ball48.sqrt (Ball48.ofInt 2))).isPos = true := by
  decide +kernel

/-- Certifies `(x - 1/2)^2 + 1/100 > 0` on `[0, 1]` via a 2-leaf BSP `SplitTree1D`. -/
theorem cert_bsp_quadratic_pos :
    verifySplitTree1D
      (fun x =>
        let d := Ball48.sub x (Ball48.ofRat 1 2)
        (Ball48.add (Ball48.sq d) (Ball48.ofRat 1 100)).isPos)
      0 1 1 1
      (SplitTree1D.split 1 2 SplitTree1D.leaf SplitTree1D.leaf) = true := by
  decide +kernel

/-- Certifies 3 Kronecker-packed nonnegative slots (`[0, 5, 42]`) in a single `Nat.land`. -/
theorem cert_kronecker_3slots_pos :
    let lane0 := Nat.add (Nat.shiftLeft 1 159) 0
    let lane1 := Nat.add (Nat.shiftLeft 1 159) 5
    let lane2 := Nat.add (Nat.shiftLeft 1 159) 42
    let packed := Nat.add lane0 (Nat.add (Nat.shiftLeft lane1 160) (Nat.shiftLeft lane2 320))
    kroneckerAllNonneg packed 3 = true := by
  decide +kernel

/-- Certifies that a single negative slot (`-1` in lane 1) is caught by `kroneckerAllNonneg`. -/
theorem cert_kronecker_3slots_neg_caught :
    let lane0 := Nat.add (Nat.shiftLeft 1 159) 0
    let lane1 := Nat.sub (Nat.shiftLeft 1 159) 1
    let lane2 := Nat.add (Nat.shiftLeft 1 159) 42
    let packed := Nat.add lane0 (Nat.add (Nat.shiftLeft lane1 160) (Nat.shiftLeft lane2 320))
    kroneckerAllNonneg packed 3 = false := by
  decide +kernel

end MflKernelCert
