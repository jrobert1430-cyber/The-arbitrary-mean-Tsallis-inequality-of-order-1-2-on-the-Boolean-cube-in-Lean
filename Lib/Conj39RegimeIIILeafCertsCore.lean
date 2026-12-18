/-
  Core subtree-splitting helpers for kernel leaf-predicate verification (`treeLeafCheck2D` / `treeLeafCheck3D`)
  in Conjecture 3.9 Regime III.
-/

import Lib.Conj39RegimeIIIBridge

namespace MflConj39RegimeIIILeafCertsCore

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIFastHelpers

structure BoxTree2D where
  x0n : Int
  x0d : Nat
  x1n : Int
  x1d : Nat
  y0n : Int
  y0d : Nat
  y1n : Int
  y1d : Nat
  t : SplitTree2DFast

def BoxTree2D.check (pred : Ball48 → Ball48 → Bool) (bt : BoxTree2D) : Bool :=
  treeLeafCheck2D pred bt.x0n bt.x0d bt.x1n bt.x1d bt.y0n bt.y0d bt.y1n bt.y1d bt.t

def BoxTree2D.go (b : Bool) (bt : BoxTree2D) : BoxTree2D :=
  match bt.t with
  | SplitTree2DFast.splitX mn md l r =>
      if Nat.beq md 0 then bt
      else if !b then ⟨bt.x0n, bt.x0d, mn, md, bt.y0n, bt.y0d, bt.y1n, bt.y1d, l⟩
      else ⟨mn, md, bt.x1n, bt.x1d, bt.y0n, bt.y0d, bt.y1n, bt.y1d, r⟩
  | SplitTree2DFast.splitY mn md l r =>
      if Nat.beq md 0 then bt
      else if !b then ⟨bt.x0n, bt.x0d, bt.x1n, bt.x1d, bt.y0n, bt.y0d, mn, md, l⟩
      else ⟨bt.x0n, bt.x0d, bt.x1n, bt.x1d, mn, md, bt.y1n, bt.y1d, r⟩
  | SplitTree2DFast.leaf _ => bt

def BoxTree2D.goRev : List Bool → BoxTree2D → BoxTree2D
  | [], bt => bt
  | b :: bs, bt => (bt.goRev bs).go b

theorem BoxTree2D.check_of_lr (pred : Ball48 → Ball48 → Bool) (bt : BoxTree2D)
    (hl : (bt.go false).check pred = true)
    (hr : (bt.go true).check pred = true) :
    bt.check pred = true := by
  rcases bt with ⟨x0n, x0d, x1n, x1d, y0n, y0d, y1n, y1d, t⟩
  cases t with
  | leaf direct => exact hl
  | splitX mn md l r =>
    dsimp [BoxTree2D.go, BoxTree2D.check, treeLeafCheck2D] at hl hr ⊢
    cases hmd : md.beq 0
    · simp [hmd] at hl hr ⊢; exact ⟨hl, hr⟩
    · simp [treeLeafCheck2D, hmd] at hl
  | splitY mn md l r =>
    dsimp [BoxTree2D.go, BoxTree2D.check, treeLeafCheck2D] at hl hr ⊢
    cases hmd : md.beq 0
    · simp [hmd] at hl hr ⊢; exact ⟨hl, hr⟩
    · simp [treeLeafCheck2D, hmd] at hl

structure BoxTree3D where
  x0n : Int
  x0d : Nat
  x1n : Int
  x1d : Nat
  y0n : Int
  y0d : Nat
  y1n : Int
  y1d : Nat
  z0n : Int
  z0d : Nat
  z1n : Int
  z1d : Nat
  t : SplitTree3DFast

def BoxTree3D.check (pred : Ball48 → Ball48 → Ball48 → Bool) (bt : BoxTree3D) : Bool :=
  treeLeafCheck3D pred bt.x0n bt.x0d bt.x1n bt.x1d bt.y0n bt.y0d bt.y1n bt.y1d bt.z0n bt.z0d bt.z1n bt.z1d bt.t

def BoxTree3D.go (b : Bool) (bt : BoxTree3D) : BoxTree3D :=
  match bt.t with
  | SplitTree3DFast.splitX mn md l r =>
      if Nat.beq md 0 then bt
      else if !b then ⟨bt.x0n, bt.x0d, mn, md, bt.y0n, bt.y0d, bt.y1n, bt.y1d, bt.z0n, bt.z0d, bt.z1n, bt.z1d, l⟩
      else ⟨mn, md, bt.x1n, bt.x1d, bt.y0n, bt.y0d, bt.y1n, bt.y1d, bt.z0n, bt.z0d, bt.z1n, bt.z1d, r⟩
  | SplitTree3DFast.splitY mn md l r =>
      if Nat.beq md 0 then bt
      else if !b then ⟨bt.x0n, bt.x0d, bt.x1n, bt.x1d, bt.y0n, bt.y0d, mn, md, bt.z0n, bt.z0d, bt.z1n, bt.z1d, l⟩
      else ⟨bt.x0n, bt.x0d, bt.x1n, bt.x1d, mn, md, bt.y1n, bt.y1d, bt.z0n, bt.z0d, bt.z1n, bt.z1d, r⟩
  | SplitTree3DFast.splitZ mn md l r =>
      if Nat.beq md 0 then bt
      else if !b then ⟨bt.x0n, bt.x0d, bt.x1n, bt.x1d, bt.y0n, bt.y0d, bt.y1n, bt.y1d, bt.z0n, bt.z0d, mn, md, l⟩
      else ⟨bt.x0n, bt.x0d, bt.x1n, bt.x1d, bt.y0n, bt.y0d, bt.y1n, bt.y1d, mn, md, bt.z1n, bt.z1d, r⟩
  | SplitTree3DFast.leaf _ => bt

def BoxTree3D.goRev : List Bool → BoxTree3D → BoxTree3D
  | [], bt => bt
  | b :: bs, bt => (bt.goRev bs).go b

theorem BoxTree3D.check_of_lr (pred : Ball48 → Ball48 → Ball48 → Bool) (bt : BoxTree3D)
    (hl : (bt.go false).check pred = true)
    (hr : (bt.go true).check pred = true) :
    bt.check pred = true := by
  rcases bt with ⟨x0n, x0d, x1n, x1d, y0n, y0d, y1n, y1d, z0n, z0d, z1n, z1d, t⟩
  cases t with
  | leaf direct => exact hl
  | splitX mn md l r =>
    dsimp [BoxTree3D.go, BoxTree3D.check, treeLeafCheck3D] at hl hr ⊢
    cases hmd : md.beq 0
    · simp [hmd] at hl hr ⊢; exact ⟨hl, hr⟩
    · simp [treeLeafCheck3D, hmd] at hl
  | splitY mn md l r =>
    dsimp [BoxTree3D.go, BoxTree3D.check, treeLeafCheck3D] at hl hr ⊢
    cases hmd : md.beq 0
    · simp [hmd] at hl hr ⊢; exact ⟨hl, hr⟩
    · simp [treeLeafCheck3D, hmd] at hl
  | splitZ mn md l r =>
    dsimp [BoxTree3D.go, BoxTree3D.check, treeLeafCheck3D] at hl hr ⊢
    cases hmd : md.beq 0
    · simp [hmd] at hl hr ⊢; exact ⟨hl, hr⟩
    · simp [treeLeafCheck3D, hmd] at hl

end MflConj39RegimeIIILeafCertsCore
