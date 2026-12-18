/-
  Pure-`Init` Lean 4.36.0 thin assembly certificate for Conjecture 3.9 Regime III
  Cell 3: `rho in [69/100, 71/100]` (`total leaves = 12854`, `max_file_leaves = 1000`, `max_chunk_leaves = 80`).
-/

import Lib.Conj39RegimeIIIBase
import Lib.Conj39RegimeIIICell3Aux
import Lib.Conj39RegimeIIICell3S3B
import Lib.Conj39RegimeIIICell3S1C1P0
import Lib.Conj39RegimeIIICell3S1C1P1
import Lib.Conj39RegimeIIICell3S1C1P2
import Lib.Conj39RegimeIIICell3S1C1P3
import Lib.Conj39RegimeIIICell3S1C1P4
import Lib.Conj39RegimeIIICell3S1C1P5
import Lib.Conj39RegimeIIICell3S1C2P0
import Lib.Conj39RegimeIIICell3S1C2P1
import Lib.Conj39RegimeIIICell3S1C2P2
import Lib.Conj39RegimeIIICell3S1C2P3
import Lib.Conj39RegimeIIICell3S1C2P4
import Lib.Conj39RegimeIIICell3S1C2P5
import Lib.Conj39RegimeIIICell3S1C3P0
import Lib.Conj39RegimeIIICell3S1C3P1
import Lib.Conj39RegimeIIICell3S1C3P2
import Lib.Conj39RegimeIIICell3S1C3P3
import Lib.Conj39RegimeIIICell3S1C3P4
import Lib.Conj39RegimeIIICell3S1C3P5

open MflKernelCert
open MflConj39RegimeIII
open MflConj39RegimeIIICell3Aux

set_option Elab.async false

namespace MflConj39RegimeIIICell3

abbrev cellParams : CellParams := cell3Params
abbrev cp : CP := cp3
abbrev cp2d : CP2D := cp2d3

abbrev treeLam : SplitTree1D := MflConj39RegimeIIICell3Aux.treeLam

theorem cert_cell3_lam :
    verifySplitTree1D (predLamPos cellParams) 0 1 1 1 treeLam = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_lam

theorem cert_cell3_s5 :
    predS5 cellParams true = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_s5

abbrev treeS2 : SplitTree1D := MflConj39RegimeIIICell3Aux.treeS2

theorem cert_cell3_s2 :
    verifySplitTree1D (predS2 cellParams) (-1) 1 1 1 treeS2 = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_s2

abbrev treeS4 : SplitTree1D := MflConj39RegimeIIICell3Aux.treeS4

theorem cert_cell3_s4 :
    verifySplitTree1DFast (predS4Fast cp) 69 100 71 100 treeS4 = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_s4

abbrev treeConj39 : SplitTree1D := MflConj39RegimeIIICell3Aux.treeConj39

theorem cert_cell3_conj39 :
    verifySplitTree1D (predConj39 cellParams) 0 1 1 1 treeConj39 = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_conj39

abbrev treeS3Trap0 : SplitTree2DFast := MflConj39RegimeIIICell3Aux.treeS3Trap0

theorem cert_cell3_s3_trap0 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 0 cp.rLo cp.rHi) (predS3TrapV7 cp 0 cp.rLo cp.rHi) (-1) 1 (-7) 8 0 1 1 1 treeS3Trap0 = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_s3_trap0

abbrev treeS3Trap1 : SplitTree2DFast := MflConj39RegimeIIICell3Aux.treeS3Trap1

theorem cert_cell3_s3_trap1 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 1 cp.rLo cp.rHi) (predS3TrapV7 cp 1 cp.rLo cp.rHi) (-7) 8 (-3) 8 0 1 1 1 treeS3Trap1 = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_s3_trap1

abbrev treeS3Trap2 : SplitTree2DFast := MflConj39RegimeIIICell3Aux.treeS3Trap2

theorem cert_cell3_s3_trap2 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 2 cp.rLo cp.rHi) (predS3TrapV7 cp 2 cp.rLo cp.rHi) (-3) 8 3 8 0 1 1 1 treeS3Trap2 = true :=
  MflConj39RegimeIIICell3Aux.cert_cell3_s3_trap2

abbrev treeS3Trap3 : SplitTree2DFast := MflConj39RegimeIIICell3S3B.treeS3Trap3

theorem cert_cell3_s3_trap3 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 3 cp.rLo cp.rHi) (predS3TrapV7 cp 3 cp.rLo cp.rHi) 3 8 7 8 0 1 1 1 treeS3Trap3 = true :=
  MflConj39RegimeIIICell3S3B.cert_cell3_s3_trap3

abbrev treeS3Trap4 : SplitTree2DFast := MflConj39RegimeIIICell3S3B.treeS3Trap4

theorem cert_cell3_s3_trap4 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 4 cp.rLo cp.rHi) (predS3TrapV7 cp 4 cp.rLo cp.rHi) 7 8 1 1 0 1 1 1 treeS3Trap4 = true :=
  MflConj39RegimeIIICell3S3B.cert_cell3_s3_trap4

private def treeS1Case1_top_s0 : SplitTree2DFast :=
  SplitTree2DFast.splitX 7 8 MflConj39RegimeIIICell3S1C1P4.treeS1Case1_p4 MflConj39RegimeIIICell3S1C1P5.treeS1Case1_p5

private theorem cert_cell3_s1case1_top_s0 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 39 64 13 16 treeS1Case1_top_s0 = true :=
  verifySplitTree2DFast_splitX (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 39 64 13 16 7 8 MflConj39RegimeIIICell3S1C1P4.treeS1Case1_p4 MflConj39RegimeIIICell3S1C1P5.treeS1Case1_p5 rfl MflConj39RegimeIIICell3S1C1P4.cert_cell3_s1case1_p4 MflConj39RegimeIIICell3S1C1P5.cert_cell3_s1case1_p5

private def treeS1Case1_top_s1 : SplitTree2DFast :=
  SplitTree2DFast.splitY 39 64 MflConj39RegimeIIICell3S1C1P3.treeS1Case1_p3 treeS1Case1_top_s0

private theorem cert_cell3_s1case1_top_s1 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 13 32 13 16 treeS1Case1_top_s1 = true :=
  verifySplitTree2DFast_splitY (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 13 32 13 16 39 64 MflConj39RegimeIIICell3S1C1P3.treeS1Case1_p3 treeS1Case1_top_s0 rfl MflConj39RegimeIIICell3S1C1P3.cert_cell3_s1case1_p3 cert_cell3_s1case1_top_s0

private def treeS1Case1_top_s2 : SplitTree2DFast :=
  SplitTree2DFast.splitX 3 4 MflConj39RegimeIIICell3S1C1P2.treeS1Case1_p2 treeS1Case1_top_s1

private theorem cert_cell3_s1case1_top_s2 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 13 32 13 16 treeS1Case1_top_s2 = true :=
  verifySplitTree2DFast_splitX (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 13 32 13 16 3 4 MflConj39RegimeIIICell3S1C1P2.treeS1Case1_p2 treeS1Case1_top_s1 rfl MflConj39RegimeIIICell3S1C1P2.cert_cell3_s1case1_p2 cert_cell3_s1case1_top_s1

private def treeS1Case1_top_s3 : SplitTree2DFast :=
  SplitTree2DFast.splitY 13 32 MflConj39RegimeIIICell3S1C1P1.treeS1Case1_p1 treeS1Case1_top_s2

private theorem cert_cell3_s1case1_top_s3 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 0 1 13 16 treeS1Case1_top_s3 = true :=
  verifySplitTree2DFast_splitY (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 0 1 13 16 13 32 MflConj39RegimeIIICell3S1C1P1.treeS1Case1_p1 treeS1Case1_top_s2 rfl MflConj39RegimeIIICell3S1C1P1.cert_cell3_s1case1_p1 cert_cell3_s1case1_top_s2

def treeS1Case1 : SplitTree2DFast :=
  SplitTree2DFast.splitX 1 2 MflConj39RegimeIIICell3S1C1P0.treeS1Case1_p0 treeS1Case1_top_s3

theorem cert_cell3_s1case1 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 0 1 1 1 0 1 13 16 treeS1Case1 = true :=
  verifySplitTree2DFast_splitX (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 0 1 1 1 0 1 13 16 1 2 MflConj39RegimeIIICell3S1C1P0.treeS1Case1_p0 treeS1Case1_top_s3 rfl MflConj39RegimeIIICell3S1C1P0.cert_cell3_s1case1_p0 cert_cell3_s1case1_top_s3

private def treeS1Case2_top_s0 : SplitTree2DFast :=
  SplitTree2DFast.splitY 91 128 MflConj39RegimeIIICell3S1C2P4.treeS1Case2_p4 MflConj39RegimeIIICell3S1C2P5.treeS1Case2_p5

private theorem cert_cell3_s1case2_top_s0 :
    verifySplitTree2DFast (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 3 4 1 1 39 64 13 16 treeS1Case2_top_s0 = true :=
  verifySplitTree2DFast_splitY (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 3 4 1 1 39 64 13 16 91 128 MflConj39RegimeIIICell3S1C2P4.treeS1Case2_p4 MflConj39RegimeIIICell3S1C2P5.treeS1Case2_p5 rfl MflConj39RegimeIIICell3S1C2P4.cert_cell3_s1case2_p4 MflConj39RegimeIIICell3S1C2P5.cert_cell3_s1case2_p5

private def treeS1Case2_top_s1 : SplitTree2DFast :=
  SplitTree2DFast.splitY 39 64 MflConj39RegimeIIICell3S1C2P3.treeS1Case2_p3 treeS1Case2_top_s0

private theorem cert_cell3_s1case2_top_s1 :
    verifySplitTree2DFast (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 3 4 1 1 13 32 13 16 treeS1Case2_top_s1 = true :=
  verifySplitTree2DFast_splitY (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 3 4 1 1 13 32 13 16 39 64 MflConj39RegimeIIICell3S1C2P3.treeS1Case2_p3 treeS1Case2_top_s0 rfl MflConj39RegimeIIICell3S1C2P3.cert_cell3_s1case2_p3 cert_cell3_s1case2_top_s0

private def treeS1Case2_top_s2 : SplitTree2DFast :=
  SplitTree2DFast.splitX 3 4 MflConj39RegimeIIICell3S1C2P2.treeS1Case2_p2 treeS1Case2_top_s1

private theorem cert_cell3_s1case2_top_s2 :
    verifySplitTree2DFast (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 1 2 1 1 13 32 13 16 treeS1Case2_top_s2 = true :=
  verifySplitTree2DFast_splitX (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 1 2 1 1 13 32 13 16 3 4 MflConj39RegimeIIICell3S1C2P2.treeS1Case2_p2 treeS1Case2_top_s1 rfl MflConj39RegimeIIICell3S1C2P2.cert_cell3_s1case2_p2 cert_cell3_s1case2_top_s1

private def treeS1Case2_top_s3 : SplitTree2DFast :=
  SplitTree2DFast.splitY 13 32 MflConj39RegimeIIICell3S1C2P1.treeS1Case2_p1 treeS1Case2_top_s2

private theorem cert_cell3_s1case2_top_s3 :
    verifySplitTree2DFast (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 1 2 1 1 0 1 13 16 treeS1Case2_top_s3 = true :=
  verifySplitTree2DFast_splitY (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 1 2 1 1 0 1 13 16 13 32 MflConj39RegimeIIICell3S1C2P1.treeS1Case2_p1 treeS1Case2_top_s2 rfl MflConj39RegimeIIICell3S1C2P1.cert_cell3_s1case2_p1 cert_cell3_s1case2_top_s2

def treeS1Case2 : SplitTree2DFast :=
  SplitTree2DFast.splitX 1 2 MflConj39RegimeIIICell3S1C2P0.treeS1Case2_p0 treeS1Case2_top_s3

theorem cert_cell3_s1case2 :
    verifySplitTree2DFast (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 0 1 1 1 0 1 13 16 treeS1Case2 = true :=
  verifySplitTree2DFast_splitX (pred2Direct2D cp2d) (fun u v => pred2Fast3DV7 cp u v cp2d.d) 0 1 1 1 0 1 13 16 1 2 MflConj39RegimeIIICell3S1C2P0.treeS1Case2_p0 treeS1Case2_top_s3 rfl MflConj39RegimeIIICell3S1C2P0.cert_cell3_s1case2_p0 cert_cell3_s1case2_top_s3

private def treeS1Case3_top_s0 : SplitTree2DFast :=
  SplitTree2DFast.splitX 19 64 MflConj39RegimeIIICell3S1C3P0.treeS1Case3_p0 MflConj39RegimeIIICell3S1C3P1.treeS1Case3_p1

private theorem cert_cell3_s1case3_top_s0 :
    verifySplitTree2DFast (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 0 1 19 32 0 1 19 64 treeS1Case3_top_s0 = true :=
  verifySplitTree2DFast_splitX (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 0 1 19 32 0 1 19 64 19 64 MflConj39RegimeIIICell3S1C3P0.treeS1Case3_p0 MflConj39RegimeIIICell3S1C3P1.treeS1Case3_p1 rfl MflConj39RegimeIIICell3S1C3P0.cert_cell3_s1case3_p0 MflConj39RegimeIIICell3S1C3P1.cert_cell3_s1case3_p1

private def treeS1Case3_top_s1 : SplitTree2DFast :=
  SplitTree2DFast.splitX 57 128 MflConj39RegimeIIICell3S1C3P4.treeS1Case3_p4 MflConj39RegimeIIICell3S1C3P5.treeS1Case3_p5

private theorem cert_cell3_s1case3_top_s1 :
    verifySplitTree2DFast (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 19 64 19 32 57 128 19 32 treeS1Case3_top_s1 = true :=
  verifySplitTree2DFast_splitX (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 19 64 19 32 57 128 19 32 57 128 MflConj39RegimeIIICell3S1C3P4.treeS1Case3_p4 MflConj39RegimeIIICell3S1C3P5.treeS1Case3_p5 rfl MflConj39RegimeIIICell3S1C3P4.cert_cell3_s1case3_p4 MflConj39RegimeIIICell3S1C3P5.cert_cell3_s1case3_p5

private def treeS1Case3_top_s2 : SplitTree2DFast :=
  SplitTree2DFast.splitY 57 128 MflConj39RegimeIIICell3S1C3P3.treeS1Case3_p3 treeS1Case3_top_s1

private theorem cert_cell3_s1case3_top_s2 :
    verifySplitTree2DFast (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 19 64 19 32 19 64 19 32 treeS1Case3_top_s2 = true :=
  verifySplitTree2DFast_splitY (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 19 64 19 32 19 64 19 32 57 128 MflConj39RegimeIIICell3S1C3P3.treeS1Case3_p3 treeS1Case3_top_s1 rfl MflConj39RegimeIIICell3S1C3P3.cert_cell3_s1case3_p3 cert_cell3_s1case3_top_s1

private def treeS1Case3_top_s3 : SplitTree2DFast :=
  SplitTree2DFast.splitX 19 64 MflConj39RegimeIIICell3S1C3P2.treeS1Case3_p2 treeS1Case3_top_s2

private theorem cert_cell3_s1case3_top_s3 :
    verifySplitTree2DFast (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 0 1 19 32 19 64 19 32 treeS1Case3_top_s3 = true :=
  verifySplitTree2DFast_splitX (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 0 1 19 32 19 64 19 32 19 64 MflConj39RegimeIIICell3S1C3P2.treeS1Case3_p2 treeS1Case3_top_s2 rfl MflConj39RegimeIIICell3S1C3P2.cert_cell3_s1case3_p2 cert_cell3_s1case3_top_s2

def treeS1Case3 : SplitTree2DFast :=
  SplitTree2DFast.splitY 19 64 treeS1Case3_top_s0 treeS1Case3_top_s3

theorem cert_cell3_s1case3 :
    verifySplitTree2DFast (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 0 1 19 32 0 1 19 32 treeS1Case3 = true :=
  verifySplitTree2DFast_splitY (pred3Direct2D cp2d) (fun u v => pred3Fast3D cp u v cp2d.d) 0 1 19 32 0 1 19 32 19 64 treeS1Case3_top_s0 treeS1Case3_top_s3 rfl cert_cell3_s1case3_top_s0 cert_cell3_s1case3_top_s3

end MflConj39RegimeIIICell3
