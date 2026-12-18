/-
  Pure-`Init` Lean 4.36.0 thin assembly certificate for Conjecture 3.9 Regime III
  Cell 7: `rho in [41/50, 9/10]` (`total leaves = 18404`, `max_file_leaves = 1000`, `max_chunk_leaves = 80`).
-/

import Lib.Conj39RegimeIIIBase
import Lib.Conj39RegimeIIICell7Aux
import Lib.Conj39RegimeIIICell7S1C1P0
import Lib.Conj39RegimeIIICell7S1C1P1
import Lib.Conj39RegimeIIICell7S1C1P2
import Lib.Conj39RegimeIIICell7S1C1P3
import Lib.Conj39RegimeIIICell7S1C1P4
import Lib.Conj39RegimeIIICell7S1C1P5
import Lib.Conj39RegimeIIICell7S1C2P0
import Lib.Conj39RegimeIIICell7S1C2P1
import Lib.Conj39RegimeIIICell7S1C2P2
import Lib.Conj39RegimeIIICell7S1C2P3
import Lib.Conj39RegimeIIICell7S1C2P4
import Lib.Conj39RegimeIIICell7S1C2P5
import Lib.Conj39RegimeIIICell7S1C2P6
import Lib.Conj39RegimeIIICell7S1C2P7
import Lib.Conj39RegimeIIICell7S1C3P0
import Lib.Conj39RegimeIIICell7S1C3P1
import Lib.Conj39RegimeIIICell7S1C3P2
import Lib.Conj39RegimeIIICell7S1C3P3
import Lib.Conj39RegimeIIICell7S1C3P4
import Lib.Conj39RegimeIIICell7S1C3P5
import Lib.Conj39RegimeIIICell7S1C3P6
import Lib.Conj39RegimeIIICell7S1C3P7
import Lib.Conj39RegimeIIICell7S1C3P8
import Lib.Conj39RegimeIIICell7S1C3P9
import Lib.Conj39RegimeIIICell7S1C3P10
import Lib.Conj39RegimeIIICell7S1C3P11
import Lib.Conj39RegimeIIICell7S1C3P12

open MflKernelCert
open MflConj39RegimeIII
open MflConj39RegimeIIICell7Aux

set_option Elab.async false

namespace MflConj39RegimeIIICell7

abbrev cellParams : CellParams := cell7Params
abbrev cp : CP := cp7
abbrev cp2d : CP2D := cp2d7

abbrev treeLam : SplitTree1D := MflConj39RegimeIIICell7Aux.treeLam

theorem cert_cell7_lam :
    verifySplitTree1D (predLamPos cellParams) 0 1 1 1 treeLam = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_lam

theorem cert_cell7_s5 :
    predS5 cellParams true = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s5

abbrev treeS2 : SplitTree1D := MflConj39RegimeIIICell7Aux.treeS2

theorem cert_cell7_s2 :
    verifySplitTree1D (predS2 cellParams) (-1) 1 1 1 treeS2 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s2

abbrev treeS4 : SplitTree1D := MflConj39RegimeIIICell7Aux.treeS4

theorem cert_cell7_s4 :
    verifySplitTree1DFast (predS4Fast cp) 41 50 9 10 treeS4 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s4

abbrev treeConj39 : SplitTree1D := MflConj39RegimeIIICell7Aux.treeConj39

theorem cert_cell7_conj39 :
    verifySplitTree1D (predConj39 cellParams) 0 1 1 1 treeConj39 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_conj39

abbrev treeS3Trap0 : SplitTree2DFast := MflConj39RegimeIIICell7Aux.treeS3Trap0

theorem cert_cell7_s3_trap0 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 0 cp.rLo cp.rHi) (predS3TrapV7 cp 0 cp.rLo cp.rHi) (-1) 1 (-7) 8 0 1 1 1 treeS3Trap0 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s3_trap0

abbrev treeS3Trap1 : SplitTree2DFast := MflConj39RegimeIIICell7Aux.treeS3Trap1

theorem cert_cell7_s3_trap1 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 1 cp.rLo cp.rHi) (predS3TrapV7 cp 1 cp.rLo cp.rHi) (-7) 8 (-3) 8 0 1 1 1 treeS3Trap1 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s3_trap1

abbrev treeS3Trap2 : SplitTree2DFast := MflConj39RegimeIIICell7Aux.treeS3Trap2

theorem cert_cell7_s3_trap2 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 2 cp.rLo cp.rHi) (predS3TrapV7 cp 2 cp.rLo cp.rHi) (-3) 8 3 8 0 1 1 1 treeS3Trap2 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s3_trap2

abbrev treeS3Trap3 : SplitTree2DFast := MflConj39RegimeIIICell7Aux.treeS3Trap3

theorem cert_cell7_s3_trap3 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 3 cp.rLo cp.rHi) (predS3TrapV7 cp 3 cp.rLo cp.rHi) 3 8 7 8 0 1 1 1 treeS3Trap3 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s3_trap3

abbrev treeS3Trap4 : SplitTree2DFast := MflConj39RegimeIIICell7Aux.treeS3Trap4

theorem cert_cell7_s3_trap4 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp 4 cp.rLo cp.rHi) (predS3TrapV7 cp 4 cp.rLo cp.rHi) 7 8 1 1 0 1 1 1 treeS3Trap4 = true :=
  MflConj39RegimeIIICell7Aux.cert_cell7_s3_trap4

private def treeS1Case1_top_s0 : SplitTree2DFast :=
  SplitTree2DFast.splitY 91 128 MflConj39RegimeIIICell7S1C1P4.treeS1Case1_p4 MflConj39RegimeIIICell7S1C1P5.treeS1Case1_p5

private theorem cert_cell7_s1case1_top_s0 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 39 64 13 16 treeS1Case1_top_s0 = true :=
  verifySplitTree2DFast_splitY (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 39 64 13 16 91 128 MflConj39RegimeIIICell7S1C1P4.treeS1Case1_p4 MflConj39RegimeIIICell7S1C1P5.treeS1Case1_p5 rfl MflConj39RegimeIIICell7S1C1P4.cert_cell7_s1case1_p4 MflConj39RegimeIIICell7S1C1P5.cert_cell7_s1case1_p5

private def treeS1Case1_top_s1 : SplitTree2DFast :=
  SplitTree2DFast.splitY 39 64 MflConj39RegimeIIICell7S1C1P3.treeS1Case1_p3 treeS1Case1_top_s0

private theorem cert_cell7_s1case1_top_s1 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 13 32 13 16 treeS1Case1_top_s1 = true :=
  verifySplitTree2DFast_splitY (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 3 4 1 1 13 32 13 16 39 64 MflConj39RegimeIIICell7S1C1P3.treeS1Case1_p3 treeS1Case1_top_s0 rfl MflConj39RegimeIIICell7S1C1P3.cert_cell7_s1case1_p3 cert_cell7_s1case1_top_s0

private def treeS1Case1_top_s2 : SplitTree2DFast :=
  SplitTree2DFast.splitX 3 4 MflConj39RegimeIIICell7S1C1P2.treeS1Case1_p2 treeS1Case1_top_s1

private theorem cert_cell7_s1case1_top_s2 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 13 32 13 16 treeS1Case1_top_s2 = true :=
  verifySplitTree2DFast_splitX (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 13 32 13 16 3 4 MflConj39RegimeIIICell7S1C1P2.treeS1Case1_p2 treeS1Case1_top_s1 rfl MflConj39RegimeIIICell7S1C1P2.cert_cell7_s1case1_p2 cert_cell7_s1case1_top_s1

private def treeS1Case1_top_s3 : SplitTree2DFast :=
  SplitTree2DFast.splitY 13 32 MflConj39RegimeIIICell7S1C1P1.treeS1Case1_p1 treeS1Case1_top_s2

private theorem cert_cell7_s1case1_top_s3 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 0 1 13 16 treeS1Case1_top_s3 = true :=
  verifySplitTree2DFast_splitY (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 1 2 1 1 0 1 13 16 13 32 MflConj39RegimeIIICell7S1C1P1.treeS1Case1_p1 treeS1Case1_top_s2 rfl MflConj39RegimeIIICell7S1C1P1.cert_cell7_s1case1_p1 cert_cell7_s1case1_top_s2

def treeS1Case1 : SplitTree2DFast :=
  SplitTree2DFast.splitX 1 2 MflConj39RegimeIIICell7S1C1P0.treeS1Case1_p0 treeS1Case1_top_s3

theorem cert_cell7_s1case1 :
    verifySplitTree2DFast (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 0 1 1 1 0 1 13 16 treeS1Case1 = true :=
  verifySplitTree2DFast_splitX (pred1Direct2D cp2d) (fun u v => pred1Fast3DV7 cp u v cp2d.d) 0 1 1 1 0 1 13 16 1 2 MflConj39RegimeIIICell7S1C1P0.treeS1Case1_p0 treeS1Case1_top_s3 rfl MflConj39RegimeIIICell7S1C1P0.cert_cell7_s1case1_p0 cert_cell7_s1case1_top_s3

private def treeS1Case2_top_s0 : SplitTree3DFast :=
  SplitTree3DFast.splitX 1 4 MflConj39RegimeIIICell7S1C2P1.treeS1Case2_p1 MflConj39RegimeIIICell7S1C2P2.treeS1Case2_p2

private theorem cert_cell7_s1case2_top_s0 :
    verifySplitTree3DFast (pred2Direct3D cp) (pred2Fast3DV7 cp) 0 1 1 2 13 32 13 16 1 20 9 100 treeS1Case2_top_s0 = true :=
  verifySplitTree3DFast_splitX (pred2Direct3D cp) (pred2Fast3DV7 cp) 0 1 1 2 13 32 13 16 1 20 9 100 1 4 MflConj39RegimeIIICell7S1C2P1.treeS1Case2_p1 MflConj39RegimeIIICell7S1C2P2.treeS1Case2_p2 rfl MflConj39RegimeIIICell7S1C2P1.cert_cell7_s1case2_p1 MflConj39RegimeIIICell7S1C2P2.cert_cell7_s1case2_p2

private def treeS1Case2_top_s1 : SplitTree3DFast :=
  SplitTree3DFast.splitY 13 32 MflConj39RegimeIIICell7S1C2P0.treeS1Case2_p0 treeS1Case2_top_s0

private theorem cert_cell7_s1case2_top_s1 :
    verifySplitTree3DFast (pred2Direct3D cp) (pred2Fast3DV7 cp) 0 1 1 2 0 1 13 16 1 20 9 100 treeS1Case2_top_s1 = true :=
  verifySplitTree3DFast_splitY (pred2Direct3D cp) (pred2Fast3DV7 cp) 0 1 1 2 0 1 13 16 1 20 9 100 13 32 MflConj39RegimeIIICell7S1C2P0.treeS1Case2_p0 treeS1Case2_top_s0 rfl MflConj39RegimeIIICell7S1C2P0.cert_cell7_s1case2_p0 cert_cell7_s1case2_top_s0

private def treeS1Case2_top_s2 : SplitTree3DFast :=
  SplitTree3DFast.splitY 91 128 MflConj39RegimeIIICell7S1C2P6.treeS1Case2_p6 MflConj39RegimeIIICell7S1C2P7.treeS1Case2_p7

private theorem cert_cell7_s1case2_top_s2 :
    verifySplitTree3DFast (pred2Direct3D cp) (pred2Fast3DV7 cp) 3 4 1 1 39 64 13 16 1 20 9 100 treeS1Case2_top_s2 = true :=
  verifySplitTree3DFast_splitY (pred2Direct3D cp) (pred2Fast3DV7 cp) 3 4 1 1 39 64 13 16 1 20 9 100 91 128 MflConj39RegimeIIICell7S1C2P6.treeS1Case2_p6 MflConj39RegimeIIICell7S1C2P7.treeS1Case2_p7 rfl MflConj39RegimeIIICell7S1C2P6.cert_cell7_s1case2_p6 MflConj39RegimeIIICell7S1C2P7.cert_cell7_s1case2_p7

private def treeS1Case2_top_s3 : SplitTree3DFast :=
  SplitTree3DFast.splitY 39 64 MflConj39RegimeIIICell7S1C2P5.treeS1Case2_p5 treeS1Case2_top_s2

private theorem cert_cell7_s1case2_top_s3 :
    verifySplitTree3DFast (pred2Direct3D cp) (pred2Fast3DV7 cp) 3 4 1 1 13 32 13 16 1 20 9 100 treeS1Case2_top_s3 = true :=
  verifySplitTree3DFast_splitY (pred2Direct3D cp) (pred2Fast3DV7 cp) 3 4 1 1 13 32 13 16 1 20 9 100 39 64 MflConj39RegimeIIICell7S1C2P5.treeS1Case2_p5 treeS1Case2_top_s2 rfl MflConj39RegimeIIICell7S1C2P5.cert_cell7_s1case2_p5 cert_cell7_s1case2_top_s2

private def treeS1Case2_top_s4 : SplitTree3DFast :=
  SplitTree3DFast.splitX 3 4 MflConj39RegimeIIICell7S1C2P4.treeS1Case2_p4 treeS1Case2_top_s3

private theorem cert_cell7_s1case2_top_s4 :
    verifySplitTree3DFast (pred2Direct3D cp) (pred2Fast3DV7 cp) 1 2 1 1 13 32 13 16 1 20 9 100 treeS1Case2_top_s4 = true :=
  verifySplitTree3DFast_splitX (pred2Direct3D cp) (pred2Fast3DV7 cp) 1 2 1 1 13 32 13 16 1 20 9 100 3 4 MflConj39RegimeIIICell7S1C2P4.treeS1Case2_p4 treeS1Case2_top_s3 rfl MflConj39RegimeIIICell7S1C2P4.cert_cell7_s1case2_p4 cert_cell7_s1case2_top_s3

private def treeS1Case2_top_s5 : SplitTree3DFast :=
  SplitTree3DFast.splitY 13 32 MflConj39RegimeIIICell7S1C2P3.treeS1Case2_p3 treeS1Case2_top_s4

private theorem cert_cell7_s1case2_top_s5 :
    verifySplitTree3DFast (pred2Direct3D cp) (pred2Fast3DV7 cp) 1 2 1 1 0 1 13 16 1 20 9 100 treeS1Case2_top_s5 = true :=
  verifySplitTree3DFast_splitY (pred2Direct3D cp) (pred2Fast3DV7 cp) 1 2 1 1 0 1 13 16 1 20 9 100 13 32 MflConj39RegimeIIICell7S1C2P3.treeS1Case2_p3 treeS1Case2_top_s4 rfl MflConj39RegimeIIICell7S1C2P3.cert_cell7_s1case2_p3 cert_cell7_s1case2_top_s4

def treeS1Case2 : SplitTree3DFast :=
  SplitTree3DFast.splitX 1 2 treeS1Case2_top_s1 treeS1Case2_top_s5

theorem cert_cell7_s1case2 :
    verifySplitTree3DFast (pred2Direct3D cp) (pred2Fast3DV7 cp) 0 1 1 1 0 1 13 16 1 20 9 100 treeS1Case2 = true :=
  verifySplitTree3DFast_splitX (pred2Direct3D cp) (pred2Fast3DV7 cp) 0 1 1 1 0 1 13 16 1 20 9 100 1 2 treeS1Case2_top_s1 treeS1Case2_top_s5 rfl cert_cell7_s1case2_top_s1 cert_cell7_s1case2_top_s5

private def treeS1Case3_top_s0 : SplitTree3DFast :=
  SplitTree3DFast.splitY 57 256 MflConj39RegimeIIICell7S1C3P2.treeS1Case3_p2 MflConj39RegimeIIICell7S1C3P3.treeS1Case3_p3

private theorem cert_cell7_s1case3_top_s0 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 19 128 19 64 19 128 19 64 1 20 9 100 treeS1Case3_top_s0 = true :=
  verifySplitTree3DFast_splitY (pred3Direct3D cp) (pred3Fast3D cp) 19 128 19 64 19 128 19 64 1 20 9 100 57 256 MflConj39RegimeIIICell7S1C3P2.treeS1Case3_p2 MflConj39RegimeIIICell7S1C3P3.treeS1Case3_p3 rfl MflConj39RegimeIIICell7S1C3P2.cert_cell7_s1case3_p2 MflConj39RegimeIIICell7S1C3P3.cert_cell7_s1case3_p3

private def treeS1Case3_top_s1 : SplitTree3DFast :=
  SplitTree3DFast.splitX 19 128 MflConj39RegimeIIICell7S1C3P1.treeS1Case3_p1 treeS1Case3_top_s0

private theorem cert_cell7_s1case3_top_s1 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 64 19 128 19 64 1 20 9 100 treeS1Case3_top_s1 = true :=
  verifySplitTree3DFast_splitX (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 64 19 128 19 64 1 20 9 100 19 128 MflConj39RegimeIIICell7S1C3P1.treeS1Case3_p1 treeS1Case3_top_s0 rfl MflConj39RegimeIIICell7S1C3P1.cert_cell7_s1case3_p1 cert_cell7_s1case3_top_s0

private def treeS1Case3_top_s2 : SplitTree3DFast :=
  SplitTree3DFast.splitY 19 128 MflConj39RegimeIIICell7S1C3P0.treeS1Case3_p0 treeS1Case3_top_s1

private theorem cert_cell7_s1case3_top_s2 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 64 0 1 19 64 1 20 9 100 treeS1Case3_top_s2 = true :=
  verifySplitTree3DFast_splitY (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 64 0 1 19 64 1 20 9 100 19 128 MflConj39RegimeIIICell7S1C3P0.treeS1Case3_p0 treeS1Case3_top_s1 rfl MflConj39RegimeIIICell7S1C3P0.cert_cell7_s1case3_p0 cert_cell7_s1case3_top_s1

private def treeS1Case3_top_s3 : SplitTree3DFast :=
  SplitTree3DFast.splitX 57 128 MflConj39RegimeIIICell7S1C3P5.treeS1Case3_p5 MflConj39RegimeIIICell7S1C3P6.treeS1Case3_p6

private theorem cert_cell7_s1case3_top_s3 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 19 128 19 64 1 20 9 100 treeS1Case3_top_s3 = true :=
  verifySplitTree3DFast_splitX (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 19 128 19 64 1 20 9 100 57 128 MflConj39RegimeIIICell7S1C3P5.treeS1Case3_p5 MflConj39RegimeIIICell7S1C3P6.treeS1Case3_p6 rfl MflConj39RegimeIIICell7S1C3P5.cert_cell7_s1case3_p5 MflConj39RegimeIIICell7S1C3P6.cert_cell7_s1case3_p6

private def treeS1Case3_top_s4 : SplitTree3DFast :=
  SplitTree3DFast.splitY 19 128 MflConj39RegimeIIICell7S1C3P4.treeS1Case3_p4 treeS1Case3_top_s3

private theorem cert_cell7_s1case3_top_s4 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 0 1 19 64 1 20 9 100 treeS1Case3_top_s4 = true :=
  verifySplitTree3DFast_splitY (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 0 1 19 64 1 20 9 100 19 128 MflConj39RegimeIIICell7S1C3P4.treeS1Case3_p4 treeS1Case3_top_s3 rfl MflConj39RegimeIIICell7S1C3P4.cert_cell7_s1case3_p4 cert_cell7_s1case3_top_s3

private def treeS1Case3_top_s5 : SplitTree3DFast :=
  SplitTree3DFast.splitX 19 64 treeS1Case3_top_s2 treeS1Case3_top_s4

private theorem cert_cell7_s1case3_top_s5 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 32 0 1 19 64 1 20 9 100 treeS1Case3_top_s5 = true :=
  verifySplitTree3DFast_splitX (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 32 0 1 19 64 1 20 9 100 19 64 treeS1Case3_top_s2 treeS1Case3_top_s4 rfl cert_cell7_s1case3_top_s2 cert_cell7_s1case3_top_s4

private def treeS1Case3_top_s6 : SplitTree3DFast :=
  SplitTree3DFast.splitY 57 128 MflConj39RegimeIIICell7S1C3P7.treeS1Case3_p7 MflConj39RegimeIIICell7S1C3P8.treeS1Case3_p8

private theorem cert_cell7_s1case3_top_s6 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 64 19 64 19 32 1 20 9 100 treeS1Case3_top_s6 = true :=
  verifySplitTree3DFast_splitY (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 64 19 64 19 32 1 20 9 100 57 128 MflConj39RegimeIIICell7S1C3P7.treeS1Case3_p7 MflConj39RegimeIIICell7S1C3P8.treeS1Case3_p8 rfl MflConj39RegimeIIICell7S1C3P7.cert_cell7_s1case3_p7 MflConj39RegimeIIICell7S1C3P8.cert_cell7_s1case3_p8

private def treeS1Case3_top_s7 : SplitTree3DFast :=
  SplitTree3DFast.splitX 57 128 MflConj39RegimeIIICell7S1C3P9.treeS1Case3_p9 MflConj39RegimeIIICell7S1C3P10.treeS1Case3_p10

private theorem cert_cell7_s1case3_top_s7 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 19 64 57 128 1 20 9 100 treeS1Case3_top_s7 = true :=
  verifySplitTree3DFast_splitX (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 19 64 57 128 1 20 9 100 57 128 MflConj39RegimeIIICell7S1C3P9.treeS1Case3_p9 MflConj39RegimeIIICell7S1C3P10.treeS1Case3_p10 rfl MflConj39RegimeIIICell7S1C3P9.cert_cell7_s1case3_p9 MflConj39RegimeIIICell7S1C3P10.cert_cell7_s1case3_p10

private def treeS1Case3_top_s8 : SplitTree3DFast :=
  SplitTree3DFast.splitX 57 128 MflConj39RegimeIIICell7S1C3P11.treeS1Case3_p11 MflConj39RegimeIIICell7S1C3P12.treeS1Case3_p12

private theorem cert_cell7_s1case3_top_s8 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 57 128 19 32 1 20 9 100 treeS1Case3_top_s8 = true :=
  verifySplitTree3DFast_splitX (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 57 128 19 32 1 20 9 100 57 128 MflConj39RegimeIIICell7S1C3P11.treeS1Case3_p11 MflConj39RegimeIIICell7S1C3P12.treeS1Case3_p12 rfl MflConj39RegimeIIICell7S1C3P11.cert_cell7_s1case3_p11 MflConj39RegimeIIICell7S1C3P12.cert_cell7_s1case3_p12

private def treeS1Case3_top_s9 : SplitTree3DFast :=
  SplitTree3DFast.splitY 57 128 treeS1Case3_top_s7 treeS1Case3_top_s8

private theorem cert_cell7_s1case3_top_s9 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 19 64 19 32 1 20 9 100 treeS1Case3_top_s9 = true :=
  verifySplitTree3DFast_splitY (pred3Direct3D cp) (pred3Fast3D cp) 19 64 19 32 19 64 19 32 1 20 9 100 57 128 treeS1Case3_top_s7 treeS1Case3_top_s8 rfl cert_cell7_s1case3_top_s7 cert_cell7_s1case3_top_s8

private def treeS1Case3_top_s10 : SplitTree3DFast :=
  SplitTree3DFast.splitX 19 64 treeS1Case3_top_s6 treeS1Case3_top_s9

private theorem cert_cell7_s1case3_top_s10 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 32 19 64 19 32 1 20 9 100 treeS1Case3_top_s10 = true :=
  verifySplitTree3DFast_splitX (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 32 19 64 19 32 1 20 9 100 19 64 treeS1Case3_top_s6 treeS1Case3_top_s9 rfl cert_cell7_s1case3_top_s6 cert_cell7_s1case3_top_s9

def treeS1Case3 : SplitTree3DFast :=
  SplitTree3DFast.splitY 19 64 treeS1Case3_top_s5 treeS1Case3_top_s10

theorem cert_cell7_s1case3 :
    verifySplitTree3DFast (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 32 0 1 19 32 1 20 9 100 treeS1Case3 = true :=
  verifySplitTree3DFast_splitY (pred3Direct3D cp) (pred3Fast3D cp) 0 1 19 32 0 1 19 32 1 20 9 100 19 64 treeS1Case3_top_s5 treeS1Case3_top_s10 rfl cert_cell7_s1case3_top_s5 cert_cell7_s1case3_top_s10

end MflConj39RegimeIIICell7
