import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell1

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell1

theorem cert_cell1_bridgeOk : cellBridgeOk MflConj39RegimeIIICell1.cellParams (bOfInterval 4 25 33 200) true 67 100 17 25 4 25 33 200 = true := by decide +kernel

private def c1_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell1.treeS3Trap0⟩
private def c1_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell1.cp 0 MflConj39RegimeIIICell1.cp.rLo MflConj39RegimeIIICell1.cp.rHi
private theorem c1_s3_0_c0 : (c1_s3_0_bt.goRev []).check c1_s3_0_pred = true := by decide +kernel
theorem cert_cell1_s3_trap0_leaf : c1_s3_0_bt.check c1_s3_0_pred = true := c1_s3_0_c0

private def c1_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell1.treeS3Trap1⟩
private def c1_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell1.cp 1 MflConj39RegimeIIICell1.cp.rLo MflConj39RegimeIIICell1.cp.rHi
private theorem c1_s3_1_c0 : (c1_s3_1_bt.goRev [false]).check c1_s3_1_pred = true := by decide +kernel
private theorem c1_s3_1_c1 : (c1_s3_1_bt.goRev [false, true]).check c1_s3_1_pred = true := by decide +kernel
private theorem c1_s3_1_c2 : (c1_s3_1_bt.goRev [true, true]).check c1_s3_1_pred = true := by decide +kernel
private theorem c1_s3_1_s3 : (c1_s3_1_bt.goRev [true]).check c1_s3_1_pred = true := BoxTree2D.check_of_lr c1_s3_1_pred (c1_s3_1_bt.goRev [true]) c1_s3_1_c1 c1_s3_1_c2
private theorem c1_s3_1_s4 : (c1_s3_1_bt.goRev []).check c1_s3_1_pred = true := BoxTree2D.check_of_lr c1_s3_1_pred (c1_s3_1_bt.goRev []) c1_s3_1_c0 c1_s3_1_s3
theorem cert_cell1_s3_trap1_leaf : c1_s3_1_bt.check c1_s3_1_pred = true := c1_s3_1_s4

private def c1_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell1.treeS3Trap2⟩
private def c1_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell1.cp 2 MflConj39RegimeIIICell1.cp.rLo MflConj39RegimeIIICell1.cp.rHi
private theorem c1_s3_2_c0 : (c1_s3_2_bt.goRev [false]).check c1_s3_2_pred = true := by decide +kernel
private theorem c1_s3_2_c1 : (c1_s3_2_bt.goRev [false, true]).check c1_s3_2_pred = true := by decide +kernel
private theorem c1_s3_2_c2 : (c1_s3_2_bt.goRev [true, true]).check c1_s3_2_pred = true := by decide +kernel
private theorem c1_s3_2_s3 : (c1_s3_2_bt.goRev [true]).check c1_s3_2_pred = true := BoxTree2D.check_of_lr c1_s3_2_pred (c1_s3_2_bt.goRev [true]) c1_s3_2_c1 c1_s3_2_c2
private theorem c1_s3_2_s4 : (c1_s3_2_bt.goRev []).check c1_s3_2_pred = true := BoxTree2D.check_of_lr c1_s3_2_pred (c1_s3_2_bt.goRev []) c1_s3_2_c0 c1_s3_2_s3
theorem cert_cell1_s3_trap2_leaf : c1_s3_2_bt.check c1_s3_2_pred = true := c1_s3_2_s4

private def c1_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell1.treeS3Trap3⟩
private def c1_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell1.cp 3 MflConj39RegimeIIICell1.cp.rLo MflConj39RegimeIIICell1.cp.rHi
private theorem c1_s3_3_c0 : (c1_s3_3_bt.goRev [false, false, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c1 : (c1_s3_3_bt.goRev [false, true, false, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c2 : (c1_s3_3_bt.goRev [true, true, false, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_s3 : (c1_s3_3_bt.goRev [true, false, false]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, false, false]) c1_s3_3_c1 c1_s3_3_c2
private theorem c1_s3_3_s4 : (c1_s3_3_bt.goRev [false, false]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [false, false]) c1_s3_3_c0 c1_s3_3_s3
private theorem c1_s3_3_c5 : (c1_s3_3_bt.goRev [false, true, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c6 : (c1_s3_3_bt.goRev [false, true, true, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c7 : (c1_s3_3_bt.goRev [false, true, true, true, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c8 : (c1_s3_3_bt.goRev [false, true, true, true, true, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c9 : (c1_s3_3_bt.goRev [true, true, true, true, true, false]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_s10 : (c1_s3_3_bt.goRev [true, true, true, true, false]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true, true, true, false]) c1_s3_3_c8 c1_s3_3_c9
private theorem c1_s3_3_s11 : (c1_s3_3_bt.goRev [true, true, true, false]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true, true, false]) c1_s3_3_c7 c1_s3_3_s10
private theorem c1_s3_3_s12 : (c1_s3_3_bt.goRev [true, true, false]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true, false]) c1_s3_3_c6 c1_s3_3_s11
private theorem c1_s3_3_s13 : (c1_s3_3_bt.goRev [true, false]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, false]) c1_s3_3_c5 c1_s3_3_s12
private theorem c1_s3_3_s14 : (c1_s3_3_bt.goRev [false]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [false]) c1_s3_3_s4 c1_s3_3_s13
private theorem c1_s3_3_c15 : (c1_s3_3_bt.goRev [false, false, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c16 : (c1_s3_3_bt.goRev [false, false, true, false, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c17 : (c1_s3_3_bt.goRev [false, true, false, true, false, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c18 : (c1_s3_3_bt.goRev [true, true, false, true, false, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_s19 : (c1_s3_3_bt.goRev [true, false, true, false, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, false, true, false, true]) c1_s3_3_c17 c1_s3_3_c18
private theorem c1_s3_3_s20 : (c1_s3_3_bt.goRev [false, true, false, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [false, true, false, true]) c1_s3_3_c16 c1_s3_3_s19
private theorem c1_s3_3_c21 : (c1_s3_3_bt.goRev [true, true, false, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_s22 : (c1_s3_3_bt.goRev [true, false, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, false, true]) c1_s3_3_s20 c1_s3_3_c21
private theorem c1_s3_3_s23 : (c1_s3_3_bt.goRev [false, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [false, true]) c1_s3_3_c15 c1_s3_3_s22
private theorem c1_s3_3_c24 : (c1_s3_3_bt.goRev [false, true, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c25 : (c1_s3_3_bt.goRev [false, true, true, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c26 : (c1_s3_3_bt.goRev [false, true, true, true, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c27 : (c1_s3_3_bt.goRev [false, true, true, true, true, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c28 : (c1_s3_3_bt.goRev [false, true, true, true, true, true, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_c29 : (c1_s3_3_bt.goRev [true, true, true, true, true, true, true]).check c1_s3_3_pred = true := by decide +kernel
private theorem c1_s3_3_s30 : (c1_s3_3_bt.goRev [true, true, true, true, true, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true, true, true, true, true]) c1_s3_3_c28 c1_s3_3_c29
private theorem c1_s3_3_s31 : (c1_s3_3_bt.goRev [true, true, true, true, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true, true, true, true]) c1_s3_3_c27 c1_s3_3_s30
private theorem c1_s3_3_s32 : (c1_s3_3_bt.goRev [true, true, true, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true, true, true]) c1_s3_3_c26 c1_s3_3_s31
private theorem c1_s3_3_s33 : (c1_s3_3_bt.goRev [true, true, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true, true]) c1_s3_3_c25 c1_s3_3_s32
private theorem c1_s3_3_s34 : (c1_s3_3_bt.goRev [true, true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true, true]) c1_s3_3_c24 c1_s3_3_s33
private theorem c1_s3_3_s35 : (c1_s3_3_bt.goRev [true]).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev [true]) c1_s3_3_s23 c1_s3_3_s34
private theorem c1_s3_3_s36 : (c1_s3_3_bt.goRev []).check c1_s3_3_pred = true := BoxTree2D.check_of_lr c1_s3_3_pred (c1_s3_3_bt.goRev []) c1_s3_3_s14 c1_s3_3_s35
theorem cert_cell1_s3_trap3_leaf : c1_s3_3_bt.check c1_s3_3_pred = true := c1_s3_3_s36

private def c1_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell1.treeS3Trap4⟩
private def c1_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell1.cp 4 MflConj39RegimeIIICell1.cp.rLo MflConj39RegimeIIICell1.cp.rHi
private theorem c1_s3_4_c0 : (c1_s3_4_bt.goRev []).check c1_s3_4_pred = true := by decide +kernel
theorem cert_cell1_s3_trap4_leaf : c1_s3_4_bt.check c1_s3_4_pred = true := c1_s3_4_c0

private def c1_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell1.treeS1Case1⟩
private def c1_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell1.cp (bOfInterval 4 25 33 200) 1
private theorem c1_c1_c0 : (c1_c1_bt.goRev [false, false]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c1 : (c1_c1_bt.goRev [false, true, false]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c2 : (c1_c1_bt.goRev [false, true, true, false]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c3 : (c1_c1_bt.goRev [false, true, true, true, false]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c4 : (c1_c1_bt.goRev [false, true, true, true, true, false]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c5 : (c1_c1_bt.goRev [true, true, true, true, true, false]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s6 : (c1_c1_bt.goRev [true, true, true, true, false]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true, false]) c1_c1_c4 c1_c1_c5
private theorem c1_c1_s7 : (c1_c1_bt.goRev [true, true, true, false]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, false]) c1_c1_c3 c1_c1_s6
private theorem c1_c1_s8 : (c1_c1_bt.goRev [true, true, false]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, false]) c1_c1_c2 c1_c1_s7
private theorem c1_c1_s9 : (c1_c1_bt.goRev [true, false]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false]) c1_c1_c1 c1_c1_s8
private theorem c1_c1_s10 : (c1_c1_bt.goRev [false]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false]) c1_c1_c0 c1_c1_s9
private theorem c1_c1_c11 : (c1_c1_bt.goRev [false, false, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c12 : (c1_c1_bt.goRev [false, true, false, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c13 : (c1_c1_bt.goRev [false, true, true, false, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c14 : (c1_c1_bt.goRev [false, true, true, true, false, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c15 : (c1_c1_bt.goRev [false, true, true, true, true, false, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c16 : (c1_c1_bt.goRev [true, true, true, true, true, false, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s17 : (c1_c1_bt.goRev [true, true, true, true, false, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true, false, true]) c1_c1_c15 c1_c1_c16
private theorem c1_c1_s18 : (c1_c1_bt.goRev [true, true, true, false, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, false, true]) c1_c1_c14 c1_c1_s17
private theorem c1_c1_s19 : (c1_c1_bt.goRev [true, true, false, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, false, true]) c1_c1_c13 c1_c1_s18
private theorem c1_c1_s20 : (c1_c1_bt.goRev [true, false, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, true]) c1_c1_c12 c1_c1_s19
private theorem c1_c1_s21 : (c1_c1_bt.goRev [false, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true]) c1_c1_c11 c1_c1_s20
private theorem c1_c1_c22 : (c1_c1_bt.goRev [false, false, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c23 : (c1_c1_bt.goRev [false, true, false, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c24 : (c1_c1_bt.goRev [true, true, false, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s25 : (c1_c1_bt.goRev [true, false, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, false, true, true]) c1_c1_c23 c1_c1_c24
private theorem c1_c1_s26 : (c1_c1_bt.goRev [false, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, false, true, true]) c1_c1_c22 c1_c1_s25
private theorem c1_c1_c27 : (c1_c1_bt.goRev [false, false, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c28 : (c1_c1_bt.goRev [false, true, false, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c29 : (c1_c1_bt.goRev [true, true, false, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s30 : (c1_c1_bt.goRev [true, false, true, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, true, false, true, true]) c1_c1_c28 c1_c1_c29
private theorem c1_c1_s31 : (c1_c1_bt.goRev [false, true, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, false, true, true]) c1_c1_c27 c1_c1_s30
private theorem c1_c1_c32 : (c1_c1_bt.goRev [false, false, true, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c33 : (c1_c1_bt.goRev [true, false, true, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s34 : (c1_c1_bt.goRev [false, true, true, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, true, false, true, true]) c1_c1_c32 c1_c1_c33
private theorem c1_c1_c35 : (c1_c1_bt.goRev [false, true, true, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c36 : (c1_c1_bt.goRev [false, true, true, true, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c37 : (c1_c1_bt.goRev [true, true, true, true, true, false, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s38 : (c1_c1_bt.goRev [true, true, true, true, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true, false, true, true]) c1_c1_c36 c1_c1_c37
private theorem c1_c1_s39 : (c1_c1_bt.goRev [true, true, true, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, false, true, true]) c1_c1_c35 c1_c1_s38
private theorem c1_c1_s40 : (c1_c1_bt.goRev [true, true, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, false, true, true]) c1_c1_s34 c1_c1_s39
private theorem c1_c1_s41 : (c1_c1_bt.goRev [true, false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, true, true]) c1_c1_s31 c1_c1_s40
private theorem c1_c1_s42 : (c1_c1_bt.goRev [false, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, true]) c1_c1_s26 c1_c1_s41
private theorem c1_c1_c43 : (c1_c1_bt.goRev [false, false, false, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c44 : (c1_c1_bt.goRev [true, false, false, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s45 : (c1_c1_bt.goRev [false, false, false, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, false, false, true, true, true]) c1_c1_c43 c1_c1_c44
private theorem c1_c1_c46 : (c1_c1_bt.goRev [false, true, false, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c47 : (c1_c1_bt.goRev [true, true, false, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s48 : (c1_c1_bt.goRev [true, false, false, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, false, true, true, true]) c1_c1_c46 c1_c1_c47
private theorem c1_c1_s49 : (c1_c1_bt.goRev [false, false, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, false, true, true, true]) c1_c1_s45 c1_c1_s48
private theorem c1_c1_c50 : (c1_c1_bt.goRev [false, false, true, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c51 : (c1_c1_bt.goRev [true, false, true, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s52 : (c1_c1_bt.goRev [false, true, false, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, false, true, true, true]) c1_c1_c50 c1_c1_c51
private theorem c1_c1_c53 : (c1_c1_bt.goRev [false, true, true, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c54 : (c1_c1_bt.goRev [true, true, true, false, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s55 : (c1_c1_bt.goRev [true, true, false, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, false, true, true, true]) c1_c1_c53 c1_c1_c54
private theorem c1_c1_s56 : (c1_c1_bt.goRev [true, false, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, true, true, true]) c1_c1_s52 c1_c1_s55
private theorem c1_c1_s57 : (c1_c1_bt.goRev [false, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, true, true]) c1_c1_s49 c1_c1_s56
private theorem c1_c1_c58 : (c1_c1_bt.goRev [false, false, false, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c59 : (c1_c1_bt.goRev [true, false, false, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s60 : (c1_c1_bt.goRev [false, false, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, false, true, true, true, true]) c1_c1_c58 c1_c1_c59
private theorem c1_c1_c61 : (c1_c1_bt.goRev [false, false, true, false, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c62 : (c1_c1_bt.goRev [true, false, true, false, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s63 : (c1_c1_bt.goRev [false, true, false, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, false, true, true, true, true]) c1_c1_c61 c1_c1_c62
private theorem c1_c1_c64 : (c1_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c65 : (c1_c1_bt.goRev [false, true, true, true, false, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c66 : (c1_c1_bt.goRev [true, true, true, true, false, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s67 : (c1_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, false, true, true, true, true]) c1_c1_c65 c1_c1_c66
private theorem c1_c1_s68 : (c1_c1_bt.goRev [true, true, false, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, false, true, true, true, true]) c1_c1_c64 c1_c1_s67
private theorem c1_c1_s69 : (c1_c1_bt.goRev [true, false, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, true, true, true, true]) c1_c1_s63 c1_c1_s68
private theorem c1_c1_s70 : (c1_c1_bt.goRev [false, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, true, true, true]) c1_c1_s60 c1_c1_s69
private theorem c1_c1_c71 : (c1_c1_bt.goRev [false, false, false, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c72 : (c1_c1_bt.goRev [true, false, false, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s73 : (c1_c1_bt.goRev [false, false, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, false, true, true, true, true, true]) c1_c1_c71 c1_c1_c72
private theorem c1_c1_c74 : (c1_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c75 : (c1_c1_bt.goRev [false, true, true, false, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c76 : (c1_c1_bt.goRev [true, true, true, false, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s77 : (c1_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, false, true, true, true, true, true]) c1_c1_c75 c1_c1_c76
private theorem c1_c1_s78 : (c1_c1_bt.goRev [true, false, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, true, true, true, true, true]) c1_c1_c74 c1_c1_s77
private theorem c1_c1_s79 : (c1_c1_bt.goRev [false, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, true, true, true, true]) c1_c1_s73 c1_c1_s78
private theorem c1_c1_c80 : (c1_c1_bt.goRev [false, false, false, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c81 : (c1_c1_bt.goRev [true, false, false, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s82 : (c1_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, false, true, true, true, true, true, true]) c1_c1_c80 c1_c1_c81
private theorem c1_c1_c83 : (c1_c1_bt.goRev [false, true, false, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c84 : (c1_c1_bt.goRev [true, true, false, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s85 : (c1_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, false, true, true, true, true, true, true]) c1_c1_c83 c1_c1_c84
private theorem c1_c1_s86 : (c1_c1_bt.goRev [false, true, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, true, true, true, true, true]) c1_c1_s82 c1_c1_s85
private theorem c1_c1_c87 : (c1_c1_bt.goRev [false, false, true, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c88 : (c1_c1_bt.goRev [true, false, true, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s89 : (c1_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [false, true, true, true, true, true, true, true]) c1_c1_c87 c1_c1_c88
private theorem c1_c1_c90 : (c1_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_c91 : (c1_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c1_c1_pred = true := by decide +kernel
private theorem c1_c1_s92 : (c1_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true, true, true, true, true]) c1_c1_c90 c1_c1_c91
private theorem c1_c1_s93 : (c1_c1_bt.goRev [true, true, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true, true, true, true]) c1_c1_s89 c1_c1_s92
private theorem c1_c1_s94 : (c1_c1_bt.goRev [true, true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true, true, true]) c1_c1_s86 c1_c1_s93
private theorem c1_c1_s95 : (c1_c1_bt.goRev [true, true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true, true]) c1_c1_s79 c1_c1_s94
private theorem c1_c1_s96 : (c1_c1_bt.goRev [true, true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true, true]) c1_c1_s70 c1_c1_s95
private theorem c1_c1_s97 : (c1_c1_bt.goRev [true, true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true, true]) c1_c1_s57 c1_c1_s96
private theorem c1_c1_s98 : (c1_c1_bt.goRev [true, true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true, true]) c1_c1_s42 c1_c1_s97
private theorem c1_c1_s99 : (c1_c1_bt.goRev [true]).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev [true]) c1_c1_s21 c1_c1_s98
private theorem c1_c1_s100 : (c1_c1_bt.goRev []).check c1_c1_pred = true := BoxTree2D.check_of_lr c1_c1_pred (c1_c1_bt.goRev []) c1_c1_s10 c1_c1_s99
theorem cert_cell1_s1case1_leaf : c1_c1_bt.check c1_c1_pred = true := c1_c1_s100

private def c1_c2_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell1.treeS1Case2⟩
private def c1_c2_pred : Ball48 → Ball48 → Bool := fun u v => case2FastLeafPred MflConj39RegimeIIICell1.cp 1 u v (bOfInterval 4 25 33 200)
private theorem c1_c2_c0 : (c1_c2_bt.goRev [false, false, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c1 : (c1_c2_bt.goRev [true, false, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s2 : (c1_c2_bt.goRev [false, false]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, false]) c1_c2_c0 c1_c2_c1
private theorem c1_c2_c3 : (c1_c2_bt.goRev [false, false, true, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c4 : (c1_c2_bt.goRev [true, false, true, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s5 : (c1_c2_bt.goRev [false, true, false]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, false]) c1_c2_c3 c1_c2_c4
private theorem c1_c2_c6 : (c1_c2_bt.goRev [false, true, true, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c7 : (c1_c2_bt.goRev [false, true, true, true, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c8 : (c1_c2_bt.goRev [false, true, true, true, true, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c9 : (c1_c2_bt.goRev [true, true, true, true, true, false]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s10 : (c1_c2_bt.goRev [true, true, true, true, false]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true, false]) c1_c2_c8 c1_c2_c9
private theorem c1_c2_s11 : (c1_c2_bt.goRev [true, true, true, false]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, false]) c1_c2_c7 c1_c2_s10
private theorem c1_c2_s12 : (c1_c2_bt.goRev [true, true, false]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, false]) c1_c2_c6 c1_c2_s11
private theorem c1_c2_s13 : (c1_c2_bt.goRev [true, false]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, false]) c1_c2_s5 c1_c2_s12
private theorem c1_c2_s14 : (c1_c2_bt.goRev [false]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false]) c1_c2_s2 c1_c2_s13
private theorem c1_c2_c15 : (c1_c2_bt.goRev [false, false, false, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c16 : (c1_c2_bt.goRev [true, false, false, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s17 : (c1_c2_bt.goRev [false, false, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, false, true]) c1_c2_c15 c1_c2_c16
private theorem c1_c2_c18 : (c1_c2_bt.goRev [false, true, false, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c19 : (c1_c2_bt.goRev [true, true, false, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s20 : (c1_c2_bt.goRev [true, false, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, false, true]) c1_c2_c18 c1_c2_c19
private theorem c1_c2_s21 : (c1_c2_bt.goRev [false, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true]) c1_c2_s17 c1_c2_s20
private theorem c1_c2_c22 : (c1_c2_bt.goRev [false, false, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c23 : (c1_c2_bt.goRev [true, false, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s24 : (c1_c2_bt.goRev [false, false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, false, true, true]) c1_c2_c22 c1_c2_c23
private theorem c1_c2_c25 : (c1_c2_bt.goRev [false, false, true, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c26 : (c1_c2_bt.goRev [true, false, true, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s27 : (c1_c2_bt.goRev [false, true, false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, false, true, true]) c1_c2_c25 c1_c2_c26
private theorem c1_c2_c28 : (c1_c2_bt.goRev [false, false, true, true, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c29 : (c1_c2_bt.goRev [true, false, true, true, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s30 : (c1_c2_bt.goRev [false, true, true, false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true, false, true, true]) c1_c2_c28 c1_c2_c29
private theorem c1_c2_c31 : (c1_c2_bt.goRev [false, true, true, true, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c32 : (c1_c2_bt.goRev [false, true, true, true, true, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c33 : (c1_c2_bt.goRev [true, true, true, true, true, false, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s34 : (c1_c2_bt.goRev [true, true, true, true, false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true, false, true, true]) c1_c2_c32 c1_c2_c33
private theorem c1_c2_s35 : (c1_c2_bt.goRev [true, true, true, false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, false, true, true]) c1_c2_c31 c1_c2_s34
private theorem c1_c2_s36 : (c1_c2_bt.goRev [true, true, false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, false, true, true]) c1_c2_s30 c1_c2_s35
private theorem c1_c2_s37 : (c1_c2_bt.goRev [true, false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, false, true, true]) c1_c2_s27 c1_c2_s36
private theorem c1_c2_s38 : (c1_c2_bt.goRev [false, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true]) c1_c2_s24 c1_c2_s37
private theorem c1_c2_c39 : (c1_c2_bt.goRev [false, false, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c40 : (c1_c2_bt.goRev [false, true, false, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c41 : (c1_c2_bt.goRev [true, true, false, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s42 : (c1_c2_bt.goRev [true, false, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, false, true, true, true]) c1_c2_c40 c1_c2_c41
private theorem c1_c2_s43 : (c1_c2_bt.goRev [false, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true, true]) c1_c2_c39 c1_c2_s42
private theorem c1_c2_c44 : (c1_c2_bt.goRev [false, false, false, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c45 : (c1_c2_bt.goRev [true, false, false, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s46 : (c1_c2_bt.goRev [false, false, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, false, true, true, true, true]) c1_c2_c44 c1_c2_c45
private theorem c1_c2_c47 : (c1_c2_bt.goRev [false, true, false, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c48 : (c1_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c49 : (c1_c2_bt.goRev [false, true, true, true, false, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c50 : (c1_c2_bt.goRev [true, true, true, true, false, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s51 : (c1_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, false, true, true, true, true]) c1_c2_c49 c1_c2_c50
private theorem c1_c2_s52 : (c1_c2_bt.goRev [true, true, false, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, false, true, true, true, true]) c1_c2_c48 c1_c2_s51
private theorem c1_c2_s53 : (c1_c2_bt.goRev [true, false, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, false, true, true, true, true]) c1_c2_c47 c1_c2_s52
private theorem c1_c2_s54 : (c1_c2_bt.goRev [false, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true, true, true]) c1_c2_s46 c1_c2_s53
private theorem c1_c2_c55 : (c1_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c56 : (c1_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s57 : (c1_c2_bt.goRev [false, false, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, false, true, true, true, true, true]) c1_c2_c55 c1_c2_c56
private theorem c1_c2_c58 : (c1_c2_bt.goRev [false, false, true, false, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c59 : (c1_c2_bt.goRev [true, false, true, false, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s60 : (c1_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, false, true, true, true, true, true]) c1_c2_c58 c1_c2_c59
private theorem c1_c2_c61 : (c1_c2_bt.goRev [false, true, true, false, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c62 : (c1_c2_bt.goRev [true, true, true, false, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s63 : (c1_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, false, true, true, true, true, true]) c1_c2_c61 c1_c2_c62
private theorem c1_c2_s64 : (c1_c2_bt.goRev [true, false, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, false, true, true, true, true, true]) c1_c2_s60 c1_c2_s63
private theorem c1_c2_s65 : (c1_c2_bt.goRev [false, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true, true, true, true]) c1_c2_s57 c1_c2_s64
private theorem c1_c2_c66 : (c1_c2_bt.goRev [false, false, false, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c67 : (c1_c2_bt.goRev [true, false, false, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s68 : (c1_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, false, true, true, true, true, true, true]) c1_c2_c66 c1_c2_c67
private theorem c1_c2_c69 : (c1_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c70 : (c1_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s71 : (c1_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, false, true, true, true, true, true, true]) c1_c2_c69 c1_c2_c70
private theorem c1_c2_s72 : (c1_c2_bt.goRev [false, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true, true, true, true, true]) c1_c2_s68 c1_c2_s71
private theorem c1_c2_c73 : (c1_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c74 : (c1_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s75 : (c1_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true, true, true, true, true, true]) c1_c2_c73 c1_c2_c74
private theorem c1_c2_c76 : (c1_c2_bt.goRev [false, false, true, true, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c77 : (c1_c2_bt.goRev [true, false, true, true, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s78 : (c1_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [false, true, true, true, true, true, true, true, true]) c1_c2_c76 c1_c2_c77
private theorem c1_c2_c79 : (c1_c2_bt.goRev [false, true, true, true, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_c80 : (c1_c2_bt.goRev [true, true, true, true, true, true, true, true, true, true]).check c1_c2_pred = true := by decide +kernel
private theorem c1_c2_s81 : (c1_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true, true, true, true, true, true]) c1_c2_c79 c1_c2_c80
private theorem c1_c2_s82 : (c1_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true, true, true, true, true]) c1_c2_s78 c1_c2_s81
private theorem c1_c2_s83 : (c1_c2_bt.goRev [true, true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true, true, true, true]) c1_c2_s75 c1_c2_s82
private theorem c1_c2_s84 : (c1_c2_bt.goRev [true, true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true, true, true]) c1_c2_s72 c1_c2_s83
private theorem c1_c2_s85 : (c1_c2_bt.goRev [true, true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true, true]) c1_c2_s65 c1_c2_s84
private theorem c1_c2_s86 : (c1_c2_bt.goRev [true, true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true, true]) c1_c2_s54 c1_c2_s85
private theorem c1_c2_s87 : (c1_c2_bt.goRev [true, true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true, true]) c1_c2_s43 c1_c2_s86
private theorem c1_c2_s88 : (c1_c2_bt.goRev [true, true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true, true]) c1_c2_s38 c1_c2_s87
private theorem c1_c2_s89 : (c1_c2_bt.goRev [true]).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev [true]) c1_c2_s21 c1_c2_s88
private theorem c1_c2_s90 : (c1_c2_bt.goRev []).check c1_c2_pred = true := BoxTree2D.check_of_lr c1_c2_pred (c1_c2_bt.goRev []) c1_c2_s14 c1_c2_s89
theorem cert_cell1_s1case2_leaf : c1_c2_bt.check c1_c2_pred = true := c1_c2_s90

private def c1_c3_bt : BoxTree2D := ⟨0, 1, 19, 32, 0, 1, 19, 32, MflConj39RegimeIIICell1.treeS1Case3⟩
private def c1_c3_pred : Ball48 → Ball48 → Bool := fun u v => case3FastLeafPred MflConj39RegimeIIICell1.cp 20 u v (bOfInterval 4 25 33 200)
private theorem c1_c3_c0 : (c1_c3_bt.goRev [false, false, false, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c1 : (c1_c3_bt.goRev [true, false, false, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s2 : (c1_c3_bt.goRev [false, false, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, false, false]) c1_c3_c0 c1_c3_c1
private theorem c1_c3_c3 : (c1_c3_bt.goRev [false, true, false, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c4 : (c1_c3_bt.goRev [false, true, true, false, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c5 : (c1_c3_bt.goRev [false, true, true, true, false, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c6 : (c1_c3_bt.goRev [true, true, true, true, false, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s7 : (c1_c3_bt.goRev [true, true, true, false, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, true, false, false]) c1_c3_c5 c1_c3_c6
private theorem c1_c3_s8 : (c1_c3_bt.goRev [true, true, false, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, false, false]) c1_c3_c4 c1_c3_s7
private theorem c1_c3_s9 : (c1_c3_bt.goRev [true, false, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false, false]) c1_c3_c3 c1_c3_s8
private theorem c1_c3_s10 : (c1_c3_bt.goRev [false, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, false]) c1_c3_s2 c1_c3_s9
private theorem c1_c3_c11 : (c1_c3_bt.goRev [false, false, true, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c12 : (c1_c3_bt.goRev [true, false, true, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s13 : (c1_c3_bt.goRev [false, true, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, false]) c1_c3_c11 c1_c3_c12
private theorem c1_c3_c14 : (c1_c3_bt.goRev [false, false, true, true, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c15 : (c1_c3_bt.goRev [true, false, true, true, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s16 : (c1_c3_bt.goRev [false, true, true, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, true, false]) c1_c3_c14 c1_c3_c15
private theorem c1_c3_c17 : (c1_c3_bt.goRev [false, true, true, true, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c18 : (c1_c3_bt.goRev [true, true, true, true, false]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s19 : (c1_c3_bt.goRev [true, true, true, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, true, false]) c1_c3_c17 c1_c3_c18
private theorem c1_c3_s20 : (c1_c3_bt.goRev [true, true, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, false]) c1_c3_s16 c1_c3_s19
private theorem c1_c3_s21 : (c1_c3_bt.goRev [true, false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false]) c1_c3_s13 c1_c3_s20
private theorem c1_c3_s22 : (c1_c3_bt.goRev [false]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false]) c1_c3_s10 c1_c3_s21
private theorem c1_c3_c23 : (c1_c3_bt.goRev [false, false, false, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c24 : (c1_c3_bt.goRev [false, false, true, false, false, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c25 : (c1_c3_bt.goRev [true, false, true, false, false, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s26 : (c1_c3_bt.goRev [false, true, false, false, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, false, false, true]) c1_c3_c24 c1_c3_c25
private theorem c1_c3_c27 : (c1_c3_bt.goRev [true, true, false, false, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s28 : (c1_c3_bt.goRev [true, false, false, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false, false, true]) c1_c3_s26 c1_c3_c27
private theorem c1_c3_s29 : (c1_c3_bt.goRev [false, false, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, false, true]) c1_c3_c23 c1_c3_s28
private theorem c1_c3_c30 : (c1_c3_bt.goRev [false, true, false, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c31 : (c1_c3_bt.goRev [false, true, true, false, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c32 : (c1_c3_bt.goRev [true, true, true, false, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s33 : (c1_c3_bt.goRev [true, true, false, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, false, true]) c1_c3_c31 c1_c3_c32
private theorem c1_c3_s34 : (c1_c3_bt.goRev [true, false, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false, true]) c1_c3_c30 c1_c3_s33
private theorem c1_c3_s35 : (c1_c3_bt.goRev [false, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true]) c1_c3_s29 c1_c3_s34
private theorem c1_c3_c36 : (c1_c3_bt.goRev [false, false, false, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c37 : (c1_c3_bt.goRev [true, false, false, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s38 : (c1_c3_bt.goRev [false, false, false, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, false, false, true, true]) c1_c3_c36 c1_c3_c37
private theorem c1_c3_c39 : (c1_c3_bt.goRev [false, true, false, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c40 : (c1_c3_bt.goRev [true, true, false, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s41 : (c1_c3_bt.goRev [true, false, false, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false, false, true, true]) c1_c3_c39 c1_c3_c40
private theorem c1_c3_s42 : (c1_c3_bt.goRev [false, false, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, false, true, true]) c1_c3_s38 c1_c3_s41
private theorem c1_c3_c43 : (c1_c3_bt.goRev [false, false, true, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c44 : (c1_c3_bt.goRev [true, false, true, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s45 : (c1_c3_bt.goRev [false, true, false, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, false, true, true]) c1_c3_c43 c1_c3_c44
private theorem c1_c3_c46 : (c1_c3_bt.goRev [false, true, true, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c47 : (c1_c3_bt.goRev [true, true, true, false, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s48 : (c1_c3_bt.goRev [true, true, false, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, false, true, true]) c1_c3_c46 c1_c3_c47
private theorem c1_c3_s49 : (c1_c3_bt.goRev [true, false, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false, true, true]) c1_c3_s45 c1_c3_s48
private theorem c1_c3_s50 : (c1_c3_bt.goRev [false, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, true]) c1_c3_s42 c1_c3_s49
private theorem c1_c3_c51 : (c1_c3_bt.goRev [false, false, false, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c52 : (c1_c3_bt.goRev [true, false, false, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s53 : (c1_c3_bt.goRev [false, false, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, false, true, true, true]) c1_c3_c51 c1_c3_c52
private theorem c1_c3_c54 : (c1_c3_bt.goRev [false, true, false, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c55 : (c1_c3_bt.goRev [false, true, true, false, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c56 : (c1_c3_bt.goRev [true, true, true, false, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s57 : (c1_c3_bt.goRev [true, true, false, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, false, true, true, true]) c1_c3_c55 c1_c3_c56
private theorem c1_c3_s58 : (c1_c3_bt.goRev [true, false, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false, true, true, true]) c1_c3_c54 c1_c3_s57
private theorem c1_c3_s59 : (c1_c3_bt.goRev [false, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, true, true]) c1_c3_s53 c1_c3_s58
private theorem c1_c3_c60 : (c1_c3_bt.goRev [false, false, false, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c61 : (c1_c3_bt.goRev [true, false, false, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s62 : (c1_c3_bt.goRev [false, false, true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, false, true, true, true, true]) c1_c3_c60 c1_c3_c61
private theorem c1_c3_c63 : (c1_c3_bt.goRev [false, true, false, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c64 : (c1_c3_bt.goRev [true, true, false, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s65 : (c1_c3_bt.goRev [true, false, true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, false, true, true, true, true]) c1_c3_c63 c1_c3_c64
private theorem c1_c3_s66 : (c1_c3_bt.goRev [false, true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, true, true, true]) c1_c3_s62 c1_c3_s65
private theorem c1_c3_c67 : (c1_c3_bt.goRev [false, false, true, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c68 : (c1_c3_bt.goRev [true, false, true, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s69 : (c1_c3_bt.goRev [false, true, true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [false, true, true, true, true, true]) c1_c3_c67 c1_c3_c68
private theorem c1_c3_c70 : (c1_c3_bt.goRev [false, true, true, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c71 : (c1_c3_bt.goRev [false, true, true, true, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_c72 : (c1_c3_bt.goRev [true, true, true, true, true, true, true, true]).check c1_c3_pred = true := by decide +kernel
private theorem c1_c3_s73 : (c1_c3_bt.goRev [true, true, true, true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, true, true, true, true, true]) c1_c3_c71 c1_c3_c72
private theorem c1_c3_s74 : (c1_c3_bt.goRev [true, true, true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, true, true, true, true]) c1_c3_c70 c1_c3_s73
private theorem c1_c3_s75 : (c1_c3_bt.goRev [true, true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, true, true, true]) c1_c3_s69 c1_c3_s74
private theorem c1_c3_s76 : (c1_c3_bt.goRev [true, true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, true, true]) c1_c3_s66 c1_c3_s75
private theorem c1_c3_s77 : (c1_c3_bt.goRev [true, true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true, true]) c1_c3_s59 c1_c3_s76
private theorem c1_c3_s78 : (c1_c3_bt.goRev [true, true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true, true]) c1_c3_s50 c1_c3_s77
private theorem c1_c3_s79 : (c1_c3_bt.goRev [true]).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev [true]) c1_c3_s35 c1_c3_s78
private theorem c1_c3_s80 : (c1_c3_bt.goRev []).check c1_c3_pred = true := BoxTree2D.check_of_lr c1_c3_pred (c1_c3_bt.goRev []) c1_c3_s22 c1_c3_s79
theorem cert_cell1_s1case3_leaf : c1_c3_bt.check c1_c3_pred = true := c1_c3_s80

end MflConj39RegimeIIILeafCertsCell1
