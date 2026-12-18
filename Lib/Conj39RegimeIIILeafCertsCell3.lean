import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell3

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell3

theorem cert_cell3_bridgeOk : cellBridgeOk MflConj39RegimeIIICell3.cellParams (bOfInterval 29 200 31 200) true 69 100 71 100 29 200 31 200 = true := by decide +kernel

private def c3_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell3.treeS3Trap0⟩
private def c3_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell3.cp 0 MflConj39RegimeIIICell3.cp.rLo MflConj39RegimeIIICell3.cp.rHi
private theorem c3_s3_0_c0 : (c3_s3_0_bt.goRev []).check c3_s3_0_pred = true := by decide +kernel
theorem cert_cell3_s3_trap0_leaf : c3_s3_0_bt.check c3_s3_0_pred = true := c3_s3_0_c0

private def c3_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell3.treeS3Trap1⟩
private def c3_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell3.cp 1 MflConj39RegimeIIICell3.cp.rLo MflConj39RegimeIIICell3.cp.rHi
private theorem c3_s3_1_c0 : (c3_s3_1_bt.goRev [false, false]).check c3_s3_1_pred = true := by decide +kernel
private theorem c3_s3_1_c1 : (c3_s3_1_bt.goRev [true, false]).check c3_s3_1_pred = true := by decide +kernel
private theorem c3_s3_1_s2 : (c3_s3_1_bt.goRev [false]).check c3_s3_1_pred = true := BoxTree2D.check_of_lr c3_s3_1_pred (c3_s3_1_bt.goRev [false]) c3_s3_1_c0 c3_s3_1_c1
private theorem c3_s3_1_c3 : (c3_s3_1_bt.goRev [false, true]).check c3_s3_1_pred = true := by decide +kernel
private theorem c3_s3_1_c4 : (c3_s3_1_bt.goRev [true, true]).check c3_s3_1_pred = true := by decide +kernel
private theorem c3_s3_1_s5 : (c3_s3_1_bt.goRev [true]).check c3_s3_1_pred = true := BoxTree2D.check_of_lr c3_s3_1_pred (c3_s3_1_bt.goRev [true]) c3_s3_1_c3 c3_s3_1_c4
private theorem c3_s3_1_s6 : (c3_s3_1_bt.goRev []).check c3_s3_1_pred = true := BoxTree2D.check_of_lr c3_s3_1_pred (c3_s3_1_bt.goRev []) c3_s3_1_s2 c3_s3_1_s5
theorem cert_cell3_s3_trap1_leaf : c3_s3_1_bt.check c3_s3_1_pred = true := c3_s3_1_s6

private def c3_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell3.treeS3Trap2⟩
private def c3_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell3.cp 2 MflConj39RegimeIIICell3.cp.rLo MflConj39RegimeIIICell3.cp.rHi
private theorem c3_s3_2_c0 : (c3_s3_2_bt.goRev [false]).check c3_s3_2_pred = true := by decide +kernel
private theorem c3_s3_2_c1 : (c3_s3_2_bt.goRev [false, true]).check c3_s3_2_pred = true := by decide +kernel
private theorem c3_s3_2_c2 : (c3_s3_2_bt.goRev [true, true]).check c3_s3_2_pred = true := by decide +kernel
private theorem c3_s3_2_s3 : (c3_s3_2_bt.goRev [true]).check c3_s3_2_pred = true := BoxTree2D.check_of_lr c3_s3_2_pred (c3_s3_2_bt.goRev [true]) c3_s3_2_c1 c3_s3_2_c2
private theorem c3_s3_2_s4 : (c3_s3_2_bt.goRev []).check c3_s3_2_pred = true := BoxTree2D.check_of_lr c3_s3_2_pred (c3_s3_2_bt.goRev []) c3_s3_2_c0 c3_s3_2_s3
theorem cert_cell3_s3_trap2_leaf : c3_s3_2_bt.check c3_s3_2_pred = true := c3_s3_2_s4

private def c3_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell3.treeS3Trap3⟩
private def c3_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell3.cp 3 MflConj39RegimeIIICell3.cp.rLo MflConj39RegimeIIICell3.cp.rHi
private theorem c3_s3_3_c0 : (c3_s3_3_bt.goRev [false, false, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c1 : (c3_s3_3_bt.goRev [false, false, true, false, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c2 : (c3_s3_3_bt.goRev [false, true, false, true, false, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c3 : (c3_s3_3_bt.goRev [true, true, false, true, false, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_s4 : (c3_s3_3_bt.goRev [true, false, true, false, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, false, true, false, false]) c3_s3_3_c2 c3_s3_3_c3
private theorem c3_s3_3_s5 : (c3_s3_3_bt.goRev [false, true, false, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [false, true, false, false]) c3_s3_3_c1 c3_s3_3_s4
private theorem c3_s3_3_c6 : (c3_s3_3_bt.goRev [true, true, false, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_s7 : (c3_s3_3_bt.goRev [true, false, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, false, false]) c3_s3_3_s5 c3_s3_3_c6
private theorem c3_s3_3_s8 : (c3_s3_3_bt.goRev [false, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [false, false]) c3_s3_3_c0 c3_s3_3_s7
private theorem c3_s3_3_c9 : (c3_s3_3_bt.goRev [false, true, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c10 : (c3_s3_3_bt.goRev [false, true, true, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c11 : (c3_s3_3_bt.goRev [false, true, true, true, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c12 : (c3_s3_3_bt.goRev [false, true, true, true, true, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c13 : (c3_s3_3_bt.goRev [true, true, true, true, true, false]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_s14 : (c3_s3_3_bt.goRev [true, true, true, true, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true, true, true, false]) c3_s3_3_c12 c3_s3_3_c13
private theorem c3_s3_3_s15 : (c3_s3_3_bt.goRev [true, true, true, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true, true, false]) c3_s3_3_c11 c3_s3_3_s14
private theorem c3_s3_3_s16 : (c3_s3_3_bt.goRev [true, true, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true, false]) c3_s3_3_c10 c3_s3_3_s15
private theorem c3_s3_3_s17 : (c3_s3_3_bt.goRev [true, false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, false]) c3_s3_3_c9 c3_s3_3_s16
private theorem c3_s3_3_s18 : (c3_s3_3_bt.goRev [false]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [false]) c3_s3_3_s8 c3_s3_3_s17
private theorem c3_s3_3_c19 : (c3_s3_3_bt.goRev [false, false, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c20 : (c3_s3_3_bt.goRev [false, false, true, false, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c21 : (c3_s3_3_bt.goRev [false, true, false, true, false, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c22 : (c3_s3_3_bt.goRev [true, true, false, true, false, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_s23 : (c3_s3_3_bt.goRev [true, false, true, false, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, false, true, false, true]) c3_s3_3_c21 c3_s3_3_c22
private theorem c3_s3_3_s24 : (c3_s3_3_bt.goRev [false, true, false, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [false, true, false, true]) c3_s3_3_c20 c3_s3_3_s23
private theorem c3_s3_3_c25 : (c3_s3_3_bt.goRev [true, true, false, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_s26 : (c3_s3_3_bt.goRev [true, false, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, false, true]) c3_s3_3_s24 c3_s3_3_c25
private theorem c3_s3_3_s27 : (c3_s3_3_bt.goRev [false, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [false, true]) c3_s3_3_c19 c3_s3_3_s26
private theorem c3_s3_3_c28 : (c3_s3_3_bt.goRev [false, true, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c29 : (c3_s3_3_bt.goRev [false, true, true, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c30 : (c3_s3_3_bt.goRev [false, true, true, true, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c31 : (c3_s3_3_bt.goRev [false, true, true, true, true, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c32 : (c3_s3_3_bt.goRev [false, true, true, true, true, true, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_c33 : (c3_s3_3_bt.goRev [true, true, true, true, true, true, true]).check c3_s3_3_pred = true := by decide +kernel
private theorem c3_s3_3_s34 : (c3_s3_3_bt.goRev [true, true, true, true, true, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true, true, true, true, true]) c3_s3_3_c32 c3_s3_3_c33
private theorem c3_s3_3_s35 : (c3_s3_3_bt.goRev [true, true, true, true, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true, true, true, true]) c3_s3_3_c31 c3_s3_3_s34
private theorem c3_s3_3_s36 : (c3_s3_3_bt.goRev [true, true, true, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true, true, true]) c3_s3_3_c30 c3_s3_3_s35
private theorem c3_s3_3_s37 : (c3_s3_3_bt.goRev [true, true, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true, true]) c3_s3_3_c29 c3_s3_3_s36
private theorem c3_s3_3_s38 : (c3_s3_3_bt.goRev [true, true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true, true]) c3_s3_3_c28 c3_s3_3_s37
private theorem c3_s3_3_s39 : (c3_s3_3_bt.goRev [true]).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev [true]) c3_s3_3_s27 c3_s3_3_s38
private theorem c3_s3_3_s40 : (c3_s3_3_bt.goRev []).check c3_s3_3_pred = true := BoxTree2D.check_of_lr c3_s3_3_pred (c3_s3_3_bt.goRev []) c3_s3_3_s18 c3_s3_3_s39
theorem cert_cell3_s3_trap3_leaf : c3_s3_3_bt.check c3_s3_3_pred = true := c3_s3_3_s40

private def c3_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell3.treeS3Trap4⟩
private def c3_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell3.cp 4 MflConj39RegimeIIICell3.cp.rLo MflConj39RegimeIIICell3.cp.rHi
private theorem c3_s3_4_c0 : (c3_s3_4_bt.goRev []).check c3_s3_4_pred = true := by decide +kernel
theorem cert_cell3_s3_trap4_leaf : c3_s3_4_bt.check c3_s3_4_pred = true := c3_s3_4_c0

private def c3_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell3.treeS1Case1⟩
private def c3_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell3.cp (bOfInterval 29 200 31 200) 1
private theorem c3_c1_c0 : (c3_c1_bt.goRev [false, false]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c1 : (c3_c1_bt.goRev [false, true, false]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c2 : (c3_c1_bt.goRev [false, true, true, false]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c3 : (c3_c1_bt.goRev [false, true, true, true, false]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c4 : (c3_c1_bt.goRev [false, true, true, true, true, false]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c5 : (c3_c1_bt.goRev [true, true, true, true, true, false]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s6 : (c3_c1_bt.goRev [true, true, true, true, false]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, true, false]) c3_c1_c4 c3_c1_c5
private theorem c3_c1_s7 : (c3_c1_bt.goRev [true, true, true, false]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, false]) c3_c1_c3 c3_c1_s6
private theorem c3_c1_s8 : (c3_c1_bt.goRev [true, true, false]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, false]) c3_c1_c2 c3_c1_s7
private theorem c3_c1_s9 : (c3_c1_bt.goRev [true, false]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false]) c3_c1_c1 c3_c1_s8
private theorem c3_c1_s10 : (c3_c1_bt.goRev [false]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false]) c3_c1_c0 c3_c1_s9
private theorem c3_c1_c11 : (c3_c1_bt.goRev [false, false, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c12 : (c3_c1_bt.goRev [false, true, false, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c13 : (c3_c1_bt.goRev [false, true, true, false, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c14 : (c3_c1_bt.goRev [true, true, true, false, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s15 : (c3_c1_bt.goRev [true, true, false, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, false, true]) c3_c1_c13 c3_c1_c14
private theorem c3_c1_s16 : (c3_c1_bt.goRev [true, false, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, true]) c3_c1_c12 c3_c1_s15
private theorem c3_c1_s17 : (c3_c1_bt.goRev [false, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true]) c3_c1_c11 c3_c1_s16
private theorem c3_c1_c18 : (c3_c1_bt.goRev [false, false, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c19 : (c3_c1_bt.goRev [false, true, false, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c20 : (c3_c1_bt.goRev [true, true, false, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s21 : (c3_c1_bt.goRev [true, false, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, false, true, true]) c3_c1_c19 c3_c1_c20
private theorem c3_c1_s22 : (c3_c1_bt.goRev [false, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, false, true, true]) c3_c1_c18 c3_c1_s21
private theorem c3_c1_c23 : (c3_c1_bt.goRev [false, false, true, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c24 : (c3_c1_bt.goRev [false, true, false, true, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c25 : (c3_c1_bt.goRev [true, true, false, true, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s26 : (c3_c1_bt.goRev [true, false, true, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, true, false, true, true]) c3_c1_c24 c3_c1_c25
private theorem c3_c1_s27 : (c3_c1_bt.goRev [false, true, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, false, true, true]) c3_c1_c23 c3_c1_s26
private theorem c3_c1_c28 : (c3_c1_bt.goRev [false, true, true, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c29 : (c3_c1_bt.goRev [false, true, true, true, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c30 : (c3_c1_bt.goRev [false, true, true, true, true, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c31 : (c3_c1_bt.goRev [true, true, true, true, true, false, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s32 : (c3_c1_bt.goRev [true, true, true, true, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, true, false, true, true]) c3_c1_c30 c3_c1_c31
private theorem c3_c1_s33 : (c3_c1_bt.goRev [true, true, true, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, false, true, true]) c3_c1_c29 c3_c1_s32
private theorem c3_c1_s34 : (c3_c1_bt.goRev [true, true, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, false, true, true]) c3_c1_c28 c3_c1_s33
private theorem c3_c1_s35 : (c3_c1_bt.goRev [true, false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, true, true]) c3_c1_s27 c3_c1_s34
private theorem c3_c1_s36 : (c3_c1_bt.goRev [false, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, true]) c3_c1_s22 c3_c1_s35
private theorem c3_c1_c37 : (c3_c1_bt.goRev [false, false, false, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c38 : (c3_c1_bt.goRev [false, true, false, false, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c39 : (c3_c1_bt.goRev [true, true, false, false, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s40 : (c3_c1_bt.goRev [true, false, false, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, false, true, true, true]) c3_c1_c38 c3_c1_c39
private theorem c3_c1_s41 : (c3_c1_bt.goRev [false, false, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, false, true, true, true]) c3_c1_c37 c3_c1_s40
private theorem c3_c1_c42 : (c3_c1_bt.goRev [false, false, true, false, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c43 : (c3_c1_bt.goRev [true, false, true, false, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s44 : (c3_c1_bt.goRev [false, true, false, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, false, true, true, true]) c3_c1_c42 c3_c1_c43
private theorem c3_c1_c45 : (c3_c1_bt.goRev [false, true, true, false, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c46 : (c3_c1_bt.goRev [true, true, true, false, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s47 : (c3_c1_bt.goRev [true, true, false, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, false, true, true, true]) c3_c1_c45 c3_c1_c46
private theorem c3_c1_s48 : (c3_c1_bt.goRev [true, false, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, true, true, true]) c3_c1_s44 c3_c1_s47
private theorem c3_c1_s49 : (c3_c1_bt.goRev [false, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, true, true]) c3_c1_s41 c3_c1_s48
private theorem c3_c1_c50 : (c3_c1_bt.goRev [false, false, false, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c51 : (c3_c1_bt.goRev [true, false, false, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s52 : (c3_c1_bt.goRev [false, false, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, false, true, true, true, true]) c3_c1_c50 c3_c1_c51
private theorem c3_c1_c53 : (c3_c1_bt.goRev [false, false, true, false, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c54 : (c3_c1_bt.goRev [true, false, true, false, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s55 : (c3_c1_bt.goRev [false, true, false, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, false, true, true, true, true]) c3_c1_c53 c3_c1_c54
private theorem c3_c1_c56 : (c3_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c57 : (c3_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s58 : (c3_c1_bt.goRev [true, true, false, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, false, true, true, true, true]) c3_c1_c56 c3_c1_c57
private theorem c3_c1_s59 : (c3_c1_bt.goRev [true, false, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, true, true, true, true]) c3_c1_s55 c3_c1_s58
private theorem c3_c1_s60 : (c3_c1_bt.goRev [false, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, true, true, true]) c3_c1_s52 c3_c1_s59
private theorem c3_c1_c61 : (c3_c1_bt.goRev [false, false, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c62 : (c3_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c63 : (c3_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s64 : (c3_c1_bt.goRev [true, false, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, true, true, true, true, true]) c3_c1_c62 c3_c1_c63
private theorem c3_c1_s65 : (c3_c1_bt.goRev [false, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, true, true, true, true]) c3_c1_c61 c3_c1_s64
private theorem c3_c1_c66 : (c3_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c67 : (c3_c1_bt.goRev [false, true, false, true, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c68 : (c3_c1_bt.goRev [true, true, false, true, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s69 : (c3_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, false, true, true, true, true, true, true]) c3_c1_c67 c3_c1_c68
private theorem c3_c1_s70 : (c3_c1_bt.goRev [false, true, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, true, true, true, true, true]) c3_c1_c66 c3_c1_s69
private theorem c3_c1_c71 : (c3_c1_bt.goRev [false, false, true, true, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c72 : (c3_c1_bt.goRev [true, false, true, true, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s73 : (c3_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [false, true, true, true, true, true, true, true]) c3_c1_c71 c3_c1_c72
private theorem c3_c1_c74 : (c3_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_c75 : (c3_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c3_c1_pred = true := by decide +kernel
private theorem c3_c1_s76 : (c3_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, true, true, true, true, true]) c3_c1_c74 c3_c1_c75
private theorem c3_c1_s77 : (c3_c1_bt.goRev [true, true, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, true, true, true, true]) c3_c1_s73 c3_c1_s76
private theorem c3_c1_s78 : (c3_c1_bt.goRev [true, true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, true, true, true]) c3_c1_s70 c3_c1_s77
private theorem c3_c1_s79 : (c3_c1_bt.goRev [true, true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, true, true]) c3_c1_s65 c3_c1_s78
private theorem c3_c1_s80 : (c3_c1_bt.goRev [true, true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true, true]) c3_c1_s60 c3_c1_s79
private theorem c3_c1_s81 : (c3_c1_bt.goRev [true, true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true, true]) c3_c1_s49 c3_c1_s80
private theorem c3_c1_s82 : (c3_c1_bt.goRev [true, true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true, true]) c3_c1_s36 c3_c1_s81
private theorem c3_c1_s83 : (c3_c1_bt.goRev [true]).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev [true]) c3_c1_s17 c3_c1_s82
private theorem c3_c1_s84 : (c3_c1_bt.goRev []).check c3_c1_pred = true := BoxTree2D.check_of_lr c3_c1_pred (c3_c1_bt.goRev []) c3_c1_s10 c3_c1_s83
theorem cert_cell3_s1case1_leaf : c3_c1_bt.check c3_c1_pred = true := c3_c1_s84

private def c3_c2_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell3.treeS1Case2⟩
private def c3_c2_pred : Ball48 → Ball48 → Bool := fun u v => case2FastLeafPred MflConj39RegimeIIICell3.cp 1 u v (bOfInterval 29 200 31 200)
private theorem c3_c2_c0 : (c3_c2_bt.goRev [false, false, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c1 : (c3_c2_bt.goRev [true, false, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s2 : (c3_c2_bt.goRev [false, false]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, false]) c3_c2_c0 c3_c2_c1
private theorem c3_c2_c3 : (c3_c2_bt.goRev [false, false, true, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c4 : (c3_c2_bt.goRev [true, false, true, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s5 : (c3_c2_bt.goRev [false, true, false]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, false]) c3_c2_c3 c3_c2_c4
private theorem c3_c2_c6 : (c3_c2_bt.goRev [false, true, true, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c7 : (c3_c2_bt.goRev [false, true, true, true, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c8 : (c3_c2_bt.goRev [false, true, true, true, true, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c9 : (c3_c2_bt.goRev [true, true, true, true, true, false]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s10 : (c3_c2_bt.goRev [true, true, true, true, false]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, true, false]) c3_c2_c8 c3_c2_c9
private theorem c3_c2_s11 : (c3_c2_bt.goRev [true, true, true, false]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, false]) c3_c2_c7 c3_c2_s10
private theorem c3_c2_s12 : (c3_c2_bt.goRev [true, true, false]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, false]) c3_c2_c6 c3_c2_s11
private theorem c3_c2_s13 : (c3_c2_bt.goRev [true, false]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, false]) c3_c2_s5 c3_c2_s12
private theorem c3_c2_s14 : (c3_c2_bt.goRev [false]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false]) c3_c2_s2 c3_c2_s13
private theorem c3_c2_c15 : (c3_c2_bt.goRev [false, false, false, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c16 : (c3_c2_bt.goRev [true, false, false, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s17 : (c3_c2_bt.goRev [false, false, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, false, true]) c3_c2_c15 c3_c2_c16
private theorem c3_c2_c18 : (c3_c2_bt.goRev [false, true, false, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c19 : (c3_c2_bt.goRev [true, true, false, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s20 : (c3_c2_bt.goRev [true, false, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, false, true]) c3_c2_c18 c3_c2_c19
private theorem c3_c2_s21 : (c3_c2_bt.goRev [false, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true]) c3_c2_s17 c3_c2_s20
private theorem c3_c2_c22 : (c3_c2_bt.goRev [false, false, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c23 : (c3_c2_bt.goRev [true, false, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s24 : (c3_c2_bt.goRev [false, false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, false, true, true]) c3_c2_c22 c3_c2_c23
private theorem c3_c2_c25 : (c3_c2_bt.goRev [false, false, true, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c26 : (c3_c2_bt.goRev [true, false, true, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s27 : (c3_c2_bt.goRev [false, true, false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, false, true, true]) c3_c2_c25 c3_c2_c26
private theorem c3_c2_c28 : (c3_c2_bt.goRev [false, false, true, true, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c29 : (c3_c2_bt.goRev [true, false, true, true, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s30 : (c3_c2_bt.goRev [false, true, true, false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, true, false, true, true]) c3_c2_c28 c3_c2_c29
private theorem c3_c2_c31 : (c3_c2_bt.goRev [false, true, true, true, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c32 : (c3_c2_bt.goRev [false, true, true, true, true, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c33 : (c3_c2_bt.goRev [true, true, true, true, true, false, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s34 : (c3_c2_bt.goRev [true, true, true, true, false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, true, false, true, true]) c3_c2_c32 c3_c2_c33
private theorem c3_c2_s35 : (c3_c2_bt.goRev [true, true, true, false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, false, true, true]) c3_c2_c31 c3_c2_s34
private theorem c3_c2_s36 : (c3_c2_bt.goRev [true, true, false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, false, true, true]) c3_c2_s30 c3_c2_s35
private theorem c3_c2_s37 : (c3_c2_bt.goRev [true, false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, false, true, true]) c3_c2_s27 c3_c2_s36
private theorem c3_c2_s38 : (c3_c2_bt.goRev [false, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, true]) c3_c2_s24 c3_c2_s37
private theorem c3_c2_c39 : (c3_c2_bt.goRev [false, false, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c40 : (c3_c2_bt.goRev [false, true, false, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c41 : (c3_c2_bt.goRev [true, true, false, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s42 : (c3_c2_bt.goRev [true, false, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, false, true, true, true]) c3_c2_c40 c3_c2_c41
private theorem c3_c2_s43 : (c3_c2_bt.goRev [false, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, true, true]) c3_c2_c39 c3_c2_s42
private theorem c3_c2_c44 : (c3_c2_bt.goRev [false, false, false, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c45 : (c3_c2_bt.goRev [true, false, false, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s46 : (c3_c2_bt.goRev [false, false, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, false, true, true, true, true]) c3_c2_c44 c3_c2_c45
private theorem c3_c2_c47 : (c3_c2_bt.goRev [false, true, false, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c48 : (c3_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c49 : (c3_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s50 : (c3_c2_bt.goRev [true, true, false, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, false, true, true, true, true]) c3_c2_c48 c3_c2_c49
private theorem c3_c2_s51 : (c3_c2_bt.goRev [true, false, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, false, true, true, true, true]) c3_c2_c47 c3_c2_s50
private theorem c3_c2_s52 : (c3_c2_bt.goRev [false, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, true, true, true]) c3_c2_s46 c3_c2_s51
private theorem c3_c2_c53 : (c3_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c54 : (c3_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s55 : (c3_c2_bt.goRev [false, false, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, false, true, true, true, true, true]) c3_c2_c53 c3_c2_c54
private theorem c3_c2_c56 : (c3_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c57 : (c3_c2_bt.goRev [false, true, true, false, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c58 : (c3_c2_bt.goRev [true, true, true, false, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s59 : (c3_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, false, true, true, true, true, true]) c3_c2_c57 c3_c2_c58
private theorem c3_c2_s60 : (c3_c2_bt.goRev [true, false, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, false, true, true, true, true, true]) c3_c2_c56 c3_c2_s59
private theorem c3_c2_s61 : (c3_c2_bt.goRev [false, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, true, true, true, true]) c3_c2_s55 c3_c2_s60
private theorem c3_c2_c62 : (c3_c2_bt.goRev [false, false, false, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c63 : (c3_c2_bt.goRev [true, false, false, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s64 : (c3_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, false, true, true, true, true, true, true]) c3_c2_c62 c3_c2_c63
private theorem c3_c2_c65 : (c3_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c66 : (c3_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s67 : (c3_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, false, true, true, true, true, true, true]) c3_c2_c65 c3_c2_c66
private theorem c3_c2_s68 : (c3_c2_bt.goRev [false, true, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, true, true, true, true, true]) c3_c2_s64 c3_c2_s67
private theorem c3_c2_c69 : (c3_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c70 : (c3_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s71 : (c3_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [false, true, true, true, true, true, true, true]) c3_c2_c69 c3_c2_c70
private theorem c3_c2_c72 : (c3_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_c73 : (c3_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c3_c2_pred = true := by decide +kernel
private theorem c3_c2_s74 : (c3_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, true, true, true, true, true]) c3_c2_c72 c3_c2_c73
private theorem c3_c2_s75 : (c3_c2_bt.goRev [true, true, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, true, true, true, true]) c3_c2_s71 c3_c2_s74
private theorem c3_c2_s76 : (c3_c2_bt.goRev [true, true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, true, true, true]) c3_c2_s68 c3_c2_s75
private theorem c3_c2_s77 : (c3_c2_bt.goRev [true, true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, true, true]) c3_c2_s61 c3_c2_s76
private theorem c3_c2_s78 : (c3_c2_bt.goRev [true, true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true, true]) c3_c2_s52 c3_c2_s77
private theorem c3_c2_s79 : (c3_c2_bt.goRev [true, true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true, true]) c3_c2_s43 c3_c2_s78
private theorem c3_c2_s80 : (c3_c2_bt.goRev [true, true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true, true]) c3_c2_s38 c3_c2_s79
private theorem c3_c2_s81 : (c3_c2_bt.goRev [true]).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev [true]) c3_c2_s21 c3_c2_s80
private theorem c3_c2_s82 : (c3_c2_bt.goRev []).check c3_c2_pred = true := BoxTree2D.check_of_lr c3_c2_pred (c3_c2_bt.goRev []) c3_c2_s14 c3_c2_s81
theorem cert_cell3_s1case2_leaf : c3_c2_bt.check c3_c2_pred = true := c3_c2_s82

private def c3_c3_bt : BoxTree2D := ⟨0, 1, 19, 32, 0, 1, 19, 32, MflConj39RegimeIIICell3.treeS1Case3⟩
private def c3_c3_pred : Ball48 → Ball48 → Bool := fun u v => case3FastLeafPred MflConj39RegimeIIICell3.cp 20 u v (bOfInterval 29 200 31 200)
private theorem c3_c3_c0 : (c3_c3_bt.goRev [false, false, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c1 : (c3_c3_bt.goRev [true, false, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s2 : (c3_c3_bt.goRev [false, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, false]) c3_c3_c0 c3_c3_c1
private theorem c3_c3_c3 : (c3_c3_bt.goRev [false, false, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c4 : (c3_c3_bt.goRev [true, false, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s5 : (c3_c3_bt.goRev [false, true, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, false, false]) c3_c3_c3 c3_c3_c4
private theorem c3_c3_c6 : (c3_c3_bt.goRev [false, false, true, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c7 : (c3_c3_bt.goRev [true, false, true, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s8 : (c3_c3_bt.goRev [false, true, true, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, true, false, false]) c3_c3_c6 c3_c3_c7
private theorem c3_c3_c9 : (c3_c3_bt.goRev [false, false, true, true, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c10 : (c3_c3_bt.goRev [true, false, true, true, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s11 : (c3_c3_bt.goRev [false, true, true, true, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, true, true, false, false]) c3_c3_c9 c3_c3_c10
private theorem c3_c3_c12 : (c3_c3_bt.goRev [false, true, true, true, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c13 : (c3_c3_bt.goRev [true, true, true, true, true, false, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s14 : (c3_c3_bt.goRev [true, true, true, true, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true, true, false, false]) c3_c3_c12 c3_c3_c13
private theorem c3_c3_s15 : (c3_c3_bt.goRev [true, true, true, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true, false, false]) c3_c3_s11 c3_c3_s14
private theorem c3_c3_s16 : (c3_c3_bt.goRev [true, true, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, false, false]) c3_c3_s8 c3_c3_s15
private theorem c3_c3_s17 : (c3_c3_bt.goRev [true, false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, false]) c3_c3_s5 c3_c3_s16
private theorem c3_c3_s18 : (c3_c3_bt.goRev [false, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false]) c3_c3_s2 c3_c3_s17
private theorem c3_c3_c19 : (c3_c3_bt.goRev [false, false, true, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c20 : (c3_c3_bt.goRev [true, false, true, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s21 : (c3_c3_bt.goRev [false, true, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, false]) c3_c3_c19 c3_c3_c20
private theorem c3_c3_c22 : (c3_c3_bt.goRev [false, false, true, true, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c23 : (c3_c3_bt.goRev [false, true, false, true, true, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c24 : (c3_c3_bt.goRev [true, true, false, true, true, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s25 : (c3_c3_bt.goRev [true, false, true, true, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, true, true, false]) c3_c3_c23 c3_c3_c24
private theorem c3_c3_s26 : (c3_c3_bt.goRev [false, true, true, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, true, false]) c3_c3_c22 c3_c3_s25
private theorem c3_c3_c27 : (c3_c3_bt.goRev [false, true, true, true, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c28 : (c3_c3_bt.goRev [true, true, true, true, false]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s29 : (c3_c3_bt.goRev [true, true, true, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true, false]) c3_c3_c27 c3_c3_c28
private theorem c3_c3_s30 : (c3_c3_bt.goRev [true, true, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, false]) c3_c3_s26 c3_c3_s29
private theorem c3_c3_s31 : (c3_c3_bt.goRev [true, false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false]) c3_c3_s21 c3_c3_s30
private theorem c3_c3_s32 : (c3_c3_bt.goRev [false]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false]) c3_c3_s18 c3_c3_s31
private theorem c3_c3_c33 : (c3_c3_bt.goRev [false, false, false, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c34 : (c3_c3_bt.goRev [true, false, false, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s35 : (c3_c3_bt.goRev [false, false, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, false, true]) c3_c3_c33 c3_c3_c34
private theorem c3_c3_c36 : (c3_c3_bt.goRev [false, false, true, false, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c37 : (c3_c3_bt.goRev [false, true, false, true, false, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c38 : (c3_c3_bt.goRev [true, true, false, true, false, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s39 : (c3_c3_bt.goRev [true, false, true, false, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, true, false, false, true]) c3_c3_c37 c3_c3_c38
private theorem c3_c3_s40 : (c3_c3_bt.goRev [false, true, false, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, false, false, true]) c3_c3_c36 c3_c3_s39
private theorem c3_c3_c41 : (c3_c3_bt.goRev [false, true, true, false, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c42 : (c3_c3_bt.goRev [true, true, true, false, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s43 : (c3_c3_bt.goRev [true, true, false, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, false, false, true]) c3_c3_c41 c3_c3_c42
private theorem c3_c3_s44 : (c3_c3_bt.goRev [true, false, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, false, true]) c3_c3_s40 c3_c3_s43
private theorem c3_c3_s45 : (c3_c3_bt.goRev [false, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, true]) c3_c3_s35 c3_c3_s44
private theorem c3_c3_c46 : (c3_c3_bt.goRev [false, true, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c47 : (c3_c3_bt.goRev [false, true, true, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c48 : (c3_c3_bt.goRev [true, true, true, false, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s49 : (c3_c3_bt.goRev [true, true, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, false, true]) c3_c3_c47 c3_c3_c48
private theorem c3_c3_s50 : (c3_c3_bt.goRev [true, false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, true]) c3_c3_c46 c3_c3_s49
private theorem c3_c3_s51 : (c3_c3_bt.goRev [false, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true]) c3_c3_s45 c3_c3_s50
private theorem c3_c3_c52 : (c3_c3_bt.goRev [false, false, false, false, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c53 : (c3_c3_bt.goRev [true, false, false, false, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s54 : (c3_c3_bt.goRev [false, false, false, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, false, false, true, true]) c3_c3_c52 c3_c3_c53
private theorem c3_c3_c55 : (c3_c3_bt.goRev [true, false, false, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s56 : (c3_c3_bt.goRev [false, false, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, false, true, true]) c3_c3_s54 c3_c3_c55
private theorem c3_c3_c57 : (c3_c3_bt.goRev [false, false, true, false, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c58 : (c3_c3_bt.goRev [true, false, true, false, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s59 : (c3_c3_bt.goRev [false, true, false, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, false, false, true, true]) c3_c3_c57 c3_c3_c58
private theorem c3_c3_c60 : (c3_c3_bt.goRev [false, true, true, false, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c61 : (c3_c3_bt.goRev [true, true, true, false, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s62 : (c3_c3_bt.goRev [true, true, false, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, false, false, true, true]) c3_c3_c60 c3_c3_c61
private theorem c3_c3_s63 : (c3_c3_bt.goRev [true, false, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, false, true, true]) c3_c3_s59 c3_c3_s62
private theorem c3_c3_s64 : (c3_c3_bt.goRev [false, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, true, true]) c3_c3_s56 c3_c3_s63
private theorem c3_c3_c65 : (c3_c3_bt.goRev [false, false, true, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c66 : (c3_c3_bt.goRev [true, false, true, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s67 : (c3_c3_bt.goRev [false, true, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, false, true, true]) c3_c3_c65 c3_c3_c66
private theorem c3_c3_c68 : (c3_c3_bt.goRev [false, true, true, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c69 : (c3_c3_bt.goRev [true, true, true, false, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s70 : (c3_c3_bt.goRev [true, true, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, false, true, true]) c3_c3_c68 c3_c3_c69
private theorem c3_c3_s71 : (c3_c3_bt.goRev [true, false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, true, true]) c3_c3_s67 c3_c3_s70
private theorem c3_c3_s72 : (c3_c3_bt.goRev [false, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, true]) c3_c3_s64 c3_c3_s71
private theorem c3_c3_c73 : (c3_c3_bt.goRev [false, false, false, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c74 : (c3_c3_bt.goRev [false, true, false, false, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c75 : (c3_c3_bt.goRev [true, true, false, false, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s76 : (c3_c3_bt.goRev [true, false, false, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, false, true, true, true]) c3_c3_c74 c3_c3_c75
private theorem c3_c3_s77 : (c3_c3_bt.goRev [false, false, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, true, true, true]) c3_c3_c73 c3_c3_s76
private theorem c3_c3_c78 : (c3_c3_bt.goRev [false, true, false, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c79 : (c3_c3_bt.goRev [false, true, true, false, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c80 : (c3_c3_bt.goRev [true, true, true, false, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s81 : (c3_c3_bt.goRev [true, true, false, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, false, true, true, true]) c3_c3_c79 c3_c3_c80
private theorem c3_c3_s82 : (c3_c3_bt.goRev [true, false, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, true, true, true]) c3_c3_c78 c3_c3_s81
private theorem c3_c3_s83 : (c3_c3_bt.goRev [false, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, true, true]) c3_c3_s77 c3_c3_s82
private theorem c3_c3_c84 : (c3_c3_bt.goRev [false, false, false, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c85 : (c3_c3_bt.goRev [true, false, false, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s86 : (c3_c3_bt.goRev [false, false, true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, false, true, true, true, true]) c3_c3_c84 c3_c3_c85
private theorem c3_c3_c87 : (c3_c3_bt.goRev [false, true, false, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c88 : (c3_c3_bt.goRev [true, true, false, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s89 : (c3_c3_bt.goRev [true, false, true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, false, true, true, true, true]) c3_c3_c87 c3_c3_c88
private theorem c3_c3_s90 : (c3_c3_bt.goRev [false, true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, true, true, true]) c3_c3_s86 c3_c3_s89
private theorem c3_c3_c91 : (c3_c3_bt.goRev [false, false, true, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c92 : (c3_c3_bt.goRev [true, false, true, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s93 : (c3_c3_bt.goRev [false, true, true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [false, true, true, true, true, true]) c3_c3_c91 c3_c3_c92
private theorem c3_c3_c94 : (c3_c3_bt.goRev [false, true, true, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c95 : (c3_c3_bt.goRev [false, true, true, true, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_c96 : (c3_c3_bt.goRev [true, true, true, true, true, true, true, true]).check c3_c3_pred = true := by decide +kernel
private theorem c3_c3_s97 : (c3_c3_bt.goRev [true, true, true, true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true, true, true, true, true]) c3_c3_c95 c3_c3_c96
private theorem c3_c3_s98 : (c3_c3_bt.goRev [true, true, true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true, true, true, true]) c3_c3_c94 c3_c3_s97
private theorem c3_c3_s99 : (c3_c3_bt.goRev [true, true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true, true, true]) c3_c3_s93 c3_c3_s98
private theorem c3_c3_s100 : (c3_c3_bt.goRev [true, true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true, true]) c3_c3_s90 c3_c3_s99
private theorem c3_c3_s101 : (c3_c3_bt.goRev [true, true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true, true]) c3_c3_s83 c3_c3_s100
private theorem c3_c3_s102 : (c3_c3_bt.goRev [true, true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true, true]) c3_c3_s72 c3_c3_s101
private theorem c3_c3_s103 : (c3_c3_bt.goRev [true]).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev [true]) c3_c3_s51 c3_c3_s102
private theorem c3_c3_s104 : (c3_c3_bt.goRev []).check c3_c3_pred = true := BoxTree2D.check_of_lr c3_c3_pred (c3_c3_bt.goRev []) c3_c3_s32 c3_c3_s103
theorem cert_cell3_s1case3_leaf : c3_c3_bt.check c3_c3_pred = true := c3_c3_s104

end MflConj39RegimeIIILeafCertsCell3
