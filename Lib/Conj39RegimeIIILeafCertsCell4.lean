import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell4

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell4

theorem cert_cell4_bridgeOk : cellBridgeOk MflConj39RegimeIIICell4.cellParams (bOfInterval 13 100 29 200) true 71 100 37 50 13 100 29 200 = true := by decide +kernel

private def c4_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell4.treeS3Trap0⟩
private def c4_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell4.cp 0 MflConj39RegimeIIICell4.cp.rLo MflConj39RegimeIIICell4.cp.rHi
private theorem c4_s3_0_c0 : (c4_s3_0_bt.goRev []).check c4_s3_0_pred = true := by decide +kernel
theorem cert_cell4_s3_trap0_leaf : c4_s3_0_bt.check c4_s3_0_pred = true := c4_s3_0_c0

private def c4_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell4.treeS3Trap1⟩
private def c4_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell4.cp 1 MflConj39RegimeIIICell4.cp.rLo MflConj39RegimeIIICell4.cp.rHi
private theorem c4_s3_1_c0 : (c4_s3_1_bt.goRev [false]).check c4_s3_1_pred = true := by decide +kernel
private theorem c4_s3_1_c1 : (c4_s3_1_bt.goRev [true]).check c4_s3_1_pred = true := by decide +kernel
private theorem c4_s3_1_s2 : (c4_s3_1_bt.goRev []).check c4_s3_1_pred = true := BoxTree2D.check_of_lr c4_s3_1_pred (c4_s3_1_bt.goRev []) c4_s3_1_c0 c4_s3_1_c1
theorem cert_cell4_s3_trap1_leaf : c4_s3_1_bt.check c4_s3_1_pred = true := c4_s3_1_s2

private def c4_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell4.treeS3Trap2⟩
private def c4_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell4.cp 2 MflConj39RegimeIIICell4.cp.rLo MflConj39RegimeIIICell4.cp.rHi
private theorem c4_s3_2_c0 : (c4_s3_2_bt.goRev [false]).check c4_s3_2_pred = true := by decide +kernel
private theorem c4_s3_2_c1 : (c4_s3_2_bt.goRev [false, true]).check c4_s3_2_pred = true := by decide +kernel
private theorem c4_s3_2_c2 : (c4_s3_2_bt.goRev [false, true, true]).check c4_s3_2_pred = true := by decide +kernel
private theorem c4_s3_2_c3 : (c4_s3_2_bt.goRev [true, true, true]).check c4_s3_2_pred = true := by decide +kernel
private theorem c4_s3_2_s4 : (c4_s3_2_bt.goRev [true, true]).check c4_s3_2_pred = true := BoxTree2D.check_of_lr c4_s3_2_pred (c4_s3_2_bt.goRev [true, true]) c4_s3_2_c2 c4_s3_2_c3
private theorem c4_s3_2_s5 : (c4_s3_2_bt.goRev [true]).check c4_s3_2_pred = true := BoxTree2D.check_of_lr c4_s3_2_pred (c4_s3_2_bt.goRev [true]) c4_s3_2_c1 c4_s3_2_s4
private theorem c4_s3_2_s6 : (c4_s3_2_bt.goRev []).check c4_s3_2_pred = true := BoxTree2D.check_of_lr c4_s3_2_pred (c4_s3_2_bt.goRev []) c4_s3_2_c0 c4_s3_2_s5
theorem cert_cell4_s3_trap2_leaf : c4_s3_2_bt.check c4_s3_2_pred = true := c4_s3_2_s6

private def c4_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell4.treeS3Trap3⟩
private def c4_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell4.cp 3 MflConj39RegimeIIICell4.cp.rLo MflConj39RegimeIIICell4.cp.rHi
private theorem c4_s3_3_c0 : (c4_s3_3_bt.goRev [false, false, false]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c1 : (c4_s3_3_bt.goRev [false, true, false, false]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c2 : (c4_s3_3_bt.goRev [true, true, false, false]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_s3 : (c4_s3_3_bt.goRev [true, false, false]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, false, false]) c4_s3_3_c1 c4_s3_3_c2
private theorem c4_s3_3_s4 : (c4_s3_3_bt.goRev [false, false]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [false, false]) c4_s3_3_c0 c4_s3_3_s3
private theorem c4_s3_3_c5 : (c4_s3_3_bt.goRev [false, true, false]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c6 : (c4_s3_3_bt.goRev [false, true, true, false]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c7 : (c4_s3_3_bt.goRev [true, true, true, false]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_s8 : (c4_s3_3_bt.goRev [true, true, false]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, true, false]) c4_s3_3_c6 c4_s3_3_c7
private theorem c4_s3_3_s9 : (c4_s3_3_bt.goRev [true, false]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, false]) c4_s3_3_c5 c4_s3_3_s8
private theorem c4_s3_3_s10 : (c4_s3_3_bt.goRev [false]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [false]) c4_s3_3_s4 c4_s3_3_s9
private theorem c4_s3_3_c11 : (c4_s3_3_bt.goRev [false, false, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c12 : (c4_s3_3_bt.goRev [false, true, false, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c13 : (c4_s3_3_bt.goRev [true, true, false, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_s14 : (c4_s3_3_bt.goRev [true, false, true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, false, true]) c4_s3_3_c12 c4_s3_3_c13
private theorem c4_s3_3_s15 : (c4_s3_3_bt.goRev [false, true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [false, true]) c4_s3_3_c11 c4_s3_3_s14
private theorem c4_s3_3_c16 : (c4_s3_3_bt.goRev [false, false, true, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c17 : (c4_s3_3_bt.goRev [false, true, false, true, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c18 : (c4_s3_3_bt.goRev [true, true, false, true, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_s19 : (c4_s3_3_bt.goRev [true, false, true, true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, false, true, true]) c4_s3_3_c17 c4_s3_3_c18
private theorem c4_s3_3_s20 : (c4_s3_3_bt.goRev [false, true, true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [false, true, true]) c4_s3_3_c16 c4_s3_3_s19
private theorem c4_s3_3_c21 : (c4_s3_3_bt.goRev [false, true, true, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c22 : (c4_s3_3_bt.goRev [false, true, true, true, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_c23 : (c4_s3_3_bt.goRev [true, true, true, true, true]).check c4_s3_3_pred = true := by decide +kernel
private theorem c4_s3_3_s24 : (c4_s3_3_bt.goRev [true, true, true, true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, true, true, true]) c4_s3_3_c22 c4_s3_3_c23
private theorem c4_s3_3_s25 : (c4_s3_3_bt.goRev [true, true, true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, true, true]) c4_s3_3_c21 c4_s3_3_s24
private theorem c4_s3_3_s26 : (c4_s3_3_bt.goRev [true, true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true, true]) c4_s3_3_s20 c4_s3_3_s25
private theorem c4_s3_3_s27 : (c4_s3_3_bt.goRev [true]).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev [true]) c4_s3_3_s15 c4_s3_3_s26
private theorem c4_s3_3_s28 : (c4_s3_3_bt.goRev []).check c4_s3_3_pred = true := BoxTree2D.check_of_lr c4_s3_3_pred (c4_s3_3_bt.goRev []) c4_s3_3_s10 c4_s3_3_s27
theorem cert_cell4_s3_trap3_leaf : c4_s3_3_bt.check c4_s3_3_pred = true := c4_s3_3_s28

private def c4_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell4.treeS3Trap4⟩
private def c4_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell4.cp 4 MflConj39RegimeIIICell4.cp.rLo MflConj39RegimeIIICell4.cp.rHi
private theorem c4_s3_4_c0 : (c4_s3_4_bt.goRev [false, false]).check c4_s3_4_pred = true := by decide +kernel
private theorem c4_s3_4_c1 : (c4_s3_4_bt.goRev [true, false]).check c4_s3_4_pred = true := by decide +kernel
private theorem c4_s3_4_s2 : (c4_s3_4_bt.goRev [false]).check c4_s3_4_pred = true := BoxTree2D.check_of_lr c4_s3_4_pred (c4_s3_4_bt.goRev [false]) c4_s3_4_c0 c4_s3_4_c1
private theorem c4_s3_4_c3 : (c4_s3_4_bt.goRev [true]).check c4_s3_4_pred = true := by decide +kernel
private theorem c4_s3_4_s4 : (c4_s3_4_bt.goRev []).check c4_s3_4_pred = true := BoxTree2D.check_of_lr c4_s3_4_pred (c4_s3_4_bt.goRev []) c4_s3_4_s2 c4_s3_4_c3
theorem cert_cell4_s3_trap4_leaf : c4_s3_4_bt.check c4_s3_4_pred = true := c4_s3_4_s4

private def c4_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell4.treeS1Case1⟩
private def c4_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell4.cp (bOfInterval 13 100 29 200) 1
private theorem c4_c1_c0 : (c4_c1_bt.goRev [false, false]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c1 : (c4_c1_bt.goRev [false, true, false]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c2 : (c4_c1_bt.goRev [false, true, true, false]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c3 : (c4_c1_bt.goRev [false, true, true, true, false]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c4 : (c4_c1_bt.goRev [true, true, true, true, false]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s5 : (c4_c1_bt.goRev [true, true, true, false]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, false]) c4_c1_c3 c4_c1_c4
private theorem c4_c1_s6 : (c4_c1_bt.goRev [true, true, false]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, false]) c4_c1_c2 c4_c1_s5
private theorem c4_c1_s7 : (c4_c1_bt.goRev [true, false]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false]) c4_c1_c1 c4_c1_s6
private theorem c4_c1_s8 : (c4_c1_bt.goRev [false]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false]) c4_c1_c0 c4_c1_s7
private theorem c4_c1_c9 : (c4_c1_bt.goRev [false, false, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c10 : (c4_c1_bt.goRev [false, true, false, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c11 : (c4_c1_bt.goRev [false, true, true, false, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c12 : (c4_c1_bt.goRev [false, true, true, true, false, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c13 : (c4_c1_bt.goRev [false, true, true, true, true, false, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c14 : (c4_c1_bt.goRev [true, true, true, true, true, false, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s15 : (c4_c1_bt.goRev [true, true, true, true, false, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, true, false, true]) c4_c1_c13 c4_c1_c14
private theorem c4_c1_s16 : (c4_c1_bt.goRev [true, true, true, false, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, false, true]) c4_c1_c12 c4_c1_s15
private theorem c4_c1_s17 : (c4_c1_bt.goRev [true, true, false, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, false, true]) c4_c1_c11 c4_c1_s16
private theorem c4_c1_s18 : (c4_c1_bt.goRev [true, false, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, true]) c4_c1_c10 c4_c1_s17
private theorem c4_c1_s19 : (c4_c1_bt.goRev [false, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, true]) c4_c1_c9 c4_c1_s18
private theorem c4_c1_c20 : (c4_c1_bt.goRev [false, false, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c21 : (c4_c1_bt.goRev [false, true, false, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c22 : (c4_c1_bt.goRev [true, true, false, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s23 : (c4_c1_bt.goRev [true, false, false, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, false, true, true]) c4_c1_c21 c4_c1_c22
private theorem c4_c1_s24 : (c4_c1_bt.goRev [false, false, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, false, true, true]) c4_c1_c20 c4_c1_s23
private theorem c4_c1_c25 : (c4_c1_bt.goRev [false, false, true, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c26 : (c4_c1_bt.goRev [true, false, true, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s27 : (c4_c1_bt.goRev [false, true, false, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, true, false, true, true]) c4_c1_c25 c4_c1_c26
private theorem c4_c1_c28 : (c4_c1_bt.goRev [false, true, true, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c29 : (c4_c1_bt.goRev [false, true, true, true, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c30 : (c4_c1_bt.goRev [true, true, true, true, false, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s31 : (c4_c1_bt.goRev [true, true, true, false, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, false, true, true]) c4_c1_c29 c4_c1_c30
private theorem c4_c1_s32 : (c4_c1_bt.goRev [true, true, false, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, false, true, true]) c4_c1_c28 c4_c1_s31
private theorem c4_c1_s33 : (c4_c1_bt.goRev [true, false, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, true, true]) c4_c1_s27 c4_c1_s32
private theorem c4_c1_s34 : (c4_c1_bt.goRev [false, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, true, true]) c4_c1_s24 c4_c1_s33
private theorem c4_c1_c35 : (c4_c1_bt.goRev [false, false, false, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c36 : (c4_c1_bt.goRev [false, true, false, false, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c37 : (c4_c1_bt.goRev [true, true, false, false, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s38 : (c4_c1_bt.goRev [true, false, false, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, false, true, true, true]) c4_c1_c36 c4_c1_c37
private theorem c4_c1_s39 : (c4_c1_bt.goRev [false, false, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, false, true, true, true]) c4_c1_c35 c4_c1_s38
private theorem c4_c1_c40 : (c4_c1_bt.goRev [false, true, false, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c41 : (c4_c1_bt.goRev [false, true, true, false, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c42 : (c4_c1_bt.goRev [true, true, true, false, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s43 : (c4_c1_bt.goRev [true, true, false, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, false, true, true, true]) c4_c1_c41 c4_c1_c42
private theorem c4_c1_s44 : (c4_c1_bt.goRev [true, false, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, true, true, true]) c4_c1_c40 c4_c1_s43
private theorem c4_c1_s45 : (c4_c1_bt.goRev [false, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, true, true, true]) c4_c1_s39 c4_c1_s44
private theorem c4_c1_c46 : (c4_c1_bt.goRev [false, false, false, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c47 : (c4_c1_bt.goRev [true, false, false, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s48 : (c4_c1_bt.goRev [false, false, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, false, true, true, true, true]) c4_c1_c46 c4_c1_c47
private theorem c4_c1_c49 : (c4_c1_bt.goRev [false, true, false, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c50 : (c4_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c51 : (c4_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s52 : (c4_c1_bt.goRev [true, true, false, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, false, true, true, true, true]) c4_c1_c50 c4_c1_c51
private theorem c4_c1_s53 : (c4_c1_bt.goRev [true, false, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, true, true, true, true]) c4_c1_c49 c4_c1_s52
private theorem c4_c1_s54 : (c4_c1_bt.goRev [false, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, true, true, true, true]) c4_c1_s48 c4_c1_s53
private theorem c4_c1_c55 : (c4_c1_bt.goRev [false, false, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c56 : (c4_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c57 : (c4_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s58 : (c4_c1_bt.goRev [true, false, true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, true, true, true, true, true]) c4_c1_c56 c4_c1_c57
private theorem c4_c1_s59 : (c4_c1_bt.goRev [false, true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, true, true, true, true, true]) c4_c1_c55 c4_c1_s58
private theorem c4_c1_c60 : (c4_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c61 : (c4_c1_bt.goRev [false, true, false, true, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c62 : (c4_c1_bt.goRev [true, true, false, true, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s63 : (c4_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, false, true, true, true, true, true, true]) c4_c1_c61 c4_c1_c62
private theorem c4_c1_s64 : (c4_c1_bt.goRev [false, true, true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [false, true, true, true, true, true, true]) c4_c1_c60 c4_c1_s63
private theorem c4_c1_c65 : (c4_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c66 : (c4_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_c67 : (c4_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c4_c1_pred = true := by decide +kernel
private theorem c4_c1_s68 : (c4_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, true, true, true, true, true]) c4_c1_c66 c4_c1_c67
private theorem c4_c1_s69 : (c4_c1_bt.goRev [true, true, true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, true, true, true, true]) c4_c1_c65 c4_c1_s68
private theorem c4_c1_s70 : (c4_c1_bt.goRev [true, true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, true, true, true]) c4_c1_s64 c4_c1_s69
private theorem c4_c1_s71 : (c4_c1_bt.goRev [true, true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, true, true]) c4_c1_s59 c4_c1_s70
private theorem c4_c1_s72 : (c4_c1_bt.goRev [true, true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true, true]) c4_c1_s54 c4_c1_s71
private theorem c4_c1_s73 : (c4_c1_bt.goRev [true, true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true, true]) c4_c1_s45 c4_c1_s72
private theorem c4_c1_s74 : (c4_c1_bt.goRev [true, true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true, true]) c4_c1_s34 c4_c1_s73
private theorem c4_c1_s75 : (c4_c1_bt.goRev [true]).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev [true]) c4_c1_s19 c4_c1_s74
private theorem c4_c1_s76 : (c4_c1_bt.goRev []).check c4_c1_pred = true := BoxTree2D.check_of_lr c4_c1_pred (c4_c1_bt.goRev []) c4_c1_s8 c4_c1_s75
theorem cert_cell4_s1case1_leaf : c4_c1_bt.check c4_c1_pred = true := c4_c1_s76

private def c4_c2_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell4.treeS1Case2⟩
private def c4_c2_pred : Ball48 → Ball48 → Bool := fun u v => case2FastLeafPred MflConj39RegimeIIICell4.cp 1 u v (bOfInterval 13 100 29 200)
private theorem c4_c2_c0 : (c4_c2_bt.goRev [false, false, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c1 : (c4_c2_bt.goRev [false, true, false, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c2 : (c4_c2_bt.goRev [true, true, false, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s3 : (c4_c2_bt.goRev [true, false, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, false]) c4_c2_c1 c4_c2_c2
private theorem c4_c2_s4 : (c4_c2_bt.goRev [false, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, false]) c4_c2_c0 c4_c2_s3
private theorem c4_c2_c5 : (c4_c2_bt.goRev [false, false, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c6 : (c4_c2_bt.goRev [false, true, false, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c7 : (c4_c2_bt.goRev [true, true, false, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s8 : (c4_c2_bt.goRev [true, false, true, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, true, false]) c4_c2_c6 c4_c2_c7
private theorem c4_c2_s9 : (c4_c2_bt.goRev [false, true, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, false]) c4_c2_c5 c4_c2_s8
private theorem c4_c2_c10 : (c4_c2_bt.goRev [false, true, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c11 : (c4_c2_bt.goRev [false, false, true, true, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c12 : (c4_c2_bt.goRev [true, false, true, true, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s13 : (c4_c2_bt.goRev [false, true, true, true, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true, true, false]) c4_c2_c11 c4_c2_c12
private theorem c4_c2_c14 : (c4_c2_bt.goRev [false, true, true, true, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c15 : (c4_c2_bt.goRev [true, true, true, true, true, false]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s16 : (c4_c2_bt.goRev [true, true, true, true, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, true, false]) c4_c2_c14 c4_c2_c15
private theorem c4_c2_s17 : (c4_c2_bt.goRev [true, true, true, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, false]) c4_c2_s13 c4_c2_s16
private theorem c4_c2_s18 : (c4_c2_bt.goRev [true, true, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, false]) c4_c2_c10 c4_c2_s17
private theorem c4_c2_s19 : (c4_c2_bt.goRev [true, false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false]) c4_c2_s9 c4_c2_s18
private theorem c4_c2_s20 : (c4_c2_bt.goRev [false]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false]) c4_c2_s4 c4_c2_s19
private theorem c4_c2_c21 : (c4_c2_bt.goRev [false, false, false, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c22 : (c4_c2_bt.goRev [true, false, false, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s23 : (c4_c2_bt.goRev [false, false, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, false, true]) c4_c2_c21 c4_c2_c22
private theorem c4_c2_c24 : (c4_c2_bt.goRev [false, true, false, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c25 : (c4_c2_bt.goRev [true, true, false, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s26 : (c4_c2_bt.goRev [true, false, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, true]) c4_c2_c24 c4_c2_c25
private theorem c4_c2_s27 : (c4_c2_bt.goRev [false, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true]) c4_c2_s23 c4_c2_s26
private theorem c4_c2_c28 : (c4_c2_bt.goRev [false, false, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c29 : (c4_c2_bt.goRev [true, false, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s30 : (c4_c2_bt.goRev [false, false, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, false, true, true]) c4_c2_c28 c4_c2_c29
private theorem c4_c2_c31 : (c4_c2_bt.goRev [false, false, true, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c32 : (c4_c2_bt.goRev [true, false, true, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s33 : (c4_c2_bt.goRev [false, true, false, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, false, true, true]) c4_c2_c31 c4_c2_c32
private theorem c4_c2_c34 : (c4_c2_bt.goRev [false, false, true, true, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c35 : (c4_c2_bt.goRev [true, false, true, true, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s36 : (c4_c2_bt.goRev [false, true, true, false, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true, false, true, true]) c4_c2_c34 c4_c2_c35
private theorem c4_c2_c37 : (c4_c2_bt.goRev [false, true, true, true, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c38 : (c4_c2_bt.goRev [true, true, true, true, false, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s39 : (c4_c2_bt.goRev [true, true, true, false, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, false, true, true]) c4_c2_c37 c4_c2_c38
private theorem c4_c2_s40 : (c4_c2_bt.goRev [true, true, false, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, false, true, true]) c4_c2_s36 c4_c2_s39
private theorem c4_c2_s41 : (c4_c2_bt.goRev [true, false, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, true, true]) c4_c2_s33 c4_c2_s40
private theorem c4_c2_s42 : (c4_c2_bt.goRev [false, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true]) c4_c2_s30 c4_c2_s41
private theorem c4_c2_c43 : (c4_c2_bt.goRev [false, false, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c44 : (c4_c2_bt.goRev [false, true, false, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c45 : (c4_c2_bt.goRev [true, true, false, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s46 : (c4_c2_bt.goRev [true, false, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, true, true, true]) c4_c2_c44 c4_c2_c45
private theorem c4_c2_s47 : (c4_c2_bt.goRev [false, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true, true]) c4_c2_c43 c4_c2_s46
private theorem c4_c2_c48 : (c4_c2_bt.goRev [false, false, false, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c49 : (c4_c2_bt.goRev [true, false, false, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s50 : (c4_c2_bt.goRev [false, false, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, false, true, true, true, true]) c4_c2_c48 c4_c2_c49
private theorem c4_c2_c51 : (c4_c2_bt.goRev [false, true, false, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c52 : (c4_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c53 : (c4_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s54 : (c4_c2_bt.goRev [true, true, false, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, false, true, true, true, true]) c4_c2_c52 c4_c2_c53
private theorem c4_c2_s55 : (c4_c2_bt.goRev [true, false, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, true, true, true, true]) c4_c2_c51 c4_c2_s54
private theorem c4_c2_s56 : (c4_c2_bt.goRev [false, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true, true, true]) c4_c2_s50 c4_c2_s55
private theorem c4_c2_c57 : (c4_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c58 : (c4_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s59 : (c4_c2_bt.goRev [false, false, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, false, true, true, true, true, true]) c4_c2_c57 c4_c2_c58
private theorem c4_c2_c60 : (c4_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c61 : (c4_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s62 : (c4_c2_bt.goRev [true, false, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, true, true, true, true, true]) c4_c2_c60 c4_c2_c61
private theorem c4_c2_s63 : (c4_c2_bt.goRev [false, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true, true, true, true]) c4_c2_s59 c4_c2_s62
private theorem c4_c2_c64 : (c4_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c65 : (c4_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c66 : (c4_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s67 : (c4_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, false, true, true, true, true, true, true]) c4_c2_c65 c4_c2_c66
private theorem c4_c2_s68 : (c4_c2_bt.goRev [false, true, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true, true, true, true, true]) c4_c2_c64 c4_c2_s67
private theorem c4_c2_c69 : (c4_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c70 : (c4_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s71 : (c4_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [false, true, true, true, true, true, true, true]) c4_c2_c69 c4_c2_c70
private theorem c4_c2_c72 : (c4_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_c73 : (c4_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c4_c2_pred = true := by decide +kernel
private theorem c4_c2_s74 : (c4_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, true, true, true, true, true]) c4_c2_c72 c4_c2_c73
private theorem c4_c2_s75 : (c4_c2_bt.goRev [true, true, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, true, true, true, true]) c4_c2_s71 c4_c2_s74
private theorem c4_c2_s76 : (c4_c2_bt.goRev [true, true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, true, true, true]) c4_c2_s68 c4_c2_s75
private theorem c4_c2_s77 : (c4_c2_bt.goRev [true, true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, true, true]) c4_c2_s63 c4_c2_s76
private theorem c4_c2_s78 : (c4_c2_bt.goRev [true, true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true, true]) c4_c2_s56 c4_c2_s77
private theorem c4_c2_s79 : (c4_c2_bt.goRev [true, true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true, true]) c4_c2_s47 c4_c2_s78
private theorem c4_c2_s80 : (c4_c2_bt.goRev [true, true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true, true]) c4_c2_s42 c4_c2_s79
private theorem c4_c2_s81 : (c4_c2_bt.goRev [true]).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev [true]) c4_c2_s27 c4_c2_s80
private theorem c4_c2_s82 : (c4_c2_bt.goRev []).check c4_c2_pred = true := BoxTree2D.check_of_lr c4_c2_pred (c4_c2_bt.goRev []) c4_c2_s20 c4_c2_s81
theorem cert_cell4_s1case2_leaf : c4_c2_bt.check c4_c2_pred = true := c4_c2_s82

private def c4_c3_bt : BoxTree2D := ⟨0, 1, 19, 32, 0, 1, 19, 32, MflConj39RegimeIIICell4.treeS1Case3⟩
private def c4_c3_pred : Ball48 → Ball48 → Bool := fun u v => case3FastLeafPred MflConj39RegimeIIICell4.cp 20 u v (bOfInterval 13 100 29 200)
private theorem c4_c3_c0 : (c4_c3_bt.goRev [false, false, false, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c1 : (c4_c3_bt.goRev [true, false, false, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s2 : (c4_c3_bt.goRev [false, false, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, false, false]) c4_c3_c0 c4_c3_c1
private theorem c4_c3_c3 : (c4_c3_bt.goRev [false, true, false, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c4 : (c4_c3_bt.goRev [false, true, true, false, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c5 : (c4_c3_bt.goRev [true, true, true, false, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s6 : (c4_c3_bt.goRev [true, true, false, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, false, false]) c4_c3_c4 c4_c3_c5
private theorem c4_c3_s7 : (c4_c3_bt.goRev [true, false, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, false, false]) c4_c3_c3 c4_c3_s6
private theorem c4_c3_s8 : (c4_c3_bt.goRev [false, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, false]) c4_c3_s2 c4_c3_s7
private theorem c4_c3_c9 : (c4_c3_bt.goRev [false, false, true, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c10 : (c4_c3_bt.goRev [true, false, true, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s11 : (c4_c3_bt.goRev [false, true, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, true, false]) c4_c3_c9 c4_c3_c10
private theorem c4_c3_c12 : (c4_c3_bt.goRev [false, false, true, true, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c13 : (c4_c3_bt.goRev [true, false, true, true, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s14 : (c4_c3_bt.goRev [false, true, true, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, true, true, false]) c4_c3_c12 c4_c3_c13
private theorem c4_c3_c15 : (c4_c3_bt.goRev [false, true, true, true, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c16 : (c4_c3_bt.goRev [true, true, true, true, false]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s17 : (c4_c3_bt.goRev [true, true, true, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, true, false]) c4_c3_c15 c4_c3_c16
private theorem c4_c3_s18 : (c4_c3_bt.goRev [true, true, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, false]) c4_c3_s14 c4_c3_s17
private theorem c4_c3_s19 : (c4_c3_bt.goRev [true, false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, false]) c4_c3_s11 c4_c3_s18
private theorem c4_c3_s20 : (c4_c3_bt.goRev [false]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false]) c4_c3_s8 c4_c3_s19
private theorem c4_c3_c21 : (c4_c3_bt.goRev [false, false, false, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c22 : (c4_c3_bt.goRev [true, false, false, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s23 : (c4_c3_bt.goRev [false, false, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, false, true]) c4_c3_c21 c4_c3_c22
private theorem c4_c3_c24 : (c4_c3_bt.goRev [false, true, false, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c25 : (c4_c3_bt.goRev [true, true, false, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s26 : (c4_c3_bt.goRev [true, false, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, false, true]) c4_c3_c24 c4_c3_c25
private theorem c4_c3_s27 : (c4_c3_bt.goRev [false, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, true]) c4_c3_s23 c4_c3_s26
private theorem c4_c3_c28 : (c4_c3_bt.goRev [false, false, false, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c29 : (c4_c3_bt.goRev [true, false, false, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s30 : (c4_c3_bt.goRev [false, false, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, false, true, true]) c4_c3_c28 c4_c3_c29
private theorem c4_c3_c31 : (c4_c3_bt.goRev [false, true, false, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c32 : (c4_c3_bt.goRev [false, true, true, false, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c33 : (c4_c3_bt.goRev [true, true, true, false, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s34 : (c4_c3_bt.goRev [true, true, false, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, false, true, true]) c4_c3_c32 c4_c3_c33
private theorem c4_c3_s35 : (c4_c3_bt.goRev [true, false, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, false, true, true]) c4_c3_c31 c4_c3_s34
private theorem c4_c3_s36 : (c4_c3_bt.goRev [false, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, true, true]) c4_c3_s30 c4_c3_s35
private theorem c4_c3_c37 : (c4_c3_bt.goRev [false, false, true, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c38 : (c4_c3_bt.goRev [true, false, true, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s39 : (c4_c3_bt.goRev [false, true, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, true, true, true]) c4_c3_c37 c4_c3_c38
private theorem c4_c3_c40 : (c4_c3_bt.goRev [false, false, true, true, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c41 : (c4_c3_bt.goRev [true, false, true, true, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s42 : (c4_c3_bt.goRev [false, true, true, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [false, true, true, true, true]) c4_c3_c40 c4_c3_c41
private theorem c4_c3_c43 : (c4_c3_bt.goRev [false, true, true, true, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c44 : (c4_c3_bt.goRev [false, true, true, true, true, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_c45 : (c4_c3_bt.goRev [true, true, true, true, true, true, true]).check c4_c3_pred = true := by decide +kernel
private theorem c4_c3_s46 : (c4_c3_bt.goRev [true, true, true, true, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, true, true, true, true]) c4_c3_c44 c4_c3_c45
private theorem c4_c3_s47 : (c4_c3_bt.goRev [true, true, true, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, true, true, true]) c4_c3_c43 c4_c3_s46
private theorem c4_c3_s48 : (c4_c3_bt.goRev [true, true, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, true, true]) c4_c3_s42 c4_c3_s47
private theorem c4_c3_s49 : (c4_c3_bt.goRev [true, true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true, true]) c4_c3_s39 c4_c3_s48
private theorem c4_c3_s50 : (c4_c3_bt.goRev [true, true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true, true]) c4_c3_s36 c4_c3_s49
private theorem c4_c3_s51 : (c4_c3_bt.goRev [true]).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev [true]) c4_c3_s27 c4_c3_s50
private theorem c4_c3_s52 : (c4_c3_bt.goRev []).check c4_c3_pred = true := BoxTree2D.check_of_lr c4_c3_pred (c4_c3_bt.goRev []) c4_c3_s20 c4_c3_s51
theorem cert_cell4_s1case3_leaf : c4_c3_bt.check c4_c3_pred = true := c4_c3_s52

end MflConj39RegimeIIILeafCertsCell4
