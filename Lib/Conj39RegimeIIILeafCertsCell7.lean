import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell7

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell7

theorem cert_cell7_bridgeOk : cellBridgeOk MflConj39RegimeIIICell7.cellParams (bOfInterval 1 20 9 100) true 41 50 9 10 1 20 9 100 = true := by decide +kernel

private def c7_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell7.treeS3Trap0⟩
private def c7_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell7.cp 0 MflConj39RegimeIIICell7.cp.rLo MflConj39RegimeIIICell7.cp.rHi
private theorem c7_s3_0_c0 : (c7_s3_0_bt.goRev []).check c7_s3_0_pred = true := by decide +kernel
theorem cert_cell7_s3_trap0_leaf : c7_s3_0_bt.check c7_s3_0_pred = true := c7_s3_0_c0

private def c7_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell7.treeS3Trap1⟩
private def c7_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell7.cp 1 MflConj39RegimeIIICell7.cp.rLo MflConj39RegimeIIICell7.cp.rHi
private theorem c7_s3_1_c0 : (c7_s3_1_bt.goRev [false]).check c7_s3_1_pred = true := by decide +kernel
private theorem c7_s3_1_c1 : (c7_s3_1_bt.goRev [true]).check c7_s3_1_pred = true := by decide +kernel
private theorem c7_s3_1_s2 : (c7_s3_1_bt.goRev []).check c7_s3_1_pred = true := BoxTree2D.check_of_lr c7_s3_1_pred (c7_s3_1_bt.goRev []) c7_s3_1_c0 c7_s3_1_c1
theorem cert_cell7_s3_trap1_leaf : c7_s3_1_bt.check c7_s3_1_pred = true := c7_s3_1_s2

private def c7_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell7.treeS3Trap2⟩
private def c7_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell7.cp 2 MflConj39RegimeIIICell7.cp.rLo MflConj39RegimeIIICell7.cp.rHi
private theorem c7_s3_2_c0 : (c7_s3_2_bt.goRev [false, false, false]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_c1 : (c7_s3_2_bt.goRev [false, true, false, false]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_c2 : (c7_s3_2_bt.goRev [true, true, false, false]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_s3 : (c7_s3_2_bt.goRev [true, false, false]).check c7_s3_2_pred = true := BoxTree2D.check_of_lr c7_s3_2_pred (c7_s3_2_bt.goRev [true, false, false]) c7_s3_2_c1 c7_s3_2_c2
private theorem c7_s3_2_s4 : (c7_s3_2_bt.goRev [false, false]).check c7_s3_2_pred = true := BoxTree2D.check_of_lr c7_s3_2_pred (c7_s3_2_bt.goRev [false, false]) c7_s3_2_c0 c7_s3_2_s3
private theorem c7_s3_2_c5 : (c7_s3_2_bt.goRev [true, false]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_s6 : (c7_s3_2_bt.goRev [false]).check c7_s3_2_pred = true := BoxTree2D.check_of_lr c7_s3_2_pred (c7_s3_2_bt.goRev [false]) c7_s3_2_s4 c7_s3_2_c5
private theorem c7_s3_2_c7 : (c7_s3_2_bt.goRev [false, true]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_c8 : (c7_s3_2_bt.goRev [false, true, true]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_c9 : (c7_s3_2_bt.goRev [false, true, true, true]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_c10 : (c7_s3_2_bt.goRev [true, true, true, true]).check c7_s3_2_pred = true := by decide +kernel
private theorem c7_s3_2_s11 : (c7_s3_2_bt.goRev [true, true, true]).check c7_s3_2_pred = true := BoxTree2D.check_of_lr c7_s3_2_pred (c7_s3_2_bt.goRev [true, true, true]) c7_s3_2_c9 c7_s3_2_c10
private theorem c7_s3_2_s12 : (c7_s3_2_bt.goRev [true, true]).check c7_s3_2_pred = true := BoxTree2D.check_of_lr c7_s3_2_pred (c7_s3_2_bt.goRev [true, true]) c7_s3_2_c8 c7_s3_2_s11
private theorem c7_s3_2_s13 : (c7_s3_2_bt.goRev [true]).check c7_s3_2_pred = true := BoxTree2D.check_of_lr c7_s3_2_pred (c7_s3_2_bt.goRev [true]) c7_s3_2_c7 c7_s3_2_s12
private theorem c7_s3_2_s14 : (c7_s3_2_bt.goRev []).check c7_s3_2_pred = true := BoxTree2D.check_of_lr c7_s3_2_pred (c7_s3_2_bt.goRev []) c7_s3_2_s6 c7_s3_2_s13
theorem cert_cell7_s3_trap2_leaf : c7_s3_2_bt.check c7_s3_2_pred = true := c7_s3_2_s14

private def c7_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell7.treeS3Trap3⟩
private def c7_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell7.cp 3 MflConj39RegimeIIICell7.cp.rLo MflConj39RegimeIIICell7.cp.rHi
private theorem c7_s3_3_c0 : (c7_s3_3_bt.goRev [false, false]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_c1 : (c7_s3_3_bt.goRev [true, false]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_s2 : (c7_s3_3_bt.goRev [false]).check c7_s3_3_pred = true := BoxTree2D.check_of_lr c7_s3_3_pred (c7_s3_3_bt.goRev [false]) c7_s3_3_c0 c7_s3_3_c1
private theorem c7_s3_3_c3 : (c7_s3_3_bt.goRev [false, false, true]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_c4 : (c7_s3_3_bt.goRev [true, false, true]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_s5 : (c7_s3_3_bt.goRev [false, true]).check c7_s3_3_pred = true := BoxTree2D.check_of_lr c7_s3_3_pred (c7_s3_3_bt.goRev [false, true]) c7_s3_3_c3 c7_s3_3_c4
private theorem c7_s3_3_c6 : (c7_s3_3_bt.goRev [false, true, true]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_c7 : (c7_s3_3_bt.goRev [false, true, true, true]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_c8 : (c7_s3_3_bt.goRev [false, true, true, true, true]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_c9 : (c7_s3_3_bt.goRev [true, true, true, true, true]).check c7_s3_3_pred = true := by decide +kernel
private theorem c7_s3_3_s10 : (c7_s3_3_bt.goRev [true, true, true, true]).check c7_s3_3_pred = true := BoxTree2D.check_of_lr c7_s3_3_pred (c7_s3_3_bt.goRev [true, true, true, true]) c7_s3_3_c8 c7_s3_3_c9
private theorem c7_s3_3_s11 : (c7_s3_3_bt.goRev [true, true, true]).check c7_s3_3_pred = true := BoxTree2D.check_of_lr c7_s3_3_pred (c7_s3_3_bt.goRev [true, true, true]) c7_s3_3_c7 c7_s3_3_s10
private theorem c7_s3_3_s12 : (c7_s3_3_bt.goRev [true, true]).check c7_s3_3_pred = true := BoxTree2D.check_of_lr c7_s3_3_pred (c7_s3_3_bt.goRev [true, true]) c7_s3_3_c6 c7_s3_3_s11
private theorem c7_s3_3_s13 : (c7_s3_3_bt.goRev [true]).check c7_s3_3_pred = true := BoxTree2D.check_of_lr c7_s3_3_pred (c7_s3_3_bt.goRev [true]) c7_s3_3_s5 c7_s3_3_s12
private theorem c7_s3_3_s14 : (c7_s3_3_bt.goRev []).check c7_s3_3_pred = true := BoxTree2D.check_of_lr c7_s3_3_pred (c7_s3_3_bt.goRev []) c7_s3_3_s2 c7_s3_3_s13
theorem cert_cell7_s3_trap3_leaf : c7_s3_3_bt.check c7_s3_3_pred = true := c7_s3_3_s14

private def c7_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell7.treeS3Trap4⟩
private def c7_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell7.cp 4 MflConj39RegimeIIICell7.cp.rLo MflConj39RegimeIIICell7.cp.rHi
private theorem c7_s3_4_c0 : (c7_s3_4_bt.goRev []).check c7_s3_4_pred = true := by decide +kernel
theorem cert_cell7_s3_trap4_leaf : c7_s3_4_bt.check c7_s3_4_pred = true := c7_s3_4_c0

private def c7_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell7.treeS1Case1⟩
private def c7_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell7.cp (bOfInterval 1 20 9 100) 1
private theorem c7_c1_c0 : (c7_c1_bt.goRev [false, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c1 : (c7_c1_bt.goRev [false, false, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c2 : (c7_c1_bt.goRev [false, true, false, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c3 : (c7_c1_bt.goRev [true, true, false, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s4 : (c7_c1_bt.goRev [true, false, true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, true, false]) c7_c1_c2 c7_c1_c3
private theorem c7_c1_s5 : (c7_c1_bt.goRev [false, true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, false]) c7_c1_c1 c7_c1_s4
private theorem c7_c1_c6 : (c7_c1_bt.goRev [false, true, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c7 : (c7_c1_bt.goRev [false, false, true, true, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c8 : (c7_c1_bt.goRev [true, false, true, true, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s9 : (c7_c1_bt.goRev [false, true, true, true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, true, true, false]) c7_c1_c7 c7_c1_c8
private theorem c7_c1_c10 : (c7_c1_bt.goRev [false, true, true, true, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c11 : (c7_c1_bt.goRev [false, true, true, true, true, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c12 : (c7_c1_bt.goRev [true, true, true, true, true, true, false]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s13 : (c7_c1_bt.goRev [true, true, true, true, true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true, true, false]) c7_c1_c11 c7_c1_c12
private theorem c7_c1_s14 : (c7_c1_bt.goRev [true, true, true, true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true, false]) c7_c1_c10 c7_c1_s13
private theorem c7_c1_s15 : (c7_c1_bt.goRev [true, true, true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, false]) c7_c1_s9 c7_c1_s14
private theorem c7_c1_s16 : (c7_c1_bt.goRev [true, true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, false]) c7_c1_c6 c7_c1_s15
private theorem c7_c1_s17 : (c7_c1_bt.goRev [true, false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false]) c7_c1_s5 c7_c1_s16
private theorem c7_c1_s18 : (c7_c1_bt.goRev [false]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false]) c7_c1_c0 c7_c1_s17
private theorem c7_c1_c19 : (c7_c1_bt.goRev [false, false, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c20 : (c7_c1_bt.goRev [false, true, false, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c21 : (c7_c1_bt.goRev [false, true, true, false, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c22 : (c7_c1_bt.goRev [false, true, true, true, false, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c23 : (c7_c1_bt.goRev [true, true, true, true, false, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s24 : (c7_c1_bt.goRev [true, true, true, false, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, false, true]) c7_c1_c22 c7_c1_c23
private theorem c7_c1_s25 : (c7_c1_bt.goRev [true, true, false, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, false, true]) c7_c1_c21 c7_c1_s24
private theorem c7_c1_s26 : (c7_c1_bt.goRev [true, false, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, true]) c7_c1_c20 c7_c1_s25
private theorem c7_c1_s27 : (c7_c1_bt.goRev [false, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true]) c7_c1_c19 c7_c1_s26
private theorem c7_c1_c28 : (c7_c1_bt.goRev [false, false, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c29 : (c7_c1_bt.goRev [false, true, false, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c30 : (c7_c1_bt.goRev [true, true, false, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s31 : (c7_c1_bt.goRev [true, false, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, false, true, true]) c7_c1_c29 c7_c1_c30
private theorem c7_c1_s32 : (c7_c1_bt.goRev [false, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, false, true, true]) c7_c1_c28 c7_c1_s31
private theorem c7_c1_c33 : (c7_c1_bt.goRev [false, false, true, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c34 : (c7_c1_bt.goRev [false, true, false, true, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c35 : (c7_c1_bt.goRev [true, true, false, true, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s36 : (c7_c1_bt.goRev [true, false, true, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, true, false, true, true]) c7_c1_c34 c7_c1_c35
private theorem c7_c1_s37 : (c7_c1_bt.goRev [false, true, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, false, true, true]) c7_c1_c33 c7_c1_s36
private theorem c7_c1_c38 : (c7_c1_bt.goRev [false, true, true, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c39 : (c7_c1_bt.goRev [false, true, true, true, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c40 : (c7_c1_bt.goRev [false, true, true, true, true, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c41 : (c7_c1_bt.goRev [true, true, true, true, true, false, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s42 : (c7_c1_bt.goRev [true, true, true, true, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true, false, true, true]) c7_c1_c40 c7_c1_c41
private theorem c7_c1_s43 : (c7_c1_bt.goRev [true, true, true, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, false, true, true]) c7_c1_c39 c7_c1_s42
private theorem c7_c1_s44 : (c7_c1_bt.goRev [true, true, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, false, true, true]) c7_c1_c38 c7_c1_s43
private theorem c7_c1_s45 : (c7_c1_bt.goRev [true, false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, true, true]) c7_c1_s37 c7_c1_s44
private theorem c7_c1_s46 : (c7_c1_bt.goRev [false, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, true]) c7_c1_s32 c7_c1_s45
private theorem c7_c1_c47 : (c7_c1_bt.goRev [false, false, false, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c48 : (c7_c1_bt.goRev [false, true, false, false, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c49 : (c7_c1_bt.goRev [true, true, false, false, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s50 : (c7_c1_bt.goRev [true, false, false, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, false, true, true, true]) c7_c1_c48 c7_c1_c49
private theorem c7_c1_s51 : (c7_c1_bt.goRev [false, false, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, false, true, true, true]) c7_c1_c47 c7_c1_s50
private theorem c7_c1_c52 : (c7_c1_bt.goRev [false, true, false, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c53 : (c7_c1_bt.goRev [false, true, true, false, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c54 : (c7_c1_bt.goRev [true, true, true, false, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s55 : (c7_c1_bt.goRev [true, true, false, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, false, true, true, true]) c7_c1_c53 c7_c1_c54
private theorem c7_c1_s56 : (c7_c1_bt.goRev [true, false, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, true, true, true]) c7_c1_c52 c7_c1_s55
private theorem c7_c1_s57 : (c7_c1_bt.goRev [false, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, true, true]) c7_c1_s51 c7_c1_s56
private theorem c7_c1_c58 : (c7_c1_bt.goRev [false, false, false, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c59 : (c7_c1_bt.goRev [true, false, false, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s60 : (c7_c1_bt.goRev [false, false, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, false, true, true, true, true]) c7_c1_c58 c7_c1_c59
private theorem c7_c1_c61 : (c7_c1_bt.goRev [false, true, false, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c62 : (c7_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c63 : (c7_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s64 : (c7_c1_bt.goRev [true, true, false, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, false, true, true, true, true]) c7_c1_c62 c7_c1_c63
private theorem c7_c1_s65 : (c7_c1_bt.goRev [true, false, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, true, true, true, true]) c7_c1_c61 c7_c1_s64
private theorem c7_c1_s66 : (c7_c1_bt.goRev [false, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, true, true, true]) c7_c1_s60 c7_c1_s65
private theorem c7_c1_c67 : (c7_c1_bt.goRev [false, false, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c68 : (c7_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c69 : (c7_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s70 : (c7_c1_bt.goRev [true, false, true, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, false, true, true, true, true, true]) c7_c1_c68 c7_c1_c69
private theorem c7_c1_s71 : (c7_c1_bt.goRev [false, true, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, true, true, true, true]) c7_c1_c67 c7_c1_s70
private theorem c7_c1_c72 : (c7_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c73 : (c7_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s74 : (c7_c1_bt.goRev [false, true, true, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [false, true, true, true, true, true, true]) c7_c1_c72 c7_c1_c73
private theorem c7_c1_c75 : (c7_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c76 : (c7_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_c77 : (c7_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c7_c1_pred = true := by decide +kernel
private theorem c7_c1_s78 : (c7_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true, true, true, true, true]) c7_c1_c76 c7_c1_c77
private theorem c7_c1_s79 : (c7_c1_bt.goRev [true, true, true, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true, true, true, true]) c7_c1_c75 c7_c1_s78
private theorem c7_c1_s80 : (c7_c1_bt.goRev [true, true, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true, true, true]) c7_c1_s74 c7_c1_s79
private theorem c7_c1_s81 : (c7_c1_bt.goRev [true, true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true, true]) c7_c1_s71 c7_c1_s80
private theorem c7_c1_s82 : (c7_c1_bt.goRev [true, true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true, true]) c7_c1_s66 c7_c1_s81
private theorem c7_c1_s83 : (c7_c1_bt.goRev [true, true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true, true]) c7_c1_s57 c7_c1_s82
private theorem c7_c1_s84 : (c7_c1_bt.goRev [true, true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true, true]) c7_c1_s46 c7_c1_s83
private theorem c7_c1_s85 : (c7_c1_bt.goRev [true]).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev [true]) c7_c1_s27 c7_c1_s84
private theorem c7_c1_s86 : (c7_c1_bt.goRev []).check c7_c1_pred = true := BoxTree2D.check_of_lr c7_c1_pred (c7_c1_bt.goRev []) c7_c1_s18 c7_c1_s85
theorem cert_cell7_s1case1_leaf : c7_c1_bt.check c7_c1_pred = true := c7_c1_s86

private def c7_c2_bt : BoxTree3D := ⟨0, 1, 1, 1, 0, 1, 13, 16, 1, 20, 9, 100, MflConj39RegimeIIICell7.treeS1Case2⟩
private def c7_c2_pred : Ball48 → Ball48 → Ball48 → Bool := case2FastLeafPred MflConj39RegimeIIICell7.cp 1
private theorem c7_c2_c0 : (c7_c2_bt.goRev [false, false, false, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c1 : (c7_c2_bt.goRev [true, false, false, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s2 : (c7_c2_bt.goRev [false, false, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, false, false]) c7_c2_c0 c7_c2_c1
private theorem c7_c2_c3 : (c7_c2_bt.goRev [false, true, false, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c4 : (c7_c2_bt.goRev [true, true, false, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s5 : (c7_c2_bt.goRev [true, false, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, false]) c7_c2_c3 c7_c2_c4
private theorem c7_c2_s6 : (c7_c2_bt.goRev [false, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, false]) c7_c2_s2 c7_c2_s5
private theorem c7_c2_c7 : (c7_c2_bt.goRev [false, false, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c8 : (c7_c2_bt.goRev [true, false, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s9 : (c7_c2_bt.goRev [false, false, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, false, true, false]) c7_c2_c7 c7_c2_c8
private theorem c7_c2_c10 : (c7_c2_bt.goRev [false, false, true, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c11 : (c7_c2_bt.goRev [false, true, false, true, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c12 : (c7_c2_bt.goRev [true, true, false, true, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s13 : (c7_c2_bt.goRev [true, false, true, false, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, false, true, false]) c7_c2_c11 c7_c2_c12
private theorem c7_c2_s14 : (c7_c2_bt.goRev [false, true, false, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, false, true, false]) c7_c2_c10 c7_c2_s13
private theorem c7_c2_c15 : (c7_c2_bt.goRev [false, true, true, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c16 : (c7_c2_bt.goRev [false, true, true, true, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c17 : (c7_c2_bt.goRev [true, true, true, true, false, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s18 : (c7_c2_bt.goRev [true, true, true, false, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, false, true, false]) c7_c2_c16 c7_c2_c17
private theorem c7_c2_s19 : (c7_c2_bt.goRev [true, true, false, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, false, true, false]) c7_c2_c15 c7_c2_s18
private theorem c7_c2_s20 : (c7_c2_bt.goRev [true, false, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, false]) c7_c2_s14 c7_c2_s19
private theorem c7_c2_s21 : (c7_c2_bt.goRev [false, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, false]) c7_c2_s9 c7_c2_s20
private theorem c7_c2_c22 : (c7_c2_bt.goRev [false, false, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c23 : (c7_c2_bt.goRev [true, false, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s24 : (c7_c2_bt.goRev [false, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, false]) c7_c2_c22 c7_c2_c23
private theorem c7_c2_c25 : (c7_c2_bt.goRev [false, false, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c26 : (c7_c2_bt.goRev [false, true, false, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c27 : (c7_c2_bt.goRev [true, true, false, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s28 : (c7_c2_bt.goRev [true, false, true, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, true, true, false]) c7_c2_c26 c7_c2_c27
private theorem c7_c2_s29 : (c7_c2_bt.goRev [false, true, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true, false]) c7_c2_c25 c7_c2_s28
private theorem c7_c2_c30 : (c7_c2_bt.goRev [false, true, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c31 : (c7_c2_bt.goRev [false, false, true, true, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c32 : (c7_c2_bt.goRev [true, false, true, true, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s33 : (c7_c2_bt.goRev [false, true, true, true, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true, true, true, false]) c7_c2_c31 c7_c2_c32
private theorem c7_c2_c34 : (c7_c2_bt.goRev [false, true, true, true, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c35 : (c7_c2_bt.goRev [true, true, true, true, true, true, true, false]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s36 : (c7_c2_bt.goRev [true, true, true, true, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, true, true, false]) c7_c2_c34 c7_c2_c35
private theorem c7_c2_s37 : (c7_c2_bt.goRev [true, true, true, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, true, false]) c7_c2_s33 c7_c2_s36
private theorem c7_c2_s38 : (c7_c2_bt.goRev [true, true, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, false]) c7_c2_c30 c7_c2_s37
private theorem c7_c2_s39 : (c7_c2_bt.goRev [true, true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, false]) c7_c2_s29 c7_c2_s38
private theorem c7_c2_s40 : (c7_c2_bt.goRev [true, true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, false]) c7_c2_s24 c7_c2_s39
private theorem c7_c2_s41 : (c7_c2_bt.goRev [true, false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false]) c7_c2_s21 c7_c2_s40
private theorem c7_c2_s42 : (c7_c2_bt.goRev [false]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false]) c7_c2_s6 c7_c2_s41
private theorem c7_c2_c43 : (c7_c2_bt.goRev [false, false, false, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c44 : (c7_c2_bt.goRev [true, false, false, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s45 : (c7_c2_bt.goRev [false, false, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, false, true]) c7_c2_c43 c7_c2_c44
private theorem c7_c2_c46 : (c7_c2_bt.goRev [false, true, false, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c47 : (c7_c2_bt.goRev [true, true, false, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s48 : (c7_c2_bt.goRev [true, false, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true]) c7_c2_c46 c7_c2_c47
private theorem c7_c2_s49 : (c7_c2_bt.goRev [false, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true]) c7_c2_s45 c7_c2_s48
private theorem c7_c2_c50 : (c7_c2_bt.goRev [false, false, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c51 : (c7_c2_bt.goRev [false, true, false, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c52 : (c7_c2_bt.goRev [true, true, false, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s53 : (c7_c2_bt.goRev [true, false, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, false, true, true]) c7_c2_c51 c7_c2_c52
private theorem c7_c2_s54 : (c7_c2_bt.goRev [false, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, false, true, true]) c7_c2_c50 c7_c2_s53
private theorem c7_c2_c55 : (c7_c2_bt.goRev [false, false, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c56 : (c7_c2_bt.goRev [true, false, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s57 : (c7_c2_bt.goRev [false, true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, false, true, true]) c7_c2_c55 c7_c2_c56
private theorem c7_c2_c58 : (c7_c2_bt.goRev [false, false, true, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c59 : (c7_c2_bt.goRev [false, true, false, true, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c60 : (c7_c2_bt.goRev [true, true, false, true, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s61 : (c7_c2_bt.goRev [true, false, true, true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, true, false, true, true]) c7_c2_c59 c7_c2_c60
private theorem c7_c2_s62 : (c7_c2_bt.goRev [false, true, true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, false, true, true]) c7_c2_c58 c7_c2_s61
private theorem c7_c2_c63 : (c7_c2_bt.goRev [false, false, true, true, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c64 : (c7_c2_bt.goRev [true, false, true, true, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s65 : (c7_c2_bt.goRev [false, true, true, true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true, false, true, true]) c7_c2_c63 c7_c2_c64
private theorem c7_c2_c66 : (c7_c2_bt.goRev [false, true, true, true, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c67 : (c7_c2_bt.goRev [true, true, true, true, true, false, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s68 : (c7_c2_bt.goRev [true, true, true, true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, false, true, true]) c7_c2_c66 c7_c2_c67
private theorem c7_c2_s69 : (c7_c2_bt.goRev [true, true, true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, false, true, true]) c7_c2_s65 c7_c2_s68
private theorem c7_c2_s70 : (c7_c2_bt.goRev [true, true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, false, true, true]) c7_c2_s62 c7_c2_s69
private theorem c7_c2_s71 : (c7_c2_bt.goRev [true, false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, true]) c7_c2_s57 c7_c2_s70
private theorem c7_c2_s72 : (c7_c2_bt.goRev [false, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true]) c7_c2_s54 c7_c2_s71
private theorem c7_c2_c73 : (c7_c2_bt.goRev [false, false, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c74 : (c7_c2_bt.goRev [false, true, false, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c75 : (c7_c2_bt.goRev [true, true, false, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s76 : (c7_c2_bt.goRev [true, false, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, true, true]) c7_c2_c74 c7_c2_c75
private theorem c7_c2_s77 : (c7_c2_bt.goRev [false, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true]) c7_c2_c73 c7_c2_s76
private theorem c7_c2_c78 : (c7_c2_bt.goRev [false, false, false, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c79 : (c7_c2_bt.goRev [true, false, false, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s80 : (c7_c2_bt.goRev [false, false, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, false, true, true, true, true]) c7_c2_c78 c7_c2_c79
private theorem c7_c2_c81 : (c7_c2_bt.goRev [false, true, false, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c82 : (c7_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c83 : (c7_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s84 : (c7_c2_bt.goRev [true, true, false, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, false, true, true, true, true]) c7_c2_c82 c7_c2_c83
private theorem c7_c2_s85 : (c7_c2_bt.goRev [true, false, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, true, true, true]) c7_c2_c81 c7_c2_s84
private theorem c7_c2_s86 : (c7_c2_bt.goRev [false, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true, true]) c7_c2_s80 c7_c2_s85
private theorem c7_c2_c87 : (c7_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c88 : (c7_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s89 : (c7_c2_bt.goRev [false, false, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, false, true, true, true, true, true]) c7_c2_c87 c7_c2_c88
private theorem c7_c2_c90 : (c7_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c91 : (c7_c2_bt.goRev [false, true, true, false, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c92 : (c7_c2_bt.goRev [true, true, true, false, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s93 : (c7_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, false, true, true, true, true, true]) c7_c2_c91 c7_c2_c92
private theorem c7_c2_s94 : (c7_c2_bt.goRev [true, false, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, true, true, true, true]) c7_c2_c90 c7_c2_s93
private theorem c7_c2_s95 : (c7_c2_bt.goRev [false, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true, true, true]) c7_c2_s89 c7_c2_s94
private theorem c7_c2_c96 : (c7_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c97 : (c7_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c98 : (c7_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s99 : (c7_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, false, true, true, true, true, true, true]) c7_c2_c97 c7_c2_c98
private theorem c7_c2_s100 : (c7_c2_bt.goRev [false, true, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true, true, true, true]) c7_c2_c96 c7_c2_s99
private theorem c7_c2_c101 : (c7_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c102 : (c7_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s103 : (c7_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [false, true, true, true, true, true, true, true]) c7_c2_c101 c7_c2_c102
private theorem c7_c2_c104 : (c7_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_c105 : (c7_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c7_c2_pred = true := by decide +kernel
private theorem c7_c2_s106 : (c7_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, true, true, true, true]) c7_c2_c104 c7_c2_c105
private theorem c7_c2_s107 : (c7_c2_bt.goRev [true, true, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, true, true, true]) c7_c2_s103 c7_c2_s106
private theorem c7_c2_s108 : (c7_c2_bt.goRev [true, true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, true, true]) c7_c2_s100 c7_c2_s107
private theorem c7_c2_s109 : (c7_c2_bt.goRev [true, true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true, true]) c7_c2_s95 c7_c2_s108
private theorem c7_c2_s110 : (c7_c2_bt.goRev [true, true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true, true]) c7_c2_s86 c7_c2_s109
private theorem c7_c2_s111 : (c7_c2_bt.goRev [true, true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true, true]) c7_c2_s77 c7_c2_s110
private theorem c7_c2_s112 : (c7_c2_bt.goRev [true, true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true, true]) c7_c2_s72 c7_c2_s111
private theorem c7_c2_s113 : (c7_c2_bt.goRev [true]).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev [true]) c7_c2_s49 c7_c2_s112
private theorem c7_c2_s114 : (c7_c2_bt.goRev []).check c7_c2_pred = true := BoxTree3D.check_of_lr c7_c2_pred (c7_c2_bt.goRev []) c7_c2_s42 c7_c2_s113
theorem cert_cell7_s1case2_leaf : c7_c2_bt.check c7_c2_pred = true := c7_c2_s114

private def c7_c3_bt : BoxTree3D := ⟨0, 1, 19, 32, 0, 1, 19, 32, 1, 20, 9, 100, MflConj39RegimeIIICell7.treeS1Case3⟩
private def c7_c3_pred : Ball48 → Ball48 → Ball48 → Bool := case3FastLeafPred MflConj39RegimeIIICell7.cp 20
private theorem c7_c3_c0 : (c7_c3_bt.goRev [false, false, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c1 : (c7_c3_bt.goRev [false, true, false, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c2 : (c7_c3_bt.goRev [false, true, true, false, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c3 : (c7_c3_bt.goRev [true, true, true, false, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s4 : (c7_c3_bt.goRev [true, true, false, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, false, false, false]) c7_c3_c2 c7_c3_c3
private theorem c7_c3_s5 : (c7_c3_bt.goRev [true, false, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, false, false]) c7_c3_c1 c7_c3_s4
private theorem c7_c3_s6 : (c7_c3_bt.goRev [false, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, false]) c7_c3_c0 c7_c3_s5
private theorem c7_c3_c7 : (c7_c3_bt.goRev [false, false, true, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c8 : (c7_c3_bt.goRev [true, false, true, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s9 : (c7_c3_bt.goRev [false, true, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, false, false]) c7_c3_c7 c7_c3_c8
private theorem c7_c3_c10 : (c7_c3_bt.goRev [false, false, true, true, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c11 : (c7_c3_bt.goRev [true, false, true, true, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s12 : (c7_c3_bt.goRev [false, true, true, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, false, false, false]) c7_c3_c10 c7_c3_c11
private theorem c7_c3_c13 : (c7_c3_bt.goRev [false, true, true, true, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c14 : (c7_c3_bt.goRev [true, true, true, true, false, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s15 : (c7_c3_bt.goRev [true, true, true, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, false, false, false]) c7_c3_c13 c7_c3_c14
private theorem c7_c3_s16 : (c7_c3_bt.goRev [true, true, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, false, false]) c7_c3_s12 c7_c3_s15
private theorem c7_c3_s17 : (c7_c3_bt.goRev [true, false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, false]) c7_c3_s9 c7_c3_s16
private theorem c7_c3_s18 : (c7_c3_bt.goRev [false, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false]) c7_c3_s6 c7_c3_s17
private theorem c7_c3_c19 : (c7_c3_bt.goRev [false, false, false, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c20 : (c7_c3_bt.goRev [true, false, false, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s21 : (c7_c3_bt.goRev [false, false, false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, true, false, false]) c7_c3_c19 c7_c3_c20
private theorem c7_c3_c22 : (c7_c3_bt.goRev [false, true, false, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c23 : (c7_c3_bt.goRev [false, true, true, false, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c24 : (c7_c3_bt.goRev [true, true, true, false, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s25 : (c7_c3_bt.goRev [true, true, false, false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, false, true, false, false]) c7_c3_c23 c7_c3_c24
private theorem c7_c3_s26 : (c7_c3_bt.goRev [true, false, false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, true, false, false]) c7_c3_c22 c7_c3_s25
private theorem c7_c3_s27 : (c7_c3_bt.goRev [false, false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, false, false]) c7_c3_s21 c7_c3_s26
private theorem c7_c3_c28 : (c7_c3_bt.goRev [false, false, true, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c29 : (c7_c3_bt.goRev [true, false, true, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s30 : (c7_c3_bt.goRev [false, true, false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, true, false, false]) c7_c3_c28 c7_c3_c29
private theorem c7_c3_c31 : (c7_c3_bt.goRev [false, true, true, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c32 : (c7_c3_bt.goRev [true, true, true, false, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s33 : (c7_c3_bt.goRev [true, true, false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, true, false, false]) c7_c3_c31 c7_c3_c32
private theorem c7_c3_s34 : (c7_c3_bt.goRev [true, false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, false, false]) c7_c3_s30 c7_c3_s33
private theorem c7_c3_s35 : (c7_c3_bt.goRev [false, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, false]) c7_c3_s27 c7_c3_s34
private theorem c7_c3_c36 : (c7_c3_bt.goRev [false, false, false, false, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c37 : (c7_c3_bt.goRev [true, false, false, false, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s38 : (c7_c3_bt.goRev [false, false, false, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, true, true, false, false]) c7_c3_c36 c7_c3_c37
private theorem c7_c3_c39 : (c7_c3_bt.goRev [true, false, false, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s40 : (c7_c3_bt.goRev [false, false, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, true, false, false]) c7_c3_s38 c7_c3_c39
private theorem c7_c3_c41 : (c7_c3_bt.goRev [false, false, true, false, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c42 : (c7_c3_bt.goRev [true, false, true, false, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s43 : (c7_c3_bt.goRev [false, true, false, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, true, true, false, false]) c7_c3_c41 c7_c3_c42
private theorem c7_c3_c44 : (c7_c3_bt.goRev [false, true, true, false, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c45 : (c7_c3_bt.goRev [true, true, true, false, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s46 : (c7_c3_bt.goRev [true, true, false, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, true, true, false, false]) c7_c3_c44 c7_c3_c45
private theorem c7_c3_s47 : (c7_c3_bt.goRev [true, false, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, true, false, false]) c7_c3_s43 c7_c3_s46
private theorem c7_c3_s48 : (c7_c3_bt.goRev [false, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, false, false]) c7_c3_s40 c7_c3_s47
private theorem c7_c3_c49 : (c7_c3_bt.goRev [false, false, false, true, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c50 : (c7_c3_bt.goRev [true, false, false, true, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s51 : (c7_c3_bt.goRev [false, false, true, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, true, true, false, false]) c7_c3_c49 c7_c3_c50
private theorem c7_c3_c52 : (c7_c3_bt.goRev [true, false, true, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s53 : (c7_c3_bt.goRev [false, true, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true, false, false]) c7_c3_s51 c7_c3_c52
private theorem c7_c3_c54 : (c7_c3_bt.goRev [false, false, true, true, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c55 : (c7_c3_bt.goRev [true, false, true, true, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s56 : (c7_c3_bt.goRev [false, true, true, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true, true, false, false]) c7_c3_c54 c7_c3_c55
private theorem c7_c3_c57 : (c7_c3_bt.goRev [false, true, true, true, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c58 : (c7_c3_bt.goRev [true, true, true, true, true, true, false, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s59 : (c7_c3_bt.goRev [true, true, true, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true, true, false, false]) c7_c3_c57 c7_c3_c58
private theorem c7_c3_s60 : (c7_c3_bt.goRev [true, true, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true, false, false]) c7_c3_s56 c7_c3_s59
private theorem c7_c3_s61 : (c7_c3_bt.goRev [true, true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, false, false]) c7_c3_s53 c7_c3_s60
private theorem c7_c3_s62 : (c7_c3_bt.goRev [true, true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, false]) c7_c3_s48 c7_c3_s61
private theorem c7_c3_s63 : (c7_c3_bt.goRev [true, false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false]) c7_c3_s35 c7_c3_s62
private theorem c7_c3_s64 : (c7_c3_bt.goRev [false, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false]) c7_c3_s18 c7_c3_s63
private theorem c7_c3_c65 : (c7_c3_bt.goRev [false, false, false, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c66 : (c7_c3_bt.goRev [true, false, false, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s67 : (c7_c3_bt.goRev [false, false, false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, true, false]) c7_c3_c65 c7_c3_c66
private theorem c7_c3_c68 : (c7_c3_bt.goRev [false, true, false, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c69 : (c7_c3_bt.goRev [false, true, true, false, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c70 : (c7_c3_bt.goRev [true, true, true, false, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s71 : (c7_c3_bt.goRev [true, true, false, false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, false, true, false]) c7_c3_c69 c7_c3_c70
private theorem c7_c3_s72 : (c7_c3_bt.goRev [true, false, false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, true, false]) c7_c3_c68 c7_c3_s71
private theorem c7_c3_s73 : (c7_c3_bt.goRev [false, false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, false]) c7_c3_s67 c7_c3_s72
private theorem c7_c3_c74 : (c7_c3_bt.goRev [false, false, true, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c75 : (c7_c3_bt.goRev [true, false, true, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s76 : (c7_c3_bt.goRev [false, true, false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, true, false]) c7_c3_c74 c7_c3_c75
private theorem c7_c3_c77 : (c7_c3_bt.goRev [false, true, true, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c78 : (c7_c3_bt.goRev [true, true, true, false, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s79 : (c7_c3_bt.goRev [true, true, false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, true, false]) c7_c3_c77 c7_c3_c78
private theorem c7_c3_s80 : (c7_c3_bt.goRev [true, false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, false]) c7_c3_s76 c7_c3_s79
private theorem c7_c3_s81 : (c7_c3_bt.goRev [false, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false]) c7_c3_s73 c7_c3_s80
private theorem c7_c3_c82 : (c7_c3_bt.goRev [false, false, false, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c83 : (c7_c3_bt.goRev [true, false, false, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s84 : (c7_c3_bt.goRev [false, false, false, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, true, true, false]) c7_c3_c82 c7_c3_c83
private theorem c7_c3_c85 : (c7_c3_bt.goRev [false, true, false, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c86 : (c7_c3_bt.goRev [true, true, false, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s87 : (c7_c3_bt.goRev [true, false, false, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, true, true, false]) c7_c3_c85 c7_c3_c86
private theorem c7_c3_s88 : (c7_c3_bt.goRev [false, false, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, true, false]) c7_c3_s84 c7_c3_s87
private theorem c7_c3_c89 : (c7_c3_bt.goRev [false, false, true, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c90 : (c7_c3_bt.goRev [true, false, true, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s91 : (c7_c3_bt.goRev [false, true, false, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, true, true, false]) c7_c3_c89 c7_c3_c90
private theorem c7_c3_c92 : (c7_c3_bt.goRev [false, true, true, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c93 : (c7_c3_bt.goRev [true, true, true, false, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s94 : (c7_c3_bt.goRev [true, true, false, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, true, true, false]) c7_c3_c92 c7_c3_c93
private theorem c7_c3_s95 : (c7_c3_bt.goRev [true, false, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, true, false]) c7_c3_s91 c7_c3_s94
private theorem c7_c3_s96 : (c7_c3_bt.goRev [false, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, false]) c7_c3_s88 c7_c3_s95
private theorem c7_c3_c97 : (c7_c3_bt.goRev [false, false, false, true, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c98 : (c7_c3_bt.goRev [true, false, false, true, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s99 : (c7_c3_bt.goRev [false, false, true, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, true, true, false]) c7_c3_c97 c7_c3_c98
private theorem c7_c3_c100 : (c7_c3_bt.goRev [true, false, true, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s101 : (c7_c3_bt.goRev [false, true, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true, false]) c7_c3_s99 c7_c3_c100
private theorem c7_c3_c102 : (c7_c3_bt.goRev [false, false, true, true, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c103 : (c7_c3_bt.goRev [true, false, true, true, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s104 : (c7_c3_bt.goRev [false, true, true, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true, true, false]) c7_c3_c102 c7_c3_c103
private theorem c7_c3_c105 : (c7_c3_bt.goRev [false, true, true, true, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c106 : (c7_c3_bt.goRev [true, true, true, true, true, true, false]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s107 : (c7_c3_bt.goRev [true, true, true, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true, true, false]) c7_c3_c105 c7_c3_c106
private theorem c7_c3_s108 : (c7_c3_bt.goRev [true, true, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true, false]) c7_c3_s104 c7_c3_s107
private theorem c7_c3_s109 : (c7_c3_bt.goRev [true, true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, false]) c7_c3_s101 c7_c3_s108
private theorem c7_c3_s110 : (c7_c3_bt.goRev [true, true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false]) c7_c3_s96 c7_c3_s109
private theorem c7_c3_s111 : (c7_c3_bt.goRev [true, false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false]) c7_c3_s81 c7_c3_s110
private theorem c7_c3_s112 : (c7_c3_bt.goRev [false]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false]) c7_c3_s64 c7_c3_s111
private theorem c7_c3_c113 : (c7_c3_bt.goRev [false, false, false, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c114 : (c7_c3_bt.goRev [true, false, false, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s115 : (c7_c3_bt.goRev [false, false, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, false, true]) c7_c3_c113 c7_c3_c114
private theorem c7_c3_c116 : (c7_c3_bt.goRev [true, false, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s117 : (c7_c3_bt.goRev [false, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, true]) c7_c3_s115 c7_c3_c116
private theorem c7_c3_c118 : (c7_c3_bt.goRev [false, false, false, true, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c119 : (c7_c3_bt.goRev [true, false, false, true, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s120 : (c7_c3_bt.goRev [false, false, true, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, false, false, true]) c7_c3_c118 c7_c3_c119
private theorem c7_c3_c121 : (c7_c3_bt.goRev [false, true, false, true, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c122 : (c7_c3_bt.goRev [true, true, false, true, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s123 : (c7_c3_bt.goRev [true, false, true, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, false, false, true]) c7_c3_c121 c7_c3_c122
private theorem c7_c3_s124 : (c7_c3_bt.goRev [false, true, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, false, true]) c7_c3_s120 c7_c3_s123
private theorem c7_c3_c125 : (c7_c3_bt.goRev [false, true, true, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c126 : (c7_c3_bt.goRev [false, true, true, true, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c127 : (c7_c3_bt.goRev [true, true, true, true, false, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s128 : (c7_c3_bt.goRev [true, true, true, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, false, false, true]) c7_c3_c126 c7_c3_c127
private theorem c7_c3_s129 : (c7_c3_bt.goRev [true, true, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, false, true]) c7_c3_c125 c7_c3_s128
private theorem c7_c3_s130 : (c7_c3_bt.goRev [true, false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, true]) c7_c3_s124 c7_c3_s129
private theorem c7_c3_s131 : (c7_c3_bt.goRev [false, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true]) c7_c3_s117 c7_c3_s130
private theorem c7_c3_c132 : (c7_c3_bt.goRev [false, false, true, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c133 : (c7_c3_bt.goRev [true, false, true, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s134 : (c7_c3_bt.goRev [false, true, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, true]) c7_c3_c132 c7_c3_c133
private theorem c7_c3_c135 : (c7_c3_bt.goRev [false, false, true, true, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c136 : (c7_c3_bt.goRev [true, false, true, true, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s137 : (c7_c3_bt.goRev [false, true, true, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, false, true]) c7_c3_c135 c7_c3_c136
private theorem c7_c3_c138 : (c7_c3_bt.goRev [false, true, true, true, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c139 : (c7_c3_bt.goRev [true, true, true, true, false, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s140 : (c7_c3_bt.goRev [true, true, true, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, false, true]) c7_c3_c138 c7_c3_c139
private theorem c7_c3_s141 : (c7_c3_bt.goRev [true, true, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, true]) c7_c3_s137 c7_c3_s140
private theorem c7_c3_s142 : (c7_c3_bt.goRev [true, false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true]) c7_c3_s134 c7_c3_s141
private theorem c7_c3_s143 : (c7_c3_bt.goRev [false, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true]) c7_c3_s131 c7_c3_s142
private theorem c7_c3_c144 : (c7_c3_bt.goRev [false, false, false, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c145 : (c7_c3_bt.goRev [true, false, false, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s146 : (c7_c3_bt.goRev [false, false, false, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, false, true, true]) c7_c3_c144 c7_c3_c145
private theorem c7_c3_c147 : (c7_c3_bt.goRev [false, true, false, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c148 : (c7_c3_bt.goRev [true, true, false, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s149 : (c7_c3_bt.goRev [true, false, false, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, false, true, true]) c7_c3_c147 c7_c3_c148
private theorem c7_c3_s150 : (c7_c3_bt.goRev [false, false, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, true, true]) c7_c3_s146 c7_c3_s149
private theorem c7_c3_c151 : (c7_c3_bt.goRev [false, false, true, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c152 : (c7_c3_bt.goRev [true, false, true, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s153 : (c7_c3_bt.goRev [false, true, false, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, false, true, true]) c7_c3_c151 c7_c3_c152
private theorem c7_c3_c154 : (c7_c3_bt.goRev [false, true, true, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c155 : (c7_c3_bt.goRev [true, true, true, false, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s156 : (c7_c3_bt.goRev [true, true, false, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, false, true, true]) c7_c3_c154 c7_c3_c155
private theorem c7_c3_s157 : (c7_c3_bt.goRev [true, false, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, true, true]) c7_c3_s153 c7_c3_s156
private theorem c7_c3_s158 : (c7_c3_bt.goRev [false, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, true]) c7_c3_s150 c7_c3_s157
private theorem c7_c3_c159 : (c7_c3_bt.goRev [false, false, false, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c160 : (c7_c3_bt.goRev [true, false, false, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s161 : (c7_c3_bt.goRev [false, false, true, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, false, true, true]) c7_c3_c159 c7_c3_c160
private theorem c7_c3_c162 : (c7_c3_bt.goRev [false, true, false, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c163 : (c7_c3_bt.goRev [true, true, false, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s164 : (c7_c3_bt.goRev [true, false, true, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, false, true, true]) c7_c3_c162 c7_c3_c163
private theorem c7_c3_s165 : (c7_c3_bt.goRev [false, true, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, true, true]) c7_c3_s161 c7_c3_s164
private theorem c7_c3_c166 : (c7_c3_bt.goRev [false, false, true, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c167 : (c7_c3_bt.goRev [true, false, true, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s168 : (c7_c3_bt.goRev [false, true, true, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, false, true, true]) c7_c3_c166 c7_c3_c167
private theorem c7_c3_c169 : (c7_c3_bt.goRev [false, true, true, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c170 : (c7_c3_bt.goRev [true, true, true, true, false, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s171 : (c7_c3_bt.goRev [true, true, true, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, false, true, true]) c7_c3_c169 c7_c3_c170
private theorem c7_c3_s172 : (c7_c3_bt.goRev [true, true, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, true, true]) c7_c3_s168 c7_c3_s171
private theorem c7_c3_s173 : (c7_c3_bt.goRev [true, false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, true]) c7_c3_s165 c7_c3_s172
private theorem c7_c3_s174 : (c7_c3_bt.goRev [false, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true]) c7_c3_s158 c7_c3_s173
private theorem c7_c3_c175 : (c7_c3_bt.goRev [false, false, false, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c176 : (c7_c3_bt.goRev [true, false, false, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s177 : (c7_c3_bt.goRev [false, false, false, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, false, true, true, true]) c7_c3_c175 c7_c3_c176
private theorem c7_c3_c178 : (c7_c3_bt.goRev [false, true, false, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c179 : (c7_c3_bt.goRev [true, true, false, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s180 : (c7_c3_bt.goRev [true, false, false, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, false, true, true, true]) c7_c3_c178 c7_c3_c179
private theorem c7_c3_s181 : (c7_c3_bt.goRev [false, false, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, true, true]) c7_c3_s177 c7_c3_s180
private theorem c7_c3_c182 : (c7_c3_bt.goRev [false, false, true, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c183 : (c7_c3_bt.goRev [true, false, true, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s184 : (c7_c3_bt.goRev [false, true, false, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, false, true, true, true]) c7_c3_c182 c7_c3_c183
private theorem c7_c3_c185 : (c7_c3_bt.goRev [false, true, true, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c186 : (c7_c3_bt.goRev [true, true, true, false, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s187 : (c7_c3_bt.goRev [true, true, false, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, false, true, true, true]) c7_c3_c185 c7_c3_c186
private theorem c7_c3_s188 : (c7_c3_bt.goRev [true, false, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, true, true]) c7_c3_s184 c7_c3_s187
private theorem c7_c3_s189 : (c7_c3_bt.goRev [false, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true]) c7_c3_s181 c7_c3_s188
private theorem c7_c3_c190 : (c7_c3_bt.goRev [false, false, false, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c191 : (c7_c3_bt.goRev [true, false, false, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s192 : (c7_c3_bt.goRev [false, false, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, false, true, true, true, true]) c7_c3_c190 c7_c3_c191
private theorem c7_c3_c193 : (c7_c3_bt.goRev [false, true, false, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c194 : (c7_c3_bt.goRev [true, true, false, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s195 : (c7_c3_bt.goRev [true, false, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, false, true, true, true, true]) c7_c3_c193 c7_c3_c194
private theorem c7_c3_s196 : (c7_c3_bt.goRev [false, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true, true]) c7_c3_s192 c7_c3_s195
private theorem c7_c3_c197 : (c7_c3_bt.goRev [false, false, true, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c198 : (c7_c3_bt.goRev [true, false, true, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s199 : (c7_c3_bt.goRev [false, true, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true, true, true]) c7_c3_c197 c7_c3_c198
private theorem c7_c3_c200 : (c7_c3_bt.goRev [false, false, true, true, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c201 : (c7_c3_bt.goRev [true, false, true, true, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s202 : (c7_c3_bt.goRev [false, true, true, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [false, true, true, true, true, true, true]) c7_c3_c200 c7_c3_c201
private theorem c7_c3_c203 : (c7_c3_bt.goRev [false, true, true, true, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_c204 : (c7_c3_bt.goRev [true, true, true, true, true, true, true, true]).check c7_c3_pred = true := by decide +kernel
private theorem c7_c3_s205 : (c7_c3_bt.goRev [true, true, true, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true, true, true, true]) c7_c3_c203 c7_c3_c204
private theorem c7_c3_s206 : (c7_c3_bt.goRev [true, true, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true, true, true]) c7_c3_s202 c7_c3_s205
private theorem c7_c3_s207 : (c7_c3_bt.goRev [true, true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true, true]) c7_c3_s199 c7_c3_s206
private theorem c7_c3_s208 : (c7_c3_bt.goRev [true, true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true, true]) c7_c3_s196 c7_c3_s207
private theorem c7_c3_s209 : (c7_c3_bt.goRev [true, true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true, true]) c7_c3_s189 c7_c3_s208
private theorem c7_c3_s210 : (c7_c3_bt.goRev [true, true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true, true]) c7_c3_s174 c7_c3_s209
private theorem c7_c3_s211 : (c7_c3_bt.goRev [true]).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev [true]) c7_c3_s143 c7_c3_s210
private theorem c7_c3_s212 : (c7_c3_bt.goRev []).check c7_c3_pred = true := BoxTree3D.check_of_lr c7_c3_pred (c7_c3_bt.goRev []) c7_c3_s112 c7_c3_s211
theorem cert_cell7_s1case3_leaf : c7_c3_bt.check c7_c3_pred = true := c7_c3_s212

end MflConj39RegimeIIILeafCertsCell7
