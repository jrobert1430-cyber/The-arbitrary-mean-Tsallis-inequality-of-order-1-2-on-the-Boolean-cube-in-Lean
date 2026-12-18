import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell0

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell0

theorem cert_cell0_bridgeOk : cellBridgeOk MflConj39RegimeIIICell0.cellParams (bOfInterval 33 200 17 100) true 33 50 67 100 33 200 17 100 = true := by decide +kernel

private def c0_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell0.treeS3Trap0⟩
private def c0_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell0.cp 0 MflConj39RegimeIIICell0.cp.rLo MflConj39RegimeIIICell0.cp.rHi
private theorem c0_s3_0_c0 : (c0_s3_0_bt.goRev []).check c0_s3_0_pred = true := by decide +kernel
theorem cert_cell0_s3_trap0_leaf : c0_s3_0_bt.check c0_s3_0_pred = true := c0_s3_0_c0

private def c0_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell0.treeS3Trap1⟩
private def c0_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell0.cp 1 MflConj39RegimeIIICell0.cp.rLo MflConj39RegimeIIICell0.cp.rHi
private theorem c0_s3_1_c0 : (c0_s3_1_bt.goRev [false]).check c0_s3_1_pred = true := by decide +kernel
private theorem c0_s3_1_c1 : (c0_s3_1_bt.goRev [false, true]).check c0_s3_1_pred = true := by decide +kernel
private theorem c0_s3_1_c2 : (c0_s3_1_bt.goRev [true, true]).check c0_s3_1_pred = true := by decide +kernel
private theorem c0_s3_1_s3 : (c0_s3_1_bt.goRev [true]).check c0_s3_1_pred = true := BoxTree2D.check_of_lr c0_s3_1_pred (c0_s3_1_bt.goRev [true]) c0_s3_1_c1 c0_s3_1_c2
private theorem c0_s3_1_s4 : (c0_s3_1_bt.goRev []).check c0_s3_1_pred = true := BoxTree2D.check_of_lr c0_s3_1_pred (c0_s3_1_bt.goRev []) c0_s3_1_c0 c0_s3_1_s3
theorem cert_cell0_s3_trap1_leaf : c0_s3_1_bt.check c0_s3_1_pred = true := c0_s3_1_s4

private def c0_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell0.treeS3Trap2⟩
private def c0_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell0.cp 2 MflConj39RegimeIIICell0.cp.rLo MflConj39RegimeIIICell0.cp.rHi
private theorem c0_s3_2_c0 : (c0_s3_2_bt.goRev [false]).check c0_s3_2_pred = true := by decide +kernel
private theorem c0_s3_2_c1 : (c0_s3_2_bt.goRev [false, true]).check c0_s3_2_pred = true := by decide +kernel
private theorem c0_s3_2_c2 : (c0_s3_2_bt.goRev [false, true, true]).check c0_s3_2_pred = true := by decide +kernel
private theorem c0_s3_2_c3 : (c0_s3_2_bt.goRev [true, true, true]).check c0_s3_2_pred = true := by decide +kernel
private theorem c0_s3_2_s4 : (c0_s3_2_bt.goRev [true, true]).check c0_s3_2_pred = true := BoxTree2D.check_of_lr c0_s3_2_pred (c0_s3_2_bt.goRev [true, true]) c0_s3_2_c2 c0_s3_2_c3
private theorem c0_s3_2_s5 : (c0_s3_2_bt.goRev [true]).check c0_s3_2_pred = true := BoxTree2D.check_of_lr c0_s3_2_pred (c0_s3_2_bt.goRev [true]) c0_s3_2_c1 c0_s3_2_s4
private theorem c0_s3_2_s6 : (c0_s3_2_bt.goRev []).check c0_s3_2_pred = true := BoxTree2D.check_of_lr c0_s3_2_pred (c0_s3_2_bt.goRev []) c0_s3_2_c0 c0_s3_2_s5
theorem cert_cell0_s3_trap2_leaf : c0_s3_2_bt.check c0_s3_2_pred = true := c0_s3_2_s6

private def c0_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell0.treeS3Trap3⟩
private def c0_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell0.cp 3 MflConj39RegimeIIICell0.cp.rLo MflConj39RegimeIIICell0.cp.rHi
private theorem c0_s3_3_c0 : (c0_s3_3_bt.goRev [false, false, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c1 : (c0_s3_3_bt.goRev [false, false, true, false, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c2 : (c0_s3_3_bt.goRev [true, false, true, false, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s3 : (c0_s3_3_bt.goRev [false, true, false, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [false, true, false, false]) c0_s3_3_c1 c0_s3_3_c2
private theorem c0_s3_3_c4 : (c0_s3_3_bt.goRev [true, true, false, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s5 : (c0_s3_3_bt.goRev [true, false, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, false, false]) c0_s3_3_s3 c0_s3_3_c4
private theorem c0_s3_3_s6 : (c0_s3_3_bt.goRev [false, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [false, false]) c0_s3_3_c0 c0_s3_3_s5
private theorem c0_s3_3_c7 : (c0_s3_3_bt.goRev [false, true, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c8 : (c0_s3_3_bt.goRev [false, false, true, true, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c9 : (c0_s3_3_bt.goRev [false, true, false, true, true, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c10 : (c0_s3_3_bt.goRev [true, true, false, true, true, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s11 : (c0_s3_3_bt.goRev [true, false, true, true, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, false, true, true, false]) c0_s3_3_c9 c0_s3_3_c10
private theorem c0_s3_3_s12 : (c0_s3_3_bt.goRev [false, true, true, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [false, true, true, false]) c0_s3_3_c8 c0_s3_3_s11
private theorem c0_s3_3_c13 : (c0_s3_3_bt.goRev [false, true, true, true, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c14 : (c0_s3_3_bt.goRev [true, true, true, true, false]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s15 : (c0_s3_3_bt.goRev [true, true, true, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, true, true, false]) c0_s3_3_c13 c0_s3_3_c14
private theorem c0_s3_3_s16 : (c0_s3_3_bt.goRev [true, true, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, true, false]) c0_s3_3_s12 c0_s3_3_s15
private theorem c0_s3_3_s17 : (c0_s3_3_bt.goRev [true, false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, false]) c0_s3_3_c7 c0_s3_3_s16
private theorem c0_s3_3_s18 : (c0_s3_3_bt.goRev [false]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [false]) c0_s3_3_s6 c0_s3_3_s17
private theorem c0_s3_3_c19 : (c0_s3_3_bt.goRev [false, false, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c20 : (c0_s3_3_bt.goRev [false, true, false, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c21 : (c0_s3_3_bt.goRev [true, true, false, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s22 : (c0_s3_3_bt.goRev [true, false, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, false, true]) c0_s3_3_c20 c0_s3_3_c21
private theorem c0_s3_3_s23 : (c0_s3_3_bt.goRev [false, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [false, true]) c0_s3_3_c19 c0_s3_3_s22
private theorem c0_s3_3_c24 : (c0_s3_3_bt.goRev [false, false, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c25 : (c0_s3_3_bt.goRev [false, true, false, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c26 : (c0_s3_3_bt.goRev [true, true, false, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s27 : (c0_s3_3_bt.goRev [true, false, true, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, false, true, true]) c0_s3_3_c25 c0_s3_3_c26
private theorem c0_s3_3_s28 : (c0_s3_3_bt.goRev [false, true, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [false, true, true]) c0_s3_3_c24 c0_s3_3_s27
private theorem c0_s3_3_c29 : (c0_s3_3_bt.goRev [false, true, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c30 : (c0_s3_3_bt.goRev [false, false, true, true, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c31 : (c0_s3_3_bt.goRev [false, true, false, true, true, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_c32 : (c0_s3_3_bt.goRev [true, true, false, true, true, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s33 : (c0_s3_3_bt.goRev [true, false, true, true, true, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, false, true, true, true, true]) c0_s3_3_c31 c0_s3_3_c32
private theorem c0_s3_3_s34 : (c0_s3_3_bt.goRev [false, true, true, true, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [false, true, true, true, true]) c0_s3_3_c30 c0_s3_3_s33
private theorem c0_s3_3_c35 : (c0_s3_3_bt.goRev [true, true, true, true, true]).check c0_s3_3_pred = true := by decide +kernel
private theorem c0_s3_3_s36 : (c0_s3_3_bt.goRev [true, true, true, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, true, true, true]) c0_s3_3_s34 c0_s3_3_c35
private theorem c0_s3_3_s37 : (c0_s3_3_bt.goRev [true, true, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, true, true]) c0_s3_3_c29 c0_s3_3_s36
private theorem c0_s3_3_s38 : (c0_s3_3_bt.goRev [true, true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true, true]) c0_s3_3_s28 c0_s3_3_s37
private theorem c0_s3_3_s39 : (c0_s3_3_bt.goRev [true]).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev [true]) c0_s3_3_s23 c0_s3_3_s38
private theorem c0_s3_3_s40 : (c0_s3_3_bt.goRev []).check c0_s3_3_pred = true := BoxTree2D.check_of_lr c0_s3_3_pred (c0_s3_3_bt.goRev []) c0_s3_3_s18 c0_s3_3_s39
theorem cert_cell0_s3_trap3_leaf : c0_s3_3_bt.check c0_s3_3_pred = true := c0_s3_3_s40

private def c0_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell0.treeS3Trap4⟩
private def c0_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell0.cp 4 MflConj39RegimeIIICell0.cp.rLo MflConj39RegimeIIICell0.cp.rHi
private theorem c0_s3_4_c0 : (c0_s3_4_bt.goRev [false, false]).check c0_s3_4_pred = true := by decide +kernel
private theorem c0_s3_4_c1 : (c0_s3_4_bt.goRev [true, false]).check c0_s3_4_pred = true := by decide +kernel
private theorem c0_s3_4_s2 : (c0_s3_4_bt.goRev [false]).check c0_s3_4_pred = true := BoxTree2D.check_of_lr c0_s3_4_pred (c0_s3_4_bt.goRev [false]) c0_s3_4_c0 c0_s3_4_c1
private theorem c0_s3_4_c3 : (c0_s3_4_bt.goRev [true]).check c0_s3_4_pred = true := by decide +kernel
private theorem c0_s3_4_s4 : (c0_s3_4_bt.goRev []).check c0_s3_4_pred = true := BoxTree2D.check_of_lr c0_s3_4_pred (c0_s3_4_bt.goRev []) c0_s3_4_s2 c0_s3_4_c3
theorem cert_cell0_s3_trap4_leaf : c0_s3_4_bt.check c0_s3_4_pred = true := c0_s3_4_s4

private def c0_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell0.treeS1Case1⟩
private def c0_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell0.cp (bOfInterval 33 200 17 100) 1
private theorem c0_c1_c0 : (c0_c1_bt.goRev [false, false]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c1 : (c0_c1_bt.goRev [false, true, false]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c2 : (c0_c1_bt.goRev [false, true, true, false]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c3 : (c0_c1_bt.goRev [false, true, true, true, false]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c4 : (c0_c1_bt.goRev [false, true, true, true, true, false]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c5 : (c0_c1_bt.goRev [true, true, true, true, true, false]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s6 : (c0_c1_bt.goRev [true, true, true, true, false]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, true, false]) c0_c1_c4 c0_c1_c5
private theorem c0_c1_s7 : (c0_c1_bt.goRev [true, true, true, false]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, false]) c0_c1_c3 c0_c1_s6
private theorem c0_c1_s8 : (c0_c1_bt.goRev [true, true, false]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, false]) c0_c1_c2 c0_c1_s7
private theorem c0_c1_s9 : (c0_c1_bt.goRev [true, false]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false]) c0_c1_c1 c0_c1_s8
private theorem c0_c1_s10 : (c0_c1_bt.goRev [false]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false]) c0_c1_c0 c0_c1_s9
private theorem c0_c1_c11 : (c0_c1_bt.goRev [false, false, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c12 : (c0_c1_bt.goRev [false, true, false, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c13 : (c0_c1_bt.goRev [false, true, true, false, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c14 : (c0_c1_bt.goRev [false, true, true, true, false, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c15 : (c0_c1_bt.goRev [false, true, true, true, true, false, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c16 : (c0_c1_bt.goRev [true, true, true, true, true, false, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s17 : (c0_c1_bt.goRev [true, true, true, true, false, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, true, false, true]) c0_c1_c15 c0_c1_c16
private theorem c0_c1_s18 : (c0_c1_bt.goRev [true, true, true, false, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, false, true]) c0_c1_c14 c0_c1_s17
private theorem c0_c1_s19 : (c0_c1_bt.goRev [true, true, false, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, false, true]) c0_c1_c13 c0_c1_s18
private theorem c0_c1_s20 : (c0_c1_bt.goRev [true, false, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, true]) c0_c1_c12 c0_c1_s19
private theorem c0_c1_s21 : (c0_c1_bt.goRev [false, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true]) c0_c1_c11 c0_c1_s20
private theorem c0_c1_c22 : (c0_c1_bt.goRev [false, false, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c23 : (c0_c1_bt.goRev [false, true, false, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c24 : (c0_c1_bt.goRev [true, true, false, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s25 : (c0_c1_bt.goRev [true, false, false, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, false, true, true]) c0_c1_c23 c0_c1_c24
private theorem c0_c1_s26 : (c0_c1_bt.goRev [false, false, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, false, true, true]) c0_c1_c22 c0_c1_s25
private theorem c0_c1_c27 : (c0_c1_bt.goRev [false, false, true, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c28 : (c0_c1_bt.goRev [true, false, true, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s29 : (c0_c1_bt.goRev [false, true, false, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, false, true, true]) c0_c1_c27 c0_c1_c28
private theorem c0_c1_c30 : (c0_c1_bt.goRev [false, true, true, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c31 : (c0_c1_bt.goRev [false, true, true, true, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c32 : (c0_c1_bt.goRev [true, true, true, true, false, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s33 : (c0_c1_bt.goRev [true, true, true, false, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, false, true, true]) c0_c1_c31 c0_c1_c32
private theorem c0_c1_s34 : (c0_c1_bt.goRev [true, true, false, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, false, true, true]) c0_c1_c30 c0_c1_s33
private theorem c0_c1_s35 : (c0_c1_bt.goRev [true, false, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, true, true]) c0_c1_s29 c0_c1_s34
private theorem c0_c1_s36 : (c0_c1_bt.goRev [false, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, true]) c0_c1_s26 c0_c1_s35
private theorem c0_c1_c37 : (c0_c1_bt.goRev [false, false, false, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c38 : (c0_c1_bt.goRev [false, true, false, false, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c39 : (c0_c1_bt.goRev [true, true, false, false, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s40 : (c0_c1_bt.goRev [true, false, false, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, false, true, true, true]) c0_c1_c38 c0_c1_c39
private theorem c0_c1_s41 : (c0_c1_bt.goRev [false, false, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, false, true, true, true]) c0_c1_c37 c0_c1_s40
private theorem c0_c1_c42 : (c0_c1_bt.goRev [false, false, true, false, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c43 : (c0_c1_bt.goRev [true, false, true, false, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s44 : (c0_c1_bt.goRev [false, true, false, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, false, true, true, true]) c0_c1_c42 c0_c1_c43
private theorem c0_c1_c45 : (c0_c1_bt.goRev [false, true, true, false, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c46 : (c0_c1_bt.goRev [true, true, true, false, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s47 : (c0_c1_bt.goRev [true, true, false, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, false, true, true, true]) c0_c1_c45 c0_c1_c46
private theorem c0_c1_s48 : (c0_c1_bt.goRev [true, false, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, true, true, true]) c0_c1_s44 c0_c1_s47
private theorem c0_c1_s49 : (c0_c1_bt.goRev [false, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, true, true]) c0_c1_s41 c0_c1_s48
private theorem c0_c1_c50 : (c0_c1_bt.goRev [false, false, false, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c51 : (c0_c1_bt.goRev [true, false, false, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s52 : (c0_c1_bt.goRev [false, false, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, false, true, true, true, true]) c0_c1_c50 c0_c1_c51
private theorem c0_c1_c53 : (c0_c1_bt.goRev [false, false, true, false, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c54 : (c0_c1_bt.goRev [true, false, true, false, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s55 : (c0_c1_bt.goRev [false, true, false, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, false, true, true, true, true]) c0_c1_c53 c0_c1_c54
private theorem c0_c1_c56 : (c0_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c57 : (c0_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s58 : (c0_c1_bt.goRev [true, true, false, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, false, true, true, true, true]) c0_c1_c56 c0_c1_c57
private theorem c0_c1_s59 : (c0_c1_bt.goRev [true, false, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, true, true, true, true]) c0_c1_s55 c0_c1_s58
private theorem c0_c1_s60 : (c0_c1_bt.goRev [false, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, true, true, true]) c0_c1_s52 c0_c1_s59
private theorem c0_c1_c61 : (c0_c1_bt.goRev [false, false, false, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c62 : (c0_c1_bt.goRev [true, false, false, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s63 : (c0_c1_bt.goRev [false, false, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, false, true, true, true, true, true]) c0_c1_c61 c0_c1_c62
private theorem c0_c1_c64 : (c0_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c65 : (c0_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s66 : (c0_c1_bt.goRev [true, false, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, true, true, true, true, true]) c0_c1_c64 c0_c1_c65
private theorem c0_c1_s67 : (c0_c1_bt.goRev [false, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, true, true, true, true]) c0_c1_s63 c0_c1_s66
private theorem c0_c1_c68 : (c0_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c69 : (c0_c1_bt.goRev [false, true, false, true, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c70 : (c0_c1_bt.goRev [true, true, false, true, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s71 : (c0_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, false, true, true, true, true, true, true]) c0_c1_c69 c0_c1_c70
private theorem c0_c1_s72 : (c0_c1_bt.goRev [false, true, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, true, true, true, true, true]) c0_c1_c68 c0_c1_s71
private theorem c0_c1_c73 : (c0_c1_bt.goRev [false, false, true, true, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c74 : (c0_c1_bt.goRev [true, false, true, true, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s75 : (c0_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [false, true, true, true, true, true, true, true]) c0_c1_c73 c0_c1_c74
private theorem c0_c1_c76 : (c0_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_c77 : (c0_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c0_c1_pred = true := by decide +kernel
private theorem c0_c1_s78 : (c0_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, true, true, true, true, true]) c0_c1_c76 c0_c1_c77
private theorem c0_c1_s79 : (c0_c1_bt.goRev [true, true, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, true, true, true, true]) c0_c1_s75 c0_c1_s78
private theorem c0_c1_s80 : (c0_c1_bt.goRev [true, true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, true, true, true]) c0_c1_s72 c0_c1_s79
private theorem c0_c1_s81 : (c0_c1_bt.goRev [true, true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, true, true]) c0_c1_s67 c0_c1_s80
private theorem c0_c1_s82 : (c0_c1_bt.goRev [true, true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true, true]) c0_c1_s60 c0_c1_s81
private theorem c0_c1_s83 : (c0_c1_bt.goRev [true, true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true, true]) c0_c1_s49 c0_c1_s82
private theorem c0_c1_s84 : (c0_c1_bt.goRev [true, true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true, true]) c0_c1_s36 c0_c1_s83
private theorem c0_c1_s85 : (c0_c1_bt.goRev [true]).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev [true]) c0_c1_s21 c0_c1_s84
private theorem c0_c1_s86 : (c0_c1_bt.goRev []).check c0_c1_pred = true := BoxTree2D.check_of_lr c0_c1_pred (c0_c1_bt.goRev []) c0_c1_s10 c0_c1_s85
theorem cert_cell0_s1case1_leaf : c0_c1_bt.check c0_c1_pred = true := c0_c1_s86

private def c0_c2_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell0.treeS1Case2⟩
private def c0_c2_pred : Ball48 → Ball48 → Bool := fun u v => case2FastLeafPred MflConj39RegimeIIICell0.cp 1 u v (bOfInterval 33 200 17 100)
private theorem c0_c2_c0 : (c0_c2_bt.goRev [false, false, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c1 : (c0_c2_bt.goRev [true, false, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s2 : (c0_c2_bt.goRev [false, false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, false]) c0_c2_c0 c0_c2_c1
private theorem c0_c2_c3 : (c0_c2_bt.goRev [false, false, true, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c4 : (c0_c2_bt.goRev [false, true, false, true, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c5 : (c0_c2_bt.goRev [true, true, false, true, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s6 : (c0_c2_bt.goRev [true, false, true, false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false, true, false]) c0_c2_c4 c0_c2_c5
private theorem c0_c2_s7 : (c0_c2_bt.goRev [false, true, false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, false]) c0_c2_c3 c0_c2_s6
private theorem c0_c2_c8 : (c0_c2_bt.goRev [false, true, true, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c9 : (c0_c2_bt.goRev [false, true, true, true, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c10 : (c0_c2_bt.goRev [false, true, true, true, true, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c11 : (c0_c2_bt.goRev [true, true, true, true, true, false]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s12 : (c0_c2_bt.goRev [true, true, true, true, false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, true, false]) c0_c2_c10 c0_c2_c11
private theorem c0_c2_s13 : (c0_c2_bt.goRev [true, true, true, false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, false]) c0_c2_c9 c0_c2_s12
private theorem c0_c2_s14 : (c0_c2_bt.goRev [true, true, false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, false]) c0_c2_c8 c0_c2_s13
private theorem c0_c2_s15 : (c0_c2_bt.goRev [true, false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false]) c0_c2_s7 c0_c2_s14
private theorem c0_c2_s16 : (c0_c2_bt.goRev [false]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false]) c0_c2_s2 c0_c2_s15
private theorem c0_c2_c17 : (c0_c2_bt.goRev [false, false, false, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c18 : (c0_c2_bt.goRev [true, false, false, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s19 : (c0_c2_bt.goRev [false, false, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, false, true]) c0_c2_c17 c0_c2_c18
private theorem c0_c2_c20 : (c0_c2_bt.goRev [false, true, false, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c21 : (c0_c2_bt.goRev [true, true, false, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s22 : (c0_c2_bt.goRev [true, false, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false, true]) c0_c2_c20 c0_c2_c21
private theorem c0_c2_s23 : (c0_c2_bt.goRev [false, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true]) c0_c2_s19 c0_c2_s22
private theorem c0_c2_c24 : (c0_c2_bt.goRev [false, false, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c25 : (c0_c2_bt.goRev [true, false, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s26 : (c0_c2_bt.goRev [false, false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, false, true, true]) c0_c2_c24 c0_c2_c25
private theorem c0_c2_c27 : (c0_c2_bt.goRev [false, false, true, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c28 : (c0_c2_bt.goRev [true, false, true, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s29 : (c0_c2_bt.goRev [false, true, false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, false, true, true]) c0_c2_c27 c0_c2_c28
private theorem c0_c2_c30 : (c0_c2_bt.goRev [false, false, true, true, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c31 : (c0_c2_bt.goRev [true, false, true, true, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s32 : (c0_c2_bt.goRev [false, true, true, false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, true, false, true, true]) c0_c2_c30 c0_c2_c31
private theorem c0_c2_c33 : (c0_c2_bt.goRev [false, true, true, true, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c34 : (c0_c2_bt.goRev [false, true, true, true, true, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c35 : (c0_c2_bt.goRev [true, true, true, true, true, false, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s36 : (c0_c2_bt.goRev [true, true, true, true, false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, true, false, true, true]) c0_c2_c34 c0_c2_c35
private theorem c0_c2_s37 : (c0_c2_bt.goRev [true, true, true, false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, false, true, true]) c0_c2_c33 c0_c2_s36
private theorem c0_c2_s38 : (c0_c2_bt.goRev [true, true, false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, false, true, true]) c0_c2_s32 c0_c2_s37
private theorem c0_c2_s39 : (c0_c2_bt.goRev [true, false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false, true, true]) c0_c2_s29 c0_c2_s38
private theorem c0_c2_s40 : (c0_c2_bt.goRev [false, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, true]) c0_c2_s26 c0_c2_s39
private theorem c0_c2_c41 : (c0_c2_bt.goRev [false, false, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c42 : (c0_c2_bt.goRev [false, true, false, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c43 : (c0_c2_bt.goRev [true, true, false, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s44 : (c0_c2_bt.goRev [true, false, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false, true, true, true]) c0_c2_c42 c0_c2_c43
private theorem c0_c2_s45 : (c0_c2_bt.goRev [false, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, true, true]) c0_c2_c41 c0_c2_s44
private theorem c0_c2_c46 : (c0_c2_bt.goRev [false, false, false, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c47 : (c0_c2_bt.goRev [true, false, false, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s48 : (c0_c2_bt.goRev [false, false, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, false, true, true, true, true]) c0_c2_c46 c0_c2_c47
private theorem c0_c2_c49 : (c0_c2_bt.goRev [false, true, false, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c50 : (c0_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c51 : (c0_c2_bt.goRev [false, true, true, true, false, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c52 : (c0_c2_bt.goRev [true, true, true, true, false, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s53 : (c0_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, false, true, true, true, true]) c0_c2_c51 c0_c2_c52
private theorem c0_c2_s54 : (c0_c2_bt.goRev [true, true, false, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, false, true, true, true, true]) c0_c2_c50 c0_c2_s53
private theorem c0_c2_s55 : (c0_c2_bt.goRev [true, false, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false, true, true, true, true]) c0_c2_c49 c0_c2_s54
private theorem c0_c2_s56 : (c0_c2_bt.goRev [false, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, true, true, true]) c0_c2_s48 c0_c2_s55
private theorem c0_c2_c57 : (c0_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c58 : (c0_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s59 : (c0_c2_bt.goRev [false, false, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, false, true, true, true, true, true]) c0_c2_c57 c0_c2_c58
private theorem c0_c2_c60 : (c0_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c61 : (c0_c2_bt.goRev [false, true, true, false, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c62 : (c0_c2_bt.goRev [true, true, true, false, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s63 : (c0_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, false, true, true, true, true, true]) c0_c2_c61 c0_c2_c62
private theorem c0_c2_s64 : (c0_c2_bt.goRev [true, false, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false, true, true, true, true, true]) c0_c2_c60 c0_c2_s63
private theorem c0_c2_s65 : (c0_c2_bt.goRev [false, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, true, true, true, true]) c0_c2_s59 c0_c2_s64
private theorem c0_c2_c66 : (c0_c2_bt.goRev [false, false, false, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c67 : (c0_c2_bt.goRev [true, false, false, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s68 : (c0_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, false, true, true, true, true, true, true]) c0_c2_c66 c0_c2_c67
private theorem c0_c2_c69 : (c0_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c70 : (c0_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s71 : (c0_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, false, true, true, true, true, true, true]) c0_c2_c69 c0_c2_c70
private theorem c0_c2_s72 : (c0_c2_bt.goRev [false, true, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, true, true, true, true, true]) c0_c2_s68 c0_c2_s71
private theorem c0_c2_c73 : (c0_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c74 : (c0_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s75 : (c0_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [false, true, true, true, true, true, true, true]) c0_c2_c73 c0_c2_c74
private theorem c0_c2_c76 : (c0_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_c77 : (c0_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c0_c2_pred = true := by decide +kernel
private theorem c0_c2_s78 : (c0_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, true, true, true, true, true]) c0_c2_c76 c0_c2_c77
private theorem c0_c2_s79 : (c0_c2_bt.goRev [true, true, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, true, true, true, true]) c0_c2_s75 c0_c2_s78
private theorem c0_c2_s80 : (c0_c2_bt.goRev [true, true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, true, true, true]) c0_c2_s72 c0_c2_s79
private theorem c0_c2_s81 : (c0_c2_bt.goRev [true, true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, true, true]) c0_c2_s65 c0_c2_s80
private theorem c0_c2_s82 : (c0_c2_bt.goRev [true, true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true, true]) c0_c2_s56 c0_c2_s81
private theorem c0_c2_s83 : (c0_c2_bt.goRev [true, true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true, true]) c0_c2_s45 c0_c2_s82
private theorem c0_c2_s84 : (c0_c2_bt.goRev [true, true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true, true]) c0_c2_s40 c0_c2_s83
private theorem c0_c2_s85 : (c0_c2_bt.goRev [true]).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev [true]) c0_c2_s23 c0_c2_s84
private theorem c0_c2_s86 : (c0_c2_bt.goRev []).check c0_c2_pred = true := BoxTree2D.check_of_lr c0_c2_pred (c0_c2_bt.goRev []) c0_c2_s16 c0_c2_s85
theorem cert_cell0_s1case2_leaf : c0_c2_bt.check c0_c2_pred = true := c0_c2_s86

private def c0_c3_bt : BoxTree2D := ⟨0, 1, 19, 32, 0, 1, 19, 32, MflConj39RegimeIIICell0.treeS1Case3⟩
private def c0_c3_pred : Ball48 → Ball48 → Bool := fun u v => case3FastLeafPred MflConj39RegimeIIICell0.cp 20 u v (bOfInterval 33 200 17 100)
private theorem c0_c3_c0 : (c0_c3_bt.goRev [false, false, false, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c1 : (c0_c3_bt.goRev [false, true, false, false, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c2 : (c0_c3_bt.goRev [true, true, false, false, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s3 : (c0_c3_bt.goRev [true, false, false, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, false, false, false]) c0_c3_c1 c0_c3_c2
private theorem c0_c3_s4 : (c0_c3_bt.goRev [false, false, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, false, false]) c0_c3_c0 c0_c3_s3
private theorem c0_c3_c5 : (c0_c3_bt.goRev [false, true, false, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c6 : (c0_c3_bt.goRev [false, true, true, false, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c7 : (c0_c3_bt.goRev [true, true, true, false, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s8 : (c0_c3_bt.goRev [true, true, false, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, false, false]) c0_c3_c6 c0_c3_c7
private theorem c0_c3_s9 : (c0_c3_bt.goRev [true, false, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, false, false]) c0_c3_c5 c0_c3_s8
private theorem c0_c3_s10 : (c0_c3_bt.goRev [false, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, false]) c0_c3_s4 c0_c3_s9
private theorem c0_c3_c11 : (c0_c3_bt.goRev [false, false, true, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c12 : (c0_c3_bt.goRev [true, false, true, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s13 : (c0_c3_bt.goRev [false, true, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, true, false]) c0_c3_c11 c0_c3_c12
private theorem c0_c3_c14 : (c0_c3_bt.goRev [false, false, true, true, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c15 : (c0_c3_bt.goRev [true, false, true, true, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s16 : (c0_c3_bt.goRev [false, true, true, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, true, true, false]) c0_c3_c14 c0_c3_c15
private theorem c0_c3_c17 : (c0_c3_bt.goRev [false, true, true, true, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c18 : (c0_c3_bt.goRev [true, true, true, true, false]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s19 : (c0_c3_bt.goRev [true, true, true, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, true, false]) c0_c3_c17 c0_c3_c18
private theorem c0_c3_s20 : (c0_c3_bt.goRev [true, true, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, false]) c0_c3_s16 c0_c3_s19
private theorem c0_c3_s21 : (c0_c3_bt.goRev [true, false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, false]) c0_c3_s13 c0_c3_s20
private theorem c0_c3_s22 : (c0_c3_bt.goRev [false]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false]) c0_c3_s10 c0_c3_s21
private theorem c0_c3_c23 : (c0_c3_bt.goRev [false, false, false, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c24 : (c0_c3_bt.goRev [false, true, false, false, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c25 : (c0_c3_bt.goRev [true, true, false, false, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s26 : (c0_c3_bt.goRev [true, false, false, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, false, false, true]) c0_c3_c24 c0_c3_c25
private theorem c0_c3_s27 : (c0_c3_bt.goRev [false, false, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, false, true]) c0_c3_c23 c0_c3_s26
private theorem c0_c3_c28 : (c0_c3_bt.goRev [false, true, false, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c29 : (c0_c3_bt.goRev [true, true, false, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s30 : (c0_c3_bt.goRev [true, false, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, false, true]) c0_c3_c28 c0_c3_c29
private theorem c0_c3_s31 : (c0_c3_bt.goRev [false, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, true]) c0_c3_s27 c0_c3_s30
private theorem c0_c3_c32 : (c0_c3_bt.goRev [false, false, false, false, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c33 : (c0_c3_bt.goRev [true, false, false, false, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s34 : (c0_c3_bt.goRev [false, false, false, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, false, false, true, true]) c0_c3_c32 c0_c3_c33
private theorem c0_c3_c35 : (c0_c3_bt.goRev [true, false, false, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s36 : (c0_c3_bt.goRev [false, false, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, false, true, true]) c0_c3_s34 c0_c3_c35
private theorem c0_c3_c37 : (c0_c3_bt.goRev [false, false, true, false, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c38 : (c0_c3_bt.goRev [true, false, true, false, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s39 : (c0_c3_bt.goRev [false, true, false, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, true, false, true, true]) c0_c3_c37 c0_c3_c38
private theorem c0_c3_c40 : (c0_c3_bt.goRev [false, true, true, false, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c41 : (c0_c3_bt.goRev [true, true, true, false, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s42 : (c0_c3_bt.goRev [true, true, false, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, false, true, true]) c0_c3_c40 c0_c3_c41
private theorem c0_c3_s43 : (c0_c3_bt.goRev [true, false, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, false, true, true]) c0_c3_s39 c0_c3_s42
private theorem c0_c3_s44 : (c0_c3_bt.goRev [false, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, true, true]) c0_c3_s36 c0_c3_s43
private theorem c0_c3_c45 : (c0_c3_bt.goRev [false, false, true, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c46 : (c0_c3_bt.goRev [true, false, true, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s47 : (c0_c3_bt.goRev [false, true, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, true, true, true]) c0_c3_c45 c0_c3_c46
private theorem c0_c3_c48 : (c0_c3_bt.goRev [false, false, true, true, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c49 : (c0_c3_bt.goRev [true, false, true, true, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s50 : (c0_c3_bt.goRev [false, true, true, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [false, true, true, true, true]) c0_c3_c48 c0_c3_c49
private theorem c0_c3_c51 : (c0_c3_bt.goRev [false, true, true, true, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c52 : (c0_c3_bt.goRev [false, true, true, true, true, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_c53 : (c0_c3_bt.goRev [true, true, true, true, true, true, true]).check c0_c3_pred = true := by decide +kernel
private theorem c0_c3_s54 : (c0_c3_bt.goRev [true, true, true, true, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, true, true, true, true]) c0_c3_c52 c0_c3_c53
private theorem c0_c3_s55 : (c0_c3_bt.goRev [true, true, true, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, true, true, true]) c0_c3_c51 c0_c3_s54
private theorem c0_c3_s56 : (c0_c3_bt.goRev [true, true, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, true, true]) c0_c3_s50 c0_c3_s55
private theorem c0_c3_s57 : (c0_c3_bt.goRev [true, true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true, true]) c0_c3_s47 c0_c3_s56
private theorem c0_c3_s58 : (c0_c3_bt.goRev [true, true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true, true]) c0_c3_s44 c0_c3_s57
private theorem c0_c3_s59 : (c0_c3_bt.goRev [true]).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev [true]) c0_c3_s31 c0_c3_s58
private theorem c0_c3_s60 : (c0_c3_bt.goRev []).check c0_c3_pred = true := BoxTree2D.check_of_lr c0_c3_pred (c0_c3_bt.goRev []) c0_c3_s22 c0_c3_s59
theorem cert_cell0_s1case3_leaf : c0_c3_bt.check c0_c3_pred = true := c0_c3_s60

end MflConj39RegimeIIILeafCertsCell0
