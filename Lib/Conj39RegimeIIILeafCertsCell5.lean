import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell5

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell5

theorem cert_cell5_bridgeOk : cellBridgeOk MflConj39RegimeIIICell5.cellParams (bOfInterval 23 200 13 100) true 37 50 77 100 23 200 13 100 = true := by decide +kernel

private def c5_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell5.treeS3Trap0⟩
private def c5_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell5.cp 0 MflConj39RegimeIIICell5.cp.rLo MflConj39RegimeIIICell5.cp.rHi
private theorem c5_s3_0_c0 : (c5_s3_0_bt.goRev []).check c5_s3_0_pred = true := by decide +kernel
theorem cert_cell5_s3_trap0_leaf : c5_s3_0_bt.check c5_s3_0_pred = true := c5_s3_0_c0

private def c5_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell5.treeS3Trap1⟩
private def c5_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell5.cp 1 MflConj39RegimeIIICell5.cp.rLo MflConj39RegimeIIICell5.cp.rHi
private theorem c5_s3_1_c0 : (c5_s3_1_bt.goRev []).check c5_s3_1_pred = true := by decide +kernel
theorem cert_cell5_s3_trap1_leaf : c5_s3_1_bt.check c5_s3_1_pred = true := c5_s3_1_c0

private def c5_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell5.treeS3Trap2⟩
private def c5_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell5.cp 2 MflConj39RegimeIIICell5.cp.rLo MflConj39RegimeIIICell5.cp.rHi
private theorem c5_s3_2_c0 : (c5_s3_2_bt.goRev [false]).check c5_s3_2_pred = true := by decide +kernel
private theorem c5_s3_2_c1 : (c5_s3_2_bt.goRev [true]).check c5_s3_2_pred = true := by decide +kernel
private theorem c5_s3_2_s2 : (c5_s3_2_bt.goRev []).check c5_s3_2_pred = true := BoxTree2D.check_of_lr c5_s3_2_pred (c5_s3_2_bt.goRev []) c5_s3_2_c0 c5_s3_2_c1
theorem cert_cell5_s3_trap2_leaf : c5_s3_2_bt.check c5_s3_2_pred = true := c5_s3_2_s2

private def c5_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell5.treeS3Trap3⟩
private def c5_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell5.cp 3 MflConj39RegimeIIICell5.cp.rLo MflConj39RegimeIIICell5.cp.rHi
private theorem c5_s3_3_c0 : (c5_s3_3_bt.goRev [false, false]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_c1 : (c5_s3_3_bt.goRev [true, false]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_s2 : (c5_s3_3_bt.goRev [false]).check c5_s3_3_pred = true := BoxTree2D.check_of_lr c5_s3_3_pred (c5_s3_3_bt.goRev [false]) c5_s3_3_c0 c5_s3_3_c1
private theorem c5_s3_3_c3 : (c5_s3_3_bt.goRev [false, false, true]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_c4 : (c5_s3_3_bt.goRev [true, false, true]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_s5 : (c5_s3_3_bt.goRev [false, true]).check c5_s3_3_pred = true := BoxTree2D.check_of_lr c5_s3_3_pred (c5_s3_3_bt.goRev [false, true]) c5_s3_3_c3 c5_s3_3_c4
private theorem c5_s3_3_c6 : (c5_s3_3_bt.goRev [false, false, true, true]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_c7 : (c5_s3_3_bt.goRev [true, false, true, true]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_s8 : (c5_s3_3_bt.goRev [false, true, true]).check c5_s3_3_pred = true := BoxTree2D.check_of_lr c5_s3_3_pred (c5_s3_3_bt.goRev [false, true, true]) c5_s3_3_c6 c5_s3_3_c7
private theorem c5_s3_3_c9 : (c5_s3_3_bt.goRev [false, true, true, true]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_c10 : (c5_s3_3_bt.goRev [true, true, true, true]).check c5_s3_3_pred = true := by decide +kernel
private theorem c5_s3_3_s11 : (c5_s3_3_bt.goRev [true, true, true]).check c5_s3_3_pred = true := BoxTree2D.check_of_lr c5_s3_3_pred (c5_s3_3_bt.goRev [true, true, true]) c5_s3_3_c9 c5_s3_3_c10
private theorem c5_s3_3_s12 : (c5_s3_3_bt.goRev [true, true]).check c5_s3_3_pred = true := BoxTree2D.check_of_lr c5_s3_3_pred (c5_s3_3_bt.goRev [true, true]) c5_s3_3_s8 c5_s3_3_s11
private theorem c5_s3_3_s13 : (c5_s3_3_bt.goRev [true]).check c5_s3_3_pred = true := BoxTree2D.check_of_lr c5_s3_3_pred (c5_s3_3_bt.goRev [true]) c5_s3_3_s5 c5_s3_3_s12
private theorem c5_s3_3_s14 : (c5_s3_3_bt.goRev []).check c5_s3_3_pred = true := BoxTree2D.check_of_lr c5_s3_3_pred (c5_s3_3_bt.goRev []) c5_s3_3_s2 c5_s3_3_s13
theorem cert_cell5_s3_trap3_leaf : c5_s3_3_bt.check c5_s3_3_pred = true := c5_s3_3_s14

private def c5_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell5.treeS3Trap4⟩
private def c5_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell5.cp 4 MflConj39RegimeIIICell5.cp.rLo MflConj39RegimeIIICell5.cp.rHi
private theorem c5_s3_4_c0 : (c5_s3_4_bt.goRev [false]).check c5_s3_4_pred = true := by decide +kernel
private theorem c5_s3_4_c1 : (c5_s3_4_bt.goRev [true]).check c5_s3_4_pred = true := by decide +kernel
private theorem c5_s3_4_s2 : (c5_s3_4_bt.goRev []).check c5_s3_4_pred = true := BoxTree2D.check_of_lr c5_s3_4_pred (c5_s3_4_bt.goRev []) c5_s3_4_c0 c5_s3_4_c1
theorem cert_cell5_s3_trap4_leaf : c5_s3_4_bt.check c5_s3_4_pred = true := c5_s3_4_s2

private def c5_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell5.treeS1Case1⟩
private def c5_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell5.cp (bOfInterval 23 200 13 100) 1
private theorem c5_c1_c0 : (c5_c1_bt.goRev [false, false]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c1 : (c5_c1_bt.goRev [false, true, false]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c2 : (c5_c1_bt.goRev [false, true, true, false]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c3 : (c5_c1_bt.goRev [false, true, true, true, false]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c4 : (c5_c1_bt.goRev [true, true, true, true, false]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s5 : (c5_c1_bt.goRev [true, true, true, false]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, false]) c5_c1_c3 c5_c1_c4
private theorem c5_c1_s6 : (c5_c1_bt.goRev [true, true, false]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, false]) c5_c1_c2 c5_c1_s5
private theorem c5_c1_s7 : (c5_c1_bt.goRev [true, false]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false]) c5_c1_c1 c5_c1_s6
private theorem c5_c1_s8 : (c5_c1_bt.goRev [false]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false]) c5_c1_c0 c5_c1_s7
private theorem c5_c1_c9 : (c5_c1_bt.goRev [false, false, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c10 : (c5_c1_bt.goRev [false, true, false, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c11 : (c5_c1_bt.goRev [false, true, true, false, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c12 : (c5_c1_bt.goRev [false, true, true, true, false, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c13 : (c5_c1_bt.goRev [false, true, true, true, true, false, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c14 : (c5_c1_bt.goRev [true, true, true, true, true, false, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s15 : (c5_c1_bt.goRev [true, true, true, true, false, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, true, false, true]) c5_c1_c13 c5_c1_c14
private theorem c5_c1_s16 : (c5_c1_bt.goRev [true, true, true, false, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, false, true]) c5_c1_c12 c5_c1_s15
private theorem c5_c1_s17 : (c5_c1_bt.goRev [true, true, false, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, false, true]) c5_c1_c11 c5_c1_s16
private theorem c5_c1_s18 : (c5_c1_bt.goRev [true, false, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, true]) c5_c1_c10 c5_c1_s17
private theorem c5_c1_s19 : (c5_c1_bt.goRev [false, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, true]) c5_c1_c9 c5_c1_s18
private theorem c5_c1_c20 : (c5_c1_bt.goRev [false, false, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c21 : (c5_c1_bt.goRev [false, true, false, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c22 : (c5_c1_bt.goRev [true, true, false, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s23 : (c5_c1_bt.goRev [true, false, false, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, false, true, true]) c5_c1_c21 c5_c1_c22
private theorem c5_c1_s24 : (c5_c1_bt.goRev [false, false, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, false, true, true]) c5_c1_c20 c5_c1_s23
private theorem c5_c1_c25 : (c5_c1_bt.goRev [false, false, true, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c26 : (c5_c1_bt.goRev [true, false, true, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s27 : (c5_c1_bt.goRev [false, true, false, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, true, false, true, true]) c5_c1_c25 c5_c1_c26
private theorem c5_c1_c28 : (c5_c1_bt.goRev [false, true, true, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c29 : (c5_c1_bt.goRev [false, true, true, true, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c30 : (c5_c1_bt.goRev [true, true, true, true, false, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s31 : (c5_c1_bt.goRev [true, true, true, false, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, false, true, true]) c5_c1_c29 c5_c1_c30
private theorem c5_c1_s32 : (c5_c1_bt.goRev [true, true, false, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, false, true, true]) c5_c1_c28 c5_c1_s31
private theorem c5_c1_s33 : (c5_c1_bt.goRev [true, false, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, true, true]) c5_c1_s27 c5_c1_s32
private theorem c5_c1_s34 : (c5_c1_bt.goRev [false, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, true, true]) c5_c1_s24 c5_c1_s33
private theorem c5_c1_c35 : (c5_c1_bt.goRev [false, false, false, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c36 : (c5_c1_bt.goRev [false, true, false, false, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c37 : (c5_c1_bt.goRev [true, true, false, false, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s38 : (c5_c1_bt.goRev [true, false, false, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, false, true, true, true]) c5_c1_c36 c5_c1_c37
private theorem c5_c1_s39 : (c5_c1_bt.goRev [false, false, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, false, true, true, true]) c5_c1_c35 c5_c1_s38
private theorem c5_c1_c40 : (c5_c1_bt.goRev [false, true, false, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c41 : (c5_c1_bt.goRev [false, true, true, false, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c42 : (c5_c1_bt.goRev [true, true, true, false, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s43 : (c5_c1_bt.goRev [true, true, false, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, false, true, true, true]) c5_c1_c41 c5_c1_c42
private theorem c5_c1_s44 : (c5_c1_bt.goRev [true, false, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, true, true, true]) c5_c1_c40 c5_c1_s43
private theorem c5_c1_s45 : (c5_c1_bt.goRev [false, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, true, true, true]) c5_c1_s39 c5_c1_s44
private theorem c5_c1_c46 : (c5_c1_bt.goRev [false, false, false, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c47 : (c5_c1_bt.goRev [true, false, false, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s48 : (c5_c1_bt.goRev [false, false, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, false, true, true, true, true]) c5_c1_c46 c5_c1_c47
private theorem c5_c1_c49 : (c5_c1_bt.goRev [false, true, false, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c50 : (c5_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c51 : (c5_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s52 : (c5_c1_bt.goRev [true, true, false, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, false, true, true, true, true]) c5_c1_c50 c5_c1_c51
private theorem c5_c1_s53 : (c5_c1_bt.goRev [true, false, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, true, true, true, true]) c5_c1_c49 c5_c1_s52
private theorem c5_c1_s54 : (c5_c1_bt.goRev [false, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, true, true, true, true]) c5_c1_s48 c5_c1_s53
private theorem c5_c1_c55 : (c5_c1_bt.goRev [false, false, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c56 : (c5_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c57 : (c5_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s58 : (c5_c1_bt.goRev [true, false, true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, true, true, true, true, true]) c5_c1_c56 c5_c1_c57
private theorem c5_c1_s59 : (c5_c1_bt.goRev [false, true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, true, true, true, true, true]) c5_c1_c55 c5_c1_s58
private theorem c5_c1_c60 : (c5_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c61 : (c5_c1_bt.goRev [false, true, false, true, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c62 : (c5_c1_bt.goRev [true, true, false, true, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s63 : (c5_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, false, true, true, true, true, true, true]) c5_c1_c61 c5_c1_c62
private theorem c5_c1_s64 : (c5_c1_bt.goRev [false, true, true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [false, true, true, true, true, true, true]) c5_c1_c60 c5_c1_s63
private theorem c5_c1_c65 : (c5_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c66 : (c5_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_c67 : (c5_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c5_c1_pred = true := by decide +kernel
private theorem c5_c1_s68 : (c5_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, true, true, true, true, true]) c5_c1_c66 c5_c1_c67
private theorem c5_c1_s69 : (c5_c1_bt.goRev [true, true, true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, true, true, true, true]) c5_c1_c65 c5_c1_s68
private theorem c5_c1_s70 : (c5_c1_bt.goRev [true, true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, true, true, true]) c5_c1_s64 c5_c1_s69
private theorem c5_c1_s71 : (c5_c1_bt.goRev [true, true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, true, true]) c5_c1_s59 c5_c1_s70
private theorem c5_c1_s72 : (c5_c1_bt.goRev [true, true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true, true]) c5_c1_s54 c5_c1_s71
private theorem c5_c1_s73 : (c5_c1_bt.goRev [true, true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true, true]) c5_c1_s45 c5_c1_s72
private theorem c5_c1_s74 : (c5_c1_bt.goRev [true, true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true, true]) c5_c1_s34 c5_c1_s73
private theorem c5_c1_s75 : (c5_c1_bt.goRev [true]).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev [true]) c5_c1_s19 c5_c1_s74
private theorem c5_c1_s76 : (c5_c1_bt.goRev []).check c5_c1_pred = true := BoxTree2D.check_of_lr c5_c1_pred (c5_c1_bt.goRev []) c5_c1_s8 c5_c1_s75
theorem cert_cell5_s1case1_leaf : c5_c1_bt.check c5_c1_pred = true := c5_c1_s76

private def c5_c2_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell5.treeS1Case2⟩
private def c5_c2_pred : Ball48 → Ball48 → Bool := fun u v => case2FastLeafPred MflConj39RegimeIIICell5.cp 1 u v (bOfInterval 23 200 13 100)
private theorem c5_c2_c0 : (c5_c2_bt.goRev [false, false, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c1 : (c5_c2_bt.goRev [false, true, false, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c2 : (c5_c2_bt.goRev [true, true, false, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s3 : (c5_c2_bt.goRev [true, false, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, false]) c5_c2_c1 c5_c2_c2
private theorem c5_c2_s4 : (c5_c2_bt.goRev [false, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, false]) c5_c2_c0 c5_c2_s3
private theorem c5_c2_c5 : (c5_c2_bt.goRev [false, false, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c6 : (c5_c2_bt.goRev [false, true, false, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c7 : (c5_c2_bt.goRev [true, true, false, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s8 : (c5_c2_bt.goRev [true, false, true, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, true, false]) c5_c2_c6 c5_c2_c7
private theorem c5_c2_s9 : (c5_c2_bt.goRev [false, true, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, false]) c5_c2_c5 c5_c2_s8
private theorem c5_c2_c10 : (c5_c2_bt.goRev [false, true, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c11 : (c5_c2_bt.goRev [false, false, true, true, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c12 : (c5_c2_bt.goRev [true, false, true, true, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s13 : (c5_c2_bt.goRev [false, true, true, true, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true, true, false]) c5_c2_c11 c5_c2_c12
private theorem c5_c2_c14 : (c5_c2_bt.goRev [false, true, true, true, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c15 : (c5_c2_bt.goRev [true, true, true, true, true, false]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s16 : (c5_c2_bt.goRev [true, true, true, true, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, true, false]) c5_c2_c14 c5_c2_c15
private theorem c5_c2_s17 : (c5_c2_bt.goRev [true, true, true, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, false]) c5_c2_s13 c5_c2_s16
private theorem c5_c2_s18 : (c5_c2_bt.goRev [true, true, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, false]) c5_c2_c10 c5_c2_s17
private theorem c5_c2_s19 : (c5_c2_bt.goRev [true, false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false]) c5_c2_s9 c5_c2_s18
private theorem c5_c2_s20 : (c5_c2_bt.goRev [false]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false]) c5_c2_s4 c5_c2_s19
private theorem c5_c2_c21 : (c5_c2_bt.goRev [false, false, false, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c22 : (c5_c2_bt.goRev [true, false, false, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s23 : (c5_c2_bt.goRev [false, false, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, false, true]) c5_c2_c21 c5_c2_c22
private theorem c5_c2_c24 : (c5_c2_bt.goRev [false, true, false, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c25 : (c5_c2_bt.goRev [true, true, false, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s26 : (c5_c2_bt.goRev [true, false, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, true]) c5_c2_c24 c5_c2_c25
private theorem c5_c2_s27 : (c5_c2_bt.goRev [false, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true]) c5_c2_s23 c5_c2_s26
private theorem c5_c2_c28 : (c5_c2_bt.goRev [false, false, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c29 : (c5_c2_bt.goRev [true, false, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s30 : (c5_c2_bt.goRev [false, false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, false, true, true]) c5_c2_c28 c5_c2_c29
private theorem c5_c2_c31 : (c5_c2_bt.goRev [false, false, true, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c32 : (c5_c2_bt.goRev [true, false, true, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s33 : (c5_c2_bt.goRev [false, true, false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, false, true, true]) c5_c2_c31 c5_c2_c32
private theorem c5_c2_c34 : (c5_c2_bt.goRev [false, false, true, true, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c35 : (c5_c2_bt.goRev [true, false, true, true, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s36 : (c5_c2_bt.goRev [false, true, true, false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true, false, true, true]) c5_c2_c34 c5_c2_c35
private theorem c5_c2_c37 : (c5_c2_bt.goRev [false, true, true, true, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c38 : (c5_c2_bt.goRev [false, true, true, true, true, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c39 : (c5_c2_bt.goRev [true, true, true, true, true, false, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s40 : (c5_c2_bt.goRev [true, true, true, true, false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, true, false, true, true]) c5_c2_c38 c5_c2_c39
private theorem c5_c2_s41 : (c5_c2_bt.goRev [true, true, true, false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, false, true, true]) c5_c2_c37 c5_c2_s40
private theorem c5_c2_s42 : (c5_c2_bt.goRev [true, true, false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, false, true, true]) c5_c2_s36 c5_c2_s41
private theorem c5_c2_s43 : (c5_c2_bt.goRev [true, false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, true, true]) c5_c2_s33 c5_c2_s42
private theorem c5_c2_s44 : (c5_c2_bt.goRev [false, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true]) c5_c2_s30 c5_c2_s43
private theorem c5_c2_c45 : (c5_c2_bt.goRev [false, false, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c46 : (c5_c2_bt.goRev [false, true, false, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c47 : (c5_c2_bt.goRev [true, true, false, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s48 : (c5_c2_bt.goRev [true, false, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, true, true, true]) c5_c2_c46 c5_c2_c47
private theorem c5_c2_s49 : (c5_c2_bt.goRev [false, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true, true]) c5_c2_c45 c5_c2_s48
private theorem c5_c2_c50 : (c5_c2_bt.goRev [false, false, false, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c51 : (c5_c2_bt.goRev [true, false, false, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s52 : (c5_c2_bt.goRev [false, false, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, false, true, true, true, true]) c5_c2_c50 c5_c2_c51
private theorem c5_c2_c53 : (c5_c2_bt.goRev [false, true, false, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c54 : (c5_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c55 : (c5_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s56 : (c5_c2_bt.goRev [true, true, false, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, false, true, true, true, true]) c5_c2_c54 c5_c2_c55
private theorem c5_c2_s57 : (c5_c2_bt.goRev [true, false, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, true, true, true, true]) c5_c2_c53 c5_c2_s56
private theorem c5_c2_s58 : (c5_c2_bt.goRev [false, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true, true, true]) c5_c2_s52 c5_c2_s57
private theorem c5_c2_c59 : (c5_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c60 : (c5_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s61 : (c5_c2_bt.goRev [false, false, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, false, true, true, true, true, true]) c5_c2_c59 c5_c2_c60
private theorem c5_c2_c62 : (c5_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c63 : (c5_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s64 : (c5_c2_bt.goRev [true, false, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, true, true, true, true, true]) c5_c2_c62 c5_c2_c63
private theorem c5_c2_s65 : (c5_c2_bt.goRev [false, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true, true, true, true]) c5_c2_s61 c5_c2_s64
private theorem c5_c2_c66 : (c5_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c67 : (c5_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c68 : (c5_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s69 : (c5_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, false, true, true, true, true, true, true]) c5_c2_c67 c5_c2_c68
private theorem c5_c2_s70 : (c5_c2_bt.goRev [false, true, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true, true, true, true, true]) c5_c2_c66 c5_c2_s69
private theorem c5_c2_c71 : (c5_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c72 : (c5_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s73 : (c5_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [false, true, true, true, true, true, true, true]) c5_c2_c71 c5_c2_c72
private theorem c5_c2_c74 : (c5_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_c75 : (c5_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c5_c2_pred = true := by decide +kernel
private theorem c5_c2_s76 : (c5_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, true, true, true, true, true]) c5_c2_c74 c5_c2_c75
private theorem c5_c2_s77 : (c5_c2_bt.goRev [true, true, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, true, true, true, true]) c5_c2_s73 c5_c2_s76
private theorem c5_c2_s78 : (c5_c2_bt.goRev [true, true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, true, true, true]) c5_c2_s70 c5_c2_s77
private theorem c5_c2_s79 : (c5_c2_bt.goRev [true, true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, true, true]) c5_c2_s65 c5_c2_s78
private theorem c5_c2_s80 : (c5_c2_bt.goRev [true, true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true, true]) c5_c2_s58 c5_c2_s79
private theorem c5_c2_s81 : (c5_c2_bt.goRev [true, true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true, true]) c5_c2_s49 c5_c2_s80
private theorem c5_c2_s82 : (c5_c2_bt.goRev [true, true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true, true]) c5_c2_s44 c5_c2_s81
private theorem c5_c2_s83 : (c5_c2_bt.goRev [true]).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev [true]) c5_c2_s27 c5_c2_s82
private theorem c5_c2_s84 : (c5_c2_bt.goRev []).check c5_c2_pred = true := BoxTree2D.check_of_lr c5_c2_pred (c5_c2_bt.goRev []) c5_c2_s20 c5_c2_s83
theorem cert_cell5_s1case2_leaf : c5_c2_bt.check c5_c2_pred = true := c5_c2_s84

private def c5_c3_bt : BoxTree2D := ⟨0, 1, 19, 32, 0, 1, 19, 32, MflConj39RegimeIIICell5.treeS1Case3⟩
private def c5_c3_pred : Ball48 → Ball48 → Bool := fun u v => case3FastLeafPred MflConj39RegimeIIICell5.cp 20 u v (bOfInterval 23 200 13 100)
private theorem c5_c3_c0 : (c5_c3_bt.goRev [false, false, false, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c1 : (c5_c3_bt.goRev [false, true, false, false, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c2 : (c5_c3_bt.goRev [true, true, false, false, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s3 : (c5_c3_bt.goRev [true, false, false, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, false, false, false]) c5_c3_c1 c5_c3_c2
private theorem c5_c3_s4 : (c5_c3_bt.goRev [false, false, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, false, false]) c5_c3_c0 c5_c3_s3
private theorem c5_c3_c5 : (c5_c3_bt.goRev [false, true, false, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c6 : (c5_c3_bt.goRev [false, true, true, false, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c7 : (c5_c3_bt.goRev [true, true, true, false, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s8 : (c5_c3_bt.goRev [true, true, false, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, false, false]) c5_c3_c6 c5_c3_c7
private theorem c5_c3_s9 : (c5_c3_bt.goRev [true, false, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, false, false]) c5_c3_c5 c5_c3_s8
private theorem c5_c3_s10 : (c5_c3_bt.goRev [false, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, false]) c5_c3_s4 c5_c3_s9
private theorem c5_c3_c11 : (c5_c3_bt.goRev [false, false, true, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c12 : (c5_c3_bt.goRev [true, false, true, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s13 : (c5_c3_bt.goRev [false, true, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, true, false]) c5_c3_c11 c5_c3_c12
private theorem c5_c3_c14 : (c5_c3_bt.goRev [false, false, true, true, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c15 : (c5_c3_bt.goRev [true, false, true, true, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s16 : (c5_c3_bt.goRev [false, true, true, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, true, true, false]) c5_c3_c14 c5_c3_c15
private theorem c5_c3_c17 : (c5_c3_bt.goRev [false, true, true, true, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c18 : (c5_c3_bt.goRev [true, true, true, true, false]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s19 : (c5_c3_bt.goRev [true, true, true, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, true, false]) c5_c3_c17 c5_c3_c18
private theorem c5_c3_s20 : (c5_c3_bt.goRev [true, true, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, false]) c5_c3_s16 c5_c3_s19
private theorem c5_c3_s21 : (c5_c3_bt.goRev [true, false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, false]) c5_c3_s13 c5_c3_s20
private theorem c5_c3_s22 : (c5_c3_bt.goRev [false]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false]) c5_c3_s10 c5_c3_s21
private theorem c5_c3_c23 : (c5_c3_bt.goRev [false, false, false, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c24 : (c5_c3_bt.goRev [false, true, false, false, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c25 : (c5_c3_bt.goRev [true, true, false, false, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s26 : (c5_c3_bt.goRev [true, false, false, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, false, false, true]) c5_c3_c24 c5_c3_c25
private theorem c5_c3_s27 : (c5_c3_bt.goRev [false, false, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, false, true]) c5_c3_c23 c5_c3_s26
private theorem c5_c3_c28 : (c5_c3_bt.goRev [false, true, false, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c29 : (c5_c3_bt.goRev [true, true, false, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s30 : (c5_c3_bt.goRev [true, false, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, false, true]) c5_c3_c28 c5_c3_c29
private theorem c5_c3_s31 : (c5_c3_bt.goRev [false, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, true]) c5_c3_s27 c5_c3_s30
private theorem c5_c3_c32 : (c5_c3_bt.goRev [false, false, false, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c33 : (c5_c3_bt.goRev [true, false, false, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s34 : (c5_c3_bt.goRev [false, false, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, false, true, true]) c5_c3_c32 c5_c3_c33
private theorem c5_c3_c35 : (c5_c3_bt.goRev [false, true, false, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c36 : (c5_c3_bt.goRev [false, true, true, false, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c37 : (c5_c3_bt.goRev [true, true, true, false, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s38 : (c5_c3_bt.goRev [true, true, false, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, false, true, true]) c5_c3_c36 c5_c3_c37
private theorem c5_c3_s39 : (c5_c3_bt.goRev [true, false, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, false, true, true]) c5_c3_c35 c5_c3_s38
private theorem c5_c3_s40 : (c5_c3_bt.goRev [false, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, true, true]) c5_c3_s34 c5_c3_s39
private theorem c5_c3_c41 : (c5_c3_bt.goRev [false, false, true, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c42 : (c5_c3_bt.goRev [true, false, true, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s43 : (c5_c3_bt.goRev [false, true, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, true, true, true]) c5_c3_c41 c5_c3_c42
private theorem c5_c3_c44 : (c5_c3_bt.goRev [false, false, true, true, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c45 : (c5_c3_bt.goRev [true, false, true, true, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s46 : (c5_c3_bt.goRev [false, true, true, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [false, true, true, true, true]) c5_c3_c44 c5_c3_c45
private theorem c5_c3_c47 : (c5_c3_bt.goRev [false, true, true, true, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c48 : (c5_c3_bt.goRev [false, true, true, true, true, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_c49 : (c5_c3_bt.goRev [true, true, true, true, true, true, true]).check c5_c3_pred = true := by decide +kernel
private theorem c5_c3_s50 : (c5_c3_bt.goRev [true, true, true, true, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, true, true, true, true]) c5_c3_c48 c5_c3_c49
private theorem c5_c3_s51 : (c5_c3_bt.goRev [true, true, true, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, true, true, true]) c5_c3_c47 c5_c3_s50
private theorem c5_c3_s52 : (c5_c3_bt.goRev [true, true, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, true, true]) c5_c3_s46 c5_c3_s51
private theorem c5_c3_s53 : (c5_c3_bt.goRev [true, true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true, true]) c5_c3_s43 c5_c3_s52
private theorem c5_c3_s54 : (c5_c3_bt.goRev [true, true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true, true]) c5_c3_s40 c5_c3_s53
private theorem c5_c3_s55 : (c5_c3_bt.goRev [true]).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev [true]) c5_c3_s31 c5_c3_s54
private theorem c5_c3_s56 : (c5_c3_bt.goRev []).check c5_c3_pred = true := BoxTree2D.check_of_lr c5_c3_pred (c5_c3_bt.goRev []) c5_c3_s22 c5_c3_s55
theorem cert_cell5_s1case3_leaf : c5_c3_bt.check c5_c3_pred = true := c5_c3_s56

end MflConj39RegimeIIILeafCertsCell5
