import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell2

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell2

theorem cert_cell2_bridgeOk : cellBridgeOk MflConj39RegimeIIICell2.cellParams (bOfInterval 31 200 4 25) true 17 25 69 100 31 200 4 25 = true := by decide +kernel

private def c2_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell2.treeS3Trap0⟩
private def c2_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell2.cp 0 MflConj39RegimeIIICell2.cp.rLo MflConj39RegimeIIICell2.cp.rHi
private theorem c2_s3_0_c0 : (c2_s3_0_bt.goRev []).check c2_s3_0_pred = true := by decide +kernel
theorem cert_cell2_s3_trap0_leaf : c2_s3_0_bt.check c2_s3_0_pred = true := c2_s3_0_c0

private def c2_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell2.treeS3Trap1⟩
private def c2_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell2.cp 1 MflConj39RegimeIIICell2.cp.rLo MflConj39RegimeIIICell2.cp.rHi
private theorem c2_s3_1_c0 : (c2_s3_1_bt.goRev [false]).check c2_s3_1_pred = true := by decide +kernel
private theorem c2_s3_1_c1 : (c2_s3_1_bt.goRev [true]).check c2_s3_1_pred = true := by decide +kernel
private theorem c2_s3_1_s2 : (c2_s3_1_bt.goRev []).check c2_s3_1_pred = true := BoxTree2D.check_of_lr c2_s3_1_pred (c2_s3_1_bt.goRev []) c2_s3_1_c0 c2_s3_1_c1
theorem cert_cell2_s3_trap1_leaf : c2_s3_1_bt.check c2_s3_1_pred = true := c2_s3_1_s2

private def c2_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell2.treeS3Trap2⟩
private def c2_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell2.cp 2 MflConj39RegimeIIICell2.cp.rLo MflConj39RegimeIIICell2.cp.rHi
private theorem c2_s3_2_c0 : (c2_s3_2_bt.goRev [false]).check c2_s3_2_pred = true := by decide +kernel
private theorem c2_s3_2_c1 : (c2_s3_2_bt.goRev [true]).check c2_s3_2_pred = true := by decide +kernel
private theorem c2_s3_2_s2 : (c2_s3_2_bt.goRev []).check c2_s3_2_pred = true := BoxTree2D.check_of_lr c2_s3_2_pred (c2_s3_2_bt.goRev []) c2_s3_2_c0 c2_s3_2_c1
theorem cert_cell2_s3_trap2_leaf : c2_s3_2_bt.check c2_s3_2_pred = true := c2_s3_2_s2

private def c2_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell2.treeS3Trap3⟩
private def c2_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell2.cp 3 MflConj39RegimeIIICell2.cp.rLo MflConj39RegimeIIICell2.cp.rHi
private theorem c2_s3_3_c0 : (c2_s3_3_bt.goRev [false, false, false]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c1 : (c2_s3_3_bt.goRev [false, true, false, false]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c2 : (c2_s3_3_bt.goRev [true, true, false, false]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_s3 : (c2_s3_3_bt.goRev [true, false, false]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true, false, false]) c2_s3_3_c1 c2_s3_3_c2
private theorem c2_s3_3_s4 : (c2_s3_3_bt.goRev [false, false]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [false, false]) c2_s3_3_c0 c2_s3_3_s3
private theorem c2_s3_3_c5 : (c2_s3_3_bt.goRev [false, true, false]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c6 : (c2_s3_3_bt.goRev [false, true, true, false]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c7 : (c2_s3_3_bt.goRev [true, true, true, false]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_s8 : (c2_s3_3_bt.goRev [true, true, false]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true, true, false]) c2_s3_3_c6 c2_s3_3_c7
private theorem c2_s3_3_s9 : (c2_s3_3_bt.goRev [true, false]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true, false]) c2_s3_3_c5 c2_s3_3_s8
private theorem c2_s3_3_s10 : (c2_s3_3_bt.goRev [false]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [false]) c2_s3_3_s4 c2_s3_3_s9
private theorem c2_s3_3_c11 : (c2_s3_3_bt.goRev [false, false, true]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c12 : (c2_s3_3_bt.goRev [false, true, false, true]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c13 : (c2_s3_3_bt.goRev [true, true, false, true]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_s14 : (c2_s3_3_bt.goRev [true, false, true]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true, false, true]) c2_s3_3_c12 c2_s3_3_c13
private theorem c2_s3_3_s15 : (c2_s3_3_bt.goRev [false, true]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [false, true]) c2_s3_3_c11 c2_s3_3_s14
private theorem c2_s3_3_c16 : (c2_s3_3_bt.goRev [false, true, true]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c17 : (c2_s3_3_bt.goRev [false, true, true, true]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c18 : (c2_s3_3_bt.goRev [false, true, true, true, true]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_c19 : (c2_s3_3_bt.goRev [true, true, true, true, true]).check c2_s3_3_pred = true := by decide +kernel
private theorem c2_s3_3_s20 : (c2_s3_3_bt.goRev [true, true, true, true]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true, true, true, true]) c2_s3_3_c18 c2_s3_3_c19
private theorem c2_s3_3_s21 : (c2_s3_3_bt.goRev [true, true, true]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true, true, true]) c2_s3_3_c17 c2_s3_3_s20
private theorem c2_s3_3_s22 : (c2_s3_3_bt.goRev [true, true]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true, true]) c2_s3_3_c16 c2_s3_3_s21
private theorem c2_s3_3_s23 : (c2_s3_3_bt.goRev [true]).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev [true]) c2_s3_3_s15 c2_s3_3_s22
private theorem c2_s3_3_s24 : (c2_s3_3_bt.goRev []).check c2_s3_3_pred = true := BoxTree2D.check_of_lr c2_s3_3_pred (c2_s3_3_bt.goRev []) c2_s3_3_s10 c2_s3_3_s23
theorem cert_cell2_s3_trap3_leaf : c2_s3_3_bt.check c2_s3_3_pred = true := c2_s3_3_s24

private def c2_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell2.treeS3Trap4⟩
private def c2_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell2.cp 4 MflConj39RegimeIIICell2.cp.rLo MflConj39RegimeIIICell2.cp.rHi
private theorem c2_s3_4_c0 : (c2_s3_4_bt.goRev [false, false]).check c2_s3_4_pred = true := by decide +kernel
private theorem c2_s3_4_c1 : (c2_s3_4_bt.goRev [true, false]).check c2_s3_4_pred = true := by decide +kernel
private theorem c2_s3_4_s2 : (c2_s3_4_bt.goRev [false]).check c2_s3_4_pred = true := BoxTree2D.check_of_lr c2_s3_4_pred (c2_s3_4_bt.goRev [false]) c2_s3_4_c0 c2_s3_4_c1
private theorem c2_s3_4_c3 : (c2_s3_4_bt.goRev [true]).check c2_s3_4_pred = true := by decide +kernel
private theorem c2_s3_4_s4 : (c2_s3_4_bt.goRev []).check c2_s3_4_pred = true := BoxTree2D.check_of_lr c2_s3_4_pred (c2_s3_4_bt.goRev []) c2_s3_4_s2 c2_s3_4_c3
theorem cert_cell2_s3_trap4_leaf : c2_s3_4_bt.check c2_s3_4_pred = true := c2_s3_4_s4

private def c2_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell2.treeS1Case1⟩
private def c2_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell2.cp (bOfInterval 31 200 4 25) 1
private theorem c2_c1_c0 : (c2_c1_bt.goRev [false, false]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c1 : (c2_c1_bt.goRev [false, true, false]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c2 : (c2_c1_bt.goRev [false, true, true, false]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c3 : (c2_c1_bt.goRev [false, true, true, true, false]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c4 : (c2_c1_bt.goRev [false, true, true, true, true, false]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c5 : (c2_c1_bt.goRev [true, true, true, true, true, false]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s6 : (c2_c1_bt.goRev [true, true, true, true, false]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, true, false]) c2_c1_c4 c2_c1_c5
private theorem c2_c1_s7 : (c2_c1_bt.goRev [true, true, true, false]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, false]) c2_c1_c3 c2_c1_s6
private theorem c2_c1_s8 : (c2_c1_bt.goRev [true, true, false]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, false]) c2_c1_c2 c2_c1_s7
private theorem c2_c1_s9 : (c2_c1_bt.goRev [true, false]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false]) c2_c1_c1 c2_c1_s8
private theorem c2_c1_s10 : (c2_c1_bt.goRev [false]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false]) c2_c1_c0 c2_c1_s9
private theorem c2_c1_c11 : (c2_c1_bt.goRev [false, false, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c12 : (c2_c1_bt.goRev [false, true, false, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c13 : (c2_c1_bt.goRev [false, true, true, false, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c14 : (c2_c1_bt.goRev [false, true, true, true, false, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c15 : (c2_c1_bt.goRev [false, true, true, true, true, false, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c16 : (c2_c1_bt.goRev [true, true, true, true, true, false, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s17 : (c2_c1_bt.goRev [true, true, true, true, false, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, true, false, true]) c2_c1_c15 c2_c1_c16
private theorem c2_c1_s18 : (c2_c1_bt.goRev [true, true, true, false, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, false, true]) c2_c1_c14 c2_c1_s17
private theorem c2_c1_s19 : (c2_c1_bt.goRev [true, true, false, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, false, true]) c2_c1_c13 c2_c1_s18
private theorem c2_c1_s20 : (c2_c1_bt.goRev [true, false, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, true]) c2_c1_c12 c2_c1_s19
private theorem c2_c1_s21 : (c2_c1_bt.goRev [false, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true]) c2_c1_c11 c2_c1_s20
private theorem c2_c1_c22 : (c2_c1_bt.goRev [false, false, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c23 : (c2_c1_bt.goRev [false, true, false, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c24 : (c2_c1_bt.goRev [true, true, false, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s25 : (c2_c1_bt.goRev [true, false, false, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, false, true, true]) c2_c1_c23 c2_c1_c24
private theorem c2_c1_s26 : (c2_c1_bt.goRev [false, false, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, false, true, true]) c2_c1_c22 c2_c1_s25
private theorem c2_c1_c27 : (c2_c1_bt.goRev [false, false, true, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c28 : (c2_c1_bt.goRev [true, false, true, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s29 : (c2_c1_bt.goRev [false, true, false, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, false, true, true]) c2_c1_c27 c2_c1_c28
private theorem c2_c1_c30 : (c2_c1_bt.goRev [false, true, true, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c31 : (c2_c1_bt.goRev [false, true, true, true, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c32 : (c2_c1_bt.goRev [true, true, true, true, false, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s33 : (c2_c1_bt.goRev [true, true, true, false, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, false, true, true]) c2_c1_c31 c2_c1_c32
private theorem c2_c1_s34 : (c2_c1_bt.goRev [true, true, false, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, false, true, true]) c2_c1_c30 c2_c1_s33
private theorem c2_c1_s35 : (c2_c1_bt.goRev [true, false, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, true, true]) c2_c1_s29 c2_c1_s34
private theorem c2_c1_s36 : (c2_c1_bt.goRev [false, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, true]) c2_c1_s26 c2_c1_s35
private theorem c2_c1_c37 : (c2_c1_bt.goRev [false, false, false, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c38 : (c2_c1_bt.goRev [true, false, false, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s39 : (c2_c1_bt.goRev [false, false, false, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, false, false, true, true, true]) c2_c1_c37 c2_c1_c38
private theorem c2_c1_c40 : (c2_c1_bt.goRev [false, true, false, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c41 : (c2_c1_bt.goRev [true, true, false, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s42 : (c2_c1_bt.goRev [true, false, false, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, false, true, true, true]) c2_c1_c40 c2_c1_c41
private theorem c2_c1_s43 : (c2_c1_bt.goRev [false, false, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, false, true, true, true]) c2_c1_s39 c2_c1_s42
private theorem c2_c1_c44 : (c2_c1_bt.goRev [false, false, true, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c45 : (c2_c1_bt.goRev [true, false, true, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s46 : (c2_c1_bt.goRev [false, true, false, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, false, true, true, true]) c2_c1_c44 c2_c1_c45
private theorem c2_c1_c47 : (c2_c1_bt.goRev [false, true, true, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c48 : (c2_c1_bt.goRev [true, true, true, false, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s49 : (c2_c1_bt.goRev [true, true, false, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, false, true, true, true]) c2_c1_c47 c2_c1_c48
private theorem c2_c1_s50 : (c2_c1_bt.goRev [true, false, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, true, true, true]) c2_c1_s46 c2_c1_s49
private theorem c2_c1_s51 : (c2_c1_bt.goRev [false, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, true, true]) c2_c1_s43 c2_c1_s50
private theorem c2_c1_c52 : (c2_c1_bt.goRev [false, false, false, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c53 : (c2_c1_bt.goRev [true, false, false, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s54 : (c2_c1_bt.goRev [false, false, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, false, true, true, true, true]) c2_c1_c52 c2_c1_c53
private theorem c2_c1_c55 : (c2_c1_bt.goRev [false, true, false, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c56 : (c2_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c57 : (c2_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s58 : (c2_c1_bt.goRev [true, true, false, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, false, true, true, true, true]) c2_c1_c56 c2_c1_c57
private theorem c2_c1_s59 : (c2_c1_bt.goRev [true, false, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, true, true, true, true]) c2_c1_c55 c2_c1_s58
private theorem c2_c1_s60 : (c2_c1_bt.goRev [false, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, true, true, true]) c2_c1_s54 c2_c1_s59
private theorem c2_c1_c61 : (c2_c1_bt.goRev [false, false, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c62 : (c2_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c63 : (c2_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s64 : (c2_c1_bt.goRev [true, false, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, true, true, true, true, true]) c2_c1_c62 c2_c1_c63
private theorem c2_c1_s65 : (c2_c1_bt.goRev [false, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, true, true, true, true]) c2_c1_c61 c2_c1_s64
private theorem c2_c1_c66 : (c2_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c67 : (c2_c1_bt.goRev [false, true, false, true, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c68 : (c2_c1_bt.goRev [true, true, false, true, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s69 : (c2_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, false, true, true, true, true, true, true]) c2_c1_c67 c2_c1_c68
private theorem c2_c1_s70 : (c2_c1_bt.goRev [false, true, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, true, true, true, true, true]) c2_c1_c66 c2_c1_s69
private theorem c2_c1_c71 : (c2_c1_bt.goRev [false, false, true, true, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c72 : (c2_c1_bt.goRev [true, false, true, true, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s73 : (c2_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [false, true, true, true, true, true, true, true]) c2_c1_c71 c2_c1_c72
private theorem c2_c1_c74 : (c2_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_c75 : (c2_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c2_c1_pred = true := by decide +kernel
private theorem c2_c1_s76 : (c2_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, true, true, true, true, true]) c2_c1_c74 c2_c1_c75
private theorem c2_c1_s77 : (c2_c1_bt.goRev [true, true, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, true, true, true, true]) c2_c1_s73 c2_c1_s76
private theorem c2_c1_s78 : (c2_c1_bt.goRev [true, true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, true, true, true]) c2_c1_s70 c2_c1_s77
private theorem c2_c1_s79 : (c2_c1_bt.goRev [true, true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, true, true]) c2_c1_s65 c2_c1_s78
private theorem c2_c1_s80 : (c2_c1_bt.goRev [true, true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true, true]) c2_c1_s60 c2_c1_s79
private theorem c2_c1_s81 : (c2_c1_bt.goRev [true, true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true, true]) c2_c1_s51 c2_c1_s80
private theorem c2_c1_s82 : (c2_c1_bt.goRev [true, true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true, true]) c2_c1_s36 c2_c1_s81
private theorem c2_c1_s83 : (c2_c1_bt.goRev [true]).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev [true]) c2_c1_s21 c2_c1_s82
private theorem c2_c1_s84 : (c2_c1_bt.goRev []).check c2_c1_pred = true := BoxTree2D.check_of_lr c2_c1_pred (c2_c1_bt.goRev []) c2_c1_s10 c2_c1_s83
theorem cert_cell2_s1case1_leaf : c2_c1_bt.check c2_c1_pred = true := c2_c1_s84

private def c2_c2_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell2.treeS1Case2⟩
private def c2_c2_pred : Ball48 → Ball48 → Bool := fun u v => case2FastLeafPred MflConj39RegimeIIICell2.cp 1 u v (bOfInterval 31 200 4 25)
private theorem c2_c2_c0 : (c2_c2_bt.goRev [false, false, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c1 : (c2_c2_bt.goRev [true, false, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s2 : (c2_c2_bt.goRev [false, false]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, false]) c2_c2_c0 c2_c2_c1
private theorem c2_c2_c3 : (c2_c2_bt.goRev [false, false, true, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c4 : (c2_c2_bt.goRev [true, false, true, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s5 : (c2_c2_bt.goRev [false, true, false]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, false]) c2_c2_c3 c2_c2_c4
private theorem c2_c2_c6 : (c2_c2_bt.goRev [false, true, true, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c7 : (c2_c2_bt.goRev [false, true, true, true, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c8 : (c2_c2_bt.goRev [false, true, true, true, true, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c9 : (c2_c2_bt.goRev [true, true, true, true, true, false]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s10 : (c2_c2_bt.goRev [true, true, true, true, false]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, true, false]) c2_c2_c8 c2_c2_c9
private theorem c2_c2_s11 : (c2_c2_bt.goRev [true, true, true, false]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, false]) c2_c2_c7 c2_c2_s10
private theorem c2_c2_s12 : (c2_c2_bt.goRev [true, true, false]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, false]) c2_c2_c6 c2_c2_s11
private theorem c2_c2_s13 : (c2_c2_bt.goRev [true, false]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, false]) c2_c2_s5 c2_c2_s12
private theorem c2_c2_s14 : (c2_c2_bt.goRev [false]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false]) c2_c2_s2 c2_c2_s13
private theorem c2_c2_c15 : (c2_c2_bt.goRev [false, false, false, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c16 : (c2_c2_bt.goRev [true, false, false, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s17 : (c2_c2_bt.goRev [false, false, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, false, true]) c2_c2_c15 c2_c2_c16
private theorem c2_c2_c18 : (c2_c2_bt.goRev [false, true, false, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c19 : (c2_c2_bt.goRev [true, true, false, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s20 : (c2_c2_bt.goRev [true, false, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, false, true]) c2_c2_c18 c2_c2_c19
private theorem c2_c2_s21 : (c2_c2_bt.goRev [false, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true]) c2_c2_s17 c2_c2_s20
private theorem c2_c2_c22 : (c2_c2_bt.goRev [false, false, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c23 : (c2_c2_bt.goRev [true, false, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s24 : (c2_c2_bt.goRev [false, false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, false, true, true]) c2_c2_c22 c2_c2_c23
private theorem c2_c2_c25 : (c2_c2_bt.goRev [false, false, true, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c26 : (c2_c2_bt.goRev [true, false, true, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s27 : (c2_c2_bt.goRev [false, true, false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, false, true, true]) c2_c2_c25 c2_c2_c26
private theorem c2_c2_c28 : (c2_c2_bt.goRev [false, false, true, true, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c29 : (c2_c2_bt.goRev [true, false, true, true, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s30 : (c2_c2_bt.goRev [false, true, true, false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, true, false, true, true]) c2_c2_c28 c2_c2_c29
private theorem c2_c2_c31 : (c2_c2_bt.goRev [false, true, true, true, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c32 : (c2_c2_bt.goRev [false, true, true, true, true, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c33 : (c2_c2_bt.goRev [true, true, true, true, true, false, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s34 : (c2_c2_bt.goRev [true, true, true, true, false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, true, false, true, true]) c2_c2_c32 c2_c2_c33
private theorem c2_c2_s35 : (c2_c2_bt.goRev [true, true, true, false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, false, true, true]) c2_c2_c31 c2_c2_s34
private theorem c2_c2_s36 : (c2_c2_bt.goRev [true, true, false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, false, true, true]) c2_c2_s30 c2_c2_s35
private theorem c2_c2_s37 : (c2_c2_bt.goRev [true, false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, false, true, true]) c2_c2_s27 c2_c2_s36
private theorem c2_c2_s38 : (c2_c2_bt.goRev [false, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, true]) c2_c2_s24 c2_c2_s37
private theorem c2_c2_c39 : (c2_c2_bt.goRev [false, false, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c40 : (c2_c2_bt.goRev [false, true, false, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c41 : (c2_c2_bt.goRev [true, true, false, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s42 : (c2_c2_bt.goRev [true, false, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, false, true, true, true]) c2_c2_c40 c2_c2_c41
private theorem c2_c2_s43 : (c2_c2_bt.goRev [false, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, true, true]) c2_c2_c39 c2_c2_s42
private theorem c2_c2_c44 : (c2_c2_bt.goRev [false, false, false, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c45 : (c2_c2_bt.goRev [true, false, false, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s46 : (c2_c2_bt.goRev [false, false, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, false, true, true, true, true]) c2_c2_c44 c2_c2_c45
private theorem c2_c2_c47 : (c2_c2_bt.goRev [false, true, false, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c48 : (c2_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c49 : (c2_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s50 : (c2_c2_bt.goRev [true, true, false, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, false, true, true, true, true]) c2_c2_c48 c2_c2_c49
private theorem c2_c2_s51 : (c2_c2_bt.goRev [true, false, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, false, true, true, true, true]) c2_c2_c47 c2_c2_s50
private theorem c2_c2_s52 : (c2_c2_bt.goRev [false, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, true, true, true]) c2_c2_s46 c2_c2_s51
private theorem c2_c2_c53 : (c2_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c54 : (c2_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s55 : (c2_c2_bt.goRev [false, false, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, false, true, true, true, true, true]) c2_c2_c53 c2_c2_c54
private theorem c2_c2_c56 : (c2_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c57 : (c2_c2_bt.goRev [false, true, true, false, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c58 : (c2_c2_bt.goRev [true, true, true, false, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s59 : (c2_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, false, true, true, true, true, true]) c2_c2_c57 c2_c2_c58
private theorem c2_c2_s60 : (c2_c2_bt.goRev [true, false, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, false, true, true, true, true, true]) c2_c2_c56 c2_c2_s59
private theorem c2_c2_s61 : (c2_c2_bt.goRev [false, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, true, true, true, true]) c2_c2_s55 c2_c2_s60
private theorem c2_c2_c62 : (c2_c2_bt.goRev [false, false, false, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c63 : (c2_c2_bt.goRev [true, false, false, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s64 : (c2_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, false, true, true, true, true, true, true]) c2_c2_c62 c2_c2_c63
private theorem c2_c2_c65 : (c2_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c66 : (c2_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s67 : (c2_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, false, true, true, true, true, true, true]) c2_c2_c65 c2_c2_c66
private theorem c2_c2_s68 : (c2_c2_bt.goRev [false, true, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, true, true, true, true, true]) c2_c2_s64 c2_c2_s67
private theorem c2_c2_c69 : (c2_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c70 : (c2_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s71 : (c2_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [false, true, true, true, true, true, true, true]) c2_c2_c69 c2_c2_c70
private theorem c2_c2_c72 : (c2_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_c73 : (c2_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c2_c2_pred = true := by decide +kernel
private theorem c2_c2_s74 : (c2_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, true, true, true, true, true]) c2_c2_c72 c2_c2_c73
private theorem c2_c2_s75 : (c2_c2_bt.goRev [true, true, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, true, true, true, true]) c2_c2_s71 c2_c2_s74
private theorem c2_c2_s76 : (c2_c2_bt.goRev [true, true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, true, true, true]) c2_c2_s68 c2_c2_s75
private theorem c2_c2_s77 : (c2_c2_bt.goRev [true, true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, true, true]) c2_c2_s61 c2_c2_s76
private theorem c2_c2_s78 : (c2_c2_bt.goRev [true, true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true, true]) c2_c2_s52 c2_c2_s77
private theorem c2_c2_s79 : (c2_c2_bt.goRev [true, true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true, true]) c2_c2_s43 c2_c2_s78
private theorem c2_c2_s80 : (c2_c2_bt.goRev [true, true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true, true]) c2_c2_s38 c2_c2_s79
private theorem c2_c2_s81 : (c2_c2_bt.goRev [true]).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev [true]) c2_c2_s21 c2_c2_s80
private theorem c2_c2_s82 : (c2_c2_bt.goRev []).check c2_c2_pred = true := BoxTree2D.check_of_lr c2_c2_pred (c2_c2_bt.goRev []) c2_c2_s14 c2_c2_s81
theorem cert_cell2_s1case2_leaf : c2_c2_bt.check c2_c2_pred = true := c2_c2_s82

private def c2_c3_bt : BoxTree2D := ⟨0, 1, 19, 32, 0, 1, 19, 32, MflConj39RegimeIIICell2.treeS1Case3⟩
private def c2_c3_pred : Ball48 → Ball48 → Bool := fun u v => case3FastLeafPred MflConj39RegimeIIICell2.cp 20 u v (bOfInterval 31 200 4 25)
private theorem c2_c3_c0 : (c2_c3_bt.goRev [false, false, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c1 : (c2_c3_bt.goRev [false, true, false, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c2 : (c2_c3_bt.goRev [false, true, true, false, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c3 : (c2_c3_bt.goRev [true, true, true, false, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s4 : (c2_c3_bt.goRev [true, true, false, false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, false, false]) c2_c3_c2 c2_c3_c3
private theorem c2_c3_s5 : (c2_c3_bt.goRev [true, false, false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, false, false]) c2_c3_c1 c2_c3_s4
private theorem c2_c3_s6 : (c2_c3_bt.goRev [false, false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, false]) c2_c3_c0 c2_c3_s5
private theorem c2_c3_c7 : (c2_c3_bt.goRev [false, false, true, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c8 : (c2_c3_bt.goRev [true, false, true, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s9 : (c2_c3_bt.goRev [false, true, false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, true, false]) c2_c3_c7 c2_c3_c8
private theorem c2_c3_c10 : (c2_c3_bt.goRev [false, false, true, true, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c11 : (c2_c3_bt.goRev [true, false, true, true, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s12 : (c2_c3_bt.goRev [false, true, true, false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, true, true, false]) c2_c3_c10 c2_c3_c11
private theorem c2_c3_c13 : (c2_c3_bt.goRev [true, true, true, false]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s14 : (c2_c3_bt.goRev [true, true, false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, false]) c2_c3_s12 c2_c3_c13
private theorem c2_c3_s15 : (c2_c3_bt.goRev [true, false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, false]) c2_c3_s9 c2_c3_s14
private theorem c2_c3_s16 : (c2_c3_bt.goRev [false]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false]) c2_c3_s6 c2_c3_s15
private theorem c2_c3_c17 : (c2_c3_bt.goRev [false, false, false, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c18 : (c2_c3_bt.goRev [false, true, false, false, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c19 : (c2_c3_bt.goRev [true, true, false, false, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s20 : (c2_c3_bt.goRev [true, false, false, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, false, false, true]) c2_c3_c18 c2_c3_c19
private theorem c2_c3_s21 : (c2_c3_bt.goRev [false, false, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, false, true]) c2_c3_c17 c2_c3_s20
private theorem c2_c3_c22 : (c2_c3_bt.goRev [false, true, false, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c23 : (c2_c3_bt.goRev [false, true, true, false, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c24 : (c2_c3_bt.goRev [true, true, true, false, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s25 : (c2_c3_bt.goRev [true, true, false, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, false, true]) c2_c3_c23 c2_c3_c24
private theorem c2_c3_s26 : (c2_c3_bt.goRev [true, false, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, false, true]) c2_c3_c22 c2_c3_s25
private theorem c2_c3_s27 : (c2_c3_bt.goRev [false, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, true]) c2_c3_s21 c2_c3_s26
private theorem c2_c3_c28 : (c2_c3_bt.goRev [false, false, false, false, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c29 : (c2_c3_bt.goRev [true, false, false, false, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s30 : (c2_c3_bt.goRev [false, false, false, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, false, false, true, true]) c2_c3_c28 c2_c3_c29
private theorem c2_c3_c31 : (c2_c3_bt.goRev [true, false, false, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s32 : (c2_c3_bt.goRev [false, false, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, false, true, true]) c2_c3_s30 c2_c3_c31
private theorem c2_c3_c33 : (c2_c3_bt.goRev [false, true, false, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c34 : (c2_c3_bt.goRev [false, true, true, false, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c35 : (c2_c3_bt.goRev [true, true, true, false, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s36 : (c2_c3_bt.goRev [true, true, false, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, false, true, true]) c2_c3_c34 c2_c3_c35
private theorem c2_c3_s37 : (c2_c3_bt.goRev [true, false, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, false, true, true]) c2_c3_c33 c2_c3_s36
private theorem c2_c3_s38 : (c2_c3_bt.goRev [false, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, true, true]) c2_c3_s32 c2_c3_s37
private theorem c2_c3_c39 : (c2_c3_bt.goRev [false, false, true, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c40 : (c2_c3_bt.goRev [true, false, true, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s41 : (c2_c3_bt.goRev [false, true, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, true, true, true]) c2_c3_c39 c2_c3_c40
private theorem c2_c3_c42 : (c2_c3_bt.goRev [false, false, true, true, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c43 : (c2_c3_bt.goRev [true, false, true, true, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s44 : (c2_c3_bt.goRev [false, true, true, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [false, true, true, true, true]) c2_c3_c42 c2_c3_c43
private theorem c2_c3_c45 : (c2_c3_bt.goRev [false, true, true, true, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c46 : (c2_c3_bt.goRev [false, true, true, true, true, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_c47 : (c2_c3_bt.goRev [true, true, true, true, true, true, true]).check c2_c3_pred = true := by decide +kernel
private theorem c2_c3_s48 : (c2_c3_bt.goRev [true, true, true, true, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, true, true, true, true]) c2_c3_c46 c2_c3_c47
private theorem c2_c3_s49 : (c2_c3_bt.goRev [true, true, true, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, true, true, true]) c2_c3_c45 c2_c3_s48
private theorem c2_c3_s50 : (c2_c3_bt.goRev [true, true, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, true, true]) c2_c3_s44 c2_c3_s49
private theorem c2_c3_s51 : (c2_c3_bt.goRev [true, true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true, true]) c2_c3_s41 c2_c3_s50
private theorem c2_c3_s52 : (c2_c3_bt.goRev [true, true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true, true]) c2_c3_s38 c2_c3_s51
private theorem c2_c3_s53 : (c2_c3_bt.goRev [true]).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev [true]) c2_c3_s27 c2_c3_s52
private theorem c2_c3_s54 : (c2_c3_bt.goRev []).check c2_c3_pred = true := BoxTree2D.check_of_lr c2_c3_pred (c2_c3_bt.goRev []) c2_c3_s16 c2_c3_s53
theorem cert_cell2_s1case3_leaf : c2_c3_bt.check c2_c3_pred = true := c2_c3_s54

end MflConj39RegimeIIILeafCertsCell2
