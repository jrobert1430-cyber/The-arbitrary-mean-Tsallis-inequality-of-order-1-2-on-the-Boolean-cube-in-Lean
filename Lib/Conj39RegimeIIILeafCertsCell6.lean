import Lib.Conj39RegimeIIILeafCertsCore
import Lib.Conj39RegimeIIICell6

open MflKernelCert MflConj39RegimeIII MflConj39RegimeIIIBridge
open MflConj39RegimeIIIFastHelpers MflConj39RegimeIIILeafCertsCore
open MflConj39RegimeIIIS1Case1Fast MflConj39RegimeIIIS1Case2Fast MflConj39RegimeIIIS1Case3Fast
open MflConj39RegimeIIIS3

set_option Elab.async false

namespace MflConj39RegimeIIILeafCertsCell6

theorem cert_cell6_bridgeOk : cellBridgeOk MflConj39RegimeIIICell6.cellParams (bOfInterval 9 100 23 200) true 77 100 41 50 9 100 23 200 = true := by decide +kernel

private def c6_s3_0_bt : BoxTree2D := ⟨-1, 1, -7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell6.treeS3Trap0⟩
private def c6_s3_0_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell6.cp 0 MflConj39RegimeIIICell6.cp.rLo MflConj39RegimeIIICell6.cp.rHi
private theorem c6_s3_0_c0 : (c6_s3_0_bt.goRev []).check c6_s3_0_pred = true := by decide +kernel
theorem cert_cell6_s3_trap0_leaf : c6_s3_0_bt.check c6_s3_0_pred = true := c6_s3_0_c0

private def c6_s3_1_bt : BoxTree2D := ⟨-7, 8, -3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell6.treeS3Trap1⟩
private def c6_s3_1_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell6.cp 1 MflConj39RegimeIIICell6.cp.rLo MflConj39RegimeIIICell6.cp.rHi
private theorem c6_s3_1_c0 : (c6_s3_1_bt.goRev []).check c6_s3_1_pred = true := by decide +kernel
theorem cert_cell6_s3_trap1_leaf : c6_s3_1_bt.check c6_s3_1_pred = true := c6_s3_1_c0

private def c6_s3_2_bt : BoxTree2D := ⟨-3, 8, 3, 8, 0, 1, 1, 1, MflConj39RegimeIIICell6.treeS3Trap2⟩
private def c6_s3_2_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell6.cp 2 MflConj39RegimeIIICell6.cp.rLo MflConj39RegimeIIICell6.cp.rHi
private theorem c6_s3_2_c0 : (c6_s3_2_bt.goRev [false]).check c6_s3_2_pred = true := by decide +kernel
private theorem c6_s3_2_c1 : (c6_s3_2_bt.goRev [true]).check c6_s3_2_pred = true := by decide +kernel
private theorem c6_s3_2_s2 : (c6_s3_2_bt.goRev []).check c6_s3_2_pred = true := BoxTree2D.check_of_lr c6_s3_2_pred (c6_s3_2_bt.goRev []) c6_s3_2_c0 c6_s3_2_c1
theorem cert_cell6_s3_trap2_leaf : c6_s3_2_bt.check c6_s3_2_pred = true := c6_s3_2_s2

private def c6_s3_3_bt : BoxTree2D := ⟨3, 8, 7, 8, 0, 1, 1, 1, MflConj39RegimeIIICell6.treeS3Trap3⟩
private def c6_s3_3_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell6.cp 3 MflConj39RegimeIIICell6.cp.rLo MflConj39RegimeIIICell6.cp.rHi
private theorem c6_s3_3_c0 : (c6_s3_3_bt.goRev [false, false]).check c6_s3_3_pred = true := by decide +kernel
private theorem c6_s3_3_c1 : (c6_s3_3_bt.goRev [true, false]).check c6_s3_3_pred = true := by decide +kernel
private theorem c6_s3_3_s2 : (c6_s3_3_bt.goRev [false]).check c6_s3_3_pred = true := BoxTree2D.check_of_lr c6_s3_3_pred (c6_s3_3_bt.goRev [false]) c6_s3_3_c0 c6_s3_3_c1
private theorem c6_s3_3_c3 : (c6_s3_3_bt.goRev [false, true]).check c6_s3_3_pred = true := by decide +kernel
private theorem c6_s3_3_c4 : (c6_s3_3_bt.goRev [false, true, true]).check c6_s3_3_pred = true := by decide +kernel
private theorem c6_s3_3_c5 : (c6_s3_3_bt.goRev [false, true, true, true]).check c6_s3_3_pred = true := by decide +kernel
private theorem c6_s3_3_c6 : (c6_s3_3_bt.goRev [false, true, true, true, true]).check c6_s3_3_pred = true := by decide +kernel
private theorem c6_s3_3_c7 : (c6_s3_3_bt.goRev [true, true, true, true, true]).check c6_s3_3_pred = true := by decide +kernel
private theorem c6_s3_3_s8 : (c6_s3_3_bt.goRev [true, true, true, true]).check c6_s3_3_pred = true := BoxTree2D.check_of_lr c6_s3_3_pred (c6_s3_3_bt.goRev [true, true, true, true]) c6_s3_3_c6 c6_s3_3_c7
private theorem c6_s3_3_s9 : (c6_s3_3_bt.goRev [true, true, true]).check c6_s3_3_pred = true := BoxTree2D.check_of_lr c6_s3_3_pred (c6_s3_3_bt.goRev [true, true, true]) c6_s3_3_c5 c6_s3_3_s8
private theorem c6_s3_3_s10 : (c6_s3_3_bt.goRev [true, true]).check c6_s3_3_pred = true := BoxTree2D.check_of_lr c6_s3_3_pred (c6_s3_3_bt.goRev [true, true]) c6_s3_3_c4 c6_s3_3_s9
private theorem c6_s3_3_s11 : (c6_s3_3_bt.goRev [true]).check c6_s3_3_pred = true := BoxTree2D.check_of_lr c6_s3_3_pred (c6_s3_3_bt.goRev [true]) c6_s3_3_c3 c6_s3_3_s10
private theorem c6_s3_3_s12 : (c6_s3_3_bt.goRev []).check c6_s3_3_pred = true := BoxTree2D.check_of_lr c6_s3_3_pred (c6_s3_3_bt.goRev []) c6_s3_3_s2 c6_s3_3_s11
theorem cert_cell6_s3_trap3_leaf : c6_s3_3_bt.check c6_s3_3_pred = true := c6_s3_3_s12

private def c6_s3_4_bt : BoxTree2D := ⟨7, 8, 1, 1, 0, 1, 1, 1, MflConj39RegimeIIICell6.treeS3Trap4⟩
private def c6_s3_4_pred : Ball48 → Ball48 → Bool := s3LeafOk MflConj39RegimeIIICell6.cp 4 MflConj39RegimeIIICell6.cp.rLo MflConj39RegimeIIICell6.cp.rHi
private theorem c6_s3_4_c0 : (c6_s3_4_bt.goRev []).check c6_s3_4_pred = true := by decide +kernel
theorem cert_cell6_s3_trap4_leaf : c6_s3_4_bt.check c6_s3_4_pred = true := c6_s3_4_c0

private def c6_c1_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell6.treeS1Case1⟩
private def c6_c1_pred : Ball48 → Ball48 → Bool := case1FastLeafPred MflConj39RegimeIIICell6.cp (bOfInterval 9 100 23 200) 1
private theorem c6_c1_c0 : (c6_c1_bt.goRev [false, false]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c1 : (c6_c1_bt.goRev [false, false, true, false]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c2 : (c6_c1_bt.goRev [true, false, true, false]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s3 : (c6_c1_bt.goRev [false, true, false]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, false]) c6_c1_c1 c6_c1_c2
private theorem c6_c1_c4 : (c6_c1_bt.goRev [false, true, true, false]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c5 : (c6_c1_bt.goRev [false, true, true, true, false]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c6 : (c6_c1_bt.goRev [false, true, true, true, true, false]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c7 : (c6_c1_bt.goRev [true, true, true, true, true, false]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s8 : (c6_c1_bt.goRev [true, true, true, true, false]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true, false]) c6_c1_c6 c6_c1_c7
private theorem c6_c1_s9 : (c6_c1_bt.goRev [true, true, true, false]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, false]) c6_c1_c5 c6_c1_s8
private theorem c6_c1_s10 : (c6_c1_bt.goRev [true, true, false]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, false]) c6_c1_c4 c6_c1_s9
private theorem c6_c1_s11 : (c6_c1_bt.goRev [true, false]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false]) c6_c1_s3 c6_c1_s10
private theorem c6_c1_s12 : (c6_c1_bt.goRev [false]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false]) c6_c1_c0 c6_c1_s11
private theorem c6_c1_c13 : (c6_c1_bt.goRev [false, false, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c14 : (c6_c1_bt.goRev [false, true, false, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c15 : (c6_c1_bt.goRev [false, true, true, false, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c16 : (c6_c1_bt.goRev [false, true, true, true, false, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c17 : (c6_c1_bt.goRev [false, true, true, true, true, false, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c18 : (c6_c1_bt.goRev [true, true, true, true, true, false, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s19 : (c6_c1_bt.goRev [true, true, true, true, false, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true, false, true]) c6_c1_c17 c6_c1_c18
private theorem c6_c1_s20 : (c6_c1_bt.goRev [true, true, true, false, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, false, true]) c6_c1_c16 c6_c1_s19
private theorem c6_c1_s21 : (c6_c1_bt.goRev [true, true, false, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, false, true]) c6_c1_c15 c6_c1_s20
private theorem c6_c1_s22 : (c6_c1_bt.goRev [true, false, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, true]) c6_c1_c14 c6_c1_s21
private theorem c6_c1_s23 : (c6_c1_bt.goRev [false, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true]) c6_c1_c13 c6_c1_s22
private theorem c6_c1_c24 : (c6_c1_bt.goRev [false, false, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c25 : (c6_c1_bt.goRev [false, true, false, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c26 : (c6_c1_bt.goRev [true, true, false, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s27 : (c6_c1_bt.goRev [true, false, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, false, true, true]) c6_c1_c25 c6_c1_c26
private theorem c6_c1_s28 : (c6_c1_bt.goRev [false, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, false, true, true]) c6_c1_c24 c6_c1_s27
private theorem c6_c1_c29 : (c6_c1_bt.goRev [false, false, true, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c30 : (c6_c1_bt.goRev [false, true, false, true, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c31 : (c6_c1_bt.goRev [true, true, false, true, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s32 : (c6_c1_bt.goRev [true, false, true, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, true, false, true, true]) c6_c1_c30 c6_c1_c31
private theorem c6_c1_s33 : (c6_c1_bt.goRev [false, true, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, false, true, true]) c6_c1_c29 c6_c1_s32
private theorem c6_c1_c34 : (c6_c1_bt.goRev [false, true, true, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c35 : (c6_c1_bt.goRev [false, true, true, true, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c36 : (c6_c1_bt.goRev [false, true, true, true, true, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c37 : (c6_c1_bt.goRev [true, true, true, true, true, false, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s38 : (c6_c1_bt.goRev [true, true, true, true, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true, false, true, true]) c6_c1_c36 c6_c1_c37
private theorem c6_c1_s39 : (c6_c1_bt.goRev [true, true, true, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, false, true, true]) c6_c1_c35 c6_c1_s38
private theorem c6_c1_s40 : (c6_c1_bt.goRev [true, true, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, false, true, true]) c6_c1_c34 c6_c1_s39
private theorem c6_c1_s41 : (c6_c1_bt.goRev [true, false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, true, true]) c6_c1_s33 c6_c1_s40
private theorem c6_c1_s42 : (c6_c1_bt.goRev [false, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, true]) c6_c1_s28 c6_c1_s41
private theorem c6_c1_c43 : (c6_c1_bt.goRev [false, false, false, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c44 : (c6_c1_bt.goRev [false, true, false, false, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c45 : (c6_c1_bt.goRev [true, true, false, false, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s46 : (c6_c1_bt.goRev [true, false, false, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, false, true, true, true]) c6_c1_c44 c6_c1_c45
private theorem c6_c1_s47 : (c6_c1_bt.goRev [false, false, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, false, true, true, true]) c6_c1_c43 c6_c1_s46
private theorem c6_c1_c48 : (c6_c1_bt.goRev [false, false, true, false, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c49 : (c6_c1_bt.goRev [true, false, true, false, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s50 : (c6_c1_bt.goRev [false, true, false, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, false, true, true, true]) c6_c1_c48 c6_c1_c49
private theorem c6_c1_c51 : (c6_c1_bt.goRev [false, true, true, false, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c52 : (c6_c1_bt.goRev [true, true, true, false, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s53 : (c6_c1_bt.goRev [true, true, false, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, false, true, true, true]) c6_c1_c51 c6_c1_c52
private theorem c6_c1_s54 : (c6_c1_bt.goRev [true, false, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, true, true, true]) c6_c1_s50 c6_c1_s53
private theorem c6_c1_s55 : (c6_c1_bt.goRev [false, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, true, true]) c6_c1_s47 c6_c1_s54
private theorem c6_c1_c56 : (c6_c1_bt.goRev [false, false, false, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c57 : (c6_c1_bt.goRev [true, false, false, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s58 : (c6_c1_bt.goRev [false, false, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, false, true, true, true, true]) c6_c1_c56 c6_c1_c57
private theorem c6_c1_c59 : (c6_c1_bt.goRev [false, false, true, false, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c60 : (c6_c1_bt.goRev [true, false, true, false, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s61 : (c6_c1_bt.goRev [false, true, false, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, false, true, true, true, true]) c6_c1_c59 c6_c1_c60
private theorem c6_c1_c62 : (c6_c1_bt.goRev [false, true, true, false, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c63 : (c6_c1_bt.goRev [true, true, true, false, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s64 : (c6_c1_bt.goRev [true, true, false, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, false, true, true, true, true]) c6_c1_c62 c6_c1_c63
private theorem c6_c1_s65 : (c6_c1_bt.goRev [true, false, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, true, true, true, true]) c6_c1_s61 c6_c1_s64
private theorem c6_c1_s66 : (c6_c1_bt.goRev [false, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, true, true, true]) c6_c1_s58 c6_c1_s65
private theorem c6_c1_c67 : (c6_c1_bt.goRev [false, false, false, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c68 : (c6_c1_bt.goRev [true, false, false, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s69 : (c6_c1_bt.goRev [false, false, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, false, true, true, true, true, true]) c6_c1_c67 c6_c1_c68
private theorem c6_c1_c70 : (c6_c1_bt.goRev [false, true, false, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c71 : (c6_c1_bt.goRev [true, true, false, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s72 : (c6_c1_bt.goRev [true, false, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, true, true, true, true, true]) c6_c1_c70 c6_c1_c71
private theorem c6_c1_s73 : (c6_c1_bt.goRev [false, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, true, true, true, true]) c6_c1_s69 c6_c1_s72
private theorem c6_c1_c74 : (c6_c1_bt.goRev [false, false, true, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c75 : (c6_c1_bt.goRev [false, true, false, true, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c76 : (c6_c1_bt.goRev [true, true, false, true, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s77 : (c6_c1_bt.goRev [true, false, true, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, false, true, true, true, true, true, true]) c6_c1_c75 c6_c1_c76
private theorem c6_c1_s78 : (c6_c1_bt.goRev [false, true, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, true, true, true, true, true]) c6_c1_c74 c6_c1_s77
private theorem c6_c1_c79 : (c6_c1_bt.goRev [false, false, true, true, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c80 : (c6_c1_bt.goRev [true, false, true, true, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s81 : (c6_c1_bt.goRev [false, true, true, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [false, true, true, true, true, true, true, true]) c6_c1_c79 c6_c1_c80
private theorem c6_c1_c82 : (c6_c1_bt.goRev [false, true, true, true, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_c83 : (c6_c1_bt.goRev [true, true, true, true, true, true, true, true, true]).check c6_c1_pred = true := by decide +kernel
private theorem c6_c1_s84 : (c6_c1_bt.goRev [true, true, true, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true, true, true, true, true]) c6_c1_c82 c6_c1_c83
private theorem c6_c1_s85 : (c6_c1_bt.goRev [true, true, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true, true, true, true]) c6_c1_s81 c6_c1_s84
private theorem c6_c1_s86 : (c6_c1_bt.goRev [true, true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true, true, true]) c6_c1_s78 c6_c1_s85
private theorem c6_c1_s87 : (c6_c1_bt.goRev [true, true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true, true]) c6_c1_s73 c6_c1_s86
private theorem c6_c1_s88 : (c6_c1_bt.goRev [true, true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true, true]) c6_c1_s66 c6_c1_s87
private theorem c6_c1_s89 : (c6_c1_bt.goRev [true, true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true, true]) c6_c1_s55 c6_c1_s88
private theorem c6_c1_s90 : (c6_c1_bt.goRev [true, true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true, true]) c6_c1_s42 c6_c1_s89
private theorem c6_c1_s91 : (c6_c1_bt.goRev [true]).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev [true]) c6_c1_s23 c6_c1_s90
private theorem c6_c1_s92 : (c6_c1_bt.goRev []).check c6_c1_pred = true := BoxTree2D.check_of_lr c6_c1_pred (c6_c1_bt.goRev []) c6_c1_s12 c6_c1_s91
theorem cert_cell6_s1case1_leaf : c6_c1_bt.check c6_c1_pred = true := c6_c1_s92

private def c6_c2_bt : BoxTree2D := ⟨0, 1, 1, 1, 0, 1, 13, 16, MflConj39RegimeIIICell6.treeS1Case2⟩
private def c6_c2_pred : Ball48 → Ball48 → Bool := fun u v => case2FastLeafPred MflConj39RegimeIIICell6.cp 1 u v (bOfInterval 9 100 23 200)
private theorem c6_c2_c0 : (c6_c2_bt.goRev [false, false, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c1 : (c6_c2_bt.goRev [false, true, false, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c2 : (c6_c2_bt.goRev [true, true, false, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s3 : (c6_c2_bt.goRev [true, false, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, false]) c6_c2_c1 c6_c2_c2
private theorem c6_c2_s4 : (c6_c2_bt.goRev [false, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, false]) c6_c2_c0 c6_c2_s3
private theorem c6_c2_c5 : (c6_c2_bt.goRev [false, false, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c6 : (c6_c2_bt.goRev [false, true, false, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c7 : (c6_c2_bt.goRev [false, true, true, false, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c8 : (c6_c2_bt.goRev [true, true, true, false, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s9 : (c6_c2_bt.goRev [true, true, false, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, false, true, false]) c6_c2_c7 c6_c2_c8
private theorem c6_c2_s10 : (c6_c2_bt.goRev [true, false, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, false]) c6_c2_c6 c6_c2_s9
private theorem c6_c2_s11 : (c6_c2_bt.goRev [false, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, false]) c6_c2_c5 c6_c2_s10
private theorem c6_c2_c12 : (c6_c2_bt.goRev [false, false, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c13 : (c6_c2_bt.goRev [true, false, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s14 : (c6_c2_bt.goRev [false, true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, false]) c6_c2_c12 c6_c2_c13
private theorem c6_c2_c15 : (c6_c2_bt.goRev [false, false, true, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c16 : (c6_c2_bt.goRev [false, true, false, true, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c17 : (c6_c2_bt.goRev [true, true, false, true, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s18 : (c6_c2_bt.goRev [true, false, true, true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, true, true, false]) c6_c2_c16 c6_c2_c17
private theorem c6_c2_s19 : (c6_c2_bt.goRev [false, true, true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, true, false]) c6_c2_c15 c6_c2_s18
private theorem c6_c2_c20 : (c6_c2_bt.goRev [false, true, true, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c21 : (c6_c2_bt.goRev [false, true, true, true, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c22 : (c6_c2_bt.goRev [false, true, true, true, true, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c23 : (c6_c2_bt.goRev [true, true, true, true, true, true, true, false]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s24 : (c6_c2_bt.goRev [true, true, true, true, true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, true, true, false]) c6_c2_c22 c6_c2_c23
private theorem c6_c2_s25 : (c6_c2_bt.goRev [true, true, true, true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, true, false]) c6_c2_c21 c6_c2_s24
private theorem c6_c2_s26 : (c6_c2_bt.goRev [true, true, true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, false]) c6_c2_c20 c6_c2_s25
private theorem c6_c2_s27 : (c6_c2_bt.goRev [true, true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, false]) c6_c2_s19 c6_c2_s26
private theorem c6_c2_s28 : (c6_c2_bt.goRev [true, true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, false]) c6_c2_s14 c6_c2_s27
private theorem c6_c2_s29 : (c6_c2_bt.goRev [true, false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false]) c6_c2_s11 c6_c2_s28
private theorem c6_c2_s30 : (c6_c2_bt.goRev [false]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false]) c6_c2_s4 c6_c2_s29
private theorem c6_c2_c31 : (c6_c2_bt.goRev [false, false, false, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c32 : (c6_c2_bt.goRev [true, false, false, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s33 : (c6_c2_bt.goRev [false, false, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, false, true]) c6_c2_c31 c6_c2_c32
private theorem c6_c2_c34 : (c6_c2_bt.goRev [false, true, false, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c35 : (c6_c2_bt.goRev [true, true, false, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s36 : (c6_c2_bt.goRev [true, false, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true]) c6_c2_c34 c6_c2_c35
private theorem c6_c2_s37 : (c6_c2_bt.goRev [false, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true]) c6_c2_s33 c6_c2_s36
private theorem c6_c2_c38 : (c6_c2_bt.goRev [false, false, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c39 : (c6_c2_bt.goRev [true, false, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s40 : (c6_c2_bt.goRev [false, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, false, true, true]) c6_c2_c38 c6_c2_c39
private theorem c6_c2_c41 : (c6_c2_bt.goRev [false, false, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c42 : (c6_c2_bt.goRev [true, false, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s43 : (c6_c2_bt.goRev [false, true, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, false, true, true]) c6_c2_c41 c6_c2_c42
private theorem c6_c2_c44 : (c6_c2_bt.goRev [false, false, true, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c45 : (c6_c2_bt.goRev [false, true, false, true, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c46 : (c6_c2_bt.goRev [true, true, false, true, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s47 : (c6_c2_bt.goRev [true, false, true, true, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, true, false, true, true]) c6_c2_c45 c6_c2_c46
private theorem c6_c2_s48 : (c6_c2_bt.goRev [false, true, true, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, false, true, true]) c6_c2_c44 c6_c2_s47
private theorem c6_c2_c49 : (c6_c2_bt.goRev [false, true, true, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c50 : (c6_c2_bt.goRev [false, true, true, true, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c51 : (c6_c2_bt.goRev [true, true, true, true, true, false, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s52 : (c6_c2_bt.goRev [true, true, true, true, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, false, true, true]) c6_c2_c50 c6_c2_c51
private theorem c6_c2_s53 : (c6_c2_bt.goRev [true, true, true, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, false, true, true]) c6_c2_c49 c6_c2_s52
private theorem c6_c2_s54 : (c6_c2_bt.goRev [true, true, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, false, true, true]) c6_c2_s48 c6_c2_s53
private theorem c6_c2_s55 : (c6_c2_bt.goRev [true, false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, true]) c6_c2_s43 c6_c2_s54
private theorem c6_c2_s56 : (c6_c2_bt.goRev [false, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true]) c6_c2_s40 c6_c2_s55
private theorem c6_c2_c57 : (c6_c2_bt.goRev [false, false, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c58 : (c6_c2_bt.goRev [false, true, false, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c59 : (c6_c2_bt.goRev [true, true, false, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s60 : (c6_c2_bt.goRev [true, false, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, true, true]) c6_c2_c58 c6_c2_c59
private theorem c6_c2_s61 : (c6_c2_bt.goRev [false, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, true]) c6_c2_c57 c6_c2_s60
private theorem c6_c2_c62 : (c6_c2_bt.goRev [false, false, false, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c63 : (c6_c2_bt.goRev [true, false, false, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s64 : (c6_c2_bt.goRev [false, false, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, false, true, true, true, true]) c6_c2_c62 c6_c2_c63
private theorem c6_c2_c65 : (c6_c2_bt.goRev [false, true, false, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c66 : (c6_c2_bt.goRev [false, true, true, false, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c67 : (c6_c2_bt.goRev [true, true, true, false, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s68 : (c6_c2_bt.goRev [true, true, false, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, false, true, true, true, true]) c6_c2_c66 c6_c2_c67
private theorem c6_c2_s69 : (c6_c2_bt.goRev [true, false, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, true, true, true]) c6_c2_c65 c6_c2_s68
private theorem c6_c2_s70 : (c6_c2_bt.goRev [false, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, true, true]) c6_c2_s64 c6_c2_s69
private theorem c6_c2_c71 : (c6_c2_bt.goRev [false, false, false, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c72 : (c6_c2_bt.goRev [true, false, false, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s73 : (c6_c2_bt.goRev [false, false, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, false, true, true, true, true, true]) c6_c2_c71 c6_c2_c72
private theorem c6_c2_c74 : (c6_c2_bt.goRev [false, false, true, false, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c75 : (c6_c2_bt.goRev [true, false, true, false, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s76 : (c6_c2_bt.goRev [false, true, false, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, false, true, true, true, true, true]) c6_c2_c74 c6_c2_c75
private theorem c6_c2_c77 : (c6_c2_bt.goRev [false, true, true, false, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c78 : (c6_c2_bt.goRev [true, true, true, false, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s79 : (c6_c2_bt.goRev [true, true, false, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, false, true, true, true, true, true]) c6_c2_c77 c6_c2_c78
private theorem c6_c2_s80 : (c6_c2_bt.goRev [true, false, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, true, true, true, true]) c6_c2_s76 c6_c2_s79
private theorem c6_c2_s81 : (c6_c2_bt.goRev [false, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, true, true, true]) c6_c2_s73 c6_c2_s80
private theorem c6_c2_c82 : (c6_c2_bt.goRev [false, false, false, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c83 : (c6_c2_bt.goRev [true, false, false, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s84 : (c6_c2_bt.goRev [false, false, true, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, false, true, true, true, true, true, true]) c6_c2_c82 c6_c2_c83
private theorem c6_c2_c85 : (c6_c2_bt.goRev [false, true, false, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c86 : (c6_c2_bt.goRev [true, true, false, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s87 : (c6_c2_bt.goRev [true, false, true, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, false, true, true, true, true, true, true]) c6_c2_c85 c6_c2_c86
private theorem c6_c2_s88 : (c6_c2_bt.goRev [false, true, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, true, true, true, true]) c6_c2_s84 c6_c2_s87
private theorem c6_c2_c89 : (c6_c2_bt.goRev [false, false, true, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c90 : (c6_c2_bt.goRev [true, false, true, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s91 : (c6_c2_bt.goRev [false, true, true, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [false, true, true, true, true, true, true, true]) c6_c2_c89 c6_c2_c90
private theorem c6_c2_c92 : (c6_c2_bt.goRev [false, true, true, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_c93 : (c6_c2_bt.goRev [true, true, true, true, true, true, true, true, true]).check c6_c2_pred = true := by decide +kernel
private theorem c6_c2_s94 : (c6_c2_bt.goRev [true, true, true, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, true, true, true, true]) c6_c2_c92 c6_c2_c93
private theorem c6_c2_s95 : (c6_c2_bt.goRev [true, true, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, true, true, true]) c6_c2_s91 c6_c2_s94
private theorem c6_c2_s96 : (c6_c2_bt.goRev [true, true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, true, true]) c6_c2_s88 c6_c2_s95
private theorem c6_c2_s97 : (c6_c2_bt.goRev [true, true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true, true]) c6_c2_s81 c6_c2_s96
private theorem c6_c2_s98 : (c6_c2_bt.goRev [true, true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true, true]) c6_c2_s70 c6_c2_s97
private theorem c6_c2_s99 : (c6_c2_bt.goRev [true, true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true, true]) c6_c2_s61 c6_c2_s98
private theorem c6_c2_s100 : (c6_c2_bt.goRev [true, true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true, true]) c6_c2_s56 c6_c2_s99
private theorem c6_c2_s101 : (c6_c2_bt.goRev [true]).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev [true]) c6_c2_s37 c6_c2_s100
private theorem c6_c2_s102 : (c6_c2_bt.goRev []).check c6_c2_pred = true := BoxTree2D.check_of_lr c6_c2_pred (c6_c2_bt.goRev []) c6_c2_s30 c6_c2_s101
theorem cert_cell6_s1case2_leaf : c6_c2_bt.check c6_c2_pred = true := c6_c2_s102

private def c6_c3_bt : BoxTree3D := ⟨0, 1, 19, 32, 0, 1, 19, 32, 9, 100, 23, 200, MflConj39RegimeIIICell6.treeS1Case3⟩
private def c6_c3_pred : Ball48 → Ball48 → Ball48 → Bool := case3FastLeafPred MflConj39RegimeIIICell6.cp 20
private theorem c6_c3_c0 : (c6_c3_bt.goRev [false, false, false, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c1 : (c6_c3_bt.goRev [true, false, false, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s2 : (c6_c3_bt.goRev [false, false, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false, false]) c6_c3_c0 c6_c3_c1
private theorem c6_c3_c3 : (c6_c3_bt.goRev [false, true, false, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c4 : (c6_c3_bt.goRev [false, true, true, false, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c5 : (c6_c3_bt.goRev [true, true, true, false, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s6 : (c6_c3_bt.goRev [true, true, false, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, false, false]) c6_c3_c4 c6_c3_c5
private theorem c6_c3_s7 : (c6_c3_bt.goRev [true, false, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, false, false]) c6_c3_c3 c6_c3_s6
private theorem c6_c3_s8 : (c6_c3_bt.goRev [false, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false]) c6_c3_s2 c6_c3_s7
private theorem c6_c3_c9 : (c6_c3_bt.goRev [false, false, false, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c10 : (c6_c3_bt.goRev [true, false, false, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s11 : (c6_c3_bt.goRev [false, false, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, false, false]) c6_c3_c9 c6_c3_c10
private theorem c6_c3_c12 : (c6_c3_bt.goRev [false, true, false, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c13 : (c6_c3_bt.goRev [true, true, false, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s14 : (c6_c3_bt.goRev [true, false, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, false, false]) c6_c3_c12 c6_c3_c13
private theorem c6_c3_s15 : (c6_c3_bt.goRev [false, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false, false]) c6_c3_s11 c6_c3_s14
private theorem c6_c3_c16 : (c6_c3_bt.goRev [false, false, false, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c17 : (c6_c3_bt.goRev [true, false, false, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s18 : (c6_c3_bt.goRev [false, false, true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, true, false, false]) c6_c3_c16 c6_c3_c17
private theorem c6_c3_c19 : (c6_c3_bt.goRev [false, true, false, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c20 : (c6_c3_bt.goRev [true, true, false, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s21 : (c6_c3_bt.goRev [true, false, true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, true, false, false]) c6_c3_c19 c6_c3_c20
private theorem c6_c3_s22 : (c6_c3_bt.goRev [false, true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, false, false]) c6_c3_s18 c6_c3_s21
private theorem c6_c3_c23 : (c6_c3_bt.goRev [false, false, true, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c24 : (c6_c3_bt.goRev [true, false, true, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s25 : (c6_c3_bt.goRev [false, true, true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, true, false, false]) c6_c3_c23 c6_c3_c24
private theorem c6_c3_c26 : (c6_c3_bt.goRev [false, true, true, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c27 : (c6_c3_bt.goRev [false, true, true, true, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c28 : (c6_c3_bt.goRev [true, true, true, true, true, true, false, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s29 : (c6_c3_bt.goRev [true, true, true, true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, true, true, false, false]) c6_c3_c27 c6_c3_c28
private theorem c6_c3_s30 : (c6_c3_bt.goRev [true, true, true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, true, false, false]) c6_c3_c26 c6_c3_s29
private theorem c6_c3_s31 : (c6_c3_bt.goRev [true, true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, false, false]) c6_c3_s25 c6_c3_s30
private theorem c6_c3_s32 : (c6_c3_bt.goRev [true, true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, false]) c6_c3_s22 c6_c3_s31
private theorem c6_c3_s33 : (c6_c3_bt.goRev [true, false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, false]) c6_c3_s15 c6_c3_s32
private theorem c6_c3_s34 : (c6_c3_bt.goRev [false, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false]) c6_c3_s8 c6_c3_s33
private theorem c6_c3_c35 : (c6_c3_bt.goRev [false, false, false, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c36 : (c6_c3_bt.goRev [false, true, false, false, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c37 : (c6_c3_bt.goRev [true, true, false, false, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s38 : (c6_c3_bt.goRev [true, false, false, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, false, true, false]) c6_c3_c36 c6_c3_c37
private theorem c6_c3_s39 : (c6_c3_bt.goRev [false, false, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, false]) c6_c3_c35 c6_c3_s38
private theorem c6_c3_c40 : (c6_c3_bt.goRev [false, true, false, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c41 : (c6_c3_bt.goRev [true, true, false, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s42 : (c6_c3_bt.goRev [true, false, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, false]) c6_c3_c40 c6_c3_c41
private theorem c6_c3_s43 : (c6_c3_bt.goRev [false, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false]) c6_c3_s39 c6_c3_s42
private theorem c6_c3_c44 : (c6_c3_bt.goRev [false, false, false, false, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c45 : (c6_c3_bt.goRev [true, false, false, false, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s46 : (c6_c3_bt.goRev [false, false, false, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false, true, true, false]) c6_c3_c44 c6_c3_c45
private theorem c6_c3_c47 : (c6_c3_bt.goRev [true, false, false, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s48 : (c6_c3_bt.goRev [false, false, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, true, false]) c6_c3_s46 c6_c3_c47
private theorem c6_c3_c49 : (c6_c3_bt.goRev [false, false, true, false, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c50 : (c6_c3_bt.goRev [true, false, true, false, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s51 : (c6_c3_bt.goRev [false, true, false, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false, true, true, false]) c6_c3_c49 c6_c3_c50
private theorem c6_c3_c52 : (c6_c3_bt.goRev [false, true, true, false, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c53 : (c6_c3_bt.goRev [true, true, true, false, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s54 : (c6_c3_bt.goRev [true, true, false, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, true, true, false]) c6_c3_c52 c6_c3_c53
private theorem c6_c3_s55 : (c6_c3_bt.goRev [true, false, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, true, false]) c6_c3_s51 c6_c3_s54
private theorem c6_c3_s56 : (c6_c3_bt.goRev [false, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, false]) c6_c3_s48 c6_c3_s55
private theorem c6_c3_c57 : (c6_c3_bt.goRev [false, false, true, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c58 : (c6_c3_bt.goRev [true, false, true, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s59 : (c6_c3_bt.goRev [false, true, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, true, false]) c6_c3_c57 c6_c3_c58
private theorem c6_c3_c60 : (c6_c3_bt.goRev [false, true, true, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c61 : (c6_c3_bt.goRev [true, true, true, true, true, false]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s62 : (c6_c3_bt.goRev [true, true, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, true, false]) c6_c3_c60 c6_c3_c61
private theorem c6_c3_s63 : (c6_c3_bt.goRev [true, true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, false]) c6_c3_s59 c6_c3_s62
private theorem c6_c3_s64 : (c6_c3_bt.goRev [true, true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false]) c6_c3_s56 c6_c3_s63
private theorem c6_c3_s65 : (c6_c3_bt.goRev [true, false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false]) c6_c3_s43 c6_c3_s64
private theorem c6_c3_s66 : (c6_c3_bt.goRev [false]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false]) c6_c3_s34 c6_c3_s65
private theorem c6_c3_c67 : (c6_c3_bt.goRev [false, false, false, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c68 : (c6_c3_bt.goRev [true, false, false, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s69 : (c6_c3_bt.goRev [false, false, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false, false, true]) c6_c3_c67 c6_c3_c68
private theorem c6_c3_c70 : (c6_c3_bt.goRev [true, false, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s71 : (c6_c3_bt.goRev [false, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false, true]) c6_c3_s69 c6_c3_c70
private theorem c6_c3_c72 : (c6_c3_bt.goRev [false, false, false, true, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c73 : (c6_c3_bt.goRev [true, false, false, true, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s74 : (c6_c3_bt.goRev [false, false, true, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, false, false, true]) c6_c3_c72 c6_c3_c73
private theorem c6_c3_c75 : (c6_c3_bt.goRev [false, true, false, true, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c76 : (c6_c3_bt.goRev [true, true, false, true, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s77 : (c6_c3_bt.goRev [true, false, true, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, false, false, true]) c6_c3_c75 c6_c3_c76
private theorem c6_c3_s78 : (c6_c3_bt.goRev [false, true, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false, false, true]) c6_c3_s74 c6_c3_s77
private theorem c6_c3_c79 : (c6_c3_bt.goRev [false, true, true, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c80 : (c6_c3_bt.goRev [false, true, true, true, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c81 : (c6_c3_bt.goRev [true, true, true, true, false, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s82 : (c6_c3_bt.goRev [true, true, true, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, false, false, true]) c6_c3_c80 c6_c3_c81
private theorem c6_c3_s83 : (c6_c3_bt.goRev [true, true, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, false, true]) c6_c3_c79 c6_c3_s82
private theorem c6_c3_s84 : (c6_c3_bt.goRev [true, false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, false, true]) c6_c3_s78 c6_c3_s83
private theorem c6_c3_s85 : (c6_c3_bt.goRev [false, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true]) c6_c3_s71 c6_c3_s84
private theorem c6_c3_c86 : (c6_c3_bt.goRev [false, false, true, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c87 : (c6_c3_bt.goRev [true, false, true, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s88 : (c6_c3_bt.goRev [false, true, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false, true]) c6_c3_c86 c6_c3_c87
private theorem c6_c3_c89 : (c6_c3_bt.goRev [false, false, true, true, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c90 : (c6_c3_bt.goRev [true, false, true, true, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s91 : (c6_c3_bt.goRev [false, true, true, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, false, true]) c6_c3_c89 c6_c3_c90
private theorem c6_c3_c92 : (c6_c3_bt.goRev [false, true, true, true, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c93 : (c6_c3_bt.goRev [true, true, true, true, false, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s94 : (c6_c3_bt.goRev [true, true, true, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, false, true]) c6_c3_c92 c6_c3_c93
private theorem c6_c3_s95 : (c6_c3_bt.goRev [true, true, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, true]) c6_c3_s91 c6_c3_s94
private theorem c6_c3_s96 : (c6_c3_bt.goRev [true, false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true]) c6_c3_s88 c6_c3_s95
private theorem c6_c3_s97 : (c6_c3_bt.goRev [false, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true]) c6_c3_s85 c6_c3_s96
private theorem c6_c3_c98 : (c6_c3_bt.goRev [false, false, false, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c99 : (c6_c3_bt.goRev [true, false, false, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s100 : (c6_c3_bt.goRev [false, false, false, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false, false, true, true]) c6_c3_c98 c6_c3_c99
private theorem c6_c3_c101 : (c6_c3_bt.goRev [false, true, false, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c102 : (c6_c3_bt.goRev [true, true, false, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s103 : (c6_c3_bt.goRev [true, false, false, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, false, false, true, true]) c6_c3_c101 c6_c3_c102
private theorem c6_c3_s104 : (c6_c3_bt.goRev [false, false, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false, true, true]) c6_c3_s100 c6_c3_s103
private theorem c6_c3_c105 : (c6_c3_bt.goRev [false, false, true, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c106 : (c6_c3_bt.goRev [true, false, true, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s107 : (c6_c3_bt.goRev [false, true, false, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false, false, true, true]) c6_c3_c105 c6_c3_c106
private theorem c6_c3_c108 : (c6_c3_bt.goRev [false, true, true, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c109 : (c6_c3_bt.goRev [true, true, true, false, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s110 : (c6_c3_bt.goRev [true, true, false, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, false, true, true]) c6_c3_c108 c6_c3_c109
private theorem c6_c3_s111 : (c6_c3_bt.goRev [true, false, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, false, true, true]) c6_c3_s107 c6_c3_s110
private theorem c6_c3_s112 : (c6_c3_bt.goRev [false, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, true]) c6_c3_s104 c6_c3_s111
private theorem c6_c3_c113 : (c6_c3_bt.goRev [false, false, false, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c114 : (c6_c3_bt.goRev [true, false, false, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s115 : (c6_c3_bt.goRev [false, false, true, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, false, true, true]) c6_c3_c113 c6_c3_c114
private theorem c6_c3_c116 : (c6_c3_bt.goRev [false, true, false, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c117 : (c6_c3_bt.goRev [true, true, false, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s118 : (c6_c3_bt.goRev [true, false, true, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, false, true, true]) c6_c3_c116 c6_c3_c117
private theorem c6_c3_s119 : (c6_c3_bt.goRev [false, true, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false, true, true]) c6_c3_s115 c6_c3_s118
private theorem c6_c3_c120 : (c6_c3_bt.goRev [false, false, true, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c121 : (c6_c3_bt.goRev [true, false, true, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s122 : (c6_c3_bt.goRev [false, true, true, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, false, true, true]) c6_c3_c120 c6_c3_c121
private theorem c6_c3_c123 : (c6_c3_bt.goRev [false, true, true, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c124 : (c6_c3_bt.goRev [true, true, true, true, false, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s125 : (c6_c3_bt.goRev [true, true, true, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, false, true, true]) c6_c3_c123 c6_c3_c124
private theorem c6_c3_s126 : (c6_c3_bt.goRev [true, true, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, true, true]) c6_c3_s122 c6_c3_s125
private theorem c6_c3_s127 : (c6_c3_bt.goRev [true, false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, true]) c6_c3_s119 c6_c3_s126
private theorem c6_c3_s128 : (c6_c3_bt.goRev [false, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true]) c6_c3_s112 c6_c3_s127
private theorem c6_c3_c129 : (c6_c3_bt.goRev [false, false, false, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c130 : (c6_c3_bt.goRev [true, false, false, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s131 : (c6_c3_bt.goRev [false, false, false, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, false, true, true, true]) c6_c3_c129 c6_c3_c130
private theorem c6_c3_c132 : (c6_c3_bt.goRev [false, true, false, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c133 : (c6_c3_bt.goRev [true, true, false, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s134 : (c6_c3_bt.goRev [true, false, false, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, false, true, true, true]) c6_c3_c132 c6_c3_c133
private theorem c6_c3_s135 : (c6_c3_bt.goRev [false, false, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, true, true]) c6_c3_s131 c6_c3_s134
private theorem c6_c3_c136 : (c6_c3_bt.goRev [false, false, true, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c137 : (c6_c3_bt.goRev [true, false, true, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s138 : (c6_c3_bt.goRev [false, true, false, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, false, true, true, true]) c6_c3_c136 c6_c3_c137
private theorem c6_c3_c139 : (c6_c3_bt.goRev [false, true, true, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c140 : (c6_c3_bt.goRev [true, true, true, false, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s141 : (c6_c3_bt.goRev [true, true, false, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, true, true, true]) c6_c3_c139 c6_c3_c140
private theorem c6_c3_s142 : (c6_c3_bt.goRev [true, false, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, true, true]) c6_c3_s138 c6_c3_s141
private theorem c6_c3_s143 : (c6_c3_bt.goRev [false, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, true]) c6_c3_s135 c6_c3_s142
private theorem c6_c3_c144 : (c6_c3_bt.goRev [false, false, false, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c145 : (c6_c3_bt.goRev [true, false, false, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s146 : (c6_c3_bt.goRev [false, false, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, false, true, true, true, true]) c6_c3_c144 c6_c3_c145
private theorem c6_c3_c147 : (c6_c3_bt.goRev [false, true, false, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c148 : (c6_c3_bt.goRev [false, true, true, false, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c149 : (c6_c3_bt.goRev [true, true, true, false, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s150 : (c6_c3_bt.goRev [true, true, false, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, false, true, true, true, true]) c6_c3_c148 c6_c3_c149
private theorem c6_c3_s151 : (c6_c3_bt.goRev [true, false, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, true, true, true]) c6_c3_c147 c6_c3_s150
private theorem c6_c3_s152 : (c6_c3_bt.goRev [false, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, true, true]) c6_c3_s146 c6_c3_s151
private theorem c6_c3_c153 : (c6_c3_bt.goRev [false, false, true, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c154 : (c6_c3_bt.goRev [false, true, false, true, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c155 : (c6_c3_bt.goRev [true, true, false, true, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s156 : (c6_c3_bt.goRev [true, false, true, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, false, true, true, true, true, true]) c6_c3_c154 c6_c3_c155
private theorem c6_c3_s157 : (c6_c3_bt.goRev [false, true, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, true, true, true]) c6_c3_c153 c6_c3_s156
private theorem c6_c3_c158 : (c6_c3_bt.goRev [false, false, true, true, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c159 : (c6_c3_bt.goRev [true, false, true, true, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s160 : (c6_c3_bt.goRev [false, true, true, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [false, true, true, true, true, true, true]) c6_c3_c158 c6_c3_c159
private theorem c6_c3_c161 : (c6_c3_bt.goRev [false, true, true, true, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_c162 : (c6_c3_bt.goRev [true, true, true, true, true, true, true, true]).check c6_c3_pred = true := by decide +kernel
private theorem c6_c3_s163 : (c6_c3_bt.goRev [true, true, true, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, true, true, true, true]) c6_c3_c161 c6_c3_c162
private theorem c6_c3_s164 : (c6_c3_bt.goRev [true, true, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, true, true, true]) c6_c3_s160 c6_c3_s163
private theorem c6_c3_s165 : (c6_c3_bt.goRev [true, true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, true, true]) c6_c3_s157 c6_c3_s164
private theorem c6_c3_s166 : (c6_c3_bt.goRev [true, true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true, true]) c6_c3_s152 c6_c3_s165
private theorem c6_c3_s167 : (c6_c3_bt.goRev [true, true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true, true]) c6_c3_s143 c6_c3_s166
private theorem c6_c3_s168 : (c6_c3_bt.goRev [true, true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true, true]) c6_c3_s128 c6_c3_s167
private theorem c6_c3_s169 : (c6_c3_bt.goRev [true]).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev [true]) c6_c3_s97 c6_c3_s168
private theorem c6_c3_s170 : (c6_c3_bt.goRev []).check c6_c3_pred = true := BoxTree3D.check_of_lr c6_c3_pred (c6_c3_bt.goRev []) c6_c3_s66 c6_c3_s169
theorem cert_cell6_s1case3_leaf : c6_c3_bt.check c6_c3_pred = true := c6_c3_s170

end MflConj39RegimeIIILeafCertsCell6
