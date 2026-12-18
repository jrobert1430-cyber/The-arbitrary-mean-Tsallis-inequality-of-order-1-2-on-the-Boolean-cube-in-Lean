/-
  Pure-`Init` Lean 4.36.0 `decide +kernel` S3 traps 3..4 shard for Conjecture 3.9 Regime III
  Cell 1: `rho in [67/100, 17/25]` (`leaves = 1324`, `max_chunk_leaves = 80`).
-/

import Lib.Conj39RegimeIIIBase
import Lib.Conj39RegimeIIICell1Aux

open MflKernelCert
open MflConj39RegimeIII
open MflConj39RegimeIIICell1Aux

set_option Elab.async false

namespace MflConj39RegimeIIICell1S3B

private def treeS3Trap3_c0 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 7 16 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 13 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 13 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 15 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 15 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))

private theorem cert_cell1_s3_trap3_c0 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 1 2 0 1 1 2 treeS3Trap3_c0 = true := by
  decide +kernel

private def treeS3Trap3_c1 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 13 32 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 25 64 (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 27 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))

private theorem cert_cell1_s3_trap3_c1 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 7 16 1 2 3 4 treeS3Trap3_c1 = true := by
  decide +kernel

private def treeS3Trap3_c2 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 25 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 51 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 25 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.splitX 49 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 49 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 49 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 97 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 97 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 99 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 99 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 99 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 51 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 51 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 101 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 101 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 101 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 203 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 103 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 103 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 103 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 205 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 207 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))))

private theorem cert_cell1_s3_trap3_c2 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 13 32 3 4 1 1 treeS3Trap3_c2 = true := by
  decide +kernel

private def treeS3Trap3_c3 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 27 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 53 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 55 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 27 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 53 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 53 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 105 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 105 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 105 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 209 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 211 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 107 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 107 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 107 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 213 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 215 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 55 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 55 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 109 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 109 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 109 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 217 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 219 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 111 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 111 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 111 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 221 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 223 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))))

private theorem cert_cell1_s3_trap3_c3 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 32 7 16 3 4 1 1 treeS3Trap3_c3 = true := by
  decide +kernel

private def treeS3Trap3_s0 : SplitTree2DFast :=
  SplitTree2DFast.splitX 13 32 treeS3Trap3_c2 treeS3Trap3_c3

private theorem cert_cell1_s3_trap3_s0 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 7 16 3 4 1 1 treeS3Trap3_s0 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 7 16 3 4 1 1 13 32 treeS3Trap3_c2 treeS3Trap3_c3 rfl cert_cell1_s3_trap3_c2 cert_cell1_s3_trap3_c3

private def treeS3Trap3_s1 : SplitTree2DFast :=
  SplitTree2DFast.splitY 3 4 treeS3Trap3_c1 treeS3Trap3_s0

private theorem cert_cell1_s3_trap3_s1 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 7 16 1 2 1 1 treeS3Trap3_s1 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 7 16 1 2 1 1 3 4 treeS3Trap3_c1 treeS3Trap3_s0 rfl cert_cell1_s3_trap3_c1 cert_cell1_s3_trap3_s0

private def treeS3Trap3_c4 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 15 32 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 29 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 31 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))

private theorem cert_cell1_s3_trap3_c4 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 7 16 1 2 1 2 3 4 treeS3Trap3_c4 = true := by
  decide +kernel

private def treeS3Trap3_c5 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 29 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 57 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 59 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 29 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 57 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 57 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 113 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 113 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 113 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 225 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 227 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 115 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 115 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 115 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 229 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 231 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 59 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 59 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 117 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 117 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 117 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 233 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 235 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 119 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 119 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 119 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 237 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c5 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 7 16 15 32 3 4 1 1 treeS3Trap3_c5 = true := by
  decide +kernel

private def treeS3Trap3_c6 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 31 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 61 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 63 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 31 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 61 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 61 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 121 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 121 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 123 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 123 256 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 63 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 63 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 125 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 127 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c6 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 15 32 1 2 3 4 1 1 treeS3Trap3_c6 = true := by
  decide +kernel

private def treeS3Trap3_s2 : SplitTree2DFast :=
  SplitTree2DFast.splitX 15 32 treeS3Trap3_c5 treeS3Trap3_c6

private theorem cert_cell1_s3_trap3_s2 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 7 16 1 2 3 4 1 1 treeS3Trap3_s2 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 7 16 1 2 3 4 1 1 15 32 treeS3Trap3_c5 treeS3Trap3_c6 rfl cert_cell1_s3_trap3_c5 cert_cell1_s3_trap3_c6

private def treeS3Trap3_s3 : SplitTree2DFast :=
  SplitTree2DFast.splitY 3 4 treeS3Trap3_c4 treeS3Trap3_s2

private theorem cert_cell1_s3_trap3_s3 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 7 16 1 2 1 2 1 1 treeS3Trap3_s3 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 7 16 1 2 1 2 1 1 3 4 treeS3Trap3_c4 treeS3Trap3_s2 rfl cert_cell1_s3_trap3_c4 cert_cell1_s3_trap3_s2

private def treeS3Trap3_s4 : SplitTree2DFast :=
  SplitTree2DFast.splitX 7 16 treeS3Trap3_s1 treeS3Trap3_s3

private theorem cert_cell1_s3_trap3_s4 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 1 2 1 2 1 1 treeS3Trap3_s4 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 1 2 1 2 1 1 7 16 treeS3Trap3_s1 treeS3Trap3_s3 rfl cert_cell1_s3_trap3_s1 cert_cell1_s3_trap3_s3

private def treeS3Trap3_s5 : SplitTree2DFast :=
  SplitTree2DFast.splitY 1 2 treeS3Trap3_c0 treeS3Trap3_s4

private theorem cert_cell1_s3_trap3_s5 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 1 2 0 1 1 1 treeS3Trap3_s5 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 1 2 0 1 1 1 1 2 treeS3Trap3_c0 treeS3Trap3_s4 rfl cert_cell1_s3_trap3_c0 cert_cell1_s3_trap3_s4

private def treeS3Trap3_c7 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 9 16 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 17 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 17 32 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 19 32 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 37 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 39 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 39 64 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))

private theorem cert_cell1_s3_trap3_c7 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 5 8 0 1 1 2 treeS3Trap3_c7 = true := by
  decide +kernel

private def treeS3Trap3_c8 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 17 32 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 33 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 33 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 35 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 35 64 (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))

private theorem cert_cell1_s3_trap3_c8 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 9 16 1 2 3 4 treeS3Trap3_c8 = true := by
  decide +kernel

private def treeS3Trap3_c9 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 33 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 65 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 67 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 33 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 65 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 65 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 129 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 131 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 131 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 67 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 67 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 133 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 133 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 135 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 135 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))

private theorem cert_cell1_s3_trap3_c9 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 17 32 3 4 1 1 treeS3Trap3_c9 = true := by
  decide +kernel

private def treeS3Trap3_c10 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 35 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 69 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 71 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 71 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 35 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 69 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 69 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 137 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 137 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 139 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 139 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 71 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 71 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 141 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 141 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 143 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 143 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c10 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 17 32 9 16 3 4 1 1 treeS3Trap3_c10 = true := by
  decide +kernel

private def treeS3Trap3_s6 : SplitTree2DFast :=
  SplitTree2DFast.splitX 17 32 treeS3Trap3_c9 treeS3Trap3_c10

private theorem cert_cell1_s3_trap3_s6 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 9 16 3 4 1 1 treeS3Trap3_s6 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 9 16 3 4 1 1 17 32 treeS3Trap3_c9 treeS3Trap3_c10 rfl cert_cell1_s3_trap3_c9 cert_cell1_s3_trap3_c10

private def treeS3Trap3_s7 : SplitTree2DFast :=
  SplitTree2DFast.splitY 3 4 treeS3Trap3_c8 treeS3Trap3_s6

private theorem cert_cell1_s3_trap3_s7 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 9 16 1 2 1 1 treeS3Trap3_s7 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 9 16 1 2 1 1 3 4 treeS3Trap3_c8 treeS3Trap3_s6 rfl cert_cell1_s3_trap3_c8 cert_cell1_s3_trap3_s6

private def treeS3Trap3_c11 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 19 32 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 37 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 37 64 (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 39 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 79 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 39 64 (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 77 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 79 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))

private theorem cert_cell1_s3_trap3_c11 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 9 16 5 8 1 2 3 4 treeS3Trap3_c11 = true := by
  decide +kernel

private def treeS3Trap3_c12 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 37 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 73 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 73 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 75 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 75 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 37 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 73 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 147 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 73 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 145 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 145 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 147 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 147 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 293 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 295 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 75 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 149 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 151 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 75 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 149 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 149 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 297 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 299 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 151 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 151 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 301 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 303 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))))

private theorem cert_cell1_s3_trap3_c12 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 9 16 19 32 3 4 1 1 treeS3Trap3_c12 = true := by
  decide +kernel

private def treeS3Trap3_c13 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 39 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 77 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 77 128 (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 79 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 79 128 (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))

private theorem cert_cell1_s3_trap3_c13 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 19 32 5 8 3 4 7 8 treeS3Trap3_c13 = true := by
  decide +kernel

private def treeS3Trap3_c14 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 39 64 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 77 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 153 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 155 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 77 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 153 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 153 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 305 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 307 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 155 256 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 155 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 309 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 309 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 311 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 311 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 79 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 157 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 159 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 79 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 157 256 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 157 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 313 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 313 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 315 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 315 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 159 256 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 159 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 317 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 317 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 319 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 319 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))))

private theorem cert_cell1_s3_trap3_c14 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 19 32 5 8 7 8 1 1 treeS3Trap3_c14 = true := by
  decide +kernel

private def treeS3Trap3_s8 : SplitTree2DFast :=
  SplitTree2DFast.splitY 7 8 treeS3Trap3_c13 treeS3Trap3_c14

private theorem cert_cell1_s3_trap3_s8 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 19 32 5 8 3 4 1 1 treeS3Trap3_s8 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 19 32 5 8 3 4 1 1 7 8 treeS3Trap3_c13 treeS3Trap3_c14 rfl cert_cell1_s3_trap3_c13 cert_cell1_s3_trap3_c14

private def treeS3Trap3_s9 : SplitTree2DFast :=
  SplitTree2DFast.splitX 19 32 treeS3Trap3_c12 treeS3Trap3_s8

private theorem cert_cell1_s3_trap3_s9 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 9 16 5 8 3 4 1 1 treeS3Trap3_s9 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 9 16 5 8 3 4 1 1 19 32 treeS3Trap3_c12 treeS3Trap3_s8 rfl cert_cell1_s3_trap3_c12 cert_cell1_s3_trap3_s8

private def treeS3Trap3_s10 : SplitTree2DFast :=
  SplitTree2DFast.splitY 3 4 treeS3Trap3_c11 treeS3Trap3_s9

private theorem cert_cell1_s3_trap3_s10 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 9 16 5 8 1 2 1 1 treeS3Trap3_s10 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 9 16 5 8 1 2 1 1 3 4 treeS3Trap3_c11 treeS3Trap3_s9 rfl cert_cell1_s3_trap3_c11 cert_cell1_s3_trap3_s9

private def treeS3Trap3_s11 : SplitTree2DFast :=
  SplitTree2DFast.splitX 9 16 treeS3Trap3_s7 treeS3Trap3_s10

private theorem cert_cell1_s3_trap3_s11 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 5 8 1 2 1 1 treeS3Trap3_s11 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 5 8 1 2 1 1 9 16 treeS3Trap3_s7 treeS3Trap3_s10 rfl cert_cell1_s3_trap3_s7 cert_cell1_s3_trap3_s10

private def treeS3Trap3_s12 : SplitTree2DFast :=
  SplitTree2DFast.splitY 1 2 treeS3Trap3_c7 treeS3Trap3_s11

private theorem cert_cell1_s3_trap3_s12 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 5 8 0 1 1 1 treeS3Trap3_s12 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 1 2 5 8 0 1 1 1 1 2 treeS3Trap3_c7 treeS3Trap3_s11 rfl cert_cell1_s3_trap3_c7 cert_cell1_s3_trap3_s11

private def treeS3Trap3_s13 : SplitTree2DFast :=
  SplitTree2DFast.splitX 1 2 treeS3Trap3_s5 treeS3Trap3_s12

private theorem cert_cell1_s3_trap3_s13 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 5 8 0 1 1 1 treeS3Trap3_s13 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 5 8 0 1 1 1 1 2 treeS3Trap3_s5 treeS3Trap3_s12 rfl cert_cell1_s3_trap3_s5 cert_cell1_s3_trap3_s12

private def treeS3Trap3_c15 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 21 32 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 41 64 (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 41 64 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 43 64 (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.splitY 1 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 1 16 (SplitTree2DFast.splitX 171 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 3 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.splitY 1 16 (SplitTree2DFast.splitX 173 256 (SplitTree2DFast.splitY 1 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 1 32 (SplitTree2DFast.splitY 1 64 (SplitTree2DFast.splitX 347 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 173 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 1 16 (SplitTree2DFast.splitY 1 32 (SplitTree2DFast.splitX 175 256 (SplitTree2DFast.splitY 1 64 (SplitTree2DFast.splitX 349 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 1 64 (SplitTree2DFast.splitX 351 512 (SplitTree2DFast.splitY 1 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 1 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 175 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 3 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.splitY 3 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitX 43 64 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))

private theorem cert_cell1_s3_trap3_c15 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 11 16 0 1 1 2 treeS3Trap3_c15 = true := by
  decide +kernel

private def treeS3Trap3_c16 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 23 32 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 45 64 (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.splitY 1 16 (SplitTree2DFast.splitX 177 256 (SplitTree2DFast.splitY 1 32 (SplitTree2DFast.splitY 1 64 (SplitTree2DFast.splitX 353 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 1 32 (SplitTree2DFast.splitY 1 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 177 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 1 16 (SplitTree2DFast.splitX 179 256 (SplitTree2DFast.splitY 1 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.splitY 3 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.splitY 1 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 45 64 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 47 64 (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 47 64 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))

private theorem cert_cell1_s3_trap3_c16 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 11 16 3 4 0 1 1 2 treeS3Trap3_c16 = true := by
  decide +kernel

private def treeS3Trap3_s14 : SplitTree2DFast :=
  SplitTree2DFast.splitX 11 16 treeS3Trap3_c15 treeS3Trap3_c16

private theorem cert_cell1_s3_trap3_s14 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 3 4 0 1 1 2 treeS3Trap3_s14 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 3 4 0 1 1 2 11 16 treeS3Trap3_c15 treeS3Trap3_c16 rfl cert_cell1_s3_trap3_c15 cert_cell1_s3_trap3_c16

private def treeS3Trap3_c17 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 21 32 (SplitTree2DFast.splitX 41 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 81 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 81 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitX 43 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))

private theorem cert_cell1_s3_trap3_c17 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 11 16 1 2 3 4 treeS3Trap3_c17 = true := by
  decide +kernel

private def treeS3Trap3_c18 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 41 64 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 81 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 81 128 (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))

private theorem cert_cell1_s3_trap3_c18 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 21 32 3 4 7 8 treeS3Trap3_c18 = true := by
  decide +kernel

private def treeS3Trap3_c19 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 81 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 161 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 163 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 81 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 161 256 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 161 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 321 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 321 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 323 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 323 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 163 256 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 163 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 325 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 325 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 327 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 327 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c19 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 41 64 7 8 1 1 treeS3Trap3_c19 = true := by
  decide +kernel

private def treeS3Trap3_c20 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 165 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 167 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 83 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 165 256 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 165 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 329 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 329 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 331 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 331 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 167 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 167 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 333 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 333 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 335 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))

private theorem cert_cell1_s3_trap3_c20 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 41 64 21 32 7 8 1 1 treeS3Trap3_c20 = true := by
  decide +kernel

private def treeS3Trap3_s15 : SplitTree2DFast :=
  SplitTree2DFast.splitX 41 64 treeS3Trap3_c19 treeS3Trap3_c20

private theorem cert_cell1_s3_trap3_s15 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 21 32 7 8 1 1 treeS3Trap3_s15 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 21 32 7 8 1 1 41 64 treeS3Trap3_c19 treeS3Trap3_c20 rfl cert_cell1_s3_trap3_c19 cert_cell1_s3_trap3_c20

private def treeS3Trap3_s16 : SplitTree2DFast :=
  SplitTree2DFast.splitY 7 8 treeS3Trap3_c18 treeS3Trap3_s15

private theorem cert_cell1_s3_trap3_s16 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 21 32 3 4 1 1 treeS3Trap3_s16 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 21 32 3 4 1 1 7 8 treeS3Trap3_c18 treeS3Trap3_s15 rfl cert_cell1_s3_trap3_c18 cert_cell1_s3_trap3_s15

private def treeS3Trap3_c21 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 43 64 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 27 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 169 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 171 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 85 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 169 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 169 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 337 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 339 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 171 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 171 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 341 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 343 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 173 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 87 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 173 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 173 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 345 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 347 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 175 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 175 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 349 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 351 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c21 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 21 32 11 16 3 4 1 1 treeS3Trap3_c21 = true := by
  decide +kernel

private def treeS3Trap3_s17 : SplitTree2DFast :=
  SplitTree2DFast.splitX 21 32 treeS3Trap3_s16 treeS3Trap3_c21

private theorem cert_cell1_s3_trap3_s17 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 11 16 3 4 1 1 treeS3Trap3_s17 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 11 16 3 4 1 1 21 32 treeS3Trap3_s16 treeS3Trap3_c21 rfl cert_cell1_s3_trap3_s16 cert_cell1_s3_trap3_c21

private def treeS3Trap3_s18 : SplitTree2DFast :=
  SplitTree2DFast.splitY 3 4 treeS3Trap3_c17 treeS3Trap3_s17

private theorem cert_cell1_s3_trap3_s18 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 11 16 1 2 1 1 treeS3Trap3_s18 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 11 16 1 2 1 1 3 4 treeS3Trap3_c17 treeS3Trap3_s17 rfl cert_cell1_s3_trap3_c17 cert_cell1_s3_trap3_s17

private def treeS3Trap3_c22 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 45 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 45 64 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 89 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 177 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 177 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 353 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 355 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 179 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 179 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 91 128 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 181 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 181 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 183 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 183 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c22 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 11 16 23 32 1 2 1 1 treeS3Trap3_c22 = true := by
  decide +kernel

private def treeS3Trap3_c23 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 47 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 93 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 95 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 47 64 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 93 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 93 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 185 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 185 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 187 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 187 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 95 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 95 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 189 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 189 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 191 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 191 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))

private theorem cert_cell1_s3_trap3_c23 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 23 32 3 4 1 2 1 1 treeS3Trap3_c23 = true := by
  decide +kernel

private def treeS3Trap3_s19 : SplitTree2DFast :=
  SplitTree2DFast.splitX 23 32 treeS3Trap3_c22 treeS3Trap3_c23

private theorem cert_cell1_s3_trap3_s19 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 11 16 3 4 1 2 1 1 treeS3Trap3_s19 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 11 16 3 4 1 2 1 1 23 32 treeS3Trap3_c22 treeS3Trap3_c23 rfl cert_cell1_s3_trap3_c22 cert_cell1_s3_trap3_c23

private def treeS3Trap3_s20 : SplitTree2DFast :=
  SplitTree2DFast.splitX 11 16 treeS3Trap3_s18 treeS3Trap3_s19

private theorem cert_cell1_s3_trap3_s20 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 3 4 1 2 1 1 treeS3Trap3_s20 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 3 4 1 2 1 1 11 16 treeS3Trap3_s18 treeS3Trap3_s19 rfl cert_cell1_s3_trap3_s18 cert_cell1_s3_trap3_s19

private def treeS3Trap3_s21 : SplitTree2DFast :=
  SplitTree2DFast.splitY 1 2 treeS3Trap3_s14 treeS3Trap3_s20

private theorem cert_cell1_s3_trap3_s21 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 3 4 0 1 1 1 treeS3Trap3_s21 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 3 4 0 1 1 1 1 2 treeS3Trap3_s14 treeS3Trap3_s20 rfl cert_cell1_s3_trap3_s14 cert_cell1_s3_trap3_s20

private def treeS3Trap3_c24 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 25 32 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 49 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 49 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 51 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 51 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))

private theorem cert_cell1_s3_trap3_c24 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 13 16 0 1 1 2 treeS3Trap3_c24 = true := by
  decide +kernel

private def treeS3Trap3_c25 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 49 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 97 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 99 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 49 64 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 97 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 97 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 193 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 193 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 195 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 195 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 99 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 99 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 197 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 197 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 199 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 199 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c25 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 25 32 1 2 1 1 treeS3Trap3_c25 = true := by
  decide +kernel

private def treeS3Trap3_c26 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 51 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 101 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 103 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 51 64 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 101 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 101 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 201 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 201 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 203 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 203 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 103 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 103 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 205 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 205 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 411 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 207 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 207 256 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 413 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 415 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))))

private theorem cert_cell1_s3_trap3_c26 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 25 32 13 16 1 2 1 1 treeS3Trap3_c26 = true := by
  decide +kernel

private def treeS3Trap3_s22 : SplitTree2DFast :=
  SplitTree2DFast.splitX 25 32 treeS3Trap3_c25 treeS3Trap3_c26

private theorem cert_cell1_s3_trap3_s22 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 13 16 1 2 1 1 treeS3Trap3_s22 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 13 16 1 2 1 1 25 32 treeS3Trap3_c25 treeS3Trap3_c26 rfl cert_cell1_s3_trap3_c25 cert_cell1_s3_trap3_c26

private def treeS3Trap3_s23 : SplitTree2DFast :=
  SplitTree2DFast.splitY 1 2 treeS3Trap3_c24 treeS3Trap3_s22

private theorem cert_cell1_s3_trap3_s23 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 13 16 0 1 1 1 treeS3Trap3_s23 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 13 16 0 1 1 1 1 2 treeS3Trap3_c24 treeS3Trap3_s22 rfl cert_cell1_s3_trap3_c24 cert_cell1_s3_trap3_s22

private def treeS3Trap3_c27 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 27 32 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 53 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 53 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 55 64 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 111 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))

private theorem cert_cell1_s3_trap3_c27 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 7 8 0 1 1 2 treeS3Trap3_c27 = true := by
  decide +kernel

private def treeS3Trap3_c28 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 53 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 105 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 107 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))

private theorem cert_cell1_s3_trap3_c28 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 27 32 1 2 3 4 treeS3Trap3_c28 = true := by
  decide +kernel

private def treeS3Trap3_c29 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 105 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 105 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 209 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 209 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 417 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 419 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 211 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 211 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 421 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 423 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 423 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))

private theorem cert_cell1_s3_trap3_c29 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 53 64 3 4 1 1 treeS3Trap3_c29 = true := by
  decide +kernel

private def treeS3Trap3_c30 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 107 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 215 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 107 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 213 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 213 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 425 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 425 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 849 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 851 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 427 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 427 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 853 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 855 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 215 256 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 215 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 429 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 429 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 857 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 859 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 431 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 431 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 861 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1723 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 863 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1725 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1727 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))))))

private theorem cert_cell1_s3_trap3_c30 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 53 64 27 32 3 4 1 1 treeS3Trap3_c30 = true := by
  decide +kernel

private def treeS3Trap3_s24 : SplitTree2DFast :=
  SplitTree2DFast.splitX 53 64 treeS3Trap3_c29 treeS3Trap3_c30

private theorem cert_cell1_s3_trap3_s24 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 27 32 3 4 1 1 treeS3Trap3_s24 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 27 32 3 4 1 1 53 64 treeS3Trap3_c29 treeS3Trap3_c30 rfl cert_cell1_s3_trap3_c29 cert_cell1_s3_trap3_c30

private def treeS3Trap3_s25 : SplitTree2DFast :=
  SplitTree2DFast.splitY 3 4 treeS3Trap3_c28 treeS3Trap3_s24

private theorem cert_cell1_s3_trap3_s25 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 27 32 1 2 1 1 treeS3Trap3_s25 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 27 32 1 2 1 1 3 4 treeS3Trap3_c28 treeS3Trap3_s24 rfl cert_cell1_s3_trap3_c28 cert_cell1_s3_trap3_s24

private def treeS3Trap3_c31 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 55 64 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 109 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 109 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 111 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 111 128 (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 11 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))

private theorem cert_cell1_s3_trap3_c31 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 7 8 1 2 3 4 treeS3Trap3_c31 = true := by
  decide +kernel

private def treeS3Trap3_c32 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 109 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 217 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 219 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))

private theorem cert_cell1_s3_trap3_c32 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 55 64 3 4 7 8 treeS3Trap3_c32 = true := by
  decide +kernel

private def treeS3Trap3_c33 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 217 256 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 217 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitY 61 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 433 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.splitX 433 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 433 512 (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 865 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1729 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1731 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.splitX 867 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 867 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1733 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1735 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 435 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 435 512 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.splitX 869 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 869 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1737 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1739 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.splitX 871 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 871 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1741 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1743 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))))))

private theorem cert_cell1_s3_trap3_c33 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 109 128 7 8 1 1 treeS3Trap3_c33 = true := by
  decide +kernel

private def treeS3Trap3_c34 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 219 256 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 219 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 437 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 437 512 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.splitX 873 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 873 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1745 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 1747 2048 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.splitX 875 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 875 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 511 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 439 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 439 512 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 877 1024 (SplitTree2DFast.splitY 255 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 879 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))))

private theorem cert_cell1_s3_trap3_c34 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 109 128 55 64 7 8 1 1 treeS3Trap3_c34 = true := by
  decide +kernel

private def treeS3Trap3_s26 : SplitTree2DFast :=
  SplitTree2DFast.splitX 109 128 treeS3Trap3_c33 treeS3Trap3_c34

private theorem cert_cell1_s3_trap3_s26 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 55 64 7 8 1 1 treeS3Trap3_s26 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 55 64 7 8 1 1 109 128 treeS3Trap3_c33 treeS3Trap3_c34 rfl cert_cell1_s3_trap3_c33 cert_cell1_s3_trap3_c34

private def treeS3Trap3_s27 : SplitTree2DFast :=
  SplitTree2DFast.splitY 7 8 treeS3Trap3_c32 treeS3Trap3_s26

private theorem cert_cell1_s3_trap3_s27 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 55 64 3 4 1 1 treeS3Trap3_s27 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 55 64 3 4 1 1 7 8 treeS3Trap3_c32 treeS3Trap3_s26 rfl cert_cell1_s3_trap3_c32 cert_cell1_s3_trap3_s26

private def treeS3Trap3_c35 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 111 128 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 221 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 221 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.splitX 223 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 223 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 111 128 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 221 256 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 221 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 441 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 441 512 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 127 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 881 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 883 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 443 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 443 512 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 885 1024 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 223 256 (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 29 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 223 256 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 445 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 445 512 (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 63 64 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.splitX 447 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 447 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))))))

private theorem cert_cell1_s3_trap3_c35 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 55 64 7 8 3 4 1 1 treeS3Trap3_c35 = true := by
  decide +kernel

private def treeS3Trap3_s28 : SplitTree2DFast :=
  SplitTree2DFast.splitX 55 64 treeS3Trap3_s27 treeS3Trap3_c35

private theorem cert_cell1_s3_trap3_s28 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 7 8 3 4 1 1 treeS3Trap3_s28 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 7 8 3 4 1 1 55 64 treeS3Trap3_s27 treeS3Trap3_c35 rfl cert_cell1_s3_trap3_s27 cert_cell1_s3_trap3_c35

private def treeS3Trap3_s29 : SplitTree2DFast :=
  SplitTree2DFast.splitY 3 4 treeS3Trap3_c31 treeS3Trap3_s28

private theorem cert_cell1_s3_trap3_s29 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 7 8 1 2 1 1 treeS3Trap3_s29 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 27 32 7 8 1 2 1 1 3 4 treeS3Trap3_c31 treeS3Trap3_s28 rfl cert_cell1_s3_trap3_c31 cert_cell1_s3_trap3_s28

private def treeS3Trap3_s30 : SplitTree2DFast :=
  SplitTree2DFast.splitX 27 32 treeS3Trap3_s25 treeS3Trap3_s29

private theorem cert_cell1_s3_trap3_s30 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 7 8 1 2 1 1 treeS3Trap3_s30 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 7 8 1 2 1 1 27 32 treeS3Trap3_s25 treeS3Trap3_s29 rfl cert_cell1_s3_trap3_s25 cert_cell1_s3_trap3_s29

private def treeS3Trap3_s31 : SplitTree2DFast :=
  SplitTree2DFast.splitY 1 2 treeS3Trap3_c27 treeS3Trap3_s30

private theorem cert_cell1_s3_trap3_s31 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 7 8 0 1 1 1 treeS3Trap3_s31 = true :=
  verifySplitTree2DFast_splitY (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 13 16 7 8 0 1 1 1 1 2 treeS3Trap3_c27 treeS3Trap3_s30 rfl cert_cell1_s3_trap3_c27 cert_cell1_s3_trap3_s30

private def treeS3Trap3_s32 : SplitTree2DFast :=
  SplitTree2DFast.splitX 13 16 treeS3Trap3_s23 treeS3Trap3_s31

private theorem cert_cell1_s3_trap3_s32 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 7 8 0 1 1 1 treeS3Trap3_s32 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 4 7 8 0 1 1 1 13 16 treeS3Trap3_s23 treeS3Trap3_s31 rfl cert_cell1_s3_trap3_s23 cert_cell1_s3_trap3_s31

private def treeS3Trap3_s33 : SplitTree2DFast :=
  SplitTree2DFast.splitX 3 4 treeS3Trap3_s21 treeS3Trap3_s32

private theorem cert_cell1_s3_trap3_s33 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 7 8 0 1 1 1 treeS3Trap3_s33 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 5 8 7 8 0 1 1 1 3 4 treeS3Trap3_s21 treeS3Trap3_s32 rfl cert_cell1_s3_trap3_s21 cert_cell1_s3_trap3_s32

def treeS3Trap3 : SplitTree2DFast :=
  SplitTree2DFast.splitX 5 8 treeS3Trap3_s13 treeS3Trap3_s33

theorem cert_cell1_s3_trap3 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 7 8 0 1 1 1 treeS3Trap3 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 3 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 3 cp1.rLo cp1.rHi) 3 8 7 8 0 1 1 1 5 8 treeS3Trap3_s13 treeS3Trap3_s33 rfl cert_cell1_s3_trap3_s13 cert_cell1_s3_trap3_s33

private def treeS3Trap4_c0 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 1 2 (SplitTree2DFast.splitX 57 64 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 113 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 113 128 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 115 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 115 128 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitX 57 64 (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 113 128 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 225 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 227 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 227 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 113 128 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 225 256 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 225 256 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 449 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 449 512 (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 31 32 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 451 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 451 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 227 256 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 227 256 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.splitX 453 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 453 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.splitX 455 512 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))) (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 115 128 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 229 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 229 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 231 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 231 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 115 128 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 229 256 (SplitTree2DFast.splitY 13 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 229 256 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 231 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 231 256 (SplitTree2DFast.splitY 15 16 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)))))))

private theorem cert_cell1_s3_trap4_c0 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 4 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 4 cp1.rLo cp1.rHi) 7 8 29 32 0 1 1 1 treeS3Trap4_c0 = true := by
  decide +kernel

private def treeS3Trap4_c1 : SplitTree2DFast :=
  (SplitTree2DFast.splitY 1 2 (SplitTree2DFast.splitX 59 64 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 117 128 (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitY 1 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 117 128 (SplitTree2DFast.splitY 3 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 235 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 119 128 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.splitX 237 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 237 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 59 64 (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 117 128 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.splitX 233 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 233 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 235 256 (SplitTree2DFast.splitY 5 8 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 117 128 (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 233 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 233 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 7 8 (SplitTree2DFast.splitX 235 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 235 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))) (SplitTree2DFast.splitX 119 128 (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 237 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 237 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.splitX 239 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 239 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false))))))

private theorem cert_cell1_s3_trap4_c1 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 4 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 4 cp1.rLo cp1.rHi) 29 32 15 16 0 1 1 1 treeS3Trap4_c1 = true := by
  decide +kernel

private def treeS3Trap4_s0 : SplitTree2DFast :=
  SplitTree2DFast.splitX 29 32 treeS3Trap4_c0 treeS3Trap4_c1

private theorem cert_cell1_s3_trap4_s0 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 4 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 4 cp1.rLo cp1.rHi) 7 8 15 16 0 1 1 1 treeS3Trap4_s0 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 4 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 4 cp1.rLo cp1.rHi) 7 8 15 16 0 1 1 1 29 32 treeS3Trap4_c0 treeS3Trap4_c1 rfl cert_cell1_s3_trap4_c0 cert_cell1_s3_trap4_c1

private def treeS3Trap4_c2 : SplitTree2DFast :=
  (SplitTree2DFast.splitX 31 32 (SplitTree2DFast.splitX 61 64 (SplitTree2DFast.splitY 1 2 (SplitTree2DFast.splitX 121 128 (SplitTree2DFast.splitY 1 4 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 121 128 (SplitTree2DFast.splitY 3 4 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.splitX 243 256 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)))) (SplitTree2DFast.splitX 123 128 (SplitTree2DFast.splitY 1 2 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false))) (SplitTree2DFast.splitX 63 64 (SplitTree2DFast.splitX 125 128 (SplitTree2DFast.leaf false) (SplitTree2DFast.leaf false)) (SplitTree2DFast.leaf false)))

private theorem cert_cell1_s3_trap4_c2 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 4 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 4 cp1.rLo cp1.rHi) 15 16 1 1 0 1 1 1 treeS3Trap4_c2 = true := by
  decide +kernel

def treeS3Trap4 : SplitTree2DFast :=
  SplitTree2DFast.splitX 15 16 treeS3Trap4_s0 treeS3Trap4_c2

theorem cert_cell1_s3_trap4 :
    verifySplitTree2DFast (predS3TrapDirectV7 cp1 4 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 4 cp1.rLo cp1.rHi) 7 8 1 1 0 1 1 1 treeS3Trap4 = true :=
  verifySplitTree2DFast_splitX (predS3TrapDirectV7 cp1 4 cp1.rLo cp1.rHi) (predS3TrapV7 cp1 4 cp1.rLo cp1.rHi) 7 8 1 1 0 1 1 1 15 16 treeS3Trap4_s0 treeS3Trap4_c2 rfl cert_cell1_s3_trap4_s0 cert_cell1_s3_trap4_c2

end MflConj39RegimeIIICell1S3B
