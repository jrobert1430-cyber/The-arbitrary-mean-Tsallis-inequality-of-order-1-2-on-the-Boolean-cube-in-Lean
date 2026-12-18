/-
  Proof of Conjecture 3.9 (`MflConj39.Conj39At n ρ`) in Regime III: `33/50 ≤ |ρ| ≤ 9/10`.

  Assembles kernel-certified `(S1)-(S5)` + Conjecture 3.9 bridge certificates across
  8 contiguous cells (`Cells 0–7`) from `Lib.Conj39RegimeIIICell0..7` and
  `Lib.Conj39RegimeIIILeafCertsCell0..7` via
  `Lib.Conj39RegimeIIIBridge`.
-/

import Lib.Conj39RegimeIIILeafCertsCell0
import Lib.Conj39RegimeIIILeafCertsCell1
import Lib.Conj39RegimeIIILeafCertsCell2
import Lib.Conj39RegimeIIILeafCertsCell3
import Lib.Conj39RegimeIIILeafCertsCell4
import Lib.Conj39RegimeIIILeafCertsCell5
import Lib.Conj39RegimeIIILeafCertsCell6
import Lib.Conj39RegimeIIILeafCertsCell7

namespace MflConj39RegimeIII

open MflConj39 (Conj39At)
open MflKernelCert MflRegimeCertSound MflConj39RegimeIIIBridge MflConj39RegimeIIIStep1
open MflConj39RegimeIIILeafCertsCell0 MflConj39RegimeIIILeafCertsCell1
open MflConj39RegimeIIILeafCertsCell2 MflConj39RegimeIIILeafCertsCell3
open MflConj39RegimeIIILeafCertsCell4 MflConj39RegimeIIILeafCertsCell5
open MflConj39RegimeIIILeafCertsCell6 MflConj39RegimeIIILeafCertsCell7

private theorem cell0_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell0.cellParams ((33 : ℝ) / (50 : ℕ)) ((67 : ℝ) / (100 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_2d MflConj39RegimeIIICell0.cellParams (bOfInterval 33 200 17 100) true
    33 50 67 100 33 200 17 100 1 1 20
    cert_cell0_bridgeOk
    MflConj39RegimeIIICell0.treeLam MflConj39RegimeIIICell0.cert_cell0_lam
    MflConj39RegimeIIICell0.cert_cell0_s5
    MflConj39RegimeIIICell0.treeS2 MflConj39RegimeIIICell0.cert_cell0_s2
    MflConj39RegimeIIICell0.treeS4 MflConj39RegimeIIICell0.cert_cell0_s4
    MflConj39RegimeIIICell0.treeConj39 MflConj39RegimeIIICell0.cert_cell0_conj39
    MflConj39RegimeIIICell0.treeS3Trap0 MflConj39RegimeIIICell0.treeS3Trap1
    MflConj39RegimeIIICell0.treeS3Trap2 MflConj39RegimeIIICell0.treeS3Trap3
    MflConj39RegimeIIICell0.treeS3Trap4
    MflConj39RegimeIIICell0.cert_cell0_s3_trap0 cert_cell0_s3_trap0_leaf
    MflConj39RegimeIIICell0.cert_cell0_s3_trap1 cert_cell0_s3_trap1_leaf
    MflConj39RegimeIIICell0.cert_cell0_s3_trap2 cert_cell0_s3_trap2_leaf
    MflConj39RegimeIIICell0.cert_cell0_s3_trap3 cert_cell0_s3_trap3_leaf
    MflConj39RegimeIIICell0.cert_cell0_s3_trap4 cert_cell0_s3_trap4_leaf
    MflConj39RegimeIIICell0.treeS1Case1 MflConj39RegimeIIICell0.cert_cell0_s1case1 cert_cell0_s1case1_leaf
    MflConj39RegimeIIICell0.treeS1Case2 MflConj39RegimeIIICell0.cert_cell0_s1case2 cert_cell0_s1case2_leaf
    MflConj39RegimeIIICell0.treeS1Case3 MflConj39RegimeIIICell0.cert_cell0_s1case3 cert_cell0_s1case3_leaf

private theorem cell1_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell1.cellParams ((67 : ℝ) / (100 : ℕ)) ((17 : ℝ) / (25 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_2d MflConj39RegimeIIICell1.cellParams (bOfInterval 4 25 33 200) true
    67 100 17 25 4 25 33 200 1 1 20
    cert_cell1_bridgeOk
    MflConj39RegimeIIICell1.treeLam MflConj39RegimeIIICell1.cert_cell1_lam
    MflConj39RegimeIIICell1.cert_cell1_s5
    MflConj39RegimeIIICell1.treeS2 MflConj39RegimeIIICell1.cert_cell1_s2
    MflConj39RegimeIIICell1.treeS4 MflConj39RegimeIIICell1.cert_cell1_s4
    MflConj39RegimeIIICell1.treeConj39 MflConj39RegimeIIICell1.cert_cell1_conj39
    MflConj39RegimeIIICell1.treeS3Trap0 MflConj39RegimeIIICell1.treeS3Trap1
    MflConj39RegimeIIICell1.treeS3Trap2 MflConj39RegimeIIICell1.treeS3Trap3
    MflConj39RegimeIIICell1.treeS3Trap4
    MflConj39RegimeIIICell1.cert_cell1_s3_trap0 cert_cell1_s3_trap0_leaf
    MflConj39RegimeIIICell1.cert_cell1_s3_trap1 cert_cell1_s3_trap1_leaf
    MflConj39RegimeIIICell1.cert_cell1_s3_trap2 cert_cell1_s3_trap2_leaf
    MflConj39RegimeIIICell1.cert_cell1_s3_trap3 cert_cell1_s3_trap3_leaf
    MflConj39RegimeIIICell1.cert_cell1_s3_trap4 cert_cell1_s3_trap4_leaf
    MflConj39RegimeIIICell1.treeS1Case1 MflConj39RegimeIIICell1.cert_cell1_s1case1 cert_cell1_s1case1_leaf
    MflConj39RegimeIIICell1.treeS1Case2 MflConj39RegimeIIICell1.cert_cell1_s1case2 cert_cell1_s1case2_leaf
    MflConj39RegimeIIICell1.treeS1Case3 MflConj39RegimeIIICell1.cert_cell1_s1case3 cert_cell1_s1case3_leaf

private theorem cell2_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell2.cellParams ((17 : ℝ) / (25 : ℕ)) ((69 : ℝ) / (100 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_2d MflConj39RegimeIIICell2.cellParams (bOfInterval 31 200 4 25) true
    17 25 69 100 31 200 4 25 1 1 20
    cert_cell2_bridgeOk
    MflConj39RegimeIIICell2.treeLam MflConj39RegimeIIICell2.cert_cell2_lam
    MflConj39RegimeIIICell2.cert_cell2_s5
    MflConj39RegimeIIICell2.treeS2 MflConj39RegimeIIICell2.cert_cell2_s2
    MflConj39RegimeIIICell2.treeS4 MflConj39RegimeIIICell2.cert_cell2_s4
    MflConj39RegimeIIICell2.treeConj39 MflConj39RegimeIIICell2.cert_cell2_conj39
    MflConj39RegimeIIICell2.treeS3Trap0 MflConj39RegimeIIICell2.treeS3Trap1
    MflConj39RegimeIIICell2.treeS3Trap2 MflConj39RegimeIIICell2.treeS3Trap3
    MflConj39RegimeIIICell2.treeS3Trap4
    MflConj39RegimeIIICell2.cert_cell2_s3_trap0 cert_cell2_s3_trap0_leaf
    MflConj39RegimeIIICell2.cert_cell2_s3_trap1 cert_cell2_s3_trap1_leaf
    MflConj39RegimeIIICell2.cert_cell2_s3_trap2 cert_cell2_s3_trap2_leaf
    MflConj39RegimeIIICell2.cert_cell2_s3_trap3 cert_cell2_s3_trap3_leaf
    MflConj39RegimeIIICell2.cert_cell2_s3_trap4 cert_cell2_s3_trap4_leaf
    MflConj39RegimeIIICell2.treeS1Case1 MflConj39RegimeIIICell2.cert_cell2_s1case1 cert_cell2_s1case1_leaf
    MflConj39RegimeIIICell2.treeS1Case2 MflConj39RegimeIIICell2.cert_cell2_s1case2 cert_cell2_s1case2_leaf
    MflConj39RegimeIIICell2.treeS1Case3 MflConj39RegimeIIICell2.cert_cell2_s1case3 cert_cell2_s1case3_leaf

private theorem cell3_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell3.cellParams ((69 : ℝ) / (100 : ℕ)) ((71 : ℝ) / (100 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_2d MflConj39RegimeIIICell3.cellParams (bOfInterval 29 200 31 200) true
    69 100 71 100 29 200 31 200 1 1 20
    cert_cell3_bridgeOk
    MflConj39RegimeIIICell3.treeLam MflConj39RegimeIIICell3.cert_cell3_lam
    MflConj39RegimeIIICell3.cert_cell3_s5
    MflConj39RegimeIIICell3.treeS2 MflConj39RegimeIIICell3.cert_cell3_s2
    MflConj39RegimeIIICell3.treeS4 MflConj39RegimeIIICell3.cert_cell3_s4
    MflConj39RegimeIIICell3.treeConj39 MflConj39RegimeIIICell3.cert_cell3_conj39
    MflConj39RegimeIIICell3.treeS3Trap0 MflConj39RegimeIIICell3.treeS3Trap1
    MflConj39RegimeIIICell3.treeS3Trap2 MflConj39RegimeIIICell3.treeS3Trap3
    MflConj39RegimeIIICell3.treeS3Trap4
    MflConj39RegimeIIICell3.cert_cell3_s3_trap0 cert_cell3_s3_trap0_leaf
    MflConj39RegimeIIICell3.cert_cell3_s3_trap1 cert_cell3_s3_trap1_leaf
    MflConj39RegimeIIICell3.cert_cell3_s3_trap2 cert_cell3_s3_trap2_leaf
    MflConj39RegimeIIICell3.cert_cell3_s3_trap3 cert_cell3_s3_trap3_leaf
    MflConj39RegimeIIICell3.cert_cell3_s3_trap4 cert_cell3_s3_trap4_leaf
    MflConj39RegimeIIICell3.treeS1Case1 MflConj39RegimeIIICell3.cert_cell3_s1case1 cert_cell3_s1case1_leaf
    MflConj39RegimeIIICell3.treeS1Case2 MflConj39RegimeIIICell3.cert_cell3_s1case2 cert_cell3_s1case2_leaf
    MflConj39RegimeIIICell3.treeS1Case3 MflConj39RegimeIIICell3.cert_cell3_s1case3 cert_cell3_s1case3_leaf

private theorem cell4_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell4.cellParams ((71 : ℝ) / (100 : ℕ)) ((37 : ℝ) / (50 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_2d MflConj39RegimeIIICell4.cellParams (bOfInterval 13 100 29 200) true
    71 100 37 50 13 100 29 200 1 1 20
    cert_cell4_bridgeOk
    MflConj39RegimeIIICell4.treeLam MflConj39RegimeIIICell4.cert_cell4_lam
    MflConj39RegimeIIICell4.cert_cell4_s5
    MflConj39RegimeIIICell4.treeS2 MflConj39RegimeIIICell4.cert_cell4_s2
    MflConj39RegimeIIICell4.treeS4 MflConj39RegimeIIICell4.cert_cell4_s4
    MflConj39RegimeIIICell4.treeConj39 MflConj39RegimeIIICell4.cert_cell4_conj39
    MflConj39RegimeIIICell4.treeS3Trap0 MflConj39RegimeIIICell4.treeS3Trap1
    MflConj39RegimeIIICell4.treeS3Trap2 MflConj39RegimeIIICell4.treeS3Trap3
    MflConj39RegimeIIICell4.treeS3Trap4
    MflConj39RegimeIIICell4.cert_cell4_s3_trap0 cert_cell4_s3_trap0_leaf
    MflConj39RegimeIIICell4.cert_cell4_s3_trap1 cert_cell4_s3_trap1_leaf
    MflConj39RegimeIIICell4.cert_cell4_s3_trap2 cert_cell4_s3_trap2_leaf
    MflConj39RegimeIIICell4.cert_cell4_s3_trap3 cert_cell4_s3_trap3_leaf
    MflConj39RegimeIIICell4.cert_cell4_s3_trap4 cert_cell4_s3_trap4_leaf
    MflConj39RegimeIIICell4.treeS1Case1 MflConj39RegimeIIICell4.cert_cell4_s1case1 cert_cell4_s1case1_leaf
    MflConj39RegimeIIICell4.treeS1Case2 MflConj39RegimeIIICell4.cert_cell4_s1case2 cert_cell4_s1case2_leaf
    MflConj39RegimeIIICell4.treeS1Case3 MflConj39RegimeIIICell4.cert_cell4_s1case3 cert_cell4_s1case3_leaf

private theorem cell5_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell5.cellParams ((37 : ℝ) / (50 : ℕ)) ((77 : ℝ) / (100 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_2d MflConj39RegimeIIICell5.cellParams (bOfInterval 23 200 13 100) true
    37 50 77 100 23 200 13 100 1 1 20
    cert_cell5_bridgeOk
    MflConj39RegimeIIICell5.treeLam MflConj39RegimeIIICell5.cert_cell5_lam
    MflConj39RegimeIIICell5.cert_cell5_s5
    MflConj39RegimeIIICell5.treeS2 MflConj39RegimeIIICell5.cert_cell5_s2
    MflConj39RegimeIIICell5.treeS4 MflConj39RegimeIIICell5.cert_cell5_s4
    MflConj39RegimeIIICell5.treeConj39 MflConj39RegimeIIICell5.cert_cell5_conj39
    MflConj39RegimeIIICell5.treeS3Trap0 MflConj39RegimeIIICell5.treeS3Trap1
    MflConj39RegimeIIICell5.treeS3Trap2 MflConj39RegimeIIICell5.treeS3Trap3
    MflConj39RegimeIIICell5.treeS3Trap4
    MflConj39RegimeIIICell5.cert_cell5_s3_trap0 cert_cell5_s3_trap0_leaf
    MflConj39RegimeIIICell5.cert_cell5_s3_trap1 cert_cell5_s3_trap1_leaf
    MflConj39RegimeIIICell5.cert_cell5_s3_trap2 cert_cell5_s3_trap2_leaf
    MflConj39RegimeIIICell5.cert_cell5_s3_trap3 cert_cell5_s3_trap3_leaf
    MflConj39RegimeIIICell5.cert_cell5_s3_trap4 cert_cell5_s3_trap4_leaf
    MflConj39RegimeIIICell5.treeS1Case1 MflConj39RegimeIIICell5.cert_cell5_s1case1 cert_cell5_s1case1_leaf
    MflConj39RegimeIIICell5.treeS1Case2 MflConj39RegimeIIICell5.cert_cell5_s1case2 cert_cell5_s1case2_leaf
    MflConj39RegimeIIICell5.treeS1Case3 MflConj39RegimeIIICell5.cert_cell5_s1case3 cert_cell5_s1case3_leaf

private theorem cell6_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell6.cellParams ((77 : ℝ) / (100 : ℕ)) ((41 : ℝ) / (50 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_cell6 MflConj39RegimeIIICell6.cellParams (bOfInterval 9 100 23 200) true
    77 100 41 50 9 100 23 200 1 1 20
    cert_cell6_bridgeOk
    MflConj39RegimeIIICell6.treeLam MflConj39RegimeIIICell6.cert_cell6_lam
    MflConj39RegimeIIICell6.cert_cell6_s5
    MflConj39RegimeIIICell6.treeS2 MflConj39RegimeIIICell6.cert_cell6_s2
    MflConj39RegimeIIICell6.treeS4 MflConj39RegimeIIICell6.cert_cell6_s4
    MflConj39RegimeIIICell6.treeConj39 MflConj39RegimeIIICell6.cert_cell6_conj39
    MflConj39RegimeIIICell6.treeS3Trap0 MflConj39RegimeIIICell6.treeS3Trap1
    MflConj39RegimeIIICell6.treeS3Trap2 MflConj39RegimeIIICell6.treeS3Trap3
    MflConj39RegimeIIICell6.treeS3Trap4
    MflConj39RegimeIIICell6.cert_cell6_s3_trap0 cert_cell6_s3_trap0_leaf
    MflConj39RegimeIIICell6.cert_cell6_s3_trap1 cert_cell6_s3_trap1_leaf
    MflConj39RegimeIIICell6.cert_cell6_s3_trap2 cert_cell6_s3_trap2_leaf
    MflConj39RegimeIIICell6.cert_cell6_s3_trap3 cert_cell6_s3_trap3_leaf
    MflConj39RegimeIIICell6.cert_cell6_s3_trap4 cert_cell6_s3_trap4_leaf
    MflConj39RegimeIIICell6.treeS1Case1 MflConj39RegimeIIICell6.cert_cell6_s1case1 cert_cell6_s1case1_leaf
    MflConj39RegimeIIICell6.treeS1Case2 MflConj39RegimeIIICell6.cert_cell6_s1case2 cert_cell6_s1case2_leaf
    MflConj39RegimeIIICell6.treeS1Case3 MflConj39RegimeIIICell6.cert_cell6_s1case3 cert_cell6_s1case3_leaf

private theorem cell7_conds :
    let c := mkRealCellIII MflConj39RegimeIIICell7.cellParams ((41 : ℝ) / (50 : ℕ)) ((9 : ℝ) / (10 : ℕ))
    CellCondsIII.{0} c ∧ Conj39BridgeIII c :=
  cellCondsIII_of_certs_cell7 MflConj39RegimeIIICell7.cellParams (bOfInterval 1 20 9 100) true
    41 50 9 10 1 20 9 100 1 1 20
    cert_cell7_bridgeOk
    MflConj39RegimeIIICell7.treeLam MflConj39RegimeIIICell7.cert_cell7_lam
    MflConj39RegimeIIICell7.cert_cell7_s5
    MflConj39RegimeIIICell7.treeS2 MflConj39RegimeIIICell7.cert_cell7_s2
    MflConj39RegimeIIICell7.treeS4 MflConj39RegimeIIICell7.cert_cell7_s4
    MflConj39RegimeIIICell7.treeConj39 MflConj39RegimeIIICell7.cert_cell7_conj39
    MflConj39RegimeIIICell7.treeS3Trap0 MflConj39RegimeIIICell7.treeS3Trap1
    MflConj39RegimeIIICell7.treeS3Trap2 MflConj39RegimeIIICell7.treeS3Trap3
    MflConj39RegimeIIICell7.treeS3Trap4
    MflConj39RegimeIIICell7.cert_cell7_s3_trap0 cert_cell7_s3_trap0_leaf
    MflConj39RegimeIIICell7.cert_cell7_s3_trap1 cert_cell7_s3_trap1_leaf
    MflConj39RegimeIIICell7.cert_cell7_s3_trap2 cert_cell7_s3_trap2_leaf
    MflConj39RegimeIIICell7.cert_cell7_s3_trap3 cert_cell7_s3_trap3_leaf
    MflConj39RegimeIIICell7.cert_cell7_s3_trap4 cert_cell7_s3_trap4_leaf
    MflConj39RegimeIIICell7.treeS1Case1 MflConj39RegimeIIICell7.cert_cell7_s1case1 cert_cell7_s1case1_leaf
    MflConj39RegimeIIICell7.treeS1Case2 MflConj39RegimeIIICell7.cert_cell7_s1case2 cert_cell7_s1case2_leaf
    MflConj39RegimeIIICell7.treeS1Case3 MflConj39RegimeIIICell7.cert_cell7_s1case3 cert_cell7_s1case3_leaf

private theorem conj39At_regimeIII_abs {n : ℕ} {r : ℝ}
    (hlo : (33 : ℝ) / 50 ≤ r) (hhi : r ≤ (9 : ℝ) / 10) :
    Conj39At n r ∧ Conj39At n (-r) := by
  rcases le_or_gt r ((67 : ℝ) / 100) with h0 | h0
  · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell0.cellParams 33 50 67 100
      (by norm_num) (by norm_num) cell0_conds (by norm_num at *; exact hlo) h0
  · rcases le_or_gt r ((17 : ℝ) / 25) with h1 | h1
    · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell1.cellParams 67 100 17 25
        (by norm_num) (by norm_num) cell1_conds h0.le h1
    · rcases le_or_gt r ((69 : ℝ) / 100) with h2 | h2
      · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell2.cellParams 17 25 69 100
          (by norm_num) (by norm_num) cell2_conds h1.le h2
      · rcases le_or_gt r ((71 : ℝ) / 100) with h3 | h3
        · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell3.cellParams 69 100 71 100
            (by norm_num) (by norm_num) cell3_conds h2.le h3
        · rcases le_or_gt r ((37 : ℝ) / 50) with h4 | h4
          · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell4.cellParams 71 100 37 50
              (by norm_num) (by norm_num) cell4_conds h3.le h4
          · rcases le_or_gt r ((77 : ℝ) / 100) with h5 | h5
            · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell5.cellParams 37 50 77 100
                (by norm_num) (by norm_num) cell5_conds h4.le h5
            · rcases le_or_gt r ((41 : ℝ) / 50) with h6 | h6
              · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell6.cellParams 77 100 41 50
                  (by norm_num) (by norm_num) cell6_conds h5.le h6
              · exact conj39At_both_of_cellCondsIII MflConj39RegimeIIICell7.cellParams 41 50 9 10
                  (by norm_num) (by norm_num) cell7_conds h6.le (by norm_num at *; exact hhi)

/-- Conjecture 3.9 (`MflConj39.Conj39At n ρ`) in Regime III `33/50 ≤ |ρ| ≤ 9/10`. -/
theorem conj39At_regimeIII {n : ℕ} {ρ : ℝ}
    (hlo : (33 : ℝ) / 50 ≤ |ρ|) (hhi : |ρ| ≤ (9 : ℝ) / 10) :
    Conj39At n ρ := by
  rcases le_or_gt 0 ρ with hρ | hρ
  · rw [abs_of_nonneg hρ] at hlo hhi
    exact (conj39At_regimeIII_abs hlo hhi).1
  · rw [abs_of_neg hρ] at hlo hhi
    simpa using (conj39At_regimeIII_abs hlo hhi).2

end MflConj39RegimeIII
