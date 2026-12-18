import Lib.Conj39FourierCheck

/- Adaptive intervals for the 18 characteristic-function rows used in
   the mean cover. The final 53 results are the weight fields of
   Conj39RowAssembly.Inputs, numbered as in the mean interval table. -/
namespace Conj39WeightProofs
open QStab Conj39W1Bounds Conj39CosineMesh
private def row_01_terms_int : List (ℤ × ℤ) := [(2477, 6562)]
private def row_01_knots : List ℕ := [8, 16, 32, 64, 128, 256, 320, 336, 352, 360, 368, 376, 384, 416, 448, 512]

private lemma row_01_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((88630 : ℚ) : ℝ)) ≤
      ((-6532 : ℚ) : ℝ) + ((32750 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_01_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 2) (knots := row_01_knots) (by decide +kernel)

private lemma row_01_E13 :
    ((-6532 : ℚ) : ℝ) + ((32750 : ℚ) : ℝ) +
      ((toRatTerms row_01_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((142484 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((26524 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_03_terms_int : List (ℤ × ℤ) := [(2288, -23417), (2574, 26909)]
private def row_03_knots : List ℕ := [8, 16, 24, 32, 40, 48, 52, 56, 60, 64, 68, 72, 76, 80, 88, 96, 104, 112, 128, 160, 192, 256, 288, 320, 336, 344, 352, 360, 364, 368, 372, 376, 384, 400, 416, 448, 512, 576, 640, 672, 704, 720, 728, 736, 740, 744, 748, 752, 760, 768, 784, 800, 832, 896, 1024]

private lemma row_03_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((95219 : ℚ) : ℝ)) ≤
      ((-3370 : ℚ) : ℝ) + ((24964 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_03_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 4) (knots := row_03_knots) (by decide +kernel)

private lemma row_03_E13 :
    ((-3370 : ℚ) : ℝ) + ((24964 : ℚ) : ℝ) +
      ((toRatTerms row_03_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((148047 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((22574 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_04_terms_int : List (ℤ × ℤ) := [(2457, 10564)]
private def row_04_knots : List ℕ := [8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 128, 160, 192, 256, 320, 336, 352, 360, 368, 376, 384, 416, 448, 512]

private lemma row_04_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((98642 : ℚ) : ℝ)) ≤
      ((-10532 : ℚ) : ℝ) + ((31668 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_04_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 2) (knots := row_04_knots) (by decide +kernel)

private lemma row_04_E13 :
    ((-10532 : ℚ) : ℝ) + ((31668 : ℚ) : ℝ) +
      ((toRatTerms row_04_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((141356 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((21653 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_05_terms_int : List (ℤ × ℤ) := [(2506, 10252)]
private def row_05_knots : List ℕ := [12, 24, 36, 48, 60, 66, 72, 78, 84, 96, 108, 120, 144, 192, 288, 336, 360, 372, 384, 396, 408, 432, 480, 576, 768]

private lemma row_05_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((102162 : ℚ) : ℝ)) ≤
      ((-10112 : ℚ) : ℝ) + ((29505 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_05_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 3) (knots := row_05_knots) (by decide +kernel)

private lemma row_05_E13 :
    ((-10112 : ℚ) : ℝ) + ((29505 : ℚ) : ℝ) +
      ((toRatTerms row_05_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((144180 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((19837 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_06_terms_int : List (ℤ × ℤ) := [(2557, 9906)]
private def row_06_knots : List ℕ := [24, 48, 60, 72, 84, 90, 96, 102, 108, 120, 132, 144, 168, 192, 288, 336, 360, 372, 384, 396, 408, 432, 480, 576, 768]

private lemma row_06_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((105790 : ℚ) : ℝ)) ≤
      ((-9498 : ℚ) : ℝ) + ((27276 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_06_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 3) (knots := row_06_knots) (by decide +kernel)

private lemma row_06_E13 :
    ((-9498 : ℚ) : ℝ) + ((27276 : ℚ) : ℝ) +
      ((toRatTerms row_06_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((147109 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((18155 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_07_terms_int : List (ℤ × ℤ) := [(2610, 9588)]
private def row_07_knots : List ℕ := [48, 72, 96, 108, 114, 120, 126, 132, 144, 168, 192, 240, 288, 336, 360, 384, 396, 408, 420, 432, 456, 480, 576, 768]

private lemma row_07_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((109537 : ℚ) : ℝ)) ≤
      ((-8745 : ℚ) : ℝ) + ((25060 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_07_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 3) (knots := row_07_knots) (by decide +kernel)

private lemma row_07_E13 :
    ((-8745 : ℚ) : ℝ) + ((25060 : ℚ) : ℝ) +
      ((toRatTerms row_07_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((150151 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((16634 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_09_terms_int : List (ℤ × ℤ) := [(2420, -8981), (2723, 16222)]
private def row_09_knots : List ℕ := [32, 64, 80, 96, 104, 112, 120, 128, 136, 144, 160, 192, 256, 320, 352, 368, 376, 384, 392, 400, 408, 416, 432, 448, 480, 512, 576, 640, 672, 688, 696, 704, 712, 720, 728, 736, 752, 768, 800, 832, 896, 1024]

private lemma row_09_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((104446 : ℚ) : ℝ)) ≤
      ((-6091 : ℚ) : ℝ) + ((23711 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_09_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 4) (knots := row_09_knots) (by decide +kernel)

private lemma row_09_E13 :
    ((-6091 : ℚ) : ℝ) + ((23711 : ℚ) : ℝ) +
      ((toRatTerms row_09_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((156632 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((18019 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_10_terms_int : List (ℤ × ℤ) := [(2474, -3345), (2783, 11675)]
private def row_10_knots : List ℕ := [32, 64, 96, 112, 120, 128, 136, 144, 152, 160, 176, 192, 256, 320, 352, 384, 400, 408, 416, 424, 432, 448, 480, 512, 576, 640, 672, 688, 696, 704, 712, 720, 728, 736, 752, 768, 832, 896, 1024]

private lemma row_10_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((108643 : ℚ) : ℝ)) ≤
      ((-6683 : ℚ) : ℝ) + ((22964 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_10_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 4) (knots := row_10_knots) (by decide +kernel)

private lemma row_10_E13 :
    ((-6683 : ℚ) : ℝ) + ((22964 : ℚ) : ℝ) +
      ((toRatTerms row_10_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((160102 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((16524 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_11_terms_int : List (ℤ × ℤ) := [(2689, 3798), (2847, 5052)]
private def row_11_knots : List ℕ := [64, 96, 112, 128, 136, 144, 152, 160, 176, 192, 256, 320, 384, 400, 416, 424, 432, 440, 448, 464, 480, 512, 576, 640, 672, 688, 704, 712, 720, 728, 736, 752, 768, 832, 896, 1024]

private lemma row_11_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((113032 : ℚ) : ℝ)) ≤
      ((-7038 : ℚ) : ℝ) + ((22120 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_11_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 4) (knots := row_11_knots) (by decide +kernel)

private lemma row_11_E13 :
    ((-7038 : ℚ) : ℝ) + ((22120 : ℚ) : ℝ) +
      ((toRatTerms row_11_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((163753 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((15272 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_12_terms_int : List (ℤ × ℤ) := [(2590, -2465), (2914, 10512)]
private def row_12_knots : List ℕ := [32, 64, 96, 112, 120, 128, 136, 144, 160, 192, 256, 320, 352, 368, 384, 392, 400, 408, 416, 432, 448, 480, 512, 576, 608, 640, 656, 664, 672, 680, 688, 696, 704, 720, 736, 768, 832, 896, 1024]

private lemma row_12_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((104639 : ℚ) : ℝ)) ≤
      ((-6458 : ℚ) : ℝ) + ((23856 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_12_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 4) (knots := row_12_knots) (by decide +kernel)

private lemma row_12_E13 :
    ((-6458 : ℚ) : ℝ) + ((23856 : ℚ) : ℝ) +
      ((toRatTerms row_12_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((167609 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((17549 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_13_terms_int : List (ℤ × ℤ) := [(2819, 6046), (2985, 2622)]
private def row_13_knots : List ℕ := [64, 96, 112, 128, 136, 144, 152, 160, 176, 192, 256, 320, 352, 384, 400, 408, 416, 424, 432, 440, 448, 464, 480, 512, 576, 608, 640, 656, 672, 680, 688, 696, 704, 712, 720, 736, 768, 832, 896, 1024]

private lemma row_13_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((109499 : ℚ) : ℝ)) ≤
      ((-6816 : ℚ) : ℝ) + ((22831 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_13_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 4) (knots := row_13_knots) (by decide +kernel)

private lemma row_13_E13 :
    ((-6816 : ℚ) : ℝ) + ((22831 : ℚ) : ℝ) +
      ((toRatTerms row_13_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((171701 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((16160 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_14_terms_int : List (ℤ × ℤ) := [(170, 573903), (2551, 2620), (2721, 16101), (3061, -9164)]
private def row_14_knots : List ℕ := [36, 54, 72, 90, 108, 117, 126, 130, 135, 139, 144, 148, 153, 157, 162, 171, 180, 198, 216, 252, 288, 360, 396, 414, 432, 441, 445, 450, 454, 459, 468, 477, 486, 504, 540, 576, 648, 720, 792, 828, 846, 855, 859, 864, 868, 873, 882, 900, 936, 1008, 1152, 1440, 1728, 2304]

private lemma row_14_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((127653 : ℚ) : ℝ)) ≤
      ((-582587 : ℚ) : ℝ) + ((28290 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_14_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 9) (knots := row_14_knots) (by decide +kernel)

private lemma row_14_E13 :
    ((-582587 : ℚ) : ℝ) + ((28290 : ℚ) : ℝ) +
      ((toRatTerms row_14_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((176070 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((11956 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_15_terms_int : List (ℤ × ℤ) := [(175, 600000), (349, 600000), (524, 19947), (2619, 10588), (2794, 10738), (3143, -13378)]
private def row_15_knots : List ℕ := [3, 7, 10, 14, 17, 21, 24, 28, 31, 35, 42, 49, 56, 63, 70, 77, 84, 91, 98, 105, 112, 119, 126, 133, 140, 147, 154, 161, 168, 175, 182, 185, 189, 192, 196, 199, 203, 206, 210, 213, 217, 224, 231, 238, 252, 266, 280, 308, 336, 392, 420, 448, 462, 469, 472, 476, 479, 483, 486, 490, 497, 504, 518, 532, 560, 616, 672, 728, 784, 812, 826, 840, 847, 850, 854, 857, 861, 864, 868, 875, 882, 896, 924, 952, 1008, 1120, 1344, 1792]

private lemma row_15_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((146155 : ℚ) : ℝ)) ≤
      ((-1227868 : ℚ) : ℝ) + ((62299 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_15_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 7) (knots := row_15_knots) (by decide +kernel)

private lemma row_15_E13 :
    ((-1227868 : ℚ) : ℝ) + ((62299 : ℚ) : ℝ) +
      ((toRatTerms row_15_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((180763 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((7908 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_16_terms_int : List (ℤ × ℤ) := [(180, 600000), (359, 600000), (538, 25922), (2872, 23917), (3231, -16403)]
private def row_16_knots : List ℕ := [3, 7, 10, 14, 17, 21, 24, 28, 31, 35, 38, 42, 49, 56, 63, 70, 77, 84, 91, 98, 105, 112, 119, 126, 133, 140, 147, 154, 161, 164, 168, 171, 175, 178, 182, 185, 189, 192, 196, 199, 203, 206, 210, 217, 224, 231, 238, 252, 266, 280, 308, 336, 392, 420, 434, 441, 448, 451, 455, 458, 462, 469, 476, 490, 504, 532, 560, 616, 672, 728, 756, 784, 798, 805, 812, 815, 819, 822, 826, 833, 840, 854, 868, 896, 952, 1008, 1120, 1344, 1792]

private lemma row_16_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((139076 : ℚ) : ℝ)) ≤
      ((-1233408 : ℚ) : ℝ) + ((66658 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_16_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 7) (knots := row_16_knots) (by decide +kernel)

private lemma row_16_E13 :
    ((-1233408 : ℚ) : ℝ) + ((66658 : ℚ) : ℝ) +
      ((toRatTerms row_16_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((185847 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((9069 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_17_terms_int : List (ℤ × ℤ) := [(185, 600000), (370, 600000), (555, 73609), (2773, 10453), (2958, 7612), (3328, -11784)]
private def row_17_knots : List ℕ := [3, 7, 10, 14, 17, 21, 28, 35, 42, 49, 56, 63, 70, 84, 98, 112, 126, 140, 154, 168, 175, 182, 189, 196, 203, 206, 210, 213, 217, 220, 224, 227, 231, 234, 238, 245, 252, 259, 266, 280, 308, 336, 392, 420, 434, 448, 455, 462, 469, 472, 476, 479, 483, 490, 497, 504, 518, 532, 560, 616, 672, 700, 728, 756, 770, 777, 784, 791, 794, 798, 801, 805, 812, 826, 840, 868, 896, 1008, 1120, 1344, 1792]

private lemma row_17_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((145507 : ℚ) : ℝ)) ≤
      ((-1279859 : ℚ) : ℝ) + ((74054 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_17_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 7) (knots := row_17_knots) (by decide +kernel)

private lemma row_17_E13 :
    ((-1279859 : ℚ) : ℝ) + ((74054 : ℚ) : ℝ) +
      ((toRatTerms row_17_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((191408 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((7787 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_18_terms_int : List (ℤ × ℤ) := [(954, 14341), (1145, 12151), (2672, 11377), (3435, -6204)]
private def row_18_knots : List ℕ := [8, 16, 24, 32, 40, 48, 64, 80, 96, 112, 128, 160, 176, 192, 208, 216, 224, 232, 236, 240, 244, 248, 256, 264, 272, 288, 320, 384, 448, 464, 480, 488, 496, 504, 512, 520, 528, 544, 576, 640, 704, 736, 768, 784, 792, 800, 804, 808, 812, 816, 824, 832, 864, 896, 1024]

private lemma row_18_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((152579 : ℚ) : ℝ)) ≤
      ((-31637 : ℚ) : ℝ) + ((22589 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_18_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 4) (knots := row_18_knots) (by decide +kernel)

private lemma row_18_E13 :
    ((-31637 : ℚ) : ℝ) + ((22589 : ℚ) : ℝ) +
      ((toRatTerms row_18_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((197566 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((6696 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_19_terms_int : List (ℤ × ℤ) := [(395, 329442), (2173, 11845), (2371, 338), (3556, -3309)]
private def row_19_knots : List ℕ := [6, 12, 18, 24, 36, 48, 60, 72, 96, 120, 144, 168, 192, 216, 228, 240, 246, 252, 258, 264, 270, 276, 288, 300, 312, 336, 384, 432, 480, 504, 516, 522, 528, 534, 540, 546, 552, 564, 576, 600, 624, 672, 720, 768, 792, 816, 828, 840, 846, 852, 858, 864, 870, 876, 888, 912, 960, 1056, 1152, 1536]

private lemma row_19_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((160477 : ℚ) : ℝ)) ≤
      ((-338290 : ℚ) : ℝ) + ((38168 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_19_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 6) (knots := row_19_knots) (by decide +kernel)

private lemma row_19_E13 :
    ((-338290 : ℚ) : ℝ) + ((38168 : ℚ) : ℝ) +
      ((toRatTerms row_19_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((204494 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((5740 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

private def row_20_terms_int : List (ℤ × ℤ) := [(205, 600000), (410, 600000), (616, 53762), (2668, 15603), (3333, -23064), (3694, 11238)]
private def row_20_knots : List ℕ := [3, 7, 10, 14, 17, 21, 24, 28, 31, 35, 38, 42, 45, 49, 52, 56, 59, 63, 66, 70, 73, 77, 80, 84, 87, 91, 94, 98, 101, 105, 108, 112, 115, 119, 122, 126, 129, 133, 136, 140, 143, 147, 150, 154, 157, 161, 168, 175, 182, 189, 196, 203, 210, 217, 224, 231, 238, 245, 252, 259, 266, 269, 273, 276, 280, 283, 287, 290, 294, 297, 301, 304, 308, 311, 315, 318, 322, 325, 329, 336, 343, 350, 357, 364, 378, 392, 420, 448, 476, 504, 518, 532, 539, 546, 549, 553, 556, 560, 563, 567, 574, 581, 588, 602, 616, 644, 672, 728, 784, 812, 840, 854, 868, 875, 882, 885, 889, 892, 896, 903, 910, 924, 952, 1008, 1120, 1344, 1792]

private lemma row_20_E12 : ∀ x : ℝ, 0 ≤ x →
    max 0 (((100000 : ℚ) : ℝ) * x - ((182485 : ℚ) : ℝ)) ≤
      ((-1257480 : ℚ) : ℝ) + ((76806 : ℚ) : ℝ) * x ^ 2 +
        ((toRatTerms row_20_terms_int).map (fun p => (p.2 : ℝ) * Real.cos ((p.1 : ℝ) * x))).sum :=
  hE12_of_checkMesh (Xt := 7) (knots := row_20_knots) (by decide +kernel)

private lemma row_20_E13 :
    ((-1257480 : ℚ) : ℝ) + ((76806 : ℚ) : ℝ) +
      ((toRatTerms row_20_terms_int).map (fun p =>
        charfunTermBound ((100000 : ℚ) : ℝ) ((212459 : ℚ) : ℝ) (p.1 : ℝ) (p.2 : ℝ))).sum ≤ ((3409 : ℚ) : ℝ) :=
  hE13_of_checkE13 (by decide +kernel)

/-! ## 3. Strip-by-Strip `W1 f ≤ A_k` Theorems (`k = 0..70`) -/

theorem w1_strip_0000 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (_hf : IsBoolean f) (_hmean : (0 : ℝ) ≤ E f ∧ E f ≤ 3 / 40)
    (hW : W1 f < 37 / 40) : W1 f ≤ 37 / 40 :=
  hW.le

theorem w1_strip_0001 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (3 / 40 : ℝ) ≤ E f ∧ E f ≤ 17 / 200) :
    W1 f ≤ 37 / 40 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0002 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (17 / 200 : ℝ) ≤ E f ∧ E f ≤ 21 / 200) :
    W1 f ≤ 183 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0003 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (21 / 200 : ℝ) ≤ E f ∧ E f ≤ 27 / 200) :
    W1 f ≤ 179 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0004 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (27 / 200 : ℝ) ≤ E f ∧ E f ≤ 7 / 40) :
    W1 f ≤ 173 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0005 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (7 / 40 : ℝ) ≤ E f ∧ E f ≤ 9 / 40) :
    W1 f ≤ 33 / 40 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0006 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (9 / 40 : ℝ) ≤ E f ∧ E f ≤ 11 / 40) :
    W1 f ≤ 31 / 40 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0007 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (11 / 40 : ℝ) ≤ E f ∧ E f ≤ 13 / 40) :
    W1 f ≤ 29 / 40 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0008 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (13 / 40 : ℝ) ≤ E f ∧ E f ≤ 73 / 200) :
    W1 f ≤ 27 / 40 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0009 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (73 / 200 : ℝ) ≤ E f ∧ E f ≤ 79 / 200) :
    W1 f ≤ 127 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0010 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (79 / 200 : ℝ) ≤ E f ∧ E f ≤ 17 / 40) :
    W1 f ≤ 121 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0011 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (17 / 40 : ℝ) ≤ E f ∧ E f ≤ 89 / 200) :
    W1 f ≤ 23 / 40 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0012 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (89 / 200 : ℝ) ≤ E f ∧ E f ≤ 93 / 200) :
    W1 f ≤ 111 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0013 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (93 / 200 : ℝ) ≤ E f ∧ E f ≤ 19 / 40) :
    W1 f ≤ 107 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0014 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (19 / 40 : ℝ) ≤ E f ∧ E f ≤ 97 / 200) :
    W1 f ≤ 21 / 40 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0015 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (97 / 200 : ℝ) ≤ E f ∧ E f ≤ 99 / 200) :
    W1 f ≤ 103 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0016 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (99 / 200 : ℝ) ≤ E f ∧ E f ≤ 1 / 2) :
    W1 f ≤ 101 / 200 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0017 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (1 / 2 : ℝ) ≤ E f ∧ E f ≤ 51 / 100) :
    W1 f ≤ 1 / 2 := by
  have h1 := W1_le_one_sub_mean hf
  linarith [hmean.1]

theorem w1_strip_0018 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (51 / 100 : ℝ) ≤ E f ∧ E f ≤ 259 / 500) :
    W1 f ≤ 489338023729 / 1000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 142484) (y := 26524) (l := 88630) (z := -6532) (b := 32750)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_01_terms_int) (by decide +kernel) (by decide +kernel)
    row_01_E12 row_01_E13 (by norm_num)

theorem w1_strip_0019 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (259 / 500 : ℝ) ≤ E f ∧ E f ≤ 263 / 500) :
    W1 f ≤ 299276540751321 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 141356) (y := 21653) (l := 98642) (z := -10532) (b := 31668)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_04_terms_int) (by decide +kernel) (by decide +kernel)
    row_04_E12 row_04_E13 (by norm_num)

theorem w1_strip_0020 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (263 / 500 : ℝ) ≤ E f ∧ E f ≤ 267 / 500) :
    W1 f ≤ 2919085012089 / 6250000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 144180) (y := 19837) (l := 102162) (z := -10112) (b := 29505)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_05_terms_int) (by decide +kernel) (by decide +kernel)
    row_05_E12 row_05_E13 (by norm_num)

theorem w1_strip_0021 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (267 / 500 : ℝ) ≤ E f ∧ E f ≤ 68 / 125) :
    W1 f ≤ 284297468821129 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 144180) (y := 19837) (l := 102162) (z := -10112) (b := 29505)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_05_terms_int) (by decide +kernel) (by decide +kernel)
    row_05_E12 row_05_E13 (by norm_num)

theorem w1_strip_0022 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (68 / 125 : ℝ) ≤ E f ∧ E f ≤ 277 / 500) :
    W1 f ≤ 68937467573881 / 156250000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 144180) (y := 19837) (l := 102162) (z := -10112) (b := 29505)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_05_terms_int) (by decide +kernel) (by decide +kernel)
    row_05_E12 row_05_E13 (by norm_num)

theorem w1_strip_0023 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (277 / 500 : ℝ) ≤ E f ∧ E f ≤ 141 / 250) :
    W1 f ≤ 267332735197969 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 144180) (y := 19837) (l := 102162) (z := -10112) (b := 29505)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_05_terms_int) (by decide +kernel) (by decide +kernel)
    row_05_E12 row_05_E13 (by norm_num)

theorem w1_strip_0024 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (141 / 250 : ℝ) ≤ E f ∧ E f ≤ 287 / 500) :
    W1 f ≤ 645601001049 / 1562500000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 147109) (y := 18155) (l := 105790) (z := -9498) (b := 27276)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_06_terms_int) (by decide +kernel) (by decide +kernel)
    row_06_E12 row_06_E13 (by norm_num)

theorem w1_strip_0025 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (287 / 500 : ℝ) ≤ E f ∧ E f ≤ 293 / 500) :
    W1 f ≤ 996579473410609 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 148047) (y := 22574) (l := 95219) (z := -3370) (b := 24964)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_03_terms_int) (by decide +kernel) (by decide +kernel)
    row_03_E12 row_03_E13 (by norm_num)

theorem w1_strip_0026 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (293 / 500 : ℝ) ≤ E f ∧ E f ≤ 149 / 250) :
    W1 f ≤ 9595144345609 / 25000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 147109) (y := 18155) (l := 105790) (z := -9498) (b := 27276)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_06_terms_int) (by decide +kernel) (by decide +kernel)
    row_06_E12 row_06_E13 (by norm_num)

theorem w1_strip_0027 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (149 / 250 : ℝ) ≤ E f ∧ E f ≤ 303 / 500) :
    W1 f ≤ 231701277297169 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 150151) (y := 16634) (l := 109537) (z := -8745) (b := 25060)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_07_terms_int) (by decide +kernel) (by decide +kernel)
    row_07_E12 row_07_E13 (by norm_num)

theorem w1_strip_0028 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (303 / 500 : ℝ) ≤ E f ∧ E f ≤ 77 / 125) :
    W1 f ≤ 893758199932521 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 150151) (y := 16634) (l := 109537) (z := -8745) (b := 25060)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_07_terms_int) (by decide +kernel) (by decide +kernel)
    row_07_E12 row_07_E13 (by norm_num)

theorem w1_strip_0029 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (77 / 125 : ℝ) ≤ E f ∧ E f ≤ 313 / 500) :
    W1 f ≤ 13457987631169 / 39062500000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 150151) (y := 16634) (l := 109537) (z := -8745) (b := 25060)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_07_terms_int) (by decide +kernel) (by decide +kernel)
    row_07_E12 row_07_E13 (by norm_num)

theorem w1_strip_0030 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (313 / 500 : ℝ) ≤ E f ∧ E f ≤ 159 / 250) :
    W1 f ≤ 829464134575561 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 150151) (y := 16634) (l := 109537) (z := -8745) (b := 25060)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_07_terms_int) (by decide +kernel) (by decide +kernel)
    row_07_E12 row_07_E13 (by norm_num)

theorem w1_strip_0031 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (159 / 250 : ℝ) ≤ E f ∧ E f ≤ 323 / 500) :
    W1 f ≤ 199554244618689 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 150151) (y := 16634) (l := 109537) (z := -8745) (b := 25060)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_07_terms_int) (by decide +kernel) (by decide +kernel)
    row_07_E12 row_07_E13 (by norm_num)

theorem w1_strip_0032 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (323 / 500 : ℝ) ≤ E f ∧ E f ≤ 82 / 125) :
    W1 f ≤ 767569740092401 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 150151) (y := 16634) (l := 109537) (z := -8745) (b := 25060)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_07_terms_int) (by decide +kernel) (by decide +kernel)
    row_07_E12 row_07_E13 (by norm_num)

theorem w1_strip_0033 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (82 / 125 : ℝ) ≤ E f ∧ E f ≤ 167 / 250) :
    W1 f ≤ 45475507063809 / 156250000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 156632) (y := 18019) (l := 104446) (z := -6091) (b := 23711)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_09_terms_int) (by decide +kernel) (by decide +kernel)
    row_09_E12 row_09_E13 (by norm_num)

theorem w1_strip_0034 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (167 / 250 : ℝ) ≤ E f ∧ E f ≤ 17 / 25) :
    W1 f ≤ 2711690051841 / 9765625000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 156632) (y := 18019) (l := 104446) (z := -6091) (b := 23711)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_09_terms_int) (by decide +kernel) (by decide +kernel)
    row_09_E12 row_09_E13 (by norm_num)

theorem w1_strip_0035 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (17 / 25 : ℝ) ≤ E f ∧ E f ≤ 173 / 250) :
    W1 f ≤ 102759354721 / 390625000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 160102) (y := 16524) (l := 108643) (z := -6683) (b := 22964)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_10_terms_int) (by decide +kernel) (by decide +kernel)
    row_10_E12 row_10_E13 (by norm_num)

theorem w1_strip_0036 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (173 / 250 : ℝ) ≤ E f ∧ E f ≤ 88 / 125) :
    W1 f ≤ 156162787173121 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 160102) (y := 16524) (l := 108643) (z := -6683) (b := 22964)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_10_terms_int) (by decide +kernel) (by decide +kernel)
    row_10_E12 row_10_E13 (by norm_num)

theorem w1_strip_0037 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (88 / 125 : ℝ) ≤ E f ∧ E f ≤ 357 / 500) :
    W1 f ≤ 37030766554681 / 156250000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 160102) (y := 16524) (l := 108643) (z := -6683) (b := 22964)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_10_terms_int) (by decide +kernel) (by decide +kernel)
    row_10_E12 row_10_E13 (by norm_num)

theorem w1_strip_0038 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (357 / 500 : ℝ) ≤ E f ∧ E f ≤ 181 / 250) :
    W1 f ≤ 566342376606601 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 160102) (y := 16524) (l := 108643) (z := -6683) (b := 22964)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_10_terms_int) (by decide +kernel) (by decide +kernel)
    row_10_E12 row_10_E13 (by norm_num)

theorem w1_strip_0039 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (181 / 250 : ℝ) ≤ E f ∧ E f ≤ 367 / 500) :
    W1 f ≤ 134730365090281 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 167609) (y := 17549) (l := 104639) (z := -6458) (b := 23856)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_12_terms_int) (by decide +kernel) (by decide +kernel)
    row_12_E12 row_12_E13 (by norm_num)

theorem w1_strip_0040 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (367 / 500 : ℝ) ≤ E f ∧ E f ≤ 371 / 500) :
    W1 f ≤ 8029611993649 / 39062500000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 163753) (y := 15272) (l := 113032) (z := -7038) (b := 22120)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_11_terms_int) (by decide +kernel) (by decide +kernel)
    row_11_E12 row_11_E13 (by norm_num)

theorem w1_strip_0041 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (371 / 500 : ℝ) ≤ E f ∧ E f ≤ 3 / 4) :
    W1 f ≤ 493078501247641 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 171701) (y := 16160) (l := 109499) (z := -6816) (b := 22831)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_13_terms_int) (by decide +kernel) (by decide +kernel)
    row_13_E12 row_13_E13 (by norm_num)

theorem w1_strip_0042 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (3 / 4 : ℝ) ≤ E f ∧ E f ≤ 379 / 500) :
    W1 f ≤ 18948609 / 100000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 163753) (y := 15272) (l := 113032) (z := -7038) (b := 22120)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_11_terms_int) (by decide +kernel) (by decide +kernel)
    row_11_E12 row_11_E13 (by norm_num)

theorem w1_strip_0043 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (379 / 500 : ℝ) ≤ E f ∧ E f ≤ 383 / 500) :
    W1 f ≤ 7097476763881 / 39062500000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 163753) (y := 15272) (l := 113032) (z := -7038) (b := 22120)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_11_terms_int) (by decide +kernel) (by decide +kernel)
    row_11_E12 row_11_E13 (by norm_num)

theorem w1_strip_0044 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (383 / 500 : ℝ) ≤ E f ∧ E f ≤ 193 / 250) :
    W1 f ≤ 6799541253649 / 39062500000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 163753) (y := 15272) (l := 113032) (z := -7038) (b := 22120)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_11_terms_int) (by decide +kernel) (by decide +kernel)
    row_11_E12 row_11_E13 (by norm_num)

theorem w1_strip_0045 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (193 / 250 : ℝ) ≤ E f ∧ E f ≤ 389 / 500) :
    W1 f ≤ 1645070455609 / 9765625000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 163753) (y := 15272) (l := 113032) (z := -7038) (b := 22120)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_11_terms_int) (by decide +kernel) (by decide +kernel)
    row_11_E12 row_11_E13 (by norm_num)

theorem w1_strip_0046 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (389 / 500 : ℝ) ≤ E f ∧ E f ≤ 98 / 125) :
    W1 f ≤ 405921071235289 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 176070) (y := 11956) (l := 127653) (z := -582587) (b := 28290)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_14_terms_int) (by decide +kernel) (by decide +kernel)
    row_14_E12 row_14_E13 (by norm_num)

theorem w1_strip_0047 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (98 / 125 : ℝ) ≤ E f ∧ E f ≤ 79 / 100) :
    W1 f ≤ 974044641969 / 6250000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 180763) (y := 7908) (l := 146155) (z := -1227868) (b := 62299)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_15_terms_int) (by decide +kernel) (by decide +kernel)
    row_15_E12 row_15_E13 (by norm_num)

theorem w1_strip_0048 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (79 / 100 : ℝ) ≤ E f ∧ E f ≤ 199 / 250) :
    W1 f ≤ 596000984121 / 4000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 180763) (y := 7908) (l := 146155) (z := -1227868) (b := 62299)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_15_terms_int) (by decide +kernel) (by decide +kernel)
    row_15_E12 row_15_E13 (by norm_num)

theorem w1_strip_0049 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (199 / 250 : ℝ) ≤ E f ∧ E f ≤ 401 / 500) :
    W1 f ≤ 3557678764761 / 25000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 180763) (y := 7908) (l := 146155) (z := -1227868) (b := 62299)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_15_terms_int) (by decide +kernel) (by decide +kernel)
    row_15_E12 row_15_E13 (by norm_num)

theorem w1_strip_0050 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (401 / 500 : ℝ) ≤ E f ∧ E f ≤ 81 / 100) :
    W1 f ≤ 338517791715609 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 185847) (y := 9069) (l := 139076) (z := -1233408) (b := 66658)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_16_terms_int) (by decide +kernel) (by decide +kernel)
    row_16_E12 row_16_E13 (by norm_num)

theorem w1_strip_0051 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (81 / 100 : ℝ) ≤ E f ∧ E f ≤ 409 / 500) :
    W1 f ≤ 12302580889 / 97656250000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 185847) (y := 9069) (l := 139076) (z := -1233408) (b := 66658)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_16_terms_int) (by decide +kernel) (by decide +kernel)
    row_16_E12 row_16_E13 (by norm_num)

theorem w1_strip_0052 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (409 / 500 : ℝ) ≤ E f ∧ E f ≤ 413 / 500) :
    W1 f ≤ 1154337508801 / 9765625000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 185847) (y := 9069) (l := 139076) (z := -1233408) (b := 66658)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_16_terms_int) (by decide +kernel) (by decide +kernel)
    row_16_E12 row_16_E13 (by norm_num)

theorem w1_strip_0053 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (413 / 500 : ℝ) ≤ E f ∧ E f ≤ 417 / 500) :
    W1 f ≤ 16888042116 / 152587890625 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 185847) (y := 9069) (l := 139076) (z := -1233408) (b := 66658)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_16_terms_int) (by decide +kernel) (by decide +kernel)
    row_16_E12 row_16_E13 (by norm_num)

theorem w1_strip_0054 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (417 / 500 : ℝ) ≤ E f ∧ E f ≤ 421 / 500) :
    W1 f ≤ 255059457477561 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 191408) (y := 7787) (l := 145507) (z := -1279859) (b := 74054)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_17_terms_int) (by decide +kernel) (by decide +kernel)
    row_17_E12 row_17_E13 (by norm_num)

theorem w1_strip_0055 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (421 / 500 : ℝ) ≤ E f ∧ E f ≤ 106 / 125) :
    W1 f ≤ 236807563433809 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 191408) (y := 7787) (l := 145507) (z := -1279859) (b := 74054)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_17_terms_int) (by decide +kernel) (by decide +kernel)
    row_17_E12 row_17_E13 (by norm_num)

theorem w1_strip_0056 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (106 / 125 : ℝ) ≤ E f ∧ E f ≤ 427 / 500) :
    W1 f ≤ 218323497001 / 2441406250000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 191408) (y := 7787) (l := 145507) (z := -1279859) (b := 74054)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_17_terms_int) (by decide +kernel) (by decide +kernel)
    row_17_E12 row_17_E13 (by norm_num)

theorem w1_strip_0057 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (427 / 500 : ℝ) ≤ E f ∧ E f ≤ 43 / 50) :
    W1 f ≤ 209851931595289 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 197566) (y := 6696) (l := 152579) (z := -31637) (b := 22589)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_18_terms_int) (by decide +kernel) (by decide +kernel)
    row_18_E12 row_18_E13 (by norm_num)

theorem w1_strip_0058 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (43 / 50 : ℝ) ≤ E f ∧ E f ≤ 433 / 500) :
    W1 f ≤ 1967996539609 / 25000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 197566) (y := 6696) (l := 152579) (z := -31637) (b := 22589)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_18_terms_int) (by decide +kernel) (by decide +kernel)
    row_18_E12 row_18_E13 (by norm_num)

theorem w1_strip_0059 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (433 / 500 : ℝ) ≤ E f ∧ E f ≤ 871 / 1000) :
    W1 f ≤ 184166422648849 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 197566) (y := 6696) (l := 152579) (z := -31637) (b := 22589)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_18_terms_int) (by decide +kernel) (by decide +kernel)
    row_18_E12 row_18_E13 (by norm_num)

theorem w1_strip_0060 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (871 / 1000 : ℝ) ≤ E f ∧ E f ≤ 219 / 250) :
    W1 f ≤ 695835338873481 / 10000000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 197566) (y := 6696) (l := 152579) (z := -31637) (b := 22589)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_18_terms_int) (by decide +kernel) (by decide +kernel)
    row_18_E12 row_18_E13 (by norm_num)

theorem w1_strip_0061 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (219 / 250 : ℝ) ≤ E f ∧ E f ≤ 22 / 25) :
    W1 f ≤ 41010562794601 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 197566) (y := 6696) (l := 152579) (z := -31637) (b := 22589)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_18_terms_int) (by decide +kernel) (by decide +kernel)
    row_18_E12 row_18_E13 (by norm_num)

theorem w1_strip_0062 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (22 / 25 : ℝ) ≤ E f ∧ E f ≤ 883 / 1000) :
    W1 f ≤ 390538754761 / 6250000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 204494) (y := 5740) (l := 160477) (z := -338290) (b := 38168)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_19_terms_int) (by decide +kernel) (by decide +kernel)
    row_19_E12 row_19_E13 (by norm_num)

theorem w1_strip_0063 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (883 / 1000 : ℝ) ≤ E f ∧ E f ≤ 443 / 500) :
    W1 f ≤ 601024890924481 / 10000000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 204494) (y := 5740) (l := 160477) (z := -338290) (b := 38168)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_19_terms_int) (by decide +kernel) (by decide +kernel)
    row_19_E12 row_19_E13 (by norm_num)

theorem w1_strip_0064 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (443 / 500 : ℝ) ≤ E f ∧ E f ≤ 889 / 1000) :
    W1 f ≤ 144412831461721 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 204494) (y := 5740) (l := 160477) (z := -338290) (b := 38168)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_19_terms_int) (by decide +kernel) (by decide +kernel)
    row_19_E12 row_19_E13 (by norm_num)

theorem w1_strip_0065 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (889 / 1000 : ℝ) ≤ E f ∧ E f ≤ 223 / 250) :
    W1 f ≤ 554741312384809 / 10000000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 204494) (y := 5740) (l := 160477) (z := -338290) (b := 38168)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_19_terms_int) (by decide +kernel) (by decide +kernel)
    row_19_E12 row_19_E13 (by norm_num)

theorem w1_strip_0066 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (223 / 250 : ℝ) ≤ E f ∧ E f ≤ 447 / 500) :
    W1 f ≤ 33268428158641 / 625000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 204494) (y := 5740) (l := 160477) (z := -338290) (b := 38168)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_19_terms_int) (by decide +kernel) (by decide +kernel)
    row_19_E12 row_19_E13 (by norm_num)

theorem w1_strip_0067 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (447 / 500 : ℝ) ≤ E f ∧ E f ≤ 112 / 125) :
    W1 f ≤ 129397017828961 / 2500000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 204494) (y := 5740) (l := 160477) (z := -338290) (b := 38168)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_19_terms_int) (by decide +kernel) (by decide +kernel)
    row_19_E12 row_19_E13 (by norm_num)

theorem w1_strip_0068 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (112 / 125 : ℝ) ≤ E f ∧ E f ≤ 449 / 500) :
    W1 f ≤ 78312104649 / 1562500000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 212459) (y := 3409) (l := 182485) (z := -1257480) (b := 76806)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_20_terms_int) (by decide +kernel) (by decide +kernel)
    row_20_E12 row_20_E13 (by norm_num)

theorem w1_strip_0069 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (449 / 500 : ℝ) ≤ E f ∧ E f ≤ 899 / 1000) :
    W1 f ≤ 4849891849009 / 100000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 212459) (y := 3409) (l := 182485) (z := -1257480) (b := 76806)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_20_terms_int) (by decide +kernel) (by decide +kernel)
    row_20_E12 row_20_E13 (by norm_num)

theorem w1_strip_0070 {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolean f) (hmean : (899 / 1000 : ℝ) ≤ E f ∧ E f ≤ 9 / 10) :
    W1 f ≤ 19079397792009 / 400000000000000 :=
  W1_le_of_charfun_poly hf hmean (M := 100000) (k := 212459) (y := 3409) (l := 182485) (z := -1257480) (b := 76806)
    (by norm_num) (by norm_num) (by norm_num)
    (toRatTerms row_20_terms_int) (by decide +kernel) (by decide +kernel)
    row_20_E12 row_20_E13 (by norm_num)

end Conj39WeightProofs

#print axioms Conj39WeightProofs.w1_strip_0018
#print axioms Conj39WeightProofs.w1_strip_0019
#print axioms Conj39WeightProofs.w1_strip_0020
#print axioms Conj39WeightProofs.w1_strip_0021
#print axioms Conj39WeightProofs.w1_strip_0022
#print axioms Conj39WeightProofs.w1_strip_0023
#print axioms Conj39WeightProofs.w1_strip_0024
#print axioms Conj39WeightProofs.w1_strip_0025
#print axioms Conj39WeightProofs.w1_strip_0026
#print axioms Conj39WeightProofs.w1_strip_0027
#print axioms Conj39WeightProofs.w1_strip_0028
#print axioms Conj39WeightProofs.w1_strip_0029
#print axioms Conj39WeightProofs.w1_strip_0030
#print axioms Conj39WeightProofs.w1_strip_0031
#print axioms Conj39WeightProofs.w1_strip_0032
#print axioms Conj39WeightProofs.w1_strip_0033
#print axioms Conj39WeightProofs.w1_strip_0034
#print axioms Conj39WeightProofs.w1_strip_0035
#print axioms Conj39WeightProofs.w1_strip_0036
#print axioms Conj39WeightProofs.w1_strip_0037
#print axioms Conj39WeightProofs.w1_strip_0038
#print axioms Conj39WeightProofs.w1_strip_0039
#print axioms Conj39WeightProofs.w1_strip_0040
#print axioms Conj39WeightProofs.w1_strip_0041
#print axioms Conj39WeightProofs.w1_strip_0042
#print axioms Conj39WeightProofs.w1_strip_0043
#print axioms Conj39WeightProofs.w1_strip_0044
#print axioms Conj39WeightProofs.w1_strip_0045
#print axioms Conj39WeightProofs.w1_strip_0046
#print axioms Conj39WeightProofs.w1_strip_0047
#print axioms Conj39WeightProofs.w1_strip_0048
#print axioms Conj39WeightProofs.w1_strip_0049
#print axioms Conj39WeightProofs.w1_strip_0050
#print axioms Conj39WeightProofs.w1_strip_0051
#print axioms Conj39WeightProofs.w1_strip_0052
#print axioms Conj39WeightProofs.w1_strip_0053
#print axioms Conj39WeightProofs.w1_strip_0054
#print axioms Conj39WeightProofs.w1_strip_0055
#print axioms Conj39WeightProofs.w1_strip_0056
#print axioms Conj39WeightProofs.w1_strip_0057
#print axioms Conj39WeightProofs.w1_strip_0058
#print axioms Conj39WeightProofs.w1_strip_0059
#print axioms Conj39WeightProofs.w1_strip_0060
#print axioms Conj39WeightProofs.w1_strip_0061
#print axioms Conj39WeightProofs.w1_strip_0062
#print axioms Conj39WeightProofs.w1_strip_0063
#print axioms Conj39WeightProofs.w1_strip_0064
#print axioms Conj39WeightProofs.w1_strip_0065
#print axioms Conj39WeightProofs.w1_strip_0066
#print axioms Conj39WeightProofs.w1_strip_0067
#print axioms Conj39WeightProofs.w1_strip_0068
#print axioms Conj39WeightProofs.w1_strip_0069
#print axioms Conj39WeightProofs.w1_strip_0070
