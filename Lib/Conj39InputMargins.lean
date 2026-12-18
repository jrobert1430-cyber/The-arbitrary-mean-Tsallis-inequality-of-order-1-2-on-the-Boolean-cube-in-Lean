import Lib.Conj39ScalarInputs
import Lib.Conj39AdaptiveMargin

namespace Conj39ScalarInputs

theorem checkedMargins : Margins Conj39AdaptiveMargin.U where
  margin_0017 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (1/2)) (h := (51/100))
      (θ := (301/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0018 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (51/100)) (h := (259/500))
      (θ := (33/10000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0019 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (259/500)) (h := (263/500))
      (θ := (89/25000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0020 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (263/500)) (h := (267/500))
      (θ := (383/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0021 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (267/500)) (h := (68/125))
      (θ := (413/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0022 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (68/125)) (h := (277/500))
      (θ := (227/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0023 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (277/500)) (h := (141/250))
      (θ := (1/200)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0024 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (141/250)) (h := (287/500))
      (θ := (11/2000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0025 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (287/500)) (h := (293/500))
      (θ := (303/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0026 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (293/500)) (h := (149/250))
      (θ := (681/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0027 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (149/250)) (h := (303/500))
      (θ := (751/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0028 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (303/500)) (h := (77/125))
      (θ := (207/25000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0029 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (77/125)) (h := (313/500))
      (θ := (457/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0030 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (313/500)) (h := (159/250))
      (θ := (1009/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0031 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (159/250)) (h := (323/500))
      (θ := (557/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0032 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (323/500)) (h := (82/125))
      (θ := (123/10000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0033 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (82/125)) (h := (167/250))
      (θ := (679/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0034 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (167/250)) (h := (17/25))
      (θ := (153/10000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0035 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (17/25)) (h := (173/250))
      (θ := (431/25000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0036 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (173/250)) (h := (88/125))
      (θ := (971/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0037 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (88/125)) (h := (357/500))
      (θ := (547/25000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0038 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (357/500)) (h := (181/250))
      (θ := (2417/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0039 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (181/250)) (h := (367/500))
      (θ := (2669/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0040 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (367/500)) (h := (371/500))
      (θ := (737/25000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0041 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (371/500)) (h := (3/4))
      (θ := (3191/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0042 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (3/4)) (h := (379/500))
      (θ := (1727/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0043 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (379/500)) (h := (383/500))
      (θ := (3739/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0044 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (383/500)) (h := (193/250))
      (θ := (4047/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0045 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (193/250)) (h := (389/500))
      (θ := (859/20000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0046 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (389/500)) (h := (98/125))
      (θ := (2279/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0047 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (98/125)) (h := (79/100))
      (θ := (2419/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0048 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (79/100)) (h := (199/250))
      (θ := (2567/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0049 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (199/250)) (h := (401/500))
      (θ := (5449/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0050 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (401/500)) (h := (81/100))
      (θ := (5783/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0051 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (81/100)) (h := (409/500))
      (θ := (6261/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0052 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (409/500)) (h := (413/500))
      (θ := (339/5000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0053 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (413/500)) (h := (417/500))
      (θ := (7343/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0054 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (417/500)) (h := (421/500))
      (θ := (1591/20000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0055 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (421/500)) (h := (106/125))
      (θ := (431/5000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0056 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (106/125)) (h := (427/500))
      (θ := (9157/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0057 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (427/500)) (h := (43/50))
      (θ := (9729/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0058 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (43/50)) (h := (433/500))
      (θ := (517/5000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0059 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (433/500)) (h := (871/1000))
      (θ := (10993/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0060 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (871/1000)) (h := (219/250))
      (θ := (11571/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0061 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (219/250)) (h := (22/25))
      (θ := (12183/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0062 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (22/25)) (h := (883/1000))
      (θ := (12699/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0063 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (883/1000)) (h := (443/500))
      (θ := (6551/50000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0064 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (443/500)) (h := (889/1000))
      (θ := (13519/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0065 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (889/1000)) (h := (223/250))
      (θ := (13951/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0066 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (223/250)) (h := (447/500))
      (θ := (14399/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0067 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (447/500)) (h := (112/125))
      (θ := (3677/25000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0068 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (112/125)) (h := (449/500))
      (θ := (15023/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0069 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (449/500)) (h := (899/1000))
      (θ := (15347/100000)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h
  margin_0070 := by
    intro m hl hh
    have h := Conj39AdaptiveMargin.margin_of_mem_weightedStrips (ℓ := (899/1000)) (h := (9/10))
      (θ := (1939/12500)) (by decide +kernel) (m := m) (by push_cast; exact hl) (by push_cast; exact hh)
    push_cast at h
    exact h

end Conj39ScalarInputs
#print axioms Conj39ScalarInputs.checkedMargins
