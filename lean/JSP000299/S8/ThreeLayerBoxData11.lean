import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_1_84_102_104_144_146 : List (Row×ℚ) := [
  (.window 1 [108, 108, 108, 108],(1/8)),
  (.window 0 [0, 0, 150],(1/3)),
  (.window 1 [0, 0, 108],(1/6)),
  (.unit 102 108,(2/3)),
  (.unit 144 150,(1/3))]

theorem cover_1_84_102_104_144_146 : Covered true ⟨84,102,104,144,146⟩ :=
  covers_of_list (D:=252) (xs:=data_cover_1_84_102_104_144_146) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_104_106_142_144 : List (Row×ℚ) := [
  (.window 1 [108, 108, 108, 110],(1/8)),
  (.window 0 [0, 0, 146],(1/3)),
  (.window 1 [0, 0, 108],(1/6)),
  (.unit 105 108,(2/3)),
  (.unit 108 110,(1/8)),
  (.unit 142 146,(1/3)),
  (.primary 104 105,(2/3))]

theorem cover_1_84_104_106_142_144 : Covered true ⟨84,104,106,142,144⟩ :=
  covers_of_list (D:=250) (xs:=data_cover_1_84_104_106_142_144) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_104_106_144_146 : List (Row×ℚ) := [
  (.window 1 [106, 106, 106, 114],(1/8)),
  (.window 0 [0, 0, 146],(1/3)),
  (.window 1 [0, 0, 106],(1/6)),
  (.unit 105 106,(2/3)),
  (.unit 106 114,(1/8)),
  (.unit 144 146,(1/3)),
  (.primary 104 105,(2/3))]

theorem cover_1_84_104_106_144_146 : Covered true ⟨84,104,106,144,146⟩ :=
  covers_of_list (D:=250) (xs:=data_cover_1_84_104_106_144_146) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_102_104_146_148 : List (Row×ℚ) := [
  (.window 1 [106, 106, 106, 112],(1/8)),
  (.window 0 [0, 0, 150],(1/3)),
  (.window 1 [0, 0, 106],(1/6)),
  (.unit 102 106,(2/3)),
  (.unit 106 112,(1/8)),
  (.unit 146 150,(1/3))]

theorem cover_1_84_102_104_146_148 : Covered true ⟨84,102,104,146,148⟩ :=
  covers_of_list (D:=252) (xs:=data_cover_1_84_102_104_146_148) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_102_104_148_150 : List (Row×ℚ) := [
  (.window 1 [104, 104, 104, 116],(1/8)),
  (.window 0 [0, 0, 150],(1/3)),
  (.window 1 [0, 0, 104],(1/6)),
  (.unit 102 104,(2/3)),
  (.unit 104 116,(1/8)),
  (.unit 148 150,(1/3))]

theorem cover_1_84_102_104_148_150 : Covered true ⟨84,102,104,148,150⟩ :=
  covers_of_list (D:=252) (xs:=data_cover_1_84_102_104_148_150) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
