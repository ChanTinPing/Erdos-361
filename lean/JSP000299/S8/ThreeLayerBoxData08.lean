import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_84_99_100_150_152 : List (Row×ℚ) := [
  (.window 1 [0, 0, 105],(4/15)),
  (.window 0 [8, 156, 156, 157],(1/5)),
  (.window 0 [0, 4, 150],(1/15)),
  (.window 1 [0, 1, 99],(1/15)),
  (.unit 0 1,(1/3)),
  (.unit 1 4,(4/15)),
  (.unit 4 8,(1/5)),
  (.unit 156 157,(1/5)),
  (.unit 103 105,(1/15)),
  (.mono 105 107,(1/5)),
  (.unit 150 151,(8/15)),
  (.unit 151 156,(3/5)),
  (.unit 249 255,(2/15))]

theorem cover_0_84_99_100_150_152 : Covered false ⟨84,99,100,150,152⟩ :=
  covers_of_list (D:=255) (xs:=data_cover_0_84_99_100_150_152) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_100_102_149_150 : List (Row×ℚ) := [
  (.window 1 [105, 105, 105, 112],(1/8)),
  (.window 0 [0, 0, 154],(1/3)),
  (.window 1 [0, 0, 105],(1/6)),
  (.unit 100 105,(2/3)),
  (.unit 105 112,(1/8)),
  (.unit 149 154,(1/3))]

theorem cover_0_84_100_102_149_150 : Covered false ⟨84,100,102,149,150⟩ :=
  covers_of_list (D:=254) (xs:=data_cover_0_84_100_102_149_150) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_100_102_150_152 : List (Row×ℚ) := [
  (.window 1 [104, 104, 104, 114],(1/8)),
  (.window 0 [0, 0, 154],(1/3)),
  (.window 1 [0, 0, 104],(1/6)),
  (.unit 100 104,(2/3)),
  (.unit 104 114,(1/8)),
  (.unit 150 154,(1/3))]

theorem cover_0_84_100_102_150_152 : Covered false ⟨84,100,102,150,152⟩ :=
  covers_of_list (D:=254) (xs:=data_cover_0_84_100_102_150_152) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_100_152_153 : List (Row×ℚ) := [
  (.window 0 [0, 4, 120],(2/49)),
  (.window 1 [0, 0, 104],(15/49)),
  (.window 0 [6, 19, 99],(2/49)),
  (.window 0 [4, 158, 158, 158],(10/49)),
  (.window 0 [4, 196, 196, 218, 218],(1/49)),
  (.unit 0 4,(17/49)),
  (.unit 4 6,(4/49)),
  (.unit 6 19,(2/49)),
  (.unit 98 99,(2/49)),
  (.unit 117 120,(2/49)),
  (.unit 102 104,(13/49)),
  (.unit 152 158,(30/49)),
  (.mono 196 197,(2/49))]

theorem cover_0_84_98_100_152_153 : Covered false ⟨84,98,100,152,153⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_100_152_153) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_100_153_155 : List (Row×ℚ) := [
  (.window 0 [0, 0, 158],(1/15)),
  (.window 1 [0, 2, 100],(2/15)),
  (.window 0 [4, 158, 158, 158],(1/5)),
  (.window 1 [5, 6, 103],(1/5)),
  (.unit 0 2,(11/15)),
  (.unit 2 4,(3/5)),
  (.unit 4 5,(2/5)),
  (.unit 5 6,(1/5)),
  (.unit 102 103,(1/5)),
  (.unit 98 100,(2/15)),
  (.unit 153 155,(2/15)),
  (.unit 253 256,(2/15)),
  (.unit 155 158,(4/15)),
  (.mono 158 159,(1/5))]

theorem cover_0_84_98_100_153_155 : Covered false ⟨84,98,100,153,155⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_100_153_155) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_100_102_152_153 : List (Row×ℚ) := [
  (.window 1 [102, 102, 102, 118],(1/12)),
  (.window 0 [0, 0, 154],(1/3)),
  (.window 1 [0, 0, 70],(1/9)),
  (.window 1 [2, 100, 100, 222],(1/9)),
  (.unit 0 2,(1/9)),
  (.mono 70 100,(1/9)),
  (.unit 100 102,(1/3)),
  (.unit 102 118,(1/12)),
  (.unit 152 154,(2/9)),
  (.unit 252 254,(2/9))]

theorem cover_0_84_100_102_152_153 : Covered false ⟨84,100,102,152,153⟩ :=
  covers_of_list (D:=254) (xs:=data_cover_0_84_100_102_152_153) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_100_102_153_155 : List (Row×ℚ) := [
  (.window 1 [101, 101, 101, 120],(1/12)),
  (.window 0 [0, 0, 154],(1/3)),
  (.window 1 [0, 0, 69],(1/9)),
  (.window 1 [1, 100, 100, 222],(1/9)),
  (.unit 0 1,(1/9)),
  (.mono 69 100,(1/9)),
  (.unit 100 101,(1/3)),
  (.unit 101 120,(1/12)),
  (.unit 153 154,(2/9)),
  (.unit 253 254,(2/9))]

theorem cover_0_84_100_102_153_155 : Covered false ⟨84,100,102,153,155⟩ :=
  covers_of_list (D:=254) (xs:=data_cover_0_84_100_102_153_155) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_100_155_156 : List (Row×ℚ) := [
  (.mass 196 (41/252),(1/8)),
  (.window 0 [158, 158, 158, 158, 200],(1/8)),
  (.window 0 [0, 0, 158],(1/6)),
  (.window 1 [0, 2, 99],(1/3)),
  (.unit 0 2,(1/3)),
  (.unit 98 99,(1/3)),
  (.unit 155 157,(1/3)),
  (.unit 254 256,(1/3)),
  (.unit 157 158,(2/3)),
  (.unit 196 200,(1/8))]

theorem cover_0_84_98_100_155_156 : Covered false ⟨84,98,100,155,156⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_100_155_156) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_100_156_158 : List (Row×ℚ) := [
  (.mass 196 (41/252),(1/8)),
  (.window 0 [158, 158, 158, 158, 200],(1/8)),
  (.window 0 [0, 0, 158],(1/6)),
  (.window 1 [1, 2, 98],(1/3)),
  (.unit 0 1,(2/3)),
  (.unit 1 2,(1/3)),
  (.unit 157 158,(1/3)),
  (.unit 254 256,(1/3)),
  (.unit 196 200,(1/8))]

theorem cover_0_84_98_100_156_158 : Covered false ⟨84,98,100,156,158⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_100_156_158) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_204_205_268_270 : List (Row×ℚ) := [
  (.window 1 [0, 0, 236],(1/56)),
  (.window 1 [236, 236, 236, 236],(23/224)),
  (.window 0 [0, 0, 268],(1/28)),
  (.window 0 [0, 4, 472, 472],(1/56)),
  (.window 0 [204, 408, 438, 438, 438, 438],(3/28)),
  (.window 0 [0, 32, 208],(1/56)),
  (.window 0 [2, 32, 206],(23/56)),
  (.unit 0 2,(6/7)),
  (.unit 2 4,(25/56)),
  (.unit 4 32,(3/7)),
  (.early 410 412,(23/56)),
  (.early 412 438,(3/7))]

theorem cover_1_168_204_205_268_270 : Covered true ⟨168,204,205,268,270⟩ :=
  covers_of_list (D:=504) (xs:=data_cover_1_168_204_205_268_270) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
