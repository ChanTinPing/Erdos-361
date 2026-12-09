import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_1_84_105_106_136_138 : List (Row×ℚ) := [
  (.window 1 [111, 113, 113, 113],(1/8)),
  (.window 0 [0, 0, 144],(1/3)),
  (.window 1 [0, 0, 113],(1/6)),
  (.unit 106 111,(2/3)),
  (.unit 111 113,(13/24)),
  (.unit 136 144,(1/3)),
  (.unit 247 249,(1/8)),
  (.primary 105 106,(2/3))]

theorem cover_1_84_105_106_136_138 : Covered true ⟨84,105,106,136,138⟩ :=
  covers_of_list (D:=249) (xs:=data_cover_1_84_105_106_136_138) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_204_205_276_278 : List (Row×ℚ) := [
  (.window 0 [4, 24, 212],(9/40)),
  (.window 0 [204, 204, 409, 409, 430],(1/20)),
  (.window 0 [7, 25, 208],(9/40)),
  (.window 0 [0, 408, 409, 409, 430],(1/10)),
  (.window 1 [228, 228, 228, 228],(9/80)),
  (.unit 0 4,(9/10)),
  (.unit 4 7,(27/40)),
  (.unit 7 24,(9/20)),
  (.unit 24 25,(9/40)),
  (.unit 211 212,(9/40)),
  (.mono 228 229,(9/40)),
  (.mono 409 412,(3/10)),
  (.mono 412 416,(3/40)),
  (.early 416 430,(3/20))]

theorem cover_1_168_204_205_276_278 : Covered true ⟨168,204,205,276,278⟩ :=
  covers_of_list (D:=504) (xs:=data_cover_1_168_204_205_276_278) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_205_206_276_278 : List (Row×ℚ) := [
  (.window 1 [222, 227, 227, 227],(15/104)),
  (.window 0 [0, 365, 430, 430, 430],(1/13)),
  (.window 0 [12, 20, 207],(4/13)),
  (.window 0 [0, 0, 466, 481],(1/26)),
  (.window 1 [0, 0, 217],(1/26)),
  (.window 0 [0, 0, 265],(1/26)),
  (.window 0 [0, 0, 276],(1/26)),
  (.unit 0 12,(8/13)),
  (.unit 12 20,(4/13)),
  (.unit 205 207,(4/13)),
  (.unit 217 222,(7/26)),
  (.unit 222 225,(1/8)),
  (.unit 225 227,(45/104)),
  (.mono 265 276,(1/26)),
  (.mono 466 470,(1/26)),
  (.mono 365 412,(1/13)),
  (.unit 493 498,(1/26)),
  (.unit 498 503,(19/104)),
  (.early 412 430,(3/13))]

theorem cover_1_168_205_206_276_278 : Covered true ⟨168,205,206,276,278⟩ :=
  covers_of_list (D:=503) (xs:=data_cover_1_168_205_206_276_278) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_102_103_139_140 : List (Row×ℚ) := [
  (.window 0 [0, 186, 214, 214, 214],(1/9)),
  (.window 0 [2, 11, 107],(1/6)),
  (.window 1 [110, 110, 110, 110],(1/36)),
  (.window 0 [5, 11, 104],(1/6)),
  (.window 0 [8, 10, 102],(1/9)),
  (.window 1 [113, 113, 113, 113],(1/9)),
  (.unit 0 2,(8/9)),
  (.unit 2 5,(13/18)),
  (.unit 5 8,(5/9)),
  (.unit 8 10,(4/9)),
  (.unit 10 11,(1/3)),
  (.unit 112 113,(1/9)),
  (.unit 249 252,(1/9)),
  (.mono 186 204,(1/9)),
  (.early 206 209,(1/6)),
  (.early 209 214,(1/3))]

theorem cover_1_84_102_103_139_140 : Covered true ⟨84,102,103,139,140⟩ :=
  covers_of_list (D:=252) (xs:=data_cover_1_84_102_103_139_140) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_103_104_138_140 : List (Row×ℚ) := [
  (.window 1 [111, 113, 113, 113],(7/72)),
  (.window 0 [0, 0, 148],(1/12)),
  (.window 1 [0, 0, 113],(1/24)),
  (.window 0 [8, 10, 105],(1/24)),
  (.window 0 [5, 11, 103],(1/4)),
  (.window 1 [110, 110, 110, 110],(11/288)),
  (.window 0 [0, 201, 206, 206, 214],(1/12)),
  (.window 0 [1, 10, 108],(1/24)),
  (.unit 0 1,(2/3)),
  (.unit 1 5,(5/8)),
  (.unit 5 8,(3/8)),
  (.unit 8 10,(1/3)),
  (.unit 10 11,(1/4)),
  (.unit 249 251,(1/4)),
  (.unit 104 105,(1/24)),
  (.unit 108 110,(5/24)),
  (.unit 110 111,(1/18)),
  (.mono 113 114,(1/4)),
  (.unit 138 148,(1/12)),
  (.mono 201 206,(1/12)),
  (.unit 248 249,(11/72)),
  (.early 208 211,(1/24)),
  (.early 211 214,(1/12))]

theorem cover_1_84_103_104_138_140 : Covered true ⟨84,103,104,138,140⟩ :=
  covers_of_list (D:=251) (xs:=data_cover_1_84_103_104_138_140) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_102_103_140_142 : List (Row×ℚ) := [
  (.window 1 [0, 0, 112],(5/102)),
  (.window 0 [8, 8, 104],(4/51)),
  (.window 1 [110, 110, 110, 110],(2/51)),
  (.window 0 [0, 0, 140],(5/51)),
  (.window 1 [112, 112, 112, 112],(13/136)),
  (.window 0 [5, 204, 204, 204, 212],(2/51)),
  (.window 0 [3, 10, 107],(2/51)),
  (.window 0 [2, 204, 204, 212, 212],(2/51)),
  (.window 0 [9, 10, 102],(10/51)),
  (.unit 0 2,(12/17)),
  (.unit 2 3,(2/3)),
  (.unit 3 5,(32/51)),
  (.unit 5 8,(10/17)),
  (.unit 8 9,(22/51)),
  (.unit 9 10,(4/17)),
  (.mono 104 105,(2/51)),
  (.unit 111 112,(10/51)),
  (.unit 242 250,(5/51)),
  (.unit 250 252,(13/51)),
  (.early 206 209,(4/51)),
  (.early 209 212,(2/17))]

theorem cover_1_84_102_103_140_142 : Covered true ⟨84,102,103,140,142⟩ :=
  covers_of_list (D:=252) (xs:=data_cover_1_84_102_103_140_142) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_103_104_140_142 : List (Row×ℚ) := [
  (.window 1 [109, 111, 111, 111],(32/243)),
  (.window 0 [0, 0, 148],(14/81)),
  (.window 1 [0, 0, 111],(7/81)),
  (.window 0 [8, 8, 103],(52/243)),
  (.window 0 [10, 206, 206, 206, 206],(13/243)),
  (.unit 0 8,(13/27)),
  (.unit 8 10,(13/243)),
  (.unit 103 109,(32/243)),
  (.unit 249 251,(32/243)),
  (.mono 111 113,(13/243)),
  (.unit 140 148,(14/81))]

theorem cover_1_84_103_104_140_142 : Covered true ⟨84,103,104,140,142⟩ :=
  covers_of_list (D:=251) (xs:=data_cover_1_84_103_104_140_142) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_104_106_138_140 : List (Row×ℚ) := [
  (.window 1 [105, 110, 112, 112],(1/8)),
  (.window 0 [0, 0, 146],(1/3)),
  (.window 1 [0, 0, 112],(1/6)),
  (.unit 105 110,(13/24)),
  (.unit 110 112,(5/12)),
  (.unit 138 146,(1/3)),
  (.unit 243 248,(1/8)),
  (.unit 248 250,(1/4)),
  (.primary 104 105,(2/3))]

theorem cover_1_84_104_106_138_140 : Covered true ⟨84,104,106,138,140⟩ :=
  covers_of_list (D:=250) (xs:=data_cover_1_84_104_106_138_140) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_104_106_140_142 : List (Row×ℚ) := [
  (.window 1 [106, 110, 110, 110],(1/8)),
  (.window 0 [0, 0, 146],(1/3)),
  (.window 1 [0, 0, 110],(1/6)),
  (.unit 105 106,(2/3)),
  (.unit 106 110,(13/24)),
  (.unit 140 146,(1/3)),
  (.unit 246 250,(1/8)),
  (.primary 104 105,(2/3))]

theorem cover_1_84_104_106_140_142 : Covered true ⟨84,104,106,140,142⟩ :=
  covers_of_list (D:=250) (xs:=data_cover_1_84_104_106_140_142) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_102_104_142_144 : List (Row×ℚ) := [
  (.window 1 [104, 110, 110, 110],(1/15)),
  (.window 0 [0, 0, 150],(2/15)),
  (.window 1 [0, 0, 110],(1/15)),
  (.window 0 [8, 10, 102],(1/5)),
  (.window 0 [7, 8, 106],(1/15)),
  (.window 0 [5, 204, 204, 204, 211],(1/15)),
  (.window 1 [110, 112, 112, 112],(1/15)),
  (.unit 0 5,(3/5)),
  (.unit 5 7,(8/15)),
  (.unit 7 8,(7/15)),
  (.unit 8 10,(1/5)),
  (.unit 102 104,(1/15)),
  (.unit 109 110,(1/15)),
  (.unit 210 211,(1/15)),
  (.unit 246 252,(1/15)),
  (.mono 106 107,(1/15)),
  (.unit 142 150,(2/15)),
  (.early 208 210,(1/15))]

theorem cover_1_84_102_104_142_144 : Covered true ⟨84,102,104,142,144⟩ :=
  covers_of_list (D:=252) (xs:=data_cover_1_84_102_104_142_144) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
