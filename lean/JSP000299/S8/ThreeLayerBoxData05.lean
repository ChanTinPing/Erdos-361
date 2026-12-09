import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_168_201_202_284_286 : List (Row×ℚ) := [
  (.window 0 [0, 393, 422, 422, 422],(5/152)),
  (.window 0 [20, 22, 201],(53/304)),
  (.window 0 [0, 0, 289],(7/76)),
  (.window 1 [0, 0, 223],(53/304)),
  (.window 1 [16, 284, 284, 284],(13/152)),
  (.window 0 [203, 306, 306, 422, 422],(13/304)),
  (.window 1 [221, 221, 221, 221],(53/1216)),
  (.unit 0 16,(33/76)),
  (.unit 16 20,(53/152)),
  (.unit 20 22,(53/304)),
  (.unit 201 203,(13/304)),
  (.unit 284 289,(7/76)),
  (.unit 490 505,(7/76)),
  (.unit 300 306,(13/152)),
  (.mono 393 402,(5/152)),
  (.unit 402 404,(43/304)),
  (.unit 505 507,(81/304)),
  (.early 404 422,(7/38))]

theorem cover_0_168_201_202_284_286 : Covered false ⟨168,201,202,284,286⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_284_286) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_101_102_141_142 : List (Row×ℚ) := [
  (.window 1 [110, 112, 112, 112],(1/300)),
  (.window 1 [0, 0, 112],(11/100)),
  (.window 0 [10, 10, 101],(3/25)),
  (.window 0 [0, 0, 141],(1/25)),
  (.window 0 [0, 0, 237, 238],(1/50)),
  (.window 0 [7, 11, 103],(3/25)),
  (.window 1 [111, 111, 111, 111],(89/1200)),
  (.window 0 [1, 202, 202, 212, 212],(3/50)),
  (.window 1 [12, 141, 141, 141],(3/50)),
  (.window 0 [2, 108, 153, 212],(3/50)),
  (.unit 0 1,(33/50)),
  (.unit 1 2,(3/5)),
  (.unit 2 7,(27/50)),
  (.unit 7 10,(21/50)),
  (.unit 10 11,(9/50)),
  (.unit 11 12,(3/50)),
  (.unit 102 103,(3/50)),
  (.unit 108 110,(3/50)),
  (.unit 110 111,(17/300)),
  (.mono 237 238,(1/50)),
  (.mono 238 242,(1/25)),
  (.unit 251 252,(1/300)),
  (.unit 252 253,(3/10)),
  (.early 204 209,(3/25)),
  (.early 209 212,(9/50))]

theorem cover_0_84_101_102_141_142 : Covered false ⟨84,101,102,141,142⟩ :=
  covers_of_list (D:=253) (xs:=data_cover_0_84_101_102_141_142) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_101_102_142_143 : List (Row×ℚ) := [
  (.window 1 [109, 111, 111, 111],(23/288)),
  (.window 0 [0, 196, 211, 211, 211],(1/18)),
  (.window 1 [0, 0, 111],(1/8)),
  (.window 0 [10, 10, 101],(2/9)),
  (.window 1 [8, 142, 142, 142],(1/12)),
  (.window 0 [0, 0, 149],(1/12)),
  (.unit 0 8,(19/36)),
  (.unit 8 10,(4/9)),
  (.mono 109 111,(23/288)),
  (.mono 149 150,(1/12)),
  (.mono 196 202,(1/18)),
  (.unit 202 204,(1/6)),
  (.unit 250 251,(1/12)),
  (.unit 251 253,(47/288)),
  (.early 204 211,(1/6))]

theorem cover_0_84_101_102_142_143 : Covered false ⟨84,101,102,142,143⟩ :=
  covers_of_list (D:=253) (xs:=data_cover_0_84_101_102_142_143) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_143_144 : List (Row×ℚ) := [
  (.window 0 [0, 1, 241, 241],(57/431)),
  (.window 0 [1, 210, 210, 210, 210],(27/431)),
  (.window 0 [82, 100, 100, 196],(23/431)),
  (.window 0 [3, 100, 180, 196],(62/431)),
  (.window 1 [0, 0, 99],(38/431)),
  (.window 0 [96, 96, 96, 190],(101/1293)),
  (.window 0 [0, 0, 143],(76/431)),
  (.window 0 [98, 98, 98, 184],(85/1293)),
  (.unit 0 1,(146/431)),
  (.unit 1 3,(62/431)),
  (.mono 82 96,(23/431)),
  (.mono 96 98,(124/431)),
  (.unit 99 100,(46/431)),
  (.mono 100 101,(62/431)),
  (.mono 180 184,(39/431)),
  (.mono 184 190,(202/1293)),
  (.mono 190 194,(101/431)),
  (.mono 241 242,(38/431)),
  (.early 198 210,(108/431))]

theorem cover_0_84_98_99_143_144 : Covered false ⟨84,98,99,143,144⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_143_144) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_198_199_286_288 : List (Row×ℚ) := [
  (.window 0 [0, 402, 420, 420, 420],(5/41)),
  (.window 1 [0, 0, 223],(4/41)),
  (.window 0 [24, 24, 198],(2/41)),
  (.window 0 [0, 0, 277],(8/41)),
  (.window 0 [2, 2, 475, 475],(4/41)),
  (.window 0 [198, 200, 200, 356],(9/41)),
  (.unit 0 2,(12/41)),
  (.unit 2 24,(4/41)),
  (.unit 222 223,(4/41)),
  (.unit 509 510,(4/41)),
  (.unit 198 200,(10/41)),
  (.mono 277 286,(8/41)),
  (.mono 356 396,(9/41)),
  (.unit 396 398,(2/41)),
  (.early 398 402,(20/41)),
  (.early 402 420,(15/41))]

theorem cover_0_168_198_199_286_288 : Covered false ⟨168,198,199,286,288⟩ :=
  covers_of_list (D:=510) (xs:=data_cover_0_168_198_199_286_288) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_199_200_286_288 : List (Row×ℚ) := [
  (.window 1 [0, 0, 222],(1/12)),
  (.window 0 [23, 23, 199],(1/6)),
  (.window 0 [200, 201, 420, 420, 420],(1/6)),
  (.window 1 [222, 222, 222, 222],(1/16)),
  (.window 0 [0, 0, 279],(1/6)),
  (.window 0 [0, 0, 475, 478],(1/12)),
  (.unit 0 23,(1/3)),
  (.unit 199 200,(1/3)),
  (.unit 399 400,(1/3)),
  (.unit 508 509,(1/3)),
  (.unit 200 201,(1/6)),
  (.unit 398 399,(1/6)),
  (.mono 279 286,(1/6)),
  (.mono 475 478,(1/12)),
  (.early 400 420,(1/2))]

theorem cover_0_168_199_200_286_288 : Covered false ⟨168,199,200,286,288⟩ :=
  covers_of_list (D:=509) (xs:=data_cover_0_168_199_200_286_288) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_144_146 : List (Row×ℚ) := [
  (.transport 1 95 96,(23/151)),
  (.window 0 [1, 2, 240, 240],(12/151)),
  (.window 0 [0, 208, 208, 208, 208],(3/151)),
  (.window 0 [13, 13, 98],(6/151)),
  (.window 0 [100, 100, 100, 178],(4/151)),
  (.window 0 [0, 86, 196, 196],(23/151)),
  (.window 0 [0, 98, 190, 190],(17/151)),
  (.window 1 [0, 0, 111],(12/151)),
  (.window 0 [98, 98, 98, 184],(19/151)),
  (.window 0 [0, 0, 144],(24/151)),
  (.unit 0 1,(36/151)),
  (.unit 1 2,(24/151)),
  (.unit 2 13,(12/151)),
  (.unit 255 256,(12/151)),
  (.mono 86 95,(23/151)),
  (.mono 96 98,(23/151)),
  (.mono 98 99,(12/151)),
  (.mono 178 184,(4/151)),
  (.mono 190 196,(34/151)),
  (.mono 240 241,(1/151)),
  (.mono 241 242,(24/151)),
  (.early 198 208,(12/151))]

theorem cover_0_84_98_99_144_146 : Covered false ⟨84,98,99,144,146⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_144_146) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_198_199_288_290 : List (Row×ℚ) := [
  (.window 0 [0, 408, 418, 418, 418],(1/13)),
  (.window 0 [24, 24, 198],(4/13)),
  (.window 1 [0, 0, 222],(1/26)),
  (.window 1 [222, 222, 222, 222],(15/104)),
  (.window 0 [0, 0, 279],(1/13)),
  (.window 0 [0, 0, 477, 477],(1/26)),
  (.unit 0 24,(8/13)),
  (.mono 279 288,(1/13)),
  (.unit 396 398,(4/13)),
  (.early 398 408,(4/13)),
  (.early 408 418,(3/13))]

theorem cover_0_168_198_199_288_290 : Covered false ⟨168,198,199,288,290⟩ :=
  covers_of_list (D:=510) (xs:=data_cover_0_168_198_199_288_290) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_199_200_288_290 : List (Row×ℚ) := [
  (.window 0 [0, 0, 464, 489],(1/26)),
  (.window 0 [0, 407, 418, 418, 418],(1/13)),
  (.window 0 [23, 23, 199],(4/13)),
  (.window 1 [0, 0, 221],(1/26)),
  (.window 1 [221, 221, 221, 221],(15/104)),
  (.window 0 [0, 0, 273],(1/26)),
  (.window 0 [0, 0, 286],(1/26)),
  (.unit 0 23,(8/13)),
  (.mono 221 222,(8/13)),
  (.mono 273 286,(1/26)),
  (.mono 464 472,(1/26)),
  (.mono 286 288,(1/13)),
  (.unit 398 400,(4/13)),
  (.unit 485 489,(1/26)),
  (.early 400 407,(4/13)),
  (.early 407 418,(3/13))]

theorem cover_0_168_199_200_288_290 : Covered false ⟨168,199,200,288,290⟩ :=
  covers_of_list (D:=509) (xs:=data_cover_0_168_199_200_288_290) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_198_199_290_292 : List (Row×ℚ) := [
  (.window 0 [0, 0, 462, 492],(6/79)),
  (.window 0 [24, 24, 198],(3/79)),
  (.window 1 [0, 0, 220],(6/79)),
  (.window 0 [0, 0, 294],(6/79)),
  (.window 0 [0, 198, 360, 396],(25/79)),
  (.window 0 [162, 198, 198, 396],(11/79)),
  (.window 0 [0, 0, 263],(6/79)),
  (.unit 0 24,(6/79)),
  (.unit 290 294,(6/79)),
  (.unit 461 462,(6/79)),
  (.mono 162 198,(11/79)),
  (.mono 220 222,(6/79)),
  (.mono 263 290,(6/79)),
  (.mono 360 396,(14/79))]

theorem cover_0_168_198_199_290_292 : Covered false ⟨168,198,199,290,292⟩ :=
  covers_of_list (D:=510) (xs:=data_cover_0_168_198_199_290_292) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
