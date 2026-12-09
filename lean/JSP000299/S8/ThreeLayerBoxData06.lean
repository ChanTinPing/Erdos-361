import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_168_199_200_290_292 : List (Row×ℚ) := [
  (.window 0 [0, 413, 416, 416, 416],(1/13)),
  (.window 1 [0, 0, 219],(1/26)),
  (.window 1 [219, 219, 219, 219],(15/104)),
  (.window 0 [0, 0, 277],(1/13)),
  (.window 0 [0, 1, 476, 476],(1/26)),
  (.window 0 [20, 20, 205],(4/13)),
  (.unit 0 1,(17/26)),
  (.unit 1 20,(8/13)),
  (.unit 199 200,(7/26)),
  (.unit 200 205,(4/13)),
  (.mono 277 290,(1/13)),
  (.early 404 413,(4/13)),
  (.early 413 416,(3/13))]

theorem cover_0_168_199_200_290_292 : Covered false ⟨168,199,200,290,292⟩ :=
  covers_of_list (D:=509) (xs:=data_cover_0_168_199_200_290_292) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_286_288 : List (Row×ℚ) := [
  (.window 0 [0, 400, 420, 420, 420],(2/27)),
  (.window 0 [22, 22, 200],(8/27)),
  (.window 0 [0, 0, 299],(1/9)),
  (.window 1 [0, 0, 222],(1/18)),
  (.window 1 [222, 222, 222, 222],(29/216)),
  (.unit 0 22,(16/27)),
  (.unit 286 299,(1/9)),
  (.unit 499 508,(1/9)),
  (.unit 400 402,(2/9)),
  (.early 402 420,(2/9))]

theorem cover_0_168_200_201_286_288 : Covered false ⟨168,200,201,286,288⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_286_288) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_286_288 : List (Row×ℚ) := [
  (.window 0 [0, 40, 203],(1/11)),
  (.window 0 [0, 2, 241],(1/11)),
  (.window 0 [0, 399, 420, 420, 420],(1/11)),
  (.window 0 [20, 22, 201],(3/11)),
  (.window 0 [423, 442, 442, 442, 442, 442, 442],(1/77)),
  (.window 1 [221, 221, 221, 221],(3/22)),
  (.unit 0 2,(8/11)),
  (.unit 2 20,(7/11)),
  (.unit 20 22,(4/11)),
  (.unit 22 40,(1/11)),
  (.mono 221 223,(3/11)),
  (.mono 399 402,(1/11)),
  (.unit 402 404,(2/11)),
  (.mono 423 442,(1/77)),
  (.early 404 420,(3/11))]

theorem cover_0_168_201_202_286_288 : Covered false ⟨168,201,202,286,288⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_286_288) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_101_102_143_144 : List (Row×ℚ) := [
  (.window 0 [0, 199, 210, 210, 210],(1/13)),
  (.window 0 [9, 9, 103],(4/13)),
  (.window 0 [0, 4, 143],(1/13)),
  (.window 0 [0, 1, 230, 244],(1/26)),
  (.window 1 [1, 2, 110],(1/26)),
  (.window 1 [110, 110, 110, 110],(15/104)),
  (.unit 0 1,(21/26)),
  (.unit 1 2,(19/26)),
  (.unit 2 4,(9/13)),
  (.unit 4 9,(8/13)),
  (.unit 101 102,(5/26)),
  (.unit 102 103,(3/13)),
  (.mono 103 105,(1/13)),
  (.mono 143 144,(1/13)),
  (.mono 199 204,(1/13)),
  (.mono 144 145,(1/26)),
  (.mono 230 244,(1/26)),
  (.early 204 210,(3/13))]

theorem cover_0_84_101_102_143_144 : Covered false ⟨84,101,102,143,144⟩ :=
  covers_of_list (D:=253) (xs:=data_cover_0_84_101_102_143_144) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_100_101_144_146 : List (Row×ℚ) := [
  (.window 0 [1, 208, 208, 208, 208],(1/13)),
  (.window 1 [110, 110, 110, 110],(15/104)),
  (.window 0 [0, 0, 139],(1/13)),
  (.window 0 [0, 0, 237, 239],(1/26)),
  (.window 1 [0, 0, 110],(1/26)),
  (.window 0 [10, 10, 102],(4/13)),
  (.unit 0 1,(9/13)),
  (.unit 1 10,(8/13)),
  (.unit 100 101,(3/13)),
  (.unit 101 102,(4/13)),
  (.mono 139 144,(1/13)),
  (.mono 237 239,(1/26)),
  (.early 202 208,(4/13))]

theorem cover_0_84_100_101_144_146 : Covered false ⟨84,100,101,144,146⟩ :=
  covers_of_list (D:=254) (xs:=data_cover_0_84_100_101_144_146) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_101_102_144_146 : List (Row×ℚ) := [
  (.window 0 [1, 208, 208, 208, 208],(2/27)),
  (.window 1 [0, 0, 109],(1/18)),
  (.window 1 [109, 109, 109, 109],(29/216)),
  (.window 0 [0, 0, 143],(1/9)),
  (.window 0 [8, 8, 105],(8/27)),
  (.unit 0 1,(2/3)),
  (.unit 1 8,(16/27)),
  (.unit 101 102,(2/9)),
  (.unit 102 105,(8/27)),
  (.mono 143 144,(1/9)),
  (.unit 244 253,(1/9)),
  (.early 206 208,(8/27))]

theorem cover_0_84_101_102_144_146 : Covered false ⟨84,101,102,144,146⟩ :=
  covers_of_list (D:=253) (xs:=data_cover_0_84_101_102_144_146) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_146_147 : List (Row×ℚ) := [
  (.window 0 [13, 13, 98],(3/79)),
  (.window 0 [0, 99, 183, 196],(25/79)),
  (.window 1 [0, 0, 110],(6/79)),
  (.window 0 [1, 1, 146],(12/79)),
  (.window 0 [0, 0, 234, 244],(6/79)),
  (.window 0 [85, 98, 98, 197],(11/79)),
  (.unit 0 1,(30/79)),
  (.unit 1 13,(6/79)),
  (.mono 85 98,(11/79)),
  (.unit 98 99,(1/79)),
  (.mono 110 111,(6/79)),
  (.mono 234 244,(6/79)),
  (.mono 183 197,(14/79))]

theorem cover_0_84_98_99_146_147 : Covered false ⟨84,98,99,146,147⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_146_147) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_198_199_292_294 : List (Row×ℚ) := [
  (.window 1 [0, 0, 218],(1/29)),
  (.window 1 [218, 218, 218, 218],(10/87)),
  (.window 0 [10, 34, 202],(3/58)),
  (.window 0 [200, 200, 200, 354],(1/58)),
  (.window 0 [0, 0, 294],(2/29)),
  (.window 0 [6, 414, 414, 414, 414],(13/174)),
  (.window 0 [20, 20, 206],(43/174)),
  (.window 0 [6, 8, 232],(3/58)),
  (.window 0 [190, 198, 414, 430, 430],(1/58)),
  (.window 0 [8, 396, 414, 414, 430],(1/58)),
  (.unit 0 6,(23/29)),
  (.unit 6 8,(2/3)),
  (.unit 8 10,(52/87)),
  (.unit 10 20,(95/174)),
  (.unit 20 34,(3/58)),
  (.unit 200 202,(3/58)),
  (.mono 190 198,(1/58)),
  (.mono 354 388,(1/58)),
  (.unit 198 200,(3/29)),
  (.unit 204 206,(11/87)),
  (.mono 206 208,(3/58)),
  (.unit 292 294,(2/29)),
  (.unit 492 510,(2/29)),
  (.early 398 400,(3/58)),
  (.early 400 404,(3/29)),
  (.early 404 414,(61/174))]

theorem cover_0_168_198_199_292_294 : Covered false ⟨168,198,199,292,294⟩ :=
  covers_of_list (D:=510) (xs:=data_cover_0_168_198_199_292_294) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_199_200_292_294 : List (Row×ℚ) := [
  (.window 1 [0, 0, 217],(1/90)),
  (.window 0 [22, 24, 199],(2/45)),
  (.window 0 [10, 12, 223],(4/45)),
  (.window 1 [217, 217, 217, 217],(149/1080)),
  (.window 0 [0, 0, 296],(1/45)),
  (.window 0 [18, 18, 209],(38/135)),
  (.window 0 [5, 414, 414, 414, 414],(14/135)),
  (.unit 0 5,(14/15)),
  (.unit 5 10,(112/135)),
  (.unit 10 12,(20/27)),
  (.unit 12 18,(88/135)),
  (.unit 18 22,(4/45)),
  (.unit 22 24,(2/45)),
  (.unit 221 223,(2/45)),
  (.unit 398 400,(2/45)),
  (.unit 204 209,(14/135)),
  (.mono 209 211,(4/45)),
  (.mono 414 422,(4/45)),
  (.unit 292 296,(1/45)),
  (.unit 495 509,(1/45)),
  (.early 400 408,(2/45)),
  (.early 408 414,(44/135))]

theorem cover_0_168_199_200_292_294 : Covered false ⟨168,199,200,292,294⟩ :=
  covers_of_list (D:=509) (xs:=data_cover_0_168_199_200_292_294) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_147_149 : List (Row×ℚ) := [
  (.window 1 [0, 0, 109],(81/986)),
  (.window 0 [13, 13, 98],(23/986)),
  (.window 0 [0, 86, 196, 196],(229/986)),
  (.window 0 [10, 100, 184, 184],(14/493)),
  (.window 0 [98, 98, 98, 184],(5/34)),
  (.window 0 [0, 0, 138],(81/986)),
  (.window 0 [0, 0, 146],(81/986)),
  (.window 0 [2, 98, 184, 194],(14/493)),
  (.window 0 [0, 0, 234, 244],(81/986)),
  (.window 0 [11, 205, 205, 205, 206],(7/986)),
  (.unit 0 2,(109/986)),
  (.unit 2 10,(81/986)),
  (.unit 10 11,(53/986)),
  (.unit 11 13,(23/493)),
  (.mono 86 98,(229/986)),
  (.unit 108 109,(14/493)),
  (.mono 109 111,(23/493)),
  (.mono 138 146,(81/986)),
  (.mono 234 236,(81/986)),
  (.mono 146 147,(81/493)),
  (.mono 194 196,(14/493)),
  (.unit 205 206,(7/986)),
  (.early 198 205,(14/493))]

theorem cover_0_84_98_99_147_149 : Covered false ⟨84,98,99,147,149⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_147_149) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
