import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_168_201_202_276_278 : List (Row×ℚ) := [
  (.window 0 [10, 30, 203],(1/20)),
  (.window 0 [4, 28, 211],(1/20)),
  (.window 0 [198, 203, 398, 430, 430],(23/140)),
  (.window 1 [0, 0, 231],(1/10)),
  (.window 0 [200, 200, 200, 351],(2/35)),
  (.window 0 [202, 205, 399, 430, 430],(1/20)),
  (.window 0 [0, 0, 272],(1/5)),
  (.window 0 [2, 2, 473, 474],(1/10)),
  (.unit 0 2,(2/5)),
  (.unit 2 4,(1/5)),
  (.unit 4 10,(3/20)),
  (.unit 10 28,(1/10)),
  (.unit 473 474,(1/10)),
  (.unit 28 30,(1/20)),
  (.unit 229 231,(1/20)),
  (.mono 198 200,(23/140)),
  (.mono 200 201,(47/140)),
  (.unit 201 202,(9/140)),
  (.unit 401 403,(9/140)),
  (.unit 202 203,(1/70)),
  (.mono 272 276,(1/5)),
  (.mono 351 398,(2/35)),
  (.mono 398 399,(31/140)),
  (.mono 399 401,(3/28)),
  (.unit 403 404,(4/35)),
  (.early 404 406,(23/70)),
  (.early 406 412,(53/140)),
  (.early 412 430,(3/7))]

theorem cover_0_168_201_202_276_278 : Covered false ⟨168,201,202,276,278⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_276_278) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_278_280 : List (Row×ℚ) := [
  (.window 0 [176, 200, 428, 428, 428],(1/30)),
  (.window 0 [12, 30, 202],(1/20)),
  (.window 0 [0, 0, 280],(1/5)),
  (.window 1 [0, 0, 230],(1/10)),
  (.window 0 [0, 0, 472, 480],(1/10)),
  (.window 0 [202, 202, 400, 428, 428],(19/105)),
  (.window 0 [3, 29, 212],(1/20)),
  (.window 0 [179, 197, 200, 376],(1/84)),
  (.window 0 [199, 199, 199, 355],(19/420)),
  (.unit 0 3,(1/5)),
  (.unit 278 280,(1/5)),
  (.unit 3 12,(3/20)),
  (.unit 12 29,(1/10)),
  (.unit 29 30,(1/20)),
  (.unit 229 230,(1/20)),
  (.mono 176 179,(1/30)),
  (.mono 179 197,(19/420)),
  (.mono 355 376,(19/420)),
  (.mono 197 199,(2/35)),
  (.mono 199 200,(27/140)),
  (.unit 200 202,(38/105)),
  (.mono 202 203,(1/20)),
  (.mono 376 379,(1/42)),
  (.mono 379 397,(1/84)),
  (.unit 399 400,(19/140)),
  (.mono 472 480,(1/10)),
  (.early 402 412,(173/420)),
  (.early 412 428,(97/210))]

theorem cover_0_168_200_201_278_280 : Covered false ⟨168,200,201,278,280⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_278_280) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_278_280 : List (Row×ℚ) := [
  (.window 0 [10, 30, 203],(1/20)),
  (.window 0 [201, 201, 201, 348],(2/35)),
  (.window 0 [4, 27, 212],(1/20)),
  (.window 0 [201, 201, 401, 428, 428],(3/14)),
  (.window 1 [0, 0, 229],(1/10)),
  (.window 0 [0, 0, 275],(1/5)),
  (.window 0 [0, 0, 475, 476],(1/10)),
  (.unit 0 4,(1/5)),
  (.unit 4 10,(3/20)),
  (.unit 10 27,(1/10)),
  (.unit 27 30,(1/20)),
  (.unit 211 212,(1/20)),
  (.unit 228 229,(1/20)),
  (.mono 203 205,(1/20)),
  (.mono 229 231,(1/20)),
  (.mono 275 278,(1/5)),
  (.mono 348 401,(2/35)),
  (.mono 401 402,(19/70)),
  (.unit 402 404,(23/70)),
  (.mono 475 476,(1/10)),
  (.early 404 413,(53/140)),
  (.early 413 428,(3/7))]

theorem cover_0_168_201_202_278_280 : Covered false ⟨168,201,202,278,280⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_278_280) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_276_278 : List (Row×ℚ) := [
  (.transport 1 198 199,(1/14)),
  (.transport 1 199 200,(1/14)),
  (.window 1 [0, 0, 230],(1/14)),
  (.window 0 [198, 204, 396, 430, 430],(3/14)),
  (.window 1 [230, 230, 230, 230],(1/28)),
  (.window 0 [0, 2, 276],(1/7)),
  (.window 0 [0, 0, 472, 478],(1/14)),
  (.window 0 [9, 28, 205],(3/28)),
  (.window 0 [3, 28, 211],(3/28)),
  (.unit 0 2,(4/7)),
  (.unit 2 3,(3/7)),
  (.unit 3 9,(9/28)),
  (.unit 9 28,(3/14)),
  (.mono 198 200,(1/7)),
  (.mono 200 202,(3/14)),
  (.mono 396 400,(3/14)),
  (.unit 202 204,(1/14)),
  (.mono 472 475,(1/14)),
  (.mono 477 478,(1/14)),
  (.early 406 407,(3/14)),
  (.early 407 413,(9/28)),
  (.early 413 430,(3/7))]

theorem cover_0_168_202_203_276_278 : Covered false ⟨168,202,203,276,278⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_276_278) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_276_278 : List (Row×ℚ) := [
  (.window 1 [0, 0, 229],(1/34)),
  (.window 0 [0, 391, 406, 430, 430],(1/17)),
  (.window 0 [0, 0, 276],(1/17)),
  (.window 0 [0, 0, 470, 479],(1/34)),
  (.window 0 [202, 202, 393, 430, 430],(3/34)),
  (.window 0 [7, 26, 208],(3/17)),
  (.window 0 [203, 203, 391, 430, 430],(1/34)),
  (.window 0 [5, 26, 210],(3/17)),
  (.window 1 [229, 229, 229, 229],(11/136)),
  (.unit 0 5,(12/17)),
  (.unit 5 7,(9/17)),
  (.unit 7 26,(6/17)),
  (.mono 202 203,(3/17)),
  (.mono 393 405,(3/17)),
  (.mono 391 393,(3/34)),
  (.mono 470 479,(1/34)),
  (.early 411 413,(3/17)),
  (.early 413 430,(6/17))]

theorem cover_0_168_203_204_276_278 : Covered false ⟨168,203,204,276,278⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_276_278) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_278_280 : List (Row×ℚ) := [
  (.window 1 [0, 0, 228],(9/50)),
  (.window 0 [0, 398, 404, 428, 428],(1/25)),
  (.window 1 [40, 278, 278, 278],(3/25)),
  (.window 0 [0, 204, 318, 428],(3/50)),
  (.window 0 [2, 202, 318, 428],(3/50)),
  (.window 0 [196, 202, 404, 428, 428],(1/50)),
  (.window 0 [9, 26, 207],(9/100)),
  (.window 0 [5, 26, 211],(9/100)),
  (.unit 0 2,(27/50)),
  (.unit 2 5,(12/25)),
  (.unit 5 9,(39/100)),
  (.unit 9 26,(3/10)),
  (.unit 26 40,(3/25)),
  (.mono 196 202,(1/50)),
  (.mono 398 404,(1/50)),
  (.early 406 409,(3/50)),
  (.early 409 413,(3/20)),
  (.early 413 428,(6/25))]

theorem cover_0_168_202_203_278_280 : Covered false ⟨168,202,203,278,280⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_278_280) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_278_280 : List (Row×ℚ) := [
  (.window 0 [17, 21, 203],(25/297)),
  (.window 1 [0, 0, 226],(29/297)),
  (.window 1 [226, 227, 227, 227],(7/99)),
  (.window 1 [40, 278, 278, 278],(19/297)),
  (.window 0 [0, 395, 406, 428, 428],(2/27)),
  (.window 0 [0, 0, 276],(1/297)),
  (.window 0 [10, 24, 207],(7/66)),
  (.window 0 [0, 0, 470, 479],(1/594)),
  (.window 0 [3, 25, 213],(7/66)),
  (.window 0 [0, 203, 318, 428],(19/297)),
  (.unit 0 3,(65/99)),
  (.unit 3 10,(109/198)),
  (.unit 10 17,(4/9)),
  (.unit 17 21,(107/297)),
  (.unit 21 24,(82/297)),
  (.unit 24 25,(101/594)),
  (.unit 25 40,(19/297)),
  (.unit 206 207,(7/66)),
  (.unit 220 224,(25/297)),
  (.unit 224 226,(50/297)),
  (.unit 504 505,(50/297)),
  (.mono 227 228,(7/66)),
  (.mono 276 278,(1/297)),
  (.mono 395 406,(2/27)),
  (.mono 470 479,(1/594)),
  (.early 410 416,(7/66)),
  (.early 416 428,(7/33))]

theorem cover_0_168_203_204_278_280 : Covered false ⟨168,203,204,278,280⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_278_280) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_140_141 : List (Row×ℚ) := [
  (.window 0 [0, 193, 213, 213, 213],(11/111)),
  (.window 1 [0, 0, 89],(25/222)),
  (.window 0 [0, 0, 140],(25/111)),
  (.window 0 [92, 98, 100, 188],(49/222)),
  (.window 0 [0, 3, 238, 238],(25/222)),
  (.window 0 [182, 213, 229, 229, 229, 229, 229],(5/222)),
  (.unit 0 3,(25/222)),
  (.mono 89 92,(25/222)),
  (.mono 100 101,(25/222)),
  (.mono 92 98,(1/3)),
  (.unit 98 100,(4/37)),
  (.mono 182 188,(5/222)),
  (.mono 190 193,(5/222)),
  (.mono 188 190,(9/37)),
  (.mono 193 196,(9/74)),
  (.unit 196 198,(11/111)),
  (.early 198 213,(71/222))]

theorem cover_0_84_98_99_140_141 : Covered false ⟨84,98,99,140,141⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_140_141) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_99_100_140_141 : List (Row×ℚ) := [
  (.window 0 [0, 192, 213, 213, 213],(3/88)),
  (.window 0 [0, 0, 140],(19/132)),
  (.window 0 [0, 0, 238, 239],(19/264)),
  (.window 1 [0, 0, 115],(19/264)),
  (.window 0 [6, 16, 101],(19/528)),
  (.window 0 [2, 99, 198, 198],(1/33)),
  (.window 0 [2, 16, 105],(19/528)),
  (.window 0 [99, 99, 99, 180],(41/264)),
  (.window 0 [0, 81, 198, 198],(49/264)),
  (.window 0 [0, 101, 180, 198],(1/33)),
  (.unit 0 2,(23/132)),
  (.unit 2 6,(19/176)),
  (.unit 6 16,(19/264)),
  (.mono 81 99,(49/264)),
  (.mono 192 198,(3/88)),
  (.mono 238 239,(19/264)),
  (.early 200 204,(35/528)),
  (.early 204 213,(9/88))]

theorem cover_0_84_99_100_140_141 : Covered false ⟨84,99,100,140,141⟩ :=
  covers_of_list (D:=255) (xs:=data_cover_0_84_99_100_140_141) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_141_143 : List (Row×ℚ) := [
  (.transport 1 95 96,(4/43)),
  (.transport 1 96 97,(4/43)),
  (.window 0 [1, 211, 211, 211, 211],(2/43)),
  (.window 0 [0, 99, 189, 190],(8/43)),
  (.window 0 [0, 0, 143],(22/129)),
  (.window 0 [0, 0, 237, 241],(11/86)),
  (.window 0 [86, 98, 98, 196],(4/43)),
  (.window 1 [0, 1, 98],(11/129)),
  (.window 0 [98, 98, 98, 184],(4/43)),
  (.unit 0 1,(17/129)),
  (.mono 86 95,(4/43)),
  (.mono 97 98,(4/43)),
  (.unit 98 99,(6/43)),
  (.unit 141 142,(11/129)),
  (.unit 142 143,(22/129)),
  (.mono 189 190,(8/43)),
  (.mono 190 196,(16/43)),
  (.unit 197 198,(8/43)),
  (.mono 237 239,(3/86)),
  (.mono 239 241,(11/258)),
  (.early 198 211,(8/43))]

theorem cover_0_84_98_99_141_143 : Covered false ⟨84,98,99,141,143⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_141_143) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
