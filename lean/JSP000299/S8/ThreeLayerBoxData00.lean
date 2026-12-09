import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_84_98_99_134_135 : List (Row×ℚ) := [
  (.window 0 [100, 100, 100, 178],(2/51)),
  (.window 0 [0, 0, 137],(1/17)),
  (.window 1 [0, 0, 101],(2/17)),
  (.window 0 [3, 3, 235, 237],(3/34)),
  (.window 0 [97, 101, 196, 219, 219],(1/17)),
  (.window 0 [98, 98, 98, 184],(7/51)),
  (.window 0 [0, 0, 124],(3/17)),
  (.window 0 [2, 196, 196, 219, 219],(2/17)),
  (.unit 0 2,(5/17)),
  (.unit 2 3,(3/17)),
  (.mono 97 98,(1/17)),
  (.mono 124 134,(3/17)),
  (.mono 184 195,(3/17)),
  (.mono 219 222,(3/17)),
  (.unit 134 137,(1/17)),
  (.mono 178 184,(2/51)),
  (.mono 195 196,(2/17)),
  (.unit 235 237,(3/34)),
  (.early 198 199,(2/17)),
  (.early 199 219,(3/17))]

theorem cover_0_84_98_99_134_135 : Covered false ⟨84,98,99,134,135⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_134_135) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_99_100_134_135 : List (Row×ℚ) := [
  (.window 0 [101, 101, 101, 174],(2/21)),
  (.window 0 [100, 100, 198, 219, 219],(1/21)),
  (.window 0 [96, 99, 198, 219, 219],(5/42)),
  (.window 0 [99, 99, 195, 219, 219],(1/42)),
  (.window 1 [0, 0, 106],(1/36)),
  (.window 0 [2, 2, 233, 240],(1/12)),
  (.window 0 [3, 8, 233, 233],(1/18)),
  (.window 1 [0, 0, 107],(1/18)),
  (.window 0 [0, 0, 135],(1/36)),
  (.window 1 [0, 1, 100],(1/36)),
  (.window 0 [2, 7, 234, 234],(1/36)),
  (.window 0 [0, 0, 134],(7/36)),
  (.unit 0 1,(13/36)),
  (.unit 1 2,(1/3)),
  (.unit 2 3,(5/36)),
  (.unit 3 7,(1/12)),
  (.unit 7 8,(1/18)),
  (.mono 96 99,(5/42)),
  (.unit 99 100,(10/63)),
  (.unit 100 101,(1/28)),
  (.mono 101 102,(1/18)),
  (.mono 240 241,(1/18)),
  (.mono 174 195,(2/21)),
  (.unit 199 200,(2/21)),
  (.early 200 219,(8/21))]

theorem cover_0_84_99_100_134_135 : Covered false ⟨84,99,100,134,135⟩ :=
  covers_of_list (D:=255) (xs:=data_cover_0_84_99_100_134_135) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_98_99_135_137 : List (Row×ℚ) := [
  (.window 0 [0, 0, 131],(7/54)),
  (.window 1 [0, 0, 94],(1/54)),
  (.window 0 [94, 99, 99, 196],(2/27)),
  (.window 0 [98, 98, 98, 184],(4/27)),
  (.window 0 [0, 0, 135],(5/54)),
  (.window 0 [4, 4, 233, 237],(5/54)),
  (.window 0 [0, 190, 196, 217, 229],(4/27)),
  (.window 1 [0, 0, 102],(5/54)),
  (.unit 0 4,(5/27)),
  (.mono 94 98,(5/54)),
  (.mono 99 102,(5/54)),
  (.unit 98 99,(1/18)),
  (.mono 131 135,(7/54)),
  (.mono 184 190,(4/27)),
  (.mono 190 192,(8/27)),
  (.mono 192 196,(2/9)),
  (.unit 197 198,(4/27)),
  (.early 198 217,(4/27))]

theorem cover_0_84_98_99_135_137 : Covered false ⟨84,98,99,135,137⟩ :=
  covers_of_list (D:=256) (xs:=data_cover_0_84_98_99_135_137) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_84_99_100_135_137 : List (Row×ℚ) := [
  (.window 0 [95, 101, 101, 180],(4/73)),
  (.window 0 [0, 0, 135],(15/73)),
  (.window 0 [0, 99, 184, 194],(11/146)),
  (.window 0 [99, 100, 198, 217, 217],(7/146)),
  (.window 0 [81, 99, 99, 198],(4/73)),
  (.window 0 [4, 5, 234, 234],(15/292)),
  (.window 0 [98, 101, 198, 217, 217],(7/73)),
  (.window 1 [0, 0, 104],(15/146)),
  (.window 0 [2, 2, 234, 239],(15/146)),
  (.unit 0 2,(45/146)),
  (.unit 2 4,(15/146)),
  (.unit 4 5,(15/292)),
  (.unit 103 104,(15/292)),
  (.mono 81 95,(4/73)),
  (.mono 95 98,(8/73)),
  (.mono 98 99,(15/73)),
  (.unit 99 100,(7/146)),
  (.mono 184 194,(11/146)),
  (.mono 194 197,(7/73)),
  (.unit 198 199,(5/146)),
  (.unit 199 200,(6/73)),
  (.early 200 217,(21/73))]

theorem cover_0_84_99_100_135_137 : Covered false ⟨84,99,100,135,137⟩ :=
  covers_of_list (D:=255) (xs:=data_cover_0_84_99_100_135_137) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_268_270 : List (Row×ℚ) := [
  (.window 0 [178, 438, 438, 438, 438, 438],(19/350)),
  (.window 0 [202, 202, 202, 378],(23/350)),
  (.window 1 [0, 0, 240],(1/5)),
  (.window 0 [0, 0, 268],(1/5)),
  (.window 0 [8, 8, 468, 468],(1/10)),
  (.window 0 [198, 200, 208, 346],(13/175)),
  (.window 0 [205, 208, 400, 438, 438],(11/175)),
  (.unit 0 8,(1/5)),
  (.mono 178 198,(19/350)),
  (.mono 198 200,(9/70)),
  (.unit 200 202,(69/350)),
  (.mono 205 208,(11/175)),
  (.mono 240 268,(1/5)),
  (.mono 346 378,(13/175)),
  (.mono 378 398,(3/35)),
  (.mono 398 400,(2/175)),
  (.early 402 405,(69/350)),
  (.early 405 408,(13/50)),
  (.early 408 438,(139/350))]

theorem cover_0_168_200_201_268_270 : Covered false ⟨168,200,201,268,270⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_268_270) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_268_270 : List (Row×ℚ) := [
  (.window 0 [2, 2, 268],(9/98)),
  (.window 0 [188, 203, 203, 378],(9/98)),
  (.window 0 [203, 203, 377, 438, 438],(9/98)),
  (.window 0 [0, 0, 270],(6/49)),
  (.window 0 [193, 197, 393, 438, 438],(9/98)),
  (.window 0 [2, 11, 469, 469],(3/98)),
  (.window 1 [0, 0, 208],(2/49)),
  (.window 0 [2, 2, 471, 476],(2/49)),
  (.window 0 [2, 7, 471, 471],(2/49)),
  (.window 1 [0, 0, 212],(3/98)),
  (.window 0 [0, 2, 469, 480],(3/98)),
  (.window 1 [0, 0, 239],(1/14)),
  (.unit 0 2,(43/98)),
  (.unit 2 7,(1/14)),
  (.unit 7 11,(3/98)),
  (.mono 188 193,(9/98)),
  (.mono 377 378,(9/98)),
  (.mono 389 393,(9/98)),
  (.mono 394 398,(9/98)),
  (.mono 193 197,(9/49)),
  (.mono 378 389,(9/49)),
  (.mono 393 394,(9/49)),
  (.mono 197 201,(27/98)),
  (.mono 239 268,(1/14)),
  (.unit 268 270,(6/49)),
  (.early 404 438,(18/49))]

theorem cover_0_168_201_202_268_270 : Covered false ⟨168,201,202,268,270⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_268_270) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_268_269 : List (Row×ℚ) := [
  (.window 1 [0, 0, 238],(1/5)),
  (.window 0 [142, 202, 202, 404],(3/70)),
  (.window 0 [202, 203, 404, 439, 439],(3/70)),
  (.window 0 [205, 206, 404, 404, 439],(1/10)),
  (.window 0 [0, 0, 269],(1/5)),
  (.window 0 [4, 4, 471, 471],(1/10)),
  (.window 0 [202, 202, 202, 344],(3/70)),
  (.window 0 [202, 202, 376, 439, 439],(1/35)),
  (.unit 0 4,(1/5)),
  (.unit 268 269,(1/5)),
  (.mono 142 202,(3/70)),
  (.unit 202 203,(3/70)),
  (.unit 405 406,(3/70)),
  (.mono 205 206,(1/10)),
  (.mono 238 268,(1/5)),
  (.mono 376 404,(1/35)),
  (.early 406 407,(3/70)),
  (.early 407 408,(1/7)),
  (.early 408 439,(17/70))]

theorem cover_0_168_202_203_268_269 : Covered false ⟨168,202,203,268,269⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_268_269) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_269_270 : List (Row×ℚ) := [
  (.window 1 [0, 0, 237],(1/5)),
  (.window 0 [0, 0, 269],(1/5)),
  (.window 0 [201, 201, 201, 347],(11/210)),
  (.window 0 [4, 4, 471, 471],(1/10)),
  (.window 0 [206, 206, 404, 404, 438],(1/10)),
  (.window 0 [202, 202, 202, 344],(1/30)),
  (.window 0 [202, 202, 378, 438, 438],(1/14)),
  (.unit 0 4,(1/5)),
  (.mono 201 202,(11/70)),
  (.mono 378 403,(11/70)),
  (.mono 237 269,(1/5)),
  (.mono 344 347,(1/30)),
  (.mono 347 378,(3/35)),
  (.unit 404 406,(3/70)),
  (.early 406 408,(3/70)),
  (.early 408 438,(17/70))]

theorem cover_0_168_202_203_269_270 : Covered false ⟨168,202,203,269,270⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_269_270) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_268_269 : List (Row×ℚ) := [
  (.window 1 [0, 0, 237],(1/12)),
  (.window 1 [237, 237, 237, 237],(1/48)),
  (.window 0 [136, 203, 203, 407],(1/84)),
  (.window 0 [0, 0, 268],(1/6)),
  (.window 0 [203, 203, 204, 339],(1/84)),
  (.window 0 [203, 203, 406, 406, 439],(4/21)),
  (.window 0 [3, 4, 471, 471],(1/12)),
  (.window 0 [1, 34, 206],(5/84)),
  (.window 0 [205, 205, 402, 406, 439],(1/42)),
  (.window 0 [0, 34, 207],(3/28)),
  (.unit 0 1,(11/28)),
  (.unit 1 3,(1/3)),
  (.unit 3 4,(1/4)),
  (.unit 4 34,(1/6)),
  (.mono 136 203,(1/84)),
  (.unit 204 205,(1/21)),
  (.unit 206 207,(1/42)),
  (.mono 402 406,(1/42)),
  (.early 408 409,(1/21)),
  (.early 409 410,(3/28)),
  (.early 410 439,(3/14))]

theorem cover_0_168_203_204_268_269 : Covered false ⟨168,203,204,268,269⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_268_269) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_269_270 : List (Row×ℚ) := [
  (.window 1 [0, 0, 236],(11/112)),
  (.window 1 [236, 236, 236, 236],(1/448)),
  (.window 0 [203, 204, 406, 406, 438],(9/112)),
  (.window 0 [3, 33, 205],(1/112)),
  (.window 0 [203, 203, 203, 340],(3/56)),
  (.window 0 [203, 206, 405, 405, 438],(1/112)),
  (.window 0 [0, 33, 208],(1/56)),
  (.window 0 [203, 203, 406, 407, 438],(3/56)),
  (.window 0 [2, 32, 207],(9/112)),
  (.window 0 [0, 0, 269],(11/56)),
  (.window 0 [202, 205, 406, 406, 438],(1/14)),
  (.window 0 [0, 5, 472, 472],(1/56)),
  (.window 0 [1, 4, 472, 472],(9/112)),
  (.unit 0 1,(3/8)),
  (.unit 1 2,(33/112)),
  (.unit 2 3,(3/14)),
  (.unit 3 4,(23/112)),
  (.unit 4 5,(1/8)),
  (.unit 5 32,(3/28)),
  (.unit 32 33,(3/112)),
  (.unit 407 408,(3/112)),
  (.mono 202 203,(1/14)),
  (.unit 235 236,(9/112)),
  (.mono 340 405,(3/56)),
  (.early 408 409,(3/28)),
  (.early 409 410,(13/112)),
  (.early 410 411,(11/56)),
  (.early 411 438,(3/14))]

theorem cover_0_168_203_204_269_270 : Covered false ⟨168,203,204,269,270⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_269_270) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
