import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_0_168_200_201_270_272 : List (Row×ℚ) := [
  (.window 0 [196, 202, 202, 352],(3/35)),
  (.window 1 [0, 0, 238],(1/5)),
  (.window 0 [0, 0, 270],(1/5)),
  (.window 0 [6, 6, 470, 470],(1/10)),
  (.window 0 [199, 199, 390, 436, 436],(3/35)),
  (.window 0 [202, 202, 384, 436, 436],(3/35)),
  (.unit 0 6,(1/5)),
  (.mono 196 199,(3/35)),
  (.mono 352 384,(3/35)),
  (.mono 199 200,(9/35)),
  (.mono 390 396,(9/35)),
  (.unit 200 202,(1/7)),
  (.mono 202 206,(1/5)),
  (.mono 238 270,(1/5)),
  (.mono 384 390,(6/35)),
  (.mono 396 399,(6/35)),
  (.early 402 436,(12/35))]

theorem cover_0_168_200_201_270_272 : Covered false ⟨168,200,201,270,272⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_270_272) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_270_272 : List (Row×ℚ) := [
  (.window 1 [0, 0, 208],(2/27)),
  (.window 0 [0, 0, 269],(2/9)),
  (.window 1 [0, 0, 204],(1/27)),
  (.window 0 [1, 2, 470, 478],(2/27)),
  (.window 0 [202, 203, 203, 401],(2/21)),
  (.window 0 [201, 201, 385, 436, 436],(4/21)),
  (.window 0 [4, 7, 470, 470],(2/27)),
  (.window 0 [1, 2, 474, 474],(1/54)),
  (.unit 0 1,(1/3)),
  (.unit 1 2,(13/54)),
  (.unit 2 4,(4/27)),
  (.unit 4 7,(2/27)),
  (.unit 201 202,(4/63)),
  (.unit 202 203,(23/378)),
  (.mono 203 204,(1/27)),
  (.mono 204 205,(2/27)),
  (.mono 269 270,(2/9)),
  (.mono 385 401,(4/21)),
  (.mono 401 402,(2/7)),
  (.unit 402 403,(2/21)),
  (.unit 403 404,(4/21)),
  (.early 404 436,(8/21))]

theorem cover_0_168_201_202_270_272 : Covered false ⟨168,201,202,270,272⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_270_272) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_200_201_272_274 : List (Row×ℚ) := [
  (.transport 1 194 195,(1/36)),
  (.window 0 [0, 0, 467, 486],(1/36)),
  (.window 0 [200, 200, 201, 358],(2/21)),
  (.window 0 [0, 0, 274],(2/9)),
  (.window 1 [0, 0, 212],(1/36)),
  (.window 0 [0, 4, 474, 474],(1/9)),
  (.window 0 [202, 202, 388, 434, 434],(5/72)),
  (.window 1 [0, 0, 196],(1/12)),
  (.window 0 [2, 14, 468, 468],(1/36)),
  (.window 0 [192, 200, 400, 434, 434],(61/504)),
  (.unit 0 2,(1/6)),
  (.unit 2 4,(5/36)),
  (.unit 4 14,(1/36)),
  (.unit 484 486,(1/36)),
  (.mono 192 194,(61/504)),
  (.mono 195 196,(61/504)),
  (.mono 194 195,(47/504)),
  (.mono 196 200,(103/504)),
  (.unit 200 201,(2/21)),
  (.mono 202 204,(1/9)),
  (.mono 212 214,(1/36)),
  (.unit 272 274,(2/9)),
  (.mono 358 388,(2/21)),
  (.mono 388 392,(83/504)),
  (.mono 392 400,(11/252)),
  (.unit 400 401,(37/252)),
  (.unit 401 402,(61/252)),
  (.early 402 434,(8/21))]

theorem cover_0_168_200_201_272_274 : Covered false ⟨168,200,201,272,274⟩ :=
  covers_of_list (D:=508) (xs:=data_cover_0_168_200_201_272_274) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_201_202_272_274 : List (Row×ℚ) := [
  (.window 0 [10, 30, 203],(1/20)),
  (.window 0 [201, 201, 201, 348],(2/35)),
  (.window 1 [0, 0, 235],(1/10)),
  (.window 0 [0, 0, 272],(1/5)),
  (.window 0 [4, 28, 211],(1/20)),
  (.window 0 [1, 4, 473, 473],(1/10)),
  (.window 0 [186, 203, 402, 434, 434],(19/140)),
  (.window 0 [202, 202, 387, 434, 434],(11/140)),
  (.unit 0 1,(2/5)),
  (.unit 1 4,(3/10)),
  (.unit 4 10,(3/20)),
  (.unit 10 28,(1/10)),
  (.unit 231 235,(1/10)),
  (.unit 28 30,(1/20)),
  (.unit 229 231,(1/20)),
  (.mono 186 201,(19/140)),
  (.unit 201 202,(13/140)),
  (.unit 202 203,(1/28)),
  (.unit 402 403,(1/28)),
  (.mono 203 205,(3/20)),
  (.mono 348 387,(2/35)),
  (.unit 403 404,(27/140)),
  (.early 404 412,(53/140)),
  (.early 412 434,(3/7))]

theorem cover_0_168_201_202_272_274 : Covered false ⟨168,201,202,272,274⟩ :=
  covers_of_list (D:=507) (xs:=data_cover_0_168_201_202_272_274) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_270_272 : List (Row×ℚ) := [
  (.window 0 [204, 204, 388, 436, 436],(1/10)),
  (.window 0 [0, 0, 270],(1/5)),
  (.window 0 [196, 202, 202, 350],(2/35)),
  (.window 1 [0, 0, 236],(1/10)),
  (.window 0 [2, 4, 472, 472],(1/10)),
  (.window 0 [180, 202, 404, 436, 436],(3/35)),
  (.window 0 [202, 202, 382, 436, 436],(1/35)),
  (.window 0 [2, 34, 206],(1/10)),
  (.unit 0 2,(2/5)),
  (.unit 2 4,(1/5)),
  (.unit 4 34,(1/10)),
  (.mono 180 196,(3/35)),
  (.mono 196 202,(1/7)),
  (.mono 350 382,(2/35)),
  (.mono 388 398,(1/10)),
  (.mono 398 404,(3/70)),
  (.unit 404 406,(9/70)),
  (.early 406 408,(23/70)),
  (.early 408 436,(3/7))]

theorem cover_0_168_202_203_270_272 : Covered false ⟨168,202,203,270,272⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_270_272) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_270_271 : List (Row×ℚ) := [
  (.window 1 [0, 0, 235],(1/14)),
  (.window 1 [235, 235, 235, 235],(1/28)),
  (.window 0 [204, 204, 406, 406, 437],(3/28)),
  (.window 0 [2, 32, 207],(3/28)),
  (.window 0 [1, 1, 473, 474],(1/14)),
  (.window 0 [203, 203, 407, 407, 437],(3/28)),
  (.window 0 [0, 0, 270],(1/7)),
  (.window 0 [4, 32, 205],(3/28)),
  (.unit 0 1,(4/7)),
  (.unit 1 2,(3/7)),
  (.unit 2 4,(9/28)),
  (.unit 4 32,(3/14)),
  (.unit 203 204,(1/14)),
  (.unit 473 474,(1/14)),
  (.early 408 410,(3/28)),
  (.early 410 437,(3/14))]

theorem cover_0_168_203_204_270_271 : Covered false ⟨168,203,204,270,271⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_270_271) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_271_272 : List (Row×ℚ) := [
  (.window 0 [185, 436, 436, 436, 436, 436],(3/70)),
  (.window 0 [0, 0, 271],(1/10)),
  (.window 0 [0, 1, 474, 474],(1/20)),
  (.window 0 [203, 203, 379, 436, 436],(3/70)),
  (.window 1 [0, 0, 234],(1/20)),
  (.window 0 [204, 205, 406, 406, 436],(3/70)),
  (.window 0 [203, 205, 406, 407, 436],(3/70)),
  (.window 0 [4, 31, 206],(3/20)),
  (.window 0 [3, 31, 207],(3/20)),
  (.window 1 [234, 234, 234, 234],(1/16)),
  (.unit 0 1,(13/20)),
  (.unit 1 3,(3/5)),
  (.unit 3 4,(9/20)),
  (.unit 4 31,(3/10)),
  (.mono 185 203,(3/70)),
  (.mono 379 388,(3/70)),
  (.unit 203 204,(11/140)),
  (.unit 204 205,(3/35)),
  (.early 408 409,(3/35)),
  (.early 409 410,(33/140)),
  (.early 410 436,(27/70))]

theorem cover_0_168_203_204_271_272 : Covered false ⟨168,203,204,271,272⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_271_272) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_272_273 : List (Row×ℚ) := [
  (.window 0 [6, 32, 204],(5/84)),
  (.window 0 [194, 203, 393, 435, 435],(1/6)),
  (.window 1 [0, 0, 234],(5/42)),
  (.window 0 [202, 204, 272, 272],(1/42)),
  (.window 0 [0, 0, 270],(1/7)),
  (.window 0 [2, 2, 474, 474],(1/42)),
  (.window 0 [199, 199, 390, 435, 435],(1/84)),
  (.window 0 [3, 3, 472, 472],(1/42)),
  (.window 0 [204, 204, 401, 435, 435],(1/28)),
  (.window 0 [2, 32, 208],(5/84)),
  (.window 0 [0, 205, 273, 472],(1/21)),
  (.window 0 [1, 2, 472, 475],(1/21)),
  (.unit 0 1,(3/7)),
  (.unit 1 2,(8/21)),
  (.unit 2 3,(19/84)),
  (.unit 3 6,(5/28)),
  (.unit 6 32,(5/42)),
  (.unit 202 203,(5/42)),
  (.mono 194 199,(1/6)),
  (.mono 199 202,(4/21)),
  (.mono 270 272,(1/7)),
  (.unit 272 273,(1/21)),
  (.mono 390 393,(1/84)),
  (.mono 396 401,(1/84)),
  (.mono 393 396,(5/28)),
  (.mono 401 404,(1/42)),
  (.unit 405 406,(1/6)),
  (.early 406 407,(9/28)),
  (.early 407 410,(31/84)),
  (.early 410 435,(3/7))]

theorem cover_0_168_202_203_272_273 : Covered false ⟨168,202,203,272,273⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_272_273) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_202_203_273_274 : List (Row×ℚ) := [
  (.window 1 [0, 0, 233],(1/14)),
  (.window 0 [204, 204, 382, 434, 434],(3/28)),
  (.window 1 [233, 233, 233, 233],(1/28)),
  (.window 0 [202, 202, 386, 434, 434],(3/28)),
  (.window 0 [5, 31, 206],(3/28)),
  (.window 0 [4, 31, 207],(3/28)),
  (.window 0 [0, 0, 272],(1/7)),
  (.window 0 [0, 2, 474, 474],(1/14)),
  (.unit 0 2,(1/2)),
  (.unit 2 4,(3/7)),
  (.unit 4 5,(9/28)),
  (.unit 5 31,(3/14)),
  (.unit 202 204,(1/7)),
  (.mono 272 273,(1/7)),
  (.mono 382 386,(3/28)),
  (.mono 386 404,(3/14)),
  (.early 406 408,(3/14)),
  (.early 408 409,(9/28)),
  (.early 409 434,(3/7))]

theorem cover_0_168_202_203_273_274 : Covered false ⟨168,202,203,273,274⟩ :=
  covers_of_list (D:=506) (xs:=data_cover_0_168_202_203_273_274) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_0_168_203_204_272_273 : List (Row×ℚ) := [
  (.window 0 [6, 30, 205],(27/140)),
  (.window 0 [205, 205, 406, 406, 435],(3/70)),
  (.window 1 [0, 0, 233],(1/35)),
  (.window 1 [233, 233, 233, 233],(5/56)),
  (.window 0 [1, 2, 471, 475],(1/70)),
  (.window 0 [203, 422, 435, 435, 435, 435],(3/35)),
  (.window 0 [0, 2, 272],(2/35)),
  (.window 0 [0, 0, 474, 475],(1/70)),
  (.window 0 [2, 30, 209],(27/140)),
  (.unit 0 1,(6/7)),
  (.unit 1 2,(59/70)),
  (.unit 2 6,(81/140)),
  (.unit 6 30,(27/70)),
  (.unit 204 205,(1/70)),
  (.mono 471 474,(1/70)),
  (.mono 474 475,(1/35)),
  (.early 408 412,(39/140)),
  (.early 412 422,(33/70)),
  (.early 422 435,(27/70))]

theorem cover_0_168_203_204_272_273 : Covered false ⟨168,203,204,272,273⟩ :=
  covers_of_list (D:=505) (xs:=data_cover_0_168_203_204_272_273) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
