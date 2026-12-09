import JSP000299.S8.ThreeLayerBoxList

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_1_168_205_206_268_270 : List (Row×ℚ) := [
  (.window 1 [235, 235, 235, 235],(1/8)),
  (.window 0 [399, 410, 438, 456, 456, 456, 456],(1/14)),
  (.window 0 [0, 30, 209],(1/7)),
  (.window 0 [3, 30, 207],(3/14)),
  (.window 0 [4, 30, 205],(1/7)),
  (.unit 0 3,(6/7)),
  (.unit 3 4,(9/14)),
  (.unit 4 30,(1/2)),
  (.mono 207 208,(3/14)),
  (.mono 399 410,(1/14)),
  (.unit 438 439,(2/7)),
  (.early 412 414,(3/14)),
  (.early 414 438,(5/14)),
  (.secondary 439 456,(2/7))]

theorem cover_1_168_205_206_268_270 : Covered true ⟨168,205,206,268,270⟩ :=
  covers_of_list (D:=503) (xs:=data_cover_1_168_205_206_268_270) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_204_205_270_272 : List (Row×ℚ) := [
  (.window 1 [0, 0, 234],(1/107)),
  (.window 1 [234, 234, 234, 234],(47/428)),
  (.window 0 [0, 404, 408, 408, 436],(3/107)),
  (.window 0 [201, 419, 436, 436, 436, 436],(3/107)),
  (.window 0 [0, 0, 270],(2/107)),
  (.window 0 [0, 0, 474, 474],(1/107)),
  (.window 0 [204, 416, 436, 436, 436, 436],(6/107)),
  (.window 0 [4, 30, 206],(24/107)),
  (.window 0 [2, 30, 208],(24/107)),
  (.unit 0 2,(96/107)),
  (.unit 2 4,(72/107)),
  (.unit 4 30,(48/107)),
  (.mono 201 204,(3/107)),
  (.mono 404 405,(3/107)),
  (.early 410 412,(24/107)),
  (.early 412 416,(48/107)),
  (.early 416 419,(42/107)),
  (.early 419 436,(39/107))]

theorem cover_1_168_204_205_270_272 : Covered true ⟨168,204,205,270,272⟩ :=
  covers_of_list (D:=504) (xs:=data_cover_1_168_204_205_270_272) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_205_206_270_272 : List (Row×ℚ) := [
  (.window 0 [435, 436, 436, 436, 436, 436, 456],(1/14)),
  (.window 0 [1, 28, 210],(1/4)),
  (.window 1 [233, 233, 233, 233],(1/8)),
  (.window 0 [4, 28, 207],(1/4)),
  (.unit 0 1,(1)),
  (.unit 1 4,(3/4)),
  (.unit 4 28,(1/2)),
  (.unit 206 207,(1/4)),
  (.unit 209 210,(1/4)),
  (.unit 436 439,(1/14)),
  (.early 412 415,(1/4)),
  (.early 415 435,(1/2)),
  (.early 435 436,(3/7)),
  (.secondary 439 456,(1/14))]

theorem cover_1_168_205_206_270_272 : Covered true ⟨168,205,206,270,272⟩ :=
  covers_of_list (D:=503) (xs:=data_cover_1_168_205_206_270_272) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_103_104_135_136 : List (Row×ℚ) := [
  (.window 0 [217, 218, 218, 218, 218, 218, 228],(1/14)),
  (.window 1 [116, 116, 116, 116],(1/8)),
  (.window 0 [1, 13, 105],(1/2)),
  (.unit 0 1,(1)),
  (.unit 1 13,(1/2)),
  (.unit 104 105,(1/2)),
  (.unit 218 219,(1/14)),
  (.early 208 217,(1/2)),
  (.early 217 218,(3/7)),
  (.secondary 219 228,(1/14))]

theorem cover_1_84_103_104_135_136 : Covered true ⟨84,103,104,135,136⟩ :=
  covers_of_list (D:=251) (xs:=data_cover_1_84_103_104_135_136) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_204_205_272_274 : List (Row×ℚ) := [
  (.window 1 [232, 232, 232, 232],(47/428)),
  (.window 0 [0, 2, 272],(2/107)),
  (.window 0 [0, 0, 472, 476],(1/107)),
  (.window 1 [0, 0, 232],(1/107)),
  (.window 0 [204, 424, 434, 434, 434, 434],(9/107)),
  (.window 0 [0, 406, 408, 408, 434],(3/107)),
  (.window 0 [7, 28, 206],(24/107)),
  (.window 0 [1, 28, 211],(24/107)),
  (.unit 0 1,(98/107)),
  (.unit 1 2,(74/107)),
  (.unit 2 7,(72/107)),
  (.unit 7 28,(48/107)),
  (.mono 204 205,(2/107)),
  (.unit 205 206,(22/107)),
  (.mono 406 408,(3/107)),
  (.mono 472 476,(1/107)),
  (.early 410 415,(24/107)),
  (.early 415 424,(48/107)),
  (.early 424 434,(39/107))]

theorem cover_1_168_204_205_272_274 : Covered true ⟨168,204,205,272,274⟩ :=
  covers_of_list (D:=504) (xs:=data_cover_1_168_204_205_272_274) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_205_206_272_274 : List (Row×ℚ) := [
  (.window 0 [5, 26, 208],(6/13)),
  (.window 0 [433, 434, 434, 434, 434, 434, 468],(1/65)),
  (.window 0 [0, 0, 264],(1/65)),
  (.window 0 [0, 389, 398, 434, 434],(2/65)),
  (.window 0 [196, 431, 434, 434, 434, 434],(4/65)),
  (.window 1 [0, 0, 231],(1/130)),
  (.window 1 [231, 231, 231, 231],(59/520)),
  (.unit 0 5,(12/13)),
  (.unit 5 26,(6/13)),
  (.mono 196 205,(4/65)),
  (.mono 398 401,(4/65)),
  (.mono 208 210,(6/13)),
  (.mono 264 272,(1/65)),
  (.mono 468 469,(1/65)),
  (.mono 389 398,(2/65)),
  (.early 413 431,(6/13)),
  (.early 431 433,(2/5)),
  (.early 433 434,(5/13))]

theorem cover_1_168_205_206_272_274 : Covered true ⟨168,205,206,272,274⟩ :=
  covers_of_list (D:=503) (xs:=data_cover_1_168_205_206_272_274) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_204_205_274_276 : List (Row×ℚ) := [
  (.window 1 [0, 0, 230],(2/197)),
  (.window 0 [204, 432, 432, 432, 432, 432],(15/197)),
  (.window 0 [0, 0, 267],(4/197)),
  (.window 0 [206, 430, 432, 432, 432, 432],(2/197)),
  (.window 0 [2, 26, 212],(45/197)),
  (.window 0 [0, 6, 471, 471],(2/197)),
  (.window 0 [0, 408, 408, 408, 432],(5/197)),
  (.window 0 [6, 28, 206],(43/197)),
  (.window 1 [230, 230, 230, 230],(43/394)),
  (.unit 0 2,(178/197)),
  (.unit 2 6,(133/197)),
  (.unit 6 26,(88/197)),
  (.unit 26 28,(43/197)),
  (.unit 210 212,(45/197)),
  (.mono 230 232,(43/197)),
  (.mono 267 274,(4/197)),
  (.early 410 416,(45/197)),
  (.early 416 430,(90/197)),
  (.early 430 432,(88/197))]

theorem cover_1_168_204_205_274_276 : Covered true ⟨168,204,205,274,276⟩ :=
  covers_of_list (D:=504) (xs:=data_cover_1_168_204_205_274_276) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_168_205_206_274_276 : List (Row×ℚ) := [
  (.window 1 [224, 229, 229, 229],(86/699)),
  (.window 0 [13, 19, 207],(46/699)),
  (.window 0 [1, 24, 214],(43/233)),
  (.window 0 [0, 0, 468, 479],(2/233)),
  (.window 0 [0, 403, 410, 410, 432],(43/699)),
  (.window 0 [8, 26, 205],(43/233)),
  (.window 0 [0, 0, 272],(4/233)),
  (.window 0 [206, 429, 432, 432, 432, 432],(11/233)),
  (.window 1 [0, 0, 221],(2/233)),
  (.unit 0 1,(608/699)),
  (.unit 1 8,(479/699)),
  (.unit 8 13,(350/699)),
  (.unit 13 19,(304/699)),
  (.unit 19 24,(86/233)),
  (.unit 24 26,(43/233)),
  (.unit 213 214,(43/233)),
  (.mono 205 206,(50/699)),
  (.unit 206 207,(46/699)),
  (.unit 218 221,(46/699)),
  (.unit 221 224,(40/699)),
  (.mono 229 231,(43/233)),
  (.mono 272 274,(4/233)),
  (.mono 403 410,(43/699)),
  (.unit 411 412,(11/233)),
  (.mono 468 477,(2/233)),
  (.unit 477 479,(2/233)),
  (.unit 495 498,(2/233)),
  (.unit 498 503,(92/699)),
  (.early 412 419,(79/699)),
  (.early 419 429,(208/699)),
  (.early 429 432,(175/699))]

theorem cover_1_168_205_206_274_276 : Covered true ⟨168,205,206,274,276⟩ :=
  covers_of_list (D:=503) (xs:=data_cover_1_168_205_206_274_276) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_103_104_136_138 : List (Row×ℚ) := [
  (.window 1 [0, 0, 115],(1/107)),
  (.window 0 [0, 0, 236, 237],(1/107)),
  (.window 0 [2, 12, 105],(48/107)),
  (.window 0 [0, 0, 136],(2/107)),
  (.window 0 [0, 203, 204, 204, 216],(3/107)),
  (.window 0 [102, 215, 216, 216, 216, 216],(9/107)),
  (.window 1 [115, 115, 115, 115],(47/428)),
  (.unit 0 2,(96/107)),
  (.unit 2 12,(48/107)),
  (.mono 102 103,(9/107)),
  (.mono 204 205,(9/107)),
  (.mono 203 204,(3/107)),
  (.mono 236 237,(1/107)),
  (.mono 237 239,(2/107)),
  (.early 208 215,(48/107)),
  (.early 215 216,(39/107))]

theorem cover_1_84_103_104_136_138 : Covered true ⟨84,103,104,136,138⟩ :=
  covers_of_list (D:=251) (xs:=data_cover_1_84_103_104_136_138) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_1_84_104_105_136_138 : List (Row×ℚ) := [
  (.window 0 [0, 0, 146],(1/9)),
  (.window 1 [0, 0, 114],(1/18)),
  (.window 0 [0, 199, 209, 209, 209],(2/27)),
  (.window 0 [6, 9, 105],(8/27)),
  (.window 1 [114, 114, 114, 114],(29/216)),
  (.unit 0 6,(16/27)),
  (.unit 113 114,(16/27)),
  (.unit 6 9,(8/27)),
  (.unit 110 113,(8/27)),
  (.unit 136 146,(1/9)),
  (.mono 199 209,(2/27)),
  (.primary 104 105,(8/27))]

theorem cover_1_84_104_105_136_138 : Covered true ⟨84,104,105,136,138⟩ :=
  covers_of_list (D:=250) (xs:=data_cover_1_84_104_105_136_138) ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.S8.ThreeLayerBoxes
