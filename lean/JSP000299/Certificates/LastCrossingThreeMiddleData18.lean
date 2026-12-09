import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_93_94_148_149 : List (Row×ℚ) := [
  (.mass 186,(7/2)),
  (.window 0 [0, 0, 159],(1/2)),
  (.window 0 [95, 186, 186, 186, 197],(1)),
  (.slice 93 95 [],(1)),
  (.slice 196 197 [],(1)),
  (.mono 159 186,(1/2)),
  (.slice 252 253 [],(1/2)),
  (.early 188 196,(1))]

theorem cover_84_93_94_148_149 : Covered ⟨84,93,94,148,149⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_148_149)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_294_295 : List (Row×ℚ) := [
  (.mass 376,(9/2)),
  (.window 0 [0, 0, 316],(1/2)),
  (.window 0 [395, 395, 395, 395, 395, 413],(1/6)),
  (.window 0 [190, 377, 377, 377, 377],(1)),
  (.slice 188 190 [⟨(251/84),(377/126),false,1,0,0⟩],(1)),
  (.mono 316 376,(1/2)),
  (.slice 376 377 [⟨(157/84),(118/63),false,1,1,0⟩],(4)),
  (.slice 395 413 [],(1/6)),
  (.early 378 395,(1))]

theorem cover_168_188_189_294_295 : Covered ⟨168,188,189,294,295⟩ :=
  covers_of_list (D:=503) (target:=true) (xs:=data_cover_168_188_189_294_295)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_295_296 : List (Row×ℚ) := [
  (.mass 376,(7/2)),
  (.window 0 [0, 0, 316],(1/2)),
  (.window 0 [190, 377, 377, 377, 377],(1)),
  (.slice 188 190 [⟨(251/84),(377/126),false,1,0,0⟩],(1)),
  (.mono 316 376,(1/2)),
  (.slice 376 377 [⟨(157/84),(118/63),false,1,1,0⟩],(3)),
  (.mono 377 378,(1))]

theorem cover_168_188_189_295_296 : Covered ⟨168,188,189,295,296⟩ :=
  covers_of_list (D:=503) (target:=true) (xs:=data_cover_168_188_189_295_296)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_189_190_294_295 : List (Row×ℚ) := [
  (.mass 378,(11/9)),
  (.window 0 [191, 191, 312, 312],(1/9)),
  (.window 0 [0, 0, 315],(1/3)),
  (.window 1 [0, 0, 210],(1/9)),
  (.window 0 [26, 190, 395, 395],(1/9)),
  (.window 0 [181, 379, 379, 379, 379],(1/3)),
  (.slice 0 26 [],(1/9)),
  (.mono 181 189,(1/3)),
  (.mono 315 370,(1/3)),
  (.slice 189 190 [⟨(751/252),(215/72),false,1,0,0⟩],(1/3)),
  (.slice 190 191 [⟨(143/48),(751/252),false,1,0,0⟩],(2/9)),
  (.slice 294 312 [],(2/9)),
  (.slice 501 502 [],(2/9)),
  (.mono 210 215,(1/9)),
  (.slice 378 379 [⟨(935/504),(67/36),false,1,1,0⟩],(11/9)),
  (.early 380 395,(2/9))]

theorem cover_168_189_190_294_295 : Covered ⟨168,189,190,294,295⟩ :=
  covers_of_list (D:=502) (target:=true) (xs:=data_cover_168_189_190_294_295)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_189_190_295_296 : List (Row×ℚ) := [
  (.window 0 [191, 191, 312, 312],(1/8)),
  (.window 0 [371, 379, 379, 379, 394, 485],(1/20)),
  (.window 1 [0, 0, 209],(1/4)),
  (.window 0 [0, 20, 295],(1/4)),
  (.slice 0 20 [],(1/4)),
  (.slice 189 191 [⟨(143/48),(215/72),false,1,0,0⟩],(1/4)),
  (.slice 295 312 [],(1/4)),
  (.slice 484 485 [⟨(617/504),(155/126),false,1,0,1⟩],(1/4)),
  (.mono 371 379,(1/20)),
  (.mono 379 380,(1/5)),
  (.slice 485 501 [⟨(137/112),(617/504),false,1,0,1⟩],(1/5)),
  (.slice 501 502 [],(9/20)),
  (.early 380 394,(1/20))]

theorem cover_168_189_190_295_296 : Covered ⟨168,189,190,295,296⟩ :=
  covers_of_list (D:=502) (target:=true) (xs:=data_cover_168_189_190_295_296)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_148_149 : List (Row×ℚ) := [
  (.mass 188,(3/2)),
  (.window 0 [0, 0, 158],(1/3)),
  (.window 0 [95, 184, 187, 187, 196],(1/4)),
  (.window 0 [96, 188, 188, 188, 189],(1/4)),
  (.window 1 [3, 4, 101],(1/6)),
  (.slice 0 3 [],(1/3)),
  (.slice 152 158 [],(1/3)),
  (.slice 3 4 [],(1/6)),
  (.slice 96 101 [],(1/6)),
  (.slice 151 152 [],(1/6)),
  (.slice 249 252 [],(1/6)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(2/3)),
  (.slice 95 96 [],(5/12)),
  (.mono 184 187,(1/4)),
  (.mono 187 188,(3/4)),
  (.early 190 196,(1/4))]

theorem cover_84_94_95_148_149 : Covered ⟨84,94,95,148,149⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_148_149)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_146_147 : List (Row×ℚ) := [
  (.window 0 [96, 97, 155, 155],(1/10)),
  (.window 1 [4, 5, 104],(1/5)),
  (.window 0 [0, 2, 155],(1/5)),
  (.window 0 [10, 97, 198, 198],(1/5)),
  (.slice 0 2 [],(4/5)),
  (.slice 2 4 [],(3/5)),
  (.slice 250 251 [],(3/5)),
  (.slice 4 5 [],(2/5)),
  (.slice 151 155 [],(2/5)),
  (.slice 5 10 [],(1/5)),
  (.slice 95 96 [⟨(499/168),(751/252),false,1,0,0⟩],(1/5)),
  (.slice 150 151 [],(1/5)),
  (.slice 96 97 [],(1/10)),
  (.slice 191 192 [],(1/10)),
  (.mono 104 105,(1/5)),
  (.early 192 198,(2/5))]

theorem cover_84_95_96_146_147 : Covered ⟨84,95,96,146,147⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_146_147)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_147_148 : List (Row×ℚ) := [
  (.window 0 [0, 0, 157],(1/42)),
  (.window 1 [0, 0, 105],(5/21)),
  (.window 0 [95, 96, 156, 156],(3/28)),
  (.window 0 [95, 162, 197, 197, 197],(1/28)),
  (.window 0 [0, 10, 147],(5/21)),
  (.window 0 [88, 190, 190, 190, 190],(1/28)),
  (.slice 0 10 [],(5/21)),
  (.slice 147 156 [],(5/21)),
  (.slice 242 251 [⟨(205/168),(155/126),false,1,0,1⟩],(5/21)),
  (.mono 88 95,(1/28)),
  (.mono 162 183,(1/28)),
  (.slice 95 96 [⟨(499/168),(751/252),false,1,0,0⟩],(3/28)),
  (.slice 191 192 [],(3/28)),
  (.slice 156 157 [],(1/42)),
  (.early 192 197,(3/28))]

theorem cover_84_95_96_147_148 : Covered ⟨84,95,96,147,148⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_147_148)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
