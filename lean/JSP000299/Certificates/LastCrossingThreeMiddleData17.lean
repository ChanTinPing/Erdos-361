import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_99_100_143_144 : List (Row×ℚ) := [
  (.window 1 [104, 104, 104, 143],(1/8)),
  (.window 1 [0, 0, 109],(5/24)),
  (.window 0 [0, 10, 143],(7/24)),
  (.slice 0 10 [],(7/24)),
  (.slice 99 104 [⟨(487/168),(739/252),false,1,0,0⟩],(7/24)),
  (.slice 242 247 [⟨(67/56),(155/126),false,1,0,1⟩],(7/24)),
  (.mono 104 109,(1/12))]

theorem cover_84_99_100_143_144 : Covered ⟨84,99,100,143,144⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_143_144)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_99_100_144_145 : List (Row×ℚ) := [
  (.window 0 [111, 111, 139, 139],(1/38)),
  (.window 1 [103, 103, 103, 145],(3/38)),
  (.window 1 [0, 0, 108],(9/38)),
  (.window 0 [0, 9, 144],(9/38)),
  (.window 0 [11, 144, 144, 200],(1/19)),
  (.slice 0 9 [],(11/38)),
  (.slice 9 11 [],(1/19)),
  (.slice 110 111 [],(1/19)),
  (.slice 238 243 [⟨(307/252),(107/84),false,1,0,1⟩],(1/19)),
  (.slice 99 103 [⟨(487/168),(739/252),false,1,0,0⟩],(9/38)),
  (.mono 139 144,(1/19)),
  (.mono 200 210,(1/19)),
  (.slice 144 145 [],(3/38)),
  (.slice 243 247 [⟨(199/168),(307/252),false,1,0,1⟩],(15/38))]

theorem cover_84_99_100_144_145 : Covered ⟨84,99,100,144,145⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_144_145)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_146_147 : List (Row×ℚ) := [
  (.mass 186,(7/2)),
  (.window 0 [0, 0, 160],(1/2)),
  (.window 0 [94, 186, 186, 186, 198],(1)),
  (.slice 93 94 [],(1)),
  (.slice 187 188 [],(1)),
  (.mono 160 186,(1/2)),
  (.early 188 198,(1))]

theorem cover_84_93_94_146_147 : Covered ⟨84,93,94,146,147⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_146_147)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_292_293 : List (Row×ℚ) := [
  (.mass 376,(6/139)),
  (.window 0 [397, 397, 397, 397, 397, 403],(1/139)),
  (.slice 376 378 [⟨(157/84),(118/63),false,1,1,0⟩],(6/139)),
  (.slice 397 403 [],(1/139)),
  (.early 378 397,(6/139))]

theorem cover_168_188_189_292_293 : Covered ⟨168,188,189,292,293⟩ :=
  covers_of_list (D:=503) (target:=false) (xs:=data_cover_168_188_189_292_293)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_293_294 : List (Row×ℚ) := [
  (.mass 376,(6/139)),
  (.window 0 [396, 396, 396, 396, 396, 408],(1/139)),
  (.slice 376 378 [⟨(157/84),(118/63),false,1,1,0⟩],(6/139)),
  (.slice 396 408 [],(1/139)),
  (.early 378 396,(6/139))]

theorem cover_168_188_189_293_294 : Covered ⟨168,188,189,293,294⟩ :=
  covers_of_list (D:=503) (target:=false) (xs:=data_cover_168_188_189_293_294)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_189_190_292_293 : List (Row×ℚ) := [
  (.mass 378,(1/21)),
  (.window 0 [397, 397, 397, 397, 397, 402],(1/126)),
  (.slice 378 380 [⟨(89/48),(67/36),false,1,1,0⟩],(1/21)),
  (.slice 397 402 [],(1/126)),
  (.early 380 397,(1/21))]

theorem cover_168_189_190_292_293 : Covered ⟨168,189,190,292,293⟩ :=
  covers_of_list (D:=502) (target:=false) (xs:=data_cover_168_189_190_292_293)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_189_190_293_294 : List (Row×ℚ) := [
  (.window 0 [191, 191, 312, 312],(1/10)),
  (.window 1 [0, 0, 211],(1/5)),
  (.window 0 [0, 3, 312],(1/5)),
  (.window 0 [23, 191, 396, 396],(1/5)),
  (.slice 0 3 [],(2/5)),
  (.slice 293 312 [],(2/5)),
  (.slice 501 502 [],(2/5)),
  (.slice 3 23 [],(1/5)),
  (.slice 189 191 [⟨(143/48),(215/72),false,1,0,0⟩],(1/5)),
  (.mono 191 192,(1/5)),
  (.mono 211 212,(1/5)),
  (.early 380 396,(2/5))]

theorem cover_168_189_190_293_294 : Covered ⟨168,189,190,293,294⟩ :=
  covers_of_list (D:=502) (target:=true) (xs:=data_cover_168_189_190_293_294)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_147_148 : List (Row×ℚ) := [
  (.mass 186,(7/2)),
  (.window 0 [0, 0, 159],(1/2)),
  (.window 0 [95, 186, 186, 186, 197],(1)),
  (.slice 93 95 [],(1)),
  (.mono 159 186,(1/2)),
  (.slice 252 253 [],(1/2)),
  (.early 188 197,(1))]

theorem cover_84_93_94_147_148 : Covered ⟨84,93,94,147,148⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_147_148)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
