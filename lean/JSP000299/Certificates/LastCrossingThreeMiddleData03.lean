import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_93_94_137_138 : List (Row×ℚ) := [
  (.mass 186,(1/16)),
  (.window 0 [181, 186, 207, 207, 207, 207],(1/96)),
  (.mono 181 186,(1/96)),
  (.slice 186 188 [],(1/24)),
  (.early 188 207,(1/24))]

theorem cover_84_93_94_137_138 : Covered ⟨84,93,94,137,138⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_137_138 : List (Row×ℚ) := [
  (.mass 188,(7)),
  (.window 0 [0, 90, 207, 207],(1)),
  (.window 0 [178, 188, 207, 207, 207, 207],(1)),
  (.mono 90 94,(1)),
  (.mono 178 184,(1)),
  (.slice 188 190 [],(6)),
  (.early 190 207,(6))]

theorem cover_84_94_95_137_138 : Covered ⟨84,94,95,137,138⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_138_139 : List (Row×ℚ) := [
  (.mass 186,(3/44)),
  (.window 0 [185, 186, 206, 206, 206, 206],(1/88)),
  (.mono 185 186,(1/88)),
  (.slice 186 188 [],(1/22)),
  (.early 188 206,(1/22))]

theorem cover_84_93_94_138_139 : Covered ⟨84,93,94,138,139⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_139_140 : List (Row×ℚ) := [
  (.mass 186,(3/59)),
  (.window 0 [170, 205, 205, 205, 205, 205],(1/118)),
  (.mono 170 186,(1/118)),
  (.slice 186 188 [],(5/118)),
  (.early 188 205,(5/118))]

theorem cover_84_93_94_139_140 : Covered ⟨84,93,94,139,140⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_138_139 : List (Row×ℚ) := [
  (.mass 188,(1)),
  (.window 0 [0, 95, 203, 206],(1)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(1)),
  (.slice 188 189 [],(1)),
  (.slice 189 190 [],(2)),
  (.early 190 203,(2)),
  (.early 203 206,(1))]

theorem cover_84_94_95_138_139 : Covered ⟨84,94,95,138,139⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_139_140 : List (Row×ℚ) := [
  (.mass 188,(1)),
  (.window 0 [0, 94, 205, 205],(1)),
  (.slice 188 190 [],(2)),
  (.early 190 205,(2))]

theorem cover_84_94_95_139_140 : Covered ⟨84,94,95,139,140⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_137_138 : List (Row×ℚ) := [
  (.mass 190,(1)),
  (.window 0 [0, 95, 207, 207],(1)),
  (.slice 190 192 [⟨(103/56),(233/126),false,1,1,0⟩],(2)),
  (.early 192 207,(2))]

theorem cover_84_95_96_137_138 : Covered ⟨84,95,96,137,138⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_95_96_138_139 : List (Row×ℚ) := [
  (.mass 190,(1)),
  (.window 0 [0, 95, 202, 206],(1)),
  (.slice 190 192 [⟨(103/56),(233/126),false,1,1,0⟩],(2)),
  (.early 192 202,(2)),
  (.early 202 206,(1))]

theorem cover_84_95_96_138_139 : Covered ⟨84,95,96,138,139⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
