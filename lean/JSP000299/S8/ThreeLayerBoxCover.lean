import JSP000299.S8.ThreeLayerBoxTopology
import JSP000299.S8.ThreeLayerBoxData00
import JSP000299.S8.ThreeLayerBoxData01
import JSP000299.S8.ThreeLayerBoxData02
import JSP000299.S8.ThreeLayerBoxData03
import JSP000299.S8.ThreeLayerBoxData04
import JSP000299.S8.ThreeLayerBoxData05
import JSP000299.S8.ThreeLayerBoxData06
import JSP000299.S8.ThreeLayerBoxData07
import JSP000299.S8.ThreeLayerBoxData08
import JSP000299.S8.ThreeLayerBoxData09
import JSP000299.S8.ThreeLayerBoxData10
import JSP000299.S8.ThreeLayerBoxData11

namespace JSP000299.S8.ThreeLayerBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem cover_0_84_98_100_134_135 : Covered false ⟨84,98,100,134,135⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_134_135 cover_0_84_99_100_134_135

theorem cover_0_84_98_100_135_137 : Covered false ⟨84,98,100,135,137⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_135_137 cover_0_84_99_100_135_137

theorem cover_0_84_98_100_134_137 : Covered false ⟨84,98,100,134,137⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_134_135 cover_0_84_98_100_135_137

theorem cover_0_84_100_101_134_135 : Covered false ⟨84,100,101,134,135⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_268_270 cover_0_168_201_202_268_270

theorem cover_0_168_202_203_268_270 : Covered false ⟨168,202,203,268,270⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_168_202_203_268_269 cover_0_168_202_203_269_270

theorem cover_0_168_203_204_268_270 : Covered false ⟨168,203,204,268,270⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_168_203_204_268_269 cover_0_168_203_204_269_270

theorem cover_0_84_101_102_134_135 : Covered false ⟨84,101,102,134,135⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_202_203_268_270 cover_0_168_203_204_268_270

theorem cover_0_84_100_102_134_135 : Covered false ⟨84,100,102,134,135⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_134_135 cover_0_84_101_102_134_135

theorem cover_0_84_100_101_135_136 : Covered false ⟨84,100,101,135,136⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_270_272 cover_0_168_201_202_270_272

theorem cover_0_84_100_101_136_137 : Covered false ⟨84,100,101,136,137⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_272_274 cover_0_168_201_202_272_274

theorem cover_0_84_100_101_135_137 : Covered false ⟨84,100,101,135,137⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_101_135_136 cover_0_84_100_101_136_137

theorem cover_0_168_203_204_270_272 : Covered false ⟨168,203,204,270,272⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_168_203_204_270_271 cover_0_168_203_204_271_272

theorem cover_0_84_101_102_135_136 : Covered false ⟨84,101,102,135,136⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_202_203_270_272 cover_0_168_203_204_270_272

theorem cover_0_168_202_203_272_274 : Covered false ⟨168,202,203,272,274⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_168_202_203_272_273 cover_0_168_202_203_273_274

theorem cover_0_168_203_204_272_274 : Covered false ⟨168,203,204,272,274⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_168_203_204_272_273 cover_0_168_203_204_273_274

theorem cover_0_84_101_102_136_137 : Covered false ⟨84,101,102,136,137⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_202_203_272_274 cover_0_168_203_204_272_274

theorem cover_0_84_101_102_135_137 : Covered false ⟨84,101,102,135,137⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_101_102_135_136 cover_0_84_101_102_136_137

theorem cover_0_84_100_102_135_137 : Covered false ⟨84,100,102,135,137⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_135_137 cover_0_84_101_102_135_137

theorem cover_0_84_100_102_134_137 : Covered false ⟨84,100,102,134,137⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_102_134_135 cover_0_84_100_102_135_137

theorem cover_0_84_98_102_134_137 : Covered false ⟨84,98,102,134,137⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_134_137 cover_0_84_100_102_134_137

theorem cover_0_84_98_100_137_138 : Covered false ⟨84,98,100,137,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_137_138 cover_0_84_99_100_137_138

theorem cover_0_84_98_100_138_140 : Covered false ⟨84,98,100,138,140⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_138_140 cover_0_84_99_100_138_140

theorem cover_0_84_98_100_137_140 : Covered false ⟨84,98,100,137,140⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_137_138 cover_0_84_98_100_138_140

theorem cover_0_84_100_101_137_138 : Covered false ⟨84,100,101,137,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_274_276 cover_0_168_201_202_274_276

theorem cover_0_84_101_102_137_138 : Covered false ⟨84,101,102,137,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_202_203_274_276 cover_0_168_203_204_274_276

theorem cover_0_84_100_102_137_138 : Covered false ⟨84,100,102,137,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_137_138 cover_0_84_101_102_137_138

theorem cover_0_84_100_101_138_139 : Covered false ⟨84,100,101,138,139⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_276_278 cover_0_168_201_202_276_278

theorem cover_0_84_100_101_139_140 : Covered false ⟨84,100,101,139,140⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_278_280 cover_0_168_201_202_278_280

theorem cover_0_84_100_101_138_140 : Covered false ⟨84,100,101,138,140⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_101_138_139 cover_0_84_100_101_139_140

theorem cover_0_84_101_102_138_139 : Covered false ⟨84,101,102,138,139⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_202_203_276_278 cover_0_168_203_204_276_278

theorem cover_0_84_101_102_139_140 : Covered false ⟨84,101,102,139,140⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_202_203_278_280 cover_0_168_203_204_278_280

theorem cover_0_84_101_102_138_140 : Covered false ⟨84,101,102,138,140⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_101_102_138_139 cover_0_84_101_102_139_140

theorem cover_0_84_100_102_138_140 : Covered false ⟨84,100,102,138,140⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_138_140 cover_0_84_101_102_138_140

theorem cover_0_84_100_102_137_140 : Covered false ⟨84,100,102,137,140⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_102_137_138 cover_0_84_100_102_138_140

theorem cover_0_84_98_102_137_140 : Covered false ⟨84,98,102,137,140⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_137_140 cover_0_84_100_102_137_140

theorem cover_0_84_98_102_134_140 : Covered false ⟨84,98,102,134,140⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_102_134_137 cover_0_84_98_102_137_140

theorem cover_0_84_98_100_140_141 : Covered false ⟨84,98,100,140,141⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_140_141 cover_0_84_99_100_140_141

theorem cover_0_84_99_100_142_143 : Covered false ⟨84,99,100,142,143⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_198_199_284_286 cover_0_168_199_200_284_286

theorem cover_0_84_99_100_141_143 : Covered false ⟨84,99,100,141,143⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_99_100_141_142 cover_0_84_99_100_142_143

theorem cover_0_84_98_100_141_143 : Covered false ⟨84,98,100,141,143⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_141_143 cover_0_84_99_100_141_143

theorem cover_0_84_98_100_140_143 : Covered false ⟨84,98,100,140,143⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_140_141 cover_0_84_98_100_141_143

theorem cover_0_84_100_101_140_141 : Covered false ⟨84,100,101,140,141⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_280_282 cover_0_168_201_202_280_282

theorem cover_0_84_101_102_140_141 : Covered false ⟨84,101,102,140,141⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_202_203_280_282 cover_0_168_203_204_280_282

theorem cover_0_84_100_102_140_141 : Covered false ⟨84,100,102,140,141⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_140_141 cover_0_84_101_102_140_141

theorem cover_0_84_100_101_141_142 : Covered false ⟨84,100,101,141,142⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_282_284 cover_0_168_201_202_282_284

theorem cover_0_84_100_101_142_143 : Covered false ⟨84,100,101,142,143⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_284_286 cover_0_168_201_202_284_286

theorem cover_0_84_100_101_141_143 : Covered false ⟨84,100,101,141,143⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_101_141_142 cover_0_84_100_101_142_143

theorem cover_0_84_101_102_141_143 : Covered false ⟨84,101,102,141,143⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_101_102_141_142 cover_0_84_101_102_142_143

theorem cover_0_84_100_102_141_143 : Covered false ⟨84,100,102,141,143⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_141_143 cover_0_84_101_102_141_143

theorem cover_0_84_100_102_140_143 : Covered false ⟨84,100,102,140,143⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_102_140_141 cover_0_84_100_102_141_143

theorem cover_0_84_98_102_140_143 : Covered false ⟨84,98,102,140,143⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_140_143 cover_0_84_100_102_140_143

theorem cover_0_84_99_100_143_144 : Covered false ⟨84,99,100,143,144⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_198_199_286_288 cover_0_168_199_200_286_288

theorem cover_0_84_98_100_143_144 : Covered false ⟨84,98,100,143,144⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_143_144 cover_0_84_99_100_143_144

theorem cover_0_84_99_100_144_145 : Covered false ⟨84,99,100,144,145⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_198_199_288_290 cover_0_168_199_200_288_290

theorem cover_0_84_99_100_145_146 : Covered false ⟨84,99,100,145,146⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_198_199_290_292 cover_0_168_199_200_290_292

theorem cover_0_84_99_100_144_146 : Covered false ⟨84,99,100,144,146⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_99_100_144_145 cover_0_84_99_100_145_146

theorem cover_0_84_98_100_144_146 : Covered false ⟨84,98,100,144,146⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_144_146 cover_0_84_99_100_144_146

theorem cover_0_84_98_100_143_146 : Covered false ⟨84,98,100,143,146⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_143_144 cover_0_84_98_100_144_146

theorem cover_0_84_100_101_143_144 : Covered false ⟨84,100,101,143,144⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_200_201_286_288 cover_0_168_201_202_286_288

theorem cover_0_84_100_102_143_144 : Covered false ⟨84,100,102,143,144⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_143_144 cover_0_84_101_102_143_144

theorem cover_0_84_100_102_144_146 : Covered false ⟨84,100,102,144,146⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_144_146 cover_0_84_101_102_144_146

theorem cover_0_84_100_102_143_146 : Covered false ⟨84,100,102,143,146⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_102_143_144 cover_0_84_100_102_144_146

theorem cover_0_84_98_102_143_146 : Covered false ⟨84,98,102,143,146⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_143_146 cover_0_84_100_102_143_146

theorem cover_0_84_98_102_140_146 : Covered false ⟨84,98,102,140,146⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_102_140_143 cover_0_84_98_102_143_146

theorem cover_0_84_98_102_134_146 : Covered false ⟨84,98,102,134,146⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_102_134_140 cover_0_84_98_102_140_146

theorem cover_0_84_99_100_146_147 : Covered false ⟨84,99,100,146,147⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_198_199_292_294 cover_0_168_199_200_292_294

theorem cover_0_84_98_100_146_147 : Covered false ⟨84,98,100,146,147⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_146_147 cover_0_84_99_100_146_147

theorem cover_0_84_99_100_147_148 : Covered false ⟨84,99,100,147,148⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_168_198_199_294_296 cover_0_168_199_200_294_296

theorem cover_0_84_99_100_147_149 : Covered false ⟨84,99,100,147,149⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_99_100_147_148 cover_0_84_99_100_148_149

theorem cover_0_84_98_100_147_149 : Covered false ⟨84,98,100,147,149⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_147_149 cover_0_84_99_100_147_149

theorem cover_0_84_98_100_146_149 : Covered false ⟨84,98,100,146,149⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_146_147 cover_0_84_98_100_147_149

theorem cover_0_84_100_102_146_147 : Covered false ⟨84,100,102,146,147⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_146_147 cover_0_84_101_102_146_147

theorem cover_0_84_100_102_147_149 : Covered false ⟨84,100,102,147,149⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_100_101_147_149 cover_0_84_101_102_147_149

theorem cover_0_84_100_102_146_149 : Covered false ⟨84,100,102,146,149⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_102_146_147 cover_0_84_100_102_147_149

theorem cover_0_84_98_102_146_149 : Covered false ⟨84,98,102,146,149⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_146_149 cover_0_84_100_102_146_149

theorem cover_0_84_98_100_149_150 : Covered false ⟨84,98,100,149,150⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_149_150 cover_0_84_99_100_149_150

theorem cover_0_84_98_100_150_152 : Covered false ⟨84,98,100,150,152⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_99_150_152 cover_0_84_99_100_150_152

theorem cover_0_84_98_100_149_152 : Covered false ⟨84,98,100,149,152⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_149_150 cover_0_84_98_100_150_152

theorem cover_0_84_100_102_149_152 : Covered false ⟨84,100,102,149,152⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_102_149_150 cover_0_84_100_102_150_152

theorem cover_0_84_98_102_149_152 : Covered false ⟨84,98,102,149,152⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_149_152 cover_0_84_100_102_149_152

theorem cover_0_84_98_102_146_152 : Covered false ⟨84,98,102,146,152⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_102_146_149 cover_0_84_98_102_149_152

theorem cover_0_84_98_100_152_155 : Covered false ⟨84,98,100,152,155⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_152_153 cover_0_84_98_100_153_155

theorem cover_0_84_100_102_152_155 : Covered false ⟨84,100,102,152,155⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_100_102_152_153 cover_0_84_100_102_153_155

theorem cover_0_84_98_102_152_155 : Covered false ⟨84,98,102,152,155⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_152_155 cover_0_84_100_102_152_155

theorem cover_0_84_98_100_155_158 : Covered false ⟨84,98,100,155,158⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_100_155_156 cover_0_84_98_100_156_158

theorem cover_0_84_100_102_155_158 : Covered false ⟨84,100,102,155,158⟩ :=
  covers_of_rejected (by decide +kernel)

theorem cover_0_84_98_102_155_158 : Covered false ⟨84,98,102,155,158⟩ :=
  covers_of_splitA (by decide +kernel) cover_0_84_98_100_155_158 cover_0_84_100_102_155_158

theorem cover_0_84_98_102_152_158 : Covered false ⟨84,98,102,152,158⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_102_152_155 cover_0_84_98_102_155_158

theorem cover_0_84_98_102_146_158 : Covered false ⟨84,98,102,146,158⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_102_146_152 cover_0_84_98_102_152_158

theorem cover_0_84_98_102_134_158 : Covered false ⟨84,98,102,134,158⟩ :=
  covers_of_splitB (by decide +kernel) cover_0_84_98_102_134_146 cover_0_84_98_102_146_158

theorem cover_1_84_102_103_134_135 : Covered true ⟨84,102,103,134,135⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_168_204_205_268_270 cover_1_168_205_206_268_270

theorem cover_1_84_102_103_135_136 : Covered true ⟨84,102,103,135,136⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_168_204_205_270_272 cover_1_168_205_206_270_272

theorem cover_1_84_102_103_134_136 : Covered true ⟨84,102,103,134,136⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_103_134_135 cover_1_84_102_103_135_136

theorem cover_1_84_103_104_134_135 : Covered true ⟨84,103,104,134,135⟩ :=
  covers_of_rejected (by decide +kernel)

theorem cover_1_84_103_104_134_136 : Covered true ⟨84,103,104,134,136⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_103_104_134_135 cover_1_84_103_104_135_136

theorem cover_1_84_102_104_134_136 : Covered true ⟨84,102,104,134,136⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_103_134_136 cover_1_84_103_104_134_136

theorem cover_1_84_102_103_136_137 : Covered true ⟨84,102,103,136,137⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_168_204_205_272_274 cover_1_168_205_206_272_274

theorem cover_1_84_102_103_137_138 : Covered true ⟨84,102,103,137,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_168_204_205_274_276 cover_1_168_205_206_274_276

theorem cover_1_84_102_103_136_138 : Covered true ⟨84,102,103,136,138⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_103_136_137 cover_1_84_102_103_137_138

theorem cover_1_84_102_104_136_138 : Covered true ⟨84,102,104,136,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_103_136_138 cover_1_84_103_104_136_138

theorem cover_1_84_102_104_134_138 : Covered true ⟨84,102,104,134,138⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_104_134_136 cover_1_84_102_104_136_138

theorem cover_1_84_104_106_134_136 : Covered true ⟨84,104,106,134,136⟩ :=
  covers_of_rejected (by decide +kernel)

theorem cover_1_84_104_106_136_138 : Covered true ⟨84,104,106,136,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_104_105_136_138 cover_1_84_105_106_136_138

theorem cover_1_84_104_106_134_138 : Covered true ⟨84,104,106,134,138⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_104_106_134_136 cover_1_84_104_106_136_138

theorem cover_1_84_102_106_134_138 : Covered true ⟨84,102,106,134,138⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_104_134_138 cover_1_84_104_106_134_138

theorem cover_1_84_102_103_138_139 : Covered true ⟨84,102,103,138,139⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_168_204_205_276_278 cover_1_168_205_206_276_278

theorem cover_1_84_102_103_138_140 : Covered true ⟨84,102,103,138,140⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_103_138_139 cover_1_84_102_103_139_140

theorem cover_1_84_102_104_138_140 : Covered true ⟨84,102,104,138,140⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_103_138_140 cover_1_84_103_104_138_140

theorem cover_1_84_102_104_140_142 : Covered true ⟨84,102,104,140,142⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_103_140_142 cover_1_84_103_104_140_142

theorem cover_1_84_102_104_138_142 : Covered true ⟨84,102,104,138,142⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_104_138_140 cover_1_84_102_104_140_142

theorem cover_1_84_104_106_138_142 : Covered true ⟨84,104,106,138,142⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_104_106_138_140 cover_1_84_104_106_140_142

theorem cover_1_84_102_106_138_142 : Covered true ⟨84,102,106,138,142⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_104_138_142 cover_1_84_104_106_138_142

theorem cover_1_84_102_106_134_142 : Covered true ⟨84,102,106,134,142⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_106_134_138 cover_1_84_102_106_138_142

theorem cover_1_84_102_104_142_146 : Covered true ⟨84,102,104,142,146⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_104_142_144 cover_1_84_102_104_144_146

theorem cover_1_84_104_106_142_146 : Covered true ⟨84,104,106,142,146⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_104_106_142_144 cover_1_84_104_106_144_146

theorem cover_1_84_102_106_142_146 : Covered true ⟨84,102,106,142,146⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_104_142_146 cover_1_84_104_106_142_146

theorem cover_1_84_102_104_146_150 : Covered true ⟨84,102,104,146,150⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_104_146_148 cover_1_84_102_104_148_150

theorem cover_1_84_104_106_146_150 : Covered true ⟨84,104,106,146,150⟩ :=
  covers_of_rejected (by decide +kernel)

theorem cover_1_84_102_106_146_150 : Covered true ⟨84,102,106,146,150⟩ :=
  covers_of_splitA (by decide +kernel) cover_1_84_102_104_146_150 cover_1_84_104_106_146_150

theorem cover_1_84_102_106_142_150 : Covered true ⟨84,102,106,142,150⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_106_142_146 cover_1_84_102_106_146_150

theorem cover_1_84_102_106_134_150 : Covered true ⟨84,102,106,134,150⟩ :=
  covers_of_splitB (by decide +kernel) cover_1_84_102_106_134_142 cover_1_84_102_106_142_150

theorem low_boxes : Covered false ⟨84,98,102,134,158⟩ := cover_0_84_98_102_134_158

theorem middle_boxes : Covered true ⟨84,102,106,134,150⟩ := cover_1_84_102_106_134_150

end JSP000299.S8.ThreeLayerBoxes
