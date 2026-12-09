import JSP000299.Certificates.FastSparseBlocks
import JSP000299.Certificates.CentralSparseFamilyRaw

/-!
True central layer-four grid box `(a,m,H)=(134,148,144)`
(`sparse`) from the pinned proof. Physical prefix coordinate `i` is
`F(37/9-i/H)`. The indices are compressed to the positive-weight support.

This file certifies the numerical implication, not the admissibility of its
physical rows. Each positive-weight row cites the original replay source line.
-/

namespace JSP000299.Certificates.CentralSparseH144A134M148

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def originalIndex : Fin 333 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 190, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 294, 324, 326, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443]

def cert : SparseDual 332 333 where
  rows := ![
    [(0, 1), (1, (-1))], -- L125: unit-step density capacity
    [(1, 1), (2, (-1))], -- L125: unit-step density capacity
    [(2, 1), (3, (-1))], -- L125: unit-step density capacity
    [(3, 1), (4, (-1))], -- L125: unit-step density capacity
    [(4, 1), (5, (-1))], -- L125: unit-step density capacity
    [(5, 1), (6, (-1))], -- L125: unit-step density capacity
    [(6, 1), (7, (-1))], -- L125: unit-step density capacity
    [(7, 1), (8, (-1))], -- L125: unit-step density capacity
    [(8, 1), (9, (-1))], -- L125: unit-step density capacity
    [(9, 1), (10, (-1))], -- L125: unit-step density capacity
    [(10, 1), (11, (-1))], -- L125: unit-step density capacity
    [(11, 1), (12, (-1))], -- L125: unit-step density capacity
    [(12, 1), (13, (-1))], -- L125: unit-step density capacity
    [(13, 1), (14, (-1))], -- L125: unit-step density capacity
    [(14, 1), (15, (-1))], -- L125: unit-step density capacity
    [(15, 1), (16, (-1))], -- L125: unit-step density capacity
    [(16, 1), (17, (-1))], -- L125: unit-step density capacity
    [(17, 1), (18, (-1))], -- L125: unit-step density capacity
    [(18, 1), (19, (-1))], -- L125: unit-step density capacity
    [(19, 1), (20, (-1))], -- L125: unit-step density capacity
    [(20, 1), (21, (-1))], -- L125: unit-step density capacity
    [(21, 1), (22, (-1))], -- L125: unit-step density capacity
    [(22, 1), (23, (-1))], -- L125: unit-step density capacity
    [(23, 1), (24, (-1))], -- L125: unit-step density capacity
    [(24, 1), (25, (-1))], -- L125: unit-step density capacity
    [(25, 1), (26, (-1))], -- L125: unit-step density capacity
    [(26, 1), (27, (-1))], -- L125: unit-step density capacity
    [(27, 1), (28, (-1))], -- L125: unit-step density capacity
    [(28, 1), (29, (-1))], -- L125: unit-step density capacity
    [(29, 1), (30, (-1))], -- L125: unit-step density capacity
    [(30, 1), (31, (-1))], -- L125: unit-step density capacity
    [(31, 1), (32, (-1))], -- L125: unit-step density capacity
    [(32, 1), (33, (-1))], -- L125: unit-step density capacity
    [(33, 1), (34, (-1))], -- L125: unit-step density capacity
    [(34, 1), (35, (-1))], -- L125: unit-step density capacity
    [(35, 1), (36, (-1))], -- L125: unit-step density capacity
    [(36, 1), (37, (-1))], -- L125: unit-step density capacity
    [(37, 1), (38, (-1))], -- L125: unit-step density capacity
    [(38, 1), (39, (-1))], -- L125: unit-step density capacity
    [(39, 1), (40, (-1))], -- L125: unit-step density capacity
    [(42, (-1)), (43, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(43, (-1)), (44, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(44, (-1)), (45, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(45, (-1)), (46, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(46, (-1)), (47, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(47, (-1)), (48, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(48, (-1)), (49, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(49, (-1)), (50, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(50, (-1)), (51, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(51, (-1)), (52, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(52, 1), (53, (-1))], -- L149: true Lev forbidden slice
    [(53, 1), (54, (-1))], -- L149: true Lev forbidden slice
    [(54, 1), (55, (-1))], -- L149: true Lev forbidden slice
    [(55, 1), (56, (-1))], -- L149: true Lev forbidden slice
    [(56, 1), (57, (-1))], -- L149: true Lev forbidden slice
    [(57, 1), (58, (-1))], -- L149: true Lev forbidden slice
    [(58, 1), (59, (-1))], -- L149: true Lev forbidden slice
    [(59, 1), (60, (-1))], -- L149: true Lev forbidden slice
    [(60, 1), (61, (-1))], -- L149: true Lev forbidden slice
    [(61, 1), (62, (-1))], -- L149: true Lev forbidden slice
    [(62, 1), (63, (-1))], -- L149: true Lev forbidden slice
    [(63, 1), (64, (-1))], -- L149: true Lev forbidden slice
    [(64, 1), (65, (-1))], -- L149: true Lev forbidden slice
    [(65, 1), (66, (-1))], -- L149: true Lev forbidden slice
    [(66, 1), (67, (-1))], -- L149: true Lev forbidden slice
    [(67, 1), (68, (-1))], -- L149: true Lev forbidden slice
    [(68, 1), (69, (-1))], -- L149: true Lev forbidden slice
    [(69, 1), (70, (-1))], -- L149: true Lev forbidden slice
    [(70, 1), (71, (-1))], -- L149: true Lev forbidden slice
    [(71, 1), (72, (-1))], -- L149: true Lev forbidden slice
    [(72, 1), (73, (-1))], -- L149: true Lev forbidden slice
    [(73, 1), (74, (-1))], -- L149: true Lev forbidden slice
    [(74, 1), (75, (-1))], -- L149: true Lev forbidden slice
    [(75, 1), (76, (-1))], -- L149: true Lev forbidden slice
    [(76, 1), (77, (-1))], -- L149: true Lev forbidden slice
    [(77, 1), (78, (-1))], -- L149: true Lev forbidden slice
    [(78, 1), (79, (-1))], -- L149: true Lev forbidden slice
    [(79, 1), (80, (-1))], -- L149: true Lev forbidden slice
    [(80, 1), (81, (-1))], -- L149: true Lev forbidden slice
    [(81, 1), (82, (-1))], -- L149: true Lev forbidden slice
    [(82, 1), (83, (-1))], -- L149: true Lev forbidden slice
    [(83, 1), (84, (-1))], -- L149: true Lev forbidden slice
    [(84, 1), (85, (-1))], -- L149: true Lev forbidden slice
    [(85, 1), (86, (-1))], -- L149: true Lev forbidden slice
    [(86, 1), (87, (-1))], -- L149: true Lev forbidden slice
    [(87, 1), (88, (-1))], -- L149: true Lev forbidden slice
    [(88, 1), (89, (-1))], -- L149: true Lev forbidden slice
    [(89, 1), (90, (-1))], -- L149: true Lev forbidden slice
    [(90, 1), (91, (-1))], -- L149: true Lev forbidden slice
    [(91, 1), (92, (-1))], -- L149: true Lev forbidden slice
    [(92, 1), (93, (-1))], -- L149: true Lev forbidden slice
    [(93, 1), (94, (-1))], -- L149: true Lev forbidden slice
    [(94, 1), (95, (-1))], -- L149: true Lev forbidden slice
    [(95, 1), (96, (-1))], -- L149: true Lev forbidden slice
    [(96, 1), (97, (-1))], -- L149: true Lev forbidden slice
    [(97, 1), (98, (-1))], -- L149: true Lev forbidden slice
    [(98, 1), (99, (-1))], -- L149: true Lev forbidden slice
    [(99, 1), (100, (-1))], -- L149: true Lev forbidden slice
    [(100, 1), (101, (-1))], -- L149: true Lev forbidden slice
    [(101, 1), (102, (-1))], -- L149: true Lev forbidden slice
    [(102, 1), (103, (-1))], -- L149: true Lev forbidden slice
    [(103, 1), (104, (-1))], -- L149: true Lev forbidden slice
    [(104, 1), (105, (-1))], -- L149: true Lev forbidden slice
    [(105, 1), (106, (-1))], -- L149: true Lev forbidden slice
    [(106, (-1)), (107, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(107, (-1)), (108, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(108, (-1)), (109, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(109, (-1)), (110, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(110, (-1)), (111, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(111, (-1)), (112, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(112, (-1)), (113, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(113, (-1)), (114, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(114, (-1)), (115, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(115, (-1)), (116, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(116, (-1)), (117, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(117, (-1)), (118, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(118, (-1)), (119, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(119, (-1)), (120, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(122, (-1)), (123, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(123, (-1)), (124, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(124, (-1)), (125, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(125, (-1)), (126, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(126, (-1)), (127, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(127, (-1)), (128, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(128, (-1)), (129, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(129, (-1)), (130, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(130, (-1)), (131, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(131, (-1)), (132, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(132, (-1)), (133, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(133, (-1)), (134, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(134, (-1)), (135, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(135, (-1)), (136, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(136, (-1)), (137, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(137, (-1)), (138, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(138, (-1)), (139, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(139, (-1)), (140, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(140, (-1)), (141, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(141, (-1)), (142, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(142, (-1)), (143, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(143, (-1)), (144, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(144, (-1)), (145, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(145, (-1)), (146, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(146, (-1)), (147, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(147, (-1)), (148, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(148, (-1)), (149, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(149, (-1)), (150, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(150, (-1)), (151, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(151, (-1)), (152, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(152, (-1)), (153, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(153, (-1)), (154, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(154, (-1)), (155, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(155, (-1)), (156, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(156, (-1)), (157, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(157, (-1)), (158, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(158, (-1)), (159, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(159, (-1)), (160, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(160, (-1)), (161, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(161, (-1)), (162, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(162, (-1)), (163, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(163, (-1)), (164, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(164, (-1)), (165, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(165, (-1)), (166, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(166, (-1)), (167, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(167, (-1)), (168, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(168, (-1)), (169, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(169, (-1)), (170, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(170, (-1)), (171, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(171, (-1)), (172, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(172, (-1)), (173, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(173, (-1)), (174, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(174, (-1)), (175, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(175, (-1)), (176, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(176, (-1)), (177, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(177, (-1)), (178, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(178, 1), (179, (-1))], -- L149: true Lev forbidden slice
    [(179, 1), (180, (-1))], -- L149: true Lev forbidden slice
    [(180, 1), (181, (-1))], -- L149: true Lev forbidden slice
    [(181, 1), (182, (-1))], -- L149: true Lev forbidden slice
    [(182, 1), (183, (-1))], -- L149: true Lev forbidden slice
    [(183, 1), (184, (-1))], -- L149: true Lev forbidden slice
    [(184, 1), (185, (-1))], -- L149: true Lev forbidden slice
    [(185, 1), (186, (-1))], -- L149: true Lev forbidden slice
    [(186, 1), (187, (-1))], -- L149: true Lev forbidden slice
    [(187, 1), (188, (-1))], -- L149: true Lev forbidden slice
    [(188, 1), (189, (-1))], -- L149: true Lev forbidden slice
    [(189, 1), (190, (-1))], -- L149: true Lev forbidden slice
    [(190, 1), (191, (-1))], -- L149: true Lev forbidden slice
    [(191, 1), (192, (-1))], -- L149: true Lev forbidden slice
    [(192, 1), (193, (-1))], -- L149: true Lev forbidden slice
    [(193, 1), (194, (-1))], -- L149: true Lev forbidden slice
    [(194, 1), (195, (-1))], -- L149: true Lev forbidden slice
    [(195, 1), (196, (-1))], -- L149: true Lev forbidden slice
    [(196, 1), (197, (-1))], -- L149: true Lev forbidden slice
    [(197, 1), (198, (-1))], -- L149: true Lev forbidden slice
    [(198, 1), (199, (-1))], -- L149: true Lev forbidden slice
    [(199, 1), (200, (-1))], -- L149: true Lev forbidden slice
    [(200, 1), (201, (-1))], -- L149: true Lev forbidden slice
    [(201, 1), (202, (-1))], -- L149: true Lev forbidden slice
    [(202, 1), (203, (-1))], -- L149: true Lev forbidden slice
    [(203, 1), (204, (-1))], -- L149: true Lev forbidden slice
    [(204, 1), (205, (-1))], -- L149: true Lev forbidden slice
    [(205, 1), (206, (-1))], -- L149: true Lev forbidden slice
    [(206, 1), (207, (-1))], -- L149: true Lev forbidden slice
    [(207, 1), (208, (-1))], -- L149: true Lev forbidden slice
    [(208, 1), (209, (-1))], -- L149: true Lev forbidden slice
    [(209, 1), (210, (-1))], -- L149: true Lev forbidden slice
    [(210, 1), (211, (-1))], -- L149: true Lev forbidden slice
    [(211, 1), (212, (-1))], -- L149: true Lev forbidden slice
    [(212, 1), (213, (-1))], -- L149: true Lev forbidden slice
    [(213, 1), (214, (-1))], -- L149: true Lev forbidden slice
    [(214, 1), (215, (-1))], -- L149: true Lev forbidden slice
    [(215, 1), (216, (-1))], -- L149: true Lev forbidden slice
    [(216, 1), (217, (-1))], -- L149: true Lev forbidden slice
    [(217, 1), (218, (-1))], -- L149: true Lev forbidden slice
    [(222, 1), (223, (-1))], -- L149: true Lev forbidden slice
    [(223, 1), (224, (-1))], -- L149: true Lev forbidden slice
    [(224, 1), (225, (-1))], -- L149: true Lev forbidden slice
    [(225, 1), (226, (-1))], -- L149: true Lev forbidden slice
    [(226, 1), (227, (-1))], -- L149: true Lev forbidden slice
    [(227, 1), (228, (-1))], -- L149: true Lev forbidden slice
    [(228, 1), (229, (-1))], -- L149: true Lev forbidden slice
    [(229, 1), (230, (-1))], -- L149: true Lev forbidden slice
    [(230, 1), (231, (-1))], -- L149: true Lev forbidden slice
    [(231, 1), (232, (-1))], -- L149: true Lev forbidden slice
    [(232, 1), (233, (-1))], -- L149: true Lev forbidden slice
    [(233, 1), (234, (-1))], -- L149: true Lev forbidden slice
    [(234, 1), (235, (-1))], -- L149: true Lev forbidden slice
    [(235, 1), (236, (-1))], -- L149: true Lev forbidden slice
    [(236, 1), (237, (-1))], -- L149: true Lev forbidden slice
    [(237, 1), (238, (-1))], -- L149: true Lev forbidden slice
    [(238, 1), (239, (-1))], -- L149: true Lev forbidden slice
    [(239, 1), (240, (-1))], -- L149: true Lev forbidden slice
    [(240, 1), (241, (-1))], -- L149: true Lev forbidden slice
    [(241, 1), (242, (-1))], -- L149: true Lev forbidden slice
    [(242, 1), (243, (-1))], -- L149: true Lev forbidden slice
    [(243, 1), (244, (-1))], -- L149: true Lev forbidden slice
    [(244, 1), (245, (-1))], -- L149: true Lev forbidden slice
    [(245, 1), (246, (-1))], -- L149: true Lev forbidden slice
    [(246, 1), (247, (-1))], -- L149: true Lev forbidden slice
    [(247, 1), (248, (-1))], -- L149: true Lev forbidden slice
    [(248, 1), (249, (-1))], -- L149: true Lev forbidden slice
    [(249, 1), (250, (-1))], -- L149: true Lev forbidden slice
    [(250, 1), (251, (-1))], -- L149: true Lev forbidden slice
    [(251, 1), (252, (-1))], -- L149: true Lev forbidden slice
    [(252, 1), (253, (-1))], -- L149: true Lev forbidden slice
    [(253, 1), (254, (-1))], -- L149: true Lev forbidden slice
    [(254, 1), (255, (-1))], -- L149: true Lev forbidden slice
    [(255, 1), (256, (-1))], -- L149: true Lev forbidden slice
    [(256, 1), (257, (-1))], -- L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(257, 1), (258, (-1))], -- L149: true Lev forbidden slice
    [(258, 1), (259, (-1))], -- L149: true Lev forbidden slice
    [(259, 1), (260, (-1))], -- L149: true Lev forbidden slice
    [(260, 1), (261, (-1))], -- L149: true Lev forbidden slice
    [(261, 1), (262, (-1))], -- L149: true Lev forbidden slice
    [(262, 1), (263, (-1))], -- L149: true Lev forbidden slice
    [(263, 1), (264, (-1))], -- L149: true Lev forbidden slice
    [(264, 1), (265, (-1))], -- L149: true Lev forbidden slice
    [(265, 1), (266, (-1))], -- L149: true Lev forbidden slice
    [(266, 1), (267, (-1))], -- L149: true Lev forbidden slice
    [(267, 1), (268, (-1))], -- L149: true Lev forbidden slice
    [(268, 1), (269, (-1))], -- L149: true Lev forbidden slice
    [(269, 1), (270, (-1))], -- L149: true Lev forbidden slice
    [(270, 1), (271, (-1))], -- L149: true Lev forbidden slice
    [(271, 1), (272, (-1))], -- L149: true Lev forbidden slice
    [(272, 1), (273, (-1))], -- L149: true Lev forbidden slice
    [(273, 1), (274, (-1))], -- L149: true Lev forbidden slice
    [(274, 1), (275, (-1))], -- L149: true Lev forbidden slice
    [(275, 1), (276, (-1))], -- L149: true Lev forbidden slice
    [(276, 1), (277, (-1))], -- L149: true Lev forbidden slice
    [(277, 1), (278, (-1))], -- L149: true Lev forbidden slice
    [(278, 1), (279, (-1))], -- L149: true Lev forbidden slice
    [(279, 1), (280, (-1))], -- L149: true Lev forbidden slice
    [(280, 1), (281, (-1))], -- L149: true Lev forbidden slice
    [(281, 1), (282, (-1))], -- L149: true Lev forbidden slice
    [(282, 1), (283, (-1))], -- L149: true Lev forbidden slice
    [(283, 1), (284, (-1))], -- L149: true Lev forbidden slice
    [(284, 1), (285, (-1))], -- L149: true Lev forbidden slice
    [(285, 1), (286, (-1))], -- L149: true Lev forbidden slice
    [(286, 1), (287, (-1))], -- L149: true Lev forbidden slice
    [(287, 1), (288, (-1))], -- L149: true Lev forbidden slice
    [(288, 1), (289, (-1))], -- L149: true Lev forbidden slice
    [(289, 1), (290, (-1))], -- L149: true Lev forbidden slice
    [(290, 1), (291, (-1))], -- L149: true Lev forbidden slice
    [(291, 1), (292, (-1))], -- L149: true Lev forbidden slice
    [(292, 1), (293, (-1))], -- L149: true Lev forbidden slice
    [(293, 1), (294, (-1))], -- L149: true Lev forbidden slice
    [(294, 1), (295, (-1))], -- L149: true Lev forbidden slice
    [(295, 1), (296, (-1))], -- L149: true Lev forbidden slice
    [(296, 1), (297, (-1))], -- L149: true Lev forbidden slice
    [(297, 1), (298, (-1))], -- L149: true Lev forbidden slice
    [(298, 1), (299, (-1))], -- L149: true Lev forbidden slice
    [(299, (-1)), (300, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(299, 1)], -- L151: sparse early mass bound from oriented folds
    [(300, (-1)), (301, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(301, (-1)), (302, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(302, (-1)), (303, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(303, (-1)), (304, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(304, (-1)), (305, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(305, (-1)), (306, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(306, (-1)), (307, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(307, (-1)), (308, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(308, (-1)), (309, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(309, (-1)), (310, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(310, (-1)), (311, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(311, (-1)), (312, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(312, (-1)), (313, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(313, (-1)), (314, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(314, (-1)), (315, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(315, (-1)), (316, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(317, 1), (318, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(318, 1), (319, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(319, 1), (320, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(320, 1), (321, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(321, 1), (322, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(322, 1), (323, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(323, 1), (324, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(324, 1), (325, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(325, 1), (326, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(326, 1), (327, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(327, 1), (328, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(328, 1), (329, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(329, 1), (330, (-1))], -- L133: earliest-prefix maximum gap
    [(330, 1), (331, (-1))], -- L133: earliest-prefix maximum gap
    [(331, 1), (332, (-1))], -- L133: earliest-prefix maximum gap
    [(219, (-1)), (220, 1), (299, 1), (332, 1)], -- L168: physical selected-sumset growth
    [(38, 1), (40, 1), (52, (-2))], -- L238: real-anchor target reflection
    [(0, 1), (4, 1), (116, (-1)), (120, (-1)), (219, 1), (317, (-1))], -- L275: true-modulus target window tuple
    [(41, 1), (96, 1), (110, 1), (121, (-1)), (178, (-1)), (192, (-1))], -- L275: true-modulus target window tuple
    [(104, 1), (122, 1), (186, (-1)), (218, 2), (221, (-1)), (316, (-2))], -- L275: true-modulus target window tuple
    [(42, 1), (82, 1), (120, 1), (124, (-1)), (164, (-1)), (202, (-1))], -- L275: true-modulus target window tuple
    [(41, (-1)), (42, 1), (221, 1), (222, (-1))], -- L250: long-step true-modulus Apéry monotonicity
    [(106, 1), (121, 1), (188, (-1)), (218, 2), (220, (-1)), (316, (-2))] -- L275: true-modulus target window tuple
    ]
  rhs := ![(1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (281/2970), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (2/9), (15/16), (15/16), (15/16), (15/16), 0, (15/16)]
  weight := ![(5/6), (5/6), (5/6), (5/6), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (1/3), (1/3), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (4/9), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (7/18), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (2/9), (1/18), (1/18), (1/9), (1/9), (1/9), (1/9), (5/18), (5/18), (5/18), (5/18), (5/18), (5/18), (1/9), (1/9), (1/9), (1/9), (1/6), (1/6), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/18), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (1/9), (5/18), (5/18), (4/9), (4/9), (4/9), (4/9), (11/18), (11/18), (11/18), (11/18), (11/18), (11/18), (11/18), (11/18), (11/18), (11/18), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (2/3), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/3), (1/6), (1/6), (1/6), (1/18), (1/6), (1/6)]
  objective := fun i => if i = 0 then 1 else 0
  cap := 37/9

def part0 : List (Fin 332) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
def cv0 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (24, (-2/3))]

def part1 : List (Fin 332) := [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
def cv1 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (50, (2/9))]

def part2 : List (Fin 332) := [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71]
def cv2 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (74, (-4/9))]

def part3 : List (Fin 332) := [72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95]
def cv3 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (98, (-2/9))]

def part4 : List (Fin 332) := [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119]
def cv4 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/6))]

def part5 : List (Fin 332) := [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143]
def cv5 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (148, (1/9))]

def part6 : List (Fin 332) := [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167]
def cv6 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (164, (1/18)), (172, (1/18))]

def part7 : List (Fin 332) := [168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191]
def cv7 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (164, (1/18)), (178, (1/6)), (186, (1/6)), (188, (1/6)), (192, (1/6)), (196, (-11/18))]

def part8 : List (Fin 332) := [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215]
def cv8 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (164, (1/18)), (178, (1/6)), (186, (1/6)), (188, (1/6)), (192, (1/6)), (202, (1/18)), (218, (-2/3)), (222, (1/6)), (224, (-1/6))]

def part9 : List (Fin 332) := [216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239]
def cv9 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (164, (1/18)), (178, (1/6)), (186, (1/6)), (188, (1/6)), (192, (1/6)), (202, (1/18)), (218, (-2/3)), (222, (1/6)), (248, (-1/6))]

def part10 : List (Fin 332) := [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263]
def cv10 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (164, (1/18)), (178, (1/6)), (186, (1/6)), (188, (1/6)), (192, (1/6)), (202, (1/18)), (218, (-2/3)), (222, (1/6)), (272, (-1/6))]

def part11 : List (Fin 332) := [264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287]
def cv11 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (164, (1/18)), (178, (1/6)), (186, (1/6)), (188, (1/6)), (192, (1/6)), (202, (1/18)), (218, (-2/3)), (222, (1/6)), (296, (-1/6))]

def part12 : List (Fin 332) := [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311]
def cv12 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (5/6)), (4, (-1/6)), (38, (-1/3)), (40, (-1/3)), (42, (-2/9)), (52, (2/3)), (82, (-1/18)), (96, (-1/6)), (104, (-1/6)), (106, (-1/6)), (110, (-1/6)), (116, (1/6)), (120, (1/9)), (122, (-1/6)), (124, (1/18)), (164, (1/18)), (178, (1/6)), (186, (1/6)), (188, (1/6)), (192, (1/6)), (202, (1/18)), (218, (-2/3)), (222, (1/6)), (299, (-1/6)), (316, (2/3)), (317, (1/6)), (320, (-1/6))]

def part13 : List (Fin 332) := [312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331]
def cv13 : Vector ℚ 333 := SparseTerms.addTerms (Vector.replicate 333 0) [(0, (1))]

end JSP000299.Certificates.CentralSparseH144A134M148
