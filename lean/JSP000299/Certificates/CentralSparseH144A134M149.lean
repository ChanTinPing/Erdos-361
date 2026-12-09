import JSP000299.Certificates.FastSparse
import JSP000299.Certificates.CentralSparseFamilyRaw

/-!
True central layer-four grid box `(a,m,H)=(134,149,144)`
(`sparse`) from the pinned proof. Physical prefix coordinate `i` is
`F(37/9-i/H)`. The indices are compressed to the positive-weight support.

This file certifies the numerical implication, not the admissibility of its
physical rows. Each positive-weight row cites the original replay source line.
-/

namespace JSP000299.Certificates.CentralSparseH144A134M149

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def originalIndex : Fin 294 → ℕ := ![0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 54, 56, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 149, 180, 188, 189, 190, 192, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 298, 324, 326, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432]

def cert : SparseDual 293 294 where
  rows := ![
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
    [(40, 1), (41, (-1))], -- L125: unit-step density capacity
    [(45, (-1)), (46, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(46, (-1)), (47, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(47, (-1)), (48, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(48, (-1)), (49, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(49, (-1)), (50, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(50, (-1)), (51, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(51, (-1)), (52, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(52, (-1)), (53, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(53, (-1)), (54, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(54, (-1)), (55, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(55, (-1)), (56, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(56, (-1)), (57, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(57, (-1)), (58, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(58, (-1)), (59, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(59, (-1)), (60, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(60, (-1)), (61, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(61, (-1)), (62, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(62, (-1)), (63, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(63, (-1)), (64, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(64, (-1)), (65, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(65, (-1)), (66, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(66, (-1)), (67, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(67, (-1)), (68, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(68, (-1)), (69, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(69, (-1)), (70, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(70, (-1)), (71, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(71, (-1)), (72, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(72, (-1)), (73, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(73, (-1)), (74, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(74, (-1)), (75, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(75, (-1)), (76, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(76, (-1)), (77, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(77, (-1)), (78, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(78, (-1)), (79, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(79, (-1)), (80, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(80, (-1)), (81, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(81, (-1)), (82, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(82, (-1)), (83, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(83, (-1)), (84, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(84, (-1)), (85, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(85, 1), (86, (-1))], -- L149: true Lev forbidden slice
    [(86, 1), (87, (-1))], -- L149: true Lev forbidden slice
    [(91, 1), (92, (-1))], -- L125: unit-step density capacity
    [(95, (-1)), (96, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(96, (-1)), (97, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(97, (-1)), (98, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(98, (-1)), (99, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(99, (-1)), (100, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(100, (-1)), (101, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(101, (-1)), (102, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(102, (-1)), (103, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(103, (-1)), (104, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(104, (-1)), (105, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(105, (-1)), (106, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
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
    [(120, (-1)), (121, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(121, (-1)), (122, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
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
    [(139, 1), (140, (-1))], -- L149: true Lev forbidden slice
    [(140, 1), (141, (-1))], -- L149: true Lev forbidden slice
    [(141, 1), (142, (-1))], -- L149: true Lev forbidden slice
    [(142, 1), (143, (-1))], -- L149: true Lev forbidden slice
    [(143, 1), (144, (-1))], -- L149: true Lev forbidden slice
    [(144, 1), (145, (-1))], -- L149: true Lev forbidden slice
    [(145, 1), (146, (-1))], -- L149: true Lev forbidden slice
    [(146, 1), (147, (-1))], -- L149: true Lev forbidden slice
    [(147, 1), (148, (-1))], -- L149: true Lev forbidden slice
    [(148, 1), (149, (-1))], -- L149: true Lev forbidden slice
    [(149, 1), (150, (-1))], -- L149: true Lev forbidden slice
    [(150, 1), (151, (-1))], -- L149: true Lev forbidden slice
    [(151, 1), (152, (-1))], -- L149: true Lev forbidden slice
    [(152, 1), (153, (-1))], -- L149: true Lev forbidden slice
    [(153, 1), (154, (-1))], -- L149: true Lev forbidden slice
    [(154, 1), (155, (-1))], -- L149: true Lev forbidden slice
    [(155, 1), (156, (-1))], -- L149: true Lev forbidden slice
    [(156, 1), (157, (-1))], -- L149: true Lev forbidden slice
    [(157, 1), (158, (-1))], -- L149: true Lev forbidden slice
    [(158, 1), (159, (-1))], -- L149: true Lev forbidden slice
    [(159, 1), (160, (-1))], -- L149: true Lev forbidden slice
    [(160, 1), (161, (-1))], -- L149: true Lev forbidden slice
    [(161, 1), (162, (-1))], -- L149: true Lev forbidden slice
    [(162, 1), (163, (-1))], -- L149: true Lev forbidden slice
    [(163, 1), (164, (-1))], -- L149: true Lev forbidden slice
    [(164, 1), (165, (-1))], -- L149: true Lev forbidden slice
    [(165, 1), (166, (-1))], -- L149: true Lev forbidden slice
    [(166, 1), (167, (-1))], -- L149: true Lev forbidden slice
    [(167, 1), (168, (-1))], -- L149: true Lev forbidden slice
    [(168, 1), (169, (-1))], -- L149: true Lev forbidden slice
    [(169, 1), (170, (-1))], -- L149: true Lev forbidden slice
    [(170, 1), (171, (-1))], -- L149: true Lev forbidden slice
    [(171, 1), (172, (-1))], -- L149: true Lev forbidden slice
    [(172, 1), (173, (-1))], -- L149: true Lev forbidden slice
    [(173, 1), (174, (-1))], -- L149: true Lev forbidden slice
    [(174, 1), (175, (-1))], -- L149: true Lev forbidden slice
    [(175, 1), (176, (-1))], -- L149: true Lev forbidden slice
    [(176, 1), (177, (-1))], -- L149: true Lev forbidden slice
    [(177, 1), (178, (-1))], -- L149: true Lev forbidden slice
    [(178, 1), (179, (-1))], -- L149: true Lev forbidden slice
    [(179, 1), (180, (-1))], -- L149: true Lev forbidden slice
    [(180, 1), (181, (-1))], -- L149: true Lev forbidden slice
    [(181, 1), (182, (-1))], -- L149: true Lev forbidden slice
    [(182, 1), (183, (-1))], -- L149: true Lev forbidden slice
    [(183, 1), (184, (-1))], -- L149: true Lev forbidden slice
    [(184, 1), (185, (-1))], -- L149: true Lev forbidden slice
    [(185, 1), (186, (-1))], -- L149: true Lev forbidden slice
    [(186, 1), (187, (-1))], -- L149: true Lev forbidden slice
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
    [(218, 1), (219, (-1))], -- L149: true Lev forbidden slice
    [(219, 1), (220, (-1))], -- L149: true Lev forbidden slice
    [(220, 1), (221, (-1))], -- L149: true Lev forbidden slice
    [(221, 1), (222, (-1))], -- L149: true Lev forbidden slice
    [(222, 1), (223, (-1))], -- L149: true Lev forbidden slice
    [(223, 1), (224, (-1))], -- L137: missing actual-modulus gap, L149: true Lev forbidden slice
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
    [(256, 1), (257, (-1))], -- L149: true Lev forbidden slice
    [(257, 1), (258, (-1))], -- L149: true Lev forbidden slice
    [(258, 1), (259, (-1))], -- L149: true Lev forbidden slice
    [(259, 1), (260, (-1))], -- L149: true Lev forbidden slice
    [(260, 1), (261, (-1))], -- L149: true Lev forbidden slice
    [(261, 1), (262, (-1))], -- L149: true Lev forbidden slice
    [(262, 1), (263, (-1))], -- L149: true Lev forbidden slice
    [(263, 1), (264, (-1))], -- L149: true Lev forbidden slice
    [(264, 1), (265, (-1))], -- L149: true Lev forbidden slice
    [(265, 1), (266, (-1))], -- L149: true Lev forbidden slice
    [(266, (-1)), (267, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(266, 1)], -- L151: sparse early mass bound from oriented folds
    [(267, (-1)), (268, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(268, (-1)), (269, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(269, (-1)), (270, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(270, (-1)), (271, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(271, (-1)), (272, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(272, (-1)), (273, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(273, (-1)), (274, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(274, (-1)), (275, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(275, (-1)), (276, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(276, (-1)), (277, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(277, (-1)), (278, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(278, (-1)), (279, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(279, (-1)), (280, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(280, (-1)), (281, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(281, (-1)), (282, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(282, (-1)), (283, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(283, (-1)), (284, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(284, (-1)), (285, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(285, (-1)), (286, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(286, (-1)), (287, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(287, (-1)), (288, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(288, (-1)), (289, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(289, (-1)), (290, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(290, (-1)), (291, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(291, (-1)), (292, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(292, (-1)), (293, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(42, 1), (79, 2), (90, (-1)), (161, (-2))], -- L275: true-modulus target window tuple
    [(5, 1), (42, (-1)), (45, 1), (81, (-1))], -- L238: real-anchor target reflection
    [(75, 1), (93, 1), (157, (-1)), (187, 2), (189, (-1)), (283, (-2))], -- L275: true-modulus target window tuple
    [(0, 1), (1, (-1)), (87, 1), (88, (-1))], -- L238: real-anchor target reflection
    [(90, 1), (91, 1), (94, (-1)), (95, (-1))], -- L238: real-anchor target reflection
    [(44, 1), (59, 1), (88, 1), (93, (-1)), (141, (-1)), (171, (-1))], -- L275: true-modulus target window tuple
    [(0, 1), (89, 1), (188, (-2))], -- L275: true-modulus target window tuple
    [(0, 2), (89, (-2)), (182, 1), (293, (-1))], -- L275: true-modulus target window tuple
    [(43, (-1)), (80, 1), (189, 1), (258, (-1))], -- L250: long-step true-modulus Apéry monotonicity
    [(41, 1), (44, (-1)), (92, 1), (97, (-1))], -- L238: real-anchor target reflection
    [(43, 1), (57, 1), (88, 1), (91, (-1)), (139, (-1)), (171, (-1))], -- L275: true-modulus target window tuple
    [(73, 1), (94, 1), (155, (-1)), (187, 2), (190, (-1)), (283, (-2))], -- L275: true-modulus target window tuple
    [(90, 1), (92, (-1)), (190, 1), (191, (-1))], -- L238: real-anchor target reflection
    [(0, 2), (85, (-2)), (188, 1), (293, (-1))], -- L275: true-modulus target window tuple
    [(69, 1), (95, 1), (151, (-1)), (187, 2), (191, (-1)), (283, (-2))] -- L275: true-modulus target window tuple
    ]
  rhs := ![(1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), (1/144), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/144), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (281/2970), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (15/16), (19/72), (15/16), (1/36), (1/12), (15/16), (25/24), (25/24), 0, (1/12), (15/16), (15/16), (1/16), (15/16), (15/16)]
  weight := ![(17/155), (17/155), (17/155), (17/155), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/310), (17/155), (17/155), (51/310), (51/310), (51/310), (51/310), (51/310), (51/310), (51/310), (51/310), (51/310), (51/310), (181/620), (181/620), (181/620), (181/620), (99/310), (99/310), (58/155), (58/155), (58/155), (58/155), (15/31), (167/310), (15/31), (15/31), (15/31), (15/31), (17/155), (17/155), (17/620), (1/10), (1/10), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (7/155), (3/310), (3/310), (2/31), (2/31), (2/31), (2/31), (2/31), (2/31), (2/31), (2/31), (2/31), (2/31), (119/620), (119/620), (119/620), (119/620), (34/155), (34/155), (17/62), (17/62), (17/62), (17/62), (119/310), (119/310), (119/310), (119/310), (119/310), (119/310), (119/310), (119/310), (119/310), (119/310), (153/310), (153/310), (153/310), (153/310), (153/310), (153/310), (153/310), (153/310), (153/310), (153/310), (153/310), (13/31), (13/31), (13/31), (13/31), (13/31), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (24/155), (13/62), (13/62), (13/62), (13/62), (13/62), (13/62), (13/62), (13/62), (49/62), 1, (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (49/62), (23/62), (23/62), (23/62), (23/62), (23/62), (23/62), (23/62), (23/62), (23/62), (23/62), (17/310), (17/310), (17/310), (17/155), (17/620), (17/310), (23/155), (23/310), (17/310), (17/310), (17/310), (17/620), (17/620), (46/155), (79/620)]
  objective := fun i => if i = 0 then 1 else 0
  cap := 37/9

theorem verified : cert.asAffine.Verified ((1470959/1473120) : ℚ) := by
  apply cert.verify_fast
  · decide +kernel
  · decide +kernel

theorem conditional (x : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ x (originalIndex i)) (hc : ∀ i, x (originalIndex i) ≤ cert.cap)
    (hr : ∀ j, SparseTerms.value (x ∘ originalIndex) (cert.rows j) ≤ cert.rhs j) :
    x 0 ≤ ((1470959/1473120) : ℚ) := by
  simpa only [show originalIndex (0 : Fin 294) = 0 from rfl, Function.comp_apply] using
    cert.soundAt (i := 0) (by intro; rfl) verified ⟨hn, hc, hr⟩

end JSP000299.Certificates.CentralSparseH144A134M149

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

open Filter Topology

namespace JSP000299.Certificates.CentralSparseH144A134M149

theorem physical (F : ℝ→ℝ) (sP : CentralSparseBox F ((67)/72 : ℝ) ((15)/16 : ℝ) ((149)/144 : ℝ) ((25)/24 : ℝ)) :
    F (37/9 : ℝ) ≤ ((1470959)/1473120 : ℚ) := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  have hn (i : Fin 294) : 0≤p (originalIndex i) := h.nonneg _
  have hc (i : Fin 294) : p (originalIndex i) ≤ (cert.cap:ℝ) := by
    have hh := h.cap ((37/9:ℝ) - (↑(originalIndex i):ℝ)/144)
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    simpa [p,prefixAt,cert] using hh
  have hr (j : Fin 293) : SparseTerms.value (p ∘ originalIndex) (cert.rows j) ≤ cert.rhs j := by
    fin_cases j
    · change (((1 : ℚ)) : ℝ) * p 4 + ((((-1 : ℚ)) : ℝ) * p 5 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((587)/144 : ℝ) ((49)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 5 + ((((-1 : ℚ)) : ℝ) * p 6 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((293)/72 : ℝ) ((587)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 6 + ((((-1 : ℚ)) : ℝ) * p 7 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((65)/16 : ℝ) ((293)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 7 + ((((-1 : ℚ)) : ℝ) * p 8 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((73)/18 : ℝ) ((65)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 8 + ((((-1 : ℚ)) : ℝ) * p 9 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((583)/144 : ℝ) ((73)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 9 + ((((-1 : ℚ)) : ℝ) * p 10 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((97)/24 : ℝ) ((583)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 10 + ((((-1 : ℚ)) : ℝ) * p 11 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((581)/144 : ℝ) ((97)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 11 + ((((-1 : ℚ)) : ℝ) * p 12 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((145)/36 : ℝ) ((581)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 12 + ((((-1 : ℚ)) : ℝ) * p 13 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((193)/48 : ℝ) ((145)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 13 + ((((-1 : ℚ)) : ℝ) * p 14 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((289)/72 : ℝ) ((193)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 14 + ((((-1 : ℚ)) : ℝ) * p 15 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((577)/144 : ℝ) ((289)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 15 + ((((-1 : ℚ)) : ℝ) * p 16 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit (4 : ℝ) ((577)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 16 + ((((-1 : ℚ)) : ℝ) * p 17 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((575)/144 : ℝ) (4 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 17 + ((((-1 : ℚ)) : ℝ) * p 18 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((287)/72 : ℝ) ((575)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 18 + ((((-1 : ℚ)) : ℝ) * p 19 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((191)/48 : ℝ) ((287)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 19 + ((((-1 : ℚ)) : ℝ) * p 20 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((143)/36 : ℝ) ((191)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 20 + ((((-1 : ℚ)) : ℝ) * p 21 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((571)/144 : ℝ) ((143)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 21 + ((((-1 : ℚ)) : ℝ) * p 22 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((95)/24 : ℝ) ((571)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 22 + ((((-1 : ℚ)) : ℝ) * p 23 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((569)/144 : ℝ) ((95)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 23 + ((((-1 : ℚ)) : ℝ) * p 24 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((71)/18 : ℝ) ((569)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 24 + ((((-1 : ℚ)) : ℝ) * p 25 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((63)/16 : ℝ) ((71)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 25 + ((((-1 : ℚ)) : ℝ) * p 26 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((283)/72 : ℝ) ((63)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 26 + ((((-1 : ℚ)) : ℝ) * p 27 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((565)/144 : ℝ) ((283)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 27 + ((((-1 : ℚ)) : ℝ) * p 28 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((47)/12 : ℝ) ((565)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 28 + ((((-1 : ℚ)) : ℝ) * p 29 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((563)/144 : ℝ) ((47)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 29 + ((((-1 : ℚ)) : ℝ) * p 30 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((281)/72 : ℝ) ((563)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 30 + ((((-1 : ℚ)) : ℝ) * p 31 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((187)/48 : ℝ) ((281)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 31 + ((((-1 : ℚ)) : ℝ) * p 32 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((35)/9 : ℝ) ((187)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 32 + ((((-1 : ℚ)) : ℝ) * p 33 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((559)/144 : ℝ) ((35)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 33 + ((((-1 : ℚ)) : ℝ) * p 34 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((31)/8 : ℝ) ((559)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 34 + ((((-1 : ℚ)) : ℝ) * p 35 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((557)/144 : ℝ) ((31)/8 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 35 + ((((-1 : ℚ)) : ℝ) * p 36 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((139)/36 : ℝ) ((557)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 36 + ((((-1 : ℚ)) : ℝ) * p 37 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((185)/48 : ℝ) ((139)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 37 + ((((-1 : ℚ)) : ℝ) * p 38 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((277)/72 : ℝ) ((185)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 38 + ((((-1 : ℚ)) : ℝ) * p 39 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((553)/144 : ℝ) ((277)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 39 + ((((-1 : ℚ)) : ℝ) * p 40 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((23)/6 : ℝ) ((553)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 40 + ((((-1 : ℚ)) : ℝ) * p 41 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((551)/144 : ℝ) ((23)/6 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 41 + ((((-1 : ℚ)) : ℝ) * p 42 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((275)/72 : ℝ) ((551)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 42 + ((((-1 : ℚ)) : ℝ) * p 43 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((61)/16 : ℝ) ((275)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 43 + ((((-1 : ℚ)) : ℝ) * p 44 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((137)/36 : ℝ) ((61)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 94 + ((((1 : ℚ)) : ℝ) * p 95 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((497)/144 : ℝ) ≤ ((83)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 95 + ((((1 : ℚ)) : ℝ) * p 96 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((31)/9 : ℝ) ≤ ((497)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 96 + ((((1 : ℚ)) : ℝ) * p 97 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((55)/16 : ℝ) ≤ ((31)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 97 + ((((1 : ℚ)) : ℝ) * p 98 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((247)/72 : ℝ) ≤ ((55)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 98 + ((((1 : ℚ)) : ℝ) * p 99 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((493)/144 : ℝ) ≤ ((247)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 99 + ((((1 : ℚ)) : ℝ) * p 100 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((41)/12 : ℝ) ≤ ((493)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 100 + ((((1 : ℚ)) : ℝ) * p 101 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((491)/144 : ℝ) ≤ ((41)/12 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 101 + ((((1 : ℚ)) : ℝ) * p 102 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((245)/72 : ℝ) ≤ ((491)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 102 + ((((1 : ℚ)) : ℝ) * p 103 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((163)/48 : ℝ) ≤ ((245)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 103 + ((((1 : ℚ)) : ℝ) * p 104 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((61)/18 : ℝ) ≤ ((163)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 104 + ((((1 : ℚ)) : ℝ) * p 105 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((487)/144 : ℝ) ≤ ((61)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 105 + ((((1 : ℚ)) : ℝ) * p 106 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((27)/8 : ℝ) ≤ ((487)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 106 + ((((1 : ℚ)) : ℝ) * p 107 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((485)/144 : ℝ) ≤ ((27)/8 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 107 + ((((1 : ℚ)) : ℝ) * p 108 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((121)/36 : ℝ) ≤ ((485)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 108 + ((((1 : ℚ)) : ℝ) * p 109 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((161)/48 : ℝ) ≤ ((121)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 109 + ((((1 : ℚ)) : ℝ) * p 110 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((241)/72 : ℝ) ≤ ((161)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 110 + ((((1 : ℚ)) : ℝ) * p 111 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((481)/144 : ℝ) ≤ ((241)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 111 + ((((1 : ℚ)) : ℝ) * p 112 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((10)/3 : ℝ) ≤ ((481)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 112 + ((((1 : ℚ)) : ℝ) * p 113 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((479)/144 : ℝ) ≤ ((10)/3 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 113 + ((((1 : ℚ)) : ℝ) * p 114 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((239)/72 : ℝ) ≤ ((479)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 114 + ((((1 : ℚ)) : ℝ) * p 115 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((53)/16 : ℝ) ≤ ((239)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 115 + ((((1 : ℚ)) : ℝ) * p 116 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((119)/36 : ℝ) ≤ ((53)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 116 + ((((1 : ℚ)) : ℝ) * p 117 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((475)/144 : ℝ) ≤ ((119)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 117 + ((((1 : ℚ)) : ℝ) * p 118 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((79)/24 : ℝ) ≤ ((475)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 118 + ((((1 : ℚ)) : ℝ) * p 119 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((473)/144 : ℝ) ≤ ((79)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 119 + ((((1 : ℚ)) : ℝ) * p 120 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((59)/18 : ℝ) ≤ ((473)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 120 + ((((1 : ℚ)) : ℝ) * p 121 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((157)/48 : ℝ) ≤ ((59)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 121 + ((((1 : ℚ)) : ℝ) * p 122 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((235)/72 : ℝ) ≤ ((157)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 122 + ((((1 : ℚ)) : ℝ) * p 123 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((469)/144 : ℝ) ≤ ((235)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 123 + ((((1 : ℚ)) : ℝ) * p 124 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((13)/4 : ℝ) ≤ ((469)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 124 + ((((1 : ℚ)) : ℝ) * p 125 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((467)/144 : ℝ) ≤ ((13)/4 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 125 + ((((1 : ℚ)) : ℝ) * p 126 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((233)/72 : ℝ) ≤ ((467)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 126 + ((((1 : ℚ)) : ℝ) * p 127 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((155)/48 : ℝ) ≤ ((233)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 127 + ((((1 : ℚ)) : ℝ) * p 128 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((29)/9 : ℝ) ≤ ((155)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 128 + ((((1 : ℚ)) : ℝ) * p 129 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((463)/144 : ℝ) ≤ ((29)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 129 + ((((1 : ℚ)) : ℝ) * p 130 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((77)/24 : ℝ) ≤ ((463)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 130 + ((((1 : ℚ)) : ℝ) * p 131 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((461)/144 : ℝ) ≤ ((77)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 131 + ((((1 : ℚ)) : ℝ) * p 132 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((115)/36 : ℝ) ≤ ((461)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 132 + ((((1 : ℚ)) : ℝ) * p 133 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((51)/16 : ℝ) ≤ ((115)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 133 + ((((1 : ℚ)) : ℝ) * p 134 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((229)/72 : ℝ) ≤ ((51)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 134 + ((((-1 : ℚ)) : ℝ) * p 135 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((457)/144 : ℝ)) (t := ((229)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 135 + ((((-1 : ℚ)) : ℝ) * p 136 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((19)/6 : ℝ)) (t := ((457)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 188 + ((((-1 : ℚ)) : ℝ) * p 189 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((403)/144 : ℝ) ((101)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 196 + ((((1 : ℚ)) : ℝ) * p 197 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((395)/144 : ℝ) ≤ ((11)/4 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 197 + ((((1 : ℚ)) : ℝ) * p 198 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((197)/72 : ℝ) ≤ ((395)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 198 + ((((1 : ℚ)) : ℝ) * p 199 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((131)/48 : ℝ) ≤ ((197)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 199 + ((((1 : ℚ)) : ℝ) * p 200 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((49)/18 : ℝ) ≤ ((131)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 200 + ((((1 : ℚ)) : ℝ) * p 201 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((391)/144 : ℝ) ≤ ((49)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 201 + ((((1 : ℚ)) : ℝ) * p 202 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((65)/24 : ℝ) ≤ ((391)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 202 + ((((1 : ℚ)) : ℝ) * p 203 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((389)/144 : ℝ) ≤ ((65)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 203 + ((((1 : ℚ)) : ℝ) * p 204 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((97)/36 : ℝ) ≤ ((389)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 204 + ((((1 : ℚ)) : ℝ) * p 205 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((43)/16 : ℝ) ≤ ((97)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 205 + ((((1 : ℚ)) : ℝ) * p 206 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((193)/72 : ℝ) ≤ ((43)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 206 + ((((1 : ℚ)) : ℝ) * p 207 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((385)/144 : ℝ) ≤ ((193)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 207 + ((((1 : ℚ)) : ℝ) * p 208 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((8)/3 : ℝ) ≤ ((385)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 208 + ((((1 : ℚ)) : ℝ) * p 209 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((383)/144 : ℝ) ≤ ((8)/3 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 209 + ((((1 : ℚ)) : ℝ) * p 210 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((191)/72 : ℝ) ≤ ((383)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 210 + ((((1 : ℚ)) : ℝ) * p 211 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((127)/48 : ℝ) ≤ ((191)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 211 + ((((1 : ℚ)) : ℝ) * p 212 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((95)/36 : ℝ) ≤ ((127)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 212 + ((((1 : ℚ)) : ℝ) * p 213 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((379)/144 : ℝ) ≤ ((95)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 213 + ((((1 : ℚ)) : ℝ) * p 214 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((21)/8 : ℝ) ≤ ((379)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 214 + ((((1 : ℚ)) : ℝ) * p 215 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((377)/144 : ℝ) ≤ ((21)/8 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 215 + ((((1 : ℚ)) : ℝ) * p 216 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((47)/18 : ℝ) ≤ ((377)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 216 + ((((1 : ℚ)) : ℝ) * p 217 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((125)/48 : ℝ) ≤ ((47)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 217 + ((((1 : ℚ)) : ℝ) * p 218 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((187)/72 : ℝ) ≤ ((125)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 218 + ((((1 : ℚ)) : ℝ) * p 219 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((373)/144 : ℝ) ≤ ((187)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 219 + ((((1 : ℚ)) : ℝ) * p 220 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((31)/12 : ℝ) ≤ ((373)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 220 + ((((1 : ℚ)) : ℝ) * p 221 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((371)/144 : ℝ) ≤ ((31)/12 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 221 + ((((1 : ℚ)) : ℝ) * p 222 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((185)/72 : ℝ) ≤ ((371)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 222 + ((((1 : ℚ)) : ℝ) * p 223 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((41)/16 : ℝ) ≤ ((185)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 223 + ((((1 : ℚ)) : ℝ) * p 224 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((23)/9 : ℝ) ≤ ((41)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 224 + ((((1 : ℚ)) : ℝ) * p 225 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((367)/144 : ℝ) ≤ ((23)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 225 + ((((1 : ℚ)) : ℝ) * p 226 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((61)/24 : ℝ) ≤ ((367)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 226 + ((((1 : ℚ)) : ℝ) * p 227 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((365)/144 : ℝ) ≤ ((61)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 227 + ((((1 : ℚ)) : ℝ) * p 228 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((91)/36 : ℝ) ≤ ((365)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 228 + ((((1 : ℚ)) : ℝ) * p 229 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((121)/48 : ℝ) ≤ ((91)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 229 + ((((1 : ℚ)) : ℝ) * p 230 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((181)/72 : ℝ) ≤ ((121)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 230 + ((((1 : ℚ)) : ℝ) * p 231 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((361)/144 : ℝ) ≤ ((181)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 231 + ((((1 : ℚ)) : ℝ) * p 232 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((5)/2 : ℝ) ≤ ((361)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 232 + ((((1 : ℚ)) : ℝ) * p 233 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((359)/144 : ℝ) ≤ ((5)/2 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 233 + ((((1 : ℚ)) : ℝ) * p 234 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((179)/72 : ℝ) ≤ ((359)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 234 + ((((1 : ℚ)) : ℝ) * p 235 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((119)/48 : ℝ) ≤ ((179)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 235 + ((((1 : ℚ)) : ℝ) * p 236 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((89)/36 : ℝ) ≤ ((119)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 236 + ((((1 : ℚ)) : ℝ) * p 237 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((355)/144 : ℝ) ≤ ((89)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 237 + ((((1 : ℚ)) : ℝ) * p 238 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((59)/24 : ℝ) ≤ ((355)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 238 + ((((1 : ℚ)) : ℝ) * p 239 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((353)/144 : ℝ) ≤ ((59)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 239 + ((((1 : ℚ)) : ℝ) * p 240 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((22)/9 : ℝ) ≤ ((353)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 240 + ((((-1 : ℚ)) : ℝ) * p 241 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 2 1 (by decide) (by decide) (s := ((39)/16 : ℝ)) (t := ((22)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 241 + ((((-1 : ℚ)) : ℝ) * p 242 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 2 1 (by decide) (by decide) (s := ((175)/72 : ℝ)) (t := ((39)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 242 + ((((-1 : ℚ)) : ℝ) * p 243 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 2 1 (by decide) (by decide) (s := ((349)/144 : ℝ)) (t := ((175)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 243 + ((((-1 : ℚ)) : ℝ) * p 244 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 2 1 (by decide) (by decide) (s := ((29)/12 : ℝ)) (t := ((349)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 244 + ((((-1 : ℚ)) : ℝ) * p 245 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 2 1 (by decide) (by decide) (s := ((347)/144 : ℝ)) (t := ((29)/12 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 245 + ((((-1 : ℚ)) : ℝ) * p 246 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 2 1 (by decide) (by decide) (s := ((173)/72 : ℝ)) (t := ((347)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 246 + ((((-1 : ℚ)) : ℝ) * p 247 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 2 1 (by decide) (by decide) (s := ((115)/48 : ℝ)) (t := ((173)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 247 + ((((-1 : ℚ)) : ℝ) * p 248 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 1 2 1 (by decide) (by decide) (s := ((43)/18 : ℝ)) (t := ((115)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 248 + ((((-1 : ℚ)) : ℝ) * p 249 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 1 2 1 (by decide) (by decide) (s := ((343)/144 : ℝ)) (t := ((43)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 249 + ((((-1 : ℚ)) : ℝ) * p 250 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 1 2 1 (by decide) (by decide) (s := ((19)/8 : ℝ)) (t := ((343)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 250 + ((((-1 : ℚ)) : ℝ) * p 251 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 1 2 1 (by decide) (by decide) (s := ((341)/144 : ℝ)) (t := ((19)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 251 + ((((-1 : ℚ)) : ℝ) * p 252 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 1 2 1 (by decide) (by decide) (s := ((85)/36 : ℝ)) (t := ((341)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 252 + ((((-1 : ℚ)) : ℝ) * p 253 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((113)/48 : ℝ)) (t := ((85)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 253 + ((((-1 : ℚ)) : ℝ) * p 254 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((169)/72 : ℝ)) (t := ((113)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 254 + ((((-1 : ℚ)) : ℝ) * p 255 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((337)/144 : ℝ)) (t := ((169)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 255 + ((((-1 : ℚ)) : ℝ) * p 256 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((7)/3 : ℝ)) (t := ((337)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 256 + ((((-1 : ℚ)) : ℝ) * p 257 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((335)/144 : ℝ)) (t := ((7)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 257 + ((((-1 : ℚ)) : ℝ) * p 258 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((167)/72 : ℝ)) (t := ((335)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 258 + ((((-1 : ℚ)) : ℝ) * p 259 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((37)/16 : ℝ)) (t := ((167)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 259 + ((((-1 : ℚ)) : ℝ) * p 260 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((83)/36 : ℝ)) (t := ((37)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 260 + ((((-1 : ℚ)) : ℝ) * p 261 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((331)/144 : ℝ)) (t := ((83)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 261 + ((((-1 : ℚ)) : ℝ) * p 262 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((55)/24 : ℝ)) (t := ((331)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 262 + ((((-1 : ℚ)) : ℝ) * p 263 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 3 1 (by decide) (by decide) (s := ((329)/144 : ℝ)) (t := ((55)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 263 + ((((-1 : ℚ)) : ℝ) * p 264 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 3 1 (by decide) (by decide) (s := ((41)/18 : ℝ)) (t := ((329)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 264 + ((((-1 : ℚ)) : ℝ) * p 265 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 3 1 (by decide) (by decide) (s := ((109)/48 : ℝ)) (t := ((41)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 265 + ((((-1 : ℚ)) : ℝ) * p 266 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 0 2 (by decide) (by decide) (s := ((163)/72 : ℝ)) (t := ((109)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 266 + ((((-1 : ℚ)) : ℝ) * p 267 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 0 2 (by decide) (by decide) (s := ((325)/144 : ℝ)) (t := ((163)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 267 + ((((-1 : ℚ)) : ℝ) * p 268 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((9)/4 : ℝ)) (t := ((325)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 268 + ((((-1 : ℚ)) : ℝ) * p 269 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((323)/144 : ℝ)) (t := ((9)/4 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 269 + ((((-1 : ℚ)) : ℝ) * p 270 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((161)/72 : ℝ)) (t := ((323)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 270 + ((((-1 : ℚ)) : ℝ) * p 271 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((107)/48 : ℝ)) (t := ((161)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 271 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((20)/9 : ℝ)) (t := ((107)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 272 + ((((-1 : ℚ)) : ℝ) * p 273 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((319)/144 : ℝ)) (t := ((20)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 273 + ((((-1 : ℚ)) : ℝ) * p 274 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((53)/24 : ℝ)) (t := ((319)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 274 + ((((-1 : ℚ)) : ℝ) * p 275 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((317)/144 : ℝ)) (t := ((53)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 275 + ((((-1 : ℚ)) : ℝ) * p 276 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((79)/36 : ℝ)) (t := ((317)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 276 + ((((-1 : ℚ)) : ℝ) * p 277 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((35)/16 : ℝ)) (t := ((79)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 277 + ((((-1 : ℚ)) : ℝ) * p 278 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((157)/72 : ℝ)) (t := ((35)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 278 + ((((-1 : ℚ)) : ℝ) * p 279 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 1 2 (by decide) (by decide) (s := ((313)/144 : ℝ)) (t := ((157)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 279 + ((((-1 : ℚ)) : ℝ) * p 280 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 1 2 (by decide) (by decide) (s := ((13)/6 : ℝ)) (t := ((313)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 280 + ((((-1 : ℚ)) : ℝ) * p 281 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((311)/144 : ℝ)) (t := ((13)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 281 + ((((-1 : ℚ)) : ℝ) * p 282 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((155)/72 : ℝ)) (t := ((311)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 282 + ((((-1 : ℚ)) : ℝ) * p 283 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((103)/48 : ℝ)) (t := ((155)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 283 + ((((-1 : ℚ)) : ℝ) * p 284 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((77)/36 : ℝ)) (t := ((103)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 284 + ((((-1 : ℚ)) : ℝ) * p 285 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((307)/144 : ℝ)) (t := ((77)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 285 + ((((-1 : ℚ)) : ℝ) * p 286 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((17)/8 : ℝ)) (t := ((307)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 286 + ((((-1 : ℚ)) : ℝ) * p 287 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((305)/144 : ℝ)) (t := ((17)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 287 + ((((-1 : ℚ)) : ℝ) * p 288 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((19)/9 : ℝ)) (t := ((305)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 330 + ((((-1 : ℚ)) : ℝ) * p 331 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 0 3 (by decide) (by decide) (s := ((29)/16 : ℝ)) (t := ((131)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 331 + ((((-1 : ℚ)) : ℝ) * p 332 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 0 3 (by decide) (by decide) (s := ((65)/36 : ℝ)) (t := ((29)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 332 + ((((-1 : ℚ)) : ℝ) * p 333 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 0 3 (by decide) (by decide) (s := ((259)/144 : ℝ)) (t := ((65)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 333 + ((((-1 : ℚ)) : ℝ) * p 334 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 3 0 2 (by decide) (by decide) (s := ((43)/24 : ℝ)) (t := ((259)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 334 + ((((-1 : ℚ)) : ℝ) * p 335 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((257)/144 : ℝ)) (t := ((43)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 335 + ((((-1 : ℚ)) : ℝ) * p 336 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((16)/9 : ℝ)) (t := ((257)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 336 + ((((-1 : ℚ)) : ℝ) * p 337 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((85)/48 : ℝ)) (t := ((16)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 337 + ((((-1 : ℚ)) : ℝ) * p 338 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((127)/72 : ℝ)) (t := ((85)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 338 + ((((-1 : ℚ)) : ℝ) * p 339 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 2 0 2 (by decide) (by decide) (s := ((253)/144 : ℝ)) (t := ((127)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 339 + ((((-1 : ℚ)) : ℝ) * p 340 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 2 0 2 (by decide) (by decide) (s := ((7)/4 : ℝ)) (t := ((253)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 340 + ((((-1 : ℚ)) : ℝ) * p 341 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((251)/144 : ℝ)) (t := ((7)/4 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 341 + ((((-1 : ℚ)) : ℝ) * p 342 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((125)/72 : ℝ)) (t := ((251)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 342 + ((((-1 : ℚ)) : ℝ) * p 343 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((83)/48 : ℝ)) (t := ((125)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 343 + ((((-1 : ℚ)) : ℝ) * p 344 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((31)/18 : ℝ)) (t := ((83)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 344 + ((((-1 : ℚ)) : ℝ) * p 345 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((247)/144 : ℝ)) (t := ((31)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 345 + ((((-1 : ℚ)) : ℝ) * p 346 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 5 0 1 (by decide) (by decide) (s := ((41)/24 : ℝ)) (t := ((247)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 346 + ((((-1 : ℚ)) : ℝ) * p 347 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 5 0 1 (by decide) (by decide) (s := ((245)/144 : ℝ)) (t := ((41)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 347 + ((((-1 : ℚ)) : ℝ) * p 348 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((61)/36 : ℝ)) (t := ((245)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 348 + ((((-1 : ℚ)) : ℝ) * p 349 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((27)/16 : ℝ)) (t := ((61)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 349 + ((((-1 : ℚ)) : ℝ) * p 350 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((121)/72 : ℝ)) (t := ((27)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 350 + ((((-1 : ℚ)) : ℝ) * p 351 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((241)/144 : ℝ)) (t := ((121)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 351 + ((((-1 : ℚ)) : ℝ) * p 352 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((5)/3 : ℝ)) (t := ((241)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 352 + ((((-1 : ℚ)) : ℝ) * p 353 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 2 2 (by decide) (by decide) (s := ((239)/144 : ℝ)) (t := ((5)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 353 + ((((-1 : ℚ)) : ℝ) * p 354 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 2 2 (by decide) (by decide) (s := ((119)/72 : ℝ)) (t := ((239)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 354 + ((((-1 : ℚ)) : ℝ) * p 355 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 2 2 (by decide) (by decide) (s := ((79)/48 : ℝ)) (t := ((119)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 355 + ((((-1 : ℚ)) : ℝ) * p 356 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((59)/36 : ℝ)) (t := ((79)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 356 + ((((-1 : ℚ)) : ℝ) * p 357 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((235)/144 : ℝ)) (t := ((59)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 357 + ((((-1 : ℚ)) : ℝ) * p 358 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((13)/8 : ℝ)) (t := ((235)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 358 + ((((-1 : ℚ)) : ℝ) * p 359 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((233)/144 : ℝ)) (t := ((13)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 359 + ((((-1 : ℚ)) : ℝ) * p 360 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((29)/18 : ℝ)) (t := ((233)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 360 + ((((-1 : ℚ)) : ℝ) * p 361 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 4 1 1 (by decide) (by decide) (s := ((77)/48 : ℝ)) (t := ((29)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 361 + ((((-1 : ℚ)) : ℝ) * p 362 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 4 (by decide) (by decide) (s := ((115)/72 : ℝ)) (t := ((77)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 362 + ((((-1 : ℚ)) : ℝ) * p 363 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.gapTwo_box ((229)/144 : ℝ) ((115)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 363 + ((((-1 : ℚ)) : ℝ) * p 364 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 4 (by decide) (by decide) (s := ((19)/12 : ℝ)) (t := ((229)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 364 + ((((-1 : ℚ)) : ℝ) * p 365 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 4 1 1 (by decide) (by decide) (s := ((227)/144 : ℝ)) (t := ((19)/12 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 365 + ((((-1 : ℚ)) : ℝ) * p 366 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 4 1 1 (by decide) (by decide) (s := ((113)/72 : ℝ)) (t := ((227)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 366 + ((((-1 : ℚ)) : ℝ) * p 367 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((25)/16 : ℝ)) (t := ((113)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 367 + ((((-1 : ℚ)) : ℝ) * p 368 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((14)/9 : ℝ)) (t := ((25)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 368 + ((((-1 : ℚ)) : ℝ) * p 369 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((223)/144 : ℝ)) (t := ((14)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 369 + ((((-1 : ℚ)) : ℝ) * p 370 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((37)/24 : ℝ)) (t := ((223)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 370 + ((((-1 : ℚ)) : ℝ) * p 371 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((221)/144 : ℝ)) (t := ((37)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 371 + ((((-1 : ℚ)) : ℝ) * p 372 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((55)/36 : ℝ)) (t := ((221)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 372 + ((((-1 : ℚ)) : ℝ) * p 373 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((73)/48 : ℝ)) (t := ((55)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 373 + ((((-1 : ℚ)) : ℝ) * p 374 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((109)/72 : ℝ)) (t := ((73)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 374 + ((((-1 : ℚ)) : ℝ) * p 375 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 0 3 (by decide) (by decide) (s := ((217)/144 : ℝ)) (t := ((109)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 375 + ((((-1 : ℚ)) : ℝ) * p 376 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 0 3 (by decide) (by decide) (s := ((3)/2 : ℝ)) (t := ((217)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 376 + ((((-1 : ℚ)) : ℝ) * p 377 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 0 3 (by decide) (by decide) (s := ((215)/144 : ℝ)) (t := ((3)/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 377 + ((((-1 : ℚ)) : ℝ) * p 378 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((107)/72 : ℝ)) (t := ((215)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 378 + ((((-1 : ℚ)) : ℝ) * p 379 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((71)/48 : ℝ)) (t := ((107)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 379 + ((((-1 : ℚ)) : ℝ) * p 380 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 3 (by decide) (by decide) (s := ((53)/36 : ℝ)) (t := ((71)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 380 + ((((-1 : ℚ)) : ℝ) * p 381 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 3 (by decide) (by decide) (s := ((211)/144 : ℝ)) (t := ((53)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 381 + ((((-1 : ℚ)) : ℝ) * p 382 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 1 3 (by decide) (by decide) (s := ((35)/24 : ℝ)) (t := ((211)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 382 + ((((-1 : ℚ)) : ℝ) * p 383 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 1 3 (by decide) (by decide) (s := ((209)/144 : ℝ)) (t := ((35)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 383 + ((((-1 : ℚ)) : ℝ) * p 384 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 1 3 (by decide) (by decide) (s := ((13)/9 : ℝ)) (t := ((209)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 384 + ((((-1 : ℚ)) : ℝ) * p 385 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 3 (by decide) (by decide) (s := ((23)/16 : ℝ)) (t := ((13)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 385 + ((((-1 : ℚ)) : ℝ) * p 386 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 3 (by decide) (by decide) (s := ((103)/72 : ℝ)) (t := ((23)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 386 + ((((-1 : ℚ)) : ℝ) * p 387 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 3 (by decide) (by decide) (s := ((205)/144 : ℝ)) (t := ((103)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 387 + ((((-1 : ℚ)) : ℝ) * p 388 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((17)/12 : ℝ)) (t := ((205)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 388 + ((((-1 : ℚ)) : ℝ) * p 389 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((203)/144 : ℝ)) (t := ((17)/12 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 389 + ((((-1 : ℚ)) : ℝ) * p 390 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((101)/72 : ℝ)) (t := ((203)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 390 + ((((-1 : ℚ)) : ℝ) * p 391 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((67)/48 : ℝ)) (t := ((101)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 391 + ((((-1 : ℚ)) : ℝ) * p 392 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((25)/18 : ℝ)) (t := ((67)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 392 + ((((-1 : ℚ)) : ℝ) * p 393 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((199)/144 : ℝ)) (t := ((25)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 393 + ((((-1 : ℚ)) : ℝ) * p 394 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((11)/8 : ℝ)) (t := ((199)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 394 + ((((-1 : ℚ)) : ℝ) * p 395 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((197)/144 : ℝ)) (t := ((11)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 395 + ((((-1 : ℚ)) : ℝ) * p 396 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 0 4 (by decide) (by decide) (s := ((49)/36 : ℝ)) (t := ((197)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 396 + ((((-1 : ℚ)) : ℝ) * p 397 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 0 4 (by decide) (by decide) (s := ((65)/48 : ℝ)) (t := ((49)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 397 + ((((-1 : ℚ)) : ℝ) * p 398 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 0 4 (by decide) (by decide) (s := ((97)/72 : ℝ)) (t := ((65)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 398 + ((((-1 : ℚ)) : ℝ) * p 399 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 4 0 0 4 (by decide) (by decide) (s := ((193)/144 : ℝ)) (t := ((97)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 399 + ((((-1 : ℚ)) : ℝ) * p 400 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 1 4 (by decide) (by decide) (s := ((4)/3 : ℝ)) (t := ((193)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 400 + ((((-1 : ℚ)) : ℝ) * p 401 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 1 4 (by decide) (by decide) (s := ((191)/144 : ℝ)) (t := ((4)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 401 + ((((-1 : ℚ)) : ℝ) * p 402 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 4 0 2 (by decide) (by decide) (s := ((95)/72 : ℝ)) (t := ((191)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 402 + ((((-1 : ℚ)) : ℝ) * p 403 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((21)/16 : ℝ)) (t := ((95)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 403 + ((((-1 : ℚ)) : ℝ) * p 404 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((47)/36 : ℝ)) (t := ((21)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 404 + ((((-1 : ℚ)) : ℝ) * p 405 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((187)/144 : ℝ)) (t := ((47)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 405 + ((((1 : ℚ)) : ℝ) * p 406 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((31)/24 : ℝ) ≤ ((187)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 405 + (0) ≤ ((((281)/2970 : ℚ)) : ℝ)
      have hyp := sP.small ((187)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 406 + ((((1 : ℚ)) : ℝ) * p 407 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((185)/144 : ℝ) ≤ ((31)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 407 + ((((1 : ℚ)) : ℝ) * p 408 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((23)/18 : ℝ) ≤ ((185)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 408 + ((((1 : ℚ)) : ℝ) * p 409 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((61)/48 : ℝ) ≤ ((23)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 409 + ((((1 : ℚ)) : ℝ) * p 410 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((91)/72 : ℝ) ≤ ((61)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 410 + ((((1 : ℚ)) : ℝ) * p 411 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((181)/144 : ℝ) ≤ ((91)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 411 + ((((1 : ℚ)) : ℝ) * p 412 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((5)/4 : ℝ) ≤ ((181)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 412 + ((((1 : ℚ)) : ℝ) * p 413 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((179)/144 : ℝ) ≤ ((5)/4 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 413 + ((((1 : ℚ)) : ℝ) * p 414 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((89)/72 : ℝ) ≤ ((179)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 414 + ((((1 : ℚ)) : ℝ) * p 415 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((59)/48 : ℝ) ≤ ((89)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 415 + ((((1 : ℚ)) : ℝ) * p 416 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((11)/9 : ℝ) ≤ ((59)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 416 + ((((1 : ℚ)) : ℝ) * p 417 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((175)/144 : ℝ) ≤ ((11)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 417 + ((((1 : ℚ)) : ℝ) * p 418 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((29)/24 : ℝ) ≤ ((175)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 418 + ((((1 : ℚ)) : ℝ) * p 419 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((173)/144 : ℝ) ≤ ((29)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 419 + ((((1 : ℚ)) : ℝ) * p 420 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((43)/36 : ℝ) ≤ ((173)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 420 + ((((1 : ℚ)) : ℝ) * p 421 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((19)/16 : ℝ) ≤ ((43)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 421 + ((((1 : ℚ)) : ℝ) * p 422 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((85)/72 : ℝ) ≤ ((19)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 422 + ((((1 : ℚ)) : ℝ) * p 423 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((169)/144 : ℝ) ≤ ((85)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 423 + ((((1 : ℚ)) : ℝ) * p 424 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((7)/6 : ℝ) ≤ ((169)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 424 + ((((1 : ℚ)) : ℝ) * p 425 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((167)/144 : ℝ) ≤ ((7)/6 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 425 + ((((1 : ℚ)) : ℝ) * p 426 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((83)/72 : ℝ) ≤ ((167)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 426 + ((((1 : ℚ)) : ℝ) * p 427 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((55)/48 : ℝ) ≤ ((83)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 427 + ((((1 : ℚ)) : ℝ) * p 428 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((41)/36 : ℝ) ≤ ((55)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 428 + ((((1 : ℚ)) : ℝ) * p 429 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((163)/144 : ℝ) ≤ ((41)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 429 + ((((1 : ℚ)) : ℝ) * p 430 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((9)/8 : ℝ) ≤ ((163)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 430 + ((((1 : ℚ)) : ℝ) * p 431 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((161)/144 : ℝ) ≤ ((9)/8 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 431 + ((((1 : ℚ)) : ℝ) * p 432 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((10)/9 : ℝ) ≤ ((161)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 46 + ((((2 : ℚ)) : ℝ) * p 128 + ((((-1 : ℚ)) : ℝ) * p 180 + ((((-2 : ℚ)) : ℝ) * p 262 + (0)))) ≤ ((((15)/16 : ℚ)) : ℝ)
      have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((91)/24 : ℝ), ((29)/9 : ℝ), ((29)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 8 + ((((-1 : ℚ)) : ℝ) * p 46 + ((((1 : ℚ)) : ℝ) * p 94 + ((((-1 : ℚ)) : ℝ) * p 130 + (0)))) ≤ ((((19)/72 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 2 (lo := ((91)/24 : ℝ)) (hi := ((73)/18 : ℝ)) (u := ((77)/24 : ℝ)) (v := ((83)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 124 + ((((1 : ℚ)) : ℝ) * p 190 + ((((-1 : ℚ)) : ℝ) * p 258 + ((((2 : ℚ)) : ℝ) * p 288 + ((((-1 : ℚ)) : ℝ) * p 324 + ((((-2 : ℚ)) : ℝ) * p 422 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
      have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((13)/4 : ℝ), ((67)/24 : ℝ), ((19)/9 : ℝ), ((19)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 4 + ((((1 : ℚ)) : ℝ) * p 136 + ((((-1 : ℚ)) : ℝ) * p 138 + (0)))) ≤ ((((1)/36 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 2 (lo := ((49)/12 : ℝ)) (hi := ((37)/9 : ℝ)) (u := ((227)/72 : ℝ)) (v := ((19)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 180 + ((((1 : ℚ)) : ℝ) * p 188 + ((((-1 : ℚ)) : ℝ) * p 192 + ((((-1 : ℚ)) : ℝ) * p 196 + (0)))) ≤ ((((1)/12 : ℚ)) : ℝ)
      have hyp := sP.reflect 4 0 (lo := ((25)/9 : ℝ)) (hi := ((103)/36 : ℝ)) (u := ((11)/4 : ℝ)) (v := ((101)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 56 + ((((1 : ℚ)) : ℝ) * p 108 + ((((1 : ℚ)) : ℝ) * p 138 + ((((-1 : ℚ)) : ℝ) * p 190 + ((((-1 : ℚ)) : ℝ) * p 242 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
      have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((67)/18 : ℝ), ((121)/36 : ℝ), ((227)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((1 : ℚ)) : ℝ) * p 149 + ((((-2 : ℚ)) : ℝ) * p 298 + (0))) ≤ ((((25)/24 : ℚ)) : ℝ)
      have hL : ((149)/144 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((25)/24 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((443)/144 : ℝ), ((443)/144 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((2 : ℚ)) : ℝ) * p 0 + ((((-2 : ℚ)) : ℝ) * p 149 + ((((1 : ℚ)) : ℝ) * p 283 + ((((-1 : ℚ)) : ℝ) * p 432 + (0)))) ≤ ((((25)/24 : ℚ)) : ℝ)
      have hL : ((149)/144 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((25)/24 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((37)/9 : ℝ), ((103)/48 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 54 + ((((1 : ℚ)) : ℝ) * p 129 + ((((1 : ℚ)) : ℝ) * p 324 + ((((-1 : ℚ)) : ℝ) * p 397 + (0)))) ≤ (((0 : ℚ)) : ℝ)
      have hL : ((67)/36 : ℝ) ≤ ((2 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 2 0
        norm_num at ha ⊢
        exact ha
      have hR : ((2 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/8 : ℝ) := by
        have ha := h.modulus_hi 2 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_mono h.mono (h.trueModulus 2 0 (by decide)) hL hR (show ((463)/144 : ℝ) ≤ ((269)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 44 + ((((-1 : ℚ)) : ℝ) * p 56 + ((((1 : ℚ)) : ℝ) * p 189 + ((((-1 : ℚ)) : ℝ) * p 198 + (0)))) ≤ ((((1)/12 : ℚ)) : ℝ)
      have hyp := sP.reflect 3 0 (lo := ((67)/18 : ℝ)) (hi := ((137)/36 : ℝ)) (u := ((197)/72 : ℝ)) (v := ((403)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 54 + ((((1 : ℚ)) : ℝ) * p 106 + ((((1 : ℚ)) : ℝ) * p 138 + ((((-1 : ℚ)) : ℝ) * p 188 + ((((-1 : ℚ)) : ℝ) * p 240 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
      have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((269)/72 : ℝ), ((27)/8 : ℝ), ((227)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 122 + ((((1 : ℚ)) : ℝ) * p 192 + ((((-1 : ℚ)) : ℝ) * p 256 + ((((2 : ℚ)) : ℝ) * p 288 + ((((-1 : ℚ)) : ℝ) * p 326 + ((((-2 : ℚ)) : ℝ) * p 422 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
      have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((235)/72 : ℝ), ((25)/9 : ℝ), ((19)/9 : ℝ), ((19)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 180 + ((((-1 : ℚ)) : ℝ) * p 189 + ((((1 : ℚ)) : ℝ) * p 326 + ((((-1 : ℚ)) : ℝ) * p 330 + (0)))) ≤ ((((1)/16 : ℚ)) : ℝ)
      have hyp := sP.reflect 5 0 (lo := ((403)/144 : ℝ)) (hi := ((103)/36 : ℝ)) (u := ((131)/72 : ℝ)) (v := ((133)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((2 : ℚ)) : ℝ) * p 0 + ((((-2 : ℚ)) : ℝ) * p 134 + ((((1 : ℚ)) : ℝ) * p 298 + ((((-1 : ℚ)) : ℝ) * p 432 + (0)))) ≤ ((((15)/16 : ℚ)) : ℝ)
      have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((37)/9 : ℝ), ((37)/9 : ℝ), ((49)/24 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 118 + ((((1 : ℚ)) : ℝ) * p 196 + ((((-1 : ℚ)) : ℝ) * p 252 + ((((2 : ℚ)) : ℝ) * p 288 + ((((-1 : ℚ)) : ℝ) * p 330 + ((((-2 : ℚ)) : ℝ) * p 422 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
      have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((79)/24 : ℝ), ((11)/4 : ℝ), ((19)/9 : ℝ), ((19)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]

  simpa only [p,prefixAt,Nat.cast_zero,zero_div,sub_zero] using conditional p hn hc hr

/-- Fully raw sparse-side upper bound at this authentic grid cell. -/
theorem eventually_integer_upper
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Filter.Tendsto scale Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in Filter.atTop, (a k:ℝ)/scale k ∈ Set.Icc ((67)/72 : ℝ) ((15)/16 : ℝ) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc ((149)/144 : ℝ) ((25)/24 : ℝ))
    (hsparse : ∀ ζ : ℝ, 0<ζ → ∀ᶠ k in Filter.atTop,
      ((JSP000299.closedPrefix (S k) (centralEarlyCap scale a k)).card:ℝ)/scale k ≤ (281:ℝ)/2970+ζ)
    (hn : ∀ᶠ k in Filter.atTop, n k∉S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in Filter.atTop, d∣n k)
    (hamem : ∀ᶠ k in Filter.atTop, a k∈S k) (hmmem : ∀ᶠ k in Filter.atTop, m k∈S k)
    (hmin : ∀ᶠ k in Filter.atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in Filter.atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Filter.Tendsto (fun k => (n k:ℝ)/scale k) Filter.atTop (𝓝 (28/3))) :
    ∀ᶠ k in Filter.atTop,
      ((JSP000299.closedPrefix (S k) (⌊(37/9 : ℝ)*scale k⌋₊)).card:ℝ)/scale k < 1+ε :=
  @eventually_integer_upper_of_sparseBox S scale n a m ((67)/72 : ℝ) ((15)/16 : ℝ) ((149)/144 : ℝ) ((25)/24 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun F sP => (physical F sP).trans (by norm_num))
    hs ε hε hbox hsparse hn hdeep hamem hmmem hmin hmax hN

end JSP000299.Certificates.CentralSparseH144A134M149

#print axioms JSP000299.Certificates.CentralSparseH144A134M149.eventually_integer_upper
