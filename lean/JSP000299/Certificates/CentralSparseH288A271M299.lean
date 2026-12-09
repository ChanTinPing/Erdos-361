import JSP000299.Certificates.FastSparse
import JSP000299.Certificates.CentralSparseFamilyRaw

/-!
True central layer-four grid box `(a,m,H)=(271,299,288)`
(`sparse`) from the pinned proof. Physical prefix coordinate `i` is
`F(37/9-i/H)`. The indices are compressed to the positive-weight support.

This file certifies the numerical implication, not the admissibility of its
physical rows. Each positive-weight row cites the original replay source line.
-/

namespace JSP000299.Certificates.CentralSparseH288A271M299

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def originalIndex : Fin 271 → ℕ := ![0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 284, 285, 286, 291, 292, 293, 294, 295, 296, 299, 300, 301, 302, 303, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 590, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 640, 641, 642, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 878, 879, 880, 881, 882, 883, 884, 896, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912]

def cert : SparseDual 270 271 where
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
    [(38, 1), (39, (-1))], -- L149: true Lev forbidden slice
    [(39, 1), (40, (-1))], -- L149: true Lev forbidden slice
    [(40, 1), (41, (-1))], -- L149: true Lev forbidden slice
    [(41, 1), (42, (-1))], -- L149: true Lev forbidden slice
    [(42, 1), (43, (-1))], -- L149: true Lev forbidden slice
    [(43, 1), (44, (-1))], -- L149: true Lev forbidden slice
    [(44, 1), (45, (-1))], -- L149: true Lev forbidden slice
    [(45, 1), (46, (-1))], -- L149: true Lev forbidden slice
    [(46, 1), (47, (-1))], -- L149: true Lev forbidden slice
    [(47, 1), (48, (-1))], -- L149: true Lev forbidden slice
    [(48, 1), (49, (-1))], -- L149: true Lev forbidden slice
    [(49, 1), (50, (-1))], -- L149: true Lev forbidden slice
    [(50, 1), (51, (-1))], -- L149: true Lev forbidden slice
    [(51, 1), (52, (-1))], -- L149: true Lev forbidden slice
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
    [(93, (-1)), (94, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(94, (-1)), (95, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(96, (-1)), (97, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(97, (-1)), (98, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(99, 1), (100, (-1))], -- L125: unit-step density capacity
    [(100, 1), (101, (-1))], -- L125: unit-step density capacity
    [(101, 1), (102, (-1))], -- L125: unit-step density capacity
    [(102, (-1)), (103, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(103, (-1)), (104, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(105, 1), (106, (-1))], -- L125: unit-step density capacity
    [(106, 1), (107, (-1))], -- L125: unit-step density capacity
    [(107, 1), (108, (-1))], -- L125: unit-step density capacity
    [(108, 1), (109, (-1))], -- L125: unit-step density capacity
    [(111, 1), (112, (-1))], -- L125: unit-step density capacity
    [(112, 1), (113, (-1))], -- L125: unit-step density capacity
    [(113, 1), (114, (-1))], -- L125: unit-step density capacity
    [(114, 1), (115, (-1))], -- L125: unit-step density capacity
    [(115, 1), (116, (-1))], -- L125: unit-step density capacity
    [(116, 1), (117, (-1))], -- L125: unit-step density capacity
    [(117, 1), (118, (-1))], -- L125: unit-step density capacity
    [(118, 1), (119, (-1))], -- L125: unit-step density capacity
    [(119, 1), (120, (-1))], -- L125: unit-step density capacity
    [(120, 1), (121, (-1))], -- L125: unit-step density capacity
    [(121, 1), (122, (-1))], -- L125: unit-step density capacity
    [(122, 1), (123, (-1))], -- L125: unit-step density capacity
    [(123, 1), (124, (-1))], -- L125: unit-step density capacity
    [(124, 1), (125, (-1))], -- L125: unit-step density capacity
    [(125, 1), (126, (-1))], -- L125: unit-step density capacity
    [(126, 1), (127, (-1))], -- L125: unit-step density capacity
    [(127, 1), (128, (-1))], -- L125: unit-step density capacity
    [(128, 1), (129, (-1))], -- L125: unit-step density capacity
    [(129, 1), (130, (-1))], -- L125: unit-step density capacity
    [(130, 1), (131, (-1))], -- L125: unit-step density capacity
    [(131, 1), (132, (-1))], -- L125: unit-step density capacity
    [(132, 1), (133, (-1))], -- L125: unit-step density capacity
    [(133, 1), (134, (-1))], -- L125: unit-step density capacity
    [(134, 1), (135, (-1))], -- L125: unit-step density capacity
    [(135, 1), (136, (-1))], -- L125: unit-step density capacity
    [(136, 1), (137, (-1))], -- L125: unit-step density capacity
    [(137, 1), (138, (-1))], -- L125: unit-step density capacity
    [(138, 1), (139, (-1))], -- L125: unit-step density capacity
    [(139, 1), (140, (-1))], -- L125: unit-step density capacity
    [(140, 1), (141, (-1))], -- L125: unit-step density capacity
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
    [(173, (-1)), (174, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(174, (-1)), (175, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(175, (-1)), (176, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(176, (-1)), (177, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(180, 1), (181, (-1))], -- L125: unit-step density capacity
    [(181, 1), (182, (-1))], -- L125: unit-step density capacity
    [(182, 1), (183, (-1))], -- L125: unit-step density capacity
    [(183, 1), (184, (-1))], -- L125: unit-step density capacity
    [(184, 1), (185, (-1))], -- L125: unit-step density capacity
    [(185, 1), (186, (-1))], -- L125: unit-step density capacity
    [(186, 1), (187, (-1))], -- L125: unit-step density capacity
    [(187, 1), (188, (-1))], -- L125: unit-step density capacity
    [(188, 1), (189, (-1))], -- L125: unit-step density capacity
    [(189, 1), (190, (-1))], -- L125: unit-step density capacity
    [(190, 1), (191, (-1))], -- L125: unit-step density capacity
    [(191, 1), (192, (-1))], -- L125: unit-step density capacity
    [(193, 1), (194, (-1))], -- L125: unit-step density capacity
    [(194, 1), (195, (-1))], -- L125: unit-step density capacity
    [(196, (-1)), (197, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(197, (-1)), (198, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(198, (-1)), (199, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(199, (-1)), (200, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(200, (-1)), (201, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(201, (-1)), (202, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(202, (-1)), (203, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(203, (-1)), (204, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(204, (-1)), (205, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(205, (-1)), (206, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(206, (-1)), (207, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(207, (-1)), (208, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(208, (-1)), (209, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(209, (-1)), (210, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(210, (-1)), (211, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(211, (-1)), (212, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(212, (-1)), (213, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(213, (-1)), (214, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(214, (-1)), (215, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(215, (-1)), (216, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(216, (-1)), (217, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(217, (-1)), (218, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(218, (-1)), (219, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(219, (-1)), (220, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(220, (-1)), (221, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(221, (-1)), (222, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(222, (-1)), (223, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(223, (-1)), (224, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(224, (-1)), (225, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(225, (-1)), (226, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(226, (-1)), (227, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(227, (-1)), (228, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(228, (-1)), (229, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(229, (-1)), (230, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(230, (-1)), (231, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(231, (-1)), (232, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(232, (-1)), (233, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(233, (-1)), (234, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(234, (-1)), (235, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(235, (-1)), (236, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(236, (-1)), (237, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(237, (-1)), (238, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(238, (-1)), (239, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(239, (-1)), (240, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(240, (-1)), (241, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(241, (-1)), (242, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(242, (-1)), (243, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(243, (-1)), (244, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(244, (-1)), (245, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(245, (-1)), (246, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(246, (-1)), (247, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(247, (-1)), (248, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(248, (-1)), (249, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(249, (-1)), (250, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(250, (-1)), (251, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(251, (-1)), (252, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(253, 1), (254, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(254, 1), (255, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(255, 1), (256, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(256, 1), (257, (-1))], -- L133: earliest-prefix maximum gap
    [(257, 1), (258, (-1))], -- L133: earliest-prefix maximum gap
    [(258, 1), (259, (-1))], -- L133: earliest-prefix maximum gap
    [(261, 1), (262, (-1))], -- L125: unit-step density capacity
    [(262, 1), (263, (-1))], -- L125: unit-step density capacity
    [(263, 1), (264, (-1))], -- L125: unit-step density capacity
    [(264, 1), (265, (-1))], -- L125: unit-step density capacity
    [(265, 1), (266, (-1))], -- L125: unit-step density capacity
    [(266, 1), (267, (-1))], -- L125: unit-step density capacity
    [(267, 1), (268, (-1))], -- L125: unit-step density capacity
    [(268, 1), (269, (-1))], -- L125: unit-step density capacity
    [(269, 1), (270, (-1))], -- L125: unit-step density capacity
    [(270, 1)], -- L125: unit-step density capacity
    [(177, (-1)), (195, 1), (196, 1), (258, 1)], -- L168: physical selected-sumset growth
    [(171, 1), (178, (-1)), (259, 1), (261, (-1))], -- L238: real-anchor target reflection
    [(0, 2), (38, (-1)), (40, (-1))], -- L238: real-anchor target reflection
    [(37, 1), (93, 2), (110, (-1)), (142, (-2))], -- L275: true-modulus target window tuple
    [(10, 1), (111, (-1)), (173, 3), (253, (-3))], -- L275: true-modulus target window tuple
    [(96, 2), (101, (-1)), (104, (-1))], -- L238: real-anchor target reflection
    [(96, 1), (99, (-1)), (259, 1), (260, (-1))], -- L238: real-anchor target reflection
    [(178, 4), (179, 1), (241, (-4)), (252, (-1))], -- L275: true-modulus target window tuple
    [(0, 1), (105, (-1)), (110, 1), (141, 1), (187, (-1)), (193, (-1))], -- L275: true-modulus target window tuple
    [(0, 1), (1, (-1)), (93, 1), (94, (-1))], -- L238: real-anchor target reflection
    [(93, 1), (98, (-1)), (178, 1), (181, (-1))], -- L238: real-anchor target reflection
    [(93, 1), (95, (-1)), (260, 1), (261, (-1))], -- L238: real-anchor target reflection
    [(0, 1), (87, (-1)), (102, 1), (105, 1), (159, (-1)), (164, (-1))], -- L275: true-modulus target window tuple
    [(0, 1), (105, (-1)), (108, 1), (109, 1), (179, (-1)), (180, (-1))], -- L275: true-modulus target window tuple
    [(189, 1), (192, 4), (268, (-1))] -- L275: true-modulus target window tuple
    ]
  rhs := ![(1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), 0, 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, (19/288), (7/9), (17/18), (25/24), (1/24), (1/24), (17/18), (25/24), (1/96), (13/288), (7/288), (17/18), (25/24), (25/24)]
  weight := ![(1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (7/15), (7/15), (7/15), (7/15), (7/15), (7/15), (2/5), (1/15), (2/15), (2/15), (1/15), (1/15), (1/10), (1/30), (1/30), (1/15), (1/15), (1/15), (1/30), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (7/15), (7/15), (7/15), (7/15), (7/15), (3/5), (3/5), (3/5), (3/5), (3/5), (3/5), (3/5), (1/3), (1/3), (1/6), (1/6), (1/6), (1/6), (1/30), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/3), (1/3), (4/15), (4/15), (4/15), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/6), (1/30), (1/30), (1/30), (1/30), (1/30), (1/30), (1/30), (1/30), (1/30), (1/30), (1/30), (1/2), (1/2), (1/2), (1/2), (1/2), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (1/3), (2/5), (2/5), (2/5), (1/6), (4/15), (1/6), (1/6), (1/6), (1/30), (1/15), (1/30), (1/6), (1/3), (2/15), (1/15), (2/15), (1/30), (1/15)]
  objective := fun i => if i = 0 then 1 else 0
  cap := 37/9

theorem verified : cert.asAffine.Verified ((239/240) : ℚ) := by
  apply cert.verify_fast
  · decide +kernel
  · decide +kernel

theorem conditional (x : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ x (originalIndex i)) (hc : ∀ i, x (originalIndex i) ≤ cert.cap)
    (hr : ∀ j, SparseTerms.value (x ∘ originalIndex) (cert.rows j) ≤ cert.rhs j) :
    x 0 ≤ ((239/240) : ℚ) := by
  simpa only [show originalIndex (0 : Fin 271) = 0 from rfl, Function.comp_apply] using
    cert.soundAt (i := 0) (by intro; rfl) verified ⟨hn, hc, hr⟩

end JSP000299.Certificates.CentralSparseH288A271M299

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

open Filter Topology

namespace JSP000299.Certificates.CentralSparseH288A271M299

theorem physical (F : ℝ→ℝ) (sP : CentralSparseBox F ((271)/288 : ℝ) ((17)/18 : ℝ) ((299)/288 : ℝ) ((25)/24 : ℝ)) :
    F (37/9 : ℝ) ≤ ((239)/240 : ℚ) := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  have hn (i : Fin 271) : 0≤p (originalIndex i) := h.nonneg _
  have hc (i : Fin 271) : p (originalIndex i) ≤ (cert.cap:ℝ) := by
    have hh := h.cap ((37/9:ℝ) - (↑(originalIndex i):ℝ)/288)
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    simpa [p,prefixAt,cert] using hh
  have hr (j : Fin 270) : SparseTerms.value (p ∘ originalIndex) (cert.rows j) ≤ cert.rhs j := by
    fin_cases j
    · change (((1 : ℚ)) : ℝ) * p 3 + ((((-1 : ℚ)) : ℝ) * p 4 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((295)/72 : ℝ) ((1181)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 4 + ((((-1 : ℚ)) : ℝ) * p 5 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((131)/32 : ℝ) ((295)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 5 + ((((-1 : ℚ)) : ℝ) * p 6 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((589)/144 : ℝ) ((131)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 6 + ((((-1 : ℚ)) : ℝ) * p 7 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1177)/288 : ℝ) ((589)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 7 + ((((-1 : ℚ)) : ℝ) * p 8 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((49)/12 : ℝ) ((1177)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 8 + ((((-1 : ℚ)) : ℝ) * p 9 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1175)/288 : ℝ) ((49)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 9 + ((((-1 : ℚ)) : ℝ) * p 10 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((587)/144 : ℝ) ((1175)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 10 + ((((-1 : ℚ)) : ℝ) * p 11 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((391)/96 : ℝ) ((587)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 11 + ((((-1 : ℚ)) : ℝ) * p 12 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((293)/72 : ℝ) ((391)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 12 + ((((-1 : ℚ)) : ℝ) * p 13 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1171)/288 : ℝ) ((293)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 13 + ((((-1 : ℚ)) : ℝ) * p 14 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((65)/16 : ℝ) ((1171)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 14 + ((((-1 : ℚ)) : ℝ) * p 15 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1169)/288 : ℝ) ((65)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 15 + ((((-1 : ℚ)) : ℝ) * p 16 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((73)/18 : ℝ) ((1169)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 16 + ((((-1 : ℚ)) : ℝ) * p 17 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((389)/96 : ℝ) ((73)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 17 + ((((-1 : ℚ)) : ℝ) * p 18 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((583)/144 : ℝ) ((389)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 18 + ((((-1 : ℚ)) : ℝ) * p 19 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1165)/288 : ℝ) ((583)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 19 + ((((-1 : ℚ)) : ℝ) * p 20 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((97)/24 : ℝ) ((1165)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 20 + ((((-1 : ℚ)) : ℝ) * p 21 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1163)/288 : ℝ) ((97)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 21 + ((((-1 : ℚ)) : ℝ) * p 22 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((581)/144 : ℝ) ((1163)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 22 + ((((-1 : ℚ)) : ℝ) * p 23 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((129)/32 : ℝ) ((581)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 23 + ((((-1 : ℚ)) : ℝ) * p 24 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((145)/36 : ℝ) ((129)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 24 + ((((-1 : ℚ)) : ℝ) * p 25 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1159)/288 : ℝ) ((145)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 25 + ((((-1 : ℚ)) : ℝ) * p 26 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((193)/48 : ℝ) ((1159)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 26 + ((((-1 : ℚ)) : ℝ) * p 27 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1157)/288 : ℝ) ((193)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 27 + ((((-1 : ℚ)) : ℝ) * p 28 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((289)/72 : ℝ) ((1157)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 28 + ((((-1 : ℚ)) : ℝ) * p 29 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((385)/96 : ℝ) ((289)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 29 + ((((-1 : ℚ)) : ℝ) * p 30 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((577)/144 : ℝ) ((385)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 30 + ((((-1 : ℚ)) : ℝ) * p 31 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1153)/288 : ℝ) ((577)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 31 + ((((-1 : ℚ)) : ℝ) * p 32 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit (4 : ℝ) ((1153)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 32 + ((((-1 : ℚ)) : ℝ) * p 33 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1151)/288 : ℝ) (4 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 33 + ((((-1 : ℚ)) : ℝ) * p 34 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((575)/144 : ℝ) ((1151)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 34 + ((((-1 : ℚ)) : ℝ) * p 35 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((383)/96 : ℝ) ((575)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 35 + ((((-1 : ℚ)) : ℝ) * p 36 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((287)/72 : ℝ) ((383)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 36 + ((((-1 : ℚ)) : ℝ) * p 37 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1147)/288 : ℝ) ((287)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 37 + ((((-1 : ℚ)) : ℝ) * p 38 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((191)/48 : ℝ) ((1147)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 38 + ((((-1 : ℚ)) : ℝ) * p 39 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1145)/288 : ℝ) ((191)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 222 + ((((-1 : ℚ)) : ℝ) * p 223 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((961)/288 : ℝ)) (t := ((481)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 223 + ((((-1 : ℚ)) : ℝ) * p 224 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((10)/3 : ℝ)) (t := ((961)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 224 + ((((-1 : ℚ)) : ℝ) * p 225 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((959)/288 : ℝ)) (t := ((10)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 225 + ((((-1 : ℚ)) : ℝ) * p 226 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((479)/144 : ℝ)) (t := ((959)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 226 + ((((-1 : ℚ)) : ℝ) * p 227 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((319)/96 : ℝ)) (t := ((479)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 227 + ((((-1 : ℚ)) : ℝ) * p 228 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((239)/72 : ℝ)) (t := ((319)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 228 + ((((-1 : ℚ)) : ℝ) * p 229 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((955)/288 : ℝ)) (t := ((239)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 229 + ((((-1 : ℚ)) : ℝ) * p 230 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((53)/16 : ℝ)) (t := ((955)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 230 + ((((-1 : ℚ)) : ℝ) * p 231 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((953)/288 : ℝ)) (t := ((53)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 231 + ((((-1 : ℚ)) : ℝ) * p 232 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((119)/36 : ℝ)) (t := ((953)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 232 + ((((-1 : ℚ)) : ℝ) * p 233 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((317)/96 : ℝ)) (t := ((119)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 233 + ((((-1 : ℚ)) : ℝ) * p 234 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((475)/144 : ℝ)) (t := ((317)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 234 + ((((-1 : ℚ)) : ℝ) * p 235 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((949)/288 : ℝ)) (t := ((475)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 235 + ((((-1 : ℚ)) : ℝ) * p 236 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((79)/24 : ℝ)) (t := ((949)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 236 + ((((-1 : ℚ)) : ℝ) * p 237 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((947)/288 : ℝ)) (t := ((79)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 237 + ((((-1 : ℚ)) : ℝ) * p 238 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((473)/144 : ℝ)) (t := ((947)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 238 + ((((-1 : ℚ)) : ℝ) * p 239 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((105)/32 : ℝ)) (t := ((473)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 239 + ((((-1 : ℚ)) : ℝ) * p 240 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((59)/18 : ℝ)) (t := ((105)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 240 + ((((-1 : ℚ)) : ℝ) * p 241 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((943)/288 : ℝ)) (t := ((59)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 241 + ((((-1 : ℚ)) : ℝ) * p 242 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((157)/48 : ℝ)) (t := ((943)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 242 + ((((-1 : ℚ)) : ℝ) * p 243 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((941)/288 : ℝ)) (t := ((157)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 243 + ((((-1 : ℚ)) : ℝ) * p 244 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((235)/72 : ℝ)) (t := ((941)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 244 + ((((-1 : ℚ)) : ℝ) * p 245 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((313)/96 : ℝ)) (t := ((235)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 245 + ((((-1 : ℚ)) : ℝ) * p 246 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((469)/144 : ℝ)) (t := ((313)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 246 + ((((-1 : ℚ)) : ℝ) * p 247 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((937)/288 : ℝ)) (t := ((469)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 247 + ((((-1 : ℚ)) : ℝ) * p 248 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((13)/4 : ℝ)) (t := ((937)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 248 + ((((-1 : ℚ)) : ℝ) * p 249 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((935)/288 : ℝ)) (t := ((13)/4 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 249 + ((((-1 : ℚ)) : ℝ) * p 250 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((467)/144 : ℝ)) (t := ((935)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 250 + ((((-1 : ℚ)) : ℝ) * p 251 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((311)/96 : ℝ)) (t := ((467)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 251 + ((((-1 : ℚ)) : ℝ) * p 252 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((233)/72 : ℝ)) (t := ((311)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 252 + ((((-1 : ℚ)) : ℝ) * p 253 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((931)/288 : ℝ)) (t := ((233)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 253 + ((((-1 : ℚ)) : ℝ) * p 254 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((155)/48 : ℝ)) (t := ((931)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 254 + ((((-1 : ℚ)) : ℝ) * p 255 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((929)/288 : ℝ)) (t := ((155)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 255 + ((((-1 : ℚ)) : ℝ) * p 256 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((29)/9 : ℝ)) (t := ((929)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 256 + ((((-1 : ℚ)) : ℝ) * p 257 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((103)/32 : ℝ)) (t := ((29)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 257 + ((((-1 : ℚ)) : ℝ) * p 258 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((463)/144 : ℝ)) (t := ((103)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 258 + ((((-1 : ℚ)) : ℝ) * p 259 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((925)/288 : ℝ)) (t := ((463)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 259 + ((((-1 : ℚ)) : ℝ) * p 260 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((77)/24 : ℝ)) (t := ((925)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 260 + ((((-1 : ℚ)) : ℝ) * p 261 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((923)/288 : ℝ)) (t := ((77)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 261 + ((((-1 : ℚ)) : ℝ) * p 262 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((461)/144 : ℝ)) (t := ((923)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 262 + ((((-1 : ℚ)) : ℝ) * p 263 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((307)/96 : ℝ)) (t := ((461)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 263 + ((((-1 : ℚ)) : ℝ) * p 264 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((115)/36 : ℝ)) (t := ((307)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 264 + ((((-1 : ℚ)) : ℝ) * p 265 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((919)/288 : ℝ)) (t := ((115)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 265 + ((((-1 : ℚ)) : ℝ) * p 266 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((51)/16 : ℝ)) (t := ((919)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 266 + ((((-1 : ℚ)) : ℝ) * p 267 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((917)/288 : ℝ)) (t := ((51)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 267 + ((((-1 : ℚ)) : ℝ) * p 268 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((229)/72 : ℝ)) (t := ((917)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 268 + ((((-1 : ℚ)) : ℝ) * p 269 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((305)/96 : ℝ)) (t := ((229)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 269 + ((((-1 : ℚ)) : ℝ) * p 270 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((457)/144 : ℝ)) (t := ((305)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 270 + ((((-1 : ℚ)) : ℝ) * p 271 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((913)/288 : ℝ)) (t := ((457)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 271 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((19)/6 : ℝ)) (t := ((913)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 272 + ((((-1 : ℚ)) : ℝ) * p 273 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((911)/288 : ℝ)) (t := ((19)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 273 + ((((-1 : ℚ)) : ℝ) * p 274 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((455)/144 : ℝ)) (t := ((911)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 274 + ((((-1 : ℚ)) : ℝ) * p 275 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((101)/32 : ℝ)) (t := ((455)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 275 + ((((-1 : ℚ)) : ℝ) * p 276 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((227)/72 : ℝ)) (t := ((101)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 276 + ((((-1 : ℚ)) : ℝ) * p 277 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((907)/288 : ℝ)) (t := ((227)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 277 + ((((1 : ℚ)) : ℝ) * p 278 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((151)/48 : ℝ) ≤ ((907)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 278 + ((((1 : ℚ)) : ℝ) * p 279 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((905)/288 : ℝ) ≤ ((151)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 284 + ((((1 : ℚ)) : ℝ) * p 285 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((899)/288 : ℝ) ≤ ((25)/8 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 285 + ((((1 : ℚ)) : ℝ) * p 286 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((449)/144 : ℝ) ≤ ((899)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 291 + ((((-1 : ℚ)) : ℝ) * p 292 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((223)/72 : ℝ) ((893)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 292 + ((((-1 : ℚ)) : ℝ) * p 293 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((99)/32 : ℝ) ((223)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 293 + ((((-1 : ℚ)) : ℝ) * p 294 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((445)/144 : ℝ) ((99)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 294 + ((((1 : ℚ)) : ℝ) * p 295 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((889)/288 : ℝ) ≤ ((445)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 295 + ((((1 : ℚ)) : ℝ) * p 296 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((37)/12 : ℝ) ≤ ((889)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 299 + ((((-1 : ℚ)) : ℝ) * p 300 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((221)/72 : ℝ) ((295)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 300 + ((((-1 : ℚ)) : ℝ) * p 301 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((883)/288 : ℝ) ((221)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 301 + ((((-1 : ℚ)) : ℝ) * p 302 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((49)/16 : ℝ) ((883)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 302 + ((((-1 : ℚ)) : ℝ) * p 303 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((881)/288 : ℝ) ((49)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 311 + ((((-1 : ℚ)) : ℝ) * p 312 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((109)/36 : ℝ) ((97)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 312 + ((((-1 : ℚ)) : ℝ) * p 313 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((871)/288 : ℝ) ((109)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 313 + ((((-1 : ℚ)) : ℝ) * p 314 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((145)/48 : ℝ) ((871)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 314 + ((((-1 : ℚ)) : ℝ) * p 315 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((869)/288 : ℝ) ((145)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 315 + ((((-1 : ℚ)) : ℝ) * p 316 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((217)/72 : ℝ) ((869)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 316 + ((((-1 : ℚ)) : ℝ) * p 317 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((289)/96 : ℝ) ((217)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 317 + ((((-1 : ℚ)) : ℝ) * p 318 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((433)/144 : ℝ) ((289)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 318 + ((((-1 : ℚ)) : ℝ) * p 319 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((865)/288 : ℝ) ((433)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 319 + ((((-1 : ℚ)) : ℝ) * p 320 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit (3 : ℝ) ((865)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 320 + ((((-1 : ℚ)) : ℝ) * p 321 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((863)/288 : ℝ) (3 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 321 + ((((-1 : ℚ)) : ℝ) * p 322 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((431)/144 : ℝ) ((863)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 322 + ((((-1 : ℚ)) : ℝ) * p 323 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((287)/96 : ℝ) ((431)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 323 + ((((-1 : ℚ)) : ℝ) * p 324 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((215)/72 : ℝ) ((287)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 324 + ((((-1 : ℚ)) : ℝ) * p 325 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((859)/288 : ℝ) ((215)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 325 + ((((-1 : ℚ)) : ℝ) * p 326 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((143)/48 : ℝ) ((859)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 326 + ((((-1 : ℚ)) : ℝ) * p 327 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((857)/288 : ℝ) ((143)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 327 + ((((-1 : ℚ)) : ℝ) * p 328 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((107)/36 : ℝ) ((857)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 328 + ((((-1 : ℚ)) : ℝ) * p 329 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((95)/32 : ℝ) ((107)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 329 + ((((-1 : ℚ)) : ℝ) * p 330 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((427)/144 : ℝ) ((95)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 330 + ((((-1 : ℚ)) : ℝ) * p 331 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((853)/288 : ℝ) ((427)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 331 + ((((-1 : ℚ)) : ℝ) * p 332 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((71)/24 : ℝ) ((853)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 332 + ((((-1 : ℚ)) : ℝ) * p 333 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((851)/288 : ℝ) ((71)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 333 + ((((-1 : ℚ)) : ℝ) * p 334 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((425)/144 : ℝ) ((851)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 334 + ((((-1 : ℚ)) : ℝ) * p 335 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((283)/96 : ℝ) ((425)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 335 + ((((-1 : ℚ)) : ℝ) * p 336 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((53)/18 : ℝ) ((283)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 336 + ((((-1 : ℚ)) : ℝ) * p 337 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((847)/288 : ℝ) ((53)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 337 + ((((-1 : ℚ)) : ℝ) * p 338 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((47)/16 : ℝ) ((847)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 338 + ((((-1 : ℚ)) : ℝ) * p 339 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((845)/288 : ℝ) ((47)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 339 + ((((-1 : ℚ)) : ℝ) * p 340 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((211)/72 : ℝ) ((845)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 340 + ((((-1 : ℚ)) : ℝ) * p 341 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((281)/96 : ℝ) ((211)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 548 + ((((-1 : ℚ)) : ℝ) * p 549 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((635)/288 : ℝ)) (t := ((53)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 549 + ((((-1 : ℚ)) : ℝ) * p 550 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((317)/144 : ℝ)) (t := ((635)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 550 + ((((-1 : ℚ)) : ℝ) * p 551 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((211)/96 : ℝ)) (t := ((317)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 551 + ((((-1 : ℚ)) : ℝ) * p 552 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((79)/36 : ℝ)) (t := ((211)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 552 + ((((-1 : ℚ)) : ℝ) * p 553 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((631)/288 : ℝ)) (t := ((79)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 553 + ((((-1 : ℚ)) : ℝ) * p 554 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((35)/16 : ℝ)) (t := ((631)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 554 + ((((-1 : ℚ)) : ℝ) * p 555 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((629)/288 : ℝ)) (t := ((35)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 555 + ((((-1 : ℚ)) : ℝ) * p 556 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((157)/72 : ℝ)) (t := ((629)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 556 + ((((-1 : ℚ)) : ℝ) * p 557 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((209)/96 : ℝ)) (t := ((157)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 557 + ((((-1 : ℚ)) : ℝ) * p 558 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((313)/144 : ℝ)) (t := ((209)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 558 + ((((-1 : ℚ)) : ℝ) * p 559 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((625)/288 : ℝ)) (t := ((313)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 559 + ((((-1 : ℚ)) : ℝ) * p 560 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((13)/6 : ℝ)) (t := ((625)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 560 + ((((-1 : ℚ)) : ℝ) * p 561 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((623)/288 : ℝ)) (t := ((13)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 561 + ((((-1 : ℚ)) : ℝ) * p 562 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((311)/144 : ℝ)) (t := ((623)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 562 + ((((-1 : ℚ)) : ℝ) * p 563 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((69)/32 : ℝ)) (t := ((311)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 563 + ((((-1 : ℚ)) : ℝ) * p 564 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((155)/72 : ℝ)) (t := ((69)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 564 + ((((-1 : ℚ)) : ℝ) * p 565 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((619)/288 : ℝ)) (t := ((155)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 565 + ((((-1 : ℚ)) : ℝ) * p 566 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((103)/48 : ℝ)) (t := ((619)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 566 + ((((-1 : ℚ)) : ℝ) * p 567 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((617)/288 : ℝ)) (t := ((103)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 567 + ((((-1 : ℚ)) : ℝ) * p 568 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((77)/36 : ℝ)) (t := ((617)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 568 + ((((-1 : ℚ)) : ℝ) * p 569 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((205)/96 : ℝ)) (t := ((77)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 569 + ((((-1 : ℚ)) : ℝ) * p 570 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((307)/144 : ℝ)) (t := ((205)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 570 + ((((-1 : ℚ)) : ℝ) * p 571 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((613)/288 : ℝ)) (t := ((307)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 571 + ((((-1 : ℚ)) : ℝ) * p 572 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((17)/8 : ℝ)) (t := ((613)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 572 + ((((-1 : ℚ)) : ℝ) * p 573 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((611)/288 : ℝ)) (t := ((17)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 573 + ((((-1 : ℚ)) : ℝ) * p 574 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((305)/144 : ℝ)) (t := ((611)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 574 + ((((-1 : ℚ)) : ℝ) * p 575 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((203)/96 : ℝ)) (t := ((305)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 575 + ((((-1 : ℚ)) : ℝ) * p 576 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((19)/9 : ℝ)) (t := ((203)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 576 + ((((-1 : ℚ)) : ℝ) * p 577 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((607)/288 : ℝ)) (t := ((19)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 577 + ((((-1 : ℚ)) : ℝ) * p 578 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((101)/48 : ℝ)) (t := ((607)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 578 + ((((-1 : ℚ)) : ℝ) * p 579 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((605)/288 : ℝ)) (t := ((101)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 579 + ((((1 : ℚ)) : ℝ) * p 580 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((151)/72 : ℝ) ≤ ((605)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 580 + ((((1 : ℚ)) : ℝ) * p 581 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((67)/32 : ℝ) ≤ ((151)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 581 + ((((1 : ℚ)) : ℝ) * p 582 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((301)/144 : ℝ) ≤ ((67)/32 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 582 + ((((1 : ℚ)) : ℝ) * p 583 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((601)/288 : ℝ) ≤ ((301)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 602 + ((((-1 : ℚ)) : ℝ) * p 603 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((581)/288 : ℝ) ((97)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 603 + ((((-1 : ℚ)) : ℝ) * p 604 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((145)/72 : ℝ) ((581)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 604 + ((((-1 : ℚ)) : ℝ) * p 605 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((193)/96 : ℝ) ((145)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 605 + ((((-1 : ℚ)) : ℝ) * p 606 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((289)/144 : ℝ) ((193)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 606 + ((((-1 : ℚ)) : ℝ) * p 607 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((577)/288 : ℝ) ((289)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 607 + ((((-1 : ℚ)) : ℝ) * p 608 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit (2 : ℝ) ((577)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 608 + ((((-1 : ℚ)) : ℝ) * p 609 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((575)/288 : ℝ) (2 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 609 + ((((-1 : ℚ)) : ℝ) * p 610 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((287)/144 : ℝ) ((575)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 610 + ((((-1 : ℚ)) : ℝ) * p 611 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((191)/96 : ℝ) ((287)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 611 + ((((-1 : ℚ)) : ℝ) * p 612 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((143)/72 : ℝ) ((191)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 612 + ((((-1 : ℚ)) : ℝ) * p 613 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((571)/288 : ℝ) ((143)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 613 + ((((-1 : ℚ)) : ℝ) * p 614 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((95)/48 : ℝ) ((571)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 640 + ((((-1 : ℚ)) : ℝ) * p 641 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((181)/96 : ℝ) ((17)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 641 + ((((-1 : ℚ)) : ℝ) * p 642 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((271)/144 : ℝ) ((181)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 816 + ((((1 : ℚ)) : ℝ) * p 817 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((367)/288 : ℝ) ≤ ((23)/18 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 817 + ((((1 : ℚ)) : ℝ) * p 818 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((61)/48 : ℝ) ≤ ((367)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 818 + ((((1 : ℚ)) : ℝ) * p 819 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((365)/288 : ℝ) ≤ ((61)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 819 + ((((1 : ℚ)) : ℝ) * p 820 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((91)/72 : ℝ) ≤ ((365)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 820 + ((((1 : ℚ)) : ℝ) * p 821 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((121)/96 : ℝ) ≤ ((91)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 821 + ((((1 : ℚ)) : ℝ) * p 822 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((181)/144 : ℝ) ≤ ((121)/96 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 822 + ((((1 : ℚ)) : ℝ) * p 823 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((361)/288 : ℝ) ≤ ((181)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 823 + ((((1 : ℚ)) : ℝ) * p 824 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((5)/4 : ℝ) ≤ ((361)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 824 + ((((1 : ℚ)) : ℝ) * p 825 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((359)/288 : ℝ) ≤ ((5)/4 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 825 + ((((1 : ℚ)) : ℝ) * p 826 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((179)/144 : ℝ) ≤ ((359)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 826 + ((((1 : ℚ)) : ℝ) * p 827 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((119)/96 : ℝ) ≤ ((179)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 827 + ((((1 : ℚ)) : ℝ) * p 828 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((89)/72 : ℝ) ≤ ((119)/96 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 828 + ((((1 : ℚ)) : ℝ) * p 829 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((355)/288 : ℝ) ≤ ((89)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 829 + ((((1 : ℚ)) : ℝ) * p 830 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((59)/48 : ℝ) ≤ ((355)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 830 + ((((1 : ℚ)) : ℝ) * p 831 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((353)/288 : ℝ) ≤ ((59)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 831 + ((((1 : ℚ)) : ℝ) * p 832 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((11)/9 : ℝ) ≤ ((353)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 832 + ((((1 : ℚ)) : ℝ) * p 833 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((39)/32 : ℝ) ≤ ((11)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 833 + ((((1 : ℚ)) : ℝ) * p 834 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((175)/144 : ℝ) ≤ ((39)/32 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 834 + ((((1 : ℚ)) : ℝ) * p 835 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((349)/288 : ℝ) ≤ ((175)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 835 + ((((1 : ℚ)) : ℝ) * p 836 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((29)/24 : ℝ) ≤ ((349)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 836 + ((((1 : ℚ)) : ℝ) * p 837 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((347)/288 : ℝ) ≤ ((29)/24 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 837 + ((((1 : ℚ)) : ℝ) * p 838 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((173)/144 : ℝ) ≤ ((347)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 838 + ((((1 : ℚ)) : ℝ) * p 839 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((115)/96 : ℝ) ≤ ((173)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 839 + ((((1 : ℚ)) : ℝ) * p 840 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((43)/36 : ℝ) ≤ ((115)/96 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 840 + ((((1 : ℚ)) : ℝ) * p 841 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((343)/288 : ℝ) ≤ ((43)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 841 + ((((1 : ℚ)) : ℝ) * p 842 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((19)/16 : ℝ) ≤ ((343)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 842 + ((((1 : ℚ)) : ℝ) * p 843 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((341)/288 : ℝ) ≤ ((19)/16 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 843 + ((((1 : ℚ)) : ℝ) * p 844 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((85)/72 : ℝ) ≤ ((341)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 844 + ((((1 : ℚ)) : ℝ) * p 845 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((113)/96 : ℝ) ≤ ((85)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 845 + ((((1 : ℚ)) : ℝ) * p 846 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((169)/144 : ℝ) ≤ ((113)/96 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 846 + ((((1 : ℚ)) : ℝ) * p 847 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((337)/288 : ℝ) ≤ ((169)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 847 + ((((1 : ℚ)) : ℝ) * p 848 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((7)/6 : ℝ) ≤ ((337)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 848 + ((((1 : ℚ)) : ℝ) * p 849 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((335)/288 : ℝ) ≤ ((7)/6 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 849 + ((((1 : ℚ)) : ℝ) * p 850 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((167)/144 : ℝ) ≤ ((335)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 850 + ((((1 : ℚ)) : ℝ) * p 851 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((37)/32 : ℝ) ≤ ((167)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 851 + ((((1 : ℚ)) : ℝ) * p 852 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((83)/72 : ℝ) ≤ ((37)/32 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 852 + ((((1 : ℚ)) : ℝ) * p 853 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((331)/288 : ℝ) ≤ ((83)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 853 + ((((1 : ℚ)) : ℝ) * p 854 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((55)/48 : ℝ) ≤ ((331)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 854 + ((((1 : ℚ)) : ℝ) * p 855 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((329)/288 : ℝ) ≤ ((55)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 855 + ((((1 : ℚ)) : ℝ) * p 856 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((41)/36 : ℝ) ≤ ((329)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 856 + ((((1 : ℚ)) : ℝ) * p 857 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((109)/96 : ℝ) ≤ ((41)/36 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 857 + ((((1 : ℚ)) : ℝ) * p 858 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((163)/144 : ℝ) ≤ ((109)/96 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 858 + ((((1 : ℚ)) : ℝ) * p 859 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((325)/288 : ℝ) ≤ ((163)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 859 + ((((1 : ℚ)) : ℝ) * p 860 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((9)/8 : ℝ) ≤ ((325)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 860 + ((((1 : ℚ)) : ℝ) * p 861 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((323)/288 : ℝ) ≤ ((9)/8 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 861 + ((((1 : ℚ)) : ℝ) * p 862 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((161)/144 : ℝ) ≤ ((323)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 862 + ((((1 : ℚ)) : ℝ) * p 863 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((107)/96 : ℝ) ≤ ((161)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 863 + ((((1 : ℚ)) : ℝ) * p 864 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((10)/9 : ℝ) ≤ ((107)/96 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 864 + ((((1 : ℚ)) : ℝ) * p 865 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((319)/288 : ℝ) ≤ ((10)/9 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 865 + ((((1 : ℚ)) : ℝ) * p 866 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((53)/48 : ℝ) ≤ ((319)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 866 + ((((1 : ℚ)) : ℝ) * p 867 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((317)/288 : ℝ) ≤ ((53)/48 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 867 + ((((1 : ℚ)) : ℝ) * p 868 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((79)/72 : ℝ) ≤ ((317)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 868 + ((((1 : ℚ)) : ℝ) * p 869 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((35)/32 : ℝ) ≤ ((79)/72 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 869 + ((((1 : ℚ)) : ℝ) * p 870 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((157)/144 : ℝ) ≤ ((35)/32 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 870 + ((((1 : ℚ)) : ℝ) * p 871 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((313)/288 : ℝ) ≤ ((157)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 871 + ((((1 : ℚ)) : ℝ) * p 872 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((13)/12 : ℝ) ≤ ((313)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 878 + ((((-1 : ℚ)) : ℝ) * p 879 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((305)/288 : ℝ) ((17)/16 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 879 + ((((-1 : ℚ)) : ℝ) * p 880 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((19)/18 : ℝ) ((305)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 880 + ((((-1 : ℚ)) : ℝ) * p 881 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((101)/96 : ℝ) ((19)/18 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 881 + ((((-1 : ℚ)) : ℝ) * p 882 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((151)/144 : ℝ) ((101)/96 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 882 + ((((-1 : ℚ)) : ℝ) * p 883 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((301)/288 : ℝ) ((151)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 883 + ((((-1 : ℚ)) : ℝ) * p 884 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((25)/24 : ℝ) ((301)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 903 + ((((-1 : ℚ)) : ℝ) * p 904 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((35)/36 : ℝ) ((281)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 904 + ((((-1 : ℚ)) : ℝ) * p 905 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((31)/32 : ℝ) ((35)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 905 + ((((-1 : ℚ)) : ℝ) * p 906 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((139)/144 : ℝ) ((31)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 906 + ((((-1 : ℚ)) : ℝ) * p 907 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((277)/288 : ℝ) ((139)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 907 + ((((-1 : ℚ)) : ℝ) * p 908 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((23)/24 : ℝ) ((277)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 908 + ((((-1 : ℚ)) : ℝ) * p 909 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((275)/288 : ℝ) ((23)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 909 + ((((-1 : ℚ)) : ℝ) * p 910 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((137)/144 : ℝ) ((275)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 910 + ((((-1 : ℚ)) : ℝ) * p 911 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((91)/96 : ℝ) ((137)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 911 + ((((-1 : ℚ)) : ℝ) * p 912 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((17)/18 : ℝ) ((91)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 912 + (0) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((271)/288 : ℝ) ((17)/18 : ℝ) (by norm_num)
      have hz913 := h.belowMin_lo ((271)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp, hz913]
    · change (((-1 : ℚ)) : ℝ) * p 583 + ((((1 : ℚ)) : ℝ) * p 642 + ((((1 : ℚ)) : ℝ) * p 816 + ((((1 : ℚ)) : ℝ) * p 883 + (0)))) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.growth 1 (t := ((301)/288 : ℝ)) (u := ((23)/18 : ℝ)) (L := ((271)/144 : ℝ)) (U := ((601)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 577 + ((((-1 : ℚ)) : ℝ) * p 590 + ((((1 : ℚ)) : ℝ) * p 884 + ((((-1 : ℚ)) : ℝ) * p 903 + (0)))) ≤ ((((19)/288 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 6 (lo := ((281)/288 : ℝ)) (hi := ((25)/24 : ℝ)) (u := ((33)/16 : ℝ)) (v := ((607)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((2 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 222 + ((((-1 : ℚ)) : ℝ) * p 224 + (0))) ≤ ((((7)/9 : ℚ)) : ℝ)
      have hyp := sP.reflect 2 0 (lo := ((10)/3 : ℝ)) (hi := ((37)/9 : ℝ)) (u := ((481)/144 : ℝ)) (v := ((37)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 39 + ((((2 : ℚ)) : ℝ) * p 277 + ((((-1 : ℚ)) : ℝ) * p 310 + ((((-2 : ℚ)) : ℝ) * p 548 + (0)))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((1145)/288 : ℝ), ((907)/288 : ℝ), ((907)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 12 + ((((-1 : ℚ)) : ℝ) * p 311 + ((((3 : ℚ)) : ℝ) * p 579 + ((((-3 : ℚ)) : ℝ) * p 878 + (0)))) ≤ ((((25)/24 : ℚ)) : ℝ)
      have hL : ((299)/288 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((25)/24 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((293)/72 : ℝ), ((605)/288 : ℝ), ((605)/288 : ℝ), ((605)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((2 : ℚ)) : ℝ) * p 284 + ((((-1 : ℚ)) : ℝ) * p 293 + ((((-1 : ℚ)) : ℝ) * p 296 + (0))) ≤ ((((1)/24 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 3 (lo := ((37)/12 : ℝ)) (hi := ((25)/8 : ℝ)) (u := ((99)/32 : ℝ)) (v := ((25)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 284 + ((((-1 : ℚ)) : ℝ) * p 291 + ((((1 : ℚ)) : ℝ) * p 884 + ((((-1 : ℚ)) : ℝ) * p 896 + (0)))) ≤ ((((1)/24 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 5 (lo := (1 : ℝ)) (hi := ((25)/24 : ℝ)) (u := ((893)/288 : ℝ)) (v := ((25)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((4 : ℚ)) : ℝ) * p 590 + ((((1 : ℚ)) : ℝ) * p 601 + ((((-4 : ℚ)) : ℝ) * p 861 + ((((-1 : ℚ)) : ℝ) * p 872 + (0)))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((33)/16 : ℝ), ((33)/16 : ℝ), ((33)/16 : ℝ), ((33)/16 : ℝ), ((583)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 299 + ((((1 : ℚ)) : ℝ) * p 310 + ((((1 : ℚ)) : ℝ) * p 341 + ((((-1 : ℚ)) : ℝ) * p 609 + ((((-1 : ℚ)) : ℝ) * p 640 + (0)))))) ≤ ((((25)/24 : ℚ)) : ℝ)
      have hL : ((299)/288 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((25)/24 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((437)/144 : ℝ), ((281)/96 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 3 + ((((1 : ℚ)) : ℝ) * p 277 + ((((-1 : ℚ)) : ℝ) * p 278 + (0)))) ≤ ((((1)/96 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 2 (lo := ((1181)/288 : ℝ)) (hi := ((37)/9 : ℝ)) (u := ((151)/48 : ℝ)) (v := ((907)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 277 + ((((-1 : ℚ)) : ℝ) * p 286 + ((((1 : ℚ)) : ℝ) * p 590 + ((((-1 : ℚ)) : ℝ) * p 603 + (0)))) ≤ ((((13)/288 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 4 (lo := ((581)/288 : ℝ)) (hi := ((33)/16 : ℝ)) (u := ((449)/144 : ℝ)) (v := ((907)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 277 + ((((-1 : ℚ)) : ℝ) * p 279 + ((((1 : ℚ)) : ℝ) * p 896 + ((((-1 : ℚ)) : ℝ) * p 903 + (0)))) ≤ ((((7)/288 : ℚ)) : ℝ)
      have hyp := sP.reflect 0 5 (lo := ((281)/288 : ℝ)) (hi := (1 : ℝ)) (u := ((905)/288 : ℝ)) (v := ((907)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 271 + ((((1 : ℚ)) : ℝ) * p 294 + ((((1 : ℚ)) : ℝ) * p 299 + ((((-1 : ℚ)) : ℝ) * p 565 + ((((-1 : ℚ)) : ℝ) * p 570 + (0)))))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((37)/9 : ℝ), ((445)/144 : ℝ), ((295)/96 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 299 + ((((1 : ℚ)) : ℝ) * p 302 + ((((1 : ℚ)) : ℝ) * p 303 + ((((-1 : ℚ)) : ℝ) * p 601 + ((((-1 : ℚ)) : ℝ) * p 602 + (0)))))) ≤ ((((25)/24 : ℚ)) : ℝ)
      have hL : ((299)/288 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((25)/24 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((49)/16 : ℝ), ((881)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 611 + ((((4 : ℚ)) : ℝ) * p 614 + ((((-1 : ℚ)) : ℝ) * p 910 + (0))) ≤ ((((25)/24 : ℚ)) : ℝ)
      have hL : ((299)/288 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((25)/24 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((191)/96 : ℝ), ((95)/48 : ℝ), ((95)/48 : ℝ), ((95)/48 : ℝ), ((95)/48 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      have hz913 := h.belowMin_lo ((271)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp, hz913]

  simpa only [p,prefixAt,Nat.cast_zero,zero_div,sub_zero] using conditional p hn hc hr

/-- Fully raw sparse-side upper bound at this authentic grid cell. -/
theorem eventually_integer_upper
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Filter.Tendsto scale Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in Filter.atTop, (a k:ℝ)/scale k ∈ Set.Icc ((271)/288 : ℝ) ((17)/18 : ℝ) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc ((299)/288 : ℝ) ((25)/24 : ℝ))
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
  @eventually_integer_upper_of_sparseBox S scale n a m ((271)/288 : ℝ) ((17)/18 : ℝ) ((299)/288 : ℝ) ((25)/24 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun F sP => (physical F sP).trans (by norm_num))
    hs ε hε hbox hsparse hn hdeep hamem hmmem hmin hmax hN

end JSP000299.Certificates.CentralSparseH288A271M299

#print axioms JSP000299.Certificates.CentralSparseH288A271M299.eventually_integer_upper
