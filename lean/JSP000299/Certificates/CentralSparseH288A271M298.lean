import JSP000299.Certificates.FastSparse
import JSP000299.Certificates.CentralSparseFamilyRaw

/-!
True central layer-four grid box `(a,m,H)=(271,298,288)`
(`sparse`) from the pinned proof. Physical prefix coordinate `i` is
`F(37/9-i/H)`. The indices are compressed to the positive-weight support.

This file certifies the numerical implication, not the admissibility of its
physical rows. Each positive-weight row cites the original replay source line.
-/

namespace JSP000299.Certificates.CentralSparseH288A271M298

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def originalIndex : Fin 280 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 271, 272, 273, 274, 275, 276, 277, 287, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 584, 585, 586, 588, 589, 590, 591, 592, 593, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 645, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887]

def cert : SparseDual 280 280 where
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
    [(41, 1), (42, (-1))], -- L149: true Lev forbidden slice
    [(42, 1), (43, (-1))], -- L149: true Lev forbidden slice
    [(43, 1), (44, (-1))], -- L149: true Lev forbidden slice
    [(44, 1), (45, (-1))], -- L149: true Lev forbidden slice
    [(45, 1), (46, (-1))], -- L149: true Lev forbidden slice
    [(46, 1), (47, (-1))], -- L149: true Lev forbidden slice
    [(49, 1), (50, (-1))], -- L125: unit-step density capacity
    [(50, 1), (51, (-1))], -- L125: unit-step density capacity
    [(51, 1), (52, (-1))], -- L125: unit-step density capacity
    [(52, 1), (53, (-1))], -- L125: unit-step density capacity
    [(53, 1), (54, (-1))], -- L125: unit-step density capacity
    [(54, 1), (55, (-1))], -- L125: unit-step density capacity
    [(55, 1), (56, (-1))], -- L125: unit-step density capacity
    [(56, 1), (57, (-1))], -- L125: unit-step density capacity
    [(57, 1), (58, (-1))], -- L125: unit-step density capacity
    [(58, 1), (59, (-1))], -- L125: unit-step density capacity
    [(59, 1), (60, (-1))], -- L125: unit-step density capacity
    [(60, (-1)), (61, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(61, 1), (62, (-1))], -- L125: unit-step density capacity
    [(62, 1), (63, (-1))], -- L125: unit-step density capacity
    [(63, 1), (64, (-1))], -- L125: unit-step density capacity
    [(64, 1), (65, (-1))], -- L125: unit-step density capacity
    [(65, 1), (66, (-1))], -- L125: unit-step density capacity
    [(66, 1), (67, (-1))], -- L125: unit-step density capacity
    [(67, 1), (68, (-1))], -- L125: unit-step density capacity
    [(68, 1), (69, (-1))], -- L125: unit-step density capacity
    [(69, 1), (70, (-1))], -- L125: unit-step density capacity
    [(70, 1), (71, (-1))], -- L125: unit-step density capacity
    [(71, 1), (72, (-1))], -- L125: unit-step density capacity
    [(72, 1), (73, (-1))], -- L125: unit-step density capacity
    [(73, 1), (74, (-1))], -- L125: unit-step density capacity
    [(74, 1), (75, (-1))], -- L125: unit-step density capacity
    [(75, 1), (76, (-1))], -- L125: unit-step density capacity
    [(76, 1), (77, (-1))], -- L125: unit-step density capacity
    [(77, 1), (78, (-1))], -- L125: unit-step density capacity
    [(78, 1), (79, (-1))], -- L125: unit-step density capacity
    [(79, 1), (80, (-1))], -- L125: unit-step density capacity
    [(80, 1), (81, (-1))], -- L125: unit-step density capacity
    [(81, 1), (82, (-1))], -- L125: unit-step density capacity
    [(82, 1), (83, (-1))], -- L125: unit-step density capacity
    [(83, 1), (84, (-1))], -- L125: unit-step density capacity
    [(84, 1), (85, (-1))], -- L125: unit-step density capacity
    [(85, 1), (86, (-1))], -- L125: unit-step density capacity
    [(86, 1), (87, (-1))], -- L125: unit-step density capacity
    [(87, 1), (88, (-1))], -- L125: unit-step density capacity
    [(88, 1), (89, (-1))], -- L125: unit-step density capacity
    [(89, 1), (90, (-1))], -- L125: unit-step density capacity
    [(90, 1), (91, (-1))], -- L125: unit-step density capacity
    [(91, 1), (92, (-1))], -- L125: unit-step density capacity
    [(92, 1), (93, (-1))], -- L125: unit-step density capacity
    [(93, 1), (94, (-1))], -- L125: unit-step density capacity
    [(94, 1), (95, (-1))], -- L125: unit-step density capacity
    [(95, 1), (96, (-1))], -- L125: unit-step density capacity
    [(96, 1), (97, (-1))], -- L125: unit-step density capacity
    [(97, 1), (98, (-1))], -- L125: unit-step density capacity
    [(98, 1), (99, (-1))], -- L125: unit-step density capacity
    [(99, 1), (100, (-1))], -- L125: unit-step density capacity
    [(100, 1), (101, (-1))], -- L125: unit-step density capacity
    [(101, 1), (102, (-1))], -- L125: unit-step density capacity
    [(102, 1), (103, (-1))], -- L125: unit-step density capacity
    [(103, 1), (104, (-1))], -- L125: unit-step density capacity
    [(104, 1), (105, (-1))], -- L125: unit-step density capacity
    [(105, 1), (106, (-1))], -- L125: unit-step density capacity
    [(106, 1), (107, (-1))], -- L125: unit-step density capacity
    [(107, 1), (108, (-1))], -- L125: unit-step density capacity
    [(108, 1), (109, (-1))], -- L125: unit-step density capacity
    [(109, 1), (110, (-1))], -- L125: unit-step density capacity
    [(110, 1), (111, (-1))], -- L125: unit-step density capacity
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
    [(126, 1), (127, (-1))], -- L149: true Lev forbidden slice
    [(127, 1), (128, (-1))], -- L149: true Lev forbidden slice
    [(128, 1), (129, (-1))], -- L149: true Lev forbidden slice
    [(129, 1), (130, (-1))], -- L149: true Lev forbidden slice
    [(130, 1), (131, (-1))], -- L149: true Lev forbidden slice
    [(131, 1), (132, (-1))], -- L149: true Lev forbidden slice
    [(132, 1), (133, (-1))], -- L149: true Lev forbidden slice
    [(133, 1), (134, (-1))], -- L149: true Lev forbidden slice
    [(134, 1), (135, (-1))], -- L149: true Lev forbidden slice
    [(135, 1), (136, (-1))], -- L149: true Lev forbidden slice
    [(136, 1), (137, (-1))], -- L149: true Lev forbidden slice
    [(137, 1), (138, (-1))], -- L149: true Lev forbidden slice
    [(138, 1), (139, (-1))], -- L149: true Lev forbidden slice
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
    [(161, (-1)), (162, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(162, (-1)), (163, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(164, 1), (165, (-1))], -- L125: unit-step density capacity
    [(165, 1), (166, (-1))], -- L125: unit-step density capacity
    [(166, 1), (167, (-1))], -- L125: unit-step density capacity
    [(167, 1), (168, (-1))], -- L125: unit-step density capacity
    [(168, 1), (169, (-1))], -- L125: unit-step density capacity
    [(170, 1), (171, (-1))], -- L125: unit-step density capacity
    [(171, 1), (172, (-1))], -- L125: unit-step density capacity
    [(172, 1), (173, (-1))], -- L125: unit-step density capacity
    [(173, 1), (174, (-1))], -- L125: unit-step density capacity
    [(174, 1), (175, (-1))], -- L125: unit-step density capacity
    [(175, 1), (176, (-1))], -- L125: unit-step density capacity
    [(176, 1), (177, (-1))], -- L125: unit-step density capacity
    [(177, 1), (178, (-1))], -- L125: unit-step density capacity
    [(178, 1), (179, (-1))], -- L125: unit-step density capacity
    [(179, 1), (180, (-1))], -- L125: unit-step density capacity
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
    [(192, 1), (193, (-1))], -- L125: unit-step density capacity
    [(193, 1), (194, (-1))], -- L125: unit-step density capacity
    [(194, 1), (195, (-1))], -- L125: unit-step density capacity
    [(195, 1), (196, (-1))], -- L125: unit-step density capacity
    [(196, 1), (197, (-1))], -- L125: unit-step density capacity
    [(197, 1), (198, (-1))], -- L125: unit-step density capacity
    [(198, 1), (199, (-1))], -- L125: unit-step density capacity
    [(199, 1), (200, (-1))], -- L125: unit-step density capacity
    [(200, 1), (201, (-1))], -- L125: unit-step density capacity
    [(201, 1), (202, (-1))], -- L125: unit-step density capacity
    [(202, 1), (203, (-1))], -- L125: unit-step density capacity
    [(203, 1), (204, (-1))], -- L125: unit-step density capacity
    [(204, 1), (205, (-1))], -- L125: unit-step density capacity
    [(205, 1), (206, (-1))], -- L125: unit-step density capacity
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
    [(242, 1), (243, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(243, 1), (244, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(244, 1), (245, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(245, 1), (246, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(246, 1), (247, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(247, 1), (248, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(248, 1), (249, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(249, 1), (250, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(250, 1), (251, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(251, 1), (252, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(252, 1), (253, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(253, 1), (254, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(254, 1), (255, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(255, 1), (256, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(256, 1), (257, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(257, 1), (258, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(258, 1), (259, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(259, 1), (260, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(260, 1), (261, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(261, 1), (262, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(262, 1), (263, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(263, 1), (264, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(264, 1), (265, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(265, 1), (266, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(266, 1), (267, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(267, 1), (268, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(268, 1), (269, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(269, 1), (270, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(270, 1), (271, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(271, 1), (272, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(272, 1), (273, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(273, 1), (274, (-1))], -- L133: earliest-prefix maximum gap
    [(274, 1), (275, (-1))], -- L133: earliest-prefix maximum gap
    [(275, 1), (276, (-1))], -- L133: earliest-prefix maximum gap
    [(276, 1), (277, (-1))], -- L133: earliest-prefix maximum gap
    [(277, 1), (278, (-1))], -- L125: unit-step density capacity
    [(278, 1), (279, (-1))], -- L125: unit-step density capacity
    [(163, (-1)), (206, 1), (208, 1), (277, 1)], -- L168: physical selected-sumset growth
    [(164, (-1)), (206, 1), (208, 1), (279, 1)], -- L168: physical selected-sumset growth
    [(48, (-1)), (122, 1), (208, 2), (277, 1)], -- L168: physical selected-sumset growth
    [(39, 1), (47, 2), (61, (-1)), (129, (-2))], -- L275: true-modulus target window tuple
    [(40, 1), (62, (-1)), (160, 3), (242, (-3))], -- L275: true-modulus target window tuple
    [(160, 4), (207, 1), (242, (-4))], -- L275: true-modulus target window tuple
    [(48, 1), (125, 1), (139, (-1)), (160, 2), (207, (-1)), (242, (-2))], -- L275: true-modulus target window tuple
    [(0, 2), (41, (-2)), (169, 1), (256, (-1))], -- L275: true-modulus target window tuple
    [(44, 1), (86, 1), (126, (-1)), (161, 2), (170, (-1)), (247, (-2))], -- L275: true-modulus target window tuple
    [(0, 1), (49, (-1)), (60, 2), (171, (-2))] -- L275: true-modulus target window tuple
    ]
  rhs := ![(1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), 0, 0, 0, (17/18), (17/18), (17/18), (17/18), (17/18), (17/18), (299/288)]
  weight := ![(13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (13/40), (1/8), (1/2), (1/2), (1/2), (2/5), (2/5), (2/5), (7/40), (7/40), (7/40), (7/40), (7/40), (7/40), (7/40), (7/40), (7/40), (7/40), (7/40), (7/40), (1/40), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (3/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/20), (1/40), (1/40), (1/40), (1/10), (1/10), (1/10), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (21/40), (1/5), (1/5), (1/4), (1/4), (1/4), (1/4), (1/4), (1/10), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (9/20), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/2), (1/40), (1/40), (1/40), (1/40), (1/40), (9/40), (9/40), (9/40), (9/40), (9/40), (9/40), (9/40), (9/40), (9/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (19/40), (1/4), (1/4), (1/5), (1/4), (1/40), (1/5), (1/8), (1/40), (1/40), (1/4), (1/10), (7/40)]
  objective := fun i => if i = 0 then 1 else 0
  cap := 37/9

theorem verified : cert.asAffine.Verified ((5747/5760) : ℚ) := by
  apply cert.verify_fast
  · decide +kernel
  · decide +kernel

theorem conditional (x : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ x (originalIndex i)) (hc : ∀ i, x (originalIndex i) ≤ cert.cap)
    (hr : ∀ j, SparseTerms.value (x ∘ originalIndex) (cert.rows j) ≤ cert.rhs j) :
    x 0 ≤ ((5747/5760) : ℚ) := by
  simpa only [show originalIndex (0 : Fin 280) = 0 from rfl, Function.comp_apply] using
    cert.soundAt (i := 0) (by intro; rfl) verified ⟨hn, hc, hr⟩

end JSP000299.Certificates.CentralSparseH288A271M298

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

open Filter Topology

namespace JSP000299.Certificates.CentralSparseH288A271M298

theorem physical (F : ℝ→ℝ) (sP : CentralSparseBox F ((271)/288 : ℝ) ((17)/18 : ℝ) ((149)/144 : ℝ) ((299)/288 : ℝ)) :
    F (37/9 : ℝ) ≤ ((5747)/5760 : ℚ) := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  have hn (i : Fin 280) : 0≤p (originalIndex i) := h.nonneg _
  have hc (i : Fin 280) : p (originalIndex i) ≤ (cert.cap:ℝ) := by
    have hh := h.cap ((37/9:ℝ) - (↑(originalIndex i):ℝ)/288)
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    simpa [p,prefixAt,cert] using hh
  have hr (j : Fin 280) : SparseTerms.value (p ∘ originalIndex) (cert.rows j) ≤ cert.rhs j := by
    fin_cases j
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 1 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1183)/288 : ℝ) ((37)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 1 + ((((-1 : ℚ)) : ℝ) * p 2 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((197)/48 : ℝ) ((1183)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 2 + ((((-1 : ℚ)) : ℝ) * p 3 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((1181)/288 : ℝ) ((197)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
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
    · change (((1 : ℚ)) : ℝ) * p 39 + ((((-1 : ℚ)) : ℝ) * p 40 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((143)/36 : ℝ) ((1145)/288 : ℝ) (by norm_num)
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
    · change (((1 : ℚ)) : ℝ) * p 298 + ((((-1 : ℚ)) : ℝ) * p 299 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((295)/96 : ℝ) ((443)/144 : ℝ) (by norm_num)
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
    · change (((1 : ℚ)) : ℝ) * p 303 + ((((-1 : ℚ)) : ℝ) * p 304 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((55)/18 : ℝ) ((881)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 304 + ((((-1 : ℚ)) : ℝ) * p 305 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((293)/96 : ℝ) ((55)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 305 + ((((-1 : ℚ)) : ℝ) * p 306 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((439)/144 : ℝ) ((293)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 306 + ((((-1 : ℚ)) : ℝ) * p 307 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((877)/288 : ℝ) ((439)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 307 + ((((-1 : ℚ)) : ℝ) * p 308 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((73)/24 : ℝ) ((877)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 308 + ((((-1 : ℚ)) : ℝ) * p 309 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((875)/288 : ℝ) ((73)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 309 + ((((1 : ℚ)) : ℝ) * p 310 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((437)/144 : ℝ) ≤ ((875)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 310 + ((((-1 : ℚ)) : ℝ) * p 311 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((97)/32 : ℝ) ((437)/144 : ℝ) (by norm_num)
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
    · change (((1 : ℚ)) : ℝ) * p 341 + ((((-1 : ℚ)) : ℝ) * p 342 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((421)/144 : ℝ) ((281)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 342 + ((((-1 : ℚ)) : ℝ) * p 343 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((841)/288 : ℝ) ((421)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 343 + ((((-1 : ℚ)) : ℝ) * p 344 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((35)/12 : ℝ) ((841)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 344 + ((((-1 : ℚ)) : ℝ) * p 345 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((839)/288 : ℝ) ((35)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 345 + ((((-1 : ℚ)) : ℝ) * p 346 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((419)/144 : ℝ) ((839)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 346 + ((((-1 : ℚ)) : ℝ) * p 347 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((93)/32 : ℝ) ((419)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 347 + ((((-1 : ℚ)) : ℝ) * p 348 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((209)/72 : ℝ) ((93)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 348 + ((((-1 : ℚ)) : ℝ) * p 349 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((835)/288 : ℝ) ((209)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 349 + ((((-1 : ℚ)) : ℝ) * p 350 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((139)/48 : ℝ) ((835)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 350 + ((((-1 : ℚ)) : ℝ) * p 351 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((833)/288 : ℝ) ((139)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 351 + ((((-1 : ℚ)) : ℝ) * p 352 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((26)/9 : ℝ) ((833)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 352 + ((((-1 : ℚ)) : ℝ) * p 353 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((277)/96 : ℝ) ((26)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 353 + ((((-1 : ℚ)) : ℝ) * p 354 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((415)/144 : ℝ) ((277)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 354 + ((((-1 : ℚ)) : ℝ) * p 355 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((829)/288 : ℝ) ((415)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 355 + ((((-1 : ℚ)) : ℝ) * p 356 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((23)/8 : ℝ) ((829)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 356 + ((((-1 : ℚ)) : ℝ) * p 357 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((827)/288 : ℝ) ((23)/8 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 357 + ((((-1 : ℚ)) : ℝ) * p 358 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((413)/144 : ℝ) ((827)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 358 + ((((-1 : ℚ)) : ℝ) * p 359 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((275)/96 : ℝ) ((413)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 359 + ((((-1 : ℚ)) : ℝ) * p 360 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((103)/36 : ℝ) ((275)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 360 + ((((-1 : ℚ)) : ℝ) * p 361 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((823)/288 : ℝ) ((103)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 361 + ((((-1 : ℚ)) : ℝ) * p 362 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((137)/48 : ℝ) ((823)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 362 + ((((-1 : ℚ)) : ℝ) * p 363 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((821)/288 : ℝ) ((137)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 363 + ((((-1 : ℚ)) : ℝ) * p 364 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((205)/72 : ℝ) ((821)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 364 + ((((-1 : ℚ)) : ℝ) * p 365 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((91)/32 : ℝ) ((205)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 365 + ((((-1 : ℚ)) : ℝ) * p 366 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((409)/144 : ℝ) ((91)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 366 + ((((-1 : ℚ)) : ℝ) * p 367 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((817)/288 : ℝ) ((409)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 367 + ((((-1 : ℚ)) : ℝ) * p 368 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((17)/6 : ℝ) ((817)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 368 + ((((-1 : ℚ)) : ℝ) * p 369 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((815)/288 : ℝ) ((17)/6 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 369 + ((((-1 : ℚ)) : ℝ) * p 370 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((407)/144 : ℝ) ((815)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 370 + ((((-1 : ℚ)) : ℝ) * p 371 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((271)/96 : ℝ) ((407)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 371 + ((((-1 : ℚ)) : ℝ) * p 372 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((203)/72 : ℝ) ((271)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 372 + ((((-1 : ℚ)) : ℝ) * p 373 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((811)/288 : ℝ) ((203)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 373 + ((((-1 : ℚ)) : ℝ) * p 374 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((45)/16 : ℝ) ((811)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 545 + ((((-1 : ℚ)) : ℝ) * p 546 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((319)/144 : ℝ)) (t := ((71)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 546 + ((((-1 : ℚ)) : ℝ) * p 547 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((637)/288 : ℝ)) (t := ((319)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 547 + ((((-1 : ℚ)) : ℝ) * p 548 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((53)/24 : ℝ)) (t := ((637)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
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
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((313)/144 : ℝ)) (t := ((209)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 558 + ((((-1 : ℚ)) : ℝ) * p 559 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((625)/288 : ℝ)) (t := ((313)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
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
      have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((77)/36 : ℝ)) (t := ((617)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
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
    · change (((-1 : ℚ)) : ℝ) * p 584 + ((((1 : ℚ)) : ℝ) * p 585 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((599)/288 : ℝ) ≤ ((25)/12 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 585 + ((((1 : ℚ)) : ℝ) * p 586 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((299)/144 : ℝ) ≤ ((599)/288 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 588 + ((((-1 : ℚ)) : ℝ) * p 589 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((595)/288 : ℝ) ((149)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 589 + ((((-1 : ℚ)) : ℝ) * p 590 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((33)/16 : ℝ) ((595)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 590 + ((((-1 : ℚ)) : ℝ) * p 591 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((593)/288 : ℝ) ((33)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 591 + ((((-1 : ℚ)) : ℝ) * p 592 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((37)/18 : ℝ) ((593)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 592 + ((((-1 : ℚ)) : ℝ) * p 593 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((197)/96 : ℝ) ((37)/18 : ℝ) (by norm_num)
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
    · change (((1 : ℚ)) : ℝ) * p 614 + ((((-1 : ℚ)) : ℝ) * p 615 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((569)/288 : ℝ) ((95)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 615 + ((((-1 : ℚ)) : ℝ) * p 616 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((71)/36 : ℝ) ((569)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 616 + ((((-1 : ℚ)) : ℝ) * p 617 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((63)/32 : ℝ) ((71)/36 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 617 + ((((-1 : ℚ)) : ℝ) * p 618 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((283)/144 : ℝ) ((63)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 618 + ((((-1 : ℚ)) : ℝ) * p 619 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((565)/288 : ℝ) ((283)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 619 + ((((-1 : ℚ)) : ℝ) * p 620 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((47)/24 : ℝ) ((565)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 620 + ((((-1 : ℚ)) : ℝ) * p 621 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((563)/288 : ℝ) ((47)/24 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 621 + ((((-1 : ℚ)) : ℝ) * p 622 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((281)/144 : ℝ) ((563)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 622 + ((((-1 : ℚ)) : ℝ) * p 623 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((187)/96 : ℝ) ((281)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 623 + ((((-1 : ℚ)) : ℝ) * p 624 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((35)/18 : ℝ) ((187)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 624 + ((((-1 : ℚ)) : ℝ) * p 625 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((559)/288 : ℝ) ((35)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 625 + ((((-1 : ℚ)) : ℝ) * p 626 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((31)/16 : ℝ) ((559)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 626 + ((((-1 : ℚ)) : ℝ) * p 627 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((557)/288 : ℝ) ((31)/16 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 627 + ((((-1 : ℚ)) : ℝ) * p 628 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((139)/72 : ℝ) ((557)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 628 + ((((-1 : ℚ)) : ℝ) * p 629 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((185)/96 : ℝ) ((139)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 629 + ((((-1 : ℚ)) : ℝ) * p 630 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((277)/144 : ℝ) ((185)/96 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 630 + ((((-1 : ℚ)) : ℝ) * p 631 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((553)/288 : ℝ) ((277)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 631 + ((((-1 : ℚ)) : ℝ) * p 632 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((23)/12 : ℝ) ((553)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 632 + ((((-1 : ℚ)) : ℝ) * p 633 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((551)/288 : ℝ) ((23)/12 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 633 + ((((-1 : ℚ)) : ℝ) * p 634 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((275)/144 : ℝ) ((551)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 634 + ((((-1 : ℚ)) : ℝ) * p 635 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((61)/32 : ℝ) ((275)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 635 + ((((-1 : ℚ)) : ℝ) * p 636 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((137)/72 : ℝ) ((61)/32 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 636 + ((((-1 : ℚ)) : ℝ) * p 637 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((547)/288 : ℝ) ((137)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 637 + ((((-1 : ℚ)) : ℝ) * p 638 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((91)/48 : ℝ) ((547)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 638 + ((((-1 : ℚ)) : ℝ) * p 639 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((545)/288 : ℝ) ((91)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 639 + ((((-1 : ℚ)) : ℝ) * p 640 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((17)/9 : ℝ) ((545)/288 : ℝ) (by norm_num)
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
    · change (((1 : ℚ)) : ℝ) * p 850 + ((((-1 : ℚ)) : ℝ) * p 851 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((37)/32 : ℝ) ((167)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 851 + ((((-1 : ℚ)) : ℝ) * p 852 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((83)/72 : ℝ) ((37)/32 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 852 + ((((-1 : ℚ)) : ℝ) * p 853 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((331)/288 : ℝ) ((83)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 853 + ((((-1 : ℚ)) : ℝ) * p 854 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((55)/48 : ℝ) ((331)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 854 + ((((-1 : ℚ)) : ℝ) * p 855 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((329)/288 : ℝ) ((55)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 855 + ((((-1 : ℚ)) : ℝ) * p 856 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((41)/36 : ℝ) ((329)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 856 + ((((-1 : ℚ)) : ℝ) * p 857 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((109)/96 : ℝ) ((41)/36 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 857 + ((((-1 : ℚ)) : ℝ) * p 858 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((163)/144 : ℝ) ((109)/96 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 858 + ((((-1 : ℚ)) : ℝ) * p 859 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((325)/288 : ℝ) ((163)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 859 + ((((-1 : ℚ)) : ℝ) * p 860 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((9)/8 : ℝ) ((325)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 860 + ((((-1 : ℚ)) : ℝ) * p 861 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((323)/288 : ℝ) ((9)/8 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 861 + ((((-1 : ℚ)) : ℝ) * p 862 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((161)/144 : ℝ) ((323)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 862 + ((((-1 : ℚ)) : ℝ) * p 863 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((107)/96 : ℝ) ((161)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 863 + ((((-1 : ℚ)) : ℝ) * p 864 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((10)/9 : ℝ) ((107)/96 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 864 + ((((-1 : ℚ)) : ℝ) * p 865 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((319)/288 : ℝ) ((10)/9 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 865 + ((((-1 : ℚ)) : ℝ) * p 866 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((53)/48 : ℝ) ((319)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 866 + ((((-1 : ℚ)) : ℝ) * p 867 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((317)/288 : ℝ) ((53)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 867 + ((((-1 : ℚ)) : ℝ) * p 868 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((79)/72 : ℝ) ((317)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 868 + ((((-1 : ℚ)) : ℝ) * p 869 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((35)/32 : ℝ) ((79)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 869 + ((((-1 : ℚ)) : ℝ) * p 870 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((157)/144 : ℝ) ((35)/32 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 870 + ((((-1 : ℚ)) : ℝ) * p 871 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((313)/288 : ℝ) ((157)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 871 + ((((-1 : ℚ)) : ℝ) * p 872 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((13)/12 : ℝ) ((313)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 872 + ((((-1 : ℚ)) : ℝ) * p 873 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((311)/288 : ℝ) ((13)/12 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 873 + ((((-1 : ℚ)) : ℝ) * p 874 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((155)/144 : ℝ) ((311)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 874 + ((((-1 : ℚ)) : ℝ) * p 875 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((103)/96 : ℝ) ((155)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 875 + ((((-1 : ℚ)) : ℝ) * p 876 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((77)/72 : ℝ) ((103)/96 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 876 + ((((-1 : ℚ)) : ℝ) * p 877 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((307)/288 : ℝ) ((77)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 877 + ((((-1 : ℚ)) : ℝ) * p 878 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((17)/16 : ℝ) ((307)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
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
    · change (((1 : ℚ)) : ℝ) * p 884 + ((((-1 : ℚ)) : ℝ) * p 885 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((299)/288 : ℝ) ((25)/24 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 885 + ((((-1 : ℚ)) : ℝ) * p 886 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((149)/144 : ℝ) ((299)/288 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 886 + ((((-1 : ℚ)) : ℝ) * p 887 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
      have hyp := h.unit ((33)/32 : ℝ) ((149)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 586 + ((((1 : ℚ)) : ℝ) * p 642 + ((((1 : ℚ)) : ℝ) * p 816 + ((((1 : ℚ)) : ℝ) * p 885 + (0)))) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.growth 1 (t := ((299)/288 : ℝ)) (u := ((23)/18 : ℝ)) (L := ((271)/144 : ℝ)) (U := ((299)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 588 + ((((1 : ℚ)) : ℝ) * p 642 + ((((1 : ℚ)) : ℝ) * p 816 + ((((1 : ℚ)) : ℝ) * p 887 + (0)))) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.growth 1 (t := ((33)/32 : ℝ)) (u := ((23)/18 : ℝ)) (L := ((271)/144 : ℝ)) (U := ((149)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 287 + ((((1 : ℚ)) : ℝ) * p 371 + ((((2 : ℚ)) : ℝ) * p 816 + ((((1 : ℚ)) : ℝ) * p 885 + (0)))) ≤ (((0 : ℚ)) : ℝ)
      have hyp := sP.growth 2 (t := ((299)/288 : ℝ)) (u := ((23)/18 : ℝ)) (L := ((271)/96 : ℝ)) (U := ((299)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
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
    · change (((1 : ℚ)) : ℝ) * p 40 + ((((-1 : ℚ)) : ℝ) * p 311 + ((((3 : ℚ)) : ℝ) * p 579 + ((((-3 : ℚ)) : ℝ) * p 850 + (0)))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((143)/36 : ℝ), ((605)/288 : ℝ), ((605)/288 : ℝ), ((605)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((4 : ℚ)) : ℝ) * p 579 + ((((1 : ℚ)) : ℝ) * p 645 + ((((-4 : ℚ)) : ℝ) * p 850 + (0))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((605)/288 : ℝ), ((605)/288 : ℝ), ((605)/288 : ℝ), ((605)/288 : ℝ), ((539)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      have hz916 := h.belowMin_lo ((67)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp, hz916]
    · change (((1 : ℚ)) : ℝ) * p 287 + ((((1 : ℚ)) : ℝ) * p 374 + ((((-1 : ℚ)) : ℝ) * p 558 + ((((2 : ℚ)) : ℝ) * p 579 + ((((-1 : ℚ)) : ℝ) * p 645 + ((((-2 : ℚ)) : ℝ) * p 850 + (0)))))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((299)/96 : ℝ), ((45)/16 : ℝ), ((605)/288 : ℝ), ((605)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((2 : ℚ)) : ℝ) * p 0 + ((((-2 : ℚ)) : ℝ) * p 271 + ((((1 : ℚ)) : ℝ) * p 593 + ((((-1 : ℚ)) : ℝ) * p 864 + (0)))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((37)/9 : ℝ), ((37)/9 : ℝ), ((197)/96 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 274 + ((((1 : ℚ)) : ℝ) * p 335 + ((((-1 : ℚ)) : ℝ) * p 545 + ((((2 : ℚ)) : ℝ) * p 584 + ((((-1 : ℚ)) : ℝ) * p 606 + ((((-2 : ℚ)) : ℝ) * p 855 + (0)))))) ≤ ((((17)/18 : ℚ)) : ℝ)
      have hL : ((271)/288 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((17)/18 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((455)/144 : ℝ), ((283)/96 : ℝ), ((25)/12 : ℝ), ((25)/12 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 298 + ((((2 : ℚ)) : ℝ) * p 309 + ((((-2 : ℚ)) : ℝ) * p 607 + (0)))) ≤ ((((299)/288 : ℚ)) : ℝ)
      have hL : ((149)/144 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 0 1
        norm_num at ha ⊢
        exact ha
      have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((299)/288 : ℝ) := by
        have ha := h.modulus_hi 0 1
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((875)/288 : ℝ), ((875)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]

  simpa only [p,prefixAt,Nat.cast_zero,zero_div,sub_zero] using conditional p hn hc hr

/-- Fully raw sparse-side upper bound at this authentic grid cell. -/
theorem eventually_integer_upper
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Filter.Tendsto scale Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in Filter.atTop, (a k:ℝ)/scale k ∈ Set.Icc ((271)/288 : ℝ) ((17)/18 : ℝ) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc ((149)/144 : ℝ) ((299)/288 : ℝ))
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
  @eventually_integer_upper_of_sparseBox S scale n a m ((271)/288 : ℝ) ((17)/18 : ℝ) ((149)/144 : ℝ) ((299)/288 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun F sP => (physical F sP).trans (by norm_num))
    hs ε hε hbox hsparse hn hdeep hamem hmmem hmin hmax hN

end JSP000299.Certificates.CentralSparseH288A271M298

#print axioms JSP000299.Certificates.CentralSparseH288A271M298.eventually_integer_upper
