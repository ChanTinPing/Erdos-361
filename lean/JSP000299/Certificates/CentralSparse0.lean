import JSP000299.Certificates.FastSparse

/-!
True central layer-four grid box `(a,m,H)=(270,298,288)`
(`sparse`) from the pinned proof. Physical prefix coordinate `i` is
`F(37/9-i/H)`. The indices are compressed to the positive-weight support.

This file certifies the numerical implication, not the admissibility of its
physical rows. Each positive-weight row cites the original replay source line.
-/

namespace JSP000299.Certificates.CentralSparse0

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def originalIndex : Fin 331 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 586, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 911, 912, 913]

def cert : SparseDual 331 331 where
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
    [(40, 1), (41, (-1))], -- L125: unit-step density capacity
    [(41, 1), (42, (-1))], -- L125: unit-step density capacity
    [(43, (-1)), (44, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(44, (-1)), (45, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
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
    [(67, 1), (68, (-1))], -- L149: true Lev forbidden slice
    [(68, 1), (69, (-1))], -- L149: true Lev forbidden slice
    [(69, 1), (70, (-1))], -- L149: true Lev forbidden slice
    [(70, 1), (71, (-1))], -- L149: true Lev forbidden slice
    [(71, 1), (72, (-1))], -- L149: true Lev forbidden slice
    [(72, 1), (73, (-1))], -- L149: true Lev forbidden slice
    [(73, (-1)), (74, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(74, (-1)), (75, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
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
    [(141, 1), (142, (-1))], -- L125: unit-step density capacity
    [(142, 1), (143, (-1))], -- L125: unit-step density capacity
    [(143, 1), (144, (-1))], -- L125: unit-step density capacity
    [(144, 1), (145, (-1))], -- L125: unit-step density capacity
    [(145, 1), (146, (-1))], -- L125: unit-step density capacity
    [(146, 1), (147, (-1))], -- L125: unit-step density capacity
    [(147, 1), (148, (-1))], -- L125: unit-step density capacity
    [(148, 1), (149, (-1))], -- L125: unit-step density capacity
    [(149, 1), (150, (-1))], -- L125: unit-step density capacity
    [(150, 1), (151, (-1))], -- L125: unit-step density capacity
    [(151, 1), (152, (-1))], -- L125: unit-step density capacity
    [(152, 1), (153, (-1))], -- L125: unit-step density capacity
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
    [(218, 1), (219, (-1))], -- L125: unit-step density capacity
    [(219, 1), (220, (-1))], -- L125: unit-step density capacity
    [(220, 1), (221, (-1))], -- L125: unit-step density capacity
    [(221, 1), (222, (-1))], -- L125: unit-step density capacity
    [(222, 1), (223, (-1))], -- L125: unit-step density capacity
    [(223, 1), (224, (-1))], -- L125: unit-step density capacity
    [(224, 1), (225, (-1))], -- L125: unit-step density capacity
    [(225, 1), (226, (-1))], -- L125: unit-step density capacity
    [(226, 1), (227, (-1))], -- L125: unit-step density capacity
    [(227, 1), (228, (-1))], -- L125: unit-step density capacity
    [(228, 1), (229, (-1))], -- L125: unit-step density capacity
    [(229, 1), (230, (-1))], -- L125: unit-step density capacity
    [(230, 1), (231, (-1))], -- L125: unit-step density capacity
    [(231, 1), (232, (-1))], -- L125: unit-step density capacity
    [(232, 1), (233, (-1))], -- L125: unit-step density capacity
    [(233, 1), (234, (-1))], -- L125: unit-step density capacity
    [(234, 1), (235, (-1))], -- L125: unit-step density capacity
    [(235, 1), (236, (-1))], -- L125: unit-step density capacity
    [(236, 1), (237, (-1))], -- L125: unit-step density capacity
    [(237, 1), (238, (-1))], -- L125: unit-step density capacity
    [(238, 1), (239, (-1))], -- L125: unit-step density capacity
    [(239, 1), (240, (-1))], -- L125: unit-step density capacity
    [(240, 1), (241, (-1))], -- L125: unit-step density capacity
    [(241, 1), (242, (-1))], -- L125: unit-step density capacity
    [(242, 1), (243, (-1))], -- L125: unit-step density capacity
    [(243, 1), (244, (-1))], -- L125: unit-step density capacity
    [(244, 1), (245, (-1))], -- L125: unit-step density capacity
    [(245, 1), (246, (-1))], -- L125: unit-step density capacity
    [(246, 1), (247, (-1))], -- L125: unit-step density capacity
    [(247, 1), (248, (-1))], -- L125: unit-step density capacity
    [(248, 1), (249, (-1))], -- L125: unit-step density capacity
    [(249, 1), (250, (-1))], -- L125: unit-step density capacity
    [(250, 1), (251, (-1))], -- L125: unit-step density capacity
    [(251, 1), (252, (-1))], -- L125: unit-step density capacity
    [(252, (-1)), (253, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(253, (-1)), (254, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(255, (-1)), (256, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(255, 1)], -- L151: sparse early mass bound from oriented folds
    [(256, (-1)), (257, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(257, (-1)), (258, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(258, (-1)), (259, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(259, (-1)), (260, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(260, (-1)), (261, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(261, (-1)), (262, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(262, (-1)), (263, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(263, (-1)), (264, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(264, (-1)), (265, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(265, (-1)), (266, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(266, (-1)), (267, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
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
    [(293, (-1)), (294, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(294, (-1)), (295, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(295, (-1)), (296, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(296, (-1)), (297, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(297, (-1)), (298, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(298, (-1)), (299, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(299, (-1)), (300, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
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
    [(316, (-1)), (317, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(317, (-1)), (318, 1)], -- L124: prefix monotonicity, L128: one-step true-modulus Apéry monotonicity
    [(318, 1), (319, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(319, 1), (320, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(320, 1), (321, (-1))], -- L133: earliest-prefix maximum gap, L137: missing actual-modulus gap, L149: true Lev forbidden slice
    [(321, 1), (322, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(322, 1), (323, (-1))], -- L133: earliest-prefix maximum gap, L149: true Lev forbidden slice
    [(323, 1), (324, (-1))], -- L133: earliest-prefix maximum gap
    [(324, 1), (325, (-1))], -- L133: earliest-prefix maximum gap
    [(325, 1), (326, (-1))], -- L133: earliest-prefix maximum gap
    [(326, 1), (327, (-1))], -- L133: earliest-prefix maximum gap
    [(328, 1), (329, (-1))], -- L125: unit-step density capacity
    [(329, 1), (330, (-1))], -- L125: unit-step density capacity
    [(330, 1)], -- L125: unit-step density capacity
    [(217, (-1)), (252, 1), (255, 1), (327, 1)], -- L168: physical selected-sumset growth
    [(42, 1), (73, 2), (90, (-1)), (184, (-2))], -- L275: true-modulus target window tuple
    [(16, 1), (91, (-1)), (216, 3), (318, (-3))], -- L275: true-modulus target window tuple
    [(43, 1), (153, 1), (154, (-1)), (216, 2), (254, (-1)), (290, (-2))], -- L275: true-modulus target window tuple
    [(0, 1), (8, 1), (67, (-1)), (75, (-1)), (217, 1), (298, (-1))], -- L275: true-modulus target window tuple
    [(0, 1), (76, (-1)), (90, 2), (218, (-2))], -- L275: true-modulus target window tuple
    [(90, 2), (218, (-2)), (221, 2), (328, (-2))] -- L275: true-modulus target window tuple
    ]
  rhs := ![(1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), (1/288), 0, 0, 0, (281/2970), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1/288), (1/288), (1/288), 0, (271/288), (299/288), (271/288), (271/288), (299/288), (299/288)]
  weight := ![(22/35), (22/35), (22/35), (22/35), (22/35), (22/35), (22/35), (22/35), (12/35), (12/35), (12/35), (12/35), (12/35), (12/35), (12/35), (12/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (8/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (2/7), (2/7), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (3/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/35), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (11/35), (11/35), (11/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (6/35), (4/35), (4/35), (4/7), (2/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (4/7), (12/35), (12/35), (12/35), (12/35), (12/35), (12/35), (12/35), (12/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/35), (2/7), (2/7), (2/7), (2/7), (2/7), (2/7), (2/7), (2/7), (2/7), (1/7), (1/7), (1/7), (2/7), (8/35), (4/35), (4/35), (2/7), (3/35), (1/14)]
  objective := fun i => if i = 0 then 1 else 0
  cap := 37/9

theorem verified : cert.asAffine.Verified ((665213/665280) : ℚ) := by
  apply cert.verify_fast
  · decide +kernel
  · decide +kernel

theorem conditional (x : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ x (originalIndex i)) (hc : ∀ i, x (originalIndex i) ≤ cert.cap)
    (hr : ∀ j, SparseTerms.value (x ∘ originalIndex) (cert.rows j) ≤ cert.rhs j) :
    x 0 ≤ ((665213/665280) : ℚ) := by
  simpa only [show originalIndex (0 : Fin 331) = 0 from rfl, Function.comp_apply] using
    cert.soundAt (i := 0) (by intro; rfl) verified ⟨hn, hc, hr⟩

end JSP000299.Certificates.CentralSparse0
