import T27.HullCertPAS
import T27.HullCertPFree
import T27.HullCertPAF1
import T27.HullCertPAF2
import T27.HullCertPAF3
import T27.HullCertPAF4
import T27.HullCertPAH1
import T27.HullCertPAH2
import T27.HullCertPAH3
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PA
open T27.Cls T27.HC1 T27.Face T27.Face.K

theorem lib : LibOK C P 5651 := lib_ok (fun i h => (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join (base_join N0 N40) N80) N120) N160) N200) N240) N280) N320) N360) N400) N440) N480) N520) N560) N600) N640) N680) N720) N760) N800) N840) N880) N920) N960) N1000) N1040) N1080) N1120) N1160) N1200) N1240) N1280) N1320) N1360) N1400) N1440) N1480) N1520) N1560) i (Nat.zero_le _) h) ord
theorem n0 (h07 : S07) : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h0
theorem n10 (h07 : S07) : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h10
theorem n20 (h07 : S07) : ∀ k ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h20
theorem n30 (h07 : S07) : ∀ k ∈ [30, 31, 32, 33, 34, 35, 36, 37, 38, 39], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h30
theorem n40 (h07 : S07) : ∀ k ∈ [40, 41, 42, 43, 44, 46, 47, 48, 49, 50], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h40
theorem n50 (h07 : S07) : ∀ k ∈ [51, 52, 53, 54, 55, 56, 57, 58, 59, 61], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h50
theorem n60 (h07 : S07) : ∀ k ∈ [62, 63, 64, 65, 66, 67, 68, 69, 70, 71], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h60
theorem n70 (h07 : S07) : ∀ k ∈ [72, 73, 74, 75, 76, 77, 78, 79, 80, 81], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h70
theorem n80 (h07 : S07) : ∀ k ∈ [82, 83, 84, 85, 86, 87, 88, 89, 90, 91], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h80
theorem n90 (h07 : S07) : ∀ k ∈ [93, 95, 96, 97, 98, 99, 100, 101, 102, 103], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h90
theorem n100 (h07 : S07) : ∀ k ∈ [104, 112, 113, 114, 115, 116, 117, 118, 119, 120], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h100
theorem n110 (h07 : S07) : ∀ k ∈ [121, 122, 123, 124, 125, 126, 127, 128, 129, 130], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h110
theorem n120 (h07 : S07) : ∀ k ∈ [131, 132, 133, 134, 135, 136, 137, 138, 139, 140], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h120
theorem n130 (h07 : S07) : ∀ k ∈ [141, 142, 143, 144, 145, 146, 147, 148, 149, 150], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h130
theorem n140 (h07 : S07) : ∀ k ∈ [151, 152, 153, 154, 155, 156, 157, 158, 159, 160], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h140
theorem n150 (h07 : S07) : ∀ k ∈ [161, 162, 163, 164, 165, 166, 167, 168, 169, 170], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h150
theorem n160 (h07 : S07) : ∀ k ∈ [171, 172, 173, 174, 175, 176, 177, 178, 179, 180], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h160
theorem n170 (h07 : S07) : ∀ k ∈ [181, 182, 183, 184, 185, 186, 187, 188, 189, 190], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h170
theorem n180 (h07 : S07) : ∀ k ∈ [191, 192, 193, 194, 195, 196, 197, 198, 199, 200], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h180
theorem n190 (h07 : S07) : ∀ k ∈ [201, 202, 203, 204, 205, 206, 207, 209, 210, 211], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h190
theorem n200 (h07 : S07) : ∀ k ∈ [212, 213, 214, 215, 216, 217, 218, 219, 220, 221], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h200
theorem n210 (h07 : S07) : ∀ k ∈ [222, 223, 224, 225, 226, 227, 228, 229, 230, 231], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h210
theorem n220 (h07 : S07) : ∀ k ∈ [232, 233, 234, 235, 236, 237, 238, 239, 240, 241], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h220
theorem n230 (h07 : S07) : ∀ k ∈ [242, 243, 244, 245, 246, 247, 248, 249, 250, 251], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h230
theorem n240 (h07 : S07) : ∀ k ∈ [252, 253, 254, 255, 256, 257, 258, 259, 260, 261], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h240
theorem n250 (h07 : S07) : ∀ k ∈ [262, 263, 264, 265, 266, 267, 268, 269, 270, 271], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h250
theorem n260 (h07 : S07) : ∀ k ∈ [272, 273, 274, 275, 276, 277, 278, 279, 280, 281], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h260
theorem n270 (h07 : S07) : ∀ k ∈ [282, 283, 284, 285, 286, 287, 288, 289, 290, 291], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h270
theorem n280 (h07 : S07) : ∀ k ∈ [292, 293, 294, 295, 296, 297, 298, 299, 300, 301], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h280
theorem n290 (h07 : S07) : ∀ k ∈ [302, 303, 304, 305, 306, 307, 308, 309, 310, 311], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h290
theorem n300 (h07 : S07) : ∀ k ∈ [312, 313, 314, 315, 316, 317, 318, 319, 320, 321], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h300
theorem n310 (h07 : S07) : ∀ k ∈ [322, 324, 325, 326, 327, 328, 329, 331, 332, 333], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h310
theorem n320 (h07 : S07) : ∀ k ∈ [334, 335, 336, 337, 338, 339, 340, 341, 342, 343], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h320
theorem n330 (h07 : S07) : ∀ k ∈ [344, 345, 346, 347, 348, 349, 350, 351, 352, 353], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h330
theorem n340 (h07 : S07) : ∀ k ∈ [354, 355, 356, 357, 358, 359, 360, 361, 362, 363], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h340
theorem n350 (h07 : S07) : ∀ k ∈ [364, 365, 366, 367, 368, 369, 370, 371, 372, 373], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h350
theorem n360 (h07 : S07) : ∀ k ∈ [374, 375, 376, 377, 378, 379, 380, 381, 382, 383], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h360
theorem n370 (h07 : S07) : ∀ k ∈ [384, 385, 386, 387, 388, 389, 390, 391, 392, 393], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h370
theorem n380 (h07 : S07) : ∀ k ∈ [394, 395, 396, 397, 398, 399, 400, 401, 402, 403], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h380
theorem n390 (h07 : S07) : ∀ k ∈ [404, 405, 406, 407, 408, 409, 410, 411, 412, 413], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h390
theorem n400 (h07 : S07) : ∀ k ∈ [414, 415, 416, 417, 418, 419, 421, 422, 423, 424], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h400
theorem n410 (h07 : S07) : ∀ k ∈ [425, 426, 427, 428, 429, 430, 431, 432, 433, 434], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h410
theorem n420 (h07 : S07) : ∀ k ∈ [435, 436, 437, 438, 439, 440, 441, 442, 443, 444], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h420
theorem n430 (h07 : S07) : ∀ k ∈ [445, 446, 447, 448, 449, 450, 451, 452, 453, 454], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h430
theorem n440 (h07 : S07) : ∀ k ∈ [455, 456, 457, 458, 459, 460, 461, 462, 463, 464], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h440
theorem n450 (h07 : S07) : ∀ k ∈ [465, 466, 467, 468, 469, 470, 471, 472, 473, 474], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h450
theorem n460 (h07 : S07) : ∀ k ∈ [475, 476, 477, 478, 479, 480, 481, 482, 483, 484], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h460
theorem n470 (h07 : S07) : ∀ k ∈ [485, 486, 487, 488, 489, 490, 491, 492, 493, 494], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h470
theorem n480 (h07 : S07) : ∀ k ∈ [495, 496, 497, 498, 499, 500, 501, 502, 503, 504], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h480
theorem n490 (h07 : S07) : ∀ k ∈ [505, 506, 507, 508, 509, 510, 511, 512, 513, 514], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h490
theorem n500 (h07 : S07) : ∀ k ∈ [515, 516, 517, 518, 519, 520, 521, 522, 523, 525], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h500
theorem n510 (h07 : S07) : ∀ k ∈ [526, 527, 528, 529, 530, 531, 532, 533, 534, 535], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h510
theorem n520 (h07 : S07) : ∀ k ∈ [536, 537, 538, 539, 540, 541, 542, 543, 544, 545], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h520
theorem n530 (h07 : S07) : ∀ k ∈ [546, 547, 548, 549, 550, 551, 552, 553, 554, 555], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h530
theorem n540 (h07 : S07) : ∀ k ∈ [556, 557, 558, 559, 560, 561, 562, 563, 564, 565], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h540
theorem n550 (h07 : S07) : ∀ k ∈ [566, 567, 568, 569, 570, 571, 572, 573, 574, 575], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h550
theorem n560 (h07 : S07) : ∀ k ∈ [576, 577, 578, 579], Gen.NoHull (Gen.hullAt Gen.HL k) := no_hulls h07 ok lib hth good_HL (by decide) h560
def L : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19] ++ ([20, 21, 22, 23, 24, 25, 26, 27, 28, 29] ++ ([30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ++ ([40, 41, 42, 43, 44, 46, 47, 48, 49, 50] ++ ([51, 52, 53, 54, 55, 56, 57, 58, 59, 61] ++ ([62, 63, 64, 65, 66, 67, 68, 69, 70, 71] ++ ([72, 73, 74, 75, 76, 77, 78, 79, 80, 81] ++ ([82, 83, 84, 85, 86, 87, 88, 89, 90, 91] ++ ([93, 95, 96, 97, 98, 99, 100, 101, 102, 103] ++ ([104, 112, 113, 114, 115, 116, 117, 118, 119, 120] ++ ([121, 122, 123, 124, 125, 126, 127, 128, 129, 130] ++ ([131, 132, 133, 134, 135, 136, 137, 138, 139, 140] ++ ([141, 142, 143, 144, 145, 146, 147, 148, 149, 150] ++ ([151, 152, 153, 154, 155, 156, 157, 158, 159, 160] ++ ([161, 162, 163, 164, 165, 166, 167, 168, 169, 170] ++ ([171, 172, 173, 174, 175, 176, 177, 178, 179, 180] ++ ([181, 182, 183, 184, 185, 186, 187, 188, 189, 190] ++ ([191, 192, 193, 194, 195, 196, 197, 198, 199, 200] ++ ([201, 202, 203, 204, 205, 206, 207, 209, 210, 211] ++ ([212, 213, 214, 215, 216, 217, 218, 219, 220, 221] ++ ([222, 223, 224, 225, 226, 227, 228, 229, 230, 231] ++ ([232, 233, 234, 235, 236, 237, 238, 239, 240, 241] ++ ([242, 243, 244, 245, 246, 247, 248, 249, 250, 251] ++ ([252, 253, 254, 255, 256, 257, 258, 259, 260, 261] ++ ([262, 263, 264, 265, 266, 267, 268, 269, 270, 271] ++ ([272, 273, 274, 275, 276, 277, 278, 279, 280, 281] ++ ([282, 283, 284, 285, 286, 287, 288, 289, 290, 291] ++ ([292, 293, 294, 295, 296, 297, 298, 299, 300, 301] ++ ([302, 303, 304, 305, 306, 307, 308, 309, 310, 311] ++ ([312, 313, 314, 315, 316, 317, 318, 319, 320, 321] ++ ([322, 324, 325, 326, 327, 328, 329, 331, 332, 333] ++ ([334, 335, 336, 337, 338, 339, 340, 341, 342, 343] ++ ([344, 345, 346, 347, 348, 349, 350, 351, 352, 353] ++ ([354, 355, 356, 357, 358, 359, 360, 361, 362, 363] ++ ([364, 365, 366, 367, 368, 369, 370, 371, 372, 373] ++ ([374, 375, 376, 377, 378, 379, 380, 381, 382, 383] ++ ([384, 385, 386, 387, 388, 389, 390, 391, 392, 393] ++ ([394, 395, 396, 397, 398, 399, 400, 401, 402, 403] ++ ([404, 405, 406, 407, 408, 409, 410, 411, 412, 413] ++ ([414, 415, 416, 417, 418, 419, 421, 422, 423, 424] ++ ([425, 426, 427, 428, 429, 430, 431, 432, 433, 434] ++ ([435, 436, 437, 438, 439, 440, 441, 442, 443, 444] ++ ([445, 446, 447, 448, 449, 450, 451, 452, 453, 454] ++ ([455, 456, 457, 458, 459, 460, 461, 462, 463, 464] ++ ([465, 466, 467, 468, 469, 470, 471, 472, 473, 474] ++ ([475, 476, 477, 478, 479, 480, 481, 482, 483, 484] ++ ([485, 486, 487, 488, 489, 490, 491, 492, 493, 494] ++ ([495, 496, 497, 498, 499, 500, 501, 502, 503, 504] ++ ([505, 506, 507, 508, 509, 510, 511, 512, 513, 514] ++ ([515, 516, 517, 518, 519, 520, 521, 522, 523, 525] ++ ([526, 527, 528, 529, 530, 531, 532, 533, 534, 535] ++ ([536, 537, 538, 539, 540, 541, 542, 543, 544, 545] ++ ([546, 547, 548, 549, 550, 551, 552, 553, 554, 555] ++ ([556, 557, 558, 559, 560, 561, 562, 563, 564, 565] ++ ([566, 567, 568, 569, 570, 571, 572, 573, 574, 575] ++ ([576, 577, 578, 579]))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := (nh_app (n0 h07) (nh_app (n10 h07) (nh_app (n20 h07) (nh_app (n30 h07) (nh_app (n40 h07) (nh_app (n50 h07) (nh_app (n60 h07) (nh_app (n70 h07) (nh_app (n80 h07) (nh_app (n90 h07) (nh_app (n100 h07) (nh_app (n110 h07) (nh_app (n120 h07) (nh_app (n130 h07) (nh_app (n140 h07) (nh_app (n150 h07) (nh_app (n160 h07) (nh_app (n170 h07) (nh_app (n180 h07) (nh_app (n190 h07) (nh_app (n200 h07) (nh_app (n210 h07) (nh_app (n220 h07) (nh_app (n230 h07) (nh_app (n240 h07) (nh_app (n250 h07) (nh_app (n260 h07) (nh_app (n270 h07) (nh_app (n280 h07) (nh_app (n290 h07) (nh_app (n300 h07) (nh_app (n310 h07) (nh_app (n320 h07) (nh_app (n330 h07) (nh_app (n340 h07) (nh_app (n350 h07) (nh_app (n360 h07) (nh_app (n370 h07) (nh_app (n380 h07) (nh_app (n390 h07) (nh_app (n400 h07) (nh_app (n410 h07) (nh_app (n420 h07) (nh_app (n430 h07) (nh_app (n440 h07) (nh_app (n450 h07) (nh_app (n460 h07) (nh_app (n470 h07) (nh_app (n480 h07) (nh_app (n490 h07) (nh_app (n500 h07) (nh_app (n510 h07) (nh_app (n520 h07) (nh_app (n530 h07) (nh_app (n540 h07) (nh_app (n550 h07) (n560 h07)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end T27.HC1.PA
#print axioms T27.HC1.PA.all
