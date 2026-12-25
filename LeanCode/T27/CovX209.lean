import T27.OnePQ209_12
import T27.OnePQ209_15
import T27.OnePQ209_13
import T27.OnePQ209_26
import T27.OnePM209_3
import T27.OnePM209_4
import T27.OnePM209_7
import T27.OnePM209_1
import T27.OnePM209_5
import T27.OnePM209_12
import T27.OnePM209_13
import T27.OnePM209_17
import T27.OnePM209_14
import T27.OnePM209_10
import T27.OnePM209_84
import T27.OnePM209_11
import T27.OnePM209_55
import T27.OnePM209_53
import T27.OnePM209_51
import T27.OnePM209_47
import T27.OnePM209_78
import T27.OnePM209_90
import T27.OnePM209b_11
import T27.OnePM209b_3
import T27.OnePM209b_113
import T27.OnePM209b_144
import T27.OnePR209_1
import T27.OnePR209_5
import T27.OnePQ209_7
import T27.OnePQ209_18
import T27.OnePQ209_21
import T27.OnePQ209_24
import T27.OnePM209b_29
import T27.OnePM209b_1
import T27.OnePM209b_62
import T27.OnePM209b_76
import T27.OnePM209b_68
import T27.OnePX209_0
import T27.OnePX209b_0
import T27.OnePY209_0
import T27.OnePY209_1
import T27.CovDef
import T27.Cov209

/-! All pieces of the hull `row209`. Made by `work/cov/genmain.py`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace T27.Cov
open T27.One T27.One.K T27.Cov.K
theorem X209_0 (h : PieceAll) : Excl R209 P209_0.st := h.excl R209_ok P_Q209_12_ok rfl
theorem X209_1 (h : PieceAll) : Excl R209 P209_1.st := h.excl R209_ok P_Q209_15_ok rfl
theorem X209_2 (h : PieceAll) : Excl R209 P209_2.st := h.excl R209_ok P_Q209_13_ok rfl
theorem X209_3 (h : PieceAll) : Excl R209 P209_3.st := h.excl R209_ok P_Q209_26_ok rfl
theorem X209_4 (h : PieceAll) : Excl R209 P209_4.st := h.excl R209_ok P_M209_3_ok rfl
theorem X209_5 (h : PieceAll) : Excl R209 P209_5.st := h.excl R209_ok P_M209_4_ok rfl
theorem X209_6 (h : PieceAll) : Excl R209 P209_6.st := h.excl R209_ok P_M209_7_ok rfl
theorem X209_7 (h : PieceAll) : Excl R209 P209_7.st := h.excl R209_ok P_M209_1_ok rfl
theorem X209_8 (h : PieceAll) : Excl R209 P209_8.st := h.excl R209_ok P_M209_5_ok rfl
theorem X209_9 (h : PieceAll) : Excl R209 P209_9.st := h.excl R209_ok P_M209_12_ok rfl
theorem X209_10 (h : PieceAll) : Excl R209 P209_10.st := h.excl R209_ok P_M209_13_ok rfl
theorem X209_11 (h : PieceAll) : Excl R209 P209_11.st := h.excl R209_ok P_M209_17_ok rfl
theorem X209_12 (h : PieceAll) : Excl R209 P209_12.st := h.excl R209_ok P_M209_14_ok rfl
theorem X209_13 (h : PieceAll) : Excl R209 P209_13.st := h.excl R209_ok P_M209_10_ok rfl
theorem X209_14 (h : PieceAll) : Excl R209 P209_14.st := h.excl R209_ok P_M209_84_ok rfl
theorem X209_15 (h : PieceAll) : Excl R209 P209_15.st := h.excl R209_ok P_M209_11_ok rfl
theorem X209_16 (h : PieceAll) : Excl R209 P209_16.st := h.excl R209_ok P_M209_55_ok rfl
theorem X209_17 (h : PieceAll) : Excl R209 P209_17.st := h.excl R209_ok P_M209_53_ok rfl
theorem X209_18 (h : PieceAll) : Excl R209 P209_18.st := h.excl R209_ok P_M209_51_ok rfl
theorem X209_19 (h : PieceAll) : Excl R209 P209_19.st := h.excl R209_ok P_M209_47_ok rfl
theorem X209_20 (h : PieceAll) : Excl R209 P209_20.st := h.excl R209_ok P_M209_78_ok rfl
theorem X209_21 (h : PieceAll) : Excl R209 P209_21.st := h.excl R209_ok P_M209_90_ok rfl
theorem X209_22 (h : PieceAll) : Excl R209 P209_22.st := h.excl R209_ok P_M209b_11_ok rfl
theorem X209_23 (h : PieceAll) : Excl R209 P209_23.st := h.excl R209_ok P_M209b_3_ok rfl
theorem X209_24 (h : PieceAll) : Excl R209 P209_24.st := h.excl R209_ok P_M209b_113_ok rfl
theorem X209_25 (h : PieceAll) : Excl R209 P209_25.st := h.excl R209_ok P_M209b_144_ok rfl
theorem X209_26 (h : PieceAll) : Excl R209 P209_26.st := h.excl R209_ok P_R209_1_ok rfl
theorem X209_27 (h : PieceAll) : Excl R209 P209_27.st := h.excl R209_ok P_R209_5_ok rfl
theorem X209_28 (h : PieceAll) : Excl R209 P209_28.st := h.excl R209_ok P_Q209_7_ok rfl
theorem X209_29 (h : PieceAll) : Excl R209 P209_29.st := h.excl R209_ok P_Q209_18_ok rfl
theorem X209_30 (h : PieceAll) : Excl R209 P209_30.st := h.excl R209_ok P_Q209_21_ok rfl
theorem X209_31 (h : PieceAll) : Excl R209 P209_31.st := h.excl R209_ok P_Q209_24_ok rfl
theorem X209_32 (h : PieceAll) : Excl R209 P209_32.st := h.excl R209_ok P_M209b_29_ok rfl
theorem X209_33 (h : PieceAll) : Excl R209 P209_33.st := h.excl R209_ok P_M209b_1_ok rfl
theorem X209_34 (h : PieceAll) : Excl R209 P209_34.st := h.excl R209_ok P_M209b_62_ok rfl
theorem X209_35 (h : PieceAll) : Excl R209 P209_35.st := h.excl R209_ok P_M209b_76_ok rfl
theorem X209_36 (h : PieceAll) : Excl R209 P209_36.st := h.excl R209_ok P_M209b_68_ok rfl
theorem X209_37 (h : PieceAll) : Excl R209 P209_37.st := h.excl R209_ok P_X209_0_ok rfl
theorem X209_38 (h : PieceAll) : Excl R209 P209_38.st := h.excl R209_ok P_X209b_0_ok rfl
theorem X209_39 (h : PieceAll) : Excl R209 P209_39.st := h.excl R209_ok P_Y209_0_ok rfl
theorem X209_40 (h : PieceAll) : Excl R209 P209_40.st := h.excl R209_ok P_Y209_1_ok rfl
theorem X209 (h : PieceAll) : ∀ p ∈ P209, Excl R209 p.st := (List.forall_mem_cons.mpr ⟨X209_0 h, (List.forall_mem_cons.mpr ⟨X209_1 h, (List.forall_mem_cons.mpr ⟨X209_2 h, (List.forall_mem_cons.mpr ⟨X209_3 h, (List.forall_mem_cons.mpr ⟨X209_4 h, (List.forall_mem_cons.mpr ⟨X209_5 h, (List.forall_mem_cons.mpr ⟨X209_6 h, (List.forall_mem_cons.mpr ⟨X209_7 h, (List.forall_mem_cons.mpr ⟨X209_8 h, (List.forall_mem_cons.mpr ⟨X209_9 h, (List.forall_mem_cons.mpr ⟨X209_10 h, (List.forall_mem_cons.mpr ⟨X209_11 h, (List.forall_mem_cons.mpr ⟨X209_12 h, (List.forall_mem_cons.mpr ⟨X209_13 h, (List.forall_mem_cons.mpr ⟨X209_14 h, (List.forall_mem_cons.mpr ⟨X209_15 h, (List.forall_mem_cons.mpr ⟨X209_16 h, (List.forall_mem_cons.mpr ⟨X209_17 h, (List.forall_mem_cons.mpr ⟨X209_18 h, (List.forall_mem_cons.mpr ⟨X209_19 h, (List.forall_mem_cons.mpr ⟨X209_20 h, (List.forall_mem_cons.mpr ⟨X209_21 h, (List.forall_mem_cons.mpr ⟨X209_22 h, (List.forall_mem_cons.mpr ⟨X209_23 h, (List.forall_mem_cons.mpr ⟨X209_24 h, (List.forall_mem_cons.mpr ⟨X209_25 h, (List.forall_mem_cons.mpr ⟨X209_26 h, (List.forall_mem_cons.mpr ⟨X209_27 h, (List.forall_mem_cons.mpr ⟨X209_28 h, (List.forall_mem_cons.mpr ⟨X209_29 h, (List.forall_mem_cons.mpr ⟨X209_30 h, (List.forall_mem_cons.mpr ⟨X209_31 h, (List.forall_mem_cons.mpr ⟨X209_32 h, (List.forall_mem_cons.mpr ⟨X209_33 h, (List.forall_mem_cons.mpr ⟨X209_34 h, (List.forall_mem_cons.mpr ⟨X209_35 h, (List.forall_mem_cons.mpr ⟨X209_36 h, (List.forall_mem_cons.mpr ⟨X209_37 h, (List.forall_mem_cons.mpr ⟨X209_38 h, (List.forall_mem_cons.mpr ⟨X209_39 h, (List.forall_mem_cons.mpr ⟨X209_40 h, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end T27.Cov
#print axioms T27.Cov.X209
