import T27.OnePQ82_32
import T27.OnePQ82_38
import T27.OnePQ82_20
import T27.OnePQ82_21
import T27.OnePQ82_39
import T27.OnePQ82_46
import T27.OnePQ82_49
import T27.OnePQ82_62
import T27.OnePQ82_68
import T27.OnePQ82_82
import T27.OnePQ82_79
import T27.OnePQ82_77
import T27.OnePQ82_86
import T27.OnePQ82_98
import T27.OnePQ82_105
import T27.OnePQ82_118
import T27.OnePM82_5
import T27.OnePM82_3
import T27.OnePM82_6
import T27.OnePM82_0
import T27.OnePM82_8
import T27.OnePM82_19
import T27.OnePM82_7
import T27.OnePM82_15
import T27.OnePM82_21
import T27.OnePM82_16
import T27.OnePM82_9
import T27.OnePM82_10
import T27.OnePM82_11
import T27.OnePM82_59
import T27.OnePM82_17
import T27.OnePM82_13
import T27.OnePM82_14
import T27.OnePM82_12
import T27.OnePM82_22
import T27.OnePM82_18
import T27.OnePM82_69
import T27.OnePM82_60
import T27.OnePM82b_12
import T27.OnePM82b_11
import T27.OnePM82b_50
import T27.OnePM82b_48
import T27.OnePM82b_104
import T27.OnePM82b_92
import T27.OnePM82b_130
import T27.OnePM82b_131
import T27.OnePX82_0
import T27.OnePX82_11
import T27.OnePX82_7
import T27.OnePX82_8
import T27.OnePX82_5
import T27.OnePX82_10
import T27.OnePX82_4
import T27.OnePX82_12
import T27.OnePX82_9
import T27.OnePX82_2
import T27.OnePX82_1
import T27.OnePX82_6
import T27.OnePX82_3
import T27.OnePY82_1
import T27.OnePY82_0
import T27.CovDef
import T27.Cov82

/-! All pieces of the hull `row82`. Made by `work/cov/genmain.py`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace T27.Cov
open T27.One T27.One.K T27.Cov.K
theorem X82_0 (h : PieceAll) : Excl R82 P82_0.st := h.excl R82_ok P_Q82_32_ok rfl
theorem X82_1 (h : PieceAll) : Excl R82 P82_1.st := h.excl R82_ok P_Q82_38_ok rfl
theorem X82_2 (h : PieceAll) : Excl R82 P82_2.st := h.excl R82_ok P_Q82_20_ok rfl
theorem X82_3 (h : PieceAll) : Excl R82 P82_3.st := h.excl R82_ok P_Q82_21_ok rfl
theorem X82_4 (h : PieceAll) : Excl R82 P82_4.st := h.excl R82_ok P_Q82_39_ok rfl
theorem X82_5 (h : PieceAll) : Excl R82 P82_5.st := h.excl R82_ok P_Q82_46_ok rfl
theorem X82_6 (h : PieceAll) : Excl R82 P82_6.st := h.excl R82_ok P_Q82_49_ok rfl
theorem X82_7 (h : PieceAll) : Excl R82 P82_7.st := h.excl R82_ok P_Q82_62_ok rfl
theorem X82_8 (h : PieceAll) : Excl R82 P82_8.st := h.excl R82_ok P_Q82_68_ok rfl
theorem X82_9 (h : PieceAll) : Excl R82 P82_9.st := h.excl R82_ok P_Q82_82_ok rfl
theorem X82_10 (h : PieceAll) : Excl R82 P82_10.st := h.excl R82_ok P_Q82_79_ok rfl
theorem X82_11 (h : PieceAll) : Excl R82 P82_11.st := h.excl R82_ok P_Q82_77_ok rfl
theorem X82_12 (h : PieceAll) : Excl R82 P82_12.st := h.excl R82_ok P_Q82_86_ok rfl
theorem X82_13 (h : PieceAll) : Excl R82 P82_13.st := h.excl R82_ok P_Q82_98_ok rfl
theorem X82_14 (h : PieceAll) : Excl R82 P82_14.st := h.excl R82_ok P_Q82_105_ok rfl
theorem X82_15 (h : PieceAll) : Excl R82 P82_15.st := h.excl R82_ok P_Q82_118_ok rfl
theorem X82_16 (h : PieceAll) : Excl R82 P82_16.st := h.excl R82_ok P_M82_5_ok rfl
theorem X82_17 (h : PieceAll) : Excl R82 P82_17.st := h.excl R82_ok P_M82_3_ok rfl
theorem X82_18 (h : PieceAll) : Excl R82 P82_18.st := h.excl R82_ok P_M82_6_ok rfl
theorem X82_19 (h : PieceAll) : Excl R82 P82_19.st := h.excl R82_ok P_M82_0_ok rfl
theorem X82_20 (h : PieceAll) : Excl R82 P82_20.st := h.excl R82_ok P_M82_8_ok rfl
theorem X82_21 (h : PieceAll) : Excl R82 P82_21.st := h.excl R82_ok P_M82_19_ok rfl
theorem X82_22 (h : PieceAll) : Excl R82 P82_22.st := h.excl R82_ok P_M82_7_ok rfl
theorem X82_23 (h : PieceAll) : Excl R82 P82_23.st := h.excl R82_ok P_M82_15_ok rfl
theorem X82_24 (h : PieceAll) : Excl R82 P82_24.st := h.excl R82_ok P_M82_21_ok rfl
theorem X82_25 (h : PieceAll) : Excl R82 P82_25.st := h.excl R82_ok P_M82_16_ok rfl
theorem X82_26 (h : PieceAll) : Excl R82 P82_26.st := h.excl R82_ok P_M82_9_ok rfl
theorem X82_27 (h : PieceAll) : Excl R82 P82_27.st := h.excl R82_ok P_M82_10_ok rfl
theorem X82_28 (h : PieceAll) : Excl R82 P82_28.st := h.excl R82_ok P_M82_11_ok rfl
theorem X82_29 (h : PieceAll) : Excl R82 P82_29.st := h.excl R82_ok P_M82_59_ok rfl
theorem X82_30 (h : PieceAll) : Excl R82 P82_30.st := h.excl R82_ok P_M82_17_ok rfl
theorem X82_31 (h : PieceAll) : Excl R82 P82_31.st := h.excl R82_ok P_M82_13_ok rfl
theorem X82_32 (h : PieceAll) : Excl R82 P82_32.st := h.excl R82_ok P_M82_14_ok rfl
theorem X82_33 (h : PieceAll) : Excl R82 P82_33.st := h.excl R82_ok P_M82_12_ok rfl
theorem X82_34 (h : PieceAll) : Excl R82 P82_34.st := h.excl R82_ok P_M82_22_ok rfl
theorem X82_35 (h : PieceAll) : Excl R82 P82_35.st := h.excl R82_ok P_M82_18_ok rfl
theorem X82_36 (h : PieceAll) : Excl R82 P82_36.st := h.excl R82_ok P_M82_69_ok rfl
theorem X82_37 (h : PieceAll) : Excl R82 P82_37.st := h.excl R82_ok P_M82_60_ok rfl
theorem X82_38 (h : PieceAll) : Excl R82 P82_38.st := h.excl R82_ok P_M82b_12_ok rfl
theorem X82_39 (h : PieceAll) : Excl R82 P82_39.st := h.excl R82_ok P_M82b_11_ok rfl
theorem X82_40 (h : PieceAll) : Excl R82 P82_40.st := h.excl R82_ok P_M82b_50_ok rfl
theorem X82_41 (h : PieceAll) : Excl R82 P82_41.st := h.excl R82_ok P_M82b_48_ok rfl
theorem X82_42 (h : PieceAll) : Excl R82 P82_42.st := h.excl R82_ok P_M82b_104_ok rfl
theorem X82_43 (h : PieceAll) : Excl R82 P82_43.st := h.excl R82_ok P_M82b_92_ok rfl
theorem X82_44 (h : PieceAll) : Excl R82 P82_44.st := h.excl R82_ok P_M82b_130_ok rfl
theorem X82_45 (h : PieceAll) : Excl R82 P82_45.st := h.excl R82_ok P_M82b_131_ok rfl
theorem X82_46 (h : PieceAll) : Excl R82 P82_46.st := h.excl R82_ok P_X82_0_ok rfl
theorem X82_47 (h : PieceAll) : Excl R82 P82_47.st := h.excl R82_ok P_X82_11_ok rfl
theorem X82_48 (h : PieceAll) : Excl R82 P82_48.st := h.excl R82_ok P_X82_7_ok rfl
theorem X82_49 (h : PieceAll) : Excl R82 P82_49.st := h.excl R82_ok P_X82_8_ok rfl
theorem X82_50 (h : PieceAll) : Excl R82 P82_50.st := h.excl R82_ok P_X82_5_ok rfl
theorem X82_51 (h : PieceAll) : Excl R82 P82_51.st := h.excl R82_ok P_X82_10_ok rfl
theorem X82_52 (h : PieceAll) : Excl R82 P82_52.st := h.excl R82_ok P_X82_4_ok rfl
theorem X82_53 (h : PieceAll) : Excl R82 P82_53.st := h.excl R82_ok P_X82_12_ok rfl
theorem X82_54 (h : PieceAll) : Excl R82 P82_54.st := h.excl R82_ok P_X82_9_ok rfl
theorem X82_55 (h : PieceAll) : Excl R82 P82_55.st := h.excl R82_ok P_X82_2_ok rfl
theorem X82_56 (h : PieceAll) : Excl R82 P82_56.st := h.excl R82_ok P_X82_1_ok rfl
theorem X82_57 (h : PieceAll) : Excl R82 P82_57.st := h.excl R82_ok P_X82_6_ok rfl
theorem X82_58 (h : PieceAll) : Excl R82 P82_58.st := h.excl R82_ok P_X82_3_ok rfl
theorem X82_59 (h : PieceAll) : Excl R82 P82_59.st := h.excl R82_ok P_Y82_1_ok rfl
theorem X82_60 (h : PieceAll) : Excl R82 P82_60.st := h.excl R82_ok P_Y82_0_ok rfl
theorem X82 (h : PieceAll) : ∀ p ∈ P82, Excl R82 p.st := (List.forall_mem_cons.mpr ⟨X82_0 h, (List.forall_mem_cons.mpr ⟨X82_1 h, (List.forall_mem_cons.mpr ⟨X82_2 h, (List.forall_mem_cons.mpr ⟨X82_3 h, (List.forall_mem_cons.mpr ⟨X82_4 h, (List.forall_mem_cons.mpr ⟨X82_5 h, (List.forall_mem_cons.mpr ⟨X82_6 h, (List.forall_mem_cons.mpr ⟨X82_7 h, (List.forall_mem_cons.mpr ⟨X82_8 h, (List.forall_mem_cons.mpr ⟨X82_9 h, (List.forall_mem_cons.mpr ⟨X82_10 h, (List.forall_mem_cons.mpr ⟨X82_11 h, (List.forall_mem_cons.mpr ⟨X82_12 h, (List.forall_mem_cons.mpr ⟨X82_13 h, (List.forall_mem_cons.mpr ⟨X82_14 h, (List.forall_mem_cons.mpr ⟨X82_15 h, (List.forall_mem_cons.mpr ⟨X82_16 h, (List.forall_mem_cons.mpr ⟨X82_17 h, (List.forall_mem_cons.mpr ⟨X82_18 h, (List.forall_mem_cons.mpr ⟨X82_19 h, (List.forall_mem_cons.mpr ⟨X82_20 h, (List.forall_mem_cons.mpr ⟨X82_21 h, (List.forall_mem_cons.mpr ⟨X82_22 h, (List.forall_mem_cons.mpr ⟨X82_23 h, (List.forall_mem_cons.mpr ⟨X82_24 h, (List.forall_mem_cons.mpr ⟨X82_25 h, (List.forall_mem_cons.mpr ⟨X82_26 h, (List.forall_mem_cons.mpr ⟨X82_27 h, (List.forall_mem_cons.mpr ⟨X82_28 h, (List.forall_mem_cons.mpr ⟨X82_29 h, (List.forall_mem_cons.mpr ⟨X82_30 h, (List.forall_mem_cons.mpr ⟨X82_31 h, (List.forall_mem_cons.mpr ⟨X82_32 h, (List.forall_mem_cons.mpr ⟨X82_33 h, (List.forall_mem_cons.mpr ⟨X82_34 h, (List.forall_mem_cons.mpr ⟨X82_35 h, (List.forall_mem_cons.mpr ⟨X82_36 h, (List.forall_mem_cons.mpr ⟨X82_37 h, (List.forall_mem_cons.mpr ⟨X82_38 h, (List.forall_mem_cons.mpr ⟨X82_39 h, (List.forall_mem_cons.mpr ⟨X82_40 h, (List.forall_mem_cons.mpr ⟨X82_41 h, (List.forall_mem_cons.mpr ⟨X82_42 h, (List.forall_mem_cons.mpr ⟨X82_43 h, (List.forall_mem_cons.mpr ⟨X82_44 h, (List.forall_mem_cons.mpr ⟨X82_45 h, (List.forall_mem_cons.mpr ⟨X82_46 h, (List.forall_mem_cons.mpr ⟨X82_47 h, (List.forall_mem_cons.mpr ⟨X82_48 h, (List.forall_mem_cons.mpr ⟨X82_49 h, (List.forall_mem_cons.mpr ⟨X82_50 h, (List.forall_mem_cons.mpr ⟨X82_51 h, (List.forall_mem_cons.mpr ⟨X82_52 h, (List.forall_mem_cons.mpr ⟨X82_53 h, (List.forall_mem_cons.mpr ⟨X82_54 h, (List.forall_mem_cons.mpr ⟨X82_55 h, (List.forall_mem_cons.mpr ⟨X82_56 h, (List.forall_mem_cons.mpr ⟨X82_57 h, (List.forall_mem_cons.mpr ⟨X82_58 h, (List.forall_mem_cons.mpr ⟨X82_59 h, (List.forall_mem_cons.mpr ⟨X82_60 h, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end T27.Cov
#print axioms T27.Cov.X82
