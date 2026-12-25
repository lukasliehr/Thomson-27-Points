import T27.OnePM81_3
import T27.OnePM81_0
import T27.OnePM81_1
import T27.OnePM81_2
import T27.OnePM81_4
import T27.OnePM81_5
import T27.OnePX81_0
import T27.OnePY81_0
import T27.CovDef
import T27.Cov81

/-! All pieces of the hull `row81`. Made by `work/cov/genmain.py`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace T27.Cov
open T27.One T27.One.K T27.Cov.K
theorem X81_0 (h : PieceAll) : Excl R81 P81_0.st := h.excl R81_ok P_M81_3_ok rfl
theorem X81_1 (h : PieceAll) : Excl R81 P81_1.st := h.excl R81_ok P_M81_0_ok rfl
theorem X81_2 (h : PieceAll) : Excl R81 P81_2.st := h.excl R81_ok P_M81_1_ok rfl
theorem X81_3 (h : PieceAll) : Excl R81 P81_3.st := h.excl R81_ok P_M81_2_ok rfl
theorem X81_4 (h : PieceAll) : Excl R81 P81_4.st := h.excl R81_ok P_M81_4_ok rfl
theorem X81_5 (h : PieceAll) : Excl R81 P81_5.st := h.excl R81_ok P_M81_5_ok rfl
theorem X81_6 (h : PieceAll) : Excl R81 P81_6.st := h.excl R81_ok P_X81_0_ok rfl
theorem X81_7 (h : PieceAll) : Excl R81 P81_7.st := h.excl R81_ok P_Y81_0_ok rfl
theorem X81 (h : PieceAll) : ∀ p ∈ P81, Excl R81 p.st := (List.forall_mem_cons.mpr ⟨X81_0 h, (List.forall_mem_cons.mpr ⟨X81_1 h, (List.forall_mem_cons.mpr ⟨X81_2 h, (List.forall_mem_cons.mpr ⟨X81_3 h, (List.forall_mem_cons.mpr ⟨X81_4 h, (List.forall_mem_cons.mpr ⟨X81_5 h, (List.forall_mem_cons.mpr ⟨X81_6 h, (List.forall_mem_cons.mpr ⟨X81_7 h, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end T27.Cov
#print axioms T27.Cov.X81
