import T27.CovFin
import T27.CovL81
import T27.CovL82
import T27.CovL209
import T27.CovL161

/-! # `SOut` and `SNear` from the separation S07. Made by `work/cov/genlink.py`. -/
namespace T27.Cov
open CaseGeometry
theorem no81_all (h7 : S07) {Y : Config} (hY : minimizes Y) (A : Faceted Y) : ¬ IsRow A row81 := no81_of h7 (long81 h7) hY A
theorem no82_all (h7 : S07) {Y : Config} (hY : minimizes Y) (A : Faceted Y) : ¬ IsRow A row82 := no82_of h7 (long82 h7) hY A
theorem no209_all (h7 : S07) {Y : Config} (hY : minimizes Y) (A : Faceted Y) : ¬ IsRow A row209 := no209_of h7 (long209 h7) hY A
theorem snear_all (h7 : S07) : SNear := snear_of h7 (long161 h7)
theorem sout_all (h7 : S07) : SOut := fun _ hY A => ⟨no81_all h7 hY A, no82_all h7 hY A, no209_all h7 hY A⟩
end T27.Cov
#print axioms T27.Cov.no81_all
#print axioms T27.Cov.no82_all
#print axioms T27.Cov.no209_all
#print axioms T27.Cov.snear_all
#print axioms T27.Cov.sout_all
