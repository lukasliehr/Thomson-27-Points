import T27.CovNear
import T27.Cov81
import T27.Cov82
import T27.Cov209
import T27.Cov161

/-! # The special hulls from the covers

`Excl` and `Bound` for the pieces and `LongList` for the long edges are hypotheses. Made by `work/cov/genmain.py`. -/
noncomputable section
namespace T27.Cov
open T27.One T27.One.K CaseGeometry T27.Cov.K

theorem ok81 : Ok row81 R81 := ⟨by decide +kernel, R81_ro⟩
/-- Row 81 is impossible, if its long edges are in the list and the pieces are excluded. -/
theorem no81 (L : LongList row81 (S81.map fun s => lbs s.D)) (X : ∀ p ∈ P81, Excl R81 p.st) {Y : Config} (hY : minimizes Y) (A : Faceted Y) :
    ¬ IsRow A row81 := out_of_cover ok81 (List.all_eq_true.mp A81_ok) (List.all_eq_true.mp P81_ok) S81_ok L X hY A

theorem ok82 : Ok row82 R82 := ⟨by decide +kernel, R82_ro⟩
/-- Row 82 is impossible, if its long edges are in the list and the pieces are excluded. -/
theorem no82 (L : LongList row82 (S82.map fun s => lbs s.D)) (X : ∀ p ∈ P82, Excl R82 p.st) {Y : Config} (hY : minimizes Y) (A : Faceted Y) :
    ¬ IsRow A row82 := out_of_cover ok82 (List.all_eq_true.mp A82_ok) (List.all_eq_true.mp P82_ok) S82_ok L X hY A

theorem ok209 : Ok row209 R209 := ⟨by decide +kernel, R209_ro⟩
/-- Row 209 is impossible, if its long edges are in the list and the pieces are excluded. -/
theorem no209 (L : LongList row209 (S209.map fun s => lbs s.D)) (X : ∀ p ∈ P209, Excl R209 p.st) {Y : Config} (hY : minimizes Y) (A : Faceted Y) :
    ¬ IsRow A row209 := out_of_cover ok209 (List.all_eq_true.mp A209_ok) (List.all_eq_true.mp P209_ok) S209_ok L X hY A

/-- Three of the four hulls are impossible. -/
theorem sout (L81 : LongList row81 (S81.map fun s => lbs s.D)) (X81 : ∀ p ∈ P81, Excl R81 p.st)
    (L82 : LongList row82 (S82.map fun s => lbs s.D)) (X82 : ∀ p ∈ P82, Excl R82 p.st)
    (L209 : LongList row209 (S209.map fun s => lbs s.D)) (X209 : ∀ p ∈ P209, Excl R209 p.st)
    : SOut := fun _ hY A =>
  ⟨no81 L81 X81 hY A, no82 L82 X82 hY A, no209 L209 X209 hY A⟩

theorem P161_wd : ∀ p ∈ P161, wdK p.st = true := List.all_eq_true.mp (by decide +kernel : List.all P161 (fun p => wdK p.st) = true)
/-- Row 161: every minimizer is near the reference. -/
theorem snear (h7 : S07) (L : LongList row161 (S161.map fun s => lbs s.D)) (X : ∀ p ∈ P161, Bound R161 t161 p.st) : SNear :=
  snear_of_cover h7 (List.all_eq_true.mp A161_ok) (List.all_eq_true.mp P161_ok) S161_ok P161_wd L X
end T27.Cov
#print axioms T27.Cov.no81
#print axioms T27.Cov.no82
#print axioms T27.Cov.no209
#print axioms T27.Cov.sout
#print axioms T27.Cov.snear
