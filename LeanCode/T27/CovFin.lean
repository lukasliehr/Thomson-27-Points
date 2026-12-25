import T27.OnePiece
import T27.CovMain
import T27.CovX81
import T27.CovX82
import T27.CovX209
import T27.CovX161

/-! # The special hulls with all pieces: only the lists of long edges are left as hypotheses. Made by `work/cov/genmain.py`. -/
noncomputable section
namespace T27.Cov
open CaseGeometry

theorem pieces (h7 : S07) : PieceAll := pieceAll One.piece_sound h7
theorem no81_of (h7 : S07) (L : LongList row81 (S81.map fun s => lbs s.D)) {Y : Config} (hY : minimizes Y) (A : Faceted Y) : ¬ IsRow A row81 :=
  no81 L (X81 (pieces h7)) hY A
theorem no82_of (h7 : S07) (L : LongList row82 (S82.map fun s => lbs s.D)) {Y : Config} (hY : minimizes Y) (A : Faceted Y) : ¬ IsRow A row82 :=
  no82 L (X82 (pieces h7)) hY A
theorem no209_of (h7 : S07) (L : LongList row209 (S209.map fun s => lbs s.D)) {Y : Config} (hY : minimizes Y) (A : Faceted Y) : ¬ IsRow A row209 :=
  no209 L (X209 (pieces h7)) hY A
theorem snear_of (h7 : S07) (L : LongList row161 (S161.map fun s => lbs s.D)) : SNear := snear h7 L (X161 (pieces h7))
theorem sout_of (h7 : S07) (L81 : LongList row81 (S81.map fun s => lbs s.D)) (L82 : LongList row82 (S82.map fun s => lbs s.D)) (L209 : LongList row209 (S209.map fun s => lbs s.D)) : SOut := fun _ hY A =>
  ⟨no81_of h7 L81 hY A, no82_of h7 L82 hY A, no209_of h7 L209 hY A⟩
end T27.Cov
#print axioms T27.Cov.no81_of
#print axioms T27.Cov.no82_of
#print axioms T27.Cov.no209_of
#print axioms T27.Cov.snear_of
#print axioms T27.Cov.sout_of
