import T27.CovList
import T27.CovSound
import T27.Cov161
import T27.HullCertPR161

/-! The long edges of a minimizer with the hull `row161`: from the tree to the list of the cover. Made by `work/cov/genlink.py`. -/
set_option maxRecDepth 100000
namespace T27.Cov
open CaseGeometry
theorem long161 (h7 : S07) : LongList row161 (S161.map fun s => lbs s.D) :=
  LongList.of_rowList (HC1.PR161.list h7) (by decide +kernel) (by decide +kernel)
end T27.Cov
#print axioms T27.Cov.long161
