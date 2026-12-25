import T27.EightRD
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.C8.R
open T27.Cls T27.Face T27.Face.K

theorem s72 : words (leaf T L7 B7 0 0 7) 117901063 6 2 2 65536 = true := by decide +kernel
theorem s73 : words (leaf T L7 B7 0 0 7) 117901063 6 3 2 16777216 = true := by decide +kernel
end T27.C8.R
