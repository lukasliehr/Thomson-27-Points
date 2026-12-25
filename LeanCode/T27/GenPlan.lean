import T27.GenHull
import T27.GenNineTab
import T27.GenKR60
import T27.GenKR52
import T27.GenKR43
import T27.GenKR34
import T27.GenKR15
import T27.GenKR06
import T27.GenK50
import T27.GenK51
import T27.GenK40
import T27.GenK41
import T27.GenK42
import T27.GenK30
import T27.GenK31
import T27.GenK32
import T27.GenK33
import T27.GenK20
import T27.GenK21
import T27.GenK22
import T27.GenK23
import T27.GenK24
import T27.GenK10
import T27.GenK11
import T27.GenK12
import T27.GenK13
import T27.GenK14
import T27.GenK00
import T27.GenK01
import T27.GenK02
import T27.GenK03
import T27.GenK04
import T27.GenK05

/-! # The hull of a minimizer is one of the four rows

Open parts as hypotheses: all degrees are at most 7 (`SDeg`), the test with nine labels (`None9`), and the individual tests (`Priced`). -/

namespace T27.Gen
open T27.Cls

theorem hull (h07 : S07) (deg : SDeg) (no9 : None9 T27.HC9.test) (pr : Priced) : SHull := by
  refine plan deg (done_of (GenKR60.shut h07)) (done_of (GenKR52.shut h07)) (done_of (GenKR43.shut h07)) (done_of (GenKR34.shut h07))
    (done_of (GenKR15.shut h07)) (done_of (GenKR06.shut h07)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GenK00.done h07 no9 pr
  · exact GenK01.done h07 no9 pr
  · exact GenK02.done h07 no9 pr
  · exact done_of (GenK03.shut h07)
  · exact done_of (GenK04.shut h07)
  · exact done_of (GenK05.shut h07)
  · exact GenK10.done h07 no9 pr
  · exact GenK11.done h07 no9 pr
  · exact GenK12.done h07 no9 pr
  · exact done_of (GenK13.shut h07)
  · exact done_of (GenK14.shut h07)
  · exact GenK20.done h07 no9 pr
  · exact GenK21.done h07 no9 pr
  · exact GenK22.done h07 no9 pr
  · exact GenK23.done h07
  · exact done_of (GenK24.shut h07)
  · exact done_of (GenK30.shut h07)
  · exact GenK31.done h07 no9 pr
  · exact GenK32.done h07 no9 pr
  · exact done_of (GenK33.shut h07)
  · exact done_of (GenK40.shut h07)
  · exact done_of (GenK41.shut h07)
  · exact done_of (GenK42.shut h07)
  · exact done_of (GenK50.shut h07)
  · exact done_of (GenK51.shut h07)

end T27.Gen
#print axioms T27.Gen.hull
