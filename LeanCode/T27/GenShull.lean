import T27.GenPlan
import T27.EightDeg
import T27.HullCertFinal9
import T27.HullCertPriced

/-! # The hull of a minimizer is one of the four rows

`T27.Gen.shull : S07 → SHull`: the plan of the search with the bound of the degrees (`T27.C8.sdeg`), the test with nine labels (`T27.HC9.hull9_none`) and the
individual tests (`T27.Gen.priced`). -/

theorem T27.Gen.none9 (h07 : T27.S07) : T27.Gen.None9 T27.HC9.test :=
  fun _ hY A _ _ _ h g => T27.HC9.hull9_none h07 hY A h g

theorem T27.Gen.shull (h07 : T27.S07) : T27.SHull :=
  T27.Gen.hull h07 (T27.C8.sdeg h07) (T27.Gen.none9 h07) (T27.Gen.priced h07)
#check @T27.Gen.shull
#print axioms T27.Gen.shull
