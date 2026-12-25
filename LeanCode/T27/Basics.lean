import T27.TwoS15
import T27.TwoS09
import T27.TwoS10
import T27.TwoS11
import T27.TwoS16
import T27.TwoCap835
import T27.FanCycle
import T27.FanEdge
import T27.FanCharged

/-! The facts about the hull and its neighbourhoods which follow from the separation S07 alone. -/
namespace T27

theorem s11 (h7 : S07) : S11 := Two.s11 h7
theorem s15 (h7 : S07) : S15 := Fan.S15_of Two.fan_cert h7 Two.s10
theorem s16 (h7 : S07) : S16 := Two.s16 h7
theorem s19 (h7 : S07) : S19 := Two.cap835 h7
theorem s23 (h7 : S07) : S23 := S23_of h7 Two.s10
theorem s24a (h7 : S07) : S24a := S24a_of h7 Two.s10 (s15 h7)
theorem s24c (h7 : S07) : S24c :=
  S24c_of h7 Two.s10 (s15 h7) (S17_of h7 (Two.s09 h7) Two.s10 (s11 h7) (s15 h7)) (s19 h7)

end T27
