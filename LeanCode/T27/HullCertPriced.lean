import T27.HullCertPA
import T27.HullCertPH45
import T27.HullCertPH60
import T27.HullCertPH92
import T27.HullCertPH94
import T27.HullCertPH106
import T27.HullCertPH108
import T27.HullCertPH109
import T27.HullCertPH110
import T27.HullCertPH111
import T27.HullCertPH208
import T27.HullCertPH323
import T27.HullCertPH330
import T27.HullCertPH420
import T27.HullCertPH524
import T27.HullCertPH105
import T27.HullCertPH107

/-! # The hulls of the list `HL` do not belong to a minimizer; written by work/price/pfinal.py -/
namespace T27.Gen
theorem priced (h07 : S07) : Priced := HC1.priced_of (l := HC1.PA.L ++ (HC1.PH45.L ++ (HC1.PH60.L ++ (HC1.PH92.L ++ (HC1.PH94.L ++ (HC1.PH106.L ++ (HC1.PH108.L ++ (HC1.PH109.L ++ (HC1.PH110.L ++ (HC1.PH111.L ++ (HC1.PH208.L ++ (HC1.PH323.L ++ (HC1.PH330.L ++ (HC1.PH420.L ++ (HC1.PH524.L ++ (HC1.PH105.L ++ (HC1.PH107.L))))))))))))))))) (by decide +kernel) (HC1.nh_app (HC1.PA.all h07) (HC1.nh_app (HC1.PH45.all h07) (HC1.nh_app (HC1.PH60.all h07) (HC1.nh_app (HC1.PH92.all h07) (HC1.nh_app (HC1.PH94.all h07) (HC1.nh_app (HC1.PH106.all h07) (HC1.nh_app (HC1.PH108.all h07) (HC1.nh_app (HC1.PH109.all h07) (HC1.nh_app (HC1.PH110.all h07) (HC1.nh_app (HC1.PH111.all h07) (HC1.nh_app (HC1.PH208.all h07) (HC1.nh_app (HC1.PH323.all h07) (HC1.nh_app (HC1.PH330.all h07) (HC1.nh_app (HC1.PH420.all h07) (HC1.nh_app (HC1.PH524.all h07) (HC1.nh_app (HC1.PH105.all h07) (HC1.PH107.all h07)))))))))))))))))
end T27.Gen
#print axioms T27.Gen.priced
