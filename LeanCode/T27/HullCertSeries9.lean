import T27.HullCertData9
import T27.HullCertGeo
import T27.FaceOuter
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
/-! # The table with nine labels: checks of the energy series, the sides and the constants (written by work/face/fin9.py) -/
namespace T27.Nine
open T27.Cls T27.Face T27.Face.K
theorem ve : vecs T.X b [0, 1, 2, 3] = true := by decide +kernel
theorem sS : chkS p (K.sum H) H rowS (vS b) = true := by decide +kernel
theorem sL : chkL p (K.sum H) H rowL (vL b) = true := by decide +kernel
theorem ou : outOK 1134503866941667986143541334648056457619674836471095626110665786221268201568912028156408931347775536033476809532312754097331684299884724203331627335435786915422798797948806666521214607112348737236205441118127012028555106130125335760617903854636122194680820545543017511614811209728 567251933470833993071770667324028228809837418235547813055332893110634100784456014078204465673887768016738404766156377048665842149942362101665813667717893457711399398974403333260607303556174368618102720559063506014277553065062667880308951927318061097340410272771508755807405604864 p H [1202, 1484, 1766, 1907, 1977, 2048] [1067] [949, 963, 970, 977, 1033] [948, 962, 976, 1032] = true := by decide +kernel
/-- the data of the certificate -/
def C9 : HC1.Dat := ⟨p, m, H, b, T⟩
theorem ok : C9.OK where
  len := by decide +kernel
  side := ⟨by decide +kernel, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := fun c hc o ho => (vecs_sound ve).2.1 c (by simp; omega) o (by simp; omega)
  edge := fun c hc o ho => (vecs_sound ve).2.2 c (by simp; omega) o (by simp; omega)
end T27.Nine
