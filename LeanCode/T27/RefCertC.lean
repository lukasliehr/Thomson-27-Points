module

public import T27.RefCertD2

/-! The checks of the pair polynomials. -/

@[expose] public section
namespace T27.Ref.Cert

/-- The part of the pair polynomial that depends on both points has only small coefficients. -/
noncomputable def mixOk (i j : Nat) : Bool :=
  small 216 145 1077 (hP intAr wM (ptD i) (ptD j) (prD i j) (at3 216 17 36 44) (at3 216 75 193 269))
/-- The one-point polynomial has only small coefficients. -/
noncomputable def oneOk (i : Nat) : Bool := small 216 145 101 (onP intAr wM R2N laN ptD prD diD i (at3 216 1 5 25))
end T27.Ref.Cert
