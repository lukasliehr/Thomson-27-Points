module

public import T27.RefCertD3
public import CAP.PSD.Kernel

/-! Kernel check: the global matrix is positive definite. -/

public section
namespace T27.Ref.Cert
set_option Elab.async false
theorem psd_ok : CAP.PSD.check pM rowsM colsM = true := by decide +kernel
end T27.Ref.Cert
