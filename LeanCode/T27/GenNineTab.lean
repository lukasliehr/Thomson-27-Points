import T27.GenNineUse
import T27.HullCertData9
import T27.GenRest

/-! # Searched classes: the hulls that are left are hulls of the list `HL`, or rows -/

noncomputable section
namespace T27.Gen
open Finset T27.Hull27 CaseGeometry T27.Cls

/-- the individual tests -/
def Priced : Prop := ∀ k < nL, NoHull (hullAt HL k)

/-- the hulls `0, ..., m - 1` of `HH` are the hulls `off, ...` of `HL` -/
def eqL (HH off m : ℕ) : Bool := (List.range m).all fun k => Nat.beq (hullAt HH k) (hullAt HL (Nat.add off k))

/-- a searched class: the first `m` hulls that are left are in `HL`, the others are rows -/
theorem Among.finish (h07 : S07) (pr : Priced) {HH nH a b off m : ℕ} (h : Among HH nH a b) (e : eqL HH off m = true) (le : off + m ≤ nL)
    (rows : ∀ k, m ≤ k → k < nH → ∃ l, rowChk (hullAt HH k) row81 l = true ∨ rowChk (hullAt HH k) row82 l = true ∨ rowChk (hullAt HH k) row209 l = true ∨
      rowChk (hullAt HH k) row161 l = true) : Done fun x y => x = a ∧ y = b :=
  h.done h07 fun k hk => by
    rcases Nat.lt_or_ge k m with l | l
    · right
      have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp e k (List.mem_range.mpr l))
      rw [this]; exact pr (off + k) (by omega)
    · exact .inl (rows k l hk)

end T27.Gen
#print axioms T27.Gen.Among.finish
