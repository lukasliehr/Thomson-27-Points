import T27.GenJoin

/-! # The hull of a minimizer is one of the four rows, from the classes

`x` vertices of degree 4 and `y` of degree 7. Six regions and 25 single classes together
contain all pairs, because `12 + y - 2 x` vertices have degree 5 and `15 + x - 2 y` degree 6. -/
noncomputable section
namespace T27.Gen
open Finset T27.Hull27 CaseGeometry T27.Cls

/-- All degrees of the hull are at most 7. -/
def SDeg : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ v, (A.atlas.nbr v).card ≤ 7

/-- The hull `F` is impossible for a minimizer with all degrees at most 7. -/
def NoHull (F : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → ¬ (Fit A.atlas F ∨ Fit (flip A.atlas) F)

/-- The hull is one of the first `nH` hulls of the list, or its mirror image. -/
def Among (HH nH a b : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b →
  ∃ k < nH, Fit A.atlas (hullAt HH k) ∨ Fit (flip A.atlas) (hullAt HH k)

/-- **A searched class**: the hulls that are left -/
theorem search_among (h07 : S07) {HH nH n5 n6 a b B : ℕ} {n K : ℕ → ℕ} {C : CD} {O : List ℕ} {t : Tr} {D : List Gen.Cls}
    (left : Left HH nH D ⟨B, t⟩ [a, n5, n6, b]) (S : Slack C O n K a b B t) (e1 : n5 = n 1) (e2 : n6 = n 2)
    (val : ∀ E ∈ D, ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b → Valid A.atlas E) :
    Among HH nH a b := fun Y hY A h7 ha hb => by
  subst e1 e2
  exact left _ _ (S.input h07 hY A h7 ha hb) fun E hE => val E hE Y hY A h7 ha hb

/-- Every hull that is left is a row or impossible. -/
theorem Among.done (h07 : S07) {HH nH a b : ℕ} (h : Among HH nH a b)
    (each : ∀ k < nH, (∃ l, rowChk (hullAt HH k) row81 l = true ∨ rowChk (hullAt HH k) row82 l = true ∨ rowChk (hullAt HH k) row209 l = true ∨
      rowChk (hullAt HH k) row161 l = true) ∨ NoHull (hullAt HH k)) : Done fun x y => x = a ∧ y = b := by
  rintro Y hY A h7 ⟨ha, hb⟩
  obtain ⟨k, hk, fit⟩ := h Y hY A h7 ha hb
  obtain ⟨reg, pure, -⟩ := facts h07 hY A h7
  rcases each k hk with ⟨l, c | c | c | c⟩ | no
  · exact .inl (isRow_of reg pure fit c)
  · exact .inr (.inl (isRow_of reg pure fit c))
  · exact .inr (.inr (.inl (isRow_of reg pure fit c)))
  · exact .inr (.inr (.inr (isRow_of reg pure fit c)))
  · exact absurd fit (no Y hY A h7)

/-- Every pair `x, y` that satisfies the counting equations belongs to one of the predicates of the list. -/
theorem hull_of (h07 : S07) (deg : SDeg) {L : List (ℕ → ℕ → Prop)} (all : ∀ P ∈ L, Done P)
    (cover : ∀ x y, 2 * x ≤ 12 + y → 2 * y ≤ 15 + x → ∃ P ∈ L, P x y) : SHull := by
  intro Y hY A
  have h7 := deg Y hY A
  obtain ⟨-, -, -, -, e1, e2⟩ := facts h07 hY A h7
  obtain ⟨P, m, p⟩ := cover (Cls.cn A.atlas 0) (Cls.cn A.atlas 3) (by omega) (by omega)
  exact all P m Y hY A h7 p

/-- **The plan of classes and regions** -/
theorem plan (deg : SDeg)
    (r60 : Done fun x y => 6 ≤ x ∧ 0 ≤ y) (r52 : Done fun x y => 5 ≤ x ∧ 2 ≤ y) (r43 : Done fun x y => 4 ≤ x ∧ 3 ≤ y)
    (r34 : Done fun x y => 3 ≤ x ∧ 4 ≤ y) (r15 : Done fun x y => 1 ≤ x ∧ 5 ≤ y) (r06 : Done fun x y => 0 ≤ x ∧ 6 ≤ y)
    (one : ∀ p ∈ [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
      (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1)], Done fun x y => x = p.1 ∧ y = p.2) : SHull := by
  intro Y hY A
  have h7 := deg Y hY A
  generalize hx : Cls.cn A.atlas 0 = x at *
  generalize hy : Cls.cn A.atlas 3 = y at *
  by_cases a : 6 ≤ x
  · exact r60 Y hY A h7 (by omega)
  by_cases b : 6 ≤ y
  · exact r06 Y hY A h7 (by omega)
  by_cases c : 5 ≤ x ∧ 2 ≤ y
  · exact r52 Y hY A h7 (by omega)
  by_cases d : 4 ≤ x ∧ 3 ≤ y
  · exact r43 Y hY A h7 (by omega)
  by_cases e : 3 ≤ x ∧ 4 ≤ y
  · exact r34 Y hY A h7 (by omega)
  by_cases f : 1 ≤ x ∧ 5 ≤ y
  · exact r15 Y hY A h7 (by omega)
  refine one (x, y) ?_ Y hY A h7 ⟨hx, hy⟩
  have : x ≤ 5 := by omega
  have : y ≤ 5 := by omega
  interval_cases x <;> interval_cases y <;> first | decide | omega
end T27.Gen
#print axioms T27.Gen.plan
#print axioms T27.Gen.hull_of
#print axioms T27.Gen.search_among
#print axioms T27.Gen.Among.done
