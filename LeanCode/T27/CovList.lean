import T27.CovDef
import T27.HullCertPState

/-! # The lists of long edges in the two forms

The search for long edges speaks about masks of the 75 edges, the covers about sets of pairs. -/
noncomputable section
namespace T27.Cov
open CaseGeometry

/-- Every minimizer with the hull `r` has, after a relabelling, its long and its short edges in the two masks of a pair of the list. -/
def MaskList (r : ℕ) (es : List (Label × Label)) (K : List (ℕ × ℕ)) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, (∃ σ : Equiv.Perm Label, ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) →
    ∃ σ : Equiv.Perm Label, (∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) ∧
      ∃ p ∈ K, ∀ e i j, es[e]? = some (i, j) →
        (p.1.testBit e = true → 0.9 < chord Y (σ i) (σ j)) ∧ (p.2.testBit e = true → chord Y (σ i) (σ j) ≤ 0.9)

/-- The edges in the list: all edges, and nothing else. -/
def EsOk (r : ℕ) (es : List (Label × Label)) : Prop :=
  (∀ p ∈ es, adjacent r p.1 p.2 = true) ∧ ∀ i j : Label, adjacent r i j = true → (i, j) ∈ es ∨ (j, i) ∈ es
/-- The set `D` is the set of the first mask, and the second mask is the complement. -/
def MkOk (es : List (Label × Label)) (p : ℕ × ℕ) (D : List (Label × Label)) : Prop :=
  (∀ d ∈ D, d ∈ es) ∧ ∀ e : Fin es.length, if es[e] ∈ D then p.1.testBit e = true else p.2.testBit e = true
instance (r es) : Decidable (EsOk r es) := by unfold EsOk; infer_instance
instance (es p D) : Decidable (MkOk es p D) := by unfold MkOk; infer_instance

theorem LongList.of_masks {r : ℕ} {es : List (Label × Label)} {K : List (ℕ × ℕ)} {L : List (List (Label × Label))} (H : MaskList r es K)
    (h1 : EsOk r es) (h2 : ∀ p ∈ K, ∃ D ∈ L, MkOk es p D) : LongList r L := by
  intro Y hY A hA
  obtain ⟨σ, hσ, p, hp, m⟩ := H Y hY A hA
  obtain ⟨D, hD, d1, d2⟩ := h2 p hp
  refine ⟨D, hD, σ, hσ, fun i j => ?_⟩
  have com : ∀ i j, chord Y (σ i) (σ j) = chord Y (σ j) (σ i) := fun i j => norm_sub_rev _ _
  have fwd : ∀ i j, (i, j) ∈ es → 0.9 < chord Y (σ i) (σ j) → (i, j) ∈ D := by
    intro i j he hc
    obtain ⟨e, hl, he⟩ := List.getElem_of_mem he
    by_contra hn
    have := d2 ⟨e, hl⟩
    rw [Fin.getElem_fin, he, if_neg hn] at this
    exact absurd hc (not_lt.mpr ((m e i j (by rw [List.getElem?_eq_getElem hl, he])).2 this))
  have bwd : ∀ i j, (i, j) ∈ D → adjacent r i j = true ∧ 0.9 < chord Y (σ i) (σ j) := by
    intro i j hd
    have he := d1 _ hd
    refine ⟨h1.1 _ he, ?_⟩
    obtain ⟨e, hl, he⟩ := List.getElem_of_mem he
    have := d2 ⟨e, hl⟩
    rw [Fin.getElem_fin, he, if_pos hd] at this
    exact (m e i j (by rw [List.getElem?_eq_getElem hl, he])).1 this
  constructor
  · rintro ⟨h, c⟩
    rw [Faceted.Edge, hσ] at h
    rcases h1.2 i j h with q | q
    · exact .inl (fwd i j q c)
    · exact .inr (fwd j i q (com i j ▸ c))
  · have sy : adjacent r i j = adjacent r j i := by
      rw [← hσ, ← hσ]
      exact A.mask_sym _ _
    rintro (h | h)
    · obtain ⟨u, v⟩ := bwd i j h
      exact ⟨by rw [Faceted.Edge, hσ]; exact u, v⟩
    · obtain ⟨u, v⟩ := bwd j i h
      exact ⟨by rw [Faceted.Edge, hσ, sy]; exact u, com i j ▸ v⟩

/-- The same from the statement `RowList` of the trees. -/
theorem LongList.of_rowList {r : ℕ} {es : List (Label × Label)} {K : List (ℕ × ℕ)} {L : List (List (Label × Label))} (H : HC1.RowList r es K)
    (h1 : EsOk r es) (h2 : ∀ p ∈ K, ∃ D ∈ L, MkOk es p D) : LongList r L := LongList.of_masks H h1 h2

/-! ### Sets up to the automorphisms of the hull -/
/-- `g` is an automorphism of the hull (the list of the images of the labels). -/
def im (g : List Label) (i : Label) : Label := g.getD i.val 0
def AutOk (r : ℕ) (g : List Label) : Prop :=
  (∀ i j : Label, im g i = im g j → i = j) ∧ ∀ i j : Label, adjacent r (im g i) (im g j) = adjacent r i j
/-- `g` carries the set `D` to the set `D'`, up to the order in the pairs. -/
def ImOk (g : List Label) (D D' : List (Label × Label)) : Prop :=
  (∀ d ∈ D, (im g d.1, im g d.2) ∈ D' ∨ (im g d.2, im g d.1) ∈ D') ∧
    ∀ e ∈ D', e ∈ D.map (fun d => (im g d.1, im g d.2)) ∨ e ∈ D.map (fun d => (im g d.2, im g d.1))
instance (r g) : Decidable (AutOk r g) := by unfold AutOk; infer_instance
instance (g : List Label) (D D' : List (Label × Label)) : Decidable (ImOk g D D') :=
  @instDecidableAnd _ _ (List.decidableBAll (p := fun d => (im g d.1, im g d.2) ∈ D' ∨ (im g d.2, im g d.1) ∈ D') D)
    (List.decidableBAll (p := fun e => e ∈ D.map (fun d => (im g d.1, im g d.2)) ∨ e ∈ D.map (fun d => (im g d.2, im g d.1))) D')

theorem ImOk.iff {g : List Label} (inj : ∀ i j : Label, im g i = im g j → i = j) {D D' : List (Label × Label)} (h : ImOk g D D') (i j : Label) :
    ((i, j) ∈ D ∨ (j, i) ∈ D) ↔ ((im g i, im g j) ∈ D' ∨ (im g j, im g i) ∈ D') := by
  have back : ∀ i j, (im g i, im g j) ∈ D' → (i, j) ∈ D ∨ (j, i) ∈ D := by
    intro i j he
    rcases h.2 _ he with u | u <;> obtain ⟨⟨a, b⟩, hd, e⟩ := List.mem_map.mp u
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [show a = i from inj _ _ e1, show b = j from inj _ _ e2] at hd
      exact .inl hd
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [show b = i from inj _ _ e1, show a = j from inj _ _ e2] at hd
      exact .inr hd
  constructor
  · rintro (q | q)
    · exact h.1 _ q
    · exact (h.1 _ q).symm
  · rintro (q | q)
    · exact back i j q
    · exact (back j i q).symm

/-- A list may be replaced by one that contains an image of each of its sets. -/
theorem LongList.of_images {r : ℕ} {L L' : List (List (Label × Label))} (H : LongList r L') {M : List (List Label)} (hM : ∀ g ∈ M, AutOk r g)
    (h : ∀ D' ∈ L', ∃ D ∈ L, ∃ g ∈ M, ImOk g D D') : LongList r L := by
  intro Y hY A hA
  obtain ⟨D', hD', σ, a, l⟩ := H Y hY A hA
  obtain ⟨D, hD, g, hg, e⟩ := h D' hD'
  obtain ⟨inj, ad⟩ := hM g hg
  let τ : Equiv.Perm Label := Equiv.ofBijective (im g) (Finite.injective_iff_bijective.mp fun i j => inj i j)
  refine ⟨D, hD, τ.trans σ, fun i j => ?_, fun i j => ?_⟩
  · exact (a (im g i) (im g j)).trans (ad i j)
  · exact (l (im g i) (im g j)).trans (e.iff inj i j).symm
end T27.Cov
#print axioms T27.Cov.LongList.of_rowList
#print axioms T27.Cov.LongList.of_masks
#print axioms T27.Cov.LongList.of_images
