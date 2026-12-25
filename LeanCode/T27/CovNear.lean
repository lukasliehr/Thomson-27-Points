import T27.CovSound
import T27.RefCompareProof
import T27.OneRow161
import T27.Basics

/-! # From the Gram bound of a piece to the hypotheses of the stationary comparison -/
noncomputable section
namespace T27.Cov
open T27.One T27.One.K CaseGeometry T27.Cov.K T27.Ref T27.Ref.Cert
open scoped RealInnerProductSpace

theorem ok161 : Ok row161 R161 := ⟨by decide +kernel, by decide +kernel⟩

/-! ### The products `t161` are those of the reference configuration up to `2^-14` -/
def tN (i j : Label) : ℕ := One.K.fld (t161.getD (max i j).val 0) (min i j).val
def refOk (i j : Label) : Bool :=
  Nat.ble 4398046511104 (sN sT (cls i j) ^ 2 + tN (toRow i) (toRow j) * 134217728 + 134217728) &&
    Nat.ble ((sN sT (cls i j) + 2) ^ 2 + tN (toRow i) (toRow j) * 134217728) (4398046511104 + 134217728)
theorem ref_all : ∀ i j : Label, i < j → refOk i j = true := by decide +kernel

theorem tau_symm (t : List ℕ) (i j : Label) : tau t i j = tau t j i := by unfold tau; rw [max_comm, min_comm]

theorem ref_conf {a b : ℝ} (h : Critical a b) {i j : Label} (hij : i < j) :
    |⟪conf a b i, conf a b j⟫ - tau t161 (toRow i) (toRow j)| ≤ 1 / 16384 := by
  obtain ⟨c1, c2⟩ := chord_in h (chord_all i j hij)
  obtain ⟨r1, r2⟩ := Bool.and_eq_true_iff.mp (ref_all i j hij)
  have r1 := Nat.le_of_ble_eq_true r1
  have r2 := Nat.le_of_ble_eq_true r2
  have s := Ref.chord_sq h i j
  have e : tau t161 (toRow i) (toRow j) = (tN (toRow i) (toRow j) : ℝ) / 16384 - 1 := rfl
  have n : 0 ≤ chord (conf a b) i j := norm_nonneg _
  rw [e]
  generalize tN (toRow i) (toRow j) = T at r1 r2
  generalize sN sT (cls i j) = S at c1 c2 r1 r2
  generalize chord (conf a b) i j = c at c1 c2 s n
  generalize ⟪conf a b i, conf a b j⟫ = p at s
  have r1 : (4398046511104 : ℝ) ≤ (S : ℝ) ^ 2 + T * 134217728 + 134217728 := by exact_mod_cast r1
  have r2 : ((S : ℝ) + 2) ^ 2 + T * 134217728 ≤ 4398046511104 + 134217728 := by exact_mod_cast r2
  have S0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have q1 : (S : ℝ) ^ 2 ≤ (2 ^ 20 * c) ^ 2 := pow_le_pow_left₀ S0 c1.le 2
  have q2 : (2 ^ 20 * c) ^ 2 ≤ ((S : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) c2.le 2
  rw [mul_pow, s] at q1 q2
  rw [abs_le]
  constructor <;> norm_num at q1 q2 ⊢ <;> linarith

theorem ref_row {a b : ℝ} (h : Critical a b) {i j : Label} (hij : i ≠ j) :
    |⟪refRow a b i, refRow a b j⟫ - tau t161 i j| ≤ 1 / 16384 := by
  have ne : fromRow i ≠ fromRow j := fun e => hij (by rw [← toRow_fromRow i, e, toRow_fromRow])
  unfold refRow
  rcases lt_or_gt_of_ne ne with c | c
  · have := ref_conf h c
    rwa [toRow_fromRow, toRow_fromRow] at this
  · have := ref_conf h c
    rwa [toRow_fromRow, toRow_fromRow, real_inner_comm, tau_symm] at this

theorem gram_le {a b : ℝ} (h : Critical a b) {Y : Config} {σ : Equiv.Perm Label}
    (g : T27.pairs (fun i j => (product Y (σ i) (σ j) - tau t161 i j) ^ 2) < 149 / 100) : gram (refRow a b) (Y ∘ σ) ≤ g1 := by
  have le : gram (refRow a b) (Y ∘ σ) ≤ T27.pairs fun i j => 201 / 200 * (product Y (σ i) (σ j) - tau t161 i j) ^ 2 + 201 / 16384 ^ 2 := by
    refine T27.pairs_mono fun i j hij => ?_
    have r := abs_le.mp (ref_row h hij.ne)
    change (product Y (σ i) (σ j) - ⟪refRow a b i, refRow a b j⟫) ^ 2 ≤ _
    generalize product Y (σ i) (σ j) = p
    generalize ⟪refRow a b i, refRow a b j⟫ = q at r
    generalize tau t161 i j = t at r
    have e : (q - t) ^ 2 ≤ (1 / 16384) ^ 2 := sq_le_sq' r.1 r.2
    nlinarith [sq_nonneg ((p - t) + 200 * (q - t))]
  rw [pairs_add, pairs_mul, pairs_const] at le
  unfold g1
  norm_num at le ⊢
  linarith

/-! ### The windows of the chords -/
/-- Only the edges of the list `loose` may be long in the piece. -/
def wdK (st : ℕ) : Bool :=
  allN (fun k => Nat.ble 20 (loS (sta st k)) || decide ((lb27 (R161.es.getD k e00).y, lb27 (R161.es.getD k e00).z) ∈ loose)) 75
def edN (i j : Label) : ℕ := idx i.val j.val R161.es 0
theorem ed_all : ∀ i j : Label, i < j → ad R161 i j = true →
    edN i j < 75 ∧ lb27 (R161.es.getD (edN i j) e00).y = i ∧ lb27 (R161.es.getD (edN i j) e00).z = j := by decide +kernel

theorem edge_lt (h7 : S07) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {i j : Label} (e : A.Edge i j) : chord Y i j < 1.1005 := by
  have cap := s19 h7 Y hY
  have lo : 2 * 0.8351 ^ 2 - 1 < ⟪Y i, Y j⟫ :=
    edge_inner A hY.1 (fun n hn => (cap n hn).imp fun i h => lt_trans (by norm_num) h) (s15 h7 Y hY A) (by norm_num) cap e
  have s := chord_sq hY.1.2 i j
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [s]
  norm_num at lo ⊢
  linarith

theorem near_of_cells (h7 : S07) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {σ : Equiv.Perm Label} (f : Fits R161 A σ) {st : ℕ}
    (c : Cells R161 st Y σ) (w : wdK st = true) : Near (Y ∘ σ) := by
  have ne : ∀ {i j : Label}, i ≠ j → σ i ≠ σ j := fun h => σ.injective.ne h
  have sh : ∀ i j, i < j → adjacent row161 i j = true → (i, j) ∉ loose → chord Y (σ i) (σ j) ≤ 0.9 := by
    intro i j hij hr hn
    rw [ok161.row] at hr
    obtain ⟨hk, e1, e2⟩ := ed_all i j hij hr
    have cc := c _ hk
    rw [e1, e2] at cc
    rcases Bool.or_eq_true_iff.mp (allN_all w _ hk) with t | t
    · exact cell_le (Nat.le_of_ble_eq_true t) cc
    · rw [e1, e2] at t
      exact absurd (of_decide_eq_true t) hn
  refine ⟨fun i j hij => ((h7 Y hY).2 _ _ (ne hij)).le, ?_, ?_, ?_⟩
  · intro i j hr h1 h2
    rcases lt_trichotomy i j with q | q | q
    · exact sh i j q hr h1
    · have : ∀ i : Label, adjacent row161 i i = false := by decide +kernel
      rw [q, this] at hr
      exact absurd hr Bool.false_ne_true
    · have : ∀ i j : Label, adjacent row161 i j = adjacent row161 j i := by decide +kernel
      rw [this] at hr
      have := sh j i q hr h2
      rwa [chord, norm_sub_rev] at this
  · intro i j hm
    have hr : adjacent row161 i j = true := by
      have : ∀ p ∈ loose, adjacent row161 p.1 p.2 = true := by decide +kernel
      exact this _ hm
    rw [ok161.row, ← f i j] at hr
    exact (edge_lt h7 hY A hr).le
  · intro i j hij hr
    by_contra hc
    have := s11 h7 Y hY A (σ i) (σ j) ⟨ne hij, (not_le.mp hc).le⟩
    rw [Faceted.Edge, f, ← ok161.row, hr] at this
    exact Bool.noConfusion this

/-- **Row 161.** The hull of the reference configuration: with a cover by pieces that have the Gram bound, every minimizer is near the reference. -/
theorem snear_of_cover (h7 : S07) {P : List Pc} {M : List Au} {S : List Se} (hM : ∀ m ∈ M, auK R161 m = true) (hp : ∀ p ∈ P, pcK p = true)
    (hS : ∀ s ∈ S, seK R161 P M s = true) (hP : ∀ p ∈ P, wdK p.st = true) (L : LongList row161 (S.map fun s => lbs s.D))
    (X : ∀ p ∈ P, Bound R161 t161 p.st) : SNear := by
  intro Y hY A hA a b cr
  obtain ⟨p, hq, σ, f, c⟩ := cover_sound ok161 hM hp hS L hY A hA
  exact ⟨σ, near_of_cells h7 hY A f c (hP p hq), gram_le cr (X p hq Y hY A σ f c)⟩

theorem pieceAll (T : PieceTheorem) (h7 : S07) : PieceAll := T h7 (s11 h7) (s15 h7) (s19 h7) (s23 h7) (s24a h7) (s24c h7)
end T27.Cov
#print axioms T27.Cov.snear_of_cover
