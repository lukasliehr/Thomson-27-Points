import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-!
# The theorem for 27 points: the polyhedron of the minimizer

Let `x` be a configuration of 27 points of `ℝ³` whose coordinates differ from those of the table `Xdec` by at
most `10⁻⁹`. This file proves that the convex hull of `x` is a polyhedron with 75 edges and 50 triangular faces
(`polyhedron_of_close : IsPolyhedron x`). No certificate is used: every numerical fact is a statement about the
table `XdecZ`, which the kernel decides in integers. The points have the labels of `Showcase.lean`. The proof is the
one of the repositories for 16 and 20 points.

**Faces** (`IsFace`). A set `S` of labels is a *face* of `x` if there is a plane `⟨u, p⟩ = c` with `u ≠ 0` such that
all points of `x` lie in the half-space `⟨u, p⟩ ≤ c` and the points of `x` in the plane are exactly those with a label
in `S`, and if `S` is not empty.

**Orientations.** `orient x i j k l` is the determinant of the vectors from the point `i` to the points `j`, `k`,
`l`: six times the oriented volume of the tetrahedron. For the table it is an integer in units of `10⁻⁴⁵`
(`orientZ`), and for `x` it differs from that of the table by at most `10⁻⁶` (`orient_close`). Every determinant that
the proof uses is at least `1/100` in absolute value for the table, so that it has the same sign for `x`
(`orient_pos`, `orient_neg`).

**The triangles are faces** (`tri_face`). For each of the 50 triples the other 24 points lie strictly on one
side of the plane through its three points (`tri_side`). The normal of this plane is the functional of the face.

**Edges and vertices are faces.** The points common to two faces form a face (`isFace_inter`, with the sum of the two
functionals). Every pair of `polyEdges` is the intersection of two of the triangles, and so is every single point
(`edge_faces`, `vertex_faces`).

**There are no other faces** (`face_classify`). Let `S` be a face with the functional `u`.
* If `i < j` are in `S`, then `(i, j)` is an edge. Otherwise a certificate names three points `a, b, c` such that
  the vector from `i` to `j` is a combination of the vectors from `i` to `a`, `b`, `c` with positive coefficients
  (`nonEdgeCert`; the coefficients are quotients of four positive determinants, by Cramer's rule). The functional
  `u` is at most `0` on the three vectors and vanishes on their combination, so that it vanishes on all three, which
  span the space: `u = 0`.
* If `i < j < k` are in `S`, then `u` is a multiple of the normal of the plane through the three points
  (`triple_sign`), so that all points lie on one side of this plane. A triple that is not one of the 50 triangles
  has points strictly on both sides (`nonface_witness`). So the triple is a triangle, and a further point of `S`
  would lie in its plane, which contains no fourth point.
Hence `S` has one point, or the two points of an edge, or the three points of a triangle.
-/

namespace T27.Polyhedron

open Finset

/-! ## The table and the statement -/

/-- The coordinates of the minimizer in units of `10⁻¹⁵`, rounded to integers. -/
def XdecZ : Fin 27 → Fin 3 → ℤ :=
  ![![0, 0, 1000000000000000],
    ![657039161980980, 0, 753856444970348],
    ![203036267021997, 624881376463118, 753856444970348],
    ![-531555848012487, 386197929591025, 753856444970348],
    ![-531555848012487, -386197929591025, 753856444970348],
    ![203036267021997, -624881376463118, 753856444970348],
    ![755109509923555, 548619172260749, 358924270356490],
    ![-288426167562522, 887684467597726, 358924270356490],
    ![-933366684722067, 0, 358924270356490],
    ![-288426167562522, -887684467597726, 358924270356490],
    ![755109509923555, -548619172260749, 358924270356490],
    ![1000000000000000, 0, 0],
    ![309016994374947, 951056516295154, 0],
    ![-809016994374947, 587785252292473, 0],
    ![-809016994374947, -587785252292473, 0],
    ![309016994374947, -951056516295154, 0],
    ![755109509923555, 548619172260749, -358924270356490],
    ![-288426167562522, 887684467597726, -358924270356490],
    ![-933366684722067, 0, -358924270356490],
    ![-288426167562522, -887684467597726, -358924270356490],
    ![755109509923555, -548619172260749, -358924270356490],
    ![657039161980980, 0, -753856444970348],
    ![203036267021997, 624881376463118, -753856444970348],
    ![-531555848012487, 386197929591025, -753856444970348],
    ![-531555848012487, -386197929591025, -753856444970348],
    ![203036267021997, -624881376463118, -753856444970348],
    ![0, 0, -1000000000000000]]

/-- The coordinates of the minimizer, rounded to fifteen decimal places. -/
noncomputable def Xdec (i : Fin 27) (k : Fin 3) : ℝ := (XdecZ i k : ℝ) / 10 ^ 15

/-- The 75 edges of the polyhedron: pairs `i < j` of labels. -/
def polyEdges : List (Fin 27 × Fin 27) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (1, 10), (1, 11), (2, 3), (2, 6), (2, 7),
   (2, 12), (3, 4), (3, 7), (3, 8), (3, 13), (4, 5), (4, 8), (4, 9), (4, 14), (5, 9), (5, 10), (5, 15), (6, 11),
   (6, 12), (6, 16), (7, 12), (7, 13), (7, 17), (8, 13), (8, 14), (8, 18), (9, 14), (9, 15), (9, 19), (10, 11),
   (10, 15), (10, 20), (11, 16), (11, 20), (11, 21), (12, 16), (12, 17), (12, 22), (13, 17), (13, 18), (13, 23),
   (14, 18), (14, 19), (14, 24), (15, 19), (15, 20), (15, 25), (16, 21), (16, 22), (17, 22), (17, 23), (18, 23),
   (18, 24), (19, 24), (19, 25), (20, 21), (20, 25), (21, 22), (21, 25), (21, 26), (22, 23), (22, 26), (23, 24),
   (23, 26), (24, 25), (24, 26), (25, 26)]

/-- The 50 triangular faces of the polyhedron: triples `i < j < k` of labels. -/
def polyTriangles : List (Fin 27 × Fin 27 × Fin 27) :=
  [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 6), (1, 5, 10), (1, 6, 11), (1, 10, 11), (2, 3, 7),
   (2, 6, 12), (2, 7, 12), (3, 4, 8), (3, 7, 13), (3, 8, 13), (4, 5, 9), (4, 8, 14), (4, 9, 14), (5, 9, 15),
   (5, 10, 15), (6, 11, 16), (6, 12, 16), (7, 12, 17), (7, 13, 17), (8, 13, 18), (8, 14, 18), (9, 14, 19),
   (9, 15, 19), (10, 11, 20), (10, 15, 20), (11, 16, 21), (11, 20, 21), (12, 16, 22), (12, 17, 22), (13, 17, 23),
   (13, 18, 23), (14, 18, 24), (14, 19, 24), (15, 19, 25), (15, 20, 25), (16, 21, 22), (17, 22, 23), (18, 23, 24),
   (19, 24, 25), (20, 21, 25), (21, 22, 26), (21, 25, 26), (22, 23, 26), (23, 24, 26), (24, 25, 26)]

/-- The points of `x` with a label in `S` form a face of the convex hull of `x`: a plane `⟨u, p⟩ = c` has all points
of `x` on one side, and it contains the points with a label in `S` and no other point of `x`. -/
def IsFace (x : Fin 27 → Fin 3 → ℝ) (S : Set (Fin 27)) : Prop :=
  S.Nonempty ∧ ∃ (u : Fin 3 → ℝ) (c : ℝ), u ≠ 0 ∧ ∀ i, ∑ k, u k * x i k ≤ c ∧ (∑ k, u k * x i k = c ↔ i ∈ S)

/-- **The polyhedron**: the faces of `x` are its 27 points, the 75 pairs of `polyEdges` and the 50 triples of
`polyTriangles`. -/
def IsPolyhedron (x : Fin 27 → Fin 3 → ℝ) : Prop :=
  ∀ S : Set (Fin 27), IsFace x S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ polyEdges ∧ S = {i, j}) ∨ (∃ i j k, (i, j, k) ∈ polyTriangles ∧ S = {i, j, k})

/-! ## Determinants and inner products in coordinates -/

/-- The determinant of three vectors of `ℝ³`. -/
noncomputable def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0

/-- The inner product of two vectors of `ℝ³`. -/
noncomputable def dotv (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The vector product of two vectors of `ℝ³`. -/
noncomputable def crossv (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem crossv_0 (a b : Fin 3 → ℝ) : crossv a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

theorem crossv_1 (a b : Fin 3 → ℝ) : crossv a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

theorem crossv_2 (a b : Fin 3 → ℝ) : crossv a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem sum_eq_dotv (u v : Fin 3 → ℝ) : ∑ k, u k * v k = dotv u v := by
  rw [Fin.sum_univ_three]
  rfl

/-- The triple product. -/
theorem dotv_crossv (a b c : Fin 3 → ℝ) : dotv (crossv a b) c = det3 a b c := by
  simp only [dotv, crossv_0, crossv_1, crossv_2, det3]
  ring

/-- Cramer's rule, paired with a vector `u`: the vector `v` in terms of `a`, `b`, `c`. -/
theorem cramer_dot (u v a b c : Fin 3 → ℝ) :
    det3 a b c * dotv u v = det3 v b c * dotv u a + det3 a v c * dotv u b + det3 a b v * dotv u c := by
  simp only [dotv, det3]
  ring

/-- A vector that is orthogonal to three vectors with a determinant other than `0` vanishes. -/
theorem eq_zero_of_dotv {u a b c : Fin 3 → ℝ} (hD : det3 a b c ≠ 0) (ha : dotv u a = 0) (hb : dotv u b = 0)
    (hc : dotv u c = 0) : u = 0 := by
  have e0 : det3 a b c * u 0 = (b 1 * c 2 - b 2 * c 1) * dotv u a + (c 1 * a 2 - c 2 * a 1) * dotv u b
      + (a 1 * b 2 - a 2 * b 1) * dotv u c := by
    simp only [dotv, det3]
    ring
  have e1 : det3 a b c * u 1 = (b 2 * c 0 - b 0 * c 2) * dotv u a + (c 2 * a 0 - c 0 * a 2) * dotv u b
      + (a 2 * b 0 - a 0 * b 2) * dotv u c := by
    simp only [dotv, det3]
    ring
  have e2 : det3 a b c * u 2 = (b 0 * c 1 - b 1 * c 0) * dotv u a + (c 0 * a 1 - c 1 * a 0) * dotv u b
      + (a 0 * b 1 - a 1 * b 0) * dotv u c := by
    simp only [dotv, det3]
    ring
  rw [ha, hb, hc, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at e0 e1 e2
  funext m
  fin_cases m
  · exact (mul_eq_zero.mp e0).resolve_left hD
  · exact (mul_eq_zero.mp e1).resolve_left hD
  · exact (mul_eq_zero.mp e2).resolve_left hD

/-- If `u` is orthogonal to `a` and to `b`, then `|a × b|² ⟨u, c⟩ = ⟨u, a × b⟩ det (a, b, c)`. -/
theorem triple_key {u a b : Fin 3 → ℝ} (ha : dotv u a = 0) (hb : dotv u b = 0) (c : Fin 3 → ℝ) :
    dotv (crossv a b) (crossv a b) * dotv u c = dotv u (crossv a b) * det3 a b c := by
  have e : dotv (crossv a b) (crossv a b) * dotv u c - dotv u (crossv a b) * det3 a b c
      = dotv b (crossv (crossv a b) c) * dotv u a - dotv a (crossv (crossv a b) c) * dotv u b := by
    simp only [dotv, crossv_0, crossv_1, crossv_2, det3]
    ring
  rw [ha, hb, mul_zero, mul_zero, sub_zero] at e
  exact sub_eq_zero.mp e

/-- A vector `u ≠ 0` that is orthogonal to `a` and `b` is a multiple of their vector product: the inner product
with `u` is the determinant with `a` and `b`, up to a factor other than `0`. -/
theorem triple_sign {u a b c : Fin 3 → ℝ} (hu : u ≠ 0) (ha : dotv u a = 0) (hb : dotv u b = 0)
    (hc : det3 a b c ≠ 0) :
    ∃ N τ : ℝ, 0 < N ∧ τ ≠ 0 ∧ ∀ v : Fin 3 → ℝ, N * dotv u v = τ * det3 a b v := by
  have h1 : dotv (crossv a b) c = det3 a b c := dotv_crossv a b c
  have hN : 0 < dotv (crossv a b) (crossv a b) := by
    have s0 := mul_self_nonneg (crossv a b 0)
    have s1 := mul_self_nonneg (crossv a b 1)
    have s2 := mul_self_nonneg (crossv a b 2)
    have hN0 : 0 ≤ dotv (crossv a b) (crossv a b) := by
      simp only [dotv]
      linarith
    rcases hN0.lt_or_eq with h | h
    · exact h
    · exfalso
      simp only [dotv] at h h1
      have z0 : crossv a b 0 = 0 := mul_self_eq_zero.mp (by linarith)
      have z1 : crossv a b 1 = 0 := mul_self_eq_zero.mp (by linarith)
      have z2 : crossv a b 2 = 0 := mul_self_eq_zero.mp (by linarith)
      rw [z0, z1, z2] at h1
      exact hc (by linarith)
  refine ⟨dotv (crossv a b) (crossv a b), dotv u (crossv a b), hN, ?_, fun v => triple_key ha hb v⟩
  intro h0
  have e := triple_key ha hb c
  rw [h0, zero_mul] at e
  exact hu (eq_zero_of_dotv hc ha hb ((mul_eq_zero.mp e).resolve_left (ne_of_gt hN)))

/-! ## Bounds for determinants -/

theorem abs_mul3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  have hA : 0 ≤ A := le_trans (abs_nonneg a) ha
  have hB : 0 ≤ B := le_trans (abs_nonneg b) hb
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg b) hA) hc (abs_nonneg c) (mul_nonneg hA hB)

/-- The determinant of three vectors with bounded coordinates. -/
theorem abs_det3_le {a b c : Fin 3 → ℝ} {A B C : ℝ} (ha : ∀ m, |a m| ≤ A) (hb : ∀ m, |b m| ≤ B)
    (hc : ∀ m, |c m| ≤ C) : |det3 a b c| ≤ 6 * (A * B * C) := by
  have t1 := abs_le.mp (abs_mul3_le (ha 0) (hb 1) (hc 2))
  have t2 := abs_le.mp (abs_mul3_le (ha 0) (hb 2) (hc 1))
  have t3 := abs_le.mp (abs_mul3_le (ha 1) (hb 0) (hc 2))
  have t4 := abs_le.mp (abs_mul3_le (ha 1) (hb 2) (hc 0))
  have t5 := abs_le.mp (abs_mul3_le (ha 2) (hb 0) (hc 1))
  have t6 := abs_le.mp (abs_mul3_le (ha 2) (hb 1) (hc 0))
  simp only [det3]
  rw [abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

/-! ## Orientations -/

/-- The determinant of the vectors from the point `i` to the points `j`, `k`, `l`: six times the oriented volume
of the tetrahedron with these four corners. -/
noncomputable def orient (x : Fin 27 → Fin 3 → ℝ) (i j k l : Fin 27) : ℝ :=
  det3 (fun m => x j m - x i m) (fun m => x k m - x i m) (fun m => x l m - x i m)

/-- The determinant of three vectors with integer coordinates. -/
def det3Z (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ) : ℤ :=
  a0 * b1 * c2 - a0 * b2 * c1 - a1 * b0 * c2 + a1 * b2 * c0 + a2 * b0 * c1 - a2 * b1 * c0

/-- The orientation of four points of the candidate, in units of `10⁻⁴⁵`. -/
def orientZ (i j k l : Fin 27) : ℤ :=
  det3Z (XdecZ j 0 - XdecZ i 0) (XdecZ j 1 - XdecZ i 1) (XdecZ j 2 - XdecZ i 2)
    (XdecZ k 0 - XdecZ i 0) (XdecZ k 1 - XdecZ i 1) (XdecZ k 2 - XdecZ i 2)
    (XdecZ l 0 - XdecZ i 0) (XdecZ l 1 - XdecZ i 1) (XdecZ l 2 - XdecZ i 2)

theorem orient_Xdec (i j k l : Fin 27) : orient Xdec i j k l = (orientZ i j k l : ℝ) / 10 ^ 45 := by
  simp only [orient, det3, orientZ, det3Z, Xdec]
  push_cast
  ring

/-- The coordinates of the candidate are at most `1` in absolute value: in units of `10⁻¹⁵`. -/
theorem XdecZ_bounds : ∀ (i : Fin 27) (k : Fin 3), -10 ^ 15 ≤ XdecZ i k ∧ XdecZ i k ≤ 10 ^ 15 := by
  decide +kernel

theorem Xdec_abs_le (i : Fin 27) (k : Fin 3) : |Xdec i k| ≤ 1 := by
  obtain ⟨h1, h2⟩ := XdecZ_bounds i k
  have h1' : (-10 ^ 15 : ℝ) ≤ (XdecZ i k : ℝ) := by exact_mod_cast h1
  have h2' : (XdecZ i k : ℝ) ≤ 10 ^ 15 := by exact_mod_cast h2
  have h15 : (0 : ℝ) < 10 ^ 15 := by positivity
  unfold Xdec
  rw [abs_le, le_div_iff₀ h15, div_le_iff₀ h15]
  constructor <;> linarith

section Close

variable {x : Fin 27 → Fin 3 → ℝ}

/-- The orientation of four points of `x` differs from that of the candidate by at most `10⁻⁶`. -/
theorem orient_close (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 9) (i j k l : Fin 27) :
    |orient x i j k l - orient Xdec i j k l| ≤ 1 / 10 ^ 6 := by
  have d0 : ∀ (p q : Fin 27) (m : Fin 3), |Xdec p m - Xdec q m| ≤ 2 := fun p q m => by
    have h1 := abs_le.mp (Xdec_abs_le p m)
    have h2 := abs_le.mp (Xdec_abs_le q m)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have d1 : ∀ (p q : Fin 27) (m : Fin 3), |x p m - x q m - (Xdec p m - Xdec q m)| ≤ 2 / 10 ^ 9 :=
    fun p q m => by
      have h1 := abs_le.mp (hd p m)
      have h2 := abs_le.mp (hd q m)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have d2 : ∀ (p q : Fin 27) (m : Fin 3), |x p m - x q m| ≤ 3 := fun p q m => by
    have h1 := abs_le.mp (d0 p q m)
    have h2 := abs_le.mp (d1 p q m)
    have e : (2 : ℝ) / 10 ^ 9 ≤ 1 := by norm_num
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have key : orient x i j k l - orient Xdec i j k l
      = det3 (fun m => x j m - x i m - (Xdec j m - Xdec i m)) (fun m => x k m - x i m) (fun m => x l m - x i m)
        + det3 (fun m => Xdec j m - Xdec i m) (fun m => x k m - x i m - (Xdec k m - Xdec i m))
            (fun m => x l m - x i m)
        + det3 (fun m => Xdec j m - Xdec i m) (fun m => Xdec k m - Xdec i m)
            (fun m => x l m - x i m - (Xdec l m - Xdec i m)) := by
    simp only [orient, det3]
    ring
  have e1 := abs_le.mp (abs_det3_le (a := fun m => x j m - x i m - (Xdec j m - Xdec i m))
    (b := fun m => x k m - x i m) (c := fun m => x l m - x i m)
    (fun m => d1 j i m) (fun m => d2 k i m) (fun m => d2 l i m))
  have e2 := abs_le.mp (abs_det3_le (a := fun m => Xdec j m - Xdec i m)
    (b := fun m => x k m - x i m - (Xdec k m - Xdec i m)) (c := fun m => x l m - x i m)
    (fun m => d0 j i m) (fun m => d1 k i m) (fun m => d2 l i m))
  have e3 := abs_le.mp (abs_det3_le (a := fun m => Xdec j m - Xdec i m) (b := fun m => Xdec k m - Xdec i m)
    (c := fun m => x l m - x i m - (Xdec l m - Xdec i m))
    (fun m => d0 j i m) (fun m => d0 k i m) (fun m => d1 l i m))
  have e : 6 * ((2 : ℝ) / 10 ^ 9 * 3 * 3) + 6 * (2 * (2 / 10 ^ 9) * 3) + 6 * (2 * 2 * (2 / 10 ^ 9))
      ≤ 1 / 10 ^ 6 := by norm_num
  rw [key, abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- An orientation that is at least `1/100` for the candidate is positive for `x`. -/
theorem orient_pos (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 9) {i j k l : Fin 27}
    (h : 10 ^ 43 ≤ orientZ i j k l) : 0 < orient x i j k l := by
  have h1 := (abs_le.mp (orient_close hd i j k l)).1
  rw [orient_Xdec] at h1
  have h2 : (10 : ℝ) ^ 43 ≤ (orientZ i j k l : ℝ) := by exact_mod_cast h
  have h3 : (1 : ℝ) / 100 ≤ (orientZ i j k l : ℝ) / 10 ^ 45 := by
    have e : (1 : ℝ) / 100 = 10 ^ 43 / 10 ^ 45 := by norm_num
    rw [e]
    gcongr
  have h4 : (1 : ℝ) / 10 ^ 6 < 1 / 100 := by norm_num
  linarith

/-- An orientation that is at most `-1/100` for the candidate is negative for `x`. -/
theorem orient_neg (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 9) {i j k l : Fin 27}
    (h : orientZ i j k l ≤ -10 ^ 43) : orient x i j k l < 0 := by
  have h1 := (abs_le.mp (orient_close hd i j k l)).2
  rw [orient_Xdec] at h1
  have h2 : (orientZ i j k l : ℝ) ≤ -10 ^ 43 := by exact_mod_cast h
  have h3 : (orientZ i j k l : ℝ) / 10 ^ 45 ≤ -(1 / 100) := by
    have e : -((1 : ℝ) / 100) = -10 ^ 43 / 10 ^ 45 := by norm_num
    rw [e]
    gcongr
  have h4 : (1 : ℝ) / 10 ^ 6 < 1 / 100 := by norm_num
  linarith

end Close

/-! ## The facts about the table

Each fact is one evaluation of the kernel. For speed the evaluations use natural numbers: the coordinates are packed
into one number (`packed`), and for each triple of labels that is not a triangle two labels on different sides of its
plane are stored (`witnesses`). The theorem after an evaluation states the fact in the form that the proof uses. -/

/-- The coordinates of `XdecZ`, each increased by `10 ^ 15`, as digits in base `2 ^ 64` of one number. The digit
`3 i + k` belongs to the coordinate `k` of the point `i`. -/
def packed : ℕ :=
  0x38d7ea4c6800000038d7ea4c680000000dfddc3294a940001552b1c4df6f200044627b55906ad0000dfddc3294a9400022e3fee5e7f0f0001aa0c2746bd390000dfddc3294a940004ecbd5b2e80f10001aa0c2746bd390000dfddc3294a940005c5d22d3f090e00044627b55906ad0000dfddc3294a9400038d7ea4c680000005e3117ea0f8340002470e1323b7f600019a8749e5547300063c4346e182e30002470e1323b7f6000066267f695e620002872c31838ee60002470e1323b7f600038d7ea4c6800000003c9a47165c6d0002470e1323b7f60006b4d6ca23a19e0002872c31838ee60002470e1323b7f600058075ffa7ab8d00063c4346e182e300038d7ea4c6800000002c838af5d60e0004a68b44f4652300038d7ea4c68000000176e8399bb8870000adb2b2355add00038d7ea4c680000005a4150ff147790000adb2b2355add00038d7ea4c680000006ee79be9729f20004a68b44f4652300038d7ea4c6800000038d7ea4c6800000071afd498d00000004d3ef3669480a00019a8749e5547300063c4346e182e30004d3ef3669480a000066267f695e620002872c31838ee60004d3ef3669480a00038d7ea4c6800000003c9a47165c6d0004d3ef3669480a0006b4d6ca23a19e0002872c31838ee60004d3ef3669480a00058075ffa7ab8d00063c4346e182e300063b1f8663b56c0001552b1c4df6f200044627b55906ad00063b1f8663b56c00022e3fee5e7f0f0001aa0c2746bd3900063b1f8663b56c0004ecbd5b2e80f10001aa0c2746bd3900063b1f8663b56c0005c5d22d3f090e00044627b55906ad00063b1f8663b56c00038d7ea4c680000005e3117ea0f83400071afd498d000000038d7ea4c6800000038d7ea4c68000

/-- The coordinate `k` of the point `i`, from the packed table. -/
def coord (i k : ℕ) : ℤ := (((packed >>> (64 * (3 * i + k))) % 2 ^ 64 : ℕ) : ℤ) - 1000000000000000

theorem coord_eq : ∀ (i : Fin 27) (k : Fin 3), XdecZ i k = coord i k := by
  decide +kernel

/-- The orientation of four points of the candidate, from the packed table. -/
def orientT (i j k l : ℕ) : ℤ :=
  det3Z (coord j 0 - coord i 0) (coord j 1 - coord i 1) (coord j 2 - coord i 2)
    (coord k 0 - coord i 0) (coord k 1 - coord i 1) (coord k 2 - coord i 2)
    (coord l 0 - coord i 0) (coord l 1 - coord i 1) (coord l 2 - coord i 2)

theorem orientZ_eq (i j k l : Fin 27) : orientZ i j k l = orientT i j k l := by
  simp only [orientZ, orientT, coord_eq]
  rfl

/-- The number `z` is at least `10 ^ 43`. -/
def big (z : ℤ) : Bool := decide (10000000000000000000000000000000000000000000 ≤ z)

theorem big_sound {z : ℤ} (h : big z = true) : 10 ^ 43 ≤ z := by
  have h1 := of_decide_eq_true h
  norm_num
  exact h1

theorem small_sound {z : ℤ} (h : big (-z) = true) : z ≤ -10 ^ 43 := by
  have h1 := big_sound h
  linarith

/-- The label `l` is a corner of the triangle `t`. -/
def corner (t : Fin 27 × Fin 27 × Fin 27) (l : ℕ) : Bool :=
  Nat.beq t.1 l || (Nat.beq t.2.1 l || Nat.beq t.2.2 l)

theorem corner_sound {t : Fin 27 × Fin 27 × Fin 27} {l : Fin 27} (h : corner t l = true) :
    l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 := by
  simp only [corner, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h | h
  exacts [Or.inl (Fin.ext h.symm), Or.inr (Or.inl (Fin.ext h.symm)), Or.inr (Or.inr (Fin.ext h.symm))]

/-- All points other than the corners of the triangle `t` lie on one side of its plane, at a distance. -/
def sideOK (t : Fin 27 × Fin 27 × Fin 27) : Bool :=
  ((List.range 27).all fun l => corner t l || big (-orientT t.1 t.2.1 t.2.2 l)) ||
    ((List.range 27).all fun l => corner t l || big (orientT t.1 t.2.1 t.2.2 l))

theorem triSide_all : polyTriangles.all sideOK = true := by
  decide +kernel

/-- For each of the 50 triangles all other points of the candidate lie on one side of its plane, at a distance:
the orientation is at most `-1/100` for all of them or at least `1/100` for all of them. -/
theorem tri_side : ∀ t ∈ polyTriangles,
    (∀ l : Fin 27, l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 ∨ orientZ t.1 t.2.1 t.2.2 l ≤ -10 ^ 43) ∨
      (∀ l : Fin 27, l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 ∨ 10 ^ 43 ≤ orientZ t.1 t.2.1 t.2.2 l) := by
  intro t ht
  have h := List.all_eq_true.mp triSide_all t ht
  rw [sideOK, Bool.or_eq_true] at h
  have join : ∀ {l : Fin 27} {p : Prop}, (l = t.1 ∨ l = t.2.1 ∨ l = t.2.2) ∨ p →
      l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 ∨ p := by tauto
  refine h.imp (fun h l => join ?_) (fun h l => join ?_)
  · have h1 := List.all_eq_true.mp h l (List.mem_range.mpr l.isLt)
    rw [Bool.or_eq_true] at h1
    exact h1.imp corner_sound fun h2 => by rw [orientZ_eq]; exact small_sound h2
  · have h1 := List.all_eq_true.mp h l (List.mem_range.mpr l.isLt)
    rw [Bool.or_eq_true] at h1
    exact h1.imp corner_sound fun h2 => by rw [orientZ_eq]; exact big_sound h2

theorem triOther_all : (polyTriangles.all fun t => decide
    (∃ l : Fin 27, l ≠ t.1 ∧ l ≠ t.2.1 ∧ l ≠ t.2.2)) = true := by
  decide +kernel

/-- Every triangle leaves out a point. -/
theorem tri_other : ∀ t ∈ polyTriangles, ∃ l : Fin 27, l ≠ t.1 ∧ l ≠ t.2.1 ∧ l ≠ t.2.2 :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp triOther_all t ht)

/-- Two labels on different sides of the plane of the points `i < j < k`: the digit `27 j + k` in base `1024` of the
number `i` is `l + 32 l'` for a label `l` on the positive and a label `l'` on the negative side. For the 50 triangles
the digit is `1023`. -/
def witnesses : List ℕ :=
  [0x72c00000000000000000000000000000000000000000000000000000000000000001af6240000000000000000000000000000000000000000000000000000000000000063a0e5a00000000000000000000000000000000000000000000000000000000000016d5ca8d79c0000000000000000000000000000000000000000000000000000000007b14d7c66c7180000000000000000000000000000000000000000000000000000001cc4b12c731c671800000000000000000000000000000000000000000000000000006adaa42d0b6adaa894000000000000000000000000000000000000000000000000018f625893bcef63d89810000000000000000000000000000000000000000000000005b96e5a168338ce33968a0c000000000000000000000000000000000000000000001ed535ed79de753432535e798800000000000000000000000000000000000000000072dcb741d092e4bba9364c1cb9280000000000000000000000000000000000000001af8bdaf6d1b48be29b2515451afb24000000000000000000000000000000000000063a0e8398e64d9363a08aa0f93ce0eaa0000000000000000000000000000000000016d5ca8da356d5c8d25b687c9cd85ca8dc9c000000000000000000000000000000007b1f17c66c9b1ec55d517b266c19577c66cc18000000000000000000000000000001cc4b12c731c6719cc4d92c71b062d93673306c040000000000000000000000000006adaa42d0b6adaaba9ab4550b6aae5255156aeeab9400000000000000000000000018f625893bcef63d89b258f3e4efb26c41e4f963d89b1000000000000000000000005b96e5a168338ce33968aa16e3616eaa2a3160d833968c8c00000000000000000001ed535ed79de753557535e7c9ded55dedc9f220dc37535e7c080000000000000000072dcb741d092e4b90490241cb905cb259d092ee1b8496259cbb84000000000000001af8bdaf6d1b48be25894741d1afb15af1d5b48bec5b14751d5afffc00000000000063a0e8398e64d9363a048105314e0ea918e1659363aa4a905916604ffc00000000016d5ca8da356d5c8325b683a0c325ca8dc8d6d0e0385b723c8c380ca83ffc00000007b1f17c66c9b1ec2c4b17b262988b77c66cc09ec2dcb77b302c0bff2c662ffc000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42c00000000000000000000000000000000000000000000000000000000000000000efb240000000000000000000000000000000000000000000000000000000000000062604aa0000000000000000000000000000000000000000000000000000000000001685a283c9c0000000000000000000000000000000000000000000000000000000007b14d79d2c7180000000000000000000000000000000000000000000000000000001d04d92c4c1d042c00000000000000000000000000000000000000000000000000006d22f45515451aa894000000000000000000000000000000000000000000000000018fb26c93e4f963d89b100000000000000000000000000000000000000000000000083a08aa2a864cce83aa8c8c0000000000000000000000000000000000000000000028da368779f275a172a35e798800000000000000000000000000000000000000000042d0b2551542dab6a896259156ac0000000000000000000000000000000000000000ef8bcef1d0f43be25b14751d4f4b100000000000000000000000000000000000000626098118964d89826a4a905914ea4a8c00000000000000000000000000000000001685a2a8a8d685b96eaa323c8cceaa2a3c8c000000000000000000000000000000007b1f17c66c9b1ec535f17b26c7194d7c66c718000000000000000000000000000001d0240902410b42d0b258967424b2d8b62410bffc0000000000000000000000000006d1aa6d0741d1aa8a9aa1d4756d2e51d4751d62ab9400000000000000000000000018f8a6293ccf363e29b158f164f3b12c41e47963ec5d00000000000000000000000083a048120e338ce83aa4a90ce34ea4a92a4160d3812a0d00000000000000000000028d5a283a0e835a172a3723c8d685a283c8b22ffd72a0f22c08000000000000000006d1aa1d0741d1aa6a9b41d4756d1aa1d4751d5aaffc740681a1d0000000000000000ef8bcef3e4f93be25894ef164efb162f164598bec5b145906859d00000000000000626c9b258964d89626c56245314ec5b159316593b1740b145916740d0000000000020e81204810ce33a0ea92a4838cea92a4a90ce33a04d0340813ffd0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42c00000000000000000000000000000000000000000000000000000000000000001aab240000000000000000000000000000000000000000000000000000000000000062604aa00000000000000000000000000000000000000000000000000000000000016d5a14d79c0000000000000000000000000000000000000000000000000000000004b1572c52c7180000000000000000000000000000000000000000000000000000001d04d9364c1c692c00000000000000000000000000000000000000000000000000006aeea455156aeeab94000000000000000000000000000000000000000000000000022fb26c96d0ef8a6c9b100000000000000000000000000000000000000000000000083a085a2a86260e83968a0c000000000000000000000000000000000000000000001f1535517c52c55c32535f19b000000000000000000000000000000000000000000042d0b2411042e4bb8496259109040000000000000000000000000000000000000001aa895aa6d1aa8aac5b14751d22ab100000000000000000000000000000000000000626c9b118963d89b26a4a90ef63ea4a8c000000000000000000000000000000000016d5ca8da356d5c9725b68d79cce5ca8d79c000000000000000000000000000000004b0b64d92c7312c2dcb74d9cc718b72d936718000000000000000000000000000001d074090241c6719c625896742462589625a46c040000000000000000000000000006ae4a451146ae4ab85ab1d51492ae5254956aee5d0000000000000000000000000022f8962f3bcef896c5b14ef3d22fb16c51e4f4b16c0d00000000000000000000000083a04812046258983aa4a918964e04a8ea3ffd89812a3c8c00000000000000000001f12c4b14b12c2c4b72ddf19b12c0dcb14b3ff0dc370dcb19b00000000000000000042d0b4551542e4b9050b1d50b9064b1d47592ee1b847506875b84000000000000001aaba9aa6d1aabaae56a8741d1aab95b41e5b4b9740b94791e6e5d000000000000008be25894ef3be25b16c58bcef8bec5b14ef3bec5d0340897ff89740d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x71800000000000000000000000000000000000000000000000000000000000000001aab2400000000000000000000000000000000000000000000000000000000000000638ce5a00000000000000000000000000000000000000000000000000000000000014d0c94d79c0000000000000000000000000000000000000000000000000000000004b1572c52cc180000000000000000000000000000000000000000000000000000001cc4d93673306c18000000000000000000000000000000000000000000000000000092eea7410b92aeab94000000000000000000000000000000000000000000000000022f626c96aa2f8a589810000000000000000000000000000000000000000000000005c8d25c94d360ce33972a34000000000000000000000000000000000000000000001f155d5179e6c55c3755df1988000000000000000000000000000000000000000000719c6741c691a41b849624246b840000000000000000000000000000000000000001aab95aa6adaabaac5b150b6aeeab10000000000000000000000000000000000000063a0e8398e64d9363a0e5a0ef64e0e5a0000000000000000000000000000000000014d55d4d7b54d0dc3855ded79c380dd5779c000000000000000000000000000000004b0b14c52c9b12c2dcb74c662c08b72da6cc08000000000000000000000000000001cc4c13073266999cc2593099b022d8b673301c0400000000000000000000000000092e4b42d0b90641b850b4424bb86e125510b86e1d0000000000000000000000000022f896256a9aa896c5b15aa6d22fb12c4ffdaa896c5b1000000000000000000000005c8325354d0c8320e172a354d0e032537ff160580e032a3400000000000000000001f12c4b179de77c4b72ddf199de72dcb799f222dc1a05cb1c0800000000000000000719c6741c6c1b0671890241c6c09d0259d0c0b02c089625b02d000000000000000024b9050b42e41906e192d0b92ee1b850b42ee1b8740907ff90740d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x71800000000000000000000000000000000000000000000000000000000000000001af62400000000000000000000000000000000000000000000000000000000000000338ce5a00000000000000000000000000000000000000000000000000000000000014d0c94dc9c00000000000000000000000000000000000000000000000000000000079d5779e62c1800000000000000000000000000000000000000000000000000000026c7c52c99b06c18000000000000000000000000000000000000000000000000000092eea71a4b929aa894000000000000000000000000000000000000000000000000019364cce3e4ef3cd93838000000000000000000000000000000000000000000000005c8d25a28d360d836172a0c000000000000000000000000000000000000000000001ed55dedc9f2755c37535e7c08000000000000000000000000000000000000000000719c6731c6c1b01b852c73306b840000000000000000000000000000000000000001af8bdaf6d1b48be2f6250b6d1af6240000000000000000000000000000000000000338ce5b8ce160d83616e5a059164d85a0000000000000000000000000000000000014d5494da354d0c83854a83c8c380de8dc8c0000000000000000000000000000000079df179e67989e72dcb199f02c08b77c722c080000000000000000000000000000026c4b12c98a629b12c4c66cc0b022d931c0b02c0800000000000000000000000000092e41719c690641b85c67424bb86e5ffdc6906e5b94000000000000000000000000193338ce14c5314d93838ce1645933bff1e47914c5383800000000000000000000005c8325a1685c8320e172a21680e038a22a30e03806032c8c00000000000000000001ed545eda1e87544b754687c8ded0ddedc8b220dc1a0df22d00000000000000000009b12c4b26298a629b12c9b302c092c4b302c0b0298bff98b40d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x72c00000000000000000000000000000000000000000000000000000000000000000ef62400000000000000000000000000000000000000000000000000000000000000338ceaa0000000000000000000000000000000000000000000000000000000000001685a283c9c00000000000000000000000000000000000000000000000000000000079d4d79e62c1800000000000000000000000000000000000000000000000000000026c79e6c999c6c1800000000000000000000000000000000000000000000000000006d0ef4550b451b48bc00000000000000000000000000000000000000000000000001936260e3e4f93cd93810000000000000000000000000000000000000000000000005b96eaa2a8360d833968c8c0000000000000000000000000000000000000000000028d53687c9f275c832a3727c0800000000000000000000000000000000000000000072dcb741d092e4b6a92c741cb92c0000000000000000000000000000000000000000ef63cef1e4f93bd8f624751d4f96240000000000000000000000000000000000000338ce838ce14cd334e04a90591660ea8c00000000000000000000000000000000001685a288a0d685c832a2323c8c385caa3c8c0000000000000000000000000000000079ded79f27c89e7535edc9f02c094dc9f22c080000000000000000000000000000026c79de798a62989e77c66cc0b02ffde798b01c040000000000000000000000000006d0ef1d0741d0ef8bcef1d4756d3ff254951d0ef8bc0000000000000000000000001936258964c5314d938258916459826c41645916453b1000000000000000000000005b96e82208348d234a08a916e0e16ea8ea3160580e2a3d00000000000000000000028d53683a0e8d53552a3723c8d4d54b23c8f230dc37a0f20d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x45400000000000000000000000000000000000000000000000000000000000000001afb1000000000000000000000000000000000000000000000000000000000000000b26c4a8c000000000000000000000000000000000000000000000000000000000002a8aa28d79c0000000000000000000000000000000000000000000000000000000004d94d7c536740000000000000000000000000000000000000000000000000000000090258962591042c00000000000000000000000000000000000000000000000000006d1aa1d475451aab94000000000000000000000000000000000000000000000000022fb16c53bcef8a6c5d1000000000000000000000000000000000000000000000000812a4a92a462609812a3c8c000000000000000000000000000000000000000000001ed535ed79d2c5a168535e74b00000000000000000000000000000000000000000004510b1d475455abba895254956ac0000000000000000000000000000000000000001af895af1d0f48aae5b94791e5afd0000000000000000000000000000000000000008a6c5b158963ec9b12c4b10f963f40d000000000000000000000000000000000000204a92a4a920e83a04a8ea3a8fffa8ea3c8c000000000000000000000000000000002409625896741d02d8b62d890ffcb72d8b674000000000000000000000000000000115454751d51542d0b1d4151d50b1d41a068759040000000000000000000000000006d1aa6d0746d1aaba9aa1d4756aae11d41a1d6e1d0000000000000000000000000022f8962f3bcef8bec5b14ef3e4efd02c516459b1740d000000000000000000000000b26c4b12c9626c9b12c0b118962740d02c414ec4d0340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x72c00000000000000000000000000000000000000000000000000000000000000002eab1000000000000000000000000000000000000000000000000000000000000000b260e5a0000000000000000000000000000000000000000000000000000000000001575c9577c40000000000000000000000000000000000000000000000000000000004d8372d9367180000000000000000000000000000000000000000000000000000001d0258964c1c6718000000000000000000000000000000000000000000000000000092ee142d0b92ae1d140000000000000000000000000000000000000000000000000225b16c56aa2ab16c5b10000000000000000000000000000000000000000000000005b96e5a14d624ce33968534000000000000000000000000000000000000000000000b12dcb74c52c2dc370dcb14b000000000000000000000000000000000000000000072dcb2411091a41c0495255cbc0400000000000000000000000000000000000000024ab85aa6aeeab86e5b95156aee5d000000000000000000000000000000000000000896c5b162f8bec5b12c4b13ff896a4a8c00000000000000000000000000000000000b12dcb77c5f12dc370dcb1ffc370dc377c4000000000000000000000000000000004c096259367312c2d8b62d9ccc181a068b6c08000000000000000000000000000001d074090741c6719c62549571b062541a25701c0400000000000000000000000000092e4b42d0b92e41b850b4550bb86e11d475b8740d000000000000000000000000002eab96ea6aaeab96e0b95aa6aae5d02e51d2e5d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc1800000000000000000000000000000000000000000000000000000000000000002ea62400000000000000000000000000000000000000000000000000000000000000360d85c8000000000000000000000000000000000000000000000000000000000001570dd5779c0000000000000000000000000000000000000000000000000000000007b0377c66cc0400000000000000000000000000000000000000000000000000000026c4b12c99b02c080000000000000000000000000000000000000000000000000000906e171a46b86e1b94000000000000000000000000000000000000000000000000018f624ce6a8ef63d89338000000000000000000000000000000000000000000000000c8385494d0e0380e032534000000000000000000000000000000000000000000001f12dd5179de72dc3a0dde7c08000000000000000000000000000000000000000000999c673306c0b02c053673301c04000000000000000000000000000000000000000241b864b92ee1b86e5b97ff906e5b1000000000000000000000000000000000000000c8385c9720e03816032ffc58160385c800000000000000000000000000000000001512dd577b54d2dc370ddedc9c3706837c8c000000000000000000000000000000007b0b14c667989ec2d8b67b322c881a2db22d000000000000000000000000000000026c4b12c9b2629b12c4d92cc8b222d8b6c8b40c88000000000000000000000000000c1b0671b06c0b02c09c671b02c030224302d0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc1800000000000000000000000000000000000000000000000000000000000000000f964c00000000000000000000000000000000000000000000000000000000000000360d85a00000000000000000000000000000000000000000000000000000000000016d5ca8dc88000000000000000000000000000000000000000000000000000000000c9d4dc9f22c0400000000000000000000000000000000000000000000000000000026279e67c0b02c0800000000000000000000000000000000000000000000000000006acef7190b6adaa3bc000000000000000000000000000000000000000000000000005334cce1645916453338000000000000000000000000000000000000000000000005c8d25a1680e0380e168c8c0000000000000000000000000000000000000000000028d53687c8f235343753722d0800000000000000000000000000000000000000000098a6c9b302c0b02c07ff98b01c0400000000000000000000000000000000000000005364d931645916453ffc791e47964c0000000000000000000000000000000000000348d85b8ce0e0381616eaa05816038a8c000000000000000000000000000000000016d54a88a0d6d0c8375b6a3a8c370dea3d0000000000000000000000000000000000a1dedc9f23c8de755dedc8b22c88b7c8b40d000000000000000000000000000000032779f27c8f23c9de779f23c83232c723d0340c8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x45400000000000000000000000000000000000000000000000000000000000000000f96240000000000000000000000000000000000000000000000000000000000000063a0ea8c000000000000000000000000000000000000000000000000000000000002a8aa323c88000000000000000000000000000000000000000000000000000000000c9e8dc9e6c7180000000000000000000000000000000000000000000000000000001cc79d2c731c642c00000000000000000000000000000000000000000000000000001d0ef1d4751d4f43bc000000000000000000000000000000000000000000000000019362589164593cd89b100000000000000000000000000000000000000000000000083a08a92a4338ce33aa3d0c00000000000000000000000000000000000000000000283a2323c8f235a168a0f22c080000000000000000000000000000000000000000001d1b41d4751d5b4ffc95254951d00000000000000000000000000000000000000000f363cef164593e58fb24791e479b10000000000000000000000000000000000000063a098118e14cd363ac4b1058162a4d000000000000000000000000000000000000208aa2a4a91685b96ea8ea3a8cd8a8f40d0000000000000000000000000000000000a0e8dc8f23c8e8dffe83c8b22c8a8dc8b22c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1d400000000000000000000000000000000000000000000000000000000000000000efb1000000000000000000000000000000000000000000000000000000000000000626c4a8c000000000000000000000000000000000000000000000000000000000002a4a8f23c880000000000000000000000000000000000000000000000000000000007b28d79d2c7400000000000000000000000000000000000000000000000000000000952549625495ffc00000000000000000000000000000000000000000000000000001d22f1e4751e4f4b94000000000000000000000000000000000000000000000000018fb16c93e45963ec5d0000000000000000000000000000000000000000000000000812c4a92c464e09a9340d00000000000000000000000000000000000000000000002a3a8ea3c8ea3ffea8a8f22c080000000000000000000000000000000000000000001d1b41e4791e5b46a8790681a1e40000000000000000000000000000000000000000ef894ef164593bec5b145906859d000000000000000000000000000000000000000626c5b158914d89b1740b145916740d000000000000000000000000000000000000204b12c4b120e83ac4d0340b10ced0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42c00000000000000000000000000000000000000000000000000000000000000001aab1000000000000000000000000000000000000000000000000000000000000000b16c4a8c0000000000000000000000000000000000000000000000000000000000016d5a14d7c4000000000000000000000000000000000000000000000000000000000258372d8b6740000000000000000000000000000000000000000000000000000000090254962551092c00000000000000000000000000000000000000000000000000006aeea454756aee1d000000000000000000000000000000000000000000000000000225b16e56d22ab9740d0000000000000000000000000000000000000000000000000b12c4a92c4ffec4a92a3c8c000000000000000000000000000000000000000000000b62dcb62dbff2d8370dcb64d800000000000000000000000000000000000000000042d0b1d47542e41b847506875b840000000000000000000000000000000000000001aab85aa1d1aab8740b84751d6e1d000000000000000000000000000000000000000896e5b962f8bee5d0340b94efb9740d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x71800000000000000000000000000000000000000000000000000000000000000002e1b1000000000000000000000000000000000000000000000000000000000000000638ce5c8000000000000000000000000000000000000000000000000000000000000b70dcb77c40000000000000000000000000000000000000000000000000000000004b0372d92cc040000000000000000000000000000000000000000000000000000001cc4d89673302c1800000000000000000000000000000000000000000000000000009070174246c06e1d0000000000000000000000000000000000000000000000000002e5b16e5ffee5b96c5b10000000000000000000000000000000000000000000000000dc370dfff0dc380e03755c000000000000000000000000000000000000000000000b12dcb64c66c2d81a068b6c08000000000000000000000000000000000000000000719c6241c6c0701c049525701d00000000000000000000000000000000000000000241b864b92ee1b8740b850bb8740d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc0800000000000000000000000000000000000000000000000000000000000000001af64c000000000000000000000000000000000000000000000000000000000000000e0585c80000000000000000000000000000000000000000000000000000000000014d0dd4dc8800000000000000000000000000000000000000000000000000000000079c3779f22c040000000000000000000000000000000000000000000000000000002627c667c8b02c880000000000000000000000000000000000000000000000000000c0701fff01c06e1b940000000000000000000000000000000000000000000000000058163ff1605916059360000000000000000000000000000000000000000000000000c83754a8d0dc3806837c8c000000000000000000000000000000000000000000001ed2ddedc8f2755c1a0df22d0000000000000000000000000000000000000000000098a6c9b302c0b02c092cc0b40d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x72c000000000000000000000000000000000000000000000000000000000000000005964c00000000000000000000000000000000000000000000000000000000000000338cea8c000000000000000000000000000000000000000000000000000000000001685a323c88000000000000000000000000000000000000000000000000000000000c8e8dc8b22c04000000000000000000000000000000000000000000000000000000322fff22c8b02c8800000000000000000000000000000000000000000000000000001e7ff1e4751e4793e4000000000000000000000000000000000000000000000000005334e0e1605916059b10000000000000000000000000000000000000000000000005b96ea92a8360380e2a3d0000000000000000000000000000000000000000000000283a22a3c8ea35c837a8f40d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1d400000000000000000000000000000000000000000000000000000000000000001afd0000000000000000000000000000000000000000000000000000000000000000b1740d00000000000000000000000000000000000000000000000000000000000002a4a8f23c9c000000000000000000000000000000000000000000000000000000000259572d8b6ffc0000000000000000000000000000000000000000000000000000000751d41a0687542c00000000000000000000000000000000000000000000000000006d2ea1d47a1d6ead00000000000000000000000000000000000000000000000000022fd16c53e4f9b1740d0000000000000000000000000000000000000000000000000b1340d02c4626c4d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x72c00000000000000000000000000000000000000000000000000000000000000002e1d0000000000000000000000000000000000000000000000000000000000000000b16c4aa0000000000000000000000000000000000000000000000000000000000000b70dcb7ffc0000000000000000000000000000000000000000000000000000000002581a068b6c180000000000000000000000000000000000000000000000000000001d02549a25706c18000000000000000000000000000000000000000000000000000092ee145515b8741d0000000000000000000000000000000000000000000000000002e5d02e56aae5d0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc0800000000000000000000000000000000000000000000000000000000000000002e1b24000000000000000000000000000000000000000000000000000000000000000e058ffc000000000000000000000000000000000000000000000000000000000000b7068b7c9c0000000000000000000000000000000000000000000000000000000007b01a2db22d0000000000000000000000000000000000000000000000000000000026c4d936c8b42c880000000000000000000000000000000000000000000000000000c0b0271b02d0340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc080000000000000000000000000000000000000000000000000000000000000000059ffc000000000000000000000000000000000000000000000000000000000000000e058aa00000000000000000000000000000000000000000000000000000000000016d0df23d00000000000000000000000000000000000000000000000000000000000c8d57c8b40d0000000000000000000000000000000000000000000000000000000032379f23d0340c8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1d40000000000000000000000000000000000000000000000000000000000000000059b240000000000000000000000000000000000000000000000000000000000000063ac4d00000000000000000000000000000000000000000000000000000000000002a4a8f40d00000000000000000000000000000000000000000000000000000000000c8fffc8b22c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xffc00000000000000000000000000000000000000000000000000000000000000000f9d0000000000000000000000000000000000000000000000000000000000000000b2740d00000000000000000000000000000000000000000000000000000000000003ffd0340d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x45400000000000000000000000000000000000000000000000000000000000000002ead0000000000000000000000000000000000000000000000000000000000000000fff40d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc1800000000000000000000000000000000000000000000000000000000000000003ffd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x0,
   0x0]

/-- The entry `c` of the table `witnesses` is right for the labels `i`, `j`, `k`. -/
def entryOK (i j k c : ℕ) : Bool :=
  if Nat.beq c 1023 = true then
    polyTriangles.any fun t => Nat.beq t.1 i && (Nat.beq t.2.1 j && Nat.beq t.2.2 k)
  else (Nat.blt (c % 32) 27 && Nat.blt (c / 32) 27) &&
    (big (orientT i j k (c % 32)) && big (-orientT i j k (c / 32)))

theorem nonface_all : ((List.range 27).all fun i => (List.range 27).all fun j => (List.range 27).all fun k =>
    !(Nat.blt i j && Nat.blt j k) ||
      entryOK i j k ((witnesses.getD i 0 >>> (10 * (27 * j + k))) % 1024)) = true := by
  decide +kernel

/-- A triple `i < j < k` that is not one of the 50 triangles has points of the candidate on both sides of its
plane. -/
theorem nonface_witness (i j k : Fin 27) (hij : i < j) (hjk : j < k) (hT : (i, j, k) ∉ polyTriangles) :
    (∃ l : Fin 27, 10 ^ 43 ≤ orientZ i j k l) ∧ (∃ l : Fin 27, orientZ i j k l ≤ -10 ^ 43) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp nonface_all i
    (List.mem_range.mpr i.isLt)) j (List.mem_range.mpr j.isLt)) k (List.mem_range.mpr k.isLt)
  have h1 : Nat.blt i j = true := by rw [Nat.blt_eq]; exact hij
  have h2 : Nat.blt j k = true := by rw [Nat.blt_eq]; exact hjk
  rw [h1, h2, Bool.and_self, Bool.not_true, Bool.false_or] at h
  revert h
  generalize (witnesses.getD i 0 >>> (10 * (27 * (j : ℕ) + (k : ℕ)))) % 1024 = c
  intro h
  unfold entryOK at h
  split at h
  · obtain ⟨t, ht, h3⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h3
    have e : t = (i, j, k) := Prod.ext (Fin.ext h3.1) (Prod.ext (Fin.ext h3.2.1) (Fin.ext h3.2.2))
    exact absurd (e ▸ ht) hT
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨l1, l2⟩, h3, h4⟩ := h
    refine ⟨⟨⟨c % 32, l1⟩, ?_⟩, ⟨⟨c / 32, l2⟩, ?_⟩⟩
    · rw [orientZ_eq]; exact big_sound h3
    · rw [orientZ_eq]; exact small_sound h4

/-- The certificates of the pairs `i < j` that are not edges: `(i, j, a, b, c)` such that the vector from `i` to
`j` is a combination with positive coefficients of the vectors from `i` to `a`, `b`, `c`. -/
def nonEdgeCert : List (Fin 27 × Fin 27 × Fin 27 × Fin 27 × Fin 27) :=
  [(0, 6, 1, 4, 2), (0, 7, 2, 5, 3), (0, 8, 1, 4, 3), (0, 9, 2, 5, 4), (0, 10, 1, 5, 3), (0, 11, 1, 15, 12),
   (0, 12, 2, 11, 13), (0, 13, 3, 12, 14), (0, 14, 4, 13, 15), (0, 15, 5, 14, 11), (0, 16, 6, 15, 13),
   (0, 17, 7, 11, 14), (0, 18, 8, 12, 15), (0, 19, 9, 13, 11), (0, 20, 10, 14, 12), (0, 21, 6, 10, 8),
   (0, 22, 6, 9, 7), (0, 23, 7, 10, 8), (0, 24, 6, 9, 8), (0, 25, 7, 10, 9), (0, 26, 6, 15, 13), (1, 3, 0, 2, 8),
   (1, 4, 0, 6, 5), (1, 7, 2, 16, 4), (1, 8, 0, 12, 15), (1, 9, 3, 20, 5), (1, 12, 2, 6, 9), (1, 13, 2, 16, 4),
   (1, 14, 3, 20, 5), (1, 15, 5, 6, 10), (1, 16, 0, 6, 11), (1, 17, 3, 12, 15), (1, 18, 3, 16, 9),
   (1, 19, 4, 12, 15), (1, 20, 0, 11, 10), (1, 21, 11, 15, 12), (1, 22, 7, 16, 15), (1, 23, 8, 12, 20),
   (1, 24, 8, 16, 15), (1, 25, 9, 12, 20), (1, 26, 8, 16, 20), (2, 4, 0, 3, 6), (2, 5, 0, 7, 1), (2, 8, 3, 17, 5),
   (2, 9, 0, 13, 11), (2, 10, 1, 4, 16), (2, 11, 1, 7, 6), (2, 13, 3, 7, 6), (2, 14, 3, 17, 5), (2, 15, 1, 4, 16),
   (2, 16, 0, 12, 6), (2, 17, 0, 7, 12), (2, 18, 4, 13, 11), (2, 19, 5, 8, 16), (2, 20, 5, 13, 11),
   (2, 21, 5, 17, 6), (2, 22, 11, 13, 12), (2, 23, 8, 17, 11), (2, 24, 9, 13, 16), (2, 25, 9, 17, 11),
   (2, 26, 9, 17, 16), (3, 5, 0, 4, 6), (3, 6, 2, 5, 17), (3, 9, 1, 4, 18), (3, 10, 0, 14, 12), (3, 11, 2, 5, 17),
   (3, 12, 2, 8, 7), (3, 14, 4, 8, 6), (3, 15, 1, 4, 18), (3, 16, 1, 14, 12), (3, 17, 0, 13, 7), (3, 18, 0, 8, 13),
   (3, 19, 5, 14, 12), (3, 20, 1, 9, 17), (3, 21, 10, 18, 12), (3, 22, 1, 18, 7), (3, 23, 12, 14, 13),
   (3, 24, 5, 8, 17), (3, 25, 10, 14, 17), (3, 26, 10, 18, 17), (4, 6, 0, 15, 13), (4, 7, 1, 18, 3),
   (4, 10, 2, 5, 19), (4, 11, 2, 5, 19), (4, 12, 1, 18, 3), (4, 13, 3, 9, 8), (4, 15, 5, 9, 7), (4, 16, 1, 19, 7),
   (4, 17, 2, 15, 13), (4, 18, 0, 14, 8), (4, 19, 0, 9, 14), (4, 20, 1, 15, 13), (4, 21, 6, 15, 18),
   (4, 22, 6, 19, 13), (4, 23, 2, 19, 8), (4, 24, 13, 15, 14), (4, 25, 1, 9, 18), (4, 26, 6, 19, 18),
   (5, 6, 1, 20, 3), (5, 7, 0, 11, 14), (5, 8, 2, 19, 4), (5, 11, 1, 10, 8), (5, 12, 1, 20, 3), (5, 13, 2, 19, 4),
   (5, 14, 4, 6, 9), (5, 16, 2, 11, 14), (5, 17, 2, 20, 8), (5, 18, 3, 11, 14), (5, 19, 0, 15, 9),
   (5, 20, 0, 10, 15), (5, 21, 2, 10, 19), (5, 22, 7, 11, 19), (5, 23, 7, 20, 14), (5, 24, 8, 11, 19),
   (5, 25, 11, 15, 14), (5, 26, 7, 20, 19), (6, 7, 0, 2, 12), (6, 8, 2, 17, 5), (6, 9, 1, 3, 20), (6, 10, 0, 11, 1),
   (6, 13, 0, 7, 22), (6, 14, 3, 26, 5), (6, 15, 0, 21, 10), (6, 17, 3, 12, 21), (6, 18, 5, 7, 22),
   (6, 19, 3, 21, 10), (6, 20, 5, 22, 11), (6, 21, 0, 16, 11), (6, 22, 0, 12, 16), (6, 23, 0, 12, 21),
   (6, 24, 5, 17, 21), (6, 25, 0, 22, 11), (6, 26, 13, 16, 15), (7, 8, 0, 3, 13), (7, 9, 1, 3, 18),
   (7, 10, 1, 4, 16), (7, 11, 0, 22, 6), (7, 14, 0, 8, 23), (7, 15, 1, 4, 26), (7, 16, 1, 23, 12),
   (7, 18, 4, 13, 22), (7, 19, 1, 8, 23), (7, 20, 1, 18, 16), (7, 21, 0, 23, 12), (7, 22, 0, 17, 12),
   (7, 23, 0, 13, 17), (7, 24, 0, 13, 22), (7, 25, 1, 18, 22), (7, 26, 11, 14, 17), (8, 9, 0, 4, 14),
   (8, 10, 2, 4, 19), (8, 11, 2, 5, 26), (8, 12, 0, 23, 7), (8, 15, 0, 9, 24), (8, 16, 2, 19, 17),
   (8, 17, 2, 24, 13), (8, 19, 5, 14, 23), (8, 20, 5, 19, 17), (8, 21, 2, 19, 23), (8, 22, 0, 24, 13),
   (8, 23, 0, 18, 13), (8, 24, 0, 14, 18), (8, 25, 0, 14, 23), (8, 26, 12, 15, 18), (9, 10, 0, 5, 15),
   (9, 11, 0, 10, 25), (9, 12, 1, 26, 3), (9, 13, 0, 24, 8), (9, 16, 1, 20, 18), (9, 17, 1, 24, 8),
   (9, 18, 3, 25, 14), (9, 20, 1, 15, 24), (9, 21, 0, 15, 24), (9, 22, 1, 25, 18), (9, 23, 0, 25, 14),
   (9, 24, 0, 19, 14), (9, 25, 0, 15, 19), (9, 26, 11, 19, 13), (10, 12, 0, 6, 21), (10, 13, 2, 26, 4),
   (10, 14, 0, 25, 9), (10, 16, 2, 11, 25), (10, 17, 4, 6, 21), (10, 18, 2, 25, 9), (10, 19, 4, 21, 15),
   (10, 21, 0, 11, 20), (10, 22, 0, 11, 25), (10, 23, 2, 21, 19), (10, 24, 0, 21, 15), (10, 25, 0, 20, 15),
   (10, 26, 12, 20, 14), (11, 12, 0, 6, 16), (11, 13, 0, 12, 26), (11, 14, 0, 26, 15), (11, 15, 0, 20, 10),
   (11, 17, 2, 16, 19), (11, 18, 0, 22, 25), (11, 19, 5, 17, 20), (11, 22, 0, 16, 21), (11, 23, 0, 22, 25),
   (11, 24, 0, 22, 25), (11, 25, 0, 21, 20), (11, 26, 12, 21, 15), (12, 13, 0, 7, 17), (12, 14, 0, 13, 26),
   (12, 15, 0, 26, 11), (12, 18, 3, 17, 20), (12, 19, 0, 23, 21), (12, 20, 1, 18, 16), (12, 21, 0, 22, 16),
   (12, 23, 0, 17, 22), (12, 24, 0, 23, 21), (12, 25, 0, 23, 21), (12, 26, 11, 13, 22), (13, 14, 0, 8, 18),
   (13, 15, 0, 14, 26), (13, 16, 2, 19, 17), (13, 19, 4, 18, 16), (13, 20, 0, 24, 22), (13, 21, 0, 24, 22),
   (13, 22, 0, 23, 17), (13, 24, 0, 18, 23), (13, 25, 0, 24, 22), (13, 26, 12, 14, 23), (14, 15, 0, 9, 19),
   (14, 16, 0, 25, 23), (14, 17, 3, 20, 18), (14, 20, 5, 19, 17), (14, 21, 0, 25, 23), (14, 22, 0, 25, 23),
   (14, 23, 0, 24, 18), (14, 25, 0, 19, 24), (14, 26, 13, 15, 24), (15, 16, 1, 20, 18), (15, 17, 0, 21, 24),
   (15, 18, 4, 16, 19), (15, 21, 0, 20, 25), (15, 22, 0, 21, 24), (15, 23, 0, 21, 24), (15, 24, 0, 25, 19),
   (15, 26, 11, 25, 14), (16, 17, 0, 12, 22), (16, 18, 7, 22, 25), (16, 19, 10, 23, 21), (16, 20, 0, 21, 11),
   (16, 23, 7, 22, 25), (16, 24, 13, 26, 15), (16, 25, 10, 23, 21), (16, 26, 0, 22, 21), (17, 18, 0, 13, 23),
   (17, 19, 8, 23, 21), (17, 20, 6, 24, 21), (17, 21, 6, 24, 22), (17, 24, 8, 23, 21), (17, 25, 11, 14, 26),
   (17, 26, 0, 23, 22), (18, 19, 0, 14, 24), (18, 20, 9, 24, 22), (18, 21, 12, 15, 26), (18, 22, 7, 25, 23),
   (18, 25, 9, 24, 22), (18, 26, 0, 24, 23), (19, 20, 0, 15, 25), (19, 21, 10, 25, 23), (19, 22, 11, 26, 13),
   (19, 23, 8, 21, 24), (19, 26, 0, 25, 24), (20, 22, 6, 21, 24), (20, 23, 12, 26, 14), (20, 24, 9, 22, 25),
   (20, 26, 0, 21, 25), (21, 23, 0, 22, 26), (21, 24, 0, 26, 25), (22, 24, 0, 23, 26), (22, 25, 0, 26, 21),
   (23, 25, 0, 24, 26)]

/-- The four determinants of an entry of `nonEdgeCert` are positive, at a distance. -/
def certOK (q : Fin 27 × Fin 27 × Fin 27 × Fin 27 × Fin 27) : Bool :=
  big (orientT q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) && (big (orientT q.1 q.2.1 q.2.2.2.1 q.2.2.2.2) &&
    (big (orientT q.1 q.2.2.1 q.2.1 q.2.2.2.2) && big (orientT q.1 q.2.2.1 q.2.2.2.1 q.2.1)))

theorem nonEdgeCert_all : nonEdgeCert.all certOK = true := by
  decide +kernel

/-- The four determinants of a certificate are at least `1/100`: that of `a, b, c`, and those in which `j` takes
the place of `a`, of `b` and of `c`. -/
theorem nonEdgeCert_ok : ∀ q ∈ nonEdgeCert,
    10 ^ 43 ≤ orientZ q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧ 10 ^ 43 ≤ orientZ q.1 q.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      10 ^ 43 ≤ orientZ q.1 q.2.2.1 q.2.1 q.2.2.2.2 ∧ 10 ^ 43 ≤ orientZ q.1 q.2.2.1 q.2.2.2.1 q.2.1 := by
  intro q hq
  have h := List.all_eq_true.mp nonEdgeCert_all q hq
  simp only [certOK, Bool.and_eq_true] at h
  simp only [orientZ_eq]
  exact ⟨big_sound h.1, big_sound h.2.1, big_sound h.2.2.1, big_sound h.2.2.2⟩

theorem nonEdgeCover_all : ((List.range 27).all fun i => (List.range 27).all fun j => !Nat.blt i j ||
    ((polyEdges.any fun e => Nat.beq (27 * e.1 + e.2) (27 * i + j)) ||
      nonEdgeCert.any fun q => Nat.beq (27 * q.1 + q.2.1) (27 * i + j))) = true := by
  decide +kernel

/-- Every pair `i < j` that is not an edge has a certificate. -/
theorem nonEdgeCert_cover (i j : Fin 27) (hij : i < j) (hE : (i, j) ∉ polyEdges) :
    ∃ q ∈ nonEdgeCert, q.1 = i ∧ q.2.1 = j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp nonEdgeCover_all i (List.mem_range.mpr i.isLt)) j
    (List.mem_range.mpr j.isLt)
  have h1 : Nat.blt i j = true := by rw [Nat.blt_eq]; exact hij
  rw [h1, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  have key : ∀ a b : Fin 27, 27 * (a : ℕ) + b = 27 * (i : ℕ) + j → a = i ∧ b = j := by
    intro a b e
    have := a.isLt; have := b.isLt; have := i.isLt; have := j.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rcases h with h | h
  · obtain ⟨e, he, h2⟩ := List.any_eq_true.mp h
    rw [Nat.beq_eq] at h2
    obtain ⟨e1, e2⟩ := key _ _ h2
    exact absurd ((Prod.ext e1 e2 : e = (i, j)) ▸ he) hE
  · obtain ⟨q, hq, h2⟩ := List.any_eq_true.mp h
    rw [Nat.beq_eq] at h2
    exact ⟨q, hq, key _ _ h2⟩

theorem edgeFaces_all : (polyEdges.all fun e => polyTriangles.any fun f => (corner f e.1 && corner f e.2) &&
    polyTriangles.any fun g => (corner g e.1 && corner g e.2) &&
      decide (∀ l : Fin 27, ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2))
        ↔ (l = e.1 ∨ l = e.2))) = true := by
  decide +kernel

/-- Every edge is the intersection of two of the triangles. -/
theorem edge_faces : ∀ e ∈ polyEdges, ∃ f ∈ polyTriangles, ∃ g ∈ polyTriangles, ∀ l : Fin 27,
    ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2)) ↔ (l = e.1 ∨ l = e.2) := by
  intro e he
  obtain ⟨f, hf, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp edgeFaces_all e he)
  rw [Bool.and_eq_true] at h1
  obtain ⟨g, hg, h2⟩ := List.any_eq_true.mp h1.2
  rw [Bool.and_eq_true] at h2
  exact ⟨f, hf, g, hg, of_decide_eq_true h2.2⟩

theorem vertexFaces_all : ((List.finRange 27).all fun i => polyTriangles.any fun f => corner f i &&
    polyTriangles.any fun g => corner g i &&
      decide (∀ l : Fin 27, ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2)) ↔ l = i))
        = true := by
  decide +kernel

/-- Every point is the intersection of two of the triangles. -/
theorem vertex_faces (i : Fin 27) : ∃ f ∈ polyTriangles, ∃ g ∈ polyTriangles, ∀ l : Fin 27,
    ((l = f.1 ∨ l = f.2.1 ∨ l = f.2.2) ∧ (l = g.1 ∨ l = g.2.1 ∨ l = g.2.2)) ↔ l = i := by
  obtain ⟨f, hf, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp vertexFaces_all i (List.mem_finRange i))
  rw [Bool.and_eq_true] at h1
  obtain ⟨g, hg, h2⟩ := List.any_eq_true.mp h1.2
  rw [Bool.and_eq_true] at h2
  exact ⟨f, hf, g, hg, of_decide_eq_true h2.2⟩

/-! ## Faces -/

section Faces

variable {x : Fin 27 → Fin 3 → ℝ}

/-- The points common to two faces form a face, if there is such a point. -/
theorem isFace_inter {S T : Set (Fin 27)} (hS : IsFace x S) (hT : IsFace x T) (hne : (S ∩ T).Nonempty) :
    IsFace x (S ∩ T) := by
  obtain ⟨-, u, c, -, h⟩ := id hS
  obtain ⟨-, v, d, -, h'⟩ := hT
  have hsum : ∀ i, ∑ k, (u k + v k) * x i k = ∑ k, u k * x i k + ∑ k, v k * x i k := fun i => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  by_cases huv : (fun k => u k + v k) = 0
  · -- the two functionals cancel: then all points lie in both planes
    have z : ∀ k, u k + v k = 0 := fun k => congrFun huv k
    have hz : ∀ i, ∑ k, u k * x i k + ∑ k, v k * x i k = 0 := fun i => by
      rw [← hsum i]
      exact Finset.sum_eq_zero fun k _ => by rw [z k, zero_mul]
    obtain ⟨i0, hi0S, hi0T⟩ := hne
    have hcd : c + d = 0 := by
      have e1 := (h i0).2.mpr hi0S
      have e2 := (h' i0).2.mpr hi0T
      have e3 := hz i0
      linarith
    have hall : ∀ i, i ∈ S ∩ T := fun i => by
      have a1 := (h i).1
      have a2 := (h' i).1
      have e3 := hz i
      exact ⟨(h i).2.mp (by linarith), (h' i).2.mp (by linarith)⟩
    have hS' : S ∩ T = S := Set.ext fun i => ⟨fun hi => hi.1, fun _ => hall i⟩
    rw [hS']
    exact hS
  · refine ⟨hne, fun k => u k + v k, c + d, huv, fun i => ?_⟩
    show ∑ k, (u k + v k) * x i k ≤ c + d ∧ (∑ k, (u k + v k) * x i k = c + d ↔ i ∈ S ∩ T)
    rw [hsum i]
    have a1 := (h i).1
    have a2 := (h' i).1
    refine ⟨by linarith, fun he => ⟨(h i).2.mp (by linarith), (h' i).2.mp (by linarith)⟩, fun hi => ?_⟩
    rw [(h i).2.mpr hi.1, (h' i).2.mpr hi.2]

/-- Three points span a face if all other points lie strictly on one side of their plane. The number `s` is the
sign of this side. -/
theorem isFace_triangle {i j k : Fin 27} {s : ℝ}
    (h : ∀ l, l = i ∨ l = j ∨ l = k ∨ s * orient x i j k l < 0)
    (hl : ∃ l : Fin 27, l ≠ i ∧ l ≠ j ∧ l ≠ k) : IsFace x {i, j, k} := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, ∀ m, u m
      = s * crossv (fun m => x j m - x i m) (fun m => x k m - x i m) m := ⟨_, fun _ => rfl⟩
  have key : ∀ l, ∑ m, u m * x l m = ∑ m, u m * x i m + s * orient x i j k l := by
    intro l
    have e : dotv (crossv (fun m => x j m - x i m) (fun m => x k m - x i m)) (fun m => x l m - x i m)
        = orient x i j k l := dotv_crossv _ _ _
    rw [← e, Fin.sum_univ_three, Fin.sum_univ_three, hu, hu, hu]
    simp only [dotv]
    ring
  have oi : orient x i j k i = 0 := by
    simp only [orient, det3]
    ring
  have oj : orient x i j k j = 0 := by
    simp only [orient, det3]
    ring
  have ok : orient x i j k k = 0 := by
    simp only [orient, det3]
    ring
  refine ⟨⟨i, Set.mem_insert _ _⟩, u, ∑ m, u m * x i m, ?_, fun l => ?_⟩
  · intro h0
    obtain ⟨l, n1, n2, n3⟩ := hl
    have hk := key l
    rw [h0] at hk
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hk
    rcases h l with e | e | e | e
    · exact n1 e
    · exact n2 e
    · exact n3 e
    · linarith
  · rw [key l]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h l with e | e | e | e
    · rw [e, oi, mul_zero, add_zero]
      exact ⟨le_refl _, fun _ => Or.inl rfl, fun _ => rfl⟩
    · rw [e, oj, mul_zero, add_zero]
      exact ⟨le_refl _, fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
    · rw [e, ok, mul_zero, add_zero]
      exact ⟨le_refl _, fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
    · refine ⟨by linarith, fun he => absurd he (by linarith), fun hm => ?_⟩
      exfalso
      rcases hm with e' | e' | e'
      · rw [e', oi, mul_zero] at e
        exact lt_irrefl _ e
      · rw [e', oj, mul_zero] at e
        exact lt_irrefl _ e
      · rw [e', ok, mul_zero] at e
        exact lt_irrefl _ e

end Faces

section Main

variable {x : Fin 27 → Fin 3 → ℝ}

/-- **The 50 triangles are faces.** -/
theorem tri_face (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 9) :
    ∀ t ∈ polyTriangles, IsFace x {t.1, t.2.1, t.2.2} := by
  intro t ht
  rcases tri_side t ht with h | h
  · refine isFace_triangle (s := 1) (fun l => ?_) (tri_other t ht)
    rcases h l with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (by rw [one_mul]; exact orient_neg hd e)))
  · refine isFace_triangle (s := -1) (fun l => ?_) (tri_other t ht)
    rcases h l with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (by have := orient_pos hd e; linarith)))

theorem three_zero {p q r P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) (hp : p ≤ 0) (hq : q ≤ 0)
    (hr : r ≤ 0) (h : 0 = P * p + Q * q + R * r) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have p1 := mul_nonpos_of_nonneg_of_nonpos hP.le hp
  have p2 := mul_nonpos_of_nonneg_of_nonpos hQ.le hq
  have p3 := mul_nonpos_of_nonneg_of_nonpos hR.le hr
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp (by linarith : P * p = 0)).resolve_left (ne_of_gt hP)
  · exact (mul_eq_zero.mp (by linarith : Q * q = 0)).resolve_left (ne_of_gt hQ)
  · exact (mul_eq_zero.mp (by linarith : R * r = 0)).resolve_left (ne_of_gt hR)

/-- Three distinct elements of a set of labels, in increasing order. -/
theorem sorted3 {S : Set (Fin 27)} {a b c : Fin 27} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∃ i j k, i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ i < j ∧ j < k := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, ha, hb, hc, h1, h3⟩
  · exact ⟨a, c, b, ha, hc, hb, h2, h3⟩
  · exact absurd (lt_trans h1 h3) (lt_asymm h2)
  · exact ⟨c, a, b, hc, ha, hb, h2, h1⟩
  · exact ⟨b, a, c, hb, ha, hc, h1, h2⟩
  · exact absurd (lt_trans h2 h3) (lt_asymm h1)
  · exact ⟨b, c, a, hb, hc, ha, h3, h2⟩
  · exact ⟨c, b, a, hc, hb, ha, h3, h1⟩

/-- **There are no other faces**: a face consists of one point, of the two points of an edge, or of the three
points of a triangle. -/
theorem face_classify (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 9) {S : Set (Fin 27)} (hS : IsFace x S) :
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ polyEdges ∧ S = {i, j})
      ∨ (∃ i j k, (i, j, k) ∈ polyTriangles ∧ S = {i, j, k}) := by
  obtain ⟨hne, u, c, hu, h⟩ := hS
  -- the functional on the vectors from a point of `S`
  have rel : ∀ i ∈ S, ∀ l, dotv u (fun m => x l m - x i m) ≤ 0
      ∧ (dotv u (fun m => x l m - x i m) = 0 ↔ l ∈ S) := by
    intro i hi l
    have e : dotv u (fun m => x l m - x i m) = ∑ k, u k * x l k - ∑ k, u k * x i k := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [dotv]
      ring
    have hi' := (h i).2.mpr hi
    have hl1 := (h l).1
    rw [e, hi']
    refine ⟨by linarith, fun h0 => (h l).2.mp (by linarith), fun hl => ?_⟩
    rw [(h l).2.mpr hl, sub_self]
  -- two points of `S` are the ends of an edge
  have pair : ∀ i j, i ∈ S → j ∈ S → i < j → (i, j) ∈ polyEdges := by
    intro i j hi hj hij
    by_contra hE
    obtain ⟨⟨i', j', a, b, cc⟩, hq, h1, h2⟩ := nonEdgeCert_cover i j hij hE
    dsimp only at h1 h2
    subst h1
    subst h2
    obtain ⟨c1, c2, c3, c4⟩ := nonEdgeCert_ok _ hq
    dsimp only at c1 c2 c3 c4
    have D : 0 < det3 (fun m => x a m - x i' m) (fun m => x b m - x i' m) (fun m => x cc m - x i' m) :=
      orient_pos hd c1
    have Da : 0 < det3 (fun m => x j' m - x i' m) (fun m => x b m - x i' m) (fun m => x cc m - x i' m) :=
      orient_pos hd c2
    have Db : 0 < det3 (fun m => x a m - x i' m) (fun m => x j' m - x i' m) (fun m => x cc m - x i' m) :=
      orient_pos hd c3
    have Dc : 0 < det3 (fun m => x a m - x i' m) (fun m => x b m - x i' m) (fun m => x j' m - x i' m) :=
      orient_pos hd c4
    have cr := cramer_dot u (fun m => x j' m - x i' m) (fun m => x a m - x i' m) (fun m => x b m - x i' m)
      (fun m => x cc m - x i' m)
    rw [(rel i' hi j').2.mpr hj, mul_zero] at cr
    obtain ⟨z1, z2, z3⟩ := three_zero Da Db Dc (rel i' hi a).1 (rel i' hi b).1 (rel i' hi cc).1 cr
    exact hu (eq_zero_of_dotv (ne_of_gt D) z1 z2 z3)
  -- three points of `S` are the corners of a triangle, and `S` has no further point
  have triple : ∀ i j k, i ∈ S → j ∈ S → k ∈ S → i < j → j < k →
      (i, j, k) ∈ polyTriangles ∧ ∀ l ∈ S, l = i ∨ l = j ∨ l = k := by
    intro i j k hi hj hk hij hjk
    have ej := (rel i hi j).2.mpr hj
    have ek := (rel i hi k).2.mpr hk
    by_cases hT : (i, j, k) ∈ polyTriangles
    · refine ⟨hT, fun l hl => ?_⟩
      have hside := tri_side _ hT
      dsimp only at hside
      obtain ⟨l0, n1, n2, n3⟩ := tri_other _ hT
      dsimp only at n1 n2 n3
      have hne0 : ∀ l : Fin 27, l = i ∨ l = j ∨ l = k ∨ orient x i j k l ≠ 0 := by
        intro l
        rcases hside with h | h
        · rcases h l with e | e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr (ne_of_lt (orient_neg hd e))))
        · rcases h l with e | e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr (ne_of_gt (orient_pos hd e))))
      have h0 : orient x i j k l0 ≠ 0 := by
        rcases hne0 l0 with e | e | e | e
        · exact absurd e n1
        · exact absurd e n2
        · exact absurd e n3
        · exact e
      obtain ⟨N, τ, -, hτ, hv⟩ := triple_sign hu ej ek h0
      rcases hne0 l with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exfalso
        have e1 : N * dotv u (fun m => x l m - x i m) = τ * orient x i j k l := hv _
        rw [(rel i hi l).2.mpr hl, mul_zero] at e1
        exact mul_ne_zero hτ e e1.symm
    · exfalso
      obtain ⟨⟨lp, hp⟩, ⟨lm, hm⟩⟩ := nonface_witness i j k hij hjk hT
      have op := orient_pos hd hp
      have om := orient_neg hd hm
      obtain ⟨N, τ, hN, hτ, hv⟩ := triple_sign hu ej ek (ne_of_gt op)
      have e1 : N * dotv u (fun m => x lp m - x i m) = τ * orient x i j k lp := hv _
      have e2 : N * dotv u (fun m => x lm m - x i m) = τ * orient x i j k lm := hv _
      have t1 : τ * orient x i j k lp ≤ 0 := by
        rw [← e1]
        exact mul_nonpos_of_nonneg_of_nonpos hN.le (rel i hi lp).1
      have t2 : τ * orient x i j k lm ≤ 0 := by
        rw [← e2]
        exact mul_nonpos_of_nonneg_of_nonpos hN.le (rel i hi lm).1
      have ht1 : τ ≤ 0 := by
        by_contra hc
        have := mul_pos (not_le.mp hc) op
        linarith
      have ht2 : 0 ≤ τ := by
        by_contra hc
        have := mul_pos_of_neg_of_neg (not_le.mp hc) om
        linarith
      exact hτ (le_antisymm ht1 ht2)
  -- the three cases
  obtain ⟨i0, hi0⟩ := hne
  by_cases h1 : ∃ j, j ∈ S ∧ j ≠ i0
  · obtain ⟨j0, hj0, hji⟩ := h1
    by_cases h2 : ∃ k, k ∈ S ∧ k ≠ i0 ∧ k ≠ j0
    · obtain ⟨k0, hk0, hki, hkj⟩ := h2
      obtain ⟨i, j, k, hi, hj, hk, hij, hjk⟩ := sorted3 hi0 hj0 hk0 (Ne.symm hji) (Ne.symm hki) (Ne.symm hkj)
      obtain ⟨hT, hall⟩ := triple i j k hi hj hk hij hjk
      refine Or.inr (Or.inr ⟨i, j, k, hT, Set.ext fun l => ?_⟩)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨hall l, ?_⟩
      rintro (e | e | e)
      · rw [e]; exact hi
      · rw [e]; exact hj
      · rw [e]; exact hk
    · have hall : ∀ l ∈ S, l = i0 ∨ l = j0 := by
        intro l hl
        by_contra hc
        exact h2 ⟨l, hl, fun e => hc (Or.inl e), fun e => hc (Or.inr e)⟩
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · refine Or.inr (Or.inl ⟨j0, i0, pair j0 i0 hj0 hi0 hlt, Set.ext fun l => ?_⟩)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hl => (hall l hl).symm, ?_⟩
        rintro (e | e)
        · rw [e]; exact hj0
        · rw [e]; exact hi0
      · refine Or.inr (Or.inl ⟨i0, j0, pair i0 j0 hi0 hj0 hgt, Set.ext fun l => ?_⟩)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hl => hall l hl, ?_⟩
        rintro (e | e)
        · rw [e]; exact hi0
        · rw [e]; exact hj0
  · refine Or.inl ⟨i0, Set.ext fun l => ?_⟩
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hl => ?_, fun e => ?_⟩
    · by_contra hc
      exact h1 ⟨l, hl, hc⟩
    · rw [e]
      exact hi0

/-- **The polyhedron.** The faces of a configuration within `10⁻⁹` of the candidate are its 27 points, the
75 edges and the 50 triangles. -/
theorem polyhedron_of_close (hd : ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 9) : IsPolyhedron x := by
  intro S
  refine ⟨face_classify hd, ?_⟩
  rintro (⟨i, rfl⟩ | ⟨i, j, he, rfl⟩ | ⟨i, j, k, ht, rfl⟩)
  · obtain ⟨f, hf, g, hg, hfg⟩ := vertex_faces i
    have e : ({f.1, f.2.1, f.2.2} : Set (Fin 27)) ∩ {g.1, g.2.1, g.2.2} = {i} := Set.ext fun l => by
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hfg l
    rw [← e]
    exact isFace_inter (tri_face hd f hf) (tri_face hd g hg) ⟨i, by rw [e]; exact Set.mem_singleton i⟩
  · obtain ⟨f, hf, g, hg, hfg⟩ := edge_faces (i, j) he
    have e : ({f.1, f.2.1, f.2.2} : Set (Fin 27)) ∩ {g.1, g.2.1, g.2.2} = {i, j} := Set.ext fun l => by
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hfg l
    rw [← e]
    exact isFace_inter (tri_face hd f hf) (tri_face hd g hg) ⟨i, by rw [e]; exact Set.mem_insert _ _⟩
  · exact tri_face hd (i, j, k) ht

end Main

end T27.Polyhedron
