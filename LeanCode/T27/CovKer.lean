import T27.OneKer4

/-! # The kernel check of a cover

A box holds an interval of slots `lo, hi` for every edge (`sta`, `loS`, `hiS`). `Cv` is a subdivision of a box: a leaf with the number of a piece, or
the splitting of the interval of one edge. The box of a leaf lies in the piece after a relabelling by an automorphism of the hull. -/
namespace T27.Cov.K
open T27.One.K

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul

/-! The format: bits of an edge, the interval of all chords up to `0.9`, the interval of all longer chords. -/
def nb : Nat := 12
def dfl : Nat := 3861
def lgc : Nat := 1280

/-- `lf p a`: the box lies in the piece number `p`, moved by the automorphism number `a`;
`nd k m x y`: the interval of edge `k` is split at the slot `m`. -/
inductive Cv where
  | lf (p a : Nat)
  | nd (k m : Nat) (x y : Cv)

/-- An automorphism of the hull: the images of the 27 labels in fields of 5 bits, and the images of the 75 edge numbers in fields of 7 bits. -/
structure Au where
  (g e : Nat)
/-- A piece: its intervals, and the numbers of the edges with an interval other than `dfl`. -/
structure Pc where
  (st : Nat)
  (sp : List Nat)

def gg (m : Au) (i : Nat) : Nat := Nat.mod (Nat.shiftRight m.g (5 *' i)) 32
def ge (m : Au) (k : Nat) : Nat := Nat.mod (Nat.shiftRight m.e (7 *' k)) 128
noncomputable def allL (f : Nat → Bool) (l : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => f a && ih) l
noncomputable def anyL (f : Nat → Bool) (l : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun a _ ih => f a || ih) l

/-- the set of the values below `n`, as bits -/
def orN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.lor (Nat.pow 2 (f n)) (orN f n)

/-- The test of an automorphism. -/
def auK (R : RW) (m : Au) : Bool :=
  (allN (fun i => Nat.blt (gg m i) 27 && allN (fun j => !Nat.beq (gg m i) (gg m j)) i) 27 &&
   allN (fun i => allN (fun j => Bool.xor (ad R i j) (!ad R (gg m i) (gg m j))) 27) 27) &&
  allN (fun k => Nat.blt (ge m k) 75 && (fun a b =>
    ((Nat.beq (gg m a.y) b.y && Nat.beq (gg m a.z) b.z) || (Nat.beq (gg m a.y) b.z && Nat.beq (gg m a.z) b.y)))
      (List.getD R.es k e00) (List.getD R.es (ge m k) e00)) 75 && Nat.beq (orN (ge m) 75) 37778931862957161709567
/-- The test of a piece. -/
noncomputable def pcK (p : Pc) : Bool := allL (fun k => Nat.blt k 75) p.sp && allN (fun k => Nat.ble (hiS (sta p.st k)) 60 && (Nat.beq (sta p.st k) dfl || anyL (Nat.beq k) p.sp)) 75

/-- The interval `s` lies in the interval `t`. -/
def leS (s t : Nat) : Bool := Nat.ble (loS t) (loS s) && Nat.ble (hiS s) (hiS t)
/-- The box `c`, whose long edges are among `D`, lies in the moved piece. Only the special edges of the piece are compared; the long edges must be
images of special edges. -/
noncomputable def lfK (p : Pc) (m : Au) (D : List Nat) (c : Nat) : Bool :=
  allL (fun k => leS (sta c (ge m k)) (sta p.st k)) p.sp && allL (fun d => anyL (fun k => Nat.beq (ge m k) d) p.sp) D

/-- the box `c` with the interval `v` for edge `k` -/
def put (c k v : Nat) : Nat :=
  Nat.lor (Nat.land c (Nat.xor (Nat.sub (Nat.pow 2 (75 *' nb)) 1) (Nat.shiftLeft 4095 (nb *' k)))) (Nat.shiftLeft v (nb *' k))
noncomputable def cvK (P : List Pc) (M : List Au) (D : List Nat) : Cv → Nat → Bool
  | .lf p a, c => (Nat.blt p (List.length P) && Nat.blt a (List.length M)) && lfK (List.getD P p ⟨0, []⟩) (List.getD M a ⟨0, 0⟩) D c
  | .nd k m a b, c => (Nat.blt k 75 && (Nat.blt (loS (sta c k)) m && Nat.blt m (hiS (sta c k)))) &&
      (cvK P M D a (put c k (loS (sta c k) +' 64 *' m)) && cvK P M D b (put c k (m +' 64 *' hiS (sta c k))))

/-- The box of a set `D` of long edges with the numbers `N`: these edges have the interval of long chords, all other edges that of the others. -/
def inD (D : List (Nat × Nat)) (e : Ed) : Bool := List.any D fun d => Nat.beq d.1 e.y && Nat.beq d.2 e.z
noncomputable def bxK (R : RW) (D : List (Nat × Nat)) (N : List Nat) (c : Nat) : Bool :=
  allN (fun k => bif inD D (List.getD R.es k e00) then Nat.beq (sta c k) lgc && anyL (Nat.beq k) N else Nat.beq (sta c k) dfl) 75
def dK (D : List (Nat × Nat)) : Bool := List.all D fun d => Nat.blt d.1 d.2 && Nat.blt d.2 27

/-- One set of long edges with their numbers, its box and its subdivision. -/
structure Se where
  (D : List (Nat × Nat))
  (N : List Nat)
  (c : Nat)
  (T : Cv)
noncomputable def seK (R : RW) (P : List Pc) (M : List Au) (s : Se) : Bool := (dK s.D && bxK R s.D s.N s.c) && cvK P M s.N s.T s.c

/-- The test of the list of edges of the hull. -/
def roK (R : RW) : Bool :=
  allN (fun k => (fun e => (Nat.blt e.y e.z && Nat.blt e.z 27) && ad R e.y e.z) (List.getD R.es k e00)) 75
end T27.Cov.K
