module

public import T27.TwoChecks

/-! Checker for the certificate `Fan.Cert` (C10): seven planes and a series of degree 15.

The series is `h l / S`; the shift of row `i` in degree `l > 0` is `h l * a l / (S T)` with integers `a l`, so
the cross terms `q q' / h` are again integers over a common scale. -/

@[expose] public section
namespace T27.Two

def tab (n : Nat) (f : Nat → Int) : List Int := (List.range n).map f

/-- Heights `w / 1000`, `v / 1000`, share `c / 10000`, constant `m / (S T)`; `e / S` bounds
`0.401 + c - gain`, `k / S` bounds `0.7 / 2048` times the slope of `w`. -/
structure FanRow where
  w : Int
  v : Int
  c : Int
  m : Int
  e : Int
  k : Int
  a : List Int
  cutsP : List Int
  cutsN : List Int

structure FanData where
  X : Int
  H : Int
  S : Int
  T : Int
  h : List Int
  rows : List FanRow
  cutsR : List Int
  cutsX : List (List (List Int))

def FanData.row (D : FanData) (i : Nat) : FanRow := D.rows.getD i ⟨0, 0, 0, 0, 0, 0, [], [], []⟩

/-- `2 S T^2` times the gain. -/
def gainI (D : FanData) (r : FanRow) : Int :=
  54 * (r.m * D.T) - sumI (tab 16 fun l => D.h.getD l 0 * (r.a.getD l 0 * r.a.getD l 0))

def capL (D : FanData) (r : FanRow) : List Int :=
  tab 16 fun l => if l = 0 then -r.m else D.h.getD l 0 * r.a.getD l 0

def crossL (D : FanData) (r s : FanRow) : List Int :=
  tab 16 fun l => if l = 0 then (r.c + s.c) * (D.S * (D.T * D.T)) else
    -20000 * (D.h.getD l 0 * (r.a.getD l 0 * s.a.getD l 0))

def nearL (D : FanData) (r : FanRow) : List Int :=
  tab 16 fun l => if l = 0 then D.h.getD 0 0 + r.e else D.h.getD l 0

def nearO {α : Type} (o : Ops α) (D : FanData) (r : FanRow) : α :=
  o.add (residO o D.S (nearL D r)) (o.smul (4398046511104 * r.k) (o.of [0, 0, 1024, 0, 128, 0, 24, 0, 5]))

def fanRowOk (D : FanData) (r : FanRow) : Bool :=
  decide (829 ≤ r.w ∧ r.w < 1000) && (decide (0 ≤ r.c ∧ 0 ≤ r.k) &&
  (decide (2 * (r.c * (D.S * (D.T * D.T))) ≤ 10000 * gainI D r) &&
  (decide (2 * ((4010 + r.c) * (D.S * (D.T * D.T))) - 10000 * gainI D r ≤ 20000 * (r.e * (D.T * D.T))) &&
  (decide ((20480 * r.k) * (20480 * r.k) * (1000000 - r.w * r.w) ≤ (7 * (D.S * r.w)) * (7 * (D.S * r.w))) &&
  (posOn D.X D.H 33 (nearO (pk D.X) D r) 1000 581 r.cutsN && last 581 r.cutsN == 800)))))

def capOk (D : FanData) (r : FanRow) : Bool :=
  decide (r.v ≤ 882) &&
  (posOn D.X D.H 17 (linO (pk D.X) (capL D r) leg) 1000 (-1000) r.cutsP && last (-1000) r.cutsP == r.v)

def crossOk (D : FanData) (i j : Nat) : Bool :=
  posOn D.X D.H 17 (linO (pk D.X) (crossL D (D.row i) (D.row j)) leg) 1000 374 ((D.cutsX.getD i []).getD j []) &&
  last 374 ((D.cutsX.getD i []).getD j []) == 920

def fanCheck (D : FanData) : Bool :=
  D.X == 2 * D.H && (decide (0 < D.S ∧ 0 < D.T) && (D.h.length == 16 && (D.h.all (fun a => decide (0 ≤ a)) &&
  (((D.row 0).w == 829 && ((D.row 6).v == 1000 && (List.range 6).all fun i => (D.row i).v == (D.row (i+1)).w)) &&
  (((D.row 6).m == 0 && (D.row 6).a.all (fun a => a == 0)) &&
  ((List.range 7).all (fun i => fanRowOk D (D.row i)) && ((List.range 6).all (fun i => capOk D (D.row i)) &&
  ((List.range 6).all (fun i => (List.range (i+1)).all fun j => crossOk D i j) &&
  ((posOn D.X D.H 33 (residO (pk D.X) D.S D.h) 1000 581 D.cutsR && last 581 D.cutsR == 2000) &&
  decide (2 * 287302616 * D.S < 1000000 * (729 * D.h.getD 0 0 - 27 * sumI D.h) + 306000 * D.S))))))))))

end T27.Two
