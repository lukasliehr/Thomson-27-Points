module

public import T27.RefCertD0
public import T27.RefData

/-! Kernel checks of the rounded coordinates of the reference and of the intervals for its chords (`Init` only). -/

@[expose] public section
namespace T27.Ref.Cert
open CAP

/-- The raw slot `k` of the coordinates: the coordinate with the factor `2 ^ 34`, plus `2 ^ 36`. -/
noncomputable def raw (k : Nat) : Nat := slot 37 xT k

/-- `|2 ^ 34 u + 2 ^ 36 - n| < 1` for the number `u` in the ball. -/
noncomputable def nearQ (u : Ball) (n : Nat) : Bool :=
  gtQ pr bi (ops.add u (ops.nat 4)) (Nat.sub n 1) 17179869184 && ltQ pr bi (ops.add u (ops.nat 4)) (Nat.add n 1) 17179869184 && Nat.ble 1 n

/-- The second coordinate from its square: `m = |n - 2 ^ 36|`, with the sign of the sine of `p π / 5`. -/
def sideQ (s : Ball) (p n : Nat) : Bool :=
  cond (Nat.beq (Nat.mod p 5) 0) (Nat.beq n 68719476736)
    (cond (Nat.blt p 5)
      (Nat.blt 68719476736 n && gtQ pr bi s (Nat.pow (Nat.sub (Nat.sub n 68719476736) 1) 2) 295147905179352825856 &&
        ltQ pr bi s (Nat.pow (Nat.add (Nat.sub n 68719476736) 1) 2) 295147905179352825856)
      (Nat.blt n 68719476736 && gtQ pr bi s (Nat.pow (Nat.sub (Nat.sub 68719476736 n) 1) 2) 295147905179352825856 &&
        ltQ pr bi s (Nat.pow (Nat.add (Nat.sub 68719476736 n) 1) 2) 295147905179352825856))

noncomputable def coorOk (i : Nat) : Bool :=
  frcN (ht i) fun h => frcN (ph i) fun p =>
  frcB (jrad ops envNear h).v fun r => frcB (ops.mul r (ccos ops envNear p)) fun x =>
  frcB (ops.sub (ops.mul r r) (ops.mul x x)) fun s => frcB (jz ops envNear h).v fun z =>
    nearQ x (raw (Nat.mul 3 i)) && sideQ s p (raw (Nat.add (Nat.mul 3 i) 1)) && nearQ z (raw (Nat.add (Nat.mul 3 i) 2))
noncomputable def coorAll : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => ih && coorOk i) 27

/-- The square of the distance of two rounded points. -/
noncomputable def sqd (i j : Nat) : Int := sq3 intAr (sub3 intAr (xP i) (xP j))

/-- The lower ends of the intervals for the chords of the 30 classes, with the factor `2 ^ 20`. -/
def sN (T c : Nat) : Nat := slot 24 T c

/-- The chord of the pair is in the interval of its class: `S / 2 ^ 20 < s < (S + 2) / 2 ^ 20`. -/
noncomputable def chordOk (T i j : Nat) : Bool :=
  frcN (sN T (cls i j)) fun S =>
    decide (Int.add (Int.ofNat (Nat.mul (Nat.pow S 2) 268435456)) (Int.ofNat 1099511627776) ≤ sqd i j) &&
    decide (Int.add (sqd i j) (Int.ofNat 1099511627776) ≤ Int.ofNat (Nat.mul (Nat.pow (Nat.add S 2) 2) 268435456))
end T27.Ref.Cert
