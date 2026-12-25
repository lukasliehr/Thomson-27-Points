module

public import CAP.Interval.Kernel
public import CAP.Core.Force

/-! Kernel part for the reference configuration (`Init` only): jets of order two in the parameters `(a, b)`,
evaluated in balls. The jet formulas are generic in the arithmetic, so that the same definition is read over the
real numbers in `T27/RefJet.lean`. -/

@[expose] public section
namespace T27.Ref
open CAP CAP.Interval

/-- An arithmetic. -/
structure Ops (α : Type) where
  nat : Nat → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  inv : α → α
  sqrt : α → α

/-- Value, first and second derivatives. -/
structure J (α : Type) where
  v : α
  x : α
  y : α
  xx : α
  xy : α
  yy : α

section
variable {α : Type} (O : Ops α)
/-- A constant. -/
def jcst (c : α) : J α := ⟨c, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0⟩
def jnat (n : Nat) : J α := jcst O (O.nat n)
def jvarA (a : α) : J α := ⟨a, O.nat 1, O.nat 0, O.nat 0, O.nat 0, O.nat 0⟩
def jvarB (b : α) : J α := ⟨b, O.nat 0, O.nat 1, O.nat 0, O.nat 0, O.nat 0⟩
def jadd (u w : J α) : J α :=
  ⟨O.add u.v w.v, O.add u.x w.x, O.add u.y w.y, O.add u.xx w.xx, O.add u.xy w.xy, O.add u.yy w.yy⟩
def jsub (u w : J α) : J α :=
  ⟨O.sub u.v w.v, O.sub u.x w.x, O.sub u.y w.y, O.sub u.xx w.xx, O.sub u.xy w.xy, O.sub u.yy w.yy⟩
def jmul (u w : J α) : J α :=
  ⟨O.mul u.v w.v,
   O.add (O.mul u.x w.v) (O.mul u.v w.x),
   O.add (O.mul u.y w.v) (O.mul u.v w.y),
   O.add (O.add (O.mul u.xx w.v) (O.mul (O.nat 2) (O.mul u.x w.x))) (O.mul u.v w.xx),
   O.add (O.add (O.mul u.xy w.v) (O.add (O.mul u.x w.y) (O.mul u.y w.x))) (O.mul u.v w.xy),
   O.add (O.add (O.mul u.yy w.v) (O.mul (O.nat 2) (O.mul u.y w.y))) (O.mul u.v w.yy)⟩
/-- The reciprocal, with `w = 1 / u` and `s = w ^ 2`. -/
def jinvAux (u : J α) (w s : α) : J α :=
  ⟨w, O.sub (O.nat 0) (O.mul u.x s), O.sub (O.nat 0) (O.mul u.y s),
   O.sub (O.mul (O.nat 2) (O.mul (O.mul u.x u.x) (O.mul s w))) (O.mul u.xx s),
   O.sub (O.mul (O.nat 2) (O.mul (O.mul u.x u.y) (O.mul s w))) (O.mul u.xy s),
   O.sub (O.mul (O.nat 2) (O.mul (O.mul u.y u.y) (O.mul s w))) (O.mul u.yy s)⟩
def jinv (u : J α) : J α := jinvAux O u (O.inv u.v) (O.mul (O.inv u.v) (O.inv u.v))
/-- The square root `s`, with `w = 1 / (2 s)` and `z = 2 w ^ 2`. -/
def jsqrtAux (u : J α) (s w z : α) : J α :=
  ⟨s, O.mul u.x w, O.mul u.y w,
   O.sub (O.mul u.xx w) (O.mul z (O.mul u.x (O.mul u.x w))),
   O.sub (O.mul u.xy w) (O.mul z (O.mul u.x (O.mul u.y w))),
   O.sub (O.mul u.yy w) (O.mul z (O.mul u.y (O.mul u.y w)))⟩
def jsqrt (u : J α) : J α :=
  jsqrtAux O u (O.sqrt u.v) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))
    (O.mul (O.nat 2) (O.mul (O.inv (O.mul (O.nat 2) (O.sqrt u.v))) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))))
end

/-! ## Heights and phases of the 27 points -/

/-- Height index: the poles are `0` and `6`, the rings `1, …, 5`. -/
def ht (i : Nat) : Nat :=
  cond (Nat.beq i 0) 0 (cond (Nat.beq i 26) 6 (Nat.add (Nat.div (Nat.sub i 1) 5) 1))
/-- Phase in units of `π / 5`. -/
def ph (i : Nat) : Nat :=
  cond (Nat.beq i 0) 0 (cond (Nat.beq i 26) 0
    (Nat.add (Nat.mul 2 (Nat.mod (Nat.sub i 1) 5)) (Nat.mod (Nat.div (Nat.sub i 1) 5) 2)))
/-- Difference of two phases. -/
def dm (i j : Nat) : Nat := Nat.mod (Nat.sub (Nat.add (ph i) 10) (ph j)) 10

/-- The inputs `a`, `b`, `cos (π / 5)`, `cos (2 π / 5)`. -/
structure Env (α : Type) where
  a : α
  b : α
  c : α
  d : α

section
variable {α : Type} (O : Ops α) (e : Env α)
/-- The height. -/
def jz (h : Nat) : J α :=
  cond (Nat.beq h 0) (jnat O 1) (cond (Nat.beq h 1) (jvarA O e.a) (cond (Nat.beq h 2) (jvarB O e.b)
    (cond (Nat.beq h 3) (jnat O 0) (cond (Nat.beq h 4) (jsub O (jnat O 0) (jvarB O e.b))
      (cond (Nat.beq h 5) (jsub O (jnat O 0) (jvarA O e.a)) (jsub O (jnat O 0) (jnat O 1)))))))
/-- The radius. -/
def jrad (h : Nat) : J α :=
  cond (Nat.beq h 0) (jnat O 0) (cond (Nat.beq h 6) (jnat O 0) (cond (Nat.beq h 3) (jnat O 1)
    (cond (Nat.beq h 1 || Nat.beq h 5) (jsqrt O (jsub O (jnat O 1) (jmul O (jvarA O e.a) (jvarA O e.a))))
      (jsqrt O (jsub O (jnat O 1) (jmul O (jvarB O e.b) (jvarB O e.b)))))))
/-- `cos (m π / 5)` for `m < 10`. -/
def ccos (m : Nat) : α :=
  cond (Nat.beq m 0) (O.nat 1) (cond (Nat.beq m 1 || Nat.beq m 9) e.c (cond (Nat.beq m 2 || Nat.beq m 8) e.d
    (cond (Nat.beq m 3 || Nat.beq m 7) (O.sub (O.nat 0) e.d) (cond (Nat.beq m 4 || Nat.beq m 6) (O.sub (O.nat 0) e.c)
      (O.sub (O.nat 0) (O.nat 1))))))
/-- The inner product of two points. -/
def jdot (h k m : Nat) : J α :=
  jadd O (jmul O (jmul O (jrad O e h) (jrad O e k)) (jcst O (ccos O e m))) (jmul O (jz O e h) (jz O e k))
/-- The reciprocal of the chord. -/
def jterm (h k m : Nat) : J α :=
  jinv O (jsqrt O (jsub O (jnat O 2) (jmul O (jnat O 2) (jdot O e h k m))))
/-- A sum. -/
noncomputable def jsum (t : Nat → J α) : Nat → J α :=
  Nat.rec (motive := fun _ => J α) (jnat O 0) (fun k ih => jadd O ih (t k))
/-- The energy. -/
noncomputable def jenergy : J α :=
  jsum O (fun i => jsum O (fun j => cond (Nat.blt i j) (jterm O e (ht i) (ht j) (dm i j)) (jnat O 0)) 27) 27
end

/-! ## Balls -/

abbrev Ball := Nat × Nat × Bool

/-- Newton iteration for the witness of a square root. Its quality is tested by `sqrtB`. -/
noncomputable def root (n t : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) t (fun _ ih => frcN ih (fun s => Nat.div (Nat.add s (Nat.div n s)) 2))

/-- Precision `p`, bias `2 ^ (p + 20)`. -/
noncomputable def ballO (p B : Nat) : Ops Ball where
  nat n := (Nat.add B (Nat.shiftLeft n p), 0, true)
  add := fadd B
  sub := fsub B
  mul := fmul p B
  inv := finv p B
  sqrt x := fsqrt p B x (root (Nat.shiftLeft (Nat.sub x.1 B) p) (Nat.shiftLeft 1 (Nat.add p 1)) 14)

/-- `F x`, with `x` as numerals. -/
noncomputable def frcB {β : Type} (x : Ball) (F : Ball → β) : β :=
  frcN x.1 (fun b => frcN x.2.1 (fun r => Bool.rec (motive := fun _ => β) (F (b, r, false)) (F (b, r, true)) x.2.2))
/-- The jet with numerals. -/
noncomputable def jforce (u : J Ball) : J Ball :=
  frcB u.v fun v => frcB u.x fun x => frcB u.y fun y => frcB u.xx fun xx => frcB u.xy fun xy =>
    frcB u.yy fun yy => ⟨v, x, y, xx, xy, yy⟩

section
variable (O : Ops Ball) (e : Env Ball)
/-- The factors with numerals. -/
noncomputable def bdot (h k m : Nat) : J Ball :=
  jforce (jadd O (jforce (jmul O (jforce (jmul O (jforce (jrad O e h)) (jforce (jrad O e k)))) (jforce (jcst O (ccos O e m)))))
    (jforce (jmul O (jforce (jz O e h)) (jforce (jz O e k)))))
noncomputable def bterm (h k m : Nat) : J Ball :=
  jforce (jinv O (jforce (jsqrt O (jforce (jsub O (jnat O 2) (jforce (jmul O (jnat O 2) (bdot O e h k m))))))))
noncomputable def bsum (t : Nat → J Ball) : Nat → J Ball :=
  Nat.rec (motive := fun _ => J Ball) (jnat O 0) (fun k ih => jforce (jadd O ih (t k)))
noncomputable def benergy : J Ball :=
  bsum O (fun i => bsum O (fun j => cond (Nat.blt i j)
    (frcN (ht i) fun h => frcN (ht j) fun k => frcN (dm i j) fun m => bterm O e h k m) (jnat O 0)) 27) 27
end

/-- `x < n / d`. -/
def ltQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.mul d (Nat.add x.1 x.2.1)) (Nat.add (Nat.mul d B) (Nat.shiftLeft n p))
/-- `n / d < x`. -/
def gtQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.add (Nat.add (Nat.mul d B) (Nat.shiftLeft n p)) (Nat.mul d x.2.1)) (Nat.mul d x.1)
/-- `|x| < n / d`. -/
def absQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  ltQ p B x n d && ltQ p B (fsub B (Nat.add B 0, 0, true) x) n d

/-- `cos (π / 5) = (1 + √5) / 4`, `cos (2 π / 5) = (√5 - 1) / 4`. -/
noncomputable def envB (O : Ops Ball) (a b : Ball) : Env Ball :=
  frcB (O.sqrt (O.nat 5)) fun s =>
    frcB (O.mul (O.inv (O.nat 4)) (O.add (O.nat 1) s)) fun c =>
      frcB (O.mul (O.inv (O.nat 4)) (O.sub s (O.nat 1))) fun d => ⟨a, b, c, d⟩

/-- A test for all pairs `i < j < n`. -/
noncomputable def pairsAll (n : Nat) (f : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih => ih && Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i j) j) n

end T27.Ref
