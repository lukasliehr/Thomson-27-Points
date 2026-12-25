import T27.HullCertBits
import T27.HullCertTab

/-! # Numbers with equal lanes, and the arithmetic of the compact test in lanes -/
namespace T27.HC9
open Finset
open T27.HC1 (bt bt_lt test_bt bt_bt)

/-- the number with the lanes `a 0, ..., a (n-1)` of `w` bits -/
def la (w : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => la w a n + a n * 2 ^ (w * n)
/-- `t` in front of the lanes `a` -/
def tl (t : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => t
  | i + 1 => a i

section lanes
variable {w : ℕ} {a b : ℕ → ℕ}
theorem la_sum (w : ℕ) (a : ℕ → ℕ) : ∀ n, la w a n = ∑ i ∈ range n, a i * 2 ^ (w * i)
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← la_sum w a n]; rfl
theorem la_congr {n : ℕ} (h : ∀ i < n, a i = b i) : la w a n = la w b n := by
  rw [la_sum, la_sum]; exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem la_add (w : ℕ) (a b : ℕ → ℕ) (n : ℕ) : la w a n + la w b n = la w (fun i => a i + b i) n := by
  simp only [la_sum, ← sum_add_distrib, add_mul]
theorem la_mul (w c : ℕ) (a : ℕ → ℕ) (n : ℕ) : c * la w a n = la w (fun i => c * a i) n := by
  simp only [la_sum, mul_sum, mul_assoc]
theorem la_sub {n : ℕ} (h : ∀ i < n, b i ≤ a i) : la w a n - la w b n = la w (fun i => a i - b i) n := by
  have : la w (fun i => a i - b i) n + la w b n = la w a n := by
    rw [la_add]; exact la_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega
theorem la_zero (w n : ℕ) : la w (fun _ => 0) n = 0 := by simp [la_sum]
theorem la_cons (w : ℕ) (a : ℕ → ℕ) (n : ℕ) : la w a (n + 1) = a 0 + 2 ^ w * la w (fun i => a (i + 1)) n := by
  rw [la_sum, sum_range_succ', la_sum, mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by rw [mul_add, pow_add, mul_one]; ring
theorem la_tl (w t : ℕ) (a : ℕ → ℕ) (n : ℕ) : la w (tl t a) (n + 1) = t + 2 ^ w * la w a n := la_cons w (tl t a) n
theorem la_lt : ∀ {n : ℕ}, (∀ i < n, a i < 2 ^ w) → la w a n < 2 ^ (w * n)
  | 0, _ => by simp [la]
  | n + 1, h => by
    have h1 := la_lt (n := n) fun i hi => h i (by omega)
    have h2 : a n + 1 ≤ 2 ^ w := h n (by omega)
    calc la w a (n + 1) < 2 ^ (w * n) + a n * 2 ^ (w * n) := Nat.add_lt_add_right h1 _
      _ = (a n + 1) * 2 ^ (w * n) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (w * (n + 1)) := by rw [mul_add, mul_one, pow_add, mul_comm]
theorem la_le {n : ℕ} (h : ∀ i < n, a i ≤ b i) : la w a n ≤ la w b n := by
  rw [la_sum, la_sum]; exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.mp hi))
theorem bt_high (r X w u : ℕ) {k : ℕ} (h : r < 2 ^ k) : bt (r + 2 ^ k * X) (k + w) u = bt X w u := by
  rw [bt, bt, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
theorem bt_low (r X : ℕ) {k : ℕ} (h : r < 2 ^ k) : bt (r + 2 ^ k * X) 0 k = r := by
  rw [bt, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem la_bt : ∀ {i n : ℕ} {a : ℕ → ℕ}, (∀ j < n, a j < 2 ^ w) → i < n → ∀ X, bt (la w a n + 2 ^ (w * n) * X) (w * i) w = a i
  | _, 0, _, _, h, _ => absurd h (by omega)
  | 0, n + 1, a, h, _, X => by
    rw [la_cons, mul_add, mul_one, Nat.add_comm (w * n), pow_add, mul_assoc, add_assoc, ← mul_add, mul_zero]
    exact bt_low _ _ (h 0 (by omega))
  | i + 1, n + 1, a, h, hi, X => by
    rw [la_cons, show w * (n + 1) = w + w * n by ring, pow_add, mul_assoc, add_assoc, ← mul_add, show w * (i + 1) = w + w * i by ring, bt_high _ _ _ _ (h 0 (by omega))]
    exact la_bt (a := fun j => a (j + 1)) (fun j hj => h (j + 1) (by omega)) (by omega) X
theorem la_bt' {i n : ℕ} (h : ∀ j < n, a j < 2 ^ w) (hi : i < n) : bt (la w a n) (w * i) w = a i := by
  have := la_bt h hi 0; rwa [mul_zero, add_zero] at this
theorem bt_mod (V s : ℕ) {u w : ℕ} (h : u ≤ w) : bt V s u = bt V s w % 2 ^ u := by
  rw [bt, bt, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]
/-- the first `u` bits of a lane -/
theorem la_part {i n u : ℕ} (h : ∀ j < n, a j < 2 ^ w) (hi : i < n) (hu : u ≤ w) : bt (la w a n) (w * i) u = a i % 2 ^ u := by
  rw [bt_mod _ _ hu, la_bt' h hi]
theorem la_split (w V : ℕ) : ∀ n, V = la w (fun i => bt V (w * i) w) n + 2 ^ (w * n) * (V / 2 ^ (w * n))
  | 0 => by simp [la]
  | n + 1 => by
    have h := la_split w V n
    have e : V / 2 ^ (w * n) = bt V (w * n) w + 2 ^ w * (V / 2 ^ (w * (n + 1))) := by
      rw [bt, mul_add, mul_one, pow_add, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ _).symm
    conv_lhs => rw [h, e]
    show _ = la w _ n + bt V (w * n) w * 2 ^ (w * n) + _
    rw [mul_add w n 1, mul_one, pow_add]; ring
theorem la_of {V n : ℕ} (h : V < 2 ^ (w * n)) : V = la w (fun i => bt V (w * i) w) n := by
  have := la_split w V n; rwa [Nat.div_eq_of_lt h, mul_zero, add_zero] at this
theorem la_ext {n : ℕ} (ha : ∀ i < n, a i < 2 ^ w) (hb : ∀ i < n, b i < 2 ^ w) (e : la w a n = la w b n) {i : ℕ} (hi : i < n) : a i = b i := by
  rw [← la_bt' ha hi, e, la_bt' hb hi]
theorem and_split {r s k : ℕ} (hr : r < 2 ^ k) (hs : s < 2 ^ k) (X Y : ℕ) : (r + 2 ^ k * X) &&& (s + 2 ^ k * Y) = (r &&& s) + 2 ^ k * (X &&& Y) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, add_comm r, add_comm s, add_comm (r &&& s), Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hs,
    Nat.testBit_two_pow_mul_add _ (lt_of_le_of_lt Nat.and_le_left hr)]
  split <;> rw [Nat.testBit_and]
/-- a mask in lanes takes the lanes one by one -/
theorem la_and : ∀ {n : ℕ} {a m : ℕ → ℕ} (X : ℕ), (∀ i < n, a i < 2 ^ w) → (∀ i < n, m i < 2 ^ w) →
    (la w a n + 2 ^ (w * n) * X) &&& la w m n = la w (fun i => a i &&& m i) n
  | 0, _, _, X, _, _ => by simp [la]
  | n + 1, a, m, X, ha, hm => by
    rw [la_cons, la_cons, la_cons, show w * (n + 1) = w + w * n by ring, pow_add, mul_assoc, add_assoc, ← mul_add,
      and_split (ha 0 (by omega)) (hm 0 (by omega)), la_and X (fun i hi => ha (i + 1) (by omega)) (fun i hi => hm (i + 1) (by omega))]
theorem la_and' {n : ℕ} {m : ℕ → ℕ} (ha : ∀ i < n, a i < 2 ^ w) (hm : ∀ i < n, m i < 2 ^ w) : la w a n &&& la w m n = la w (fun i => a i &&& m i) n := by
  have := la_and 0 ha hm; rwa [mul_zero, add_zero] at this
theorem and_la (V : ℕ) {n : ℕ} {m : ℕ → ℕ} (hm : ∀ i < n, m i < 2 ^ w) : V &&& la w m n = la w (fun i => bt V (w * i) w &&& m i) n := by
  conv_lhs => rw [la_split w V n]
  exact la_and _ (fun i _ => bt_lt _ _ _) hm
theorem la_div {k n : ℕ} (h : ∀ i < n, 2 ^ k ∣ a i) : la w a n / 2 ^ k = la w (fun i => a i / 2 ^ k) n := by
  rw [← la_congr fun i hi => Nat.mul_div_cancel' (h i hi), ← la_mul, Nat.mul_div_cancel_left _ (by positivity)]
theorem la_div' {k n : ℕ} (h : ∀ i < n, a i = 2 ^ k * b i) : la w a n / 2 ^ k = la w b n := by
  rw [la_congr h, ← la_mul, Nat.mul_div_cancel_left _ (by positivity)]
theorem and_hi {r k : ℕ} (hr : r < 2 ^ k) (X Y : ℕ) : (r + 2 ^ k * X) &&& (2 ^ k * Y) = 2 ^ k * (X &&& Y) := by
  have := and_split hr (by positivity : 0 < 2 ^ k) X Y
  rwa [zero_add, Nat.and_zero, zero_add] at this
/-- the sum of the lanes modulo `2^w - 1` -/
theorem la_mod (w : ℕ) (a : ℕ → ℕ) (n : ℕ) : la w a n % (2 ^ w - 1) = (∑ i ∈ range n, a i) % (2 ^ w - 1) := by
  have h : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr dvd_rfl).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := (h.pow n).mul_left (a n)
    rw [one_pow, mul_one, ← pow_mul] at t
    rw [sum_range_succ]
    exact Nat.ModEq.add ih t
theorem la_regroup (f : ℕ → ℕ) : ∀ n, la 8 f (3 * n) = la 24 (fun i => f (3 * i) + 2 ^ 8 * f (3 * i + 1) + 2 ^ 16 * f (3 * i + 2)) n
  | 0 => rfl
  | n + 1 => by
    show la 8 f (3 * n) + f (3 * n) * 2 ^ (8 * (3 * n)) + f (3 * n + 1) * 2 ^ (8 * (3 * n + 1)) + f (3 * n + 2) * 2 ^ (8 * (3 * n + 2)) = la 24 _ n + _ * 2 ^ (24 * n)
    rw [la_regroup f n, show 8 * (3 * n + 1) = 24 * n + 8 by ring, show 8 * (3 * n + 2) = 24 * n + 16 by ring, show 8 * (3 * n) = 24 * n by ring, pow_add, pow_add]
    ring
end lanes

/-! ### The tag -/
theorem tag_eq (D A : ℕ) : tag D A = D % 65521 + 2 ^ 24 * A := by
  show A <<< 24 + D % 65521 = _; rw [Nat.shiftLeft_eq]; ring
theorem tag_lt (D : ℕ) : D % 65521 < 65521 := Nat.mod_lt _ (by norm_num)
theorem tag_la (D : ℕ) (a : ℕ → ℕ) (n : ℕ) : tag D (la 24 a n) = la 24 (tl (D % 65521) a) (n + 1) := by rw [tag_eq, la_tl]
theorem tag_bt (D A i s u : ℕ) : bt (tag D A) (24 * (i + 1) + s) u = bt A (24 * i + s) u := by
  rw [tag_eq, show 24 * (i + 1) + s = 24 + (24 * i + s) by ring]
  exact bt_high _ _ _ _ ((tag_lt D).trans (by norm_num))
theorem tl_lt {t u n : ℕ} {a : ℕ → ℕ} (h0 : t < u) (h : ∀ i < n, a i < u) : ∀ i < n + 1, tl t a i < u
  | 0, _ => h0
  | i + 1, hi => h i (by omega)

/-! ### Places of the edges -/
theorem c256 : (4407931003567913820321857586555688634650323178420449881573851903469338486695183382060935579122906426758607548378425084156113230046381085313280946993926598439332185208710798770587009328007199106961167500361709200206291440402820267381500038236286572114369305462041862559198906085005679881020669492810891111082612546376486314895735982086010983274188881660948040908800 : ℕ) = la 24 (tl 0 fun _ => 256) 51 := by decide +kernel
theorem pos_lane : ∀ x < 512, x &&& ((x &&& 256) - (x &&& 256) / 2 ^ 8) = x - 256 := by decide +kernel
theorem and256 : ∀ x < 512, x &&& 256 = 0 ∨ x &&& 256 = 256 := by decide +kernel
theorem pos_la {b c : ℕ → ℕ} {t : ℕ} (hb : ∀ i < 50, b i < 256) (hc : ∀ i < 50, c i < 256) :
    pos (la 24 (tl t b) 51) (la 24 (tl t c) 51) = la 24 (tl 0 fun i => b i - c i) 51 := by
  have Z : la 24 (tl t b) 51 + 4407931003567913820321857586555688634650323178420449881573851903469338486695183382060935579122906426758607548378425084156113230046381085313280946993926598439332185208710798770587009328007199106961167500361709200206291440402820267381500038236286572114369305462041862559198906085005679881020669492810891111082612546376486314895735982086010983274188881660948040908800 - la 24 (tl t c) 51 = la 24 (tl 0 fun i => b i + 256 - c i) 51 := by
    rw [c256, la_add, la_sub]
    · refine la_congr fun i _ => ?_
      rcases i with _ | i
      · simp only [tl]; omega
      · simp only [tl]
    · intro i hi; rcases i with _ | i
      · simp only [tl]; omega
      · have := hc i (by omega); simp only [tl]; omega
  have sm : ∀ i < 51, tl 0 (fun i => b i + 256 - c i) i < 512 := tl_lt (n := 50) (by norm_num) fun i hi => by have := hb i hi; omega
  have sm' : ∀ i < 51, tl 0 (fun i => b i + 256 - c i) i < 2 ^ 24 := fun i hi => (sm i hi).trans (by norm_num)
  show (la 24 (tl t b) 51 + 4407931003567913820321857586555688634650323178420449881573851903469338486695183382060935579122906426758607548378425084156113230046381085313280946993926598439332185208710798770587009328007199106961167500361709200206291440402820267381500038236286572114369305462041862559198906085005679881020669492810891111082612546376486314895735982086010983274188881660948040908800 - la 24 (tl t c) 51) &&& (((la 24 (tl t b) 51 + 4407931003567913820321857586555688634650323178420449881573851903469338486695183382060935579122906426758607548378425084156113230046381085313280946993926598439332185208710798770587009328007199106961167500361709200206291440402820267381500038236286572114369305462041862559198906085005679881020669492810891111082612546376486314895735982086010983274188881660948040908800 - la 24 (tl t c) 51) &&& 4407931003567913820321857586555688634650323178420449881573851903469338486695183382060935579122906426758607548378425084156113230046381085313280946993926598439332185208710798770587009328007199106961167500361709200206291440402820267381500038236286572114369305462041862559198906085005679881020669492810891111082612546376486314895735982086010983274188881660948040908800) -
    ((la 24 (tl t b) 51 + 4407931003567913820321857586555688634650323178420449881573851903469338486695183382060935579122906426758607548378425084156113230046381085313280946993926598439332185208710798770587009328007199106961167500361709200206291440402820267381500038236286572114369305462041862559198906085005679881020669492810891111082612546376486314895735982086010983274188881660948040908800 - la 24 (tl t c) 51) &&& 4407931003567913820321857586555688634650323178420449881573851903469338486695183382060935579122906426758607548378425084156113230046381085313280946993926598439332185208710798770587009328007199106961167500361709200206291440402820267381500038236286572114369305462041862559198906085005679881020669492810891111082612546376486314895735982086010983274188881660948040908800) >>> 8) = _
  rw [Z, c256, la_and' sm' (tl_lt (n := 50) (by norm_num) fun i _ => by norm_num)]
  have M : la 24 (fun i => tl 0 (fun i => b i + 256 - c i) i &&& tl 0 (fun _ => 256) i) 51 = la 24 (fun i => tl 0 (fun i => b i + 256 - c i) i &&& 256) 51 :=
    la_congr fun i _ => by
      rcases i with _ | i
      · simp only [tl, Nat.zero_and]
      · simp only [tl]
  have le (x : ℕ) : x &&& 256 ≤ 256 := Nat.and_le_right
  rw [M, Nat.shiftRight_eq_div_pow, la_div, la_sub, la_and' sm']
  · refine la_congr fun i hi => (pos_lane _ (sm i hi)).trans ?_
    rcases i with _ | i
    · simp only [tl]
    · simp only [tl]; omega
  · intro i hi; have := le (tl 0 (fun i => b i + 256 - c i) i); omega
  · intro i _; exact Nat.div_le_self _ _
  · intro i hi; rcases and256 _ (sm i hi) with h | h <;> rw [h] <;> norm_num

/-- place of an edge from `8 b` and `8 c` -/
def ad (b c : ℕ) : ℕ := 128 * b + 4 * c - 124 * (b - c)
theorem addr_la {b c : ℕ → ℕ} {t : ℕ} (ht : t < 65521) (hb : ∀ i < 50, b i < 256) (hc : ∀ i < 50, c i < 256) :
    addr (la 24 (tl t b) 51) (la 24 (tl t c) 51) = la 24 (tl (132 * t) fun i => ad (b i) (c i)) 51 := by
  show 128 * la 24 (tl t b) 51 + 4 * la 24 (tl t c) 51 - 124 * pos (la 24 (tl t b) 51) (la 24 (tl t c) 51) = _
  rw [pos_la hb hc, la_mul, la_mul, la_mul, la_add, la_sub]
  · refine la_congr fun i _ => ?_
    rcases i with _ | i
    · simp only [tl]; omega
    · rfl
  · intro i _; rcases i with _ | i
    · simp [tl]
    · simp only [tl]; omega
/-- the place that the program reads -/
theorem addr_bt {b c : ℕ → ℕ} {t : ℕ} (ht : t < 65521) (hb : ∀ i < 50, b i ≤ 216) (hc : ∀ i < 50, c i ≤ 216) {i : ℕ} (hi : i < 50) :
    bt (addr (la 24 (tl t b) 51) (la 24 (tl t c) 51)) (24 * (i + 1)) 16 = ad (b i) (c i) := by
  have s (j : ℕ) (hj : j < 50) : ad (b j) (c j) < 65536 := by have := hb j hj; have := hc j hj; unfold ad; omega
  rw [addr_la ht (fun i hi => (hb i hi).trans_lt (by norm_num)) (fun i hi => (hc i hi).trans_lt (by norm_num)),
    la_part (tl_lt (n := 50) (by omega) fun j hj => (s j hj).trans (by norm_num)) (by omega) (by norm_num)]
  exact Nat.mod_eq_of_lt (s i hi)

/-! ### Labels of the corners -/
theorem c8 : (9343878941828840959738026415281229175683295293283164742149951444248777387792288997885595307795973927131534218951355482810662579225411749609298508966200223216189101484671208031846056521481821618184 : ℕ) = la 24 (fun _ => 8) 28 := by decide +kernel
/-- lanes of `steps` -/
def gg (r : ℕ → ℕ) (i : ℕ) : ℕ := (if i < 27 then r i else 0) + 8 - tl 0 r i
theorem steps_la {r : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) : steps (la 24 r 27) = la 24 (gg r) 28 := by
  show la 24 r 27 + 9343878941828840959738026415281229175683295293283164742149951444248777387792288997885595307795973927131534218951355482810662579225411749609298508966200223216189101484671208031846056521481821618184 - la 24 r 27 <<< 24 = _
  have e1 : la 24 r 27 = la 24 (fun i => if i < 27 then r i else 0) 28 := by
    show _ = la 24 (fun i => if i < 27 then r i else 0) 27 + _ * _
    simp only [lt_irrefl, if_false, zero_mul, add_zero]; exact la_congr fun i hi => by simp only [if_pos hi]
  have e2 : la 24 r 27 <<< 24 = la 24 (tl 0 r) 28 := by rw [Nat.shiftLeft_eq, la_tl]; ring
  rw [e2, e1, c8, la_add, la_sub]
  · rfl
  · intro i hi; rcases i with _ | i
    · simp [tl]
    · have := hr i (by omega); simp only [tl]; omega
theorem gg_le {r : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) (i : ℕ) : gg r i ≤ 16 := by
  unfold gg; split
  · have := hr i (by assumption); omega
  · omega
theorem gg_bt {r : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) (D : ℕ) {v : ℕ} (hv : v < 28) : bt (tag D (steps (la 24 r 27))) (24 * (v + 1)) 5 = gg r v := by
  have g := gg_le hr
  rw [steps_la hr, tag_la, la_part (tl_lt (n := 28) ((tag_lt D).trans (by norm_num)) fun i _ => (g i).trans_lt (by norm_num)) (by omega) (by norm_num)]
  exact Nat.mod_eq_of_lt ((g v).trans_lt (by norm_num))
theorem gg_sum {r : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) : ∀ y < 27, ∑ v ∈ range (y + 1), gg r v = r y + 8 * (y + 1)
  | 0, _ => by simp [gg, tl]
  | y + 1, h => by
    rw [sum_range_succ, gg_sum hr y (by omega), gg, if_pos h]
    have := hr y (by omega); simp only [tl]; omega
theorem gg_sum' {r : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) {y : ℕ} (h1 : 1 ≤ y) (h2 : y ≤ 27) : ∑ v ∈ range 27, gg r v * (if v < y then 128 else 0) = 128 * (r (y - 1) + 8 * y) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← gg_sum hr z (by omega), mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
  · have := mem_range.mp hv; exact mem_range.mpr (by omega)
  · have := mem_sdiff.mp hv
    rw [if_neg fun h => this.2 (mem_range.mpr h), mul_zero]
  · rw [if_pos (mem_range.mp hv)]; ring

theorem c127 : (8575478003768589523508066538818371397704511539890131843373023826207427716814516445739139357760697505911251398890427928035883473591896925294799742961202145501065713493726709183813154301404105885239691439926353642476003537368888440351593556346222830416711248390270227903124515610385894413181370894528083451249452205955986129754168213953237263268082415352594530175 : ℕ) = la 8 (fun _ => 127) 150 := by decide +kernel
theorem cO64 : (1245587779883817675054242341567584532328917529209116594539760496898409742129260528924948232820676818230413891835444552288146202685585586237666100189290043940875379316668248835039108378051947326716758509084387663144781814533015050415872312225274569677223636269400941237330826892930962728423022081788416102013330583424663531257982253787618355309445615386332934438681240641365606400 : ℕ) = 2 ^ 64 * la 8 (fun _ => 1) 150 := by decide +kernel
theorem cT64 : (159435235825128662406943019720650820138101443738766924101089343602996446992545347702393373801046632733492978154936902692882713943754955038421260824229125624432048552533535850885005872390649257819745089162801620882532072260225926453231655964835144918684625442483320478378345842295163229238146826468917261057706314678356932001021728484815149479609038769450615608151198802094797619200 : ℕ) = 2 ^ 64 * la 8 (fun _ => 128) 150 := by decide +kernel
theorem tagY_eq {y : ℕ → ℕ} (D : ℕ) : ∃ t < 2 ^ 64, tagY D (la 8 (fun j => 8 * y j) 150) = t + 2 ^ 64 * la 8 (fun j => y j + 127) 150 := by
  refine ⟨D % 18446744073709551557, (Nat.mod_lt _ (by norm_num)).trans (by norm_num), ?_⟩
  show (la 8 (fun j => 8 * y j) 150 >>> 3 + 8575478003768589523508066538818371397704511539890131843373023826207427716814516445739139357760697505911251398890427928035883473591896925294799742961202145501065713493726709183813154301404105885239691439926353642476003537368888440351593556346222830416711248390270227903124515610385894413181370894528083451249452205955986129754168213953237263268082415352594530175) <<< 64 + D % 18446744073709551557 = _
  rw [← la_mul 8 8 y, c127, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show 8 * la 8 y 150 / 2 ^ 3 = la 8 y 150 by omega, la_add]; ring
theorem byte_lane : ∀ y < 28, ∀ v < 27, (y + 127 - v) &&& 128 = if v < y then 128 else 0 := by decide +kernel
set_option maxRecDepth 4000 in
theorem climb_la {y : ℕ → ℕ} (hy : ∀ j < 150, y j ≤ 27) {G t : ℕ} (ht : t < 2 ^ 64) {g : ℕ → ℕ} (hg : ∀ v < 27, bt G (24 * (v + 1)) 5 = g v) :
    ∀ n ≤ 27, climb G (t + 2 ^ 64 * la 8 (fun j => y j + 127) 150) n = 2 ^ 64 * la 8 (fun j => ∑ v ∈ range n, g v * (if v < y j then 128 else 0)) 150
  | 0, _ => by simp only [range_zero, sum_empty, la_zero]; rfl
  | n + 1, hn => by
    show climb G _ n + Nat.land (Nat.shiftRight G (24 * (n + 1))) 31 * ((t + 2 ^ 64 * la 8 (fun j => y j + 127) 150 - n * 1245587779883817675054242341567584532328917529209116594539760496898409742129260528924948232820676818230413891835444552288146202685585586237666100189290043940875379316668248835039108378051947326716758509084387663144781814533015050415872312225274569677223636269400941237330826892930962728423022081788416102013330583424663531257982253787618355309445615386332934438681240641365606400) &&& 159435235825128662406943019720650820138101443738766924101089343602996446992545347702393373801046632733492978154936902692882713943754955038421260824229125624432048552533535850885005872390649257819745089162801620882532072260225926453231655964835144918684625442483320478378345842295163229238146826468917261057706314678356932001021728484815149479609038769450615608151198802094797619200) = _
    rw [climb_la hy ht hg n (by omega), HC1.fld_eq G _ 5 (by norm_num : 31 = 2 ^ 5 - 1), hg n (by omega), cO64, cT64]
    have e : t + 2 ^ 64 * la 8 (fun j => y j + 127) 150 - n * (2 ^ 64 * la 8 (fun _ => 1) 150) = t + 2 ^ 64 * la 8 (fun j => y j + 127 - n) 150 := by
      have a : la 8 (fun j => y j + 127) 150 = la 8 (fun j => y j + 127 - n) 150 + n * la 8 (fun _ => 1) 150 := by
        rw [la_mul, la_add]; exact la_congr fun j _ => by omega
      rw [a, mul_add, ← add_assoc, show n * (2 ^ 64 * la 8 (fun _ => 1) 150) = 2 ^ 64 * (n * la 8 (fun _ => 1) 150) by ring, Nat.add_sub_cancel]
    have f : (t + 2 ^ 64 * la 8 (fun j => y j + 127 - n) 150) &&& (2 ^ 64 * la 8 (fun _ => 128) 150) = 2 ^ 64 * la 8 (fun j => if n < y j then 128 else 0) 150 := by
      rw [and_hi ht, la_and' (fun j hj => by have := hy j hj; show _ < 256; omega) (fun _ _ => by norm_num)]
      congr 1; exact la_congr fun j hj => byte_lane _ (by have := hy j hj; omega) _ (by omega)
    rw [e, f, show g n * (2 ^ 64 * la 8 (fun j => if n < y j then 128 else 0) 150) = 2 ^ 64 * (g n * la 8 (fun j => if n < y j then 128 else 0) 150) by ring,
      ← mul_add, la_mul 8 (g n), la_add]
    congr 1; exact la_congr fun j _ => by rw [sum_range_succ]
set_option maxRecDepth 4000 in
theorem corners_la {r y : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) (hy : ∀ j < 150, 1 ≤ y j ∧ y j ≤ 27) (D : ℕ) :
    corners (la 8 (fun j => 8 * y j) 150) (tag D (steps (la 24 r 27))) (tagY D (la 8 (fun j => 8 * y j) 150)) = la 8 (fun j => r (y j - 1)) 150 := by
  obtain ⟨t, ht, e⟩ := tagY_eq (y := y) D
  show climb _ _ 27 >>> 71 - _ = _
  rw [e, climb_la (fun j hj => (hy j hj).2) ht (fun v hv => gg_bt hr D (by omega)) 27 le_rfl,
    la_congr fun j hj => gg_sum' hr (hy j hj).1 (hy j hj).2, ← la_mul, Nat.shiftRight_eq_div_pow,
    show ∀ x, 2 ^ 64 * (128 * x) / 2 ^ 71 = x from fun x => by omega, la_sub fun j _ => by omega]
  exact la_congr fun j _ => by omega

/-! ### Keys -/
theorem cM3 : (3078904238227694635504291569736568700510768577284493866544579088317233943400334135206138421168718319450463784191588697132733578360440036267936891173426945534999611700450162475873024199162981780451606610111223440761415828300747275851783369367211059747056084774929468444920312206963319248301444686584331405639610634914007723491454484466936660423541126070275 : ℕ) = la 24 (fun _ => 3) 50 := by decide +kernel
theorem cM12 : (12315616952910778542017166278946274802043074309137975466178316353268935773601336540824553684674873277801855136766354788530934313441760145071747564693707782139998446801800649903492096796651927121806426440444893763045663313202989103407133477468844238988224339099717873779681248827853276993205778746337325622558442539656030893965817937867746641694164504281100 : ℕ) = la 24 (fun _ => 12) 50 := by decide +kernel
theorem cM48 : (49262467811643114168068665115785099208172297236551901864713265413075743094405346163298214738699493111207420547065419154123737253767040580286990258774831128559993787207202599613968387186607708487225705761779575052182653252811956413628533909875376955952897356398871495118724995311413107972823114985349302490233770158624123575863271751470986566776658017124400 : ℕ) = la 24 (fun _ => 48) 50 := by decide +kernel
/-- the colour behind the side opposite to the corner `x` -/
def oo (D x : ℕ) : ℕ := bt D (24 * (x / 3) + 2 * (x % 3)) 2
theorem oo_lt (D x : ℕ) : oo D x < 4 := bt_lt _ _ 2
theorem and_field (x s w : ℕ) : x &&& (2 ^ s * (2 ^ w - 1)) = 2 ^ s * bt x s w := by
  have h : x % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have := and_split h (by positivity : 0 < 2 ^ s) (x / 2 ^ s) (2 ^ w - 1)
  rw [Nat.mod_add_div, zero_add, Nat.and_zero, zero_add, Nat.and_two_pow_sub_one_eq_mod] at this
  exact this
theorem mask_o (D i : ℕ) : bt D (24 * i) 24 &&& 3 = oo D (3 * i) ∧ bt D (24 * i) 24 &&& 12 = 4 * oo D (3 * i + 1) ∧ bt D (24 * i) 24 &&& 48 = 16 * oo D (3 * i + 2) := by
  have h (s : ℕ) (hs : s + 2 ≤ 24) := and_field (bt D (24 * i) 24) s 2
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by norm_num); rw [bt_bt _ _ _ _ _ (by norm_num)] at this
    rw [oo, show 3 * i / 3 = i by omega, show 3 * i % 3 = 0 by omega]; simpa using this
  · have := h 2 (by norm_num); rw [bt_bt _ _ _ _ _ (by norm_num)] at this
    rw [oo, show (3 * i + 1) / 3 = i by omega, show (3 * i + 1) % 3 = 1 by omega]; simpa using this
  · have := h 4 (by norm_num); rw [bt_bt _ _ _ _ _ (by norm_num)] at this
    rw [oo, show (3 * i + 2) / 3 = i by omega, show (3 * i + 2) % 3 = 2 by omega]; simpa using this
theorem keys_la (R : ℕ → ℕ) (D : ℕ) : keys (la 8 R 150) D = la 24 (fun i => (R (3 * i) + 16 * oo D (3 * i)) + 2 ^ 8 * (R (3 * i + 1) + 16 * oo D (3 * i + 1)) +
    2 ^ 16 * (R (3 * i + 2) + 16 * oo D (3 * i + 2))) 50 := by
  show la 8 R 150 + (16 * (D &&& 3078904238227694635504291569736568700510768577284493866544579088317233943400334135206138421168718319450463784191588697132733578360440036267936891173426945534999611700450162475873024199162981780451606610111223440761415828300747275851783369367211059747056084774929468444920312206963319248301444686584331405639610634914007723491454484466936660423541126070275) + (1024 * (D &&& 12315616952910778542017166278946274802043074309137975466178316353268935773601336540824553684674873277801855136766354788530934313441760145071747564693707782139998446801800649903492096796651927121806426440444893763045663313202989103407133477468844238988224339099717873779681248827853276993205778746337325622558442539656030893965817937867746641694164504281100) + 65536 * (D &&& 49262467811643114168068665115785099208172297236551901864713265413075743094405346163298214738699493111207420547065419154123737253767040580286990258774831128559993787207202599613968387186607708487225705761779575052182653252811956413628533909875376955952897356398871495118724995311413107972823114985349302490233770158624123575863271751470986566776658017124400))) = _
  rw [cM3, cM12, cM48, and_la D fun _ _ => by norm_num, and_la D fun _ _ => by norm_num, and_la D fun _ _ => by norm_num,
    show 150 = 3 * 50 from rfl, la_regroup, la_mul, la_mul, la_mul, la_add, la_add, la_add]
  refine la_congr fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := mask_o D i
  rw [h1, h2, h3]; ring

/-! ### Weights -/
theorem c15 : (17519773015929076799508799528652304704406178674905933891531158957966457602110541871035491202117451113371626660533791530269992336047647030517434704311625418530354565283758515059711355977778415534080 : ℕ) = la 24 (tl 0 fun _ => 15) 28 := by decide +kernel
theorem c1 : (1167984867728605119967253301910153646960411911660395592768743930531097173474036124735699413474496740891441777368919435351332822403176468701162313620775027902023637685583901003980757065185227702272 : ℕ) = la 24 (tl 0 fun _ => 1) 28 := by decide +kernel
theorem c16 : (18687757883657681919476052830562458351366590586566329484299902888497554775584577995771190615591947854263068437902710965621325158450823499218597017932400446432378202969342416063692113042963643236352 : ℕ) = la 24 (tl 0 fun _ => 16) 28 := by decide +kernel
theorem weigh_lane : ∀ r < 9, ∀ k < 8, (r + 15 - k) &&& 16 = 16 * if k < r then 1 else 0 := by decide +kernel
/-- weight of the label `r` minus the weight of the label 0 -/
def ww (dl r : ℕ) : ℕ := ∑ k ∈ range 8, bt dl (32 * k) 32 * if k < r then 1 else 0
theorem weigh_la {r : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) {t : ℕ} (ht : t < 65521) (dl : ℕ) :
    ∀ n ≤ 8, weigh dl (la 24 (tl t r) 28) n = la 24 (tl 0 fun i => ∑ k ∈ range n, bt dl (32 * k) 32 * if k < r i then 1 else 0) 28
  | 0, _ => (la_zero 24 28).symm.trans (la_congr fun i _ => by
      rcases i with _ | i
      · rfl
      · rfl)
  | n + 1, hn => by
    show weigh dl _ n + Nat.land (Nat.shiftRight dl (32 * n)) 4294967295 * (((la 24 (tl t r) 28 + 17519773015929076799508799528652304704406178674905933891531158957966457602110541871035491202117451113371626660533791530269992336047647030517434704311625418530354565283758515059711355977778415534080 - n * 1167984867728605119967253301910153646960411911660395592768743930531097173474036124735699413474496740891441777368919435351332822403176468701162313620775027902023637685583901003980757065185227702272) &&& 18687757883657681919476052830562458351366590586566329484299902888497554775584577995771190615591947854263068437902710965621325158450823499218597017932400446432378202969342416063692113042963643236352) >>> 4) = _
    have s1 : ∀ i < 28, tl t r i + tl 0 (fun _ => 15) i - n * tl 0 (fun _ => 1) i < 2 ^ 24 := fun i hi => by
      rcases i with _ | i
      · simp only [tl]; omega
      · have := hr i (by omega); simp only [tl]; omega
    have s2 : ∀ i < 28, (tl t r i + tl 0 (fun _ => 15) i - n * tl 0 (fun _ => 1) i) &&& tl 0 (fun _ => 16) i = 2 ^ 4 * tl 0 (fun i => if n < r i then 1 else 0) i := fun i hi => by
      rcases i with _ | i
      · simp only [tl, Nat.and_zero, mul_zero]
      · simp only [tl, mul_one]; exact weigh_lane _ (by have := hr i (by omega); omega) _ (by omega)
    have s3 : ∀ i < 28, n * tl 0 (fun _ => 1) i ≤ tl t r i + tl 0 (fun _ => 15) i := fun i _ => by
      rcases i with _ | i
      · simp only [tl]; omega
      · simp only [tl]; omega
    rw [weigh_la hr ht dl n (by omega), HC1.fld_eq dl _ 32 (by norm_num : 4294967295 = 2 ^ 32 - 1), c15, c1, c16, la_mul, la_add, la_sub s3,
      la_and' s1 (tl_lt (n := 27) (by norm_num) fun _ _ => by norm_num), Nat.shiftRight_eq_div_pow, la_div' s2, la_mul, la_add]
    exact la_congr fun i _ => by
      rcases i with _ | i
      · rfl
      · simp only [tl]; rw [sum_range_succ]
theorem weigh_eq {r : ℕ → ℕ} (hr : ∀ i < 27, r i ≤ 8) {t : ℕ} (ht : t < 65521) {dl : ℕ} (hd : ∀ r ≤ 8, ww dl r < 621378) :
    weigh dl (la 24 (tl t r) 28) 8 % 16777215 = ∑ i ∈ range 27, ww dl (r i) := by
  rw [weigh_la hr ht dl 8 le_rfl, show 16777215 = 2 ^ 24 - 1 by norm_num, la_mod, sum_range_succ']
  simp only [tl, add_zero]
  apply Nat.mod_eq_of_lt
  calc ∑ i ∈ range 27, ww dl (r i) ≤ ∑ i ∈ range 27, 621377 := sum_le_sum fun i hi => Nat.le_of_lt_succ (hd _ (hr i (mem_range.mp hi)))
    _ < _ := by simp
end T27.HC9
