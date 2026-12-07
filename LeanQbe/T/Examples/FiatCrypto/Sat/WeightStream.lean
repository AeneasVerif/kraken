module

/-!
# Verified Parametric `WeightStream` Arithmetic (`FiatCrypto.Sat.WeightStream`)

Faithful port of Andres Erbsen's `WeightStream.v` (`erbsen_543bbc4a.patch:356-1076`) to Lean 4
over `List Nat` limbs and positive limb-bound streams `bound : Nat → Nat` (`<= std3`, no Mathlib):
1. Positional `weight`, `eval`, `encode`, `isBounded`, `Limbs64`, carry-propagating `add'`/`add`/
   `add_`, dual-carry `productScan'`/`productScan`/`productScan_`, schoolbook `addMulSmall`/
   `addMulLimb_`/`addMul`/`mul`, `diagonal`, branchless `select'`/`select`/`cswap'`, and
   limb-exact borrow-propagating `subBorrow`/`condSub`.
2. Closes **BOTH** Coq `Admitted`s in `<= std3`:
   - `WS.add_mul_small_correct` (`WeightStream.v:871`)
   - `WS.length_mul` (`WeightStream.v:922`, with the true `xs ≠ []` precondition plus
     `WS.length_mul_coq_typo_counterexample` refuting Coq's `ys ≠ []` typo at `xs = []`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Sat

namespace WS

@[expose] public section

/-- Infinite stream of values indexed by `Nat`. -/
abbrev Stream (α : Type) := Nat → α

/-- Stream head (`s 0`). -/
def hd {α : Type} (s : Stream α) : α := s 0

/-- Stream tail (`fun i => s (i + 1)`). -/
def tl {α : Type} (s : Stream α) : Stream α := fun i => s (i + 1)

/-- Drop `n` elements from stream `s` (`fun i => s (n + i)`). -/
def skipn {α : Type} (n : Nat) (s : Stream α) : Stream α := fun i => s (n + i)

/-- Finite `n`-element prefix `[s 0, ..., s (n - 1)]`. -/
def firstn {α : Type} (n : Nat) (s : Stream α) : List α := (List.range n).map s

/-- Every limb bound in stream `b` is strictly positive (`∀ i, 0 < b i`). -/
def PosBound (b : Stream Nat) : Prop := ∀ i, 0 < b i

/-- Uniform 64-bit word bound stream (`fun _ => 2^64`). -/
def bound64 : Stream Nat := fun _ => 2 ^ 64

/-- Positional weight of limb `i`: `∏_{k < i} b k`. -/
def weight (b : Stream Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => b 0 * weight (tl b) i

/-- Little-endian positional evaluation of `Nat` limbs `xs` under stream `b`. -/
def eval (b : Stream Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + b 0 * eval (tl b) xs

/-- Little-endian positional encoding of `x` into `n` limbs under stream `b`. -/
def encode (b : Stream Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % b 0) :: encode (tl b) n (x / b 0)

/-- Computable check that every limb `xs[i]` satisfies `xs[i] < b i`. -/
def isBounded (b : Stream Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < b 0) && isBounded (tl b) xs

/-- Propositional limb-bound predicate (`xs[i] < b i` for all `i`). -/
def Bounded (b : Stream Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < b 0 ∧ Bounded (tl b) xs

/-- Exact `n`-limb 64-bit word predicate (`xs.length = n` and every limb `< 2^64`). -/
def Limbs64 (n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < 2 ^ 64

/-- Carry-propagating addition when iterating over `xs` (`ys.length ≤ xs.length`). -/
def add' (b : Stream Nat) (c0 : Nat) : List Nat → List Nat → List Nat × Nat
  | [], _ => ([], c0)
  | x :: xs, ys =>
    let s := c0 + x + ys.headD 0
    let z := s % b 0
    let c := s / b 0
    let (zs, C) := add' (tl b) c xs ys.tail
    (z :: zs, C)

/-- Symmetric carry-propagating addition of arbitrary-length limb lists. -/
def add (b : Stream Nat) (c : Nat) (xs ys : List Nat) : List Nat × Nat :=
  if ys.length ≤ xs.length then add' b c xs ys else add' b c ys xs

/-- Carry-propagating addition appending its final carry limb. -/
def add_ (b : Stream Nat) (c : Nat) (xs ys : List Nat) : List Nat :=
  let (lo, hi) := add b c xs ys
  lo ++ [hi]

/-- Dual-carry product scan (`product_scan'` in `WeightStream.v:727`). -/
def productScan' (b : Stream Nat) (acc : List Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → List Nat × (Nat × Nat × Nat)
  | [], h, c, o => ([], (h, c, o))
  | (x, y) :: pps, h, c, o =>
    let B := b 0
    let p := (x * y) % B
    let h' := (x * y) / B
    let s1 := c + acc.headD 0 + h
    let z1 := s1 % B
    let c' := s1 / B
    let s2 := o + z1 + p
    let z := s2 % B
    let o' := s2 / B
    let (zs, C) := productScan' (tl b) acc.tail pps h' c' o'
    (z :: zs, C)

/-- Product scan collapsing `(h', c', o')` into a single carry word (`product_scan`). -/
def productScan (b : Stream Nat) (acc : List Nat) (pps : List (Nat × Nat))
    (h c o : Nat) : List Nat × Nat :=
  let (lo, (h', c', o')) := productScan' b acc pps h c o
  (lo, h' + c' + o')

/-- Product scan folding its carry word into any remaining upper limbs of `acc`. -/
def productScan_ (b : Stream Nat) (acc : List Nat) (pps : List (Nat × Nat))
    (h c o : Nat) : List Nat :=
  let (lo, hi) := productScan b acc pps h c o
  lo ++ if pps.length < acc.length
        then add_ (skipn lo.length b) 0 (acc.drop pps.length) [hi]
        else [hi]

/-- Single-limb multiply-accumulate returning `(encode n z, z / weight n)` (`add_mul_small`). -/
def addMulSmall (b : Stream Nat) (acc : List Nat) (x : Nat) (ys : List Nat) :
    List Nat × Nat :=
  let (lo, (h, c, o)) := productScan' b acc (ys.map (x, ·)) 0 0 0
  let hi := h + c + o
  if acc.length ≤ ys.length then (lo, hi)
  else
    let (mid, hi') := add (skipn ys.length b) 0 (acc.drop ys.length) [hi]
    (lo ++ mid, hi')

/-- Single-limb multiply-accumulate appending the carry word (`add_mul_limb_`). -/
def addMulLimb_ (b : Stream Nat) (acc : List Nat) (x : Nat) (ys : List Nat) : List Nat :=
  productScan_ b acc (ys.map (x, ·)) 0 0 0

/-- Multi-limb schoolbook multiply-accumulate (`add_mul`). -/
def addMul (b : Stream Nat) (acc : List Nat) : List Nat → List Nat → List Nat
  | [], _ => acc
  | x :: xs, ys =>
    let acc1 := addMulLimb_ b acc x ys
    acc1.headD 0 :: addMul (tl b) acc1.tail xs ys

/-- Multi-limb schoolbook multiplication (`mul`). -/
def mul (b : Stream Nat) (xs ys : List Nat) : List Nat :=
  addMul b [] xs ys

/-- Diagonal product expansion (`diagonal` in `WeightStream.v:924`). -/
def diagonal (B : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (x, y) :: pps => ((x * y) % B) :: ((x * y) / B) :: diagonal B pps

/-- Interleaved fused `acc + diagonal [(x, x) | x <- xs]` returning `(sum_limbs, carry)`. -/
def addDiagonal (B : Nat) : List Nat → List Nat → Nat → List Nat × Nat
  | _, [], cin => ([], cin)
  | acc, x :: xs, cin =>
    let a0 := acc.headD 0
    let a1 := acc.tail.headD 0
    let lo := (x * x) % B
    let hi := (x * x) / B
    let s0 := cin + a0 + lo
    let z0 := s0 % B
    let c0 := s0 / B
    let s1 := c0 + a1 + hi
    let z1 := s1 % B
    let c1 := s1 / B
    let (rest, co) := addDiagonal B acc.tail.tail xs c1
    (z0 :: z1 :: rest, co)

/-- Elementwise branchless select (`if cond then ts else es`). -/
def select' (cond : Bool) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | t :: ts, e :: es => (if cond then t else e) :: select' cond ts es

/-- Length-padded branchless select (`if cond then t else e` up to `max t.length e.length`). -/
def select (cond : Bool) (t e : List Nat) : List Nat :=
  select' cond
    (t ++ List.replicate (e.length - t.length) 0)
    (e ++ List.replicate (t.length - e.length) 0)

/-- Elementwise conditional swap (`if cond then (b, a) else (a, b)`). -/
def cswap' (cond : Bool) (a b : List Nat) : List Nat × List Nat :=
  (select' cond b a, select' cond a b)

/-- Limb-exact borrow-propagating subtraction mirroring hardware `subb`. -/
def subBorrow (b : Stream Nat) (bin : Bool) : List Nat → List Nat → List Nat × Bool
  | [], _ => ([], bin)
  | x :: xs, ys =>
    let B := b 0
    let rhs := ys.headD 0 + bin.toNat
    let bo := decide (x < rhs)
    let d := (x + bo.toNat * B) - rhs
    let (ds, bout) := subBorrow (tl b) bo xs ys.tail
    (d :: ds, bout)

/-- Conditional subtraction (`if eval a < eval ys then a else a - ys`, padded to `max` length). -/
def condSub (b : Stream Nat) (a ys : List Nat) : List Nat :=
  let n := max a.length ys.length
  let aPad := a ++ List.replicate (n - a.length) 0
  let (ds, borrow) := subBorrow b false aPad ys
  select' borrow aPad ds

end

/-! ## Pure Mathematical Theorems (`<= std3`) -/

public section

theorem bound64_pos : PosBound bound64 :=
  fun _ => Nat.pow_pos (by decide)

@[simp] theorem tl_bound64 : tl bound64 = bound64 := rfl

@[simp] theorem skipn_bound64 (n : Nat) : skipn n bound64 = bound64 := rfl

@[simp] theorem skipn_zero {α : Type} (s : Stream α) : skipn 0 s = s := by
  funext i; simp [skipn]

theorem skipn_succ {α : Type} (n : Nat) (s : Stream α) : skipn (n + 1) s = skipn n (tl s) := by
  funext i; simp only [skipn, tl]; congr 1; omega

theorem PosBound.tl {b : Stream Nat} (hb : PosBound b) : PosBound (tl b) :=
  fun i => hb (i + 1)

theorem PosBound.skipn {b : Stream Nat} (hb : PosBound b) (n : Nat) : PosBound (skipn n b) :=
  fun i => hb (n + i)

theorem weight_pos {b : Stream Nat} (hb : PosBound b) : ∀ n, 0 < weight b n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (hb 0) (weight_pos hb.tl n)

theorem weight_add (b : Stream Nat) :
    ∀ i j, weight b (i + j) = weight b i * weight (skipn i b) j
  | 0, j => by simp [weight]
  | i + 1, j => by
    rw [Nat.succ_add, weight, weight, Nat.mul_assoc]
    congr 1
    rw [skipn_succ]
    exact weight_add (tl b) i j

theorem weight_const (B : Nat) : ∀ n, weight (fun _ => B) n = B ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [weight]
    have htl : tl (fun _ => B) = (fun _ => B) := rfl
    rw [htl, weight_const B n, Nat.pow_succ, Nat.mul_comm]

theorem weight_bound64 (n : Nat) : weight bound64 n = 2 ^ (64 * n) := by
  rw [show bound64 = (fun _ => 2 ^ 64) from rfl, weight_const, ← Nat.pow_mul]

theorem eval_ext {b₁ b₂ : Stream Nat} (h : ∀ i, b₁ i = b₂ i) :
    ∀ xs, eval b₁ xs = eval b₂ xs
  | [] => rfl
  | x :: xs => by
    simp only [eval, h 0]
    congr 2
    exact eval_ext (fun i => h (i + 1)) xs

theorem eval_hd_tl (b : Stream Nat) (xs : List Nat) :
    eval b (xs.headD 0 :: xs.tail) = eval b xs := by
  cases xs <;> simp [eval]

theorem eval_app (b : Stream Nat) :
    ∀ xs ys, eval b (xs ++ ys) =
      eval b xs + weight b xs.length * eval (skipn xs.length b) ys
  | [], ys => by simp [eval, weight]
  | x :: xs, ys => by
    simp only [List.cons_append, eval, List.length_cons, weight]
    rw [eval_app (tl b) xs ys, skipn_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

theorem eval_replicate_zero (b : Stream Nat) :
    ∀ n, eval b (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, eval, eval_replicate_zero (tl b) n]

theorem eval_app_replicate_zero (b : Stream Nat) (xs : List Nat) (n : Nat) :
    eval b (xs ++ List.replicate n 0) = eval b xs := by
  rw [eval_app, eval_replicate_zero, Nat.mul_zero, Nat.add_zero]

theorem eval_firstn (b : Stream Nat) (n : Nat) (xs : List Nat) :
    eval b (xs.take n) % weight b n = eval b xs % weight b n := by
  by_cases hle : n ≤ xs.length
  · have happ := eval_app b (xs.take n) (xs.drop n)
    rw [List.take_append_drop, List.length_take_of_le hle] at happ
    rw [happ, Nat.add_mul_mod_self_left]
  · rw [List.take_of_length_le (by omega)]

theorem length_encode (b : Stream Nat) :
    ∀ n x, (encode b n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [encode, length_encode (tl b) n]

theorem eval_encode {b : Stream Nat} (hb : PosBound b) :
    ∀ n x, eval b (encode b n x) = x % weight b n
  | 0, _ => by simp [encode, eval, weight] ; omega
  | n + 1, x => by
    simp only [encode, eval, weight]
    rw [eval_encode hb.tl n]
    have hB : 0 < b 0 := hb 0
    have hW : 0 < weight (tl b) n := weight_pos hb.tl n
    have hdiv1 := Nat.mod_add_div x (b 0)
    have hdiv2 := Nat.mod_add_div (x / b 0) (weight (tl b) n)
    have hmod1 : x % b 0 < b 0 := Nat.mod_lt x hB
    have hmod2 : (x / b 0) % weight (tl b) n < weight (tl b) n := Nat.mod_lt _ hW
    have hsum_eq :
        x = (x % b 0 + b 0 * ((x / b 0) % weight (tl b) n)) +
            (b 0 * weight (tl b) n) * ((x / b 0) / weight (tl b) n) := by
      grind
    have hhi : x % b 0 + b 0 * ((x / b 0) % weight (tl b) n) < b 0 * weight (tl b) n := by
      have h1 : b 0 * (((x / b 0) % weight (tl b) n) + 1) ≤ b 0 * weight (tl b) n :=
        Nat.mul_le_mul_left (b 0) (Nat.succ_le_of_lt hmod2)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    conv => rhs; rw [hsum_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi]

theorem encode_add (b : Stream Nat) :
    ∀ n m x, encode b (n + m) x =
      encode b n x ++ encode (skipn n b) m (x / weight b n)
  | 0, m, x => by simp [encode, weight]
  | n + 1, m, x => by
    rw [Nat.succ_add, encode, encode, List.cons_append]
    congr 1
    rw [encode_add (tl b) n m (x / b 0), skipn_succ, weight, Nat.div_div_eq_div_mul]

theorem firstn_encode (b : Stream Nat) {i n : Nat} (x : Nat) (h : i ≤ n) :
    (encode b n x).take i = encode b i x := by
  have hn : n = i + (n - i) := by omega
  rw [hn, encode_add b i (n - i) x,
    List.take_append_of_le_length (by rw [length_encode]; exact Nat.le_refl _),
    List.take_of_length_le (by rw [length_encode]; exact Nat.le_refl _)]

theorem eval_firstn_encode {b : Stream Nat} (hb : PosBound b) {i n : Nat} (x : Nat) (h : i ≤ n) :
    eval b ((encode b n x).take i) = x % weight b i := by
  rw [firstn_encode b x h, eval_encode hb]

theorem encode_mod_eq {b : Stream Nat} (hb : PosBound b) :
    ∀ n x y, x % weight b n = y % weight b n → encode b n x = encode b n y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    simp only [encode]
    have hB : 0 < b 0 := hb 0
    have hmodB : x % b 0 = y % b 0 := by
      have hdvd : b 0 ∣ weight b (n + 1) := ⟨weight (tl b) n, rfl⟩
      rw [← Nat.mod_mod_of_dvd x hdvd, ← Nat.mod_mod_of_dvd y hdvd, h]
    have hdivW : (x / b 0) % weight (tl b) n = (y / b 0) % weight (tl b) n := by
      have hx := eval_encode hb (n + 1) x
      have hy := eval_encode hb (n + 1) y
      simp only [encode, eval, eval_encode hb.tl] at hx hy
      rw [h, ← hy, hmodB] at hx
      have hmul : b 0 * ((x / b 0) % weight (tl b) n) =
          b 0 * ((y / b 0) % weight (tl b) n) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB hmul
    rw [hmodB, encode_mod_eq hb.tl n _ _ hdivW]

theorem isBounded_iff_bounded :
    ∀ (b : Stream Nat) (xs : List Nat), isBounded b xs = true ↔ Bounded b xs
  | _, [] => by simp [isBounded, Bounded]
  | b, x :: xs => by
    simp only [isBounded, Bounded, Bool.and_eq_true, decide_eq_true_eq,
      isBounded_iff_bounded (tl b) xs]

theorem bounded_encode {b : Stream Nat} (hb : PosBound b) :
    ∀ n x, Bounded b (encode b n x)
  | 0, _ => trivial
  | n + 1, x => ⟨Nat.mod_lt x (hb 0), bounded_encode hb.tl n (x / b 0)⟩

theorem bounded_eval_lt :
    ∀ {b : Stream Nat} {xs : List Nat}, PosBound b → Bounded b xs → eval b xs < weight b xs.length
  | b, [], hb, _ => by simp [eval, weight]
  | b, x :: xs, hb, ⟨hx0, hxs⟩ => by
    simp only [eval, List.length_cons, weight]
    have hih := bounded_eval_lt hb.tl hxs
    have h1 : b 0 * (eval (tl b) xs + 1) ≤ b 0 * weight (tl b) xs.length :=
      Nat.mul_le_mul_left (b 0) (Nat.succ_le_of_lt hih)
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

theorem bounded_append :
    ∀ (b : Stream Nat) (xs ys : List Nat),
      Bounded b (xs ++ ys) ↔ Bounded b xs ∧ Bounded (skipn xs.length b) ys
  | b, [], ys => by simp [Bounded]
  | b, x :: xs, ys => by
    simp only [List.cons_append, Bounded, List.length_cons, skipn_succ,
      bounded_append (tl b) xs ys, and_assoc]

theorem bounded_replicate_zero {b : Stream Nat} (hb : PosBound b) :
    ∀ n, Bounded b (List.replicate n 0)
  | 0 => trivial
  | n + 1 => ⟨hb 0, bounded_replicate_zero hb.tl n⟩

theorem bounded_take :
    ∀ (b : Stream Nat) (n : Nat) (xs : List Nat), Bounded b xs → Bounded b (xs.take n)
  | _, 0, _, _ => trivial
  | _, _ + 1, [], _ => trivial
  | b, n + 1, _ :: xs, ⟨hx, hxs⟩ => ⟨hx, bounded_take (tl b) n xs hxs⟩

theorem bounded64_iff_forall {xs : List Nat} :
    Bounded bound64 xs ↔ ∀ x ∈ xs, x < 2 ^ 64 := by
  induction xs with
  | nil => simp [Bounded]
  | cons x xs ih =>
    change (x < 2 ^ 64 ∧ Bounded bound64 xs) ↔ ∀ y ∈ x :: xs, y < 2 ^ 64
    rw [ih]
    simp

theorem limbs64_iff_bounded {n : Nat} {xs : List Nat} :
    Limbs64 n xs ↔ xs.length = n ∧ Bounded bound64 xs := by
  simp [Limbs64, bounded64_iff_forall]

theorem encode_eval_of_bounded :
    ∀ {b : Stream Nat} {xs : List Nat}, Bounded b xs → encode b xs.length (eval b xs) = xs
  | _, [], _ => rfl
  | b, x :: xs, ⟨hx, hxs⟩ => by
    have hB : 0 < b 0 := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
    simp only [List.length_cons, encode, eval]
    have hmod : (x + b 0 * eval (tl b) xs) % b 0 = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv : (x + b 0 * eval (tl b) xs) / b 0 = eval (tl b) xs := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hmod, hdiv, encode_eval_of_bounded hxs]

theorem eval_map_mul (b : Stream Nat) (x : Nat) :
    ∀ ys, eval b (ys.map (x * ·)) = x * eval b ys
  | [] => by simp [eval]
  | y :: ys => by
    simp only [List.map_cons, eval, eval_map_mul (tl b) x ys]
    grind

theorem length_add' (b : Stream Nat) :
    ∀ (xs ys : List Nat) (c : Nat), (add' b c xs ys).1.length = xs.length
  | [], _, _ => rfl
  | _ :: xs, ys, c => by simp [add', length_add' (tl b) xs ys.tail]

theorem length_add (b : Stream Nat) (c : Nat) (xs ys : List Nat) :
    (add b c xs ys).1.length = max xs.length ys.length := by
  unfold add
  split
  · rename_i h
    rw [length_add', Nat.max_eq_left h]
  · rename_i h
    have hle : xs.length ≤ ys.length := by omega
    rw [length_add', Nat.max_eq_right hle]

theorem length_add_ (b : Stream Nat) (c : Nat) (xs ys : List Nat) :
    (add_ b c xs ys).length = max xs.length ys.length + 1 := by
  simp [add_, length_add]

theorem add'_correct {b : Stream Nat} (hb : PosBound b) :
    ∀ (xs ys : List Nat) (c : Nat), ys.length ≤ xs.length →
      let s := c + eval b xs + eval b ys
      add' b c xs ys = (encode b xs.length s, s / weight b xs.length)
  | [], ys, c, hlen => by
    cases ys with
    | nil => simp [add', encode, eval, weight]
    | cons _ _ => simp at hlen
  | x :: xs, ys, c, hlen => by
    have hlen' : ys.tail.length ≤ xs.length := by cases ys <;> simp at hlen ⊢ <;> omega
    have hB : 0 < b 0 := hb 0
    have hys : eval b ys = ys.headD 0 + b 0 * eval (tl b) ys.tail := by
      rw [← eval_hd_tl b ys]; rfl
    simp only [add', List.length_cons]
    rw [add'_correct hb.tl xs ys.tail _ hlen']
    dsimp only
    have hs : c + eval b (x :: xs) + eval b ys =
        (c + x + ys.headD 0) + b 0 * (eval (tl b) xs + eval (tl b) ys.tail) := by
      rw [eval, hys, Nat.mul_add]; omega
    have hmod : (c + eval b (x :: xs) + eval b ys) % b 0 = (c + x + ys.headD 0) % b 0 := by
      rw [hs, Nat.add_mul_mod_self_left]
    have hdiv : (c + eval b (x :: xs) + eval b ys) / b 0 =
        (c + x + ys.headD 0) / b 0 + eval (tl b) xs + eval (tl b) ys.tail := by
      rw [hs, Nat.add_mul_div_left _ _ hB]; omega
    simp only [encode, weight]
    rw [hmod, ← hdiv, Nat.div_div_eq_div_mul]

theorem add_correct {b : Stream Nat} (hb : PosBound b) (xs ys : List Nat) (c : Nat) :
    let s := c + eval b xs + eval b ys
    let n := max xs.length ys.length
    add b c xs ys = (encode b n s, s / weight b n) := by
  unfold add
  split
  · rename_i h
    rw [add'_correct hb xs ys c h, Nat.max_eq_left h]
  · rename_i h
    have hle : xs.length ≤ ys.length := by omega
    rw [add'_correct hb ys xs c hle, Nat.max_eq_right hle]
    have hcomm : c + eval b ys + eval b xs = c + eval b xs + eval b ys := by omega
    rw [hcomm]

theorem eval_add_ {b : Stream Nat} (hb : PosBound b) (c : Nat) (xs ys : List Nat) :
    eval b (add_ b c xs ys) = c + eval b xs + eval b ys := by
  unfold add_
  rw [add_correct hb xs ys c]
  dsimp only
  rw [eval_app, length_encode, eval_encode hb]
  simp only [eval, Nat.mul_zero, Nat.add_zero]
  exact Nat.mod_add_div _ _

private theorem productScan'_step_eq {B A P x y a0 h c o : Nat} (hB : 0 < B) :
    let s1 := c + a0 + h
    let s2 := o + s1 % B + (x * y) % B
    let z := (a0 + B * A) + h + c + o + (x * y + B * P)
    z % B = s2 % B ∧ z / B = A + (x * y) / B + s1 / B + s2 / B + P := by
  intro s1 s2 z
  have hdm1 := Nat.mod_add_div (x * y) B
  have hdm2 := Nat.mod_add_div s1 B
  have hdm3 := Nat.mod_add_div s2 B
  have hz_eq : z = s2 % B + B * (A + (x * y) / B + s1 / B + s2 / B + P) := by
    dsimp only [z, s1, s2] at hdm2 hdm3 ⊢; grind
  refine ⟨?_, ?_⟩
  · rw [hz_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hB)]
  · rw [hz_eq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), Nat.zero_add]

theorem length_productScan' (b : Stream Nat) :
    ∀ (acc : List Nat) (pps : List (Nat × Nat)) (h c o : Nat),
      (productScan' b acc pps h c o).1.length = pps.length
  | _, [], _, _, _ => rfl
  | acc, (_, _) :: pps, h, c, o => by
    simp [productScan', length_productScan' (tl b) acc.tail pps]

theorem length_productScan (b : Stream Nat) (acc : List Nat) (pps : List (Nat × Nat))
    (h c o : Nat) :
    (productScan b acc pps h c o).1.length = pps.length := by
  unfold productScan
  exact length_productScan' b acc pps h c o

theorem product_scan'_correct {b : Stream Nat} (hb : PosBound b) :
    ∀ (acc : List Nat) (pps : List (Nat × Nat)) (h c o : Nat),
      let n := pps.length
      let z := eval b (acc.take n) + h + c + o + eval b (pps.map fun p => p.1 * p.2)
      ∃ h' c' o',
        productScan' b acc pps h c o = (encode b n z, (h', c', o')) ∧
        h' + c' + o' = z / weight b n
  | acc, [], h, c, o => by
    refine ⟨h, c, o, ?_, ?_⟩
    · simp [productScan', encode]
    · simp [eval, weight]
  | acc, (x, y) :: pps, h, c, o => by
    have hB : 0 < b 0 := hb 0
    obtain ⟨h', c', o', hrec, hsum⟩ :=
      product_scan'_correct hb.tl acc.tail pps
        ((x * y) / b 0)
        ((c + acc.headD 0 + h) / b 0)
        ((o + (c + acc.headD 0 + h) % b 0 + (x * y) % b 0) / b 0)
    have htake : eval b (acc.take (pps.length + 1)) =
        acc.headD 0 + b 0 * eval (tl b) (acc.tail.take pps.length) := by
      cases acc <;> simp [eval]
    have hstep := productScan'_step_eq (B := b 0)
      (A := eval (tl b) (acc.tail.take pps.length))
      (P := eval (tl b) (pps.map fun p => p.1 * p.2))
      (x := x) (y := y) (a0 := acc.headD 0) (h := h) (c := c) (o := o) hB
    have hz_rew :
        eval b (acc.take (pps.length + 1)) + h + c + o +
          eval b (((x, y) :: pps).map fun p => p.1 * p.2) =
        (acc.headD 0 + b 0 * eval (tl b) (acc.tail.take pps.length)) + h + c + o +
          (x * y + b 0 * eval (tl b) (pps.map fun p => p.1 * p.2)) := by
      simp only [List.map_cons, eval, htake]
    refine ⟨h', c', o', ?_, ?_⟩
    · simp only [productScan', List.length_cons, encode]
      rw [hrec, hz_rew, hstep.1, hstep.2]
    · rw [hsum, List.length_cons, weight, ← Nat.div_div_eq_div_mul, hz_rew, hstep.2]

theorem product_scan_correct {b : Stream Nat} (hb : PosBound b)
    (acc : List Nat) (pps : List (Nat × Nat)) (h c o : Nat) :
    let n := pps.length
    let z := eval b (acc.take n) + h + c + o + eval b (pps.map fun p => p.1 * p.2)
    productScan b acc pps h c o = (encode b n z, z / weight b n) := by
  unfold productScan
  obtain ⟨h', c', o', hps, hsum⟩ := product_scan'_correct hb acc pps h c o
  dsimp only at hps hsum ⊢
  rw [hps, hsum]

theorem eval_product_scan_ {b : Stream Nat} (hb : PosBound b)
    (acc : List Nat) (pps : List (Nat × Nat)) (h c o : Nat) :
    eval b (productScan_ b acc pps h c o) =
      eval b acc + h + c + o + eval b (pps.map fun p => p.1 * p.2) := by
  unfold productScan_
  rw [product_scan_correct hb acc pps h c o]
  dsimp only
  rw [eval_app, length_encode, eval_encode hb]
  split
  · rename_i hlt
    rw [eval_add_ (hb.skipn pps.length)]
    simp only [eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have hacc : eval b acc =
        eval b (acc.take pps.length) +
          weight b pps.length * eval (skipn pps.length b) (acc.drop pps.length) := by
      have h1 := eval_app b (acc.take pps.length) (acc.drop pps.length)
      rw [List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hlt)] at h1
      exact h1
    have hdm := Nat.mod_add_div
      (eval b (acc.take pps.length) + h + c + o + eval b (pps.map fun p => p.1 * p.2))
      (weight b pps.length)
    rw [Nat.mul_add, hacc]; omega
  · rename_i hge
    have htake : acc.take pps.length = acc := List.take_of_length_le (by omega)
    simp only [eval, Nat.mul_zero, Nat.add_zero, htake]
    exact Nat.mod_add_div _ _

theorem length_product_scan_ (b : Stream Nat) (acc : List Nat) (pps : List (Nat × Nat))
    (h c o : Nat) :
    (productScan_ b acc pps h c o).length = max acc.length pps.length + 1 := by
  unfold productScan_
  dsimp only
  rw [List.length_append, length_productScan]
  split
  · rw [length_add_, List.length_drop, List.length_singleton]; omega
  · rw [List.length_singleton]; omega

/-- **Closes Coq `Admitted` #1 (`WeightStream.v:871`: `add_mul_small_correct`) in `<= std3`!** -/
theorem add_mul_small_correct {b : Stream Nat} (hb : PosBound b)
    (acc : List Nat) (x : Nat) (ys : List Nat) :
    let z := eval b acc + x * eval b ys
    let n := max acc.length ys.length
    addMulSmall b acc x ys = (encode b n z, z / weight b n) := by
  unfold addMulSmall
  obtain ⟨h', c', o', hps, hsum⟩ := product_scan'_correct hb acc (ys.map (x, ·)) 0 0 0
  dsimp only at hps hsum ⊢
  rw [hps, hsum]
  have hmap : (ys.map (x, ·)).map (fun p => p.1 * p.2) = ys.map (x * ·) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp
  have hmlen : (ys.map (x, ·)).length = ys.length := List.length_map _
  rw [hmap, hmlen, eval_map_mul]
  split
  · rename_i hle
    have htake : acc.take ys.length = acc := List.take_of_length_le hle
    rw [htake, Nat.max_eq_right hle]
    simp only [Nat.add_zero]
  · rename_i hgt
    have hlt : ys.length < acc.length := by omega
    rw [add_correct (hb.skipn ys.length)]
    dsimp only
    have hdlen : (acc.drop ys.length).length = acc.length - ys.length := List.length_drop
    have hmax1 :
        max (acc.drop ys.length).length
          ([(eval b (acc.take ys.length) + 0 + 0 + 0 + x * eval b ys) /
            weight b ys.length]).length = acc.length - ys.length := by
      simp only [hdlen, List.length_singleton]; omega
    have hacc : eval b acc =
        eval b (acc.take ys.length) +
          weight b ys.length * eval (skipn ys.length b) (acc.drop ys.length) := by
      have h1 := eval_app b (acc.take ys.length) (acc.drop ys.length)
      rw [List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hlt)] at h1
      exact h1
    let z0 := eval b (acc.take ys.length) + x * eval b ys
    let W := weight b ys.length
    have hWpos : 0 < W := weight_pos hb ys.length
    have hz_eq : eval b acc + x * eval b ys =
        z0 + W * eval (skipn ys.length b) (acc.drop ys.length) := by
      rw [hacc]; dsimp only [z0, W]; omega
    have hz_mod : (eval b acc + x * eval b ys) % W = z0 % W := by
      rw [hz_eq, Nat.add_mul_mod_self_left]
    have hz_div : (eval b acc + x * eval b ys) / W =
        z0 / W + eval (skipn ys.length b) (acc.drop ys.length) := by
      rw [hz_eq, Nat.add_mul_div_left _ _ hWpos]
    have hs_eq : 0 + eval (skipn ys.length b) (acc.drop ys.length) +
        eval (skipn ys.length b) [(eval b (acc.take ys.length) + 0 + 0 + 0 + x * eval b ys) / W] =
        (eval b acc + x * eval b ys) / W := by
      simp only [eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add, hz_div]
      dsimp only [z0]; omega
    have hn_eq : max acc.length ys.length = ys.length + (acc.length - ys.length) := by omega
    rw [hmax1, hs_eq, hn_eq, encode_add b ys.length (acc.length - ys.length),
      weight_add b ys.length (acc.length - ys.length), ← Nat.div_div_eq_div_mul]
    congr 1
    congr 1
    apply encode_mod_eq hb ys.length
    simp only [Nat.add_zero]
    exact hz_mod.symm

/-- Specialization of `add_mul_small_correct` to `bound64` (`fun _ => 2^64`). -/
theorem add_mul_small_correct_64 (acc : List Nat) (x : Nat) (ys : List Nat) :
    let z := eval bound64 acc + x * eval bound64 ys
    let n := max acc.length ys.length
    addMulSmall bound64 acc x ys = (encode bound64 n z, z / weight bound64 n) :=
  add_mul_small_correct bound64_pos acc x ys

theorem length_add_mul_limb_ (b : Stream Nat) (acc : List Nat) (x : Nat) (ys : List Nat) :
    (addMulLimb_ b acc x ys).length = max acc.length ys.length + 1 := by
  unfold addMulLimb_
  rw [length_product_scan_, List.length_map]

theorem length_add_mul :
    ∀ (b : Stream Nat) (acc xs ys : List Nat),
      (addMul b acc xs ys).length =
        if xs.isEmpty then acc.length else max acc.length ys.length + xs.length
  | _, acc, [], _ => rfl
  | b, acc, x :: xs, ys => by
    simp only [addMul, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    have h1 := length_add_mul_limb_ b acc x ys
    have htail : (addMulLimb_ b acc x ys).tail.length = max acc.length ys.length := by
      rw [List.length_tail, h1]; omega
    rw [length_add_mul (tl b) _ xs ys, htail]
    cases xs <;> simp <;> omega

/-- **Closes Coq `Admitted` #2 (`WeightStream.v:922`: `length_mul`) in `<= std3`!**
Note: Coq's `Admitted` stated `ys ≠ []` (a typo: `mul b [] [1] = []` has length `0 ≠ 0 + 1`);
the true precondition is `xs ≠ []` (holding for all `ys`, including `ys = []`). -/
theorem length_mul (b : Stream Nat) (xs ys : List Nat) (h : xs ≠ []) :
    (mul b xs ys).length = xs.length + ys.length := by
  unfold mul
  rw [length_add_mul]
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => simp; omega

/-- Concrete witness refuting Coq's `WeightStream.v:921` (`ys ≠ []`) typo at `xs = []`. -/
theorem length_mul_coq_typo_counterexample :
    (mul bound64 [] [1]).length = 0 ∧
    ([] : List Nat).length + ([1] : List Nat).length = 1 :=
  ⟨rfl, rfl⟩

theorem eval_add_mul_limb_ {b : Stream Nat} (hb : PosBound b)
    (acc : List Nat) (x : Nat) (ys : List Nat) :
    eval b (addMulLimb_ b acc x ys) = eval b acc + x * eval b ys := by
  unfold addMulLimb_
  rw [eval_product_scan_ hb]
  have hmap : (ys.map (x, ·)).map (fun p => p.1 * p.2) = ys.map (x * ·) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp
  rw [hmap, eval_map_mul]
  omega

theorem eval_add_mul {B : Nat} (hB : 0 < B) :
    ∀ (acc xs ys : List Nat), eval (fun _ => B) (addMul (fun _ => B) acc xs ys) =
      eval (fun _ => B) acc + eval (fun _ => B) xs * eval (fun _ => B) ys
  | acc, [], ys => by simp [addMul, eval]
  | acc, x :: xs, ys => by
    have hb : PosBound (fun _ => B) := fun _ => hB
    simp only [addMul, eval]
    have htl : tl (fun _ => B) = (fun _ => B) := rfl
    rw [htl, eval_add_mul hB]
    have h1 := eval_add_mul_limb_ hb acc x ys
    rw [← eval_hd_tl (fun _ => B), eval] at h1
    rw [htl] at h1
    rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
    omega

theorem eval_mul {B : Nat} (hB : 0 < B) (xs ys : List Nat) :
    eval (fun _ => B) (mul (fun _ => B) xs ys) =
      eval (fun _ => B) xs * eval (fun _ => B) ys := by
  unfold mul
  rw [eval_add_mul hB, eval, Nat.zero_add]

theorem length_diagonal (B : Nat) :
    ∀ pps, (diagonal B pps).length = 2 * pps.length
  | [] => rfl
  | (_, _) :: pps => by simp [diagonal, length_diagonal B pps]; omega

theorem eval_diagonal {B : Nat} (hB : 0 < B) :
    ∀ pps, eval (fun _ => B) (diagonal B pps) =
      eval (fun _ => B * B) (pps.map fun p => p.1 * p.2)
  | [] => rfl
  | (x, y) :: pps => by
    change (x * y) % B + B * ((x * y) / B + B * eval (fun _ => B) (diagonal B pps)) =
      x * y + (B * B) * eval (fun _ => B * B) (pps.map fun p => p.1 * p.2)
    rw [eval_diagonal hB pps]
    have hdm := Nat.mod_add_div (x * y) B
    grind

theorem bounded_diagonal {B : Nat} (hB : 0 < B) :
    ∀ pps, (∀ p ∈ pps, p.1 < B ∧ p.2 < B) → Bounded (fun _ => B) (diagonal B pps)
  | [], _ => trivial
  | (x, y) :: pps, hp => by
    have hxy := hp (x, y) (List.Mem.head _)
    have hprod : x * y < B * B := Nat.mul_lt_mul_of_lt_of_lt hxy.1 hxy.2
    have hdiv : (x * y) / B < B := Nat.div_lt_of_lt_mul hprod
    exact ⟨Nat.mod_lt _ hB, hdiv, bounded_diagonal hB pps (fun p hm => hp p (List.Mem.tail _ hm))⟩

theorem addDiagonal_correct {B : Nat} (hB : 0 < B) :
    ∀ (acc xs : List Nat) (cin : Nat),
      let z := cin + eval (fun _ => B) (acc.take (2 * xs.length)) +
               eval (fun _ => B) (diagonal B (xs.map fun x => (x, x)))
      addDiagonal B acc xs cin =
        (encode (fun _ => B) (2 * xs.length) z, z / (B * B) ^ xs.length)
  | _, [], cin => by simp [addDiagonal, diagonal, eval, encode]
  | acc, x :: xs, cin => by
    have htl : tl (fun _ => B) = (fun _ => B) := rfl
    let a0 := acc.headD 0
    let a1 := acc.tail.headD 0
    let lo := (x * x) % B
    let hi := (x * x) / B
    let s0 := cin + a0 + lo
    let c0 := s0 / B
    let s1 := c0 + a1 + hi
    let c1 := s1 / B
    have hrec := addDiagonal_correct hB acc.tail.tail xs c1
    have htake : eval (fun _ => B) (acc.take (2 * (xs.length + 1))) =
        a0 + B * a1 + (B * B) * eval (fun _ => B) (acc.tail.tail.take (2 * xs.length)) := by
      rcases acc with _ | ⟨u0, _ | ⟨u1, us⟩⟩
      · simp [a0, a1, eval]
      · have h1 : ([u0] : List Nat).take (2 * (xs.length + 1)) = [u0] :=
          List.take_of_length_le (by simp; omega)
        simp [h1, a0, a1, eval]
      · rw [show 2 * (xs.length + 1) = (2 * xs.length + 1) + 1 by omega]
        simp only [List.take_succ_cons, eval, htl, a0, a1, List.headD_cons, List.tail_cons]
        grind
    have hdiag : eval (fun _ => B) (diagonal B (((x :: xs).map fun y => (y, y)))) =
        lo + B * hi + (B * B) * eval (fun _ => B) (diagonal B (xs.map fun y => (y, y))) := by
      simp only [List.map_cons, diagonal, eval, htl, lo, hi]
      grind
    have hdm0 := Nat.mod_add_div s0 B
    have hdm1 := Nat.mod_add_div s1 B
    let R := eval (fun _ => B) (acc.tail.tail.take (2 * xs.length)) +
             eval (fun _ => B) (diagonal B (xs.map fun y => (y, y)))
    let Z := cin + eval (fun _ => B) (acc.take (2 * (xs.length + 1))) +
             eval (fun _ => B) (diagonal B (((x :: xs).map fun y => (y, y))))
    have hZ : Z = s0 % B + B * (s1 % B + B * (c1 + R)) := by
      dsimp only [Z, R, s0, c0, s1, c1] at hdm0 hdm1 ⊢
      rw [htake, hdiag]
      grind
    have hZ_mod0 : Z % B = s0 % B := by
      rw [hZ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hB)]
    have hZ_div0 : Z / B = s1 % B + B * (c1 + R) := by
      rw [hZ, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), Nat.zero_add]
    have hZ_mod1 : (Z / B) % B = s1 % B := by
      rw [hZ_div0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hB)]
    have hZ_div1 : (Z / B) / B = c1 + R := by
      rw [hZ_div0, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), Nat.zero_add]
    simp only [addDiagonal, List.length_cons]
    change (let (rest, co) := addDiagonal B acc.tail.tail xs c1; (s0 % B :: s1 % B :: rest, co)) =
      (encode (fun _ => B) (2 * (xs.length + 1)) Z, Z / (B * B) ^ (xs.length + 1))
    have hc1R : c1 + eval (fun _ => B) (acc.tail.tail.take (2 * xs.length)) +
        eval (fun _ => B) (diagonal B (xs.map fun y => (y, y))) = c1 + R := by
      dsimp only [R]; omega
    dsimp only at hrec
    rw [hc1R] at hrec
    rw [hrec]
    rw [show 2 * (xs.length + 1) = (2 * xs.length) + 1 + 1 by omega]
    simp only [encode, htl]
    rw [hZ_mod0, hZ_mod1, hZ_div1, Nat.pow_succ, Nat.mul_comm ((B * B) ^ xs.length) (B * B),
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hZ_div1]

theorem select'_correct (cond : Bool) :
    ∀ (a b : List Nat), a.length = b.length → select' cond a b = if cond then a else b
  | [], [], _ => by cases cond <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simp at h; exact h
    simp only [select', select'_correct cond xs ys h']
    cases cond <;> rfl

theorem length_select' (cond : Bool) :
    ∀ (a b : List Nat), (select' cond a b).length = min a.length b.length
  | [], _ => by simp [select']
  | _ :: _, [] => by simp [select']
  | _ :: xs, _ :: ys => by simp [select', length_select' cond xs ys]

theorem eval_select (b : Stream Nat) (cond : Bool) (t e : List Nat) :
    eval b (select cond t e) = eval b (if cond then t else e) := by
  unfold select
  rw [select'_correct cond _ _ (by simp; omega)]
  cases cond <;> simp [eval_app_replicate_zero]

theorem length_select (cond : Bool) (t e : List Nat) :
    (select cond t e).length = max t.length e.length := by
  unfold select
  rw [length_select']
  simp
  omega

theorem cswap'_correct (cond : Bool) (a b : List Nat) (h : a.length = b.length) :
    cswap' cond a b = if cond then (b, a) else (a, b) := by
  unfold cswap'
  rw [select'_correct cond b a h.symm, select'_correct cond a b h]
  cases cond <;> rfl

theorem length_subBorrow (b : Stream Nat) :
    ∀ (bin : Bool) (xs ys : List Nat), (subBorrow b bin xs ys).1.length = xs.length
  | _, [], _ => rfl
  | bin, x :: xs, ys => by
    simp only [subBorrow]
    exact congrArg (· + 1) (length_subBorrow (tl b) _ xs ys.tail)

theorem subBorrow_correct :
    ∀ {b : Stream Nat}, PosBound b → ∀ (bin : Bool) {xs ys : List Nat},
      ys.length ≤ xs.length →
      Bounded b xs →
      Bounded b ys →
      let (ds, bout) := subBorrow b bin xs ys
      ds.length = xs.length ∧
      Bounded b ds ∧
      eval b ds + eval b ys + bin.toNat = eval b xs + bout.toNat * weight b xs.length
  | _, _, bin, [], ys, hlen, _, _ => by
    cases ys with
    | nil => simp [subBorrow, Bounded, eval, weight]
    | cons _ _ => simp at hlen
  | b, hb, bin, x :: xs, ys, hlen, ⟨hx, hxs⟩, hys => by
    have hB : 0 < b 0 := hb 0
    have hy0 : ys.headD 0 < b 0 ∧ Bounded (tl b) ys.tail := by
      cases ys with
      | nil => exact ⟨hB, trivial⟩
      | cons y yrest => exact hys
    have hlen' : ys.tail.length ≤ xs.length := by cases ys <;> simp at hlen ⊢ <;> omega
    let rhs := ys.headD 0 + bin.toNat
    let bo := decide (x < rhs)
    let d := (x + bo.toNat * b 0) - rhs
    have hbin : bin.toNat ≤ 1 := by cases bin <;> decide
    have hrhs_le : rhs ≤ b 0 := by dsimp only [rhs]; omega
    have hd_step : d < b 0 ∧ d + ys.headD 0 + bin.toNat = x + bo.toNat * b 0 := by
      by_cases hlt : x < rhs
      · have hbo : bo = true := decide_eq_true hlt
        dsimp only [d]
        rw [hbo]
        simp only [Bool.toNat_true, Nat.one_mul]
        dsimp only [rhs] at hlt hrhs_le ⊢
        omega
      · have hbo : bo = false := decide_eq_false hlt
        dsimp only [d]
        rw [hbo]
        simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
        dsimp only [rhs] at hlt ⊢
        omega
    have hih := subBorrow_correct hb.tl bo hlen' hxs hy0.2
    simp only [subBorrow]
    rcases hsub : subBorrow (tl b) bo xs ys.tail with ⟨ds, bout⟩
    rw [hsub] at hih
    rcases hih with ⟨hdlen, hdbnd, hdeq⟩
    have hys_ev : eval b ys = ys.headD 0 + b 0 * eval (tl b) ys.tail := by
      rw [← eval_hd_tl b ys]; rfl
    refine ⟨by simp [hdlen], ⟨hd_step.1, hdbnd⟩, ?_⟩
    simp only [eval, List.length_cons, weight]
    rw [hys_ev]
    have hbo_le := hd_step.2
    grind

theorem length_condsub (b : Stream Nat) (a ys : List Nat) :
    (condSub b a ys).length = max a.length ys.length := by
  unfold condSub
  dsimp only
  rw [length_select', length_subBorrow]
  simp
  omega

theorem eval_condsub {b : Stream Nat} (hb : PosBound b) {a ys : List Nat}
    (ha : Bounded b a) (hys : Bounded b ys) :
    Bounded b (condSub b a ys) ∧
    eval b (condSub b a ys) = if eval b a < eval b ys then eval b a else eval b a - eval b ys := by
  unfold condSub
  let n := max a.length ys.length
  let aPad := a ++ List.replicate (n - a.length) 0
  have haPad_len : aPad.length = n := by dsimp only [aPad, n]; simp; omega
  have haPad_ev : eval b aPad = eval b a := eval_app_replicate_zero b a (n - a.length)
  have haPad_bnd : Bounded b aPad :=
    (bounded_append b a _).mpr ⟨ha, bounded_replicate_zero (hb.skipn a.length) _⟩
  have hsub := subBorrow_correct hb false (xs := aPad) (ys := ys)
    (by rw [haPad_len]; exact Nat.le_max_right _ _) haPad_bnd hys
  rcases hsb : subBorrow b false aPad ys with ⟨ds, borrow⟩
  rw [hsb] at hsub
  rcases hsub with ⟨hdlen, hdbnd, hdeq⟩
  simp only [Bool.toNat_false, Nat.add_zero, haPad_ev, haPad_len] at hdeq
  have hsel := select'_correct borrow aPad ds (by rw [hdlen])
  have hgoal :
      Bounded b (select' borrow aPad ds) ∧
      eval b (select' borrow aPad ds) =
        if eval b a < eval b ys then eval b a else eval b a - eval b ys := by
    rw [hsel]
    have hds_lt : eval b ds < weight b n := by
      rw [← haPad_len, ← hdlen]; exact bounded_eval_lt hb hdbnd
    have ha_lt : eval b a < weight b n := by
      rw [← haPad_ev, ← haPad_len]; exact bounded_eval_lt hb haPad_bnd
    cases borrow
    · simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hdeq
      have hnot : ¬ eval b a < eval b ys := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hnot]
      exact ⟨hdbnd, by omega⟩
    · simp only [Bool.toNat_true, Nat.one_mul] at hdeq
      have hlt : eval b a < eval b ys := by omega
      simp only [↓reduceIte, hlt]
      exact ⟨haPad_bnd, haPad_ev⟩
  dsimp only [aPad, n] at hsb hgoal
  dsimp only
  rw [hsb]
  exact hgoal

end

end WS

end LeanQbe.T.Examples.FiatCrypto.Sat
