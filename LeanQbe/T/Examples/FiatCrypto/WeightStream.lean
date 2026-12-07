module

public import LeanQbe.T.Notation
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.Logic.Arith

/-!
# Verified Parametric `WeightStream` Arithmetic (`LeanQbe.T.Examples.FiatCrypto.WeightStream`)

Port of Andres Erbsen's `WeightStream.v` (`erbsen_543bbc4a.patch`) to Lean 4 and LeanQbe IR:
1. Pure mathematical `WeightStream.Saturated` layer over arbitrary positive limb-bound streams
   `bound : Nat → Nat`, closing BOTH Coq `Admitted`s (`addMulSmall_correct` and `length_mul`,
   the latter with the corrected `xs ≠ []` hypothesis plus a witness refuting Coq's `ys ≠ []` typo).
2. Parametric verified `LeanQbe.T.Expr` combinators (`productScanRawK`, `productScanK`,
   `addCarryK`, `addK`, `subBorrowK`, `diagonalK`, `addDiagonalK`, `selectK`, `condSubK`)
   emitting dual-carry `umulw` + `addc` (`mulx` / `adcx` / `adox`), `subb`, and branchless
   `select` (`cmovcc` / `CSEL`), proved once for arbitrary limb lengths under both `WP.wp` and
   DOIT constant-time `ObsSem.ct` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.WeightStream

open LeanQbe.T LeanQbe.T.SemExt

/-! ## Part 1. Pure Mathematical `WeightStream.Saturated` (Closing Both Coq `Admitted`s) -/

namespace Saturated

@[expose] public section

/-- Infinite stream of values indexed by `Nat`. -/
abbrev Stream (α : Type) := Nat → α

/-- Stream head, tail, shift, and finite prefix. -/
def hd {α : Type} (s : Stream α) : α := s 0
def tl {α : Type} (s : Stream α) : Stream α := fun i => s (i + 1)
def skipn {α : Type} (n : Nat) (s : Stream α) : Stream α := fun i => s (n + i)
def firstn {α : Type} (n : Nat) (s : Stream α) : List α := (List.range n).map s

/-- Every limb bound in stream `b` is strictly positive. -/
def PosBound (b : Stream Nat) : Prop := ∀ i, 0 < b i

/-- Positional weight of limb `i`: `∏_{k < i} b k`. -/
def weight (b : Stream Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => b 0 * weight (tl b) i

/-- Little-endian positional evaluation of signed integer limbs `xs` under stream `b`. -/
def eval (b : Stream Nat) : List Int → Int
  | [] => 0
  | x :: xs => x + (b 0 : Int) * eval (tl b) xs

/-- Little-endian positional encoding of integer `x` into `n` limbs under stream `b`. -/
def encode (b : Stream Nat) : Nat → Int → List Int
  | 0, _ => []
  | n + 1, x => (x % (b 0 : Int)) :: encode (tl b) n (x / (b 0 : Int))

/-- Predicate checking each limb `xs[i]` satisfies `0 ≤ xs[i] < b i`. -/
def isBounded (b : Stream Nat) : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x ∧ x < (b 0 : Int)) && isBounded (tl b) xs

/-- Carry-propagating addition when `ys.length ≤ xs.length`. -/
def add' (b : Stream Nat) (c0 : Int) : List Int → List Int → List Int × Int
  | [], _ => ([], c0)
  | x :: xs, ys =>
    let s := c0 + x + ys.headD 0
    let z := s % (b 0 : Int)
    let c := s / (b 0 : Int)
    let (zs, C) := add' (tl b) c xs ys.tail
    (z :: zs, C)

/-- Symmetric carry-propagating addition of arbitrary-length limb lists. -/
def add (b : Stream Nat) (c : Int) (xs ys : List Int) : List Int × Int :=
  if ys.length ≤ xs.length then add' b c xs ys else add' b c ys xs

/-- Addition appending its final carry limb. -/
def add_ (b : Stream Nat) (c : Int) (xs ys : List Int) : List Int :=
  let (lo, hi) := add b c xs ys
  lo ++ [hi]

/-- Dual-carry product scan (`product_scan'` in `WeightStream.v:727`). -/
def productScan' (b : Stream Nat) (acc : List Int) :
    List (Int × Int) → Int → Int → Int → List Int × (Int × Int × Int)
  | [], h, c, o => ([], (h, c, o))
  | (x, y) :: pps, h, c, o =>
    let B : Int := b 0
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
def productScan (b : Stream Nat) (acc : List Int) (pps : List (Int × Int))
    (h c o : Int) : List Int × Int :=
  let (lo, (h', c', o')) := productScan' b acc pps h c o
  (lo, h' + c' + o')

/-- Product scan folding its carry word into any remaining upper limbs of `acc`. -/
def productScan_ (b : Stream Nat) (acc : List Int) (pps : List (Int × Int))
    (h c o : Int) : List Int :=
  let (lo, hi) := productScan b acc pps h c o
  lo ++ if pps.length < acc.length
        then add_ (skipn lo.length b) 0 (acc.drop pps.length) [hi]
        else [hi]

/-- Single-limb multiply-accumulate returning `(encode n z, z / weight n)` (`add_mul_small`). -/
def addMulSmall (b : Stream Nat) (acc : List Int) (x : Int) (ys : List Int) :
    List Int × Int :=
  let (lo, (h, c, o)) := productScan' b acc (ys.map (x, ·)) 0 0 0
  let hi := h + c + o
  if acc.length ≤ ys.length then (lo, hi)
  else
    let (mid, hi') := add (skipn ys.length b) 0 (acc.drop ys.length) [hi]
    (lo ++ mid, hi')

/-- Single-limb multiply-accumulate appending the carry word (`add_mul_limb_`). -/
def addMulLimb_ (b : Stream Nat) (acc : List Int) (x : Int) (ys : List Int) : List Int :=
  productScan_ b acc (ys.map (x, ·)) 0 0 0

/-- Multi-limb schoolbook multiply-accumulate (`add_mul`). -/
def addMul (b : Stream Nat) (acc : List Int) : List Int → List Int → List Int
  | [], _ => acc
  | x :: xs, ys =>
    let acc1 := addMulLimb_ b acc x ys
    acc1.headD 0 :: addMul (tl b) acc1.tail xs ys

/-- Multi-limb schoolbook multiplication (`mul`). -/
def mul (b : Stream Nat) (xs ys : List Int) : List Int :=
  addMul b [] xs ys

/-- Diagonal product expansion (`diagonal`). -/
def diagonal (B : Nat) : List (Int × Int) → List Int
  | [] => []
  | (x, y) :: pps => ((x * y) % (B : Int)) :: ((x * y) / (B : Int)) :: diagonal B pps

/-- Elementwise branchless select on equal-length lists (`select'`). -/
def select' (c : Int) : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (if c == 0 then x else y) :: select' c xs ys

/-- Length-padded branchless select (`select`). -/
def select (c : Int) (a b : List Int) : List Int :=
  select' c (a ++ List.replicate (b.length - a.length) 0)
            (b ++ List.replicate (a.length - b.length) 0)

/-- Conditional subtraction (`condsub`). -/
def condsub (b : Stream Nat) (a ys : List Int) : List Int :=
  let (lo, hi) := add b 0 a (ys.map (-·))
  select (-hi) lo a

end

public section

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

theorem eval_ext {b₁ b₂ : Stream Nat} (h : ∀ i, b₁ i = b₂ i) :
    ∀ xs, eval b₁ xs = eval b₂ xs
  | [] => rfl
  | x :: xs => by
    simp only [eval, h 0]
    congr 2
    exact eval_ext (fun i => h (i + 1)) xs

theorem eval_hd_tl (b : Stream Nat) (xs : List Int) :
    eval b (xs.headD 0 :: xs.tail) = eval b xs := by
  cases xs <;> simp [eval]

theorem eval_app (b : Stream Nat) :
    ∀ xs ys, eval b (xs ++ ys) =
      eval b xs + (weight b xs.length : Int) * eval (skipn xs.length b) ys
  | [], ys => by simp [eval, weight]
  | x :: xs, ys => by
    simp only [List.cons_append, eval, List.length_cons, weight, Int.natCast_mul]
    rw [eval_app (tl b) xs ys, skipn_succ, Int.mul_add, ← Int.mul_assoc, Int.add_assoc]

theorem eval_replicate_zero (b : Stream Nat) :
    ∀ n, eval b (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, eval, eval_replicate_zero (tl b) n]

theorem length_encode (b : Stream Nat) :
    ∀ n x, (encode b n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [encode, length_encode (tl b) n]

private theorem int_ediv_ediv_pos (x : Int) (a b : Nat) :
    (x / (a : Int)) / (b : Int) = x / ((a * b : Nat) : Int) := by
  rw [Int.natCast_mul, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg a)]

theorem eval_encode {b : Stream Nat} (hb : PosBound b) :
    ∀ n x, eval b (encode b n x) = x % (weight b n : Int)
  | 0, x => by simp [encode, eval, weight]
  | n + 1, x => by
    simp only [encode, eval, weight, Int.natCast_mul]
    rw [eval_encode hb.tl n]
    have hB : (0 : Int) < (b 0 : Int) := Int.natCast_pos.mpr (hb 0)
    have hW : (0 : Int) < (weight (tl b) n : Int) := Int.natCast_pos.mpr (weight_pos hb.tl n)
    have hdiv := Int.emod_add_mul_ediv x (b 0 : Int)
    have hdiv2 := Int.emod_add_mul_ediv (x / (b 0 : Int)) (weight (tl b) n : Int)
    have hmod1_lo : 0 ≤ x % (b 0 : Int) := Int.emod_nonneg x (Int.ne_of_gt hB)
    have hmod1_hi : x % (b 0 : Int) < (b 0 : Int) := Int.emod_lt_of_pos x hB
    have hmod2_lo : 0 ≤ (x / (b 0 : Int)) % (weight (tl b) n : Int) :=
      Int.emod_nonneg _ (Int.ne_of_gt hW)
    have hmod2_hi : (x / (b 0 : Int)) % (weight (tl b) n : Int) < (weight (tl b) n : Int) :=
      Int.emod_lt_of_pos _ hW
    have hsum_eq :
        x = (x % (b 0 : Int) + (b 0 : Int) * ((x / (b 0 : Int)) % (weight (tl b) n : Int))) +
            ((b 0 : Int) * (weight (tl b) n : Int)) *
              ((x / (b 0 : Int)) / (weight (tl b) n : Int)) := by
      grind
    have hlo : 0 ≤ x % (b 0 : Int) + (b 0 : Int) * ((x / (b 0 : Int)) % (weight (tl b) n : Int)) :=
      Int.add_nonneg hmod1_lo (Int.mul_nonneg (Int.le_of_lt hB) hmod2_lo)
    have hhi : x % (b 0 : Int) + (b 0 : Int) * ((x / (b 0 : Int)) % (weight (tl b) n : Int)) <
        (b 0 : Int) * (weight (tl b) n : Int) := by
      have h1 : (b 0 : Int) * ((x / (b 0 : Int)) % (weight (tl b) n : Int) + 1) ≤
          (b 0 : Int) * (weight (tl b) n : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hB)
      rw [Int.mul_add, Int.mul_one] at h1
      omega
    have hmod_step :
        x % ((b 0 : Int) * (weight (tl b) n : Int)) =
        x % (b 0 : Int) + (b 0 : Int) * ((x / (b 0 : Int)) % (weight (tl b) n : Int)) := by
      conv => lhs; rw [hsum_eq]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
    exact hmod_step.symm

theorem encode_add {b : Stream Nat} (hb : PosBound b) :
    ∀ n m x, encode b (n + m) x =
      encode b n x ++ encode (skipn n b) m (x / (weight b n : Int))
  | 0, m, x => by simp [encode, weight]
  | n + 1, m, x => by
    rw [Nat.succ_add, encode, encode, List.cons_append]
    congr 1
    rw [encode_add hb.tl n m (x / (b 0 : Int)), skipn_succ, weight, int_ediv_ediv_pos]

theorem encode_mod_eq {b : Stream Nat} (hb : PosBound b) :
    ∀ n x y, x % (weight b n : Int) = y % (weight b n : Int) → encode b n x = encode b n y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    simp only [encode]
    have hB : (0 : Int) < (b 0 : Int) := Int.natCast_pos.mpr (hb 0)
    have hmodB : x % (b 0 : Int) = y % (b 0 : Int) := by
      have hx := Int.emod_emod_of_dvd x (Int.dvd_mul_right (b 0 : Int) (weight (tl b) n : Int))
      have hy := Int.emod_emod_of_dvd y (Int.dvd_mul_right (b 0 : Int) (weight (tl b) n : Int))
      rw [weight, Int.natCast_mul] at h
      rw [← hx, ← hy, h]
    have hdivW : (x / (b 0 : Int)) % (weight (tl b) n : Int) =
        (y / (b 0 : Int)) % (weight (tl b) n : Int) := by
      have hx := eval_encode hb (n + 1) x
      have hy := eval_encode hb (n + 1) y
      simp only [encode, eval, eval_encode hb.tl] at hx hy
      rw [h, ← hy, hmodB] at hx
      have hmul : (b 0 : Int) * ((x / (b 0 : Int)) % (weight (tl b) n : Int)) =
          (b 0 : Int) * ((y / (b 0 : Int)) % (weight (tl b) n : Int)) := by omega
      exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hB) hmul
    rw [hmodB, encode_mod_eq hb.tl n _ _ hdivW]

theorem eval_map_mul (b : Stream Nat) (x : Int) :
    ∀ ys, eval b (ys.map (x * ·)) = x * eval b ys
  | [] => by simp [eval]
  | y :: ys => by
    simp only [List.map_cons, eval, eval_map_mul (tl b) x ys]
    grind

theorem add'_correct {b : Stream Nat} (hb : PosBound b) :
    ∀ xs ys c, ys.length ≤ xs.length →
      let s := c + eval b xs + eval b ys
      add' b c xs ys = (encode b xs.length s, s / (weight b xs.length : Int))
  | [], ys, c, hlen => by
    cases ys with
    | nil => simp [add', encode, eval, weight]
    | cons _ _ => simp at hlen
  | x :: xs, ys, c, hlen => by
    have hlen' : ys.tail.length ≤ xs.length := by cases ys <;> simp at hlen ⊢ <;> omega
    have hB : (0 : Int) < (b 0 : Int) := Int.natCast_pos.mpr (hb 0)
    have hys : eval b ys = ys.headD 0 + (b 0 : Int) * eval (tl b) ys.tail := by
      rw [← eval_hd_tl b ys]; rfl
    simp only [add', List.length_cons]
    rw [add'_correct hb.tl xs ys.tail _ hlen']
    dsimp only
    have hs : c + eval b (x :: xs) + eval b ys =
        (c + x + ys.headD 0) + (b 0 : Int) * (eval (tl b) xs + eval (tl b) ys.tail) := by
      rw [eval, hys, Int.mul_add]; omega
    have hmod : (c + eval b (x :: xs) + eval b ys) % (b 0 : Int) =
        (c + x + ys.headD 0) % (b 0 : Int) := by
      rw [hs, Int.add_mul_emod_self_left]
    have hdiv : (c + eval b (x :: xs) + eval b ys) / (b 0 : Int) =
        (c + x + ys.headD 0) / (b 0 : Int) + eval (tl b) xs + eval (tl b) ys.tail := by
      rw [hs, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hB)]; omega
    simp only [encode, weight]
    rw [hmod, ← hdiv, int_ediv_ediv_pos]

theorem add_correct {b : Stream Nat} (hb : PosBound b) (xs ys : List Int) (c : Int) :
    let s := c + eval b xs + eval b ys
    let n := max xs.length ys.length
    add b c xs ys = (encode b n s, s / (weight b n : Int)) := by
  unfold add
  split
  · rename_i h
    rw [add'_correct hb xs ys c h, Nat.max_eq_left h]
  · rename_i h
    have hle : xs.length ≤ ys.length := by omega
    rw [add'_correct hb ys xs c hle, Nat.max_eq_right hle]
    have hcomm : c + eval b ys + eval b xs = c + eval b xs + eval b ys := by omega
    rw [hcomm]

theorem eval_add_ {b : Stream Nat} (hb : PosBound b) (c : Int) (xs ys : List Int) :
    eval b (add_ b c xs ys) = c + eval b xs + eval b ys := by
  unfold add_
  rw [add_correct hb xs ys c]
  dsimp only
  rw [eval_app, length_encode, eval_encode hb]
  simp only [eval, Int.mul_zero, Int.add_zero]
  exact Int.emod_add_mul_ediv _ _

private theorem productScan'_step_eq {B A P x y a0 h c o : Int} (hB : 0 < B) :
    let s1 := c + a0 + h
    let s2 := o + s1 % B + (x * y) % B
    let z := (a0 + B * A) + h + c + o + (x * y + B * P)
    z % B = s2 % B ∧ z / B = A + (x * y) / B + s1 / B + s2 / B + P := by
  intro s1 s2 z
  have hdm1 := Int.emod_add_mul_ediv (x * y) B
  have hdm2 := Int.emod_add_mul_ediv s1 B
  have hdm3 := Int.emod_add_mul_ediv s2 B
  have hz_eq : z = s2 % B + B * (A + (x * y) / B + s1 / B + s2 / B + P) := by
    dsimp only [z, s1, s2] at hdm2 hdm3 ⊢; grind
  refine ⟨?_, ?_⟩
  · rw [hz_eq, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.emod_nonneg _ (Int.ne_of_gt hB)) (Int.emod_lt_of_pos _ hB)]
  · rw [hz_eq, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hB),
        Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (Int.ne_of_gt hB)) (Int.emod_lt_of_pos _ hB)]
    omega

theorem productScan'_correct {b : Stream Nat} (hb : PosBound b) :
    ∀ acc pps h c o,
      let n := pps.length
      let z := eval b (acc.take n) + h + c + o + eval b (pps.map fun p => p.1 * p.2)
      ∃ h' c' o',
        productScan' b acc pps h c o = (encode b n z, (h', c', o')) ∧
        h' + c' + o' = z / (weight b n : Int)
  | acc, [], h, c, o => by
    refine ⟨h, c, o, ?_, ?_⟩
    · simp [productScan', encode]
    · simp [eval, weight]
  | acc, (x, y) :: pps, h, c, o => by
    have hB : (0 : Int) < (b 0 : Int) := Int.natCast_pos.mpr (hb 0)
    obtain ⟨h', c', o', hrec, hsum⟩ :=
      productScan'_correct hb.tl acc.tail pps
        ((x * y) / (b 0 : Int))
        ((c + acc.headD 0 + h) / (b 0 : Int))
        ((o + (c + acc.headD 0 + h) % (b 0 : Int) + (x * y) % (b 0 : Int)) / (b 0 : Int))
    have htake : eval b (acc.take (pps.length + 1)) =
        acc.headD 0 + (b 0 : Int) * eval (tl b) (acc.tail.take pps.length) := by
      cases acc <;> simp [eval]
    have hstep := productScan'_step_eq (B := (b 0 : Int))
      (A := eval (tl b) (acc.tail.take pps.length))
      (P := eval (tl b) (pps.map fun p => p.1 * p.2))
      (x := x) (y := y) (a0 := acc.headD 0) (h := h) (c := c) (o := o) hB
    have hz_rew :
        eval b (acc.take (pps.length + 1)) + h + c + o +
          eval b (((x, y) :: pps).map fun p => p.1 * p.2) =
        (acc.headD 0 + (b 0 : Int) * eval (tl b) (acc.tail.take pps.length)) + h + c + o +
          (x * y + (b 0 : Int) * eval (tl b) (pps.map fun p => p.1 * p.2)) := by
      simp only [List.map_cons, eval, htake]
    refine ⟨h', c', o', ?_, ?_⟩
    · simp only [productScan', List.length_cons, encode]
      rw [hrec, hz_rew, hstep.1, hstep.2]
    · rw [hsum, List.length_cons, weight, ← int_ediv_ediv_pos, hz_rew, hstep.2]

theorem productScan_correct {b : Stream Nat} (hb : PosBound b)
    (acc : List Int) (pps : List (Int × Int)) (h c o : Int) :
    let n := pps.length
    let z := eval b (acc.take n) + h + c + o + eval b (pps.map fun p => p.1 * p.2)
    productScan b acc pps h c o = (encode b n z, z / (weight b n : Int)) := by
  unfold productScan
  obtain ⟨h', c', o', hps, hsum⟩ := productScan'_correct hb acc pps h c o
  dsimp only at hps hsum ⊢
  rw [hps, hsum]

theorem eval_productScan_ {b : Stream Nat} (hb : PosBound b)
    (acc : List Int) (pps : List (Int × Int)) (h c o : Int) :
    eval b (productScan_ b acc pps h c o) =
      eval b acc + h + c + o + eval b (pps.map fun p => p.1 * p.2) := by
  unfold productScan_
  rw [productScan_correct hb acc pps h c o]
  dsimp only
  rw [eval_app, length_encode, eval_encode hb]
  split
  · rename_i hlt
    rw [eval_add_ (hb.skipn pps.length)]
    simp only [eval, Int.mul_zero, Int.add_zero, Int.zero_add]
    have hacc : eval b acc =
        eval b (acc.take pps.length) +
          (weight b pps.length : Int) * eval (skipn pps.length b) (acc.drop pps.length) := by
      have h1 := eval_app b (acc.take pps.length) (acc.drop pps.length)
      rw [List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hlt)] at h1
      exact h1
    have hdm := Int.emod_add_mul_ediv
      (eval b (acc.take pps.length) + h + c + o + eval b (pps.map fun p => p.1 * p.2))
      (weight b pps.length : Int)
    rw [Int.mul_add, hacc]; omega
  · rename_i hge
    have htake : acc.take pps.length = acc := List.take_of_length_le (by omega)
    simp only [eval, Int.mul_zero, Int.add_zero, htake]
    exact Int.emod_add_mul_ediv _ _

/-- **Closes Coq `Admitted` #1 (`WeightStream.v:871`: `add_mul_small_correct`) in `<= std3`!** -/
theorem addMulSmall_correct {b : Stream Nat} (hb : PosBound b)
    (acc : List Int) (x : Int) (ys : List Int) :
    let z := eval b acc + x * eval b ys
    let n := max acc.length ys.length
    addMulSmall b acc x ys = (encode b n z, z / (weight b n : Int)) := by
  unfold addMulSmall
  obtain ⟨h', c', o', hps, hsum⟩ := productScan'_correct hb acc (ys.map (x, ·)) 0 0 0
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
    simp only [Int.add_zero]
  · rename_i hgt
    have hlt : ys.length < acc.length := by omega
    rw [add_correct (hb.skipn ys.length)]
    dsimp only
    have hdlen : (acc.drop ys.length).length = acc.length - ys.length := List.length_drop
    have hmax1 :
        max (acc.drop ys.length).length
          ([(eval b (acc.take ys.length) + 0 + 0 + 0 + x * eval b ys) /
            (weight b ys.length : Int)]).length = acc.length - ys.length := by
      simp only [hdlen, List.length_singleton]; omega
    have hacc : eval b acc =
        eval b (acc.take ys.length) +
          (weight b ys.length : Int) * eval (skipn ys.length b) (acc.drop ys.length) := by
      have h1 := eval_app b (acc.take ys.length) (acc.drop ys.length)
      rw [List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hlt)] at h1
      exact h1
    let z0 : Int := eval b (acc.take ys.length) + x * eval b ys
    let W : Int := weight b ys.length
    have hWpos : (0 : Int) < W := Int.natCast_pos.mpr (weight_pos hb ys.length)
    have hz_eq : eval b acc + x * eval b ys =
        z0 + W * eval (skipn ys.length b) (acc.drop ys.length) := by
      rw [hacc]; dsimp only [z0, W]; omega
    have hz_mod : (eval b acc + x * eval b ys) % W = z0 % W := by
      rw [hz_eq, Int.add_mul_emod_self_left]
    have hz_div : (eval b acc + x * eval b ys) / W =
        z0 / W + eval (skipn ys.length b) (acc.drop ys.length) := by
      rw [hz_eq, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hWpos)]
    have hs_eq : 0 + eval (skipn ys.length b) (acc.drop ys.length) +
        eval (skipn ys.length b) [(eval b (acc.take ys.length) + 0 + 0 + 0 + x * eval b ys) / W] =
        (eval b acc + x * eval b ys) / W := by
      simp only [eval, Int.mul_zero, Int.add_zero, Int.zero_add, hz_div]
      dsimp only [z0]; omega
    have hn_eq : max acc.length ys.length = ys.length + (acc.length - ys.length) := by omega
    rw [hmax1, hs_eq, hn_eq, encode_add hb ys.length (acc.length - ys.length),
        weight_add b ys.length (acc.length - ys.length), ← int_ediv_ediv_pos]
    congr 1
    congr 1
    apply encode_mod_eq hb ys.length
    simp only [Int.add_zero]
    exact hz_mod.symm

theorem length_productScan_ {b : Stream Nat} (hb : PosBound b)
    (acc : List Int) (pps : List (Int × Int)) (h c o : Int) :
    (productScan_ b acc pps h c o).length = max acc.length pps.length + 1 := by
  unfold productScan_
  rw [productScan_correct hb acc pps h c o]
  dsimp only
  rw [List.length_append, length_encode]
  split
  · rename_i hlt
    unfold add_
    rw [add_correct (hb.skipn pps.length)]
    simp only [List.length_append, length_encode, List.length_drop, List.length_singleton]
    omega
  · rename_i hge
    simp only [List.length_singleton]
    omega

theorem length_addMulLimb_ {b : Stream Nat} (hb : PosBound b)
    (acc : List Int) (x : Int) (ys : List Int) :
    (addMulLimb_ b acc x ys).length = max acc.length ys.length + 1 := by
  unfold addMulLimb_
  rw [length_productScan_ hb, List.length_map]

theorem length_addMul {b : Stream Nat} (hb : PosBound b) :
    ∀ acc xs ys, xs ≠ [] → (addMul b acc xs ys).length = max acc.length ys.length + xs.length
  | _, [], _, hne => absurd rfl hne
  | acc, [x], ys, _ => by
    simp only [addMul, List.length_cons, List.length_nil]
    have h1 := length_addMulLimb_ hb acc x ys
    rw [List.length_tail, h1]
    omega
  | acc, x :: x' :: xs, ys, _ => by
    have h1 := length_addMulLimb_ hb acc x ys
    have hrec := length_addMul hb.tl (addMulLimb_ b acc x ys).tail (x' :: xs) ys (by simp)
    change ((addMulLimb_ b acc x ys).headD 0 ::
      addMul (tl b) (addMulLimb_ b acc x ys).tail (x' :: xs) ys).length = _
    rw [List.length_cons, hrec, List.length_tail, h1]
    simp only [List.length_cons]
    omega

/-- **Closes Coq `Admitted` #2 (`WeightStream.v:922`: `length_mul`) in `<= std3`!**
Note: Coq's `Admitted` stated `ys ≠ []` (a typo: `mul b [] [1] = []` has length `0 ≠ 0 + 1`);
the true precondition is `xs ≠ []` (which holds even for `ys = []`). -/
theorem length_mul {b : Stream Nat} (hb : PosBound b) (xs ys : List Int) (hxs : xs ≠ []) :
    (mul b xs ys).length = xs.length + ys.length := by
  unfold mul
  rw [length_addMul hb [] xs ys hxs]
  simp only [List.length_nil, Nat.zero_max]
  omega

/-- Concrete witness showing Coq's `WeightStream.v:921` (`ys ≠ []`) precondition was a typo. -/
theorem length_mul_coq_typo_counterexample :
    (mul (fun _ => 2 ^ 64) [] [1]).length = 0 ∧
    ([] : List Int).length + ([1] : List Int).length = 1 :=
  ⟨rfl, rfl⟩

theorem eval_addMulLimb_ {b : Stream Nat} (hb : PosBound b)
    (acc : List Int) (x : Int) (ys : List Int) :
    eval b (addMulLimb_ b acc x ys) = eval b acc + x * eval b ys := by
  unfold addMulLimb_
  rw [eval_productScan_ hb]
  have hmap : (ys.map (x, ·)).map (fun p => p.1 * p.2) = ys.map (x * ·) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp
  rw [hmap, eval_map_mul]
  omega

theorem eval_addMul {B : Nat} (hB : 0 < B) :
    ∀ acc xs ys, eval (fun _ => B) (addMul (fun _ => B) acc xs ys) =
      eval (fun _ => B) acc + eval (fun _ => B) xs * eval (fun _ => B) ys
  | acc, [], ys => by simp [addMul, eval]
  | acc, x :: xs, ys => by
    have hb : PosBound (fun _ => B) := fun _ => hB
    simp only [addMul, eval]
    have htl : tl (fun _ => B) = (fun _ => B) := rfl
    rw [htl, eval_addMul hB]
    have h1 := eval_addMulLimb_ hb acc x ys
    rw [← eval_hd_tl (fun _ => B), eval] at h1
    rw [htl] at h1
    rw [Int.add_mul, Int.mul_add, ← Int.mul_assoc]
    omega

theorem eval_mul {B : Nat} (hB : 0 < B) (xs ys : List Int) :
    eval (fun _ => B) (mul (fun _ => B) xs ys) =
      eval (fun _ => B) xs * eval (fun _ => B) ys := by
  unfold mul
  rw [eval_addMul hB, eval, Int.zero_add]

end

end Saturated

/-! ## Part 2. Verified Parametric `LeanQbe.T.Expr` Combinators (`BitVec 64` Limbs) -/

@[expose] public section

/-- Product pair element for `productScanRawK` / `productScanK`:
- `.zero`: `0 * 0` (emits `0` instructions)
- `.mul x y`: `umulw x, y` (emits `1` `umulw` -> `mulx` / `MUL+UMULH`)
- `.shl32 x`: `2^32 * x` (emits `shl 32` + `lshr 32`, `0` multiplies) -/
inductive ProdPair (V : Ty → Type) where
  | zero
  | mul (x y : Arg V i64)
  | shl32 (x : Arg V i64)

/-- Natural-number value of a `ProdPair Val`. -/
def ProdPair.val : ProdPair Val → Nat
  | .zero => 0
  | .mul x y => x.val.toNat * y.val.toNat
  | .shl32 x => 2 ^ 32 * x.val.toNat

/-- Positional value (base `2^64`) of a list of `ProdPair Val`. -/
def evalPairs : List (ProdPair Val) → Nat
  | [] => 0
  | p :: ps => p.val + 2 ^ 64 * evalPairs ps

/-- True iff `a` is syntactically the constant `0#64` (parametric in `V`). -/
def argIsZero {V : Ty → Type} : Arg V i64 → Bool
  | .imm v => v == 0#64
  | .var _ => false

/-- True iff `c` is syntactically the constant `false` (parametric in `V`). -/
def argIsFalse {V : Ty → Type} : Arg V .bool → Bool
  | .imm b => !b
  | .var _ => false

/-- Zero-overhead `addc`: elides `a + 0 + false` and `0 + b + false` at IR construction time. -/
def addcOptK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a b : Arg V i64) (c : Arg V .bool)
    (k : Arg V i64 → Arg V .bool → Expr V L rs) : Expr V L rs :=
  if argIsZero b && argIsFalse c then k a (.imm false)
  else if argIsZero a && argIsFalse c then k b (.imm false)
  else .let_ (Op.mk (.addc 64) (a, b, c, ())) fun (s, co, ()) => k (.var s) (.var co)

/-- Emit `(lo, hi)` for a `ProdPair`: `0` insns for `.zero`, `shl+lshr` for `.shl32`,
`umulw` for `.mul`. -/
def prodPairK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : ProdPair V) (k : Arg V i64 → Arg V i64 → Expr V L rs) : Expr V L rs :=
  match p with
  | .zero => k (.imm 0#64) (.imm 0#64)
  | .mul x y => .let_ (Op.mk (.umulw 64) (x, y, ())) fun (lo, hi, ()) => k (.var lo) (.var hi)
  | .shl32 x =>
    .let_ (Op.mk (.shl i64) (x, .imm 32#64, ())) fun (lo, ()) =>
      .let_ (Op.mk (.lshr i64) (x, .imm 32#64, ())) fun (hi, ()) =>
        k (.var lo) (.var hi)

/-- Dual-carry `product_scan'` combinator over `BitVec 64` limbs (`mulx` + `adcx` + `adox`).
For each pair `(x, y)` in `pps`, computes `(p, h')`, adds `acc_i + h + c -> (z1, c')` on the
first carry chain, and `z1 + p + o -> (z, o')` on the second carry chain. -/
def productScanRawK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acc : List (Arg V i64)) :
    List (ProdPair V) → Arg V i64 → Arg V .bool → Arg V .bool →
    (List (Arg V i64) → Arg V i64 → Arg V .bool → Arg V .bool → Expr V L rs) → Expr V L rs
  | [], h, c, o, k => k [] h c o
  | pp :: pps, h, c, o, k =>
    let ai := acc.headD (.imm 0#64)
    prodPairK pp fun p h' =>
      addcOptK ai h c fun z1 c' =>
        addcOptK z1 p o fun z o' =>
          productScanRawK acc.tail pps h' c' o' fun zs hOut cOut oOut =>
            k (z :: zs) hOut cOut oOut

/-- Full `product_scan` combinator: runs `productScanRawK` and collapses `(h', c', o')` into a
single top carry limb `top` (plus two overflow flags `(c1, c2)` that vanish whenever the total
fits in `pps.length + 1` limbs). -/
def productScanK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acc : List (Arg V i64)) (pps : List (ProdPair V))
    (h : Arg V i64) (c o : Arg V .bool)
    (k : List (Arg V i64) → Arg V i64 → Arg V .bool → Arg V .bool → Expr V L rs) :
    Expr V L rs :=
  productScanRawK acc pps h c o fun zs h' c' o' =>
    addcOptK h' (.imm 0#64) c' fun h1 c1 =>
      addcOptK h1 (.imm 0#64) o' fun h2 c2 =>
        k zs h2 c1 c2

/-- Parametric `n`-limb addition with carry-in `cin` and carry-out `cout`. -/
def addCarryK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → List (Arg V i64) → Arg V .bool →
    (List (Arg V i64) → Arg V .bool → Expr V L rs) → Expr V L rs
  | [], _, cin, k => k [] cin
  | a :: as, bs, cin, k =>
    let b := bs.headD (.imm 0#64)
    addcOptK a b cin fun s c' =>
      addCarryK as bs.tail c' fun ss co => k (s :: ss) co

/-- Parametric `n`-limb addition with initial carry `false`. -/
def addK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (as bs : List (Arg V i64))
    (k : List (Arg V i64) → Arg V .bool → Expr V L rs) : Expr V L rs :=
  addCarryK as bs (.imm false) k

/-- Parametric `n`-limb subtraction with borrow-in `bin` and borrow-out `bout`. -/
def subBorrowK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → List (Arg V i64) → Arg V .bool →
    (List (Arg V i64) → Arg V .bool → Expr V L rs) → Expr V L rs
  | [], _, bin, k => k [] bin
  | a :: as, bs, bin, k =>
    let b := bs.headD (.imm 0#64)
    .let_ (Op.mk (.subb 64) (a, b, bin, ())) fun (d, bo, ()) =>
      subBorrowK as bs.tail (.var bo) fun ds bout => k (.var d :: ds) bout

/-- Standalone diagonal squaring expansion: `xs` -> `[lo_0, hi_0, lo_1, hi_1, ...]`. -/
def diagonalK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → (List (Arg V i64) → Expr V L rs) → Expr V L rs
  | [], k => k []
  | x :: xs, k =>
    .let_ (Op.mk (.umulw 64) (x, x, ())) fun (lo, hi, ()) =>
      diagonalK xs fun rest => k (.var lo :: .var hi :: rest)

/-- Register-pressure-optimal fused `acc + diagonal xs`: interleaves each `umulw x_i, x_i`
directly with its 2 `addc` steps so only `2` product registers are live at once. -/
def addDiagonalK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (Arg V i64) → List (Arg V i64) → Arg V .bool →
    (List (Arg V i64) → Arg V .bool → Expr V L rs) → Expr V L rs
  | _, [], cin, k => k [] cin
  | acc, x :: xs, cin, k =>
    let a0 := acc.headD (.imm 0#64)
    let a1 := acc.tail.headD (.imm 0#64)
    .let_ (Op.mk (.umulw 64) (x, x, ())) fun (lo, hi, ()) =>
      addcOptK a0 (.var lo) cin fun s0 c0 =>
        addcOptK a1 (.var hi) c0 fun s1 c1 =>
          addDiagonalK acc.tail.tail xs c1 fun rest co => k (s0 :: s1 :: rest) co

/-- Parametric branchless conditional select (`if cond then ts else es`, via `.select i64`). -/
def selectK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (cond : Arg V .bool) :
    List (Arg V i64) → List (Arg V i64) →
    (List (Arg V i64) → Expr V L rs) → Expr V L rs
  | [], _, k => k []
  | _, [], k => k []
  | t :: ts, e :: es, k =>
    .let_ (Op.mk (.select i64) (cond, t, e, ())) fun (r, ()) =>
      selectK cond ts es fun rs' => k (.var r :: rs')

/-- Parametric branchless conditional subtraction: computes `d = as - bs` (borrow `w`) via
`subBorrowK`, then selects `if w then as.take n else d.take n` via `selectK`. -/
def condSubK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (outLen : Nat) (as bs : List (Arg V i64))
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  subBorrowK as bs (.imm false) fun ds borrow =>
    selectK borrow (as.take outLen) (ds.take outLen) k

end

/-! ## Part 3. Compositional `WP.wp` & DOIT Constant-Time (`ObsSem.ct`) Theorems -/

public section

private theorem argIsZero_eq {a : Arg Val i64} (h : argIsZero a = true) :
    a.val.toNat = 0 := by
  cases a with
  | var _ => simp [argIsZero] at h
  | imm v =>
    simp only [argIsZero, beq_iff_eq] at h
    subst h; rfl

private theorem argIsFalse_eq {c : Arg Val .bool} (h : argIsFalse c = true) :
    c.val = false := by
  cases c with
  | var _ => simp [argIsFalse] at h
  | imm b => cases b <;> simp [argIsFalse] at h ⊢

theorem shl32_lshr32_split (x : BitVec 64) :
    (x <<< (32 : Nat)).toNat + 2 ^ 64 * (x >>> (32 : Nat)).toNat = 2 ^ 32 * x.toNat := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hshl : (x <<< (32 : Nat)).toNat = (x.toNat * 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hshr : (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hshl, hshr]
  omega

theorem addcOptK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : Arg Val i64 → Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ (s : Arg Val i64) (co : Arg Val .bool),
      co.val.toNat * 2 ^ 64 + s.val.toNat = a.val.toNat + b.val.toNat + c.val.toNat →
      wp Γ Q X (k s co) m) :
    wp Γ Q X (addcOptK a b c k) m := by
  unfold addcOptK
  split
  · rename_i h
    have ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp h
    refine hk a (.imm false) ?_
    rw [argIsZero_eq hb, argIsFalse_eq hc]; simp
  · split
    · rename_i h
      have ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
      refine hk b (.imm false) ?_
      rw [argIsZero_eq ha, argIsFalse_eq hc]; simp
    · exact wp_addc_mk a b c _ fun s co hco => hk (.var s) (.var co) hco

theorem addcOptK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : Arg Val i64 → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s co, wpGen ObsSem.ct Γ Q X (k s co) m tr) :
    wpGen ObsSem.ct Γ Q X (addcOptK a b c k) m tr := by
  unfold addcOptK
  split
  · exact hk _ _
  · split
    · exact hk _ _
    · dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, vals, Arg.val]
      exact ⟨rfl, hk _ _⟩

theorem prodPairK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (pp : ProdPair Val) (k : Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ lo hi : Arg Val i64,
      hi.val.toNat * 2 ^ 64 + lo.val.toNat = pp.val → wp Γ Q X (k lo hi) m) :
    wp Γ Q X (prodPairK pp k) m := by
  cases pp with
  | zero => exact hk (.imm 0#64) (.imm 0#64) (by simp [ProdPair.val])
  | mul x y =>
    exact wp_umulw_mk x y _ fun lo hi h => hk (.var lo) (.var hi) h
  | shl32 x =>
    dsimp only [prodPairK, i64]
    t_wp_unfold
    refine hk (.var (x.val <<< (32 : Nat))) (.var (x.val >>> (32 : Nat))) ?_
    have h := shl32_lshr32_split x.val
    have hlo : (Arg.var (x.val <<< (32 : Nat)) : Arg Val i64).val = x.val <<< (32 : Nat) := rfl
    have hhi : (Arg.var (x.val >>> (32 : Nat)) : Arg Val i64).val = x.val >>> (32 : Nat) := rfl
    dsimp only [ProdPair.val]
    rw [hlo, hhi]; omega

theorem prodPairK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (pp : ProdPair Val) (k : Arg Val i64 → Arg Val i64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ lo hi, wpGen ObsSem.ct Γ Q X (k lo hi) m tr) :
    wpGen ObsSem.ct Γ Q X (prodPairK pp k) m tr := by
  cases pp with
  | zero => exact hk _ _
  | mul x y =>
    dsimp only [prodPairK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, hk _ _⟩
  | shl32 x =>
    simp only [prodPairK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, hk _ _⟩

theorem productScanRawK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (acc : List (Arg Val i64)) (pps : List (ProdPair Val))
      (h : Arg Val i64) (c o : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool → Expr Val Cont rs),
      (∀ zs h' c' o',
        zs.length = pps.length →
        limbsArg zs + (h'.val.toNat + c'.val.toNat + o'.val.toNat) * 2 ^ (64 * pps.length) =
          limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
            evalPairs pps →
        wp Γ Q X (k zs h' c' o') m) →
      wp Γ Q X (productScanRawK acc pps h c o k) m
  | acc, [], h, c, o, k, hk => by
    refine hk [] h c o rfl ?_
    simp [evalPairs]
  | acc, pp :: pps, h, c, o, k, hk => by
    dsimp only [productScanRawK]
    refine prodPairK_spec pp _ fun p h1 hp => ?_
    refine addcOptK_spec (acc.headD (.imm 0#64)) h c _ fun z1 c1 hc1 => ?_
    refine addcOptK_spec z1 p o _ fun z o1 ho1 => ?_
    refine productScanRawK_spec acc.tail pps h1 c1 o1 _ fun zs hOut cOut oOut hlen hrec => ?_
    refine hk (z :: zs) hOut cOut oOut (by simp [hlen]) ?_
    have htake : limbsArg (acc.take (pps.length + 1)) =
        (acc.headD (.imm 0#64)).val.toNat + 2 ^ 64 * limbsArg (acc.tail.take pps.length) := by
      cases acc <;> simp
    have hpow : 2 ^ (64 * (pps.length + 1)) = 2 ^ 64 * 2 ^ (64 * pps.length) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    simp only [List.length_cons, limbsArg_cons, evalPairs]
    rw [htake, hpow]
    grind

theorem productScanRawK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (acc : List (Arg Val i64)) (pps : List (ProdPair Val))
      (h : Arg Val i64) (c o : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
        Expr Val (ContG LeakTrace) rs),
      (∀ zs h' c' o', wpGen ObsSem.ct Γ Q X (k zs h' c' o') m tr) →
      wpGen ObsSem.ct Γ Q X (productScanRawK acc pps h c o k) m tr
  | _, [], _, _, _, _, hk => hk _ _ _ _
  | acc, pp :: pps, h, c, o, k, hk => by
    dsimp only [productScanRawK]
    exact prodPairK_ct pp _ fun p h' =>
      addcOptK_ct _ h c _ fun z1 c' =>
        addcOptK_ct z1 p o _ fun z o' =>
          productScanRawK_ct acc.tail pps h' c' o' _ fun zs hO cO oO =>
            hk (z :: zs) hO cO oO

theorem productScanK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (acc : List (Arg Val i64)) (pps : List (ProdPair Val))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ zs top c1 c2,
      zs.length = pps.length →
      limbsArg (zs ++ [top]) + (c1.val.toNat + c2.val.toNat) * 2 ^ (64 * (pps.length + 1)) =
        limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
          evalPairs pps →
      wp Γ Q X (k zs top c1 c2) m) :
    wp Γ Q X (productScanK acc pps h c o k) m := by
  unfold productScanK
  refine productScanRawK_spec acc pps h c o _ fun zs h' c' o' hlen hraw => ?_
  refine addcOptK_spec h' (.imm 0#64) c' _ fun h1 c1 hc1 => ?_
  refine addcOptK_spec h1 (.imm 0#64) o' _ fun h2 c2 hc2 => ?_
  refine hk zs h2 c1 c2 hlen ?_
  have h1 : limbsArg (zs ++ [h2]) = limbsArg zs + 2 ^ (64 * pps.length) * h2.val.toNat := by
    rw [limbsArg_eq_limbsVal, List.map_append, limbsVal_append, List.length_map, hlen,
        ← limbsArg_eq_limbsVal]
    simp [limbsVal]
  have hpow : 2 ^ (64 * (pps.length + 1)) = 2 ^ (64 * pps.length) * 2 ^ 64 := by
    rw [Nat.mul_succ, Nat.pow_add]
  have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
  rw [h0] at hc1 hc2
  rw [h1, hpow]
  grind

theorem productScanK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (acc : List (Arg Val i64)) (pps : List (ProdPair Val))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
      Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs top c1 c2, wpGen ObsSem.ct Γ Q X (k zs top c1 c2) m tr) :
    wpGen ObsSem.ct Γ Q X (productScanK acc pps h c o k) m tr := by
  unfold productScanK
  exact productScanRawK_ct acc pps h c o _ fun zs h' c' o' =>
    addcOptK_ct h' _ c' _ fun h1 c1 =>
      addcOptK_ct h1 _ o' _ fun h2 c2 => hk zs h2 c1 c2

theorem addCarryK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (as bs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs),
      (∀ ss co,
        ss.length = as.length →
        co.val.toNat * 2 ^ (64 * as.length) + limbsArg ss =
          limbsArg as + limbsArg (bs.take as.length) + cin.val.toNat →
        wp Γ Q X (k ss co) m) →
      wp Γ Q X (addCarryK as bs cin k) m
  | [], _, cin, k, hk => hk [] cin rfl (by simp)
  | a :: as, bs, cin, k, hk => by
    dsimp only [addCarryK]
    refine addcOptK_spec a (bs.headD (.imm 0#64)) cin _ fun s c' hc' => ?_
    refine addCarryK_spec as bs.tail c' _ fun ss co hlen hrec => ?_
    refine hk (s :: ss) co (by simp [hlen]) ?_
    have htake : limbsArg (bs.take (as.length + 1)) =
        (bs.headD (.imm 0#64)).val.toNat + 2 ^ 64 * limbsArg (bs.tail.take as.length) := by
      cases bs <;> simp
    have hpow : 2 ^ (64 * (as.length + 1)) = 2 ^ 64 * 2 ^ (64 * as.length) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    simp only [List.length_cons, limbsArg_cons]
    rw [htake, hpow]
    grind

theorem addCarryK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (as bs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ss co, wpGen ObsSem.ct Γ Q X (k ss co) m tr) →
      wpGen ObsSem.ct Γ Q X (addCarryK as bs cin k) m tr
  | [], _, _, _, hk => hk _ _
  | a :: as, bs, cin, k, hk => by
    dsimp only [addCarryK]
    exact addcOptK_ct a _ cin _ fun s c' =>
      addCarryK_ct as bs.tail c' _ fun ss co => hk (s :: ss) co

theorem addK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (as bs : List (Arg Val i64))
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ ss co,
      ss.length = as.length →
      co.val.toNat * 2 ^ (64 * as.length) + limbsArg ss =
        limbsArg as + limbsArg (bs.take as.length) →
      wp Γ Q X (k ss co) m) :
    wp Γ Q X (addK as bs k) m :=
  addCarryK_spec as bs (.imm false) k fun ss co hlen h =>
    hk ss co hlen (by simpa [Arg.val] using h)

theorem addK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (as bs : List (Arg Val i64))
    (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ ss co, wpGen ObsSem.ct Γ Q X (k ss co) m tr) :
    wpGen ObsSem.ct Γ Q X (addK as bs k) m tr :=
  addCarryK_ct as bs (.imm false) k hk

theorem subBorrowK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (as bs : List (Arg Val i64)) (bin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs),
      (∀ ds bo,
        ds.length = as.length →
        limbsArg ds + limbsArg (bs.take as.length) + bin.val.toNat =
          limbsArg as + bo.val.toNat * 2 ^ (64 * as.length) →
        wp Γ Q X (k ds bo) m) →
      wp Γ Q X (subBorrowK as bs bin k) m
  | [], _, bin, k, hk => hk [] bin rfl (by simp)
  | a :: as, bs, bin, k, hk => by
    dsimp only [subBorrowK]
    refine wp_subb_mk a (bs.headD (.imm 0#64)) bin _ fun d bo hbo => ?_
    refine subBorrowK_spec as bs.tail (.var bo) _ fun ds bout hlen hrec => ?_
    refine hk (.var d :: ds) bout (by simp [hlen]) ?_
    have htake : limbsArg (bs.take (as.length + 1)) =
        (bs.headD (.imm 0#64)).val.toNat + 2 ^ 64 * limbsArg (bs.tail.take as.length) := by
      cases bs <;> simp
    have hpow : 2 ^ (64 * (as.length + 1)) = 2 ^ 64 * 2 ^ (64 * as.length) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hbo' : (Arg.var bo : Arg Val .bool).val.toNat = bo.toNat := rfl
    rw [hbo'] at hrec
    simp only [List.length_cons, limbsArg_cons]
    have hd' : (Arg.var d : Arg Val i64).val.toNat = d.toNat := rfl
    rw [hd', htake, hpow]
    grind

theorem subBorrowK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (as bs : List (Arg Val i64)) (bin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ds bo, wpGen ObsSem.ct Γ Q X (k ds bo) m tr) →
      wpGen ObsSem.ct Γ Q X (subBorrowK as bs bin k) m tr
  | [], _, _, _, hk => hk _ _
  | a :: as, bs, bin, k, hk => by
    dsimp only [subBorrowK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, subBorrowK_ct as bs.tail _ _ fun ds bo => hk (_ :: ds) bo⟩

/-- Positional value of squared limbs in base `2^128`: `∑ x_i^2 * (2^128)^i`. -/
@[expose] def diagVal : List (Arg Val i64) → Nat
  | [] => 0
  | x :: xs => x.val.toNat * x.val.toNat + 2 ^ 128 * diagVal xs

theorem diagonalK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (xs : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val Cont rs),
      (∀ ds, ds.length = 2 * xs.length → limbsArg ds = diagVal xs → wp Γ Q X (k ds) m) →
      wp Γ Q X (diagonalK xs k) m
  | [], k, hk => hk [] rfl rfl
  | x :: xs, k, hk => by
    dsimp only [diagonalK]
    refine wp_umulw_mk x x _ fun lo hi hmul => ?_
    refine diagonalK_spec xs _ fun rest hlen hval => ?_
    refine hk (.var lo :: .var hi :: rest) (by simp [hlen]; omega) ?_
    simp only [limbsArg_cons, diagVal]
    have hlo' : (Arg.var lo : Arg Val i64).val.toNat = lo.toNat := rfl
    have hhi' : (Arg.var hi : Arg Val i64).val.toNat = hi.toNat := rfl
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    rw [hlo', hhi']
    grind

theorem diagonalK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (xs : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs),
      (∀ ds, wpGen ObsSem.ct Γ Q X (k ds) m tr) →
      wpGen ObsSem.ct Γ Q X (diagonalK xs k) m tr
  | [], _, hk => hk []
  | _ :: xs, k, hk => by
    dsimp only [diagonalK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, diagonalK_ct xs _ fun rest => hk (_ :: _ :: rest)⟩

theorem addDiagonalK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} :
    ∀ (acc xs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val Cont rs),
      (∀ ss co,
        ss.length = 2 * xs.length →
        co.val.toNat * 2 ^ (128 * xs.length) + limbsArg ss =
          limbsArg (acc.take (2 * xs.length)) + diagVal xs + cin.val.toNat →
        wp Γ Q X (k ss co) m) →
      wp Γ Q X (addDiagonalK acc xs cin k) m
  | _, [], cin, k, hk => hk [] cin rfl (by simp [diagVal])
  | acc, x :: xs, cin, k, hk => by
    dsimp only [addDiagonalK]
    refine wp_umulw_mk x x _ fun lo hi hmul => ?_
    refine addcOptK_spec (acc.headD (.imm 0#64)) (.var lo) cin _ fun s0 c0 hc0 => ?_
    refine addcOptK_spec (acc.tail.headD (.imm 0#64)) (.var hi) c0 _ fun s1 c1 hc1 => ?_
    refine addDiagonalK_spec acc.tail.tail xs c1 _ fun rest co hlen hrec => ?_
    refine hk (s0 :: s1 :: rest) co (by simp [hlen]; omega) ?_
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have htake : limbsArg (acc.take (2 * (xs.length + 1))) =
        (acc.headD (.imm 0#64)).val.toNat +
          2 ^ 64 * (acc.tail.headD (.imm 0#64)).val.toNat +
          2 ^ 128 * limbsArg (acc.tail.tail.take (2 * xs.length)) := by
      rcases acc with _ | ⟨a0, _ | ⟨a1, as⟩⟩
      · simp
      · simp only [List.headD_cons, List.tail_cons, List.headD_nil]
        have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
        have h1 : ([a0] : List (Arg Val i64)).take (2 * (xs.length + 1)) = [a0] :=
          List.take_of_length_le (by simp; omega)
        rw [h1, limbsArg_cons, limbsArg_nil, h0]
        simp
      · rw [show 2 * (xs.length + 1) = (2 * xs.length + 1) + 1 by omega]
        simp only [List.take_succ_cons, limbsArg_cons, List.headD_cons, List.tail_cons]
        grind
    have hpow : 2 ^ (128 * (xs.length + 1)) = 2 ^ 128 * 2 ^ (128 * xs.length) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hlo' : (Arg.var lo : Arg Val i64).val.toNat = lo.toNat := rfl
    have hhi' : (Arg.var hi : Arg Val i64).val.toNat = hi.toNat := rfl
    rw [hlo'] at hc0; rw [hhi'] at hc1
    simp only [List.length_cons, limbsArg_cons, diagVal]
    rw [htake, hpow]
    grind

theorem addDiagonalK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (acc xs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ss co, wpGen ObsSem.ct Γ Q X (k ss co) m tr) →
      wpGen ObsSem.ct Γ Q X (addDiagonalK acc xs cin k) m tr
  | _, [], _, _, hk => hk _ _
  | acc, _ :: xs, cin, k, hk => by
    dsimp only [addDiagonalK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    refine ⟨rfl, addcOptK_ct _ _ cin _ fun s0 c0 =>
      addcOptK_ct _ _ c0 _ fun s1 c1 =>
        addDiagonalK_ct acc.tail.tail xs c1 _ fun rest co => hk (s0 :: s1 :: rest) co⟩

theorem selectK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (cond : Arg Val .bool) :
    ∀ (ts es : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val Cont rs),
      ts.length = es.length →
      (∀ zs, zs.length = ts.length →
        zs.map Arg.val = (if cond.val then ts else es).map Arg.val →
        wp Γ Q X (k zs) m) →
      wp Γ Q X (selectK cond ts es k) m
  | [], [], k, _, hk => hk [] rfl (by cases cond.val <;> rfl)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | t :: ts, e :: es, k, hlen, hk => by
    dsimp only [selectK]
    t_wp_unfold
    refine selectK_spec cond ts es _ (by simp at hlen; exact hlen) fun zs hzl hzv => ?_
    refine hk (.var (if cond.val then t.val else e.val) :: zs) (by simp [hzl]) ?_
    cases h : cond.val <;> simp [h] at hzv ⊢ <;> exact hzv

theorem selectK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (cond : Arg Val .bool) :
    ∀ (ts es : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs),
      (∀ zs, wpGen ObsSem.ct Γ Q X (k zs) m tr) →
      wpGen ObsSem.ct Γ Q X (selectK cond ts es k) m tr
  | [], _, _, hk => hk []
  | _ :: _, [], _, hk => hk []
  | _ :: ts, _ :: es, k, hk => by
    dsimp only [selectK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
      Bool.not_false]
    exact ⟨rfl, selectK_ct cond ts es _ fun zs => hk (_ :: zs)⟩

theorem condSubK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (outLen : Nat) (as bs : List (Arg Val i64))
    (hout : outLen ≤ as.length) (hbs : bs.length ≤ as.length)
    (hltB : limbsArg bs < 2 ^ (64 * outLen))
    (hltSub : limbsArg as < limbsArg bs + 2 ^ (64 * outLen))
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ zs,
      zs.length = outLen →
      limbsArg zs = (if limbsArg as < limbsArg bs then limbsArg as else limbsArg as - limbsArg bs) →
      wp Γ Q X (k zs) m) :
    wp Γ Q X (condSubK outLen as bs k) m := by
  unfold condSubK
  refine subBorrowK_spec as bs (.imm false) _ fun ds bo hdlen hsub => ?_
  have hbs_take : bs.take as.length = bs := List.take_of_length_le hbs
  have hfalse : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  rw [hfalse, Nat.add_zero, hbs_take] at hsub
  refine selectK_spec bo (as.take outLen) (ds.take outLen) k
    (by simp [List.length_take_of_le hout, List.length_take_of_le (hdlen ▸ hout)])
    fun zs hzlen hzmap => ?_
  have htake_val : ∀ (xs : List (Arg Val i64)),
      outLen ≤ xs.length → limbsArg xs < 2 ^ (64 * outLen) →
      limbsArg (xs.take outLen) = limbsArg xs := by
    intro xs hle hlt
    have happ : limbsArg xs = limbsArg (xs.take outLen) +
        2 ^ (64 * outLen) * limbsArg (xs.drop outLen) := by
      have h1 := limbsVal_append ((xs.take outLen).map Arg.val) ((xs.drop outLen).map Arg.val)
      rw [← List.map_append, List.take_append_drop, ← limbsArg_eq_limbsVal,
          ← limbsArg_eq_limbsVal, ← limbsArg_eq_limbsVal, List.length_map,
          List.length_take_of_le hle] at h1
      exact h1
    have hdrop0 : limbsArg (xs.drop outLen) = 0 :=
      drop_high_carry_eq_zero (k := limbsArg (xs.drop outLen)) (B := 2 ^ (64 * outLen))
        (s := limbsArg (xs.take outLen)) (rhs := limbsArg xs)
        (by rw [Nat.mul_comm, Nat.add_comm]; exact happ.symm) hlt
    rw [hdrop0, Nat.mul_zero, Nat.add_zero] at happ
    exact happ.symm
  have hd_lt : limbsArg ds < 2 ^ (64 * as.length) := by
    rw [limbsArg_eq_limbsVal]
    simpa [List.length_map, hdlen] using limbsVal_lt_pow (ds.map Arg.val)
  have hzs_val : limbsArg zs = limbsArg (if bo.val then as.take outLen else ds.take outLen) := by
    rw [limbsArg_eq_limbsVal, hzmap, ← limbsArg_eq_limbsVal]
  refine hk zs (by simpa [List.length_take_of_le hout] using hzlen) ?_
  rw [hzs_val]
  cases hbo : bo.val
  · rw [hbo] at hsub
    simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hsub
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hge : ¬ limbsArg as < limbsArg bs := by omega
    simp only [hge, ↓reduceIte]
    have hd_small : limbsArg ds < 2 ^ (64 * outLen) := by omega
    rw [htake_val ds (hdlen ▸ hout) hd_small]
    omega
  · rw [hbo] at hsub
    simp only [Bool.toNat_true, Nat.one_mul] at hsub
    simp only [↓reduceIte]
    have hlt : limbsArg as < limbsArg bs := by omega
    simp only [hlt, ↓reduceIte]
    have ha_small : limbsArg as < 2 ^ (64 * outLen) := Nat.lt_trans hlt hltB
    exact htake_val as hout ha_small

theorem condSubK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (outLen : Nat) (as bs : List (Arg Val i64))
    (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs, wpGen ObsSem.ct Γ Q X (k zs) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubK outLen as bs k) m tr := by
  unfold condSubK
  exact subBorrowK_ct as bs (.imm false) _ fun ds bo =>
    selectK_ct bo (as.take outLen) (ds.take outLen) k hk

end

end LeanQbe.T.Examples.FiatCrypto.WeightStream
