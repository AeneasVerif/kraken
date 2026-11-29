module

public import LeanQbe.T.Logic.FrameCalc.Std.Array
public import LeanQbe.T.Logic.MemLemmas

/-!
# `framecalc` standard module: `ArrayView`

Value-preserving little-endian view-conversion bridge between `array (t := i32)` (of even length
`2 * n`) and `array64` (of length `n`), without routing through `region` or requiring `2 ^ 64`
length bounds.

* Pure little-endian conversions: `u32PairToU64`, `u64ToU32Lo`, `u64ToU32Hi`, `packU32ToU64`,
  `unpackU64ToU32`, with round-trip, length (`@[scoped grind hom]`), indexing, and `set` lemmas.
* Exact spatial equations: `cell_i32_pair_eq_cell64`, `cell64_eq_cell_i32_pair`,
  `array_i32_eq_array64_pack`, `array64_eq_array_i32_unpack`.
* Opt-in `framecalc` bridges (`array_i32_to_array64`, `array64_to_array_i32`,
  `array_i32_of_array64`, `array64_of_array_i32`) — intentionally not registered globally as
  `@[framecalc]` so they never ping-pong or interfere with `arraySlice` repacking.
* Existential `sep` helpers (`array_i32_to_array64_sep`, `array64_to_array_i32_sep`) for
  scratch-buffer focus/unfocus proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

/-! ## Pure little-endian `u32` <-> `u64` conversions -/

/-- Pack a little-endian pair `(lo, hi)` of 32-bit words into a 64-bit word. -/
def u32PairToU64 (lo hi : BitVec 32) : BitVec 64 :=
  (hi.setWidth 64 <<< 32) ||| lo.setWidth 64

/-- Extract the low 32 bits (bytes `0..3`) of a 64-bit word. -/
def u64ToU32Lo (v : BitVec 64) : BitVec 32 :=
  v.setWidth 32

/-- Extract the high 32 bits (bytes `4..7`) of a 64-bit word. -/
def u64ToU32Hi (v : BitVec 64) : BitVec 32 :=
  (v >>> 32).setWidth 32

@[simp, scoped grind =] theorem u64ToU32Lo_u32PairToU64 (lo hi : BitVec 32) :
    u64ToU32Lo (u32PairToU64 lo hi) = lo := by
  ext i h
  simp [u64ToU32Lo, u32PairToU64]

@[simp, scoped grind =] theorem u64ToU32Hi_u32PairToU64 (lo hi : BitVec 32) :
    u64ToU32Hi (u32PairToU64 lo hi) = hi := by
  ext i h
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬(32 + i < 32) := by omega
  have h3 : i < 64 := by omega
  simp [u64ToU32Hi, u32PairToU64, h1, h2, h3, BitVec.getLsbD_eq_getElem, h]

@[simp, scoped grind =] theorem u32PairToU64_lo_hi (v : BitVec 64) :
    u32PairToU64 (u64ToU32Lo v) (u64ToU32Hi v) = v := by
  ext i h
  simp only [u32PairToU64, u64ToU32Lo, u64ToU32Hi, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth]
  by_cases hlt : i < 32
  · simp [hlt, BitVec.getLsbD_eq_getElem, h]
  · have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 32 := by omega
    simp [hlt, hge, hsub, BitVec.getLsbD_eq_getElem, h]

/-- Pack consecutive little-endian `u32` pairs into `u64` words. -/
def packU32ToU64 : List (BitVec 32) → List (BitVec 64)
  | lo :: hi :: rest => u32PairToU64 lo hi :: packU32ToU64 rest
  | _ => []

/-- Unpack `u64` words into consecutive little-endian `(lo, hi)` `u32` pairs. -/
def unpackU64ToU32 : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | v :: rest => u64ToU32Lo v :: u64ToU32Hi v :: unpackU64ToU32 rest

@[simp, scoped grind hom] theorem packU32ToU64_length :
    ∀ xs : List (BitVec 32), (packU32ToU64 xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [packU32ToU64]
  | _ :: _ :: rest => by
    simp only [packU32ToU64, List.length_cons, packU32ToU64_length rest]
    omega

@[simp, scoped grind hom] theorem unpackU64ToU32_length :
    ∀ ys : List (BitVec 64), (unpackU64ToU32 ys).length = 2 * ys.length
  | [] => rfl
  | _ :: rest => by
    simp only [unpackU64ToU32, List.length_cons, unpackU64ToU32_length rest]
    omega

@[simp, scoped grind =] theorem packU32ToU64_unpackU64ToU32 :
    ∀ ys : List (BitVec 64), packU32ToU64 (unpackU64ToU32 ys) = ys
  | [] => rfl
  | v :: rest => by
    simp only [unpackU64ToU32, packU32ToU64, u32PairToU64_lo_hi,
      packU32ToU64_unpackU64ToU32 rest]

theorem unpackU64ToU32_packU32ToU64 :
    ∀ (xs : List (BitVec 32)), xs.length % 2 = 0 → unpackU64ToU32 (packU32ToU64 xs) = xs
  | [], _ => rfl
  | [_], h => by simp at h
  | lo :: hi :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp only [packU32ToU64, unpackU64ToU32, u64ToU32Lo_u32PairToU64, u64ToU32Hi_u32PairToU64,
      unpackU64ToU32_packU32ToU64 rest hrest]

theorem packU32ToU64_getElem :
    ∀ (xs : List (BitVec 32)) (i : Nat) (hi : i < (packU32ToU64 xs).length),
      (packU32ToU64 xs)[i] =
        u32PairToU64
          (xs[2 * i]'(by rw [packU32ToU64_length] at hi; omega))
          (xs[2 * i + 1]'(by rw [packU32ToU64_length] at hi; omega))
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | lo :: hiVal :: rest, 0, _ => rfl
  | lo :: hiVal :: rest, i + 1, hi => by
    have hi' : i < (packU32ToU64 rest).length := by simpa [packU32ToU64] using hi
    have ih := packU32ToU64_getElem rest i hi'
    have h1 : 2 * (i + 1) = (2 * i) + 2 := by omega
    have h2 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    simpa [packU32ToU64, h1, h2] using ih

theorem unpackU64ToU32_getElem_even :
    ∀ (ys : List (BitVec 64)) (i : Nat) (hi : i < ys.length),
      (unpackU64ToU32 ys)[2 * i]'(by rw [unpackU64ToU32_length]; omega) = u64ToU32Lo ys[i]
  | [], _, hi => by simp at hi
  | v :: _, 0, _ => rfl
  | v :: rest, i + 1, hi => by
    have hi' : i < rest.length := by simpa using hi
    have ih := unpackU64ToU32_getElem_even rest i hi'
    have h1 : 2 * (i + 1) = (2 * i) + 2 := by omega
    simpa [unpackU64ToU32, h1] using ih

theorem unpackU64ToU32_getElem_odd :
    ∀ (ys : List (BitVec 64)) (i : Nat) (hi : i < ys.length),
      (unpackU64ToU32 ys)[2 * i + 1]'(by rw [unpackU64ToU32_length]; omega) = u64ToU32Hi ys[i]
  | [], _, hi => by simp at hi
  | v :: _, 0, _ => rfl
  | v :: rest, i + 1, hi => by
    have hi' : i < rest.length := by simpa using hi
    have ih := unpackU64ToU32_getElem_odd rest i hi'
    have h1 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    simpa [unpackU64ToU32, h1] using ih

theorem unpackU64ToU32_set :
    ∀ (ys : List (BitVec 64)) (i : Nat) (v : BitVec 64),
      unpackU64ToU32 (ys.set i v) =
        ((unpackU64ToU32 ys).set (2 * i) (u64ToU32Lo v)).set (2 * i + 1) (u64ToU32Hi v)
  | [], _, _ => rfl
  | _ :: rest, 0, v => rfl
  | y :: rest, i + 1, v => by
    have h1 : 2 * (i + 1) = (2 * i) + 2 := by omega
    simp only [List.set_cons_succ, unpackU64ToU32, h1]
    congr 2
    exact unpackU64ToU32_set rest i v

theorem packU32ToU64_set :
    ∀ (xs : List (BitVec 32)) (i : Nat) (lo hi : BitVec 32),
      packU32ToU64 ((xs.set (2 * i) lo).set (2 * i + 1) hi) =
        (packU32ToU64 xs).set i (u32PairToU64 lo hi)
  | [], _, _, _ => rfl
  | [_], 0, _, _ => rfl
  | [_], _ + 1, _, _ => rfl
  | _ :: _ :: rest, 0, _, _ => rfl
  | x0 :: x1 :: rest, i + 1, lo, hi => by
    have h1 : 2 * (i + 1) = (2 * i) + 2 := by omega
    simp only [h1, List.set_cons_succ, packU32ToU64]
    congr 1
    exact packU32ToU64_set rest i lo hi

theorem packU32ToU64_set_even :
    ∀ (xs : List (BitVec 32)) (i : Nat) (lo : BitVec 32) (hi : 2 * i + 1 < xs.length),
      packU32ToU64 (xs.set (2 * i) lo) =
        (packU32ToU64 xs).set i (u32PairToU64 lo xs[2 * i + 1])
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, 0, _, _ => rfl
  | x0 :: x1 :: rest, i + 1, lo, hi => by
    have hi' : 2 * i + 1 < rest.length := by simp at hi; omega
    have h1 : 2 * (i + 1) = (2 * i) + 2 := by omega
    have h2 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    simp only [h1, List.set_cons_succ, packU32ToU64]
    congr 1
    simpa [h2] using packU32ToU64_set_even rest i lo hi'

theorem packU32ToU64_set_odd :
    ∀ (xs : List (BitVec 32)) (i : Nat) (hiVal : BitVec 32) (hi : 2 * i + 1 < xs.length),
      packU32ToU64 (xs.set (2 * i + 1) hiVal) =
        (packU32ToU64 xs).set i (u32PairToU64 (xs[2 * i]'(by omega)) hiVal)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, 0, _, _ => rfl
  | x0 :: x1 :: rest, i + 1, hiVal, hi => by
    have hi' : 2 * i + 1 < rest.length := by simp at hi; omega
    have h1 : 2 * (i + 1) = (2 * i) + 2 := by omega
    have h2 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    simp only [h2, List.set_cons_succ, packU32ToU64]
    congr 1
    simpa [h1] using packU32ToU64_set_odd rest i hiVal hi'

theorem packU32ToU64_append :
    ∀ (xs ys : List (BitVec 32)), xs.length % 2 = 0 →
      packU32ToU64 (xs ++ ys) = packU32ToU64 xs ++ packU32ToU64 ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | lo :: hi :: rest, ys, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, packU32ToU64, packU32ToU64_append rest ys hrest]

theorem unpackU64ToU32_append :
    ∀ (xs ys : List (BitVec 64)),
      unpackU64ToU32 (xs ++ ys) = unpackU64ToU32 xs ++ unpackU64ToU32 ys
  | [], _ => rfl
  | v :: rest, ys => by
    simp only [List.cons_append, unpackU64ToU32, unpackU64ToU32_append rest ys]

/-! ## Little-endian byte splitting -/

private theorem toBytes_append_nat (a b n : Nat) :
    Int.toBytes (a + b) (n : Int) =
      Int.toBytes a (n : Int) ++ Int.toBytes b ((n / 256 ^ a : Nat) : Int) := by
  induction a generalizing n with
  | zero => simp [Int.toBytes]
  | succ a ih =>
    rw [Nat.succ_add, Int.toBytes, Int.toBytes, List.cons_append]
    congr 1
    have h1 : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by omega
    rw [h1, ih (n / 256), Nat.div_div_eq_div_mul, Nat.mul_comm 256, ← Nat.pow_succ]

private theorem toBytes_bitVec_toInt_eq_toNat (n : Nat) (b : BitVec (8 * n)) :
    Int.toBytes n b.toInt = Int.toBytes n (b.toNat : Int) := by
  rw [← Int.toBytes_emod n b.toInt, ← Int.toBytes_emod n (b.toNat : Int)]
  congr 1
  dsimp only [Int.take]
  rw [BitVec.toInt_eq_msb_cond]
  have ha : 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) < (2 ^ (8 * n) : Int) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast b.isLt⟩
  cases b.msb
  · simp [Int.emod_eq_of_lt ha.1 ha.2]
  · simp only [↓reduceIte]
    have hpow : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by push_cast; rfl
    rw [← hpow, Int.sub_emod_right, Int.emod_eq_of_lt ha.1 ha.2]

theorem toBytes8_eq_toBytes4_append (v : BitVec 64) :
    Int.toBytes 8 v.toInt =
      Int.toBytes 4 (u64ToU32Lo v).toInt ++ Int.toBytes 4 (u64ToU32Hi v).toInt := by
  rw [toBytes_bitVec_toInt_eq_toNat 8 v, toBytes_bitVec_toInt_eq_toNat 4 (u64ToU32Lo v),
    toBytes_bitVec_toInt_eq_toNat 4 (u64ToU32Hi v)]
  have hlo : ((u64ToU32Lo v).toNat : Int) = (v.toNat : Int) % (2 : Int) ^ (8 * 4) := by
    simp only [u64ToU32Lo, BitVec.toNat_setWidth]; omega
  have hhi : ((u64ToU32Hi v).toNat : Int) = ((v.toNat / 256 ^ 4 : Nat) : Int) := by
    simp only [u64ToU32Hi, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have hlt : v.toNat / 2 ^ 32 < 2 ^ 32 := by have := v.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
  rw [hlo, hhi, Int.toBytes_emod 4 (v.toNat : Int)]
  exact toBytes_append_nat 4 4 v.toNat

/-! ## Exact spatial equations (cell & array level) -/

theorem cell64_eq_cell_i32_pair (a v : BitVec 64) :
    cell64 a v =
      (cell (t := i32) a (u64ToU32Lo v) ⋆ cell (t := i32) (a + 4) (u64ToU32Hi v)) := by
  have hcell32 : ∀ (p : BitVec 64) (w : BitVec 32),
      cell (t := i32) p w = bytes p (Int.toBytes 4 w.toInt) := fun p w => by
    unfold cell bytes; dsimp only [toBits, Ty.bytes, Ty.size, i32]; rw [BitVec.setWidth_eq]
  rw [cell64_eq_bytes, hcell32, hcell32, toBytes8_eq_toBytes4_append v]
  unfold bytes
  have hfit :
      (Int.toBytes 4 (u64ToU32Lo v).toInt).length +
        (Int.toBytes 4 (u64ToU32Hi v).toInt).length ≤ 2 ^ 64 := by
    simp only [Int.toBytes_length]; decide
  rw [Mem.At_append_sep _ _ a hfit, Int.toBytes_length]
  rfl

theorem cell_i32_pair_eq_cell64 (a : BitVec 64) (lo hi : BitVec 32) :
    (cell (t := i32) a lo ⋆ cell (t := i32) (a + 4) hi) = cell64 a (u32PairToU64 lo hi) := by
  rw [cell64_eq_cell_i32_pair, u64ToU32Lo_u32PairToU64, u64ToU32Hi_u32PairToU64]

theorem array_i32_eq_array64_pack (a : BitVec 64) :
    ∀ (xs : List (BitVec 32)), xs.length % 2 = 0 →
      array (t := i32) a xs = array64 a (packU32ToU64 xs)
  | [], _ => rfl
  | [_], h => by simp at h
  | lo :: hi :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    have hstep : a + 4 + 4 = a + 8 := by rw [BitVec.add_assoc]; rfl
    change (cell (t := i32) a lo ⋆
      (cell (t := i32) (a + 4) hi ⋆ array (t := i32) (a + 4 + 4) rest)) =
      (cell64 a (u32PairToU64 lo hi) ⋆ array64 (a + 8) (packU32ToU64 rest))
    rw [← sep_assoc, cell_i32_pair_eq_cell64, hstep,
      array_i32_eq_array64_pack (a + 8) rest hrest]

theorem array64_eq_array_i32_unpack (a : BitVec 64) (ys : List (BitVec 64)) :
    array64 a ys = array (t := i32) a (unpackU64ToU32 ys) := by
  rw [array_i32_eq_array64_pack a (unpackU64ToU32 ys) (by simp), packU32ToU64_unpackU64ToU32]

/-! ## Opt-in `framecalc` directional bridges -/

/-- Opt-in `→` bridge from even-length `array (t := i32)` to `array64`
(pass via `framecalc [→ array_i32_to_array64]` or `attribute [local framecalc →]`). -/
theorem array_i32_to_array64 (a : BitVec 64) (xs : List (BitVec 32))
    (heven : xs.length % 2 = 0) (m : Mem 64) (hm : array (t := i32) a xs m) :
    array64 a (packU32ToU64 xs) m := by
  rwa [← array_i32_eq_array64_pack a xs heven]

/-- Opt-in `→` bridge from `array64` to `array (t := i32)`
(pass via `framecalc [→ array64_to_array_i32]` or `attribute [local framecalc →]`). -/
theorem array64_to_array_i32 (a : BitVec 64) (ys : List (BitVec 64))
    (m : Mem 64) (hm : array64 a ys m) :
    array (t := i32) a (unpackU64ToU32 ys) m := by
  rwa [← array64_eq_array_i32_unpack a ys]

/-- Opt-in `←` bridge building `array (t := i32)` from `array64`
(pass via `framecalc [← array_i32_of_array64]`). -/
theorem array_i32_of_array64 (a : BitVec 64) (ys : List (BitVec 64))
    (m : Mem 64) (hm : array64 a ys m) :
    array (t := i32) a (unpackU64ToU32 ys) m :=
  array64_to_array_i32 a ys m hm

/-- Opt-in `←` bridge building `array64` from even-length `array (t := i32)`
(pass via `framecalc [← array64_of_array_i32]`). -/
theorem array64_of_array_i32 (a : BitVec 64) (xs : List (BitVec 32))
    (heven : Later (xs.length % 2 = 0)) (m : Mem 64) (hm : array (t := i32) a xs m) :
    array64 a (packU32ToU64 xs) m :=
  array_i32_to_array64 a xs heven m hm

/-! ## Scratch-buffer existential `sep` helpers -/

/-- Re-alias an `array (t := i32)` of length `2 * n` under a frame `R` as an `array64` of
length `n`, with no `2 ^ 64` length bound. -/
theorem array_i32_to_array64_sep {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length = 2 * n)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ ys : List (BitVec 64), ys.length = n ∧ (array64 a ys ⋆ R) m := by
  refine ⟨packU32ToU64 xs, by rw [packU32ToU64_length, hlen]; omega, ?_⟩
  rwa [← array_i32_eq_array64_pack a xs (by omega)]

/-- Re-alias an `array64` of length `n` under a frame `R` as an `array (t := i32)` of
length `2 * n`, with no `2 ^ 64` length bound. -/
theorem array64_to_array_i32_sep {a : BitVec 64} {ys : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : ys.length = n)
    (hm : (array64 a ys ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = 2 * n ∧ (array (t := i32) a xs ⋆ R) m := by
  refine ⟨unpackU64ToU32 ys, by rw [unpackU64ToU32_length, hlen], ?_⟩
  rwa [← array64_eq_array_i32_unpack a ys]

end LeanQbe.T.FC
