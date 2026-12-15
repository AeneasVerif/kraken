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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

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
  dsimp only [u64ToU32Lo, u32PairToU64]
  simp only [BitVec.getElem_setWidth, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, h, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
    BitVec.getLsbD_eq_getElem, Nat.lt_trans h (by decide : 32 < 64)]

@[simp, scoped grind =] theorem u64ToU32Hi_u32PairToU64 (lo hi : BitVec 32) :
    u64ToU32Hi (u32PairToU64 lo hi) = hi := by
  ext i h
  have h1 : 32 + i < 64 := Nat.add_lt_add_left h 32
  have h2 : ¬(32 + i < 32) := Nat.not_lt_of_ge (Nat.le_add_right 32 i)
  have h3 : i < 64 := Nat.lt_trans h (by decide : 32 < 64)
  have hsub : 32 + i - 32 = i := Nat.add_sub_cancel_left 32 i
  dsimp only [u64ToU32Hi, u32PairToU64]
  simp only [BitVec.getElem_setWidth, BitVec.getElem_ushiftRight,
    BitVec.getLsbD_eq_getElem, h1, BitVec.getElem_or, BitVec.getElem_shiftLeft, h2, decide_false,
    Bool.not_false, Bool.true_and, hsub, h, h3, BitVec.getLsbD_of_ge lo _ (Nat.le_add_right 32 i),
    Bool.or_false]

@[simp, scoped grind =] theorem u32PairToU64_lo_hi (v : BitVec 64) :
    u32PairToU64 (u64ToU32Lo v) (u64ToU32Hi v) = v := by
  ext i h
  dsimp only [u32PairToU64, u64ToU32Lo, u64ToU32Hi]
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  by_cases hlt : i < 32
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
      BitVec.getLsbD_eq_getElem, BitVec.getElem_setWidth, h]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hlt
    have hsub : i - 32 < 32 := Nat.sub_lt_left_of_lt_add hge h
    have hadd : 32 + (i - 32) = i := Nat.add_sub_cancel' hge
    simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_eq_getElem, hsub,
      BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, hadd, h,
      BitVec.getLsbD_of_ge (v.setWidth 32) i hge, Bool.or_false]

/-- Pack consecutive little-endian `u32` pairs into `u64` words. -/
def packU32ToU64 (xs : List (BitVec 32)) : List (BitVec 64) :=
  List.foldr
    (fun x k st => Option.casesOn st (k (some x)) (fun lo => u32PairToU64 lo x :: k none))
    (fun _ => []) xs none

/-- Unpack `u64` words into consecutive little-endian `(lo, hi)` `u32` pairs. -/
def unpackU64ToU32 (ys : List (BitVec 64)) : List (BitVec 32) :=
  List.foldr (fun v acc => u64ToU32Lo v :: u64ToU32Hi v :: acc) [] ys

private theorem list_pair_ind {α : Type} {P : List α → Prop}
    (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y rest, P rest → P (x :: y :: rest)) (xs : List α) : P xs := by
  suffices h : ∀ n (l : List α), l.length ≤ n → P l from h xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => exact h0
    | cons _ _ => exact absurd hl (Nat.not_succ_le_zero _)
  | succ n ih =>
    intro l hl
    cases l with
    | nil => exact h0
    | cons x rest =>
      cases rest with
      | nil => exact h1 x
      | cons y tail =>
        exact h2 x y tail (ih tail (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hl)))

private theorem mod_two_of_cons_cons {α : Type} {x y : α} {rest : List α}
    (h : (x :: y :: rest).length % 2 = 0) : rest.length % 2 = 0 := by
  change (rest.length + 2) % 2 = 0 at h
  rwa [Nat.add_mod_right] at h

@[simp, scoped grind hom] theorem packU32ToU64_length :
    ∀ xs : List (BitVec 32), (packU32ToU64 xs).length = xs.length / 2 :=
  list_pair_ind rfl (fun _ => (Nat.div_eq_of_lt Nat.one_lt_two).symm) fun _ _ rest ih => by
    change (packU32ToU64 rest).length + 1 = (rest.length + 2) / 2
    rw [ih, Nat.add_div_right _ Nat.zero_lt_two]

@[simp, scoped grind hom] theorem unpackU64ToU32_length :
    ∀ ys : List (BitVec 64), (unpackU64ToU32 ys).length = 2 * ys.length := by
  intro ys
  induction ys with
  | nil => rfl
  | cons _ rest ih =>
    change (unpackU64ToU32 rest).length + 2 = 2 * (rest.length + 1)
    rw [ih, Nat.mul_succ]

@[simp, scoped grind =] theorem packU32ToU64_unpackU64ToU32 :
    ∀ ys : List (BitVec 64), packU32ToU64 (unpackU64ToU32 ys) = ys := by
  intro ys
  induction ys with
  | nil => rfl
  | cons v rest ih =>
    change u32PairToU64 (u64ToU32Lo v) (u64ToU32Hi v) :: packU32ToU64 (unpackU64ToU32 rest) =
      v :: rest
    rw [u32PairToU64_lo_hi, ih]

theorem unpackU64ToU32_packU32ToU64 :
    ∀ (xs : List (BitVec 32)), xs.length % 2 = 0 → unpackU64ToU32 (packU32ToU64 xs) = xs :=
  list_pair_ind (fun _ => rfl) (fun _ h => absurd h Nat.one_ne_zero) fun lo hi rest ih h => by
    change u64ToU32Lo (u32PairToU64 lo hi) :: u64ToU32Hi (u32PairToU64 lo hi) ::
      unpackU64ToU32 (packU32ToU64 rest) = lo :: hi :: rest
    rw [u64ToU32Lo_u32PairToU64, u64ToU32Hi_u32PairToU64, ih (mod_two_of_cons_cons h)]

theorem packU32ToU64_getElem :
    ∀ (xs : List (BitVec 32)) (i : Nat) (hi : i < (packU32ToU64 xs).length),
      (packU32ToU64 xs)[i] =
        u32PairToU64
          (xs[2 * i]'(Nat.lt_of_succ_lt (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 i).symm)
            (Nat.le_trans (Nat.mul_le_mul_left 2 (packU32ToU64_length xs ▸ hi))
              (Nat.mul_div_le xs.length 2)))))
          (xs[2 * i + 1]'(Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 i).symm)
            (Nat.le_trans (Nat.mul_le_mul_left 2 (packU32ToU64_length xs ▸ hi))
              (Nat.mul_div_le xs.length 2)))) :=
  list_pair_ind
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ hi => absurd hi (Nat.not_lt_zero _))
    fun _ _ _ ih i hi => by
      cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem unpackU64ToU32_getElem_even :
    ∀ (ys : List (BitVec 64)) (i : Nat) (hi : i < ys.length),
      (unpackU64ToU32 ys)[2 * i]'(unpackU64ToU32_length ys ▸
        Nat.mul_lt_mul_of_pos_left hi Nat.zero_lt_two) = u64ToU32Lo ys[i] := by
  intro ys
  induction ys with
  | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons _ _ ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem unpackU64ToU32_getElem_odd :
    ∀ (ys : List (BitVec 64)) (i : Nat) (hi : i < ys.length),
      (unpackU64ToU32 ys)[2 * i + 1]'(unpackU64ToU32_length ys ▸
        Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 i).symm) (Nat.mul_le_mul_left 2 hi)) =
        u64ToU32Hi ys[i] := by
  intro ys
  induction ys with
  | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons _ _ ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem unpackU64ToU32_set :
    ∀ (ys : List (BitVec 64)) (i : Nat) (v : BitVec 64),
      unpackU64ToU32 (ys.set i v) =
        ((unpackU64ToU32 ys).set (2 * i) (u64ToU32Lo v)).set (2 * i + 1) (u64ToU32Hi v) := by
  intro ys
  induction ys with
  | nil => intro _ _; rfl
  | cons y rest ih =>
    intro i v
    cases i with
    | zero => rfl
    | succ i =>
      exact congrArg (fun tl => u64ToU32Lo y :: u64ToU32Hi y :: tl) (ih i v)

theorem packU32ToU64_set :
    ∀ (xs : List (BitVec 32)) (i : Nat) (lo hi : BitVec 32),
      packU32ToU64 ((xs.set (2 * i) lo).set (2 * i + 1) hi) =
        (packU32ToU64 xs).set i (u32PairToU64 lo hi) :=
  list_pair_ind
    (fun _ _ _ => rfl)
    (fun _ i _ _ => by cases i <;> rfl)
    fun x0 x1 _ ih i lo hi => by
      cases i with
      | zero => rfl
      | succ i => exact congrArg (u32PairToU64 x0 x1 :: ·) (ih i lo hi)

theorem packU32ToU64_set_even :
    ∀ (xs : List (BitVec 32)) (i : Nat) (lo : BitVec 32) (hi : 2 * i + 1 < xs.length),
      packU32ToU64 (xs.set (2 * i) lo) =
        (packU32ToU64 xs).set i (u32PairToU64 lo xs[2 * i + 1]) :=
  list_pair_ind
    (fun _ _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ _ hi => absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _))))
    fun x0 x1 _ ih i lo hi => by
      cases i with
      | zero => rfl
      | succ i =>
        exact congrArg (u32PairToU64 x0 x1 :: ·)
          (ih i lo (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

theorem packU32ToU64_set_odd :
    ∀ (xs : List (BitVec 32)) (i : Nat) (hiVal : BitVec 32) (hi : 2 * i + 1 < xs.length),
      packU32ToU64 (xs.set (2 * i + 1) hiVal) =
        (packU32ToU64 xs).set i (u32PairToU64 (xs[2 * i]'(Nat.lt_of_succ_lt hi)) hiVal) :=
  list_pair_ind
    (fun _ _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ _ hi => absurd hi (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _))))
    fun x0 x1 _ ih i hiVal hi => by
      cases i with
      | zero => rfl
      | succ i =>
        exact congrArg (u32PairToU64 x0 x1 :: ·)
          (ih i hiVal (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

theorem packU32ToU64_append :
    ∀ (xs ys : List (BitVec 32)), xs.length % 2 = 0 →
      packU32ToU64 (xs ++ ys) = packU32ToU64 xs ++ packU32ToU64 ys :=
  list_pair_ind (fun _ _ => rfl) (fun _ _ h => absurd h Nat.one_ne_zero)
    fun lo hi rest ih ys h => by
      change u32PairToU64 lo hi :: packU32ToU64 (rest ++ ys) =
        u32PairToU64 lo hi :: (packU32ToU64 rest ++ packU32ToU64 ys)
      rw [ih ys (mod_two_of_cons_cons h)]

theorem unpackU64ToU32_append :
    ∀ (xs ys : List (BitVec 64)),
      unpackU64ToU32 (xs ++ ys) = unpackU64ToU32 xs ++ unpackU64ToU32 ys := by
  intro xs ys
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    change u64ToU32Lo v :: u64ToU32Hi v :: unpackU64ToU32 (rest ++ ys) =
      u64ToU32Lo v :: u64ToU32Hi v :: (unpackU64ToU32 rest ++ unpackU64ToU32 ys)
    rw [ih]

/-! ## Little-endian byte splitting -/

private theorem toBytes_append_nat (a b n : Nat) :
    Int.toBytes (a + b) (n : Int) =
      Int.toBytes a (n : Int) ++ Int.toBytes b ((n / 256 ^ a : Nat) : Int) := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change ((n : Int).take 8).toNat.toUInt8 :: Int.toBytes (a + b) ((n : Int) / 256) =
      ((n : Int).take 8).toNat.toUInt8 ::
        (Int.toBytes a ((n : Int) / 256) ++ Int.toBytes b ((n / 256 ^ (a + 1) : Nat) : Int))
    congr 1
    have h1 : (n : Int) / 256 = ((n / 256 : Nat) : Int) := (Int.natCast_ediv n 256).symm
    rw [h1, ih (n / 256), Nat.div_div_eq_div_mul, Nat.mul_comm 256, ← Nat.pow_succ]

private theorem toBytes_bitVec_toInt_eq_toNat (n : Nat) (b : BitVec (8 * n)) :
    Int.toBytes n b.toInt = Int.toBytes n (b.toNat : Int) := by
  rw [← Int.toBytes_emod n b.toInt, ← Int.toBytes_emod n (b.toNat : Int)]
  congr 1
  dsimp only [Int.take]
  rw [BitVec.toInt_eq_msb_cond]
  have hpow : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) :=
    (Int.natCast_pow 2 (8 * n)).symm
  have ha1 : 0 ≤ (b.toNat : Int) := Int.natCast_nonneg _
  have ha2 : (b.toNat : Int) < (2 : Int) ^ (8 * n) := hpow ▸ Int.ofNat_lt.mpr b.isLt
  cases b.msb
  · rw [ite_eq_right Bool.false_ne_true, Int.emod_eq_of_lt ha1 ha2]
  · rw [ite_eq_left rfl, ← hpow, Int.sub_emod_right, Int.emod_eq_of_lt ha1 ha2]

theorem toBytes8_eq_toBytes4_append (v : BitVec 64) :
    Int.toBytes 8 v.toInt =
      Int.toBytes 4 (u64ToU32Lo v).toInt ++ Int.toBytes 4 (u64ToU32Hi v).toInt := by
  rw [toBytes_bitVec_toInt_eq_toNat 8 v, toBytes_bitVec_toInt_eq_toNat 4 (u64ToU32Lo v),
    toBytes_bitVec_toInt_eq_toNat 4 (u64ToU32Hi v)]
  have hlo : ((u64ToU32Lo v).toNat : Int) = (v.toNat : Int) % (2 : Int) ^ (8 * 4) := by
    dsimp only [u64ToU32Lo]; rw [BitVec.toNat_setWidth, Int.natCast_emod, Int.natCast_pow]; rfl
  have hhi : ((u64ToU32Hi v).toNat : Int) = ((v.toNat / 256 ^ 4 : Nat) : Int) := by
    dsimp only [u64ToU32Hi]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : v.toNat / 2 ^ 32 < 2 ^ 32 :=
      Nat.div_lt_of_lt_mul (show v.toNat < 2 ^ 32 * 2 ^ 32 from v.isLt)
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
    rw [Int.toBytes_length, Int.toBytes_length]; decide
  rw [Mem.At_append_sep _ _ a hfit, Int.toBytes_length]
  rfl

theorem cell_i32_pair_eq_cell64 (a : BitVec 64) (lo hi : BitVec 32) :
    (cell (t := i32) a lo ⋆ cell (t := i32) (a + 4) hi) = cell64 a (u32PairToU64 lo hi) := by
  rw [cell64_eq_cell_i32_pair, u64ToU32Lo_u32PairToU64, u64ToU32Hi_u32PairToU64]

theorem array_i32_eq_array64_pack (a : BitVec 64) :
    ∀ (xs : List (BitVec 32)), xs.length % 2 = 0 →
      array (t := i32) a xs = array64 a (packU32ToU64 xs) := fun xs =>
  list_pair_ind
    (P := fun xs => ∀ a : BitVec 64, xs.length % 2 = 0 →
      array (t := i32) a xs = array64 a (packU32ToU64 xs))
    (fun _ _ => rfl)
    (fun _ _ h => absurd h Nat.one_ne_zero)
    (fun lo hi rest ih a h => by
      have hstep : a + 4 + 4 = a + 8 := by rw [BitVec.add_assoc]; rfl
      change (cell (t := i32) a lo ⋆
        (cell (t := i32) (a + 4) hi ⋆ array (t := i32) (a + 4 + 4) rest)) =
        (cell64 a (u32PairToU64 lo hi) ⋆ array64 (a + 8) (packU32ToU64 rest))
      rw [← sep_assoc, cell_i32_pair_eq_cell64, hstep, ih (a + 8) (mod_two_of_cons_cons h)])
    xs a

theorem array64_eq_array_i32_unpack (a : BitVec 64) (ys : List (BitVec 64)) :
    array64 a ys = array (t := i32) a (unpackU64ToU32 ys) := by
  rw [array_i32_eq_array64_pack a (unpackU64ToU32 ys)
    (unpackU64ToU32_length ys ▸ Nat.mul_mod_right 2 ys.length), packU32ToU64_unpackU64ToU32]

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
  refine ⟨packU32ToU64 xs, ?_, ?_⟩
  · rw [packU32ToU64_length, hlen, Nat.mul_div_cancel_left n Nat.zero_lt_two]
  · rwa [← array_i32_eq_array64_pack a xs (hlen ▸ Nat.mul_mod_right 2 n)]

/-- Re-alias an `array64` of length `n` under a frame `R` as an `array (t := i32)` of
length `2 * n`, with no `2 ^ 64` length bound. -/
theorem array64_to_array_i32_sep {a : BitVec 64} {ys : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : ys.length = n)
    (hm : (array64 a ys ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = 2 * n ∧ (array (t := i32) a xs ⋆ R) m := by
  refine ⟨unpackU64ToU32 ys, by rw [unpackU64ToU32_length, hlen], ?_⟩
  rwa [← array64_eq_array_i32_unpack a ys]

end LeanQbe.T.FC
