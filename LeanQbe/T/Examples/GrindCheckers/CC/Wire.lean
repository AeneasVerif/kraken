/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Logic.Bytes

/-!
# `GrindCheckers.CC.Wire`: `CC01` Binary Wire Format & Multi-Sorted Kernel Denotation

Binary format (`u32` little-endian words) and linear-time kernel denotations for multi-sorted
first-order & curried congruence closure (`CC1`):

* Header (`6 × u32` = 24 B):
  `[magic = 0x31304343 ('CC01'), n_nodes, n_eqs, n_diseqs, goal_lhs, goal_rhs]`.
* Node table (`n_nodes × 4 × u32`): topologically ordered bottom-up term DAG nodes `0 .. n_nodes-1`:
  `[tag, sym_id, arg0, arg1]` where `tag = 0` (`ATOM`), `tag = 1` (`APP1`, `arg0 < i`),
  `tag = 2` (`APP2`, `arg0, arg1 < i`).
* Equality stream (`n_eqs × 2 × u32`): pairs `(u_k, v_k)` asserting `⟦u_k⟧ = ⟦v_k⟧`.
* Disequality stream (`n_diseqs × 2 × u32`): pairs `(dl_j, dr_j)` asserting `⟦dl_j⟧ ≠ ⟦dr_j⟧`.
  When `n_diseqs = 0`, returning `1` certifies `⟦goal_lhs⟧ = ⟦goal_rhs⟧`; when `n_diseqs > 0`,
  returning `1` certifies `False` (refuting the disequality conjunction).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native

universe u

/-! ## 1. 32-Bit Word Streams & Byte-Buffer Bridges -/

/-- Little-endian ASCII `'CC01'` (`0x31304343`). -/
def ccMagic : Nat := 0x31304343

/-- Low 32-bit word of a `Nat` stream. -/
abbrev w32 (s : Nat) : Nat := Nat.land s 4294967295

/-- Advance a `Nat` stream by one 32-bit word. -/
abbrev drop32 (s : Nat) : Nat := Nat.shiftRight s 32

/-- Little-endian `Nat` value of a list of 32-bit words. -/
def stream32 : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 4294967296 * stream32 ws

private theorem pow32_succ (k : Nat) : 2 ^ (32 * (k + 1)) = 4294967296 * 2 ^ (32 * k) := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]

theorem stream32_lt (ws : List (BitVec 32)) : stream32 ws < 2 ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [stream32]
  | cons w rest ih =>
    simp only [stream32, List.length_cons, pow32_succ]
    have hw := w.isLt
    omega

theorem w32_add_mul32 (a b : Nat) (ha : a < 4294967296) :
    w32 (a + 4294967296 * b) = a := by
  change (a + 4294967296 * b) &&& (2 ^ 32 - 1) = a
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem drop32_add_mul32 (a b : Nat) (ha : a < 4294967296) :
    drop32 (a + 4294967296 * b) = b := by
  change (a + 4294967296 * b) >>> 32 = b
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem shiftRight_stream32_add (ws : List (BitVec 32)) (extra k : Nat) (hk : k ≤ ws.length) :
    Nat.shiftRight (stream32 ws + 2 ^ (32 * ws.length) * extra) (32 * k) =
      stream32 (ws.drop k) + 2 ^ (32 * (ws.length - k)) * extra := by
  induction k generalizing ws with
  | zero => simp
  | succ k ih =>
    cases ws with
    | nil => simp at hk
    | cons w rest =>
      have hk' : k ≤ rest.length := by simpa using hk
      have hhead : stream32 (w :: rest) + 2 ^ (32 * (w :: rest).length) * extra =
          w.toNat + 4294967296 * (stream32 rest + 2 ^ (32 * rest.length) * extra) := by
        simp only [stream32, List.length_cons, pow32_succ]
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      have hsh : 32 * (k + 1) = 32 + 32 * k := by omega
      change (stream32 (w :: rest) + 2 ^ (32 * (w :: rest).length) * extra) >>> (32 * (k + 1)) = _
      rw [hhead, hsh, Nat.shiftRight_add]
      change Nat.shiftRight (drop32 _) (32 * k) = _
      rw [drop32_add_mul32 _ _ w.isLt, ih rest hk']
      simp

theorem w32_shiftRight_stream32 (ws : List (BitVec 32)) (extra idx : Nat) (hi : idx < ws.length) :
    w32 (Nat.shiftRight (stream32 ws + 2 ^ (32 * ws.length) * extra) (32 * idx)) =
      (ws[idx]).toNat := by
  rw [shiftRight_stream32_add ws extra idx (Nat.le_of_lt hi)]
  have hdrop := List.drop_eq_getElem_cons hi
  rw [hdrop]
  have hlen : ws.length - idx = ((ws.drop (idx + 1)).length + 1) := by
    rw [List.length_drop]; omega
  rw [hlen, pow32_succ]
  simp only [stream32]
  rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
  exact w32_add_mul32 _ _ ws[idx].isLt

private theorem int_ofBytes_eq_littleEndian (bs : List UInt8) :
    Int.ofBytes bs = (littleEndian bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Int.ofBytes_cons, ih, littleEndian]
    omega

private theorem toBytes4_ofInt32_eq (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod 4, ← Int.toBytes_emod 4 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 32 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 32 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

private theorem bv32_toInt_take32 (w : BitVec 32) :
    (w.toInt).take 32 = (w.toNat : Int) := by
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hw := w.isLt
  cases w.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · simp only [↓reduceIte]
    have hsub : ((w.toNat : Int) - 4294967296) % 4294967296 = (w.toNat : Int) % 4294967296 :=
      Int.sub_emod_right _ _
    change ((w.toNat : Int) - 4294967296) % 4294967296 = _
    rw [hsub]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem littleEndian_toBytes4 (w : BitVec 32) :
    littleEndian (Int.toBytes 4 w.toInt) = w.toNat := by
  have h := ofBytes_toBytes 4 w.toInt
  rw [int_ofBytes_eq_littleEndian, show 8 * 4 = 32 from rfl, bv32_toInt_take32] at h
  exact Int.ofNat.inj h

/-- Every byte list of length `4 * k` decodes to `k` little-endian `BitVec 32` words. -/
theorem exists_words32 :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 4 * k → ∃ ws : List (BitVec 32), ws.length = k ∧ bytesOf (t := i32) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h4 : 4 ≤ bs.length := by omega
    have hlen1 : (bs.take 4).length = 4 := List.length_take_of_le h4
    have hlen2 : (bs.drop 4).length = 4 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words32 k (bs.drop 4) hlen2
    refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.take 4)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes (bs.take 4))).toInt ++
      bytesOf (t := i32) ws = bs
    rw [hbw, toBytes4_ofInt32_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 4)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 4 bs

/-- An `array (t := i32)` of 32-bit words is spatially equal to its `bytesOf` buffer. -/
theorem array32_eq_bytes (p : BitVec 64) (ws : List (BitVec 32))
    (h : 4 * ws.length ≤ 2 ^ 64) : array (t := i32) p ws = bytes p (bytesOf (t := i32) ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    exact (array_eq_bytesOf (t := i32) p ws h hm).symm
  · intro hm
    rw [← hm]
    exact array_bytes (t := i32) p ws h

/-- Little-endian `Nat` value of `bytesOf (t := i32) ws` equals `stream32 ws`. -/
theorem littleEndian_bytesOf32_eq_stream32 (ws : List (BitVec 32)) :
    littleEndian (bytesOf (t := i32) ws) = stream32 ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hcons : bytesOf (t := i32) (w :: rest) =
        Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest := rfl
    rw [hcons, littleEndian_append, Int.toBytes_length, littleEndian_toBytes4, ih]
    rfl

/-- Any `b : SizedBytes` whose decoded byte list is `bytesOf (t := i32) ws` satisfies
`b.n = stream32 ws + 2 ^ (32 * ws.length) * (b.n / 2 ^ (8 * b.len))`. -/
theorem sizedBytes_eq_stream32_add (b : SizedBytes) (ws : List (BitVec 32))
    (hbs : bytesOf (t := i32) ws = b.toList) :
    b.n = stream32 ws + 2 ^ (32 * ws.length) * (b.n / 2 ^ (8 * b.len)) := by
  have hlen : b.len = 4 * ws.length := by
    have h1 := congrArg List.length hbs
    have h2 : (bytesOf (t := i32) ws).length = 4 * ws.length := by
      simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) ws
    rw [h2, SizedBytes.toList_length] at h1
    exact h1.symm
  have hle : b.toNat = stream32 ws := by
    rw [← SizedBytes.littleEndian_toList, ← hbs, littleEndian_bytesOf32_eq_stream32]
  have hdm := Nat.div_add_mod b.n (2 ^ (8 * b.len))
  change _ = b.n at hdm
  have h8 : 8 * b.len = 32 * ws.length := by omega
  unfold SizedBytes.toNat at hle
  rw [hle, h8] at hdm
  rw [h8]
  omega

/-! ## 2. Persistent Binary Trie (`O(log N)` Kernel Table) -/

/-- Persistent radix-2 map indexed by `Nat` via LSB-first bit decomposition. -/
inductive BinTrie (α : Type u) where
  | empty : BinTrie α
  | node : α → BinTrie α → BinTrie α → BinTrie α

/-- Look up index `i` in `BinTrie`, returning `dflt` on `.empty`. -/
noncomputable def BinTrie.getK {α : Type u} (dflt : α) : BinTrie α → Nat → α
  | .empty, _ => dflt
  | .node w l r, i =>
    match Nat.beq i 0 with
    | true => w
    | false =>
      match Nat.beq (Nat.land i 1) 0 with
      | true => getK dflt l (Nat.shiftRight i 1)
      | false => getK dflt r (Nat.shiftRight i 1)

/-- Depth-bounded insertion into `BinTrie` (`Nat.rec`, lazy in `d`). -/
noncomputable def BinTrie.setAuxK {α : Type u} (dflt v : α)
    (d i : Nat) (t : BinTrie α) : BinTrie α :=
  Nat.rec
    (fun _ t => t)
    (fun _ ih i t =>
      Bool.rec
        (Bool.rec
          (match t with
           | .empty => .node dflt .empty (ih (Nat.shiftRight i 1) .empty)
           | .node w l r => .node w l (ih (Nat.shiftRight i 1) r))
          (match t with
           | .empty => .node dflt (ih (Nat.shiftRight i 1) .empty) .empty
           | .node w l r => .node w (ih (Nat.shiftRight i 1) l) r)
          (Nat.beq (Nat.land i 1) 0))
        (match t with
         | .empty => .node v .empty .empty
         | .node _ l r => .node v l r)
        (Nat.beq i 0))
    d i t

/-- Insert `v` at any `u32` index `i < 2^32` in `BinTrie`. -/
noncomputable def BinTrie.setK {α : Type u} (dflt v : α) (i : Nat) (t : BinTrie α) :
    BinTrie α :=
  BinTrie.setAuxK dflt v 33 i t

private theorem land1_eq_mod2 (n : Nat) : Nat.land n 1 = n % 2 := by
  change n &&& (2 ^ 1 - 1) = n % 2
  exact Nat.and_two_pow_sub_one_eq_mod n 1

private theorem shr1_eq_div2 (n : Nat) : Nat.shiftRight n 1 = n / 2 := by
  change n >>> 1 = n / 2
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

private theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h heq; subst heq; simp at h
  · intro hne
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne

private theorem getK_empty {α : Type u} (dflt : α) (j : Nat) :
    BinTrie.getK dflt .empty j = dflt := rfl

private theorem getK_node_zero {α : Type u} (dflt w : α) (l r : BinTrie α) :
    BinTrie.getK dflt (.node w l r) 0 = w := rfl

private theorem getK_node_even {α : Type u} (dflt w : α) (l r : BinTrie α) {j : Nat}
    (hj : j ≠ 0) (heven : j % 2 = 0) :
    BinTrie.getK dflt (.node w l r) j = BinTrie.getK dflt l (j / 2) := by
  have hb0 : Nat.beq j 0 = false := (nat_beq_false_iff j 0).mpr hj
  have hb1 : Nat.beq (Nat.land j 1) 0 = true := by
    rw [nat_beq_true_iff, land1_eq_mod2]; exact heven
  simp only [BinTrie.getK, hb0, hb1, shr1_eq_div2]

private theorem getK_node_odd {α : Type u} (dflt w : α) (l r : BinTrie α) {j : Nat}
    (hj : j ≠ 0) (hodd : j % 2 = 1) :
    BinTrie.getK dflt (.node w l r) j = BinTrie.getK dflt r (j / 2) := by
  have hb0 : Nat.beq j 0 = false := (nat_beq_false_iff j 0).mpr hj
  have hb1 : Nat.beq (Nat.land j 1) 0 = false := by
    rw [nat_beq_false_iff, land1_eq_mod2]; omega
  simp only [BinTrie.getK, hb0, hb1, shr1_eq_div2]

private theorem getK_node_split {α : Type u} (dflt w : α) (l r : BinTrie α) (j : Nat) :
    BinTrie.getK dflt (.node w l r) j =
      if j = 0 then w
      else if j % 2 = 0 then BinTrie.getK dflt l (j / 2)
      else BinTrie.getK dflt r (j / 2) := by
  by_cases hj : j = 0
  · subst hj; rfl
  · by_cases hev : j % 2 = 0
    · simp [hj, hev, getK_node_even dflt w l r hj hev]
    · have hodd : j % 2 = 1 := by omega
      simp [hj, hev, getK_node_odd dflt w l r hj hodd]

private theorem setAuxK_succ_zero {α : Type u} (dflt v : α) (d : Nat) (t : BinTrie α) :
    BinTrie.setAuxK dflt v (d + 1) 0 t =
      match t with
      | .empty => .node v .empty .empty
      | .node _ l r => .node v l r := rfl

private theorem setAuxK_succ_even {α : Type u} (dflt v : α) (d i : Nat) (t : BinTrie α)
    (hi : i ≠ 0) (hev : i % 2 = 0) :
    BinTrie.setAuxK dflt v (d + 1) i t =
      match t with
      | .empty => .node dflt (BinTrie.setAuxK dflt v d (i / 2) .empty) .empty
      | .node w l r => .node w (BinTrie.setAuxK dflt v d (i / 2) l) r := by
  have hb0 : Nat.beq i 0 = false := (nat_beq_false_iff i 0).mpr hi
  have hb1 : Nat.beq (Nat.land i 1) 0 = true := by
    rw [nat_beq_true_iff, land1_eq_mod2]; exact hev
  dsimp only [BinTrie.setAuxK]
  rw [hb0, hb1, shr1_eq_div2]

private theorem setAuxK_succ_odd {α : Type u} (dflt v : α) (d i : Nat) (t : BinTrie α)
    (hi : i ≠ 0) (hodd : i % 2 = 1) :
    BinTrie.setAuxK dflt v (d + 1) i t =
      match t with
      | .empty => .node dflt .empty (BinTrie.setAuxK dflt v d (i / 2) .empty)
      | .node w l r => .node w l (BinTrie.setAuxK dflt v d (i / 2) r) := by
  have hb0 : Nat.beq i 0 = false := (nat_beq_false_iff i 0).mpr hi
  have hb1 : Nat.beq (Nat.land i 1) 0 = false := by
    rw [nat_beq_false_iff, land1_eq_mod2]; omega
  dsimp only [BinTrie.setAuxK]
  rw [hb0, hb1, shr1_eq_div2]

theorem BinTrie.getK_setAuxK {α : Type u} (dflt v : α) :
    ∀ (d i j : Nat) (t : BinTrie α),
      1 ≤ d → i < 2 ^ (d - 1) →
      (BinTrie.setAuxK dflt v d i t).getK dflt j = if j = i then v else t.getK dflt j
  | 0, _, _, _, hd, _ => by omega
  | d + 1, i, j, t, _, hi => by
    by_cases hi0 : i = 0
    · subst hi0
      rw [setAuxK_succ_zero]
      cases t with
      | empty =>
        rw [getK_node_split, getK_empty]
        by_cases hj : j = 0 <;> simp [hj, getK_empty]
      | node w l r =>
        rw [getK_node_split, getK_node_split]
        by_cases hj : j = 0 <;> simp [hj]
    · cases d with
      | zero => simp at hi; omega
      | succ m =>
        have hiDiv : i / 2 < 2 ^ ((m + 1) - 1) := by
          rw [Nat.add_sub_cancel]
          have hi' : i < 2 ^ (m + 1) := by simpa using hi
          rw [Nat.pow_succ, Nat.mul_comm] at hi'
          omega
        by_cases hev : i % 2 = 0
        · rw [setAuxK_succ_even dflt v (m + 1) i t hi0 hev]
          cases t with
          | empty =>
            rw [getK_node_split, getK_empty]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0, getK_empty]
            · by_cases hjev : j % 2 = 0
              · have ih := BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2)
                  .empty (by omega) hiDiv
                rw [getK_empty] at ih
                rw [ih]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · have hdivNe : j / 2 ≠ i / 2 := by omega
                  simp [hj0, hjev, hji, hdivNe, getK_empty]
              · have hne : j ≠ i := by omega
                simp [hj0, hjev, getK_empty, hne]
          | node w l r =>
            rw [getK_node_split, getK_node_split]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0]
            · by_cases hjev : j % 2 = 0
              · have ih := BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2)
                  l (by omega) hiDiv
                rw [ih]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · have hdivNe : j / 2 ≠ i / 2 := by omega
                  simp [hj0, hjev, hji, hdivNe]
              · have hne : j ≠ i := by omega
                simp [hj0, hjev, hne]
        · have hodd : i % 2 = 1 := by omega
          rw [setAuxK_succ_odd dflt v (m + 1) i t hi0 hodd]
          cases t with
          | empty =>
            rw [getK_node_split, getK_empty]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0, getK_empty]
            · by_cases hjev : j % 2 = 0
              · have hne : j ≠ i := by omega
                simp [hj0, hjev, getK_empty, hne]
              · have ih := BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2)
                  .empty (by omega) hiDiv
                rw [getK_empty] at ih
                rw [ih]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · have hdivNe : j / 2 ≠ i / 2 := by omega
                  simp [hj0, hjev, hji, hdivNe, getK_empty]
          | node w l r =>
            rw [getK_node_split, getK_node_split]
            by_cases hj0 : j = 0
            · simp [hj0, Ne.symm hi0]
            · by_cases hjev : j % 2 = 0
              · have hne : j ≠ i := by omega
                simp [hj0, hjev, hne]
              · have ih := BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2)
                  r (by omega) hiDiv
                rw [ih]
                by_cases hji : j = i
                · subst hji; simp [hi0, hev]
                · have hdivNe : j / 2 ≠ i / 2 := by omega
                  simp [hj0, hjev, hji, hdivNe]

theorem BinTrie.getK_setK {α : Type u} (dflt v : α) {i : Nat} (hi : i < 2 ^ 32)
    (j : Nat) (t : BinTrie α) :
    (BinTrie.setK dflt v i t).getK dflt j = if j = i then v else t.getK dflt j :=
  BinTrie.getK_setAuxK dflt v 33 i j t (by decide) hi

/-! ## 3. Multi-Sorted Signature & `CC01` Kernel Denotations -/

/-- Typed function-symbol entry over sort family `Sorts : Nat → Type u`. -/
structure FunEntry (Sorts : Nat → Type u) where
  s0 : Nat
  s1 : Nat
  cod : Nat
  fn1 : Sorts s0 → Sorts cod
  fn2 : Sorts s0 → Sorts s1 → Sorts cod

/-- Multi-sorted congruence-closure interpretation context. -/
structure Context (Sorts : Nat → Type u) where
  atoms : Lean.RArray (Σ s : Nat, Sorts s)
  funs  : Lean.RArray (FunEntry Sorts)

/-- Header word 0: magic (`0x31304343`). -/
abbrev probMagicK (prob : Nat) : Nat := w32 prob

/-- Header word 1: `n_nodes`. -/
abbrev probNNodesK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 32)

/-- Header word 2: `n_eqs`. -/
abbrev probNEqsK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 64)

/-- Header word 3: `n_diseqs`. -/
abbrev probNDiseqsK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 96)

/-- Header word 4: `goal_lhs`. -/
abbrev probGoalLhsK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 128)

/-- Header word 5: `goal_rhs`. -/
abbrev probGoalRhsK (prob : Nat) : Nat := w32 (Nat.shiftRight prob 160)

/-- Start of the `n_nodes` node table (word 6 = bit 192). -/
abbrev probNodesStartK (prob : Nat) : Nat := Nat.shiftRight prob 192

/-- Start of the `n_eqs` equality stream (`word 6 + 4 * n_nodes`). -/
abbrev probEqsStartK (prob : Nat) : Nat :=
  Nat.shiftRight prob (Nat.add 192 (Nat.mul 128 (probNNodesK prob)))

/-- Start of the `n_diseqs` disequality stream (`word 6 + 4 * n_nodes + 2 * n_eqs`). -/
abbrev probDiseqsStartK (prob : Nat) : Nat :=
  Nat.shiftRight prob
    (Nat.add 192 (Nat.add (Nat.mul 128 (probNNodesK prob)) (Nat.mul 64 (probNEqsK prob))))

/-- Evaluate one node `(tag, sym, a0, a1)` at stream `s` using `tbl`. -/
noncomputable def evalNodeStepK {Sorts : Nat → Type u} (ctx : Context Sorts)
    (s : Nat) (tbl : BinTrie (Option (Σ s' : Nat, Sorts s'))) :
    Option (Σ s' : Nat, Sorts s') :=
  let tag := w32 s
  let sym := w32 (Nat.shiftRight s 32)
  let a0  := w32 (Nat.shiftRight s 64)
  let a1  := w32 (Nat.shiftRight s 96)
  match Nat.beq tag 0 with
  | true => some (ctx.atoms.get sym)
  | false =>
    let fe := ctx.funs.get sym
    match tbl.getK none a0 with
    | none => none
    | some v0 =>
      match Nat.beq tag 1 with
      | true =>
        if h0 : v0.1 = fe.s0 then
          some ⟨fe.cod, fe.fn1 (h0 ▸ v0.2)⟩
        else none
      | false =>
        match tbl.getK none a1 with
        | none => none
        | some v1 =>
          if h0 : v0.1 = fe.s0 then
            if h1 : v1.1 = fe.s1 then
              some ⟨fe.cod, fe.fn2 (h0 ▸ v0.2) (h1 ▸ v1.2)⟩
            else none
          else none

/-- Bottom-up linear fold evaluating `n` term nodes starting at stream `s` from index `idx`. -/
noncomputable def evalNodesLoopK {Sorts : Nat → Type u} (ctx : Context Sorts)
    (n : Nat) : Nat → Nat → BinTrie (Option (Σ s' : Nat, Sorts s')) →
      BinTrie (Option (Σ s' : Nat, Sorts s')) :=
  Nat.rec
    (fun _ _ tbl => tbl)
    (fun _ ih idx s tbl =>
      ih (Nat.add idx 1) (Nat.shiftRight s 128)
        (BinTrie.setK none (evalNodeStepK ctx s tbl) idx tbl))
    n

/-- Evaluate all `probNNodesK prob` DAG term nodes in `O(|prob| log |prob|)` kernel steps. -/
noncomputable def evalNodesK {Sorts : Nat → Type u} (ctx : Context Sorts) (prob : Nat) :
    BinTrie (Option (Σ s' : Nat, Sorts s')) :=
  evalNodesLoopK ctx (probNNodesK prob) 0 (probNodesStartK prob) .empty

/-- Kernel-fast denotation of the goal LHS node. -/
noncomputable def denoteGoalLhsK {Sorts : Nat → Type u} (ctx : Context Sorts)
    (prob : Nat) : Option (Σ s' : Nat, Sorts s') :=
  (evalNodesK ctx prob).getK none (probGoalLhsK prob)

/-- Kernel-fast denotation of the goal RHS node. -/
noncomputable def denoteGoalRhsK {Sorts : Nat → Type u} (ctx : Context Sorts)
    (prob : Nat) : Option (Σ s' : Nat, Sorts s') :=
  (evalNodesK ctx prob).getK none (probGoalRhsK prob)

/-- Conjunction of `c + 1` equalities starting at stream `s` using `vals`. -/
noncomputable def eqsLoopLastK {Sorts : Nat → Type u}
    (vals : BinTrie (Option (Σ s' : Nat, Sorts s'))) (c : Nat) : Nat → Prop :=
  Nat.rec
    (fun s =>
      vals.getK none (w32 s) = vals.getK none (w32 (drop32 s)))
    (fun _ ih s =>
      vals.getK none (w32 s) = vals.getK none (w32 (drop32 s)) ∧
        ih (Nat.shiftRight s 64))
    c

/-- Kernel-fast conjunction of all `probNEqsK prob` equality hypotheses in `prob`. -/
noncomputable def hypsHoldK {Sorts : Nat → Type u} (ctx : Context Sorts) (prob : Nat) : Prop :=
  let vals := evalNodesK ctx prob
  Nat.rec True (fun c _ => eqsLoopLastK vals c (probEqsStartK prob)) (probNEqsK prob)

/-- Conjunction of `c + 1` disequalities starting at stream `s` using `vals`. -/
noncomputable def diseqsLoopLastK {Sorts : Nat → Type u}
    (vals : BinTrie (Option (Σ s' : Nat, Sorts s'))) (c : Nat) : Nat → Prop :=
  Nat.rec
    (fun s =>
      vals.getK none (w32 s) ≠ vals.getK none (w32 (drop32 s)))
    (fun _ ih s =>
      vals.getK none (w32 s) ≠ vals.getK none (w32 (drop32 s)) ∧
        ih (Nat.shiftRight s 64))
    c

/-- Kernel-fast conjunction of all `probNDiseqsK prob` disequality hypotheses in `prob`. -/
noncomputable def diseqsHoldK {Sorts : Nat → Type u} (ctx : Context Sorts) (prob : Nat) : Prop :=
  let vals := evalNodesK ctx prob
  Nat.rec True (fun c _ => diseqsLoopLastK vals c (probDiseqsStartK prob)) (probNDiseqsK prob)

/-- Extract typed equality `a = b` from `some ⟨s, a⟩ = some ⟨s, b⟩`. -/
theorem option_sigma_snd_eq {Sorts : Nat → Type u} {s : Nat} {a b : Sorts s}
    (h : (some (⟨s, a⟩ : Σ s', Sorts s') : Option (Σ s', Sorts s')) = some ⟨s, b⟩) :
    a = b :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

/-- Lift typed equality `a = b` to `some ⟨s, a⟩ = some ⟨s, b⟩`. -/
theorem eq_to_optSigma {Sorts : Nat → Type u} {s : Nat} {a b : Sorts s} (h : a = b) :
    (some (⟨s, a⟩ : Σ s', Sorts s') : Option (Σ s', Sorts s')) = some ⟨s, b⟩ :=
  h ▸ rfl

/-- Lift typed disequality `a ≠ b` to `some ⟨s, a⟩ ≠ some ⟨s, b⟩`. -/
theorem ne_to_optSigma {Sorts : Nat → Type u} {s : Nat} {a b : Sorts s} (h : a ≠ b) :
    (some (⟨s, a⟩ : Σ s', Sorts s') : Option (Σ s', Sorts s')) ≠ some ⟨s, b⟩ :=
  fun hs => h (option_sigma_snd_eq hs)

/-! ## 4. Word-Level `CcEq` & `CcCheckValid` Soundness -/

/-- Slice `len` 32-bit words starting at word index `off`. -/
def slice32 (ws : List (BitVec 32)) (off len : Nat) : List (BitVec 32) :=
  (ws.drop off).take len

/-- Valid topologically-ordered `CC01` node table of `n` nodes starting at word `6`. -/
def ValidNodes (ps : List (BitVec 32)) (n : Nat) : Prop :=
  6 + 4 * n ≤ ps.length ∧
  ∀ i < n,
    let tag := (ps.getD (6 + 4 * i) 0#32).toNat
    tag ≤ 2 ∧
    (1 ≤ tag → (ps.getD (6 + 4 * i + 2) 0#32).toNat < i) ∧
    (tag = 2 → (ps.getD (6 + 4 * i + 3) 0#32).toNat < i)

/-- Smallest congruence relation on node indices `0 .. n-1` induced by `nEqs` pairs at `eqsOff`
and `APP1`/`APP2` congruence over `ps`. -/
inductive CcEq (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) : Nat → Nat → Prop
  | refl (i : Nat) : CcEq ps n nEqs eqsOff i i
  | symm {i j : Nat} : CcEq ps n nEqs eqsOff i j → CcEq ps n nEqs eqsOff j i
  | trans {i j k : Nat} :
      CcEq ps n nEqs eqsOff i j → CcEq ps n nEqs eqsOff j k → CcEq ps n nEqs eqsOff i k
  | hyp (k : Nat) (hk : k < nEqs) :
      CcEq ps n nEqs eqsOff
        (ps.getD (eqsOff + 2 * k) 0#32).toNat
        (ps.getD (eqsOff + 2 * k + 1) 0#32).toNat
  | congr1 {u v : Nat} (hu : u < n) (hv : v < n)
      (htagU : ps.getD (6 + 4 * u) 0#32 = 1#32)
      (htagV : ps.getD (6 + 4 * v) 0#32 = 1#32)
      (hsym : ps.getD (6 + 4 * u + 1) 0#32 = ps.getD (6 + 4 * v + 1) 0#32)
      (h0 : CcEq ps n nEqs eqsOff
        (ps.getD (6 + 4 * u + 2) 0#32).toNat
        (ps.getD (6 + 4 * v + 2) 0#32).toNat) :
      CcEq ps n nEqs eqsOff u v
  | congr2 {u v : Nat} (hu : u < n) (hv : v < n)
      (htagU : ps.getD (6 + 4 * u) 0#32 = 2#32)
      (htagV : ps.getD (6 + 4 * v) 0#32 = 2#32)
      (hsym : ps.getD (6 + 4 * u + 1) 0#32 = ps.getD (6 + 4 * v + 1) 0#32)
      (h0 : CcEq ps n nEqs eqsOff
        (ps.getD (6 + 4 * u + 2) 0#32).toNat
        (ps.getD (6 + 4 * v + 2) 0#32).toNat)
      (h1 : CcEq ps n nEqs eqsOff
        (ps.getD (6 + 4 * u + 3) 0#32).toNat
        (ps.getD (6 + 4 * v + 3) 0#32).toNat) :
      CcEq ps n nEqs eqsOff u v

/-- Word-level validity certificate established when `cc_solve_bytes` returns `1#64`. -/
def CcCheckValid (ps : List (BitVec 32)) : Prop :=
  6 ≤ ps.length ∧
  ps.getD 0 0#32 = BitVec.ofNat 32 ccMagic ∧
  ∃ n nEqs nDiseqs : Nat,
    (ps.getD 1 0#32).toNat = n ∧
    (ps.getD 2 0#32).toNat = nEqs ∧
    (ps.getD 3 0#32).toNat = nDiseqs ∧
    1 ≤ n ∧ n < 2 ^ 32 ∧
    ps.length = 6 + 4 * n + 2 * nEqs + 2 * nDiseqs ∧
    ValidNodes ps n ∧
    (∀ k < nEqs,
      (ps.getD (6 + 4 * n + 2 * k) 0#32).toNat < n ∧
      (ps.getD (6 + 4 * n + 2 * k + 1) 0#32).toNat < n) ∧
    (∀ j < nDiseqs,
      (ps.getD (6 + 4 * n + 2 * nEqs + 2 * j) 0#32).toNat < n ∧
      (ps.getD (6 + 4 * n + 2 * nEqs + 2 * j + 1) 0#32).toNat < n) ∧
    ((nDiseqs = 0 ∧
        (ps.getD 4 0#32).toNat < n ∧
        (ps.getD 5 0#32).toNat < n ∧
        CcEq ps n nEqs (6 + 4 * n) (ps.getD 4 0#32).toNat (ps.getD 5 0#32).toNat) ∨
     (0 < nDiseqs ∧
        ∃ j < nDiseqs,
          CcEq ps n nEqs (6 + 4 * n)
            (ps.getD (6 + 4 * n + 2 * nEqs + 2 * j) 0#32).toNat
            (ps.getD (6 + 4 * n + 2 * nEqs + 2 * j + 1) 0#32).toNat))

private theorem shiftRight_add (x a b : Nat) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  change (x >>> a) >>> b = x >>> (a + b)
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem evalNodesLoopK_succ {Sorts : Nat → Type u} (ctx : Context Sorts)
    (rem idx s : Nat) (tbl : BinTrie (Option (Σ s' : Nat, Sorts s'))) :
    evalNodesLoopK ctx (rem + 1) idx s tbl =
      evalNodesLoopK ctx rem (idx + 1) (Nat.shiftRight s 128)
        (BinTrie.setK none (evalNodeStepK ctx s tbl) idx tbl) := rfl

private theorem evalNodesLoopK_lt_preserves {Sorts : Nat → Type u} (ctx : Context Sorts)
    (ps : List (BitVec 32)) (extra : Nat) :
    ∀ (rem idx : Nat) (tbl : BinTrie (Option (Σ s' : Nat, Sorts s'))),
      idx + rem < 2 ^ 32 →
      ∀ j < idx,
        (evalNodesLoopK ctx rem idx (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)
          (32 * (6 + 4 * idx))) tbl).getK none j = tbl.getK none j
  | 0, _, _, _, _, _ => rfl
  | rem + 1, idx, tbl, hlt, j, hj => by
    rw [evalNodesLoopK_succ]
    have hidxLt : idx < 2 ^ 32 := by omega
    have hjNe : j ≠ idx := by omega
    have hsh : Nat.shiftRight
        (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (6 + 4 * idx))) 128 =
        Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)
          (32 * (6 + 4 * (idx + 1))) := by
      rw [shiftRight_add]
      exact congrArg (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)) (by omega)
    rw [hsh]
    rw [evalNodesLoopK_lt_preserves ctx ps extra rem (idx + 1) _ (by omega) j (by omega)]
    simp [BinTrie.getK_setK none _ hidxLt j tbl, hjNe]

private theorem w32_node_fields (ps : List (BitVec 32)) (extra i n : Nat)
    (hi : i < n) (hlen : 6 + 4 * n ≤ ps.length) :
    let s := Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (6 + 4 * i))
    w32 s = (ps.getD (6 + 4 * i) 0#32).toNat ∧
    w32 (Nat.shiftRight s 32) = (ps.getD (6 + 4 * i + 1) 0#32).toNat ∧
    w32 (Nat.shiftRight s 64) = (ps.getD (6 + 4 * i + 2) 0#32).toNat ∧
    w32 (Nat.shiftRight s 96) = (ps.getD (6 + 4 * i + 3) 0#32).toNat := by
  have h0 := w32_shiftRight_stream32 ps extra (6 + 4 * i) (by omega)
  have h1 := w32_shiftRight_stream32 ps extra (6 + 4 * i + 1) (by omega)
  have h2 := w32_shiftRight_stream32 ps extra (6 + 4 * i + 2) (by omega)
  have h3 := w32_shiftRight_stream32 ps extra (6 + 4 * i + 3) (by omega)
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show 6 + 4 * i < ps.length by omega),
    List.getElem?_eq_getElem (show 6 + 4 * i + 1 < ps.length by omega),
    List.getElem?_eq_getElem (show 6 + 4 * i + 2 < ps.length by omega),
    List.getElem?_eq_getElem (show 6 + 4 * i + 3 < ps.length by omega),
    Option.getD_some]
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [shiftRight_add, show 32 * (6 + 4 * i) + 32 = 32 * (6 + 4 * i + 1) by omega]; exact h1
  · rw [shiftRight_add, show 32 * (6 + 4 * i) + 64 = 32 * (6 + 4 * i + 2) by omega]; exact h2
  · rw [shiftRight_add, show 32 * (6 + 4 * i) + 96 = 32 * (6 + 4 * i + 3) by omega]; exact h3

private theorem evalNodeStepK_congr {Sorts : Nat → Type u} (ctx : Context Sorts)
    (ps : List (BitVec 32)) (extra i n : Nat) (hi : i < n) (hv : ValidNodes ps n)
    (t1 t2 : BinTrie (Option (Σ s' : Nat, Sorts s')))
    (ht : ∀ j < i, t1.getK none j = t2.getK none j) :
    let s := Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (6 + 4 * i))
    evalNodeStepK ctx s t1 = evalNodeStepK ctx s t2 := by
  have hlen := hv.1
  have hnode := hv.2 i hi
  obtain ⟨hf0, _, hf2, hf3⟩ := w32_node_fields ps extra i n hi hlen
  dsimp only [evalNodeStepK]
  rw [hf0, hf2, hf3]
  by_cases htag0 : (ps.getD (6 + 4 * i) 0#32).toNat = 0
  · have hb0 : Nat.beq (ps.getD (6 + 4 * i) 0#32).toNat 0 = true :=
      (nat_beq_true_iff _ _).mpr htag0
    rw [hb0]
  · have hb0 : Nat.beq (ps.getD (6 + 4 * i) 0#32).toNat 0 = false :=
      (nat_beq_false_iff _ _).mpr htag0
    rw [hb0]
    have htagGe1 : 1 ≤ (ps.getD (6 + 4 * i) 0#32).toNat := by omega
    have ha0Lt : (ps.getD (6 + 4 * i + 2) 0#32).toNat < i := hnode.2.1 htagGe1
    simp only [ht _ ha0Lt]
    by_cases htag1 : (ps.getD (6 + 4 * i) 0#32).toNat = 1
    · have hb1 : Nat.beq (ps.getD (6 + 4 * i) 0#32).toNat 1 = true :=
        (nat_beq_true_iff _ _).mpr htag1
      simp only [hb1]
    · have hb1 : Nat.beq (ps.getD (6 + 4 * i) 0#32).toNat 1 = false :=
        (nat_beq_false_iff _ _).mpr htag1
      have htag2 : (ps.getD (6 + 4 * i) 0#32).toNat = 2 := by
        have := hnode.1; omega
      have ha1Lt : (ps.getD (6 + 4 * i + 3) 0#32).toNat < i := hnode.2.2 htag2
      simp only [hb1, ht _ ha1Lt]

private theorem evalNodesLoopK_get_node {Sorts : Nat → Type u} (ctx : Context Sorts)
    (ps : List (BitVec 32)) (extra n : Nat) (hv : ValidNodes ps n) (hn : n < 2 ^ 32) :
    ∀ (rem idx i : Nat) (tbl : BinTrie (Option (Σ s' : Nat, Sorts s'))),
      idx + rem = n → idx ≤ i → i < n →
      (evalNodesLoopK ctx rem idx
        (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (6 + 4 * idx)))
        tbl).getK none i =
        evalNodeStepK ctx
          (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (6 + 4 * i)))
          (evalNodesLoopK ctx rem idx
            (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (6 + 4 * idx)))
            tbl) := by
  intro rem
  induction rem with
  | zero => intro idx i _ hsum hle hi; omega
  | succ rem ih =>
    intro idx i tbl hsum hle hi
    have hsh : Nat.shiftRight
        (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (6 + 4 * idx))) 128 =
        Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)
          (32 * (6 + 4 * (idx + 1))) := by
      rw [shiftRight_add]
      exact congrArg (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)) (by omega)
    by_cases heq : i = idx
    · subst heq
      rw [evalNodesLoopK_succ, hsh]
      rw [evalNodesLoopK_lt_preserves ctx ps extra rem (i + 1) _ (by omega) i (by omega)]
      rw [BinTrie.getK_setK none _ (by omega) i tbl]
      simp only [↓reduceIte]
      refine (evalNodeStepK_congr ctx ps extra i n hi hv _ tbl fun j hj => ?_).symm
      rw [evalNodesLoopK_lt_preserves ctx ps extra rem (i + 1) _ (by omega) j (by omega)]
      rw [BinTrie.getK_setK none _ (by omega) j tbl]
      simp only [show j ≠ i by omega, ↓reduceIte]
    · rw [evalNodesLoopK_succ, hsh]
      exact ih (idx + 1) i _ (by omega) (by omega) hi

private theorem probNNodesK_eq (ps : List (BitVec 32)) (extra n : Nat)
    (h6 : 6 ≤ ps.length) (hnW : (ps.getD 1 0#32).toNat = n) :
    probNNodesK (stream32 ps + 2 ^ (32 * ps.length) * extra) = n := by
  have hw := w32_shiftRight_stream32 ps extra 1 (by omega)
  have hp1 : ps[1]'(by omega) = ps.getD 1 0#32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < ps.length by omega),
      Option.getD_some]
  change w32 (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * 1)) = n
  rw [hw, hp1, hnW]

private theorem probNEqsK_eq (ps : List (BitVec 32)) (extra nEqs : Nat)
    (h6 : 6 ≤ ps.length) (heW : (ps.getD 2 0#32).toNat = nEqs) :
    probNEqsK (stream32 ps + 2 ^ (32 * ps.length) * extra) = nEqs := by
  have hw := w32_shiftRight_stream32 ps extra 2 (by omega)
  have hp2 : ps[2]'(by omega) = ps.getD 2 0#32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 < ps.length by omega),
      Option.getD_some]
  change w32 (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * 2)) = nEqs
  rw [hw, hp2, heW]

private theorem probNDiseqsK_eq (ps : List (BitVec 32)) (extra nDiseqs : Nat)
    (h6 : 6 ≤ ps.length) (hdW : (ps.getD 3 0#32).toNat = nDiseqs) :
    probNDiseqsK (stream32 ps + 2 ^ (32 * ps.length) * extra) = nDiseqs := by
  have hw := w32_shiftRight_stream32 ps extra 3 (by omega)
  have hp3 : ps[3]'(by omega) = ps.getD 3 0#32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 < ps.length by omega),
      Option.getD_some]
  change w32 (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * 3)) = nDiseqs
  rw [hw, hp3, hdW]

theorem evalNodesK_node_eq {Sorts : Nat → Type u} (ctx : Context Sorts)
    (ps : List (BitVec 32)) (extra n : Nat)
    (h6 : 6 ≤ ps.length) (hnW : (ps.getD 1 0#32).toNat = n)
    (hv : ValidNodes ps n) (hn : n < 2 ^ 32) (i : Nat) (hi : i < n) :
    let N := stream32 ps + 2 ^ (32 * ps.length) * extra
    let vals := evalNodesK ctx N
    vals.getK none i =
      evalNodeStepK ctx (Nat.shiftRight N (32 * (6 + 4 * i))) vals := by
  intro N vals
  have hprobN : probNNodesK N = n := probNNodesK_eq ps extra n h6 hnW
  have hstart : probNodesStartK N = Nat.shiftRight N (32 * (6 + 4 * 0)) := rfl
  dsimp only [vals, evalNodesK]
  rw [hprobN, hstart]
  exact evalNodesLoopK_get_node ctx ps extra n hv hn n 0 i .empty (Nat.zero_add n)
    (Nat.zero_le _) hi

private theorem evalNodesK_congr1 {Sorts : Nat → Type u} (ctx : Context Sorts)
    (ps : List (BitVec 32)) (extra n : Nat)
    (h6 : 6 ≤ ps.length) (hnW : (ps.getD 1 0#32).toNat = n)
    (hv : ValidNodes ps n) (hn : n < 2 ^ 32)
    {u v : Nat} (hu : u < n) (hv_lt : v < n)
    (htagU : ps.getD (6 + 4 * u) 0#32 = 1#32)
    (htagV : ps.getD (6 + 4 * v) 0#32 = 1#32)
    (hsym : ps.getD (6 + 4 * u + 1) 0#32 = ps.getD (6 + 4 * v + 1) 0#32)
    (h0 : (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
            (ps.getD (6 + 4 * u + 2) 0#32).toNat =
          (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
            (ps.getD (6 + 4 * v + 2) 0#32).toNat) :
    (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none u =
    (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none v := by
  let N := stream32 ps + 2 ^ (32 * ps.length) * extra
  let vals := evalNodesK ctx N
  have huEq := evalNodesK_node_eq ctx ps extra n h6 hnW hv hn u hu
  have hvEq := evalNodesK_node_eq ctx ps extra n h6 hnW hv hn v hv_lt
  obtain ⟨u0, u1, u2, _⟩ := w32_node_fields ps extra u n hu hv.1
  obtain ⟨v0, v1, v2, _⟩ := w32_node_fields ps extra v n hv_lt hv.1
  change vals.getK none u = vals.getK none v
  change vals.getK none _ = vals.getK none _ at h0
  rw [huEq, hvEq]
  dsimp only [evalNodeStepK]
  rw [u0, u1, u2, v0, v1, v2, htagU, htagV, hsym]
  rw [show (1#32 : BitVec 32).toNat = 1 from rfl, h0]

private theorem evalNodesK_congr2 {Sorts : Nat → Type u} (ctx : Context Sorts)
    (ps : List (BitVec 32)) (extra n : Nat)
    (h6 : 6 ≤ ps.length) (hnW : (ps.getD 1 0#32).toNat = n)
    (hv : ValidNodes ps n) (hn : n < 2 ^ 32)
    {u v : Nat} (hu : u < n) (hv_lt : v < n)
    (htagU : ps.getD (6 + 4 * u) 0#32 = 2#32)
    (htagV : ps.getD (6 + 4 * v) 0#32 = 2#32)
    (hsym : ps.getD (6 + 4 * u + 1) 0#32 = ps.getD (6 + 4 * v + 1) 0#32)
    (h0 : (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
            (ps.getD (6 + 4 * u + 2) 0#32).toNat =
          (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
            (ps.getD (6 + 4 * v + 2) 0#32).toNat)
    (h1 : (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
            (ps.getD (6 + 4 * u + 3) 0#32).toNat =
          (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
            (ps.getD (6 + 4 * v + 3) 0#32).toNat) :
    (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none u =
    (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none v := by
  let N := stream32 ps + 2 ^ (32 * ps.length) * extra
  let vals := evalNodesK ctx N
  have huEq := evalNodesK_node_eq ctx ps extra n h6 hnW hv hn u hu
  have hvEq := evalNodesK_node_eq ctx ps extra n h6 hnW hv hn v hv_lt
  obtain ⟨u0, u1, u2, u3⟩ := w32_node_fields ps extra u n hu hv.1
  obtain ⟨v0, v1, v2, v3⟩ := w32_node_fields ps extra v n hv_lt hv.1
  change vals.getK none u = vals.getK none v
  change vals.getK none _ = vals.getK none _ at h0 h1
  rw [huEq, hvEq]
  dsimp only [evalNodeStepK]
  rw [u0, u1, u2, u3, v0, v1, v2, v3, htagU, htagV, hsym]
  rw [show (2#32 : BitVec 32).toNat = 2 from rfl, h0, h1]

private theorem eqsLoopLastK_get {Sorts : Nat → Type u}
    (vals : BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) (extra : Nat) :
    ∀ (c off k : Nat),
      off + 2 * (c + 1) ≤ ps.length → k ≤ c →
      eqsLoopLastK vals c
        (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * off)) →
      vals.getK none (ps.getD (off + 2 * k) 0#32).toNat =
      vals.getK none (ps.getD (off + 2 * k + 1) 0#32).toNat
  | 0, off, k, hlen, hk, h => by
    have hk0 : k = 0 := by omega
    subst hk0
    have hw0 := w32_shiftRight_stream32 ps extra off (by omega)
    have hw1 := w32_shiftRight_stream32 ps extra (off + 1) (by omega)
    change vals.getK none (w32 (Nat.shiftRight _ (32 * off))) =
      vals.getK none (w32 (drop32 (Nat.shiftRight _ (32 * off)))) at h
    rw [hw0, drop32, shiftRight_add, show 32 * off + 32 = 32 * (off + 1) by omega, hw1] at h
    simpa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show off < ps.length by omega),
      List.getElem?_eq_getElem (show off + 1 < ps.length by omega)] using h
  | c + 1, off, k, hlen, hk, h => by
    rcases h with ⟨h0, hrest⟩
    cases k with
    | zero =>
      have hw0 := w32_shiftRight_stream32 ps extra off (by omega)
      have hw1 := w32_shiftRight_stream32 ps extra (off + 1) (by omega)
      rw [hw0, drop32, shiftRight_add, show 32 * off + 32 = 32 * (off + 1) by omega, hw1] at h0
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show off < ps.length by omega),
        List.getElem?_eq_getElem (show off + 1 < ps.length by omega)] using h0
    | succ k =>
      have hsh : Nat.shiftRight
          (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * off)) 64 =
          Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (off + 2)) := by
        rw [shiftRight_add]
        exact congrArg (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)) (by omega)
      rw [hsh] at hrest
      have ih := eqsLoopLastK_get vals ps extra c (off + 2) k (by omega) (by omega) hrest
      simpa [show off + 2 + 2 * k = off + 2 * (k + 1) by omega,
        show off + 2 + 2 * k + 1 = off + 2 * (k + 1) + 1 by omega] using ih

private theorem diseqsLoopLastK_get {Sorts : Nat → Type u}
    (vals : BinTrie (Option (Σ s' : Nat, Sorts s'))) (ps : List (BitVec 32)) (extra : Nat) :
    ∀ (c off k : Nat),
      off + 2 * (c + 1) ≤ ps.length → k ≤ c →
      diseqsLoopLastK vals c
        (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * off)) →
      vals.getK none (ps.getD (off + 2 * k) 0#32).toNat ≠
      vals.getK none (ps.getD (off + 2 * k + 1) 0#32).toNat
  | 0, off, k, hlen, hk, h => by
    have hk0 : k = 0 := by omega
    subst hk0
    have hw0 := w32_shiftRight_stream32 ps extra off (by omega)
    have hw1 := w32_shiftRight_stream32 ps extra (off + 1) (by omega)
    change vals.getK none (w32 (Nat.shiftRight _ (32 * off))) ≠
      vals.getK none (w32 (drop32 (Nat.shiftRight _ (32 * off)))) at h
    rw [hw0, drop32, shiftRight_add, show 32 * off + 32 = 32 * (off + 1) by omega, hw1] at h
    simpa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show off < ps.length by omega),
      List.getElem?_eq_getElem (show off + 1 < ps.length by omega)] using h
  | c + 1, off, k, hlen, hk, h => by
    rcases h with ⟨h0, hrest⟩
    cases k with
    | zero =>
      have hw0 := w32_shiftRight_stream32 ps extra off (by omega)
      have hw1 := w32_shiftRight_stream32 ps extra (off + 1) (by omega)
      rw [hw0, drop32, shiftRight_add, show 32 * off + 32 = 32 * (off + 1) by omega, hw1] at h0
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show off < ps.length by omega),
        List.getElem?_eq_getElem (show off + 1 < ps.length by omega)] using h0
    | succ k =>
      have hsh : Nat.shiftRight
          (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * off)) 64 =
          Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra) (32 * (off + 2)) := by
        rw [shiftRight_add]
        exact congrArg (Nat.shiftRight (stream32 ps + 2 ^ (32 * ps.length) * extra)) (by omega)
      rw [hsh] at hrest
      have ih := diseqsLoopLastK_get vals ps extra c (off + 2) k (by omega) (by omega) hrest
      simpa [show off + 2 + 2 * k = off + 2 * (k + 1) by omega,
        show off + 2 + 2 * k + 1 = off + 2 * (k + 1) + 1 by omega] using ih

theorem CcEq.sound {Sorts : Nat → Type u} (ctx : Context Sorts)
    (ps : List (BitVec 32)) (extra n nEqs : Nat)
    (h6 : 6 ≤ ps.length)
    (hnW : (ps.getD 1 0#32).toNat = n)
    (heW : (ps.getD 2 0#32).toNat = nEqs)
    (hlen : 6 + 4 * n + 2 * nEqs ≤ ps.length)
    (hv : ValidNodes ps n) (hn : n < 2 ^ 32)
    (hhyps : hypsHoldK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra))
    {a b : Nat} (hcc : CcEq ps n nEqs (6 + 4 * n) a b) :
    (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none a =
    (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none b := by
  let N := stream32 ps + 2 ^ (32 * ps.length) * extra
  have hprobN : probNNodesK N = n := probNNodesK_eq ps extra n h6 hnW
  have hprobE : probNEqsK N = nEqs := probNEqsK_eq ps extra nEqs h6 heW
  have heqsStart : probEqsStartK N = Nat.shiftRight N (32 * (6 + 4 * n)) := by
    change Nat.shiftRight N (Nat.add 192 (Nat.mul 128 (probNNodesK N))) = _
    rw [hprobN]
    change Nat.shiftRight N (192 + 128 * n) = Nat.shiftRight N (32 * (6 + 4 * n))
    exact congrArg (Nat.shiftRight N) (by omega)
  induction hcc with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | hyp k hk =>
    cases hnEqs : nEqs with
    | zero => omega
    | succ c =>
      have hk' : k ≤ c := by omega
      unfold hypsHoldK at hhyps
      rw [hprobE, hnEqs, heqsStart] at hhyps
      exact eqsLoopLastK_get (evalNodesK ctx N) ps extra c (6 + 4 * n) k (by omega) hk' hhyps
  | congr1 hu hv_lt htagU htagV hsym _ ih0 =>
    exact evalNodesK_congr1 ctx ps extra n h6 hnW hv hn hu hv_lt htagU htagV hsym ih0
  | congr2 hu hv_lt htagU htagV hsym _ _ ih0 ih1 =>
    exact evalNodesK_congr2 ctx ps extra n h6 hnW hv hn hu hv_lt htagU htagV hsym ih0 ih1

theorem CcCheckValid.sound_eq {Sorts : Nat → Type u} (ctx : Context Sorts)
    {ps : List (BitVec 32)} (extra : Nat)
    (h : CcCheckValid ps)
    (hnd : (ps.getD 3 0#32).toNat = 0)
    (hhyps : hypsHoldK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)) :
    denoteGoalLhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) =
    denoteGoalRhsK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra) := by
  rcases h with ⟨h6, _, n, nEqs, nDiseqs, hnW, heW, hdW, _, hnLt, hlen, hv, _, _, hres⟩
  have hd0 : nDiseqs = 0 := by rw [← hdW, hnd]
  rcases hres with ⟨_, _, _, hcc⟩ | ⟨hpos, _⟩
  · let N := stream32 ps + 2 ^ (32 * ps.length) * extra
    have hlhs : probGoalLhsK N = (ps.getD 4 0#32).toNat := by
      have hw := w32_shiftRight_stream32 ps extra 4 (by omega)
      have hp4 : ps[4]'(by omega) = ps.getD 4 0#32 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < ps.length by omega),
          Option.getD_some]
      change w32 (Nat.shiftRight N (32 * 4)) = _
      rw [hw, hp4]
    have hrhs : probGoalRhsK N = (ps.getD 5 0#32).toNat := by
      have hw := w32_shiftRight_stream32 ps extra 5 (by omega)
      have hp5 : ps[5]'(by omega) = ps.getD 5 0#32 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 5 < ps.length by omega),
          Option.getD_some]
      change w32 (Nat.shiftRight N (32 * 5)) = _
      rw [hw, hp5]
    unfold denoteGoalLhsK denoteGoalRhsK
    rw [hlhs, hrhs]
    exact hcc.sound ctx ps extra n nEqs h6 hnW heW (by omega) hv hnLt hhyps
  · omega

/-- Check `probNEqsK prob` equality hypotheses reusing precomputed `vals`. -/
noncomputable def hypsHoldAtK {Sorts : Nat → Type u}
    (vals : BinTrie (Option (Σ s' : Nat, Sorts s'))) (prob : Nat) : Prop :=
  Nat.rec True (fun c _ => eqsLoopLastK vals c (probEqsStartK prob)) (probNEqsK prob)

theorem CcCheckValid.sound_eq_shared {Sorts : Nat → Type u} (ctx : Context Sorts)
    {ps : List (BitVec 32)} (extra : Nat)
    (h : CcCheckValid ps)
    (hnd : (ps.getD 3 0#32).toNat = 0)
    {s : Nat} {lhs rhs : Sorts s}
    (hconj :
      let N := stream32 ps + 2 ^ (32 * ps.length) * extra
      let vals := evalNodesK ctx N
      vals.getK none (probGoalLhsK N) = some ⟨s, lhs⟩ ∧
      vals.getK none (probGoalRhsK N) = some ⟨s, rhs⟩ ∧
      hypsHoldAtK vals N) :
    lhs = rhs := by
  rcases hconj with ⟨hl, hr, hhyps⟩
  have heq := h.sound_eq ctx extra hnd hhyps
  change (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
    (probGoalLhsK (stream32 ps + 2 ^ (32 * ps.length) * extra)) =
    (evalNodesK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)).getK none
      (probGoalRhsK (stream32 ps + 2 ^ (32 * ps.length) * extra)) at heq
  rw [hl, hr] at heq
  exact option_sigma_snd_eq heq

theorem CcCheckValid.sound_diseq {Sorts : Nat → Type u} (ctx : Context Sorts)
    {ps : List (BitVec 32)} (extra : Nat)
    (h : CcCheckValid ps)
    (hnd : 0 < (ps.getD 3 0#32).toNat)
    (hhyps : hypsHoldK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra))
    (hdiseqs : diseqsHoldK ctx (stream32 ps + 2 ^ (32 * ps.length) * extra)) :
    False := by
  rcases h with ⟨h6, _, n, nEqs, nDiseqs, hnW, heW, hdW, _, hnLt, hlen, hv, _, _, hres⟩
  have hdPos : 0 < nDiseqs := by rw [← hdW]; exact hnd
  rcases hres with ⟨hd0, _⟩ | ⟨_, j, hj, hcc⟩
  · omega
  · let N := stream32 ps + 2 ^ (32 * ps.length) * extra
    have hprobN : probNNodesK N = n := probNNodesK_eq ps extra n h6 hnW
    have hprobE : probNEqsK N = nEqs := probNEqsK_eq ps extra nEqs h6 heW
    have hprobD : probNDiseqsK N = nDiseqs := probNDiseqsK_eq ps extra nDiseqs h6 hdW
    have hdiseqsStart : probDiseqsStartK N =
        Nat.shiftRight N (32 * (6 + 4 * n + 2 * nEqs)) := by
      change Nat.shiftRight N
        (Nat.add 192 (Nat.add (Nat.mul 128 (probNNodesK N)) (Nat.mul 64 (probNEqsK N)))) = _
      rw [hprobN, hprobE]
      change Nat.shiftRight N (192 + (128 * n + 64 * nEqs)) =
        Nat.shiftRight N (32 * (6 + 4 * n + 2 * nEqs))
      exact congrArg (Nat.shiftRight N) (by omega)
    have hEq := hcc.sound ctx ps extra n nEqs h6 hnW heW (by omega) hv hnLt hhyps
    cases hnD : nDiseqs with
    | zero => omega
    | succ c =>
      unfold diseqsHoldK at hdiseqs
      rw [hprobD, hnD, hdiseqsStart] at hdiseqs
      have hNe := diseqsLoopLastK_get (evalNodesK ctx N) ps extra c
        (6 + 4 * n + 2 * nEqs) j (by omega) (by omega) hdiseqs
      exact hNe hEq

end LeanQbe.T.Examples.GrindCheckers.CC
