module

public import LeanQbe.T.Logic.ByteArrayDecimal
public import LeanQbe.T.Logic.BvBits
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
meta import Lean.Elab.Tactic.Omega
meta import LeanQbe.T.Logic.BvBitsTactics

/-!
# `Codec0Kit`: Arch-Free `UInt32`/`UInt64`/`UInt8` & Binary Codec Round-Trip Toolkit

AVX-free, architecture-free helper module (`0` `Kraken.X64`, `IselVec`, `Targ`, `Amd64`,
`Arm64`, or `Kraken.AArch64` imports; strictly `std3` axioms) providing:

1. **`U32Kit`:** `UInt8`/`UInt32`/`UInt64` extensionality, subtraction/wrap-around helpers,
   little-endian byte/word bit-packing proofs, `nat_cases_le` linear case-splitting, and
   pure-kernel `bv_omega` / `BvBits` arithmetic bridges.
2. **`CodecRoundTripKit`:** `baSlice` / `List.drop` slice algebra, generic length-prefixed
   counted list codec combinators, tail-recursive worklist encoder/decoder loop combinators,
   and `decode_enum_tag!` / `c0_decide_ite` / `decode_ite_chain` / `emit_dir_equiv!` tactics.
-/

set_option autoImplicit false

namespace LeanQbe.T.Bootstrap0.Codec0Kit

open LeanQbe.T.ByteArrayDecimal
open LeanQbe.T.BvBits

/-! ## 1. `U32Kit`: `UInt8` / `UInt32` / `UInt64` Algebra & Bit-Packing -/

public section

theorem u32_ext {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  (u32_eq_iff a b).mpr h

theorem u32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  c0_bv_bits

theorem u32_ofNat_eq {n : Nat} {c : UInt32} (h : n = c.toNat) : UInt32.ofNat n = c := by
  c0_bv_bits

theorem u32_eq_zero_of_toNat_eq_zero {x : UInt32} (h : x.toNat = 0) : x = 0 := by
  c0_bv_bits

theorem u32_ne_zero_of_toNat_pos {x : UInt32} (h : 0 < x.toNat) : x ≠ 0 := by
  c0_bv_bits

theorem u32_toNat_pos_of_ne_zero {x : UInt32} (h : x ≠ 0) : 1 ≤ x.toNat := by
  c0_bv_bits

theorem u32_ofNat_succ_sub_one {k : Nat} (hk : k + 1 < 2 ^ 32) :
    UInt32.ofNat (k + 1) ≠ 0 ∧ UInt32.ofNat (k + 1) - 1 = UInt32.ofNat k :=
  ⟨by c0_bv_bits, by c0_bv_bits⟩

theorem u32_sub1_toNat {rem : UInt32} {n : Nat} (h : rem.toNat = n + 1) :
    rem ≠ 0 ∧ (rem - 1).toNat = n :=
  ⟨by c0_bv_bits, by c0_bv_bits⟩

theorem u32_sub_ofNat_toNat {fuel : UInt32} {n : Nat} (h : n ≤ fuel.toNat) :
    (fuel - UInt32.ofNat n).toNat = fuel.toNat - n := by
  c0_bv_bits

theorem u32_sub1_ge {fuel : UInt32} {n : Nat} (h : 1 + n ≤ fuel.toNat) :
    n ≤ (fuel - 1).toNat := by
  c0_bv_bits

theorem u32_sub_sub_ofNat {fuel : UInt32} {a b : Nat} (h : a + b ≤ fuel.toNat) :
    fuel - UInt32.ofNat a - UInt32.ofNat b = fuel - UInt32.ofNat (a + b) := by
  let _ := h
  c0_bv_bits

theorem u32_sub1_sub {fuel : UInt32} {n : Nat} (h : 1 + n ≤ fuel.toNat) :
    fuel - 1 - UInt32.ofNat n = fuel - UInt32.ofNat (1 + n) :=
  u32_sub_sub_ofNat (a := 1) (b := n) h

theorem u32_cnt_sub1_add {done : Nat} {rem : UInt32} (hrem : rem ≠ 0) :
    UInt32.ofNat done + 1 + (rem - 1) = UInt32.ofNat done + rem := by
  let _ := hrem
  rw [UInt32.add_assoc]; congr 1; c0_bv_bits

theorem u32_cnt_sub1_lt {done : Nat} {rem : UInt32} (hrem : rem ≠ 0)
    (hlt : done + 1 + rem.toNat < 2 ^ 32) :
    done + 1 + 1 + (rem - 1).toNat < 2 ^ 32 := by
  c0_bv_bits

theorem u32_toNat_sub_of_le_toNat (x y : UInt32) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  c0_bv_bits

theorem u64_toNat_sub_of_le_toNat (x y : UInt64) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  c0_bv_bits

theorem nat_cases_le_step {P : Nat → Prop} {n k : Nat} (hle : n ≤ k + 1)
    (hk : P (k + 1)) (hrest : n ≤ k → P n) : P n :=
  if heq : n = k + 1 then heq ▸ hk else hrest (by omega)

theorem nat_cases_le_zero {P : Nat → Prop} {n : Nat} (hle : n ≤ 0) (h0 : P 0) : P n :=
  (Nat.le_zero.mp hle) ▸ h0

theorem u8_cases_le {P : UInt8 → Prop} (b : UInt8) (k : Nat) (hk : b.toNat ≤ k)
    (h : ∀ n, n ≤ k → P (UInt8.ofNat n)) : P b := by
  rw [← UInt8.ofNat_toNat (x := b)]
  exact h b.toNat hk

private theorem bv8_getLsbD_ge (b : UInt8) {k : Nat} (hk : 8 ≤ k) : b.toBitVec.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hk))

theorem u32_pack_unpack_bytes (b0 b1 b2 b3 : UInt8) :
    let lo := b0.toUInt32 ||| (b1.toUInt32 <<< 8)
    let hi := b2.toUInt32 ||| (b3.toUInt32 <<< 8)
    let v := lo ||| (hi <<< 16)
    v.toUInt8 = b0 ∧ (v >>> 8).toUInt8 = b1 ∧
      (v >>> 16).toUInt8 = b2 ∧ (v >>> 24).toUInt8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
      UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', hi, show i < 32 by omega, show 8 + i < 32 by omega,
      show 16 + i < 32 by omega, show 24 + i < 32 by omega, show ¬ (8 + i < 8) by omega,
      show ¬ (16 + i < 8) by omega, show ¬ (24 + i < 8) by omega, show ¬ (8 + i ≥ 16) by omega,
      show ¬ (16 + i < 16) by omega, show ¬ (24 + i < 16) by omega,
      show ¬ (24 + i - 16 < 8) by omega, show 24 + i - 16 - 8 = i by omega,
      bv8_getLsbD_ge _ (by omega : 8 ≤ 16 + i),
      bv8_getLsbD_ge _ (by omega : 8 ≤ 16 + i - 8),
      bv8_getLsbD_ge _ (by omega : 8 ≤ 24 + i),
      bv8_getLsbD_ge _ (by omega : 8 ≤ 24 + i - 8),
      bv8_getLsbD_ge _ (by omega : 8 ≤ 24 + i - 16)])

theorem u32_of_u8_pack (v : UInt32) :
    (v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8)) |||
      (((v >>> 16).toUInt8.toUInt32 ||| ((v >>> 24).toUInt8.toUInt32 <<< 8)) <<< 16) = v := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) by omega) with
    h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · simp [hi, h0, show ¬ (16 ≤ i) by omega]
  · simp [hi, show ¬ (i < 8) by omega, show ¬ (16 ≤ i) by omega,
      show i - 8 < 8 by omega, show i - 8 < 32 by omega, Nat.add_sub_cancel' h1a]
  · simp [hi, h2a, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
      show i - 16 < 8 by omega, show i - 16 < 32 by omega, Nat.add_sub_cancel' h2a]
  · simp [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i - 8 < 8) by omega,
      show ¬ (i - 16 < 8) by omega, show i - 16 < 32 by omega, show 16 ≤ i by omega,
      show i - 16 - 8 = i - 24 by omega, show i - 24 < 8 by omega,
      show i - 24 < 32 by omega, Nat.add_sub_cancel' h3a]

theorem u64_pack_unpack_u32 (lo hi : UInt32) :
    let v := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    v.toUInt32 = lo ∧ (v >>> 32).toUInt32 = hi := by
  refine ⟨?_, ?_⟩ <;> (
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hlt
    simp [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_toUInt32, UInt32.toBitVec_toUInt64, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', hlt, show i < 64 by omega,
      show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega])

theorem u64_of_u32_pack (v : UInt64) :
    v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32) = v := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_toUInt32, UInt32.toBitVec_toUInt64, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rcases (show i < 32 ∨ (32 ≤ i ∧ i < 64) by omega) with h0 | ⟨h1a, h1b⟩
  · simp [hi, h0]
  · simp [hi, show ¬ (i < 32) by omega, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      Nat.add_sub_cancel' h1a]

end

/-! ## 2. `CodecRoundTripKit`: Byte-Slice, List & Worklist Loop Combinators -/

public section

@[expose] def baSlice (ba : ByteArray) (p0 p1 : Nat) : List UInt8 :=
  (ba.data.toList.drop p0).take (p1 - p0)

theorem ba_data_toList_length (ba : ByteArray) : ba.data.toList.length = ba.size := by
  cases ba; dsimp only [ByteArray.size]; exact Array.length_toList

theorem ba_emptyWithCapacity_data_toList (c : Nat) :
    (ByteArray.emptyWithCapacity c).data.toList = [] := rfl

theorem drop_pos_add (l : List UInt8) (a b : Nat) :
    l.drop (a + b) = (l.drop a).drop b := by rw [List.drop_drop, Nat.add_comm]

theorem drop_cons_step {ba : ByteArray} {pos : Nat} {b : UInt8} {rest : List UInt8}
    (h : ba.data.toList.drop pos = b :: rest) :
    ba.data.toList.drop (pos + 1) = rest := by
  rw [drop_pos_add, h]; rfl

theorem drop_append_step {ba : ByteArray} {pos : Nat} {xs rest : List UInt8}
    (h : ba.data.toList.drop pos = xs ++ rest) :
    ba.data.toList.drop (pos + xs.length) = rest := by
  rw [drop_pos_add, h, List.drop_left]

theorem drop_eq_cons_iff (ba : ByteArray) (pos : Nat) (b : UInt8) (rest : List UInt8) :
    (∃ (h : pos < ba.size), ba[pos]'h = b ∧ ba.data.toList.drop (pos + 1) = rest) ↔
      ba.data.toList.drop pos = b :: rest := by
  constructor
  · rintro ⟨h, hb, hdrop⟩
    have hlen : pos < ba.data.toList.length := by rw [ba_data_toList_length]; exact h
    have hget : ba[pos]'h = ba.data.toList[pos]'hlen := rfl
    rw [List.drop_eq_getElem_cons hlen, hdrop, ← hget, hb]
  · intro hdrop
    have hlen : pos < ba.data.toList.length := by
      cases Nat.lt_or_ge pos ba.data.toList.length with
      | inl h => exact h | inr h => rw [List.drop_eq_nil_of_le h] at hdrop; cases hdrop
    have h : pos < ba.size := by rw [← ba_data_toList_length]; exact hlen
    refine ⟨h, ?_, drop_cons_step hdrop⟩
    have hcons := List.drop_eq_getElem_cons hlen; rw [hdrop] at hcons
    injection hcons with hhead _; exact hhead.symm

theorem baSlice_zero_self (ba : ByteArray) : baSlice ba 0 ba.size = ba.data.toList := by
  dsimp only [baSlice]; rw [List.drop_zero, Nat.sub_zero, ← ba_data_toList_length, List.take_length]

theorem baSlice_self (ba : ByteArray) (p : Nat) : baSlice ba p p = [] := by
  dsimp only [baSlice]; rw [Nat.sub_self, List.take_zero]

theorem baSlice_trans {ba : ByteArray} {p0 p1 p2 : Nat}
    (h01 : p0 ≤ p1) (h12 : p1 ≤ p2) :
    baSlice ba p0 p2 = baSlice ba p0 p1 ++ baSlice ba p1 p2 := by
  dsimp only [baSlice]
  have hdrop : ba.data.toList.drop p1 = (ba.data.toList.drop p0).drop (p1 - p0) := by
    rw [← drop_pos_add, Nat.add_sub_cancel' h01]
  rw [hdrop, (by omega : p2 - p0 = (p1 - p0) + (p2 - p1)), List.take_add]

theorem baSlice_cat {ba : ByteArray} {p0 p1 p2 : Nat} {xs ys : List UInt8}
    (h01 : p0 ≤ p1) (h12 : p1 ≤ p2)
    (hs1 : baSlice ba p0 p1 = xs) (hs2 : baSlice ba p1 p2 = ys) :
    baSlice ba p0 p2 = xs ++ ys := by
  rw [baSlice_trans h01 h12, hs1, hs2]

theorem baSlice_of_drop_prefix {ba : ByteArray} {pos : Nat} {xs rest : List UInt8}
    (hdrop : ba.data.toList.drop pos = xs ++ rest) :
    baSlice ba pos (pos + xs.length) = xs ∧ ba.data.toList.drop (pos + xs.length) = rest :=
  ⟨by dsimp only [baSlice]; rw [hdrop, Nat.add_sub_cancel_left, List.take_left],
    drop_append_step hdrop⟩

theorem dite_true_eq {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h' : p then a h' else b h') = a h := by
  cases ‹Decidable p› with | isTrue _ => rfl | isFalse hn => exact absurd h hn

theorem dite_false_eq {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : ¬ p) : (if h' : p then a h' else b h') = b h := by
  cases ‹Decidable p› with | isTrue hp => exact absurd hp h | isFalse _ => rfl

theorem ite_true_eq {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with | isTrue _ => rfl | isFalse hn => exact absurd h hn

theorem ite_false_eq {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  cases ‹Decidable p› with | isTrue hp => exact absurd hp h | isFalse _ => rfl

theorem ite_false_beq {α : Type _} [BEq α] [LawfulBEq α] {x y : α} {β : Sort _} {a b : β}
    (hne : x ≠ y) : (if (x == y) = true then a else b) = b :=
  ite_false_eq fun hb => hne (beq_iff_eq.mp hb)

/-! ### Generic Length, Reverse, Counted List & Worklist Loop Combinators -/

theorem lenU32_eq_of_steps {α : Type} (lenFn : List α → UInt32 → UInt32)
    (hNil : ∀ acc, lenFn [] acc = acc)
    (hCons : ∀ x xs acc, lenFn (x :: xs) acc = lenFn xs (acc + 1)) :
    ∀ (xs : List α) (acc : UInt32), lenFn xs acc = acc + UInt32.ofNat xs.length
  | [], acc => by rw [hNil, List.length_nil]; exact (UInt32.add_zero acc).symm
  | x :: xs, acc => by
    rw [hCons, lenU32_eq_of_steps lenFn hNil hCons xs (acc + 1),
      List.length_cons, Nat.add_comm, UInt32.ofNat_add, UInt32.add_assoc]; rfl

theorem revList_eq_of_steps {α : Type} (revFn : List α → List α → List α)
    (hNil : ∀ acc, revFn [] acc = acc)
    (hCons : ∀ x xs acc, revFn (x :: xs) acc = revFn xs (x :: acc)) :
    ∀ (xs acc : List α), revFn xs acc = xs.reverse ++ acc
  | [], acc => hNil acc
  | x :: xs, acc => by
    rw [hCons, revList_eq_of_steps revFn hNil hCons xs (x :: acc),
      List.reverse_cons, List.append_assoc]; rfl

theorem encodeListLoop_bytes_of_steps {α : Type}
    (encLoop : ByteArray → List α → ByteArray) (encElem : ByteArray → α → ByteArray)
    (elemBytes : α → List UInt8) (seqBytes : List α → List UInt8)
    (hNil : ∀ ba, encLoop ba [] = ba)
    (hCons : ∀ ba x xs, encLoop ba (x :: xs) = encLoop (encElem ba x) xs)
    (hElem : ∀ ba x, (encElem ba x).data.toList = ba.data.toList ++ elemBytes x)
    (hSeqNil : seqBytes [] = [])
    (hSeqCons : ∀ x xs, seqBytes (x :: xs) = elemBytes x ++ seqBytes xs) :
    ∀ (xs : List α) (ba : ByteArray),
      (encLoop ba xs).data.toList = ba.data.toList ++ seqBytes xs
  | [], ba => by rw [hNil, hSeqNil, List.append_nil]
  | x :: xs, ba => by
    rw [hCons, encodeListLoop_bytes_of_steps encLoop encElem elemBytes seqBytes
      hNil hCons hElem hSeqNil hSeqCons xs (encElem ba x), hElem, hSeqCons, List.append_assoc]

theorem decodeListLoop_of_bytes_of_steps {α Res : Type}
    (mkOk : List α → Nat → Res)
    (decLoop : ByteArray → Nat → UInt32 → List α → Res)
    (decElem : ByteArray → Nat → α → Nat → Prop)
    (revFn : List α → List α → List α)
    (elemBytes : α → List UInt8) (seqBytes : List α → List UInt8)
    (elemOk : α → Prop)
    (hDone : ∀ ba pos acc, decLoop ba pos 0 acc = mkOk (revFn acc []) pos)
    (hStep : ∀ ba pos rem acc x pos1, rem ≠ 0 → decElem ba pos x pos1 →
      decLoop ba pos rem acc = decLoop ba pos1 (rem - 1) (x :: acc))
    (hRev : ∀ xs acc, revFn xs acc = xs.reverse ++ acc)
    (hSeqNil : seqBytes [] = [])
    (hSeqCons : ∀ x xs, seqBytes (x :: xs) = elemBytes x ++ seqBytes xs)
    (hDec : ∀ ba pos x rest, elemOk x →
      ba.data.toList.drop pos = elemBytes x ++ rest →
      decElem ba pos x (pos + (elemBytes x).length))
    (ba : ByteArray) :
    ∀ (xs acc : List α) (pos : Nat) (rem : UInt32) (rest : List UInt8),
      rem.toNat = xs.length → (∀ x ∈ xs, elemOk x) →
      ba.data.toList.drop pos = seqBytes xs ++ rest →
      decLoop ba pos rem acc = mkOk (acc.reverse ++ xs) (pos + (seqBytes xs).length)
  | [], acc, pos, rem, _, hlen, _, _ => by
    have hz : rem = 0 := u32_ext (by simpa using hlen)
    subst hz; rw [hDone, hRev, List.append_nil, hSeqNil, List.length_nil, Nat.add_zero]
  | x :: xs, acc, pos, rem, rest, hlen, hbx, hdrop => by
    obtain ⟨hne, hrem1⟩ := u32_sub1_toNat (by simpa using hlen)
    rw [hSeqCons] at hdrop
    have hd1 : ba.data.toList.drop (pos + (elemBytes x).length) = seqBytes xs ++ rest := by
      rw [drop_pos_add, hdrop, List.append_assoc, List.drop_left]
    have hde := hDec ba pos x (seqBytes xs ++ rest) (hbx x (List.mem_cons_self ..))
      (by simpa [List.append_assoc] using hdrop)
    rw [hStep ba pos rem acc x (pos + (elemBytes x).length) hne hde,
      decodeListLoop_of_bytes_of_steps mkOk decLoop decElem revFn elemBytes seqBytes
        elemOk hDone hStep hRev hSeqNil hSeqCons hDec ba xs (x :: acc)
        (pos + (elemBytes x).length) (rem - 1) rest hrem1
        (fun y hy => hbx y (List.mem_cons_of_mem x hy)) hd1]
    rw [hSeqCons, List.length_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_assoc]

theorem decodeListLoop_ok_bytes_of_steps {α Res : Type}
    (mkOk : List α → Nat → Res)
    (decLoop : ByteArray → Nat → UInt32 → List α → Res)
    (revFn : List α → List α → List α)
    (elemBytes : α → List UInt8) (seqBytes : List α → List UInt8)
    (elemOk : α → Prop)
    (hZero : ∀ ba pos acc res pos',
      decLoop ba pos 0 acc = mkOk res pos' → res = revFn acc [] ∧ pos' = pos)
    (hSucc : ∀ ba pos rem acc res pos', rem ≠ 0 →
      decLoop ba pos rem acc = mkOk res pos' →
      ∃ x p1, pos ≤ p1 ∧ (pos ≤ ba.size → p1 ≤ ba.size) ∧ elemOk x ∧
        baSlice ba pos p1 = elemBytes x ∧ decLoop ba p1 (rem - 1) (x :: acc) = mkOk res pos')
    (hRev : ∀ xs acc, revFn xs acc = xs.reverse ++ acc)
    (hSeqNil : seqBytes [] = [])
    (hSeqCons : ∀ x xs, seqBytes (x :: xs) = elemBytes x ++ seqBytes xs)
    (ba : ByteArray) :
    ∀ (n pos : Nat) (rem : UInt32) (acc res : List α) (pos' : Nat),
      rem.toNat = n → decLoop ba pos rem acc = mkOk res pos' →
      pos ≤ pos' ∧ (pos ≤ ba.size → pos' ≤ ba.size) ∧
        ∃ tail : List α, tail.length = n ∧ res = acc.reverse ++ tail ∧
          (∀ x ∈ tail, elemOk x) ∧ baSlice ba pos pos' = seqBytes tail
  | 0, pos, rem, acc, res, pos', hn, h => by
    have hz : rem = 0 := u32_ext (by simpa using hn)
    subst hz
    obtain ⟨rfl, rfl⟩ := hZero ba pos acc res pos' h
    rw [hRev, List.append_nil]
    exact ⟨Nat.le_refl _, fun hp => hp, [], rfl, (List.append_nil _).symm,
      (fun _ hc => by cases hc), by rw [baSlice_self, hSeqNil]⟩
  | n + 1, pos, rem, acc, res, pos', hn, h => by
    obtain ⟨hne, hrem1⟩ := u32_sub1_toNat hn
    obtain ⟨x, p1, h01, h1s, hbx, hs1, hnext⟩ := hSucc ba pos rem acc res pos' hne h
    obtain ⟨h12, h2s, tail, hlen, hres, hbt, hs2⟩ :=
      decodeListLoop_ok_bytes_of_steps mkOk decLoop revFn elemBytes seqBytes elemOk
        hZero hSucc hRev hSeqNil hSeqCons ba n p1 (rem - 1) (x :: acc) res pos' hrem1 hnext
    refine ⟨Nat.le_trans h01 h12, fun hp => h2s (h1s hp), x :: tail, by simp [hlen], ?_, ?_, ?_⟩
    · rw [hres, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro y hy; cases hy with | head => exact hbx | tail _ hy' => exact hbt y hy'
    · rw [baSlice_cat h01 h12 hs1 hs2, hSeqCons]

theorem encodeList_bytes_of_steps {α : Type}
    (encList : ByteArray → List α → ByteArray) (encLoop : ByteArray → List α → ByteArray)
    (encU32 : ByteArray → UInt32 → ByteArray) (lenFn : List α → UInt32 → UInt32)
    (u32B : UInt32 → List UInt8) (seqB : List α → List UInt8) (listB : List α → List UInt8)
    (hDef : ∀ ba xs, encList ba xs = encLoop (encU32 ba (lenFn xs 0)) xs)
    (hLoop : ∀ xs ba, (encLoop ba xs).data.toList = ba.data.toList ++ seqB xs)
    (hU32 : ∀ ba v, (encU32 ba v).data.toList = ba.data.toList ++ u32B v)
    (hLen : ∀ xs acc, lenFn xs acc = acc + UInt32.ofNat xs.length)
    (hList : ∀ xs, listB xs = u32B (UInt32.ofNat xs.length) ++ seqB xs)
    (ba : ByteArray) (xs : List α) :
    (encList ba xs).data.toList = ba.data.toList ++ listB xs := by
  rw [hDef, hLoop, hU32, hLen, UInt32.zero_add, hList, List.append_assoc]

theorem decodeList_of_bytes_of_steps {α Res : Type}
    (mkOk : List α → Nat → Res)
    (decList : ByteArray → Nat → Res)
    (decLoop : ByteArray → Nat → UInt32 → List α → Res)
    (decU32 : ByteArray → Nat → UInt32 → Nat → Prop)
    (u32B : UInt32 → List UInt8) (seqB : List α → List UInt8) (listB : List α → List UInt8)
    (elemOk : α → Prop)
    (hDef : ∀ ba pos v, decU32 ba pos v (pos + 4) →
      decList ba pos = decLoop ba (pos + 4) v [])
    (hU32 : ∀ ba pos v rest, ba.data.toList.drop pos = u32B v ++ rest →
      decU32 ba pos v (pos + 4))
    (hLoop : ∀ ba xs acc pos rem rest,
      rem.toNat = xs.length → (∀ x ∈ xs, elemOk x) →
      ba.data.toList.drop pos = seqB xs ++ rest →
      decLoop ba pos rem acc = mkOk (acc.reverse ++ xs) (pos + (seqB xs).length))
    (hU32Len : ∀ v, (u32B v).length = 4)
    (hList : ∀ xs, listB xs = u32B (UInt32.ofNat xs.length) ++ seqB xs)
    (ba : ByteArray) (pos : Nat) (xs : List α) (rest : List UInt8)
    (hb : xs.length < 2 ^ 32) (hbx : ∀ x ∈ xs, elemOk x)
    (h : ba.data.toList.drop pos = listB xs ++ rest) :
    decList ba pos = mkOk xs (pos + (listB xs).length) := by
  rw [hList, List.append_assoc] at h
  have hd1 : ba.data.toList.drop (pos + 4) = seqB xs ++ rest := by
    have h4 : (u32B (UInt32.ofNat xs.length)).length = 4 := hU32Len _
    rw [← h4, drop_append_step h]
  have hu := hU32 ba pos (UInt32.ofNat xs.length) (seqB xs ++ rest) h
  rw [hDef ba pos (UInt32.ofNat xs.length) hu,
    hLoop ba xs [] (pos + 4) (UInt32.ofNat xs.length) rest (u32_ofNat_toNat_lt hb) hbx hd1]
  rw [List.reverse_nil, List.nil_append, hList, List.length_append, hU32Len, Nat.add_assoc]

theorem decodeList_ok_bytes_of_steps {α Res : Type}
    (mkOk : List α → Nat → Res)
    (decList : ByteArray → Nat → Res)
    (decLoop : ByteArray → Nat → UInt32 → List α → Res)
    (decU32Ok : ByteArray → Nat → UInt32 → Nat → Prop)
    (u32B : UInt32 → List UInt8) (seqB : List α → List UInt8) (listB : List α → List UInt8)
    (elemOk : α → Prop)
    (hMatch : ∀ ba pos res pos', decList ba pos = mkOk res pos' →
      ∃ cnt p1, decU32Ok ba pos cnt p1 ∧ decLoop ba p1 cnt [] = mkOk res pos')
    (hU32 : ∀ ba pos cnt p1, decU32Ok ba pos cnt p1 →
      pos ≤ p1 ∧ p1 ≤ ba.size ∧ p1 = pos + 4 ∧ baSlice ba pos p1 = u32B cnt)
    (hLoop : ∀ ba n pos rem acc res pos',
      rem.toNat = n → decLoop ba pos rem acc = mkOk res pos' →
      pos ≤ pos' ∧ (pos ≤ ba.size → pos' ≤ ba.size) ∧
        ∃ tail : List α, tail.length = n ∧ res = acc.reverse ++ tail ∧
          (∀ x ∈ tail, elemOk x) ∧ baSlice ba pos pos' = seqB tail)
    (hList : ∀ xs, listB xs = u32B (UInt32.ofNat xs.length) ++ seqB xs)
    (ba : ByteArray) (pos : Nat) (xs : List α) (pos' : Nat)
    (h : decList ba pos = mkOk xs pos') :
    pos ≤ pos' ∧ pos' ≤ ba.size ∧ xs.length < 2 ^ 32 ∧
      (∀ x ∈ xs, elemOk x) ∧ baSlice ba pos pos' = listB xs := by
  obtain ⟨cnt, p1, h32, hlp⟩ := hMatch ba pos xs pos' h
  obtain ⟨h01, h1s, hp1, hs1⟩ := hU32 ba pos cnt p1 h32
  subst hp1
  obtain ⟨h12, h2s, tail, hlen, hres, hbt, hs2⟩ :=
    hLoop ba cnt.toNat (pos + 4) cnt [] xs pos' rfl hlp
  rw [List.reverse_nil, List.nil_append] at hres
  subst xs
  refine ⟨by omega, h2s h1s, by rw [hlen]; exact cnt.toNat_lt, hbt, ?_⟩
  rw [baSlice_cat (by omega) h12 hs1 hs2, hList, u32_ofNat_eq hlen]

theorem worklist_enc_bytes_of_steps {Item : Type}
    (workFn : ByteArray → List Item → ByteArray)
    (stepFn : ByteArray → Item → List Item → ByteArray × List Item)
    (weight : List Item → Nat) (encBytes : List Item → List UInt8)
    (hNil : ∀ ba, workFn ba [] = ba)
    (hCons : ∀ ba item rest, workFn ba (item :: rest) =
      let s := stepFn ba item rest; workFn s.1 s.2)
    (hEncNil : encBytes [] = [])
    (hLt : ∀ ba item rest, weight (stepFn ba item rest).2 < weight (item :: rest))
    (hStep : ∀ ba item rest,
      (stepFn ba item rest).1.data.toList ++ encBytes (stepFn ba item rest).2 =
        ba.data.toList ++ encBytes (item :: rest)) :
    ∀ (w : Nat) (work : List Item) (ba : ByteArray),
      weight work = w → (workFn ba work).data.toList = ba.data.toList ++ encBytes work
  | _, [], ba, _ => by rw [hNil, hEncNil, List.append_nil]
  | w, item :: rest, ba, hw => by
    have hlt : weight (stepFn ba item rest).2 < w := by rw [← hw]; exact hLt ba item rest
    have ih := worklist_enc_bytes_of_steps workFn stepFn weight encBytes hNil hCons hEncNil hLt
      hStep (weight (stepFn ba item rest).2) (stepFn ba item rest).2
      (stepFn ba item rest).1 rfl
    rw [hCons, ih, hStep]
termination_by w => w

end

/-! ## 3. Meta Infrastructure: Tag/Slice Tactics & `emit_dir_equiv!` -/

public section

/-- Inversion helpers for guarded `if` / `Option` decoder branches. -/
public theorem ite_none_eq_some {α} {c : Prop} [Decidable c] {a : Option α} {r : α}
    (h : (if c then a else none) = some r) : c ∧ a = some r := by
  by_cases hc : c <;> simp_all

private theorem ite_eq_left_rfl {c : Prop} [Decidable c] {α : Sort _} {a : α} :
    (if c then a else a) = a := by by_cases h : c <;> simp [h]
private theorem ite_eq_left_true {α : Sort _} {a b : α} :
    (if true = true then a else b) = a := ite_true_eq rfl
private theorem ite_eq_right_false {α : Sort _} {a b : α} :
    (if false = true then a else b) = b := ite_false_eq Bool.false_ne_true

fc_recipe! c0DecideIteR :=
  "repeat (first | rw [LeanQbe.T.Bootstrap0.Codec0Kit.ite_true_eq (by decide)] \
    | rw [LeanQbe.T.Bootstrap0.Codec0Kit.ite_false_eq (by decide)])"
fc_recipe! c0DecideIteAtR (h) :=
  "repeat (first | rw [LeanQbe.T.Bootstrap0.Codec0Kit.ite_true_eq (by decide)] at $h \
    | rw [LeanQbe.T.Bootstrap0.Codec0Kit.ite_false_eq (by decide)] at $h)"

syntax (name := c0DecideIteTac) "c0_decide_ite" : tactic
syntax (name := c0DecideIteAtTac) "c0_decide_ite_at " ident : tactic
syntax (name := codecMatch2Tac)
  "codec_match " ident " , " ident " , " ident " ← " term " at " ident : tactic
syntax (name := codecMatch3Tac)
  "codec_match " ident " , " ident " , " ident " , " ident " ← " term " at " ident : tactic
syntax (name := codecMatch4Tac)
  "codec_match " ident " , " ident " , " ident " , " ident " , " ident
  " ← " term " at " ident : tactic
syntax (name := codecOptTac) "codec_opt " ident " , " ident " ← " term " at " ident : tactic
syntax (name := codecStepTac)
  "codec_step " ident " , " ident " , " ident " ← " term " at " ident : tactic
syntax (name := u8SplitLeTac) "u8_split_le " term " with " tactic : tactic
syntax (name := decodeIteChainTac)
  "decode_ite_chain " ident " with " tactic " else " tactic : tactic

fc_recipe! decodeEnumTagR (dec h ba pos) := "dsimp only [$dec] at $h; \
  cases hu : LeanQbe.T.Bootstrap0.Codec0.decodeU8 ($ba) ($pos) with \
  | none => rw [hu] at $h; cases $h \
  | ok b p1 => rw [hu] at $h; (try dsimp only at $h); \
    obtain ⟨h01, h1s, hp1, hsl⟩ := \
      LeanQbe.T.Bootstrap0.Codec0Spec.decodeU8_ok_bytes ($ba) ($pos) b p1 hu; \
    decode_ite_chain $h with (cases $h; subst hp1; exact ⟨h01, h1s, rfl, hsl⟩) else (cases $h)"

syntax (name := decodeEnumTagTac) "decode_enum_tag! " ident ident ident : tactic
syntax (name := baSliceJoinTac) "ba_slice_join" "[" term,* "]" : tactic
syntax (name := regEmitDirEquivCmd)
  "register_emit_dir_equiv! " "[" ident,* "]" "[" ident,* "]" : command
syntax (name := emitDirEquivTac) "emit_dir_equiv!" : tactic

end

meta section

open Lean Meta Elab Tactic Command

private def c0RunR (nm : Name) (args : Array Syntax := #[]) : TacticM Unit :=
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl (mkIdent (`LeanQbe.T.Bootstrap0.Codec0Kit ++ nm)) args

private def findLocalFVar (g : MVarId) (nm : Name) : MetaM FVarId := g.withContext do
  let some d := (← getLCtx).findFromUserName? nm | throwError "unknown hypothesis `{nm}`"
  return d.fvarId

private def tryDsimp (g : MVarId) (consts : List Name) (fvar? : Option FVarId)
    (wildcard := false) : MetaM MVarId := do
  try
    let mut thms : SimpTheorems := {}
    for c in consts do
      if ← isProp (← getConstVal c).type then thms ← thms.addConst c
      else thms := thms.addSimpEntry (.toUnfold c)
    let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (fvs, simTgt) ← g.withContext do
      if wildcard then pure (← g.getNondepPropHyps, true)
      else match fvar? with | none => pure (#[], true) | some fv => pure (#[fv], false)
    let (some g', _) ← dsimpGoal g ctx #[] (simplifyTarget := simTgt) (fvarIdsToSimp := fvs)
      | return g
    return g'
  catch _ => return g

private def rwExprAt (g : MVarId) (pf : Expr) (fvar? : Option FVarId) :
    MetaM (MVarId × List MVarId) := g.withContext do
  match fvar? with
  | none =>
    let r ← g.rewrite (← instantiateMVars (← g.getType)) pf
    return (← g.replaceTargetEq r.eNew r.eqProof, r.mvarIds)
  | some fv =>
    let r ← g.rewrite (← instantiateMVars (← fv.getType)) pf
    return ((← g.replaceLocalDecl fv r.eNew r.eqProof).mvarId, r.mvarIds)

@[tactic c0DecideIteTac] public def evalC0DecideIte : Tactic := fun _ => c0RunR `c0DecideIteR
@[tactic c0DecideIteAtTac] public def evalC0DecideIteAt : Tactic := fun s =>
  c0RunR `c0DecideIteAtR #[s[1]]

private def rwHypByName (g : MVarId) (hvName hName : Name) : MetaM MVarId := do
  let (g1, _) ← rwExprAt g (mkFVar (← findLocalFVar g hvName)) (some (← findLocalFVar g hName))
  tryDsimp g1 [] (some (← findLocalFVar g1 hName))

private def runCodecMatchStx (isStep : Bool) (eStx : Syntax) (hvName hName : Name)
    (varNames : List Name) : TacticM Unit := do
  let g :: gs ← getGoals | throwNoGoalsToBeSolved
  let eExpr ← g.withContext do
    let e ← elabTerm eStx none; Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let (fvs, g1) ← g.generalize #[{ expr := eExpr, hName? := some hvName }]
  let sgs ← g1.cases fvs[0]! #[{}, { varNames }]
  if hsz : sgs.size = 2 then
    let gN ← rwHypByName sgs[0].mvarId hvName hName
    let hNFv ← findLocalFVar gN hName
    let remNone : List MVarId ← if isStep then
      let gN' ← Lean.Meta.subst gN hNFv
      if ← gN'.withContext do isDefEq (← gN'.getType) (mkConst ``True) then
        gN'.assign (mkConst ``True.intro); pure []
      else pure [gN']
    else pure ((← gN.cases hNFv).toList.map (·.mvarId))
    let gO ← rwHypByName sgs[1].mvarId hvName hName
    setGoals (remNone ++ [gO] ++ gs)
  else throwError "codec_match: expected 2 constructor branches"

@[tactic codecMatch2Tac] public def evalCodecMatch2 : Tactic := fun s =>
  runCodecMatchStx false s[7] s[5].getId s[9].getId [s[1].getId, s[3].getId]
@[tactic codecMatch3Tac] public def evalCodecMatch3 : Tactic := fun s =>
  runCodecMatchStx false s[9] s[7].getId s[11].getId [s[1].getId, s[3].getId, s[5].getId]
@[tactic codecMatch4Tac] public def evalCodecMatch4 : Tactic := fun s =>
  runCodecMatchStx false s[11] s[9].getId s[13].getId
    [s[1].getId, s[3].getId, s[5].getId, s[7].getId]
@[tactic codecOptTac] public def evalCodecOpt : Tactic := fun s =>
  runCodecMatchStx false s[5] s[3].getId s[7].getId [s[1].getId]
@[tactic codecStepTac] public def evalCodecStep : Tactic := fun s =>
  runCodecMatchStx true s[7] s[5].getId s[9].getId [s[1].getId, s[3].getId]

private partial def runU8CasesLoop (predNat : Expr) (nFv hnFv : FVarId) (tac : Syntax) :
    Nat → TacticM Unit
  | 0 => do
    let g :: gs ← getGoals | return
    let [g0] ← g.withContext do
        g.apply (← mkAppOptM ``Codec0Kit.nat_cases_le_zero
          #[some predNat, some (mkFVar nFv), some (mkFVar hnFv)])
      | throwError "u8_split_le: nat_cases_le_zero failed"
    setGoals [← tryDsimp g0 [] none]; evalTactic tac; setGoals ((← getGoals) ++ gs)
  | k + 1 => do
    let g :: gs ← getGoals | return
    let [gCase, gRest0] ← g.withContext do
        g.apply (← mkAppOptM ``Codec0Kit.nat_cases_le_step
          #[some predNat, some (mkFVar nFv), some (mkNatLit k), some (mkFVar hnFv)])
      | throwError "u8_split_le: nat_cases_le_step failed"
    setGoals [← tryDsimp gCase [] none]; evalTactic tac; let rem ← getGoals
    let (hnNext, gRest) ← gRest0.intro (← gRest0.withContext (mkFreshUserName `_hle))
    setGoals [gRest]; runU8CasesLoop predNat nFv hnNext tac k
    setGoals ((← getGoals) ++ rem ++ gs)

@[tactic u8SplitLeTac] public def evalU8SplitLe : Tactic := fun s => do
  let g :: gs ← getGoals | throwNoGoalsToBeSolved
  let (pred, predNat, bE, hkE, k) ← g.withContext do
    let hkE ← elabTerm s[1] none; let hkTy ← whnf (← inferType hkE)
    let some (lhsE, rhsE) := hkTy.app2? ``Nat.le |
      throwError "u8_split_le: expected `b.toNat ≤ k`, got {hkTy}"
    let some k ← Meta.getNatValue? (← whnf rhsE) |
      throwError "u8_split_le: upper bound must be a numeral, got {rhsE}"
    let some bE := (if lhsE.isAppOfArity ``UInt8.toNat 1 then some lhsE.appArg! else none) |
      throwError "u8_split_le: expected `b.toNat ≤ k`, got {hkTy}"
    let pred := mkLambda `_b .default (mkConst ``UInt8)
      (← Meta.kabstract (← instantiateMVars (← g.getType)) bE)
    return (pred, mkLambda `_m .default (mkConst ``Nat)
      (mkApp pred (mkApp (mkConst ``UInt8.ofNat) (mkBVar 0))), bE, hkE, k)
  let [gMain] ← g.withContext do
      g.apply (← mkAppOptM ``Codec0Kit.u8_cases_le
        #[some pred, some bE, some (mkNatLit k), some hkE])
    | throwError "u8_split_le: u8_cases_le failed"
  let (nFv, g00) ← gMain.intro1P; let (hnFv, g0) ← g00.intro1P
  setGoals [g0]; runU8CasesLoop predNat nFv hnFv s[3] k; setGoals ((← getGoals) ++ gs)

private partial def runDecodeIteChainM (hStx leafTac elseTac : Syntax) (fuel : Nat) :
    TacticM Unit := do
  if fuel == 0 then return
  let g :: gs ← getGoals | return
  let hName := hStx.getId
  let info? ← g.withContext do
    let some decl := (← getLCtx).findFromUserName? hName | return none
    let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | return none
    if lhs.isAppOfArity ``ite 5 && (lhs.getArg! 1).isAppOfArity ``Eq 3 &&
        ((lhs.getArg! 1).getArg! 1).isAppOfArity ``BEq.beq 4 then
      let beq := (lhs.getArg! 1).getArg! 1
      return some (← mkEq (beq.getArg! 2) (beq.getArg! 3),
        lhs.getArg! 0, lhs.getArg! 3, lhs.getArg! 4)
    return none
  let some (eqProp, β, aE, bE) := info? | do evalTactic elseTac; return
  let [gT0, gF0] ← g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      g.apply (← mkAppOptM ``Decidable.byCases #[some eqProp, some tgt])
    | throwError "decode_ite_chain: Decidable.byCases failed"
  let (hTagT, gTrue0) ← gT0.intro (← gT0.withContext (mkFreshUserName `hTag))
  setGoals [← Lean.Meta.subst gTrue0 hTagT]
  c0RunR `c0DecideIteAtR #[hStx]; evalTactic leafTac; let rem1 ← getGoals
  let (hTagF, gFalse0) ← gF0.intro (← gF0.withContext (mkFreshUserName `hTag))
  let (gFalse1, _) ← gFalse0.withContext do
    let pf ← mkAppOptM ``Codec0Kit.ite_false_beq
      #[none, none, none, none, none, some β, some aE, some bE, some (mkFVar hTagF)]
    rwExprAt gFalse0 pf (some (← findLocalFVar gFalse0 hName))
  setGoals [gFalse1]; runDecodeIteChainM hStx leafTac elseTac (fuel - 1)
  setGoals (rem1 ++ (← getGoals) ++ gs)

@[tactic decodeIteChainTac] public def evalDecodeIteChain : Tactic := fun s =>
  runDecodeIteChainM s[1] s[3] s[5] 32

@[tactic decodeEnumTagTac] public def evalDecodeEnumTag : Tactic := fun s => do
  let g0 ← getMainGoal
  let (baStr, posStr) ← g0.withContext do
    let some (_, lhs, _) := (← instantiateMVars (← (← findLocalFVar g0 s[3].getId).getType)).eq? |
      throwError "decode_enum_tag!: expected equality in `{s[3]}`"
    let args := lhs.getAppArgs
    if args.size < 2 then throwError "decode_enum_tag!: expected `dec ba pos` in `{s[3]}`"
    return ((← PrettyPrinter.ppExpr args[args.size - 2]!).pretty,
      (← PrettyPrinter.ppExpr args[args.size - 1]!).pretty)
  c0RunR `decodeEnumTagR #[s[1], s[3], .atom .none baStr, .atom .none posStr]

@[tactic baSliceJoinTac] public def evalBaSliceJoin : Tactic := fun s => do
  let hArr := s[2].getSepArgs; if hArr.isEmpty then return
  let fnNm? ← withMainContext do
    let some (_, lhs, _) := (← whnf (← inferType (← elabTerm hArr[0]! none))).eq? | return none
    match lhs.getAppFn.constName? with
    | some fnNm => return if fnNm == ``Codec0Kit.baSlice then none else some fnNm
    | none => return none
  if let some fnNm := fnNm? then replaceMainGoal [← tryDsimp (← getMainGoal) [fnNm] none true]
  let n := hArr.size
  for i in [:n - 1] do
    let g :: tail ← getGoals | return
    let (hE, pMid) ← g.withContext do
      let hE ← elabTerm hArr[i]! none
      let some (_, lhs, _) := (← whnf (← inferType hE)).eq? |
        throwError "ba_slice_join: expected `baSlice ... = ...`"
      let args := lhs.getAppArgs
      if args.size < 3 then throwError "ba_slice_join: expected `baSlice ba p0 p1`"
      return (hE, args[2]!)
    let (g1, mvs) ← g.withContext do
      let fn ← mkConstWithFreshMVarLevels ``Codec0Kit.baSlice_trans
      let (mvs, _, _) ← forallMetaTelescope (← inferType fn)
      discard <| isDefEq mvs[2]! pMid
      return ((← rwExprAt g (mkAppN fn mvs) none).1, [mvs[4]!.mvarId!, mvs[5]!.mvarId!])
    for mv in mvs do unless ← mv.isAssigned do setGoals [mv]; Omega.omegaDefault
    let (g2, mvs2) ← rwExprAt g1 hE none; setGoals (g2 :: mvs2 ++ tail)
  let g :: tail ← getGoals | return
  let (g1, mvs) ← rwExprAt g (← g.withContext (elabTerm hArr[n - 1]! none)) none
  setGoals (g1 :: mvs ++ tail)
  try
    let mut thms ← simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)
    for c in [``List.append_assoc, ``List.cons_append, ``List.nil_append] do thms ← thms.addConst c
    let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let _ ← simpLocation ctx #[← Simp.getSimprocs] none (.targets #[] true)
  catch _ => pure ()
  if let g :: _ := ← getGoals then try g.refl catch _ => pure ()

private structure EmitDirEquivCfg where
  defs : Array Name := #[]
  rws : Array Name := #[]
  deriving Inhabited

private initialize emitDirEquivExt :
    SimpleScopedEnvExtension (Array Name × Array Name) EmitDirEquivCfg ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun cfg (ds, rs) => { defs := cfg.defs ++ ds, rws := cfg.rws ++ rs }
  }

@[command_elab regEmitDirEquivCmd] public def elabRegEmitDirEquiv : CommandElab := fun s => do
  let ds ← s[2].getSepArgs.mapM (liftCoreM <| realizeGlobalConstNoOverload ·)
  let rs ← s[5].getSepArgs.mapM (liftCoreM <| realizeGlobalConstNoOverload ·)
  liftCoreM <| modifyEnv fun env => emitDirEquivExt.addEntry env (ds, rs)

@[tactic emitDirEquivTac] public def evalEmitDirEquiv : Tactic := fun _ => do
  let cfg := emitDirEquivExt.getState (← getEnv)
  if !cfg.defs.isEmpty then replaceMainGoal [← tryDsimp (← getMainGoal) cfg.defs.toList none]
  let rws : List Name :=
    [``ite_eq_left_rfl, ``ite_eq_left_true, ``ite_eq_right_false] ++ cfg.rws.toList
  let mut progress := true
  while progress do
    progress := false
    let g :: tail ← getGoals | break
    for r in rws do
      let ok ← try
        let (g', mvs) ← g.withContext do rwExprAt g (← mkConstWithFreshMVarLevels r) none
        if mvs.isEmpty then setGoals (g' :: tail); pure true else pure false
      catch _ => pure false
      if ok then progress := true; break
  if let g :: _ := ← getGoals then try g.refl catch _ => pure ()

end

end LeanQbe.T.Bootstrap0.Codec0Kit
