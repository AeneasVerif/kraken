/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit

/-!
# Shared `O(m log m)` `BVP1` Word-Stream Encoding & `Init`-Only UNSAT Bridges (`BvWordsEncode`)

Factorizes the balanced divide-and-conquer `bvWordsBodyEncode` / `bvWordsEncodeSplit` encoding
and `BVProgInit.parseWords` word-bound / `SizedBytes` bridging shared by
`LeanQbe.T.Examples.Native.AriscaWasm` and `LeanQbe.T.Examples.Native.BvSolve`.

Strictly `Init`-only (`0` `Std.*` imports, `#assert_std3`-clean).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Native.BvWordsEncode

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref

/-- Balanced divide-and-conquer little-endian encoding of a 32-bit word stream (`Init`-only,
`O(m log m)` shifts and adds, zero bignum division). -/
@[expose] def bvWordsBodyEncode : List Nat → Nat → Nat
  | [], _ => 0
  | [w], _ => w
  | ws, fuel + 1 =>
    let mid := ws.length / 2
    let lo := ws.take mid
    let hi := ws.drop mid
    bvWordsBodyEncode lo fuel + (bvWordsBodyEncode hi fuel <<< (32 * mid))
  | ws, 0 =>
    ws.foldr (fun w acc => w + (acc <<< 32)) 0

/-- Sentineled `BVP1` word-stream literal (`bvWordsBodyEncode ws ws.length + 2 ^ (32 * ws.length)`,
`Init`-only, `#assert_std3`-clean). -/
@[expose] def bvWordsEncodeSplit (ws : List Nat) : Nat :=
  bvWordsBodyEncode ws ws.length + (1 <<< (32 * ws.length))

/-- Every word in `ws` is strictly below `2^32`. -/
def AllU32 (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w < BVProgInit.u32Bound

private theorem allU32_of_isU32_and {w : Nat} {ws : List Nat}
    (hw : BVProgInit.isU32 w = true) (hws : AllU32 ws) : AllU32 (w :: ws) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.blt_eq.mp hw
  · exact hws x hx

private theorem parseVars_allU32 {n idx : Nat}
    {vars vars' : BVProgInit.BinTree BVProgInit.VarEntry} {ws rest : List Nat}
    (h : BVProgInit.parseVars n idx vars ws = some (vars', rest))
    (hrest : AllU32 rest) : AllU32 ws := by
  induction n generalizing idx vars ws with
  | zero =>
    simp only [BVProgInit.parseVars, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hrest
  | succ n ih =>
    rcases ws with _ | ⟨bvIdx, _ | ⟨width, rest0⟩⟩
    · simp [BVProgInit.parseVars] at h
    · simp [BVProgInit.parseVars] at h
    · unfold BVProgInit.parseVars at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        exact allU32_of_isU32_and hok.1 (allU32_of_isU32_and hok.2 (ih h))
      · simp at h

private theorem parseCwords_allU32 {n idx : Nat} {cw cw' : BVProgInit.BinTree Nat}
    {ws rest : List Nat} (h : BVProgInit.parseCwords n idx cw ws = some (cw', rest))
    (hrest : AllU32 rest) : AllU32 ws := by
  induction n generalizing idx cw ws with
  | zero =>
    simp only [BVProgInit.parseCwords, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hrest
  | succ n ih =>
    rcases ws with _ | ⟨w, rest0⟩
    · simp [BVProgInit.parseCwords] at h
    · unfold BVProgInit.parseCwords at h
      split at h
      · rename_i hok
        exact allU32_of_isU32_and hok (ih h)
      · simp at h

private theorem parseNodes_allU32 {vars : BVProgInit.BinTree BVProgInit.VarEntry}
    {cwords : BVProgInit.BinTree Nat} {n idx : Nat}
    {nodes nodes' : BVProgInit.BinTree BVProgInit.ProgNode} {ws : List Nat}
    (h : BVProgInit.parseNodes vars cwords n idx nodes ws = some (nodes', [])) : AllU32 ws := by
  induction n generalizing idx nodes ws with
  | zero =>
    simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    intro x hx; cases hx
  | succ n ih =>
    rcases ws with _ | ⟨op, _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, rest0⟩⟩⟩⟩⟩
    · simp [BVProgInit.parseNodes] at h
    · simp [BVProgInit.parseNodes] at h
    · simp [BVProgInit.parseNodes] at h
    · simp [BVProgInit.parseNodes] at h
    · simp [BVProgInit.parseNodes] at h
    · unfold BVProgInit.parseNodes at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        split at h
        · exact allU32_of_isU32_and hok.1.1.1.1 (allU32_of_isU32_and hok.1.1.1.2
            (allU32_of_isU32_and hok.1.1.2 (allU32_of_isU32_and hok.1.2
              (allU32_of_isU32_and hok.2 (ih h)))))
        · simp at h
      · simp at h

/-- Every word accepted by `BVProgInit.parseWords` is `< 2^32`. -/
theorem parseWords_allU32 {ws : List Nat} {e : BVProgInit.BVLogicalExpr}
    (h : BVProgInit.parseWords ws = some e) : AllU32 ws := by
  rcases ws with _ | ⟨magic, _ | ⟨ver, _ | ⟨nVars, _ | ⟨nNodes, _ | ⟨nCwords,
      _ | ⟨root, _ | ⟨r0, _ | ⟨r1, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [BVProgInit.parseWords] at h
  · simp [BVProgInit.parseWords] at h
  · simp [BVProgInit.parseWords] at h
  · simp [BVProgInit.parseWords] at h
  · simp [BVProgInit.parseWords] at h
  · simp [BVProgInit.parseWords] at h
  · simp [BVProgInit.parseWords] at h
  · simp [BVProgInit.parseWords] at h
  · rw [BVProgInit.parseWords] at h
    split at h
    · rename_i hhdr
      simp only [Bool.and_eq_true] at hhdr
      rcases hvars : BVProgInit.parseVars nVars 0 .empty rest with _ | ⟨vars, rest1⟩
      · rw [hvars] at h; simp at h
      · rw [hvars] at h; dsimp only at h
        rcases hcws : BVProgInit.parseCwords nCwords 0 .empty rest1 with _ | ⟨cwords, rest2⟩
        · rw [hcws] at h; simp at h
        · rw [hcws] at h; dsimp only at h
          rcases hnds : BVProgInit.parseNodes vars cwords nNodes 0 .empty rest2 with
            _ | ⟨nodes, rest3⟩
          · rw [hnds] at h; simp at h
          · rw [hnds] at h
            rcases rest3 with _ | ⟨_, _⟩
            · have hall2 := parseNodes_allU32 hnds
              have hall1 := parseCwords_allU32 hcws hall2
              have hall0 := parseVars_allU32 hvars hall1
              exact allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.1
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.1.2
                (allU32_of_isU32_and hhdr.1.1.1.1.2 hall0)))))))
            · simp at h
    · simp at h

theorem wordsToBytesLE_length (ws : List Nat) :
    (BVProgInit.wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp only [BVProgInit.wordsToBytesLE, List.length_cons, ih]; omega

private theorem wordsToBytesLE_append (xs ys : List Nat) :
    BVProgInit.wordsToBytesLE (xs ++ ys) =
      BVProgInit.wordsToBytesLE xs ++ BVProgInit.wordsToBytesLE ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, BVProgInit.wordsToBytesLE, ih]

private theorem littleEndian_wordsToBytesLE_singleton {w : Nat}
    (hw : w < BVProgInit.u32Bound) :
    littleEndian (BVProgInit.wordsToBytesLE [w]) = w := by
  unfold BVProgInit.wordsToBytesLE BVProgInit.u32Bound at *
  simp only [littleEndian, Nat.toUInt8, UInt8.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have hz : littleEndian (BVProgInit.wordsToBytesLE []) = 0 := rfl
  rw [hz]
  have hb0 : w % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : (w / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : (w / 65536) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : (w / 16777216) % 256 < 256 := Nat.mod_lt _ (by decide)
  omega

private theorem foldr_wordsToBytesLE (ws : List Nat) (h : AllU32 ws) :
    ws.foldr (fun w acc => w + (acc <<< 32)) 0 =
      littleEndian (BVProgInit.wordsToBytesLE ws) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw : w < BVProgInit.u32Bound := h w List.mem_cons_self
    have hrest : AllU32 rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hcons : BVProgInit.wordsToBytesLE (w :: rest) =
        BVProgInit.wordsToBytesLE [w] ++ BVProgInit.wordsToBytesLE rest := by
      simpa using wordsToBytesLE_append [w] rest
    rw [List.foldr_cons, ih hrest, hcons, littleEndian_append,
      littleEndian_wordsToBytesLE_singleton hw, wordsToBytesLE_length]
    simp [Nat.shiftLeft_eq, Nat.mul_comm]

/-- `bvWordsBodyEncode` matches `littleEndian (BVProgInit.wordsToBytesLE ws)` for any fuel
(`#assert_std3`-clean). -/
theorem bvWordsBodyEncode_eq (ws : List Nat) (fuel : Nat)
    (h : ∀ w ∈ ws, w < BVProgInit.u32Bound) :
    bvWordsBodyEncode ws fuel = littleEndian (BVProgInit.wordsToBytesLE ws) := by
  induction fuel generalizing ws with
  | zero =>
    cases ws with
    | nil => rfl
    | cons w rest =>
      cases rest with
      | nil => exact (littleEndian_wordsToBytesLE_singleton (h w List.mem_cons_self)).symm
      | cons w2 rest2 => exact foldr_wordsToBytesLE (w :: w2 :: rest2) h
  | succ fuel ih =>
    cases ws with
    | nil => rfl
    | cons w rest =>
      cases rest with
      | nil => exact (littleEndian_wordsToBytesLE_singleton (h w List.mem_cons_self)).symm
      | cons w2 rest2 =>
        let ws' := w :: w2 :: rest2
        let mid := ws'.length / 2
        let lo := ws'.take mid
        let hi := ws'.drop mid
        have hlo : ∀ x ∈ lo, x < BVProgInit.u32Bound :=
          fun x hx => h x (List.mem_of_mem_take hx)
        have hhi : ∀ x ∈ hi, x < BVProgInit.u32Bound :=
          fun x hx => h x (List.mem_of_mem_drop hx)
        have hloLen : lo.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
        have hcat : ws' = lo ++ hi := (List.take_append_drop mid ws').symm
        change bvWordsBodyEncode lo fuel + (bvWordsBodyEncode hi fuel <<< (32 * mid)) =
          littleEndian (BVProgInit.wordsToBytesLE ws')
        rw [ih lo hlo, ih hi hhi]
        conv => rhs; rw [hcat, wordsToBytesLE_append, littleEndian_append, wordsToBytesLE_length,
          hloLen]
        simp [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_assoc]

/-- `bvWordsEncodeSplit` equals `encodeBytes (BVProgInit.wordsToBytesLE ws)`
(`#assert_std3`-clean). -/
theorem bvWordsEncodeSplit_eq (ws : List Nat)
    (h : ∀ w ∈ ws, w < BVProgInit.u32Bound) :
    bvWordsEncodeSplit ws = encodeBytes (BVProgInit.wordsToBytesLE ws) := by
  unfold bvWordsEncodeSplit encodeBytes
  rw [bvWordsBodyEncode_eq ws ws.length h, wordsToBytesLE_length, Nat.shiftLeft_eq,
    show 8 * (4 * ws.length) = 32 * ws.length by omega]
  simp

private theorem u32OfBytesLE_word {w : Nat} (hw : w < BVProgInit.u32Bound) :
    BVProgInit.u32OfBytesLE (w % 256).toUInt8 ((w / 256) % 256).toUInt8
      ((w / 65536) % 256).toUInt8 ((w / 16777216) % 256).toUInt8 = w := by
  unfold BVProgInit.u32OfBytesLE BVProgInit.u32Bound at *
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have hb0 : w % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : (w / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : (w / 65536) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : (w / 16777216) % 256 < 256 := Nat.mod_lt _ (by decide)
  omega

private theorem bytesToWordsLE_wordsToBytesLE {ws : List Nat} (h : AllU32 ws) :
    BVProgInit.bytesToWordsLE (BVProgInit.wordsToBytesLE ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < BVProgInit.u32Bound := h w (by simp)
    have hws : AllU32 ws := fun x hx => h x (by simp [hx])
    simp only [BVProgInit.wordsToBytesLE, BVProgInit.bytesToWordsLE, ih hws, u32OfBytesLE_word hw]

/-- `BVProgInit.parse` round-trips serialized `wordsToBytesLE ws` whenever `parseWords ws = some e`.
-/
theorem parseInit_wordsToBytesLE {ws : List Nat} {e : BVProgInit.BVLogicalExpr}
    (h : BVProgInit.parseWords ws = some e) :
    BVProgInit.parse (BVProgInit.wordsToBytesLE ws) = some e := by
  unfold BVProgInit.parse
  rw [bytesToWordsLE_wordsToBytesLE (parseWords_allU32 h)]
  exact h

/-- Decodes `sizedInputs #[⟨4 * ws.length, n⟩][0]` back to `BVProgInit.wordsToBytesLE ws`
when `bvWordsEncodeSplit ws = n` and every word is `< 2^32` (`#assert_std3`-clean). -/
theorem sizedInputs_wordsToBytesLE (ws : List Nat) (n : Nat)
    (hall : AllU32 ws) (hnat : bvWordsEncodeSplit ws = n)
    (hpos : 0 < (sizedInputs #[⟨4 * ws.length, n⟩]).size) :
    (sizedInputs #[⟨4 * ws.length, n⟩])[0]'hpos = BVProgInit.wordsToBytesLE ws := by
  have henc : encodeBytes (BVProgInit.wordsToBytesLE ws) = n :=
    (bvWordsEncodeSplit_eq ws hall).symm.trans hnat
  have hsz :
      (⟨4 * ws.length, n⟩ : SizedBytes) = SizedBytes.ofList (BVProgInit.wordsToBytesLE ws) := by
    simp only [SizedBytes.ofList, wordsToBytesLE_length, henc]
  simp only [sizedInputs, Array.getElem_map]
  change (⟨4 * ws.length, n⟩ : SizedBytes).toList = BVProgInit.wordsToBytesLE ws
  rw [hsz, SizedBytes.toList_ofList]

end LeanQbe.T.Examples.Native.BvWordsEncode
