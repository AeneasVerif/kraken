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

namespace LeanQbe.T.Examples.Native.BvWordsEncode

open LeanQbe.T.Native LeanQbe.T.Examples.Bitblast.Ref

/-- Balanced divide-and-conquer little-endian encoding of a 32-bit word stream (`Init`-only,
`O(m log m)` shifts and adds, zero bignum division). -/
@[expose] public def bvWordsBodyEncode : List Nat → Nat → Nat
  | [], _ => 0
  | [w], _ => w
  | ws, fuel + 1 =>
    let mid := ws.length / 2
    bvWordsBodyEncode (ws.take mid) fuel + (bvWordsBodyEncode (ws.drop mid) fuel <<< (32 * mid))
  | ws, 0 => ws.foldr (fun w acc => w + (acc <<< 32)) 0

/-- Sentineled `BVP1` word-stream literal (`bvWordsBodyEncode ws ws.length + 2 ^ (32 * ws.length)`,
`Init`-only, `#assert_std3`-clean). -/
@[expose] public def bvWordsEncodeSplit (ws : List Nat) : Nat :=
  bvWordsBodyEncode ws ws.length + (1 <<< (32 * ws.length))

/-- Every word in `ws` is strictly below `2^32`. -/
public def AllU32 (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w < BVProgInit.u32Bound

private theorem allU32_of_isU32_and {w : Nat} {ws : List Nat}
    (hw : BVProgInit.isU32 w = true) (hws : AllU32 ws) : AllU32 (w :: ws) := fun x hx =>
  match List.mem_cons.mp hx with | .inl rfl => Nat.blt_eq.mp hw | .inr hx => hws x hx

private theorem parseVars_allU32 : ∀ {n idx : Nat}
    {vars vars' : BVProgInit.BinTree BVProgInit.VarEntry} {ws rest : List Nat},
    BVProgInit.parseVars n idx vars ws = some (vars', rest) → AllU32 rest → AllU32 ws
  | 0, _, _, _, _, _, h, hrest => by cases h; exact hrest
  | n + 1, idx, vars, _, bvIdx :: width :: rest0, _, h, hrest => by
    dsimp only [BVProgInit.parseVars] at h
    cases hok : (BVProgInit.isU32 bvIdx && BVProgInit.isU32 width)
    · rw [hok] at h; exact nomatch h
    · rw [hok] at h; rw [Bool.and_eq_true] at hok
      exact allU32_of_isU32_and hok.1 (allU32_of_isU32_and hok.2 (parseVars_allU32 h hrest))

private theorem parseCwords_allU32 : ∀ {n idx : Nat} {cw cw' : BVProgInit.BinTree Nat}
    {ws rest : List Nat},
    BVProgInit.parseCwords n idx cw ws = some (cw', rest) → AllU32 rest → AllU32 ws
  | 0, _, _, _, _, _, h, hrest => by cases h; exact hrest
  | n + 1, idx, cw, _, w :: rest0, _, h, hrest => by
    dsimp only [BVProgInit.parseCwords] at h
    cases hok : BVProgInit.isU32 w
    · rw [hok] at h; exact nomatch h
    · rw [hok] at h; exact allU32_of_isU32_and hok (parseCwords_allU32 h hrest)

private theorem parseNodes_allU32 {vars : BVProgInit.BinTree BVProgInit.VarEntry}
    {cwords : BVProgInit.BinTree Nat} : ∀ {n idx : Nat}
    {nodes nodes' : BVProgInit.BinTree BVProgInit.ProgNode} {ws : List Nat},
    BVProgInit.parseNodes vars cwords n idx nodes ws = some (nodes', []) → AllU32 ws
  | 0, _, _, _, _, h => by cases h; intro _ hx; cases hx
  | n + 1, idx, nodes, _, op :: w :: a :: b :: c :: rest0, h => by
    dsimp only [BVProgInit.parseNodes] at h
    cases hok : (BVProgInit.isU32 op && BVProgInit.isU32 w && BVProgInit.isU32 a &&
        BVProgInit.isU32 b && BVProgInit.isU32 c)
    · rw [hok] at h; exact nomatch h
    · rw [hok] at h; dsimp only at h
      cases hdec : BVProgInit.decodeNode vars cwords nodes op w a b c
      · rw [hdec] at h; exact nomatch h
      · rw [hdec] at h; simp only [Bool.and_eq_true] at hok
        exact allU32_of_isU32_and hok.1.1.1.1 (allU32_of_isU32_and hok.1.1.1.2
          (allU32_of_isU32_and hok.1.1.2 (allU32_of_isU32_and hok.1.2
            (allU32_of_isU32_and hok.2 (parseNodes_allU32 h)))))

/-- Every word accepted by `BVProgInit.parseWords` is `< 2^32`. -/
public theorem parseWords_allU32 : ∀ {ws : List Nat} {e : BVProgInit.BVLogicalExpr},
    BVProgInit.parseWords ws = some e → AllU32 ws
  | magic :: ver :: nVars :: nNodes :: nCwords :: root :: r0 :: r1 :: rest, _, h => by
    dsimp only [BVProgInit.parseWords] at h
    cases hhdr : (BVProgInit.isU32 magic && BVProgInit.isU32 ver && BVProgInit.isU32 nVars &&
        BVProgInit.isU32 nNodes && BVProgInit.isU32 nCwords && BVProgInit.isU32 root &&
        BVProgInit.isU32 r0 && BVProgInit.isU32 r1 && Nat.beq magic BVProgInit.bvpMagic &&
        Nat.beq ver BVProgInit.bvpVersion && Nat.blt 0 nNodes && Nat.blt root nNodes)
    · rw [hhdr] at h; exact nomatch h
    · rw [hhdr] at h; dsimp only at h; simp only [Bool.and_eq_true] at hhdr
      rcases hvars : BVProgInit.parseVars nVars 0 .empty rest with _ | ⟨vars, rest1⟩
      · rw [hvars] at h; exact nomatch h
      · rw [hvars] at h; dsimp only at h
        rcases hcws : BVProgInit.parseCwords nCwords 0 .empty rest1 with _ | ⟨cwords, rest2⟩
        · rw [hcws] at h; exact nomatch h
        · rw [hcws] at h; dsimp only at h
          rcases hnds : BVProgInit.parseNodes vars cwords nNodes 0 .empty rest2 with
            _ | ⟨nodes, _ | ⟨_, _⟩⟩
          · rw [hnds] at h; exact nomatch h
          · have hall0 := parseVars_allU32 hvars (parseCwords_allU32 hcws (parseNodes_allU32 hnds))
            exact allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.1
              (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.2
              (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.2
              (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.2
              (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.2
              (allU32_of_isU32_and hhdr.1.1.1.1.1.1.2
              (allU32_of_isU32_and hhdr.1.1.1.1.1.2
              (allU32_of_isU32_and hhdr.1.1.1.1.2 hall0)))))))
          · rw [hnds] at h; exact nomatch h

public theorem wordsToBytesLE_length (ws : List Nat) :
    (BVProgInit.wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => dsimp only [BVProgInit.wordsToBytesLE, List.length]; rw [ih]; omega

private theorem wordsToBytesLE_append (xs ys : List Nat) :
    BVProgInit.wordsToBytesLE (xs ++ ys) =
      BVProgInit.wordsToBytesLE xs ++ BVProgInit.wordsToBytesLE ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.cons_append, BVProgInit.wordsToBytesLE]; rw [ih]

private theorem littleEndian_wordsToBytesLE_singleton {w : Nat} (hw : w < BVProgInit.u32Bound) :
    littleEndian (BVProgInit.wordsToBytesLE [w]) = w := by
  dsimp only [BVProgInit.u32Bound] at hw
  dsimp only [BVProgInit.wordsToBytesLE, littleEndian, Nat.toUInt8]
  simp only [UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have := Nat.mod_lt w (by decide : 0 < 256); have := Nat.mod_lt (w / 256) (by decide : 0 < 256)
  have := Nat.mod_lt (w / 65536) (by decide : 0 < 256)
  have := Nat.mod_lt (w / 16777216) (by decide : 0 < 256); omega

private theorem foldr_wordsToBytesLE (ws : List Nat) (h : AllU32 ws) :
    ws.foldr (fun w acc => w + (acc <<< 32)) 0 =
      littleEndian (BVProgInit.wordsToBytesLE ws) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw : w < BVProgInit.u32Bound := h w List.mem_cons_self
    have hrest : AllU32 rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.foldr_cons, ih hrest, show w :: rest = [w] ++ rest from rfl,
      wordsToBytesLE_append [w] rest, littleEndian_append, littleEndian_wordsToBytesLE_singleton hw,
      wordsToBytesLE_length, Nat.shiftLeft_eq]
    dsimp only [List.length]; rw [show 8 * (4 * 1) = 32 from rfl, Nat.mul_comm]

/-- `bvWordsBodyEncode` matches `littleEndian (BVProgInit.wordsToBytesLE ws)` for any fuel
(`#assert_std3`-clean). -/
public theorem bvWordsBodyEncode_eq (ws : List Nat) (fuel : Nat)
    (h : ∀ w ∈ ws, w < BVProgInit.u32Bound) :
    bvWordsBodyEncode ws fuel = littleEndian (BVProgInit.wordsToBytesLE ws) := by
  induction fuel generalizing ws with
  | zero =>
    rcases ws with _ | ⟨w, _ | ⟨w2, rest2⟩⟩
    · rfl
    · exact (littleEndian_wordsToBytesLE_singleton (h w List.mem_cons_self)).symm
    · exact foldr_wordsToBytesLE (w :: w2 :: rest2) h
  | succ fuel ih =>
    rcases ws with _ | ⟨w, _ | ⟨w2, rest2⟩⟩
    · rfl
    · exact (littleEndian_wordsToBytesLE_singleton (h w List.mem_cons_self)).symm
    · let ws' := w :: w2 :: rest2; let mid := ws'.length / 2
      let lo := ws'.take mid; let hi := ws'.drop mid
      have hloLen : lo.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
      change bvWordsBodyEncode lo fuel + (bvWordsBodyEncode hi fuel <<< (32 * mid)) =
        littleEndian (BVProgInit.wordsToBytesLE ws')
      rw [ih lo (fun x hx => h x (List.mem_of_mem_take hx)),
        ih hi (fun x hx => h x (List.mem_of_mem_drop hx))]
      conv => rhs; rw [← List.take_append_drop mid ws', wordsToBytesLE_append, littleEndian_append,
        wordsToBytesLE_length, hloLen]
      rw [Nat.shiftLeft_eq, show 8 * (4 * mid) = 32 * mid by omega, Nat.mul_comm]

/-- `bvWordsEncodeSplit` equals `encodeBytes (BVProgInit.wordsToBytesLE ws)`
(`#assert_std3`-clean). -/
public theorem bvWordsEncodeSplit_eq (ws : List Nat)
    (h : ∀ w ∈ ws, w < BVProgInit.u32Bound) :
    bvWordsEncodeSplit ws = encodeBytes (BVProgInit.wordsToBytesLE ws) := by
  dsimp only [bvWordsEncodeSplit, encodeBytes]
  rw [bvWordsBodyEncode_eq ws ws.length h, wordsToBytesLE_length, Nat.shiftLeft_eq,
    show 8 * (4 * ws.length) = 32 * ws.length by omega, Nat.one_mul]

private theorem u32OfBytesLE_word {w : Nat} (hw : w < BVProgInit.u32Bound) :
    BVProgInit.u32OfBytesLE (w % 256).toUInt8 ((w / 256) % 256).toUInt8
      ((w / 65536) % 256).toUInt8 ((w / 16777216) % 256).toUInt8 = w := by
  dsimp only [BVProgInit.u32Bound] at hw; dsimp only [BVProgInit.u32OfBytesLE, Nat.toUInt8]
  simp only [UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have := Nat.mod_lt w (by decide : 0 < 256); have := Nat.mod_lt (w / 256) (by decide : 0 < 256)
  have := Nat.mod_lt (w / 65536) (by decide : 0 < 256)
  have := Nat.mod_lt (w / 16777216) (by decide : 0 < 256); omega

private theorem bytesToWordsLE_wordsToBytesLE {ws : List Nat} (h : AllU32 ws) :
    BVProgInit.bytesToWordsLE (BVProgInit.wordsToBytesLE ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    dsimp only [BVProgInit.wordsToBytesLE, BVProgInit.bytesToWordsLE]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx), u32OfBytesLE_word (h w List.mem_cons_self)]

/-- `BVProgInit.parse` round-trips serialized `wordsToBytesLE ws` whenever `parseWords ws = some e`.
-/
public theorem parseInit_wordsToBytesLE {ws : List Nat} {e : BVProgInit.BVLogicalExpr}
    (h : BVProgInit.parseWords ws = some e) :
    BVProgInit.parse (BVProgInit.wordsToBytesLE ws) = some e := by
  dsimp only [BVProgInit.parse]; rw [bytesToWordsLE_wordsToBytesLE (parseWords_allU32 h)]; exact h

/-- Decodes `sizedInputs #[⟨4 * ws.length, n⟩][0]` back to `BVProgInit.wordsToBytesLE ws`
when `bvWordsEncodeSplit ws = n` and every word is `< 2^32` (`#assert_std3`-clean). -/
public theorem sizedInputs_wordsToBytesLE (ws : List Nat) (n : Nat)
    (hall : AllU32 ws) (hnat : bvWordsEncodeSplit ws = n)
    (hpos : 0 < (sizedInputs #[⟨4 * ws.length, n⟩]).size) :
    (sizedInputs #[⟨4 * ws.length, n⟩])[0]'hpos = BVProgInit.wordsToBytesLE ws := by
  have henc : encodeBytes (BVProgInit.wordsToBytesLE ws) = n :=
    (bvWordsEncodeSplit_eq ws hall).symm.trans hnat
  have hsz : (⟨4 * ws.length, n⟩ : SizedBytes) = SizedBytes.ofList (BVProgInit.wordsToBytesLE ws) :=
    by dsimp only [SizedBytes.ofList]; rw [wordsToBytesLE_length, henc]
  dsimp only [sizedInputs] at hpos ⊢; rw [Array.getElem_map]
  change (⟨4 * ws.length, n⟩ : SizedBytes).toList = BVProgInit.wordsToBytesLE ws
  rw [hsz, SizedBytes.toList_ofList]

end LeanQbe.T.Examples.Native.BvWordsEncode
