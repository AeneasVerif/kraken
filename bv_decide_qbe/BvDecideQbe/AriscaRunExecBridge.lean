/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.FastParse
public import LeanQbe.T.Examples.Native.AriscaWasmShipped

/-!
# Kernel-Checked `runExec` Bridge for Shipped ARiSCA Wasm (`BvDecideQbe.AriscaRunExecBridge`)

Pure `<= std3` (`0` `meta`, `0` `Lean.*`, `0` custom axiom minting, `0` `sorry`) bridge connecting
`LeanQbe.T.Examples.Native.AriscaWasmShipped` (`shippedAriscaWasmUnit`, `425` fns) to
`BvDecideQbe.FastParse.parsePackedWords`:
- `shippedAriscaProc wmemCap workCap : NativeProc` with `unit := shippedAriscaWasmUnit` directly
  so `ExecConfigElab.unitConst?` resolves to ``shippedAriscaWasmUnit`` for `@[interp_realization]`
  (`shippedAriscaInterpReal`) and `@[native_realization]` lookup.
- `unsat_of_arisca_wasm_packed`: `O(1)`-overhead kernel bridge closing `e.Unsat` directly from
  `LeanQbe.Attest.runExec`'s `ariscaWasmPost` proof and `parsePackedWords wordCount packed = some e`
  using only three `Nat` literals `(wordCount, packed, n)`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.AriscaRunExecBridge

open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped

/-- Tier-0b `.interp` capacities (`3 MiB` Wasm mem, `256 KiB` work buffer) sufficient for small
non-trivial Wasm-guest ARiSCA runs (e.g. `mul_comm` in pure verified `interpFlatCallBA`). -/
@[expose] def tier0bWmemCap : Nat := 0x300000
@[expose] def tier0bWorkCap : Nat := 0x40000

/-- Closed `NativeProc` for `shippedAriscaWasmUnit` at arbitrary `(wmemCap, workCap)`, exposing
`unit := shippedAriscaWasmUnit` directly for `LeanQbe.Attest.runExec` registry discovery. -/
@[expose] def shippedAriscaProc (wmemCap workCap : Nat) : NativeProc where
  unit := shippedAriscaWasmUnit
  fn := "bv_solve_bytes_arisca_native"
  abi := ariscaWasmAbi wmemCap workCap
  dom := ariscaWasmDom wmemCap workCap
  post := ariscaWasmPost
  spec := shippedAriscaWasm_callSpec wmemCap workCap

@[expose] def shippedAriscaProcTier0 : NativeProc :=
  shippedAriscaProc tier0WmemCap tier0WorkCap

@[expose] def shippedAriscaProcTier0b : NativeProc :=
  shippedAriscaProc tier0bWmemCap tier0bWorkCap

@[expose] def shippedAriscaProcTier1 : NativeProc :=
  shippedAriscaProc tier1WmemCap tier1WorkCap

@[expose] def shippedAriscaProcTier2 : NativeProc :=
  shippedAriscaProc tier2WmemCap tier2WorkCap

@[expose] def shippedAriscaProcTier3 : NativeProc :=
  shippedAriscaProc tier3WmemCap tier3WorkCap

private theorem unpackWordsLinear_length :
    ∀ (m p : Nat), (unpackWordsLinear m p).length = m
  | 0, _ => rfl
  | m + 1, p => by
    simp only [unpackWordsLinear, List.length_cons, unpackWordsLinear_length m]

private theorem unpackWordsLinear_allU32 :
    ∀ (m p : Nat), ∀ w ∈ unpackWordsLinear m p, w < BVProgInit.u32Bound
  | 0, _, _, h => nomatch h
  | m + 1, p, w, h => by
    simp only [unpackWordsLinear, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact Nat.mod_lt p (by decide : 0 < BVProgInit.u32Bound)
    · exact unpackWordsLinear_allU32 m (p / BVProg.u32Bound) w hrest

private theorem wordsToBytesLE_cons_eq (w : Nat) (ws : List Nat) :
    BVProgInit.wordsToBytesLE (w :: ws) =
      BVProgInit.wordsToBytesLE [w] ++ BVProgInit.wordsToBytesLE ws := rfl

private theorem littleEndian_wordsToBytesLE_one {w : Nat} (hw : w < BVProgInit.u32Bound) :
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

private theorem mod_mul_decomp (p a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    p % a + a * ((p / a) % b) = p % (a * b) := by
  have h1 := Nat.div_add_mod p a
  have h2 := Nat.div_add_mod (p / a) b
  have h3 : p = a * b * ((p / a) / b) + (p % a + a * ((p / a) % b)) := by
    calc p = a * (p / a) + p % a := h1.symm
      _ = a * (b * ((p / a) / b) + (p / a) % b) + p % a := by
        exact congrArg (fun x => a * x + p % a) h2.symm
      _ = a * b * ((p / a) / b) + (p % a + a * ((p / a) % b)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, Nat.add_comm (a * ((p / a) % b))]
  have hlt1 : p % a < a := Nat.mod_lt p ha
  have hlt2 : (p / a) % b < b := Nat.mod_lt (p / a) hb
  have hlt : p % a + a * ((p / a) % b) < a * b := by
    have hle : (p / a) % b + 1 ≤ b := hlt2
    have hmul : a * ((p / a) % b + 1) ≤ a * b := Nat.mul_le_mul_left a hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  conv => rhs; rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem littleEndian_wordsToBytesLE_unpackWordsLinear :
    ∀ (m p : Nat),
      littleEndian (BVProgInit.wordsToBytesLE (unpackWordsLinear m p)) = p % 2 ^ (32 * m)
  | 0, p => by simp [unpackWordsLinear, BVProgInit.wordsToBytesLE, littleEndian, Nat.mod_one]
  | m + 1, p => by
    have hmod : p % BVProg.u32Bound < BVProgInit.u32Bound :=
      Nat.mod_lt p (by decide : 0 < BVProgInit.u32Bound)
    simp only [unpackWordsLinear]
    rw [wordsToBytesLE_cons_eq, littleEndian_append, littleEndian_wordsToBytesLE_one hmod,
      littleEndian_wordsToBytesLE_unpackWordsLinear m (p / BVProg.u32Bound)]
    have hlen4 : (BVProgInit.wordsToBytesLE [p % BVProg.u32Bound]).length = 4 := rfl
    rw [hlen4]
    have hpow : 2 ^ (32 * (m + 1)) = BVProg.u32Bound * 2 ^ (32 * m) := by
      have h32 : 2 ^ 32 = BVProg.u32Bound := rfl
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm, h32]
    rw [hpow]
    have h84 : 2 ^ (8 * 4) = BVProg.u32Bound := rfl
    rw [h84]
    exact mod_mul_decomp p BVProg.u32Bound (2 ^ (32 * m)) (by decide) (Nat.two_pow_pos _)

/-- Zero-axiom (`<= std3`) packed-`Nat` consumer bridge closing `e.Unsat` from `runExec`'s
`ariscaWasmPost` observation over `SizedBytes.mk (4 * wordCount) n` and
`FastParse.parsePackedWords wordCount packed = some e`. -/
theorem unsat_of_arisca_wasm_packed
    (wordCount packed n : Nat) (e : BVLogicalExpr)
    (hpost : ariscaWasmPost
      (sizedInputs #[SizedBytes.mk (4 * wordCount) n])
      ⟨20#64, sizedOutputs #[]⟩)
    (hparse : parsePackedWords wordCount packed = some e)
    (hbound : Nat.shiftRight packed (32 * wordCount) = 0)
    (hn : packed + Nat.shiftLeft 1 (32 * wordCount) = n) :
    e.Unsat := by
  let ws := unpackWordsLinear wordCount packed
  have hlen : ws.length = wordCount := unpackWordsLinear_length wordCount packed
  have hall : ∀ w ∈ ws, w < BVProgInit.u32Bound := unpackWordsLinear_allU32 wordCount packed
  have hpw : BVProg.parseWords ws = some e := parsePackedWords_eq_parseWords hparse
  have hlt : packed < 2 ^ (32 * wordCount) := by
    have hdiv : packed / 2 ^ (32 * wordCount) = 0 := by
      simpa [Nat.shiftRight_eq_div_pow] using hbound
    have hdm := Nat.div_add_mod packed (2 ^ (32 * wordCount))
    have hmlt := Nat.mod_lt packed (Nat.two_pow_pos (32 * wordCount))
    rw [hdiv, Nat.mul_zero, Nat.zero_add] at hdm
    omega
  have hsplit : bvWordsEncodeSplit ws = n := by
    rw [bvWordsEncodeSplit_eq ws hall]
    unfold encodeBytes
    rw [littleEndian_wordsToBytesLE_unpackWordsLinear, Nat.mod_eq_of_lt hlt,
      LeanQbe.T.Examples.Native.BvWordsEncode.wordsToBytesLE_length, hlen]
    have h84 : 8 * (4 * wordCount) = 32 * wordCount := by omega
    rw [h84, ← hn]
    simp [Nat.shiftLeft_eq]
  have hpost' : ariscaWasmPost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, sizedOutputs #[]⟩ := by
    rw [hlen]
    exact hpost
  exact unsat_of_arisca_wasm_sizedBytes ws e n hpost' hpw hsplit

end BvDecideQbe.AriscaRunExecBridge
