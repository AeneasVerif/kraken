/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Axiom In-Kernel-Reduction Bridge for Kissat `bv_solve_bytes_buf` (`BvSolveInKernelBridge`)

Pure `<= std3` (`0` ISA imports `#eval` guard, `0` public meta imports, `0` custom axioms,
`0` `_native_obs` axioms, `0` new `structure`/`inductive`/`class`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`) consumer bridge connecting the verified SingleFile kernel's in-kernel
reduction trigger `evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = 20`
directly to `NativeBvSolveProc.bvSolveBufPost` and `BVLogicalExpr.Unsat`:

1. **`bvSolve_qbe3WpSingleton_of_len`** (+ `_of_sizedBytes`, `_of_packed_len`): unconditional
   `Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 (zeroByteArray workCap)`
   discharge for ANY fitting `(b0, b1, workCap)` (`b0.size + b1.size + workCap ≤ qbe3MaxBytes`),
   cleanly reusable by tactics (and definitionally proof-irrelevant w.r.t.
   `bvSolve_universal_qbe3WpSingleton`).
2. **`bvSolveBufPost_of_evalNativeBinRc`** / **`bvSolveBufPost_of_evalNativeBinRc_eq_20`**
   (+ `_sizedInputs_of_evalNativeBinRc_eq_20`, `_packed_of_evalNativeBinRc_eq_20`): connects
   `evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = 20` directly to
   `bvSolveBufPost #[b0.data.toList, b1.data.toList] ⟨20#64, #[]⟩` and
   `bvSolveBufPost (sizedInputs #[⟨4 * wordCount, n⟩, sbCfg]) ⟨20#64, sizedOutputs #[]⟩`
   with ZERO `_native_obs` axioms.
3. **`unsat_of_evalNativeBinRc_eq_20_parse`**, **`unsat_of_evalNativeBinRc_eq_20_bytes`**,
   **`unsat_of_evalNativeBinRc_eq_20_sizedBytes`**, and
   **`unsat_of_evalNativeBinRc_eq_20_packed`**: direct `e.Unsat` consumers for raw bytes, word
   streams, `SizedBytes`, and `O(1)`-AST length-sentineled packed `Nat` (`decodeByteArray n`)
   inputs matching `KernelV2`'s 5-arg trigger and `BvSolveBridge.unsat_of_bv_solve_buf_packed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.BvSolveInKernelBridge

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "BvSolveInKernelBridge leaked arch imports: {arch.toList}"

/-! ## 1. Internal Helpers (`O(1)` Packed-Word Arithmetic & Domain Extraction) -/

private theorem qbe3WpSingleton_len_le {mod : Module} {fn : Sym} {b0 b1 : ByteArray}
    {workCap : Nat} (hwp : Qbe3WpSingleton mod fn b0 b1 (zeroByteArray workCap)) :
    b0.size + b1.size + workCap ≤ qbe3MaxBytes := by
  rcases hwp with ⟨_, _, _, hfit, _⟩
  rwa [zeroByteArray_size] at hfit

private theorem qbe3MaxBytes_le_maxNativeArenaBytes :
    qbe3MaxBytes ≤ maxNativeArenaBytes := by
  unfold qbe3MaxBytes maxNativeArenaBytes
  decide

private theorem bvSolveBufProc_abi_eq_in2Scr1 (workCap : Nat) :
    (bvSolveBufProc workCap).abi = (Qbe3Layout.in2Scr1 workCap #[]).abi := rfl

private theorem evalQbe3Wp_fst_congr {mod : Module} {fn : Sym}
    {b0 b0' b1 b1' : ByteArray} {w : Nat}
    (h0 : b0 = b0') (h1 : b1 = b1')
    (hwp : Qbe3WpSingleton mod fn b0 b1 (zeroByteArray w))
    (hwp' : Qbe3WpSingleton mod fn b0' b1' (zeroByteArray w)) :
    (evalQbe3Wp mod fn b0 b1 (zeroByteArray w) hwp).1 =
      (evalQbe3Wp mod fn b0' b1' (zeroByteArray w) hwp').1 := by
  subst h0; subst h1; rfl

private theorem sizedOutputs_empty : sizedOutputs #[] = #[] := by
  simp [sizedOutputs]

private theorem parse_wordsToBytesLE_of_parseWords {ws : List Nat} {e : BVLogicalExpr}
    (hparse : BVProg.parseWords ws = some e) :
    BVProg.parse (BVProg.wordsToBytesLE ws) = some e := by
  rw [BVProgInit.parseWords_eq] at hparse
  cases h0 : BVProgInit.parseWords ws with
  | none => simp [h0] at hparse
  | some e0 =>
    simp only [h0, Option.map_some, Option.some.injEq] at hparse
    subst hparse
    rw [← BVProgInit.wordsToBytesLE_eq, BVProgInit.parse_eq,
      BvWordsEncode.parseInit_wordsToBytesLE h0]
    rfl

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

public section

/-! ## 2. Packed 32-Bit Little-Endian Word Unpacker -/

/-- Unpack `wordCount` 32-bit little-endian words from a packed `Nat` (matching
`BvDecideQbe.FastParse.unpackWordsLinear`). -/
@[expose] def unpackWordsLE : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, p => (p % BVProg.u32Bound) :: unpackWordsLE m (p / BVProg.u32Bound)

/-- Pack a list of 32-bit unsigned words into a single little-endian `Nat` (matching
`BvDecideQbe.FastParse.packU32WordsArray`). -/
@[expose] def packWordsLE : List Nat → Nat
  | [] => 0
  | w :: ws => w + BVProg.u32Bound * packWordsLE ws

private theorem u32Bound_pos : 0 < BVProg.u32Bound := by
  unfold BVProg.u32Bound; decide

private theorem pow2_32_eq_u32Bound : (2 : Nat) ^ 32 = BVProg.u32Bound := rfl

/-- Exact left-inverse law: unpacking `ws.length` 32-bit words from `packWordsLE ws` recovers `ws`.
-/
theorem unpackWordsLE_packWordsLE :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < BVProg.u32Bound) →
      unpackWordsLE ws.length (packWordsLE ws) = ws
  | [], _ => rfl
  | w :: ws, hall => by
    have hw : w < BVProg.u32Bound := hall w List.mem_cons_self
    have hrest : ∀ u ∈ ws, u < BVProg.u32Bound := fun u hu => hall u (List.mem_cons_of_mem _ hu)
    simp only [List.length_cons, unpackWordsLE, packWordsLE]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw,
      Nat.add_mul_div_left _ _ u32Bound_pos,
      Nat.div_eq_of_lt hw, Nat.zero_add, unpackWordsLE_packWordsLE ws hrest]

private theorem packWordsLE_lt :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < BVProg.u32Bound) →
      packWordsLE ws < 2 ^ (32 * ws.length)
  | [], _ => by decide
  | w :: ws, hall => by
    have hw : w < BVProg.u32Bound := hall w List.mem_cons_self
    have ih := packWordsLE_lt ws (fun u hu => hall u (List.mem_cons_of_mem _ hu))
    have h1 : w + BVProg.u32Bound * packWordsLE ws <
        BVProg.u32Bound + BVProg.u32Bound * packWordsLE ws :=
      Nat.add_lt_add_right hw _
    have h2 : BVProg.u32Bound + BVProg.u32Bound * packWordsLE ws =
        BVProg.u32Bound * (packWordsLE ws + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h3 : BVProg.u32Bound * (packWordsLE ws + 1) ≤
        BVProg.u32Bound * 2 ^ (32 * ws.length) :=
      Nat.mul_le_mul_left BVProg.u32Bound ih
    have hpow : 2 ^ (32 * (ws.length + 1)) = BVProg.u32Bound * 2 ^ (32 * ws.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm, pow2_32_eq_u32Bound]
    simp only [packWordsLE, List.length_cons]
    rw [hpow]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

/-- Bit-width bound for `packWordsLE`: shifting right by `32 * ws.length` yields `0`. -/
theorem packWordsLE_shiftRight_zero (ws : List Nat) (h : ∀ w ∈ ws, w < BVProg.u32Bound) :
    Nat.shiftRight (packWordsLE ws) (32 * ws.length) = 0 := by
  change packWordsLE ws >>> (32 * ws.length) = 0
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (packWordsLE_lt ws h)]

private theorem littleEndian_wordsToBytesLE_eq_packWordsLE :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < BVProg.u32Bound) →
      littleEndian (BVProgInit.wordsToBytesLE ws) = packWordsLE ws
  | [], _ => rfl
  | w :: ws, hall => by
    have hw : w < BVProgInit.u32Bound := hall w List.mem_cons_self
    have hrest : ∀ u ∈ ws, u < BVProg.u32Bound := fun u hu => hall u (List.mem_cons_of_mem _ hu)
    rw [wordsToBytesLE_cons_eq, littleEndian_append, littleEndian_wordsToBytesLE_one hw,
      littleEndian_wordsToBytesLE_eq_packWordsLE ws hrest]
    have hlen4 : (BVProgInit.wordsToBytesLE [w]).length = 4 := rfl
    have h84 : (2 : Nat) ^ (8 * 4) = BVProg.u32Bound := rfl
    rw [hlen4, h84, packWordsLE]

/-- Sentinel-addition identity relating `packWordsLE ws` to `encodeBytes (wordsToBytesLE ws)`. -/
theorem packWordsLE_add_shiftLeft_eq_encodeBytes
    (ws : List Nat) (h : ∀ w ∈ ws, w < BVProg.u32Bound) :
    packWordsLE ws + Nat.shiftLeft 1 (32 * ws.length) =
      encodeBytes (BVProg.wordsToBytesLE ws) := by
  rw [← BVProgInit.wordsToBytesLE_eq]
  unfold encodeBytes
  rw [littleEndian_wordsToBytesLE_eq_packWordsLE ws h, BvWordsEncode.wordsToBytesLE_length]
  change _ + (1 <<< _) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.mul_assoc]

private theorem unpackWordsLE_length :
    ∀ (m p : Nat), (unpackWordsLE m p).length = m
  | 0, _ => rfl
  | m + 1, p => by
    simp only [unpackWordsLE, List.length_cons, unpackWordsLE_length m]

private theorem littleEndian_wordsToBytesLE_unpackWordsLE :
    ∀ (m p : Nat),
      littleEndian (BVProgInit.wordsToBytesLE (unpackWordsLE m p)) = p % 2 ^ (32 * m)
  | 0, p => by simp [unpackWordsLE, BVProgInit.wordsToBytesLE, littleEndian, Nat.mod_one]
  | m + 1, p => by
    have hmod : p % BVProg.u32Bound < BVProgInit.u32Bound :=
      Nat.mod_lt p (by decide : 0 < BVProgInit.u32Bound)
    simp only [unpackWordsLE]
    rw [wordsToBytesLE_cons_eq, littleEndian_append, littleEndian_wordsToBytesLE_one hmod,
      littleEndian_wordsToBytesLE_unpackWordsLE m (p / BVProg.u32Bound)]
    have hlen4 : (BVProgInit.wordsToBytesLE [p % BVProg.u32Bound]).length = 4 := rfl
    rw [hlen4]
    have hpow : 2 ^ (32 * (m + 1)) = BVProg.u32Bound * 2 ^ (32 * m) := by
      have h32 : 2 ^ 32 = BVProg.u32Bound := rfl
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm, h32]
    rw [hpow]
    have h84 : 2 ^ (8 * 4) = BVProg.u32Bound := rfl
    rw [h84]
    exact mod_mul_decomp p BVProg.u32Bound (2 ^ (32 * m)) (by decide) (Nat.two_pow_pos _)

private theorem decodeBytes_eq_wordsToBytesLE_unpackWordsLE
    (wordCount packed n : Nat)
    (hbound : Nat.shiftRight packed (32 * wordCount) = 0)
    (hn : packed + Nat.shiftLeft 1 (32 * wordCount) = n) :
    decodeBytes n = BVProg.wordsToBytesLE (unpackWordsLE wordCount packed) := by
  have hlt : packed < 2 ^ (32 * wordCount) := by
    have hdiv : packed / 2 ^ (32 * wordCount) = 0 := by
      simpa [Nat.shiftRight_eq_div_pow] using hbound
    have hdm := Nat.div_add_mod packed (2 ^ (32 * wordCount))
    have hmlt := Nat.mod_lt packed (Nat.two_pow_pos (32 * wordCount))
    rw [hdiv, Nat.mul_zero, Nat.zero_add] at hdm
    omega
  have h84 : 8 * (4 * wordCount) = 32 * wordCount := by omega
  have henc : encodeBytes (BVProg.wordsToBytesLE (unpackWordsLE wordCount packed)) = n := by
    rw [← BVProgInit.wordsToBytesLE_eq]
    unfold encodeBytes
    rw [littleEndian_wordsToBytesLE_unpackWordsLE, Nat.mod_eq_of_lt hlt,
      BvWordsEncode.wordsToBytesLE_length, unpackWordsLE_length, h84, ← hn]
    simp [Nat.shiftLeft_eq]
  rw [← henc, decodeBytes_encodeBytes]

/-! ## 3. Unconditional `Qbe3WpSingleton` Helpers (Cleanly Reusable by Tactics) -/

/-- Unconditional `Qbe3WpSingleton` discharge for `bv_solve_bytes_buf` on ANY fitting
`(b0, b1, workCap)` (`b0.size + b1.size + workCap ≤ qbe3MaxBytes`), cleanly reusable by tactics. -/
theorem bvSolve_qbe3WpSingleton_of_len (b0 b1 : ByteArray) (workCap : Nat)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 (zeroByteArray workCap) := by
  have hlen : b0.data.toList.length + b1.data.toList.length + workCap ≤ qbe3MaxBytes := by
    rw [Array.length_toList, Array.length_toList]
    exact hfit
  have hdom : (bvSolveBufProc workCap).dom #[b0.data.toList, b1.data.toList] = true :=
    bvSolveBufDom_of_len_le (Nat.le_trans hlen qbe3MaxBytes_le_maxNativeArenaBytes)
  exact qbe3WpSingleton_of_in2Scr1 (P := bvSolveBufProc workCap) (w := workCap)
    bvSolveBufUnit_externs bvSolveBufUnit_opsDet (bvSolveBufProc_abi_eq_in2Scr1 workCap)
    b0 b1 hdom hfit

/-- `SizedBytes` variant of `bvSolve_qbe3WpSingleton_of_len`. -/
theorem bvSolve_qbe3WpSingleton_of_sizedBytes (sb0 sb1 : SizedBytes) (workCap : Nat)
    (hfit : sb0.len + sb1.len + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap) :=
  bvSolve_qbe3WpSingleton_of_len sb0.toByteArray sb1.toByteArray workCap
    (by simpa [sizedBytes_toByteArray_size] using hfit)

/-- `O(1)` kernel-reducible `Qbe3WpSingleton` discharge for length-sentineled `decodeByteArray`
payloads: all three obligations (`hv0`, `hv1`, `hfit`) close by `Eq.refl` without decoding either
`ByteArray`. -/
theorem bvSolve_qbe3WpSingleton_of_packed_len
    (progBytes cfgBytes n cfgNat workCap : Nat)
    (hv0 : Nat.shiftRight n (8 * progBytes) = 1)
    (hv1 : Nat.shiftRight cfgNat (8 * cfgBytes) = 1)
    (hfit : Nat.ble (progBytes + cfgBytes + workCap) qbe3MaxBytes = true) :
    Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap) := by
  have hl0 : (decodeByteArray n).size = progBytes := by
    rw [decodeByteArray_size, byteLen_of_shiftRight_eq_one hv0]
  have hl1 : (decodeByteArray cfgNat).size = cfgBytes := by
    rw [decodeByteArray_size, byteLen_of_shiftRight_eq_one hv1]
  exact bvSolve_qbe3WpSingleton_of_len (decodeByteArray n) (decodeByteArray cfgNat) workCap
    (by rw [hl0, hl1]; exact Nat.le_of_ble_eq_true hfit)

/-! ## 4. Zero-Axiom `evalNativeBinRc` → `bvSolveBufPost` Bridges -/

/-- General pure `<= std3` bridge connecting `evalNativeBinRc bvSolveBufUnit.mod
"bv_solve_bytes_buf" b0 b1 workCap hwp = rc` directly to `bvSolveBufPost` with ZERO `_native_obs`
axioms. -/
theorem bvSolveBufPost_of_evalNativeBinRc
    (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap))
    (rc : UInt64)
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = rc) :
    bvSolveBufPost #[b0.data.toList, b1.data.toList] ⟨rc.toBitVec, #[]⟩ := by
  have hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes := qbe3WpSingleton_len_le hwp
  let sb0 : SizedBytes := SizedBytes.ofByteArray b0
  let sb1 : SizedBytes := SizedBytes.ofByteArray b1
  have hba0 : sb0.toByteArray = b0 := SizedBytes.toByteArray_ofByteArray b0
  have hba1 : sb1.toByteArray = b1 := SizedBytes.toByteArray_ofByteArray b1
  have hin : sizedInputs #[sb0, sb1] = #[b0.data.toList, b1.data.toList] := by
    simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil, sb0, sb1,
      SizedBytes.toList_ofByteArray]
  have hdom : (bvSolveBufProc workCap).dom (sizedInputs #[sb0, sb1]) = true := by
    rw [hin]
    have hlen : b0.data.toList.length + b1.data.toList.length + workCap ≤ qbe3MaxBytes := by
      rw [Array.length_toList, Array.length_toList]
      exact hfit
    exact bvSolveBufDom_of_len_le (Nat.le_trans hlen qbe3MaxBytes_le_maxNativeArenaBytes)
  have hfitSb : sb0.len + sb1.len + workCap ≤ qbe3MaxBytes := hfit
  have hwpSb : Qbe3WpSingleton (bvSolveBufProc workCap).unit.mod (bvSolveBufProc workCap).fn
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap) := by
    rw [hba0, hba1]; exact hwp
  have hrcSb :
      (evalQbe3Wp (bvSolveBufProc workCap).unit.mod (bvSolveBufProc workCap).fn
        sb0.toByteArray sb1.toByteArray (zeroByteArray workCap) hwpSb).1 = rc :=
    (evalQbe3Wp_fst_congr hba0 hba1 hwpSb hwp).trans hrc
  have hret := nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut
    (P := bvSolveBufProc workCap) (w := workCap) (sb0 := sb0) (sb1 := sb1) (rc := rc)
    bvSolveBufUnit_externs (bvSolveBufProc_abi_eq_in2Scr1 workCap) hdom hfitSb hwpSb hrcSb
  have hpost := NativeProc.post_of_returns hret
  rw [hin, sizedOutputs_empty] at hpost
  exact hpost

/-- Headline pure `<= std3` bridge connecting `evalNativeBinRc bvSolveBufUnit.mod
"bv_solve_bytes_buf" b0 b1 workCap hwp = 20` directly to
`bvSolveBufPost #[b0.data.toList, b1.data.toList] ⟨20#64, #[]⟩` with ZERO `_native_obs` axioms! -/
theorem bvSolveBufPost_of_evalNativeBinRc_eq_20
    (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap))
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = 20) :
    bvSolveBufPost #[b0.data.toList, b1.data.toList] ⟨20#64, #[]⟩ :=
  bvSolveBufPost_of_evalNativeBinRc b0 b1 workCap hwp 20 hrc

/-- `SizedBytes` drop-in replacement for `LeanQbe.Attest.runExec`: produces
`bvSolveBufPost (sizedInputs #[sb0, sb1]) ⟨20#64, sizedOutputs #[]⟩` directly from
`evalNativeBinRc ... = 20` with ZERO `_native_obs` axioms. -/
theorem bvSolveBufPost_sizedInputs_of_evalNativeBinRc_eq_20
    (sb0 sb1 : SizedBytes) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap))
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      sb0.toByteArray sb1.toByteArray workCap hwp = 20) :
    bvSolveBufPost (sizedInputs #[sb0, sb1]) ⟨20#64, sizedOutputs #[]⟩ := by
  have hpost := bvSolveBufPost_of_evalNativeBinRc_eq_20 sb0.toByteArray sb1.toByteArray workCap
    hwp hrc
  have hin : sizedInputs #[sb0, sb1] =
      #[sb0.toByteArray.data.toList, sb1.toByteArray.data.toList] := by
    simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
      SizedBytes.toByteArray_data_toList]
  rw [hin, sizedOutputs_empty]
  exact hpost

/-- `O(1)`-AST drop-in replacement for `LeanQbe.Attest.runExec` matching
`BvSolveBridge.unsat_of_bv_solve_buf_packed`'s exact `hpost` parameter: takes
`evalNativeBinRc ... (decodeByteArray n) (decodeByteArray cfgNat) workCap hwp = 20` and a single
shift-right validity check `n >>> (32 * wordCount) = 1` (`Eq.refl`). -/
theorem bvSolveBufPost_packed_of_evalNativeBinRc_eq_20
    (wordCount n cfgNat : Nat) (sbCfg : SizedBytes) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap))
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) workCap hwp = 20)
    (hnv : Nat.shiftRight n (32 * wordCount) = 1) :
    bvSolveBufPost (sizedInputs #[SizedBytes.mk (4 * wordCount) n, sbCfg])
      ⟨20#64, sizedOutputs #[]⟩ := by
  have hpost := bvSolveBufPost_of_evalNativeBinRc_eq_20 (decodeByteArray n)
    (decodeByteArray cfgNat) workCap hwp hrc
  have hval : (SizedBytes.mk (4 * wordCount) n).Valid := by
    simpa [SizedBytes.Valid, show 8 * (4 * wordCount) = 32 * wordCount by omega] using hnv
  have hb0 : (SizedBytes.mk (4 * wordCount) n).toList = (decodeByteArray n).data.toList := by
    rw [decodeByteArray_data_toList, SizedBytes.toList_eq_decodeBytes hval]
  intro h20 _ prog hparse
  have hparse' : BVProg.parse (decodeByteArray n).data.toList = some prog := by
    simpa [sizedInputs, hb0] using hparse
  exact hpost h20 (Nat.zero_lt_succ 1) prog hparse'

/-! ## 5. Direct `BVLogicalExpr.Unsat` In-Kernel-Reduction Consumers -/

/-- Direct byte-parse `e.Unsat` consumer from `evalNativeBinRc ... = 20` (`<= std3`). -/
theorem unsat_of_evalNativeBinRc_eq_20_parse
    (b0 b1 : ByteArray) (workCap : Nat) (e : BVLogicalExpr)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap))
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = 20)
    (hparse : BVProg.parse b0.data.toList = some e) :
    e.Unsat :=
  bvSolveBufPost_of_evalNativeBinRc_eq_20 b0 b1 workCap hwp hrc rfl (Nat.zero_lt_succ 1) e hparse

/-- Word-stream + byte-encoding `e.Unsat` consumer directly from `evalNativeBinRc ... = 20`,
`BVProg.parseWords ws = some e`, and `b0.data.toList = BVProg.wordsToBytesLE ws` (`<= std3`). -/
theorem unsat_of_evalNativeBinRc_eq_20_bytes
    (ws : List Nat) (b0 b1 : ByteArray) (workCap : Nat) (e : BVLogicalExpr)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
      (zeroByteArray workCap))
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp = 20)
    (hparse : BVProg.parseWords ws = some e)
    (hbytes : b0.data.toList = BVProg.wordsToBytesLE ws) :
    e.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_parse b0 b1 workCap e hwp hrc
    (by rw [hbytes]; exact parse_wordsToBytesLE_of_parseWords hparse)

/-- `SizedBytes` `O(m log m)` `e.Unsat` consumer matching `unsat_of_bv_solve_buf_sizedBytes` with
ZERO `_native_obs` axioms (`<= std3`). -/
theorem unsat_of_evalNativeBinRc_eq_20_sizedBytes
    (ws : List Nat) (e : BVLogicalExpr) (n : Nat) (sbCfg : SizedBytes) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (SizedBytes.mk (4 * ws.length) n).toByteArray sbCfg.toByteArray (zeroByteArray workCap))
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (SizedBytes.mk (4 * ws.length) n).toByteArray sbCfg.toByteArray workCap hwp = 20)
    (hparse : BVProg.parseWords ws = some e)
    (hnat : bvWordsEncodeSplit ws = n) :
    e.Unsat :=
  unsat_of_bv_solve_buf_sizedBytes ws e n sbCfg
    (bvSolveBufPost_sizedInputs_of_evalNativeBinRc_eq_20
      (SizedBytes.mk (4 * ws.length) n) sbCfg workCap hwp hrc)
    hparse hnat

/-- Exact `O(1)`-AST packed-`Nat` `e.Unsat` consumer matching
`BvSolveBridge.unsat_of_bv_solve_buf_packed` and `KernelV2`'s length-sentineled `Nat` payload
trigger (`decodeByteArray n`, `decodeByteArray cfgNat`): replacing `LeanQbeAttest.runExec`
requires only supplying `Eq.refl 20` on `evalNativeBinRc ... = 20` (`<= std3`, `0` custom axioms).
-/
theorem unsat_of_evalNativeBinRc_eq_20_packed
    (wordCount packed n cfgNat workCap : Nat) (e : BVLogicalExpr)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap))
    (hrc : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) workCap hwp = 20)
    (hparse : BVProg.parseWords (unpackWordsLE wordCount packed) = some e)
    (hbound : Nat.shiftRight packed (32 * wordCount) = 0)
    (hn : packed + Nat.shiftLeft 1 (32 * wordCount) = n) :
    e.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_bytes (unpackWordsLE wordCount packed)
    (decodeByteArray n) (decodeByteArray cfgNat) workCap e hwp hrc hparse
    (by
      rw [decodeByteArray_data_toList]
      exact decodeBytes_eq_wordsToBytesLE_unpackWordsLE wordCount packed n hbound hn)

end

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 unpackWordsLE
#assert_std3 packWordsLE
#assert_std3 unpackWordsLE_packWordsLE
#assert_std3 packWordsLE_shiftRight_zero
#assert_std3 packWordsLE_add_shiftLeft_eq_encodeBytes
#assert_std3 bvSolve_qbe3WpSingleton_of_len
#assert_std3 bvSolve_qbe3WpSingleton_of_sizedBytes
#assert_std3 bvSolve_qbe3WpSingleton_of_packed_len
#assert_std3 bvSolveBufPost_of_evalNativeBinRc
#assert_std3 bvSolveBufPost_of_evalNativeBinRc_eq_20
#assert_std3 bvSolveBufPost_sizedInputs_of_evalNativeBinRc_eq_20
#assert_std3 bvSolveBufPost_packed_of_evalNativeBinRc_eq_20
#assert_std3 unsat_of_evalNativeBinRc_eq_20_parse
#assert_std3 unsat_of_evalNativeBinRc_eq_20_bytes
#assert_std3 unsat_of_evalNativeBinRc_eq_20_sizedBytes
#assert_std3 unsat_of_evalNativeBinRc_eq_20_packed

end LeanQbe.T.Examples.Native.BvSolveInKernelBridge
