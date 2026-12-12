/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.CircuitLib.RadixTree

/-!
# Chip-Agnostic Tier-0 `ariscaProc` & AIG-Lane Cut-Substitution Bridge (`MulCutAigBridge`)

Strictly Tier-0, ISA-free, solver-free, `<= std3` (`0` `sorry`, `0` `Amd64`/`Arm64`/`Kissat`/
`Bao1x`/`LeanQbeAttest` imports) bridge connecting LeanQbe's verified standalone ART v1.5 checker
`Native.AriscaCheck.ariscaProc` (`45`-function C0 verified x86-64/AArch64 `byteSem` image) and
`MulCutNative.aigCutSubstCheckProc` directly to `SiliconMiterBridge.MultiCutFullMiterBundle` and
`ZeroGapGeneric.chip_zero_gap_live`:

1. **`O(1)` `SizedBytes` `ariscaProc` Postcondition Extractors & Karatsuba-Fast AIGER Encoder:**
   - `wordAt_eq_sbWord32`: extracts the ART v1.5 header `spec` word (`wordAt art 2`) in `O(1)` GMP
     arithmetic without materializing `artSb.toList`.
   - `encodeAigerSeqSizedFast` + `toList_encodeAigerSeqSizedFast`: `O(N log N)` chunked balanced
     Karatsuba GMP `SizedBytes` encoder matching `encodeAigerSeq` byte-for-byte.
   - `ariscaProp_of_runExecPost`, `ariscaProp_of_aigerSeq_runExecPost`,
     `ariscaProp_of_aigerSeq_fastPost`.
2. **Two Zero-Gap Algebraic Equivalence Routes (`<= std3`):**
   - **Route A (`spec = 0 / 1` transitivity):** `ariscaSpec01_transitivity`,
     `ariscaSpec1_transitivity`, `aigerSeq_evalComb_eq_of_ariscaSpec01`,
     `aigerSeq_evalComb_eq_of_ariscaSpec1_posts`, `aigerSeq_evalSignedMul_of_ariscaSpec1_post`.
     Checks `Gold` once and each `Impl` once directly via `ariscaProc` (`1 + 4 = 5` calls for
     BIO's four `33×33→64` signed multipliers — zero ART splicing, zero miter pairing!).
   - **Route B (`spec = 2` `SPEC_MITER`):** `ariscaSpec2_bit_equiv`,
     `ariscaSpec2_implies_aigerLaneEquiv`, `aigerSeq_evalComb_eq_of_ariscaSpec2_post`.
     Certifies `buildAriscaMiterAiger gGold gImpl` directly (`w ≤ 128`, supporting spliced ART
     certificates and arbitrary non-square / GF(`2^k`) / algebraic cones).
3. **Structural Lane Embedding (`AigLaneEmbedOk`, `checkAigLaneEmbedFast`) & Multi-Cut Master
   Composition (`AigCutShardBundle`, `multiCutFullMiterBundle_with_aigCutShards`,
   `chip_zero_gap_live_with_aigCuts`):**
   - `checkAigLaneEmbedFast`: `O((|amb| + |lane|) log |amb|)` `RadixTree`-backed structural
     embedding checker (zero `Array` indexing in Lean's kernel) supporting arbitrary global PI
     literals (including negated / constant PIs) and shared output inversion masks.
   - `liftLaneAigToGlobalPi` & `liftMultiLanesToGlobalPi`: constructive global-PI lane lifters.
   - `aigerMiterEquiv_of_cutSubst_and_arisca`, `AigCutShardBundle.miterEquiv`,
     `multiCutFullMiterBundle_with_aigCutShards`, and `chip_zero_gap_live_with_aigCuts`: plug
     `0..N` ARiSCA-discharged AIG-lane cut shards seamlessly into `MultiCutFullMiterBundle` and
     `ZeroGapGeneric.chip_zero_gap_live` with zero new native checker images.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProgInit (RadixTree u32Bound)
open LeanQbe.T.Examples.CircuitLib.RadixTree
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Native.AriscaCheck

/-! ## 1. `O(1)` `SizedBytes` `ariscaProc` Postcondition Lifters & Fast Balanced AIGER Encoding -/

public section

private theorem testBit_add_mul_256 (a b k : Nat) (ha : a < 256) :
    (a + 256 * b).testBit k = if k < 8 then a.testBit k else b.testBit (k - 8) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hk : k < 8
  · simp only [hk, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 256 = 2 ^ k * (2 * 2 ^ (7 - k)) := by
      rw [show (2 : Nat) * 2 ^ (7 - k) = 2 ^ (8 - k) by rw [← Nat.pow_succ']; congr 1; omega,
          ← Nat.pow_add, show k + (8 - k) = 8 by omega]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hdiv : (a + 256 * b) / 2 ^ k = a / 2 ^ k + 2 * (2 ^ (7 - k) * b) := by
      rw [hpow, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [hk, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 256 * 2 ^ (k - 8) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt ha, Nat.zero_add]

/-- `wordAt sb.toList k` equals `(sbWord32 sb k).toNat` for any in-bounds 32-bit word (`<= std3`,
zero list materialization in Lean's kernel). -/
theorem wordAt_eq_sbWord32 (sb : SizedBytes) {k : Nat} (hk : 4 * k + 4 ≤ sb.len) :
    wordAt sb.toList k = (sbWord32 sb k).toNat := by
  have hLen : 4 * k + 4 ≤ sb.toList.length := by rw [SizedBytes.toList_length]; exact hk
  have hRd := sbWord32_eq_rdU32At sb hk
  rw [← hRd]
  unfold wordAt Arisca.Spec.Header.u32LE rdU32At
  simp only [hLen, ↓reduceDIte]
  have hGet : ∀ j (hj : j < sb.toList.length), sb.toList.getD j 0 = sb.toList[j]'hj := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hGet (4 * k) (by omega), hGet (4 * k + 1) (by omega),
      hGet (4 * k + 2) (by omega), hGet (4 * k + 3) (by omega)]
  let b0 := sb.toList[4 * k]'(by omega)
  let b1 := sb.toList[4 * k + 1]'(by omega)
  let b2 := sb.toList[4 * k + 2]'(by omega)
  let b3 := sb.toList[4 * k + 3]'(by omega)
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have hb2 : b2.toNat < 256 := b2.toNat_lt
  have hb3 : b3.toNat < 256 := b3.toNat_lt
  change b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat =
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
    (b3.toUInt32 <<< 24)).toNat
  have hNest : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by omega
  rw [hNest]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
      UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32,
      show (8 : UInt32).toNat % 32 = 8 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  have hZeroBit : ∀ (x : Nat) (t : Nat), x < 256 → 8 ≤ t → x.testBit t = false := by
    intro x t hx ht
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : x < 2 ^ t :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht)
    rw [Nat.div_eq_of_lt hlt]; rfl
  rw [testBit_add_mul_256 b0.toNat _ i hb0]
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega, show ¬ (8 ≤ i) by omega,
          show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · simp only [h8, ↓reduceIte]
    rw [testBit_add_mul_256 b1.toNat _ (i - 8) hb1]
    by_cases h16 : i < 16
    · have h0 := hZeroBit b0.toNat i hb0 (by omega)
      simp [show i - 8 < 8 by omega, show i < 32 by omega, show 8 ≤ i by omega,
            show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, h0]
    · simp only [show ¬ (i - 8 < 8) by omega, ↓reduceIte]
      rw [testBit_add_mul_256 b2.toNat b3.toNat (i - 8 - 8) hb2]
      by_cases h24 : i < 24
      · have h0 := hZeroBit b0.toNat i hb0 (by omega)
        have h1 := hZeroBit b1.toNat (i - 8) hb1 (by omega)
        have hlt24 : i - 8 - 8 < 8 := by omega
        simp only [hlt24, ↓reduceIte]
        simp [show i < 32 by omega, show 8 ≤ i by omega,
              show 16 ≤ i by omega, show ¬ (24 ≤ i) by omega,
              show i - 8 - 8 = i - 16 by omega, h0, h1]
      · simp only [show ¬ (i - 8 - 8 < 8) by omega, ↓reduceIte]
        by_cases h32 : i < 32
        · have h0 := hZeroBit b0.toNat i hb0 (by omega)
          have h1 := hZeroBit b1.toNat (i - 8) hb1 (by omega)
          have h2 := hZeroBit b2.toNat (i - 16) hb2 (by omega)
          simp [h32, show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega,
                show i - 8 - 8 - 8 = i - 24 by omega, h0, h1, h2]
        · have h0 := hZeroBit b0.toNat i hb0 (by omega)
          have h1 := hZeroBit b1.toNat (i - 8) hb1 (by omega)
          have h2 := hZeroBit b2.toNat (i - 16) hb2 (by omega)
          have h3 := hZeroBit b3.toNat (i - 8 - 8 - 8) hb3 (by omega)
          simp [h32, show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega,
                h0, h1, h2, h3]

/-- Lift raw `ariscaPost` (`rc = 20#64`) to `ariscaCircuitProp` on the parsed `Arisca.Aig`. -/
theorem ariscaProp_of_post {aigBs artBs : List UInt8} {g : Arisca.Aig} {spec : Nat}
    {outs : NativeOutputs}
    (hParse : Arisca.parseAig (toNatBytes aigBs) = some g)
    (hSpec : wordAt artBs 2 = spec)
    (hPost : ariscaPost #[aigBs, artBs] (NativeObs.mk 20#64 outs)) :
    ariscaCircuitProp (BitVec.ofNat 32 spec) g := by
  obtain ⟨g', hP', hProp⟩ := hPost.2 rfl (by simp)
  have hEq : g' = g := Option.some.inj (hP'.symm.trans hParse)
  subst hEq
  simpa [hSpec] using hProp

/-- Lift `SizedBytes`-level `NativeProc.post (ariscaProc workLen)` (`rc = 20#64`) directly to
`ariscaCircuitProp` using `O(1)` `sbWord32 artSb 2` extraction (`<= std3`). -/
theorem ariscaProp_of_runExecPost {workLen spec : Nat} {aigSb artSb : SizedBytes}
    {g : Arisca.Aig} {outs : NativeOutputs}
    (hParse : Arisca.parseAig (toNatBytes aigSb.toList) = some g)
    (hArtLen : 12 ≤ artSb.len)
    (hSpec : sbWord32 artSb 2 = UInt32.ofNat spec)
    (hSpecLt : spec < 2 ^ 32)
    (hPost : NativeProc.post (ariscaProc workLen) (sizedInputs #[aigSb, artSb])
      (NativeObs.mk 20#64 outs)) :
    ariscaCircuitProp (BitVec.ofNat 32 spec) g := by
  have hRaw : ariscaPost #[aigSb.toList, artSb.toList] (NativeObs.mk 20#64 outs) := by
    simpa [ariscaProc, sizedInputs] using hPost
  have hW : wordAt artSb.toList 2 = spec := by
    rw [wordAt_eq_sbWord32 artSb (by omega), hSpec]
    change (BitVec.ofNat 32 spec).toNat = spec
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSpecLt]
  exact ariscaProp_of_post hParse hW hRaw

/-- Lift `ariscaProc` (`rc = 20#64`) on `aigSb` encoding a combinational `AigerSeq` `g` directly
to `ariscaCircuitProp` on `g.toArisca` (`<= std3`, zero kernel AIGER parsing). -/
theorem ariscaProp_of_aigerSeq_runExecPost {workLen spec : Nat} {g : AigerSeq}
    {aigSb artSb : SizedBytes} {outs : NativeOutputs}
    (hWf : g.Wf) (hL : g.L = 0) (hO : g.O < 2 ^ 32)
    (hAig : aigSb.toList = encodeAigerSeq g)
    (hArtLen : 12 ≤ artSb.len)
    (hSpec : sbWord32 artSb 2 = UInt32.ofNat spec)
    (hSpecLt : spec < 2 ^ 32)
    (hPost : NativeProc.post (ariscaProc workLen) (sizedInputs #[aigSb, artSb])
      (NativeObs.mk 20#64 outs)) :
    ariscaCircuitProp (BitVec.ofNat 32 spec) g.toArisca := by
  have hParse : Arisca.parseAig (toNatBytes aigSb.toList) = some g.toArisca := by
    rw [hAig]
    exact arisca_parseAig_encodeAigerSeq hWf hL hO
  exact ariscaProp_of_runExecPost hParse hArtLen hSpec hSpecLt hPost

/-! ### Karatsuba-Fast Chunked Balanced `SizedBytes` AIGER Encoder (`O(N log N)`) -/

/-- Split a gate list into chunks of at most `chunkSz` gates (`chunkSz ≥ 1`), encoding each chunk
with `encodeAndsSized` in `O(chunkSz)` Horner steps. -/
@[expose] def encodeAndsChunksGo (I L chunkSz : Nat) :
    Nat → Nat → List (UInt32 × UInt32) → List SizedBytes
  | 0, j, gs => if gs.isEmpty then [] else [encodeAndsSized I L j gs]
  | _ + 1, _, [] => []
  | fuel + 1, j, g :: rest =>
    let chunk := (g :: rest).take chunkSz
    let tail := (g :: rest).drop chunkSz
    encodeAndsSized I L j chunk :: encodeAndsChunksGo I L chunkSz fuel (j + chunk.length) tail

/-- Kernel-fast `O(N log N)` Karatsuba-GMP `SizedBytes` encoder for AIGER delta-varint AND gates,
splitting into 128-gate chunks and combining via `sbConcatBalancedAuxFast 16`. -/
@[expose] def encodeAndsSizedBalanced (I L : Nat) (gs : List (UInt32 × UInt32)) : SizedBytes :=
  sbConcatBalancedAuxFast 16 (encodeAndsChunksGo I L 128 (gs.length / 128 + 1) 0 gs)

/-- Kernel-fast `O(N log N)` `SizedBytes` encoder for a complete `AigerSeq` (using `sbConcatFast`
and chunked balanced `encodeAndsSizedBalanced`; avoids `Nat.shiftLeft` and `O(N^2)` Horner). -/
@[expose] def encodeAigerSeqSizedFast (g : AigerSeq) : SizedBytes :=
  let hdrSb := SizedBytes.ofList (encodeAigerHdr g.M g.I g.L g.O g.A)
  let latSb := SizedBytes.ofList (encodeLatchesGo g.I g.latchNext g.latchReset g.L 0)
  let outSb := SizedBytes.ofList (encodeLitLines g.outs.toList)
  let andSb := encodeAndsSizedBalanced g.I g.L g.ands.toList
  sbConcatFast (sbConcatFast (sbConcatFast hdrSb latSb) outSb) andSb

private theorem sbPairPassFast_valid : ∀ (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) → 8 * sbListSumLen xs < 4294967296 →
    (∀ y ∈ sbPairPassFast xs, y.Valid) ∧
    ((sbPairPassFast xs).map SizedBytes.toList).flatten = (xs.map SizedBytes.toList).flatten ∧
    sbListSumLen (sbPairPassFast xs) = sbListSumLen xs
  | [], _, _ => ⟨(fun _ h => nomatch h), rfl, rfl⟩
  | [a], hall, _ => ⟨hall, rfl, rfl⟩
  | a :: b :: rest, hall, hSum => by
    simp only [sbListSumLen] at hSum
    have ha : a.Valid := hall a List.mem_cons_self
    have hb : b.Valid := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ x ∈ rest, x.Valid :=
      fun x hx => hall x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have ih := sbPairPassFast_valid rest hrest (by omega)
    have hBlt : Nat.blt (8 * a.len) 4294967296 = true := by
      simp [Nat.blt, Nat.ble_eq]; omega
    have hEq : sbConcatFast a b = sbConcat a b := (sbConcat_eq_sbConcatFast a b hBlt).symm
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      simp only [sbPairPassFast, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · rw [hEq]; exact sbConcat_valid ha hb
      · exact ih.1 y hy'
    · simp only [sbPairPassFast, List.map_cons, List.flatten_cons]
      rw [hEq, toList_sbConcat ha hb, ih.2.1, List.append_assoc]
    · simp only [sbPairPassFast, sbListSumLen, sbConcatFast]
      rw [ih.2.2]; omega

private theorem sbConcatListFast_valid_toList : ∀ (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) → 8 * sbListSumLen xs < 4294967296 →
    (sbConcatListFast xs).Valid ∧
    (sbConcatListFast xs).toList = (xs.map SizedBytes.toList).flatten
  | [], _, _ => ⟨sbEmpty_valid, rfl⟩
  | b :: rest, hall, hSum => by
    simp only [sbListSumLen] at hSum
    have hb : b.Valid := hall b List.mem_cons_self
    have ih := sbConcatListFast_valid_toList rest
      (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by omega)
    have hBlt : Nat.blt (8 * b.len) 4294967296 = true := by
      simp [Nat.blt, Nat.ble_eq]; omega
    have hEq : sbConcatFast b (sbConcatListFast rest) = sbConcat b (sbConcatListFast rest) :=
      (sbConcat_eq_sbConcatFast b _ hBlt).symm
    simp only [sbConcatListFast, List.map_cons, List.flatten_cons]
    rw [hEq]
    exact ⟨sbConcat_valid hb ih.1, by rw [toList_sbConcat hb ih.1, ih.2]⟩

private theorem sbConcatListFast_len_loc : ∀ (ys : List SizedBytes),
    (sbConcatListFast ys).len = sbListSumLen ys
  | [] => rfl
  | y :: yt => by
    simp [sbConcatListFast, sbConcatFast, sbListSumLen, sbConcatListFast_len_loc yt]

private theorem sbPairPassFast_sumLen_loc : ∀ (ys : List SizedBytes),
    sbListSumLen (sbPairPassFast ys) = sbListSumLen ys
  | [] => rfl
  | [_] => rfl
  | x :: y :: zs => by
    simp only [sbPairPassFast, sbConcatFast, sbListSumLen, sbPairPassFast_sumLen_loc zs]; omega

private theorem sbConcatBalancedAuxFast_valid_toList (d : Nat) :
    ∀ (xs : List SizedBytes),
      (∀ x ∈ xs, x.Valid) → 8 * sbListSumLen xs < 4294967296 →
      (sbConcatBalancedAuxFast d xs).Valid ∧
      (sbConcatBalancedAuxFast d xs).toList = (xs.map SizedBytes.toList).flatten ∧
      (sbConcatBalancedAuxFast d xs).len = sbListSumLen xs := by
  induction d with
  | zero =>
    intro xs hall hSum
    cases xs with
    | nil => exact ⟨sbEmpty_valid, rfl, rfl⟩
    | cons a rest =>
      cases rest with
      | nil =>
        exact ⟨hall a List.mem_cons_self, by simp [sbConcatBalancedAuxFast],
          by simp [sbConcatBalancedAuxFast, sbListSumLen]⟩
      | cons b tl =>
        have h := sbConcatListFast_valid_toList (a :: b :: tl) hall hSum
        exact ⟨h.1, h.2, sbConcatListFast_len_loc (a :: b :: tl)⟩
  | succ d ihd =>
    intro xs hall hSum
    cases xs with
    | nil => exact ⟨sbEmpty_valid, rfl, rfl⟩
    | cons a rest =>
      cases rest with
      | nil =>
        exact ⟨hall a List.mem_cons_self, by simp [sbConcatBalancedAuxFast],
          by simp [sbConcatBalancedAuxFast, sbListSumLen]⟩
      | cons b tl =>
        have hP := sbPairPassFast_valid (a :: b :: tl) hall hSum
        have ih := ihd (sbPairPassFast (a :: b :: tl)) hP.1 (by rw [hP.2.2]; exact hSum)
        exact ⟨ih.1, ih.2.1.trans hP.2.1, ih.2.2.trans hP.2.2⟩

private theorem encodeAndsChunksGo_props (I L chunkSz : Nat) :
    ∀ (fuel j : Nat) (gs : List (UInt32 × UInt32)),
      (∀ x ∈ encodeAndsChunksGo I L chunkSz fuel j gs, x.Valid) ∧
      ((encodeAndsChunksGo I L chunkSz fuel j gs).map SizedBytes.toList).flatten =
        encodeAndsAux I L j gs
  | 0, _, [] => ⟨(fun _ h => nomatch h), rfl⟩
  | 0, j, g :: rest => by
    unfold encodeAndsChunksGo
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ⟨fun x hx => hx ▸ encodeAndsSized_valid I L j (g :: rest),
      toList_encodeAndsSized I L j (g :: rest)⟩
  | _ + 1, _, [] => ⟨(fun _ h => nomatch h), rfl⟩
  | fuel + 1, j, g :: rest => by
    unfold encodeAndsChunksGo
    let chunk := (g :: rest).take chunkSz
    let tail := (g :: rest).drop chunkSz
    have ih := encodeAndsChunksGo_props I L chunkSz fuel (j + chunk.length) tail
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact encodeAndsSized_valid I L j chunk
      · exact ih.1 x hx'
    · simp only [List.map_cons, List.flatten_cons]
      rw [toList_encodeAndsSized I L j chunk, ih.2, ← encodeAndsAux_append,
        List.take_append_drop]

private theorem sbListSumLen_eq_flatten_length : ∀ (xs : List SizedBytes),
    sbListSumLen xs = ((xs.map SizedBytes.toList).flatten).length
  | [] => rfl
  | x :: xs => by
    simp [sbListSumLen, List.map_cons, List.flatten_cons, List.length_append,
      SizedBytes.toList_length, sbListSumLen_eq_flatten_length xs]

private theorem encodeAndsSizedBalanced_len (I L : Nat) (gs : List (UInt32 × UInt32)) :
    (encodeAndsSizedBalanced I L gs).len = (encodeAndsAux I L 0 gs).length := by
  have hAux : ∀ d xs, (sbConcatBalancedAuxFast d xs).len = sbListSumLen xs := by
    intro d; induction d with
    | zero =>
      intro xs; cases xs with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => simp [sbConcatBalancedAuxFast, sbListSumLen]
        | cons b tl => exact sbConcatListFast_len_loc (a :: b :: tl)
    | succ d ihd =>
      intro xs; cases xs with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => simp [sbConcatBalancedAuxFast, sbListSumLen]
        | cons b tl =>
          simp only [sbConcatBalancedAuxFast]
          rw [ihd _, sbPairPassFast_sumLen_loc]
  unfold encodeAndsSizedBalanced
  rw [hAux, sbListSumLen_eq_flatten_length, (encodeAndsChunksGo_props I L 128 _ 0 gs).2]

/-- Validity and byte-for-byte soundness of `encodeAigerSeqSizedFast` (`<= std3`). -/
theorem encodeAigerSeqSizedFast_valid_toList (g : AigerSeq)
    (hLen : Nat.blt (8 * (encodeAigerSeqSizedFast g).len) 4294967296 = true) :
    (encodeAigerSeqSizedFast g).Valid ∧ (encodeAigerSeqSizedFast g).toList = encodeAigerSeq g := by
  have hLt : 8 * (encodeAigerSeqSizedFast g).len < 4294967296 := by
    have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hLen); omega
  let hdrSb := SizedBytes.ofList (encodeAigerHdr g.M g.I g.L g.O g.A)
  let latSb := SizedBytes.ofList (encodeLatchesGo g.I g.latchNext g.latchReset g.L 0)
  let outSb := SizedBytes.ofList (encodeLitLines g.outs.toList)
  let andSb := encodeAndsSizedBalanced g.I g.L g.ands.toList
  have hLenEq : (encodeAigerSeqSizedFast g).len =
      hdrSb.len + latSb.len + outSb.len + andSb.len := rfl
  rw [hLenEq] at hLt
  have hHdrV : hdrSb.Valid := SizedBytes.ofList_valid _
  have hLatV : latSb.Valid := SizedBytes.ofList_valid _
  have hOutV : outSb.Valid := SizedBytes.ofList_valid _
  have hChunks := encodeAndsChunksGo_props g.I g.L 128 (g.ands.toList.length / 128 + 1) 0
    g.ands.toList
  have hSumLt : 8 * sbListSumLen (encodeAndsChunksGo g.I g.L 128
      (g.ands.toList.length / 128 + 1) 0 g.ands.toList) < 4294967296 := by
    rw [sbListSumLen_eq_flatten_length, hChunks.2,
        ← encodeAndsSizedBalanced_len g.I g.L g.ands.toList]
    change 8 * andSb.len < 4294967296; omega
  have hAnd := sbConcatBalancedAuxFast_valid_toList 16 _ hChunks.1 hSumLt
  have hAndV : andSb.Valid := hAnd.1
  have hAndL : andSb.toList = encodeAndsAux g.I g.L 0 g.ands.toList := hAnd.2.1.trans hChunks.2
  have hB1 : Nat.blt (8 * hdrSb.len) 4294967296 = true := by simp [Nat.blt, Nat.ble_eq]; omega
  have h12Eq : sbConcatFast hdrSb latSb = sbConcat hdrSb latSb :=
    (sbConcat_eq_sbConcatFast hdrSb latSb hB1).symm
  have h12V : (sbConcat hdrSb latSb).Valid := sbConcat_valid hHdrV hLatV
  have hB2 : Nat.blt (8 * (sbConcat hdrSb latSb).len) 4294967296 = true := by
    simp [Nat.blt, Nat.ble_eq, sbConcat]; omega
  have h123Eq : sbConcatFast (sbConcat hdrSb latSb) outSb =
      sbConcat (sbConcat hdrSb latSb) outSb :=
    (sbConcat_eq_sbConcatFast (sbConcat hdrSb latSb) outSb hB2).symm
  have h123V : (sbConcat (sbConcat hdrSb latSb) outSb).Valid := sbConcat_valid h12V hOutV
  have hB3 : Nat.blt (8 * (sbConcat (sbConcat hdrSb latSb) outSb).len) 4294967296 = true := by
    simp [Nat.blt, Nat.ble_eq, sbConcat]; omega
  have hAllEq : encodeAigerSeqSizedFast g =
      sbConcat (sbConcat (sbConcat hdrSb latSb) outSb) andSb := by
    change sbConcatFast (sbConcatFast (sbConcatFast hdrSb latSb) outSb) andSb = _
    rw [h12Eq, h123Eq, ← sbConcat_eq_sbConcatFast _ andSb hB3]
  rw [hAllEq]
  refine ⟨sbConcat_valid h123V hAndV, ?_⟩
  rw [toList_sbConcat h123V hAndV, toList_sbConcat h12V hOutV, toList_sbConcat hHdrV hLatV,
      SizedBytes.toList_ofList, SizedBytes.toList_ofList, SizedBytes.toList_ofList, hAndL]
  rfl

/-- Convenience `ariscaProc` postcondition lifter taking `encodeAigerSeqSizedFast g = aigSb`
directly (discharged by `rfl` in `O(N log N)` Karatsuba GMP, `<= std3`). -/
theorem ariscaProp_of_aigerSeq_fastPost {workLen spec : Nat} {g : AigerSeq}
    {aigSb artSb : SizedBytes} {outs : NativeOutputs}
    (hWf : g.Wf) (hL : g.L = 0) (hO : g.O < 2 ^ 32)
    (hAigLen : Nat.blt (8 * aigSb.len) 4294967296 = true)
    (hAigEq : encodeAigerSeqSizedFast g = aigSb)
    (hArtLen : 12 ≤ artSb.len)
    (hSpec : sbWord32 artSb 2 = UInt32.ofNat spec)
    (hSpecLt : spec < 2 ^ 32)
    (hPost : NativeProc.post (ariscaProc workLen) (sizedInputs #[aigSb, artSb])
      (NativeObs.mk 20#64 outs)) :
    ariscaCircuitProp (BitVec.ofNat 32 spec) g.toArisca := by
  have hToList : aigSb.toList = encodeAigerSeq g := by
    rw [← hAigEq]
    exact (encodeAigerSeqSizedFast_valid_toList g (hAigEq ▸ hAigLen)).2
  exact ariscaProp_of_aigerSeq_runExecPost hWf hL hO hToList hArtLen hSpec hSpecLt hPost

/-! ## 2. `spec = 0 / 1` Transitivity & `spec = 2` `SPEC_MITER` Equivalence Theorems (`<= std3`) -/

private theorem outSliceL_range'_eq_sum (g : Arisca.Aig) (ρ : Nat → Bool) (off : Nat) :
    ∀ k s, Arisca.outSliceL g ρ off (List.range' s k) =
      2 ^ s * boolListToNat
        (List.ofFn fun i : Fin k => g.litVal ρ (g.outs.getD (off + s + i.val) 0))
  | 0, s => by simp [List.range', Arisca.outSliceL, boolListToNat]
  | k + 1, s => by
    rw [List.range'_succ, Arisca.outSliceL, outSliceL_range'_eq_sum g ρ off k (s + 1),
      List.ofFn_succ]
    simp only [boolListToNat, Fin.val_zero, Fin.val_succ, Nat.add_zero]
    have hFn : (fun i : Fin k => g.litVal ρ (g.outs.getD (off + s + (i.val + 1)) 0)) =
        (fun i : Fin k => g.litVal ρ (g.outs.getD (off + (s + 1) + i.val) 0)) := by
      funext i; congr 2; omega
    rw [hFn, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ]

private theorem boolListToNat_testBit_loc (bs : List Bool) (k : Nat) :
    (boolListToNat bs).testBit k = if h : k < bs.length then bs[k] else false := by
  induction bs generalizing k with
  | nil => simp [boolListToNat]
  | cons b bs ih =>
    change (b.toNat + 2 * boolListToNat bs).testBit k = _
    have hmul : b.toNat + 2 * boolListToNat bs = 2 * boolListToNat bs + b.toNat := by omega
    rw [hmul]
    cases k with
    | zero =>
      simp only [Nat.testBit_zero, Nat.mul_add_mod]
      cases b <;> rfl
    | succ k' =>
      have hdiv : (2 * boolListToNat bs + b.toNat) / 2 = boolListToNat bs := by
        cases b <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv, ih k']
      simp

/-- Exact bit `j < w` of `BitVec.ofNat w (Arisca.outSlice g ρ off w)` is
`g.litVal ρ (g.outs.getD (off + j) 0)` (`<= std3`). -/
theorem getLsbD_ofNat_outSlice (g : Arisca.Aig) (ρ : Nat → Bool) (off w : Nat)
    {j : Nat} (hj : j < w) :
    (BitVec.ofNat w (Arisca.outSlice g ρ off w)).getLsbD j =
      g.litVal ρ (g.outs.getD (off + j) 0) := by
  unfold Arisca.outSlice
  rw [List.range_eq_range', outSliceL_range'_eq_sum g ρ off w 0]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero, BitVec.getLsbD_ofNat, hj, decide_true,
    Bool.true_and, boolListToNat_testBit_loc, List.length_ofFn, ↓reduceDIte, List.getElem_ofFn]

private theorem outWord_eq_outSlice_loc (g : Arisca.Aig) (ρ : Nat → Bool) :
    Arisca.outWord g ρ = Arisca.outSlice g ρ 0 g.outs.length := by
  have aux : ∀ js, Arisca.outWordL g ρ js = Arisca.outSliceL g ρ 0 js := by
    intro js; induction js with
    | nil => rfl
    | cons j js ih => simp [Arisca.outWordL, Arisca.outSliceL, ih]
  exact aux (List.range g.outs.length)

/-- Exact bit `j < g.outs.length` of `BitVec.ofNat g.outs.length (Arisca.outWord g ρ)` is
`g.litVal ρ (g.outs.getD j 0)` (`<= std3`). -/
theorem getLsbD_ofNat_outWord (g : Arisca.Aig) (ρ : Nat → Bool)
    {j : Nat} (hj : j < g.outs.length) :
    (BitVec.ofNat g.outs.length (Arisca.outWord g ρ)).getLsbD j =
      g.litVal ρ (g.outs.getD j 0) := by
  rw [outWord_eq_outSlice_loc]
  simpa using getLsbD_ofNat_outSlice g ρ 0 g.outs.length hj

/-- **Route A (`spec = 0 / 1` Transitivity, `ariscaSpec01_transitivity`, `<= std3`):**
If two `Arisca.Aig` circuits `g0` and `g1` with equal input and output counts both satisfy
`ariscaCircuitProp spec` for the same multiplier spec (`0#32` unsigned or `1#32` signed), then
they agree bit-for-bit on every output bit across all input valuations `ρ`. -/
theorem ariscaSpec01_transitivity {spec : BitVec 32} {g0 g1 : Arisca.Aig}
    (hSpec : spec = 0#32 ∨ spec = 1#32)
    (hI : g0.I = g1.I) (hO : g0.outs.length = g1.outs.length)
    (h0 : ariscaCircuitProp spec g0) (h1 : ariscaCircuitProp spec g1) :
    ∀ (ρ : Nat → Bool) (j : Nat), j < g0.outs.length →
      g0.litVal ρ (g0.outs.getD j 0) = g1.litVal ρ (g1.outs.getD j 0) := by
  have hNe2 : spec ≠ 2#32 := by rcases hSpec with rfl | rfl <;> decide
  unfold ariscaCircuitProp at h0 h1
  simp only [hNe2, ↓reduceIte] at h0 h1
  intro ρ j hj
  have hEq0 := h0.2 ρ
  have hEq1 := h1.2 ρ
  have hBv : BitVec.ofNat g0.outs.length (Arisca.outWord g0 ρ) =
      BitVec.ofNat g0.outs.length (Arisca.outWord g1 ρ) := by
    rw [hEq0, hI, hO, ← hEq1]
  have hBit := congrArg (fun bv => bv.getLsbD j) hBv
  rw [getLsbD_ofNat_outWord g0 ρ hj] at hBit
  have hBit1 : (BitVec.ofNat g0.outs.length (Arisca.outWord g1 ρ)).getLsbD j =
      g1.litVal ρ (g1.outs.getD j 0) := by
    rw [hO]
    exact getLsbD_ofNat_outWord g1 ρ (hO ▸ hj)
  exact hBit.trans hBit1

/-- **Signed Multiplier Transitivity (`ariscaSpec1_transitivity`, `<= std3`):**
Specialization of `ariscaSpec01_transitivity` to `spec = 1#32` (`SignedMul`). -/
theorem ariscaSpec1_transitivity {g0 g1 : Arisca.Aig}
    (hI : g0.I = g1.I) (hO : g0.outs.length = g1.outs.length)
    (h0 : ariscaCircuitProp 1#32 g0) (h1 : ariscaCircuitProp 1#32 g1) :
    ∀ (ρ : Nat → Bool) (j : Nat), j < g0.outs.length →
      g0.litVal ρ (g0.outs.getD j 0) = g1.litVal ρ (g1.outs.getD j 0) :=
  ariscaSpec01_transitivity (Or.inr rfl) hI hO h0 h1

/-- Lift `ariscaSpec01_transitivity` directly to `AigerSeq.evalComb` (`<= std3`). -/
theorem aigerSeq_evalComb_eq_of_ariscaSpec01 {spec : BitVec 32} {g0 g1 : AigerSeq}
    (hSpec : spec = 0#32 ∨ spec = 1#32)
    (hWf0 : g0.Wf) (hWf1 : g1.Wf) (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hI : g0.I = g1.I) (hO : g0.O = g1.O)
    (h0 : ariscaCircuitProp spec g0.toArisca) (h1 : ariscaCircuitProp spec g1.toArisca) :
    ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv := by
  have hOAr : g0.toArisca.outs.length = g1.toArisca.outs.length := by
    simp [AigerSeq.toArisca, hWf0.outs_sz, hWf1.outs_sz, hO]
  have hTr := ariscaSpec01_transitivity hSpec hI hOAr h0 h1
  intro iv
  apply List.ext_getElem
  · simp [AigerSeq.evalComb, hO]
  · intro j hj0 hj1
    have hjO : j < g0.O := by simpa [AigerSeq.evalComb] using hj0
    have hjAr : j < g0.toArisca.outs.length := by
      simp [AigerSeq.toArisca, hWf0.outs_sz, hjO]
    have hBit := hTr iv j hjAr
    rw [toArisca_outBit_getD g0 hWf0 hL0 iv j, toArisca_outBit_getD g1 hWf1 hL1 iv j] at hBit
    simpa [List.getD_eq_getElem?_getD, hj0, hj1] using hBit

/-- **Direct Two-Post `ariscaProc` (`spec = 1`) Equivalence (`<= std3`):**
Two verified `ariscaProc` (`spec = 1`, `rc = 20#64`) postconditions — one on `gGold` and one on
`gImpl` — directly prove `∀ iv, gGold.evalComb iv = gImpl.evalComb iv` (zero ART splicing, zero
miter pairing!). -/
theorem aigerSeq_evalComb_eq_of_ariscaSpec1_posts {workG workI : Nat} {gGold gImpl : AigerSeq}
    {aigSbG artSbG aigSbI artSbI : SizedBytes} {oG oI : NativeOutputs}
    (hWfG : gGold.Wf) (hWfI : gImpl.Wf) (hLG : gGold.L = 0) (hLI : gImpl.L = 0)
    (hI : gGold.I = gImpl.I) (hO : gGold.O = gImpl.O) (hOLt : gGold.O < 2 ^ 32)
    (hAigG : aigSbG.toList = encodeAigerSeq gGold)
    (hAigI : aigSbI.toList = encodeAigerSeq gImpl)
    (hArtLenG : 12 ≤ artSbG.len) (hArtLenI : 12 ≤ artSbI.len)
    (hSpecG : sbWord32 artSbG 2 = 1) (hSpecI : sbWord32 artSbI 2 = 1)
    (hPostG : NativeProc.post (ariscaProc workG) (sizedInputs #[aigSbG, artSbG])
      (NativeObs.mk 20#64 oG))
    (hPostI : NativeProc.post (ariscaProc workI) (sizedInputs #[aigSbI, artSbI])
      (NativeObs.mk 20#64 oI)) :
    ∀ iv : Nat → Bool, gGold.evalComb iv = gImpl.evalComb iv :=
  aigerSeq_evalComb_eq_of_ariscaSpec01 (Or.inr rfl) hWfG hWfI hLG hLI hI hO
    (ariscaProp_of_aigerSeq_runExecPost hWfG hLG hOLt hAigG hArtLenG hSpecG (by decide) hPostG)
    (ariscaProp_of_aigerSeq_runExecPost hWfI hLI (hO ▸ hOLt) hAigI hArtLenI hSpecI (by decide)
      hPostI)

/-- **Direct `ariscaProc` (`spec = 1`) → Exact `BitVec` Signed Multiplication (`<= std3`):**
Proves that a combinational `AigerSeq` `g` (`I = w + w`, `O = outW`, `0 < w`) certified by
`ariscaProc` (`spec = 1`, `rc = 20#64`) computes exact `a.signExtend outW * b.signExtend outW`
for every `a b : BitVec w` (`a` in PIs `0 .. w - 1`, `b` in PIs `w .. 2*w - 1`). -/
theorem aigerSeq_evalSignedMul_of_ariscaSpec1_post {workLen w outW : Nat} {g : AigerSeq}
    {aigSb artSb : SizedBytes} {outs : NativeOutputs}
    (hw : 0 < w) (hWf : g.Wf) (hL : g.L = 0)
    (hI : g.I = w + w) (hO : g.O = outW) (hOLt : outW < 2 ^ 32)
    (hAig : aigSb.toList = encodeAigerSeq g)
    (hArtLen : 12 ≤ artSb.len) (hSpec : sbWord32 artSb 2 = 1)
    (hPost : NativeProc.post (ariscaProc workLen) (sizedInputs #[aigSb, artSb])
      (NativeObs.mk 20#64 outs)) :
    ∀ (a b : BitVec w),
      let iv : Nat → Bool := fun i =>
        if i < w then a.getLsbD i else b.getLsbD (i - w)
      bvOfFn (fun j : Fin outW => (g.evalComb iv).getD j.val false) =
        a.signExtend outW * b.signExtend outW := by
  have hAr : ariscaCircuitProp 1#32 g.toArisca :=
    ariscaProp_of_aigerSeq_runExecPost hWf hL (hO ▸ hOLt) hAig hArtLen hSpec (by decide) hPost
  have hMul := ariscaProp_implies_evalCombBits_mul true (Or.inr hw) hWf hL hI hO hAr
  intro a b iv
  have hPair := hMul b a
  simp only [evalMulBv, ↓reduceIte] at hPair
  rw [BitVec.mul_comm] at hPair
  rw [← hPair]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_bvOfFn _ _ hj]
  rw [bitsToBitVec_getLsbD' _ ⟨j, hj⟩]
  have hjO : j < g.O := hO.symm ▸ hj
  have hjLen : j < (g.evalComb iv).length := by simp [AigerSeq.evalComb, hjO]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLen, Option.getD_some]
  simp only [AigerSeq.evalComb, List.getElem_ofFn, Bits.cast, evalCombBits]
  congr 1
  · funext i
    change iv i.val =
      ((Quartz.QType.bits w).pack b ++ (Quartz.QType.bits w).pack a).getLsbD i.val
    rw [BitVec.getLsbD_append]
    by_cases hi : i.val < w
    · simp [iv, hi, Quartz.QType.pack, Quartz.QType.size]
    · simp [iv, hi, Quartz.QType.pack, Quartz.QType.size]

/-- Exact `BitVec` output of an `Arisca.Aig` evaluated on signed/unsigned `(a, b : BitVec w)`
(`a` mapped to PIs `0 .. w - 1`, `b` mapped to PIs `w .. 2*w - 1`). -/
@[expose] def evalAriscaMulVec (g : Arisca.Aig) (w outW : Nat) (a b : BitVec w) : BitVec outW :=
  bvOfFn fun j : Fin outW =>
    g.litVal (fun i => if i < w then a.getLsbD i else b.getLsbD (i - w)) (g.outs.getD j.val 0)

/-- Any `Arisca.Aig` with `g.I = w + w` (`0 < w`), `g.outs.length = outW`, and
`ariscaCircuitProp 1#32 g` computes exact two's-complement signed multiplication
`a.signExtend outW * b.signExtend outW` on every `(a, b : BitVec w)` (`<= std3`). -/
theorem evalAriscaMulVec_eq_signedMul {g : Arisca.Aig} {w outW : Nat}
    (hw : 0 < w) (hI : g.I = w + w) (hO : g.outs.length = outW)
    (hProp : ariscaCircuitProp 1#32 g) :
    ∀ a b : BitVec w, evalAriscaMulVec g w outW a b = a.signExtend outW * b.signExtend outW := by
  unfold ariscaCircuitProp at hProp
  simp only [show (1#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte] at hProp
  intro a b
  let inp : Bits (w + w) := fun i =>
    if i.val < w then a.getLsbD i.val else b.getLsbD (i.val - w)
  let ρ := piEnvOfBits inp
  have hSpec := hProp.2 ρ
  have hDiv : g.I / 2 = w := by rw [hI]; omega
  rw [hO, hDiv] at hSpec
  have hOps := inWord_ofInt_eq_evalMul_operand true w outW (Or.inr hw) a b
  have hLhs : BitVec.ofNat outW (Arisca.outWord g ρ) = evalAriscaMulVec g w outW a b := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    unfold evalAriscaMulVec
    rw [getLsbD_bvOfFn _ _ hj]
    have hBit : (BitVec.ofNat outW (Arisca.outWord g ρ)).getLsbD j =
        g.litVal ρ (g.outs.getD j 0) := by
      rw [← hO]
      exact getLsbD_ofNat_outWord g ρ (hO.symm ▸ hj)
    rw [hBit]
    have hρEq : ∀ n, g.nodeVal ρ n =
        g.nodeVal (fun i => if i < w then a.getLsbD i else b.getLsbD (i - w)) n := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases h0 : n = 0
        · subst h0; rw [Arisca.Aig.nodeVal_zero, Arisca.Aig.nodeVal_zero]
        · by_cases hLeI : n ≤ g.I
          · rw [Arisca.Aig.nodeVal_pi g _ n h0 hLeI, Arisca.Aig.nodeVal_pi g _ n h0 hLeI]
            have hlt : n - 1 < w + w := by omega
            simp only [ρ, piEnvOfBits, hlt, ↓reduceDIte, inp]
          · unfold Arisca.Aig.nodeVal
            simp only [h0, hLeI, ↓reduceIte]
            congr 1
            · split
              · next h1 => rw [ih _ h1]
              · rfl
            · split
              · next h2 => rw [ih _ h2]
              · rfl
    unfold Arisca.Aig.litVal
    rw [hρEq]
  rw [← hLhs, hSpec]
  have h1 := hOps.1
  have h2 := hOps.2
  simp only [↓reduceIte] at h1 h2
  change BitVec.ofInt outW (inWord true w (piEnvOfBits inp) 0) *
      BitVec.ofInt outW (inWord true w (piEnvOfBits inp) w) = _
  rw [h1, h2]

private theorem pnumGo_delim_loc {β : Type} (fail : β) (k : Nat → List Nat → β)
    (term : Nat) (ht : term < 48) :
    ∀ (ds : List Nat) (acc : Nat) (post : List Nat),
      (∀ d ∈ ds, d < 10) →
      Arisca.pnumGo term fail k (ds.map (48 + ·) ++ term :: post) acc =
        k (valOfDigits acc ds) post
  | [], acc, post, _ => by
    simp only [List.map_nil, List.nil_append, valOfDigits, Arisca.pnumGo]
    have hNotDig : Arisca.isDigit term = false := by
      unfold Arisca.isDigit
      have hb : Nat.ble 48 term = false := by
        cases h : Nat.ble 48 term
        · rfl
        · have := Nat.ble_eq.mp h; omega
      rw [hb]
    rw [hNotDig]
    simp
  | d :: ds, acc, post, hall => by
    have hd : d < 10 := hall d List.mem_cons_self
    have hrest : ∀ x ∈ ds, x < 10 := fun x hx => hall x (List.mem_cons_of_mem d hx)
    simp only [List.map_cons, List.cons_append, valOfDigits, Arisca.pnumGo]
    have hDig : Arisca.isDigit (48 + d) = true := by
      unfold Arisca.isDigit
      have h1 : Nat.ble 48 (48 + d) = true := Nat.ble_eq.mpr (by omega)
      have h2 : Nat.ble (48 + d) 57 = true := Nat.ble_eq.mpr (by omega)
      rw [h1, h2]
    rw [hDig]
    dsimp only
    rw [show Nat.sub (48 + d) 48 = d by change 48 + d - 48 = d; omega]
    exact pnumGo_delim_loc fail k term ht ds (Nat.add (Nat.mul acc 10) d) post hrest

private theorem toDigitsRev_props_loc :
    ∀ (fuel n : Nat), n < 10 ^ (fuel + 1) →
      1 ≤ (toDigitsRev fuel n).length ∧
      (∀ d ∈ toDigitsRev fuel n, d < 10) ∧
      valOfDigits 0 (toDigitsRev fuel n).reverse = n
  | 0, n, hn => by
    simp only [Nat.zero_add, Nat.pow_one] at hn
    simp [toDigitsRev, valOfDigits, Nat.mod_eq_of_lt hn, hn]
  | fuel + 1, n, hn => by
    unfold toDigitsRev
    by_cases h10 : n < 10
    · simp [h10, valOfDigits]
    · simp only [h10, ↓reduceIte, List.length_cons, List.reverse_cons]
      have hpow : 10 ^ (fuel + 1 + 1) = 10 ^ (fuel + 1) * 10 := by rw [Nat.pow_succ]
      obtain ⟨hl1, hall, hval⟩ := toDigitsRev_props_loc fuel (n / 10) (by omega)
      have hApp : ∀ (v : Nat) (xs ys : List Nat),
          valOfDigits v (xs ++ ys) = valOfDigits (valOfDigits v xs) ys := by
        intro v xs ys; induction xs generalizing v with
        | nil => rfl
        | cons x rest ih => exact ih (v * 10 + x)
      refine ⟨by omega, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hm
        · exact Nat.mod_lt n (by decide)
        · exact hall d hm
      · rw [hApp, hval]; dsimp only [valOfDigits]; omega

private theorem pnum_encodeDec_loc {β : Type} (fail : β) (k : Nat → List Nat → β)
    (term : Nat) (ht : term < 48) (n : Nat) (hn : n < 2 ^ 32) (post : List Nat) :
    Arisca.pnum term fail ((encodeDec n).map UInt8.toNat ++ term :: post) k = k n post := by
  have hn10 : n < 10 ^ (9 + 1) := by omega
  obtain ⟨hl1, hall, hval⟩ := toDigitsRev_props_loc 9 n hn10
  have hallRev : ∀ d ∈ (toDigitsRev 9 n).reverse, d < 10 :=
    fun d hd => hall d (List.mem_reverse.mp hd)
  have hMap : (encodeDec n).map UInt8.toNat = (toDigitsRev 9 n).reverse.map (48 + ·) := by
    unfold encodeDec
    rw [List.map_map]
    apply List.map_congr_left
    intro d hd
    have hd10 := hallRev d hd
    change (UInt8.ofNat (48 + d)).toNat = 48 + d
    rw [UInt8.toNat_ofNat']; omega
  rw [hMap]
  cases hRev : (toDigitsRev 9 n).reverse with
  | nil =>
    have hLen : ((toDigitsRev 9 n).reverse).length = 0 := by rw [hRev]; rfl
    rw [List.length_reverse] at hLen; omega
  | cons d0 ds =>
    have hd0 : d0 < 10 := hallRev d0 (by rw [hRev]; exact List.mem_cons_self)
    unfold Arisca.pnum
    simp only [List.map_cons, List.cons_append, Arisca.rd]
    have hDig : Arisca.isDigit (48 + d0) = true := by
      unfold Arisca.isDigit
      have h1 : Nat.ble 48 (48 + d0) = true := Nat.ble_eq.mpr (by omega)
      have h2 : Nat.ble (48 + d0) 57 = true := Nat.ble_eq.mpr (by omega)
      rw [h1, h2]
    rw [hDig]
    dsimp only
    rw [← List.cons_append, ← List.map_cons, ← hRev,
        pnumGo_delim_loc fail k term ht _ 0 post hallRev, hval]

private theorem poutsGo_some_len {g : Arisca.Aig} {k : List Nat → List Nat → Option Arisca.Aig} :
    ∀ (n : Nat) (acc bs : List Nat),
      Arisca.poutsGo none k n acc bs = some g →
      ∃ outs bs', outs.length = n + acc.length ∧ k outs bs' = some g
  | 0, acc, bs, h => ⟨acc.reverse, bs, by simp, h⟩
  | n + 1, acc, bs, h => by
    unfold Arisca.poutsGo at h
    dsimp only [Arisca.pnum] at h
    cases bs with
    | nil => simp [Arisca.rd] at h
    | cons b bs' =>
      simp only [Arisca.rd] at h
      cases hDig : Arisca.isDigit b with
      | false => rw [hDig] at h; cases h
      | true =>
        rw [hDig] at h; dsimp only at h
        have hGo : ∀ (xs : List Nat) (a : Nat),
            Arisca.pnumGo 10 none (fun o rest => Arisca.poutsGo none k n (o :: acc) rest) xs a =
              some g →
            ∃ o rest, Arisca.poutsGo none k n (o :: acc) rest = some g := by
          intro xs; induction xs with
          | nil => intro _ hx; cases hx
          | cons c cs ih =>
            intro a hx
            simp only [Arisca.pnumGo] at hx
            cases hcd : Arisca.isDigit c with
            | false =>
              rw [hcd] at hx; dsimp only at hx
              cases hEq : Nat.beq c 10 with
              | false => rw [hEq] at hx; cases hx
              | true => rw [hEq] at hx; exact ⟨a, cs, hx⟩
            | true =>
              rw [hcd] at hx; exact ih _ hx
        obtain ⟨o, rest, hRest⟩ := hGo (b :: bs') 0 h
        obtain ⟨outs, bs'', hLen, hk⟩ := poutsGo_some_len n (o :: acc) rest hRest
        exact ⟨outs, bs'', by simp at hLen; omega, hk⟩

private theorem pandsGo_some_hdr {M I : Nat} {outs : List Nat} {g : Arisca.Aig} :
    ∀ (n lhs : Nat) (acc : List (Nat × Nat)) (bs : List Nat),
      Arisca.pandsGo none (fun ands => some ⟨M, I, outs, ands⟩) n lhs acc bs = some g →
      g.M = M ∧ g.I = I ∧ g.outs = outs
  | 0, _, acc, _, h => by
    change some ⟨M, I, outs, acc.reverse⟩ = some g at h
    injection h with hEq
    subst hEq
    exact ⟨rfl, rfl, rfl⟩
  | n + 1, lhs, acc, bs, h => by
    have hPvar : ∀ {γ : Type} (cont : Nat → List Nat → Option γ) (xs : List Nat) (a sh : Nat)
        (r : γ), Arisca.pvarGo none cont xs a sh = some r → ∃ v rest, cont v rest = some r := by
      intro γ cont xs; induction xs with
      | nil => intro _ _ _ hx; cases hx
      | cons c cs ih =>
        intro a sh r hx
        simp only [Arisca.pvarGo] at hx
        cases h128 : Nat.ble 128 c with
        | false => rw [h128] at hx; exact ⟨_, cs, hx⟩
        | true => rw [h128] at hx; exact ih _ _ r hx
    unfold Arisca.pandsGo at h
    dsimp only [Arisca.pvar] at h
    obtain ⟨d0, bs1, h1⟩ := hPvar _ bs 0 0 g h
    obtain ⟨d1, bs2, h2⟩ := hPvar _ bs1 0 0 g h1
    cases hC0 : (Bool.rec (Nat.ble d0 lhs) false (Nat.beq d0 0) : Bool) with
    | false => rw [hC0] at h2; cases h2
    | true =>
      rw [hC0] at h2; dsimp only at h2
      cases hC1 : Nat.ble d1 (Nat.sub lhs d0) with
      | false => rw [hC1] at h2; cases h2
      | true =>
        rw [hC1] at h2
        exact pandsGo_some_hdr n (Nat.add lhs 2) _ bs2 h2

/-- **`O(1)` Binary AIGER Header Dimension Extraction (`parseAig_hdr_dims_of_split`, `<= std3`):**
Extracts `g.M = M ∧ g.I = I ∧ g.outs.length = O` from `Arisca.parseAig (toNatBytes aigSb.toList) =
some g` by inspecting ONLY the ~25-byte ASCII header prefix `hdrSb` (zero kernel parsing of the
AIGER body!). -/
theorem parseAig_hdr_dims_of_split
    {hdrSb bodySb aigSb : SizedBytes} {g : Arisca.Aig} {M I O A : Nat}
    (hHdrV : hdrSb.Valid) (hBodyV : bodySb.Valid)
    (hSplit : sbConcat hdrSb bodySb = aigSb)
    (hHdr : hdrSb.toList = encodeAigerHdr M I 0 O A)
    (hM : M < 2 ^ 32) (hI : I < 2 ^ 32) (hO : O < 2 ^ 32) (hA : A < 2 ^ 32)
    (hParse : Arisca.parseAig (toNatBytes aigSb.toList) = some g) :
    g.M = M ∧ g.I = I ∧ g.outs.length = O := by
  have hBytes : toNatBytes aigSb.toList =
      (encodeAigerHdr M I 0 O A).map UInt8.toNat ++ toNatBytes bodySb.toList := by
    rw [← hSplit, toList_sbConcat hHdrV hBodyV, hHdr]
    simp [toNatBytes]
  rw [hBytes] at hParse
  unfold encodeAigerHdr at hParse
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append] at hParse
  unfold Arisca.parseAig at hParse
  simp only [Arisca.rd] at hParse
  have hMagic : (Bool.rec false (Bool.rec false (Bool.rec false ((UInt8.toNat 32).beq 32)
      ((UInt8.toNat 103).beq 103)) ((UInt8.toNat 105).beq 105))
      ((UInt8.toNat 97).beq 97) : Bool) = true := by decide
  rw [hMagic] at hParse
  simp only [show UInt8.toNat 32 = 32 from rfl, show UInt8.toNat 10 = 10 from rfl] at hParse
  rw [pnum_encodeDec_loc none _ 32 (by decide) M hM,
      pnum_encodeDec_loc none _ 32 (by decide) I hI,
      pnum_encodeDec_loc none _ 32 (by decide) 0 (by decide),
      pnum_encodeDec_loc none _ 32 (by decide) O hO,
      pnum_encodeDec_loc none _ 10 (by decide) A hA] at hParse
  cases hChk : (Bool.rec false (Nat.beq M (Nat.add I A)) (Nat.beq 0 0) : Bool) with
  | false => rw [hChk] at hParse; cases hParse
  | true =>
    rw [hChk] at hParse; dsimp only at hParse
    obtain ⟨outs, bs', hOutLen, hAnds⟩ := poutsGo_some_len O [] _ hParse
    obtain ⟨hGM, hGI, hGOuts⟩ := pandsGo_some_hdr A (Nat.mul 2 (Nat.add I 1)) [] bs' hAnds
    exact ⟨hGM, hGI, by rw [hGOuts]; simpa using hOutLen⟩

/-- **Zero-Body-Parse `ariscaProc` (`spec = 1`) → Exact Signed Multiplication (`<= std3`):**
Combines `ariscaProc` (`rc = 20#64`, `spec = 1`) with `O(1)` header splitting (`hdrSb ++ bodySb =
aigSb`) to extract a verified `g : Arisca.Aig` satisfying `g.I = w + w`, `g.outs.length = outW`,
and `evalAriscaMulVec g w outW a b = a.signExtend outW * b.signExtend outW` in `O(1)` kernel time!
-/
theorem exists_ariscaAig_signedMul_of_hdr_split {workLen w outW M A : Nat}
    {hdrSb bodySb aigSb artSb : SizedBytes} {outs : NativeOutputs}
    (hw : 0 < w) (hM : M < 2 ^ 32) (hI : w + w < 2 ^ 32) (hO : outW < 2 ^ 32) (hA : A < 2 ^ 32)
    (hHdrV : hdrSb.Valid) (hBodyV : bodySb.Valid)
    (hSplit : sbConcat hdrSb bodySb = aigSb)
    (hHdr : hdrSb.toList = encodeAigerHdr M (w + w) 0 outW A)
    (hArtLen : 12 ≤ artSb.len) (hSpec : sbWord32 artSb 2 = 1)
    (hPost : NativeProc.post (ariscaProc workLen) (sizedInputs #[aigSb, artSb])
      (NativeObs.mk 20#64 outs)) :
    ∃ g : Arisca.Aig,
      Arisca.parseAig (toNatBytes aigSb.toList) = some g ∧
      g.M = M ∧ g.I = w + w ∧ g.outs.length = outW ∧
      ariscaCircuitProp 1#32 g ∧
      ∀ a b : BitVec w, evalAriscaMulVec g w outW a b = a.signExtend outW * b.signExtend outW := by
  have hRaw : ariscaPost #[aigSb.toList, artSb.toList] (NativeObs.mk 20#64 outs) := by
    simpa [ariscaProc, sizedInputs] using hPost
  obtain ⟨g, hParse0, hProp0⟩ := hRaw.2 rfl (by simp)
  have hParse : Arisca.parseAig (toNatBytes aigSb.toList) = some g := by simpa using hParse0
  have hProp : ariscaCircuitProp (BitVec.ofNat 32 (wordAt artSb.toList 2)) g := by
    simpa using hProp0
  have hW : wordAt artSb.toList 2 = 1 := by
    rw [wordAt_eq_sbWord32 artSb (by omega), hSpec]; rfl
  rw [hW] at hProp
  obtain ⟨hGM, hGI, hGO⟩ :=
    parseAig_hdr_dims_of_split hHdrV hBodyV hSplit hHdr hM hI hO hA hParse
  exact ⟨g, hParse, hGM, hGI, hGO, hProp, evalAriscaMulVec_eq_signedMul hw hGI hGO hProp⟩

/-- **Zero-Body-Parse Transitive Equivalence of Two `ariscaProc` (`spec = 1`) Cones
(`ariscaSpec1_equiv_of_exists`, `<= std3`):**
Composes two `exists_ariscaAig_signedMul_of_hdr_split` witnesses (`gGold`, `gImpl`) into exact
bit-for-bit output equivalence across all `2^(2w)` inputs AND exact `BitVec` signed product! -/
theorem ariscaSpec1_equiv_of_exists {w outW MG MI : Nat}
    {goldSb implSb : SizedBytes}
    (hGold : ∃ g : Arisca.Aig,
      Arisca.parseAig (toNatBytes goldSb.toList) = some g ∧
      g.M = MG ∧ g.I = w + w ∧ g.outs.length = outW ∧
      ariscaCircuitProp 1#32 g ∧
      ∀ a b : BitVec w, evalAriscaMulVec g w outW a b = a.signExtend outW * b.signExtend outW)
    (hImpl : ∃ g : Arisca.Aig,
      Arisca.parseAig (toNatBytes implSb.toList) = some g ∧
      g.M = MI ∧ g.I = w + w ∧ g.outs.length = outW ∧
      ariscaCircuitProp 1#32 g ∧
      ∀ a b : BitVec w, evalAriscaMulVec g w outW a b = a.signExtend outW * b.signExtend outW) :
    ∃ gG gI : Arisca.Aig,
      Arisca.parseAig (toNatBytes goldSb.toList) = some gG ∧
      Arisca.parseAig (toNatBytes implSb.toList) = some gI ∧
      gG.I = w + w ∧ gI.I = w + w ∧ gG.outs.length = outW ∧ gI.outs.length = outW ∧
      (∀ (ρ : Nat → Bool) (j : Nat), j < outW →
        gI.litVal ρ (gI.outs.getD j 0) = gG.litVal ρ (gG.outs.getD j 0)) ∧
      (∀ a b : BitVec w,
        evalAriscaMulVec gI w outW a b = evalAriscaMulVec gG w outW a b ∧
        evalAriscaMulVec gI w outW a b = a.signExtend outW * b.signExtend outW) := by
  obtain ⟨gG, hPG, _, hIG, hOG, hPropG, hMulG⟩ := hGold
  obtain ⟨gI, hPI, _, hII, hOI, hPropI, hMulI⟩ := hImpl
  have hTr := ariscaSpec1_transitivity (hII.trans hIG.symm) (hOI.trans hOG.symm) hPropI hPropG
  exact ⟨gG, gI, hPG, hPI, hIG, hII, hOG, hOI,
    fun ρ j hj => hTr ρ j (hOI.symm ▸ hj),
    fun a b => ⟨(hMulI a b).trans (hMulG a b).symm, hMulI a b⟩⟩

/-- **Route B (`spec = 2` `SPEC_MITER`, `ariscaSpec2_bit_equiv`, `<= std3`):**
Unpacks `ariscaCircuitProp 2#32 g` into pointwise bit equality between the first half
`outs[0 .. w - 1]` and second half `outs[w .. 2*w - 1]` across all valuations `ρ`. -/
theorem ariscaSpec2_bit_equiv {g : Arisca.Aig} (hProp : ariscaCircuitProp 2#32 g) :
    g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
    ∀ (ρ : Nat → Bool) (j : Nat), j < g.outs.length / 2 →
      g.litVal ρ (g.outs.getD j 0) = g.litVal ρ (g.outs.getD (g.outs.length / 2 + j) 0) := by
  unfold ariscaCircuitProp at hProp
  simp only [↓reduceIte] at hProp
  refine ⟨hProp.1, hProp.2.1, hProp.2.2.1, fun ρ j hj => ?_⟩
  have hBv := congrArg (fun bv => bv.getLsbD j) (hProp.2.2.2 ρ)
  rw [getLsbD_ofNat_outSlice g ρ 0 (g.outs.length / 2) hj,
      getLsbD_ofNat_outSlice g ρ (g.outs.length / 2) (g.outs.length / 2) hj] at hBv
  simpa using hBv

/-- **Zero-Body-Parse `ariscaProc` (`spec = 2` `SPEC_MITER`) → Bit-Exact Half Equivalence
(`exists_ariscaAig_spec2_of_hdr_split`, `<= std3`):**
Combines `ariscaProc` (`rc = 20#64`, `spec = 2`) with `O(1)` header splitting (`hdrSb ++ bodySb =
aigSb`) to extract a verified `g : Arisca.Aig` whose first `w` outputs equal its second `w` outputs
bit-for-bit across all valuations `ρ` in `O(1)` kernel time! -/
theorem exists_ariscaAig_spec2_of_hdr_split {workLen nIn w M A : Nat}
    {hdrSb bodySb aigSb artSb : SizedBytes} {outs : NativeOutputs}
    (hM : M < 2 ^ 32) (hI : nIn < 2 ^ 32) (hO : w + w < 2 ^ 32) (hA : A < 2 ^ 32)
    (hHdrV : hdrSb.Valid) (hBodyV : bodySb.Valid)
    (hSplit : sbConcat hdrSb bodySb = aigSb)
    (hHdr : hdrSb.toList = encodeAigerHdr M nIn 0 (w + w) A)
    (hArtLen : 12 ≤ artSb.len) (hSpec : sbWord32 artSb 2 = 2)
    (hPost : NativeProc.post (ariscaProc workLen) (sizedInputs #[aigSb, artSb])
      (NativeObs.mk 20#64 outs)) :
    ∃ g : Arisca.Aig,
      Arisca.parseAig (toNatBytes aigSb.toList) = some g ∧
      g.M = M ∧ g.I = nIn ∧ g.outs.length = w + w ∧
      ariscaCircuitProp 2#32 g ∧
      ∀ (ρ : Nat → Bool) (j : Nat), j < w →
        g.litVal ρ (g.outs.getD j 0) = g.litVal ρ (g.outs.getD (w + j) 0) := by
  have hRaw : ariscaPost #[aigSb.toList, artSb.toList] (NativeObs.mk 20#64 outs) := by
    simpa [ariscaProc, sizedInputs] using hPost
  obtain ⟨g, hParse0, hProp0⟩ := hRaw.2 rfl (by simp)
  have hParse : Arisca.parseAig (toNatBytes aigSb.toList) = some g := by simpa using hParse0
  have hProp : ariscaCircuitProp (BitVec.ofNat 32 (wordAt artSb.toList 2)) g := by
    simpa using hProp0
  have hW : wordAt artSb.toList 2 = 2 := by
    rw [wordAt_eq_sbWord32 artSb (by omega), hSpec]; rfl
  rw [hW] at hProp
  obtain ⟨hGM, hGI, hGO⟩ :=
    parseAig_hdr_dims_of_split hHdrV hBodyV hSplit hHdr hM hI hO hA hParse
  have hBit := (ariscaSpec2_bit_equiv hProp).2.2.2
  have hHalf : g.outs.length / 2 = w := by rw [hGO]; omega
  refine ⟨g, hParse, hGM, hGI, hGO, hProp, fun ρ j hj => ?_⟩
  have h := hBit ρ j (by rw [hHalf]; exact hj)
  rwa [hHalf] at h

/-- **`spec = 2` `SPEC_MITER` → Combinational `AigerSeq` Lane Equivalence
(`ariscaSpec2_implies_aigerLaneEquiv`, `<= std3`):**
If `buildAriscaMiterAiger g0 g1 = some gM` and `ariscaCircuitProp 2#32 gM.toArisca`, then
`g0` and `g1` agree bit-for-bit on every input valuation `iv`. -/
theorem ariscaSpec2_implies_aigerLaneEquiv {g0 g1 gM : AigerSeq}
    (hWf0 : g0.Wf) (hWf1 : g1.Wf)
    (hMiter : buildAriscaMiterAiger g0 g1 = some gM)
    (hProp : ariscaCircuitProp 2#32 gM.toArisca) :
    ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv := by
  obtain ⟨hWfM, hLM, _, _, _, _, hO01, hOM, hCombM⟩ :=
    buildAriscaMiterAiger_spec hWf0 hWf1 hMiter
  have hBit := (ariscaSpec2_bit_equiv hProp).2.2.2
  have hHalf : gM.toArisca.outs.length / 2 = g0.O := by
    simp only [AigerSeq.toArisca, List.length_map, Array.length_toList, hWfM.outs_sz, hOM]
    omega
  intro iv
  apply List.ext_getElem
  · simp [AigerSeq.evalComb, hO01]
  · intro j hj0 hj1
    have hjO : j < g0.O := by simpa [AigerSeq.evalComb] using hj0
    have hEq := hBit iv j (by rw [hHalf]; exact hjO)
    rw [hHalf, toArisca_outBit_getD gM hWfM hLM iv j,
        toArisca_outBit_getD gM hWfM hLM iv (g0.O + j), hCombM iv] at hEq
    have hLen0 : (g0.evalComb iv).length = g0.O := by simp [AigerSeq.evalComb]
    have hLen1 : (g1.evalComb iv).length = g0.O := by simp [AigerSeq.evalComb, hO01]
    have hL : (g0.evalComb iv ++ g1.evalComb iv).getD j false = (g0.evalComb iv)[j]'hj0 := by
      have hjApp : j < (g0.evalComb iv ++ g1.evalComb iv).length := by simp [hLen0, hLen1]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjApp, Option.getD_some,
          List.getElem_append_left hj0]
    have hR : (g0.evalComb iv ++ g1.evalComb iv).getD (g0.O + j) false =
        (g1.evalComb iv)[j]'hj1 := by
      have hjApp : g0.O + j < (g0.evalComb iv ++ g1.evalComb iv).length := by
        simp [hLen0, hLen1]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjApp, Option.getD_some,
          List.getElem_append_right (by omega)]
      congr 1; omega
    rw [hL, hR] at hEq
    exact hEq

/-- **Direct Single-Post `ariscaProc` (`spec = 2`) Equivalence (`<= std3`):**
A single verified `ariscaProc` (`spec = 2`, `rc = 20#64`) postcondition on
`buildAriscaMiterAiger g0 g1 = some gM` directly proves `∀ iv, g0.evalComb iv = g1.evalComb iv`. -/
theorem aigerSeq_evalComb_eq_of_ariscaSpec2_post {workM : Nat} {g0 g1 gM : AigerSeq}
    {aigSbM artSbM : SizedBytes} {oM : NativeOutputs}
    (hWf0 : g0.Wf) (hWf1 : g1.Wf) (hOLe : g0.O ≤ 128)
    (hMiter : buildAriscaMiterAiger g0 g1 = some gM)
    (hAigM : aigSbM.toList = encodeAigerSeq gM)
    (hArtLenM : 12 ≤ artSbM.len) (hSpecM : sbWord32 artSbM 2 = 2)
    (hPostM : NativeProc.post (ariscaProc workM) (sizedInputs #[aigSbM, artSbM])
      (NativeObs.mk 20#64 oM)) :
    ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv := by
  obtain ⟨hWfM, hLM, _, _, _, _, _, hOM, _⟩ := buildAriscaMiterAiger_spec hWf0 hWf1 hMiter
  have hOLt : gM.O < 2 ^ 32 := by omega
  have hAr : ariscaCircuitProp 2#32 gM.toArisca :=
    ariscaProp_of_aigerSeq_runExecPost hWfM hLM hOLt hAigM hArtLenM hSpecM (by decide) hPostM
  exact ariscaSpec2_implies_aigerLaneEquiv hWf0 hWf1 hMiter hAr

/-! ## 3. Structural Lane Embedding (`AigLaneEmbedOk`, `checkAigLaneEmbedFast`) & Global Lifters -/

/-- Pure atom/constant literal evaluation independent of any AIG gate table (`(l >>> 1) ≤ A`). -/
@[expose] def evalAtomLit (ρ : Nat → Bool) (l : UInt32) : Bool :=
  let v := (l >>> 1).toNat
  (if v = 0 then false else ρ v) ^^ ((l &&& 1) != 0)

/-- Any AIG evaluates a constant or atom literal `(l >>> 1) ≤ g.A` identically to `evalAtomLit`. -/
theorem evalLit_eq_evalAtomLit (g : Bitblast.Ref.Aig) (ρ : Nat → Bool) {l : UInt32}
    (h : (l >>> 1).toNat ≤ g.A) :
    g.evalLit ρ l = evalAtomLit ρ l := by
  unfold Bitblast.Ref.Aig.evalLit evalAtomLit
  by_cases h0 : (l >>> 1).toNat = 0
  · simp [h0, Bitblast.Ref.Aig.evalNode_zero]
  · rw [Bitblast.Ref.Aig.evalNode_atom g ρ (by omega) h]
    simp only [h0, ↓reduceIte]

/-- Semantic lane-embedding contract: outputs `ambOuts[lo .. lo + lane.O)` of ambient AIG `amb`
evaluate bit-for-bit identically to combinational `lane : AigerSeq` under the ambient-PI literal
map `piMap` and shared output inversion mask `outInv`. -/
@[expose] def AigLaneEmbedOk (amb : Bitblast.Ref.Aig) (ambOuts : Array UInt32) (lo : Nat)
    (lane : AigerSeq) (piMap : Array UInt32) (outInv : Array Bool) : Prop :=
  lane.L = 0 ∧ lo + lane.O ≤ ambOuts.size ∧
  ∀ (ρ : Nat → Bool) (k : Nat), k < lane.O →
    amb.evalLit ρ (ambOuts.getD (lo + k) 0) =
      ((lane.evalComb (fun i => evalAtomLit ρ (piMap.getD i 0))).getD k false ^^
        outInv.getD k false)

/-! ### `O((|amb| + |lane|) log |amb|)` `RadixTree`-Backed Structural Embedding Checker -/

/-- Build a `RadixTree` indexing `amb.nodes` by `0 .. amb.nodes.size - 1` (`O(N log N)`). -/
@[expose] def buildAmbNodeTreeGo :
    Nat → List (UInt32 × UInt32) → RadixTree (UInt32 × UInt32) → RadixTree (UInt32 × UInt32)
  | _, [], t => t
  | i, g :: gs, t => buildAmbNodeTreeGo (i + 1) gs (t.insert i g)

/-- Build a `RadixTree` indexing `piMap[0 .. n - 1]` at keys `1 .. n` (`O(I log I)`). -/
@[expose] def buildPiLitTreeGo :
    Nat → List UInt32 → RadixTree UInt32 → RadixTree UInt32
  | _, [], t => t
  | k, l :: ls, t => buildPiLitTreeGo (k + 1) ls (t.insert k l)

/-- Lookup a local literal `l` in `litTree` (`0 ↦ l`, `v ≥ 1 ↦ litTree[v] ^^^ (l &&& 1)`). -/
@[expose] def mapLocalLitTree (litTree : RadixTree UInt32) (l : UInt32) : UInt32 :=
  let v := (l >>> 1).toNat
  if v == 0 then l
  else (litTree.get? v).getD 0 ^^^ (l &&& 1)

/-- `RadixTree`-backed `gateMatch` (also supporting `ma == (mb ^^^ 1) && tl == 0`). -/
@[expose] def gateMatchTree (ambTree : RadixTree (UInt32 × UInt32)) (nPi nNodes : Nat)
    (ma mb tl : UInt32) : Bool :=
  if ((ma == 0 || mb == 0 || ma == (mb ^^^ 1)) && tl == 0) ||
     (ma == 1 && tl == mb) ||
     (mb == 1 && tl == ma) ||
     (ma == mb && tl == ma) then true
  else if (tl &&& 1) == 0 then
    let tv := (tl >>> 1).toNat
    if Nat.blt nPi tv && Nat.blt (tv - nPi - 1) nNodes then
      match ambTree.get? (tv - nPi - 1) with
      | some p => (ma == p.1 && mb == p.2) || (ma == p.2 && mb == p.1)
      | none => false
    else false
  else false

/-- Single-pass linear gate-embedding verifier walking `laneAnds` and `gateMap` in lockstep,
inserting each verified gate literal into `litTree` at key `nLocalPi + 1 + j`. -/
@[expose] def checkLaneGatesTreeGo (ambTree : RadixTree (UInt32 × UInt32))
    (ambPi ambNodes nLocalPi : Nat) :
    Nat → List (UInt32 × UInt32) → List UInt32 → RadixTree UInt32 → Option (RadixTree UInt32)
  | _, [], [], litTree => some litTree
  | j, (la, lb) :: gs, tl :: ms, litTree =>
    let key := nLocalPi + 1 + j
    if Nat.blt ((la >>> 1).toNat) key &&
       Nat.blt ((lb >>> 1).toNat) key &&
       Nat.blt key u32Bound &&
       gateMatchTree ambTree ambPi ambNodes
         (mapLocalLitTree litTree la) (mapLocalLitTree litTree lb) tl then
      checkLaneGatesTreeGo ambTree ambPi ambNodes nLocalPi (j + 1) gs ms (litTree.insert key tl)
    else none
  | _, _, _, _ => none

/-- Single-pass output-matching verifier walking `laneOuts`, `outInv`, and `ambOutsSlice` in
lockstep (`O(O log N)`). -/
@[expose] def checkLaneOutsTreeGo (litTree : RadixTree UInt32) (maxVar : Nat) :
    List UInt32 → List Bool → List UInt32 → Bool
  | [], [], _ => true
  | ol :: ols, inv :: invs, aol :: aols =>
    Nat.blt ((ol >>> 1).toNat) maxVar &&
    ((mapLocalLitTree litTree ol ^^^ (if inv then 1 else 0)) == aol) &&
    checkLaneOutsTreeGo litTree maxVar ols invs aols
  | _, _, _ => false

/-- Kernel-fast `O((|amb| + |lane|) log |amb|)` structural lane-embedding checker (zero `Array`
indexing during kernel reduction, `<= std3`). -/
@[expose] def checkAigLaneEmbedFast (amb : Bitblast.Ref.Aig) (ambOuts : Array UInt32) (lo : Nat)
    (lane : AigerSeq) (piMap : Array UInt32) (outInv : Array Bool) (gateMap : Array UInt32) :
    Bool :=
  let ambNodesList := amb.nodes.toList
  let ambN := ambNodesList.length
  let laneAndsList := lane.ands.toList
  let laneOutsList := lane.outs.toList
  let piList := piMap.toList
  let invList := outInv.toList
  let ambOutsList := ambOuts.toList
  (lane.L == 0) &&
  (laneOutsList.length == lane.O) &&
  (laneAndsList.length == lane.A) &&
  (piList.length == lane.I) &&
  (invList.length == lane.O) &&
  decide (lo + lane.O ≤ ambOutsList.length) &&
  Nat.blt ambN u32Bound &&
  Nat.blt (lane.I + 1) u32Bound &&
  piList.all (fun l => decide ((l >>> 1).toNat ≤ amb.A)) &&
  let ambTree := buildAmbNodeTreeGo 0 ambNodesList .empty
  let piTree := buildPiLitTreeGo 1 piList .empty
  match checkLaneGatesTreeGo ambTree amb.A ambN lane.I 0 laneAndsList gateMap.toList piTree with
  | none => false
  | some fullTree =>
    checkLaneOutsTreeGo fullTree (lane.I + 1 + lane.A) laneOutsList invList (ambOutsList.drop lo)

private theorem buildAmbNodeTreeGo_get? :
    ∀ (gs : List (UInt32 × UInt32)) (base : Nat) (t : RadixTree (UInt32 × UInt32)),
      base + gs.length < u32Bound →
      (∀ k, k < base → t.get? k = t.get? k) →
      ∀ j (hj : j < gs.length),
        (buildAmbNodeTreeGo base gs t).get? (base + j) = some (gs[j]'hj)
  | [], _, _, _, _, _, hj => by simp at hj
  | g :: gs, base, t, hBd, _, j, hj => by
    unfold buildAmbNodeTreeGo
    cases j with
    | zero =>
      have hBaseLt : base < u32Bound := by simp at hBd; omega
      have hTail : ∀ (xs : List (UInt32 × UInt32)) (b : Nat) (tr : RadixTree (UInt32 × UInt32))
          (k : Nat), k < b → b + xs.length < u32Bound →
          (buildAmbNodeTreeGo b xs tr).get? k = tr.get? k := by
        intro xs; induction xs with
        | nil => intro _ _ _ _ _; rfl
        | cons x xt ih =>
          intro b tr k hk hbx
          unfold buildAmbNodeTreeGo
          rw [ih (b + 1) (tr.insert b x) k (by omega) (by simp at hbx; omega),
              radixTree_get?_insert_ne tr x (by simp at hbx; omega) (by omega) (by omega)]
      simp only [Nat.add_zero]
      rw [hTail gs (base + 1) (t.insert base g) base (by omega) (by simp at hBd; omega),
          radixTree_get?_insert_same t g hBaseLt]
      rfl
    | succ j' =>
      have hj' : j' < gs.length := by simp at hj; omega
      have ih := buildAmbNodeTreeGo_get? gs (base + 1) (t.insert base g)
        (by simp at hBd; omega) (fun _ _ => rfl) j' hj'
      rw [show base + (j' + 1) = base + 1 + j' by omega, ih]
      rfl

private theorem buildPiLitTreeGo_get? :
    ∀ (ls : List UInt32) (base : Nat) (t : RadixTree UInt32),
      base + ls.length < u32Bound →
      ∀ j (hj : j < ls.length),
        (buildPiLitTreeGo base ls t).get? (base + j) = some (ls[j]'hj)
  | [], _, _, _, _, hj => by simp at hj
  | l :: ls, base, t, hBd, j, hj => by
    unfold buildPiLitTreeGo
    cases j with
    | zero =>
      have hBaseLt : base < u32Bound := by simp at hBd; omega
      have hTail : ∀ (xs : List UInt32) (b : Nat) (tr : RadixTree UInt32) (k : Nat),
          k < b → b + xs.length < u32Bound →
          (buildPiLitTreeGo b xs tr).get? k = tr.get? k := by
        intro xs; induction xs with
        | nil => intro _ _ _ _ _; rfl
        | cons x xt ih =>
          intro b tr k hk hbx
          unfold buildPiLitTreeGo
          rw [ih (b + 1) (tr.insert b x) k (by omega) (by simp at hbx; omega),
              radixTree_get?_insert_ne tr x (by simp at hbx; omega) (by omega) (by omega)]
      simp only [Nat.add_zero]
      rw [hTail ls (base + 1) (t.insert base l) base (by omega) (by simp at hBd; omega),
          radixTree_get?_insert_same t l hBaseLt]
      rfl
    | succ j' =>
      have hj' : j' < ls.length := by simp at hj; omega
      have ih := buildPiLitTreeGo_get? ls (base + 1) (t.insert base l)
        (by simp at hBd; omega) j' hj'
      rw [show base + (j' + 1) = base + 1 + j' by omega, ih]
      rfl

private theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using h); omega

private theorem gateMatchTree_sound {amb : Bitblast.Ref.Aig} (hWf : amb.Wf)
    {ambTree : RadixTree (UInt32 × UInt32)}
    (hTree : ∀ idx (hi : idx < amb.nodes.size), ambTree.get? idx = some amb.nodes[idx])
    (ρ : Nat → Bool) {ma mb tl : UInt32}
    (h : gateMatchTree ambTree amb.A amb.nodes.size ma mb tl = true) :
    amb.evalLit ρ tl = (amb.evalLit ρ ma && amb.evalLit ρ mb) := by
  unfold gateMatchTree at h
  split at h
  · rename_i hShort
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hShort
    rcases hShort with (((⟨(rfl | rfl) | rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
    · simp [Bitblast.Ref.Aig.evalLit_zero]
    · simp [Bitblast.Ref.Aig.evalLit_zero]
    · rw [Bitblast.Ref.Aig.evalLit_zero, Bitblast.Ref.Aig.evalLit_xor_one]
      cases amb.evalLit ρ mb <;> rfl
    · rw [Bitblast.Ref.Aig.evalLit_one, Bool.true_and]
    · rw [Bitblast.Ref.Aig.evalLit_one, Bool.and_true]
    · cases amb.evalLit ρ tl <;> rfl
  · split at h
    · rename_i hEven
      have hEven' : (tl &&& 1) = 0 := beq_iff_eq.mp hEven
      dsimp only at h
      split at h
      · rename_i hBnd
        simp only [Bool.and_eq_true] at hBnd
        have hGt : amb.A < (tl >>> 1).toNat := blt_lt hBnd.1
        have hLt : (tl >>> 1).toNat - amb.A - 1 < amb.nodes.size := blt_lt hBnd.2
        rw [hTree ((tl >>> 1).toNat - amb.A - 1) hLt] at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        have hIdx : (tl >>> 1).toNat = amb.A + 1 + ((tl >>> 1).toNat - amb.A - 1) := by omega
        have hEv : amb.evalLit ρ tl = amb.evalNode ρ (tl >>> 1).toNat := by
          unfold Bitblast.Ref.Aig.evalLit; rw [hEven']; simp
        rw [hEv, hIdx, Bitblast.Ref.Aig.evalNode_gate hWf ρ hLt]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Bool.and_comm]
      · cases h
    · cases h

private theorem mapLocalLitTree_sound {amb : Bitblast.Ref.Aig} {lane : AigerSeq}
    {piMap : Array UInt32} {litTree : RadixTree UInt32}
    (ρ : Nat → Bool) (bound : Nat)
    (hTreeOk : ∀ v, 1 ≤ v → v < bound →
      ∃ tl, litTree.get? v = some tl ∧
        amb.evalLit ρ tl =
          lane.toAig.evalNode
            (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
              (Bits.zero 0)) v)
    (l : UInt32) (hl : (l >>> 1).toNat < bound) :
    amb.evalLit ρ (mapLocalLitTree litTree l) =
      lane.toAig.evalLit
        (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
          (Bits.zero 0)) l := by
  unfold mapLocalLitTree
  by_cases hv0 : (l >>> 1).toNat = 0
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    unfold Bitblast.Ref.Aig.evalLit
    rw [hv0, Bitblast.Ref.Aig.evalNode_zero, Bitblast.Ref.Aig.evalNode_zero]
  · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨tl, hGet, hEv⟩ := hTreeOk (l >>> 1).toNat (by omega) hl
    rw [hGet, Option.getD_some, evalLit_xor_and1, hEv]
    rfl

private theorem checkLaneGatesTreeGo_sound {amb : Bitblast.Ref.Aig} (hAmbWf : amb.Wf)
    {ambTree : RadixTree (UInt32 × UInt32)}
    (hAmbTree : ∀ idx (hi : idx < amb.nodes.size), ambTree.get? idx = some amb.nodes[idx])
    {lane : AigerSeq} (hL0 : lane.L = 0) {piMap : Array UInt32}
    (ρ : Nat → Bool) :
    ∀ (gs : List (UInt32 × UInt32)) (ms : List UInt32) (j : Nat)
      (litTree fullTree : RadixTree UInt32),
      gs = lane.ands.toList.drop j →
      j + gs.length = lane.ands.size →
      (∀ v, 1 ≤ v → v < lane.I + 1 + j →
        ∃ tl, litTree.get? v = some tl ∧
          amb.evalLit ρ tl =
            lane.toAig.evalNode
              (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
                (Bits.zero 0)) v) →
      (∀ i (_hi : i < j) (hiA : i < lane.ands.size),
        ((lane.ands[i]'hiA).1 >>> 1).toNat < lane.I + 1 + i ∧
        ((lane.ands[i]'hiA).2 >>> 1).toNat < lane.I + 1 + i) →
      checkLaneGatesTreeGo ambTree amb.A amb.nodes.size lane.I j gs ms litTree = some fullTree →
      (∀ v, 1 ≤ v → v < lane.I + 1 + lane.ands.size →
        ∃ tl, fullTree.get? v = some tl ∧
          amb.evalLit ρ tl =
            lane.toAig.evalNode
              (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
                (Bits.zero 0)) v)
  | [], [], j, litTree, fullTree, _, hLen, hInv, _, hChk => by
    simp only [checkLaneGatesTreeGo, Option.some.injEq] at hChk
    subst hChk
    have hEq : j = lane.ands.size := by simp at hLen; omega
    rwa [← hEq]
  | [], _ :: _, _, _, _, _, _, _, _, hChk => by simp [checkLaneGatesTreeGo] at hChk
  | _ :: _, [], _, _, _, _, _, _, _, hChk => by simp [checkLaneGatesTreeGo] at hChk
  | (la, lb) :: gs, tl :: ms, j, litTree, fullTree, hDrop, hLen, hInv, hPrevWf, hChk => by
    unfold checkLaneGatesTreeGo at hChk
    dsimp only at hChk
    split at hChk
    · rename_i hCond
      simp only [Bool.and_eq_true] at hCond
      obtain ⟨⟨⟨hLa, hLb⟩, hKeyBd⟩, hGm⟩ := hCond
      have hLaLt : (la >>> 1).toNat < lane.I + 1 + j := blt_lt hLa
      have hLbLt : (lb >>> 1).toNat < lane.I + 1 + j := blt_lt hLb
      have hKeyLt : lane.I + 1 + j < u32Bound := blt_lt hKeyBd
      have hjLt : j < lane.ands.size := by simp at hLen; omega
      have hAndAt : lane.ands[j]'hjLt = (la, lb) := by
        have hDropJ : lane.ands.toList.drop j =
            lane.ands[j]'hjLt :: lane.ands.toList.drop (j + 1) :=
          List.drop_eq_getElem_cons (by simpa using hjLt)
        rw [hDropJ] at hDrop
        exact (List.cons.inj hDrop).1.symm
      have hDropNext : gs = lane.ands.toList.drop (j + 1) := by
        have hDropJ : lane.ands.toList.drop j =
            lane.ands[j]'hjLt :: lane.ands.toList.drop (j + 1) :=
          List.drop_eq_getElem_cons (by simpa using hjLt)
        rw [hDropJ] at hDrop
        exact (List.cons.inj hDrop).2
      have hPrevWf' : ∀ i (_hi : i < j + 1) (hiA : i < lane.ands.size),
          ((lane.ands[i]'hiA).1 >>> 1).toNat < lane.I + 1 + i ∧
          ((lane.ands[i]'hiA).2 >>> 1).toNat < lane.I + 1 + i := by
        intro i hi hiA
        by_cases hij : i < j
        · exact hPrevWf i hij hiA
        · have heq : i = j := by omega
          subst heq; rw [hAndAt]; exact ⟨hLaLt, hLbLt⟩
      -- Evaluate `lane.toAig` at node `lane.I + 1 + j` using `take (j + 1)` which is `Wf`!
      let ρL := AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
        (Bits.zero 0)
      let gSub : Bitblast.Ref.Aig := { A := lane.I, nodes := lane.ands.take (j + 1) }
      have hSubExt : gSub ≤ lane.toAig := by
        refine ⟨by simp [gSub, AigerSeq.toAig, hL0], by simp [gSub, AigerSeq.toAig]; omega,
          fun i hi => ?_⟩
        have hi' : i < lane.ands.size := by simp [gSub] at hi; omega
        rw [Array.getElem?_eq_getElem (by simpa [AigerSeq.toAig] using hi')]
        simp [gSub, AigerSeq.toAig]
      have hSubWf : gSub.Wf := by
        intro i hi
        have hi' : i < j + 1 := by simp [gSub] at hi; omega
        have hiA : i < lane.ands.size := by omega
        have hGet : gSub.nodes[i]'hi = lane.ands[i]'hiA := by simp [gSub]
        rw [hGet]; exact hPrevWf' i hi' hiA
      have hNodeEq : lane.toAig.evalNode ρL (lane.I + 1 + j) =
          (lane.toAig.evalLit ρL la && lane.toAig.evalLit ρL lb) := by
        have hSubSz : gSub.nodes.size = j + 1 := by simp [gSub]; omega
        have hExtNode : lane.toAig.evalNode ρL (lane.I + 1 + j) =
            gSub.evalNode ρL (lane.I + 1 + j) :=
          Bitblast.Ref.Aig.evalNode_extend hSubExt (by simp only [gSub, hSubSz]; omega)
        have hGate := Bitblast.Ref.Aig.evalNode_gate hSubWf ρL (i := j) (by omega)
        have hGAt : gSub.nodes[j]'(by omega) = (la, lb) := by simp [gSub, hAndAt]
        rw [hGAt] at hGate
        have hExtLa : lane.toAig.evalLit ρL la = gSub.evalLit ρL la :=
          Bitblast.Ref.Aig.evalLit_extend_node hSubExt (by simp only [gSub, hSubSz]; omega)
        have hExtLb : lane.toAig.evalLit ρL lb = gSub.evalLit ρL lb :=
          Bitblast.Ref.Aig.evalLit_extend_node hSubExt (by simp only [gSub, hSubSz]; omega)
        rw [hExtNode, hGate, hExtLa, hExtLb]
      have hTlEv : amb.evalLit ρ tl = lane.toAig.evalNode ρL (lane.I + 1 + j) := by
        rw [gateMatchTree_sound hAmbWf hAmbTree ρ hGm,
            mapLocalLitTree_sound ρ (lane.I + 1 + j) hInv la hLaLt,
            mapLocalLitTree_sound ρ (lane.I + 1 + j) hInv lb hLbLt,
            hNodeEq]
      have hInvNext : ∀ v, 1 ≤ v → v < lane.I + 1 + (j + 1) →
          ∃ tl', (litTree.insert (lane.I + 1 + j) tl).get? v = some tl' ∧
            amb.evalLit ρ tl' = lane.toAig.evalNode ρL v := by
        intro v hv1 hvLt
        by_cases hEqV : v = lane.I + 1 + j
        · subst hEqV
          exact ⟨tl, radixTree_get?_insert_same litTree tl hKeyLt, hTlEv⟩
        · have hvPrev : v < lane.I + 1 + j := by omega
          obtain ⟨tl', hGet', hEv'⟩ := hInv v hv1 hvPrev
          refine ⟨tl', ?_, hEv'⟩
          rw [radixTree_get?_insert_ne litTree tl hKeyLt (by omega) (by omega)]
          exact hGet'
      exact checkLaneGatesTreeGo_sound hAmbWf hAmbTree hL0 ρ gs ms (j + 1)
        (litTree.insert (lane.I + 1 + j) tl) fullTree hDropNext (by simp at hLen; omega)
        hInvNext hPrevWf' hChk
    · cases hChk

private theorem checkLaneOutsTreeGo_sound {amb : Bitblast.Ref.Aig} {lane : AigerSeq}
    {piMap : Array UInt32} {litTree : RadixTree UInt32}
    (ρ : Nat → Bool)
    (hFull : ∀ v, 1 ≤ v → v < lane.I + 1 + lane.ands.size →
      ∃ tl, litTree.get? v = some tl ∧
        amb.evalLit ρ tl =
          lane.toAig.evalNode
            (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
              (Bits.zero 0)) v) :
    ∀ (ols : List UInt32) (invs : List Bool) (aols : List UInt32),
      checkLaneOutsTreeGo litTree (lane.I + 1 + lane.ands.size) ols invs aols = true →
      ∀ k (hkO : k < ols.length) (hkI : k < invs.length) (hkA : k < aols.length),
        amb.evalLit ρ (aols[k]'hkA) =
          (lane.toAig.evalLit
            (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
              (Bits.zero 0))
            (ols[k]'hkO) ^^ (invs[k]'hkI))
  | [], [], _, _, k, hkO, _, _ => by simp at hkO
  | ol :: ols, inv :: invs, aol :: aols, hChk, k, hkO, hkI, hkA => by
    unfold checkLaneOutsTreeGo at hChk
    simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨hOlBnd, hMapEq⟩, hRest⟩ := hChk
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [← hMapEq]
      have hEv := mapLocalLitTree_sound ρ (lane.I + 1 + lane.ands.size) hFull ol
        (blt_lt hOlBnd)
      cases inv with
      | false =>
        have hx : mapLocalLitTree litTree ol ^^^ (0 : UInt32) = mapLocalLitTree litTree ol := by
          apply UInt32.eq_of_toBitVec_eq; exact BitVec.xor_zero
        simp only [Bool.false_eq_true, ↓reduceIte, hx, Bool.xor_false]
        exact hEv
      | true =>
        simp only [↓reduceIte, Bitblast.Ref.Aig.evalLit_xor_one, hEv, Bool.xor_true]
    | succ k' =>
      exact checkLaneOutsTreeGo_sound ρ hFull ols invs aols hRest k'
        (by simp at hkO; omega) (by simp at hkI; omega) (by simp at hkA; omega)
  | _ :: _, [], _, hChk, _, _, _, _ => by simp [checkLaneOutsTreeGo] at hChk
  | [], _ :: _, _, hChk, _, _, _, _ => by simp [checkLaneOutsTreeGo] at hChk
  | _ :: _, _ :: _, [], hChk, _, _, _, _ => by simp [checkLaneOutsTreeGo] at hChk

/-- **Soundness of `checkAigLaneEmbedFast` (`<= std3`):**
Proves `AigLaneEmbedOk amb ambOuts lo lane piMap outInv` directly from
`checkAigLaneEmbedFast amb ambOuts lo lane piMap outInv gateMap = true`. -/
theorem checkAigLaneEmbedFast_sound {amb : Bitblast.Ref.Aig} (hAmbWf : amb.Wf)
    {ambOuts : Array UInt32} {lo : Nat} {lane : AigerSeq}
    {piMap : Array UInt32} {outInv : Array Bool} {gateMap : Array UInt32}
    (hChk : checkAigLaneEmbedFast amb ambOuts lo lane piMap outInv gateMap = true) :
    AigLaneEmbedOk amb ambOuts lo lane piMap outInv := by
  unfold checkAigLaneEmbedFast at hChk
  dsimp only at hChk
  cases hG : checkLaneGatesTreeGo (buildAmbNodeTreeGo 0 amb.nodes.toList .empty)
      amb.A amb.nodes.toList.length lane.I 0 lane.ands.toList gateMap.toList
      (buildPiLitTreeGo 1 piMap.toList .empty) with
  | none =>
    rw [hG] at hChk
    simp at hChk
  | some fullTree =>
    rw [hG] at hChk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hChk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hL0, hOutSz⟩, hAndSz⟩, hPiSz⟩, hInvSz⟩, hLoBd⟩,
      hAmbN⟩, hPiBd⟩, hPiAll⟩, hOutChk⟩ := hChk
    have hAmbTree : ∀ idx (hi : idx < amb.nodes.size),
        (buildAmbNodeTreeGo 0 amb.nodes.toList .empty).get? idx = some amb.nodes[idx] := by
      intro idx hi
      have h := buildAmbNodeTreeGo_get? amb.nodes.toList 0 .empty
        (by simpa using blt_lt hAmbN) (fun _ _ => rfl) idx (by simpa using hi)
      simpa using h
    refine ⟨hL0, by simpa using hLoBd, fun ρ k hk => ?_⟩
    have hPiInit : ∀ v, 1 ≤ v → v < lane.I + 1 + 0 →
        ∃ tl, (buildPiLitTreeGo 1 piMap.toList .empty).get? v = some tl ∧
          amb.evalLit ρ tl =
            lane.toAig.evalNode
              (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
                (Bits.zero 0)) v := by
      intro v hv1 hvLt
      have hIdxLt : v - 1 < piMap.toList.length := by omega
      have hGet := buildPiLitTreeGo_get? piMap.toList 1 .empty
        (by rw [hPiSz]; have := blt_lt hPiBd; omega) (v - 1) hIdxLt
      rw [show 1 + (v - 1) = v by omega] at hGet
      refine ⟨piMap.toList[v - 1]'hIdxLt, hGet, ?_⟩
      have hAtomBd : ((piMap.toList[v - 1]'hIdxLt) >>> 1).toNat ≤ amb.A :=
        hPiAll _ (List.getElem_mem hIdxLt)
      rw [evalLit_eq_evalAtomLit amb ρ hAtomBd,
          Bitblast.Ref.Aig.evalNode_atom lane.toAig _ hv1 (by simp [AigerSeq.toAig, hL0]; omega)]
      simp only [AigerSeq.aigEnv, hv1, show v ≤ lane.I by omega, and_self, ↓reduceDIte]
      have hGetD : piMap.getD (v - 1) 0 = piMap.toList[v - 1]'hIdxLt := by
        have hSz : v - 1 < piMap.size := by simpa using hIdxLt
        simp [Array.getD, hSz]
      rw [hGetD]
    have hFull := checkLaneGatesTreeGo_sound hAmbWf hAmbTree hL0 ρ
      lane.ands.toList gateMap.toList 0 _ fullTree (by simp) (by simp)
      hPiInit (fun _ hi _ => by omega) (by simpa using hG)
    have hOutSzA : lane.outs.toList.length = lane.O := hOutSz
    have hInvSzA : outInv.toList.length = lane.O := hInvSz
    have hAndSz' : lane.ands.size = lane.A := by simpa using hAndSz
    have hAmbLen : lo + k < ambOuts.size := by
      have : lo + lane.O ≤ ambOuts.size := by simpa using hLoBd
      omega
    have hkDrop : k < (ambOuts.toList.drop lo).length := by simp; omega
    have hOutChk' : checkLaneOutsTreeGo fullTree (lane.I + 1 + lane.ands.size)
        lane.outs.toList outInv.toList (ambOuts.toList.drop lo) = true := by
      rw [hAndSz']; exact hOutChk
    have hOutEq := checkLaneOutsTreeGo_sound ρ hFull lane.outs.toList outInv.toList
      (ambOuts.toList.drop lo) hOutChk' k
      (by omega) (by omega) hkDrop
    have hAmbGet : ambOuts.getD (lo + k) 0 = (ambOuts.toList.drop lo)[k]'hkDrop := by
      simp [Array.getD, hAmbLen, List.getElem_drop]
    have hInvGet : outInv.getD k false = outInv.toList[k]'(by omega) := by
      have hkInv : k < outInv.size := by simpa using (show k < outInv.toList.length by omega)
      simp [Array.getD, hkInv]
    have hCombLen : k < (lane.evalComb (fun i => evalAtomLit ρ (piMap.getD i 0))).length := by
      simp [AigerSeq.evalComb, hk]
    have hCombGet : (lane.evalComb (fun i => evalAtomLit ρ (piMap.getD i 0))).getD k false =
        lane.toAig.evalLit
          (AigerSeq.aigEnv (fun i : Fin lane.I => evalAtomLit ρ (piMap.getD i.val 0))
            (Bits.zero 0))
          (lane.outs.toList[k]'(by omega)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCombLen, Option.getD_some]
      simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit]
      have hkOut : k < lane.outs.size := by simpa using (show k < lane.outs.toList.length by omega)
      have hOutD : lane.outs.getD k 0 = lane.outs.toList[k]'(by omega) := by
        simp [Array.getD, hkOut]
      rw [hOutD, hL0]
    rw [hAmbGet, hInvGet, hCombGet]
    exact hOutEq

/-! ### Constructive Global-PI Single- & Multi-Lane Lifters (`liftLaneAigToGlobalPi`) -/

/-- Remap a local literal of `lane : AigerSeq` (`I` local PIs, gates starting at `I + 1`) into a
global AIG (`nPi` global PIs, lane gates starting at `nPi + 1 + gateOff`). -/
@[expose] def liftLocalLit (nPi gateOff nLocalPi : Nat) (piMap : Array UInt32) (l : UInt32) :
    UInt32 :=
  let v := (l >>> 1).toNat
  if v == 0 then l
  else if v ≤ nLocalPi then (piMap.getD (v - 1) 0) ^^^ (l &&& 1)
  else UInt32.ofNat (2 * (nPi + 1 + gateOff + (v - nLocalPi - 1))) ^^^ (l &&& 1)

/-- Constructively lift a single combinational `lane : AigerSeq` (`L = 0`) into a global `nPi`-PI
`Bitblast.Ref.Aig` + output literal array (`<= std3`, zero `gateMap` needed). -/
@[expose] def liftLaneAigToGlobalPi (nPi : Nat) (piMap : Array UInt32) (outInv : Array Bool)
    (lane : AigerSeq) : Bitblast.Ref.Aig × Array UInt32 :=
  let lift := liftLocalLit nPi 0 lane.I piMap
  let nodes := lane.ands.map fun (a, b) => (lift a, lift b)
  let outs := Array.ofFn (n := lane.O) fun k =>
    lift (lane.outs.getD k.val 0) ^^^ (if outInv.getD k.val false then 1 else 0)
  ({ A := nPi, nodes := nodes }, outs)

/-- Constructively lift a list of `(piMap, outInv, lane)` combinational cones into one shared
global `nPi`-PI `Bitblast.Ref.Aig` + concatenated output literal array (`<= std3`). -/
@[expose] def liftMultiLanesToGlobalPi (nPi : Nat)
    (specs : List (Array UInt32 × Array Bool × AigerSeq)) :
    Bitblast.Ref.Aig × Array UInt32 :=
  let (nodes, outs) := specs.foldl (fun (accNodes, accOuts) (piMap, outInv, lane) =>
    let off := accNodes.size
    let lift := liftLocalLit nPi off lane.I piMap
    let lNodes := lane.ands.map fun (a, b) => (lift a, lift b)
    let lOuts := Array.ofFn (n := lane.O) fun k =>
      lift (lane.outs.getD k.val 0) ^^^ (if outInv.getD k.val false then 1 else 0)
    (accNodes ++ lNodes, accOuts ++ lOuts)) (#[], #[])
  ({ A := nPi, nodes := nodes }, outs)

/-! ## 4. Unified `ariscaProc` Lane Certificate & Multi-Cut Master Composition (`<= std3`) -/

/-- Certified equivalence of one combinational (`L = 0`) lane pair `(gGold, gImpl)` discharged
directly by LeanQbe's verified `ariscaProc`:
- `AigLaneCert.spec01`: `spec = 0` (unsigned) or `spec = 1` (signed) transitivity (`Gold` checked
  once, each `Impl` checked once; zero ART splicing, zero miter pairing!).
- `AigLaneCert.spec2`: `spec = 2` (`SPEC_MITER`) on `buildAriscaMiterAiger gGold gImpl` (`w ≤ 128`,
  supports spliced ART v1.5 certificates and arbitrary non-square / GF(`2^k`) / algebraic cones). -/
public inductive AigLaneCert (gGold gImpl : AigerSeq) : Prop where
  | spec01
      (spec workG workI : Nat)
      (hSpec : spec = 0 ∨ spec = 1)
      (hWfG : gGold.Wf) (hWfI : gImpl.Wf)
      (hLG : gGold.L = 0) (hLI : gImpl.L = 0)
      (hI : gGold.I = gImpl.I) (hO : gGold.O = gImpl.O) (hOLt : gGold.O < 2 ^ 32)
      (aigSbG artSbG aigSbI artSbI : SizedBytes) (oG oI : NativeOutputs)
      (hAigG : aigSbG.toList = encodeAigerSeq gGold)
      (hAigI : aigSbI.toList = encodeAigerSeq gImpl)
      (hArtLenG : 12 ≤ artSbG.len) (hArtLenI : 12 ≤ artSbI.len)
      (hSpecG : sbWord32 artSbG 2 = UInt32.ofNat spec)
      (hSpecI : sbWord32 artSbI 2 = UInt32.ofNat spec)
      (hPostG : NativeProc.post (ariscaProc workG) (sizedInputs #[aigSbG, artSbG])
        (NativeObs.mk 20#64 oG))
      (hPostI : NativeProc.post (ariscaProc workI) (sizedInputs #[aigSbI, artSbI])
        (NativeObs.mk 20#64 oI))
  | spec2
      (workM : Nat)
      (gMiter : AigerSeq)
      (hWfG : gGold.Wf) (hWfI : gImpl.Wf)
      (hOLe : gGold.O ≤ 128)
      (hMiter : buildAriscaMiterAiger gGold gImpl = some gMiter)
      (aigSbM artSbM : SizedBytes) (oM : NativeOutputs)
      (hAigM : aigSbM.toList = encodeAigerSeq gMiter)
      (hArtLenM : 12 ≤ artSbM.len)
      (hSpecM : sbWord32 artSbM 2 = 2)
      (hPostM : NativeProc.post (ariscaProc workM) (sizedInputs #[aigSbM, artSbM])
        (NativeObs.mk 20#64 oM))

/-- Extract bit-for-bit combinational equivalence from any `AigLaneCert` (`<= std3`). -/
theorem AigLaneCert.evalComb_eq {gGold gImpl : AigerSeq} (c : AigLaneCert gGold gImpl) :
    ∀ iv : Nat → Bool, gGold.evalComb iv = gImpl.evalComb iv := by
  cases c with
  | spec01 spec workG workI hSpec hWfG hWfI hLG hLI hI hO hOLt aigSbG artSbG aigSbI artSbI oG oI
      hAigG hAigI hArtLenG hArtLenI hSpecG hSpecI hPostG hPostI =>
    have hSpecLt : spec < 2 ^ 32 := by rcases hSpec with rfl | rfl <;> decide
    have hSpecBv : BitVec.ofNat 32 spec = 0#32 ∨ BitVec.ofNat 32 spec = 1#32 := by
      rcases hSpec with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact aigerSeq_evalComb_eq_of_ariscaSpec01 hSpecBv hWfG hWfI hLG hLI hI hO
      (ariscaProp_of_aigerSeq_runExecPost hWfG hLG hOLt hAigG hArtLenG hSpecG hSpecLt hPostG)
      (ariscaProp_of_aigerSeq_runExecPost hWfI hLI (hO ▸ hOLt) hAigI hArtLenI hSpecI hSpecLt hPostI)
  | spec2 workM gMiter hWfG hWfI hOLe hMiter aigSbM artSbM oM hAigM hArtLenM hSpecM hPostM =>
    exact aigerSeq_evalComb_eq_of_ariscaSpec2_post hWfG hWfI hOLe hMiter hAigM hArtLenM hSpecM
      hPostM

/-- One certified AIG lane embedded into `(pG.lanes, pI.lanes)` covering cut slice `[lo .. lo + w)`
(`<= std3`). -/
public structure AigLaneSlice (pG pI : MulCutProblem) where
  lo      : Nat
  gGold   : AigerSeq
  gImpl   : AigerSeq
  piMap   : Array UInt32
  outInv  : Array Bool
  hOEq    : gGold.O = gImpl.O
  hEmbedG : AigLaneEmbedOk pG.lanes pG.laneOuts lo gGold piMap outInv
  hEmbedI : AigLaneEmbedOk pI.lanes pI.laneOuts lo gImpl piMap outInv
  hCert   : AigLaneCert gGold gImpl

/-- Every cut bit `c` inside `[s.lo .. s.lo + s.gGold.O)` evaluates identically on `pG.lanes` and
`pI.lanes` (`<= std3`). -/
theorem AigLaneSlice.evalLit_eq {pG pI : MulCutProblem} (s : AigLaneSlice pG pI)
    (ρ : Nat → Bool) {c : Nat} (hLo : s.lo ≤ c) (hHi : c < s.lo + s.gGold.O) :
    pG.lanes.evalLit ρ (pG.laneOuts.getD c 0) = pI.lanes.evalLit ρ (pI.laneOuts.getD c 0) := by
  have hkG : c - s.lo < s.gGold.O := by omega
  have hkI : c - s.lo < s.gImpl.O := s.hOEq ▸ hkG
  have hcEq : s.lo + (c - s.lo) = c := by omega
  have hEvG := s.hEmbedG.2.2 ρ (c - s.lo) hkG
  have hEvI := s.hEmbedI.2.2 ρ (c - s.lo) hkI
  rw [hcEq] at hEvG hEvI
  rw [hEvG, hEvI, s.hCert.evalComb_eq]

private theorem mapShellToCecLit_sound_bridge {shellProb : CecProb} {shell : Bitblast.Ref.Aig}
    {nShellPi : Nat} {piToCec cecToPi gateMap : Array UInt32} (hShA : shell.A = nShellPi)
    (hPiOk : ShellPiMapOk nShellPi shellProb.orig.A piToCec cecToPi)
    (σ : Nat → Bool) (bound : Nat)
    (hNodes : ∀ j < bound,
      shell.evalNode σ (nShellPi + 1 + j) =
        shellProb.orig.evalLit
          (fun k => if 1 ≤ k ∧ k ≤ shellProb.orig.A then
            σ (cecToPi.getD (k - 1) 0).toNat else false)
          (gateMap.getD j 0))
    (lit : UInt32) (hbnd : (lit >>> 1).toNat < nShellPi + 1 + bound)
    (hMapped : mapShellToCecLit nShellPi piToCec gateMap lit ≠ mulCutLinkUnmapped) :
    let ρCec : Nat → Bool := fun k =>
      if 1 ≤ k ∧ k ≤ shellProb.orig.A then σ (cecToPi.getD (k - 1) 0).toNat else false
    shell.evalLit σ lit =
      shellProb.orig.evalLit ρCec (mapShellToCecLit nShellPi piToCec gateMap lit) := by
  intro ρCec
  unfold mapShellToCecLit at hMapped ⊢
  dsimp only at hMapped ⊢
  by_cases hv0 : (lit >>> 1).toNat = 0
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    unfold Bitblast.Ref.Aig.evalLit
    rw [hv0, Bitblast.Ref.Aig.evalNode_zero, Bitblast.Ref.Aig.evalNode_zero]
  · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hMapped ⊢
    by_cases hvPi : (lit >>> 1).toNat ≤ nShellPi
    · simp only [hvPi, ↓reduceIte] at hMapped ⊢
      let cl := piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped
      have hNe : cl ≠ mulCutLinkUnmapped := by
        intro h; rw [show piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped =
          mulCutLinkUnmapped from h] at hMapped; simp at hMapped
      simp only [show (piToCec.getD ((lit >>> 1).toNat - 1) mulCutLinkUnmapped ==
        mulCutLinkUnmapped) = false from beq_eq_false_iff_ne.mpr hNe,
        Bool.false_eq_true, ↓reduceIte]
      have ⟨hEven, hK1, hKLe, hInv⟩ := hPiOk.2.2 ((lit >>> 1).toNat - 1) (by omega) hNe
      rw [evalLit_xor_and1]
      have hEvCl : shellProb.orig.evalLit ρCec cl = σ (lit >>> 1).toNat := by
        unfold Bitblast.Ref.Aig.evalLit
        have hInv0 : ((cl &&& 1) != 0) = false := by rw [hEven]; rfl
        rw [Bitblast.Ref.Aig.evalNode_atom shellProb.orig ρCec hK1 hKLe]
        simp only [hInv0, Bool.xor_false, ρCec, hK1, hKLe, and_self, ↓reduceIte, hInv,
          show (lit >>> 1).toNat - 1 + 1 = (lit >>> 1).toNat by omega]
      rw [hEvCl]
      unfold Bitblast.Ref.Aig.evalLit
      rw [Bitblast.Ref.Aig.evalNode_atom shell σ (by omega : 1 ≤ (lit >>> 1).toNat)
        (by omega : (lit >>> 1).toNat ≤ shell.A)]
    · simp only [hvPi, ↓reduceIte]
      rw [evalLit_xor_and1]
      have hj : (lit >>> 1).toNat - nShellPi - 1 < bound := by omega
      have hNd := hNodes ((lit >>> 1).toNat - nShellPi - 1) hj
      rw [show nShellPi + 1 + ((lit >>> 1).toNat - nShellPi - 1) =
        (lit >>> 1).toNat by omega] at hNd
      rw [← hNd]; rfl

/-- Derive shell output equivalence directly from `ShellPiMapOk`, `ShellSideOk`, and
`MiterEquiv shellProb.toMiter` (`<= std3`). -/
theorem shell_evalLit_eq_of_shellSideOk {shellProb : CecProb} {pG pI : MulCutProblem}
    {piToCec cecToPi gateMapG gateMapI : Array UInt32}
    (hProbWf : shellProb.orig.Wf)
    (hPiOk : ShellPiMapOk (pG.nPi + pG.nCut) shellProb.orig.A piToCec cecToPi)
    (hSideG : ShellSideOk shellProb pG.shell pG.shellOuts (pG.nPi + pG.nCut) pG.nOut
      piToCec gateMapG 0)
    (hSideI : ShellSideOk shellProb pI.shell pI.shellOuts (pG.nPi + pG.nCut) pG.nOut
      piToCec gateMapI 1)
    (hShellMiter : MiterEquiv shellProb.toMiter) :
    ∀ (σ : Nat → Bool) (o : Nat), o < pG.nOut →
      pG.shell.evalLit σ (pG.shellOuts.getD o 0) = pI.shell.evalLit σ (pI.shellOuts.getD o 0) := by
  have evalSide : ∀ {shell : Bitblast.Ref.Aig} {shellOuts gateMap : Array UInt32} {side : Nat},
      ShellSideOk shellProb shell shellOuts (pG.nPi + pG.nCut) pG.nOut piToCec gateMap side →
      ∀ (σ : Nat → Bool) {o : Nat}, o < pG.nOut →
        let ρCec : Nat → Bool := fun k =>
          if 1 ≤ k ∧ k ≤ shellProb.orig.A then σ (cecToPi.getD (k - 1) 0).toNat else false
        ∃ q, shellProb.outs[o]? = some q ∧
          shell.evalLit σ (shellOuts.getD o 0) =
            shellProb.orig.evalLit ρCec (if side == 0 then q.1 else q.2) := by
    intro shell shellOuts gateMap side hSide σ o ho ρCec
    rcases hSide with ⟨hShA, _, _, hGates, hOuts⟩
    have hShWf : shell.Wf := by
      intro j hj
      have h := hGates j hj
      have hG : shell.nodes.getD j (0, 0) = shell.nodes[j] := by simp [Array.getD, hj]
      rw [hG] at h
      exact ⟨by rw [hShA]; exact h.1, by rw [hShA]; exact h.2.1⟩
    have hNodes : ∀ j < shell.nodes.size,
        shell.evalNode σ (pG.nPi + pG.nCut + 1 + j) =
          shellProb.orig.evalLit ρCec (gateMap.getD j 0) := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hj
        have h := hGates j hj
        have hG : shell.nodes.getD j (0, 0) = shell.nodes[j] := by simp [Array.getD, hj]
        rw [hG] at h
        rcases h with ⟨hA, hB, hMa, hMb, hGm⟩
        have hEvG := Bitblast.Ref.Aig.evalNode_gate hShWf σ hj
        rw [hShA] at hEvG
        rw [hEvG]
        let ih' := fun m hm => ih m hm (Nat.lt_trans hm hj)
        rw [mapShellToCecLit_sound_bridge hShA hPiOk σ j ih' shell.nodes[j].1 hA hMa,
            mapShellToCecLit_sound_bridge hShA hPiOk σ j ih' shell.nodes[j].2 hB hMb]
        exact (gateMatch_sound rfl hProbWf ρCec hGm).symm
    obtain ⟨hOBnd, hOMap, q, hQ, hMs⟩ := hOuts o ho
    refine ⟨q, hQ, ?_⟩
    rw [mapShellToCecLit_sound_bridge hShA hPiOk σ shell.nodes.size hNodes
          (shellOuts.getD o 0) hOBnd hOMap, hMs]
  intro σ o ho
  obtain ⟨qG, hQG, hEvG⟩ := evalSide hSideG σ ho
  obtain ⟨qI, hQI, hEvI⟩ := evalSide hSideI σ ho
  have hqEq : qG = qI := Option.some.inj (hQG.symm.trans hQI)
  subst hqEq
  have hMem : qG ∈ shellProb.outs := List.mem_of_getElem? hQG
  rw [hEvG, hEvI]
  exact hShellMiter _ qG hMem

/-- **Core Cut-Substitution + ARiSCA Miter Equivalence (`aigerMiterEquiv_of_cutSubst_and_arisca`,
`<= std3`):**
Unites two verified `aigCutSubstCheckProc` (`rc = 1#64`) postconditions (`Gold` + `Impl`), shell
equivalence, and `N` ARiSCA-certified AIG lanes (`spec = 0/1` OR `spec = 2`) covering all
`0 .. nCut - 1` cut points directly into `MiterEquiv subProb.toMiter`! -/
theorem aigerMiterEquiv_of_cutSubst_and_arisca
    {subProb : CecProb} {goldCutBs implCutBs : List UInt8}
    {obsG obsI : NativeObs} {pG pI : MulCutProblem}
    (hGoldPost : mulCutPost #[goldCutBs] obsG) (hGoldRc : obsG.rc = 1#64)
    (hImplPost : mulCutPost #[implCutBs] obsI) (hImplRc : obsI.rc = 1#64)
    (hPG : parseMulCutProblem goldCutBs = some pG)
    (hPI : parseMulCutProblem implCutBs = some pI)
    (hPiEq : pG.nPi = pI.nPi) (hCutEq : pG.nCut = pI.nCut) (hOutEq : pG.nOut = pI.nOut)
    (hSubOutLen : subProb.outs.length = pG.nOut)
    (hTgtG : pG.tgt = subProb.orig) (hTgtI : pI.tgt = subProb.orig)
    (hSubOuts : ∀ o < pG.nOut,
      subProb.outs[o]? = some (pG.tgtOuts.getD o 0, pI.tgtOuts.getD o 0))
    (hShell : ∀ (σ : Nat → Bool) (o : Nat), o < pG.nOut →
      pG.shell.evalLit σ (pG.shellOuts.getD o 0) = pI.shell.evalLit σ (pI.shellOuts.getD o 0))
    (lanes : List (AigLaneSlice pG pI))
    (hCover : ∀ c < pG.nCut, ∃ s ∈ lanes, s.lo ≤ c ∧ c < s.lo + s.gGold.O) :
    MiterEquiv subProb.toMiter := by
  obtain ⟨pG', hPG', hChkG⟩ := hGoldPost hGoldRc
  have hEqG : pG = pG' := Option.some.inj (hPG.symm.trans hPG')
  subst hEqG
  obtain ⟨pI', hPI', hChkI⟩ := hImplPost hImplRc
  have hEqI : pI = pI' := Option.some.inj (hPI.symm.trans hPI')
  subst hEqI
  have hLanes : ∀ (ρ : Nat → Bool) (c : Nat), c < pG.nCut →
      pG.lanes.evalLit ρ (pG.laneOuts.getD c 0) = pI.lanes.evalLit ρ (pI.laneOuts.getD c 0) := by
    intro ρ c hc
    obtain ⟨s, _, hLo, hHi⟩ := hCover c hc
    exact s.evalLit_eq ρ hLo hHi
  have hTgtEq := miterEquiv_of_cutSubst_lanes_shell pG pI hPiEq hCutEq hOutEq
    hChkG hChkI hLanes hShell
  intro ρ q hq
  obtain ⟨o, ho, hGet⟩ := List.getElem_of_mem hq
  dsimp only [CecProb.toMiter] at ho hGet ⊢
  have hoOut : o < pG.nOut := by rw [← hSubOutLen]; exact ho
  have hGet? : subProb.outs[o]? = some q := by rw [List.getElem?_eq_getElem ho, hGet]
  have hQEq := Option.some.inj (hGet?.symm.trans (hSubOuts o hoOut))
  subst hQEq
  have hEq := hTgtEq ρ o hoOut
  rw [hTgtG, hTgtI] at hEq
  exact hEq

/-- Complete zero-gap cut-shard bundle discharged by `aigCutSubstCheckProc` × `2` +
`ariscaProc` (`spec = 0/1` transitivity OR `spec = 2` `SPEC_MITER`) + shell `MiterEquiv`
(`<= std3`, zero new native checker images!). -/
public structure AigCutShardBundle where
  shard       : NativeShardEntry
  goldCutBs   : List UInt8
  implCutBs   : List UInt8
  pG          : MulCutProblem
  pI          : MulCutProblem
  hGoldPost   : ∃ obsG : NativeObs, mulCutPost #[goldCutBs] obsG ∧ obsG.rc = 1#64
  hImplPost   : ∃ obsI : NativeObs, mulCutPost #[implCutBs] obsI ∧ obsI.rc = 1#64
  hPG         : parseMulCutProblem goldCutBs = some pG
  hPI         : parseMulCutProblem implCutBs = some pI
  hDims       : pG.nPi = pI.nPi ∧ pG.nCut = pI.nCut ∧ pG.nOut = pI.nOut
  hSubLink    : ∀ subProb : CecProb, parseCecProb shard.subBs = some subProb →
    subProb.outs.length = pG.nOut ∧
    pG.tgt = subProb.orig ∧ pI.tgt = subProb.orig ∧
    (∀ o < pG.nOut, subProb.outs[o]? = some (pG.tgtOuts.getD o 0, pI.tgtOuts.getD o 0))
  hShell      : ∀ (σ : Nat → Bool) (o : Nat), o < pG.nOut →
    pG.shell.evalLit σ (pG.shellOuts.getD o 0) = pI.shell.evalLit σ (pI.shellOuts.getD o 0)
  lanes       : List (AigLaneSlice pG pI)
  hCover      : ∀ c < pG.nCut, ∃ s ∈ lanes, s.lo ≤ c ∧ c < s.lo + s.gGold.O

/-- Discharge `MiterEquiv` for one `AigCutShardBundle` (`<= std3`). -/
theorem AigCutShardBundle.miterEquiv (c : AigCutShardBundle) :
    ∀ subProb : CecProb,
      parseCecProb c.shard.subBs = some subProb → MiterEquiv subProb.toMiter := by
  intro subProb hSubParse
  obtain ⟨obsG, hGP, hGRc⟩ := c.hGoldPost
  obtain ⟨obsI, hIP, hIRc⟩ := c.hImplPost
  obtain ⟨hOutLen, hTgtG, hTgtI, hSubOuts⟩ := c.hSubLink subProb hSubParse
  exact aigerMiterEquiv_of_cutSubst_and_arisca hGP hGRc hIP hIRc c.hPG c.hPI
    c.hDims.1 c.hDims.2.1 c.hDims.2.2 hOutLen hTgtG hTgtI hSubOuts c.hShell c.lanes c.hCover

/-- **Plug ARiSCA AIG-Lane Cut Shards into `SiliconMiterBridge.MultiCutFullMiterBundle`
(`<= std3`):**
Combines plain SAT shards, `0..N` ARiSCA AIG-lane cut shards (`AigCutShardBundle`), and `0..M`
`BVP1`/`MCL1` cut shards (`MulCutShardBundle`) into a single `MultiCutFullMiterBundle` with zero
modifications to `SiliconMiterBridge`. -/
def multiCutFullMiterBundle_with_aigCutShards
    {origBs : List UInt8} {origProb : CecProb}
    (plainShards : List NativeShardEntry)
    (aigCutShards : List AigCutShardBundle)
    (bvpCutShards : List MulCutShardBundle)
    (hAlign : ∀ s ∈ ((plainShards ++ aigCutShards.map (·.shard)) ++ bvpCutShards.map (·.shard)),
      s.outIdxsBs.length % 4 = 0)
    (hOrigIdxLen : ∀ s ∈ ((plainShards ++ aigCutShards.map (·.shard)) ++
      bvpCutShards.map (·.shard)), ∀ subProb,
      parseCecProb s.subBs = some subProb → s.origIdxBs.length = 4 * subProb.orig.nodes.size)
    (hTrimPosts : ∀ s ∈ ((plainShards ++ aigCutShards.map (·.shard)) ++
      bvpCutShards.map (·.shard)),
      ∃ obs : NativeObs,
        trimWitnessPost #[origBs, s.subBs, s.origIdxBs ++ s.outIdxsBs] obs ∧ obs.rc = 1#64)
    (hCoverPost : ∃ obs : NativeObs,
      let allShards := (plainShards ++ aigCutShards.map (·.shard)) ++ bvpCutShards.map (·.shard)
      maskCoverPost #[encodeCoverHdr origProb.outs.length
        ((allShards.map (·.outIdxsBs)).flatten.length / 4) ++
        (allShards.map (·.outIdxsBs)).flatten] obs ∧ obs.rc = 1#64)
    (hPlainEquiv : ∀ s ∈ plainShards, ∀ subProb,
      parseCecProb s.subBs = some subProb → MiterEquiv subProb.toMiter) :
    MultiCutFullMiterBundle origBs origProb where
  plainShards := plainShards ++ aigCutShards.map (·.shard)
  cutShards   := bvpCutShards
  hAlign      := hAlign
  hOrigIdxLen := hOrigIdxLen
  hTrimPosts  := hTrimPosts
  hCoverPost  := hCoverPost
  hPlainEquiv := fun s hs subProb hSub => by
    rcases List.mem_append.mp hs with hP | hA
    · exact hPlainEquiv s hP subProb hSub
    · rcases List.mem_map.mp hA with ⟨c, _, rfl⟩
      exact c.miterEquiv subProb hSub

/-- **`SizedBytes`-Level ARiSCA AIG-Lane Cut Shard Bundle (`LiveAigCutSbBundle`, `<= std3`):**
Runtime `SizedBytes` wrapper around `AigCutShardBundle` for direct use with
`chip_zero_gap_live_with_aigCuts` (zero edits to `ZeroGapGeneric`). -/
public structure LiveAigCutSbBundle where
  shardSb : SizedBytes × SizedBytes × SizedBytes
  bundle  : AigCutShardBundle
  hShard  : sbTripleToShardEntry shardSb = bundle.shard

/-- **Master Zero-Gap Composition with ARiSCA AIG-Lane Cuts (`chip_zero_gap_live_with_aigCuts`,
`<= std3`):**
Plugs `0..N` `LiveAigCutSbBundle` multiplier cuts (discharged via `aigCutSubstCheckProc` +
`ariscaProc`) directly into `ZeroGapGeneric.chip_zero_gap_live` to yield `ChipZeroGapCert spec`! -/
theorem chip_zero_gap_live_with_aigCuts
    (spec : ChipZeroGapSpec) (covCap : Nat)
    (rmap : Fin spec.State.size → Fin spec.State.size)
    (invBit : Fin spec.State.size → Bool)
    (hBij : BijectiveRMap spec.State.size rmap)
    (nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb : SizedBytes)
    (hPkgEq : pkgSb = spec.pkgSb)
    (origHdr20Sb origBodySb : SizedBytes)
    (origOutCount totalEnt : Nat)
    (plainSbShards : List (SizedBytes × SizedBytes × SizedBytes))
    (aigCutBundles : List LiveAigCutSbBundle)
    (bvpCutBundles : List LiveMulCutSbBundle)
    (oW oE oM oV oCov : NativeOutputs)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOutValid : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)), t.2.2.Valid)
    (hAlign : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)), t.2.2.toList.length % 4 = 0)
    (hOrigIdxLen : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)), ∀ subProb,
      parseCecProb t.1.toList = some subProb → t.2.1.toList.length = 4 * subProb.orig.nodes.size)
    (hTrimPosts : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)),
      ∃ obs : NativeObs,
        trimWitnessPost #[origSb.toList, t.1.toList, t.2.1.toList ++ t.2.2.toList] obs ∧
        obs.rc = 1#64)
    (hEntEq :
      (sbConcatList (((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
        bvpCutBundles.map (·.shard)).map (·.2.2))).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList (((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
        bvpCutBundles.map (·.shard)).map (·.2.2))) = coverSb)
    (hCoverPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 oCov))
    (hPlainEquiv : ∀ t ∈ plainSbShards, ∀ subProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = spec.nConnPo ∧
      (rdU32At wordWitSb.toList 28).toNat = spec.State.size ∧
      (rdU32At wordWitSb.toList 32).toNat = spec.State.size ∧
      (rdU32At wordWitSb.toList 36).toNat = spec.Out.size)
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oV))
    (hNetSha : sha256Digest nlSb.toList = spec.netlistSha256)
    (hEmapDims : rdWord emapSb.toList 3 = spec.State.size ∧ rdWord emapSb.toList 4 = spec.nConnPo)
    (hOrigA : spec.In.size + spec.State.size ≤ (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < spec.In.size, mwwRootInLit wordWitSb.toList k = spec.piLitFn k)
    (hMwwInSt : ∀ g < spec.State.size,
      mwwRootInLit wordWitSb.toList (spec.In.size + g) =
        UInt32.ofNat (2 * (spec.In.size + 1 + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ spec.In.size)
    (hEmapFlop : ∀ u : Fin spec.State.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (spec.In.size + 1 + (rmap u).val)) ^^^
          (if invBit u then 1 else 0))
    (hRmapAgree : ∀ u : Fin spec.State.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u)
    (hPoIdxEq : ∀ j : Fin spec.nConnPo,
      mwwPoIdxAt wordWitSb.toList j.val = spec.poSrcBit j.val) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = spec.State.size),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      ChipZeroGapCert spec nlSb.toList vspSb.toList w emap.poMap hFlopSz
        (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit :=
  chip_zero_gap_live spec covCap rmap invBit hBij nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb
    coverSb hPkgEq origHdr20Sb origBodySb origOutCount totalEnt
    (plainSbShards ++ aigCutBundles.map (·.shardSb)) bvpCutBundles
    oW oE oM oV oCov hOrigHdrV hOrigBodyV hOrigSplit hOrigHdrLen hOrigOutEq
    hOutValid hAlign hOrigIdxLen hTrimPosts hEntEq hCovSplit hCoverPost
    (fun t ht subProb hSub => by
      rcases List.mem_append.mp ht with hP | hA
      · exact hPlainEquiv t hP subProb hSub
      · rcases List.mem_map.mp hA with ⟨c, _, rfl⟩
        have hSub' : parseCecProb c.bundle.shard.subBs = some subProb := by
          rw [← c.hShard]; exact hSub
        exact c.bundle.miterEquiv subProb hSub')
    hModWordPost hWordHdr hElabPost hEmapPost hVspPost hNetSha hEmapDims hOrigA
    hMwwInPi hMwwInSt hEmapPiBnd hEmapFlop hRmapAgree hPoIdxEq

#assert_std3 ariscaProp_of_aigerSeq_fastPost
#assert_std3 evalAriscaMulVec_eq_signedMul
#assert_std3 exists_ariscaAig_signedMul_of_hdr_split
#assert_std3 exists_ariscaAig_spec2_of_hdr_split
#assert_std3 ariscaSpec1_equiv_of_exists
#assert_std3 aigerSeq_evalSignedMul_of_ariscaSpec1_post
#assert_std3 checkAigLaneEmbedFast_sound
#assert_std3 AigCutShardBundle.miterEquiv
#assert_std3 chip_zero_gap_live_with_aigCuts

end

end LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
