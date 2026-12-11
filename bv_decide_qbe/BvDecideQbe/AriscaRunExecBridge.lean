/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.FastParse
public import BvDecideQbe.FastCecBlast
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Kernel-Checked `runExec` Bridges & Tier Schedule for ARiSCA (`BvDecideQbe.AriscaRunExecBridge`)

Pure `<= std3` (`0` `meta`, `0` `Lean.*`, `0` custom axiom minting, `0` `sorry`) bridges connecting
`LeanQbe.T.Examples.Native.AriscaWasmShipped` (`shippedAriscaWasmUnit`, `425` fns) and
`LeanQbe.T.Examples.Native.AriscaCheck` (`ariscaUnit`, `45` fns) to
`BvDecideQbe.FastParse.parsePackedWords`:
- `shippedAriscaProc wmemCap workCap : NativeProc` with `unit := shippedAriscaWasmUnit` directly
  so `ExecConfigElab.unitConst?` resolves to ``shippedAriscaWasmUnit`` for `@[interp_realization]`
  (`shippedAriscaInterpReal`) and `@[native_realization]` lookup.
- `unsat_of_arisca_wasm_packed`: `O(1)`-overhead kernel bridge closing `e.Unsat` directly from
  `LeanQbe.Attest.runExec`'s `ariscaWasmPost` proof and `parsePackedWords wordCount packed = some e`
  using only three `Nat` literals `(wordCount, packed, n)`.
- `unsat_of_arisca_check_packed`: `O(1)`-overhead kernel bridge closing `e.Unsat` from `runExec`'s
  `ariscaPost` (`ariscaProc`) over `encodeAigerSeqSized` and 4-byte `artWord2Raw` header check.
- `AriscaTier`, `ariscaTiers`, `cappedAriscaTiers`: pure 3-tier ARiSCA resource escalation schedule.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.AriscaRunExecBridge

open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped
open LeanQbe.T.Examples.Native.AriscaCheck

/-- Minimum usable Wasm linear memory payload (`0x120000` B = `1.125 MiB`, strictly above
`AR_WASM_IN_BASE`). -/
def minWasmMemBytes : Nat := 0x120000

/-- Minimum host scratch workspace payload required by `bv_solve_bytes_arisca` / `arisca_check`. -/
def minWorkBytes : Nat := 16384

/-- Maximum Wasm32 linear memory capacity accepted by `arisca_full_solve_and_check_aig`. -/
def maxWasmMemCap : UInt64 := 0xFFFF0000

/-- Default maximum workspace cap (`1 GiB`), matching `QbeContext.maxWorkBytes`. -/
def defaultMaxWorkBytes : UInt64 := 1024 * 1024 * 1024

/-- Verified ARiSCA acceptance return code (`AR_ACCEPT = 20`). -/
def ariscaAcceptRc : UInt64 := 20

/-- Resource tier for bundled Wasm-ARiSCA escalation. -/
structure AriscaTier where
  memInitBytes : UInt64
  memCapBytes : UInt64
  workBytes : UInt64
  fuel : UInt64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- 3-tier ARiSCA escalation schedule:
- Tier 1: `(wmem: 32/64 MiB, work: 16 MiB, fuel: 2e9)`
- Tier 2: `(wmem: 256/512 MiB, work: 512 MiB, fuel: 4e9)`
- Tier 3: `(wmem: 512/1024 MiB, work: 1024 MiB, fuel: 16e9)` -/
def ariscaTiers : Array AriscaTier := #[
  { memInitBytes := 32 * 1024 * 1024
    memCapBytes := 64 * 1024 * 1024
    workBytes := 16 * 1024 * 1024
    fuel := 2000000000 },
  { memInitBytes := 256 * 1024 * 1024
    memCapBytes := 512 * 1024 * 1024
    workBytes := 512 * 1024 * 1024
    fuel := 4000000000 },
  { memInitBytes := 512 * 1024 * 1024
    memCapBytes := 1024 * 1024 * 1024
    workBytes := 1024 * 1024 * 1024
    fuel := 16000000000 }
]

/-- Build deduplicated escalation tiers capped by `maxWorkBytes`. -/
def cappedAriscaTiers (maxWorkBytes : UInt64 := defaultMaxWorkBytes) : Array AriscaTier := Id.run do
  let cap := min maxWasmMemCap maxWorkBytes
  let mut out : Array AriscaTier := #[]
  for t in ariscaTiers do
    let effCap := min t.memCapBytes cap
    let effWork := min t.workBytes cap
    let effInit := (min t.memInitBytes effCap) &&& (~~~(65535 : UInt64))
    if effCap.toNat >= minWasmMemBytes && effInit.toNat >= minWasmMemBytes &&
        effWork.toNat >= minWorkBytes then
      let cur : AriscaTier := {
        memInitBytes := effInit
        memCapBytes := effCap
        workBytes := effWork
        fuel := t.fuel
      }
      if out.isEmpty || out[out.size - 1]! != cur then
        out := out.push cur
  return out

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

/-- Padded 6-arg ABI placing `prog` at `inputs[1]` (`offset ≥ 8`, non-NULL under base-0 arenas). -/
@[expose] def ariscaWasmPadAbi (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 1, .len 1, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[wmemCap, workCap]

@[expose] def ariscaWasmPadDom (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    NativeDom :=
  nativeArenaDom (ariscaWasmPadAbi wmemCap workCap) maxNativeArenaBytes

section PadCallSpec
open Std.ExtHashMap LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

private theorem arenaMem_pad_two_scr {p0 p1 p2 p3 : BitVec 64} {b0 b1 b2 b3 : List UInt8}
    {inRest : List (BitVec 64 × List UInt8)} {m : Mem 64}
    (h2 : (BitVec.ofNat 64 b2.length).toNat = b2.length)
    (h3 : (BitVec.ofNat 64 b3.length).toNat = b3.length)
    (hm : (arenaMem ((p0, b0) :: (p1, b1) :: inRest) ⋆ arenaMem [(p2, b2), (p3, b3)]) m) :
    (bytes p1 b1 ⋆ region p2 (BitVec.ofNat 64 b2.length).toNat ⋆
      region p3 (BitVec.ofNat 64 b3.length).toNat ⋆ (Eq (b0.At p0) ⋆ arenaMem inRest)) m := by
  dsimp only [arenaMem] at hm
  rw [Std.ExtHashMap.sep_emp] at hm
  have hr : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
      (region p2 b2.length ⋆ region p3 b3.length)) m :=
    sep_mono_r (sep_mono2 (fun _ hf => ⟨b2, rfl, hf.symm⟩) (fun _ hf => ⟨b3, rfl, hf.symm⟩)) hm
  have hassoc : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
      (region p2 b2.length ⋆ region p3 b3.length)) =
      (bytes p1 b1 ⋆ region p2 b2.length ⋆ region p3 b3.length ⋆
        (Eq (b0.At p0) ⋆ arenaMem inRest)) := by
    simp only [bytes, sep_assoc]
    rw [← sep_assoc (Eq (b0.At p0)) (Eq (b1.At p1)),
      sep_comm (Eq (b0.At p0)) (Eq (b1.At p1)),
      sep_assoc (Eq (b1.At p1)) (Eq (b0.At p0)),
      ← sep_assoc (Eq (b0.At p0)) (arenaMem inRest),
      sep_comm (Eq (b0.At p0) ⋆ arenaMem inRest)]
    simp only [sep_assoc]
  rw [h2, h3]
  exact sep_cast hr hassoc

/-- `QbeCallSpec` for `bv_solve_bytes_arisca_native` under `ariscaWasmPadAbi` (`inputs[1]`). -/
theorem shippedAriscaWasmPad_callSpec (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    QbeCallSpec shippedAriscaWasmUnit "bv_solve_bytes_arisca_native"
      (ariscaWasmPadAbi wmemCap workCap) (ariscaWasmPadDom wmemCap workCap)
      (fun _ _ => True) := by
  have hmemFn : bvSolveBytesAriscaNativeFn ∈ shippedAriscaWasmUnit.mod.fns :=
    List.mem_append_right _ bvSolveBytesAriscaNativeFn_mem
  refine ⟨bv_solve_bytes_arisca_native_body, hmemFn, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (ariscaWasmPadAbi wmemCap workCap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        (ariscaWasmPadAbi wmemCap workCap).scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true :=
    hdom
  have hwfAbi : (ariscaWasmPadAbi wmemCap workCap).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, ariscaWasmPadAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, _⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen2 : scrBufs.length = 2 := by
    simpa [ariscaWasmPadAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨⟨p3, b3⟩, scrRest⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
        have hnw3 : p3.toNat + b3.length < 2 ^ 64 := hnws (p3, b3) (by simp)
        have hplen : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hw1len : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hw2len : (BitVec.ofNat 64 b3.length).toNat = b3.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hm' := arenaMem_pad_two_scr hw1len hw2len hm
        obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmemFn
        refine (shippedAriscaWasmUnit.modOk.fnsOk pre bvSolveBytesAriscaNativeFn post hsplit).2.2
          _ m _ _ ?_
        exact baClosedEnv_bvSolveBytesAriscaNative_of_spec shippedAriscaWasmGuestPkg
          ⟨b1, Eq (b0.At p0) ⋆ arenaMem inRest, hplen, hm', fun _ _ _ _ =>
            ⟨#[], ArenaReadsOuts.empty, trivial⟩⟩
      · simp at hscrLen2

end PadCallSpec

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

/-- Extract `u32` word `2` (bytes `8..11`) directly from `n : Nat` in 4 GMP shifts. -/
@[expose] def artWord2Raw (n : Nat) : Nat :=
  LeanQbe.T.Examples.Arisca.Spec.Header.u32LE
    (getByteRaw n 8) (getByteRaw n 9) (getByteRaw n 10) (getByteRaw n 11)

private theorem wordAt_two_eq_artWord2Raw (b : SizedBytes) (hlen : 12 ≤ b.len) :
    LeanQbe.T.Examples.Arisca.Spec.Header.wordAt b.toList 2 = artWord2Raw b.n := by
  have hl : b.toList.length = b.len := b.toList_length
  have h8 : 8 < b.toList.length := by omega
  have h9 : 9 < b.toList.length := by omega
  have h10 : 10 < b.toList.length := by omega
  have h11 : 11 < b.toList.length := by omega
  unfold LeanQbe.T.Examples.Arisca.Spec.Header.wordAt artWord2Raw
  change LeanQbe.T.Examples.Arisca.Spec.Header.u32LE
      (b.toList.getD 8 0) (b.toList.getD 9 0)
      (b.toList.getD 10 0) (b.toList.getD 11 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h8, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h9, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h10, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h11, Option.getD_some,
    b.getElem_toList 8 (by omega), b.getElem_toList 9 (by omega),
    b.getElem_toList 10 (by omega), b.getElem_toList 11 (by omega)]

/-- Zero-axiom (`<= std3`) packed-`Nat` consumer bridge closing `e.Unsat` from `runExec`'s
`ariscaPost` (`ariscaProc` standalone `45`-fn `ART v1.5` checker, zero Wasm execution) over
`encodeAigerSeqSized` and `artWord2Raw sbArt.n = 2` (`SPEC_MITER`). -/
theorem unsat_of_arisca_check_packed
    (wordCount packed : Nat) (e : BVLogicalExpr)
    (sbAig sbArt : SizedBytes) (outs : NativeOutputs)
    (hpost : ariscaPost (sizedInputs #[sbAig, sbArt]) ⟨20#64, outs⟩)
    (hparse : parsePackedWords wordCount packed = some e)
    (haig : FastCecBlast.fastBlastPackedAigerSized wordCount packed = some sbAig)
    (hlen : decide (12 ≤ sbArt.len) = true)
    (hspec : artWord2Raw sbArt.n = 2) :
    e.Unsat := by
  rw [FastCecBlast.fastBlastPackedAigerSized_eq] at haig
  have hpw : BVProg.parseWords (unpackWordsLinear wordCount packed) = some e :=
    parsePackedWords_eq_parseWords hparse
  rcases hb : LeanQbe.T.Examples.Cec.blastWordsToAigerMiter
      (unpackWordsLinear wordCount packed) with _ | gSeq
  · rw [hb] at haig; cases haig
  · rw [hb] at haig
    simp only [Option.map_some, Option.some.injEq] at haig
    have hsz : 1 < (sizedInputs #[sbAig, sbArt]).size := by simp [sizedInputs]
    obtain ⟨ga, hpa, hprop⟩ := hpost.2 rfl hsz
    have hin0 : (sizedInputs #[sbAig, sbArt])[0]'(Nat.zero_lt_of_lt hsz) = sbAig.toList := by
      simp [sizedInputs]
    have hin1 : (sizedInputs #[sbAig, sbArt])[1]'hsz = sbArt.toList := by
      simp [sizedInputs]
    rw [hin0, ← haig,
      LeanQbe.T.Examples.Quartz.Backend.toList_encodeAigerSeqSized] at hpa
    rw [hin1, wordAt_two_eq_artWord2Raw sbArt (of_decide_eq_true hlen), hspec] at hprop
    exact LeanQbe.T.Examples.Cec.unsat_of_bvp_arisca_miter
      (unpackWordsLinear wordCount packed) e gSeq hpw hb ⟨ga, hpa, hprop⟩

/-- Diagnostic counters for compatibility callers (`AriscaFFI.solveBVBytesArisca*`). -/
structure AriscaStats where
  calls : Nat := 0
  accepts : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Minimum scratch workspace payload for native `cec_check_bytes` (`128 KiB`). -/
def cecMinWorkBytes : Nat := 128 * 1024

/-- Compact initial scratch workspace for `.interp` CEC runs (`16 KiB`, escalates `2x`). -/
def cecMinInterpWorkBytes : Nat := LeanQbe.T.Examples.Native.CecProc.cecWorkCapDefault

/-- Default maximum CEC scratch workspace cap (`1 GiB`). -/
def cecDefaultMaxWorkBytes : UInt64 := 1024 * 1024 * 1024

/-- Padded 6-arg ABI placing `prob` at `inputs[1]` and `hints` at `inputs[2]` (non-NULL in base-0
arenas, with optional `inputs[3]` alignment padding so `work_ptr` is 8-byte aligned). -/
@[expose] def cecPadAbi (workCap : Nat := LeanQbe.T.Examples.Native.CecProc.cecWorkCapDefault) :
    NativeAbi :=
  NativeAbi.ofArgs #[.ptr 1, .len 1, .ptr 2, .len 2, .scratchPtr 0, .scratchLen 0] #[workCap]

@[expose] def cecPadDom (workCap : Nat := LeanQbe.T.Examples.Native.CecProc.cecWorkCapDefault) :
    NativeDom :=
  nativeArenaDom (cecPadAbi workCap) maxNativeArenaBytes

section CecPadCallSpec
open Std.ExtHashMap LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Native.CecProc

private theorem bv64_ofNat_toNat_loc {n : Nat} (hn : n < 2 ^ 64) :
    n = (BitVec.ofNat 64 n).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- `QbeCallSpec` for `cec_check_bytes` under `cecPadAbi` (`inputs[1]`, `inputs[2]`). -/
theorem cecPad_callSpec (workCap : Nat := cecWorkCapDefault) :
    QbeCallSpec cecUnit "cec_check_bytes" (cecPadAbi workCap) (cecPadDom workCap)
      (fun _ _ => True) := by
  refine ⟨LeanQbe.T.Examples.Cec.Src.Driver.cec_check_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · dsimp only [cecUnit, nativeSig, cecPadAbi, NativeAbi.ofArgs, List.toList_toArray, List.map]
    exact cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (cecPadAbi workCap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (cecPadAbi workCap).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (cecPadAbi workCap).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 3 ≤ ins.size := by
    simp only [NativeAbi.wellFormed, cecPadAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hwfAbi
    omega
  rcases hin with ⟨hinLen, _⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    change scrBufs.length = #[workCap].size at hscrLen; exact hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  · rcases scrBufs with _ | ⟨⟨p3, b3⟩, scrRest⟩
    · cases hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnwi (p2, b2) (by simp)
        have hnw3 : p3.toNat + b3.length < 2 ^ 64 := hnws (p3, b3) (by simp)
        have hplen : b1.length = (BitVec.ofNat 64 b1.length).toNat :=
          bv64_ofNat_toNat_loc (by omega)
        have hhlen : b2.length = (BitVec.ofNat 64 b2.length).toNat :=
          bv64_ofNat_toNat_loc (by omega)
        have hwlen : b3.length = (BitVec.ofNat 64 b3.length).toNat :=
          bv64_ofNat_toNat_loc (by omega)
        have hm' :
            (bytesMem p1 b1 ⋆ bytesMem p2 b2 ⋆ bytesMem p3 b3 ⋆
              (Eq (b0.At p0) ⋆ arenaMem inRest)) m := by
          dsimp only [arenaMem] at hm
          rw [Std.ExtHashMap.sep_emp] at hm
          have hassoc :
              ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ (Eq (b2.At p2) ⋆ arenaMem inRest))) ⋆
                Eq (b3.At p3)) =
              (bytesMem p1 b1 ⋆ bytesMem p2 b2 ⋆ bytesMem p3 b3 ⋆
                (Eq (b0.At p0) ⋆ arenaMem inRest)) := by
            rw [← bytesMem_eq_At p1 b1 (by omega), ← bytesMem_eq_At p2 b2 (by omega),
              ← bytesMem_eq_At p3 b3 (by omega)]
            simp only [sep_assoc]
            rw [← sep_assoc (Eq (b0.At p0)) (bytesMem p1 b1),
              sep_comm (Eq (b0.At p0)) (bytesMem p1 b1),
              sep_assoc (bytesMem p1 b1) (Eq (b0.At p0)),
              ← sep_assoc (Eq (b0.At p0)) (bytesMem p2 b2),
              sep_comm (Eq (b0.At p0)) (bytesMem p2 b2),
              sep_assoc (bytesMem p2 b2) (Eq (b0.At p0)),
              ← sep_assoc (Eq (b0.At p0)) (arenaMem inRest),
              sep_comm (Eq (b0.At p0) ⋆ arenaMem inRest) (bytesMem p3 b3)]
          exact sep_cast hm hassoc
        obtain ⟨pre, post, hsplit⟩ :=
          List.append_of_mem (cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan))
        exact (cecUnit.modOk.fnsOk pre cecCheckBytesFn post hsplit).2.2 _ m _ _
          (cecLinkedEnvOf_cecCheckBytesSpec (kissatModule.inlinePlan fullPlan)
            ⟨b1, b2, b3, Eq (b0.At p0) ⋆ arenaMem inRest, hplen, hhlen, hwlen, hm',
              fun _ _ _ _ _ _ _ _ => ⟨#[], ArenaReadsOuts.empty, trivial⟩⟩)
      · simp only [List.length_cons] at hscrLen1; omega

end CecPadCallSpec

/-- Verified CEC acceptance return code (`CEC_ACCEPT = 20`: `MiterEquiv`). -/
def cecAcceptRc : UInt64 := 20

/-- Verified CEC counterexample return code (`CEC_SAT = 10`: `MiterNonEquiv`). -/
def cecSatRc : UInt64 := 10

/-- Verified CEC outcome returned by `cecProc` (`cec_check_bytes`). -/
inductive CecStatus where
  | accept
  | sat
  | reject
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Diagnostic counters for `runExec`/`probeExec` CEC invocations. -/
structure CecStats where
  calls : Nat := 0
  accepts : Nat := 0
  sats : Nat := 0
  rejects : Nat := 0
  deriving Repr, BEq, Inhabited

private def nextPow2 (n : Nat) : Nat :=
  if n <= 1 then 1 else 1 <<< (Nat.log2 (n - 1) + 1)

/-- Estimate scratch workspace payload in bytes from `CEC2` counts `(nPi, nGates, nOut)`
matching `cec_compute_layout` + `Kitten`/`DIMACS` sub-solver budget (`>= cecMinWorkBytes`). -/
def estimateCecWorkBytes (nPi nGates nOut : Nat) : Nat :=
  let origLen := nPi + 1 + nGates
  let newCap := ((origLen + 4 * nOut + 1) / 2) * 2
  let htCap := max 16 (nextPow2 (2 * newCap))
  let fixedAig := 1024 + origLen * 12 + newCap * 20 + htCap * 4 + nOut * 8
  let dimacsWant := min (128 * newCap + 128) (4 * 1024 * 1024)
  let kittenBudget := max (8 * 1024 * 1024) (64 * newCap + 4 * 1024 * 1024)
  nextPow2 (max cecMinWorkBytes (fixedAig + dimacsWant + kittenBudget))

/-- Zero-axiom (`<= std3`) packed-`Nat` consumer bridge closing `e.Unsat` from `runExec`'s
`cecPost` observation at `20#64` (`cecAccept64`) and
`FastParse.parsePackedWords wordCount packed = some e`. -/
theorem unsat_of_cec_packed
    (wordCount packed : Nat) (e : BVLogicalExpr)
    (sb0 sb1 : SizedBytes) (outs : NativeOutputs)
    (hpost : LeanQbe.T.Examples.Native.CecProc.cecPost
      (sizedInputs #[sb0, sb1]) ⟨LeanQbe.T.Examples.Cec.Spec.cecAccept64, outs⟩)
    (hparse : parsePackedWords wordCount packed = some e)
    (hprob : FastCecBlast.fastBlastPackedCecSized wordCount packed = some sb0) :
    e.Unsat := by
  rw [FastCecBlast.fastBlastPackedCecSized_eq] at hprob
  have hpw : BVProg.parseWords (unpackWordsLinear wordCount packed) = some e :=
    parsePackedWords_eq_parseWords hparse
  rcases hb : LeanQbe.T.Examples.Cec.blastWordsToCecProb
      (unpackWordsLinear wordCount packed) with _ | p
  · rw [hb] at hprob; cases hprob
  · rw [hb] at hprob
    simp only [Option.map_some, Option.some.injEq] at hprob
    obtain ⟨hpwf, hunsat⟩ := LeanQbe.T.Examples.Cec.blastWordsToCecProb_sound hpw hb
    have hsb0 : sb0.toList = LeanQbe.T.Examples.Cec.Seq.encodeCecProbOf p := by
      rw [← hprob]
      exact LeanQbe.T.Examples.Quartz.Backend.toList_encodeCecProbSized hpwf
    exact hunsat (LeanQbe.T.Examples.Native.CecProc.miterEquiv_of_cecPost_sized hpwf hsb0 hpost)

end BvDecideQbe.AriscaRunExecBridge
