/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Native.BvWordsEncode
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas

/-!
# Arch-Free Verified `bv_solve_bytes` Procedure (`LeanQbe.T.Examples.Native.BvSolve`)

Portable, ISA-free (`0` Amd64 / Arm64 imports, `0` Kissat `Build` imports, `<= std3`)
QBE-IR `BVP1` bitblast + Kissat UNSAT solver packaged as a `QbeUnit` and `NativeProc`:
- `bvSolveUnit`: verified `518`-function `QbeUnit` (`bitblastPlanLinkedModOfPkg` over
  `kissatUnsatPkg` + `fullPlan`, `0` externs, `0` exits).
- `bvSolveAbi`, `bvSolveDom`, `bvSolvePost`: byte-buffer C ABI (`abi.outs := #[]`),
  length-only domain, and UNSAT soundness postcondition (`rc = 20 → prog.Unsat`).
- `bvSolve_callSpec`, `bvSolveProc`: proved once at the QBE-IR level for every scratch length
  `workLen` and `fuel`, shared by both x86-64 and AArch64 realizations.
- `bvWordsEncodeSplit`, `unsat_of_bv_solve_sizedBytes`: `O(m log m)` balanced divide-and-conquer
  word-stream encoding bridge avoiding `O(len^2)` `decodeBytesAux` kernel evaluation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.BvSolve

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge

private theorem kissatModule_bitblastModule_disj_bool :
    (kissatUnsatPkg.mod.fns.map Fn.name).all
      (fun s => !(bitblastModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

public theorem kissatModule_bitblastModule_disj :
    ∀ s ∈ kissatUnsatPkg.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
  intro s hs hbb
  have h1 := List.all_eq_true.mp kissatModule_bitblastModule_disj_bool s hs
  rw [List.contains_iff_mem.mpr hbb] at h1
  cases h1

/-- Verified QBE unit for linked `Kissat + Bitblast` (`518` fns, `0` externs, `0` exits). -/
@[expose] public def bvSolveUnit : QbeUnit where
  mod := bitblastPlanLinkedModOfPkg kissatUnsatPkg fullPlan
  env := bitblastLinkedEnvOfPkg kissatUnsatPkg
  modOk := bitblastPlanLinkedEnv_moduleOk kissatUnsatPkg fullPlan rfl rfl rfl
    kissatModule_bitblastModule_disj

/-- Byte-buffer C ABI for `bv_solve_bytes(prog_ptr, prog_len, work_ptr, work_cap, fuel)`
with zero-initialized mutable scratch `#[workLen]` and `outs := #[]`. -/
@[expose] public def bvSolveAbi (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm fuel.toUInt64]
    #[workLen]

/-- Decidable input domain for `bv_solve_bytes` (`prog` bytes + scratch `≤ 2^40` B). -/
@[expose] public def bvSolveDom (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    NativeDom :=
  nativeArenaDom (bvSolveAbi workLen fuel) maxNativeArenaBytes

/-- Soundness postcondition: `rc = 20` certifies `ins[0]` parses as a `BVP1` UNSAT formula. -/
@[expose] public def bvSolvePost : NativePost := fun ins obs =>
  obs.rc = 20#64 → (h : 0 < ins.size) →
    ∀ prog : BVLogicalExpr, BVProg.parse ins[0] = some prog → prog.Unsat

/-- Arch-free `QbeCallSpec` proof for `bv_solve_bytes` at any `workLen` and `fuel`. -/
public theorem bvSolve_callSpec (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    QbeCallSpec bvSolveUnit "bv_solve_bytes" (bvSolveAbi workLen fuel)
      (bvSolveDom workLen fuel) bvSolvePost := by
  refine ⟨LeanQbe.T.Examples.Bitblast.Src.Driver.bv_solve_bytes_body,
    bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (bvSolveAbi workLen fuel).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (bvSolveAbi workLen fuel).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (bvSolveAbi workLen fuel).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, bvSolveAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    simpa [bvSolveAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  · rcases scrBufs with _ | ⟨⟨p1, b1⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnws (p1, b1) (by simp)
        have hplen : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hwlen : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hm' : (bytes p0 b0 ⋆ region p1 (BitVec.ofNat 64 b1.length).toNat ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hreg : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) m :=
            sep_mono_r (fun _ hf => ⟨b1, rfl, hf.symm⟩) hm
          have hassoc : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) =
              (bytes p0 b0 ⋆ region p1 b1.length ⋆ arenaMem inRest) := by
            rw [sep_assoc (Eq (b0.At p0)), sep_comm (arenaMem inRest) (region p1 b1.length)]
            simp only [bytes, sep_assoc]
          rw [hwlen]; exact sep_cast hreg hassoc
        obtain ⟨pre, post, hsplit⟩ :=
          List.append_of_mem (bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan)
        exact (bvSolveUnit.modOk.fnsOk pre
          LeanQbe.T.Examples.Bitblast.Proofs.Full.bvSolveBytesFn post hsplit).2.2 _ m _ _
          (bitblastLinked_bvSolveBytesSpec kissatUnsatPkg
            ⟨b0, arenaMem inRest, hplen, hm', fun r m' _ hunsat _ =>
              ⟨#[], ArenaReadsOuts.empty, fun h20 hpos => by
                have hb0 : b0 = ins[0] := hinEq 0 hpos
                rw [← hb0]; exact hunsat h20⟩⟩)
      · simp at hscrLen1

/-- Arch-free `NativeProc` for `bv_solve_bytes` with `workLen` and `fuel`. -/
@[expose] public def bvSolveProc (workLen : Nat := 262144) (fuel : Nat := 15000000) :
    NativeProc where
  unit := bvSolveUnit
  fn := "bv_solve_bytes"
  abi := bvSolveAbi workLen fuel
  dom := bvSolveDom workLen fuel
  post := bvSolvePost
  spec := bvSolve_callSpec workLen fuel

/-- Domain validity helper for single-buffer `BVP1` inputs within `maxNativeArenaBytes`. -/
public theorem bvSolveDom_of_len_le {w fuel : Nat} {a : List UInt8}
    (hle : a.length + w ≤ maxNativeArenaBytes) :
    bvSolveDom w fuel #[a] = true := by
  simp only [bvSolveDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, bvSolveAbi, NativeAbi.ofArgs],
    ?_⟩
  simp only [bvSolveAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-! ## `O(m log m)` Balanced-Split `BVP1` Word Encoding Bridge -/

/-- Balanced divide-and-conquer little-endian encoding of a 32-bit word stream (`O(m log m)`
shifts and adds, zero bignum division). -/
public abbrev bvWordsBodyEncode : List Nat → Nat → Nat :=
  BvWordsEncode.bvWordsBodyEncode

/-- Sentineled `BVP1` word-stream literal (`bvWordsBodyEncode ws ws.length + 2 ^ (32 * ws.length)`).
-/
public abbrev bvWordsEncodeSplit : List Nat → Nat :=
  BvWordsEncode.bvWordsEncodeSplit

/-- `bvWordsBodyEncode` matches `littleEndian (BVProg.wordsToBytesLE ws)` for any fuel. -/
public theorem bvWordsBodyEncode_eq (ws : List Nat) (fuel : Nat)
    (h : ∀ w ∈ ws, w < BVProg.u32Bound) :
    bvWordsBodyEncode ws fuel = littleEndian (BVProg.wordsToBytesLE ws) := by
  rw [← BVProgInit.wordsToBytesLE_eq]
  exact BvWordsEncode.bvWordsBodyEncode_eq ws fuel h

/-- `bvWordsEncodeSplit` equals `encodeBytes (BVProg.wordsToBytesLE ws)`. -/
public theorem bvWordsEncodeSplit_eq (ws : List Nat) (h : ∀ w ∈ ws, w < BVProg.u32Bound) :
    bvWordsEncodeSplit ws = encodeBytes (BVProg.wordsToBytesLE ws) := by
  rw [← BVProgInit.wordsToBytesLE_eq]
  exact BvWordsEncode.bvWordsEncodeSplit_eq ws h

/-- Top-level `O(m log m)` UNSAT consumer bridge from `bvSolvePost` + `BVProg.parseWords` +
`bvWordsEncodeSplit`. -/
public theorem unsat_of_bv_solve_sizedBytes
    (ws : List Nat) (e : BVLogicalExpr) (n : Nat)
    (obsPost : bvSolvePost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, sizedOutputs #[]⟩)
    (hparse : BVProg.parseWords ws = some e)
    (hnat : bvWordsEncodeSplit ws = n) :
    e.Unsat := by
  rw [BVProgInit.parseWords_eq] at hparse
  cases h0 : BVProgInit.parseWords ws with
  | none => simp [h0] at hparse
  | some e0 =>
    simp only [h0, Option.map_some, Option.some.injEq] at hparse
    subst hparse
    have hpos : 0 < (sizedInputs #[⟨4 * ws.length, n⟩]).size := by simp [sizedInputs]
    have hin0 := BvWordsEncode.sizedInputs_wordsToBytesLE ws n
      (BvWordsEncode.parseWords_allU32 h0) hnat hpos
    have hparseStd : BVProg.parse (BVProg.wordsToBytesLE ws) = some e0.toStd := by
      rw [← BVProgInit.wordsToBytesLE_eq, BVProgInit.parse_eq,
        BvWordsEncode.parseInit_wordsToBytesLE h0]
      rfl
    exact obsPost rfl hpos e0.toStd (by rw [hin0, BVProgInit.wordsToBytesLE_eq]; exact hparseStd)

end LeanQbe.T.Examples.Native.BvSolve
