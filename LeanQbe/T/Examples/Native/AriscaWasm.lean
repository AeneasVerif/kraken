/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Bitblast.Ref.BVProgInit
public import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
public import LeanQbe.T.Examples.Native.BvWordsEncode
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Verified ARiSCA + Wasm Solver Native Procedure (`LeanQbe.T.Examples.Native.AriscaWasm`)

Portable, ISA-free (`0` `Kissat` imports, `0` `Amd64`/`Arm64`/`Kraken` imports, `<= std3`)
closed `BVP1` bitblast + ARiSCA + Wasm guest solver packaged as a `QbeUnit` and `NativeProc`,
parameterized over ANY validated `pkg : AriscaWasmGuestPkg`:
- `ariscaWasmUnit pkg`: closed `QbeUnit` (`baClosedMod pkg`, `baClosedEnv pkg`,
  `baClosedMod_ok pkg`, `externs = []`, `exits = []`).
- `ariscaWasmAbi wmemCap workCap`, `ariscaWasmDom wmemCap workCap`: 6-arg native ABI
  `#[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]` with mutable
  zeroed scratch `#[wmemCap, workCap]` (`outs := #[]`). Includes Tier 0 (`2 MiB / 64 KiB`), Tier 1
  (`64 MiB / 16 MiB`), Tier 2 (`512 MiB / 512 MiB`), and Tier 3 (`1024 MiB / 1024 MiB`) presets.
- `ariscaWasmPost`: strictly `Init`-only UNSAT postcondition over `BVProgInit` so
  `#assert_std3 ariscaWasmPost` passes with zero `Std.*` `@[implemented_by]` leakage.
- `ariscaWasm_callSpec` & `ariscaWasmProc`: proved once at the QBE-IR level for every `(wmemCap,
  workCap)`.
- `bvWordsEncodeSplit`, `unsat_of_arisca_wasm_init_sizedBytes` (`#assert_std3`-clean), and
  `unsat_of_arisca_wasm_sizedBytes` (`Std.Tactic.BVDecide.BVLogicalExpr.Unsat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasm

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-! ## 1. Closed `QbeUnit`, Multi-Tier Native ABI, Domain & `Init`-Only Postcondition -/

/-- Closed verified `QbeUnit` composing `pkg.topoMod` (`externs = []`) + `baNativeHostMod`
(`externs = [wasmGuestExtern]`), yielding `0` externs and `0` exits. -/
@[expose] public def ariscaWasmUnit (pkg : AriscaWasmGuestPkg) : QbeUnit where
  mod := baClosedMod pkg
  env := baClosedEnv pkg
  modOk := baClosedMod_ok pkg

/-- Byte-buffer C ABI for `bv_solve_bytes_arisca_native(prog_ptr, prog_len, wmem_ptr, wmem_cap,
work_ptr, work_cap)` with zero-initialized scratch `#[wmemCap, workCap]` and `outs := #[]`. -/
@[expose] public def ariscaWasmAbi (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[wmemCap, workCap]

/-- Tier-0 `.interp` smoke capacities (`2 MiB` Wasm mem, `64 KiB` work buffer). -/
@[expose] public def tier0WmemCap : Nat := 0x200000
@[expose] public def tier0WorkCap : Nat := 0x10000

/-- Tier-1 capacities (`64 MiB` Wasm mem, `16 MiB` work buffer). -/
@[expose] public def tier1WmemCap : Nat := 0x4000000
@[expose] public def tier1WorkCap : Nat := 0x1000000

/-- Tier-2 capacities (`512 MiB` Wasm mem, `512 MiB` work buffer). -/
@[expose] public def tier2WmemCap : Nat := 0x20000000
@[expose] public def tier2WorkCap : Nat := 0x20000000

/-- Tier-3 capacities (`1024 MiB` Wasm mem, `1024 MiB` work buffer). -/
@[expose] public def tier3WmemCap : Nat := 0x40000000
@[expose] public def tier3WorkCap : Nat := 0x40000000

/-- Decidable input domain for `bv_solve_bytes_arisca_native` (`prog` + scratch `≤ 2^40` B). -/
@[expose] public def ariscaWasmDom (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    NativeDom :=
  nativeArenaDom (ariscaWasmAbi wmemCap workCap) maxNativeArenaBytes

/-- Strictly `Init`-only UNSAT postcondition over `BVProgInit` (`0` `Std.*` deps,
`#assert_std3`-clean). -/
@[expose] public def ariscaWasmPost : NativePost := fun ins obs =>
  obs.rc = 20#64 → (h : 0 < ins.size) →
    ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse ins[0] = some prog → prog.Unsat

private theorem bvSolveBytesAriscaNativeFn_mem_closed (pkg : AriscaWasmGuestPkg) :
    bvSolveBytesAriscaNativeFn ∈ (ariscaWasmUnit pkg).mod.fns :=
  List.mem_append_right _ bvSolveBytesAriscaNativeFn_mem

private theorem arenaMem_two_scr {p0 p1 p2 : BitVec 64} {b0 b1 b2 : List UInt8}
    {inRest : List (BitVec 64 × List UInt8)} {m : Mem 64}
    (h1 : (BitVec.ofNat 64 b1.length).toNat = b1.length)
    (h2 : (BitVec.ofNat 64 b2.length).toNat = b2.length)
    (hm : (arenaMem ((p0, b0) :: inRest) ⋆ arenaMem [(p1, b1), (p2, b2)]) m) :
    (bytes p0 b0 ⋆ region p1 (BitVec.ofNat 64 b1.length).toNat ⋆
      region p2 (BitVec.ofNat 64 b2.length).toNat ⋆ arenaMem inRest) m := by
  dsimp only [arenaMem] at hm
  rw [Std.ExtHashMap.sep_emp] at hm
  have hr : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆
      (region p1 b1.length ⋆ region p2 b2.length)) m :=
    sep_mono_r (sep_mono2 (fun _ hf => ⟨b1, rfl, hf.symm⟩) (fun _ hf => ⟨b2, rfl, hf.symm⟩)) hm
  have hassoc : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆
      (region p1 b1.length ⋆ region p2 b2.length)) =
      (bytes p0 b0 ⋆ region p1 b1.length ⋆ region p2 b2.length ⋆ arenaMem inRest) := by
    simp only [bytes]; ac_rfl
  rw [h1, h2]
  exact sep_cast hr hassoc

/-- Arch-free `QbeCallSpec` proof for `bv_solve_bytes_arisca_native` at any `(wmemCap, workCap)`.
-/
public theorem ariscaWasm_callSpec (pkg : AriscaWasmGuestPkg)
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    QbeCallSpec (ariscaWasmUnit pkg) "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi wmemCap workCap) (ariscaWasmDom wmemCap workCap) ariscaWasmPost := by
  refine ⟨bv_solve_bytes_arisca_native_body, bvSolveBytesAriscaNativeFn_mem_closed pkg,
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (ariscaWasmAbi wmemCap workCap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        (ariscaWasmAbi wmemCap workCap).scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true :=
    hdom
  have hwfAbi : (ariscaWasmAbi wmemCap workCap).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, ariscaWasmAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen2 : scrBufs.length = 2 := by
    simpa [ariscaWasmAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  · rcases scrBufs with _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, scrRest⟩⟩
    · simp at hscrLen2
    · simp at hscrLen2
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnws (p1, b1) (by simp)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
        have hplen : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hw1len : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hw2len : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hm' := arenaMem_two_scr hw1len hw2len hm
        obtain ⟨pre, post, hsplit⟩ :=
          List.append_of_mem (bvSolveBytesAriscaNativeFn_mem_closed pkg)
        refine ((ariscaWasmUnit pkg).modOk.fnsOk pre bvSolveBytesAriscaNativeFn post hsplit).2.2
          _ m _ _ ?_
        exact baClosedEnv_bvSolveBytesAriscaNative_of_spec pkg
          ⟨b0, arenaMem inRest, hplen, hm', fun ret m' h20 _ =>
            ⟨#[], ArenaReadsOuts.empty, fun h20' hpos => by
              have hb0 : b0 = ins[0] := hinEq 0 hpos
              rw [← hb0]
              exact BVProgInit.unsat_init_of_std (h20 h20')⟩⟩
      · simp at hscrLen2

/-- Arch-free `NativeProc` for `bv_solve_bytes_arisca_native` over `pkg`, `wmemCap`, and `workCap`.
-/
@[expose] public def ariscaWasmProc (pkg : AriscaWasmGuestPkg)
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) : NativeProc where
  unit := ariscaWasmUnit pkg
  fn := "bv_solve_bytes_arisca_native"
  abi := ariscaWasmAbi wmemCap workCap
  dom := ariscaWasmDom wmemCap workCap
  post := ariscaWasmPost
  spec := ariscaWasm_callSpec pkg wmemCap workCap

@[expose] public def ariscaWasmProcTier0 (pkg : AriscaWasmGuestPkg) : NativeProc :=
  ariscaWasmProc pkg tier0WmemCap tier0WorkCap

@[expose] public def ariscaWasmProcTier1 (pkg : AriscaWasmGuestPkg) : NativeProc :=
  ariscaWasmProc pkg tier1WmemCap tier1WorkCap

@[expose] public def ariscaWasmProcTier2 (pkg : AriscaWasmGuestPkg) : NativeProc :=
  ariscaWasmProc pkg tier2WmemCap tier2WorkCap

@[expose] public def ariscaWasmProcTier3 (pkg : AriscaWasmGuestPkg) : NativeProc :=
  ariscaWasmProc pkg tier3WmemCap tier3WorkCap

/-- Pure `Init`-only domain validity helper for single-buffer `BVP1` inputs within
`maxNativeArenaBytes` (`#assert_std3`-clean). -/
public theorem ariscaWasmDom_of_len_le {wmemCap workCap : Nat} {a : List UInt8}
    (hle : a.length + (wmemCap + workCap) ≤ maxNativeArenaBytes) :
    ariscaWasmDom wmemCap workCap #[a] = true := by
  simp only [ariscaWasmDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, ariscaWasmAbi,
      NativeAbi.ofArgs], ?_⟩
  simp only [ariscaWasmAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-! ## 2. `Init`-Only Balanced-Split `BVP1` Word Encoding & `BVDecide` UNSAT Bridges -/

/-- Balanced divide-and-conquer little-endian encoding of a 32-bit word stream (`Init`-only). -/
public abbrev bvWordsBodyEncode : List Nat → Nat → Nat :=
  BvWordsEncode.bvWordsBodyEncode

/-- Sentineled `BVP1` word-stream literal (`Init`-only, `#assert_std3`-clean). -/
public abbrev bvWordsEncodeSplit : List Nat → Nat :=
  BvWordsEncode.bvWordsEncodeSplit

/-- `bvWordsBodyEncode` matches `littleEndian (BVProgInit.wordsToBytesLE ws)` for any fuel
(`#assert_std3`-clean). -/
public theorem bvWordsBodyEncode_eq (ws : List Nat) (fuel : Nat)
    (h : ∀ w ∈ ws, w < BVProgInit.u32Bound) :
    bvWordsBodyEncode ws fuel = littleEndian (BVProgInit.wordsToBytesLE ws) :=
  BvWordsEncode.bvWordsBodyEncode_eq ws fuel h

/-- `bvWordsEncodeSplit` equals `encodeBytes (BVProgInit.wordsToBytesLE ws)`
(`#assert_std3`-clean). -/
public theorem bvWordsEncodeSplit_eq (ws : List Nat)
    (h : ∀ w ∈ ws, w < BVProgInit.u32Bound) :
    bvWordsEncodeSplit ws = encodeBytes (BVProgInit.wordsToBytesLE ws) :=
  BvWordsEncode.bvWordsEncodeSplit_eq ws h

/-- Strictly `Init`-only consumer bridge from `ariscaWasmPost` + `BVProgInit.parseWords` +
`bvWordsEncodeSplit` (`#assert_std3`-clean). -/
public theorem unsat_of_arisca_wasm_init_sizedBytes
    (ws : List Nat) (e : BVProgInit.BVLogicalExpr) (n : Nat)
    (obsPost : ariscaWasmPost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, sizedOutputs #[]⟩)
    (hparse : BVProgInit.parseWords ws = some e)
    (hnat : bvWordsEncodeSplit ws = n) :
    e.Unsat := by
  have hpos : 0 < (sizedInputs #[⟨4 * ws.length, n⟩]).size := by simp [sizedInputs]
  have hin0 := BvWordsEncode.sizedInputs_wordsToBytesLE ws n
    (BvWordsEncode.parseWords_allU32 hparse) hnat hpos
  exact obsPost rfl hpos e (by rw [hin0]; exact BvWordsEncode.parseInit_wordsToBytesLE hparse)

/-- Downstream `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` extractor from `ariscaWasmPost` +
`BVProg.parseWords` + `bvWordsEncodeSplit`. -/
public theorem unsat_of_arisca_wasm_sizedBytes
    (ws : List Nat) (e : Std.Tactic.BVDecide.BVLogicalExpr) (n : Nat)
    (obsPost : ariscaWasmPost (sizedInputs #[⟨4 * ws.length, n⟩]) ⟨20#64, sizedOutputs #[]⟩)
    (hparse : BVProg.parseWords ws = some e)
    (hnat : bvWordsEncodeSplit ws = n) :
    e.Unsat := by
  rw [BVProgInit.parseWords_eq] at hparse
  cases h0 : BVProgInit.parseWords ws with
  | none => simp [h0] at hparse
  | some e0 =>
    simp only [h0, Option.map_some, Option.some.injEq] at hparse
    subst hparse
    exact (BVProgInit.bvLogicalExpr_unsat_iff_toStd e0).mp
      (unsat_of_arisca_wasm_init_sizedBytes ws e0 n obsPost h0 hnat)

end LeanQbe.T.Examples.Native.AriscaWasm
