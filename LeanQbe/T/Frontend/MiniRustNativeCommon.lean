/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas

/-!
# Arch-Free Native ABI, `QbeCallSpec` & `Realization` Helpers (`Frontend.MiniRustNativeCommon`)

Architecture-independent (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.{X64,AArch64}` imports, `<= std3`)
shared `NativeAbi` / `NativeDom` / `QbeCallSpec` constructors for binary-immediate and 16-byte
scratch-frame MiniRust procedures, plus generic `Realization` lifters shared across
`{Amd64,Arm64}/Examples/NativeMiniRust{,Spec}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustNativeCommon

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

@[expose] public section

/-- Native ABI for a 2-immediate `u64` entry point (`(a, b: u64) -> u64`). -/
def imm2Abi (a b : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm a, .imm b]

/-- Default arena domain for `imm2Abi a b`. -/
def imm2Dom (a b : UInt64) : NativeDom :=
  nativeArenaDom (imm2Abi a b)

/-- Native ABI for `(a, b: u64, framePtr)` with a single 16-byte scratch stack frame. -/
def scratch16Abi2 (a b : UInt64) : NativeAbi where
  args := #[.imm a, .imm b, .scratchPtr 0]
  scratch := #[16]
  outs := #[]

/-- Default arena domain for `scratch16Abi2 a b`. -/
def scratch16Dom2 (a b : UInt64) : NativeDom :=
  nativeArenaDom (scratch16Abi2 a b)

/-- Native ABI for `(a, b, c: u64, framePtr)` with a single 16-byte scratch stack frame. -/
def scratch16Abi3 (a b c : UInt64) : NativeAbi where
  args := #[.imm a, .imm b, .imm c, .scratchPtr 0]
  scratch := #[16]
  outs := #[]

/-- Default arena domain for `scratch16Abi3 a b c`. -/
def scratch16Dom3 (a b c : UInt64) : NativeDom :=
  nativeArenaDom (scratch16Abi3 a b c)

end

public section

/-- Construct `QbeCallSpec` for any leaf 2-immediate `u64` procedure returning `res`. -/
theorem qbeCallSpec_imm2 {u : QbeUnit} {sym : Sym} {body : Func [i64, i64] [i64]}
    (hmem : Fn.mk sym [i64, i64] [i64] body ∈ u.mod.fns)
    {a b : UInt64} {res : BitVec 64}
    (hwp : ∀ (m : Mem 64),
      Func.wp u.env body (a.toBitVec, b.toBitVec, ()) m
        (fun (r, ()) _ => r = res) (fun _ _ _ _ => False)) :
    QbeCallSpec u sym (imm2Abi a b) (imm2Dom a b) (fun _ obs => obs.rc = res) := by
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  exact wp_mono (e := body Val Cont (a.toBitVec, b.toBitVec, ()))
    (fun (r, ()) _ hr => ⟨#[], ArenaReadsOuts.empty, hr⟩)
    (fun _ _ _ _ hf => False.elim hf) m (hwp m)

private theorem unpack_scratch16_arena {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {m : Mem 64} (hscrMatch : ArenaMatchesScratch scrBufs #[16])
    (hscrNoWrap : ArenaNoWrap scrBufs) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ fp srest, scrBufs = (fp, List.replicate 16 0) :: srest ∧
      fp.toNat + 16 < 2 ^ 64 ∧
      (Eq ((List.replicate 16 0).At fp) ⋆ (arenaMem srest ⋆ arenaMem inBufs)) m := by
  obtain ⟨hscrLen, hscrGet⟩ := hscrMatch
  cases scrBufs with
  | nil => cases hscrLen
  | cons s0 srest =>
      rcases s0 with ⟨fp, bs⟩
      have hbs : bs = List.replicate 16 0 := hscrGet 0 Nat.zero_lt_one
      subst hbs
      have hfit : fp.toNat + 16 < 2 ^ 64 := by
        have h := hscrNoWrap (fp, List.replicate 16 0) (List.mem_cons_self ..)
        simpa only [List.length_replicate] using h
      have hmAt : (Eq ((List.replicate 16 0).At fp) ⋆ (arenaMem srest ⋆ arenaMem inBufs)) m := by
        rw [sep_comm] at hm
        simpa only [arenaMem, sep_assoc] using hm
      exact ⟨fp, srest, rfl, hfit, hmAt⟩

/-- Construct `QbeCallSpec` for a `(a, b: u64, framePtr)` procedure with 16-byte scratch frame. -/
theorem qbeCallSpec_scratch16_2 {u : QbeUnit} {sym : Sym} {body : Func [i64, i64, i64] [i64]}
    (hmem : Fn.mk sym [i64, i64, i64] [i64] body ∈ u.mod.fns)
    {a b : UInt64} {res : BitVec 64}
    (hwp : ∀ (fp : BitVec 64) (srest inBufs : List (BitVec 64 × List UInt8)) (m : Mem 64),
      fp.toNat + 16 < 2 ^ 64 →
      (Eq ((List.replicate 16 0).At fp) ⋆ (arenaMem srest ⋆ arenaMem inBufs)) m →
      Func.wp u.env body (a.toBitVec, b.toBitVec, fp, ()) m
        (fun (r, ()) _ => r = res) (fun _ _ _ _ => False)) :
    QbeCallSpec u sym (scratch16Abi2 a b) (scratch16Dom2 a b) (fun _ obs => obs.rc = res) := by
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro _ _ inBufs scrBufs _ hscrMatch _ hscrNoWrap m hm
  obtain ⟨fp, srest, rfl, hfit, hmAt⟩ := unpack_scratch16_arena hscrMatch hscrNoWrap hm
  exact wp_mono (e := body Val Cont (a.toBitVec, b.toBitVec, fp, ()))
    (fun (r, ()) _ hr => ⟨#[], ArenaReadsOuts.empty, hr⟩)
    (fun _ _ _ _ hf => False.elim hf) m (hwp fp srest inBufs m hfit hmAt)

/-- Construct `QbeCallSpec` for `(a, b, c: u64, framePtr)` with 16-byte scratch frame. -/
theorem qbeCallSpec_scratch16_3 {u : QbeUnit} {sym : Sym}
    {body : Func [i64, i64, i64, i64] [i64]}
    (hmem : Fn.mk sym [i64, i64, i64, i64] [i64] body ∈ u.mod.fns)
    {a b c : UInt64} {res : BitVec 64}
    (hwp : ∀ (fp : BitVec 64) (srest inBufs : List (BitVec 64 × List UInt8)) (m : Mem 64),
      fp.toNat + 16 < 2 ^ 64 →
      (Eq ((List.replicate 16 0).At fp) ⋆ (arenaMem srest ⋆ arenaMem inBufs)) m →
      Func.wp u.env body (a.toBitVec, b.toBitVec, c.toBitVec, fp, ()) m
        (fun (r, ()) _ => r = res) (fun _ _ _ _ => False)) :
    QbeCallSpec u sym (scratch16Abi3 a b c) (scratch16Dom3 a b c)
      (fun _ obs => obs.rc = res) := by
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro _ _ inBufs scrBufs _ hscrMatch _ hscrNoWrap m hm
  obtain ⟨fp, srest, rfl, hfit, hmAt⟩ := unpack_scratch16_arena hscrMatch hscrNoWrap hm
  exact wp_mono (e := body Val Cont (a.toBitVec, b.toBitVec, c.toBitVec, fp, ()))
    (fun (r, ()) _ hr => ⟨#[], ArenaReadsOuts.empty, hr⟩)
    (fun _ _ _ _ hf => False.elim hf) m (hwp fp srest inBufs m hfit hmAt)

/-- Lift a `NativeProc`'s `QbeCallSpec` through any arch `Realization` via `exported` reflection. -/
theorem Realization.spec_of_proc {sem : NativeSem} (P : NativeProc) (R : Realization sem P.unit)
    (hexp : exported P.fn R.exports = true := by rfl) :
    R.image.Spec sem P.dom P.fn P.abi P.post :=
  R.lift (mem_of_exported hexp) P.spec

/-- Lift non-vacuity (`consistent`) for `P` through any arch `Realization`. -/
theorem Realization.consistent_of_proc {sem : NativeSem} (P : NativeProc)
    (R : Realization sem P.unit) {ins : NativeInputs} (hdom : P.dom ins = true)
    (hexp : exported P.fn R.exports = true := by rfl) :
    ¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun _ _ => False) :=
  R.consistent (P := P) (mem_of_exported hexp) hdom

/-- Lift totality (`exists_returns`) for `P` through any arch `Realization`. -/
theorem Realization.exists_returns_of_proc {sem : NativeSem} (P : NativeProc)
    (R : Realization sem P.unit) {ins : NativeInputs} (hdom : P.dom ins = true)
    (hexp : exported P.fn R.exports = true := by rfl) :
    ∃ obs, R.image.Returns sem P.fn P.abi ins obs ∧ P.Returns ins obs ∧ P.post ins obs :=
  R.exists_returns (P := P) (mem_of_exported hexp) hdom

end

end LeanQbe.T.Frontend.MiniRustNativeCommon
