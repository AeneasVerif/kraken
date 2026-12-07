/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofs
public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.Linarith.Proc`: Arch-Free Verified Procedures & Soundness (`<= std3`)

Packages BOTH verified C0 modules as arch-free `QbeUnit`s + `NativeProc`s compatible with
BOTH `FastInterp` (`Pack64` + `LimbKernel` via `canon3BufAbi`) AND `LeanQbeNative` W^X JIT
(zero-copyback `lfkAbi`/`orderAbi` + `LeanQbe.Attest.runExec`):

1. **`lfkUnit` / `lfkProc` / `lfkCanon3Proc`**:
   - Verified `LFK1` Farkas checker (`i64`/`i128` fast path + `LcnfC0BigNum` fallback).
   - `lfk_unsat_sound` & `lfk_unsat_sound_fastinterp`: if `lfk_check_bytes` returns `1#64` on
     `prob` (denoted once linearly via `hypsHoldK ctx prob.n`) and opaque `cert` (`O(1)` sentinel),
     then `False` follows in every `[IntModule α] [LE α] [LT α] [LawfulOrderLT α] [IsPreorder α]
     [OrderedAdd α]`.
2. **`orderUnit` / `orderProc` / `orderCanon3Proc`**:
   - Verified direct C0 Bellman-Ford difference-logic negative-cycle solver (`ORD1`, no cert).
   - `order_neg_cycle_sound` & `order_neg_cycle_sound_fastinterp`: if `order_check_unsat_bytes`
     returns `1#64` on `prob` (denoted once linearly via `orderHypsHoldK ctx prob.n`), then `False`
     follows in every `[LE α] [LT α] [LawfulOrderLT α] [IsPreorder α] [Ring α] [OrderedRing α]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open Lean.Grind Lean.Grind.Linarith
open scoped LeanQbe.T.FC

/-! ## 1. Verified `QbeUnit`s & Interpreter Realizations -/

/-- Verified self-contained QBE unit for `LFK1` (`7` `LcnfC0BigNum` fns + `10` `lfk_*` fns). -/
@[expose] public def lfkUnit : QbeUnit := ⟨lfkModule, lfkEnv, lfkModule_ok⟩

/-- Certified interpreter realization of `lfkUnit`. -/
@[expose, interp_realization] public def lfkInterpReal : InterpRealization lfkUnit :=
  InterpRealization.ofUnit lfkUnit rfl

/-- Verified self-contained QBE unit for `ORD1` direct Bellman-Ford negative-cycle detection. -/
@[expose] public def orderUnit : QbeUnit := ⟨ordC0_module, orderEnv, orderModule_ok⟩

/-- Certified interpreter realization of `orderUnit`. -/
@[expose, interp_realization] public def orderInterpReal : InterpRealization orderUnit :=
  InterpRealization.ofUnit orderUnit rfl

/-! ## 2. ABIs, Domains & Postconditions -/

/-- Zero-copyback 6-argument ABI for `lfk_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
@[expose] public def lfkAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Length-only arena domain for `lfkAbi`. -/
@[expose] public def lfkDom (workLen : Nat) : NativeDom :=
  nativeArenaDom (lfkAbi workLen) maxNativeArenaBytes

/-- Length-only arena domain for `canon3BufAbi workLen` (for `FastInterp`). -/
@[expose] public def lfkCanon3Dom (workLen : Nat) : NativeDom :=
  nativeArenaDom (canon3BufAbi workLen) maxNativeArenaBytes

/-- Byte-level UNSAT postcondition for `lfk_check_bytes`. -/
@[expose] public def lfkPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → (h : 0 < ins.size) →
    ∃ pws : List (BitVec 64), bytes64 pws = ins[0] ∧ LfkUnsatWitness pws

/-- Zero-copyback 6-arg ABI for `order_check_unsat_bytes(prob, plen, aux, alen, work, wlen)`. -/
@[expose] public def orderAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Length-only arena domain for `orderAbi`. -/
@[expose] public def orderDom (workLen : Nat) : NativeDom :=
  nativeArenaDom (orderAbi workLen) maxNativeArenaBytes

/-- Length-only arena domain for `canon3BufAbi workLen` (for `FastInterp`). -/
@[expose] public def orderCanon3Dom (workLen : Nat) : NativeDom :=
  nativeArenaDom (canon3BufAbi workLen) maxNativeArenaBytes

/-- Byte-level UNSAT postcondition for `order_check_unsat_bytes`. -/
@[expose] public def orderPost : NativePost := fun ins obs =>
  obs.rc = 1#64 → (h : 0 < ins.size) →
    ∃ pws : List (BitVec 64), bytes64 pws = ins[0] ∧ OrderUnsatWitness pws

/-! ## 3. Shared `QbeCallSpec` Proofs (Both Zero-Output & `canon3BufAbi`) -/

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem arena_3buf_bytes {p0 p1 p2 : BitVec 64} {b0 b1 b2 : List UInt8}
    {inRest : List (BitVec 64 × List UInt8)} {m : Mem 64}
    (hm : (arenaMem ((p0, b0) :: (p1, b1) :: inRest) ⋆ arenaMem [(p2, b2)]) m) :
    (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ arenaMem inRest) m := by
  dsimp only [arenaMem] at hm
  rw [Std.ExtHashMap.sep_emp] at hm
  simp only [bytes]
  framecalc using hm

/-- Arch-free `QbeCallSpec` for `lfk_check_bytes` under zero-copyback `lfkAbi`. -/
public theorem lfk_callSpec (workLen : Nat) :
    QbeCallSpec lfkUnit "lfk_check_bytes" (lfkAbi workLen) (lfkDom workLen) lfkPost := by
  refine ⟨lfk_check_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [lfkUnit, lfkModule, lfkFns, lfkCore_fns, lfk_check_bytes, nativeSig,
      lfkAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (lfkAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (lfkAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := _root_.of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [lfkAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, lfkAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen1 : scrBufs.length = 1 := by simpa [lfkAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [lfkAbi, NativeAbi.ofArgs])
      simp [lfkAbi, NativeAbi.ofArgs] at this; rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    refine lfk_check_bytes_wp lfkEnv (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, arenaMem inRest, arena_3buf_bytes hm,
        toNat_ofNat_64 (n := b0.length) (by omega),
        toNat_ofNat_64 (n := b1.length) (by omega),
        toNat_ofNat_64 (n := b2.length) (by omega),
        by omega, by omega, by omega, fun rc wb' m' _ _ hrc =>
          ⟨#[], ArenaReadsOuts.empty, fun h1 _ => by rw [← hb0]; exact hrc h1⟩⟩
  · simp at hscrLen1

/-- Arch-free `QbeCallSpec` for `lfk_check_bytes` under `canon3BufAbi` (for `FastInterp`). -/
public theorem lfk_callSpec_canon3Buf (workLen : Nat) :
    QbeCallSpec lfkUnit "lfk_check_bytes"
      (canon3BufAbi workLen) (lfkCanon3Dom workLen) lfkPost := by
  refine ⟨lfk_check_bytes_body, ?_, ?_, fun _ h => h, ?_⟩
  · simp [lfkUnit, lfkModule, lfkFns, lfkCore_fns, lfk_check_bytes, nativeSig, canon3BufAbi]
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, canon3BufAbi]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (canon3BufAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (canon3BufAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := _root_.of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [canon3BufAbi, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, canon3BufAbi] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen1 : scrBufs.length = 1 := by simpa [canon3BufAbi] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [canon3BufAbi])
      simp [canon3BufAbi] at this; rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    refine lfk_check_bytes_wp lfkEnv (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, arenaMem inRest, arena_3buf_bytes hm,
        toNat_ofNat_64 (n := b0.length) (by omega),
        toNat_ofNat_64 (n := b1.length) (by omega),
        toNat_ofNat_64 (n := b2.length) (by omega),
        by omega, by omega, by omega, fun rc wb' m' hwb' hm' hrc => ?_⟩
    have hm_wb : (bytes p2 wb' ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m' := by
      simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hm'
      framecalc using hm'
    have hld := loadBytes_sep_At (a := p2) (bs := wb') (by omega) hm_wb
    rw [hwb', hb2] at hld
    have hro : ArenaReadsOuts m' [(p2, b2)] (canon3BufAbi workLen).outs #[wb'] :=
      ArenaReadsOuts.singleton (by simpa [canon3BufAbi, List.getD] using hld)
    exact ⟨#[wb'], hro, fun h1 _ => by rw [← hb0]; exact hrc h1⟩
  · simp at hscrLen1

/-- Arch-free `QbeCallSpec` for `order_check_unsat_bytes` under zero-copyback `orderAbi`. -/
public theorem order_callSpec (workLen : Nat) :
    QbeCallSpec orderUnit "order_check_unsat_bytes"
      (orderAbi workLen) (orderDom workLen) orderPost := by
  refine ⟨order_check_unsat_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [orderUnit, ordC0_module, ordC0_fns, order_check_unsat_bytes, nativeSig,
      orderAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (orderAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (orderAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := _root_.of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [orderAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, orderAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen1 : scrBufs.length = 1 := by simpa [orderAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [orderAbi, NativeAbi.ofArgs])
      simp [orderAbi, NativeAbi.ofArgs] at this; rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    refine order_check_unsat_bytes_wp orderEnv (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, arenaMem inRest, arena_3buf_bytes hm,
        toNat_ofNat_64 (n := b0.length) (by omega),
        toNat_ofNat_64 (n := b1.length) (by omega),
        toNat_ofNat_64 (n := b2.length) (by omega),
        by omega, by omega, by omega, fun rc wb' m' _ _ hrc =>
          ⟨#[], ArenaReadsOuts.empty, fun h1 _ => by rw [← hb0]; exact hrc h1⟩⟩
  · simp at hscrLen1

/-- Arch-free `QbeCallSpec` for `order_check_unsat_bytes` under `canon3BufAbi` (`FastInterp`). -/
public theorem order_callSpec_canon3Buf (workLen : Nat) :
    QbeCallSpec orderUnit "order_check_unsat_bytes"
      (canon3BufAbi workLen) (orderCanon3Dom workLen) orderPost := by
  refine ⟨order_check_unsat_bytes_body, ?_, ?_, fun _ h => h, ?_⟩
  · simp [orderUnit, ordC0_module, ordC0_fns, order_check_unsat_bytes, nativeSig, canon3BufAbi]
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, canon3BufAbi]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (canon3BufAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (canon3BufAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := _root_.of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [canon3BufAbi, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, canon3BufAbi] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen1 : scrBufs.length = 1 := by simpa [canon3BufAbi] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [canon3BufAbi])
      simp [canon3BufAbi] at this; rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    refine order_check_unsat_bytes_wp orderEnv (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, arenaMem inRest, arena_3buf_bytes hm,
        toNat_ofNat_64 (n := b0.length) (by omega),
        toNat_ofNat_64 (n := b1.length) (by omega),
        toNat_ofNat_64 (n := b2.length) (by omega),
        by omega, by omega, by omega, fun rc wb' m' hwb' hm' hrc => ?_⟩
    have hm_wb : (bytes p2 wb' ⋆ (bytes p0 b0 ⋆ bytes p1 b1 ⋆ arenaMem inRest)) m' := by
      simp only [evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hm'
      framecalc using hm'
    have hld := loadBytes_sep_At (a := p2) (bs := wb') (by omega) hm_wb
    rw [hwb', hb2] at hld
    have hro : ArenaReadsOuts m' [(p2, b2)] (canon3BufAbi workLen).outs #[wb'] :=
      ArenaReadsOuts.singleton (by simpa [canon3BufAbi, List.getD] using hld)
    exact ⟨#[wb'], hro, fun h1 _ => by rw [← hb0]; exact hrc h1⟩
  · simp at hscrLen1

/-! ## 4. Packaged `NativeProc`s -/

/-- Zero-copyback `NativeProc` for `lfk_check_bytes`. -/
@[expose] public def lfkProc (workLen : Nat) : NativeProc where
  unit := lfkUnit
  fn := "lfk_check_bytes"
  abi := lfkAbi workLen
  dom := lfkDom workLen
  post := lfkPost
  spec := lfk_callSpec workLen

/-- `canon3BufAbi`-compatible `NativeProc` for `lfk_check_bytes` (`FastInterp`). -/
@[expose] public def lfkCanon3Proc (workLen : Nat) : NativeProc where
  unit := lfkUnit
  fn := "lfk_check_bytes"
  abi := canon3BufAbi workLen
  dom := lfkCanon3Dom workLen
  post := lfkPost
  spec := lfk_callSpec_canon3Buf workLen

/-- Zero-copyback `NativeProc` for `order_check_unsat_bytes`. -/
@[expose] public def orderProc (workLen : Nat) : NativeProc where
  unit := orderUnit
  fn := "order_check_unsat_bytes"
  abi := orderAbi workLen
  dom := orderDom workLen
  post := orderPost
  spec := order_callSpec workLen

/-- `canon3BufAbi`-compatible `NativeProc` for `order_check_unsat_bytes` (`FastInterp`). -/
@[expose] public def orderCanon3Proc (workLen : Nat) : NativeProc where
  unit := orderUnit
  fn := "order_check_unsat_bytes"
  abi := canon3BufAbi workLen
  dom := orderCanon3Dom workLen
  post := orderPost
  spec := order_callSpec_canon3Buf workLen

/-! ## 5. Top-Level Kernel Soundness Theorems (`<= std3`) -/

/-- **Top-level `LFK1` Farkas soundness (`<= std3`)**:
If `lfk_check_bytes` returns `1#64` on `SizedBytes` problem `prob` and opaque `SizedBytes`
certificate `cert`, then `hypsHoldK ctx prob.n` implies `False` in every ordered `IntModule`. -/
public theorem lfk_unsat_sound {prob cert : SizedBytes} {rc : BitVec 64} {outs : NativeOutputs}
    (hpost : lfkPost (sizedInputs #[prob, cert]) ⟨rc, outs⟩)
    (hrc : rc = 1#64)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  obtain ⟨pws, hbytes, nVars, hyps, ws, endOff, hp2, hdec, hlen, hvars, hnn, hst, hzero⟩ :=
    hpost hrc (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hbytes
  rw [hypsHoldK_sized_eq ctx prob pws hbytes hp2 hdec] at hhyps
  exact farkas_unsat_sound ctx nVars hyps ws hlen hvars hnn hst hzero hhyps

/-- **Top-level `FastInterp` (`Pack64` + `LimbKernel`) `LFK1` soundness (`<= std3`)**:
Directly connects `runFastInterpPacked` on `lfkUnit` to `False` via `hypsHoldK`. -/
public theorem lfk_unsat_sound_fastinterp {workLen : Nat} {P : FastInterp.Prog}
    (hc : FastInterp.compile lfkUnit.mod = .ok P)
    (prob cert : SizedBytes)
    (hdom : lfkCanon3Dom workLen #[prob.toList, cert.toList] = true)
    (hFit : (ByteArray.mk prob.toList.toArray).size +
      (ByteArray.mk cert.toList.toArray).size + workLen < USize.size)
    (hrc :
      (let h := Spec6At.ofQbeCallSpec (lfk_callSpec_canon3Buf workLen)
       let V := Verified6.ofSpec lfkUnit.modOk rfl h.choose_spec.1 h.choose_spec.2 hc
       runFastInterpPacked V V.pack64
         ⟨prob.toList.toArray⟩ ⟨cert.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit).1 = 1)
    {α : Type} [IntModule α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsPreorder α] [OrderedAdd α]
    (ctx : Context α)
    (hhyps : hypsHoldK ctx prob.n) : False := by
  have hpost := runFastInterpPacked_qbeCallSpec_post (hext := rfl)
    (lfk_callSpec_canon3Buf workLen) hc
    ⟨prob.toList.toArray⟩ ⟨cert.toList.toArray⟩ hdom hFit
  have hrc64 :
      (let h := Spec6At.ofQbeCallSpec (lfk_callSpec_canon3Buf workLen)
       let V := Verified6.ofSpec lfkUnit.modOk rfl h.choose_spec.1 h.choose_spec.2 hc
       runFastInterpPacked V V.pack64
         ⟨prob.toList.toArray⟩ ⟨cert.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit).1.toBitVec =
        1#64 := by
    rw [hrc]; rfl
  exact lfk_unsat_sound (prob := prob) (cert := cert) (outs := _)
    (by simpa [sizedInputs] using hpost) hrc64 ctx hhyps

/-- **Top-level `ORD1` direct Bellman-Ford negative-cycle soundness (`<= std3`)**:
If `order_check_unsat_bytes` returns `1#64` on `SizedBytes` problem `prob` (no certificate!),
then `orderHypsHoldK ctx prob.n` implies `False` in every ordered ring (`Init.Grind.Order`). -/
public theorem order_neg_cycle_sound {prob aux : SizedBytes} {rc : BitVec 64} {outs : NativeOutputs}
    (hpost : orderPost (sizedInputs #[prob, aux]) ⟨rc, outs⟩)
    (hrc : rc = 1#64)
    {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α]
    [Ring α] [OrderedRing α]
    (ctx : Context α)
    (hhyps : orderHypsHoldK ctx prob.n) : False := by
  obtain ⟨pws, hbytes, nVars, nEdges, dist, hlen, hne, hvalid, hbound, hneg⟩ :=
    hpost hrc (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero] at hbytes
  rw [orderHypsHoldK_sized_eq ctx prob pws hbytes (by omega), hne] at hhyps
  exact bellman_ford_unsat_sound ctx nVars (decodeEdges pws 2 nEdges) dist
    hvalid hbound hneg hhyps

/-- **Top-level `FastInterp` (`Pack64`) `ORD1` direct solver soundness (`<= std3`)**:
Directly connects `runFastInterpPacked` on `orderUnit` to `False` via `orderHypsHoldK`. -/
public theorem order_neg_cycle_sound_fastinterp {workLen : Nat} {P : FastInterp.Prog}
    (hc : FastInterp.compile orderUnit.mod = .ok P)
    (prob aux : SizedBytes)
    (hdom : orderCanon3Dom workLen #[prob.toList, aux.toList] = true)
    (hFit : (ByteArray.mk prob.toList.toArray).size +
      (ByteArray.mk aux.toList.toArray).size + workLen < USize.size)
    (hrc :
      (let h := Spec6At.ofQbeCallSpec (order_callSpec_canon3Buf workLen)
       let V := Verified6.ofSpec orderUnit.modOk rfl h.choose_spec.1 h.choose_spec.2 hc
       runFastInterpPacked V V.pack64
         ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit).1 = 1)
    {α : Type} [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α]
    [Ring α] [OrderedRing α]
    (ctx : Context α)
    (hhyps : orderHypsHoldK ctx prob.n) : False := by
  have hpost := runFastInterpPacked_qbeCallSpec_post (hext := rfl)
    (order_callSpec_canon3Buf workLen) hc
    ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ hdom hFit
  have hrc64 :
      (let h := Spec6At.ofQbeCallSpec (order_callSpec_canon3Buf workLen)
       let V := Verified6.ofSpec orderUnit.modOk rfl h.choose_spec.1 h.choose_spec.2 hc
       runFastInterpPacked V V.pack64
         ⟨prob.toList.toArray⟩ ⟨aux.toList.toArray⟩ workLen ⟨rfl, hdom⟩ hFit).1.toBitVec =
        1#64 := by
    rw [hrc]; rfl
  exact order_neg_cycle_sound (prob := prob) (aux := aux) (outs := _)
    (by simpa [sizedInputs] using hpost) hrc64 ctx hhyps

/-! ## 6. Domain Decidability Helpers -/

/-- Decidable domain witness helper for `lfkCanon3Dom`. -/
public theorem lfkCanon3Dom_of_le {w : Nat} {a b : List UInt8}
    (h : a.length + b.length + w ≤ maxNativeArenaBytes) :
    lfkCanon3Dom w #[a, b] = true := by
  simp only [lfkCanon3Dom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, canon3BufAbi], ?_⟩
  simp only [canon3BufAbi, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; omega

/-- Decidable domain witness helper for `orderCanon3Dom`. -/
public theorem orderCanon3Dom_of_le {w : Nat} {a b : List UInt8}
    (h : a.length + b.length + w ≤ maxNativeArenaBytes) :
    orderCanon3Dom w #[a, b] = true := by
  simp only [orderCanon3Dom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, canon3BufAbi], ?_⟩
  simp only [canon3BufAbi, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; omega

/-- Recommended scratch buffer size (in bytes) for `lfk_check_bytes`. -/
@[expose] public def lfkWorkBytes (nVars : Nat) (maxLimbs : Nat := 1) : Nat :=
  let accCap := max 4 (maxLimbs + 2)
  8 * (2 * nVars * accCap + 2 * nVars + 2 + 2 * accCap)

/-- Recommended scratch buffer size (in bytes) for `order_check_unsat_bytes`. -/
@[expose] public def orderWorkBytes (nVars : Nat) : Nat :=
  8 * nVars

end LeanQbe.T.Examples.GrindCheckers.Linarith
