/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
public import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.Linarith.ProcFi`: `FastInterp` (`canon3BufAbi`) Bridges for `LFK1` & `ORD1`

Separates the `canon3BufAbi` specs and `FastInterp` (`Pack64` + `LimbKernel`) execution bridges
(`lfk_unsat_sound_fastinterp`, `order_neg_cycle_sound_fastinterp`) from
`GrindCheckers.Linarith.Proc` so native ISA realizations (`NativeGrindLinarith`) and
`LeanQbeAmd64{,Core}` stay free of `FastInterp` dependencies.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open Lean.Grind Lean.Grind.Linarith
open scoped LeanQbe.T.FC

/-- Length-only arena domain for `canon3BufAbi workLen` (for `FastInterp`). -/
@[expose] public def lfkCanon3Dom (workLen : Nat) : NativeDom :=
  nativeArenaDom (canon3BufAbi workLen) maxNativeArenaBytes

/-- Length-only arena domain for `canon3BufAbi workLen` (for `FastInterp`). -/
@[expose] public def orderCanon3Dom (workLen : Nat) : NativeDom :=
  nativeArenaDom (canon3BufAbi workLen) maxNativeArenaBytes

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

/-- `canon3BufAbi`-compatible `NativeProc` for `lfk_check_bytes` (`FastInterp`). -/
@[expose] public def lfkCanon3Proc (workLen : Nat) : NativeProc where
  unit := lfkUnit
  fn := "lfk_check_bytes"
  abi := canon3BufAbi workLen
  dom := lfkCanon3Dom workLen
  post := lfkPost
  spec := lfk_callSpec_canon3Buf workLen

/-- `canon3BufAbi`-compatible `NativeProc` for `order_check_unsat_bytes` (`FastInterp`). -/
@[expose] public def orderCanon3Proc (workLen : Nat) : NativeProc where
  unit := orderUnit
  fn := "order_check_unsat_bytes"
  abi := canon3BufAbi workLen
  dom := orderCanon3Dom workLen
  post := orderPost
  spec := order_callSpec_canon3Buf workLen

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

end LeanQbe.T.Examples.GrindCheckers.Linarith
