/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.IrPrepassLemmas
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Notation
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp Slot Allocation Core Differential & Synergy Tests (`SlotAlloc.Core`)

Sharded from `FastInterpSlotAllocTest` (Sections 1, 2, 3, & 3b): `collatzFiMod`, multi-fn
`scaleMod`, `zext`-elimination + `ld4x`/`incjlt` synergy checks (`zextLoopMod`, `zextBlockProg`),
and hot-loop low-slot (`0..4` / `0..7`) packing regression tests (`hotConstNoStealProg`) with
0 Kissat imports.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.SlotAlloc.Core

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Native.Collatz

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def sumSlots (P : Prog) : Nat :=
  P.fns.foldl (fun s fn => s + fn.numSlots.toNat) 0

private def countMov (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .mov .. => c + 1 | _ => c) 0

private def countZext (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .zext .. => c + 1 | _ => c) 0

private def countIncJlt (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .incjlt .. => c + 1 | _ => c) 0

private def countLd4x (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .ld4x .. => c + 1 | _ => c) 0

private def instrAllSlots (fns : Array FnInfo) (fn : FnInfo) (ins : Instr) : List Nat :=
  let uses := instrUses fns fn ins
  let d0 := match instrDef0? ins with | some s => [s.toNat] | none => []
  let d1 := match instrDef1? ins with | some s => [s.toNat] | none => []
  let cret := match ins with
    | .call fnIdx _ retBase =>
      match fns[fnIdx.toNat]? with
      | some c => (List.range c.retCount.toNat).map (retBase.toNat + ·)
      | none => []
    | _ => []
  uses ++ d0 ++ d1 ++ cret

/-- Loop-weighted operand slot coverage `(lt5, lt6, lt8, total)` across all functions in `P`. -/
private def weightedSlotCoverage (P : Prog) : Nat × Nat × Nat × Nat := Id.run do
  let mut w5 := 0
  let mut w6 := 0
  let mut w8 := 0
  let mut wt := 0
  for fi in [:P.fns.size] do
    let fn := P.fns[fi]!
    let sl := extractSlice P.code fn
    let pws := computePcWeights fn.entry.toNat sl
    for k in [:sl.size] do
      let w := pws.getD k 1
      for s in instrAllSlots P.fns fn sl[k]! do
        wt := wt + w
        if s < 5 then w5 := w5 + w
        if s < 6 then w6 := w6 + w
        if s < 8 then w8 := w8 + w
  return (w5, w6, w8, wt)

/-! ## 1. Differential `collatzFiMod`: Raw vs `slotAlloc` vs `slotAlloc.fuse` -/

private def collatzFiFn : Fn :=
  tqbe $collatz_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %r =l call $collatz_check(%len1, %len2)
    ret %r
  }

private def collatzFiExtern : Extern :=
  ⟨"collatz_check", [i64, i64], [i64]⟩

private def collatzFiMod : Module :=
  linkEntry collatzMod collatzFiFn collatzFiExtern

private def collatzFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (_, len1, _, len2, _, _, ()) m Q _ =>
    ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne len2.toNat len1.toNat) → Q (rc, ()) m

private def collatzFiEnv : Env :=
  linkEntryEnv collatzMod collatzEnv collatzFiFn collatzFiExtern collatzFiSpec

private theorem collatzFi_wf : collatzFiFn.Wf := by t_wf_reify

private theorem collatzFi_callsOk : collatzFiFn.callsOk [collatzFiExtern.sig] [] := by
  dsimp only [Fn.callsOk, collatzFiFn, Expr.callsOk, Tup.units]
  simp [collatzFiExtern, Extern.sig]

private theorem collatzFi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      collatzEnv "collatz_check" [i64, i64] [i64] xs m Q X →
      Γ "collatz_check" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, collatzFiSpec xs m Q X → Func.wp Γ collatzFiFn.body xs m Q X := by
  rintro ⟨_, len1, _, len2, _, _, ⟨⟩⟩ m Q X hQ
  unfold Func.wp collatzFiFn
  c0_hstraight
  refine ⟨fun rs m' =>
      m' = m ∧ (rs.1 = 1#64 → collatzReachesOne len2.toNat len1.toNat),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · change Γ "collatz_check" [i64, i64] [i64] (len1, len2, ()) m _ X
    exact hExt (len1, len2, ()) m _ X (fun rc h => ⟨rfl, h⟩)
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨rfl, h⟩
    c0_hstraight
    exact hQ rc h

private theorem collatzFiMod_ok : ModuleOk collatzFiEnv collatzFiMod := by
  refine moduleOk_linkEntry collatzMod_ok rfl
    (by simp [collatzFiFn, collatzMod, collatzCheckFn, Module.names])
    (by simp [collatzMod, collatzCheckFn, collatzFiExtern, Module.sigs, Fn.sig, Extern.sig])
    collatzFi_wf collatzFi_callsOk ?_
  refine collatzFi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext collatzFiFn collatzFiExtern collatzFiSpec _ xs m Q X hsp

private theorem collatzFi_spec6At :
    Spec6At collatzFiEnv collatzFiMod collatzFiFn (fun _ _ _ => True)
      (fun bs1 bs2 _ rc _ => rc = 1#64 → collatzReachesOne bs2.length bs1.length) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : collatzFiFn ∈ collatzFiMod.fns :=
    entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern
  refine collatzFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      linkEntryEnv_entry (fun rc h => ?_)⟩
  have hl1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change rc = 1#64 → collatzReachesOne (BitVec.ofNat 64 bs2.length).toNat
    (BitVec.ofNat 64 bs1.length).toNat at h
  rwa [hl1, hl2] at h

#guard
  match hRaw : FastInterp.compile collatzFiMod with
  | .ok pRaw =>
    let hMem := entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern
    let vRaw := Verified6.ofSpec collatzFiMod_ok rfl hMem collatzFi_spec6At hRaw
    let pSa := FastInterp.slotAlloc pRaw
    let vSa := vRaw.slotAllocWith pSa rfl
    let vSaF := vSa.fuse
    let vDirect := vRaw.slotAlloc.fuse
    let z6 := toBA (List.replicate 6 0)
    let z8 := toBA (List.replicate 8 0)
    let z27 := toBA (List.replicate 27 0)
    let z200 := toBA (List.replicate 200 0)
    let z50 := toBA (List.replicate 50 0)
    let slotCheck :=
      pSa.wf && pSa.closed &&
      sumSlots pSa < sumSlots pRaw &&
      countMov pSa.code ≤ countMov pRaw.code &&
      vSaF.P.code.size ≤ pSa.code.size
    if h1 : z6.size + z8.size + 0 < USize.size then
      if h2 : z27.size + z200.size + 0 < USize.size then
        if h3 : z27.size + z50.size + 0 < USize.size then
          let r1 := runFastInterpRc vRaw z6 z8 0 trivial h1
          let r2 := runFastInterpRc vRaw z27 z200 0 trivial h2
          let r3 := runFastInterpRc vRaw z27 z50 0 trivial h3
          slotCheck &&
          r1 == 1 && r2 == 1 && r3 == 0 &&
          runFastInterpRc vSa z6 z8 0 trivial h1 == r1 &&
          runFastInterpRc vSa z27 z200 0 trivial h2 == r2 &&
          runFastInterpRc vSa z27 z50 0 trivial h3 == r3 &&
          runFastInterpRc vSaF z6 z8 0 trivial h1 == r1 &&
          runFastInterpRc vSaF z27 z200 0 trivial h2 == r2 &&
          runFastInterpRc vSaF z27 z50 0 trivial h3 == r3 &&
          runFastInterpRc vDirect z27 z200 0 trivial h2 == r2
        else false
      else false
    else false
  | .error _ => false

/-! ## 2. Multi-Fn `scaleMod` (`scale4` + `scale_entry`): Differential `slotAlloc` & `fuse` -/

private def scale4Fn : Fn :=
  tqbe $scale4(%x:l) -> l {
    %r:l = mul %x, 4
    ret %r
  }

private def scaleEntryFn : Fn :=
  tqbe $scale_entry(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %a =l call $scale4(%l1)
    %b =l call $scale4(%l2)
    %s:l = add %a, %b
    ret %s
  }

private def scaleMod : Module :=
  ⟨[scale4Fn, scaleEntryFn], [], [], []⟩

private def scaleEnv : Env
  | "scale4", [.bits 64], [.bits 64] =>
      fun (x, ()) m Q _ => Q (x * 4#64, ()) m
  | "scale_entry", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun (_, l1, _, l2, _, _, ()) m Q _ => Q (l1 * 4#64 + l2 * 4#64, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem scale4_wf : scale4Fn.Wf := by t_wf_reify
private theorem scaleEntry_wf : scaleEntryFn.Wf := by t_wf_reify
private theorem scaleMod_acyclic : scaleMod.checkAcyclic = true := by t_kernel_rfl

private theorem scaleMod_ok : ModuleOk scaleEnv scaleMod := by
  refine Module.moduleOk_of_checkAcyclic scaleMod_acyclic ?_ ?_
  · intro f hf
    simp only [scaleMod, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact scale4_wf
    · exact scaleEntry_wf
  · intro f hf xs m Q X hc
    simp only [scaleMod, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · rcases xs with ⟨x, ⟨⟩⟩
      unfold Func.wp scale4Fn; t_wp_unfold; exact hc
    · rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
      unfold Func.wp scaleEntryFn; c0_hstraight
      refine ⟨fun rs m' => m' = m ∧ rs.1 = l1 * 4#64, X, ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro ⟨a, ⟨⟩⟩ m1 ⟨rfl, rfl⟩; c0_hstraight
      refine ⟨fun rs m' => m' = m1 ∧ rs.1 = l2 * 4#64, X, ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro ⟨b, ⟨⟩⟩ m2 ⟨rfl, rfl⟩; c0_hstraight; exact hc

private theorem scaleEntry_mem : scaleEntryFn ∈ scaleMod.fns := by
  simp [scaleMod]

private theorem scaleEntry_spec6At :
    Spec6At scaleEnv scaleMod scaleEntryFn (fun _ _ _ => True)
      (fun bs1 bs2 _ rc _ =>
        rc = BitVec.ofNat 64 bs1.length * 4#64 + BitVec.ofNat 64 bs2.length * 4#64) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ _ => ?_⟩
  exact scaleMod_ok.ofModule.wp_mem scaleEntry_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem scaleEntry_mem), rfl⟩

private def scalePlan : InlPlan :=
  [("scale_entry", ["scale4"])]

#guard
  let mInl := fiPrepass scalePlan scaleMod
  match hRaw : FastInterp.compile scaleMod, hInl : FastInterp.compile mInl with
  | .ok pRaw, .ok pInl =>
    let vRaw := Verified6.ofSpec scaleMod_ok rfl scaleEntry_mem scaleEntry_spec6At hRaw
    let vSa := vRaw.slotAlloc
    let vSaF := vSa.fuse
    let vInl := Verified6.ofPrepassEq scalePlan rfl scaleMod_ok rfl scaleEntry_mem
      scaleEntry_spec6At hInl
    let vInlSaF := vInl.slotAlloc.fuse
    let slotCheck :=
      sumSlots vSa.P < sumSlots pRaw &&
      sumSlots vInlSaF.P ≤ sumSlots pInl &&
      vSa.P.wf && vSa.P.closed
    let a3 := toBA (List.replicate 3 0)
    let a5 := toBA (List.replicate 5 0)
    let a0 := toBA []
    let a7 := toBA (List.replicate 7 0)
    let a11 := toBA (List.replicate 11 0)
    let a13 := toBA (List.replicate 13 0)
    if h1 : a3.size + a5.size + 0 < USize.size then
      if h2 : a0.size + a7.size + 0 < USize.size then
        if h3 : a11.size + a13.size + 0 < USize.size then
          let r1 := runFastInterpRc vRaw a3 a5 0 trivial h1
          let r2 := runFastInterpRc vRaw a0 a7 0 trivial h2
          let r3 := runFastInterpRc vRaw a11 a13 0 trivial h3
          slotCheck &&
          r1 == 32 && r2 == 28 && r3 == 96 &&
          runFastInterpRc vSa a3 a5 0 trivial h1 == r1 &&
          runFastInterpRc vSa a0 a7 0 trivial h2 == r2 &&
          runFastInterpRc vSa a11 a13 0 trivial h3 == r3 &&
          runFastInterpRc vSaF a3 a5 0 trivial h1 == r1 &&
          runFastInterpRc vSaF a0 a7 0 trivial h2 == r2 &&
          runFastInterpRc vSaF a11 a13 0 trivial h3 == r3 &&
          runFastInterpRc vInlSaF a3 a5 0 trivial h1 == r1 &&
          runFastInterpRc vInlSaF a0 a7 0 trivial h2 == r2 &&
          runFastInterpRc vInlSaF a11 a13 0 trivial h3 == r3
        else false
      else false
    else false
  | _, _ => false

/-! ## 3. `zext`-Elimination + `ld4x`/`incjlt` Synergy Tests (`zextLoopMod` & `zextBlockProg`) -/

private def zextLoopFn : Fn :=
  ⟨"zext_loop", [i64, i64], [i64],
    fun _ _ (basePtr, lim, ()) =>
      .group (sig := [[i64, i64]])
        (fun (lp, ()) =>
          .cons (fun (i, acc, ()) =>
            .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iPlus, ()) =>
            .let_ (op2 (.shl i64) (.var iPlus) (.imm 2)) fun (off4, ()) =>
            .let_ (op2 (.add i64) (.var basePtr) (.var off4)) fun (addr, ()) =>
            .load i32 (.var addr) fun w32 =>
            .let_ (op1 (.zext 32 64) (.var w32)) fun (w64, ()) =>
            .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
            .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
            .let_ (op2 (.ult i64) (.var iNext) (.var lim)) fun (cont, ()) =>
            .jnz (.var cont)
              (.jump lp (.var iNext, .var acc', ()))
              (.ret (.var acc', ())))
          .nil)
        (fun (lp, ()) =>
          .let_ (op2 (.sub i64) (.var lim) (.var lim)) fun (z0, ()) =>
          .jump lp (.var z0, .var z0, ()))⟩

private def zextLoopMod : Module := ⟨[zextLoopFn], [], [], []⟩

private def zextBlockProg : Prog := {
  code := #[
    .addI 2 1 1 fullMask64,
    .zext 3 2,
    .shlI 4 3 2 fullMask64,
    .addM 5 0 4 fullMask64,
    .ld4 6 5 0xffffffff,
    .ret 6
  ]
  fns := #[⟨0, 6, 2, 1, 7⟩]
  fnNames := #["zext_ld4x"]
}

#guard
  let memInit : List UInt8 := [0, 0, 0, 0, 10, 0, 0, 0, 20, 0, 0, 0, 30, 0, 0, 0, 40, 0, 0, 0]
  let m : Mem 64 := memInit.At 0#64
  let runRes (P : Prog) (nm : String) (args : List UInt64) : Option (List UInt64) :=
    match AVM.run P 500 (AVM.init P nm args m) with
    | .done vs _ => some vs
    | _ => none
  -- (a) `zextBlockProg`: `.zext` blocks 4-instr `ld4x` in `fuse`, unlocked by `fuse ∘ slotAlloc`.
  let bSa := FastInterp.slotAlloc zextBlockProg
  let bF := FastInterp.fuse zextBlockProg
  let bSaF := FastInterp.fuse bSa
  let blockOk :=
    bSa.wf && bSa.closed &&
    countZext zextBlockProg.code == 1 && countZext bSa.code == 0 &&
    bF.code.size == 4 && bSaF.code.size == 2 &&
    countLd4x bSaF.code == 1 &&
    runRes zextBlockProg "zext_ld4x" [0, 1] == some [20] &&
    runRes bSa "zext_ld4x" [0, 1] == some [20] &&
    runRes bSaF "zext_ld4x" [0, 1] == some [20]
  -- (b) `zextLoopMod`: `slotAlloc` deletes `.zext` + jump-arg `.mov`s, unlocking `incjlt` + `ld4x`.
  match FastInterp.compile zextLoopMod with
  | .ok pRaw =>
    let pSa := FastInterp.slotAlloc pRaw
    let pF := FastInterp.fuse pRaw
    let pSaF := FastInterp.fuse pSa
    blockOk &&
    pSa.wf && pSa.closed &&
    countZext pRaw.code == 1 &&
    countZext pSa.code == 0 &&
    countMov pSa.code < countMov pRaw.code &&
    countLd4x pSaF.code == 1 &&
    countIncJlt pF.code == 0 &&
    countIncJlt pSaF.code == 1 &&
    sumSlots pSa < sumSlots pRaw &&
    runRes pRaw "zext_loop" [0, 4] == some [100] &&
    runRes pSa "zext_loop" [0, 4] == some [100] &&
    runRes pSaF "zext_loop" [0, 4] == some [100]
  | .error _ => false

/-! ## 3b. Hot-Loop Low-Slot (`0..4` / `0..7`) Packing Regression Tests -/

private def hotConstNoStealProg : Prog := {
  -- `arity = 1` (slot 0 = n). Repeated pure constants `c1..c4` (defined twice outside loop so they
  -- enter `hotConsts`) must NOT steal `s0..s7` from the 7 live hot loop variables (`v1..v7`).
  code := #[
    .movI 10 111, .movI 11 222, .movI 12 333, .movI 13 444,
    .addM 14 0 10 fullMask64, .addM 14 14 11 fullMask64,
    .addM 14 14 12 fullMask64, .addM 14 14 13 fullMask64,
    .movI 1 0, .movI 2 1, .movI 3 2, .movI 4 3, .movI 5 4, .movI 6 5, .movI 7 6,
    -- Hot loop (PC 15..25): uses/updates `1..7` and compares `1 < 0`.
    .addM 2 2 1 fullMask64,
    .xor 3 3 2,
    .addM 4 4 3 fullMask64,
    .xor 5 5 4,
    .addM 6 6 5 fullMask64,
    .xor 7 7 6,
    .addI 1 1 1 fullMask64,
    .jult 1 0 15,
    -- Second cold use of the same 4 constants after loop so `cnts >= 2`.
    .movI 20 111, .movI 21 222, .movI 22 333, .movI 23 444,
    .addM 7 7 20 fullMask64, .addM 7 7 21 fullMask64,
    .addM 7 7 22 fullMask64, .addM 7 7 23 fullMask64,
    .addM 7 7 14 fullMask64,
    .ret 7
  ]
  fns := #[⟨0, 33, 1, 1, 24⟩]
  fnNames := #["hot_const_no_steal"]
}

#guard
  let m : Mem 64 := ([] : List UInt8).At 0#64
  let runRes (P : Prog) (args : List UInt64) : Option (List UInt64) :=
    match AVM.run P 2000 (AVM.init P "hot_const_no_steal" args m) with
    | .done vs _ => some vs
    | _ => none
  let pSa := FastInterp.slotAlloc hotConstNoStealProg
  let pSaF := FastInterp.fuse pSa
  let (w5, _, w8, wt) := weightedSlotCoverage pSaF
  pSa.wf && pSa.closed &&
  wt > 0 &&
  -- All 7 hot loop variables + entry arg `0` fit completely inside `s0..s7` (`>= 95%` `<8`!).
  w8 * 100 ≥ wt * 95 &&
  w5 * 100 ≥ wt * 55 &&
  [0, 1, 5, 10].all fun n =>
    runRes hotConstNoStealProg [n] == runRes pSa [n] &&
    runRes hotConstNoStealProg [n] == runRes pSaF [n]


#assert_std3 collatzFi_wf
#assert_std3 collatzFi_callsOk
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``collatzFi_wp, ``collatzFiMod_ok, ``collatzFi_spec6At, ``scale4_wf, ``scaleEntry_wf,
  ``scaleMod_acyclic, ``scaleMod_ok, ``scaleEntry_mem, ``scaleEntry_spec6At]

end LeanQbeTest.T.FastInterp.SlotAlloc.Core
