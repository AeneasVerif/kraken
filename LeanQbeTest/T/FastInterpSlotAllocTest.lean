/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.SlotAllocWfLemmas
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Notation
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocWfLemmas
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.IrPrepassLemmas
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Notation

/-!
# FastInterp Bytecode Slot Allocation Test & Axiom Audit (`FastInterpSlotAllocTest`)

Verifies `PR-FI8b1` (`LeanQbe.T.FastInterp.SlotAlloc`, `SlotAllocWfLemmas`, `SlotAllocLemmas`):
1. Differential `#guard` execution of `collatzFiMod` across raw, `slotAlloc`, `slotAlloc.fuse`,
   and `slotAllocWith.fuse` (`collatz(6, 8) = 1`, `collatz(27, 200) = 1`, `collatz(27, 50) = 0`),
   plus slot-count reduction and `.mov`/`.zext` elimination.
2. Differential `#guard` execution of multi-function `scaleMod` (`scale4` + `scale_entry`)
   across raw, `slotAlloc`, `slotAlloc.fuse`, and `fiPrepass + slotAlloc.fuse`.
3. `zext`-before-`shlI 2` & `incjlt` synergy test confirming `slotAlloc` eliminates `.zext`
   (`zext -> 0`), shrinks `numSlots`, and unlocks `ld4x` + `incjlt` when `fuse (slotAlloc P)` runs.
4. Real `419`-function `kissatFiOptDualMod`:
   - Opaque theorem instantiation `kissatOptDual_slotAlloc_fuse_sound` (zero kernel unfolding).
   - Live `#guard` verifying `419/419` functions pass `allocFn` + `checkFnSlotAlloc`, exact
     `sumSlots` (`23207 -> 7306`), `maxSlots` (`275 -> 82`), `numSlots ≤ 16` (`73 -> 252`),
     `.zext` (`3862 -> 1`), `.mov` (`15667 -> 2946`), `SA+FUSE` code size (`85002 -> 63558`),
     `divConstFlat` reduction (`.udiv = 13`, `.urem = 2`),
     preserved `ld`/`st` superinstructions + `741` `incjlt`s, loop-weighted low-slot
     coverage (`<5 ≥ 40%`, `<6 ≥ 47%`, `<8 ≥ 60%`), and live verified
     `runFastInterpRc` on `php_4_3.cnf -> 20` and `r3sat_75_320_sat.cnf -> 10`.
5. Hot-loop low-slot (`0..4` / `0..7`) packing regression tests confirming repeated `pureConst`
   slots do not steal `s0..s7` from hot loop webs and cold multi-slot call slices do not drag
   hot loop webs out of `0..4`.
6. Single-line `#print axioms` audit (`<= std3`) on EVERY exported theorem/def in
   `SlotAllocWfLemmas` and `SlotAllocLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpSlotAllocTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.Collatz

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def sumSlots (P : Prog) : Nat :=
  P.fns.foldl (fun s fn => s + fn.numSlots.toNat) 0

private def maxSlots (P : Prog) : Nat :=
  P.fns.foldl (fun mx fn => Nat.max mx fn.numSlots.toNat) 0

private def countLe16 (P : Prog) : Nat :=
  P.fns.foldl (fun c fn => if fn.numSlots.toNat ≤ 16 then c + 1 else c) 0

private def countMov (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .mov .. => c + 1 | _ => c) 0

private def countZext (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .zext .. => c + 1 | _ => c) 0

private def countIncJlt (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .incjlt .. => c + 1 | _ => c) 0

private def countLd4x (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .ld4x .. => c + 1 | _ => c) 0

private def countLdSuper (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with
    | .ld4x .. | .ld1x .. | .ld8d .. => c + 1 | _ => c) 0

private def countStSuper (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with
    | .st4x .. | .st1x .. | .st8d .. => c + 1 | _ => c) 0

private def countUdiv (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .udiv .. | .udiv0 .. => c + 1 | _ => c) 0

private def countUrem (code : Array Instr) : Nat :=
  code.foldl (fun c ins => match ins with | .urem .. => c + 1 | _ => c) 0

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
  ⟨[scale4Fn, scaleEntryFn], [], []⟩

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

private def zextLoopMod : Module := ⟨[zextLoopFn], [], []⟩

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

/-! ## 4. Real `419`-Fn Kissat (`kissatFiOptDualMod`): Opaque Theorem + Live `#guard` -/

/-- Opaque theorem instantiation proving `Verified6.slotAlloc` + `Verified6.fuse` compose on
`419`-fn `kissatFiOptDualMod` with zero kernel unfolding (`<= std3`). -/
private theorem kissatOptDual_slotAlloc_fuse_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDual_verified6 hc).slotAlloc.fuse bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpRc_post (kissatFiOptDual_verified6 hc).slotAlloc.fuse bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (congrArg UInt64.ofBitVec h0')
  · exact Or.inr (Or.inl (congrArg UInt64.ofBitVec h10'))
  · exact Or.inr (Or.inr (congrArg UInt64.ofBitVec h20'))

private def mkPhpDimacs (pigeons holes : Nat) : String := Id.run do
  let nVars := pigeons * holes
  let mut clauses : List String := []
  for p in [:pigeons] do
    let mut lits : List String := []
    for h in [:holes] do
      lits := lits ++ [toString (p * holes + h + 1)]
    clauses := clauses ++ [" ".intercalate lits ++ " 0"]
  for h in [:holes] do
    for p1 in [:pigeons] do
      for p2 in [p1 + 1 : pigeons] do
        let v1 := p1 * holes + h + 1
        let v2 := p2 * holes + h + 1
        clauses := clauses ++ [s!"-{v1} -{v2} 0"]
  s!"p cnf {nVars} {clauses.length}\n" ++ "\n".intercalate clauses ++ "\n"

private def r3sat75_320_sat : String :=
  "p cnf 75 320\n-31 70 17 0\n61 -75 9 0\n-61 -34 71 0\n-61 -70 71 0\n-20 30 -67 0\n" ++
  "-9 21 -6 0\n35 61 50 0\n-55 51 74 0\n-18 -47 -13 0\n28 34 56 0\n39 -54 65 0\n" ++
  "-45 69 -75 0\n44 4 36 0\n21 42 70 0\n-14 -28 -74 0\n-9 62 -12 0\n-53 -20 3 0\n" ++
  "54 16 6 0\n6 49 43 0\n36 -65 -31 0\n1 10 -14 0\n26 -53 -38 0\n-6 44 -41 0\n" ++
  "-49 59 67 0\n-72 -14 65 0\n31 -39 56 0\n-39 71 -44 0\n-75 41 3 0\n-18 -8 43 0\n" ++
  "-46 36 -63 0\n3 -48 -33 0\n-41 -23 47 0\n48 -34 -39 0\n-4 73 -17 0\n-35 31 -42 0\n" ++
  "13 -14 42 0\n-29 -57 22 0\n-28 -73 58 0\n16 -5 -68 0\n-74 24 36 0\n-11 -45 17 0\n" ++
  "35 -60 -45 0\n-54 73 -53 0\n-20 26 1 0\n66 56 72 0\n29 5 59 0\n-67 37 -70 0\n" ++
  "9 -37 -16 0\n5 66 26 0\n-56 -74 7 0\n-16 -22 65 0\n-3 -68 69 0\n-15 44 17 0\n" ++
  "-70 -62 -8 0\n-16 69 -22 0\n17 1 63 0\n-52 -7 35 0\n-68 -67 -55 0\n-1 -8 -17 0\n" ++
  "9 62 -5 0\n-66 -65 -63 0\n10 -45 50 0\n-39 47 -34 0\n55 -16 17 0\n-49 -11 -73 0\n" ++
  "59 70 -49 0\n56 -7 48 0\n-41 -54 -59 0\n69 -35 -10 0\n55 -17 -4 0\n-72 34 -16 0\n" ++
  "68 -49 14 0\n-69 -14 -1 0\n-50 6 -68 0\n-49 23 4 0\n16 -4 15 0\n37 -75 -39 0\n" ++
  "73 -66 -68 0\n71 -13 8 0\n-73 24 -10 0\n-32 -59 51 0\n-51 45 -72 0\n49 65 -31 0\n" ++
  "21 54 73 0\n67 -62 20 0\n-20 21 -13 0\n-67 -57 24 0\n26 -19 75 0\n30 69 38 0\n" ++
  "53 -75 -35 0\n3 -35 -62 0\n-23 -73 -47 0\n19 54 -62 0\n-60 -75 72 0\n-10 52 -6 0\n" ++
  "31 -9 -28 0\n-25 34 18 0\n5 -33 -22 0\n24 55 -12 0\n16 12 -34 0\n5 46 58 0\n" ++
  "-44 -1 -4 0\n-49 63 10 0\n63 -51 -17 0\n-36 -10 56 0\n68 33 13 0\n48 58 38 0\n" ++
  "34 14 44 0\n68 -15 -64 0\n38 73 24 0\n20 23 48 0\n59 16 -14 0\n-43 54 -72 0\n" ++
  "59 -62 40 0\n9 14 24 0\n-74 -51 -46 0\n-50 -7 18 0\n-35 32 -66 0\n52 58 -70 0\n" ++
  "-46 -64 15 0\n13 15 73 0\n15 -24 25 0\n51 -17 19 0\n-25 70 -68 0\n26 -33 -48 0\n" ++
  "-57 53 50 0\n75 40 64 0\n39 -62 4 0\n-1 -14 30 0\n59 26 -25 0\n-5 65 -57 0\n" ++
  "20 -18 60 0\n7 -4 47 0\n-10 64 -69 0\n42 43 -45 0\n11 5 -44 0\n9 26 -56 0\n" ++
  "63 -41 -14 0\n-10 -26 -21 0\n-9 69 -55 0\n-39 3 60 0\n-52 57 -24 0\n-33 47 -48 0\n" ++
  "52 -29 -1 0\n48 -19 -59 0\n27 -3 22 0\n-22 4 -18 0\n-57 63 -24 0\n-52 -58 41 0\n" ++
  "-7 -31 -52 0\n-4 -29 -31 0\n25 -22 -43 0\n-16 7 38 0\n-60 39 -63 0\n-4 -44 -45 0\n" ++
  "-56 -12 1 0\n12 -3 -22 0\n7 -25 -66 0\n62 44 -45 0\n-49 40 -51 0\n24 -53 15 0\n" ++
  "-43 69 52 0\n50 -71 -46 0\n-54 57 30 0\n62 -45 35 0\n-50 -63 6 0\n3 60 12 0\n" ++
  "13 41 31 0\n-8 7 58 0\n-43 -48 -1 0\n-14 -44 -73 0\n11 -27 31 0\n20 -19 -75 0\n" ++
  "-30 37 27 0\n66 54 65 0\n-41 -69 25 0\n11 -6 15 0\n-13 -26 -33 0\n52 -29 14 0\n" ++
  "45 -52 -58 0\n-57 49 -27 0\n-60 -39 -10 0\n63 10 -71 0\n-55 -9 -67 0\n-8 -43 -31 0\n" ++
  "-33 28 42 0\n27 28 60 0\n54 48 25 0\n53 62 61 0\n-5 38 -3 0\n4 20 -38 0\n" ++
  "61 -6 -25 0\n-63 -56 5 0\n-26 -37 -19 0\n-53 -57 -10 0\n37 -49 -48 0\n40 60 61 0\n" ++
  "-29 -47 -37 0\n48 -46 39 0\n67 2 -17 0\n69 -3 -22 0\n27 60 46 0\n-47 -71 -5 0\n" ++
  "2 -36 56 0\n-7 -70 -13 0\n32 -64 -54 0\n-6 4 55 0\n22 -73 32 0\n53 -66 -44 0\n" ++
  "-3 -22 6 0\n8 59 60 0\n66 54 -48 0\n38 -24 10 0\n71 -14 -53 0\n-59 -36 33 0\n" ++
  "-68 -20 74 0\n5 -53 63 0\n-59 -75 35 0\n-71 -15 63 0\n35 -14 -56 0\n5 66 63 0\n" ++
  "58 -25 -40 0\n-50 -51 -41 0\n5 -41 -51 0\n-17 54 33 0\n11 -64 30 0\n11 68 15 0\n" ++
  "16 1 37 0\n9 -56 -35 0\n35 -38 -70 0\n-31 -63 22 0\n23 -60 -51 0\n51 7 -24 0\n" ++
  "40 -25 -17 0\n-68 -20 69 0\n-14 56 -50 0\n-36 -14 -17 0\n17 50 46 0\n10 -25 1 0\n" ++
  "-19 -62 32 0\n-63 -14 41 0\n45 -68 -57 0\n-69 40 -57 0\n50 26 38 0\n-23 -39 22 0\n" ++
  "26 17 -7 0\n53 -23 -15 0\n16 -52 73 0\n36 12 -60 0\n-42 -19 28 0\n73 -48 41 0\n" ++
  "45 44 -37 0\n35 24 -16 0\n-44 32 -37 0\n-58 17 62 0\n-23 68 67 0\n-7 9 54 0\n" ++
  "38 -8 -31 0\n28 -10 -47 0\n-71 64 16 0\n-50 -72 -47 0\n-65 -48 52 0\n-14 -75 -64 0\n" ++
  "1 -48 -9 0\n-11 -27 -42 0\n4 -69 41 0\n-47 28 57 0\n-16 -66 -49 0\n-40 -37 71 0\n" ++
  "-23 11 -56 0\n49 1 -63 0\n-61 -36 18 0\n-56 39 37 0\n11 9 57 0\n-42 -9 2 0\n" ++
  "55 -13 43 0\n-75 29 -42 0\n-12 7 67 0\n66 68 -31 0\n24 30 61 0\n-69 51 -37 0\n" ++
  "68 -30 -26 0\n-18 75 69 0\n46 41 75 0\n-68 27 -58 0\n40 25 -64 0\n-24 14 59 0\n" ++
  "-65 -51 28 0\n-5 -42 64 0\n-8 -31 -52 0\n-23 -37 -33 0\n-44 -15 -27 0\n" ++
  "-23 -73 22 0\n27 -28 -47 0\n-68 51 -70 0\n-39 -57 48 0\n-69 59 -63 0\n35 -67 -54 0\n" ++
  "-50 -65 63 0\n62 -23 -15 0\n-19 -75 42 0\n19 39 -62 0\n-58 48 -64 0\n26 -12 71 0\n" ++
  "37 -70 42 0\n38 2 55 0\n-45 55 -62 0\n32 38 -25 0\n-15 -42 71 0\n-63 -23 -70 0\n" ++
  "-53 -71 74 0\n-8 62 26 0\n22 16 -13 0\n-50 -72 -66 0\n9 -62 -36 0\n34 -16 -28 0\n" ++
  "-48 -56 19 0\n24 34 74 0\n26 -29 32 0\n-45 44 14 0\n"

/-- Verify that every unchanged function in `Psa` genuinely passed `allocFn` + `checkFnSlotAlloc`
(no silent identity fallback on any of the 419 Kissat functions). -/
private def noFallbackCheck (P Psa : Prog) : Bool := Id.run do
  if P.fns.size != Psa.fns.size then return false
  for i in [:P.fns.size] do
    let f0 := P.fns[i]!
    let f1 := Psa.fns[i]!
    if f1.numSlots == f0.numSlots && f1.codeLen == f0.codeLen then
      let sl := extractSlice P.code f0
      let li := computeLiveHints P.fns f0 sl
      match allocFn P.fns f0 sl li with
      | none => return false
      | some out =>
        if !(checkFnSlotAlloc P.fns f0 out.newNumSlots sl li out.cmap out.pre out.pcMap) then
          return false
  return true

#guard
  match hc : FastInterp.compile kissatFiOptDualMod with
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let Pf := FastInterp.fuse P
    let PsaF := FastInterp.fuse Psa
    let v0 := kissatFiOptDual_verified6 hc
    let vSa := v0.slotAllocWith Psa rfl
    let vSaF := vSa.fuseWith PsaF rfl
    let (w5, w6, w8, wt) := weightedSlotCoverage PsaF
    let statsOk :=
      P.fns.size == 419 &&
      noFallbackCheck P Psa &&
      sumSlots P == 23207 && sumSlots Psa == 7306 &&
      maxSlots P == 275 && maxSlots Psa == 82 &&
      countLe16 P == 73 && countLe16 Psa == 252 &&
      countZext P.code == 3862 && countZext Psa.code == 1 &&
      countMov P.code == 15667 && countMov Psa.code == 2946 &&
      P.code.size == 112721 && Psa.code.size == 95226 &&
      Pf.code.size == 85002 && PsaF.code.size == 63558 &&
      countUdiv PsaF.code == 13 && countUrem PsaF.code == 2 &&
      countLdSuper Pf.code == 4447 && countLdSuper PsaF.code == 4446 &&
      countStSuper Pf.code == 1042 && countStSuper PsaF.code == 1340 &&
      countIncJlt PsaF.code == 741 &&
      wt > 0 &&
      w5 * 100 ≥ wt * 40 && w6 * 100 ≥ wt * 47 && w8 * 100 ≥ wt * 60
    let phpBs := kissatFiInput1 100000000 (mkPhpDimacs 4 3).toUTF8
    let satBs := kissatFiInput1 100000000 r3sat75_320_sat.toUTF8
    let work := 2 * 1024 * 1024
    if h1 : phpBs.size + 0 + work < USize.size then
      if h2 : satBs.size + 0 + work < USize.size then
        let rcPhp := runFastInterpRc vSaF phpBs ByteArray.empty work trivial h1
        let rcSat := runFastInterpRc vSaF satBs ByteArray.empty work trivial h2
        statsOk && rcPhp == 20 && rcSat == 10
      else false
    else false
  | .error _ => false

/-! ## 5. Single-Line Axiom Audit (`<= std3`) on EVERY Exported Declaration -/

#print axioms LeanQbe.T.FastInterp.chosenCmap
#print axioms LeanQbe.T.FastInterp.prefixSlotSize
#print axioms LeanQbe.T.FastInterp.checkFnSlotAlloc_spec
#print axioms LeanQbe.T.FastInterp.slotAlloc_guard_false
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.P'
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.builds_sz
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.b
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.slice
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveIn
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.cmap
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.P'_fns_sz
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.fn'
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.P'_fnNames
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.fn'_info
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.code_get
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.alloc_ok
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveRow_sz
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveUse_at
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveSucc_at
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.cmap_ok_at
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.tot_entry_lt32
#print axioms LeanQbe.T.FastInterp.slotAlloc_wf
#print axioms LeanQbe.T.FastInterp.slotAlloc_closed
#print axioms LeanQbe.T.FastInterp.saDescrRemap
#print axioms LeanQbe.T.FastInterp.saDescrRemapTgt
#print axioms LeanQbe.T.FastInterp.saDescrForEachUse
#print axioms LeanQbe.T.FastInterp.saDescrDef0?
#print axioms LeanQbe.T.FastInterp.saDescrDef1?
#print axioms LeanQbe.T.FastInterp.saDescrIsDefSlot
#print axioms LeanQbe.T.FastInterp.saDescrSuccs
#print axioms LeanQbe.T.FastInterp.saDescrIsTerm
#print axioms LeanQbe.T.FastInterp.saDescrTgt?
#print axioms LeanQbe.T.FastInterp.saDescrExtra
#print axioms LeanQbe.T.FastInterp.saDescrSlotWf
#print axioms LeanQbe.T.FastInterp.saDescrCheckSuccMap
#print axioms LeanQbe.T.FastInterp.sa_sem_remapSlots
#print axioms LeanQbe.T.FastInterp.sa_sem_remapInstr
#print axioms LeanQbe.T.FastInterp.sa_forEachUse_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_isDefSlot_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_instrSuccs_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_isTerm_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_instrTgt?_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_checkExtra_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_checkSuccMap_eq_descr
#print axioms LeanQbe.T.FastInterp.saDescrSlotWf_of_wf
#print axioms LeanQbe.T.FastInterp.saDescrIsDefSlot_def1
#print axioms LeanQbe.T.FastInterp.saDescrIsDefSlot_def2
#print axioms LeanQbe.T.FastInterp.saDescrNoDef_props
#print axioms LeanQbe.T.FastInterp.saDescrSuccs_fall
#print axioms LeanQbe.T.FastInterp.saDescrSuccs_tgt
#print axioms LeanQbe.T.FastInterp.sa_isCopyInstr_spec

#print axioms LeanQbe.T.FastInterp.SlotFrameRel
#print axioms LeanQbe.T.FastInterp.StateRel_S
#print axioms LeanQbe.T.FastInterp.checkFnSlotAlloc_sound
#print axioms LeanQbe.T.FastInterp.slotAlloc_avm_sim
#print axioms LeanQbe.T.FastInterp.slotAlloc_fn_spec
#print axioms LeanQbe.T.FastInterp.slotAlloc_findFn
#print axioms LeanQbe.T.FastInterp.slotAlloc_entryInfo
#print axioms LeanQbe.T.FastInterp.slotAllocWith_entryInfo
#print axioms LeanQbe.T.FastInterp.VerifiedProg.slotAlloc
#print axioms LeanQbe.T.FastInterp.Verified6.slotAllocWith
#print axioms LeanQbe.T.FastInterp.Verified6.slotAlloc

end LeanQbeTest.T.FastInterpSlotAllocTest

namespace Ax
open LeanQbe.T LeanQbe.T.FastInterp LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes LeanQbeTest.T.FastInterpSlotAllocTest

private theorem kissatOptDual {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDual_verified6 hc).slotAlloc.fuse bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  kissatOptDual_slotAlloc_fuse_sound hc bs1 bs2 n hFit

/-- info:
'_private.LeanQbeTest.T.FastInterpSlotAllocTest.0.Ax.kissatOptDual'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kissatOptDual

end Ax
