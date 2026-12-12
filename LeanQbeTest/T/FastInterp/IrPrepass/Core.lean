/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.IrPrepassLemmas
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Notation
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp IR Pre-Pass Core Unit & Differential Tests (`IrPrepass.Core`)

Sharded from `FastInterpIrPrepassTest` (Sections 1, 2, 2b, 2c, 3b): `collatzFiMod`, `scaleMod`,
`divConstMod`, `prefetchDeadAddrMod`, and `fiZerosBA`/`initMemRawFast` checks (0 Kissat imports).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.IrPrepass.Core

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Native.Collatz

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def fnCodeSlice (P : Prog) (nm : String) : Array Instr :=
  match P.findFn nm with
  | none => #[]
  | some idx =>
    match P.fns[idx]? with
    | none => #[]
    | some info => P.code.extract info.entry.toNat (info.entry.toNat + info.codeLen.toNat)

private def hasCall (code : Array Instr) : Bool :=
  code.any fun | .call .. => true | _ => false

private def hasMulI (code : Array Instr) : Bool :=
  code.any fun | .mulI .. => true | _ => false

private def hasShlI2 (code : Array Instr) : Bool :=
  code.any fun | .shlI _ _ 2 _ => true | _ => false

private def hasUdiv (code : Array Instr) : Bool :=
  code.any fun | .udiv .. | .udiv0 .. => true | _ => false

private def hasUrem (code : Array Instr) : Bool :=
  code.any fun | .urem .. => true | _ => false

private def hasUmulw (code : Array Instr) : Bool :=
  code.any fun | .umulw .. => true | _ => false

private def hasTrap (code : Array Instr) : Bool :=
  code.any fun | .trap => true | _ => false

mutual
private def countPrefetchTF {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k =>
    let here := match ts, op with
      | [], ⟨.prefetch _, _⟩ => 1
      | _, _ => 0
    here + countPrefetchTF k
  | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
      countPrefetchTF k
  | .jnz _ t e => countPrefetchTF t + countPrefetchTF e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countPrefetchBs bs + countPrefetchTF k
  | .stackalloc _ _ _ body k => countPrefetchTF body + countPrefetchTF k

private def countPrefetchBs {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countPrefetchTF b + countPrefetchBs bs
end

/-! ## 1. Verified `collatzMod` Wrapper: Raw vs `fiPrepassNoInl` vs `fiPrepass` -/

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

private def collatzPlan : InlPlan :=
  [("collatz_fi", ["collatz_check"])]

#guard
  let mNoInl := fiPrepassNoInl collatzFiMod
  let mInl := fiPrepass collatzPlan collatzFiMod
  match hRaw : FastInterp.compile collatzFiMod,
        hNoInl : FastInterp.compile mNoInl,
        hInl : FastInterp.compile mInl with
  | .ok pRaw, .ok _, .ok pInl =>
    let hMem := entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern
    let vRaw := Verified6.ofSpec collatzFiMod_ok rfl hMem collatzFi_spec6At hRaw
    let vNoInl := Verified6.ofPrepassNoInlEq rfl collatzFiMod_ok rfl hMem
      collatzFi_spec6At hNoInl
    let vInl := Verified6.ofPrepassEq collatzPlan rfl collatzFiMod_ok rfl hMem
      collatzFi_spec6At hInl
    let z6 := toBA (List.replicate 6 0)
    let z8 := toBA (List.replicate 8 0)
    let z27 := toBA (List.replicate 27 0)
    let z200 := toBA (List.replicate 200 0)
    let z50 := toBA (List.replicate 50 0)
    let callCheck := hasCall (fnCodeSlice pRaw "collatz_fi") &&
      !hasCall (fnCodeSlice pInl "collatz_fi")
    if h1 : z6.size + z8.size + 0 < USize.size then
      if h2 : z27.size + z200.size + 0 < USize.size then
        if h3 : z27.size + z50.size + 0 < USize.size then
          let r1 := runFastInterpRc vRaw z6 z8 0 trivial h1
          let r2 := runFastInterpRc vRaw z27 z200 0 trivial h2
          let r3 := runFastInterpRc vRaw z27 z50 0 trivial h3
          callCheck &&
          r1 == 1 && r2 == 1 && r3 == 0 &&
          runFastInterpRc vNoInl z6 z8 0 trivial h1 == r1 &&
          runFastInterpRc vNoInl z27 z200 0 trivial h2 == r2 &&
          runFastInterpRc vNoInl z27 z50 0 trivial h3 == r3 &&
          runFastInterpRc vInl z6 z8 0 trivial h1 == r1 &&
          runFastInterpRc vInl z27 z200 0 trivial h2 == r2 &&
          runFastInterpRc vInl z27 z50 0 trivial h3 == r3
        else false
      else false
    else false
  | _, _, _ => false

/-! ## 2. Multi-Fn Inlineable Module (`mulI 4 -> shlI 2` + Inlining Differential Check) -/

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
      unfold Func.wp scale4Fn
      t_wp_unfold
      exact hc
    · rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
      unfold Func.wp scaleEntryFn
      c0_hstraight
      refine ⟨fun rs m' => m' = m ∧ rs.1 = l1 * 4#64, X, ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro ⟨a, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      c0_hstraight
      refine ⟨fun rs m' => m' = m1 ∧ rs.1 = l2 * 4#64, X, ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro ⟨b, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      c0_hstraight
      exact hc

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
  let mNoInl := fiPrepassNoInl scaleMod
  let mInl := fiPrepass scalePlan scaleMod
  match hRaw : FastInterp.compile scaleMod,
        hNoInl : FastInterp.compile mNoInl,
        hInl : FastInterp.compile mInl with
  | .ok pRaw, .ok pNoInl, .ok pInl =>
    let vRaw := Verified6.ofSpec scaleMod_ok rfl scaleEntry_mem scaleEntry_spec6At hRaw
    let vNoInl := Verified6.ofPrepassNoInlEq rfl scaleMod_ok rfl scaleEntry_mem
      scaleEntry_spec6At hNoInl
    let vInl := Verified6.ofPrepassEq scalePlan rfl scaleMod_ok rfl scaleEntry_mem
      scaleEntry_spec6At hInl
    let optChecks :=
      hasMulI pRaw.code && !hasShlI2 pRaw.code &&
      hasCall (fnCodeSlice pRaw "scale_entry") &&
      !hasMulI pNoInl.code && hasShlI2 pNoInl.code &&
      !hasMulI pInl.code && hasShlI2 pInl.code &&
      !hasCall (fnCodeSlice pInl "scale_entry")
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
          optChecks &&
          r1 == 32 && r2 == 28 && r3 == 96 &&
          runFastInterpRc vNoInl a3 a5 0 trivial h1 == r1 &&
          runFastInterpRc vNoInl a0 a7 0 trivial h2 == r2 &&
          runFastInterpRc vNoInl a11 a13 0 trivial h3 == r3 &&
          runFastInterpRc vInl a3 a5 0 trivial h1 == r1 &&
          runFastInterpRc vInl a0 a7 0 trivial h2 == r2 &&
          runFastInterpRc vInl a11 a13 0 trivial h3 == r3
        else false
      else false
    else false
  | _, _, _ => false

/-! ## 3. `divConstFlat` Differential Regression Test -/

private def divConstFn : Fn :=
  tqbe $div_const(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %q:l = udiv %l1, 10
    %r:l = urem %l1, 7
    %c1:b = cultl %l1, 10
    jnz %c1, {
      %s1:l = add %q, %r
      ret %s1
    }, {
      %s2:l = add %q, %r
      %s3:l = add %s2, 1000
      ret %s3
    }
  }

private def divConstMod : Module :=
  ⟨[divConstFn], [], [], []⟩

private def divConstExpected (l1 : BitVec 64) : BitVec 64 :=
  let q := l1 / 10#64
  let r := l1 % 7#64
  if BitVec.ult l1 10#64 then q + r else q + r + 1000#64

private def divConstEnv : Env
  | "div_const", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun (_, l1, _, _, _, _, ()) m Q _ => Q (divConstExpected l1, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem divConst_wf : divConstFn.Wf := by t_wf_reify
private theorem divConstMod_acyclic : divConstMod.checkAcyclic = true := by t_kernel_rfl

private theorem divConstMod_ok : ModuleOk divConstEnv divConstMod := by
  refine Module.moduleOk_of_checkAcyclic divConstMod_acyclic
    (fun f hf => by simp [divConstMod] at hf; subst hf; exact divConst_wf) ?_
  intro f hf xs m Q X hc
  simp [divConstMod] at hf; subst hf
  rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
  unfold Func.wp divConstFn
  dsimp only [divConstFn, divConstEnv, divConstExpected] at hc
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, liftCmp, CmpOp.evalBits, lift2,
    i64, Ty.hasFloat] at hc ⊢
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨fun h10 => ?_, fun hge10 => ?_⟩
  · simpa [show BitVec.ult l1 10#64 = true from h10] using hc
  · simpa [show BitVec.ult l1 10#64 = false from hge10] using hc

private theorem divConst_mem : divConstFn ∈ divConstMod.fns := by
  simp [divConstMod]

private theorem divConst_spec6At :
    Spec6At divConstEnv divConstMod divConstFn (fun _ _ _ => True)
      (fun bs1 _ _ rc _ => rc = divConstExpected (BitVec.ofNat 64 bs1.length)) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ _ => ?_⟩
  exact divConstMod_ok.ofModule.wp_mem divConst_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem divConst_mem), rfl⟩

#guard
  let mNoInl := fiPrepassNoInl divConstMod
  match hRaw : FastInterp.compile divConstMod, hNoInl : FastInterp.compile mNoInl with
  | .ok pRaw, .ok pNoInl =>
    let vRaw := Verified6.ofSpec divConstMod_ok rfl divConst_mem divConst_spec6At hRaw
    let vNoInl := Verified6.ofPrepassNoInlEq rfl divConstMod_ok rfl divConst_mem
      divConst_spec6At hNoInl
    let optChecks :=
      hasUdiv pRaw.code && hasUrem pRaw.code &&
      !hasUdiv pNoInl.code && !hasUrem pNoInl.code &&
      hasUmulw pNoInl.code
    let lens := [0, 1, 7, 9, 10, 19, 100]
    optChecks && lens.all fun k =>
      let b := toBA (List.replicate k 0)
      if h : b.size + 0 + 0 < USize.size then
        let rRaw := runFastInterpRc vRaw b ByteArray.empty 0 trivial h
        let rNoInl := runFastInterpRc vNoInl b ByteArray.empty 0 trivial h
        let exp := UInt64.ofBitVec (divConstExpected (BitVec.ofNat 64 k))
        rRaw == exp && rNoInl == rRaw
      else false
  | _, _ => false

/-! ## 4. Synthetic `.prefetch` No-Op, Dead-Address Elimination, and `compileFlat` Parity -/

private def prefetchDeadAddrFn : Fn :=
  ⟨"prefetch_dead_addr", [i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (p1, l1, _, _, _, _, ()) =>
      .let_ (Op.mk (.mul i64) (.var l1, .imm 17#64, ())) fun (off, ()) =>
      .let_ (Op.mk (.add i64) (.var p1, .var off, ())) fun (addr, ()) =>
      .let_ (Op.mk (.prefetch .t0) (.var addr, ())) fun _ =>
      .let_ (Op.mk (.prefetch .t1) (.var addr, ())) fun _ =>
      .let_ (Op.mk (.add i64) (.var l1, .imm 7#64, ())) fun (res, ()) =>
      .ret (.var res, ())⟩

private def prefetchDeadAddrMod : Module :=
  ⟨[prefetchDeadAddrFn], [], [], []⟩

private def prefetchDeadAddrEnv : Env
  | "prefetch_dead_addr",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun (_, l1, _, _, _, _, ()) m Q _ => Q (l1 + 7#64, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem prefetchDeadAddr_wf : prefetchDeadAddrFn.Wf := by t_wf_reify
private theorem prefetchDeadAddrMod_acyclic : prefetchDeadAddrMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem prefetchDeadAddrMod_ok : ModuleOk prefetchDeadAddrEnv prefetchDeadAddrMod := by
  refine Module.moduleOk_of_checkAcyclic prefetchDeadAddrMod_acyclic
    (fun f hf => by simp [prefetchDeadAddrMod] at hf; subst hf; exact prefetchDeadAddr_wf) ?_
  intro f hf xs m Q X hc
  simp [prefetchDeadAddrMod] at hf; subst hf
  rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
  unfold Func.wp prefetchDeadAddrFn
  dsimp only [prefetchDeadAddrFn, prefetchDeadAddrEnv] at hc
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, lift2, i64]
  exact hc

private theorem prefetchDeadAddr_mem : prefetchDeadAddrFn ∈ prefetchDeadAddrMod.fns := by
  simp [prefetchDeadAddrMod]

private theorem prefetchDeadAddr_spec6At :
    Spec6At prefetchDeadAddrEnv prefetchDeadAddrMod prefetchDeadAddrFn (fun _ _ _ => True)
      (fun bs1 _ _ rc _ => rc = BitVec.ofNat 64 bs1.length + 7#64) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ _ => ?_⟩
  exact prefetchDeadAddrMod_ok.ofModule.wp_mem prefetchDeadAddr_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem prefetchDeadAddr_mem), rfl⟩

#guard
  let mNoInl := fiPrepassNoInl prefetchDeadAddrMod
  let fnsFlat := fiPrepassNoInlTFlat prefetchDeadAddrMod
  match hRaw : FastInterp.compile prefetchDeadAddrMod,
        hNoInl : FastInterp.compile mNoInl,
        hFlat : FastInterp.compileFlat [] fnsFlat with
  | .ok pRaw, .ok pNoInl, .ok pFlat =>
    let vRaw := Verified6.ofSpec prefetchDeadAddrMod_ok rfl prefetchDeadAddr_mem
      prefetchDeadAddr_spec6At hRaw
    let vNoInl := Verified6.ofPrepassNoInlEq rfl prefetchDeadAddrMod_ok rfl prefetchDeadAddr_mem
      prefetchDeadAddr_spec6At hNoInl
    let vFlat := Verified6.ofPrepassNoInlFlatEq rfl prefetchDeadAddrMod_ok rfl prefetchDeadAddr_mem
      prefetchDeadAddr_spec6At hFlat
    let pfRaw := countPrefetchTF (reifyFunc prefetchDeadAddrFn.body)
    let pfAfter := fnsFlat.foldl (fun acc f => acc + countPrefetchTF f.body) 0
    let optChecks :=
      pfRaw == 2 && pfAfter == 0 &&
      !hasTrap pRaw.code && !hasTrap pNoInl.code && !hasTrap pFlat.code &&
      hasMulI pRaw.code && !hasMulI pNoInl.code &&
      pNoInl.code.size < pRaw.code.size &&
      pFlat == pNoInl
    let lens := [0, 1, 7, 42]
    optChecks && lens.all fun k =>
      let b := toBA (List.replicate k 0)
      if h : b.size + 0 + 0 < USize.size then
        let rRaw := runFastInterpRc vRaw b ByteArray.empty 0 trivial h
        let rNoInl := runFastInterpRc vNoInl b ByteArray.empty 0 trivial h
        let rFlat := runFastInterpRc vFlat b ByteArray.empty 0 trivial h
        let exp := UInt64.ofNat (k + 7)
        rRaw == exp && rNoInl == exp && rFlat == exp
      else false
  | _, _, _ => false

/-! ## 5. Fast Doubling `fiZerosBA` & `initMemRawFast` `#guard` Tests -/

#guard
  let b1 := toBA [1, 2, 3]
  let b2 := toBA [4, 5]
  [0, 1, 7, 64, 4097].all fun n =>
    (FastInterp.fiZerosBA n == zeroBytes n) &&
    (FastInterp.fiZerosBA n).size == n &&
    (initMemRawFast b1 b2 n == initMemRaw b1 b2 n) &&
    (initMemRawFast b1 b2 n).size == b1.size + b2.size + n


#assert_std3 collatzFi_wf
#assert_std3 collatzFi_callsOk
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``collatzFi_wp, ``collatzFiMod_ok, ``collatzFi_spec6At, ``scale4_wf, ``scaleEntry_wf,
  ``scaleMod_acyclic, ``scaleMod_ok, ``scaleEntry_mem, ``scaleEntry_spec6At, ``divConst_wf,
  ``divConstMod_acyclic, ``divConstMod_ok, ``divConst_mem, ``divConst_spec6At,
  ``prefetchDeadAddr_wf, ``prefetchDeadAddrMod_acyclic, ``prefetchDeadAddrMod_ok,
  ``prefetchDeadAddr_mem, ``prefetchDeadAddr_spec6At]

end LeanQbeTest.T.FastInterp.IrPrepass.Core
