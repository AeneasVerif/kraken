/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Notation
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.IrPrepassLemmas
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.SolverInstances
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Notation

/-!
# FastInterp Native IR Pre-Pass Test & Axiom Audit (`FastInterpIrPrepassTest`)

Verifies `PR-A` (`LeanQbe.T.FastInterp.IrPrepass`, `IrPrepassLemmas`, `KissatFiPrepass`):
1. Differential `#guard` execution of `collatzFiMod` across raw, `fiPrepassNoInl`, and
   `fiPrepass [("collatz_fi", ["collatz_check"])]` via `Verified6.ofSpec`,
   `Verified6.ofPrepassNoInlEq`, and `Verified6.ofPrepassEq` (exact `rc` agreement + callee
   inlining eliminates `.call` in `collatz_fi`).
2. Differential `#guard` execution & bytecode inspection of a multi-function inlineable module
   (`scale4` + `scale_entry`): confirms `mulI 4 -> shlI 2` strength reduction and callee inlining
   plus identical `runFastInterpRc` outputs across all three pipelines.
2b. Differential `#guard` execution & bytecode inspection of `divConstMod`: confirms `divConstFlat`
   eliminates constant `.udiv`/`.urem` (emitting `.umulw`) with identical `runFastInterpRc`
   outputs.
3. Opaque typecheck instantiation of `kissatFiOptDual_verified6` and
   `kissatFiOptDual_runFastInterpRc_sound` (zero kernel unfolding of `422`-fn `kissatFiMod`).
4. Single-line `#print axioms` audit (`<= std3`) on EVERY exported theorem in `IrPrepass`,
   `IrPrepassLemmas`, and `KissatFiPrepass`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpIrPrepassTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src.Full (kissatModule)
open LeanQbe.T.Examples.Kissat.Proofs.Full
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
  | .load _ _ k | .store _ _ k | .call _ _ _ k => countPrefetchTF k
  | .jnz _ t e => countPrefetchTF t + countPrefetchTF e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countPrefetchBs bs + countPrefetchTF k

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

/-! ## 2b. `divConstFlat` Differential Regression Test -/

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
  ⟨[divConstFn], [], []⟩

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
  simp only [Bool.false_eq_true, ↓reduceIte]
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

/-! ## 2c. Synthetic `.prefetch` No-Op, Dead-Address Elimination, and `compileFlat` Parity -/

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
  ⟨[prefetchDeadAddrFn], [], []⟩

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

/-! ## 3. Opaque Typecheck Instantiation of `kissatFiOptDual_verified6` -/

private theorem kissatOptDual_opaque_inst {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDual_verified6 hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  kissatFiOptDual_runFastInterpRc_sound hc bs1 bs2 n hFit

private theorem kissatOptDualNoInl_opaque_inst {prog : Prog}
    (hc : FastInterp.compile (mkKissatFiOptDualNoInlMod ()) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDualNoInl_verified6 rfl hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  kissatFiOptDualNoInl_runFastInterpRc_sound rfl hc bs1 bs2 n hFit

private theorem bignumOpt_opaque_inst {prog : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    ∃ m' : Mem 64,
      BignumFiPost bs1.data.toList bs2.data.toList n
        (runFastInterpRc (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit).toBitVec m' :=
  bignumFiOpt_runFastInterpRc_sound hc bs1 bs2 n hFit

private theorem bignumOptWith_opaque_inst {prog : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit
      (fun rc mem' => ∃ m' : Mem 64,
        BignumFiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' ∧
        mem'.size = bs1.size + bs2.size + n) :=
  bignumFiOpt_runFastInterpWith_sound hc bs1 bs2 n hFit

/-! ## 3a. `kissatFiPlan` & `bignumFiOptMod` `#guard` Structural & Differential Checks -/

private def mkU64LEBA (xs : List UInt64) : ByteArray :=
  xs.foldl (fun acc v =>
    (List.range 8).foldl (fun a j =>
      a.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))) acc) ByteArray.empty

#guard
  let ka := planFor kissatFiPlan "kitten_analyze"
  let ks := planFor kissatFiPlan "kitten_solve"
  let km := planFor kissatFiPlan "kissat_minimize_literal"
  let ksb := planFor kissatFiPlan "kissat_shrink_block"
  ka.contains "kitten_move_to_front" &&
  ka.contains "kitten_watch_clause" &&
  ka.contains "kitten_backtrack" &&
  ks.contains "kitten_propagate" &&
  ks.contains "kitten_analyze" &&
  km.contains "kissat_minimize_mark" &&
  ksb.contains "kissat_shrink_lower_literal" &&
  (planFor bignumFiPlan "bn_divmod").contains "bn_cmp_fixed" &&
  (planFor bignumFiPlan "bn_divmod").contains "bn_zero" &&
  (kissatFiPlan.map Prod.fst).eraseDups == kissatFiPlan.map Prod.fst &&
  (bignumFiPlan.map Prod.fst).eraseDups == bignumFiPlan.map Prod.fst

#guard
  let mNoInl := fiPrepassNoInl bignumFiMod
  match hRaw : FastInterp.compile bignumFiMod,
        hNoInl : FastInterp.compile mNoInl,
        hOpt : FastInterp.compile bignumFiOptMod with
  | .ok pRaw, .ok pNoInl, .ok pOpt =>
    let vRaw := bignumFi_verified6 hRaw
    let vNoInl := bignumFiOptNoInl_verified6 rfl hNoInl
    let vOpt := bignumFiOpt_verified6 hOpt
    let irChecks :=
      pRaw.wf && pNoInl.wf && pOpt.wf &&
      hasCall (fnCodeSlice pRaw "bn_divmod") &&
      hasCall (fnCodeSlice pRaw "bn_mul") &&
      hasCall (fnCodeSlice pRaw "bn_add") &&
      !hasCall (fnCodeSlice pOpt "bn_divmod") &&
      !hasCall (fnCodeSlice pOpt "bn_mul") &&
      !hasCall (fnCodeSlice pOpt "bn_add") &&
      !hasCall (fnCodeSlice pOpt "bn_cmp") &&
      pOpt.code.any (fun | .shlI _ _ 3 _ => true | _ => false)
    let bsMul1 := mkU64LEBA [0, 0, 7, 3]
    let bsDiv1 := mkU64LEBA [2, 0, 100, 5]
    let bs2 := mkU64LEBA [3]
    if h1 : bsMul1.size + bs2.size + 128 < USize.size then
      if h2 : bsDiv1.size + bs2.size + 128 < USize.size then
        let rMul := runFastInterpRc vOpt bsMul1 bs2 128 trivial h1
        let rDiv := runFastInterpRc vOpt bsDiv1 bs2 128 trivial h2
        irChecks &&
        rMul == runFastInterpRc vRaw bsMul1 bs2 128 trivial h1 &&
        rMul == runFastInterpRc vNoInl bsMul1 bs2 128 trivial h1 &&
        rDiv == runFastInterpRc vRaw bsDiv1 bs2 128 trivial h2 &&
        rDiv == runFastInterpRc vNoInl bsDiv1 bs2 128 trivial h2
      else false
    else false
  | _, _, _ => false

/-! ## 3b. Fast Doubling `fiZerosBA` & `initMemRawFast` `#guard` Tests -/

#guard
  let b1 := toBA [1, 2, 3]
  let b2 := toBA [4, 5]
  [0, 1, 7, 64, 4097].all fun n =>
    (FastInterp.fiZerosBA n == zeroBytes n) &&
    (FastInterp.fiZerosBA n).size == n &&
    (initMemRawFast b1 b2 n == initMemRaw b1 b2 n) &&
    (initMemRawFast b1 b2 n).size == b1.size + b2.size + n

/-! ## 3c. Synthetic `.prefetch` in `455`-Fn `KissatFi` (`0` Traps, Raw & Prepass) -/

private def isKissatPfTarget (nm : Sym) : Bool :=
  nm == "kissat_solve_fi" || nm == "kissat_solve_bytes" || nm == "kissat_search_propagate" ||
  nm == "kissat_propagate_ignore_hot" || nm == "kissat_propagate_ignore" ||
  nm == "kissat_propagate_beyond_conflicts"

private def addSyntheticPrefetchBody (nm : Sym) :
    (as rs : List Ty) → Func as rs → Func as rs
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64], body =>
    if nm == "kissat_solve_fi" then
      fun V L (p1, l1, p2, l2, po, n, ()) =>
        .let_ (Op.mk (.mul i64) (.var l1, .imm 17#64, ())) fun (off, ()) =>
        .let_ (Op.mk (.add i64) (.var p1, .var off, ())) fun (addr, ()) =>
        .let_ (Op.mk (.prefetch .t0) (.var addr, ())) fun _ =>
        .let_ (Op.mk (.prefetch .t1) (.var p1, ())) fun _ =>
        body V L (p1, l1, p2, l2, po, n, ())
    else body
  | .bits 64 :: _, _, body =>
    if nm == "kissat_solve_bytes" || nm == "kissat_search_propagate" then
      fun V L (a0, restVs) =>
        .let_ (Op.mk (.prefetch .t0) (.var a0, ())) fun _ =>
        .let_ (Op.mk (.prefetch .t1) (.var a0, ())) fun _ =>
        body V L (a0, restVs)
    else body
  | _, _, body => body

private def addSyntheticPrefetchFn (f : Fn) : Fn :=
  { f with body := addSyntheticPrefetchBody f.name f.as f.rs f.body }

private theorem addSyntheticPrefetchBody_wf (nm : Sym) (as rs : List Ty) (body : Func as rs)
    (hf : body.Wf) : (addSyntheticPrefetchBody nm as rs body).Wf := by
  unfold addSyntheticPrefetchBody
  split
  · by_cases hnm : nm == "kissat_solve_fi"
    · simp only [hnm, ↓reduceIte]
      intro V₁ V₂ L₁ L₂ xs₁ xs₂
      rcases xs₁ with ⟨p1₁, l1₁, p2₁, l2₁, po₁, n₁, ⟨⟩⟩
      rcases xs₂ with ⟨p1₂, l1₂, p2₂, l2₂, po₂, n₂, ⟨⟩⟩
      have hl1 : ⟨i64, (l1₁, l1₂)⟩ ∈
          Tup.zip (as := [i64, i64, i64, i64, i64, i64])
            (p1₁, l1₁, p2₁, l2₁, po₁, n₁, ()) (p1₂, l1₂, p2₂, l2₂, po₂, n₂, ()) := by
        simp [Tup.zip]
      refine .let_ (.mk _ (.cons (.var hl1) (.cons (.imm _) .nil))) fun off₁ off₂ => ?_
      rcases off₁ with ⟨o1, ⟨⟩⟩; rcases off₂ with ⟨o2, ⟨⟩⟩
      refine .let_
        (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.var (by simp [Tup.zip])) .nil)))
        fun addr₁ addr₂ => ?_
      rcases addr₁ with ⟨a1, ⟨⟩⟩; rcases addr₂ with ⟨a2, ⟨⟩⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) .nil)) fun u₁ u₂ => ?_
      rcases u₁ with ⟨⟩; rcases u₂ with ⟨⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) .nil)) fun v₁ v₂ => ?_
      rcases v₁ with ⟨⟩; rcases v₂ with ⟨⟩
      exact (hf V₁ V₂ L₁ L₂ (p1₁, l1₁, p2₁, l2₁, po₁, n₁, ())
        (p1₂, l1₂, p2₂, l2₂, po₂, n₂, ())).weaken
        (fun p hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (fun _ hm => hm)
    · simp only [hnm, Bool.false_eq_true, ↓reduceIte]; exact hf
  · cases hnm : (nm == "kissat_solve_bytes" || nm == "kissat_search_propagate")
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf
    · simp only [↓reduceIte]
      intro V₁ V₂ L₁ L₂ xs₁ xs₂
      rcases xs₁ with ⟨a1, r1⟩; rcases xs₂ with ⟨a2, r2⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, i64])) .nil)) fun u₁ u₂ => ?_
      rcases u₁ with ⟨⟩; rcases u₂ with ⟨⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, i64])) .nil)) fun v₁ v₂ => ?_
      rcases v₁ with ⟨⟩; rcases v₂ with ⟨⟩
      simpa [Tup.zip] using hf V₁ V₂ L₁ L₂ (a1, r1) (a2, r2)
  · exact hf

private theorem addSyntheticPrefetchBody_callsOk {allowed : List SigEntry} {exits : List Sym}
    (nm : Sym) (as rs : List Ty) (body : Func as rs)
    (hc : (body (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((addSyntheticPrefetchBody nm as rs body) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  unfold addSyntheticPrefetchBody
  split
  · cases nm == "kissat_solve_fi" <;> exact hc
  · cases (nm == "kissat_solve_bytes" || nm == "kissat_search_propagate") <;> exact hc
  · exact hc

private theorem addSyntheticPrefetchBody_spec {Γ : Env}
    (nm : Sym) (as rs : List Ty) (body : Func as rs)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (h : Func.wp Γ body xs m Q X) :
    Func.wp Γ (addSyntheticPrefetchBody nm as rs body) xs m Q X := by
  unfold addSyntheticPrefetchBody
  split
  · cases nm == "kissat_solve_fi"
    · exact h
    · rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩; exact h
  · cases (nm == "kissat_solve_bytes" || nm == "kissat_search_propagate")
    · exact h
    · rcases xs with ⟨a0, restVs⟩; exact h
  · exact h

private def kissatFiPrefetchMod : Module :=
  kissatFiMod.mapFns addSyntheticPrefetchFn

private def selOptFn : Bool → Fn → Fn
  | true, f => fiPrepassFn f
  | false, f => f

private theorem selOptFn_name (b : Bool) (f : Fn) : (selOptFn b f).name = f.name := by
  cases b <;> rfl

private theorem selOptFn_as (b : Bool) (f : Fn) : (selOptFn b f).as = f.as := by
  cases b <;> rfl

private theorem selOptFn_rs (b : Bool) (f : Fn) : (selOptFn b f).rs = f.rs := by
  cases b <;> rfl

private theorem selOptFn_wf (b : Bool) (f : Fn) (hf : f.Wf) : (selOptFn b f).Wf := by
  cases b
  · exact hf
  · exact fiPrepassFn_wf f

private theorem selOptFn_callsOk {allowed : List SigEntry} {exits : List Sym}
    (b : Bool) (f : Fn) (hf : f.Wf) (hc : f.callsOk allowed exits) :
    (selOptFn b f).callsOk allowed exits := by
  cases b
  · exact hc
  · exact fiPrepassFn_callsOk hf hc

private theorem selOptFn_spec {Γ : Env} (b : Bool) (f : Fn) (hf : f.Wf) :
    ∀ xs m Q X,
      Func.wp Γ f.body (selOptFn_as b f ▸ xs) m
        (fun r m' => Q ((selOptFn_rs b f).symm ▸ r) m') X →
      Func.wp Γ (selOptFn b f).body xs m Q X := by
  cases b
  · intro xs m Q X hwp; exact hwp
  · intro xs m Q X hwp; exact fiPrepassFn_spec hf hwp

private def kissatFiPrefetchSelOptFn (f : Fn) : Fn :=
  selOptFn (isKissatPfTarget f.name) f

private def kissatFiPrefetchSelOptMod : Module :=
  kissatFiPrefetchMod.mapFns kissatFiPrefetchSelOptFn

private theorem kissatFiPrefetchMod_ok :
    ModuleOk (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchMod :=
  Module.mapFns_ok
    (kissatFiModOfDual_moduleOk kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f hf => addSyntheticPrefetchBody_wf f.name f.as f.rs f.body hf)
    (fun _ _ f _ hc => addSyntheticPrefetchBody_callsOk f.name f.as f.rs f.body hc)
    (fun f _ xs m Q X h => addSyntheticPrefetchBody_spec f.name f.as f.rs f.body xs m Q X h)

private theorem kissatFiPrefetch_entry_mem :
    addSyntheticPrefetchFn kissat_solve_fi ∈ kissatFiPrefetchMod.fns :=
  List.mem_map_of_mem (kissatFiModOf_entry_mem kissatDualPkg.toKissatUnsatPkg)

private theorem kissatFiPrefetch_spec6At :
    Spec6At (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchMod
      (addSyntheticPrefetchFn kissat_solve_fi)
      (fun _ _ _ => True) KissatFiBase0DualPost :=
  Spec6At.mapFns kissat_solve_fi_wf
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f _ xs m Q X h => addSyntheticPrefetchBody_spec f.name f.as f.rs f.body xs m Q X h)
    (kissatFiDual_spec6At kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)

private theorem kissatFiPrefetchSelOptMod_ok :
    ModuleOk (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchSelOptMod :=
  Module.mapFns_ok kissatFiPrefetchMod_ok
    (fun f => selOptFn_name _ f) (fun f => selOptFn_as _ f) (fun f => selOptFn_rs _ f)
    (fun f hf => selOptFn_wf _ f hf)
    (fun _ _ f hf hc => selOptFn_callsOk _ f hf hc)
    (fun f hf => selOptFn_spec _ f hf)

private theorem kissatFiPrefetchSelOpt_spec6At :
    Spec6At (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchSelOptMod
      (kissatFiPrefetchSelOptFn (addSyntheticPrefetchFn kissat_solve_fi))
      (fun _ _ _ => True) KissatFiBase0DualPost :=
  Spec6At.mapFns
    (addSyntheticPrefetchBody_wf kissat_solve_fi.name kissat_solve_fi.as kissat_solve_fi.rs
      kissat_solve_fi.body kissat_solve_fi_wf)
    (fun f => selOptFn_name _ f) (fun f => selOptFn_as _ f) (fun f => selOptFn_rs _ f)
    (fun f hf => selOptFn_spec _ f hf)
    kissatFiPrefetch_spec6At

private def sat3CnfStr : String :=
  "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"

private def php32CnfStr : String :=
  "p cnf 6 9\n1 2 0\n3 4 0\n5 6 0\n-1 -3 0\n-1 -5 0\n-3 -5 0\n-2 -4 0\n-2 -6 0\n-4 -6 0\n"

#guard
  let pfBase := kissatFiMod.fns.foldl
    (fun acc fn => acc + countPrefetchTF (reifyFunc fn.body)) 0
  let pfBefore := kissatFiPrefetchMod.fns.foldl
    (fun acc fn => acc + countPrefetchTF (reifyFunc fn.body)) 0
  let optFlatFns := kissatFiPrefetchMod.fns.map fun fn =>
    if isKissatPfTarget fn.name then fiPrepassFnTFlat fn else fnToTFlatFn fn
  let pfAfter := optFlatFns.foldl (fun acc fn => acc + countPrefetchTF fn.body) 0
  match hRaw : FastInterp.compile kissatFiPrefetchMod,
        hOpt : FastInterp.compile kissatFiPrefetchSelOptMod,
        FastInterp.compileFlat [] optFlatFns with
  | .ok pRaw, .ok pOpt, .ok pFlat =>
    let vRaw := Verified6.ofSpec kissatFiPrefetchMod_ok rfl kissatFiPrefetch_entry_mem
      kissatFiPrefetch_spec6At hRaw
    let vOpt := Verified6.ofSpec kissatFiPrefetchSelOptMod_ok rfl
      (List.mem_map_of_mem kissatFiPrefetch_entry_mem) kissatFiPrefetchSelOpt_spec6At hOpt
    let satBs1 := kissatFiInput1 100000000 sat3CnfStr.toUTF8
    let phpBs1 := kissatFiInput1 100000000 php32CnfStr.toUTF8
    let work := 256 * 1024
    let checks :=
      pfBase == 6 && pfBefore == pfBase + 6 && pfAfter == 0 &&
      pRaw.fns.size == kissatModule.fns.length + 1 && pRaw.wf &&
      pOpt.fns.size == kissatModule.fns.length + 1 && pOpt.wf &&
      pFlat == pOpt &&
      !hasTrap pRaw.code && !hasTrap pOpt.code &&
      hasMulI (fnCodeSlice pRaw "kissat_solve_fi") &&
      !hasMulI (fnCodeSlice pOpt "kissat_solve_fi")
    if h1 : satBs1.size + ByteArray.empty.size + work < USize.size then
      if h2 : phpBs1.size + ByteArray.empty.size + work < USize.size then
        checks &&
        runFastInterpRc vRaw satBs1 ByteArray.empty work trivial h1 == 10 &&
        runFastInterpRc vRaw phpBs1 ByteArray.empty work trivial h2 == 20 &&
        runFastInterpRc vOpt satBs1 ByteArray.empty work trivial h1 == 10 &&
        runFastInterpRc vOpt phpBs1 ByteArray.empty work trivial h2 == 20
      else false
    else false
  | _, _, _ => false

/-! ## 4. Single-Line Axiom Audit (`<= std3`) -/

#print axioms LeanQbe.T.FastInterp.fiZerosBA_eq_zeroBytes
#print axioms LeanQbe.T.FastInterp.initMemRawFast_eq
#print axioms LeanQbe.T.FastInterp.initMemRawFast_size
#print axioms LeanQbe.T.FastInterp.initMemRawFast_refines
#print axioms LeanQbe.T.FastInterp.runFastInterpWith_sound
#print axioms LeanQbe.T.FastInterp.fiOptFlat_eq
#print axioms LeanQbe.T.FastInterp.fiPrepassFlat_eq

#print axioms LeanQbe.T.Module.mapFns_names
#print axioms LeanQbe.T.Module.mapFns_sigs
#print axioms LeanQbe.T.Module.mapFns_externs
#print axioms LeanQbe.T.Module.mapFns_exits
#print axioms LeanQbe.T.Env.ofModule_mapFns
#print axioms LeanQbe.T.Module.mapFns_ok
#print axioms LeanQbe.T.Func.opt_callsOk

#print axioms LeanQbe.T.FastInterp.compileFlat_eq
#print axioms LeanQbe.T.FastInterp.TFlatPass.id
#print axioms LeanQbe.T.FastInterp.TFlatPass.comp
#print axioms LeanQbe.T.FastInterp.TFlatPass.ofEq
#print axioms LeanQbe.T.FastInterp.TFlatPass.ofPhoas
#print axioms LeanQbe.T.FastInterp.TFlatPass.foldl
#print axioms LeanQbe.T.FastInterp.TFlatPass.fn_callsOk
#print axioms LeanQbe.T.FastInterp.TFlatPass.fn_spec
#print axioms LeanQbe.T.FastInterp.stripPrefetchFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.stripPrefetchBFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.stripPrefetchFlat_tflatPass
#print axioms LeanQbe.T.FastInterp.FiPassKind.apply_tflatPass
#print axioms LeanQbe.T.FastInterp.runFiPasses_tflatPass
#print axioms LeanQbe.T.FastInterp.fiOptFlat_tflatPass
#print axioms LeanQbe.T.FastInterp.fiPrepassFlat_tflatPass
#print axioms LeanQbe.T.FastInterp.fiOptFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassFnTFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_wf
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_callsOk
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_spec
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInlTFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassTFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.compileFlat_fiPrepassNoInlTFlat
#print axioms LeanQbe.T.FastInterp.compileFlat_fiPrepassTFlat
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlatEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlat
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassFlatEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassFlat
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInl_ok
#print axioms LeanQbe.T.FastInterp.fiPrepass_ok
#print axioms LeanQbe.T.FastInterp.findFnOr_eq_of_mem_nodup
#print axioms LeanQbe.T.FastInterp.Spec6At.mapFns
#print axioms LeanQbe.T.FastInterp.inlinePlan_entry_mem
#print axioms LeanQbe.T.FastInterp.Spec6At.inlinePlan
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInl_entry_eq
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInl_entry_mem
#print axioms LeanQbe.T.FastInterp.Spec6At.fiPrepassNoInl
#print axioms LeanQbe.T.FastInterp.Spec6At.fiPrepassNoInl_findFnOr
#print axioms LeanQbe.T.FastInterp.inlinePlan_entry_name
#print axioms LeanQbe.T.FastInterp.fiPrepass_entry_eq
#print axioms LeanQbe.T.FastInterp.fiPrepass_entry_mem
#print axioms LeanQbe.T.FastInterp.fiPrepass_entry_name
#print axioms LeanQbe.T.FastInterp.Spec6At.fiPrepass
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInl
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepass

#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_pkg_verified6
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_pkg_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6_of_plan
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6_of
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_runFastInterpWith_sound
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDualNoInl_verified6
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDualNoInl_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiMod_ok
#print axioms LeanQbe.T.Examples.FastInterp.bignumFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.bignumFi_verified6
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6_of_plan
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6_of
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_runFastInterpWith_sound
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOptNoInl_verified6

end LeanQbeTest.T.FastInterpIrPrepassTest
