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
  ka.contains "kitten_assign" &&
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

#print axioms LeanQbe.T.FastInterp.fiOptFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.denoteFunc_fiOptFlat
#print axioms LeanQbe.T.FastInterp.fiPrepassFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.denoteFunc_fiPrepassFlat
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_body_eq
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_wf
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_callsOk
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_spec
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
