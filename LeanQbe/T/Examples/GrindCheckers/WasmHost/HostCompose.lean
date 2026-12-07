/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.WasmHost.HostProofs
public import LeanQbe.T.Wasm.Safety
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.FastInterp.DetBridgeLemmas
public import LeanQbe.T.Opt
public import LeanQbe.T.Inline
import LeanQbe.T.OptLemmas
import LeanQbe.T.InlineLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.WasmHost.HostCompose`: Reusable 3-Way Linked `QbeUnit` & `FastInterp` Kit

Composes ANY:
1. Validated callee-first acyclic Wasm-SFI solver guest (`wm : WModule`, `validateModule wm = true`,
   `wasmAcyclic wm = true`, `wm.auxBytes = 0`, exporting `guestName : (i32, i32, i32) -> i32`) —
   with **0 solver WP proof LOC** via `LeanQbe.T.Wasm.lowerModule_moduleOk`,
2. Verified acyclic C0 checker module (`checkerMod`, `ModuleOk checkerEnv checkerMod`, refining
   `CheckerBytesSpec PostProp` at `checkerName`), and
3. The generic TOCTOU host wrapper `mkGrindWasmHostMod entryName guestName checkerName`

into ONE self-contained acyclic `Module` (`grindWasmLinkedMod`), `QbeUnit` (`grindWasmUnit`),
zero-copyback `NativeProc` (`grindWasmProc`, for `LeanQbeNative` W^X JIT), `canon3BufAbi`
`NativeProc` (`grindWasmCanon3Proc`), and slot-allocated/fused `FastInterp` `Verified6` bundle
(`grindWasmVerified6` + `grindWasm_fastinterp_rc_sound`), all `<= std3` and arch-free!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.WasmHost

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.Native LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC

public section

/-! ## 1. `WasmSandboxEnvAny` Refinement for `(i32, i32, i32) → i32` Guests -/

private theorem wasm_tup2_ndrec {as bs : List Ty} (h : i64 :: i64 :: as = i64 :: i64 :: bs)
    (v0 v1 : BitVec 64) (xs : Tup Val as) :
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).1 = v0) ∧
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).2.1 = v1) := by
  have heq : as = bs := (List.cons.inj (List.cons.inj h).2).2
  subst heq
  exact ⟨rfl, rfl⟩

private theorem wasm_post_cast {m' : Mem 64} {Q : Post [i32, i64, i32]}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    {ft : WFuncTy} (hft : ft = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (hpost : ∀ ys mem',
      WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem') :
    ∀ ys, WasmPost true vmCtx memBase memLen memCap fuel ft.results R ys m' → (hb ▸ Q) ys m' := by
  subst hft
  intro ys hwp
  exact hpost ys m' hwp

/-- Bridge `wasmI32x3GuestSpec` to `WasmSandboxEnvAny wm` for any exit postcondition `X`. -/
public theorem wasmI32x3GuestSpec_to_sandboxAny {wm : WModule} {wf : WFunc} {guestName : Sym}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName) (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hsp : wasmI32x3GuestSpec xs m Q X) :
    WasmSandboxEnvAny wm guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a2, a3, a4, u⟩
  cases u
  rcases hsp with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hasEq : wasmAbiParams ((wm.types[wf.typeIdx]?).getD {}) = [i64, i64, i32, i32, i32] := by
    dsimp only [wasmAbiParams]; rw [hft]; rfl
  have hrsEq : wasmAbiResults ((wm.types[wf.typeIdx]?).getD {}) = [i32, i64, i32] := by
    dsimp only [wasmAbiResults]; rw [hft]; rfl
  have hcast := wasm_tup2_ndrec (as := [i32, i32, i32])
    (bs := ((wm.types[wf.typeIdx]?).getD {}).params.map WValTy.toTy)
    hasEq.symm vmCtx fuel (a2, a3, a4, ())
  refine ⟨fuel.toNat, wf, hwf, hasEq.symm, hrsEq.symm, hname.symm,
    Nat.le_of_eq (congrArg BitVec.toNat hcast.2), memBase, memLen, memCap, R, ?_, ?_⟩
  · rw [hcast.1, hmem]; exact hinv
  · intro ys m' hwp
    rw [hcast.1, hcast.2, hmem] at hwp
    exact wasm_post_cast hft hrsEq.symm hpost ys hwp

/-! ## 2. 3-Way Linked Module, Environment & `ModuleOk` Combinator -/

/-- Proof obligations to instantiate the generic Wasm-SFI Direct-Solver TOCTOU wrapper around
any acyclic Wasm guest `wm` and any verified C0 checker `checkerMod`. -/
public structure GrindWasmHyps (wm : WModule) (checkerMod : Module) (checkerEnv : Env)
    (entryName guestName checkerName : Sym) (PostProp : List UInt8 → Prop) : Prop where
  hv : validateModule wm = true
  haux : wm.auxBytes = 0
  hacyc : wasmAcyclic wm = true
  hmem : wm.memory.isSome = true
  guestFn : ∃ wf ∈ wm.funcs,
    wf.name = guestName ∧ ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩
  hChkOk : ModuleOk checkerEnv checkerMod
  hChkExt : checkerMod.externs = []
  hChkExits : checkerMod.exits = []
  hChkSig : (checkerName, [i64, i64, i64, i64, i64, i64], [i64]) ∈ checkerMod.fns.map Fn.sig
  hChkRef : ∀ xs m Q X, CheckerBytesSpec PostProp xs m Q X →
    checkerEnv checkerName [i64, i64, i64, i64, i64, i64] [i64] xs m Q X
  hDisjGC : ∀ s ∈ checkerMod.fns.map Fn.name, s ∉ wm.funcs.map WFunc.name
  hEntryNotG : entryName ∉ wm.funcs.map WFunc.name
  hEntryNotC : entryName ∉ checkerMod.fns.map Fn.name
  hEG : entryName ≠ guestName
  hEC : entryName ≠ checkerName
  hGC : guestName ≠ checkerName

/-- Self-contained acyclic 3-way linked module: `(lowerModule wm).link checkerMod` linked with
`mkGrindWasmHostMod entryName guestName checkerName` (`0` externs, `0` exits). -/
@[expose] public def grindWasmLinkedMod (wm : WModule) (checkerMod : Module)
    (entryName guestName checkerName : Sym) : Module :=
  ((lowerModule wm).link checkerMod).link (mkGrindWasmHostMod entryName guestName checkerName)

/-- Signature-disjoint 3-way linked environment for `grindWasmLinkedMod`. -/
@[expose] public def grindWasmLinkedEnv (wm : WModule) (checkerMod : Module) (checkerEnv : Env)
    (entryName guestName checkerName : Sym) (PostProp : List UInt8 → Prop) : Env :=
  Env.linkUnion ((lowerModule wm).link checkerMod)
    (Env.linkUnion (lowerModule wm) (WasmSandboxEnvAny wm) checkerMod checkerEnv)
    (mkGrindWasmHostMod entryName guestName checkerName)
    (grindWasmHostEnv entryName guestName checkerName PostProp)

public theorem grindWasmLinkedMod_externs (wm : WModule) (checkerMod : Module)
    (entryName guestName checkerName : Sym) :
    (grindWasmLinkedMod wm checkerMod entryName guestName checkerName).externs = [] := rfl

public theorem grindWasmEntry_mem (wm : WModule) (checkerMod : Module)
    (entryName guestName checkerName : Sym) :
    mkGrindWasmHostFn entryName guestName checkerName ∈
      (grindWasmLinkedMod wm checkerMod entryName guestName checkerName).fns := by
  simp [grindWasmLinkedMod, Module.link, mkGrindWasmHostMod]

private theorem lowerModule_names_eq (wm : WModule) :
    (lowerModule wm).names = wm.funcs.map WFunc.name := by
  simp only [Module.names, lowerModule, List.map_nil, List.append_nil, List.map_map]
  exact List.map_congr_left (fun _ _ => rfl)

private theorem lowerModule_guest_sig {wm : WModule} {wf : WFunc} {guestName : Sym}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩) :
    (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈ (lowerModule wm).sigs := by
  simp only [Module.sigs, lowerModule, List.map_nil, List.append_nil, List.mem_map]
  refine ⟨lowerFn wm wf, ⟨wf, hwf, rfl⟩, ?_⟩
  simp [Fn.sig, lowerFn, hname, hft, wasmAbiResults]

/-- **Universal 3-way `ModuleOk` theorem (`<= std3`, `0` solver WP LOC!)**: composes any validated
callee-first Wasm guest with any verified C0 checker behind the reusable TOCTOU host wrapper. -/
public theorem grindWasmLinkedMod_ok {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp) :
    ModuleOk (grindWasmLinkedEnv wm checkerMod checkerEnv entryName guestName checkerName PostProp)
      (grindWasmLinkedMod wm checkerMod entryName guestName checkerName) := by
  have hGuestOk : ModuleOk (WasmSandboxEnvAny wm) (lowerModule wm) :=
    lowerModule_moduleOk H.hv H.haux (lowerModule_checkAcyclic H.hv H.hacyc)
  have hGC_Ok : ModuleOk
      (Env.linkUnion (lowerModule wm) (WasmSandboxEnvAny wm) checkerMod checkerEnv)
      ((lowerModule wm).link checkerMod) := by
    refine ModuleOk.link hGuestOk H.hChkOk rfl H.hChkExits ?_ ?_ ?_
    · intro s hs; rw [lowerModule_names_eq]; exact H.hDisjGC s hs
    · intro s hs; simp [H.hChkExt] at hs
    · intro e he; simp [H.hChkExt] at he
  have hHostOk := mkGrindWasmHostMod_ok entryName guestName checkerName PostProp H.hEG H.hEC H.hGC
  obtain ⟨wf, hwf, hwname, hwft⟩ := H.guestFn
  have hGuestSig : (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      (lowerModule wm).sigs := lowerModule_guest_sig hwf hwname hwft
  have hGuestSig12 : (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      ((lowerModule wm).link checkerMod).sigs := by
    simp only [Module.sigs, Module.link, lowerModule, List.map_nil, List.append_nil,
      List.map_append, List.mem_append] at hGuestSig ⊢
    exact Or.inl hGuestSig
  have hChkSig12 : (checkerName, [i64, i64, i64, i64, i64, i64], [i64]) ∈
      ((lowerModule wm).link checkerMod).sigs := by
    simp only [Module.sigs, Module.link, lowerModule, List.map_nil, List.append_nil,
      List.map_append, List.mem_append]
    exact Or.inr H.hChkSig
  refine ModuleOk.link hGC_Ok hHostOk rfl rfl ?_ ?_ ?_
  · intro s hs
    simp only [mkGrindWasmHostMod, mkGrindWasmHostFn, List.map_cons, List.map_nil,
      List.mem_singleton] at hs
    subst hs
    simp only [Module.names, Module.link, lowerModule, List.map_nil, List.append_nil,
      List.map_append, List.mem_append, List.map_map]
    rintro (h1 | h2)
    · exact H.hEntryNotG (by simpa [Function.comp_def, lowerFn] using h1)
    · exact H.hEntryNotC h2
  · intro s hs
    simp only [mkGrindWasmHostMod, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hGuestSig12
    · exact hChkSig12
  · intro e he xs m Q X hsp
    simp only [mkGrindWasmHostMod, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hne1 : ¬ (guestName = entryName ∧ [i64, i64, i32, i32, i32] =
          [i64, i64, i64, i64, i64, i64] ∧ [i32, i64, i32] = [i64]) := fun h => H.hEG h.1.symm
      simp only [wasmI32x3GuestExtern, grindWasmHostEnv, hne1, ↓reduceDIte, and_self] at hsp
      exact Env.linkUnion_inl hGuestSig
        (wasmI32x3GuestSpec_to_sandboxAny hwf hwname H.hmem hwft hsp)
    · simp only [checkerBytesExtern, grindWasmHostEnv] at hsp
      have hne2 : ¬ (checkerName = guestName ∧ [i64, i64, i64, i64, i64, i64] =
          [i64, i64, i32, i32, i32] ∧ [i64] = [i32, i64, i32]) := fun h => H.hGC h.1.symm
      simp only [hne2, ↓reduceDIte, and_self] at hsp
      split at hsp <;> exact Env.linkUnion_inr H.hChkSig (H.hChkRef xs m Q X hsp)

/-- Entry-point WP lemma extracting `Func.wp` in `grindWasmLinkedEnv` (for `QbeCallSpec`). -/
public theorem grindWasmEntry_wp {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : CheckerBytesSpec PostProp xs m Q X) :
    Func.wp (grindWasmLinkedEnv wm checkerMod checkerEnv entryName guestName checkerName PostProp)
      (mkGrindWasmHostFn entryName guestName checkerName).body xs m Q X := by
  have hOk := grindWasmLinkedMod_ok H
  have hmem := grindWasmEntry_mem wm checkerMod entryName guestName checkerName
  have hsig : (entryName, [i64, i64, i64, i64, i64, i64], [i64]) ∈
      (mkGrindWasmHostMod entryName guestName checkerName).fns.map Fn.sig := by
    simp only [mkGrindWasmHostMod, mkGrindWasmHostFn, Fn.sig, List.map_cons, List.map_nil,
      List.mem_cons, true_or]
  have hrow : grindWasmLinkedEnv wm checkerMod checkerEnv entryName guestName checkerName PostProp
      entryName [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
    Env.linkUnion_inr hsig (by simp only [grindWasmHostEnv, and_self, ↓reduceDIte]; exact hspec)
  exact hOk.wp_mem hmem hrow

/-- Entry-point WP lemma in `Env.ofModule` (for `FastInterp` `Spec6At`). -/
public theorem grindWasmEntry_ofModule_wp {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : CheckerBytesSpec PostProp xs m Q X) :
    Func.wp
      (Env.ofModule (grindWasmLinkedMod wm checkerMod entryName guestName checkerName)
        (grindWasmLinkedEnv wm checkerMod checkerEnv entryName guestName checkerName PostProp))
      (mkGrindWasmHostFn entryName guestName checkerName).body xs m Q X := by
  have hOk := grindWasmLinkedMod_ok H
  have hmem := grindWasmEntry_mem wm checkerMod entryName guestName checkerName
  have hsig : (entryName, [i64, i64, i64, i64, i64, i64], [i64]) ∈
      (mkGrindWasmHostMod entryName guestName checkerName).fns.map Fn.sig := by
    simp only [mkGrindWasmHostMod, mkGrindWasmHostFn, Fn.sig, List.map_cons, List.map_nil,
      List.mem_cons, true_or]
  have hrow : grindWasmLinkedEnv wm checkerMod checkerEnv entryName guestName checkerName PostProp
      entryName [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
    Env.linkUnion_inr hsig (by simp only [grindWasmHostEnv, and_self, ↓reduceDIte]; exact hspec)
  exact hOk.ofModule.wp_mem hmem ⟨List.mem_append_left _ (List.mem_map_of_mem hmem), hrow⟩

/-! ## 3. `QbeUnit`, `NativeProc` (Zero-Copyback & `canon3BufAbi`), and `FastInterp` `Verified6` -/

/-- Verified self-contained `QbeUnit` for any `GrindWasmHyps` instantiation. -/
@[expose] public def grindWasmUnit {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp) :
    QbeUnit :=
  ⟨grindWasmLinkedMod wm checkerMod entryName guestName checkerName,
   grindWasmLinkedEnv wm checkerMod checkerEnv entryName guestName checkerName PostProp,
   grindWasmLinkedMod_ok H⟩

/-- Certified interpreter realization of `grindWasmUnit H`. -/
@[expose] public def grindWasmInterpReal {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp) :
    InterpRealization (grindWasmUnit H) :=
  InterpRealization.ofUnit (grindWasmUnit H) rfl

/-- Zero-copyback 6-arg ABI `(prob, plen, aux, alen, work, wlen)` (`outs = #[]`). -/
@[expose] public def grindWasmAbi (workLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Length-only arena domain for zero-copyback `grindWasmAbi workLen`. -/
@[expose] public def grindWasmDom (workLen : Nat) : NativeDom :=
  nativeArenaDom (grindWasmAbi workLen) maxNativeArenaBytes

/-- Length-only arena domain for `canon3BufAbi workLen`. -/
@[expose] public def grindWasmCanon3Dom (workLen : Nat) : NativeDom :=
  nativeArenaDom (canon3BufAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: `rc = 1#64` implies `PostProp ins[0]`. -/
@[expose] public def grindWasmPost (PostProp : List UInt8 → Prop) : NativePost :=
  fun ins obs => obs.rc = 1#64 → (h : 0 < ins.size) → PostProp ins[0]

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

/-- Generic arch-free `QbeCallSpec` under zero-copyback `grindWasmAbi workLen` (for `LeanQbeNative`
W^X JIT realization!). -/
public theorem grindWasm_callSpec {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    (workLen : Nat) :
    QbeCallSpec (grindWasmUnit H) entryName (grindWasmAbi workLen)
      (grindWasmDom workLen) (grindWasmPost PostProp) := by
  refine ⟨(mkGrindWasmHostFn entryName guestName checkerName).body, ?_, rfl, fun _ h => h, ?_⟩
  · exact grindWasmEntry_mem wm checkerMod entryName guestName checkerName
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : (grindWasmAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (grindWasmAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + workLen ≤ 2 ^ 40 := by
    have hx := _root_.of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [grindWasmAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, grindWasmAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscrLen1 : scrBufs.length = 1 := by simpa [grindWasmAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = workLen := by
      have := hscrEq 0 (by simp [grindWasmAbi, NativeAbi.ofArgs])
      simp [grindWasmAbi, NativeAbi.ofArgs] at this; rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    refine grindWasmEntry_wp H
      ⟨b0, b1, b2, arenaMem inRest, arena_3buf_bytes hm,
        toNat_ofNat_64 (n := b0.length) (by omega),
        toNat_ofNat_64 (n := b1.length) (by omega),
        toNat_ofNat_64 (n := b2.length) (by omega),
        by omega, by omega, by omega, fun rc _ _ _ _ hrc =>
          ⟨#[], ArenaReadsOuts.empty, fun h1 _ => by rw [← hb0]; exact hrc h1⟩⟩
  · simp at hscrLen1

/-- Generic arch-free `QbeCallSpec` under `canon3BufAbi workLen`. -/
public theorem grindWasm_callSpec_canon3Buf {wm : WModule} {checkerMod : Module}
    {checkerEnv : Env} {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    (workLen : Nat) :
    QbeCallSpec (grindWasmUnit H) entryName (canon3BufAbi workLen)
      (grindWasmCanon3Dom workLen) (grindWasmPost PostProp) := by
  refine ⟨(mkGrindWasmHostFn entryName guestName checkerName).body, ?_, ?_, fun _ h => h, ?_⟩
  · exact grindWasmEntry_mem wm checkerMod entryName guestName checkerName
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, canon3BufAbi]
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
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
    refine grindWasmEntry_wp H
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

/-- Zero-copyback `NativeProc` for any `GrindWasmHyps` instantiation (`LeanQbeNative` W^X JIT). -/
@[expose] public def grindWasmProc {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    (workLen : Nat) : NativeProc where
  unit := grindWasmUnit H
  fn := entryName
  abi := grindWasmAbi workLen
  dom := grindWasmDom workLen
  post := grindWasmPost PostProp
  spec := grindWasm_callSpec H workLen

/-- `canon3BufAbi` `NativeProc` for any `GrindWasmHyps` instantiation. -/
@[expose] public def grindWasmCanon3Proc {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    (workLen : Nat) : NativeProc where
  unit := grindWasmUnit H
  fn := entryName
  abi := canon3BufAbi workLen
  dom := grindWasmCanon3Dom workLen
  post := grindWasmPost PostProp
  spec := grindWasm_callSpec_canon3Buf H workLen

/-- Decidable domain witness helper for `grindWasmDom`. -/
public theorem grindWasmDom_of_le {w : Nat} {a b : List UInt8}
    (h : a.length + b.length + w ≤ maxNativeArenaBytes) :
    grindWasmDom w #[a, b] = true := by
  simp only [grindWasmDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, grindWasmAbi,
    NativeAbi.ofArgs], ?_⟩
  simp only [grindWasmAbi, NativeAbi.ofArgs, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- Decidable domain witness helper for `grindWasmCanon3Dom`. -/
public theorem grindWasmCanon3Dom_of_le {w : Nat} {a b : List UInt8}
    (h : a.length + b.length + w ≤ maxNativeArenaBytes) :
    grindWasmCanon3Dom w #[a, b] = true := by
  simp only [grindWasmCanon3Dom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, canon3BufAbi], ?_⟩
  simp only [canon3BufAbi, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-! ## 4. Direct Arbitrary-`workLen` `FastInterp` `Verified6` (`SlotAlloc` + `Fuse` + `Pack64`) -/

/-- Base-0 `FastInterp` precondition (`prob`, `aux`, `work` each `< 2^60` bytes). -/
@[expose] public def GrindWasmFiPre (prob aux : List UInt8) (workLen : Nat) : Prop :=
  prob.length < 2 ^ 60 ∧ aux.length < 2 ^ 60 ∧ workLen < 2 ^ 60

/-- Base-0 `FastInterp` postcondition certifying `PostProp prob` whenever `rc = 1`. -/
@[expose] public def GrindWasmFiPost (PostProp : List UInt8 → Prop)
    (prob _aux : List UInt8) (_workLen : Nat) (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  rc = 1#64 → PostProp prob

/-- Direct arbitrary-`workLen` `Spec6At` contract (zero `Exists.choose`, zero output copy!). -/
public theorem grindWasm_spec6At {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp) :
    Spec6At
      (grindWasmLinkedEnv wm checkerMod checkerEnv entryName guestName checkerName PostProp)
      (grindWasmLinkedMod wm checkerMod entryName guestName checkerName)
      (mkGrindWasmHostFn entryName guestName checkerName)
      GrindWasmFiPre (GrindWasmFiPost PostProp) := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ _ _ _ hm
  have hreg : (region po' n ⋆ (bytes p1' bs1 ⋆ bytes p2' bs2)) m := by
    framecalc using hm
  obtain ⟨wb, hwbl, hmWb⟩ := region_sep_elim hreg
  have hm3 : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ bytes po' wb ⋆ emp) m := by
    change (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ Eq (wb.At po') ⋆ emp) m
    framecalc using hmWb
  exact grindWasmEntry_ofModule_wp H
    (Q := fun r m' => GrindWasmFiPost PostProp bs1 bs2 n r.1 m')
    ⟨bs1, bs2, wb, emp, hm3,
      toNat_ofNat_64 (by omega), toNat_ofNat_64 (by omega),
      (toNat_ofNat_64 (by omega)).trans hwbl.symm,
      h1, h2, hwbl ▸ h3, fun _ _ _ _ _ hok => hok⟩

/-- Unoptimized `Verified6` bundle for `grindWasmLinkedMod`. -/
@[expose] public def grindWasmVerified6Raw {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    {P : Prog}
    (hc : FastInterp.compile (grindWasmLinkedMod wm checkerMod entryName guestName checkerName) =
      .ok P) : Verified6 :=
  Verified6.ofSpec (grindWasmLinkedMod_ok H)
    (grindWasmLinkedMod_externs wm checkerMod entryName guestName checkerName)
    (grindWasmEntry_mem wm checkerMod entryName guestName checkerName)
    (grindWasm_spec6At H) hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle for `grindWasmLinkedMod`
(`<= std3`, works for ANY `workLen` and runs with `Pack64` + `LimbKernel`!). -/
@[expose] public def grindWasmVerified6 {wm : WModule} {checkerMod : Module} {checkerEnv : Env}
    {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    {P : Prog}
    (hc : FastInterp.compile (grindWasmLinkedMod wm checkerMod entryName guestName checkerName) =
      .ok P) : Verified6 :=
  (grindWasmVerified6Raw H hc).slotAlloc.fuse

/-- Soundness corollary for `runFastInterpPackedRc (grindWasmVerified6 H hc) ... = 1` (`<= std3`):
zero certificate input, zero Lean Meta solver time! -/
public theorem grindWasm_fastinterp_rc_sound {wm : WModule} {checkerMod : Module}
    {checkerEnv : Env} {entryName guestName checkerName : Sym} {PostProp : List UInt8 → Prop}
    (H : GrindWasmHyps wm checkerMod checkerEnv entryName guestName checkerName PostProp)
    {P : Prog}
    (hc : FastInterp.compile (grindWasmLinkedMod wm checkerMod entryName guestName checkerName) =
      .ok P)
    (pp : PackedProg := (grindWasmVerified6 H hc).pack64)
    (probBA auxBA : ByteArray) (workLen : Nat)
    (hPre : GrindWasmFiPre probBA.data.toList auxBA.data.toList workLen)
    (hFit : probBA.size + auxBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (grindWasmVerified6 H hc) pp probBA auxBA workLen hPre hFit = 1) :
    PostProp probBA.data.toList := by
  obtain ⟨_, _, _, _, hpost⟩ :=
    runFastInterpPackedRc_post (grindWasmVerified6 H hc) pp probBA auxBA workLen hPre hFit
  exact hpost (congrArg UInt64.toBitVec h1)

/-! ## 5. `Fn.renorm` / Materialized `TFlatFn` Module Bridges (For Staged Native `LinkedCert`) -/

private theorem map_renorm_append_split :
    ∀ (l : List Fn) (pre : List Fn) (a : Fn) (post : List Fn),
      l.map Fn.renorm = pre ++ a :: post →
      ∃ pre₀ a₀ post₀, l = pre₀ ++ a₀ :: post₀ ∧
        pre = pre₀.map Fn.renorm ∧ a = Fn.renorm a₀ ∧ post = post₀.map Fn.renorm
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | x :: xs, [], a, post, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨[], x, xs, rfl, rfl, h.1.symm, h.2.symm⟩
  | x :: xs, p :: ps, a, post, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨pre₀, a₀, post₀, hl, hpre, ha, hpost⟩ := map_renorm_append_split xs ps a post h.2
    exact ⟨x :: pre₀, a₀, post₀, by simp [hl], by simp [h.1, hpre], ha, hpost⟩

/-- AST renormalization (`Fn.renorm`) preserves `ModuleOk Γ` for any acyclic verified module. -/
public theorem moduleOk_renorm {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ { M with fns := M.fns.map Fn.renorm } := by
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · have hnames : ({ M with fns := M.fns.map Fn.renorm } : Module).names = M.names := by
      simp [Module.names, List.map_map, Function.comp_def, Fn.renorm]
    show ({ M with fns := M.fns.map Fn.renorm } : Module).names.Nodup
    exact hnames ▸ hM.nodup
  · obtain ⟨pre₀, fn₀, post₀, hl, hpre, rfl, _⟩ :=
      map_renorm_append_split M.fns pre fn post hsplit
    obtain ⟨hwf₀, hcalls₀, hspec₀⟩ := hM.fnsOk pre₀ fn₀ post₀ hl
    have hsig : pre.map Fn.sig = pre₀.map Fn.sig := by
      rw [hpre, List.map_map]; congr 1
    refine ⟨Fn.renorm_wf fn₀, ?_, fun xs m Q X hg => Fn.renorm_spec hwf₀ (hspec₀ xs m Q X hg)⟩
    simpa [Fn.callsOk, Fn.renorm, hsig] using Func.renorm_callsOk hwf₀ hcalls₀

/-- Transport `ModuleOk Γ M` to any materialized `TFlatFn` module `M'` whose functions equal
`M.fns.map Fn.renorm`. -/
public theorem moduleOk_of_renorm_eq {Γ : Env} {M M' : Module} (hM : ModuleOk Γ M)
    (hfns : M'.fns = M.fns.map Fn.renorm) (hext : M'.externs = M.externs)
    (hex : M'.exits = M.exits) : ModuleOk Γ M' := by
  cases M' with
  | mk fns' ext' ex' =>
    simp only at hfns hext hex
    subst hfns hext hex
    exact moduleOk_renorm hM

/-- Transport any `QbeCallSpec` across a materialized `TFlatFn` / `Fn.renorm` module `M'`. -/
public theorem qbeCallSpec_renorm {U : QbeUnit} {M' : Module}
    (hfns : M'.fns = U.mod.fns.map Fn.renorm) (hext : M'.externs = U.mod.externs)
    (hex : M'.exits = U.mod.exits)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hSpec : QbeCallSpec U fn abi dom post) :
    QbeCallSpec ⟨M', U.env, moduleOk_of_renorm_eq U.modOk hfns hext hex⟩ fn abi dom post := by
  rcases hSpec with ⟨body, hmem, hscr, hmono, hwp⟩
  refine ⟨Func.renorm body, ?_, hscr, hmono, ?_⟩
  · rw [hfns]
    exact List.mem_map.mpr ⟨⟨fn, nativeSig abi.args.toList, [i64], body⟩, hmem, rfl⟩
  · obtain ⟨pre, postF, hsp⟩ := List.append_of_mem hmem
    have hwf : body.Wf := (U.modOk.fnsOk pre _ postF hsp).1
    intro ins hdom inBufs scrBufs hin hscr' hnwi hnws m hm
    exact Func.renorm_spec hwf (hwp ins hdom inBufs scrBufs hin hscr' hnwi hnws m hm)

/-- Per-function zero-inlining + AST renormalization transform matching single-function
`inline_mod! ... (InlinePolicy.const 0)`. -/
@[expose] public def fnRenormNil (fn : Fn) : Fn :=
  Fn.renorm (fn.inline [])

private theorem map_renormNil_append_split :
    ∀ (l : List Fn) (pre : List Fn) (a : Fn) (post : List Fn),
      l.map fnRenormNil = pre ++ a :: post →
      ∃ pre₀ a₀ post₀, l = pre₀ ++ a₀ :: post₀ ∧
        pre = pre₀.map fnRenormNil ∧ a = fnRenormNil a₀ ∧ post = post₀.map fnRenormNil
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | x :: xs, [], a, post, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨[], x, xs, rfl, rfl, h.1.symm, h.2.symm⟩
  | x :: xs, p :: ps, a, post, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨pre₀, a₀, post₀, hl, hpre, ha, hpost⟩ := map_renormNil_append_split xs ps a post h.2
    exact ⟨x :: pre₀, a₀, post₀, by simp [hl], by simp [h.1, hpre], ha, hpost⟩

/-- `fnRenormNil` preserves `ModuleOk Γ` for any acyclic verified module. -/
public theorem moduleOk_renormNil {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ { M with fns := M.fns.map fnRenormNil } := by
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · have hnames : ({ M with fns := M.fns.map fnRenormNil } : Module).names = M.names := by
      simp [Module.names, List.map_map, Function.comp_def, fnRenormNil, Fn.renorm, Fn.inline]
    show ({ M with fns := M.fns.map fnRenormNil } : Module).names.Nodup
    exact hnames ▸ hM.nodup
  · obtain ⟨pre₀, fn₀, post₀, hl, hpre, rfl, _⟩ :=
      map_renormNil_append_split M.fns pre fn post hsplit
    obtain ⟨hwf₀, hcalls₀, hspec₀⟩ := hM.fnsOk pre₀ fn₀ post₀ hl
    have hsig : pre.map Fn.sig = pre₀.map Fn.sig := by
      rw [hpre, List.map_map]
      apply List.map_congr_left
      intro f _; rfl
    have hwf1 : (fn₀.inline []).Wf := Fn.inline_wf (fun _ h => by cases h) hwf₀
    have hcalls1 : (fn₀.inline []).callsOk (pre₀.map Fn.sig ++ M.externs.map Extern.sig) M.exits :=
      inline_callsOk (fun _ h => by cases h) _ hcalls₀
    refine ⟨Fn.renorm_wf (fn₀.inline []), ?_, fun xs m Q X hg =>
      Fn.renorm_spec hwf1 (Fn.inline_spec (fun _ h => by cases h) fn₀ (hspec₀ xs m Q X hg))⟩
    simpa [Fn.callsOk, fnRenormNil, Fn.renorm, Fn.inline, hsig] using
      Func.renorm_callsOk hwf1 hcalls1

/-- Transport `ModuleOk Γ M` to any materialized `TFlatFn` module `M'` whose functions equal
`M.fns.map fnRenormNil`. -/
public theorem moduleOk_of_renormNil_eq {Γ : Env} {M M' : Module} (hM : ModuleOk Γ M)
    (hfns : M'.fns = M.fns.map fnRenormNil) (hext : M'.externs = M.externs)
    (hex : M'.exits = M.exits) : ModuleOk Γ M' := by
  cases M' with
  | mk fns' ext' ex' =>
    simp only at hfns hext hex
    subst hfns hext hex
    exact moduleOk_renormNil hM

/-- Transport any `QbeCallSpec` across a materialized `TFlatFn` / `fnRenormNil` module `M'`. -/
public theorem qbeCallSpec_renormNil {U : QbeUnit} {M' : Module}
    (hfns : M'.fns = U.mod.fns.map fnRenormNil) (hext : M'.externs = U.mod.externs)
    (hex : M'.exits = U.mod.exits)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hSpec : QbeCallSpec U fn abi dom post) :
    QbeCallSpec ⟨M', U.env, moduleOk_of_renormNil_eq U.modOk hfns hext hex⟩ fn abi dom post := by
  rcases hSpec with ⟨body, hmem, hscr, hmono, hwp⟩
  refine ⟨Func.renorm (Func.inline [] body), ?_, hscr, hmono, ?_⟩
  · rw [hfns]
    exact List.mem_map.mpr ⟨⟨fn, nativeSig abi.args.toList, [i64], body⟩, hmem, rfl⟩
  · obtain ⟨pre, postF, hsp⟩ := List.append_of_mem hmem
    have hwf : body.Wf := (U.modOk.fnsOk pre _ postF hsp).1
    have hwf1 : (Func.inline [] body).Wf := Func.inline_wf (fun _ h => by cases h) hwf
    intro ins hdom inBufs scrBufs hin hscr' hnwi hnws m hm
    exact Func.renorm_spec hwf1
      (Func.inline_spec (fun _ h => by cases h) body
        (hwp ins hdom inBufs scrBufs hin hscr' hnwi hnws m hm))

end

end LeanQbe.T.Examples.GrindCheckers.WasmHost
