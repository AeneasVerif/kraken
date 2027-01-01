/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.MainFlat
public import LeanQbe.T.Wasm.HostGuestLink
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Arisca.Build.GuestFlat
import LeanQbe.T.MainLemmas
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.LinkScc
import LeanQbe.T.WPLemmas
import LeanQbe.T.AbiLemmas

/-!
# Fast `-O0` / `simplifyGroup` No-Layout Guest Cert Kit (`NativeAriscaWasm.GuestO0Kit`)

Defines `x64RawIsa` / `x64RawTarget` (identical to `x64Target` with `postPair? := none`, so
`x64RawTarget.FnSpec = x64Target.FnSpec` and `x64RawTarget.LabelsUnique = x64Target.LabelsUnique`
definitionally) and lightweight per-function `GuestFnCert` certificates verified directly via
`compileFnWithCfg_correct_iso` + `compileFlatFnWithCfg_eq_compileFnWithCfg` (`<= std3`, `0` sorry).

- `304/310` guest functions compile under `OptConfig.o0` (only `legalFlat` + `Rega.lowerFlatFn`).
- `6/310` guest functions compile under `guestCfgSg` (`simplifyGroup` + `Rega.lowerFlatFn`).
- Chained in callee-first topological order via `O(#edges)` index verification (`checkGuestChain`),
  delivering closed `x64Target.FnSpec host "arisca_wasm_solve_aig" wasmI32x3GuestSpec 30720 0`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Kit

open Std Std.ExtHashMap
open Kraken.X64
open Kraken (Layout)
open LeanQbe.T LeanQbe.T.LinkScc LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink LeanQbe.T.Amd64
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat

/-! ## 1. `x64RawTarget` (`postPair? := none`) & O(#edges) Chain Check -/

/-- SysV x86-64 `Target` over `x64RawIsa` (`FnSpec`, `Defined`, and `LabelsUnique` are
definitionally equal to `x64Target`). -/
@[expose, reducible] def x64RawTarget : Target where
  toIsa := x64RawIsa
  mach := x64Mach
  gprSpec := x64_gprSpec
  frameSpec := x64FrameTarget
  vecSpec := x64_vecSpec
  gprSpecExt := x64_gprSpecExt

/-- Check one `extIn` entry against `acc` at index `idx` via `SigEntry.beq` + `Nat.beq`. -/
@[expose] def checkExtEntryAt (acc : Array (SigEntry × Nat))
    (p : SigEntry × Nat) (idx : Nat) : Bool :=
  match acc[idx]? with
  | some q => SigEntry.beq p.1 q.1 && (p.2 == q.2)
  | none => false

/-- O(`extIn.length`) index-guided inclusion check `extIn ⊆ acc`. -/
@[expose] def checkExtIdxs (acc : Array (SigEntry × Nat)) :
    List (SigEntry × Nat) → List Nat → Bool
  | [], [] => true
  | p :: ps, i :: is => checkExtEntryAt acc p i && checkExtIdxs acc ps is
  | _, _ => false

/-- O(`#edges`) chain check across a topological list of `GuestFnCert`s using index hints. -/
@[expose] def checkGuestChain (acc : Array (SigEntry × Nat)) :
    List GuestFnCert → List (List Nat) → Bool
  | [], [] => true
  | c :: cs, is :: iss =>
    checkExtIdxs acc c.extIn is && checkGuestChain (acc.push (c.sig, c.bnd)) cs iss
  | _, _ => false

/-- Final accumulated `(sig, bound)` array after threading `cs` onto `acc`. -/
@[expose] def guestChainAcc (acc : Array (SigEntry × Nat)) :
    List GuestFnCert → Array (SigEntry × Nat)
  | [] => acc
  | c :: cs => guestChainAcc (acc.push (c.sig, c.bnd)) cs

private theorem checkExtIdxs_mem {acc : Array (SigEntry × Nat)} :
    ∀ {ps : List (SigEntry × Nat)} {is : List Nat},
      checkExtIdxs acc ps is = true →
      ∀ p ∈ ps, ∃ i : Nat, acc[i]? = some p
  | [], [], _, _, hp => nomatch hp
  | _ :: _, [], h, _, _ => by simp [checkExtIdxs] at h
  | [], _ :: _, h, _, _ => by simp [checkExtIdxs] at h
  | p :: ps, i :: is, h, q, hq => by
    simp only [checkExtIdxs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · dsimp only [checkExtEntryAt] at h
      cases hget : acc[i]? with
      | none => rw [hget] at h; simp at h
      | some a =>
        rw [hget] at h
        simp only [Bool.and_eq_true] at h
        have h1 : q.1 = a.1 := SigEntry.beq_iff_eq.mp h.1.1
        have h2 : q.2 = a.2 := eq_of_beq h.1.2
        have hqa : q = a := Prod.ext h1 h2
        exact ⟨i, hqa ▸ hget⟩
    · exact checkExtIdxs_mem h.2 q hq'

/-! ## 4. Soundness Bridge to `x64Target.FnSpec` (`<= std3`) -/

private theorem wfunc_eq_of_name_eq :
    ∀ {l : List WFunc} {a b : WFunc},
      (l.map WFunc.name).Nodup → a ∈ l → b ∈ l → a.name = b.name → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | hd :: tl, a, b, hnd, ha, hb, hnm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hnm.symm (hnd.1 b hb')
    · exact absurd hnm (hnd.1 a ha')
    · exact wfunc_eq_of_name_eq hnd.2 ha' hb' hnm

private theorem guest_fn_wf_iso_sound {f : Fn}
    (hfg : ∃ g ∈ (lowerModule guestWm).fns, f = Fn.renorm g) :
    f.Wf ∧
    (∀ as bs xs m P E', WasmSandboxEnvAny guestWm f.name as bs xs m P E' →
      as = f.as ∧ bs = f.rs) ∧
    (∀ xs m P E', WasmSandboxEnvAny guestWm f.name f.as f.rs xs m P E' →
      Func.wp (WasmSandboxEnvAny guestWm) f.body xs m P E') := by
  obtain ⟨g, hg, rfl⟩ := hfg
  have hscc := lowerModule_moduleSccOk guestWm_valid guestWm_auxBytes (fun _ _ _ _ _ _ _ => False)
  have hfnd : (guestWm.funcs.map WFunc.name).Nodup := (validateModule_elim guestWm_valid).1
  obtain ⟨wf, hwf, rfl⟩ := List.mem_map.mp hg
  have hok := hscc.fnsOk (lowerFn guestWm wf) hg
  refine ⟨Func.renorm_wf (lowerFn guestWm wf).body, ?_, ?_⟩
  · intro as bs xs m P E' ⟨_, wf', hwf', has', hbs', hnm', _⟩
    have heq : wf' = wf := wfunc_eq_of_name_eq hfnd hwf' hwf hnm'.symm
    subst heq
    exact ⟨has', hbs'⟩
  · intro xs m P E' ⟨i, hi⟩
    have hwp0 := hok.2.2 (0, i) xs m P E' hi
    have hle : Env.le
        (Env.stepIdx wasmLexRecIdx ((lowerModule guestWm).fns.map Fn.sig)
          ((lowerModule guestWm).externs.map Extern.sig)
          (WasmSandboxLexEnv guestWm) (fun _ _ _ _ _ _ _ => False) false (0, i))
        (WasmSandboxEnvAny guestWm) := by
      intro nm as bs xs' m' P' E' hstep
      rcases hstep with ⟨_, j, _, _, hlex⟩ | ⟨_, hf⟩
      · exact ⟨j.2, hlex⟩
      · exact False.elim hf
    exact Func.renorm_spec hok.1 (wp_env_mono hle _ m hwp0)

private theorem find_extIn_eq {l : List (SigEntry × Nat)}
    (hnd : (l.map (fun p => p.1.1)).Nodup) {g : SigEntry} {bg : Nat}
    (hmem : (g, bg) ∈ l) :
    ((l.find? (fun p => p.1.1 == g.1)).map Prod.snd).getD 0 = bg := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.find?]
    · have hne : (hd.1.1 == g.1) = false := by
        cases h : (hd.1.1 == g.1) with
        | false => rfl
        | true =>
          have heq : hd.1.1 = g.1 := eq_of_beq h
          exact False.elim (hnd.1 (g, bg) htl heq.symm)
      simp only [List.find?, hne]
      exact ih hnd.2 htl

private theorem assignSig_raw_eq (ts : List Ty) (gs : List Reg64) (vs : List RegMm) :
    x64RawIsa.assignSig ts gs vs = x64Isa.assignSig ts gs vs := by
  induction ts generalizing gs vs with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> cases gs <;> cases vs <;> simp [Isa.assignSig, ih]

private theorem x64RawTarget_fnSpec_iff {host : _root_.Host} {sym : Sym} {as bs : List Ty}
    {spec : Spec as bs} {n nX : Nat} :
    x64RawTarget.FnSpec host sym spec n nX ↔ x64Target.FnSpec host sym spec n nX := by
  unfold Target.FnSpec Target.FnSpecGen Target.FnSpecAtStep Target.ArgsIn Target.Entry
    Target.Exit Target.Restored Target.RetsIn Target.Defined Isa.assignArgs Isa.assignRets
  simp only [x64RawTarget, x64Target, assignSig_raw_eq]

/-- Generic single-function `x64Target.FnSpec` from a `GuestFnCert` under any environment `Γ`
(used for both the `310` Wasm guest functions and scalar-only `ar_merge_products`). -/
theorem fnSpec_of_guestFnCert (c : GuestFnCert) (Γ : Env) (host : _root_.Host) (k : Nat)
    (hc : c.code.IsInfixAt host.prog k) (hu : x64Target.LabelsUnique host)
    (hwf : c.flat.toFn.Wf)
    (hiso : ∀ as bs xs m P E', Γ c.flat.toFn.name as bs xs m P E' →
      as = c.flat.toFn.as ∧ bs = c.flat.toFn.rs)
    (hsound : ∀ xs m P E', Γ c.flat.toFn.name c.flat.toFn.as c.flat.toFn.rs xs m P E' →
      Func.wp Γ c.flat.toFn.body xs m P E')
    (hext : ∀ p ∈ c.extIn,
      x64Target.FnSpec host p.1.1 (legalEnv x64LegalTarget Γ p.1.1 p.1.2.1 p.1.2.2) p.2 0) :
    x64Target.FnSpec host c.sig.1
      (legalEnv x64LegalTarget Γ c.sig.1 c.sig.2.1 c.sig.2.2) c.bnd 0 := by
  obtain ⟨cfg, hints, h_wf, h_supp, h_sig, h_extNd, h_cm, h_bnd, _⟩ := c.h_ok
  have heowf := earlyOptFlatWith_wfCheck cfg c.flat h_wf
  have heoto := earlyOptFlatWith_toFn cfg c.flat h_wf
  have hsupp : (c.flat.toFn.earlyOptWith cfg).body.supportsSource x64LegalTarget = true := by
    rw [← heoto]
    exact TFlatFn.supportsSource_eq x64LegalTarget (earlyOptFlatWith cfg c.flat) heowf ▸ h_supp
  have hcm : compileFnWithCfg cfg x64RawTarget.toIsa x64LegalTarget hints c.flat.toFn =
      .ok c.code :=
    (compileFlatFnWithCfg_eq_compileFnWithCfg cfg x64RawIsa x64LegalTarget hints c.flat
      h_wf).symm.trans h_cm
  have hmwf := midStageFlatWithCfg_wfCheck cfg x64LegalTarget hints.crossData
    (earlyOptFlatWith cfg c.flat) heowf
  have hmto := midStageFlatWithCfg_toFn cfg x64LegalTarget hints.crossData
    (earlyOptFlatWith cfg c.flat) heowf
  have hextEq : TFlat.ext (midStageFlatWithCfg cfg x64LegalTarget hints.crossData
      (earlyOptFlatWith cfg c.flat)).body =
      (Fn.midWithCfg cfg x64LegalTarget hints.crossData c.flat.toFn).ext := by
    have h1 := TFlat.ext_eq_fn_ext
      (midStageFlatWithCfg cfg x64LegalTarget hints.crossData
        (earlyOptFlatWith cfg c.flat)) hmwf
    rw [hmto, heoto] at h1
    exact h1
  have hbnd' := h_bnd
  rw [hextEq] at hbnd'
  obtain ⟨hfr, hn, hcalB, hexB⟩ := checkAndBoundExt_spec hbnd'
  have hnd : (c.extIn.map (fun p => p.1.1)).Nodup := stringsNodup_nodup h_extNd
  let bndFn : Sym → Nat := fun g => ((c.extIn.find? (fun p => p.1.1 == g)).map Prod.snd).getD 0
  dsimp only [compileFnWithCfg, compileFnWithMid] at hcm
  cases hlow : Rega.lowerFn x64RawTarget.toIsa hints
      (Fn.midWithCfg cfg x64LegalTarget hints.crossData c.flat.toFn).ext
      (Fn.midWithCfg cfg x64LegalTarget hints.crossData c.flat.toFn) with
  | error e => rw [hlow] at hcm; cases hcm
  | ok origCode =>
    rw [hlow] at hcm
    simp only [Except.ok.injEq] at hcm
    have hpp : x64RawTarget.toIsa.postPair origCode = c.code := hcm
    have hsp := compileFnWithCfg_correct_iso cfg x64RawTarget host x64LegalTarget hints
      (Fn.midWithCfg cfg x64LegalTarget hints.crossData c.flat.toFn).ext
      c.flat.toFn Γ c.bnd 0 bndFn
      hwf hsupp hlow (hpp.symm ▸ hc) hu hfr hn hiso hsound
      (fun g as bs hmem => by
        obtain ⟨bg, hlk, hle⟩ := hcalB (g, as, bs) hmem
        have hpin := lookupBound_mem hlk
        have hbf : bndFn g = bg := find_extIn_eq hnd hpin
        rw [hbf]
        exact ⟨x64RawTarget_fnSpec_iff.mpr (hext ((g, as, bs), bg) hpin), hle⟩)
      (fun g hg => False.elim (nomatch (hexB g hg).1))
    rw [h_sig]
    exact x64RawTarget_fnSpec_iff.mp hsp

private theorem guest_fnSpec_of_cert (c : GuestFnCert) (host : _root_.Host) (k : Nat)
    (hc : c.code.IsInfixAt host.prog k) (hu : x64Target.LabelsUnique host)
    (hren : ∃ g ∈ (lowerModule guestWm).fns, c.flat.toFn = Fn.renorm g)
    (hext : ∀ p ∈ c.extIn,
      x64Target.FnSpec host p.1.1
        (legalEnv x64LegalTarget (WasmSandboxEnvAny guestWm) p.1.1 p.1.2.1 p.1.2.2) p.2 0) :
    x64Target.FnSpec host c.sig.1
      (legalEnv x64LegalTarget (WasmSandboxEnvAny guestWm) c.sig.1 c.sig.2.1 c.sig.2.2)
      c.bnd 0 :=
  have ⟨hwf, hiso, hsound⟩ := guest_fn_wf_iso_sound hren
  fnSpec_of_guestFnCert c (WasmSandboxEnvAny guestWm) host k hc hu hwf hiso hsound hext

private theorem guest_fnSpecs_of_chain (host : _root_.Host) (hu : x64Target.LabelsUnique host) :
    ∀ (acc : Array (SigEntry × Nat)) (cs : List GuestFnCert) (iss : List (List Nat)) (k : Nat),
      checkGuestChain acc cs iss = true →
      (cs.map GuestFnCert.code).flatten.IsInfixAt host.prog k →
      (∀ c ∈ cs, ∃ g ∈ (lowerModule guestWm).fns, c.flat.toFn = Fn.renorm g) →
      (∀ (i : Nat) (p : SigEntry × Nat), acc[i]? = some p →
        x64Target.FnSpec host p.1.1
          (legalEnv x64LegalTarget (WasmSandboxEnvAny guestWm) p.1.1 p.1.2.1 p.1.2.2) p.2 0) →
      ∀ (i : Nat) (p : SigEntry × Nat), (guestChainAcc acc cs)[i]? = some p →
        x64Target.FnSpec host p.1.1
          (legalEnv x64LegalTarget (WasmSandboxEnvAny guestWm) p.1.1 p.1.2.1 p.1.2.2) p.2 0
  | acc, [], [], _, _, _, _, hacc, i, p, hp => hacc i p hp
  | _, _ :: _, [], _, h, _, _, _, _, _, _ => by simp [checkGuestChain] at h
  | _, [], _ :: _, _, h, _, _, _, _, _, _ => by simp [checkGuestChain] at h
  | acc, c :: cs, is :: iss, k, hchk, hinf, hren, hacc, i, p, hp => by
    simp only [checkGuestChain, Bool.and_eq_true] at hchk
    simp only [List.map_cons, List.flatten_cons] at hinf
    have hsp := List.IsInfixAt.append hinf
    have hextC : ∀ q ∈ c.extIn,
        x64Target.FnSpec host q.1.1
          (legalEnv x64LegalTarget (WasmSandboxEnvAny guestWm) q.1.1 q.1.2.1 q.1.2.2) q.2 0 := by
      intro q hq
      obtain ⟨idx, hidx⟩ := checkExtIdxs_mem hchk.1 q hq
      exact hacc idx q hidx
    have hcSpec := guest_fnSpec_of_cert c host k hsp.1 hu (hren c List.mem_cons_self) hextC
    have hacc' : ∀ (j : Nat) (q : SigEntry × Nat), (acc.push (c.sig, c.bnd))[j]? = some q →
        x64Target.FnSpec host q.1.1
          (legalEnv x64LegalTarget (WasmSandboxEnvAny guestWm) q.1.1 q.1.2.1 q.1.2.2) q.2 0 := by
      intro j q hj
      by_cases hlt : j < acc.size
      · rw [Array.getElem?_push_lt hlt] at hj
        exact hacc j q ((Array.getElem?_eq_getElem hlt).trans hj)
      · by_cases heq : j = acc.size
        · subst heq
          rw [Array.getElem?_push_size] at hj
          cases hj
          exact hcSpec
        · rw [Array.getElem?_eq_none (by simp; omega)] at hj
          cases hj
    exact guest_fnSpecs_of_chain host hu (acc.push (c.sig, c.bnd)) cs iss (k + c.code.length)
      hchk.2 hsp.2 (fun c' hc' => hren c' (List.mem_cons_of_mem c hc')) hacc' i p hp

private theorem wasmI32x3GuestSpec_to_any {xs : Tup Val [i64, i64, i32, i32, i32]}
    {m : Mem 64} {Q : Post [i32, i64, i32]}
    (h : wasmI32x3GuestSpec xs m Q (fun _ _ _ _ => False)) :
    WasmSandboxEnvAny guestWm "arisca_wasm_solve_aig"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q (fun _ _ _ _ => False) := by
  rcases xs with ⟨vmCtx, fuel, a2, a3, a4, u⟩
  cases u
  rcases h with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hasEq : wasmAbiParams ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}) =
      [i64, i64, i32, i32, i32] := by
    dsimp only [wasmAbiParams]; rw [guestWmEntryWf_type]; rfl
  have hrsEq : wasmAbiResults ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}) =
      [i32, i64, i32] := by
    dsimp only [wasmAbiResults]; rw [guestWmEntryWf_type]; rfl
  refine ⟨fuel.toNat, guestWmEntryWf, guestWmEntryWf_mem, hasEq.symm, hrsEq.symm,
    guestWmEntryWf_name.symm, ?_, memBase, memLen, memCap, R, ?_, ?_⟩
  · have hcast : ((hasEq.symm ▸ (vmCtx, fuel, a2, a3, a4, ()) :
        Tup Val (wasmAbiParams ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}))).2.1) =
        fuel := by
      cases hasEq; rfl
    rw [hcast]
    exact Nat.le_refl _
  · have hcast : ((hasEq.symm ▸ (vmCtx, fuel, a2, a3, a4, ()) :
        Tup Val (wasmAbiParams ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}))).1) = vmCtx := by
      cases hasEq; rfl
    rw [hcast, guestWm_mem_isSome]; exact hinv
  · intro ys m' hwp
    have h1 : ((hasEq.symm ▸ (vmCtx, fuel, a2, a3, a4, ()) :
        Tup Val (wasmAbiParams ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}))).1) = vmCtx := by
      cases hasEq; rfl
    have h2 : ((hasEq.symm ▸ (vmCtx, fuel, a2, a3, a4, ()) :
        Tup Val (wasmAbiParams ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}))).2.1) =
        fuel := by
      cases hasEq; rfl
    rw [h1, h2, guestWm_mem_isSome] at hwp
    have hres : ((guestWm.types[guestWmEntryWf.typeIdx]?).getD {}).results = [.i32] := by
      rw [guestWmEntryWf_type]
    have hwp' : WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' := by
      cases hres; exact hwp
    cases hrsEq
    exact hpost ys m' hwp'

/-- Closed top-level bridge: any topological `GuestFnCert` chain covering `guestTopoFlatFns`
whose entry `"arisca_wasm_solve_aig"` appears at index `entryIdx` with bound `b ≤ 30720`
delivers `x64Target.FnSpec host "arisca_wasm_solve_aig" wasmI32x3GuestSpec 30720 0`. -/
theorem guestX64_wasm_fnSpec_of_certs (cs : List GuestFnCert) (iss : List (List Nat))
    (entryIdx b : Nat) (hb : b ≤ 30720)
    (hchk : checkGuestChain #[] cs iss = true)
    (hflats : cs.map GuestFnCert.flat = guestTopoFlatFns)
    (hentry : (guestChainAcc #[] cs)[entryIdx]? =
      some (("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), b))
    (host : _root_.Host) (k_g : Nat)
    (hc_g : (cs.map GuestFnCert.code).flatten.IsInfixAt host.prog k_g)
    (hu : x64Target.LabelsUnique host) :
    x64Target.FnSpec host "arisca_wasm_solve_aig" wasmI32x3GuestSpec 30720 0 := by
  have hren : ∀ c ∈ cs, ∃ g ∈ (lowerModule guestWm).fns, c.flat.toFn = Fn.renorm g := by
    intro c hc
    have hmf : c.flat ∈ guestTopoFlatFns := hflats ▸ List.mem_map_of_mem hc
    have hto : c.flat.toFn ∈ guestTopoFlatMod.fns := by
      have hmap : guestTopoFlatMod.fns = guestTopoFlatFns.map TFlatFn.toFn := by
        dsimp only [guestTopoFlatMod, guestTopoFns, guestTopoFlatFns]
        simp only [List.map_append]
        rfl
      rw [hmap]
      exact List.mem_map_of_mem hmf
    exact guestTopoFlatMod_renorm_ok c.flat.toFn hto
  have hsp0 := guest_fnSpecs_of_chain host hu #[] cs iss k_g hchk hc_g hren
    (fun i _ hi => by simp at hi) entryIdx _ hentry
  have hsp30 := Target.FnSpec.mono_stack x64Target hsp0 hb (by decide)
  refine Target.FnSpec.of_spec x64Target hsp30 ?_
  intro xs m Q X hsp
  have h5 : x64LegalTarget.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] := rfl
  have h3 : x64LegalTarget.legalSig [i32, i64, i32] = [i32, i64, i32] := rfl
  refine ⟨[i64, i64, i32, i32, i32], [i32, i64, i32], h5, h3, xs, Q, (fun _ _ _ _ => False),
    ?_, ?_, ?_, ?_⟩
  · rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩; rfl
  · intro ys m' ⟨ys', hys', hq⟩
    have heq : encodeTup x64LegalTarget [i32, i64, i32] ys' = ys' := by
      rcases ys' with ⟨_, _, _, ⟨⟩⟩; rfl
    rw [heq] at hys'
    subst hys'
    exact hq
  · rintro _ _ _ _ ⟨_, _, _, _, hf⟩; exact False.elim hf
  · exact wasmI32x3GuestSpec_to_any hsp

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Kit
