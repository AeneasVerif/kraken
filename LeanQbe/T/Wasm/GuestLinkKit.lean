/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.HostGuestLink
public import LeanQbe.T.ModuleLink
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Wasm-Guest Topological Link & Sandbox Proof Kit (`LeanQbe.T.Wasm.GuestLinkKit`)

Arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0` `Kissat` imports,
`<= std3`) shared infrastructure deduplicating Wasm-guest module linking, sandbox environment
embedding, `LinkedCert` / `LinkedCertScc` / `Chunk` target-generic composition, `Env.ofTable`
inversion, and Wasm linear-memory region slicing across `Vibesat`, `Bitblast`, `Arisca`, and
`GrindCheckers`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm.GuestLinkKit

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.LinkScc

public section
export LeanQbe.T.Wasm.HostGuestLink (
  expr_callsOk_mono blocks_callsOk_mono fn_callsOk_of_checkAcyclic
  legalSig_wasmI32x3 wasm_tup2_ndrec wasm_post_cast wasmI32x3GuestSpec_to_sandbox
  wasmGuest_scc_chunks_fnSpec_core wasmGuest_certScc_fnSpec_core
  wasmGuest_fnSpec_to_legalEnv wasmHost_linkedCert_entry_fnSpec
)
end

/-! ## 1. Standalone Topological Function Sort & Closed Wasm Guest Module -/

/-- Empty ambient contract environment (`False`). -/
public abbrev wasmBotEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Fuel-bounded Kahn filter pass ordering lowered Wasm functions callees-first. -/
@[expose] public def wasmTopoSortFnsAux (fuel : Nat) (allowed : List SigEntry)
    (acc rest : List Fn) : List Fn :=
  match fuel with
  | 0 => acc ++ rest
  | k + 1 =>
    match rest with
    | [] => acc
    | _ :: _ =>
      let ready := rest.filter (fun f => f.checkCallsOk allowed [])
      let later := rest.filter (fun f => !(f.checkCallsOk allowed []))
      if ready.isEmpty then acc ++ rest
      else wasmTopoSortFnsAux k (allowed ++ ready.map Fn.sig) (acc ++ ready) later

/-- Callees-first topological sort of a function list. -/
@[expose] public def wasmTopoSortFns (fns : List Fn) : List Fn :=
  wasmTopoSortFnsAux (fns.length + 1) [] [] fns

private theorem wasmTopoSortFnsAux_mem :
    ∀ (fuel : Nat) (allowed : List SigEntry) (acc rest : List Fn) (f : Fn),
      f ∈ wasmTopoSortFnsAux fuel allowed acc rest → f ∈ acc ∨ f ∈ rest
  | 0, _, acc, rest, _, hf => List.mem_append.mp hf
  | _ + 1, _, _, [], _, hf => .inl hf
  | k + 1, allowed, acc, x :: xs, f, hf => by
    dsimp only [wasmTopoSortFnsAux] at hf
    cases hne : ((x :: xs).filter (fun g => g.checkCallsOk allowed [])).isEmpty
    · rw [hne] at hf
      rcases wasmTopoSortFnsAux_mem k _ _ _ f hf with hacc | hlater
      · exact (List.mem_append.mp hacc).elim .inl fun hr => .inr (List.mem_filter.mp hr).1
      · exact .inr (List.mem_filter.mp hlater).1
    · rw [hne] at hf
      exact List.mem_append.mp hf

/-- Every function returned by `wasmTopoSortFns fns` belongs to `fns`. -/
public theorem wasmTopoSortFns_mem {fns : List Fn} {f : Fn} (hf : f ∈ wasmTopoSortFns fns) :
    f ∈ fns := by
  rcases wasmTopoSortFnsAux_mem (fns.length + 1) [] [] fns f hf with hacc | hrest
  · nomatch hacc
  · exact hrest

/-- Closed topologically sorted Wasm guest `Module` (`externs := []`, `exits := []`). -/
@[expose] public def wasmTopoGuestMod (guestFns : List Fn) : Module :=
  { fns := wasmTopoSortFns guestFns, externs := [], exits := [] }

/-- Canonical least-fixpoint environment for a closed guest module `topoMod`. -/
@[expose] public def wasmTopoGuestEnv (topoMod : Module) : Env :=
  Env.sccStep topoMod (Env.semScc topoMod wasmBotEnv) wasmBotEnv

/-! ## 2. `callsOk`, `Env.ofTable`, `TableImpl`, and `LegalTarget` Helpers -/

/-- Monotonicity of `Env.ofTable` under sub-table inclusion into a duplicate-free table. -/
public theorem env_ofTable_sub {t1 t2 : List SpecEntry}
    (hsub : ∀ e ∈ t1, e ∈ t2) (hnd2 : (t2.map SpecEntry.name).Nodup) :
    (Env.ofTable t1).le (Env.ofTable t2) := by
  intro f as bs xs m Q X h
  induction t1 with
  | nil => exact h.elim
  | cons e _ ih =>
    rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, hrest⟩
    · exact Env.ofTable_of_mem (hsub e List.mem_cons_self) hnd2 heff
    · exact ih (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hrest

/-- Names absent from `tbl` cannot satisfy `Env.ofTable tbl`. -/
public theorem env_ofTable_not_mem {tbl : List SpecEntry} {f : Sym}
    (hf : f ∉ tbl.map SpecEntry.name) {as bs xs m Q X} :
    Env.ofTable tbl f as bs xs m Q X → False := by
  induction tbl with
  | nil => exact False.elim
  | cons _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hf
    intro h
    rcases h with ⟨h', _⟩ | ⟨_, hrest⟩
    · exact absurd h'.1.symm hf.1
    · exact ih hf.2 hrest

/-- Split an `Env.ofTable (t1 ++ t2)` witness across table concatenation. -/
public theorem env_ofTable_append :
    ∀ {t1 t2 : List SpecEntry} {f as bs xs m Q X},
      Env.ofTable (t1 ++ t2) f as bs xs m Q X →
      Env.ofTable t1 f as bs xs m Q X ∨ Env.ofTable t2 f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => Or.inr h
  | _ :: _, _, _, _, _, _, _, _, _, Or.inl h => Or.inl (Or.inl h)
  | _ :: _, _, _, _, _, _, _, _, _, Or.inr ⟨h1, h2⟩ =>
    match env_ofTable_append h2 with
    | Or.inl h => Or.inl (Or.inr ⟨h1, h⟩)
    | Or.inr h => Or.inr h

/-- Invert `Env.ofTable tbl` at a unique entry `e ∈ tbl` into `e.cast`. -/
public theorem env_ofTable_inv {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl e.name as bs xs m Q X) :
    ∃ (ha : e.as = as) (hb : e.rs = bs), e.cast ha hb xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases h with ⟨⟨_, ha, hb⟩, hc⟩ | ⟨_, hrest⟩
      · exact ⟨ha, hb, hc⟩
      · exact False.elim (env_ofTable_not_mem hnd.1 hrest)
    · rcases h with ⟨⟨hn, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd (hn ▸ List.mem_map_of_mem hmem) hnd.1
      · exact ih hmem hnd.2 hrest

/-- Invert `Env.ofTable tbl` at a unique entry `e ∈ tbl` directly into `e.eff`. -/
public theorem env_ofTable_elim_of_nodup {tbl : List SpecEntry} {e : SpecEntry}
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hnd : (tbl.map SpecEntry.name).Nodup) (he : e ∈ tbl)
    (h : Env.ofTable tbl e.name as bs xs m Q X) :
    ∃ (ha : e.as = as) (hr : e.rs = bs), e.eff (ha ▸ xs) m (hr ▸ Q) X := by
  obtain ⟨rfl, rfl, hc⟩ := env_ofTable_inv he hnd h
  exact ⟨rfl, rfl, hc⟩

/-- Invert `Env.ofTable tbl` at exact matching signature `(e.as, e.rs)`. -/
public theorem env_ofTable_elim_exact {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) :
    e.eff xs m Q X := by
  obtain ⟨ha, hr, hc⟩ := env_ofTable_elim_of_nodup hnd he h
  have ha' : ha = rfl := Subsingleton.elim _ _
  have hr' : hr = rfl := Subsingleton.elim _ _
  subst ha'; subst hr'; exact hc

/-- Lift `∀ f ∈ fs, P f` into tuple-conjunctive `AllFns P fs`. -/
public theorem allFns_of_forall {P : Fn → Prop} :
    ∀ fs : List Fn, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: fs, h => ⟨h f List.mem_cons_self, allFns_of_forall fs fun g hg => h g (.tail _ hg)⟩

/-- Extend `TableImpl` with trailing extern specification rows once `fs` is covered. -/
public theorem tableImpl_append_trailing {Γ : Env} {fs : List Fn} {r₁ r₂ : List SpecEntry}
    (hl : fs.length = r₁.length) (h : TableImpl Γ fs r₁) :
    TableImpl Γ fs (r₁ ++ r₂) := by
  induction fs generalizing r₁ with
  | nil => trivial
  | cons _ fs' ih =>
    cases r₁ with
    | nil => nomatch hl
    | cons _ rs' => exact ⟨h.1, ih (Nat.succ.inj hl) h.2⟩

/-- Signature-list variant of `tableImpl_append_trailing`. -/
public theorem tableImpl_append_trailing_sigs {Γ : Env} {fs : List Fn} {r₁ r₂ : List SpecEntry}
    (hsig : r₁.map SpecEntry.sig = fs.map Fn.sig) (h : TableImpl Γ fs r₁) :
    TableImpl Γ fs (r₁ ++ r₂) :=
  tableImpl_append_trailing (by
    have hlen := congrArg List.length hsig
    simp only [List.length_map] at hlen
    exact hlen.symm) h

/-- Basic scalar type predicate (`bool`, `i8`, `i32`, `i64`) free of nested literal matchers. -/
@[expose] public def isWasmHostBasicTy : Ty → Bool
  | .bool => true
  | .bits n => n == 8 || n == 32 || n == 64
  | .float _ => false
  | .pair _ _ => false

/-- Any signature of `isWasmHostBasicTy` types is fixed by `lt.legalSig` on targets preserving
`i8`, `i32`, and `i64`. -/
public theorem legalSig_eq_of_all_wasmHostBasic {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∀ ts : List Ty, ts.all isWasmHostBasicTy = true → lt.legalSig ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := legalSig_eq_of_all_wasmHostBasic h8 h32 h64 ts h.2
    cases t with
    | bool => dsimp only [LegalTarget.legalSig, LegalTarget.legalTys]; rw [ih]; rfl
    | bits n =>
      have hn := h.1
      dsimp only [isWasmHostBasicTy] at hn
      simp only [Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with (rfl | rfl) | rfl
      · dsimp only [LegalTarget.legalSig]; rw [h8, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h32, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h64, ih]; rfl
    | float _ => cases h.1
    | pair _ _ => cases h.1

/-! ## 3. Wasm `(i32, i32, i32) → i32` Casts, Sandbox Embeddings & Closed Guest+Host `ModuleOk` -/

public theorem lowerModule_names_eq (wm : WModule) :
    (lowerModule wm).names = wm.funcs.map WFunc.name := by
  simp only [Module.names, lowerModule, List.map_nil, List.append_nil, List.map_map]
  exact List.map_congr_left (fun _ _ => rfl)

public theorem lowerModule_i32x3_guest_sig {wm : WModule} {wf : WFunc} {guestName : Sym}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩) :
    (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈ (lowerModule wm).sigs := by
  simp only [Module.sigs, lowerModule, List.map_nil, List.append_nil, List.mem_map]
  refine ⟨lowerFn wm wf, ⟨wf, hwf, rfl⟩, ?_⟩
  simp [Fn.sig, lowerFn, hname, hft, wasmAbiResults]

/-- Embed `wasmI32x3GuestSpec` into `WasmSandboxEnvAny wm` for any `XPost`. -/
public theorem wasmI32x3GuestSpec_to_sandboxAny {wm : WModule} {wf : WFunc} {guestName : Sym}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName) (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    {X : XPost} (hsp : wasmI32x3GuestSpec xs m Q X) :
    WasmSandboxEnvAny wm guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X :=
  ⟨xs.2.1.toNat, wasmI32x3GuestSpec_to_sandbox hwf hname hmem hft hsp⟩

/-- Lexicographic strong-induction embedding of `WasmSandboxEnv wm` into `Env.semScc M Γext`
for any sub-module `M` whose functions come from `(lowerModule wm).fns`. -/
public theorem wasmSandboxEnv_le_semScc {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    (M : Module) (Γext : Env) (hexits : M.exits = [])
    (hsub : ∀ fn ∈ M.fns, fn ∈ (lowerModule wm).fns)
    (hcalls : ∀ fn ∈ M.fns, fn.callsOk (M.fns.map Fn.sig ++ M.externs.map Extern.sig) [])
    (hΓext : ∀ i, ((WasmSandboxEnv wm i).restrict (M.externs.map Extern.sig)).le Γext) :
    ∀ i, ((WasmSandboxEnv wm i).restrict (M.fns.map Fn.sig)).le (Env.semScc M Γext) := by
  have hSccOk := lowerModule_moduleSccOk hv haux wasmBotEnv
  have hLex : ∀ k : Nat × Nat,
      ((WasmSandboxEnv wm k.2).restrict (M.fns.map Fn.sig)).le (Env.semScc M Γext) := by
    intro k
    induction k using wasmLexRecIdx.wf.induction with
    | h k ih =>
      intro f as bs xs m Q X ⟨hsig, hspec⟩
      obtain ⟨fn, hfn, hfnSig⟩ := List.mem_map.mp hsig
      cases hfnSig
      have hfnLower := hSccOk.fnsOk fn (hsub fn hfn)
      have hwpRec := hfnLower.2.2 k xs m Q X hspec
      have hstep : ∀ sig ∈ M.fns.map Fn.sig ++ M.externs.map Extern.sig,
          ∀ xs' m' Q' X',
            LinkScc.Env.stepIdx wasmLexRecIdx ((lowerModule wm).fns.map Fn.sig)
              ((lowerModule wm).externs.map Extern.sig)
              (WasmSandboxLexEnv wm) wasmBotEnv false k sig.1 sig.2.1 sig.2.2 xs' m' Q' X' →
            Env.sccStep M (Env.semScc M Γext) Γext sig.1 sig.2.1 sig.2.2 xs' m' Q' X' := by
        intro sig hmem xs' m' Q' X' hrec
        rcases hrec with ⟨_, j, hj, _, hws⟩ | ⟨_, hbot⟩
        · rcases List.mem_append.mp hmem with hM | hE
          · exact Or.inl ⟨hM, ih j hj sig.1 sig.2.1 sig.2.2 xs' m' Q' X' ⟨hM, hws⟩⟩
          · exact Or.inr ⟨hE, hΓext j.2 sig.1 sig.2.1 sig.2.2 xs' m' Q' X' ⟨hE, hws⟩⟩
        · exact hbot.elim
      have hwpM := wp_env_agree_of_callsOk
        (hfnLower.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        (hexits ▸ hcalls fn hfn) (fun g as' bs' hsig' => hstep (g, as', bs') hsig') m hwpRec
      exact Env.lfp_pre (sccOp_mono M Γext) fn.name fn.as fn.rs xs m Q X
        ⟨hsig, fn, hfn, rfl, rfl, rfl, hwpM⟩
  exact fun i => hLex (0, i)

/-- Direct `Env.semScc (lowerModule wm) Γext` soundness for any `wasmI32x3GuestSpec` export. -/
public theorem wasmI32x3GuestSpec_preserves_host_mem {wm : WModule}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    {wf : WFunc} {guestName : Sym} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = guestName) (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (Γext : Env) {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost} (hspec : wasmI32x3GuestSpec xs m Q X) :
    Env.semScc (lowerModule wm) Γext guestName
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X := by
  have hscc := lowerModule_moduleSccOk hv haux Γext
  have hle := moduleSccOk_le_semScc hscc (0, xs.2.1.toNat)
  have hsig : (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      (lowerModule wm).fns.map Fn.sig := by
    have hs := lowerModule_i32x3_guest_sig hwf hnm hty
    simpa [Module.sigs, lowerModule] using hs
  exact hle guestName _ _ xs m Q X
    ⟨hsig, wasmI32x3GuestSpec_to_sandbox hwf hnm hmem hty hspec⟩

/-- Universal acyclic Wasm guest `ModuleOk` & `WasmSandboxEnv` embedding into
`wasmTopoGuestEnv`. -/
public theorem wasm_guest_moduleOk_of_acyclic {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (topoMod : Module)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) :
    let Γg := Env.sccStep topoMod (Env.semScc topoMod wasmBotEnv) wasmBotEnv
    ModuleOk Γg topoMod ∧
      ∀ i, ((WasmSandboxEnv wm i).restrict (topoMod.fns.map Fn.sig)).le
        (Env.ofModule topoMod Γg) := by
  have hnd : topoMod.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
  have hcalls : ∀ fn ∈ topoMod.fns,
      fn.callsOk (topoMod.fns.map Fn.sig ++ topoMod.externs.map Extern.sig) [] := by
    intro fn hfn
    simpa only [Module.sigs, hexits] using fn_callsOk_of_checkAcyclic hacyc hfn
  have hSemScc := wasmSandboxEnv_le_semScc hv haux topoMod wasmBotEnv hexits hsub hcalls
    (fun _ _ _ _ _ _ _ _ ⟨hm, _⟩ => by simp [hext] at hm)
  let Γg := Env.sccStep topoMod (Env.semScc topoMod wasmBotEnv) wasmBotEnv
  have hModOk : ModuleOk Γg topoMod := by
    refine Module.moduleOk_of_checkAcyclic hacyc
      (fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)) ?_
    intro fn hfn xs m Q X hΓ
    rcases hΓ with ⟨_, hsem⟩ | ⟨hmemE, _⟩
    · rcases Env.lfp_post (sccOp_mono topoMod wasmBotEnv)
          fn.name fn.as fn.rs xs m Q X hsem with ⟨_, fn', hfn', hnm, _, _, hwp⟩
      have heq := fn_eq_of_mem_nodup (List.nodup_append.mp hnd).1 hfn hfn' hnm.symm
      subst heq; exact hwp
    · simp [hext] at hmemE
  refine ⟨hModOk, fun i f as bs xs m Q X ⟨hsig, hws⟩ => ?_⟩
  exact ⟨List.mem_append_left _ hsig, Or.inl ⟨hsig, hSemScc i f as bs xs m Q X ⟨hsig, hws⟩⟩⟩

/-- Direct `WasmSandboxEnvAny wm` `ModuleOk` for any acyclic sub-module of `lowerModule wm`. -/
public theorem wasm_guest_moduleOk_any_of_acyclic {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (topoMod : Module)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny wm) topoMod := by
  refine Module.moduleOk_of_checkAcyclic hacyc
    (fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)) ?_
  intro fn hfn xs m Q X ⟨i, hi⟩
  have hwp :=
    ((lowerModule_moduleSccOk hv haux wasmBotEnv).fnsOk fn (hsub fn hfn)).2.2 (0, i) xs m Q X hi
  refine wp_env_mono (fun _ _ _ _ _ _ _ hg => ?_) _ m hwp
  rcases hg with ⟨_, j, _, _, hG⟩ | ⟨_, hfalse⟩
  · exact ⟨j.2, hG⟩
  · exact False.elim hfalse

/-- Computable guest-linkability predicate for any host module declaring sole Wasm32 extern
`wasmI32x3GuestExtern guestName`. -/
@[expose] public def checkWasmI32x3GuestLinkable (hostMod : Module) (guestName : Sym)
    (wm : WModule) (guestFns : List Fn) : Bool :=
  let topo := wasmTopoGuestMod guestFns
  wm.memory.isSome &&
  topo.checkAcyclic &&
  (hostMod.fns.map Fn.name).all (fun s => !(topo.names.contains s)) &&
  decide ((wasmI32x3GuestExtern guestName).sig ∈ topo.sigs) &&
  wm.funcs.any (fun wf =>
    wf.name == guestName &&
    decide ((wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] }))

/-- Closed linked environment for `(wasmTopoGuestMod guestFns).link hostMod`. -/
@[expose] public def wasmLinkedGuestHostEnv (hostMod : Module) (hostEnv : Env)
    (guestFns : List Fn) : Env :=
  let topo := wasmTopoGuestMod guestFns
  Env.linkUnion topo (wasmTopoGuestEnv topo) hostMod hostEnv

/-- Closed Wasm+C0 `ModuleOk.link` combinator from `validateModule` and
`checkWasmI32x3GuestLinkable`. -/
public theorem wasmLinkedGuestHost_moduleOk {hostMod : Module} {hostEnv : Env} {guestName : Sym}
    (hHostOk : ModuleOk hostEnv hostMod)
    (hHostExt : hostMod.externs = [wasmI32x3GuestExtern guestName])
    (hHostExits : hostMod.exits = [])
    (hHostRow : ∀ xs m Q X,
      hostEnv guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X)
    {wm : WModule} {qm : Module}
    (hv : validateModule wm = true) (hqmEq : qm = lowerModule wm) (haux : wm.auxBytes = 0)
    (hchk : checkWasmI32x3GuestLinkable hostMod guestName wm qm.fns = true) :
    ModuleOk (wasmLinkedGuestHostEnv hostMod hostEnv qm.fns)
      ((wasmTopoGuestMod qm.fns).link hostMod) := by
  unfold checkWasmI32x3GuestLinkable at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hmem, hacyc⟩, hdisjB⟩, hextsig⟩, wf, hwf, hnm, hty⟩
  have hsub : ∀ f ∈ (wasmTopoGuestMod qm.fns).fns, f ∈ (lowerModule wm).fns := by
    intro f hf; rw [← hqmEq]; exact wasmTopoSortFns_mem hf
  obtain ⟨hGuestOk, hGuestLe⟩ :=
    wasm_guest_moduleOk_of_acyclic hv haux (wasmTopoGuestMod qm.fns) hsub hacyc rfl rfl
  refine ModuleOk.link hGuestOk hHostOk rfl hHostExits ?_ ?_ ?_
  · intro s hs hmemT
    have hfalse := hdisjB s hs
    simp [hmemT] at hfalse
  · intro s hs
    rw [hHostExt, List.map_cons, List.map_nil, List.mem_singleton] at hs
    subst hs; exact hextsig
  · intro e he xs m Q X hHost
    rw [hHostExt, List.mem_singleton] at he
    subst he
    have hfnSig : (wasmI32x3GuestExtern guestName).sig ∈
        (wasmTopoGuestMod qm.fns).fns.map Fn.sig := by
      simpa [Module.sigs, wasmTopoGuestMod] using hextsig
    have hws := wasmI32x3GuestSpec_to_sandbox hwf hnm hmem hty (X := X) (hHostRow xs m Q X hHost)
    exact (hGuestLe xs.2.1.toNat _ _ _ xs m Q X ⟨hfnSig, hws⟩).2

/-! ## 4. Target-Generic Guest & Host Certificate Linking (`LinkedCert`, `LinkedCertScc`) -/

/-- Lift any single acyclic `LinkedCert` for `topoMod` onto
`T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0` (requiring only `h32` and `h64`). -/
public theorem wasmGuest_linkedCert_fnSpec_of_validate
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG guestBound : Nat} {wm : WModule} {topoMod : Module} {guestName : Sym}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacycG : topoMod.checkAcyclic = true)
    (hextG : topoMod.externs = []) (hexitG : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hbound : guestCert.bound guestName ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hu : T.LabelsUnique h)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0 := by
  have hModOk := wasm_guest_moduleOk_any_of_acyclic hval haux topoMod hsub hacycG
  have hwfG : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub f hf)
  have hlegG : LegalSigAll lt topoMod.fns := fun f hf =>
    lowerModule_legalSig wm h32 h64 f (hsub f hf)
  have hwpG : ∀ f ∈ topoMod.fns, ∀ xs m Q X,
      WasmSandboxEnvAny wm f.name f.as f.rs xs m Q X →
      Func.wp (WasmSandboxEnvAny wm) f.body xs m Q X := by
    intro f hf xs m Q X hsp
    obtain ⟨pre, post, hspF⟩ := List.append_of_mem hf
    exact (hModOk.fnsOk pre f post hspF).2.2 xs m Q X hsp
  have hfnG : T.Defined h wf.name ∧ T.FnSpec h wf.name
      (WasmSandboxEnvAny wm wf.name (lowerFn wm wf).as (lowerFn wm wf).rs)
      (guestCert.bound wf.name) 0 := by
    cases topoMod with
    | mk fns exts exits =>
      dsimp only at hextG hexitG
      subst hextG; subst hexitG
      exact guestCert.fnSpec_noExit_of_legalSigAll h (WasmSandboxEnvAny wm) k_g hc_g hu
        hacycG hwfG hlegG hwpG hmemTopo (fun _ _ _ _ _ x => x)
  have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
  rw [hname, hftEq.1, hftEq.2] at hfnG
  have hguestRaw : T.FnSpec h guestName wasmI32x3GuestSpec (guestCert.bound guestName) 0 :=
    Target.FnSpec.of_spec T hfnG.2 fun _ _ _ _ hsp =>
      wasmI32x3GuestSpec_to_sandboxAny hwf hname hmem hft hsp
  exact Target.FnSpec.mono_stack T hguestRaw hbound hbound64

/-- Closed concrete `T.mach.Host` concatenating `guestCert.code ++ hostCert.code`. -/
@[expose] public noncomputable def wasmClosedHost {T : Target} (L : TargetLayout T)
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {topoMod hostMod : Module}
    {extBounds : List (SigEntry × Nat)} {maxBG maxBH : Nat}
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hostCert : LinkedCert T L lt hcl hostMod extBounds [] 0 maxBH)
    (hsmall : L.progSmall (guestCert.code ++ hostCert.code) = true) : T.mach.Host :=
  L.layoutOf (guestCert.code ++ hostCert.code) hsmall

/-- `T.LabelsUnique` for `wasmClosedHost` whenever guest function names are `Nodup`, `fnNameOk`,
and disjoint from host function names. -/
public theorem wasmClosedHost_labelsUnique {T : Target} (L : TargetLayout T)
    {lt : LegalTarget} (hcl : Rega.LabelClean T.toIsa) {topoMod hostMod : Module}
    {extBounds : List (SigEntry × Nat)} {maxBG maxBH : Nat}
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hostCert : LinkedCert T L lt hcl hostMod extBounds [] 0 maxBH)
    (hsmall : L.progSmall (guestCert.code ++ hostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : topoMod.fns.all (fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ hostMod.fns.map Fn.name) :
    T.LabelsUnique (wasmClosedHost L guestCert hostCert hsmall) := by
  have hHostParts := checkLinkList_parts hostCert.linkCheck
  have hndH : (hostMod.fns.map Fn.name).Nodup :=
    hostCert.fns_eq ▸ (List.nodup_append.mp hHostParts.2.2.2.1).1
  have hokH : hostMod.fns.all (fun f => fnNameOk f.name) = true := by
    rw [List.all_eq_true]
    intro f hf
    exact List.all_eq_true.mp hHostParts.2.1 f.name (by
      rw [← hostCert.fns_eq]; exact List.mem_map_of_mem hf)
  have ⟨hmemG, huniqG⟩ := compileWith_code_labels hcl lt guestCert.compiled.compile_eq
    (guestCert.fns_eq ▸ hndG) (guestCert.fns_eq ▸ hokG)
  have ⟨hmemH, huniqH⟩ := compileWith_code_labels hcl lt hostCert.compiled.compile_eq
    (hostCert.fns_eq ▸ hndH) (hostCert.fns_eq ▸ hokH)
  have hmemG' : ∀ (i : Nat) (l : Sym), guestCert.code[i]? = some (T.frame.label l) →
      ∃ f ∈ topoMod.fns, l = f.name ∨ ∃ a, l = Rega.lname f.name a := by
    intro i l hi; obtain ⟨f, hf, hl⟩ := hmemG i l hi; exact ⟨f, guestCert.fns_eq ▸ hf, hl⟩
  have hmemH' : ∀ (i : Nat) (l : Sym), hostCert.code[i]? = some (T.frame.label l) →
      ∃ f ∈ hostMod.fns, l = f.name ∨ ∃ a, l = Rega.lname f.name a := by
    intro i l hi; obtain ⟨f, hf, hl⟩ := hmemH i l hi; exact ⟨f, hostCert.fns_eq ▸ hf, hl⟩
  have hdisjCross : ∀ {i j : Nat} {l : Sym},
      guestCert.code[i]? = some (T.frame.label l) →
      hostCert.code[j]? = some (T.frame.label l) → False := by
    intro i j l hi hj
    obtain ⟨f₁, hf₁, h₁⟩ := hmemG' i l hi
    obtain ⟨f₂, hf₂, h₂⟩ := hmemH' j l hj
    have hok₁ := List.all_eq_true.mp hokG f₁ hf₁
    have hok₂ := List.all_eq_true.mp hokH f₂ hf₂
    rcases h₁ with rfl | ⟨a, rfl⟩ <;> rcases h₂ with hnm | ⟨b, hnm⟩
    · exact hdisj f₁.name (List.mem_map_of_mem hf₁) (hnm ▸ List.mem_map_of_mem hf₂)
    · exact lname_ne_cross hok₁ hnm.symm
    · exact lname_ne_cross hok₂ hnm
    · have heq := (lname_inj_cross hok₁ hok₂ hnm).1
      exact hdisj f₁.name (List.mem_map_of_mem hf₁) (heq ▸ List.mem_map_of_mem hf₂)
  intro i j l hi hj
  rw [wasmClosedHost, L.prog_layoutOf] at hi hj
  by_cases hic : i < guestCert.code.length <;> by_cases hjc : j < guestCert.code.length
  · rw [List.getElem?_append_left hic] at hi; rw [List.getElem?_append_left hjc] at hj
    exact huniqG i j l hi hj
  · rw [List.getElem?_append_left hic] at hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj
    exact absurd hj (fun h' => hdisjCross hi h')
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
    rw [List.getElem?_append_left hjc] at hj
    exact absurd hi (fun h' => hdisjCross hj h')
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj
    have heq := huniqH (i - guestCert.code.length) (j - guestCert.code.length) l hi hj
    omega

/-! ## 5. Wasm Linear-Memory Region Slicing, Alignment & `loadBytes` Separation Helpers -/

public theorem region_split3 {a : BitVec 64} {n1 n2 n3 : Nat}
    (h : n1 + n2 + n3 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (n1 + n2 + n3) ⋆ R) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆ R) m := by
  have h1 := region_split (a := a) (n1 := n1) (n2 := n2 + n3) (by omega)
  have h2 := region_split (a := a + BitVec.ofNat 64 n1) (n1 := n2) (n2 := n3) (by omega)
  rw [show n1 + n2 + n3 = n1 + (n2 + n3) by omega, h1, h2] at hm
  have hadd : a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 = a + BitVec.ofNat 64 (n1 + n2) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm
  exact sep_cast hm (by ac_rfl)

public theorem region_merge3 {a : BitVec 64} {n1 n2 n3 tot : Nat}
    (htot : n1 + n2 + n3 = tot) (h : tot ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆ R) m) :
    (region a tot ⋆ R) m := by
  have hadd : a + BitVec.ofNat 64 (n1 + n2) = a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm
  have h2 := region_split (a := a + BitVec.ofNat 64 n1) (n1 := n2) (n2 := n3) (by omega)
  have h1 := region_split (a := a) (n1 := n1) (n2 := n2 + n3) (by omega)
  have hm1 : (region a n1 ⋆ (region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2) n3) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  rw [← h2] at hm1
  have hm2 : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) (n2 + n3)) ⋆ R) m :=
    sep_cast hm1 (by ac_rfl)
  rw [← h1, show n1 + (n2 + n3) = tot by omega] at hm2
  exact hm2

public theorem region_split4 {a : BitVec 64} {n1 n2 n3 n4 : Nat}
    (h : n1 + n2 + n3 + n4 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (n1 + n2 + n3 + n4) ⋆ R) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2 + n3)) n4 ⋆ R) m := by
  have hm3 := region_split3 (a := a) (n1 := n1) (n2 := n2) (n3 := n3 + n4) (by omega)
    (by simpa [Nat.add_assoc] using hm)
  have h3 := region_split (a := a + BitVec.ofNat 64 (n1 + n2)) (n1 := n3) (n2 := n4) (by omega)
  rw [h3] at hm3
  have hadd : a + BitVec.ofNat 64 (n1 + n2) + BitVec.ofNat 64 n3 =
      a + BitVec.ofNat 64 (n1 + n2 + n3) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm3
  exact sep_cast hm3 (by ac_rfl)

public theorem region_merge4 {a : BitVec 64} {n1 n2 n3 n4 tot : Nat}
    (htot : n1 + n2 + n3 + n4 = tot) (h : tot ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2 + n3)) n4 ⋆ R) m) :
    (region a tot ⋆ R) m := by
  have hadd : a + BitVec.ofNat 64 (n1 + n2 + n3) =
      a + BitVec.ofNat 64 (n1 + n2) + BitVec.ofNat 64 n3 := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm
  have h3 := region_split (a := a + BitVec.ofNat 64 (n1 + n2)) (n1 := n3) (n2 := n4) (by omega)
  have hm1 : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      (region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆
        region (a + BitVec.ofNat 64 (n1 + n2) + BitVec.ofNat 64 n3) n4) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  rw [← h3] at hm1
  exact region_merge3 (a := a) (n1 := n1) (n2 := n2) (n3 := n3 + n4) (tot := tot)
    (by omega) h hm1

public theorem region_sep_to_array64 {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * k) ⋆ F) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array (t := i64) a xs ⋆ F) m := by
  rw [sep_iff] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 k hk h1
  rw [array64_eq_array] at hxs
  exact ⟨xs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hxs, h2⟩⟩

public theorem wasm_region_slice_bytes {memBase : BitVec 64} (off len cap : Nat)
    (hfit : off + len ≤ cap) (hcap : cap ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region memBase cap ⋆ F) m) :
    ∃ bs : List UInt8, bs.length = len ∧
      (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
        (region memBase off ⋆
          region (memBase + BitVec.ofNat 64 (off + len)) (cap - off - len) ⋆ F)) m := by
  have htot : off + len + (cap - off - len) = cap := by omega
  have hmS := region_split3 (a := memBase) (n1 := off) (n2 := len) (n3 := cap - off - len)
    (by omega) (by rw [htot]; exact hm)
  obtain ⟨bs, hlen, hmB⟩ := region_sep_elim (M := m)
    (a := memBase + BitVec.ofNat 64 off) (n := len)
    (F := region memBase off ⋆
      region (memBase + BitVec.ofNat 64 (off + len)) (cap - off - len) ⋆ F)
    (sep_cast hmS (by ac_rfl))
  exact ⟨bs, hlen, hmB⟩

public theorem wasm_region_unslice_bytes {memBase : BitVec 64} (off cap : Nat)
    (bs : List UInt8) (hfit : off + bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
      (region memBase off ⋆
        region (memBase + BitVec.ofNat 64 (off + bs.length))
          (cap - off - bs.length) ⋆ F)) m) :
    (region memBase cap ⋆ F) m := by
  have htot : off + bs.length + (cap - off - bs.length) = cap := by omega
  have hmR : (region (memBase + BitVec.ofNat 64 off) bs.length ⋆
      (region memBase off ⋆
        region (memBase + BitVec.ofNat 64 (off + bs.length)) (cap - off - bs.length) ⋆ F)) m :=
    sep_mono (P := bytes (memBase + BitVec.ofNat 64 off) bs)
      (fun _ hx => bytes_to_region hx) hm
  exact region_merge3 htot hcap (sep_cast hmR (by ac_rfl))

public theorem align8_bv64_toNat {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7) &&& ~~~(7 : BitVec 64)).toNat = ((x.toNat + 7) / 8) * 8 := by
  let y : BitVec 64 := x + 7
  have hy : y.toNat = x.toNat + 7 := by
    dsimp only [y]; rw [BitVec.toNat_add]; change (x.toNat + 7) % 2 ^ 64 = _; omega
  have hsh : (y &&& ~~~(7 : BitVec 64)) = (y >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hi3 : i < 3
    · have h7 : (7 : BitVec 64).getLsbD i = true := by
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      rw [h7, decide_eq_true hi3, Bool.not_true, Bool.and_false, Bool.false_and]
    · have h7 : (7 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hge : 8 ≤ 2 ^ i :=
          Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt (by show 7 < 2 ^ i; omega)]; rfl
      have hadd : 3 + (i - 3) = i := by omega
      rw [h7, decide_eq_false hi3, Bool.not_false, Bool.and_true, Bool.true_and, hadd]
  rw [show x + 7 = y from rfl, hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hy]
  change (((x.toNat + 7) / 8) * 8) % 2 ^ 64 = ((x.toNat + 7) / 8) * 8
  exact Nat.mod_eq_of_lt (by omega)

private theorem get?_of_loadVal_i8 {m : Mem 64} {a : BitVec 64} {b : UInt8}
    (h : loadVal m i8 a = some (BitVec.ofNat 8 b.toNat)) :
    m.get? a = some b := by
  have hb1 : i8.bytes = 1 := rfl
  simp only [loadVal, mem_loadInt_def, mem_loadBytes_def, hb1, List.range_one, List.map_cons,
    List.map_nil, List.mapM_cons, List.mapM_nil, id, BitVec.add_zero] at h
  cases hx : m.get? a with
  | none => rw [hx] at h; simp at h
  | some x =>
    rw [hx] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.map_some,
      Option.some.injEq] at h
    have hxb : x = b := by
      have h1 := congrArg BitVec.toNat h
      simp only [ofBits, Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add,
        BitVec.toNat_ofInt, BitVec.toNat_ofNat] at h1
      have := x.toNat_lt; have := b.toNat_lt
      have h2 : x.toNat = b.toNat := by
        have : ((x.toNat : Int) % 256).toNat = x.toNat := by omega
        omega
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h2)
    rw [hxb]

/-- Extract `m.loadBytes base bs.length = some bs` directly from `(bytes base bs ⋆ R) m`. -/
public theorem loadBytes_of_bytes_sep {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    m.loadBytes base bs.length = some bs := by
  rw [mem_loadBytes_def]
  have hget : ∀ i (hi : i < bs.length), m.get? (base + BitVec.ofNat 64 i) = some bs[i] :=
    fun i hi => get?_of_loadVal_i8 (load_bytes_at hi hlen hm)
  suffices ∀ (k : Nat) (hk : k ≤ bs.length),
      ((List.range k).map (fun i => m.get? (base + BitVec.ofNat 64 i))).mapM id =
        some (bs.take k) from by
    simpa [List.take_of_length_le (Nat.le_refl _)] using this bs.length (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkGet : m[base + BitVec.ofNat 64 k]? = some bs[k] := hget k hk
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      List.mapM_append, ih (Nat.le_of_lt hk)]
    simp [hkGet]

end LeanQbe.T.Wasm.GuestLinkKit
