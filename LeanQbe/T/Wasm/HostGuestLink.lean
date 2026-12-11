/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Pipeline
public import LeanQbe.T.Wasm.Safety
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.FlatLemmas

/-!
# Target-Generic Wasm Host + `LinkedCertScc` Guest Composition (`Wasm.HostGuestLink`)

Arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`) bridge factoring
reusable host+guest Wasm `LinkedCert` composition for arbitrary `ModuleOk`-verified acyclic host
modules declaring a single Wasm32 guest extern `wasmI32x3GuestExtern guestName`:
1. `wasmSandboxEnv_le_semChunks`: embeds any validated Wasm module's `WasmSandboxEnv` into
   `semChunks` across arbitrary `.acyc` chunk lists.
2. `linked_certScc_wasmGuest_fnSpec`: lifts any `decodeNormalizeAndLowerWasm`-accepted `.wasm`
   guest `LinkedCertScc` exporting `(i32, i32, i32) → i32` to `T.FnSpec h guestName
   wasmI32x3GuestSpec guestBound 0`.
3. `linked_certScc_host_fnSpec`: composes any `LinkedCert` for a `ModuleOk` host `M` (sole extern
   `wasmI32x3GuestExtern guestName`) with `guestCert` on a shared machine-code host `h`
   (`IsInfixAt` + `LabelsUnique`), yielding `T.Defined h entryFn.name ∧ T.FnSpec h entryFn.name
   entrySpec (hostCert.bound entryFn.name) 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm.HostGuestLink

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.LinkScc

public section

/-! ## 1. Generic Wasm32 `(i32, i32, i32) → i32` Guest Contract & Extern Signature -/

/-- Generic Wasm SFI guest contract matching `Wasm.Safety` (`WasmMemInv` + `WasmPost`) for any
lowered `(.i32, .i32, .i32) → .i32` guest entry function. -/
@[expose] def wasmI32x3GuestSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun ⟨vmCtx, fuel, _, _, _, ⟨⟩⟩ mem Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap R mem ∧
      ∀ ys mem', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem'

/-- Typed C0 extern declaration for a Wasm32 `(i32, i32, i32) → i32` SFI guest entry. -/
@[expose] def wasmI32x3GuestExtern (guestName : Sym) : Extern :=
  ⟨guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]⟩

private theorem legalSig_eq_of_all_basic {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∀ ts : List Ty, ts.all (fun t => match t with
      | .bool | .bits 8 | .bits 32 | .bits 64 => true
      | _ => false) = true → lt.legalSig ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨ht, hts⟩
    have ih := legalSig_eq_of_all_basic h8 h32 h64 ts hts
    cases t with
    | bool => dsimp only [LegalTarget.legalSig, LegalTarget.legalTys]; rw [ih]; rfl
    | bits n =>
      rcases (by split at ht <;> simp_all : n = 8 ∨ n = 32 ∨ n = 64) with
        rfl | rfl | rfl
      · dsimp only [LegalTarget.legalSig]; rw [h8, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h32, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h64, ih]; rfl
    | float _ => simp at ht
    | pair _ _ => simp at ht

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

private theorem wasmI32x3GuestSpec_to_sandbox {wm : WModule} {wf : WFunc} {guestName : Sym}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName) (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    (hsp : wasmI32x3GuestSpec xs m Q (fun _ _ _ _ => False)) :
    WasmSandboxEnv wm xs.2.1.toNat guestName [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q (fun _ _ _ _ => False) := by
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
  refine ⟨wf, hwf, hasEq.symm, hrsEq.symm, hname.symm,
    Nat.le_of_eq (congrArg BitVec.toNat hcast.2), memBase, memLen, memCap, R, ?_, ?_⟩
  · rw [hcast.1, hmem]; exact hinv
  · intro ys m' hwp
    rw [hcast.1, hcast.2, hmem] at hwp
    exact wasm_post_cast hft hrsEq.symm hpost ys hwp

/-! ## 2. Multi-Chunk `.acyc` Embedding of `WasmSandboxEnv` into `semChunks` -/

mutual
private theorem expr_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ s, s ∈ allowed₁ → s ∈ allowed₂) :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed₁ exits → e.callsOk allowed₂ exits
  | .let_ _ k, h => expr_callsOk_mono hsub (k (Tup.units _)) h
  | .roAddr _ k, h => expr_callsOk_mono hsub (k ()) h
  | .load _ _ k, h => expr_callsOk_mono hsub (k ()) h
  | .store _ _ k, h => expr_callsOk_mono hsub k h
  | .call _ _ k _, h => ⟨hsub _ h.1, expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩
  | .callTable _ _ _ k, h =>
      ⟨fun f hf => hsub _ (h.1 f hf), expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩
  | .stackalloc _ _ body k, h =>
      ⟨expr_callsOk_mono hsub (body () ()) h.1, expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩
  | .jnz _ t e, h => ⟨expr_callsOk_mono hsub t h.1, expr_callsOk_mono hsub e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group bodies k, h =>
      ⟨blocks_callsOk_mono hsub (bodies (Tup.units _)) h.1,
       expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩

private theorem blocks_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ s, s ∈ allowed₁ → s ∈ allowed₂) :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed₁ exits → bs.callsOk allowed₂ exits
  | _, .nil, _ => trivial
  | _, .cons b bs, h =>
      ⟨expr_callsOk_mono hsub (b (Tup.units _)) h.1, blocks_callsOk_mono hsub bs h.2⟩
end

private theorem fn_callsOk_of_checkAcyclic {M : Module} (hacyc : M.checkAcyclic = true)
    {f : Fn} (hf : f ∈ M.fns) : f.callsOk M.sigs M.exits := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacyc
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  have hpre := Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig) [] M.fns
    pre f post hacyc.2 hsplit
  simp only [List.nil_append] at hpre
  refine expr_callsOk_mono (fun s hs => ?_) _ hpre
  rw [Module.sigs]
  rcases List.mem_append.mp hs with h1 | h2
  · exact List.mem_append_left _
      (by rw [hsplit, List.map_append]; exact List.mem_append_left _ h1)
  · exact List.mem_append_right _ h2

theorem wasmSandboxEnv_le_semChunks_gen {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0) :
    ∀ (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env),
      (∀ c ∈ chunks, ∃ cc, c = .acyc cc) →
      checkChunksCalls [] extSigs chunks = true →
      (∀ f ∈ sccChunksFns chunks,
        ∃ g ∈ (lowerModule wm).fns, f = g ∨ f = Fn.renorm g) →
      (∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀) →
      ∀ i, Env.le
        (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
        (semChunks extSigs Γ₀ chunks)
  | [], extSigs, Γ₀, _, _, _, hprev, i => by
      simpa only [sccChunksFns, List.map_nil, List.nil_append, semChunks] using hprev i
  | c :: cs, extSigs, Γ₀, hacyc, hcalls, hsub, hprev, i => by
      obtain ⟨cc, rfl⟩ := hacyc c List.mem_cons_self
      dsimp only [checkChunksCalls, Chunk.callsOk] at hcalls
      simp only [Bool.and_eq_true] at hcalls
      let M : Module := ⟨cc.fs, externsOfSigs extSigs, [], []⟩
      have hMacyc : M.checkAcyclic = true := hcalls.1
      have hsccW := lowerModule_moduleSccOk hv haux (fun _ _ _ _ _ _ _ => False)
      have hMscc : ModuleSccOk wasmLexRecIdx (WasmSandboxLexEnv wm) Γ₀ false M := by
        refine ⟨Module.namesNodup_of_checkNamesNodup
          (by simp only [Module.checkAcyclic, Bool.and_eq_true] at hMacyc; exact hMacyc.1),
          fun f hf => ?_⟩
        obtain ⟨g, hfwm, hfg⟩ := hsub f (List.mem_append_left _ hf)
        have hfnOk := hsccW.fnsOk g hfwm
        have hfwf : f.Wf := by
          rcases hfg with rfl | rfl
          · exact hfnOk.1
          · exact Func.renorm_wf g.body
        have hcallsM : f.callsOk M.sigs [] := fn_callsOk_of_checkAcyclic hMacyc hf
        refine ⟨hfwf, hcallsM, fun j xs m Q X hsp => ?_⟩
        have hwpF : Func.wp
            (Env.stepIdx wasmLexRecIdx ((lowerModule wm).fns.map Fn.sig)
              ((lowerModule wm).externs.map Extern.sig) (WasmSandboxLexEnv wm)
              (fun _ _ _ _ _ _ _ => False) false j) f.body xs m Q X := by
          rcases hfg with rfl | rfl
          · exact hfnOk.2.2 j xs m Q X hsp
          · exact Func.renorm_spec hfnOk.1 (hfnOk.2.2 j xs m Q X hsp)
        refine wp_env_agree_of_callsOk
          (hfwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units f.as))
          hcallsM (fun g' as bs hgM xs' m' P' E' hst => ?_) m hwpF
        rcases hst with ⟨_, j', hlt, _, hrec⟩ | ⟨hex, _⟩
        · rw [Module.sigs] at hgM
          rcases List.mem_append.mp hgM with hmf | hme
          · exact Or.inl ⟨hmf, j', hlt, Or.inl rfl, hrec⟩
          · have hme' : (g', as, bs) ∈ extSigs := by rwa [externsOfSigs_map_sig] at hme
            exact Or.inr ⟨hme, hprev j'.2 g' as bs xs' m' P' E' ⟨hme', hrec⟩⟩
        · simp [lowerModule] at hex
      have hle_M : ∀ j, Env.le (Env.restrict (WasmSandboxEnv wm j) (M.fns.map Fn.sig))
          (Env.semScc M Γ₀) := fun j => moduleSccOk_le_semScc hMscc (0, j)
      have hprev' : ∀ j, Env.le
          (Env.restrict (WasmSandboxEnv wm j) (cc.fs.map Fn.sig ++ extSigs))
          ((Chunk.acyc cc).sem extSigs Γ₀) := by
        intro j g as bs xs m Q X ⟨hmem, hsp⟩
        dsimp only [Chunk.sem, Env.sccStep]
        rcases List.mem_append.mp hmem with h1 | h2
        · exact Or.inl ⟨h1, hle_M j g as bs xs m Q X ⟨h1, hsp⟩⟩
        · refine Or.inr ⟨?_, hprev j g as bs xs m Q X ⟨h2, hsp⟩⟩
          rw [externsOfSigs_map_sig]; exact h2
      have hih := wasmSandboxEnv_le_semChunks_gen hv haux cs (cc.fs.map Fn.sig ++ extSigs)
        ((Chunk.acyc cc).sem extSigs Γ₀)
        (fun c' hc' => hacyc c' (List.mem_cons_of_mem _ hc'))
        hcalls.2
        (fun f hf => hsub f (List.mem_append_right _ hf))
        hprev' i
      intro g as bs xs m Q X ⟨hmem, hsp⟩
      dsimp only [semChunks, Chunk.fns]
      refine hih g as bs xs m Q X ⟨?_, hsp⟩
      dsimp only [sccChunksFns, Chunk.fns] at hmem
      simp only [List.map_append, List.mem_append] at hmem ⊢
      grind

/-- Any validated Wasm module's `WasmSandboxEnv` embeds into `semChunks` across any sequence of
`.acyc` chunks whose functions come from `(lowerModule wm).fns` and pass `checkChunksCalls`. -/
theorem wasmSandboxEnv_le_semChunks {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0) :
    ∀ (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env),
      (∀ c ∈ chunks, ∃ cc, c = .acyc cc) →
      checkChunksCalls [] extSigs chunks = true →
      (∀ f ∈ sccChunksFns chunks, f ∈ (lowerModule wm).fns) →
      (∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀) →
      ∀ i, Env.le
        (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
        (semChunks extSigs Γ₀ chunks) :=
  fun chunks extSigs Γ₀ hacyc hcalls hsub hprev i =>
    wasmSandboxEnv_le_semChunks_gen hv haux chunks extSigs Γ₀ hacyc hcalls
      (fun f hf => ⟨f, hsub f hf, Or.inl rfl⟩) hprev i

/-- Any validated Wasm module's `WasmSandboxEnv` embeds into `semChunks` across `.acyc` chunks
containing `Fn.renorm`-materialized copies of `(lowerModule wm).fns`. -/
theorem wasmSandboxEnv_le_semChunks_renorm {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0) :
    ∀ (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env),
      (∀ c ∈ chunks, ∃ cc, c = .acyc cc) →
      checkChunksCalls [] extSigs chunks = true →
      (∀ f ∈ sccChunksFns chunks, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g) →
      (∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀) →
      ∀ i, Env.le
        (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
        (semChunks extSigs Γ₀ chunks) :=
  fun chunks extSigs Γ₀ hacyc hcalls hsub hprev i =>
    wasmSandboxEnv_le_semChunks_gen hv haux chunks extSigs Γ₀ hacyc hcalls
      (fun f hf => let ⟨g, hg, hfg⟩ := hsub f hf; ⟨g, hg, Or.inr hfg⟩) hprev i

/-! ## 3. Generic `LinkedCertScc` Guest + `LinkedCert` Host Composition -/

private theorem sccChunksFns_mem {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {cs : List (Chunk T lt exits nX)} {f : Fn} :
    f ∈ sccChunksFns cs ↔ ∃ c ∈ cs, f ∈ c.fns := by
  induction cs with
  | nil => simp [sccChunksFns]
  | cons c rest ih =>
    dsimp only [sccChunksFns]
    simp only [List.mem_append, List.mem_cons, ih]
    exact ⟨fun | .inl h => ⟨c, .inl rfl, h⟩ | .inr ⟨c', hc', hf'⟩ => ⟨c', .inr hc', hf'⟩,
      fun | ⟨_, .inl rfl, hf⟩ => .inl hf | ⟨c', .inr hc', hf⟩ => .inr ⟨c', hc', hf⟩⟩

private theorem env_cast_sig {Γ : Env} {nm : Sym} {as as' bs bs' : List Ty}
    (ha : as' = as) (hb : bs' = bs) {xs : Tup Val as'} {m : Mem 64} {Q : Post bs'} {X : XPost}
    (h : Γ nm as' bs' xs m Q X) : Γ nm as bs (ha ▸ xs) m (hb ▸ Q) X := by
  subst ha; subst hb; exact h

private theorem linked_certScc_wasmGuest_fnSpec_core
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG guestBound : Nat} {wm : WModule} {topoMod : Module} {guestName : Sym}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = g ∨ f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {fEntry : Fn} (hfEntryTopo : fEntry ∈ topoMod.fns)
    (hfEntryEq : fEntry = lowerFn wm wf ∨ fEntry = Fn.renorm (lowerFn wm wf))
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound guestName ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0 := by
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : ((sccChunksFns guestCert.chunks).map Fn.name).Nodup :=
    (List.nodup_append.mp hp.2.2.2.2.1).1
  have hmemScc : fEntry ∈ sccChunksFns guestCert.chunks := guestCert.fns_eq ▸ hfEntryTopo
  obtain ⟨cEntry, hcEntry, hfEntry⟩ := sccChunksFns_mem.mp hmemScc
  have hfSigFields : fEntry.name = (lowerFn wm wf).name ∧
      fEntry.as = (lowerFn wm wf).as ∧ fEntry.rs = (lowerFn wm wf).rs ∧
      fEntry.sig = (lowerFn wm wf).sig := by
    rcases hfEntryEq with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hnmG : fEntry.name = guestName := hfSigFields.1.trans hname
  have hbeq : guestCert.bound guestName = cEntry.bound guestName := by
    have hnmMem : guestName ∈ cEntry.fns.map Fn.name := by
      rw [← hnmG]; exact List.mem_map_of_mem hfEntry
    exact guestCert.bound_eq_chunk hcEntry hnmMem
  rw [hbeq] at hbound
  have hsubW : ∀ f ∈ sccChunksFns guestCert.chunks,
      ∃ g ∈ (lowerModule wm).fns, f = g ∨ f = Fn.renorm g := fun f hf =>
    hsub f (guestCert.fns_eq ▸ hf)
  have hwfQ : ∀ f ∈ sccChunksFns guestCert.chunks, f.Wf := fun f hf => by
    obtain ⟨g, hgm, hfg⟩ := hsubW f hf
    have hgwf := lowerModule_wf wm g hgm
    rcases hfg with rfl | rfl
    · exact hgwf
    · exact Func.renorm_wf g.body
  have hsuppQ : ∀ f ∈ sccChunksFns guestCert.chunks,
      (f.earlyOpt).body.supportsSource lt = true := by
    intro f hf
    obtain ⟨c, hc, hf'⟩ := sccChunksFns_mem.mp hf
    obtain ⟨cc, rfl⟩ := hacyc c hc
    exact cc.compiled.supportsSource f hf'
  have hnd' :
      ((sccChunksFns guestCert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup :=
    by simpa only [List.map_nil, List.append_nil] using hnd
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False) guestCert.chunks
    k_g hc_g hu hp.1 guestCert.callsCheck hnd' hwfQ hsuppQ
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) cEntry hcEntry fEntry hfEntry
  have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hle_sem := wasmSandboxEnv_le_semChunks_gen hval haux guestCert.chunks []
    (fun _ _ _ _ _ _ _ => False) hacyc guestCert.callsCheck hsubW
    (fun _ _ _ _ _ _ _ _ h0 => nomatch h0.1)
  have hguestRaw : T.FnSpec h guestName wasmI32x3GuestSpec
      (cEntry.bound guestName) 0 := by
    have hspG := hres.2
    have hnmW : (lowerFn wm wf).name = guestName := hname
    rw [hfSigFields.1, hfSigFields.2.1, hfSigFields.2.2.1, hnmW, hftEq.1, hftEq.2, hasL, hbsL]
      at hspG
    refine Target.FnSpec.of_spec T hspG ?_
    rintro xs m Q X hsp
    have hsb := wasmI32x3GuestSpec_to_sandbox hwf hname hmem hft
      (by rcases hsp with ⟨mb, ml, mc, R, hi, hp'⟩; exact ⟨mb, ml, mc, R, hi, hp'⟩)
    have hsigMem : (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        (sccChunksFns guestCert.chunks).map Fn.sig ++ [] := by
      rw [List.append_nil]
      have hsigEq : (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) = fEntry.sig := by
        rw [hfSigFields.2.2.2]
        simp only [Fn.sig, hnmW, hftEq.1, hftEq.2]
      rw [hsigEq]
      exact List.mem_map_of_mem hmemScc
    have hsem := hle_sem xs.2.1.toNat _ _ _ xs m Q (fun _ _ _ _ => False) ⟨hsigMem, hsb⟩
    refine ⟨[i64, i64, i32, i32, i32], [i32, i64, i32], hasL, hbsL, xs, Q,
      (fun _ _ _ _ => False), ?_, ?_, ?_, ?_⟩
    · have hc := encodeTup_eq_cast_of_legalSig_eq hasL xs
      rw [hc, cast_cast, cast_eq]
    · rintro ys m' ⟨xs', hxs', hq⟩
      have hc := encodeTup_eq_cast_of_legalSig_eq hbsL xs'
      rw [hc] at hxs'
      subst hxs'
      simpa only [cast_cast, cast_eq] using hq
    · rintro _ _ _ _ ⟨_, _, _, _, hx⟩
      exact False.elim hx
    · refine ⟨hnmG.symm, (hfSigFields.2.1.trans hftEq.1).symm,
        (hfSigFields.2.2.1.trans hftEq.2).symm, ?_⟩
      exact env_cast_sig (hfSigFields.2.1.trans hftEq.1).symm
        (hfSigFields.2.2.1.trans hftEq.2).symm (by rw [hnmG]; exact hsem)
  exact Target.FnSpec.mono_stack T hguestRaw hbound hbound64

/-- Lift any `decodeNormalizeAndLowerWasm`-accepted `.wasm` guest `LinkedCertScc` exporting
`guestName : (.i32, .i32, .i32) → .i32` onto `T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0`.
-/
theorem linked_certScc_wasmGuest_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module} {guestName : Sym}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound guestName ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0 := by
  obtain ⟨hval, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact linked_certScc_wasmGuest_fnSpec_core hval haux
    (fun f hf => ⟨f, hqm ▸ hsub f hf, Or.inl rfl⟩)
    hwf hname hmem hft hmemTopo (Or.inl rfl) guestCert hacyc hbound hbound64 h k_g hc_g hu
    h8 h32 h64

/-- Lift any `validateModule`-checked, `Fn.renorm`-materialized Wasm guest `LinkedCertScc`
exporting `guestName : (.i32, .i32, .i32) → .i32` (with zero `decodeNormalizeAndLowerWasm`
hypotheses) onto `T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0`. -/
theorem linked_certScc_wasmGuest_fnSpec_of_validate_renorm
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG guestBound : Nat} {wm : WModule} {topoMod : Module} {guestName : Sym}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound guestName ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0 :=
  linked_certScc_wasmGuest_fnSpec_core hval haux
    (fun f hf => let ⟨g, hg, hfg⟩ := hsub f hf; ⟨g, hg, Or.inr hfg⟩)
    hwf hname hmem hft hmemTopo (Or.inr rfl) guestCert hacyc hbound hbound64 h k_g hc_g hu
    h8 h32 h64

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

private theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).1

private theorem moduleOk_wp {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).2.2

private theorem wasmGuest_not_in_fns {Γ : Env} {M : Module} {guestName : Sym}
    (hM : ModuleOk Γ M) (hExt : M.externs = [wasmI32x3GuestExtern guestName]) :
    guestName ∉ M.fns.map Fn.name := by
  have hdisj := (List.nodup_append.mp hM.nodup).2.2
  have hexMem : guestName ∈ M.externs.map Extern.name := by
    rw [hExt]; exact List.mem_cons_self
  exact fun hfn => hdisj guestName hfn guestName hexMem rfl

private theorem wasmGuest_fnSpec_to_legalEnv {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {M : Module} {Γ : Env} {guestName : Sym} {guestBound : Nat}
    (hM : ModuleOk Γ M) (hExt : M.externs = [wasmI32x3GuestExtern guestName])
    (hrow : ∀ xs m Q X, Γ guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0) :
    ∀ p ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)],
      T.FnSpec h p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only [wasmI32x3GuestExtern, Extern.sig]
  refine Target.FnSpec.of_spec T hguest ?_
  rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, _, ⟨hsig, hΓ⟩⟩
  have hnotFn : guestName ∉ M.fns.map Fn.name := wasmGuest_not_in_fns hM hExt
  have hsigExt : (guestName, as₀, bs₀) ∈ M.externs.map Extern.sig := by
    rw [Module.sigs] at hsig
    rcases List.mem_append.mp hsig with hfn | hext
    · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
      have hfnNm : f.name = guestName := congrArg Prod.fst hfeq
      exact absurd (hfnNm ▸ List.mem_map_of_mem hf : guestName ∈ M.fns.map Fn.name) hnotFn
    · exact hext
  rw [hExt, List.map_cons, List.map_nil, List.mem_singleton] at hsigExt
  rcases Prod.mk.inj hsigExt with ⟨_, hrest⟩
  rcases Prod.mk.inj hrest with ⟨ha_eq, hb_eq⟩
  have ha_eq' : as₀ = [i64, i64, i32, i32, i32] := ha_eq
  have hb_eq' : bs₀ = [i32, i64, i32] := hb_eq
  subst ha_eq'; subst hb_eq'
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hc_in := encodeTup_eq_cast_of_legalSig_eq hasL xs₀
  rw [hc_in, cast_cast, cast_eq] at hxs₀
  subst hxs₀
  rcases hrow xs₀ m P₀ E₀ hΓ with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  refine ⟨memBase, memLen, memCap, R, hinv, fun ys m' hwp => ?_⟩
  have hq := hQ₀ (cast (congrArg (Tup Val) hbsL.symm) ys) m' ⟨ys, ?_, hpost ys m' hwp⟩
  · simpa only [cast_cast, cast_eq] using hq
  · exact encodeTup_eq_cast_of_legalSig_eq hbsL ys

private theorem linked_certScc_host_fnSpec_of_guest
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBH guestBound : Nat}
    (M : Module) (Γ : Env) (guestName : Sym)
    (hM : ModuleOk Γ M)
    (hExt : M.externs = [wasmI32x3GuestExtern guestName])
    (hnoExit : ∀ f as bs xs m Q X X', Γ f as bs xs m Q X → Γ f as bs xs m Q X')
    (hrow : ∀ xs m Q X, Γ guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X)
    {entryFn : Fn} (hEntry : entryFn ∈ M.fns) (entrySpec : Spec entryFn.as entryFn.rs)
    (hEntrySpec : ∀ xs m Q X, entrySpec xs m Q X → Γ entryFn.name entryFn.as entryFn.rs xs m Q X)
    (hhas : lt.legalSig entryFn.as = entryFn.as)
    (hhrs : lt.legalSig entryFn.rs = entryFn.rs)
    (hostCert : LinkedCert T L lt hcl M [((wasmI32x3GuestExtern guestName).sig, guestBound)] [] 0
      maxBH)
    (h : T.mach.Host) (k_h : Nat)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0) :
    T.Defined h entryFn.name ∧
      T.FnSpec h entryFn.name entrySpec (hostCert.bound entryFn.name) 0 := by
  have hextU :
      (∀ p ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)],
        ∀ q ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)], p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)], p.1.1 ∉ M.fns.map Fn.name) := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq _; simp at hp hq; subst hp; subst hq; rfl
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact wasmGuest_not_in_fns hM hExt
  have hextH := wasmGuest_fnSpec_to_legalEnv hM hExt hrow h8 h32 h64 hguest
  have hres := hostCert.fnSpec h Γ k_h hc_h hu (moduleOk_checkAcyclic hM) (moduleOk_wf hM)
    (moduleOk_wp hM) hextH hextU (fun _ hx => nomatch hx) hEntry
  have hmemSig : entryFn.sig ∈ M.sigs := List.mem_append_left _ (List.mem_map_of_mem hEntry)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hhas hhrs hmemSig
    (fun args m Q X X' hp => hnoExit entryFn.name entryFn.as entryFn.rs args m Q X X' hp)
    (by simpa only [hhas, hhrs] using hres.2)
  exact ⟨hres.1, Target.FnSpec.of_spec T hsrc hEntrySpec⟩

/-- **Target-generic `LinkedCert` host + `LinkedCertScc` Wasm32 guest composition theorem:**
Composes ANY `ModuleOk Γ M` acyclic host `LinkedCert` whose sole extern is
`wasmI32x3GuestExtern guestName` with ANY `decodeNormalizeAndLowerWasm`-accepted `.wasm` guest
`LinkedCertScc` on any shared machine-code host `h` (`IsInfixAt` + `LabelsUnique`), yielding
`T.Defined h entryFn.name` and `T.FnSpec h entryFn.name entrySpec (hostCert.bound entryFn.name) 0`.
-/
theorem linked_certScc_host_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (M : Module) (Γ : Env) (guestName : Sym)
    (hM : ModuleOk Γ M)
    (hExt : M.externs = [wasmI32x3GuestExtern guestName])
    (hnoExit : ∀ f as bs xs m Q X X', Γ f as bs xs m Q X → Γ f as bs xs m Q X')
    (hrow : ∀ xs m Q X, Γ guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X)
    {entryFn : Fn} (hEntry : entryFn ∈ M.fns) (entrySpec : Spec entryFn.as entryFn.rs)
    (hEntrySpec : ∀ xs m Q X, entrySpec xs m Q X → Γ entryFn.name entryFn.as entryFn.rs xs m Q X)
    (hhas : lt.legalSig entryFn.as = entryFn.as)
    (hhrs : lt.legalSig entryFn.rs = entryFn.rs)
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound guestName ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl M [((wasmI32x3GuestExtern guestName).sig, guestBound)] [] 0
      maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h entryFn.name ∧
      T.FnSpec h entryFn.name entrySpec (hostCert.bound entryFn.name) 0 :=
  linked_certScc_host_fnSpec_of_guest M Γ guestName hM hExt hnoExit hrow hEntry entrySpec
    hEntrySpec hhas hhrs hostCert h k_h hc_h hu h8 h32 h64
    (linked_certScc_wasmGuest_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert
      hacyc hbound hbound64 h k_g hc_g hu h8 h32 h64)

/-- **Target-generic `LinkedCert` host + `Fn.renorm`-materialized `LinkedCertScc` guest
composition theorem:** direct `validateModule wm = true` + `Fn.renorm` counterpart to
`linked_certScc_host_fnSpec`, eliminating runtime `decodeNormalizeAndLowerWasm` hypotheses. -/
theorem linked_certScc_host_fnSpec_of_validate_renorm
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (M : Module) (Γ : Env) (guestName : Sym)
    (hM : ModuleOk Γ M)
    (hExt : M.externs = [wasmI32x3GuestExtern guestName])
    (hnoExit : ∀ f as bs xs m Q X X', Γ f as bs xs m Q X → Γ f as bs xs m Q X')
    (hrow : ∀ xs m Q X, Γ guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X)
    {entryFn : Fn} (hEntry : entryFn ∈ M.fns) (entrySpec : Spec entryFn.as entryFn.rs)
    (hEntrySpec : ∀ xs m Q X, entrySpec xs m Q X → Γ entryFn.name entryFn.as entryFn.rs xs m Q X)
    (hhas : lt.legalSig entryFn.as = entryFn.as)
    (hhrs : lt.legalSig entryFn.rs = entryFn.rs)
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound guestName ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl M [((wasmI32x3GuestExtern guestName).sig, guestBound)] [] 0
      maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h entryFn.name ∧
      T.FnSpec h entryFn.name entrySpec (hostCert.bound entryFn.name) 0 :=
  linked_certScc_host_fnSpec_of_guest M Γ guestName hM hExt hnoExit hrow hEntry entrySpec
    hEntrySpec hhas hhrs hostCert h k_h hc_h hu h8 h32 h64
    (linked_certScc_wasmGuest_fnSpec_of_validate_renorm hval haux hsub hwf hname hmem hft
      hmemTopo guestCert hacyc hbound hbound64 h k_g hc_g hu h8 h32 h64)

end

end LeanQbe.T.Wasm.HostGuestLink
