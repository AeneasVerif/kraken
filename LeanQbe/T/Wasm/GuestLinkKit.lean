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

mutual
public theorem expr_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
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

public theorem blocks_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ s, s ∈ allowed₁ → s ∈ allowed₂) :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed₁ exits → bs.callsOk allowed₂ exits
  | _, .nil, _ => trivial
  | _, .cons b bs, h =>
      ⟨expr_callsOk_mono hsub (b (Tup.units _)) h.1, blocks_callsOk_mono hsub bs h.2⟩
end

/-- Every function in an acyclic module `M` only calls signatures in `M.sigs`. -/
public theorem fn_callsOk_of_checkAcyclic {M : Module} (hacyc : M.checkAcyclic = true)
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

/-- `wasmI32x3GuestExtern` parameter and result signatures are fixed whenever `i32` and `i64`
are native (`h8` not required). -/
public theorem legalSig_wasmI32x3 {lt : LegalTarget}
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] ∧
    lt.legalSig [i32, i64, i32] = [i32, i64, i32] := by
  constructor <;> simp [LegalTarget.legalSig, h32, h64]

/-! ## 3. Wasm `(i32, i32, i32) → i32` Casts, Sandbox Embeddings & Closed Guest+Host `ModuleOk` -/

public theorem wasm_tup2_ndrec {as bs : List Ty} (h : i64 :: i64 :: as = i64 :: i64 :: bs)
    (v0 v1 : BitVec 64) (xs : Tup Val as) :
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).1 = v0) ∧
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).2.1 = v1) := by
  have heq : as = bs := (List.cons.inj (List.cons.inj h).2).2
  subst heq
  exact ⟨rfl, rfl⟩

public theorem wasm_post_cast {m' : Mem 64} {Q : Post [i32, i64, i32]}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    {ft : WFuncTy} (hft : ft = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (hpost : ∀ ys mem',
      WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem') :
    ∀ ys, WasmPost true vmCtx memBase memLen memCap fuel ft.results R ys m' → (hb ▸ Q) ys m' := by
  subst hft
  intro ys hwp
  exact hpost ys m' hwp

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

/-- Embed `wasmI32x3GuestSpec` directly into `WasmSandboxEnv wm xs.2.1.toNat` for any `XPost`. -/
public theorem wasmI32x3GuestSpec_to_sandbox {wm : WModule} {wf : WFunc} {guestName : Sym}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName) (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    {X : XPost} (hsp : wasmI32x3GuestSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat guestName [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q X := by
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

private theorem sccChunksFns_mem_iff {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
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

/-- Core multi-chunk `.acyc` guest `T.FnSpec` theorem supporting both raw `lowerModule wm`
functions and `Fn.renorm`-materialized copies (requiring only `h32` and `h64`). -/
public theorem wasmGuest_scc_chunks_fnSpec_core
    {T : Target} [PostPairOk T] {lt : LegalTarget}
    {wm : WModule} {guestName : Sym}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = guestName)
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks,
      ∃ g ∈ (lowerModule wm).fns, f = g ∨ f = Fn.renorm g)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    {fEntry : Fn} (hfEntry : fEntry ∈ cEntry.fns)
    (hfEntryEq : fEntry = lowerFn wm wf ∨ fEntry = Fn.renorm (lowerFn wm wf))
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g)
    (hu : T.LabelsUnique h) :
    T.FnSpec h guestName wasmI32x3GuestSpec (cEntry.bound guestName) 0 := by
  have hwfQ : ∀ f ∈ sccChunksFns guestChunks, f.Wf := fun f hf => by
    obtain ⟨g, hgm, hfg⟩ := hsub f hf
    have hgwf := lowerModule_wf wm g hgm
    rcases hfg with rfl | rfl
    · exact hgwf
    · exact Func.renorm_wf g.body
  have hsuppQ : ∀ f ∈ sccChunksFns guestChunks, (f.earlyOpt).body.supportsSource lt = true := by
    intro f hf
    obtain ⟨c, hc, hfc⟩ := sccChunksFns_mem_iff.mp hf
    obtain ⟨cc, rfl⟩ := hacyc c hc
    exact cc.compiled.supportsSource f hfc
  have hnd' :
      ((sccChunksFns guestChunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
    simpa only [List.map_nil, List.append_nil] using hnd
  have hres := linkChunks_fnSpec h [] [] wasmBotEnv guestChunks k_g hc_g hu
    hchkExt hcalls hnd' hwfQ hsuppQ (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) cEntry hcEntry fEntry hfEntry
  have hmemAll : fEntry ∈ sccChunksFns guestChunks :=
    sccChunksFns_mem_iff.mpr ⟨cEntry, hcEntry, hfEntry⟩
  have hfSigFields : fEntry.name = (lowerFn wm wf).name ∧
      fEntry.as = (lowerFn wm wf).as ∧ fEntry.rs = (lowerFn wm wf).rs ∧
      fEntry.sig = (lowerFn wm wf).sig := by
    rcases hfEntryEq with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
  have ⟨hasL, hbsL⟩ := legalSig_wasmI32x3 h32 h64
  have hle_sem := HostGuestLink.wasmSandboxEnv_le_semChunks_gen hval haux guestChunks []
    wasmBotEnv hacyc hcalls hsub (fun _ _ _ _ _ _ _ _ h0 => nomatch h0.1)
  have hspG := hres.2
  have hnmW : (lowerFn wm wf).name = guestName := hname
  have hnmG : fEntry.name = guestName := hfSigFields.1.trans hname
  rw [hfSigFields.1, hfSigFields.2.1, hfSigFields.2.2.1, hnmW, hftEq.1, hftEq.2, hasL, hbsL]
    at hspG
  refine Target.FnSpec.of_spec T hspG ?_
  rintro xs m Q X hsp
  have hsb := wasmI32x3GuestSpec_to_sandbox hwf hname hmem hft (X := fun _ _ _ _ => False)
    (by rcases hsp with ⟨mb, ml, mc, R, hi, hp⟩; exact ⟨mb, ml, mc, R, hi, hp⟩)
  have hsigMem : (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      (sccChunksFns guestChunks).map Fn.sig ++ [] := by
    rw [List.append_nil]
    have hsigEq : (guestName, [i64, i64, i32, i32, i32], [i32, i64, i32]) = fEntry.sig := by
      rw [hfSigFields.2.2.2]
      simp only [Fn.sig, hnmW, hftEq.1, hftEq.2]
    rw [hsigEq]
    exact List.mem_map_of_mem hmemAll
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

/-- Lift any `LinkedCertScc` guest (raw or `Fn.renorm`) onto
`T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0` (requiring only `h32` and `h64`). -/
public theorem wasmGuest_certScc_fnSpec_core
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
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0 := by
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : ((sccChunksFns guestCert.chunks).map Fn.name).Nodup :=
    (List.nodup_append.mp hp.2.2.2.2.1).1
  obtain ⟨cEntry, hcEntry, hfEntry⟩ :=
    sccChunksFns_mem_iff.mp (guestCert.fns_eq ▸ hfEntryTopo)
  have hnmG : fEntry.name = guestName := by
    rcases hfEntryEq with rfl | rfl <;> exact hname
  have hbeq : guestCert.bound guestName = cEntry.bound guestName :=
    guestCert.bound_eq_chunk hcEntry (hnmG ▸ List.mem_map_of_mem hfEntry)
  have hraw := wasmGuest_scc_chunks_fnSpec_core hval haux hwf hname hmem hft
    guestCert.chunks hacyc (fun f hf => hsub f (guestCert.fns_eq ▸ hf))
    hp.1 guestCert.callsCheck hnd hcEntry hfEntry hfEntryEq h32 h64 h k_g hc_g hu
  exact Target.FnSpec.mono_stack T hraw (hbeq ▸ hbound) hbound64

private theorem wasmGuest_not_in_fns {Γ : Env} {M : Module} {guestName : Sym}
    (hM : ModuleOk Γ M) (hExt : M.externs = [wasmI32x3GuestExtern guestName]) :
    guestName ∉ M.fns.map Fn.name := by
  have hdisj := (List.nodup_append.mp hM.nodup).2.2
  have hexMem : guestName ∈ M.externs.map Extern.name := by
    rw [hExt]; exact List.mem_cons_self
  exact fun hfn => hdisj guestName hfn guestName hexMem rfl

/-- Adapt a guest `T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0` to `legalEnv` of any
`ModuleOk Γ M` host whose sole extern is `wasmI32x3GuestExtern guestName` (`h32, h64` only). -/
public theorem wasmGuest_fnSpec_to_legalEnv {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {M : Module} {Γ : Env} {guestName : Sym} {guestBound : Nat}
    (hM : ModuleOk Γ M) (hExt : M.externs = [wasmI32x3GuestExtern guestName])
    (hrow : ∀ xs m Q X, Γ guestName [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0) :
    ∀ p ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)],
      T.FnSpec h p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  dsimp only [wasmI32x3GuestExtern, Extern.sig]
  refine Target.FnSpec.of_spec T hguest ?_
  rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, _, ⟨hsig, hΓ⟩⟩
  have hnotFn : guestName ∉ M.fns.map Fn.name := wasmGuest_not_in_fns hM hExt
  have hsigExt : (guestName, as₀, bs₀) ∈ M.externs.map Extern.sig := by
    rw [Module.sigs] at hsig
    rcases List.mem_append.mp hsig with hfn | hext
    · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
      have hfnNm : f.name = guestName := congrArg Prod.fst hfeq
      exact absurd (hfnNm ▸ List.mem_map_of_mem hf) hnotFn
    · exact hext
  rw [hExt, List.map_cons, List.map_nil, List.mem_singleton] at hsigExt
  rcases Prod.mk.inj hsigExt with ⟨_, hrest⟩
  rcases Prod.mk.inj hrest with ⟨ha_eq, hb_eq⟩
  have ha_eq' : as₀ = [i64, i64, i32, i32, i32] := ha_eq
  have hb_eq' : bs₀ = [i32, i64, i32] := hb_eq
  subst ha_eq'; subst hb_eq'
  have ⟨hasL, hbsL⟩ := legalSig_wasmI32x3 h32 h64
  have hc_in := encodeTup_eq_cast_of_legalSig_eq hasL xs₀
  rw [hc_in, cast_cast, cast_eq] at hxs₀
  subst hxs₀
  rcases hrow xs₀ m P₀ E₀ hΓ with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  refine ⟨memBase, memLen, memCap, R, hinv, fun ys m' hwp => ?_⟩
  have hq := hQ₀ (cast (congrArg (Tup Val) hbsL.symm) ys) m'
    ⟨ys, encodeTup_eq_cast_of_legalSig_eq hbsL ys, hpost ys m' hwp⟩
  simpa only [cast_cast, cast_eq] using hq

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup,
    checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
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

/-- Lift a guest `T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0` through any `LinkedCert`
for a `ModuleOk Γ M` host onto any `entryFn ∈ M.fns` (requiring only `h32` and `h64`). -/
public theorem wasmHost_linkedCert_entry_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBH guestBound : Nat}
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
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h guestName wasmI32x3GuestSpec guestBound 0) :
    T.Defined h entryFn.name ∧
      T.FnSpec h entryFn.name entrySpec (hostCert.bound entryFn.name) 0 := by
  have hextU :
      (∀ p ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)],
        ∀ q ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)], p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ [((wasmI32x3GuestExtern guestName).sig, guestBound)], p.1.1 ∉ M.fns.map Fn.name) := by
    refine ⟨fun _ hp _ hq _ => ?_, fun _ hp => ?_⟩
    · rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl
    · rcases List.mem_singleton.mp hp with rfl; exact wasmGuest_not_in_fns hM hExt
  have hextH := wasmGuest_fnSpec_to_legalEnv hM hExt hrow h32 h64 hguest
  have hres := hostCert.fnSpec h Γ k_h hc_h hu (moduleOk_checkAcyclic hM) (moduleOk_wf hM)
    (moduleOk_wp hM) hextH hextU (fun _ hx => nomatch hx) hEntry
  have hmemSig : entryFn.sig ∈ M.sigs := List.mem_append_left _ (List.mem_map_of_mem hEntry)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hhas hhrs hmemSig
    (fun args m Q X X' hp => hnoExit entryFn.name entryFn.as entryFn.rs args m Q X X' hp)
    (by simpa only [hhas, hhrs] using hres.2)
  exact ⟨hres.1, Target.FnSpec.of_spec T hsrc hEntrySpec⟩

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
