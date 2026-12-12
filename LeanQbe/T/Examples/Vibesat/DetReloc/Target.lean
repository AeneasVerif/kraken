/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.TargetLift
public import LeanQbe.T.Det.InlineDet
public import LeanQbe.T.Examples.Vibesat.DetReloc.Boundary
public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
import LeanQbe.T.Det.Frame
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.MainLemmas
import Kraken.Mem

/-!
# Target-Parametric Machine-Level Determinism for Vibesat (`Vibesat.DetReloc.Target`)

100% architecture-parametric (`0` `Amd64` or `Arm64` imports): lifts
`Boundary.vibesat_solve_bytes_reloc` through arbitrary acyclic `LinkedCertScc` Wasm guests,
`vibesatHostCert` (`vibesatHostModule.inlinePlan fullPlan`), `LinkedCert.fnSpec_inlinePlan`,
`Target.FnSpec.det_eventually`, and `detFunc_of_reloc`:
- `maskVibesatScalars`, `vibesatScalarBytesEq_iff_mask`, `vibesatScalarBytesEq_mask_self`
- `topoModClean_checkAcyclic_of_certScc` & `filterGuestTbl_*` (0 extra hypotheses for `Claims`)
- `vibesat_solve_bytes_pure_det` & `vibesat_solve_bytes_ir_det`
- `vibesat_solve_bytes_det_of_cert` & `vibesat_solve_bytes_zero_work_det_of_cert`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link.Common

public section

/-- Canonical `RelocSig` of lowered Wasm entry `vibesat_wasm_xorgauss`. -/
abbrev vibesatWasmExtRelocSig : RelocSig := wasmExtRelocSig

/-! ## 1. Scalar Projection (`maskVibesatScalars`) -/

/-- Canonical mask projecting a Vibesat work buffer onto its scalar-byte equivalence class (`0` on
pointer slots `[2304, 3456)` and `WasmVmCtx.mem_base` `[vibesatVmBaseOff wlen, +8)`). -/
@[expose] def maskVibesatScalars (w : List UInt8) : List UInt8 :=
  w.mapIdx fun off b => if isVibesatScalarOff w.length off then b else 0

theorem maskVibesatScalars_length (w : List UInt8) :
    (maskVibesatScalars w).length = w.length := by
  simp [maskVibesatScalars, List.length_mapIdx]

theorem vibesatScalarBytesEq_iff_mask {w1 w2 : List UInt8} :
    vibesatScalarBytesEq w1 w2 ↔ maskVibesatScalars w1 = maskVibesatScalars w2 := by
  constructor
  · rintro ⟨hlen, hsc⟩
    apply List.ext_getElem?; intro i
    by_cases hi : i < w1.length
    · rw [List.getElem?_eq_getElem (by rw [maskVibesatScalars_length]; exact hi),
        List.getElem?_eq_getElem (by rw [maskVibesatScalars_length]; omega)]
      simp only [maskVibesatScalars, List.getElem_mapIdx, hlen]
      cases hc : isVibesatScalarOff w2.length i
      · simp
      · simp only [↓reduceIte]
        have heq := hsc i hi (hlen ▸ hc)
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at heq
        exact heq
    · rw [List.getElem?_eq_none (by rw [maskVibesatScalars_length]; omega),
        List.getElem?_eq_none (by rw [maskVibesatScalars_length]; omega)]
  · intro heq
    have hlen : w1.length = w2.length := by
      have := congrArg List.length heq
      rwa [maskVibesatScalars_length, maskVibesatScalars_length] at this
    refine ⟨hlen, fun off hoff hsc => ?_⟩
    have hget := congrArg (fun xs : List UInt8 => xs[off]?) heq
    rw [List.getElem?_eq_getElem (by rw [maskVibesatScalars_length]; exact hoff),
      List.getElem?_eq_getElem (by rw [maskVibesatScalars_length]; omega)] at hget
    simp only [maskVibesatScalars, List.getElem_mapIdx, hsc, ← hlen, ↓reduceIte,
      Option.some.injEq] at hget
    rw [List.getElem?_eq_getElem hoff, List.getElem?_eq_getElem (by omega), hget]

theorem vibesatScalarBytesEq_mask_self (w : List UInt8) :
    vibesatScalarBytesEq w (maskVibesatScalars w) := by
  rw [vibesatScalarBytesEq_iff_mask]
  apply List.ext_getElem?; intro i
  by_cases hi : i < w.length
  · rw [List.getElem?_eq_getElem (by rw [maskVibesatScalars_length]; exact hi),
      List.getElem?_eq_getElem
        (by rw [maskVibesatScalars_length, maskVibesatScalars_length]; exact hi)]
    simp only [maskVibesatScalars, List.getElem_mapIdx, List.length_mapIdx]
    cases isVibesatScalarOff w.length i <;> simp
  · rw [List.getElem?_eq_none (by rw [maskVibesatScalars_length]; omega),
      List.getElem?_eq_none (by rw [maskVibesatScalars_length, maskVibesatScalars_length]; omega)]

/-! ## 2. Clean `topoModClean`, Acyclicity Transfer, & `filterGuestTbl` -/

/-- Extern-free / exit-free view of lowered Wasm guest `topoMod`. -/
@[expose] def topoModClean (topoMod : Module) : Module :=
  { fns := topoMod.fns, externs := [], exits := [] }

mutual
private theorem expr_checkCallsOk_mono {al₁ al₂ : List SigEntry} {exits : List Sym}
    (hmono : ∀ s, s ∈ al₁ → s ∈ al₂) {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.checkCallsOk al₁ exits = true → e.checkCallsOk al₂ exits = true
  | .let_ _ k, h => expr_checkCallsOk_mono hmono (k (Tup.units _)) h
  | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h => expr_checkCallsOk_mono hmono (k ()) h
  | .store _ _ k, h => expr_checkCallsOk_mono hmono k h
  | .call f (as := as) (bs := bs) _ k _, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true, List.any_eq_true, SigEntry.beq_iff_eq] at h ⊢
    rcases h with ⟨⟨s, hs, rfl⟩, hk⟩
    exact ⟨⟨(f, as, bs), hmono _ hs, rfl⟩, expr_checkCallsOk_mono hmono (k (Tup.units bs)) hk⟩
  | .callTable tbl (as := as) (bs := bs) _ _ k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      SigEntry.beq_iff_eq] at h ⊢
    refine ⟨fun f hf => ?_, expr_checkCallsOk_mono hmono (k (Tup.units bs)) h.2⟩
    rcases h.1 f hf with ⟨s, hs, rfl⟩
    exact ⟨(f, as, bs), hmono _ hs, rfl⟩
  | .callInd _ (bs := bs) _ k, h => expr_checkCallsOk_mono hmono (k (Tup.units bs)) h
  | .stackalloc _ _ (ts := ts) body k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨expr_checkCallsOk_mono hmono (body () ()) h.1,
      expr_checkCallsOk_mono hmono (k (Tup.units ts)) h.2⟩
  | .jnz _ t e, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨expr_checkCallsOk_mono hmono t h.1, expr_checkCallsOk_mono hmono e h.2⟩
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => h
  | .group (sig := sig) bodies k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨blocks_checkCallsOk_mono hmono (bodies (Tup.units sig)) h.1,
      expr_checkCallsOk_mono hmono (k (Tup.units sig)) h.2⟩

private theorem blocks_checkCallsOk_mono {al₁ al₂ : List SigEntry} {exits : List Sym}
    (hmono : ∀ s, s ∈ al₁ → s ∈ al₂) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.checkCallsOk al₁ exits = true → bs.checkCallsOk al₂ exits = true
  | _, .nil, h => h
  | _, .cons b bs, h => by
    simp only [Blocks.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨expr_checkCallsOk_mono hmono (b (Tup.units _)) h.1,
      blocks_checkCallsOk_mono hmono bs h.2⟩
end

private theorem checkFnsCallsOk_mono_left {extSigs : List SigEntry} :
    ∀ (fns : List Fn) {al₁ al₂ : List SigEntry},
      (∀ s, s ∈ al₁ ++ extSigs → s ∈ al₂) →
      Module.checkFnsCallsOk [] extSigs al₁ fns = true →
      Module.checkFnsCallsOk [] [] al₂ fns = true
  | [], _, _, _, _ => rfl
  | fn :: rest, al₁, al₂, hmono, h => by
    simp only [Module.checkFnsCallsOk, Bool.and_eq_true, List.append_nil] at h ⊢
    refine ⟨expr_checkCallsOk_mono hmono _ h.1,
      checkFnsCallsOk_mono_left rest (fun s hs => ?_) h.2⟩
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact List.mem_append_left _ (hmono s (List.mem_append_left _ h1a))
      · exact List.mem_append_right _ h1b
    · exact List.mem_append_left _ (hmono s (List.mem_append_right _ h2))

private theorem checkFnsCallsOk_append :
    ∀ (fns₁ fns₂ : List Fn) (al : List SigEntry),
      Module.checkFnsCallsOk [] [] al fns₁ = true →
      Module.checkFnsCallsOk [] [] (al ++ fns₁.map Fn.sig) fns₂ = true →
      Module.checkFnsCallsOk [] [] al (fns₁ ++ fns₂) = true
  | [], _, _, _, h2 => by simpa using h2
  | fn :: rest, fns₂, al, h1, h2 => by
    simp only [List.cons_append, Module.checkFnsCallsOk, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, checkFnsCallsOk_append rest fns₂ (al ++ [fn.sig]) h1.2 ?_⟩
    simpa [List.map_cons, List.append_assoc] using h2

private theorem checkChunksCalls_checkFnsCallsOk {T : Target} {lt : LegalTarget} :
    ∀ (cs : List (Chunk T lt [] 0)) (seenFns : List Fn) (extSigs : List SigEntry),
      (∀ s, s ∈ extSigs → s ∈ seenFns.map Fn.sig) →
      (∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc) →
      checkChunksCalls [] extSigs cs = true →
      Module.checkFnsCallsOk [] [] (seenFns.map Fn.sig) (sccChunksFns cs) = true
  | [], _, _, _, _, _ => rfl
  | c :: cs, seenFns, extSigs, hsub, hacyc, hchk => by
    obtain ⟨cc, rfl⟩ := hacyc c List.mem_cons_self
    dsimp only [checkChunksCalls, Chunk.callsOk, sccChunksFns, Chunk.fns] at hchk ⊢
    simp only [Bool.and_eq_true, Module.checkAcyclic] at hchk
    have hfst : Module.checkFnsCallsOk [] [] (seenFns.map Fn.sig) cc.fs = true := by
      refine checkFnsCallsOk_mono_left cc.fs (fun s hs => ?_) (by simpa using hchk.1.2)
      rcases List.mem_append.mp hs with h0 | h1
      · exact absurd h0 (List.not_mem_nil)
      · rw [externsOfSigs_map_sig] at h1; exact hsub s h1
    have hrest := checkChunksCalls_checkFnsCallsOk cs (seenFns ++ cc.fs)
      (cc.fs.map Fn.sig ++ extSigs) (fun s hs => by
        simp only [List.map_append, List.mem_append] at hs ⊢
        rcases hs with h1 | h2
        · exact .inr h1
        · exact .inl (hsub s h2))
      (fun d hd => hacyc d (List.mem_cons_of_mem _ hd)) hchk.2
    rw [List.map_append] at hrest
    exact checkFnsCallsOk_append cc.fs (sccChunksFns cs) (seenFns.map Fn.sig) hfst hrest

/-- Every acyclic `LinkedCertScc` guest certificate proves `(topoModClean topoMod).checkAcyclic =
true` cleanly with ZERO extra hypotheses. -/
theorem topoModClean_checkAcyclic_of_certScc {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {topoMod : Module} {maxBG : Nat}
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc) :
    (topoModClean topoMod).checkAcyclic = true := by
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : (topoMod.fns.map Fn.name).Nodup := by
    have := (List.nodup_append.mp hp.2.2.2.2.1).1
    simpa [guestCert.fns_eq] using this
  have hnames : (topoModClean topoMod).checkNamesNodup = true :=
    listNodup_iff.mpr (by simpa [Module.names, topoModClean] using hnd)
  have hcalls : Module.checkFnsCallsOk [] [] [] topoMod.fns = true := by
    rw [guestCert.fns_eq]
    exact checkChunksCalls_checkFnsCallsOk guestCert.chunks [] []
      (fun _ h => nomatch h) hacyc guestCert.callsCheck
  rw [Module.checkAcyclic, hnames]
  simpa [topoModClean] using hcalls

/-- Restrict `guestTbl` to keys occurring in `topoMod.fns.map Fn.name`. -/
@[expose] def filterGuestTbl (guestTbl : SigTable) (topoMod : Module) : SigTable :=
  topoMod.fns.filterMap fun fn =>
    (guestTbl.lookup fn.name).map fun sg => (fn.name, sg)

private theorem filterGuestTbl_cons_none {guestTbl : SigTable} {fn : Fn} {tl : List Fn}
    (h : guestTbl.lookup fn.name = none) :
    ((fn :: tl).filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) =
    (tl.filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) := by
  simp [List.filterMap, h]

private theorem filterGuestTbl_cons_some {guestTbl : SigTable} {fn : Fn} {tl : List Fn}
    {sg : RelocSig} (h : guestTbl.lookup fn.name = some sg) :
    ((fn :: tl).filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) =
    (fn.name, sg) :: (tl.filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) := by
  simp [List.filterMap, h]

private theorem listLookup_eq_sigTableLookup (tbl : SigTable) (f : Sym) :
    List.lookup f tbl = SigTable.lookup tbl f := by
  cases tbl with
  | nil => rfl
  | cons hd tl =>
    dsimp only [List.lookup, SigTable.lookup]
    by_cases h : hd.1 = f
    · simp [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem sigTableLookup_cons (k : Sym) (v : RelocSig) (rest : SigTable) (g : Sym) :
    SigTable.lookup ((k, v) :: rest) g =
    if k == g then some v else SigTable.lookup rest g := by
  change (if k == g then some v else List.lookup g rest) = _
  rw [listLookup_eq_sigTableLookup rest g]

private theorem mem_fst_filterMap {guestTbl : SigTable} {fns : List Fn} {g : Sym} {sg : RelocSig}
    (hl : SigTable.lookup
        (fns.filterMap fun fn => (guestTbl.lookup fn.name).map (fn.name, ·)) g =
      some sg) :
    g ∈ fns.map Fn.name := by
  induction fns with
  | nil => simp [SigTable.lookup] at hl
  | cons fn tl ih =>
    cases hlk : guestTbl.lookup fn.name with
    | none =>
      rw [filterGuestTbl_cons_none hlk] at hl
      exact List.mem_cons_of_mem _ (ih hl)
    | some s =>
      rw [filterGuestTbl_cons_some hlk, sigTableLookup_cons] at hl
      by_cases hnm : fn.name = g
      · exact hnm ▸ List.mem_cons_self
      · have hbf : (fn.name == g) = false := beq_false_of_ne hnm
        rw [hbf] at hl
        exact List.mem_cons_of_mem _ (ih hl)

theorem filterGuestTbl_dom (guestTbl : SigTable) (topoMod : Module) :
    ∀ g, ((filterGuestTbl guestTbl topoMod).lookup g).isSome = true →
      g ∈ topoMod.fns.map Fn.name := by
  intro g hg
  rcases Option.isSome_iff_exists.mp hg with ⟨sg, hsg⟩
  dsimp only [filterGuestTbl] at hsg
  exact mem_fst_filterMap hsg

private theorem filterGuestTbl_lookup_of_mem {guestTbl : SigTable} {fns : List Fn}
    (hnd : (fns.map Fn.name).Nodup) {g : Sym} (hg : g ∈ fns.map Fn.name) :
    SigTable.lookup
        (fns.filterMap fun fn => (guestTbl.lookup fn.name).map (fn.name, ·)) g =
      guestTbl.lookup g := by
  induction fns with
  | nil => nomatch hg
  | cons fn tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hg with hhead | htail
    · have heq : g = fn.name := hhead
      subst heq
      cases hlk : guestTbl.lookup fn.name with
      | none =>
        rw [filterGuestTbl_cons_none hlk]
        cases hrest : SigTable.lookup (tl.filterMap fun f =>
            (guestTbl.lookup f.name).map (f.name, ·)) fn.name with
        | none => rfl
        | some s => exact absurd (mem_fst_filterMap hrest) hnd.1
      | some sg =>
        rw [filterGuestTbl_cons_some hlk, sigTableLookup_cons]
        simp
    · cases hlk : guestTbl.lookup fn.name with
      | none => rw [filterGuestTbl_cons_none hlk]; exact ih hnd.2 htail
      | some sg =>
        rw [filterGuestTbl_cons_some hlk, sigTableLookup_cons]
        have hne : fn.name ≠ g := fun h => hnd.1 (h ▸ htail)
        have hbf : (fn.name == g) = false := beq_false_of_ne hne
        rw [hbf]
        exact ih hnd.2 htail

private theorem contains_of_mem_sigEntry {allowed : List SigEntry} {f : Sym} {as bs : List Ty}
    (h : (f, as, bs) ∈ allowed) : (allowed.map Prod.fst).contains f = true :=
  List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(f, as, bs), h, rfl⟩)

mutual
private theorem toTFlat_callsOnlyIn {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {G : Ctx (fun _ => Nat) (fun _ => Unit)}
    {D : Ctx (fun _ => Nat) (fun _ => Unit)}
    {e₁ : Expr (fun _ => Nat) (fun _ => Nat) rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hc : e₂.callsOk allowed exits) (nv nl : Nat) :
    tflatCallsPred (fun f => (allowed.map Prod.fst).contains f) (toTFlat e₁ nv nl) = true := by
  cases hwf with
  | let_ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc _ nl
  | roAddr _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk nv ()) hc _ nl
  | fnAddr _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk nv ()) hc _ nl
  | load _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk nv ()) hc _ nl
  | store _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn hk hc nv nl
  | call f _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨contains_of_mem_sigEntry hc.1,
      toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc.2 _ nl⟩
  | callTable _ _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun f hf => contains_of_mem_sigEntry (hc.1 f hf),
      toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc.2 _ nl⟩
  | callInd _ _ hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    exact toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc _ nl
  | stackalloc _ _ hb hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_callsOnlyIn (hb nv () 0 ()) hc.1 _ _,
      toTFlat_callsOnlyIn (hk (Tup.levels _ nv) (Tup.units _)) hc.2 _ nl⟩
  | jnz _ ht he =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_callsOnlyIn ht hc.1 nv nl, toTFlat_callsOnlyIn he hc.2 nv nl⟩
  | jump _ _ | ret _ | exit _ _ | hlt => rfl
  | group hb hk =>
    dsimp only [toTFlat, Expr.callsOk, tflatCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTBlocks_callsOnlyIn (hb (Tup.levels _ nl) (Tup.units _)) hc.1 nv _,
      toTFlat_callsOnlyIn (hk (Tup.levels _ nl) (Tup.units _)) hc.2 nv _⟩

private theorem toTBlocks_callsOnlyIn {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {G : Ctx (fun _ => Nat) (fun _ => Unit)}
    {D : Ctx (fun _ => Nat) (fun _ => Unit)}
    {sig : List (List Ty)}
    {bs₁ : Blocks (fun _ => Nat) (fun _ => Nat) rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwf : WfB G D bs₁ bs₂) (hc : bs₂.callsOk allowed exits) (nv nl : Nat) :
    tblocksCallsPred (fun f => (allowed.map Prod.fst).contains f) (toTBlocks bs₁ nv nl) =
      true := by
  cases hwf with
  | nil => rfl
  | cons hb hbs =>
    dsimp only [toTBlocks, Blocks.callsOk, tblocksCallsPred] at hc ⊢
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_callsOnlyIn (hb (Tup.levels _ nv) (Tup.units _)) hc.1 _ nl,
      toTBlocks_callsOnlyIn hbs hc.2 nv nl⟩
end

theorem fnsRelocChecked_filterGuestTbl {topoMod : Module} {guestTbl : SigTable}
    {guestHints : Sym → BlockHints}
    (hacyc : (topoModClean topoMod).checkAcyclic = true)
    (hwf : ∀ f ∈ topoMod.fns, f.Wf)
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true) :
    fnsRelocChecked vibesatRelocCfg (filterGuestTbl guestTbl topoMod) guestHints topoMod.fns =
      true := by
  have hnd : (topoMod.fns.map Fn.name).Nodup := by
    have := Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
    simpa [Module.namesNodup, Module.names, topoModClean] using this
  have hchkCalls := (Bool.and_eq_true_iff.mp hacyc).2
  rw [fnsRelocChecked, List.all_eq_true]
  intro fn hfn
  have hall := List.all_eq_true.mp hGuestChk fn hfn
  dsimp only [Fn.relocCheckTbl, Fn.relocCheck, filterGuestTbl] at hall ⊢
  have hfn_mem : fn.name ∈ topoMod.fns.map Fn.name := List.mem_map_of_mem hfn
  rw [filterGuestTbl_lookup_of_mem hnd hfn_mem]
  cases hlk : guestTbl.lookup fn.name with
  | none => rw [hlk] at hall; cases hall
  | some sig =>
    rw [hlk] at hall
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
    have hcalls := Module.checkFnsCallsOk_ok [] [] [] topoMod.fns pre fn post
      (by simpa [topoModClean] using hchkCalls) hsplit
    simp only [List.nil_append, List.append_nil] at hcalls
    have hwf_fn := hwf fn hfn (fun _ => Nat) (fun _ => Unit) (fun _ => Nat) (fun _ => Unit)
      (Tup.levels fn.as 0) (Tup.units fn.as)
    have honly := toTFlat_callsOnlyIn hwf_fn hcalls fn.as.length 0
    have hmap_sub : (pre.map Fn.sig).map Prod.fst = pre.map Fn.name := by
      simp [List.map_map, Function.comp_def, Fn.sig]
    rw [hmap_sub] at honly
    exact func_relocCheck_sigs_mono_pred
      (fun g s hg hgs => by
        have hg_pre : g ∈ pre.map Fn.name := List.contains_iff_mem.mp hg
        have hg_all : g ∈ topoMod.fns.map Fn.name := by
          rw [hsplit, List.map_append]; exact List.mem_append_left _ hg_pre
        rw [filterGuestTbl_lookup_of_mem hnd hg_all]; exact hgs)
      honly hall

/-! ## 3. `vibesatHostModule_ok_orRun` & Guest `runEnv` Linking -/

private theorem vibesatHostFns_opsDet : Full.vibesatHostFns.all Fn.opsDet = true := by
  rw [vibesatHostFns_split, List.all_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro fn hfn
    exact List.all_eq_true.mp kissatModule_opsDet fn (kissat40Fns_sub_kissat hfn)
  · have htail :
        (((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns).all Fn.exprOpsDet) =
          true := by
      t_kernel_rfl
    rw [List.all_eq_true]
    intro fn hfn
    exact Fn.opsDet_of_exprOpsDet
      (vibesatHostModule_wf fn (by
        dsimp only [Full.vibesatHostModule]; rw [vibesatHostFns_split]
        exact List.mem_append_right _ hfn))
      (List.all_eq_true.mp htail fn hfn)

private theorem vibesatHostModule_ok_orRun {wm : WModule} {topoMod : Module}
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true) :
    ModuleOk (vibesatHostEnv.orRun (vibesatLinkedMod topoMod)) Full.vibesatHostModule := by
  let M_full := vibesatLinkedMod topoMod
  have hops_full : M_full.opsDet = true := by
    dsimp only [M_full, vibesatLinkedMod]
    rw [Module.opsDet, List.all_append, Bool.and_eq_true]
    exact ⟨hops_g, vibesatHostFns_opsDet⟩
  have hnd_full : M_full.namesNodup := vibesatLinkedMod_namesNodup hnd
  have hwf_full : ∀ fn ∈ M_full.fns, fn.Wf :=
    vibesatLinkedMod_wf fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)
  refine ⟨vibesatHostModule_ok.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf_fn, hcalls_fn, hwp_fn⟩ := vibesatHostModule_ok.fnsOk pre fn post hsplit
  refine ⟨hwf_fn, hcalls_fn, fun xs m Q X h => ?_⟩
  rcases h with hHost | hRun
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hm => Or.inl hm) (hwp_fn xs m Q X hHost)
  · have hmem_host : fn ∈ Full.vibesatHostModule.fns := hsplit ▸ by simp
    have hmem_full : fn ∈ M_full.fns := List.mem_append_right _ hmem_host
    have hwp_run := runEnv_wp_of_mem hnd_full hops_full
      (fun _ _ _ _ _ _ _ hr => hr) hmem_full (hwf_full fn hmem_full) xs m Q X hRun
    exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hr => Or.inr hr) hwp_run

private theorem lookupFn_append_left_of_mem {M₁ : Module} {fs₂ : List Fn}
    (hnd : ((M₁.fns ++ fs₂).map Fn.name).Nodup) (hnd₁ : M₁.namesNodup)
    {g : Sym} (hg : g ∈ M₁.fns.map Fn.name)
    {as bs : List Ty} {body : Func as bs} :
    lookupFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } g as bs = some body →
    lookupFn M₁ g as bs = some body := by
  intro hl
  obtain ⟨gn, hgn, rfl, rfl, rfl, rfl⟩ := lookupFn_some hl
  rcases List.mem_append.mp hgn with h1 | h2
  · exact lookupFn_of_mem hnd₁ h1
  · rw [List.map_append, List.nodup_append] at hnd
    exact absurd rfl (hnd.2.2 gn.name hg gn.name (List.mem_map_of_mem h2))

private theorem mem_of_listGet?_tgt {α : Type} :
    ∀ {xs : List α} {j : Nat} {e : α}, listGet? xs j = some e → e ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: xs, n + 1, _, h => List.mem_cons_of_mem _ (mem_of_listGet?_tgt h)

private theorem lookupLabel_callsOnlyIn {allowed : List Sym} {rs : List Ty} :
    {ls : List (GroupFrame rs)} →
    (∀ fr ∈ ls, ∀ e ∈ fr.entries, tflatCallsPred (fun f => allowed.contains f) e.2 = true) →
    ∀ {j : Nat} {ts : List Ty} {b : TFlat rs} {vs' : List ((t : Ty) × Val t)}
      {ls' : List (GroupFrame rs)},
    lookupLabel ls j = some ⟨ts, b, vs', ls'⟩ →
    tflatCallsPred (fun f => allowed.contains f) b = true ∧
      (∀ fr ∈ ls', ∀ e ∈ fr.entries, tflatCallsPred (fun f => allowed.contains f) e.2 = true)
  | [], _, _, _, _, _, _, hl => by cases hl
  | fr :: _, hls, j, ts, b, vs', ls', hl => by
    dsimp only [lookupLabel] at hl
    split at hl
    · cases hget : listGet? fr.entries j with
      | none => rw [hget] at hl; cases hl
      | some e =>
        rw [hget] at hl; cases hl
        exact ⟨hls fr List.mem_cons_self e (mem_of_listGet?_tgt hget), hls⟩
    · exact lookupLabel_callsOnlyIn (fun f hf => hls f (List.mem_cons_of_mem _ hf)) hl

private theorem tblocks_pushTBlocks_callsOnlyIn {allowed : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → {bodies : TBlocks rs sig} →
    {acc : List ((_ : List Ty) × TFlat rs)} →
    tblocksCallsPred (fun f => allowed.contains f) bodies = true →
    (∀ e ∈ acc, tflatCallsPred (fun f => allowed.contains f) e.2 = true) →
    ∀ e ∈ pushTBlocks bodies acc, tflatCallsPred (fun f => allowed.contains f) e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons _ _, _, hb, hacc, e, he => by
    simp only [tblocksCallsPred, Bool.and_eq_true] at hb
    refine tblocks_pushTBlocks_callsOnlyIn hb.2 (fun e' he' => ?_) e he
    rcases List.mem_cons.mp he' with rfl | hrest
    · exact hb.1
    · exact hacc e' hrest

private theorem interpFlat_append_left_rev {M₁ : Module} {fs₂ : List Fn}
    (hnd : ((M₁.fns ++ fs₂).map Fn.name).Nodup) (hnd₁ : M₁.namesNodup)
    (hcalls_mod : ∀ gn ∈ M₁.fns,
      tflatCallsPred (fun f => (M₁.fns.map Fn.name).contains f) (reifyFunc gn.body) = true) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (r : Tup Val rs),
      (∀ fr ∈ ls, ∀ e ∈ fr.entries,
        tflatCallsPred (fun f => (M₁.fns.map Fn.name).contains f) e.2 = true) →
      tflatCallsPred (fun f => (M₁.fns.map Fn.name).contains f) tf = true →
      interpFlat { fns := M₁.fns ++ fs₂, externs := [], exits := [] } fuel ls vs tf m = .ok r m' →
      interpFlat M₁ fuel ls vs tf m = .ok r m'
  | 0, _, _, _, _, _, _, _, _, _, h => by dsimp only [interpFlat] at h; cases h
  | fuel + 1, rs, ls, vs, tf, m, m', r, hls, htf, h => by
    cases tf with
    | let_ op k =>
      dsimp only [tflatCallsPred] at htf; dsimp only [interpFlat] at h ⊢
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some v =>
        rw [hop] at h
        exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m m' r hls htf h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ =>
      dsimp only [interpFlat] at h; cases h
    | callTable tbl bs idx args k =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; cases h
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; cases h
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h ⊢
          cases hget : tbl.targets[vidx.toNat]? with
          | none => rw [hget] at h; cases h
          | some f =>
            rw [hget] at h; dsimp only at h ⊢
            have hf_keep := List.all_eq_true.mp htf.1 f (List.mem_of_getElem? hget)
            cases hl : lookupFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } f _ bs with
            | none => rw [hl] at h; cases h
            | some calleeBody =>
              rw [hl] at h; dsimp only at h ⊢
              have hl1 := lookupFn_append_left_of_mem hnd hnd₁ (List.contains_iff_mem.mp hf_keep) hl
              rw [hl1]; dsimp only
              obtain ⟨gn, hgn, hgn_nm, hgn_as, hgn_rs, hgn_body⟩ := lookupFn_some hl1
              have hcal_ok : tflatCallsPred (fun g => (M₁.fns.map Fn.name).contains g)
                  (reifyFunc calleeBody) = true := by
                cases gn; dsimp only at hgn_nm hgn_as hgn_rs hgn_body
                subst hgn_as hgn_rs hgn_body
                simpa using hcalls_mod _ hgn
              cases hc : interpFlat { fns := M₁.fns ++ fs₂, externs := [], exits := [] }
                  fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | outOfFuel => rw [hc] at h; cases h
              | ub => rw [hc] at h; cases h
              | exit _ _ _ => rw [hc] at h; cases h
              | ok rets m1 =>
                rw [hc] at h
                rw [interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel [] (pushTup vargs [])
                  (reifyFunc calleeBody) m m1 rets (fun _ hm => nomatch hm) hcal_ok hc]
                exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m1 m' r
                  hls htf.2 h
    | load t a k =>
      dsimp only [tflatCallsPred] at htf; dsimp only [interpFlat] at h ⊢
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h ⊢
        cases hval : loadVal m t av with
        | none => rw [hval] at h; cases h
        | some v =>
          rw [hval] at h
          exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m m' r hls htf h
    | store v a k =>
      dsimp only [tflatCallsPred] at htf; dsimp only [interpFlat] at h ⊢
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h ⊢
          cases hst : m.loadInt av _ with
          | none => rw [hst] at h; cases h
          | some _ =>
            rw [hst] at h
            exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k _ m' r hls htf h
    | call f bs args k =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } f _ bs with
        | none => rw [hl] at h; cases h
        | some calleeBody =>
          rw [hl] at h; dsimp only at h ⊢
          have hl1 := lookupFn_append_left_of_mem hnd hnd₁ (List.contains_iff_mem.mp htf.1) hl
          rw [hl1]; dsimp only
          obtain ⟨gn, hgn, hgn_nm, hgn_as, hgn_rs, hgn_body⟩ := lookupFn_some hl1
          have hcal_ok : tflatCallsPred (fun g => (M₁.fns.map Fn.name).contains g)
              (reifyFunc calleeBody) = true := by
            cases gn; dsimp only at hgn_nm hgn_as hgn_rs hgn_body
            subst hgn_as hgn_rs hgn_body
            simpa using hcalls_mod _ hgn
          cases hc : interpFlat { fns := M₁.fns ++ fs₂, externs := [], exits := [] }
              fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel => rw [hc] at h; cases h
          | ub => rw [hc] at h; cases h
          | exit _ _ _ => rw [hc] at h; cases h
          | ok rets m1 =>
            rw [hc] at h
            rw [interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel [] (pushTup vargs [])
              (reifyFunc calleeBody) m m1 rets (fun _ hm => nomatch hm) hcal_ok hc]
            exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls _ k m1 m' r
              hls htf.2 h
    | jnz c t e =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b with
        | true =>
          exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls vs t m m' r hls htf.1 h
        | false =>
          exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls vs e m m' r hls htf.2 h
    | jump j args =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h ⊢
          cases hd : listTyDecEq ts' _ with
          | isFalse => rw [hd] at h; cases h
          | isTrue heq =>
            subst heq; rw [hd] at h
            obtain ⟨hb, hls'⟩ := lookupLabel_callsOnlyIn hls hl
            exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel ls_tgt
              (pushTup vargs vs_tgt) b m m' r hls' hb h
    | ret vs' => exact h
    | exit _ args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | hlt => dsimp only [interpFlat] at h; cases h
    | group bodies k =>
      simp only [tflatCallsPred, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h ⊢
      exact interpFlat_append_left_rev hnd hnd₁ hcalls_mod fuel
        (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' r
        (fun fr hfr e he => by
          rcases List.mem_cons.mp hfr with hfl | hrest
          · subst hfl
            exact tblocks_pushTBlocks_callsOnlyIn (acc := []) htf.1 (fun _ hm => nomatch hm) e he
          · exact hls fr hrest e he)
        htf.2 h

private theorem topoMod_fns_callsOnlyIn {topoMod : Module}
    (hacyc : (topoModClean topoMod).checkAcyclic = true)
    (hwf : ∀ fn ∈ topoMod.fns, fn.Wf) :
    ∀ gn ∈ (topoModClean topoMod).fns,
      tflatCallsPred (fun f => ((topoModClean topoMod).fns.map Fn.name).contains f)
        (reifyFunc gn.body) = true := by
  intro gn hgn
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hgn
  have hcalls := Module.checkFnsCallsOk_ok [] [] [] topoMod.fns pre gn post
    (by simpa [topoModClean] using (Bool.and_eq_true_iff.mp hacyc).2) hsplit
  simp only [List.nil_append, List.append_nil] at hcalls
  have hcalls_all : gn.callsOk ((topoModClean topoMod).fns.map Fn.sig) [] := by
    refine Fn.callsOk_mono (fun s hs => ?_) hcalls
    rw [show (topoModClean topoMod).fns = pre ++ gn :: post from hsplit, List.map_append]
    exact List.mem_append_left _ hs
  have hmap : ((topoModClean topoMod).fns.map Fn.sig).map Prod.fst =
      (topoModClean topoMod).fns.map Fn.name := by
    simp [List.map_map, Function.comp_def, Fn.sig]
  rw [← hmap]
  dsimp only [Fn.callsOk] at hcalls_all
  dsimp only [reifyFunc]
  have hwf_gn := hwf gn (by dsimp only [topoModClean] at hgn; exact hgn)
    (fun _ => Nat) (fun _ => Unit) (fun _ => Nat) (fun _ => Unit)
    (Tup.levels gn.as 0) (Tup.units gn.as)
  exact toTFlat_callsOnlyIn hwf_gn hcalls_all gn.as.length 0

private theorem vibesat_guest_wasmExtern_fnSpec_orRun {T : Target} [PostPairOk T]
    {lt : LegalTarget} {maxBG guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {hcl : Rega.LabelClean T.toIsa} {L : TargetLayout T}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hops_g : topoMod.opsDet = true)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g) (hu : T.LabelsUnique h) :
    T.FnSpec h "vibesat_wasm_xorgauss"
      (fun xs m Q X =>
        vibesatWasmExternSpec xs m Q X ∨
        runEnv (vibesatLinkedMod topoMod) "vibesat_wasm_xorgauss"
          [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
      guestBound 0 := by
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns := fun f hf => hqm ▸ hsub f hf
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd_g : (topoMod.fns.map Fn.name).Nodup := by
    have := (List.nodup_append.mp hp.2.2.2.2.1).1
    simpa [guestCert.fns_eq] using this
  have hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup := by
    rw [List.map_append, List.nodup_append]
    have hnd_h := vibesatHostModule_namesNodup
    have hnd_hf : (Full.vibesatHostFns.map Fn.name).Nodup :=
      (List.nodup_append.mp hnd_h).1
    refine ⟨hnd_g, hnd_hf, fun nm hmg nm' hmh heq => ?_⟩
    subst heq
    have hmh' : nm ∈ vibesatHostInlMod.fns.map Fn.name := by
      rw [vibesatHostInlMod_names_eq]; exact hmh
    exact hdisj nm hmg hmh'
  have hAcycClean := topoModClean_checkAcyclic_of_certScc guestCert hacyc
  have hnd_clean : (topoModClean topoMod).namesNodup :=
    Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hAcycClean).1
  have hwf_clean : ∀ f ∈ (topoModClean topoMod).fns, f.Wf :=
    fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hmemAll : lowerFn wm wf ∈ sccChunksFns guestCert.chunks := guestCert.fns_eq ▸ hfEntry
  have hfind : ∀ {cs : List (Chunk T lt [] 0)} {f : Fn},
      f ∈ sccChunksFns cs → ∃ c ∈ cs, f ∈ c.fns := by
    intro cs f hf
    induction cs with
    | nil => nomatch hf
    | cons c cs ih =>
      dsimp only [sccChunksFns] at hf
      rcases List.mem_append.mp hf with hhd | htl
      · exact ⟨c, List.mem_cons_self, hhd⟩
      · obtain ⟨c', hc', hf'⟩ := ih htl
        exact ⟨c', List.mem_cons_of_mem _ hc', hf'⟩
  obtain ⟨cEntry, hcEntry, hfInC⟩ := hfind hmemAll
  have hwfSig : (lowerFn wm wf).name = "vibesat_wasm_xorgauss" ∧
      (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    simp [lowerFn, hnm, hty, wasmAbiResults, wasmRetSig]
  have hbdEq : guestCert.bound "vibesat_wasm_xorgauss" =
      cEntry.bound "vibesat_wasm_xorgauss" := by
    dsimp only [LinkedCertScc.bound]
    exact sccBound_eq_chunk guestCert.chunks (guestCert.fns_eq ▸ hnd_g) cEntry hcEntry
      (hwfSig.1 ▸ List.mem_map_of_mem hfInC)
  have hsuppAll : ∀ f ∈ sccChunksFns guestCert.chunks,
      f.earlyOpt.body.supportsSource lt = true := fun f hf => by
    have hmemChunk : ∀ {cs : List (Chunk T lt [] 0)},
        (∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc) →
        f ∈ sccChunksFns cs →
        ∃ cc : CompiledChunk T lt [] 0, Chunk.acyc cc ∈ cs ∧ f ∈ cc.fs := by
      intro cs hc hmem'
      induction cs with
      | nil => nomatch hmem'
      | cons c cs ih =>
        obtain ⟨cc, rfl⟩ := hc c List.mem_cons_self
        dsimp only [sccChunksFns, Chunk.fns] at hmem'
        rcases List.mem_append.mp hmem' with hhd | htl
        · exact ⟨cc, List.mem_cons_self, hhd⟩
        · obtain ⟨cc', hmem'', hf'⟩ :=
            ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) htl
          exact ⟨cc', List.mem_cons_of_mem _ hmem'', hf'⟩
    obtain ⟨cc, _, hfc⟩ := hmemChunk hacyc hf
    exact cc.compiled.supportsSource f hfc
  have hlink := linkChunks_fnSpec h [] [] botEnv guestCert.chunks k_g hc_g hu
    hp.1 guestCert.callsCheck (by simpa [guestCert.fns_eq] using hnd_g)
    (fun f hf => hwf_clean f (guestCert.fns_eq ▸ hf)) hsuppAll
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    cEntry hcEntry (lowerFn wm wf) hfInC
  have hleg := legalSig_vibesatWasmExt lt h32 h64
  have hlo : T.FnSpec h "vibesat_wasm_xorgauss"
      (fun args m Q X =>
        semChunks [] botEnv guestCert.chunks "vibesat_wasm_xorgauss"
          [i64, i64, i32, i32, i32] [i32, i64, i32] args m Q
          fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
      (cEntry.bound "vibesat_wasm_xorgauss") 0 := by
    have ha' : lt.legalSig (lowerFn wm wf).as = (lowerFn wm wf).as := by
      rw [hwfSig.2.1]; exact hleg.1
    have hb' : lt.legalSig (lowerFn wm wf).rs = (lowerFn wm wf).rs := by
      rw [hwfSig.2.2]; exact hleg.2
    have hlo0 := LinkRec.fnSpec_of_legalEnv_onlyFn ha' hb' hlink.2
    have hΓeq : HEq
        (fun (args : Tup Val (lowerFn wm wf).as) (m : Mem 64)
            (Q : Post (lowerFn wm wf).rs) (X : XPost) =>
          semChunks [] botEnv guestCert.chunks (lowerFn wm wf).name (lowerFn wm wf).as
            (lowerFn wm wf).rs args m Q
            fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
        (fun (args : Tup Val [i64, i64, i32, i32, i32]) (m : Mem 64)
            (Q : Post [i32, i64, i32]) (X : XPost) =>
          semChunks [] botEnv guestCert.chunks "vibesat_wasm_xorgauss"
            [i64, i64, i32, i32, i32] [i32, i64, i32] args m Q
            fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m') := by
      rcases hwfSig with ⟨h1, h2, h3⟩
      clear hlink hlo0
      generalize hwf1 : (lowerFn wm wf).name = nm' at *
      generalize hwf2 : (lowerFn wm wf).as = as' at *
      generalize hwf3 : (lowerFn wm wf).rs = rs' at *
      subst h1 h2 h3; exact HEq.rfl
    have hcast : T.FnSpec h "vibesat_wasm_xorgauss"
        (fun args m Q X =>
          semChunks [] botEnv guestCert.chunks "vibesat_wasm_xorgauss"
            [i64, i64, i32, i32, i32] [i32, i64, i32] args m Q
            fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
        (cEntry.bound "vibesat_wasm_xorgauss") 0 := by
      rcases hwfSig with ⟨h1, h2, h3⟩
      clear hlink
      generalize hwf1 : (lowerFn wm wf).name = nm' at *
      generalize hwf2 : (lowerFn wm wf).as = as' at *
      generalize hwf3 : (lowerFn wm wf).rs = rs' at *
      subst h1 h2 h3
      exact hlo0
    exact hcast
  have hlo_bnd := Target.FnSpec.mono_stack T hlo (hbdEq ▸ hble) hmax
  refine Target.FnSpec.of_spec T hlo_bnd ?_
  intro xs m Q X hdisj_spec
  rcases hdisj_spec with hExt | hRun
  · have hSemLe := vibesat_wasmSandboxEnv_le_semChunks hv haux guestCert.chunks [] botEnv hacyc
      guestCert.callsCheck (fun f hf => hsub' f (guestCert.fns_eq ▸ hf))
      (fun _ _ _ _ _ _ _ _ ⟨hm, _⟩ => nomatch hm)
    have hws := vibesat_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hExt
    have hsigMem : ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        (sccChunksFns guestCert.chunks).map Fn.sig ++ [] := by
      have hmemFn : lowerFn wm wf ∈ sccChunksFns guestCert.chunks := hmemAll
      have hsigEq : (lowerFn wm wf).sig =
          ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) := by
        simp only [Fn.sig, hwfSig.1, hwfSig.2.1, hwfSig.2.2]
      exact hsigEq ▸ List.mem_append_left _ (List.mem_map_of_mem hmemFn)
    exact hSemLe xs.2.1.toNat "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q _ ⟨hsigMem, hws⟩
  · rcases hRun with ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
    obtain ⟨gn, hgn, hgn_nm, hgn_as, hgn_rs, hgn_body⟩ := lookupFn_some hlook
    have hFull := vibesatFullModuleOk (topoMod := topoModClean topoMod)
      hv haux hsub' hAcycClean rfl rfl hwf hnm hmem hty hfEntry hnd
    have hRun0 : runEnv (vibesatLinkedMod (topoModClean topoMod)) "vibesat_wasm_xorgauss"
        [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q (fun _ _ _ _ => False) := by
      cases gn with | mk gn_nm gn_as gn_rs gn_body =>
      dsimp only at hgn_nm hgn_as hgn_rs hgn_body
      subst hgn_nm hgn_as hgn_rs
      exact runEnv_noExit (hFull.fns_noExit rfl) hgn hFull.nodup
        xs m Q X (fun _ _ _ _ => False) ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
    rcases hRun0 with ⟨fnBody', fuel', res', hlook', hrun', hne', hok'⟩
    obtain ⟨gn', hgn', hgn'_nm, hgn'_as, hgn'_rs, hgn'_body⟩ := lookupFn_some hlook'
    have hgn'_clean : gn' ∈ (topoModClean topoMod).fns := by
      rcases List.mem_append.mp hgn' with hg | hh
      · exact hg
      · exfalso
        have hmem_h : gn'.name ∈ vibesatHostInlMod.fns.map Fn.name := by
          rw [vibesatHostInlMod_names_eq]; exact List.mem_map_of_mem hh
        have hmem_g : gn'.name ∈ topoMod.fns.map Fn.name := by
          rw [hgn'_nm]
          exact hwfSig.1 ▸ List.mem_map_of_mem hfEntry
        exact hdisj gn'.name hmem_g hmem_h
    have hcalls_clean := topoMod_fns_callsOnlyIn hAcycClean hwf_clean
    have hlook_clean : lookupFn (topoModClean topoMod) "vibesat_wasm_xorgauss"
        [i64, i64, i32, i32, i32] [i32, i64, i32] = some fnBody' := by
      dsimp only [vibesatLinkedMod, topoModClean] at hlook'
      exact lookupFn_append_left_of_mem (M₁ := topoModClean topoMod) hnd hnd_clean
        (hgn'_nm ▸ List.mem_map_of_mem hgn'_clean) hlook'
    have hrun' : interpFn (topoModClean topoMod) fuel'
        { name := "vibesat_wasm_xorgauss", as := [i64, i64, i32, i32, i32],
          rs := [i32, i64, i32], body := fnBody' } xs m = res' := by
      cases res' with
      | outOfFuel => exact False.elim (hne' rfl)
      | ub => exact False.elim hok'
      | exit _ _ _ => exact False.elim hok'
      | ok r0 m0 =>
        have htf_fn : tflatCallsPred (fun f => ((topoModClean topoMod).fns.map Fn.name).contains f)
            (reifyFunc fnBody') = true := by
          have := hcalls_clean gn' hgn'_clean
          cases gn' with | mk gn'_nm' gn'_as' gn'_rs' gn'_body' =>
          dsimp only at hgn'_nm hgn'_as hgn'_rs hgn'_body this
          subst hgn'_as hgn'_rs hgn'_body
          exact this
        exact interpFlat_append_left_rev (M₁ := topoModClean topoMod) hnd hnd_clean hcalls_clean
          fuel' [] (pushTup xs []) (reifyFunc fnBody') m m0 r0 (fun _ hm => nomatch hm)
          htf_fn hrun'
    have hLeClean := runEnv_le_semChunks_acyc hnd_clean hwf_clean hops_g guestCert.chunks
      guestCert.fns_eq hacyc guestCert.callsCheck
    exact hLeClean "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q
      (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
      ⟨fnBody', fuel', res', hlook_clean, hrun', hne', by
        cases res' with
        | outOfFuel => exact False.elim (hne' rfl)
        | ub => exact False.elim hok'
        | exit _ _ _ => exact False.elim hok'
        | ok _ _ => exact hok'⟩

private theorem env_ofTable_elim_nodup_tgt :
    ∀ {tbl : List SpecEntry} {e : SpecEntry} {as bs xs m Q X},
      (tbl.map SpecEntry.name).Nodup → e ∈ tbl →
      Env.ofTable tbl e.name as bs xs m Q X →
      ∃ (ha : e.as = as) (hr : e.rs = bs),
        e.eff (ha ▸ xs) m (hr ▸ Q) X
  | [], _, _, _, _, _, _, _, _, he, _ => nomatch he
  | row :: rest, e, as, bs, xs, m, Q, X, hnd, he, htab => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [Env.ofTable, Env.ofTable._f] at htab
    rcases List.mem_cons.mp he with rfl | hrest
    · rcases htab with ⟨⟨_, rfl, rfl⟩, hcast⟩ | ⟨_, htail⟩
      · exact ⟨rfl, rfl, hcast⟩
      · exfalso
        have hmem_name : ∀ {t : List SpecEntry} {nm as' bs' xs' m' Q' X'},
            Env.ofTable t nm as' bs' xs' m' Q' X' → nm ∈ t.map SpecEntry.name := by
          intro t
          induction t with
          | nil => intro _ _ _ _ _ _ _ h; cases h
          | cons r rs ih =>
            intro nm as' bs' xs' m' Q' X' h
            dsimp only [Env.ofTable, Env.ofTable._f] at h
            rcases h with ⟨⟨rfl, _, _⟩, _⟩ | ⟨_, hr⟩
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hr)
        exact hnd.1 (hmem_name htail)
    · rcases htab with ⟨⟨hnm, _, _⟩, _⟩ | ⟨_, htail⟩
      · exact absurd (hnm ▸ List.mem_map_of_mem hrest) hnd.1
      · exact env_ofTable_elim_nodup_tgt hnd.2 hrest htail

private theorem vibesat_hostCert_solve_bytes_fnSpec_orRun {T : Target} [PostPairOk T]
    {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {guestBound maxBH : Nat} {wm : WModule} {topoMod : Module}
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    (hFull : ModuleOk (vibesatFullEnv (topoModClean topoMod))
      (vibesatLinkedMod (topoModClean topoMod)))
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h : T.mach.Host) (k_h : Nat) (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "vibesat_wasm_xorgauss"
      (fun xs m Q X =>
        vibesatWasmExternSpec xs m Q X ∨
        runEnv (vibesatLinkedMod topoMod) "vibesat_wasm_xorgauss"
          [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
      guestBound 0) :
    T.Defined h "vibesat_solve_bytes" ∧
      T.FnSpec h "vibesat_solve_bytes"
        ((vibesatHostEnv.orRun (vibesatLinkedMod topoMod))
          "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (hostCert.bound "vibesat_solve_bytes") 0 := by
  have hlegWasm := legalSig_vibesatWasmExt lt h32 h64
  have hlegSolve := legalSig_solve_bytes lt h64
  have hModOkOr := vibesatHostModule_ok_orRun hsub hnd hops_g
  have hInl := LinkedCert.fnSpec_inlinePlan
    (mod := Full.vibesatHostModule) (plan := fullPlan) hostCert h
    (vibesatHostEnv.orRun (vibesatLinkedMod topoMod)) k_h hc_h hu hModOkOr ?_ ?_
    (fun _ hm => nomatch hm) vibesat_solve_bytes_mem_entry
  · rcases hInl with ⟨hdef, hfn⟩
    have hSigMem : ("vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
        Full.vibesatHostModule.sigs :=
      List.mem_append_left _ (List.mem_map_of_mem vibesat_solve_bytes_mem_entry)
    refine ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit hlegSolve.1 hlegSolve.2 hSigMem
      (fun args m Q X X' hE => ?_) hfn⟩
    rcases hE with hHost | hRun
    · exact .inl (vibesatHostEnv_noExit _ vibesat_solve_bytes_mem_entry args m Q X X' hHost)
    · exact .inr (runEnv_noExit (hFull.fns_noExit rfl)
        (fnVibesatSolveBytes_mem (topoMod := topoModClean topoMod)) hFull.nodup args m Q X X' hRun)
  · intro p hp
    rcases List.mem_singleton.mp hp with rfl
    dsimp only [vibesatWasmExtSig, XorGaussWasm.vibesat_wasm_extern, Extern.sig]
    refine Target.FnSpec.of_spec T hguest ?_
    rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hmemS, hΓ⟩
    have hsig₀ : as₀ = [i64, i64, i32, i32, i32] ∧ bs₀ = [i32, i64, i32] := by
      simp only [Module.sigs, List.mem_append, List.mem_map] at hmemS
      rcases hmemS with ⟨fn, hfn, hfeq⟩ | ⟨ext, hext, heeq⟩
      · exfalso
        have hnm_fn : fn.name = "vibesat_wasm_xorgauss" := congrArg Prod.fst hfeq
        have hmem_inl : "vibesat_wasm_xorgauss" ∈ vibesatHostInlMod.fns.map Fn.name := by
          rw [vibesatHostInlMod_names_eq, ← hnm_fn]; exact List.mem_map_of_mem hfn
        exact vibesatWasmExt_not_mem_hostInlMod hmem_inl
      · have h_ext : ext = XorGaussWasm.vibesat_wasm_extern := by
          change ext ∈ [XorGaussWasm.vibesat_wasm_extern] at hext
          exact List.mem_singleton.mp hext
        subst h_ext
        dsimp only [Extern.sig, XorGaussWasm.vibesat_wasm_extern] at heeq
        have heq' := Prod.mk.inj heeq
        have heq'' := Prod.mk.inj heq'.2
        exact ⟨heq''.1.symm, heq''.2.symm⟩
    rcases hsig₀ with ⟨rfl, rfl⟩
    have hargEq : args = xs₀ := eq_of_heq
      (HEq.trans (HEq.symm (heq_of_eq hxs₀))
        (HEq.trans
          (cast_heq (congrArg (Tup Val) has₀) (encodeTup lt [i64, i64, i32, i32, i32] xs₀))
          (encodeTup_heq_of_legalSig_eq lt hlegWasm.1 xs₀)))
    subst hargEq
    rcases hΓ with hHost | hRun
    · have hrow : vibesatWasmExternRow ∈ vibesatHostTable := by simp [vibesatHostTable]
      obtain ⟨_, _, hExt⟩ := env_ofTable_elim_nodup_tgt vibesatHostTable_nodup hrow hHost
      rcases hExt with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
      refine .inl ⟨memBase, memLen, memCap, R, hinv, fun ys m' hp => ?_⟩
      have hretEq : cast (congrArg (Tup Val) hbs₀) (encodeTup lt [i32, i64, i32] ys) = ys :=
        eq_of_heq (HEq.trans (cast_heq (congrArg (Tup Val) hbs₀)
            (encodeTup lt [i32, i64, i32] ys))
          (encodeTup_heq_of_legalSig_eq lt hlegWasm.2 ys))
      exact hretEq ▸ hQ₀ (encodeTup lt [i32, i64, i32] ys) m' ⟨ys, rfl, hpost ys m' hp⟩
    · refine .inr ?_
      rcases hRun with ⟨fnBody, fuel, res, hl, hr, hne, hok⟩
      obtain ⟨gn, hgn_m, hnm_gn, has_gn, hrs_gn, _⟩ := lookupFn_some hl
      have hRun0 : runEnv (vibesatLinkedMod (topoModClean topoMod)) "vibesat_wasm_xorgauss"
          [i64, i64, i32, i32, i32] [i32, i64, i32] args m P₀ (fun _ _ _ _ => False) := by
        cases gn with | mk gn_nm gn_as gn_rs gn_body =>
        dsimp only at hnm_gn has_gn hrs_gn
        subst hnm_gn has_gn hrs_gn
        exact runEnv_noExit (hFull.fns_noExit rfl) hgn_m hFull.nodup args m P₀ E₀
          (fun _ _ _ _ => False) ⟨fnBody, fuel, res, hl, hr, hne, hok⟩
      rcases hRun0 with ⟨fnBody', fuel', res', hl', hr', hne', hok'⟩
      refine ⟨fnBody', fuel', res', hl', hr', hne', ?_⟩
      cases res' with
      | outOfFuel => exact False.elim (hne' rfl)
      | ub => exact False.elim hok'
      | exit _ _ _ => exact False.elim hok'
      | ok ys m' =>
        have hretEq : cast (congrArg (Tup Val) hbs₀) (encodeTup lt [i32, i64, i32] ys) = ys :=
          eq_of_heq (HEq.trans (cast_heq (congrArg (Tup Val) hbs₀)
              (encodeTup lt [i32, i64, i32] ys))
            (encodeTup_heq_of_legalSig_eq lt hlegWasm.2 ys))
        exact hretEq ▸ hQ₀ (encodeTup lt [i32, i64, i32] ys) m' ⟨ys, rfl, hok'⟩
  · constructor
    · intro p hp q hq _; rcases List.mem_singleton.mp hp with rfl
      rcases List.mem_singleton.mp hq with rfl; rfl
    · intro p hp hmem; rcases List.mem_singleton.mp hp with rfl
      have hnd_h := vibesatHostModule_namesNodup
      have hex : "vibesat_wasm_xorgauss" ∈ Full.vibesatHostModule.externs.map Extern.name :=
        List.mem_singleton.mpr rfl
      exact (List.nodup_append.mp hnd_h).2.2 _ hmem _ hex rfl

/-! ## 4. Pure Address-Free & QBE-IR Determinism (`vibesat_solve_bytes_ir_det`) -/

/-- Observable IR outcome of `vibesat_solve_bytes` at concrete placement `(inPtr, workPtr)`:
return code `r.1`, extracted SAT model (`extractSolverModel workPtr wOut` on `10#64`), and masked
scalar output bytes `maskVibesatScalars wOut`. -/
@[expose] noncomputable def vibesatSolveObs (topoMod : Module)
    (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64) :
    BitVec 64 × List UInt8 × List UInt8 :=
  let m := (cnfBytes.At inPtr).union (wInit.At workPtr)
  let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m
  let wOut := (Mem.loadBytes res.2 workPtr wInit.length).getD []
  (res.1.1,
    if res.1.1 == 10#64 then extractSolverModel workPtr wOut else [],
    maskVibesatScalars wOut)

private theorem exists_valid_placement_v {inLen wlen : Nat} (hfit : inLen + wlen < 2 ^ 56) :
    ∃ p : BitVec 64 × BitVec 64,
      DetBuffersOk p.1 p.2 inLen wlen ∧ DisjointBytes p.1 inLen p.2 wlen :=
  DetBuffersOk.exists_canon hfit

private theorem vibesatSolveObs_reloc {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    {cnfBytes wInit₁ wInit₂ : List UInt8} {fuel inPtr₁ workPtr₁ inPtr₂ workPtr₂ : BitVec 64}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hscal : kissatScalarBytesEq wInit₁ wInit₂) :
    vibesatSolveObs topoMod cnfBytes wInit₁ fuel inPtr₁ workPtr₁ =
      vibesatSolveObs topoMod cnfBytes wInit₂ fuel inPtr₂ workPtr₂ := by
  let res₁ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
    (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
    ((cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁))
  let res₂ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
    (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ())
    ((cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂))
  obtain ⟨hr_eq, wOut₁, wOut₂, hl₁, hl₂, hm₁, hm₂, hscal_out, hmod⟩ :=
    vibesat_solve_bytes_reloc (fuel := fuel) hv haux hsub hacyc hext hexits hwf hnm hmem hty
      hfEntry hnd hops_g hg_tbl_dom hg_disj_tbl hGuestChk hbuf₁ hdj₁ hbuf₂ hdj₂ hscal
  change res₁.1 = res₂.1 at hr_eq
  change (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 at hm₁
  change (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 at hm₂
  have hl1' : (Mem.loadBytes res₁.2 workPtr₁ wInit₁.length).getD [] = wOut₁ := by
    have hload := loadBytes_sep_At (by rw [hl₁]; have := hbuf₁.work_fit; omega)
      (by rw [sep_comm]; exact hm₁)
    rw [← hl₁, hload]; rfl
  have hl2' : (Mem.loadBytes res₂.2 workPtr₂ wInit₂.length).getD [] = wOut₂ := by
    have hload := loadBytes_sep_At (by rw [hl₂]; have := hbuf₂.work_fit; omega)
      (by rw [sep_comm]; exact hm₂)
    rw [← hl₂, hload]; rfl
  have hmask_eq : maskVibesatScalars wOut₁ = maskVibesatScalars wOut₂ :=
    vibesatScalarBytesEq_iff_mask.mp hscal_out
  dsimp only [vibesatSolveObs]
  change (res₁.1.1,
      if res₁.1.1 == 10#64 then
        extractSolverModel workPtr₁ ((Mem.loadBytes res₁.2 workPtr₁ wInit₁.length).getD [])
      else [],
      maskVibesatScalars ((Mem.loadBytes res₁.2 workPtr₁ wInit₁.length).getD [])) =
    (res₂.1.1,
      if res₂.1.1 == 10#64 then
        extractSolverModel workPtr₂ ((Mem.loadBytes res₂.2 workPtr₂ wInit₂.length).getD [])
      else [],
      maskVibesatScalars ((Mem.loadBytes res₂.2 workPtr₂ wInit₂.length).getD []))
  have hr11 : res₁.1.1 = res₂.1.1 := congrArg Prod.fst hr_eq
  rw [hl1', hl2', ← hr11, hmask_eq]
  by_cases h10 : res₁.1.1 = 10#64
  · have hbeq : (res₁.1.1 == 10#64) = true := beq_iff_eq.mpr h10
    simp only [hbeq, ↓reduceIte, hmod h10]
  · have hbeq : (res₁.1.1 == 10#64) = false := beq_false_of_ne h10
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

theorem vibesat_solve_bytes_ir_det {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ (inPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8) (m : Mem 64),
        DetBuffersOk inPtr workPtr cnfBytes.length workInit.length →
        (bytes inPtr cnfBytes ⋆ bytes workPtr workInit) m →
        let obs := F cnfBytes workInit fuel
        let res := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
            fuel, ()) m
        res.1 = (obs.1, ()) ∧
        ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (bytes inPtr cnfBytes ⋆ bytes workPtr workOut) res.2 ∧
          vibesatScalarBytesEq workOut obs.2.2 ∧
          (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1) := by
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns := fun f hf => hqm ▸ hsub f hf
  have hwf_clean : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hnd_g : (topoMod.fns.map Fn.name).Nodup := by
    have := Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
    simpa [Module.namesNodup, Module.names, hext] using this
  have hAcycClean : (topoModClean topoMod).checkAcyclic = true := by
    rw [Module.checkAcyclic, Bool.and_eq_true]
    refine ⟨listNodup_iff.mpr (by simpa [Module.names, topoModClean] using hnd_g), ?_⟩
    simpa [topoModClean, hext, hexits] using (Bool.and_eq_true_iff.mp hacyc).2
  have hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup := by
    rw [List.map_append, List.nodup_append]
    have hnd_hf : (Full.vibesatHostFns.map Fn.name).Nodup :=
      (List.nodup_append.mp vibesatHostModule_namesNodup).1
    refine ⟨hnd_g, hnd_hf, fun nm hmg nm' hmh heq => ?_⟩
    subst heq
    have hmh' : nm ∈ vibesatHostInlMod.fns.map Fn.name := by
      rw [vibesatHostInlMod_names_eq]; exact hmh
    exact hdisj nm hmg hmh'
  let guestTbl' := filterGuestTbl guestTbl topoMod
  have hGuestChk' : fnsRelocChecked vibesatRelocCfg guestTbl' guestHints topoMod.fns = true :=
    fnsRelocChecked_filterGuestTbl hAcycClean hwf_clean hGuestReloc
  have hops_g : topoMod.opsDet = true :=
    Module.opsDet_of_relocCheck hGuestChk'
  have hg_dom : ∀ g, (guestTbl'.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name :=
    filterGuestTbl_dom guestTbl topoMod
  have hwfSig_nm : (lowerFn wm wf).name = "vibesat_wasm_xorgauss" := by
    simp [lowerFn, hnm]
  have hg_disj : ∀ g, (guestTbl'.lookup g).isSome = true →
      g ∉ Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl'.lookup g = some wasmExtRelocSig) := by
    intro g hg
    refine ⟨fun hm => ?_, fun heq => ?_⟩
    · have hm' : g ∈ vibesatHostInlMod.fns.map Fn.name := by
        rw [vibesatHostInlMod_names_eq]; exact hm
      exact hdisj g (hg_dom g hg) hm'
    · subst heq
      have hmem_w : "vibesat_wasm_xorgauss" ∈ topoMod.fns.map Fn.name :=
        hwfSig_nm ▸ List.mem_map_of_mem hfEntry
      dsimp only [guestTbl', filterGuestTbl]
      rw [filterGuestTbl_lookup_of_mem hnd_g hmem_w]
      exact hGuestEntrySig
  let In := { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 }
  let Valid : In → BitVec 64 × BitVec 64 → Prop := fun x p =>
    DetBuffersOk p.1 p.2 x.1.1.length x.1.2.1.length ∧
    DisjointBytes p.1 x.1.1.length p.2 x.1.2.1.length
  let Obs : In → BitVec 64 × BitVec 64 → BitVec 64 × List UInt8 × List UInt8 :=
    fun x p => vibesatSolveObs topoMod x.1.1 x.1.2.1 x.1.2.2 p.1 p.2
  have hcan : ∀ x : In, ∃ p, Valid x p := fun x => exists_valid_placement_v x.2
  have hinv : ∀ x p₁ p₂, Valid x p₁ → Valid x p₂ → Obs x p₁ = Obs x p₂ := by
    intro x p₁ p₂ h1 h2
    exact vibesatSolveObs_reloc hv haux hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hnd
      hops_g hg_dom hg_disj hGuestChk'
      (DetBuffersOk.toFit h1.1) h1.2 (DetBuffersOk.toFit h2.1) h2.2
      (kissatScalarBytesEq_refl _)
  obtain ⟨F0, hF0⟩ := detFunc_of_reloc Valid Obs hcan hinv
  let F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8 :=
    fun cnfBytes workInit fuel =>
      if h : cnfBytes.length + workInit.length < 2 ^ 56 then
        F0 ⟨(cnfBytes, maskKissatScalars workInit, fuel),
          by rw [maskKissatScalars_length]; exact h⟩
      else (0#64, [], [])
  refine ⟨F, fun inPtr workPtr fuel cnfBytes workInit m hbuf hm => ?_⟩
  have hm_emp : (bytes inPtr cnfBytes ⋆ bytes workPtr workInit ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hdj := disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit hm_emp
  have hm_eq : m = (cnfBytes.At inPtr).union (workInit.At workPtr) := by
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    change cnfBytes.At inPtr = m1 at h1; change workInit.At workPtr = m2 at h2
    subst h1; subst h2; exact hu.symm
  subst hm_eq
  have hfit : cnfBytes.length + workInit.length < 2 ^ 56 := hbuf.total_lt
  let xMask : In := ⟨(cnfBytes, maskKissatScalars workInit, fuel),
    by rw [maskKissatScalars_length]; exact hfit⟩
  obtain ⟨p₀, hp₀⟩ := hcan xMask
  have hobs : vibesatSolveObs topoMod cnfBytes workInit fuel inPtr workPtr =
      F cnfBytes workInit fuel := by
    dsimp only [F]
    simp only [hfit, ↓reduceDIte]
    have hrel := vibesatSolveObs_reloc (fuel := fuel) hv haux hsub' hacyc hext hexits hwf hnm hmem
      hty hfEntry hnd hops_g hg_dom hg_disj hGuestChk'
      (DetBuffersOk.toFit hbuf) hdj (DetBuffersOk.toFit hp₀.1) hp₀.2
      (kissatScalarBytesEq_mask_self workInit)
    exact hrel.trans (hF0 xMask p₀ hp₀)
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length, fuel, ())
  let m₀ := (cnfBytes.At inPtr).union (workInit.At workPtr)
  have hFull := vibesatFullModuleOk hv haux hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hm_sep : Solver.solveBytesMem inPtr workPtr cnfBytes workInit.length m₀ := by
    exact sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj, rfl,
      ⟨workInit, rfl, rfl⟩⟩
  have hQ : vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args m₀ (fun _ m' => (bytes inPtr cnfBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) :=
    vibesat_solve_bytes_dual_intro hbuf.in_fit hbuf.work_fit (by rw [sep_emp]; exact hm_sep)
      (fun _ _ _ _ _ _ hm' => by rw [sep_emp] at hm'; exact hm')
  have hQ' : vibesatFullEnv topoMod "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args m₀ (fun _ m' => (bytes inPtr cnfBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) :=
    Or.inr hQ
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨hq, _, _⟩ := detOutcome_spec hFull rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hQ'
  have hrev : (region workPtr workInit.length ⋆ bytes inPtr cnfBytes)
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).2 := by
    rw [sep_comm]; exact hq
  obtain ⟨workOut, hwl, hm_wo⟩ := region_sep_elim hrev
  have hm_out : (bytes inPtr cnfBytes ⋆ bytes workPtr workOut)
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).2 := by
    rw [sep_comm]; exact hm_wo
  have hload : (Mem.loadBytes
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).2
      workPtr workInit.length).getD [] = workOut := by
    have hl := loadBytes_sep_At (by rw [hwl]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_out)
    rw [← hwl, hl]; rfl
  have hr1 : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).1.1 =
      (F cnfBytes workInit fuel).1 :=
    congrArg Prod.fst hobs
  refine ⟨Prod.ext hr1 rfl, workOut, hwl, hm_out, ?_, fun h10 => ?_⟩
  · have h22 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs
    dsimp only [vibesatSolveObs] at h22
    rw [hload] at h22
    have hsc := vibesatScalarBytesEq_mask_self workOut
    rwa [h22] at hsc
  · have h10_res : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).1.1 =
        10#64 :=
      hr1.trans h10
    have hbeq : ((detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).1.1 ==
        10#64) = true :=
      beq_iff_eq.mpr h10_res
    have h21 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs
    dsimp only [vibesatSolveObs] at h21
    rw [hload, hbeq] at h21
    simpa only [↓reduceIte] using h21

/-! ## 5. Arch-Parametric Arbitrary-`Host` Machine Determinism -/

/-- **Theorem B PR-3b Arch-Parametric Vibesat Machine Determinism**
(`vibesat_solve_bytes_det_of_cert`):
composes ANY acyclic `LinkedCertScc` Wasm guest certificate with `hostCert`
(`vibesatHostInlMod`) over ANY compliant `Host` embedding both code streams, yielding a single
buffer-address-independent `F` of `(cnfBytes, workInit, fuel)`. -/
theorem vibesat_solve_bytes_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ (h : T.mach.Host) (k_g k_h : Nat),
        guestCert.code.IsInfixAt (T.mach.prog h) k_g →
        hostCert.code.IsInfixAt (T.mach.prog h) k_h → T.LabelsUnique h →
        ∀ (cnfBytes workInit : List UInt8) (fuel cnfPtr workPtr : BitVec 64),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
                BitVec.ofNat 64 workInit.length, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra
                (hostCert.bound "vibesat_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                let obs := F cnfBytes workInit fuel
                T.mach.pc st = ra ∧
                T.RetsIn (bs := [i64]) (obs.1, ()) (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ∃ workOut : List UInt8, workOut.length = workInit.length ∧
                  (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2.1) ∧
                  vibesatScalarBytesEq workOut obs.2.2 ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp)
                      (hostCert.bound "vibesat_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "vibesat_solve_bytes")) := by
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns := fun f hf => hqm ▸ hsub f hf
  have hwf_clean : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hAcycClean := topoModClean_checkAcyclic_of_certScc guestCert hacyc
  have hGuestChk' := fnsRelocChecked_filterGuestTbl hAcycClean hwf_clean hGuestReloc
  have hops_g : topoMod.opsDet = true :=
    Module.opsDet_of_relocCheck hGuestChk'
  have ⟨F, hF_ir⟩ := vibesat_solve_bytes_ir_det (topoMod := topoModClean topoMod)
    hdec haux hsub hAcycClean rfl rfl hwf hnm hmem hty hfEntry hdisj hGuestEntrySig hGuestReloc
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd_g : (topoMod.fns.map Fn.name).Nodup := by
    have := (List.nodup_append.mp hp.2.2.2.2.1).1
    simpa [guestCert.fns_eq] using this
  have hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup := by
    rw [List.map_append, List.nodup_append]
    have hnd_hf : (Full.vibesatHostFns.map Fn.name).Nodup :=
      (List.nodup_append.mp vibesatHostModule_namesNodup).1
    refine ⟨hnd_g, hnd_hf, fun nm hmg nm' hmh heq => ?_⟩
    subst heq
    have hmh' : nm ∈ vibesatHostInlMod.fns.map Fn.name := by
      rw [vibesatHostInlMod_names_eq]; exact hmh
    exact hdisj nm hmg hmh'
  have hFull := vibesatFullModuleOk (topoMod := topoModClean topoMod)
    hv haux hsub' hAcycClean rfl rfl hwf hnm hmem hty hfEntry hnd
  refine ⟨F, fun h k_g k_h hc_g hc_h hu cnfBytes workInit fuel cnfPtr workPtr hbuf
      s ra R ha hra hsp hmemPre => ?_⟩
  have hguest := vibesat_guest_wasmExtern_fnSpec_orRun hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hops_g guestCert hacyc hble hmax h32 h64 h k_g hc_g hu
  have hfnSpec := (vibesat_hostCert_solve_bytes_fnSpec_orRun hsub' hnd hops_g hFull
    hostCert h k_h hc_h hu h32 h64 hguest).2
  let m₀ := (cnfBytes.At cnfPtr).union (workInit.At workPtr)
  have hm_eq : T.mach.mem s =⋆
      Eq m₀ ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra
        (hostCert.bound "vibesat_solve_bytes") ⋆ R := by
    obtain ⟨m12e, mr, hu_r, hdj_r, hm12e, hmr⟩ := sep_iff.mp hmemPre
    obtain ⟨m12, me, hu_e, hdj_e, hm12, hme⟩ := sep_iff.mp hm12e
    obtain ⟨m1, m2, hu12, _, h1, h2⟩ := sep_iff.mp hm12
    change cnfBytes.At cnfPtr = m1 at h1; change workInit.At workPtr = m2 at h2
    subst h1; subst h2; rw [← hu12] at hu_e hdj_e
    exact sep_iff.mpr ⟨m12e, mr, hu_r, hdj_r, sep_iff.mpr ⟨m₀, me, hu_e, hdj_e, rfl, hme⟩, hmr⟩
  have hdj : DisjointBytes cnfPtr cnfBytes.length workPtr workInit.length :=
    disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit
      (by rw [sep_assoc] at hmemPre; exact hmemPre)
  have hm₀_sep : (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit) m₀ :=
    sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj, rfl, rfl⟩
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length, fuel, ())
  have hm_sep : Solver.solveBytesMem cnfPtr workPtr cnfBytes workInit.length m₀ :=
    sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj, rfl,
      ⟨workInit, rfl, rfl⟩⟩
  have hQ : vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args m₀ (fun _ m' => (bytes cnfPtr cnfBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) :=
    vibesat_solve_bytes_dual_intro hbuf.in_fit hbuf.work_fit (by rw [sep_emp]; exact hm_sep)
      (fun _ _ _ _ _ _ hm' => by rw [sep_emp] at hm'; exact hm')
  haveI : ModuleNoStackAlloc (vibesatLinkedMod (topoModClean topoMod)) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet (topoMod := topoModClean topoMod) hops_g)
  have hev := Target.FnSpec.det_eventually hfnSpec
    (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes)
    (fun args' m' Q' hQ' => by
      obtain ⟨hq, fuel', hrun'⟩ :=
        detOutcome_spec hFull rfl (fnVibesatSolveBytes_mem (topoMod := topoModClean topoMod))
          (Or.inr hQ')
      exact Or.inr ⟨fnVibesatSolveBytes.body, fuel',
        .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args' m').1
          (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args' m').2,
        lookupFn_of_mem hFull.nodup (fnVibesatSolveBytes_mem (topoMod := topoModClean topoMod)),
        hrun', (fun h' => by cases h'), ⟨hq, rfl, rfl⟩⟩)
    args m₀ _ hQ s ra R ha hra hsp hm_eq
  obtain ⟨hr_ir, workOut, hwl, hm_wo, hsc_ir, hmod_ir⟩ :=
    hF_ir cnfPtr workPtr fuel cnfBytes workInit m₀ hbuf hm₀_sep
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, _, hrets, hrest, hmemPost⟩
  refine ⟨hpc, hr_ir ▸ hrets, hrest, workOut, hwl, hmod_ir, hsc_ir, ?_⟩
  rw [sep_assoc, sep_iff] at hmemPost
  rcases hmemPost with ⟨_, b, hu_b, hdj_b, rfl, hb⟩
  have hm_out : ((bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut) ⋆
      (T.Exit (T.mach.getGpr s T.frame.sp) (hostCert.bound "vibesat_solve_bytes") ⋆ R))
      (T.mach.mem (T.mach.data st)) :=
    sep_iff.mpr ⟨_, b, hu_b, hdj_b, hm_wo, hb⟩
  simpa only [sep_assoc] using hm_out

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization ready for
`Claims/{X64,Arm64}/Determinism.lean`. -/
theorem vibesat_solve_bytes_zero_work_det_of_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ (h : T.mach.Host) (k_g k_h : Nat),
        guestCert.code.IsInfixAt (T.mach.prog h) k_g →
        hostCert.code.IsInfixAt (T.mach.prog h) k_h → T.LabelsUnique h →
        ∀ (cnfBytes : List UInt8) (wlen : Nat) (fuel cnfPtr workPtr : BitVec 64),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
                BitVec.ofNat 64 wlen, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra
                (hostCert.bound "vibesat_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                let obs := F cnfBytes wlen fuel
                T.mach.pc st = ra ∧
                T.RetsIn (bs := [i64]) (obs.1, ()) (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ∃ workOut : List UInt8, workOut.length = wlen ∧
                  (obs.1 = 10#64 → extractSolverModel workPtr workOut = obs.2) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp)
                      (hostCert.bound "vibesat_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "vibesat_solve_bytes")) := by
  obtain ⟨F0, hdet0⟩ := vibesat_solve_bytes_det_of_cert hdec haux hsub hwf hnm hmem hty hfEntry
    hdisj hGuestEntrySig hGuestReloc guestCert hacyc hble hmax hostCert h32 h64
  refine ⟨fun cb wl fl =>
      ((F0 cb (List.replicate wl 0) fl).1, (F0 cb (List.replicate wl 0) fl).2.1),
    fun h k_g k_h hc_g hc_h hu cnfBytes wlen fuel cnfPtr workPtr hbuf s ra R ha hra hsp
      hmemPre => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet0 h k_g k_h hc_g hc_h hu cnfBytes (List.replicate wlen 0) fuel cnfPtr workPtr
    (by rw [hw_len]; exact hbuf) s ra R (by rw [hw_len]; exact ha) hra hsp hmemPre
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev
  rcases hst with ⟨hpc, hrets, hrest, workOut, hwl, h10, _, hmemPost⟩
  exact ⟨hpc, hrets, hrest, workOut, hwl.trans hw_len, h10, hmemPost⟩

end

end LeanQbe.T.Examples.Vibesat.DetReloc