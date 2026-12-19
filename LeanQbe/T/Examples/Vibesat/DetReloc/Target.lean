/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.TargetLift
public import LeanQbe.T.Det.InlineDet
public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryWasm
public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
import LeanQbe.T.Examples.Vibesat.DetReloc.Boundary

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

open Std.Internal.Sat Std.ExtHashMap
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

export LeanQbe.T.Examples.Kissat.DetReloc (DetBuffersOk extractSolverModel)

/-- Canonical `RelocSig` of lowered Wasm entry `vibesat_wasm_xorgauss`. -/
abbrev vibesatWasmExtRelocSig : RelocSig := wasmExtRelocSig

/-! ## 1. Scalar Projection (`maskVibesatScalars`) -/

/-- Canonical mask projecting a Vibesat work buffer onto its scalar-byte equivalence class (`0` on
pointer slots `[2304, 3456)` and `WasmVmCtx.mem_base` `[vibesatVmBaseOff wlen, +8)`). -/
@[expose] def maskVibesatScalars (w : List UInt8) : List UInt8 :=
  w.mapIdx fun off b => if isVibesatScalarOff w.length off then b else 0

theorem maskVibesatScalars_length (w : List UInt8) :
    (maskVibesatScalars w).length = w.length :=
  List.length_mapIdx

theorem vibesatScalarBytesEq_iff_mask {w1 w2 : List UInt8} :
    vibesatScalarBytesEq w1 w2 ↔ maskVibesatScalars w1 = maskVibesatScalars w2 := by
  constructor
  · rintro ⟨hlen, hsc⟩
    refine List.ext_getElem
      ((maskVibesatScalars_length w1).trans (hlen.trans (maskVibesatScalars_length w2).symm))
      fun i h1 h2 => ?_
    have hi1 : i < w1.length := maskVibesatScalars_length w1 ▸ h1
    have hi2 : i < w2.length := hlen ▸ hi1
    simp only [maskVibesatScalars, List.getElem_mapIdx, hlen]
    cases hc : isVibesatScalarOff w2.length i
    · rfl
    · simp only [↓reduceIte]
      have heq := hsc i hi1 (hlen ▸ hc)
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.some.injEq] at heq
      exact heq
  · intro heq
    have hlen : w1.length = w2.length := by
      have h := congrArg List.length heq
      rwa [maskVibesatScalars_length, maskVibesatScalars_length] at h
    refine ⟨hlen, fun off hoff hsc => ?_⟩
    have hoff2 : off < w2.length := hlen ▸ hoff
    have hget := congrArg (fun xs : List UInt8 => xs[off]?) heq
    rw [List.getElem?_eq_getElem ((maskVibesatScalars_length w1).symm ▸ hoff),
      List.getElem?_eq_getElem ((maskVibesatScalars_length w2).symm ▸ hoff2)] at hget
    simp only [maskVibesatScalars, List.getElem_mapIdx, hsc, ← hlen, ↓reduceIte,
      Option.some.injEq] at hget
    rw [List.getElem?_eq_getElem hoff, List.getElem?_eq_getElem hoff2, hget]

theorem vibesatScalarBytesEq_mask_self (w : List UInt8) :
    vibesatScalarBytesEq w (maskVibesatScalars w) := by
  refine ⟨(maskVibesatScalars_length w).symm, fun off hoff hsc => ?_⟩
  rw [List.getElem?_eq_getElem hoff,
    List.getElem?_eq_getElem ((maskVibesatScalars_length w).symm ▸ hoff)]
  simp only [maskVibesatScalars, List.getElem_mapIdx, hsc, ↓reduceIte]

/-! ## 2. Clean `topoModClean`, Acyclicity Transfer, & `filterGuestTbl` -/

/-- Extern-free / exit-free view of lowered Wasm guest `topoMod`. -/
@[expose] def topoModClean (topoMod : Module) : Module :=
  { fns := topoMod.fns, externs := [], exits := [] }

private theorem any_sig_mono {al₁ al₂ : List SigEntry} (hmono : ∀ s, s ∈ al₁ → s ∈ al₂)
    {p : SigEntry → Bool} (h : al₁.any p = true) : al₂.any p = true := by
  obtain ⟨s, hs, hp⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨s, hmono s hs, hp⟩

private theorem expr_checkCallsOk_mono {al₁ al₂ : List SigEntry} {exits : List Sym}
    (hmono : ∀ s, s ∈ al₁ → s ∈ al₂) {rs : List Ty}
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) :
    e.checkCallsOk al₁ exits = true → e.checkCallsOk al₂ exits = true :=
  Expr.rec
    (motive_1 := fun e => e.checkCallsOk al₁ exits = true → e.checkCallsOk al₂ exits = true)
    (motive_2 := fun _ bs => bs.checkCallsOk al₁ exits = true → bs.checkCallsOk al₂ exits = true)
    (let_ := fun _ _ ih h => ih (Tup.units _) h)
    (roAddr := fun _ _ ih h => ih () h)
    (fnAddr := fun _ _ ih h => ih () h)
    (load := fun _ _ _ ih h => ih () h)
    (store := fun _ _ _ ih h => ih h)
    (call := fun _ _ _ _ _ _ ih h =>
      let hp := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨any_sig_mono hmono hp.1, ih (Tup.units _) hp.2⟩)
    (callTable := fun _ _ _ _ _ _ ih h =>
      let hp := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr fun f hf => any_sig_mono hmono (List.all_eq_true.mp hp.1 f hf),
         ih (Tup.units _) hp.2⟩)
    (callInd := fun _ _ _ _ _ ih h => ih (Tup.units _) h)
    (stackalloc := fun _ _ _ _ _ ihb ihk h =>
      let hp := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨ihb () () hp.1, ihk (Tup.units _) hp.2⟩)
    (jnz := fun _ _ _ iht ihe h =>
      let hp := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨iht hp.1, ihe hp.2⟩)
    (jump := fun _ _ h => h)
    (ret := fun _ h => h)
    (exit := fun _ _ _ h => h)
    (hlt := fun h => h)
    (group := fun _ _ ihb ihk h =>
      let hp := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨ihb (Tup.units _) hp.1, ihk (Tup.units _) hp.2⟩)
    (nil := fun _ => rfl)
    (cons := fun _ _ ihb ihbs h => by
      dsimp only [Blocks.checkCallsOk] at h ⊢
      let hp := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ihb (Tup.units _) hp.1, ihbs hp.2⟩)
    e

private theorem checkFnsCallsOk_mono_left {extSigs : List SigEntry}
    (fns : List Fn) {al₁ al₂ : List SigEntry}
    (hmono : ∀ s, s ∈ al₁ ++ extSigs → s ∈ al₂)
    (h : Module.checkFnsCallsOk [] extSigs al₁ fns = true) :
    Module.checkFnsCallsOk [] [] al₂ fns = true := by
  induction fns generalizing al₁ al₂ with
  | nil => rfl
  | cons fn rest ih =>
    simp only [Module.checkFnsCallsOk, Bool.and_eq_true, List.append_nil] at h ⊢
    refine ⟨expr_checkCallsOk_mono hmono _ h.1, ih (fun s hs => ?_) h.2⟩
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact List.mem_append_left _ (hmono s (List.mem_append_left _ h1a))
      · exact List.mem_append_right _ h1b
    · exact List.mem_append_left _ (hmono s (List.mem_append_right _ h2))

private theorem checkFnsCallsOk_append (fns₁ fns₂ : List Fn) (al : List SigEntry)
    (h1 : Module.checkFnsCallsOk [] [] al fns₁ = true)
    (h2 : Module.checkFnsCallsOk [] [] (al ++ fns₁.map Fn.sig) fns₂ = true) :
    Module.checkFnsCallsOk [] [] al (fns₁ ++ fns₂) = true := by
  induction fns₁ generalizing al with
  | nil => rw [List.map_nil, List.append_nil] at h2; exact h2
  | cons fn rest ih =>
    simp only [List.cons_append, Module.checkFnsCallsOk, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (al ++ [fn.sig]) h1.2 ?_⟩
    rw [List.map_cons, ← List.singleton_append, ← List.append_assoc] at h2
    exact h2

private theorem checkChunksCalls_checkFnsCallsOk {T : Target} {lt : LegalTarget}
    (cs : List (Chunk T lt [] 0)) (seenFns : List Fn) (extSigs : List SigEntry)
    (hsub : ∀ s, s ∈ extSigs → s ∈ seenFns.map Fn.sig)
    (hacyc : ∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc)
    (hchk : checkChunksCalls [] extSigs cs = true) :
    Module.checkFnsCallsOk [] [] (seenFns.map Fn.sig) (sccChunksFns cs) = true := by
  induction cs generalizing seenFns extSigs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨cc, rfl⟩ := hacyc c List.mem_cons_self
    dsimp only [checkChunksCalls, Chunk.callsOk, sccChunksFns, Chunk.fns] at hchk ⊢
    simp only [Bool.and_eq_true, Module.checkAcyclic] at hchk
    have hfst : Module.checkFnsCallsOk [] [] (seenFns.map Fn.sig) cc.fs = true := by
      refine checkFnsCallsOk_mono_left cc.fs (fun s hs => ?_) hchk.1.2
      rcases List.mem_append.mp hs with h0 | h1
      · exact absurd h0 List.not_mem_nil
      · rw [externsOfSigs_map_sig] at h1; exact hsub s h1
    have hrest := ih (seenFns ++ cc.fs) (cc.fs.map Fn.sig ++ extSigs) (fun s hs => by
        simp only [List.map_append, List.mem_append] at hs ⊢
        exact hs.elim .inr (fun h2 => .inl (hsub s h2)))
      (fun d hd => hacyc d (List.mem_cons_of_mem _ hd)) hchk.2
    rw [List.map_append] at hrest
    exact checkFnsCallsOk_append cc.fs (sccChunksFns cs) (seenFns.map Fn.sig) hfst hrest

private theorem topoMod_nodup_of_certScc {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {topoMod : Module} {maxBG : Nat}
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG []) :
    (topoMod.fns.map Fn.name).Nodup :=
  guestCert.fns_eq.symm ▸
    (List.nodup_append.mp (checkLinkSccList_parts guestCert.linkCheck).2.2.2.2.1).1

private theorem mem_vibesatHostInlMod_of_hostFns {nm : Sym}
    (h : nm ∈ Full.vibesatHostFns.map Fn.name) :
    nm ∈ vibesatHostInlMod.fns.map Fn.name := by
  rw [vibesatHostInlMod_names_eq]; exact h

private theorem vibesat_linked_nodup {topoMod : Module}
    (hnd_g : (topoMod.fns.map Fn.name).Nodup)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name) :
    ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup := by
  rw [List.map_append, List.nodup_append]
  exact ⟨hnd_g, (List.nodup_append.mp vibesatHostModule_namesNodup).1, fun nm hmg _ hmh heq =>
    hdisj nm hmg (mem_vibesatHostInlMod_of_hostFns (heq ▸ hmh))⟩

private theorem map_sig_fst (fns : List Fn) : (fns.map Fn.sig).map Prod.fst = fns.map Fn.name := by
  rw [List.map_map]; rfl

/-- Every acyclic `LinkedCertScc` guest certificate proves `(topoModClean topoMod).checkAcyclic =
true` cleanly with ZERO extra hypotheses. -/
theorem topoModClean_checkAcyclic_of_certScc {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {topoMod : Module} {maxBG : Nat}
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc) :
    (topoModClean topoMod).checkAcyclic = true := by
  have hnd := topoMod_nodup_of_certScc guestCert
  have hnames : (topoModClean topoMod).checkNamesNodup = true :=
    listNodup_iff.mpr (by rw [Module.names, topoModClean, List.map_nil, List.append_nil]; exact hnd)
  have hcalls : Module.checkFnsCallsOk [] [] [] topoMod.fns = true := by
    rw [guestCert.fns_eq]
    exact checkChunksCalls_checkFnsCallsOk guestCert.chunks [] []
      (fun _ h => nomatch h) hacyc guestCert.callsCheck
  rw [Module.checkAcyclic, hnames, Bool.true_and]
  exact hcalls

/-- Restrict `guestTbl` to keys occurring in `topoMod.fns.map Fn.name`. -/
@[expose] def filterGuestTbl (guestTbl : SigTable) (topoMod : Module) : SigTable :=
  topoMod.fns.filterMap fun fn =>
    (guestTbl.lookup fn.name).map fun sg => (fn.name, sg)

private theorem filterGuestTbl_cons_none {guestTbl : SigTable} {fn : Fn} {tl : List Fn}
    (h : guestTbl.lookup fn.name = none) :
    ((fn :: tl).filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) =
    (tl.filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) := by
  dsimp only [List.filterMap]; rw [h]; rfl

private theorem filterGuestTbl_cons_some {guestTbl : SigTable} {fn : Fn} {tl : List Fn}
    {sg : RelocSig} (h : guestTbl.lookup fn.name = some sg) :
    ((fn :: tl).filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) =
    (fn.name, sg) :: (tl.filterMap fun f => (guestTbl.lookup f.name).map (f.name, ·)) := by
  dsimp only [List.filterMap]; rw [h]; rfl

private theorem listLookup_eq_sigTableLookup (tbl : SigTable) (f : Sym) :
    List.lookup f tbl = SigTable.lookup tbl f := by
  cases tbl with
  | nil => rfl
  | cons hd tl =>
    dsimp only [List.lookup, SigTable.lookup]
    by_cases h : hd.1 = f
    · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h.symm]; rfl
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]; rfl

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
  | nil => cases hl
  | cons fn tl ih =>
    cases hlk : guestTbl.lookup fn.name with
    | none =>
      rw [filterGuestTbl_cons_none hlk] at hl
      exact List.mem_cons_of_mem _ (ih hl)
    | some s =>
      rw [filterGuestTbl_cons_some hlk, sigTableLookup_cons] at hl
      by_cases hnm : fn.name = g
      · exact hnm ▸ List.mem_cons_self
      · rw [beq_false_of_ne hnm] at hl
        exact List.mem_cons_of_mem _ (ih hl)

theorem filterGuestTbl_dom (guestTbl : SigTable) (topoMod : Module) :
    ∀ g, ((filterGuestTbl guestTbl topoMod).lookup g).isSome = true →
      g ∈ topoMod.fns.map Fn.name := by
  intro g hg
  rcases Option.isSome_iff_exists.mp hg with ⟨sg, hsg⟩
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
    rcases List.mem_cons.mp hg with rfl | htail
    · cases hlk : guestTbl.lookup fn.name with
      | none =>
        rw [filterGuestTbl_cons_none hlk]
        cases hrest : SigTable.lookup (tl.filterMap fun f =>
            (guestTbl.lookup f.name).map (f.name, ·)) fn.name with
        | none => rfl
        | some s => exact absurd (mem_fst_filterMap hrest) hnd.1
      | some sg =>
        rw [filterGuestTbl_cons_some hlk, sigTableLookup_cons, beq_self_eq_true]; rfl
    · cases hlk : guestTbl.lookup fn.name with
      | none => rw [filterGuestTbl_cons_none hlk]; exact ih hnd.2 htail
      | some sg =>
        rw [filterGuestTbl_cons_some hlk, sigTableLookup_cons,
          beq_false_of_ne (fun (h : fn.name = g) => hnd.1 (h ▸ htail))]
        exact ih hnd.2 htail

private theorem contains_of_mem_sigEntry {allowed : List SigEntry} {f : Sym} {as bs : List Ty}
    (h : (f, as, bs) ∈ allowed) : (allowed.map Prod.fst).contains f = true :=
  List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(f, as, bs), h, rfl⟩)

private theorem toTFlat_callsOnlyIn {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {G : Ctx (fun _ => Nat) (fun _ => Unit)}
    {D : Ctx (fun _ => Nat) (fun _ => Unit)}
    {e₁ : Expr (fun _ => Nat) (fun _ => Nat) rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hc : e₂.callsOk allowed exits) (nv nl : Nat) :
    tflatCallsPred (fun f => (allowed.map Prod.fst).contains f) (toTFlat e₁ nv nl) = true :=
  Wf.rec
    (motive_1 := fun _ _ e₁ e₂ _ =>
      e₂.callsOk allowed exits → ∀ nv nl,
        tflatCallsPred (fun f => (allowed.map Prod.fst).contains f) (toTFlat e₁ nv nl) = true)
    (motive_2 := fun _ _ _ bs₁ bs₂ _ =>
      bs₂.callsOk allowed exits → ∀ nv nl,
        tblocksCallsPred (fun f => (allowed.map Prod.fst).contains f) (toTBlocks bs₁ nv nl) = true)
    (let_ := fun _ _ ih hc nv nl => ih (Tup.levels _ nv) (Tup.units _) hc _ nl)
    (roAddr := fun _ _ _ _ ih hc nv nl => ih nv () hc _ nl)
    (fnAddr := fun _ _ _ _ ih hc nv nl => ih nv () hc _ nl)
    (load := fun _ _ _ _ _ _ _ ih hc nv nl => ih nv () hc _ nl)
    (store := fun _ _ _ ih hc nv nl => ih hc nv nl)
    (call := fun _ _ _ _ _ _ _ _ _ _ ih hc nv nl =>
      Bool.and_eq_true_iff.mpr
        ⟨contains_of_mem_sigEntry hc.1, ih (Tup.levels _ nv) (Tup.units _) hc.2 _ nl⟩)
    (callTable := fun _ _ _ _ _ _ _ _ _ _ _ _ ih hc nv nl =>
      Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr fun f hf => contains_of_mem_sigEntry (hc.1 f hf),
         ih (Tup.levels _ nv) (Tup.units _) hc.2 _ nl⟩)
    (callInd := fun _ _ _ ih hc nv nl => ih (Tup.levels _ nv) (Tup.units _) hc _ nl)
    (stackalloc := fun _ _ _ _ _ _ _ _ _ ihb ihk hc nv nl =>
      Bool.and_eq_true_iff.mpr
        ⟨ihb nv () 0 () hc.1 _ _, ihk (Tup.levels _ nv) (Tup.units _) hc.2 _ nl⟩)
    (jnz := fun _ _ _ iht ihe hc nv nl =>
      Bool.and_eq_true_iff.mpr ⟨iht hc.1 nv nl, ihe hc.2 nv nl⟩)
    (jump := fun _ _ _ _ _ => rfl)
    (ret := fun _ _ _ _ => rfl)
    (exit := fun _ _ _ _ _ _ _ _ => rfl)
    (hlt := fun _ _ _ => rfl)
    (group := fun _ _ ihb ihk hc nv nl =>
      Bool.and_eq_true_iff.mpr
        ⟨ihb (Tup.levels _ nl) (Tup.units _) hc.1 nv _,
         ihk (Tup.levels _ nl) (Tup.units _) hc.2 nv _⟩)
    (nil := fun _ _ _ => rfl)
    (cons := fun _ _ ihb ihbs hc nv nl => by
      dsimp only [Blocks.callsOk, toTBlocks, tblocksCallsPred] at hc ⊢
      exact Bool.and_eq_true_iff.mpr
        ⟨ihb (Tup.levels _ nv) (Tup.units _) hc.1 _ nl, ihbs hc.2 nv nl⟩)
    hwf hc nv nl

theorem fnsRelocChecked_filterGuestTbl {topoMod : Module} {guestTbl : SigTable}
    {guestHints : Sym → BlockHints}
    (hacyc : (topoModClean topoMod).checkAcyclic = true)
    (hwf : ∀ f ∈ topoMod.fns, f.Wf)
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true) :
    fnsRelocChecked vibesatRelocCfg (filterGuestTbl guestTbl topoMod) guestHints topoMod.fns =
      true := by
  have hnd : (topoMod.fns.map Fn.name).Nodup := by
    have h := Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
    rw [Module.namesNodup, Module.names, topoModClean, List.map_nil, List.append_nil] at h
    exact h
  have hchkCalls := (Bool.and_eq_true_iff.mp hacyc).2
  rw [fnsRelocChecked, List.all_eq_true]
  intro fn hfn
  have hall := List.all_eq_true.mp hGuestChk fn hfn
  dsimp only [Fn.relocCheckTbl, Fn.relocCheck, filterGuestTbl] at hall ⊢
  rw [filterGuestTbl_lookup_of_mem hnd (List.mem_map_of_mem hfn)]
  cases hlk : guestTbl.lookup fn.name with
  | none => rw [hlk] at hall; cases hall
  | some sig =>
    rw [hlk] at hall
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
    have hcalls := Module.checkFnsCallsOk_ok [] [] [] topoMod.fns pre fn post hchkCalls hsplit
    simp only [List.nil_append, List.append_nil] at hcalls
    have hwf_fn := hwf fn hfn (fun _ => Nat) (fun _ => Unit) (fun _ => Nat) (fun _ => Unit)
      (Tup.levels fn.as 0) (Tup.units fn.as)
    have honly := toTFlat_callsOnlyIn hwf_fn hcalls fn.as.length 0
    rw [map_sig_fst] at honly
    exact func_relocCheck_sigs_mono_pred
      (fun g s hg hgs => by
        have hg_all : g ∈ topoMod.fns.map Fn.name := by
          rw [hsplit, List.map_append]; exact List.mem_append_left _ (List.contains_iff_mem.mp hg)
        rw [filterGuestTbl_lookup_of_mem hnd hg_all]; exact hgs)
      honly hall

/-! ## 3. `vibesatHostModule_ok_orRun` & Guest `runEnv` Linking -/

private theorem vibesatHostModule_ok_orRun {wm : WModule} {topoMod : Module}
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hnd : ((topoMod.fns ++ Full.vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true) :
    ModuleOk (vibesatHostEnv.orRun (vibesatLinkedMod topoMod)) Full.vibesatHostModule := by
  let M_full := vibesatLinkedMod topoMod
  have hops_full : M_full.opsDet = true := vibesatLinkedMod_opsDet hops_g
  have hnd_full : M_full.namesNodup := vibesatLinkedMod_namesNodup hnd
  have hwf_full : ∀ fn ∈ M_full.fns, fn.Wf :=
    vibesatLinkedMod_wf fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)
  refine ⟨vibesatHostModule_ok.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf_fn, hcalls_fn, hwp_fn⟩ := vibesatHostModule_ok.fnsOk pre fn post hsplit
  refine ⟨hwf_fn, hcalls_fn, fun xs m Q X h => ?_⟩
  rcases h with hHost | hRun
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hm => Or.inl hm) (hwp_fn xs m Q X hHost)
  · have hmem_host : fn ∈ Full.vibesatHostModule.fns :=
      hsplit ▸ List.mem_append_right _ List.mem_cons_self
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

private theorem topoMod_fns_callsOnlyIn {topoMod : Module}
    (hacyc : (topoModClean topoMod).checkAcyclic = true)
    (hwf : ∀ fn ∈ topoMod.fns, fn.Wf) :
    ∀ gn ∈ (topoModClean topoMod).fns,
      tflatCallsPred (fun f => ((topoModClean topoMod).fns.map Fn.name).contains f)
        (reifyFunc gn.body) = true := by
  intro gn hgn
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hgn
  have hcalls := Module.checkFnsCallsOk_ok [] [] [] topoMod.fns pre gn post
    (Bool.and_eq_true_iff.mp hacyc).2 hsplit
  simp only [List.nil_append, List.append_nil] at hcalls
  have hcalls_all : gn.callsOk ((topoModClean topoMod).fns.map Fn.sig) [] :=
    Fn.callsOk_mono (fun s hs => by
      rw [show (topoModClean topoMod).fns = pre ++ gn :: post from hsplit, List.map_append]
      exact List.mem_append_left _ hs) hcalls
  rw [← map_sig_fst]
  have hwf_gn := hwf gn hgn
    (fun _ => Nat) (fun _ => Unit) (fun _ => Nat) (fun _ => Unit)
    (Tup.levels gn.as 0) (Tup.units gn.as)
  exact toTFlat_callsOnlyIn hwf_gn hcalls_all gn.as.length 0

private theorem mem_sccChunksFns_acyc {T : Target} {lt : LegalTarget}
    {cs : List (Chunk T lt [] 0)} (hacyc : ∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc)
    {f : Fn} (hf : f ∈ sccChunksFns cs) :
    ∃ cc : CompiledChunk T lt [] 0, Chunk.acyc cc ∈ cs ∧ f ∈ cc.fs := by
  induction cs with
  | nil => nomatch hf
  | cons c cs ih =>
    obtain ⟨cc, rfl⟩ := hacyc c List.mem_cons_self
    rcases List.mem_append.mp hf with hhd | htl
    · exact ⟨cc, List.mem_cons_self, hhd⟩
    · obtain ⟨cc', hc', hf'⟩ := ih (fun c' hc' => hacyc c' (List.mem_cons_of_mem _ hc')) htl
      exact ⟨cc', List.mem_cons_of_mem _ hc', hf'⟩

private theorem fnSpec_cast_entry {T : Target} {lt : LegalTarget}
    {h : T.mach.Host} {cs : List (Chunk T lt [] 0)} {c : Chunk T lt [] 0}
    {f : Fn} {nm : Sym} {as bs : List Ty}
    (hnm : f.name = nm) (has : f.as = as) (hrs : f.rs = bs)
    (hsp : T.FnSpec h f.name
      (fun args m Q X => semChunks [] botEnv cs f.name f.as f.rs args m Q
        fun g gs xs m' => X g (lt.legalSig gs) (encodeTup lt gs xs) m')
      (c.bound f.name) 0) :
    T.FnSpec h nm
      (fun args m Q X => semChunks [] botEnv cs nm as bs args m Q
        fun g gs xs m' => X g (lt.legalSig gs) (encodeTup lt gs xs) m')
      (c.bound nm) 0 := by
  cases f with | mk _ _ _ _ =>
  dsimp only at hnm has hrs hsp
  subst hnm has hrs
  exact hsp

private theorem runEnv_wasmExt_noExit {topoMod : Module}
    (hFull : ModuleOk (vibesatFullEnv (topoModClean topoMod))
      (vibesatLinkedMod (topoModClean topoMod)))
    {xs m Q X}
    (hRun : runEnv (vibesatLinkedMod topoMod) "vibesat_wasm_xorgauss"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X) :
    runEnv (vibesatLinkedMod (topoModClean topoMod)) "vibesat_wasm_xorgauss"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
  obtain ⟨gn, hgn, hgn_nm, hgn_as, hgn_rs, _⟩ := lookupFn_some hlook
  cases gn with | mk _ _ _ _ =>
  dsimp only at hgn_nm hgn_as hgn_rs
  subst hgn_nm hgn_as hgn_rs
  exact runEnv_noExit (hFull.fns_noExit rfl) hgn hFull.nodup
    xs m Q X (fun _ _ _ _ => False) ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩

private theorem tflatCallsPred_eq_body {p : Sym → Bool} {gn : Fn} {as bs : List Ty}
    {fnBody : Func as bs} (has : gn.as = as) (hrs : gn.rs = bs)
    (hb : has ▸ hrs ▸ gn.body = fnBody) (htf : tflatCallsPred p (reifyFunc gn.body) = true) :
    tflatCallsPred p (reifyFunc fnBody) = true := by
  cases gn with | mk _ _ _ _ =>
  dsimp only at has hrs hb htf
  subst has hrs
  cases hb
  exact htf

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
  have hnd_g := topoMod_nodup_of_certScc guestCert
  have hnd := vibesat_linked_nodup hnd_g hdisj
  have hAcycClean := topoModClean_checkAcyclic_of_certScc guestCert hacyc
  have hnd_clean : (topoModClean topoMod).namesNodup :=
    Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hAcycClean).1
  have hwf_clean : ∀ f ∈ (topoModClean topoMod).fns, f.Wf :=
    fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hmemAll : lowerFn wm wf ∈ sccChunksFns guestCert.chunks := guestCert.fns_eq ▸ hfEntry
  obtain ⟨ccEntry, hccEntry, hfInC⟩ := mem_sccChunksFns_acyc hacyc hmemAll
  have hwfSig : (lowerFn wm wf).name = "vibesat_wasm_xorgauss" ∧
      (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn]; rw [hnm, hty]; exact ⟨rfl, rfl, rfl⟩
  have hbdEq : guestCert.bound "vibesat_wasm_xorgauss" =
      (Chunk.acyc ccEntry).bound "vibesat_wasm_xorgauss" :=
    sccBound_eq_chunk guestCert.chunks (guestCert.fns_eq ▸ hnd_g) (.acyc ccEntry) hccEntry
      (hwfSig.1 ▸ List.mem_map_of_mem hfInC)
  have hsuppAll : ∀ f ∈ sccChunksFns guestCert.chunks,
      f.earlyOpt.body.supportsSource lt = true := fun f hf => by
    obtain ⟨cc, _, hfc⟩ := mem_sccChunksFns_acyc hacyc hf
    exact cc.compiled.supportsSource f hfc
  have hlink := linkChunks_fnSpec h [] [] botEnv guestCert.chunks k_g hc_g hu
    hp.1 guestCert.callsCheck
    (by rw [← guestCert.fns_eq, List.map_nil, List.append_nil]; exact hnd_g)
    (fun f hf => hwf_clean f (guestCert.fns_eq ▸ hf)) hsuppAll
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    (.acyc ccEntry) hccEntry (lowerFn wm wf) hfInC
  have hleg := legalSig_vibesatWasmExt lt h32 h64
  have hlo := fnSpec_cast_entry hwfSig.1 hwfSig.2.1 hwfSig.2.2
    (LinkRec.fnSpec_of_legalEnv_onlyFn (hwfSig.2.1.symm ▸ hleg.1) (hwfSig.2.2.symm ▸ hleg.2)
      hlink.2)
  refine Target.FnSpec.of_spec T (Target.FnSpec.mono_stack T hlo (hbdEq ▸ hble) hmax) ?_
  intro xs m Q X hdisj_spec
  rcases hdisj_spec with hExt | hRun
  · have hSemLe := vibesat_wasmSandboxEnv_le_semChunks hv haux guestCert.chunks [] botEnv hacyc
      guestCert.callsCheck (fun f hf => hsub' f (guestCert.fns_eq ▸ hf))
      (fun _ _ _ _ _ _ _ _ ⟨hm, _⟩ => nomatch hm)
    have hsigEq : (lowerFn wm wf).sig =
        ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) := by
      simp only [Fn.sig, hwfSig.1, hwfSig.2.1, hwfSig.2.2]
    exact hSemLe xs.2.1.toNat "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q _ ⟨hsigEq ▸ List.mem_append_left _ (List.mem_map_of_mem hmemAll),
        vibesat_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hExt⟩
  · have hFull := vibesatFullModuleOk (topoMod := topoModClean topoMod)
      hv haux hsub' hAcycClean rfl rfl hwf hnm hmem hty hfEntry hnd
    rcases runEnv_wasmExt_noExit hFull hRun with ⟨fnBody', fuel', res', hlook', hrun', hne', hok'⟩
    obtain ⟨gn', hgn', hgn'_nm, hgn'_as, hgn'_rs, hgn'_body⟩ := lookupFn_some hlook'
    have hgn'_clean : gn' ∈ (topoModClean topoMod).fns := by
      rcases List.mem_append.mp hgn' with hg | hh
      · exact hg
      · exact absurd (mem_vibesatHostInlMod_of_hostFns (List.mem_map_of_mem hh))
          (hdisj gn'.name (hgn'_nm ▸ hwfSig.1 ▸ List.mem_map_of_mem hfEntry))
    have hcalls_clean := topoMod_fns_callsOnlyIn hAcycClean hwf_clean
    have hlook_clean : lookupFn (topoModClean topoMod) "vibesat_wasm_xorgauss"
        [i64, i64, i32, i32, i32] [i32, i64, i32] = some fnBody' :=
      lookupFn_append_left_of_mem (M₁ := topoModClean topoMod) hnd hnd_clean
        (hgn'_nm ▸ List.mem_map_of_mem hgn'_clean) hlook'
    have hrun_clean : interpFn (topoModClean topoMod) fuel'
        { name := "vibesat_wasm_xorgauss", as := [i64, i64, i32, i32, i32],
          rs := [i32, i64, i32], body := fnBody' } xs m = res' := by
      cases res' with
      | outOfFuel => exact False.elim (hne' rfl)
      | ub | exit _ _ _ => exact False.elim hok'
      | ok r0 m0 =>
        exact interpFlat_submod_agree (vibesatLinkedMod_namesNodup hnd) hnd_clean
          (fun _ hf => List.mem_append_left _ hf) (fun _ hf => hf)
          (fun _ hg => List.contains_iff_mem.mp hg) hcalls_clean
          fuel' [] (pushTup xs []) (reifyFunc fnBody') m m0 r0 (fun _ hm => nomatch hm)
          (tflatCallsPred_eq_body hgn'_as hgn'_rs hgn'_body (hcalls_clean gn' hgn'_clean)) hrun'
    have hLeClean := runEnv_le_semChunks_acyc hnd_clean hwf_clean hops_g guestCert.chunks
      guestCert.fns_eq hacyc guestCert.callsCheck
    exact hLeClean "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q
      (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
      ⟨fnBody', fuel', res', hlook_clean, hrun_clean, hne', by
        cases res' with
        | outOfFuel => exact False.elim (hne' rfl)
        | ub | exit _ _ _ => exact False.elim hok'
        | ok _ _ => exact hok'⟩

private theorem env_ofTable_mem_name {t : List SpecEntry} {nm as' bs' xs' m' Q' X'}
    (h : Env.ofTable t nm as' bs' xs' m' Q' X') : nm ∈ t.map SpecEntry.name := by
  induction t with
  | nil => cases h
  | cons _ _ ih =>
    exact h.elim (fun ⟨⟨hnm, _, _⟩, _⟩ => hnm ▸ List.mem_cons_self)
      (fun ⟨_, hr⟩ => List.mem_cons_of_mem _ (ih hr))

private theorem env_ofTable_elim_nodup_tgt {tbl : List SpecEntry} {e : SpecEntry} {as bs xs m Q X}
    (hnd : (tbl.map SpecEntry.name).Nodup) (he : e ∈ tbl)
    (htab : Env.ofTable tbl e.name as bs xs m Q X) :
    ∃ (ha : e.as = as) (hr : e.rs = bs),
      e.eff (ha ▸ xs) m (hr ▸ Q) X := by
  induction tbl with
  | nil => nomatch he
  | cons row rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [Env.ofTable, Env.ofTable._f] at htab
    rcases List.mem_cons.mp he with rfl | hrest
    · rcases htab with ⟨⟨_, rfl, rfl⟩, hcast⟩ | ⟨_, htail⟩
      · exact ⟨rfl, rfl, hcast⟩
      · exact absurd (env_ofTable_mem_name htail) hnd.1
    · rcases htab with ⟨⟨hnm, _, _⟩, _⟩ | ⟨_, htail⟩
      · exact absurd (hnm ▸ List.mem_map_of_mem hrest) hnd.1
      · exact ih hnd.2 hrest htail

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
    (mod := Full.vibesatHostModule) (plan := vibesatPlan) hostCert h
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
    have hret : ∀ ys m', P₀ ys m' → Q ys m' := fun ys m' hp => by
      have hretEq : cast (congrArg (Tup Val) hbs₀) (encodeTup lt [i32, i64, i32] ys) = ys :=
        eq_of_heq (HEq.trans (cast_heq (congrArg (Tup Val) hbs₀)
            (encodeTup lt [i32, i64, i32] ys))
          (encodeTup_heq_of_legalSig_eq lt hlegWasm.2 ys))
      exact hretEq ▸ hQ₀ (encodeTup lt [i32, i64, i32] ys) m' ⟨ys, rfl, hp⟩
    rcases hΓ with hHost | hRun
    · have hrow : vibesatWasmExternRow ∈ vibesatHostTable :=
        List.mem_append_right _ List.mem_cons_self
      obtain ⟨_, _, hExt⟩ := env_ofTable_elim_nodup_tgt vibesatHostTable_nodup hrow hHost
      rcases hExt with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
      exact .inl ⟨memBase, memLen, memCap, R, hinv, fun ys m' hp => hret ys m' (hpost ys m' hp)⟩
    · rcases runEnv_wasmExt_noExit hFull hRun with ⟨fnBody', fuel', res', hl', hr', hne', hok'⟩
      refine .inr ⟨fnBody', fuel', res', hl', hr', hne', ?_⟩
      cases res' with
      | outOfFuel => exact False.elim (hne' rfl)
      | ub | exit _ _ _ => exact False.elim hok'
      | ok ys m' => exact hret ys m' hok'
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

private theorem loadBytes_of_sep_bytes_right {m : Mem 64} {p₁ p₂ : BitVec 64}
    {bs₁ bs₂ : List UInt8} {n : Nat}
    (hlen : bs₂.length = n) (hfit : p₂.toNat + n < 2 ^ 64)
    (hm : (bytes p₁ bs₁ ⋆ bytes p₂ bs₂) m) :
    (Mem.loadBytes m p₂ n).getD [] = bs₂ := by
  have hload := loadBytes_sep_At
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (hlen ▸ hfit)))
    (by rw [sep_comm]; exact hm)
  rw [← hlen, hload]; rfl

private theorem bytes_sep_eq_union {inPtr workPtr : BitVec 64} {bs₁ bs₂ : List UInt8} {m : Mem 64}
    (hm : (bytes inPtr bs₁ ⋆ bytes workPtr bs₂) m) :
    m = (bs₁.At inPtr).union (bs₂.At workPtr) := by
  obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
  change bs₁.At inPtr = m1 at h1; change bs₂.At workPtr = m2 at h2
  subst h1 h2; exact hu.symm

private theorem sep_bytes_to_eq_union {inPtr workPtr : BitVec 64} {bs₁ bs₂ : List UInt8}
    {P Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes inPtr bs₁ ⋆ bytes workPtr bs₂ ⋆ P ⋆ Q) m) :
    (Eq ((bs₁.At inPtr).union (bs₂.At workPtr)) ⋆ P ⋆ Q) m := by
  obtain ⟨m12e, mr, hu_r, hdj_r, hm12e, hmr⟩ := sep_iff.mp hm
  obtain ⟨m12, me, hu_e, hdj_e, hm12, hme⟩ := sep_iff.mp hm12e
  have h12 := bytes_sep_eq_union hm12
  exact sep_iff.mpr ⟨m12e, mr, hu_r, hdj_r,
    sep_iff.mpr ⟨_, me, h12 ▸ hu_e, h12 ▸ hdj_e, rfl, hme⟩, hmr⟩

private theorem sep_eq_to_bytes {m m₀ : Mem 64} {P Q R : Mem 64 → Prop}
    (hm : (Eq m₀ ⋆ Q ⋆ R) m) (h0 : P m₀) : (P ⋆ Q ⋆ R) m := by
  rw [sep_assoc, sep_iff] at hm
  rcases hm with ⟨_, b, hu_b, hdj_b, rfl, hb⟩
  have h1 : (P ⋆ (Q ⋆ R)) m := sep_iff.mpr ⟨_, b, hu_b, hdj_b, h0, hb⟩
  rw [← sep_assoc] at h1
  exact h1

private theorem vibesatHostEnv_solve_bytes_region {inPtr workPtr fuel : BitVec 64}
    {cnfBytes workInit : List UInt8}
    (hbuf : DetBuffersOk inPtr workPtr cnfBytes.length workInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr workInit.length) :
    vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (workInit.At workPtr))
      (fun _ m' => (bytes inPtr cnfBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) := by
  have hm_sep : Solver.solveBytesMem inPtr workPtr cnfBytes workInit.length
      ((cnfBytes.At inPtr).union (workInit.At workPtr)) :=
    sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj, rfl,
      ⟨workInit, rfl, rfl⟩⟩
  exact vibesat_solve_bytes_dual_intro hbuf.in_fit hbuf.work_fit (by rw [sep_emp]; exact hm_sep)
    (fun _ _ _ _ _ _ hm' => by rw [sep_emp] at hm'; exact hm')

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
  have hl1' := loadBytes_of_sep_bytes_right hl₁ hbuf₁.work_fit hm₁
  have hl2' := loadBytes_of_sep_bytes_right hl₂ hbuf₂.work_fit hm₂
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
  · rw [beq_iff_eq.mpr h10]; simp only [↓reduceIte, hmod h10]
  · rw [beq_false_of_ne h10]; rfl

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
    have h := Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
    rw [Module.namesNodup, Module.names, hext, List.map_nil, List.append_nil] at h
    exact h
  have hAcycClean : (topoModClean topoMod).checkAcyclic = true := by
    rw [Module.checkAcyclic, Bool.and_eq_true]
    refine ⟨listNodup_iff.mpr
      (by rw [Module.names, topoModClean, List.map_nil, List.append_nil]; exact hnd_g), ?_⟩
    have h2 := (Bool.and_eq_true_iff.mp hacyc).2
    rw [hext, hexits] at h2
    exact h2
  have hnd := vibesat_linked_nodup hnd_g hdisj
  let guestTbl' := filterGuestTbl guestTbl topoMod
  have hGuestChk' : fnsRelocChecked vibesatRelocCfg guestTbl' guestHints topoMod.fns = true :=
    fnsRelocChecked_filterGuestTbl hAcycClean hwf_clean hGuestReloc
  have hops_g : topoMod.opsDet = true :=
    Module.opsDet_of_relocCheck hGuestChk'
  have hg_dom : ∀ g, (guestTbl'.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name :=
    filterGuestTbl_dom guestTbl topoMod
  have hg_disj : ∀ g, (guestTbl'.lookup g).isSome = true →
      g ∉ Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl'.lookup g = some wasmExtRelocSig) := fun g hg =>
    ⟨fun hm => hdisj g (hg_dom g hg) (mem_vibesatHostInlMod_of_hostFns hm),
     fun heq => by
      subst heq
      have hmem_w : "vibesat_wasm_xorgauss" ∈ topoMod.fns.map Fn.name :=
        hnm ▸ List.mem_map_of_mem hfEntry
      dsimp only [guestTbl', filterGuestTbl]
      rw [filterGuestTbl_lookup_of_mem hnd_g hmem_w]
      exact hGuestEntrySig⟩
  let In := { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 }
  let Valid : In → BitVec 64 × BitVec 64 → Prop := fun x p =>
    DetBuffersOk p.1 p.2 x.1.1.length x.1.2.1.length ∧
    DisjointBytes p.1 x.1.1.length p.2 x.1.2.1.length
  let Obs : In → BitVec 64 × BitVec 64 → BitVec 64 × List UInt8 × List UInt8 :=
    fun x p => vibesatSolveObs topoMod x.1.1 x.1.2.1 x.1.2.2 p.1 p.2
  have hcan : ∀ x : In, ∃ p, Valid x p := fun x => DetBuffersOk.exists_canon x.2
  have hinv : ∀ x p₁ p₂, Valid x p₁ → Valid x p₂ → Obs x p₁ = Obs x p₂ := fun x p₁ p₂ h1 h2 =>
    vibesatSolveObs_reloc hv haux hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hnd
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
  have hdj := disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit (by rw [sep_emp]; exact hm)
  rw [bytes_sep_eq_union hm]
  have hfit : cnfBytes.length + workInit.length < 2 ^ 56 := hbuf.total_lt
  let xMask : In := ⟨(cnfBytes, maskKissatScalars workInit, fuel),
    by rw [maskKissatScalars_length]; exact hfit⟩
  obtain ⟨p₀, hp₀⟩ := hcan xMask
  have hobs : vibesatSolveObs topoMod cnfBytes workInit fuel inPtr workPtr =
      F cnfBytes workInit fuel := by
    dsimp only [F]
    simp only [hfit, ↓reduceDIte]
    exact (vibesatSolveObs_reloc (fuel := fuel) hv haux hsub' hacyc hext hexits hwf hnm hmem
      hty hfEntry hnd hops_g hg_dom hg_disj hGuestChk'
      (DetBuffersOk.toFit hbuf) hdj (DetBuffersOk.toFit hp₀.1) hp₀.2
      (kissatScalarBytesEq_mask_self workInit)).trans (hF0 xMask p₀ hp₀)
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length, fuel, ())
  let m₀ := (cnfBytes.At inPtr).union (workInit.At workPtr)
  have hFull := vibesatFullModuleOk hv haux hsub' hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hQ' : vibesatFullEnv topoMod "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args m₀ (fun _ m' => (bytes inPtr cnfBytes ⋆ region workPtr workInit.length) m')
      (fun _ _ _ _ => False) :=
    Or.inr (vibesatHostEnv_solve_bytes_region hbuf hdj)
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨hq, _, _⟩ := detOutcome_spec hFull rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hQ'
  obtain ⟨workOut, hwl, hm_wo⟩ := region_sep_elim (by rw [sep_comm]; exact hq)
  have hm_out : (bytes inPtr cnfBytes ⋆ bytes workPtr workOut)
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).2 := by
    rw [sep_comm]; exact hm_wo
  have hload := loadBytes_of_sep_bytes_right hwl hbuf.work_fit hm_out
  have hr1 : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes args m₀).1.1 =
      (F cnfBytes workInit fuel).1 :=
    congrArg Prod.fst hobs
  refine ⟨Prod.ext hr1 rfl, workOut, hwl, hm_out, ?_, fun h10 => ?_⟩
  · have h22 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs
    dsimp only [vibesatSolveObs] at h22
    rw [hload] at h22
    exact h22 ▸ vibesatScalarBytesEq_mask_self workOut
  · have h21 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs
    dsimp only [vibesatSolveObs] at h21
    rw [hload, beq_iff_eq.mpr (hr1.trans h10)] at h21
    exact h21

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
  have hnd := vibesat_linked_nodup (topoMod_nodup_of_certScc guestCert) hdisj
  have hFull := vibesatFullModuleOk (topoMod := topoModClean topoMod)
    hv haux hsub' hAcycClean rfl rfl hwf hnm hmem hty hfEntry hnd
  refine ⟨F, fun h k_g k_h hc_g hc_h hu cnfBytes workInit fuel cnfPtr workPtr hbuf
      s ra R ha hra hsp hmemPre => ?_⟩
  have hguest := vibesat_guest_wasmExtern_fnSpec_orRun hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hops_g guestCert hacyc hble hmax h32 h64 h k_g hc_g hu
  have hfnSpec := (vibesat_hostCert_solve_bytes_fnSpec_orRun hsub' hnd hops_g hFull
    hostCert h k_h hc_h hu h32 h64 hguest).2
  let m₀ := (cnfBytes.At cnfPtr).union (workInit.At workPtr)
  have hm_eq := sep_bytes_to_eq_union hmemPre
  have hdj := disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit
    (by rw [sep_assoc] at hmemPre; exact hmemPre)
  have hm₀_sep : (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit) m₀ :=
    sep_iff.mpr ⟨_, _, rfl, bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj, rfl, rfl⟩
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 workInit.length, fuel, ())
  have hQ := vibesatHostEnv_solve_bytes_region (fuel := fuel) hbuf hdj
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
  exact ⟨hpc, hr_ir ▸ hrets, hrest, workOut, hwl, hmod_ir, hsc_ir,
    sep_eq_to_bytes hmemPost hm_wo⟩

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