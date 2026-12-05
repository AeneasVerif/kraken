/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.All
public import LeanQbe.T.Examples.Vibesat.DetReloc.Cfg
public import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.FlatLemmas

/-!
# Sharded 5-Region Relocation Checking for Vibesat (`Vibesat.DetReloc.Check`)

Reuses `415/416` Kissat leaf functions with ZERO extra `t_kernel_rfl` work via
`Kissat.DetReloc.kissat_calleeRelocChecked_extendRegions` (`RelocExtend.lean`) and
`Fn.relocCheckEntry_extendRegions`, and runs `t_kernel_rfl` on ONLY the `22` Vibesat-only
functions (`18` `XorGaussWasm` + `3` `Vibesat.Src.Search` phase fns + `1` `vibesat_solve_bytes_wasm`
entry wrapper).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src

@[expose] public section

/-- All `21` new Vibesat host phase functions (`18` `XorGaussWasm` + `3` `Search`). -/
def vibesatHostNewPhaseFns : List Fn :=
  XorGaussWasm.fns ++ Vibesat.Src.Search.fns.take 3

/-- Top-level `.hdr`-only entry wrapper `vibesat_solve_bytes_wasm`. -/
abbrev fnVibesatSolveBytesWasm : Fn := Vibesat.Src.Search.fns[3]

/-- Top-level Wasm-carving entry function `vibesat_solve_bytes`. -/
abbrev fnVibesatSolveBytes : Fn := Vibesat.Src.Search.fns[4]

/-- Minimal block hints for the `21` Vibesat-only host phase functions. -/
def vibesatHostNewHints : Sym → BlockHints
  | _ => .empty

/-- Combined `SigLookup` over a caller-supplied lowered Wasm guest table `guestTbl` and
`vibesatHostPhaseTbl` (`vibesatHostPhaseTbl` takes precedence on host functions and
`vibesat_wasm_xorgauss`). -/
def kissatSearch3Names : List Sym :=
  ["kissat_preprocess", "kissat_simplify", "kissat_search"]

def kissat40PhaseTbl : SigTable :=
  kissatPhaseTbl.filter fun p => !kissatSearch3Names.contains p.1

def vibesatHostPhaseTbl : SigTable :=
  vibesatNewPhaseTbl ++ kissat40PhaseTbl

def vibesatFullSigs (guestTbl : SigTable) : SigLookup :=
  fun f => (vibesatHostPhaseTbl.lookup f).or (guestTbl.lookup f)

end

public section

theorem vibesatRelocCfg_fieldRangesScalar : vibesatRelocCfg.fieldRangesScalar = true := rfl

private theorem vibesatNewPhaseTbl_length : vibesatNewPhaseTbl.length = 22 := rfl

private theorem vibesat_xorGauss_relocChecked :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      XorGaussWasm.fns = true := by
  t_kernel_rfl

private theorem vibesat_search3_relocChecked :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      (Vibesat.Src.Search.fns.take 3) = true := by
  t_kernel_rfl

/-- All `21` Vibesat-only host phase functions pass `fnsRelocChecked` in `vibesatRelocCfg`. -/
theorem vibesatHostNew_relocChecked :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      vibesatHostNewPhaseFns = true :=
  fnsRelocChecked_append vibesat_xorGauss_relocChecked vibesat_search3_relocChecked

/-- Entry wrapper `vibesat_solve_bytes_wasm` passes `.hdr`-only `relocCheckEntry`. -/
theorem vibesat_solve_bytes_wasm_relocCheckEntry :
    fnVibesatSolveBytesWasm.relocCheckEntry vibesatRelocCfg vibesatEntryTbl.lookup .empty
      vibesatSolveBytesWasmSig = true := by
  t_kernel_rfl

/-! ## Soundness-Preserving `sigs` Monotonicity & Composed `CalleeRelocChecked` -/

mutual
private theorem relocCheckFlatAux_sigs_mono {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    (hmono : ∀ g sig, sigs₁ g = some sig → sigs₂ g = some sig)
    {hints : BlockHints} {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hid hid' : Nat}
    {hdrOnly : Bool} :
    (tf : TFlat rs) →
    relocCheckFlatAux cfg sigs₁ hints retKinds ls nv env hid tf hdrOnly = some hid' →
    relocCheckFlatAux cfg sigs₂ hints retKinds ls nv env hid tf hdrOnly = some hid'
  | .let_ _ k, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases ho : checkOp cfg nv env _ with
    | none => rw [ho] at h; cases h
    | some vis =>
      rw [ho] at h; dsimp only at h ⊢
      split at h
      · next hl => simp only [hl, ↓reduceIte]; exact relocCheckFlatAux_sigs_mono hmono k h
      · cases h
  | .load t a k, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hai : argInfo nv env i64 a with
    | none => simp [hai] at h
    | some ai =>
      simp only [hai] at h ⊢
      cases hdrOnly with
      | true =>
        cases hld : checkLoadAddrHdr cfg t ai.kind with
        | none => rw [hld] at h; cases h
        | some _ => rw [hld] at h; exact relocCheckFlatAux_sigs_mono hmono k h
      | false =>
        cases hld : checkLoadAddr cfg t ai.kind with
        | none => rw [hld] at h; cases h
        | some _ => rw [hld] at h; exact relocCheckFlatAux_sigs_mono hmono k h
  | .store (t := t) v a k, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hvi : argInfo nv env t v with
    | none => simp [hvi] at h
    | some vi =>
      cases hai : argInfo nv env i64 a with
      | none => simp [hvi, hai] at h
      | some ai =>
        simp only [hvi, hai] at h ⊢
        cases hdrOnly with
        | true =>
          cases hst : checkStoreAddrHdr cfg t vi.kind ai.kind with
          | false => rw [hst] at h; cases h
          | true => rw [hst] at h; exact relocCheckFlatAux_sigs_mono hmono k h
        | false =>
          cases hst : checkStoreAddr cfg t vi.kind ai.kind with
          | none => rw [hst] at h; cases h
          | some _ => rw [hst] at h; exact relocCheckFlatAux_sigs_mono hmono k h
  | .call f (as := _) (bs := _) _ k, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hsig : sigs₁ f with
    | none => rw [hsig] at h; cases h
    | some sig =>
      rw [hsig] at h; rw [hmono f sig hsig]
      dsimp only at h ⊢
      split at h
      · next hc => simp only [hc, ↓reduceIte]; exact relocCheckFlatAux_sigs_mono hmono k h
      · cases h
  | .jnz _ t e, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hci : argInfo _ _ _ _ with
    | none => simp [hci] at h
    | some ci =>
      simp only [hci] at h ⊢
      split at h
      · next hsc =>
        simp only [hsc, ↓reduceIte]
        cases hkb : ci.knownBool with
        | some b =>
          rw [hkb] at h
          cases b with
          | false =>
            dsimp only at h ⊢
            split at h
            · next hd => simp only [hd, ↓reduceIte]; exact relocCheckFlatAux_sigs_mono hmono e h
            · cases h
          | true =>
            dsimp only at h ⊢
            split at h
            · next hd => simp only [hd, ↓reduceIte]; exact relocCheckFlatAux_sigs_mono hmono t h
            · cases h
        | none =>
          rw [hkb] at h
          cases ht : relocCheckFlatAux cfg sigs₁ hints retKinds ls nv _ hid t hdrOnly with
          | none => rw [ht] at h; cases h
          | some hid1 =>
            rw [ht] at h
            rw [relocCheckFlatAux_sigs_mono hmono t ht]
            exact relocCheckFlatAux_sigs_mono hmono e h
      · cases h
  | .jump _ _, h => h
  | .ret _, h => h
  | .exit _ _, h => h
  | .hlt, h => h
  | .group (sig := sg) bodies k, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hps : pushLabelSpecs hints sg hid [] with
    | none => rw [hps] at h; cases h
    | some frame =>
      rw [hps] at h; dsimp only at h ⊢
      cases hb : relocCheckBlocksAux cfg sigs₁ hints retKinds (frame :: ls) nv env
          hid (hid + sg.length) bodies hdrOnly with
      | none => rw [hb] at h; cases h
      | some hid2 =>
        rw [hb] at h
        rw [relocCheckBlocksAux_sigs_mono hmono bodies hb]
        exact relocCheckFlatAux_sigs_mono hmono k h

private theorem relocCheckBlocksAux_sigs_mono {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    (hmono : ∀ g sig, sigs₁ g = some sig → sigs₂ g = some sig)
    {hints : BlockHints} {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hintId curHid hid' : Nat}
    {hdrOnly : Bool} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    relocCheckBlocksAux cfg sigs₁ hints retKinds ls nv env hintId curHid bs hdrOnly = some hid' →
    relocCheckBlocksAux cfg sigs₂ hints retKinds ls nv env hintId curHid bs hdrOnly = some hid'
  | [], .nil, h => h
  | ts :: _, .cons b bs, h => by
    unfold relocCheckBlocksAux at h ⊢
    cases hfind : hints.find? hintId <;> simp only [hfind] at h ⊢
    · split at h
      · next hl =>
        simp only [hl, ↓reduceIte]
        cases hb : relocCheckFlatAux cfg sigs₁ hints retKinds ls (nv + ts.length)
            (insertRKinds env nv (ts.map fun _ => .scal .any)) curHid b hdrOnly with
        | none => rw [hb] at h; cases h
        | some nextHid =>
          rw [hb] at h
          rw [relocCheckFlatAux_sigs_mono hmono b hb]
          exact relocCheckBlocksAux_sigs_mono hmono bs h
      · cases h
    · split at h
      · next hl =>
        simp only [hl, ↓reduceIte]
        cases hb : relocCheckFlatAux cfg sigs₁ hints retKinds ls (nv + ts.length)
            (insertRKinds env nv _) curHid b hdrOnly with
        | none => rw [hb] at h; cases h
        | some nextHid =>
          rw [hb] at h
          rw [relocCheckFlatAux_sigs_mono hmono b hb]
          exact relocCheckBlocksAux_sigs_mono hmono bs h
      · cases h
end

theorem Func.relocCheck_sigs_mono {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    (hmono : ∀ g sig, sigs₁ g = some sig → sigs₂ g = some sig)
    {hints : BlockHints} {as rs : List Ty} {sig : RelocSig}
    {f : Func as rs} (h : f.relocCheck cfg sigs₁ hints sig = true) :
    f.relocCheck cfg sigs₂ hints sig = true := by
  dsimp only [Func.relocCheck, relocCheckFlat] at h ⊢
  split at h
  · next hc =>
    simp only [hc, ↓reduceIte]
    rcases Option.isSome_iff_exists.mp h with ⟨hid', haux⟩
    rw [relocCheckFlatAux_sigs_mono hmono (reifyFunc f) haux]; rfl
  · cases h

private theorem list_lookup_append (t1 t2 : List (Sym × RelocSig)) (k : Sym) :
    List.lookup k (t1 ++ t2) = (List.lookup k t1).or (List.lookup k t2) := by
  induction t1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nm, sg⟩
    dsimp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact ih

private theorem sigTable_lookup_eq_list_lookup (t : SigTable) (k : Sym) :
    t.lookup k = List.lookup k t := by
  induction t with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nm, sg⟩
    dsimp only [SigTable.lookup, List.lookup]
    by_cases heq : nm = k
    · subst heq; simp
    · have h1 : (nm == k) = false := beq_false_of_ne heq
      have h2 : (k == nm) = false := beq_false_of_ne (Ne.symm heq)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

private theorem sigTable_lookup_append (t1 t2 : SigTable) (k : Sym) :
    (t1 ++ t2).lookup k = (t1.lookup k).or (t2.lookup k) := by
  rw [sigTable_lookup_eq_list_lookup, sigTable_lookup_eq_list_lookup,
    sigTable_lookup_eq_list_lookup]
  exact list_lookup_append t1 t2 k

private theorem mem_fst_of_list_lookup :
    ∀ {t : List (Sym × RelocSig)} {k : Sym} {s : RelocSig},
      List.lookup k t = some s → k ∈ t.map Prod.fst
  | [], _, _, h => by cases h
  | (nm, sg) :: tl, k, s, h => by
    dsimp only [List.lookup] at h
    split at h
    · next hnm => simp only [beq_iff_eq] at hnm; simp [hnm]
    · simp only [List.map_cons, List.mem_cons]
      exact .inr (mem_fst_of_list_lookup h)

private theorem mem_fst_of_sigTable_lookup {t : SigTable} {k : Sym} {s : RelocSig}
    (h : t.lookup k = some s) : k ∈ t.map Prod.fst := by
  rw [sigTable_lookup_eq_list_lookup] at h
  exact mem_fst_of_list_lookup h

private theorem list_lookup_filter_fst {α : Type} (p : Sym → Bool) :
    ∀ (t : List (Sym × α)) (k : Sym), p k = true →
      List.lookup k (t.filter fun q => p q.1) = List.lookup k t
  | [], _, _ => rfl
  | (nm, v) :: tl, k, hk => by
    dsimp only [List.filter]
    by_cases hnm : nm = k
    · subst hnm; simp only [hk, List.lookup, beq_self_eq_true]
    · have hbeq : (k == nm) = false := beq_false_of_ne (Ne.symm hnm)
      cases hp : p nm with
      | false =>
        rw [list_lookup_filter_fst p tl k hk]
        simp only [List.lookup, hbeq]
      | true =>
        simp only [List.lookup, hbeq]
        exact list_lookup_filter_fst p tl k hk

private theorem sigTable_lookup_filter_fst (p : Sym → Bool) (t : SigTable) (k : Sym)
    (hk : p k = true) :
    SigTable.lookup (List.filter (fun q => p q.1) t) k = t.lookup k := by
  rw [sigTable_lookup_eq_list_lookup (List.filter (fun q => p q.1) t),
    sigTable_lookup_eq_list_lookup t]
  exact list_lookup_filter_fst p t k hk

mutual
@[expose] public def tflatCallsPred (keep : Sym → Bool) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .load _ _ k | .store _ _ k => tflatCallsPred keep k
  | .call f _ _ k => keep f && tflatCallsPred keep k
  | .jnz _ t e => tflatCallsPred keep t && tflatCallsPred keep e
  | .jump _ _ | .ret _ | .hlt | .exit _ _ => true
  | .group bodies k => tblocksCallsPred keep bodies && tflatCallsPred keep k

@[expose] public def tblocksCallsPred (keep : Sym → Bool) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatCallsPred keep b && tblocksCallsPred keep bs
end

mutual
private theorem relocCheckFlatAux_sigs_mono_pred {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    {keep : Sym → Bool} (hmono : ∀ g sig, keep g = true → sigs₁ g = some sig → sigs₂ g = some sig)
    {hints : BlockHints} {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hid hid' : Nat}
    {hdrOnly : Bool} :
    (tf : TFlat rs) → tflatCallsPred keep tf = true →
    relocCheckFlatAux cfg sigs₁ hints retKinds ls nv env hid tf hdrOnly = some hid' →
    relocCheckFlatAux cfg sigs₂ hints retKinds ls nv env hid tf hdrOnly = some hid'
  | .let_ _ k, hn, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases ho : checkOp cfg nv env _ with
    | none => rw [ho] at h; cases h
    | some vis =>
      rw [ho] at h; dsimp only at h ⊢
      split at h
      · next hl =>
        simp only [hl, ↓reduceIte]
        exact relocCheckFlatAux_sigs_mono_pred hmono k hn h
      · cases h
  | .load t a k, hn, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hai : argInfo nv env i64 a with
    | none => simp [hai] at h
    | some ai =>
      simp only [hai] at h ⊢
      cases hdrOnly with
      | true =>
        cases hld : checkLoadAddrHdr cfg t ai.kind with
        | none => rw [hld] at h; cases h
        | some _ => rw [hld] at h; exact relocCheckFlatAux_sigs_mono_pred hmono k hn h
      | false =>
        cases hld : checkLoadAddr cfg t ai.kind with
        | none => rw [hld] at h; cases h
        | some _ => rw [hld] at h; exact relocCheckFlatAux_sigs_mono_pred hmono k hn h
  | .store (t := t) v a k, hn, h => by
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hvi : argInfo nv env t v with
    | none => simp [hvi] at h
    | some vi =>
      cases hai : argInfo nv env i64 a with
      | none => simp [hvi, hai] at h
      | some ai =>
        simp only [hvi, hai] at h ⊢
        cases hdrOnly with
        | true =>
          cases hst : checkStoreAddrHdr cfg t vi.kind ai.kind with
          | false => rw [hst] at h; cases h
          | true => rw [hst] at h; exact relocCheckFlatAux_sigs_mono_pred hmono k hn h
        | false =>
          cases hst : checkStoreAddr cfg t vi.kind ai.kind with
          | none => rw [hst] at h; cases h
          | some _ => rw [hst] at h; exact relocCheckFlatAux_sigs_mono_pred hmono k hn h
  | .call f (as := _) (bs := _) _ k, hn, h => by
    simp only [tflatCallsPred, Bool.and_eq_true] at hn
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hsig : sigs₁ f with
    | none => rw [hsig] at h; cases h
    | some sig =>
      rw [hsig] at h; rw [hmono f sig hn.1 hsig]
      dsimp only at h ⊢
      split at h
      · next hc =>
        simp only [hc, ↓reduceIte]
        exact relocCheckFlatAux_sigs_mono_pred hmono k hn.2 h
      · cases h
  | .jnz _ t e, hn, h => by
    simp only [tflatCallsPred, Bool.and_eq_true] at hn
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hci : argInfo _ _ _ _ with
    | none => simp [hci] at h
    | some ci =>
      simp only [hci] at h ⊢
      split at h
      · next hsc =>
        simp only [hsc, ↓reduceIte]
        cases hkb : ci.knownBool with
        | some b =>
          rw [hkb] at h
          cases b with
          | false =>
            dsimp only at h ⊢
            split at h
            · next hd =>
              simp only [hd, ↓reduceIte]
              exact relocCheckFlatAux_sigs_mono_pred hmono e hn.2 h
            · cases h
          | true =>
            dsimp only at h ⊢
            split at h
            · next hd =>
              simp only [hd, ↓reduceIte]
              exact relocCheckFlatAux_sigs_mono_pred hmono t hn.1 h
            · cases h
        | none =>
          rw [hkb] at h
          cases ht : relocCheckFlatAux cfg sigs₁ hints retKinds ls nv _ hid t hdrOnly with
          | none => rw [ht] at h; cases h
          | some hid1 =>
            rw [ht] at h
            rw [relocCheckFlatAux_sigs_mono_pred hmono t hn.1 ht]
            exact relocCheckFlatAux_sigs_mono_pred hmono e hn.2 h
      · cases h
  | .jump _ _, _, h | .ret _, _, h | .exit _ _, _, h | .hlt, _, h => h
  | .group (sig := sg) bodies k, hn, h => by
    simp only [tflatCallsPred, Bool.and_eq_true] at hn
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hps : pushLabelSpecs hints sg hid [] with
    | none => rw [hps] at h; cases h
    | some frame =>
      rw [hps] at h; dsimp only at h ⊢
      cases hb : relocCheckBlocksAux cfg sigs₁ hints retKinds (frame :: ls) nv env
          hid (hid + sg.length) bodies hdrOnly with
      | none => rw [hb] at h; cases h
      | some hid2 =>
        rw [hb] at h
        rw [relocCheckBlocksAux_sigs_mono_pred hmono bodies hn.1 hb]
        exact relocCheckFlatAux_sigs_mono_pred hmono k hn.2 h

private theorem relocCheckBlocksAux_sigs_mono_pred {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    {keep : Sym → Bool} (hmono : ∀ g sig, keep g = true → sigs₁ g = some sig → sigs₂ g = some sig)
    {hints : BlockHints} {retKinds : List RKind} {rs : List Ty}
    {ls : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} {hintId curHid hid' : Nat}
    {hdrOnly : Bool} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → tblocksCallsPred keep bs = true →
    relocCheckBlocksAux cfg sigs₁ hints retKinds ls nv env hintId curHid bs hdrOnly = some hid' →
    relocCheckBlocksAux cfg sigs₂ hints retKinds ls nv env hintId curHid bs hdrOnly = some hid'
  | [], .nil, _, h => h
  | ts :: _, .cons b bs, hn, h => by
    simp only [tblocksCallsPred, Bool.and_eq_true] at hn
    unfold relocCheckBlocksAux at h ⊢
    cases hfind : hints.find? hintId <;> simp only [hfind] at h ⊢
    · split at h
      · next hl =>
        simp only [hl, ↓reduceIte]
        cases hb : relocCheckFlatAux cfg sigs₁ hints retKinds ls (nv + ts.length)
            (insertRKinds env nv (ts.map fun _ => .scal .any)) curHid b hdrOnly with
        | none => rw [hb] at h; cases h
        | some nextHid =>
          rw [hb] at h
          rw [relocCheckFlatAux_sigs_mono_pred hmono b hn.1 hb]
          exact relocCheckBlocksAux_sigs_mono_pred hmono bs hn.2 h
      · cases h
    · split at h
      · next hl =>
        simp only [hl, ↓reduceIte]
        cases hb : relocCheckFlatAux cfg sigs₁ hints retKinds ls (nv + ts.length)
            (insertRKinds env nv _) curHid b hdrOnly with
        | none => rw [hb] at h; cases h
        | some nextHid =>
          rw [hb] at h
          rw [relocCheckFlatAux_sigs_mono_pred hmono b hn.1 hb]
          exact relocCheckBlocksAux_sigs_mono_pred hmono bs hn.2 h
      · cases h
end

public theorem func_relocCheck_sigs_mono_pred {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    {keep : Sym → Bool} (hmono : ∀ g sig, keep g = true → sigs₁ g = some sig → sigs₂ g = some sig)
    {hints : BlockHints} {as rs : List Ty} {sig : RelocSig}
    {f : Func as rs} (hn : tflatCallsPred keep (reifyFunc f) = true)
    (h : f.relocCheck cfg sigs₁ hints sig = true) :
    f.relocCheck cfg sigs₂ hints sig = true := by
  dsimp only [Func.relocCheck, relocCheckFlat] at h ⊢
  split at h
  · next hc =>
    simp only [hc, ↓reduceIte]
    rcases Option.isSome_iff_exists.mp h with ⟨hid', haux⟩
    rw [relocCheckFlatAux_sigs_mono_pred hmono (reifyFunc f) hn haux]; rfl
  · cases h

private theorem kissat40PhaseTbl_names_host :
    (kissat40PhaseTbl.map Prod.fst).all (fun k =>
      (Vibesat.Src.Full.vibesatHostFns.map Fn.name).contains k) = true := by
  t_kernel_rfl

private theorem kissatPhaseTbl_sub_vibesatHost :
    ∀ g sig, (!kissatSearch3Names.contains g) = true →
      kissatPhaseTbl.lookup g = some sig → vibesatHostPhaseTbl.lookup g = some sig := by
  have hdisj : (vibesatNewPhaseTbl.map Prod.fst).all
      (fun k => (kissatPhaseTbl.lookup k).isNone) = true := by t_kernel_rfl
  intro g sig hg_not hg
  change (vibesatNewPhaseTbl ++ kissat40PhaseTbl).lookup g = some sig
  rw [sigTable_lookup_append]
  cases hlk : vibesatNewPhaseTbl.lookup g with
  | none =>
    rw [Option.none_or, kissat40PhaseTbl]
    exact (sigTable_lookup_filter_fst (fun q => !kissatSearch3Names.contains q)
      kissatPhaseTbl g hg_not).trans hg
  | some s =>
    have hmem : g ∈ vibesatNewPhaseTbl.map Prod.fst := mem_fst_of_sigTable_lookup hlk
    have hnone := List.all_eq_true.mp hdisj g hmem
    simp [hg] at hnone

private theorem vibesatHostPhaseTbl_mem_host_or_wasm :
    ∀ g sig, vibesatHostPhaseTbl.lookup g = some sig →
      g ∈ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∨ g = "vibesat_wasm_xorgauss" := by
  have hnew : (vibesatNewPhaseTbl.map Prod.fst).all (fun k =>
      k == "vibesat_wasm_xorgauss" ||
        (Vibesat.Src.Full.vibesatHostFns.map Fn.name).contains k) = true := by
    t_kernel_rfl
  intro g sig hlk
  change (vibesatNewPhaseTbl ++ kissat40PhaseTbl).lookup g = some sig at hlk
  rw [sigTable_lookup_append] at hlk
  cases h1 : vibesatNewPhaseTbl.lookup g with
  | some _ =>
    have hb := List.all_eq_true.mp hnew g (mem_fst_of_sigTable_lookup h1)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hb
    exact hb.symm
  | none =>
    rw [h1, Option.none_or] at hlk
    have hb := List.all_eq_true.mp kissat40PhaseTbl_names_host g (mem_fst_of_sigTable_lookup hlk)
    exact .inl (by simpa using hb)

private theorem fullSigs_mono_host (guestTbl : SigTable) :
    ∀ g sig, vibesatHostPhaseTbl.lookup g = some sig → vibesatFullSigs guestTbl g = some sig := by
  intro g sig hg
  simp only [vibesatFullSigs, hg, Option.some_or]

private theorem fullSigs_mono_kissat (guestTbl : SigTable) :
    ∀ g sig, (!kissatSearch3Names.contains g) = true →
      kissatPhaseTbl.lookup g = some sig → vibesatFullSigs guestTbl g = some sig :=
  fun g sig hnot hg =>
    fullSigs_mono_host guestTbl g sig (kissatPhaseTbl_sub_vibesatHost g sig hnot hg)

private theorem fullSigs_mono_guest {guestTbl : SigTable}
    (hdisj : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig)) :
    ∀ g sig, guestTbl.lookup g = some sig → vibesatFullSigs guestTbl g = some sig := by
  intro g sig hg
  dsimp only [vibesatFullSigs]
  cases hb : vibesatHostPhaseTbl.lookup g with
  | none => rw [Option.none_or]; exact hg
  | some sb =>
    obtain ⟨hnh, hwg⟩ := hdisj g (by rw [hg]; rfl)
    rcases vibesatHostPhaseTbl_mem_host_or_wasm g sb hb with hm | rfl
    · exact absurd hm hnh
    · have hb_eq : vibesatHostPhaseTbl.lookup "vibesat_wasm_xorgauss" =
          some wasmExtRelocSig := rfl
      rw [hb_eq, Option.some.injEq] at hb
      have hwg' := hwg rfl
      rw [hg, Option.some.injEq] at hwg'
      rw [Option.some_or, ← hb, hwg']

@[expose] public def kissat40Fns : List Fn :=
  Kissat.Src.Float64.fns ++ Kissat.Src.Dimacs.fns ++ Kissat.Src.Limits.fns ++
  Kissat.Src.Arena.fns ++ Kissat.Src.Watch.fns ++ Kissat.Src.Heap.fns ++
  Kissat.Src.Backtrack.fns ++ Kissat.Src.Clause.fns ++ Kissat.Src.Tiers.fns ++
  Kissat.Src.Bump.fns ++ Kissat.Src.Internal.fns ++ Kissat.Src.PropSearch.fns ++
  Kissat.Src.Parse.fns ++ Kissat.Src.Collect.fns ++ Kissat.Src.Compact.fns ++
  Kissat.Src.Reduce.fns ++ Kissat.Src.Deduce.fns ++ Kissat.Src.Minimize.fns ++
  Kissat.Src.Learn.fns ++ Kissat.Src.Analyze.fns ++ Kissat.Src.Decide.fns ++
  Kissat.Src.Restart.fns ++ Kissat.Src.Extend.fns ++ Kissat.Src.Lucky.fns ++
  Kissat.Src.Vivify.fns ++ Kissat.Src.Backbone.fns ++ Kissat.Src.Transitive.fns ++
  Kissat.Src.Substitute.fns ++ Kissat.Src.Dense.fns ++ Kissat.Src.Congruence.fns ++
  Kissat.Src.Kitten.fns ++ Kissat.Src.Sweep.fns ++ Kissat.Src.Forward.fns ++
  Kissat.Src.Gates.fns ++ Kissat.Src.Definition.fns ++ Kissat.Src.Eliminate.fns ++
  Kissat.Src.Factor.fns ++ Kissat.Src.Reorder.fns ++ Kissat.Src.Probe.fns ++
  Kissat.Src.Walk.fns

theorem vibesatHostFns_split :
    Vibesat.Src.Full.vibesatHostFns =
      kissat40Fns ++ (XorGaussWasm.fns ++ Vibesat.Src.Search.fns) := by
  simp only [Vibesat.Src.Full.vibesatHostFns, kissat40Fns, List.append_assoc]

theorem kissat40Fns_sub_kissat {fn : Fn} (h : fn ∈ kissat40Fns) :
    fn ∈ Kissat.Src.Full.kissatModule.fns := by
  change fn ∈ Kissat.Src.Full.kissatFns
  have heq : Kissat.Src.Full.kissatFns = kissat40Fns ++ Kissat.Src.Search.fns := by
    simp only [Kissat.Src.Full.kissatFns, kissat40Fns, List.append_assoc]
  rw [heq]
  exact List.mem_append_left _ h

private theorem kissat40_noSearch3 :
    (kissat40Fns.all fun fn =>
      tflatCallsPred (fun g => !kissatSearch3Names.contains g) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

/-- Composed `CalleeRelocChecked` for ANY closed linked `M_full = { fns := topoMod.fns ++
vibesatHostFns, externs := [], exits := [] }` whose guest passes decidable `fnsRelocChecked`,
reusing all `411` Kissat leaf phase functions via `extendRegions` (`0` Kissat re-checking). -/
theorem vibesat_calleeRelocChecked
    {topoMod : Module} {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hnd_k : Kissat.Src.Full.kissatModule.namesNodup)
    (hnd : ((topoMod.fns ++ Vibesat.Src.Full.vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true) :
    CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      { fns := topoMod.fns ++ Vibesat.Src.Full.vibesatHostFns, externs := [], exits := [] } := by
  let M_full : Module :=
    { fns := topoMod.fns ++ Vibesat.Src.Full.vibesatHostFns, externs := [], exits := [] }
  have hk_ext := kissat_calleeRelocChecked_extendRegions vibesatExtraRegions
  have hdisj_k40 : (kissat40Fns.map Fn.name).all
      (fun n => (vibesatNewPhaseTbl.lookup n).isNone) = true := by t_kernel_rfl
  have hnoS3_k40 : (kissat40Fns.map Fn.name).all
      (fun n => !kissatSearch3Names.contains n) = true := by t_kernel_rfl
  have hnone_e1 : (vibesatHostPhaseTbl.lookup fnVibesatSolveBytesWasm.name).isNone = true := by
    t_kernel_rfl
  have hnone_e2 : (vibesatHostPhaseTbl.lookup fnVibesatSolveBytes.name).isNone = true := by
    t_kernel_rfl
  have hnd_disj : ∀ fn ∈ Vibesat.Src.Full.vibesatHostFns,
      guestTbl.lookup fn.name = none := by
    intro fn hfn
    cases hgk : guestTbl.lookup fn.name with
    | none => rfl
    | some sg =>
      have hg_mem := hg_tbl_dom fn.name (by rw [hgk]; rfl)
      have hh_mem : fn.name ∈ Vibesat.Src.Full.vibesatHostFns.map Fn.name :=
        List.mem_map_of_mem hfn
      rw [List.map_append, List.nodup_append] at hnd
      exact absurd rfl (hnd.2.2 fn.name hg_mem fn.name hh_mem)
  intro f as bs body sig hlook hsig
  dsimp only [lookupFn] at hlook
  cases hfind : M_full.fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as &&
      Ty.listBeq fn.rs bs) with
  | none => rw [hfind] at hlook; cases hlook
  | some fn =>
    rw [hfind] at hlook; dsimp only at hlook
    have hmem : fn ∈ M_full.fns := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases hpred with ⟨⟨hname, _⟩, _⟩
    cases h1 : listTyDecEq fn.as as with
    | isFalse _ => rw [h1] at hlook; cases hlook
    | isTrue heq1 =>
      cases h2 : listTyDecEq fn.rs bs with
      | isFalse _ => rw [h1, h2] at hlook; cases hlook
      | isTrue heq2 =>
        rw [h1, h2] at hlook; cases hlook
        subst heq1; subst heq2; subst hname
        rcases List.mem_append.mp hmem with hmem_g | hmem_h
        · have hall := List.all_eq_true.mp hGuestChk fn hmem_g
          dsimp only [Fn.relocCheckTbl, Fn.relocCheck] at hall
          have hsig_g : guestTbl.lookup fn.name = some sig := by
            dsimp only [vibesatFullSigs] at hsig
            cases hbase : vibesatHostPhaseTbl.lookup fn.name with
            | none => rw [hbase, Option.none_or] at hsig; exact hsig
            | some sb =>
              rw [hbase, Option.some_or, Option.some.injEq] at hsig; subst hsig
              cases hg_cur : guestTbl.lookup fn.name with
              | none => rw [hg_cur] at hall; cases hall
              | some sg =>
                obtain ⟨hnh, hwg⟩ := hg_disj_tbl fn.name (by rw [hg_cur]; rfl)
                rcases vibesatHostPhaseTbl_mem_host_or_wasm fn.name sb hbase with hm | heqg
                · exact absurd hm hnh
                · rw [heqg] at hbase
                  have hb_eq : vibesatHostPhaseTbl.lookup "vibesat_wasm_xorgauss" =
                      some wasmExtRelocSig := rfl
                  rw [hb_eq, Option.some.injEq] at hbase
                  have hwg' := hwg heqg
                  rw [hwg', Option.some.injEq] at hg_cur
                  rw [← hg_cur, ← hbase]
          rw [hsig_g] at hall
          exact ⟨guestHints fn.name,
            Func.relocCheck_sigs_mono (fullSigs_mono_guest hg_disj_tbl) hall⟩
        · have hgn := hnd_disj fn hmem_h
          have hsig_base : vibesatHostPhaseTbl.lookup fn.name = some sig := by
            dsimp only [vibesatFullSigs] at hsig
            rw [hgn, Option.or_none] at hsig
            exact hsig
          rw [vibesatHostFns_split] at hmem_h
          rcases List.mem_append.mp hmem_h with h40 | htail
          · have hmem_kissat : fn ∈ Kissat.Src.Full.kissatModule.fns := kissat40Fns_sub_kissat h40
            have hnot_new : vibesatNewPhaseTbl.lookup fn.name = none := by
              have hb := List.all_eq_true.mp hdisj_k40 fn.name (List.mem_map_of_mem h40)
              cases hlk : vibesatNewPhaseTbl.lookup fn.name <;> simp_all
            have hnot_s3 : (!kissatSearch3Names.contains fn.name) = true :=
              List.all_eq_true.mp hnoS3_k40 fn.name (List.mem_map_of_mem h40)
            have hsig_k : kissatPhaseTbl.lookup fn.name = some sig := by
              change (vibesatNewPhaseTbl ++ kissat40PhaseTbl).lookup fn.name = some sig
                at hsig_base
              rw [sigTable_lookup_append, hnot_new, Option.none_or, kissat40PhaseTbl,
                sigTable_lookup_filter_fst (fun q => !kissatSearch3Names.contains q)
                  kissatPhaseTbl fn.name hnot_s3] at hsig_base
              exact hsig_base
            have hlook_k : lookupFn Kissat.Src.Full.kissatModule fn.name fn.as fn.rs =
                some fn.body :=
              lookupFn_of_mem hnd_k hmem_kissat
            obtain ⟨hints, hchk⟩ := hk_ext fn.name fn.as fn.rs fn.body sig hlook_k hsig_k
            have hn_s3 := List.all_eq_true.mp kissat40_noSearch3 fn h40
            exact ⟨hints, func_relocCheck_sigs_mono_pred
              (fullSigs_mono_kissat guestTbl) hn_s3 hchk⟩
          · have htail_mem : fn ∈ vibesatHostNewPhaseFns := by
              rcases List.mem_append.mp htail with hxg | hsr
              · exact List.mem_append_left _ hxg
              · have hsplit_sr : Vibesat.Src.Search.fns =
                    Vibesat.Src.Search.fns.take 3 ++
                      [fnVibesatSolveBytesWasm, fnVibesatSolveBytes] := rfl
                rw [hsplit_sr] at hsr
                rcases List.mem_append.mp hsr with h3 | h2
                · exact List.mem_append_right _ h3
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl
                  · have := hnone_e1; rw [hsig_base] at this; cases this
                  · have := hnone_e2; rw [hsig_base] at this; cases this
            have hall := List.all_eq_true.mp vibesatHostNew_relocChecked fn htail_mem
            dsimp only [Fn.relocCheckTbl, Fn.relocCheck] at hall
            rw [hsig_base] at hall
            exact ⟨vibesatHostNewHints fn.name,
              Func.relocCheck_sigs_mono (fullSigs_mono_host guestTbl) hall⟩

end

end LeanQbe.T.Examples.Vibesat.DetReloc
