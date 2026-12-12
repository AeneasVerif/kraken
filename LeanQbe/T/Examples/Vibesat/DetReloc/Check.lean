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
# Unified 5-Region Relocation Checking for Vibesat (`Vibesat.DetReloc.Check`)

Consolidates `CheckBase`, `CheckNames`, `CheckHostS0..1`, and `CheckNoS3S0..5` (`11` files -> `1`):
- Reuses all `449` Kissat leaf functions with ZERO `relocCheck` re-execution via
  `Kissat.DetReloc.kissat_calleeRelocChecked_extendRegions` (`Det/RelocExtend.lean`).
- Uses a single `O(1)` `Trie`-indexed call-target check (`kissat40_callsIn_k40`) shared with
  `DetEnv.lean` (eliminating all `6` `CheckNoS3S0..5` shard files and `DetEnv`'s separate scan).
- Runs `fnsRelocChecked` on ONLY the `23` Vibesat tail phase functions (`18` `XorGaussWasm` +
  `2` `Cardinality` + `3` `Vibesat.Src.Search` phase fns).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src

@[expose] public section

/-- All `40` shared Kissat leaf modules (`Float64..Walk`). -/
def kissat40Fns : List Fn :=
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

/-- Top-level `.hdr`-only entry wrapper `vibesat_solve_bytes_wasm`. -/
abbrev fnVibesatSolveBytesWasm : Fn := Vibesat.Src.Search.fns[3]

/-- Top-level Wasm-carving entry function `vibesat_solve_bytes`. -/
abbrev fnVibesatSolveBytes : Fn := Vibesat.Src.Search.fns[4]

/-- The three Kissat search-phase functions not linked directly under their `kissat_*` names. -/
def kissatSearch3Names : List Sym :=
  ["kissat_preprocess", "kissat_simplify", "kissat_search"]

def kissat40PhaseTbl : SigTable :=
  kissatPhaseTbl.filter fun p => !kissatSearch3Names.contains p.1

def vibesatHostPhaseTbl : SigTable :=
  vibesatNewPhaseTbl ++ kissat40PhaseTbl

/-- Combined `SigLookup` over lowered Wasm `guestTbl` and `vibesatHostPhaseTbl`. -/
def vibesatFullSigs (guestTbl : SigTable) : SigLookup :=
  fun f => (vibesatHostPhaseTbl.lookup f).or (guestTbl.lookup f)

mutual
def tflatCallsPred (keep : Sym → Bool) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .callInd _ _ _ k =>
      tflatCallsPred keep k
  | .call f _ _ k _ => keep f && tflatCallsPred keep k
  | .callTable tbl _ _ _ k => tbl.targets.all keep && tflatCallsPred keep k
  | .stackalloc _ _ _ b k => tflatCallsPred keep b && tflatCallsPred keep k
  | .jnz _ t e => tflatCallsPred keep t && tflatCallsPred keep e
  | .jump _ _ | .ret _ | .hlt | .exit _ _ => true
  | .group bodies k => tblocksCallsPred keep bodies && tflatCallsPred keep k

def tblocksCallsPred (keep : Sym → Bool) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatCallsPred keep b && tblocksCallsPred keep bs
end

end

private def vibesatHostNewHints : Sym → BlockHints
  | _ => .empty

private def vibesatHostNewPhaseFns : List Fn :=
  (XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns.take 3

@[expose] public def symHash (s : Sym) : Nat :=
  s.toByteArray.data.toList.foldl (fun h b => (h * 31 + b.toNat) % 1024) 0

@[expose] public def insertSym (t : Trie (List Sym)) (k : Sym) : Trie (List Sym) :=
  let h := symHash k
  t.insert h (k :: (t.find? h).getD [])

@[expose] public def buildSymTrie (xs : List Sym) : Trie (List Sym) :=
  xs.foldl insertSym .empty

@[expose] public def k40SymTrie : Trie (List Sym) :=
  buildSymTrie (kissat40Fns.map Fn.name)

@[expose] public def symTrieContains (t : Trie (List Sym)) (k : Sym) : Bool :=
  ((t.find? (symHash k)).getD []).contains k

private theorem foldl_insertSym_mem :
    ∀ (xs : List Sym) (t : Trie (List Sym)) (acc : List Sym),
      (∀ h k, k ∈ (t.find? h).getD [] → k ∈ acc) →
      ∀ h k, k ∈ ((xs.foldl insertSym t).find? h).getD [] → k ∈ xs ∨ k ∈ acc
  | [], t, acc, ht, h, k, hk => .inr (ht h k hk)
  | x :: xs, t, acc, ht, h, k, hk => by
    have ht' : ∀ h' k', k' ∈ ((insertSym t x).find? h').getD [] → k' ∈ x :: acc := by
      intro h' k' hk'
      dsimp only [insertSym] at hk'
      by_cases heq : h' = symHash x
      · subst heq
        rw [Trie.find?_insert_self] at hk'
        simp only [Option.getD_some, List.mem_cons] at hk'
        rcases hk' with rfl | hprev
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ht _ _ hprev)
      · rw [Trie.find?_insert_ne t _ heq] at hk'
        exact List.mem_cons_of_mem x (ht _ _ hk')
    rcases foldl_insertSym_mem xs (insertSym t x) (x :: acc) ht' h k hk with h1 | h2
    · exact .inl (List.mem_cons_of_mem x h1)
    · simp only [List.mem_cons] at h2
      rcases h2 with rfl | hacc
      · exact .inl List.mem_cons_self
      · exact .inr hacc

private theorem mem_of_symTrieContains {xs : List Sym} {k : Sym}
    (hc : symTrieContains (buildSymTrie xs) k = true) : k ∈ xs := by
  have hm : k ∈ ((buildSymTrie xs).find? (symHash k)).getD [] :=
    List.mem_of_elem_eq_true hc
  rcases foldl_insertSym_mem xs .empty []
      (fun _ _ hk => by simp [Trie.find?_empty] at hk) (symHash k) k hm with h1 | h2
  · exact h1
  · cases h2

public theorem mem_k40_of_symTrieContains {g : Sym}
    (hg : symTrieContains k40SymTrie g = true) : g ∈ kissat40Fns.map Fn.name :=
  mem_of_symTrieContains hg

private theorem kissat40PhaseTbl_in_k40Trie :
    (kissat40PhaseTbl.map Prod.fst).all (symTrieContains k40SymTrie) = true := by
  t_kernel_rfl

private theorem kissat40PhaseTbl_mem_k40 {g : Sym} (hg : g ∈ kissat40PhaseTbl.map Prod.fst) :
    g ∈ kissat40Fns.map Fn.name :=
  mem_k40_of_symTrieContains (List.all_eq_true.mp kissat40PhaseTbl_in_k40Trie g hg)

public theorem vibesatRelocCfg_fieldRangesScalar : vibesatRelocCfg.fieldRangesScalar = true := rfl

private theorem vibesatHostNew_relocChecked_0 :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      (vibesatHostNewPhaseFns.take 18) = true := by
  t_kernel_rfl

private theorem vibesatHostNew_relocChecked_1 :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      (vibesatHostNewPhaseFns.drop 18) = true := by
  t_kernel_rfl

private theorem vibesatHostNew_relocChecked :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      vibesatHostNewPhaseFns = true := by
  rw [← List.take_append_drop 18 vibesatHostNewPhaseFns]
  exact List.all_eq_true.mpr fun fn hfn => by
    rcases List.mem_append.mp hfn with h0 | h1
    · exact List.all_eq_true.mp vibesatHostNew_relocChecked_0 fn h0
    · exact List.all_eq_true.mp vibesatHostNew_relocChecked_1 fn h1

mutual
public theorem tflatCallsPred_mono {p q : Sym → Bool} (hpq : ∀ g, p g = true → q g = true)
    {rs : List Ty} : (tf : TFlat rs) → tflatCallsPred p tf = true → tflatCallsPred q tf = true
  | .let_ _ k, h | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h | .store _ _ k, h
  | .callInd _ _ _ k, h => tflatCallsPred_mono hpq k h
  | .call f _ _ k _, h => by
      simp only [tflatCallsPred, Bool.and_eq_true] at h ⊢
      exact ⟨hpq f h.1, tflatCallsPred_mono hpq k h.2⟩
  | .callTable tbl _ _ _ k, h => by
      simp only [tflatCallsPred, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨fun f hf => hpq f (h.1 f hf), tflatCallsPred_mono hpq k h.2⟩
  | .stackalloc _ _ _ b k, h => by
      simp only [tflatCallsPred, Bool.and_eq_true] at h ⊢
      exact ⟨tflatCallsPred_mono hpq b h.1, tflatCallsPred_mono hpq k h.2⟩
  | .jnz _ t e, h => by
      simp only [tflatCallsPred, Bool.and_eq_true] at h ⊢
      exact ⟨tflatCallsPred_mono hpq t h.1, tflatCallsPred_mono hpq e h.2⟩
  | .jump _ _, h | .ret _, h | .hlt, h | .exit _ _, h => h
  | .group bodies k, h => by
      simp only [tflatCallsPred, Bool.and_eq_true] at h ⊢
      exact ⟨tblocksCallsPred_mono hpq bodies h.1, tflatCallsPred_mono hpq k h.2⟩

private theorem tblocksCallsPred_mono {p q : Sym → Bool} (hpq : ∀ g, p g = true → q g = true)
    {rs : List Ty} : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksCallsPred p bs = true → tblocksCallsPred q bs = true
  | _, .nil, h => h
  | _, .cons b bs, h => by
      simp only [tblocksCallsPred, Bool.and_eq_true] at h ⊢
      exact ⟨tflatCallsPred_mono hpq b h.1, tblocksCallsPred_mono hpq bs h.2⟩
end

mutual
private theorem tflatCallsPred_true {rs : List Ty} :
    (tf : TFlat rs) → tflatCallsPred (fun _ => true) tf = true
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .callInd _ _ _ k =>
      tflatCallsPred_true k
  | .call _ _ _ k _ => by simp [tflatCallsPred, tflatCallsPred_true k]
  | .callTable _ _ _ _ k => by simp [tflatCallsPred, tflatCallsPred_true k]
  | .stackalloc _ _ _ b k => by
      simp [tflatCallsPred, tflatCallsPred_true b, tflatCallsPred_true k]
  | .jnz _ t e => by simp [tflatCallsPred, tflatCallsPred_true t, tflatCallsPred_true e]
  | .jump _ _ | .ret _ | .hlt | .exit _ _ => rfl
  | .group bodies k => by
      simp [tflatCallsPred, tblocksCallsPred_true bodies, tflatCallsPred_true k]

private theorem tblocksCallsPred_true {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → tblocksCallsPred (fun _ => true) bs = true
  | _, .nil => rfl
  | _, .cons b bs => by
      simp [tblocksCallsPred, tflatCallsPred_true b, tblocksCallsPred_true bs]
end

/-! ## Soundness-Preserving `sigs` Monotonicity & Composed `CalleeRelocChecked` -/

private theorem inferCallTableRetKinds_sigs_mono {sigs₁ sigs₂ : SigLookup}
    {keep : Sym → Bool} (hmono : ∀ g sig, keep g = true → sigs₁ g = some sig → sigs₂ g = some sig)
    (bs : List Ty) :
    ∀ {tgts : List Sym} {rks : List RKind},
      tgts.all keep = true →
      inferCallTableRetKinds sigs₁ bs tgts = some rks →
      inferCallTableRetKinds sigs₂ bs tgts = some rks
  | [], _, _, h => h
  | [f], _, hall, h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
    dsimp only [inferCallTableRetKinds] at h ⊢
    cases hsig : sigs₁ f with
    | none => rw [hsig] at h; cases h
    | some sig => rw [hsig] at h; rw [hmono f sig hall hsig]; exact h
  | f :: g :: rest, _, hall, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    dsimp only [inferCallTableRetKinds] at h ⊢
    cases hsig : sigs₁ f with
    | none => rw [hsig] at h; cases h
    | some sig =>
      rw [hsig] at h
      cases hr : inferCallTableRetKinds sigs₁ bs (g :: rest) with
      | none => rw [hr] at h; cases h
      | some rks =>
        rw [hr] at h
        rw [hmono f sig hall.1 hsig,
          inferCallTableRetKinds_sigs_mono hmono bs (by simp [hall.2]) hr]
        exact h

private theorem checkCallTableTarget_sigs_mono {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    {keep : Sym → Bool} (hmono : ∀ g sig, keep g = true → sigs₁ g = some sig → sigs₂ g = some sig)
    {nv : Nat} {env : Trie VarInfo} {as : List Ty} {bs : List Ty}
    {args : Tup (Arg K) as} {retKs : List RKind} {f : Sym}
    (hk : keep f = true)
    (h : checkCallTableTarget cfg sigs₁ nv env bs args retKs f = true) :
    checkCallTableTarget cfg sigs₂ nv env bs args retKs f = true := by
  dsimp only [checkCallTableTarget] at h ⊢
  cases hsig : sigs₁ f with
  | none => rw [hsig] at h; cases h
  | some sig => rw [hsig] at h; rw [hmono f sig hk hsig]; exact h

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
  | .roAddr _ _, _, h | .fnAddr _ _, _, h | .stackalloc _ _ _ _ _, _, h => by cases h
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
  | .call f (as := _) (bs := _) _ k _, hn, h => by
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
  | .callTable tbl bs idx args k, hn, h => by
    simp only [tflatCallsPred, Bool.and_eq_true] at hn
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hii : argInfo nv env i32 idx with
    | none => simp [hii] at h
    | some ii =>
      simp only [hii] at h ⊢
      split at h
      · next hsc =>
        simp only [hsc, ↓reduceIte]
        cases hrk : inferCallTableRetKinds sigs₁ bs tbl.targets with
        | none => rw [hrk] at h; cases h
        | some retKs =>
          rw [hrk] at h
          rw [inferCallTableRetKinds_sigs_mono hmono bs hn.1 hrk]
          dsimp only at h ⊢
          split at h
          · next hcond =>
            simp only [Bool.and_eq_true, List.all_eq_true] at hcond
            have hcond2 : (retKs.length == bs.length &&
                tbl.targets.all (checkCallTableTarget cfg sigs₂ nv env bs args retKs)) = true := by
              simp only [Bool.and_eq_true, List.all_eq_true]
              exact ⟨hcond.1, fun f hf => checkCallTableTarget_sigs_mono hmono
                (List.all_eq_true.mp hn.1 f hf) (hcond.2 f hf)⟩
            simp only [hcond2, ↓reduceIte]
            exact relocCheckFlatAux_sigs_mono_pred hmono k hn.2 h
          · cases h
      · cases h
  | .callInd fn _ _ k, hn, h => by
    dsimp only [tflatCallsPred] at hn
    dsimp only [relocCheckFlatAux] at h ⊢
    cases hfi : argInfo nv env i64 fn with
    | none => simp [hfi] at h
    | some fi =>
      simp only [hfi] at h ⊢
      cases fi with | mk fk _ _ _ =>
      cases fk <;> try cases h
      dsimp only at h ⊢
      split at h
      · next hc =>
        simp only [hc, ↓reduceIte]
        exact relocCheckFlatAux_sigs_mono_pred hmono k hn h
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
            simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            split at h
            · next hd =>
              simp only [hd, ↓reduceIte]
              exact relocCheckFlatAux_sigs_mono_pred hmono e hn.2 h
            · cases h
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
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

private theorem func_relocCheck_sigs_mono {cfg : RelocCfg} {sigs₁ sigs₂ : SigLookup}
    (hmono : ∀ g sig, sigs₁ g = some sig → sigs₂ g = some sig)
    {hints : BlockHints} {as rs : List Ty} {sig : RelocSig}
    {f : Func as rs} (h : f.relocCheck cfg sigs₁ hints sig = true) :
    f.relocCheck cfg sigs₂ hints sig = true :=
  func_relocCheck_sigs_mono_pred (fun g sig _ hg => hmono g sig hg)
    (tflatCallsPred_true (reifyFunc f)) h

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
  | cons hd tl _ =>
    rcases hd with ⟨nm, sg⟩
    dsimp only [SigTable.lookup, List.lookup]
    by_cases heq : nm = k
    · subst heq; simp
    · simp only [beq_false_of_ne heq, beq_false_of_ne (Ne.symm heq),
        Bool.false_eq_true, ↓reduceIte]

private theorem sigTable_lookup_append (t1 t2 : SigTable) (k : Sym) :
    (t1 ++ t2).lookup k = (t1.lookup k).or (t2.lookup k) := by
  rw [sigTable_lookup_eq_list_lookup, sigTable_lookup_eq_list_lookup,
    sigTable_lookup_eq_list_lookup]
  exact list_lookup_append t1 t2 k

private theorem mem_fst_of_list_lookup :
    ∀ {t : List (Sym × RelocSig)} {k : Sym} {s : RelocSig},
      List.lookup k t = some s → k ∈ t.map Prod.fst
  | [], _, _, h => by cases h
  | (nm, _) :: _, k, _, h => by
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
  | (nm, _) :: tl, k, hk => by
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

public theorem vibesatHostFns_split :
    Vibesat.Src.Full.vibesatHostFns =
      kissat40Fns ++ ((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns) := by
  simp only [Vibesat.Src.Full.vibesatHostFns, kissat40Fns, List.append_assoc]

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
  | some _ =>
    have hmem : g ∈ vibesatNewPhaseTbl.map Prod.fst := mem_fst_of_sigTable_lookup hlk
    have hnone := List.all_eq_true.mp hdisj g hmem
    simp [hg] at hnone

private theorem vibesatHostPhaseTbl_mem_host_or_wasm :
    ∀ g sig, vibesatHostPhaseTbl.lookup g = some sig →
      g ∈ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∨ g = "vibesat_wasm_xorgauss" := by
  have hnew : (vibesatNewPhaseTbl.map Prod.fst).all (fun k =>
      k == "vibesat_wasm_xorgauss" ||
        (vibesatHostNewPhaseFns.map Fn.name).contains k) = true := by
    t_kernel_rfl
  have hsub_new : ∀ k ∈ vibesatHostNewPhaseFns.map Fn.name,
      k ∈ Vibesat.Src.Full.vibesatHostFns.map Fn.name := by
    intro k hk
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hk
    apply List.mem_map_of_mem
    rw [vibesatHostFns_split]
    apply List.mem_append_right
    rcases List.mem_append.mp hfn with hxc | hs3
    · exact List.mem_append_left _ hxc
    · exact List.mem_append_right _ (List.mem_of_mem_take hs3)
  intro g sig hlk
  change (vibesatNewPhaseTbl ++ kissat40PhaseTbl).lookup g = some sig at hlk
  rw [sigTable_lookup_append] at hlk
  cases h1 : vibesatNewPhaseTbl.lookup g with
  | some _ =>
    have hb := List.all_eq_true.mp hnew g (mem_fst_of_sigTable_lookup h1)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hb
    rcases hb with hEq | hMem
    · exact .inr hEq
    · exact .inl (hsub_new g hMem)
  | none =>
    rw [h1, Option.none_or] at hlk
    have hm40 := kissat40PhaseTbl_mem_k40 (mem_fst_of_sigTable_lookup hlk)
    rw [vibesatHostFns_split, List.map_append]
    exact .inl (List.mem_append_left _ hm40)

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

public theorem kissat40Fns_sub_kissat {fn : Fn} (h : fn ∈ kissat40Fns) :
    fn ∈ Kissat.Src.Full.kissatModule.fns := by
  change fn ∈ Kissat.Src.Full.kissatFns
  have heq : Kissat.Src.Full.kissatFns = kissat40Fns ++ Kissat.Src.Search.fns := by
    simp only [Kissat.Src.Full.kissatFns, kissat40Fns, List.append_assoc]
  rw [heq]
  exact List.mem_append_left _ h

private abbrev fnCallsInK40 (fn : Fn) : Bool :=
  tflatCallsPred (symTrieContains k40SymTrie) (reifyFunc fn.body)

private theorem kissat40_callsIn_k40_0 : (kissat40Fns.take 120).all fnCallsInK40 = true := by
  t_kernel_rfl

private theorem kissat40_callsIn_k40_1 :
    ((kissat40Fns.drop 120).take 120).all fnCallsInK40 = true := by
  t_kernel_rfl

private theorem kissat40_callsIn_k40_2 :
    ((kissat40Fns.drop 240).take 120).all fnCallsInK40 = true := by
  t_kernel_rfl

private theorem kissat40_callsIn_k40_3 : (kissat40Fns.drop 360).all fnCallsInK40 = true := by
  t_kernel_rfl

/-- Single `O(1)`-trie call-closure certificate for all `449` Kissat leaf functions
(shared by `Check.lean` and `DetEnv.lean`, replacing all `6` `CheckNoS3S0..5` shards). -/
public theorem kissat40_callsIn_k40 :
    (kissat40Fns.all fun fn =>
      tflatCallsPred (symTrieContains k40SymTrie) (reifyFunc fn.body)) = true := by
  change kissat40Fns.all fnCallsInK40 = true
  have h12 : (kissat40Fns.drop 240).all fnCallsInK40 = true := by
    rw [← List.take_append_drop 120 (kissat40Fns.drop 240), List.drop_drop, List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨kissat40_callsIn_k40_2, kissat40_callsIn_k40_3⟩
  have h1 : (kissat40Fns.drop 120).all fnCallsInK40 = true := by
    rw [← List.take_append_drop 120 (kissat40Fns.drop 120), List.drop_drop, List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨kissat40_callsIn_k40_1, h12⟩
  rw [← List.take_append_drop 120 kissat40Fns, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨kissat40_callsIn_k40_0, h1⟩

private theorem kissat40_disj_new :
    (kissat40Fns.map Fn.name).all (fun n => (vibesatNewPhaseTbl.lookup n).isNone) = true := by
  t_kernel_rfl

private theorem kissat40_noSearch3_names :
    (kissat40Fns.map Fn.name).all (fun n => !kissatSearch3Names.contains n) = true := by
  t_kernel_rfl

private theorem kissat40_noSearch3 :
    ∀ fn ∈ kissat40Fns,
      tflatCallsPred (fun g => !kissatSearch3Names.contains g) (reifyFunc fn.body) = true := by
  intro fn hfn
  refine tflatCallsPred_mono (fun g hg => ?_) _ (List.all_eq_true.mp kissat40_callsIn_k40 fn hfn)
  exact List.all_eq_true.mp kissat40_noSearch3_names g (mem_k40_of_symTrieContains hg)

/-- Composed `CalleeRelocChecked` for ANY closed linked `M_full = { fns := topoMod.fns ++
vibesatHostFns, externs := [], exits := [] }` whose guest passes decidable `fnsRelocChecked`,
reusing all `449` Kissat leaf functions via `extendRegions` (`0` Kissat re-checking). -/
public theorem vibesat_calleeRelocChecked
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
  have hdisj_k40 := kissat40_disj_new
  have hnoS3_k40 := kissat40_noSearch3_names
  have hnone_e1 : (vibesatHostPhaseTbl.lookup fnVibesatSolveBytesWasm.name).isNone = true := by
    t_kernel_rfl
  have hnone_e2 : (vibesatHostPhaseTbl.lookup fnVibesatSolveBytes.name).isNone = true := by
    t_kernel_rfl
  have hnd_disj : ∀ fn ∈ Vibesat.Src.Full.vibesatHostFns,
      guestTbl.lookup fn.name = none := by
    intro fn hfn
    cases hgk : guestTbl.lookup fn.name with
    | none => rfl
    | some _ =>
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
              | some _ =>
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
            func_relocCheck_sigs_mono (fullSigs_mono_guest hg_disj_tbl) hall⟩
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
            exact ⟨hints, func_relocCheck_sigs_mono_pred
              (fullSigs_mono_kissat guestTbl) (kissat40_noSearch3 fn h40) hchk⟩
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
              func_relocCheck_sigs_mono (fullSigs_mono_host guestTbl) hall⟩

end LeanQbe.T.Examples.Vibesat.DetReloc
