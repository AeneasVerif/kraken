/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FrontendCommon
public import LeanQbe.T.FlatInterp

/-!
# Shared Compiler Soundness & Frontend Helpers (`LeanQbe.T.FastInterp.CompileSoundCommon`)

Backend-independent helper lemmas extracted from `CompileSound`, `CodeAtLemmas`, and `CodeLemmas`
so `RB64` (`RB64/CompileLemmas`, `RB64/CompileLemmasCode`, `RB64/CompileLemmasRel`,
`RB64/WfLemmas`, `RB64/WfLemmasOp`) depends on zero legacy `QbeToFI` frontend/soundness modules:
* `nodup_getElem?_inj`: index injectivity for `List.Nodup`.
* `sizeRet_pos`, `sizeJumpMoves_pos`, `ctx_pushDepth_toDepth`, `listNatGet?_map_savedDepth`,
  `listLblGet?_eq_getElem?`, `listGet?_eq_getElem?`.
* `fnTableFrom`, `fnTable_eq`, `find?_fnTableFrom`, `find?_eq_some_of_sigs_any`, and
  `lookupFn_eq_lookupFnIdx`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## `List.Nodup` & Frontend Context / Lookup Helpers -/

theorem nodup_getElem?_inj {α : Type} :
    ∀ {l : List α} {i j : Nat} {x : α},
    l.Nodup → l[i]? = some x → l[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: xs, 0, 0, _, _, _, _ => rfl
  | _ :: xs, 0, j + 1, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    simp only [List.getElem?_cons_succ] at hj
    subst hi
    exact absurd (List.mem_of_getElem? hj) hnd.1
  | _ :: xs, i + 1, 0, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    simp only [List.getElem?_cons_succ] at hi
    subst hj
    exact absurd (List.mem_of_getElem? hi) hnd.1
  | _ :: xs, i + 1, j + 1, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem?_inj hnd.2 hi hj)

theorem sizeRet_pos : {rs : List Ty} → (vs : Tup (Arg K) rs) → 0 < sizeRet vs
  | [], () => by simp [sizeRet]
  | [_], (.var _, ()) => by simp [sizeRet]
  | [_], (.imm _, ()) => by simp [sizeRet]
  | _ :: _ :: _, _ => by simp [sizeRet]

theorem listNatGet?_map_savedDepth :
    ∀ (lbls : List LblInfo) (j : Nat),
      listNatGet? (lbls.map (·.savedDepth)) j = (listLblGet? lbls j).map (·.savedDepth)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listNatGet?_map_savedDepth xs k

theorem sizeJumpMoves_pos (depth dstBase : Nat) {ts : List Ty} (args : Tup (Arg K) ts) :
    0 < sizeJumpMoves depth dstBase args := by
  dsimp only [sizeJumpMoves]
  split <;> omega

theorem ctx_pushDepth_toDepth (ctx : Ctx) (k : Nat) :
    (ctx.pushDepth k).toDepth = ctx.toDepth.pushDepth k := rfl

theorem listLblGet?_eq_getElem? : ∀ (l : List LblInfo) (i : Nat), listLblGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listLblGet?_eq_getElem? xs k

theorem listGet?_eq_getElem? {α : Type} : ∀ (l : List α) (i : Nat), listGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listGet?_eq_getElem? xs k

/-! ## Function Table Lookup Equivalence (`lookupFn_eq_lookupFnIdx`) -/

@[expose] def fnTableFrom (k : Nat) : List Fn → List FnEntry
  | [] => []
  | fn :: rest => (fn.name, k, fn.as, fn.rs) :: fnTableFrom (k + 1) rest

theorem getElem?_fnTableFrom : ∀ (k i : Nat) (fns : List Fn),
    (fnTableFrom k fns)[i]? = fns[i]?.map fun fn => (fn.name, k + i, fn.as, fn.rs)
  | _, _, [] => rfl
  | k, 0, _ :: _ => by simp [fnTableFrom]
  | k, i + 1, _ :: rest => by
    simp only [fnTableFrom, List.getElem?_cons_succ]; rw [getElem?_fnTableFrom (k + 1) i rest]
    simp [Nat.add_assoc, Nat.add_comm 1 i]

theorem fnTable_eq (fns : List Fn) :
    (fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) = fnTableFrom 0 fns := by
  apply List.ext_getElem?; intro i; rw [List.getElem?_mapIdx, getElem?_fnTableFrom]; simp

theorem find?_fnTableFrom (f : Sym) (as bs : List Ty) :
    ∀ (k : Nat) (fns : List Fn),
    match fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs),
          (fnTableFrom k fns).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
    | some fn, some (nm, idx, as', bs') =>
      nm = fn.name ∧ as' = fn.as ∧ bs' = fn.rs ∧
      k ≤ idx ∧ idx < k + fns.length ∧ fns[idx - k]? = some fn
    | none, none => True
    | _, _ => False
  | _, [] => by simp [fnTableFrom]
  | k, x :: xs => by
    dsimp only [List.find?, fnTableFrom]
    cases hpred : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs)
    · dsimp only
      have ih := find?_fnTableFrom f as bs (k + 1) xs
      cases h1 : xs.find?
          (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) with
      | none =>
        cases h2 : (fnTableFrom (k + 1) xs).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
        | none => simp
        | some _ => rw [h1, h2] at ih; exact False.elim ih
      | some fn1 =>
        cases h2 : (fnTableFrom (k + 1) xs).find? (fun (nm, _, as', bs') =>
            nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
        | none => rw [h1, h2] at ih; exact False.elim ih
        | some entry =>
          rw [h1, h2] at ih; rcases entry with ⟨nm', idx', as'', bs''⟩
          rcases ih with ⟨hnm, has, hbs, hk1, hlen, hget⟩
          refine ⟨hnm, has, hbs, by omega, by simp only [List.length_cons]; omega, ?_⟩
          have hpos : idx' - k = (idx' - (k + 1)) + 1 := by omega
          rw [hpos, List.getElem?_cons_succ]
          exact hget
    · dsimp only
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, by simp, by simp⟩

theorem find?_eq_some_of_sigs_any (f : Sym) (as bs : List Ty) :
    ∀ (fns : List Fn), (fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true →
    ∃ fn, fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) =
      some fn
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.map_cons, List.any_cons, Bool.or_eq_true] at h
    have hpred : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) =
        SigEntry.beq (f, as, bs) x.sig := by
      cases hx : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) <;>
        cases hs : SigEntry.beq (f, as, bs) x.sig
      · rfl
      · rw [SigEntry.beq_iff_eq] at hs
        have heq1 : f = x.name := congrArg Prod.fst hs
        have heq2 : as = x.as := congrArg (fun p => p.2.1) hs
        have heq3 : bs = x.rs := congrArg (fun p => p.2.2) hs
        have htrue : (x.name == f && Ty.listBeq x.as as && Ty.listBeq x.rs bs) = true := by
          simp [Bool.and_eq_true, Ty.listBeq_iff_eq, heq1, heq2, heq3]
        rw [htrue] at hx; cases hx
      · simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hx
        rcases hx with ⟨⟨hf', has'⟩, hbs'⟩
        have htrue : SigEntry.beq (f, as, bs) x.sig = true :=
          SigEntry.beq_iff_eq.mpr (by simp [Fn.sig, hf', has', hbs'])
        rw [htrue] at hs; exact hs
      · rfl
    dsimp only [List.find?]
    rw [hpred]
    cases hs : SigEntry.beq (f, as, bs) x.sig
    · rw [hs] at h
      rcases h with h1 | h2
      · cases h1
      · exact find?_eq_some_of_sigs_any f as bs xs h2
    · exact ⟨x, rfl⟩

/-- When `sigs.any (SigEntry.beq (f, as, bs)) = true`, `lookupFnIdx` and `FlatInterp.lookupFn`
resolve to the exact same `Fn` in `M.fns`. -/
theorem lookupFn_eq_lookupFnIdx (M : Module) (f : Sym) (as bs : List Ty)
    (hany : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true) :
    ∃ idx fn, idx < M.fns.length ∧ M.fns[idx]? = some fn ∧ fn ∈ M.fns ∧
      lookupFnIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) f as bs = some idx ∧
      (∃ (h1 : fn.as = as) (h2 : fn.rs = bs), lookupFn M f as bs = some (h1 ▸ h2 ▸ fn.body)) := by
  rcases find?_eq_some_of_sigs_any f as bs M.fns hany with ⟨fn, hfind⟩
  have hft := find?_fnTableFrom f as bs 0 M.fns; rw [hfind] at hft
  cases hft2 : (fnTableFrom 0 M.fns).find? (fun (nm, _, as', bs') =>
      nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
  | none => rw [hft2] at hft; exact False.elim hft
  | some entry =>
    rcases entry with ⟨nm, idx, as', bs'⟩; rw [hft2] at hft
    rcases hft with ⟨_, _, _, _, hlt, hget⟩
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases hpred with ⟨⟨_, h1⟩, h2⟩
    refine ⟨idx, fn, by omega, hget, List.mem_of_getElem? hget, ?_, h1, h2, ?_⟩
    · dsimp only [lookupFnIdx]; rw [fnTable_eq, hft2]
    · dsimp only [lookupFn]; rw [hfind]; dsimp only
      have hl1 : listTyDecEq fn.as as = isTrue h1 := by
        cases listTyDecEq fn.as as with | isTrue _ => rfl | isFalse hc => exact False.elim (hc h1)
      have hl2 : listTyDecEq fn.rs bs = isTrue h2 := by
        cases listTyDecEq fn.rs bs with | isTrue _ => rfl | isFalse hc => exact False.elim (hc h2)
      rw [hl1, hl2]

/-! ## Call-Table Collection & Resolution Lemmas -/

theorem callTableKey_beq_iff_eq {a b : CallTableKey} :
    CallTableKey.beq a b = true ↔ a = b := by
  rcases a with ⟨ta, asa, bsa⟩
  rcases b with ⟨tb, asb, bsb⟩
  simp only [CallTableKey.beq, Bool.and_eq_true, CallTable.beq_iff_eq, Ty.listBeq_iff_eq,
    Prod.mk.injEq, and_assoc]

mutual
/-- Every `.callTable` site in `tf` appears in `ct`. -/
@[expose] def tflatCallTablesIn (ct : List CallTableKey) {rs : List Ty} : TFlat rs → Prop
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callInd _ _ _ k =>
    tflatCallTablesIn ct k
  | .callTable tbl (as := as) bs _ _ k => (tbl, as, bs) ∈ ct ∧ tflatCallTablesIn ct k
  | .stackalloc _ _ _ body k => tflatCallTablesIn ct body ∧ tflatCallTablesIn ct k
  | .jnz _ t e => tflatCallTablesIn ct t ∧ tflatCallTablesIn ct e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => True
  | .group bodies k => tblocksCallTablesIn ct bodies ∧ tflatCallTablesIn ct k

/-- Every `.callTable` site in `bodies` appears in `ct`. -/
@[expose] def tblocksCallTablesIn (ct : List CallTableKey) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Prop
  | _, .nil => True
  | _, .cons b bs => tflatCallTablesIn ct b ∧ tblocksCallTablesIn ct bs
end

mutual
theorem tflatCallTablesIn_mono {ct1 ct2 : List CallTableKey} (hsub : ∀ x, x ∈ ct1 → x ∈ ct2)
    {rs : List Ty} : (tf : TFlat rs) → tflatCallTablesIn ct1 tf → tflatCallTablesIn ct2 tf
  | .let_ _ k, h | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h | .store _ _ k, h
  | .call _ _ _ k _, h | .callInd _ _ _ k, h =>
    tflatCallTablesIn_mono hsub k h
  | .callTable _ _ _ _ k, ⟨hm, hk⟩ => ⟨hsub _ hm, tflatCallTablesIn_mono hsub k hk⟩
  | .stackalloc _ _ _ body k, ⟨hb, hk⟩ =>
    ⟨tflatCallTablesIn_mono hsub body hb, tflatCallTablesIn_mono hsub k hk⟩
  | .jnz _ t e, ⟨ht, he⟩ =>
    ⟨tflatCallTablesIn_mono hsub t ht, tflatCallTablesIn_mono hsub e he⟩
  | .jump _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ => trivial
  | .group bodies k, ⟨hb, hk⟩ =>
    ⟨tblocksCallTablesIn_mono hsub bodies hb, tflatCallTablesIn_mono hsub k hk⟩

theorem tblocksCallTablesIn_mono {ct1 ct2 : List CallTableKey} (hsub : ∀ x, x ∈ ct1 → x ∈ ct2)
    {rs : List Ty} : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksCallTablesIn ct1 bs → tblocksCallTablesIn ct2 bs
  | _, .nil, _ => trivial
  | _, .cons b bs, h => by
    dsimp only [tblocksCallTablesIn] at h ⊢
    exact ⟨tflatCallTablesIn_mono hsub b h.1, tblocksCallTablesIn_mono hsub bs h.2⟩
end

mutual
private theorem collectTFlatCallTables_subset {rs : List Ty} :
    (acc : List CallTableKey) → (tf : TFlat rs) →
    ∀ x, x ∈ acc → x ∈ collectTFlatCallTables acc tf
  | acc, .let_ _ k, x, hx | acc, .roAddr _ k, x, hx | acc, .fnAddr _ k, x, hx
  | acc, .load _ _ k, x, hx | acc, .store _ _ k, x, hx | acc, .call _ _ _ k _, x, hx
  | acc, .callInd _ _ _ k, x, hx =>
    collectTFlatCallTables_subset acc k x hx
  | acc, .callTable tbl (as := as) bs _ _ k, x, hx => by
    dsimp only [collectTFlatCallTables]
    apply collectTFlatCallTables_subset _ k x
    split
    · exact hx
    · exact List.mem_append_left _ hx
  | acc, .jnz _ t e, x, hx =>
    collectTFlatCallTables_subset _ e x (collectTFlatCallTables_subset acc t x hx)
  | _, .jump _ _, _, hx | _, .ret _, _, hx | _, .exit _ _, _, hx | _, .hlt, _, hx => hx
  | acc, .stackalloc _ _ _ body k, x, hx =>
    collectTFlatCallTables_subset _ k x (collectTFlatCallTables_subset acc body x hx)
  | acc, .group bodies k, x, hx =>
    collectTFlatCallTables_subset _ k x (collectTBlocksCallTables_subset acc bodies x hx)

private theorem collectTBlocksCallTables_subset {rs : List Ty} :
    (acc : List CallTableKey) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    ∀ x, x ∈ acc → x ∈ collectTBlocksCallTables acc bs
  | _, _, .nil, _, hx => hx
  | acc, _, .cons b bs, x, hx =>
    collectTBlocksCallTables_subset _ bs x (collectTFlatCallTables_subset acc b x hx)
end

mutual
private theorem collectTFlatCallTables_in {rs : List Ty} :
    (acc : List CallTableKey) → (tf : TFlat rs) →
    tflatCallTablesIn (collectTFlatCallTables acc tf) tf
  | acc, .let_ _ k | acc, .roAddr _ k | acc, .fnAddr _ k | acc, .load _ _ k
  | acc, .store _ _ k | acc, .call _ _ _ k _ | acc, .callInd _ _ _ k =>
    collectTFlatCallTables_in acc k
  | acc, .callTable tbl (as := as) bs _ _ k => by
    dsimp only [collectTFlatCallTables, tflatCallTablesIn]
    refine ⟨?_, collectTFlatCallTables_in _ k⟩
    apply collectTFlatCallTables_subset _ k
    split
    · next hany =>
      rcases List.any_eq_true.mp hany with ⟨y, hymem, hbeq⟩
      have heq : (tbl, as, bs) = y := callTableKey_beq_iff_eq.mp hbeq
      exact heq ▸ hymem
    · exact List.mem_append_right _ List.mem_cons_self
  | acc, .jnz _ t e => by
    dsimp only [collectTFlatCallTables, tflatCallTablesIn]
    exact ⟨tflatCallTablesIn_mono (collectTFlatCallTables_subset _ e) t
        (collectTFlatCallTables_in acc t),
      collectTFlatCallTables_in _ e⟩
  | acc, .stackalloc _ _ _ body k => by
    dsimp only [collectTFlatCallTables, tflatCallTablesIn]
    exact ⟨tflatCallTablesIn_mono (collectTFlatCallTables_subset _ k) body
        (collectTFlatCallTables_in acc body),
      collectTFlatCallTables_in _ k⟩
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => trivial
  | acc, .group bodies k => by
    dsimp only [collectTFlatCallTables, tflatCallTablesIn]
    exact ⟨tblocksCallTablesIn_mono (collectTFlatCallTables_subset _ k) bodies
        (collectTBlocksCallTables_in acc bodies),
      collectTFlatCallTables_in _ k⟩

private theorem collectTBlocksCallTables_in {rs : List Ty} :
    (acc : List CallTableKey) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksCallTablesIn (collectTBlocksCallTables acc bs) bs
  | _, _, .nil => trivial
  | acc, _, .cons b bs => by
    dsimp only [collectTBlocksCallTables, tblocksCallTablesIn]
    exact ⟨tflatCallTablesIn_mono (collectTBlocksCallTables_subset _ bs) b
        (collectTFlatCallTables_in acc b),
      collectTBlocksCallTables_in _ bs⟩
end

private theorem foldl_collectCallTables_subset (fns : List TFlatFn) (acc : List CallTableKey) :
    ∀ x, x ∈ acc → x ∈ fns.foldl (fun a fn => collectTFlatCallTables a fn.body) acc := by
  induction fns generalizing acc with
  | nil => intro x hx; exact hx
  | cons fn rest ih =>
    intro x hx
    exact ih _ x (collectTFlatCallTables_subset acc fn.body x hx)

private theorem foldl_collectCallTables_in (fns : List TFlatFn) (acc : List CallTableKey) :
    ∀ fn ∈ fns,
      tflatCallTablesIn (fns.foldl (fun a f => collectTFlatCallTables a f.body) acc) fn.body := by
  induction fns generalizing acc with
  | nil => intro _ h; cases h
  | cons fn rest ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hrest
    · exact tflatCallTablesIn_mono (foldl_collectCallTables_subset rest _) g.body
        (collectTFlatCallTables_in acc g.body)
    · exact ih _ g hrest

/-- Every `.callTable` site in any `fn ∈ M.fns` appears in `collectFnsCallTables`. -/
theorem collectFnsCallTables_in {M : Module} {fn : Fn} (hfn : fn ∈ M.fns) :
    tflatCallTablesIn (collectFnsCallTables (M.fns.map fnToTFlatFn)) (reifyFunc fn.body) :=
  foldl_collectCallTables_in (M.fns.map fnToTFlatFn) [] (fnToTFlatFn fn)
    (List.mem_map.mpr ⟨fn, hfn, rfl⟩)

private theorem lookupCallTableIdxAux_of_mem :
    ∀ (off : Nat) (ks : List CallTableKey) (tbl : CallTable) (as bs : List Ty),
      (tbl, as, bs) ∈ ks →
      ∃ j, lookupCallTableIdxAux off ks tbl as bs = some (off + j) ∧
        j < ks.length ∧ ks[j]? = some (tbl, as, bs)
  | _, [], _, _, _, h => by cases h
  | off, k :: ks, tbl, as, bs, h => by
    dsimp only [lookupCallTableIdxAux]
    split
    · next hbeq =>
      have heq : k = (tbl, as, bs) := callTableKey_beq_iff_eq.mp hbeq
      exact ⟨0, by simp, Nat.zero_lt_succ _, by simp [heq]⟩
    · next hne =>
      simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact absurd (callTableKey_beq_iff_eq.mpr rfl) hne
      · rcases lookupCallTableIdxAux_of_mem (off + 1) ks tbl as bs hrest with ⟨j, hl, hlt, hget⟩
        exact ⟨j + 1, by rw [hl]; congr 1; omega, Nat.succ_lt_succ hlt, by simpa using hget⟩

/-- Membership in `ctTable` implies `lookupCallTableIdx` returns an in-bounds index matching `k`. -/
theorem lookupCallTableIdx_of_mem {ctTable : List CallTableKey} {tbl : CallTable}
    {as bs : List Ty} (hm : (tbl, as, bs) ∈ ctTable) :
    ∃ tblIdx, lookupCallTableIdx ctTable tbl as bs = some tblIdx ∧
      tblIdx < ctTable.length ∧ ctTable[tblIdx]? = some (tbl, as, bs) := by
  rcases lookupCallTableIdxAux_of_mem 0 ctTable tbl as bs hm with ⟨j, hl, hlt, hget⟩
  exact ⟨j, by simpa [lookupCallTableIdx] using hl, hlt, hget⟩

/-- `resolveCallTables` resolves `(tblIdx, j)` to `UInt32.ofNat fnIdx` when `tbl.targets[j]?`
is `some f` and `lookupFnIdx fnTable f as bs = some fnIdx`. -/
theorem resolveCallTables_getElem? {fnTable : List FnEntry} {ctTable : List CallTableKey}
    {tblIdx : Nat} {tbl : CallTable} {as bs : List Ty} {j : Nat} {f : Sym} {fnIdx : Nat}
    (hct : ctTable[tblIdx]? = some (tbl, as, bs))
    (htgt : tbl.targets[j]? = some f)
    (hlu : lookupFnIdx fnTable f as bs = some fnIdx) :
    ∃ arr, (resolveCallTables fnTable ctTable)[tblIdx]? = some arr ∧
      arr[j]? = some (UInt32.ofNat fnIdx) := by
  refine ⟨resolveCallTable fnTable (tbl, as, bs), ?_, ?_⟩
  · dsimp only [resolveCallTables]
    rw [List.getElem?_toArray, List.getElem?_map, hct]; rfl
  · dsimp only [resolveCallTable]
    rw [List.getElem?_toArray, List.getElem?_map, htgt]
    simp only [Option.map_some, hlu]

/-! ## `tflatFiSupported` → `noStackAlloc` -/

mutual
theorem tflat_noStackAlloc_of_fiSupported {sigs : List SigEntry} {rs : List Ty} :
    (tf : TFlat rs) → tflatFiSupported sigs tf = true → tf.noStackAlloc = true
  | .let_ _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h
  | .callTable _ _ _ _ k, h => by
    simp only [tflatFiSupported, Bool.and_eq_true] at h
    exact tflat_noStackAlloc_of_fiSupported k h.2
  | .roAddr _ _, h | .fnAddr _ _, h | .callInd _ _ _ _, h | .stackalloc _ _ _ _ _, h => by cases h
  | .jnz _ t e, h => by
    simp only [tflatFiSupported, TFlat.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨tflat_noStackAlloc_of_fiSupported t h.1, tflat_noStackAlloc_of_fiSupported e h.2⟩
  | .jump _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ => rfl
  | .group bodies k, h => by
    simp only [tflatFiSupported, TFlat.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨tblocks_noStackAlloc_of_fiSupported bodies h.1,
      tflat_noStackAlloc_of_fiSupported k h.2⟩

theorem tblocks_noStackAlloc_of_fiSupported {sigs : List SigEntry} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksFiSupported sigs bs = true → bs.noStackAlloc = true
  | _, .nil, _ => rfl
  | _, .cons b bs, h => by
    simp only [tblocksFiSupported, TBlocks.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨tflat_noStackAlloc_of_fiSupported b h.1,
      tblocks_noStackAlloc_of_fiSupported bs h.2⟩
end

end LeanQbe.T.FastInterp
