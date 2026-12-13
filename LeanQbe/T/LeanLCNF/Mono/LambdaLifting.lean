module

public import LeanQbe.T.LeanLCNF.Mono.Sem
import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Verified `LambdaLifting` Pass (`Phase.mono` Closure Conversion to Top-Level Declarations)

Formalization and `<= std3` weakest-precondition soundness proof of Lean 4's
`Lean.Compiler.LCNF.LambdaLifting` pass (`src/Lean/Compiler/LCNF/LambdaLifting.lean`):

1. **Collision-Free Fresh Symbol Synthesis (`mkLiftSym`)**:
   Synthesizes fresh top-level declaration names strictly longer than every symbol in `m`
   and starting with `"_._."`, guaranteeing pairwise injectivity, disjointness from all
   original declarations, externs, and `.const` references, `≠ "outOfBounds._redArg"`, and
   `pIsPrimName = false`.
2. **Bottom-Up Topological Closure Lifting (`liftCode`, `lambdaLift`)**:
   Eliminates every local `LcMonoCode.fun_` declaration by computing its deduplicated in-scope
   free-variable capture list `caps`, recursively lifting its body first (`innerDecls`),
   emitting a top-level `auxDecl` with parameters `caps ++ ps`, and rewriting the local
   `.fun_` binder into a partial application `.let_ f .object (.const auxName capArgs) k'`.
   Zero-parameter malformed `.fun_` nodes (`MWp = False`) lower to `.unreach`.
3. **Verified Structural & Semantic Soundness (`<= std3`)**:
   - `lambdaLift_noLocalFuns`: `(lambdaLift m).hasNoLocalFuns = true`.
   - `lambdaLift_env_eq_orig`: `liftEnvΔ m Δ` agrees with `Δ` on every symbol in `m`.
   - `lambdaLift_mmoduleOk`: `LiftFreshEnv m Δ → MModuleOk Δ m →
     MModuleOk (liftEnvΔ m Δ) (lambdaLift m)`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Fresh Symbol Generation & Disjointness Lemmas -/

/-- All symbol names appearing in `m.decls`, `m.externs`, or `.const` call sites of `m`. -/
@[expose] def allModuleNames (m : LcMonoModule) : List String :=
  m.decls.map (·.name) ++ m.externs.map (·.name) ++
    m.decls.flatMap (fun d => codeConsts d.body)

/-- Maximum `.toList.length` across a list of strings. -/
@[expose] def maxStrLen : List String → Nat
  | [] => 0
  | s :: ss => Nat.max s.toList.length (maxStrLen ss)

/-- Padding width ensuring every lifted declaration name is strictly longer than all symbols
in `m`. -/
@[expose] def liftPadLen (m : LcMonoModule) : Nat :=
  maxStrLen (allModuleNames m)

/-- Character list for the `idx`-th lifted top-level declaration at padding `padLen`.
Starts with `'_', '.', '_', '.'` so `splitDot` produces a 3-part list `["_", "_", ...]` that
never collides with any built-in `pIsPrimName` or `"outOfBounds._redArg"`. -/
@[expose] def mkLiftChars (padLen idx : Nat) : List Char :=
  '_' :: '.' :: '_' :: '.' :: (List.replicate padLen '_' ++ List.replicate idx 'i')

/-- Fresh top-level symbol name for the `idx`-th lifted closure declaration. -/
@[expose] def mkLiftSym (padLen idx : Nat) : String :=
  String.ofList (mkLiftChars padLen idx)

/-- Decidable check for names in the reserved `"_._."` lifted-closure namespace. -/
@[expose] def isReservedLiftName (s : String) : Bool :=
  match s.toList with
  | '_' :: '.' :: '_' :: '.' :: _ => true
  | _ => false

/-- Freshness side-condition on `Δ`: `Δ` assigns no pre-existing contracts to compiler-generated
lifted closure symbols for `m`. -/
@[expose] def LiftFreshEnv (m : LcMonoModule) (Δ : PEnv) : Prop :=
  ∀ idx as Q X, ¬ Δ (mkLiftSym (liftPadLen m) idx) as Q X

/-- Sanitize any `Δ : PEnv` by clearing contracts on the reserved `"_._."` namespace. -/
@[expose] def cleanLiftEnv (Δ : PEnv) : PEnv :=
  fun f => if isReservedLiftName f then PEnv.bot f else Δ f

theorem isReservedLiftName_mkLiftSym (padLen idx : Nat) :
    isReservedLiftName (mkLiftSym padLen idx) = true := by
  simp [isReservedLiftName, mkLiftSym, mkLiftChars]

theorem liftFreshEnv_of_reserved {Δ : PEnv}
    (h : ∀ f, isReservedLiftName f = true → ∀ as Q X, ¬ Δ f as Q X)
    (m : LcMonoModule) : LiftFreshEnv m Δ :=
  fun idx => h (mkLiftSym (liftPadLen m) idx) (isReservedLiftName_mkLiftSym _ _)

theorem liftFreshEnv_cleanLiftEnv (m : LcMonoModule) (Δ : PEnv) :
    LiftFreshEnv m (cleanLiftEnv Δ) := by
  intro idx as Q X
  simp [cleanLiftEnv, isReservedLiftName_mkLiftSym, PEnv.bot]

theorem len_le_maxStrLen :
    ∀ {s : String} {ss : List String}, s ∈ ss → s.toList.length ≤ maxStrLen ss
  | _, [], h => nomatch h
  | _, s :: ss, h => by
    dsimp only [maxStrLen]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (len_le_maxStrLen hrest) (Nat.le_max_right ..)

theorem mkLiftSym_len (padLen idx : Nat) :
    (mkLiftSym padLen idx).toList.length = 4 + padLen + idx := by
  simp only [mkLiftSym, String.toList_ofList, mkLiftChars, List.length_cons,
    List.length_append, List.length_replicate]
  omega

theorem mkLiftSym_inj {padLen i j : Nat} (h : mkLiftSym padLen i = mkLiftSym padLen j) :
    i = j := by
  have hlen := congrArg (fun s => s.toList.length) h
  rw [mkLiftSym_len, mkLiftSym_len] at hlen
  omega

theorem mkLiftSym_not_mem_allModuleNames (m : LcMonoModule) (idx : Nat) :
    mkLiftSym (liftPadLen m) idx ∉ allModuleNames m := by
  intro hmem
  have hle : (mkLiftSym (liftPadLen m) idx).toList.length ≤ liftPadLen m :=
    len_le_maxStrLen hmem
  have hlen := mkLiftSym_len (liftPadLen m) idx
  omega

theorem mkLiftSym_ne_oob (padLen idx : Nat) :
    (mkLiftSym padLen idx == "outOfBounds._redArg") = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have hl := congrArg String.toList h
  simp [mkLiftSym, mkLiftChars] at hl

private theorem splitDot_go_no_dot :
    ∀ (cs acc : List Char), (∀ c ∈ cs, c ≠ '.') →
      ∃ s, splitDot.go cs acc = [s]
  | [], acc, _ => ⟨String.ofList acc.reverse, rfl⟩
  | c :: cs, acc, hnd => by
    have hc : (c == '.') = false :=
      beq_eq_false_iff_ne.mpr (hnd c (List.mem_cons_self ..))
    dsimp only [splitDot.go]
    rw [hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact splitDot_go_no_dot cs (c :: acc) (fun x hx => hnd x (List.mem_cons_of_mem c hx))

theorem mkLiftSym_not_prim (padLen idx : Nat) :
    pIsPrimName (mkLiftSym padLen idx) = false := by
  have htail : ∀ c ∈ List.replicate padLen '_' ++ List.replicate idx 'i', c ≠ '.' := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; decide
    · rw [List.eq_of_mem_replicate h2]; decide
  rcases splitDot_go_no_dot _ [] htail with ⟨tailStr, hgo⟩
  have hsd : splitDot (mkLiftSym padLen idx) =
      [String.ofList ['_'], String.ofList ['_'], tailStr] := by
    unfold splitDot
    rw [mkLiftSym, String.toList_ofList, mkLiftChars]
    dsimp only [splitDot.go, List.reverse_cons, List.reverse_nil, List.nil_append]
    have h1 : ('_' == '.') = false := by decide
    have h2 : ('.' == '.') = true := by decide
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      List.nil_append]
    rw [hgo]
  have hu : String.ofList ['_'] = "_" := rfl
  rw [hu] at hsd
  unfold pIsPrimName classifyPrim
  rw [hsd]
  rfl

/-! ## 2. Scope Deduplication & Capture Computation -/

/-- Deduplicate `LcParam`s by `.id`, keeping the first (innermost) occurrence not in `seen`. -/
@[expose] def dedupParamsAux (seen : List Nat) : List LcParam → List LcParam
  | [] => []
  | p :: ps =>
    if seen.contains p.id then
      dedupParamsAux seen ps
    else
      p :: dedupParamsAux (p.id :: seen) ps

/-- Deduplicate `scope` by parameter ID. -/
@[expose] def dedupParams (scope : List LcParam) : List LcParam :=
  dedupParamsAux [] scope

/-- Compute the ordered, duplicate-free captured variable list for `.fun_ _ ps _ body _`. -/
@[expose] def computeCaps (scope ps : List LcParam) (body : LcMonoCode) : List LcParam :=
  let fv := eraseNats body.freeVars (paramIds ps)
  (dedupParams scope).filter fun p => fv.contains p.id

/-- Pairwise-distinct `Nat` list predicate (self-contained without Mathlib imports). -/
@[expose] def NoDupNats : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupNats xs

private theorem mem_paramIds_dedupParamsAux :
    ∀ (ps : List LcParam) (seen : List Nat) (x : Nat),
      x ∈ paramIds (dedupParamsAux seen ps) ↔ x ∈ paramIds ps ∧ x ∉ seen
  | [], _, _ => by simp [dedupParamsAux, paramIds]
  | p :: ps, seen, x => by
    dsimp only [dedupParamsAux]
    by_cases hs : seen.contains p.id = true
    · rw [ite_eq_left hs, mem_paramIds_dedupParamsAux ps seen x]
      dsimp only [paramIds, List.map]
      have hps : p.id ∈ seen := List.contains_iff_mem.mp hs
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.mp h1 with rfl | hr
        · exact False.elim (h2 hps)
        · exact ⟨hr, h2⟩
    · rw [ite_eq_right hs]
      have hnps : p.id ∉ seen := fun hm => hs (List.contains_iff_mem.mpr hm)
      change x ∈ p.id :: paramIds (dedupParamsAux (p.id :: seen) ps) ↔
        x ∈ p.id :: paramIds ps ∧ x ∉ seen
      rw [List.mem_cons, mem_paramIds_dedupParamsAux ps (p.id :: seen) x]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨List.mem_cons_self .., hnps⟩
        · exact ⟨List.mem_cons_of_mem _ h1, fun hm => h2 (List.mem_cons_of_mem _ hm)⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.mp h1 with rfl | hr
        · exact .inl rfl
        · by_cases hxp : x = p.id
          · exact .inl hxp
          · exact .inr ⟨hr, fun hm => by
              rcases List.mem_cons.mp hm with h0 | h0
              · exact hxp h0
              · exact h2 h0⟩

theorem mem_paramIds_dedupParams (scope : List LcParam) (x : Nat) :
    x ∈ paramIds (dedupParams scope) ↔ x ∈ paramIds scope := by
  dsimp only [dedupParams]
  rw [mem_paramIds_dedupParamsAux]
  simp

private theorem nodup_paramIds_dedupParamsAux :
    ∀ (ps : List LcParam) (seen : List Nat), NoDupNats (paramIds (dedupParamsAux seen ps))
  | [], _ => trivial
  | p :: ps, seen => by
    dsimp only [dedupParamsAux]
    by_cases hs : seen.contains p.id = true
    · rw [ite_eq_left hs]
      exact nodup_paramIds_dedupParamsAux ps seen
    · rw [ite_eq_right hs]
      change NoDupNats (p.id :: paramIds (dedupParamsAux (p.id :: seen) ps))
      refine ⟨?_, nodup_paramIds_dedupParamsAux ps (p.id :: seen)⟩
      rw [mem_paramIds_dedupParamsAux]
      rintro ⟨_, hnot⟩
      exact hnot (List.mem_cons_self ..)

private theorem mem_paramIds_filter :
    ∀ (ps : List LcParam) (q : LcParam → Bool) (x : Nat),
      x ∈ paramIds (ps.filter q) → x ∈ paramIds ps
  | [], _, _, h => nomatch h
  | p :: ps, q, x, h => by
    dsimp only [List.filter] at h
    cases hq : q p with
    | false =>
      rw [hq] at h
      exact List.mem_cons_of_mem _ (mem_paramIds_filter ps q x h)
    | true =>
      rw [hq] at h
      dsimp only [paramIds, List.map] at h ⊢
      rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_paramIds_filter ps q x hr)

private theorem nodup_paramIds_filter :
    ∀ (ps : List LcParam) (q : LcParam → Bool),
      NoDupNats (paramIds ps) → NoDupNats (paramIds (ps.filter q))
  | [], _, _ => trivial
  | p :: ps, q, hnd => by
    rcases hnd with ⟨hnot, hrest⟩
    dsimp only [List.filter]
    cases q p with
    | false => exact nodup_paramIds_filter ps q hrest
    | true =>
      change NoDupNats (p.id :: paramIds (ps.filter q))
      exact ⟨fun hm => hnot (mem_paramIds_filter ps q p.id hm),
        nodup_paramIds_filter ps q hrest⟩

theorem nodup_paramIds_computeCaps (scope ps : List LcParam) (body : LcMonoCode) :
    NoDupNats (paramIds (computeCaps scope ps body)) :=
  nodup_paramIds_filter _ _ (nodup_paramIds_dedupParamsAux scope [])

private theorem mem_paramIds_filter_id :
    ∀ (ps : List LcParam) (fv : List Nat) (x : Nat),
      x ∈ paramIds (ps.filter fun p => fv.contains p.id) ↔ x ∈ paramIds ps ∧ x ∈ fv
  | [], _, _ => by simp [paramIds]
  | p :: ps, fv, x => by
    dsimp only [List.filter]
    cases hfv : fv.contains p.id with
    | false =>
      have hnot : p.id ∉ fv := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hfv; cases hfv
      rw [mem_paramIds_filter_id ps fv x]
      dsimp only [paramIds, List.map]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.mp h1 with rfl | hr
        · exact False.elim (hnot h2)
        · exact ⟨hr, h2⟩
    | true =>
      have hmem : p.id ∈ fv := List.contains_iff_mem.mp hfv
      change x ∈ p.id :: paramIds (ps.filter fun q => fv.contains q.id) ↔
        x ∈ p.id :: paramIds ps ∧ x ∈ fv
      rw [List.mem_cons, mem_paramIds_filter_id ps fv x]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨List.mem_cons_self .., hmem⟩
        · exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.mp h1 with rfl | hr
        · exact .inl rfl
        · exact .inr ⟨hr, h2⟩

theorem mem_paramIds_computeCaps (scope ps : List LcParam) (body : LcMonoCode) (x : Nat) :
    x ∈ paramIds (computeCaps scope ps body) ↔
      x ∈ paramIds scope ∧ x ∈ eraseNats body.freeVars (paramIds ps) := by
  dsimp only [computeCaps]
  rw [mem_paramIds_filter_id, mem_paramIds_dedupParams]

/-! ## 3. Bottom-Up Lambda Lifting Pass (`liftCode`, `lambdaLift`) -/

mutual
/-- Bottom-up lambda lifting on `LcMonoCode`, returning `(code', nextIdx, emittedDecls)`. -/
@[expose] def liftCode (padLen : Nat) (scope : List LcParam) (idx : Nat) :
    LcMonoCode → LcMonoCode × Nat × List LcMonoDecl
  | .let_ x ty v k =>
    let rk := liftCode padLen ({ id := x, ty := ty } :: scope) idx k
    (.let_ x ty v rk.1, rk.2.1, rk.2.2)
  | .fun_ f ps rTy body k =>
    if ps.isEmpty then
      (.unreach rTy, idx, [])
    else
      let caps := computeCaps scope ps body
      let rb := liftCode padLen (ps.reverse ++ caps) idx body
      let auxName := mkLiftSym padLen rb.2.1
      let auxDecl : LcMonoDecl := {
        name := auxName
        params := caps ++ ps
        retTy := rTy
        body := rb.1
        inline := false
      }
      let rk := liftCode padLen ({ id := f, ty := .object } :: scope) (rb.2.1 + 1) k
      let capArgs := caps.map fun p => LcArg.var p.id
      (.let_ f .object (.const auxName capArgs) rk.1,
       rk.2.1,
       rb.2.2 ++ [auxDecl] ++ rk.2.2)
  | .jp j ps rTy body k =>
    let rb := liftCode padLen (ps.reverse ++ scope) idx body
    let rk := liftCode padLen scope rb.2.1 k
    (.jp j ps rTy rb.1 rk.1, rk.2.1, rb.2.2 ++ rk.2.2)
  | .jmp j as => (.jmp j as, idx, [])
  | .cases x rTy alts =>
    let ra := liftAlts padLen scope idx alts
    (.cases x rTy ra.1, ra.2.1, ra.2.2)
  | .ret a => (.ret a, idx, [])
  | .unreach ty => (.unreach ty, idx, [])

/-- Bottom-up lambda lifting across `List LcMonoAlt`. -/
@[expose] def liftAlts (padLen : Nat) (scope : List LcParam) (idx : Nat) :
    List LcMonoAlt → List LcMonoAlt × Nat × List LcMonoDecl
  | [] => ([], idx, [])
  | .alt layout ps b :: rest =>
    let rb := liftCode padLen (ps.reverse ++ scope) idx b
    let rr := liftAlts padLen scope rb.2.1 rest
    (.alt layout ps rb.1 :: rr.1, rr.2.1, rb.2.2 ++ rr.2.2)
  | .dflt b :: rest =>
    let rb := liftCode padLen scope idx b
    let rr := liftAlts padLen scope rb.2.1 rest
    (.dflt rb.1 :: rr.1, rr.2.1, rb.2.2 ++ rr.2.2)
end

/-- Lift all top-level declarations, accumulating `(mainDecls, nextIdx, auxDecls)`. -/
@[expose] def liftDecls (padLen : Nat) (idx : Nat) :
    List LcMonoDecl → List LcMonoDecl × Nat × List LcMonoDecl
  | [] => ([], idx, [])
  | d :: ds =>
    let rb := liftCode padLen d.params.reverse idx d.body
    let d' : LcMonoDecl := { d with body := rb.1 }
    let rr := liftDecls padLen rb.2.1 ds
    (d' :: rr.1, rr.2.1, rb.2.2 ++ rr.2.2)

/-- Verified `LambdaLifting` pass on `LcMonoModule`: emits lifted closure helpers in bottom-up
topological order ahead of the lifted top-level declarations. -/
@[expose] def lambdaLift (m : LcMonoModule) : LcMonoModule :=
  let r := liftDecls (liftPadLen m) 0 m.decls
  { m with decls := r.2.2 ++ r.1 }

/-! ## 4. Structural Invariants (`hasNoLocalFuns`, Index Numbering, Arity Preservation) -/

/-- Index-numbering invariant for a list of emitted auxiliary declarations starting at `idx`. -/
@[expose] def IndexedAuxDecls (padLen idx : Nat) (ds : List LcMonoDecl) : Prop :=
  (∀ d ∈ ds, d.body.hasNoLocalFuns = true) ∧
  ∀ k (hk : k < ds.length), (ds[k]).name = mkLiftSym padLen (idx + k)

private theorem indexedAuxDecls_nil (padLen idx : Nat) :
    IndexedAuxDecls padLen idx [] :=
  ⟨(fun _ h => nomatch h), (fun _ hk => nomatch hk)⟩

private theorem indexedAuxDecls_congr_idx {padLen idx₁ idx₂ : Nat} {ds : List LcMonoDecl}
    (heq : idx₁ = idx₂) (h : IndexedAuxDecls padLen idx₁ ds) :
    IndexedAuxDecls padLen idx₂ ds :=
  heq ▸ h

private theorem indexedAuxDecls_append {padLen idx : Nat} {ds₁ ds₂ : List LcMonoDecl}
    (h1 : IndexedAuxDecls padLen idx ds₁)
    (h2 : IndexedAuxDecls padLen (idx + ds₁.length) ds₂) :
    IndexedAuxDecls padLen idx (ds₁ ++ ds₂) := by
  refine ⟨fun d hd => ?_, fun k hk => ?_⟩
  · rcases List.mem_append.mp hd with hm1 | hm2
    · exact h1.1 d hm1
    · exact h2.1 d hm2
  · rw [List.length_append] at hk
    by_cases hlt : k < ds₁.length
    · rw [List.getElem_append_left hlt]
      exact h1.2 k hlt
    · have hge : ds₁.length ≤ k := Nat.le_of_not_lt hlt
      have hk2 : k - ds₁.length < ds₂.length := by omega
      rw [List.getElem_append_right hge, h2.2 (k - ds₁.length) hk2]
      congr 1
      omega

private theorem indexedAuxDecls_singleton {padLen idx : Nat} {d : LcMonoDecl}
    (hno : d.body.hasNoLocalFuns = true) (hnm : d.name = mkLiftSym padLen idx) :
    IndexedAuxDecls padLen idx [d] := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · rcases List.mem_singleton.mp hx with rfl; exact hno
  · have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0
    simp [hnm]

mutual
private theorem liftCode_wf (padLen : Nat) :
    ∀ (c : LcMonoCode) (scope : List LcParam) (idx : Nat),
      let r := liftCode padLen scope idx c
      r.1.hasNoLocalFuns = true ∧
      r.2.1 = idx + r.2.2.length ∧
      IndexedAuxDecls padLen idx r.2.2
  | .let_ _ _ _ k, scope, idx => liftCode_wf padLen k (_ :: scope) idx
  | .fun_ f ps rTy body k, scope, idx => by
    dsimp only [liftCode]
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp]
      exact ⟨rfl, (Nat.add_zero idx).symm, indexedAuxDecls_nil padLen idx⟩
    · rw [ite_eq_right hemp]
      have ⟨hnoB, hidxB, hauxB⟩ :=
        liftCode_wf padLen body (ps.reverse ++ computeCaps scope ps body) idx
      have ⟨hnoK, hidxK, hauxK⟩ :=
        liftCode_wf padLen k ({ id := f, ty := .object } :: scope)
          ((liftCode padLen (ps.reverse ++ computeCaps scope ps body) idx body).2.1 + 1)
      refine ⟨hnoK, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · let rb := liftCode padLen (ps.reverse ++ computeCaps scope ps body) idx body
        let auxDecl : LcMonoDecl := {
          name := mkLiftSym padLen rb.2.1
          params := computeCaps scope ps body ++ ps
          retTy := rTy
          body := rb.1
          inline := false
        }
        have hidxB' : rb.2.1 = idx + rb.2.2.length := hidxB
        have hsing := indexedAuxDecls_singleton (padLen := padLen)
          (idx := idx + rb.2.2.length) (d := auxDecl) hnoB (by dsimp [auxDecl]; rw [hidxB'])
        have h12 := indexedAuxDecls_append hauxB hsing
        have hlen12 : idx + (rb.2.2 ++ [auxDecl]).length = rb.2.1 + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        exact indexedAuxDecls_append h12 (indexedAuxDecls_congr_idx hlen12.symm hauxK)
  | .jp _ ps _ body k, scope, idx => by
    dsimp only [liftCode]
    have ⟨hnoB, hidxB, hauxB⟩ := liftCode_wf padLen body (ps.reverse ++ scope) idx
    have ⟨hnoK, hidxK, hauxK⟩ :=
      liftCode_wf padLen k scope (liftCode padLen (ps.reverse ++ scope) idx body).2.1
    refine ⟨by simp [LcMonoCode.hasNoLocalFuns, hnoB, hnoK], ?_, ?_⟩
    · simp only [List.length_append]; omega
    · exact indexedAuxDecls_append hauxB (indexedAuxDecls_congr_idx hidxB hauxK)
  | .jmp _ _, _, idx =>
    ⟨rfl, (Nat.add_zero idx).symm, indexedAuxDecls_nil padLen idx⟩
  | .cases _ _ alts, scope, idx =>
    liftAlts_wf padLen alts scope idx
  | .ret _, _, idx =>
    ⟨rfl, (Nat.add_zero idx).symm, indexedAuxDecls_nil padLen idx⟩
  | .unreach _, _, idx =>
    ⟨rfl, (Nat.add_zero idx).symm, indexedAuxDecls_nil padLen idx⟩

private theorem liftAlts_wf (padLen : Nat) :
    ∀ (alts : List LcMonoAlt) (scope : List LcParam) (idx : Nat),
      let r := liftAlts padLen scope idx alts
      LcMonoAlt.hasNoLocalFunsList r.1 = true ∧
      r.2.1 = idx + r.2.2.length ∧
      IndexedAuxDecls padLen idx r.2.2
  | [], _, idx =>
    ⟨rfl, (Nat.add_zero idx).symm, indexedAuxDecls_nil padLen idx⟩
  | .alt _ ps b :: rest, scope, idx => by
    dsimp only [liftAlts]
    have ⟨hnoB, hidxB, hauxB⟩ := liftCode_wf padLen b (ps.reverse ++ scope) idx
    have ⟨hnoR, hidxR, hauxR⟩ :=
      liftAlts_wf padLen rest scope (liftCode padLen (ps.reverse ++ scope) idx b).2.1
    refine ⟨by simp [LcMonoAlt.hasNoLocalFunsList, LcMonoAlt.hasNoLocalFuns, hnoB, hnoR], ?_, ?_⟩
    · simp only [List.length_append]; omega
    · exact indexedAuxDecls_append hauxB (indexedAuxDecls_congr_idx hidxB hauxR)
  | .dflt b :: rest, scope, idx => by
    dsimp only [liftAlts]
    have ⟨hnoB, hidxB, hauxB⟩ := liftCode_wf padLen b scope idx
    have ⟨hnoR, hidxR, hauxR⟩ :=
      liftAlts_wf padLen rest scope (liftCode padLen scope idx b).2.1
    refine ⟨by simp [LcMonoAlt.hasNoLocalFunsList, LcMonoAlt.hasNoLocalFuns, hnoB, hnoR], ?_, ?_⟩
    · simp only [List.length_append]; omega
    · exact indexedAuxDecls_append hauxB (indexedAuxDecls_congr_idx hidxB hauxR)
end

private theorem liftDecls_wf (padLen : Nat) :
    ∀ (ds : List LcMonoDecl) (idx : Nat),
      let r := liftDecls padLen idx ds
      (∀ d' ∈ r.1, d'.body.hasNoLocalFuns = true) ∧
      r.1.map (fun d => (d.name, d.params.length)) =
        ds.map (fun d => (d.name, d.params.length)) ∧
      r.2.1 = idx + r.2.2.length ∧
      IndexedAuxDecls padLen idx r.2.2
  | [], idx =>
    ⟨(fun _ h => nomatch h), rfl, (Nat.add_zero idx).symm, indexedAuxDecls_nil padLen idx⟩
  | d :: ds, idx => by
    dsimp only [liftDecls]
    have ⟨hnoB, hidxB, hauxB⟩ := liftCode_wf padLen d.body d.params.reverse idx
    have ⟨hnoR, hmapR, hidxR, hauxR⟩ :=
      liftDecls_wf padLen ds (liftCode padLen d.params.reverse idx d.body).2.1
    refine ⟨fun d' hd' => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hd' with rfl | hr
      · exact hnoB
      · exact hnoR d' hr
    · dsimp only [List.map]
      rw [hmapR]
    · simp only [List.length_append]; omega
    · exact indexedAuxDecls_append hauxB (indexedAuxDecls_congr_idx hidxB hauxR)

/-- `lambdaLift` eliminates every local `.fun_` declaration across the entire module (`<= std3`). -/
theorem lambdaLift_noLocalFuns (m : LcMonoModule) :
    (lambdaLift m).hasNoLocalFuns = true := by
  dsimp only [lambdaLift, LcMonoModule.hasNoLocalFuns]
  rw [List.all_eq_true]
  intro d hd
  have ⟨hnoMain, _, _, haux⟩ := liftDecls_wf (liftPadLen m) m.decls 0
  rcases List.mem_append.mp hd with h1 | h2
  · exact haux.1 d h1
  · exact hnoMain d h2

private theorem find_arity_eq_of_sig_eq :
    ∀ (ds₁ ds₂ : List LcMonoDecl) (f : String),
      ds₁.map (fun d => (d.name, d.params.length)) =
        ds₂.map (fun d => (d.name, d.params.length)) →
      (ds₁.find? (·.name == f)).map (·.params.length) =
        (ds₂.find? (·.name == f)).map (·.params.length)
  | [], [], _, _ => rfl
  | _ :: _, [], _, h | [], _ :: _, _, h => nomatch h
  | d₁ :: ds₁, d₂ :: ds₂, f, h => by
    dsimp only [List.map] at h
    injection h with hhd htl
    injection hhd with hnm hlen
    dsimp only [List.find?]
    rw [hnm]
    cases d₂.name == f with
    | true => simp [hlen]
    | false => exact find_arity_eq_of_sig_eq ds₁ ds₂ f htl

private theorem find_none_of_forall_ne :
    ∀ (ds : List LcMonoDecl) (f : String),
      (∀ d ∈ ds, d.name ≠ f) → ds.find? (·.name == f) = none
  | [], _, _ => rfl
  | d :: ds, f, h => by
    have hne : (d.name == f) = false :=
      beq_eq_false_iff_ne.mpr (h d (List.mem_cons_self ..))
    dsimp only [List.find?]
    rw [hne]
    exact find_none_of_forall_ne ds f (fun x hx => h x (List.mem_cons_of_mem d hx))

private theorem auxDecls_mem_exists_idx {padLen idx : Nat} {ds : List LcMonoDecl}
    (h : IndexedAuxDecls padLen idx ds) {d : LcMonoDecl} (hd : d ∈ ds) :
    ∃ k, ∃ (hk : k < ds.length), ds[k] = d ∧ d.name = mkLiftSym padLen (idx + k) := by
  rcases List.getElem_of_mem hd with ⟨k, hk, rfl⟩
  exact ⟨k, hk, rfl, h.2 k hk⟩

theorem lambdaLift_arityOf_orig (m : LcMonoModule) {g : String}
    (hg : g ∈ allModuleNames m) :
    (lambdaLift m).arityOf g = m.arityOf g := by
  dsimp only [lambdaLift, LcMonoModule.arityOf]
  have ⟨_, hmap, _, haux⟩ := liftDecls_wf (liftPadLen m) m.decls 0
  have hnone : ((liftDecls (liftPadLen m) 0 m.decls).2.2).find? (·.name == g) = none := by
    refine find_none_of_forall_ne _ g (fun d hd heq => ?_)
    rcases auxDecls_mem_exists_idx haux hd with ⟨k, _, _, hnm⟩
    rw [← heq, hnm] at hg
    exact mkLiftSym_not_mem_allModuleNames m (0 + k) hg
  rw [List.find?_append, hnone, Option.none_or]
  have hlenEq := find_arity_eq_of_sig_eq (liftDecls (liftPadLen m) 0 m.decls).1 m.decls g hmap
  cases hf1 : ((liftDecls (liftPadLen m) 0 m.decls).1).find? (·.name == g) <;>
    cases hf2 : m.decls.find? (·.name == g) <;>
    simp_all

private theorem find_indexed_aux :
    ∀ (ds : List LcMonoDecl) (padLen base j : Nat) (hj : j < ds.length),
      IndexedAuxDecls padLen base ds →
      ds.find? (·.name == mkLiftSym padLen (base + j)) = some ds[j]
  | [], _, _, _, hj, _ => nomatch hj
  | d :: ds, padLen, base, j, hj, hidx => by
    have hd0 : d.name = mkLiftSym padLen (base + 0) :=
      hidx.2 0 (Nat.zero_lt_succ _)
    have htail : IndexedAuxDecls padLen (base + 1) ds := by
      refine ⟨fun x hx => hidx.1 x (List.mem_cons_of_mem d hx), fun k hk => ?_⟩
      have hk1 : k + 1 < (d :: ds).length := Nat.succ_lt_succ hk
      have hget := hidx.2 (k + 1) hk1
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hget
    cases j with
    | zero =>
      dsimp only [List.find?]
      simp [hd0]
    | succ j' =>
      have hj' : j' < ds.length := Nat.lt_of_succ_lt_succ hj
      have hne : (d.name == mkLiftSym padLen (base + (j' + 1))) = false := by
        rw [beq_eq_false_iff_ne, hd0]
        intro heq
        have hinj := mkLiftSym_inj heq
        omega
      dsimp only [List.find?]
      rw [hne]
      have hrec := find_indexed_aux ds padLen (base + 1) j' hj' htail
      have hadd : base + 1 + j' = base + (j' + 1) := by omega
      rw [hadd] at hrec
      simpa using hrec

theorem lambdaLift_arityOf_aux (m : LcMonoModule) (j : Nat)
    (hj : j < (liftDecls (liftPadLen m) 0 m.decls).2.2.length) :
    (lambdaLift m).arityOf (mkLiftSym (liftPadLen m) j) =
      some ((liftDecls (liftPadLen m) 0 m.decls).2.2[j]).params.length := by
  dsimp only [lambdaLift, LcMonoModule.arityOf]
  have ⟨_, _, _, haux⟩ := liftDecls_wf (liftPadLen m) m.decls 0
  have hf := find_indexed_aux (liftDecls (liftPadLen m) 0 m.decls).2.2 (liftPadLen m) 0 j hj haux
  rw [Nat.zero_add] at hf
  rw [List.find?_append, hf]
  rfl

/-! ## 5. Lower-Triangular Lifted Call Environment (`liftEnvΔ`) -/

/-- Exact `MWp` specification of a lifted top-level closure declaration `d` under `(ar', Δcur)`. -/
@[expose] def auxDeclSpec (ar' : PArity) (Δcur : PEnv) (d : LcMonoDecl) : PSpec :=
  fun as Q X =>
    as.length = d.params.length ∧
    MWp ar' Δcur MFEnv.empty PJEnv.empty (PValEnv.empty.bindAll d.params as) Q X d.body

/-- Extend `Δcur` with one lifted auxiliary declaration `d`. -/
@[expose] def addAuxDecl (ar' : PArity) (Δcur : PEnv) (d : LcMonoDecl) : PEnv :=
  fun f => if f = d.name then auxDeclSpec ar' Δcur d else Δcur f

/-- Left-to-right fold extending `Δcur` across bottom-up lifted auxiliary declarations. -/
@[expose] def addAuxDecls (ar' : PArity) : PEnv → List LcMonoDecl → PEnv
  | Δcur, [] => Δcur
  | Δcur, d :: ds => addAuxDecls ar' (addAuxDecl ar' Δcur d) ds

/-- Extended Tier-P/Mono environment equipping `Δ` with contracts for all lifted declarations of
`lambdaLift m`. -/
@[expose] def liftEnvΔ (m : LcMonoModule) (Δ : PEnv) : PEnv :=
  addAuxDecls (lambdaLift m).arityOf Δ (liftDecls (liftPadLen m) 0 m.decls).2.2

private theorem addAuxDecls_append (ar' : PArity) :
    ∀ (ds₁ ds₂ : List LcMonoDecl) (Δcur : PEnv),
      addAuxDecls ar' Δcur (ds₁ ++ ds₂) =
        addAuxDecls ar' (addAuxDecls ar' Δcur ds₁) ds₂
  | [], _, _ => rfl
  | d :: ds₁, ds₂, Δcur => addAuxDecls_append ar' ds₁ ds₂ (addAuxDecl ar' Δcur d)

private theorem addAuxDecls_eq_of_forall_ne (ar' : PArity) :
    ∀ (ds : List LcMonoDecl) (Δcur : PEnv) (f : String),
      (∀ d ∈ ds, f ≠ d.name) → addAuxDecls ar' Δcur ds f = Δcur f
  | [], _, _, _ => rfl
  | d :: ds, Δcur, f, hne => by
    dsimp only [addAuxDecls]
    rw [addAuxDecls_eq_of_forall_ne ar' ds (addAuxDecl ar' Δcur d) f
      (fun x hx => hne x (List.mem_cons_of_mem d hx))]
    dsimp only [addAuxDecl]
    rw [ite_eq_right (hne d (List.mem_cons_self ..))]

/-- `liftEnvΔ m Δ` preserves `Δ` identically on every declaration, extern, and `.const` name
appearing in `m` (`<= std3`). -/
theorem lambdaLift_env_eq_orig (m : LcMonoModule) (Δ : PEnv) {g : String}
    (hg : g ∈ allModuleNames m) :
    liftEnvΔ m Δ g = Δ g := by
  dsimp only [liftEnvΔ]
  have ⟨_, _, _, haux⟩ := liftDecls_wf (liftPadLen m) m.decls 0
  refine addAuxDecls_eq_of_forall_ne _ _ Δ g (fun d hd heq => ?_)
  rcases auxDecls_mem_exists_idx haux hd with ⟨k, _, _, hnm⟩
  rw [heq, hnm] at hg
  exact mkLiftSym_not_mem_allModuleNames m (0 + k) hg

theorem lambdaLift_env_eq_decl (m : LcMonoModule) (Δ : PEnv) {d : LcMonoDecl}
    (hd : d ∈ m.decls) :
    liftEnvΔ m Δ d.name = Δ d.name :=
  lambdaLift_env_eq_orig m Δ
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hd)))

private def liftEnvPrefix (m : LcMonoModule) (Δ : PEnv) (i : Nat) : PEnv :=
  addAuxDecls (lambdaLift m).arityOf Δ ((liftDecls (liftPadLen m) 0 m.decls).2.2.take i)

private theorem liftEnvPrefix_zero (m : LcMonoModule) (Δ : PEnv) :
    liftEnvPrefix m Δ 0 = Δ := rfl

private theorem liftEnvPrefix_full (m : LcMonoModule) (Δ : PEnv) :
    liftEnvPrefix m Δ (liftDecls (liftPadLen m) 0 m.decls).2.2.length = liftEnvΔ m Δ := by
  simp [liftEnvPrefix, liftEnvΔ]

private theorem liftEnvPrefix_succ (m : LcMonoModule) (Δ : PEnv) (j : Nat)
    (hj : j < (liftDecls (liftPadLen m) 0 m.decls).2.2.length) :
    liftEnvPrefix m Δ (j + 1) =
      addAuxDecl (lambdaLift m).arityOf (liftEnvPrefix m Δ j)
        ((liftDecls (liftPadLen m) 0 m.decls).2.2[j]) := by
  dsimp only [liftEnvPrefix]
  rw [List.take_succ_eq_append_getElem hj, addAuxDecls_append]
  rfl

private theorem liftEnvPrefix_unassigned (m : LcMonoModule) (Δ : PEnv) (i j : Nat)
    (hij : i ≤ j) (hj : j < (liftDecls (liftPadLen m) 0 m.decls).2.2.length) :
    liftEnvPrefix m Δ i ((liftDecls (liftPadLen m) 0 m.decls).2.2[j]).name =
      Δ ((liftDecls (liftPadLen m) 0 m.decls).2.2[j]).name := by
  dsimp only [liftEnvPrefix]
  have ⟨_, _, _, haux⟩ := liftDecls_wf (liftPadLen m) m.decls 0
  have hnm_j := haux.2 j hj
  rw [Nat.zero_add] at hnm_j
  refine addAuxDecls_eq_of_forall_ne _ _ Δ _ (fun d hd heq => ?_)
  rcases List.getElem_of_mem hd with ⟨k, hk, rfl⟩
  have hki : k < i := Nat.lt_of_lt_of_le hk (List.length_take_le i _)
  have hk_len : k < (liftDecls (liftPadLen m) 0 m.decls).2.2.length :=
    Nat.lt_of_lt_of_le hki (Nat.le_trans hij (Nat.le_of_lt hj))
  rw [List.getElem_take] at heq
  have hnm_k := haux.2 k hk_len
  rw [Nat.zero_add] at hnm_k
  rw [hnm_j, hnm_k] at heq
  have hinj := mkLiftSym_inj heq
  omega

private theorem liftEnvPrefix_step_le (m : LcMonoModule) {Δ : PEnv}
    (hfresh : LiftFreshEnv m Δ) (j : Nat)
    (hj : j < (liftDecls (liftPadLen m) 0 m.decls).2.2.length) :
    PEnv.le (liftEnvPrefix m Δ j) (liftEnvPrefix m Δ (j + 1)) := by
  rw [liftEnvPrefix_succ m Δ j hj]
  intro f as Q X h
  dsimp only [addAuxDecl]
  by_cases hf : f = ((liftDecls (liftPadLen m) 0 m.decls).2.2[j]).name
  · subst hf
    rw [liftEnvPrefix_unassigned m Δ j j (Nat.le_refl j) hj] at h
    have ⟨_, _, _, haux⟩ := liftDecls_wf (liftPadLen m) m.decls 0
    have hnm := haux.2 j hj
    rw [Nat.zero_add] at hnm
    rw [hnm] at h
    exact False.elim (hfresh j as Q X h)
  · rw [ite_eq_right hf]; exact h

private theorem liftEnvPrefix_le (m : LcMonoModule) {Δ : PEnv}
    (hfresh : LiftFreshEnv m Δ) :
    ∀ {i j : Nat}, i ≤ j → j ≤ (liftDecls (liftPadLen m) 0 m.decls).2.2.length →
      PEnv.le (liftEnvPrefix m Δ i) (liftEnvPrefix m Δ j)
  | _, 0, hi, _ => by
    have hi0 : _ = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact PEnv.le_refl _
  | i, j + 1, hij, hj1 => by
    by_cases heq : i = j + 1
    · subst heq; exact PEnv.le_refl _
    · have hij' : i ≤ j := by omega
      exact PEnv.le_trans
        (liftEnvPrefix_le m hfresh hij' (Nat.le_of_succ_le hj1))
        (liftEnvPrefix_step_le m hfresh j (Nat.lt_of_succ_le hj1))

private theorem liftEnvPrefix_lookup_after (m : LcMonoModule) (Δ : PEnv) :
    ∀ (j i : Nat) (hj : j < (liftDecls (liftPadLen m) 0 m.decls).2.2.length),
      j + 1 ≤ i → i ≤ (liftDecls (liftPadLen m) 0 m.decls).2.2.length →
      liftEnvPrefix m Δ i ((liftDecls (liftPadLen m) 0 m.decls).2.2[j]).name =
        auxDeclSpec (lambdaLift m).arityOf (liftEnvPrefix m Δ j)
          ((liftDecls (liftPadLen m) 0 m.decls).2.2[j])
  | _, 0, _, hle, _ => nomatch hle
  | j, k + 1, hj, hjk, hk1 => by
    rw [liftEnvPrefix_succ m Δ k (Nat.lt_of_succ_le hk1)]
    by_cases hjeq : j = k
    · subst hjeq
      dsimp only [addAuxDecl]
      simp
    · have hjk' : j + 1 ≤ k := by omega
      have ⟨_, _, _, haux⟩ := liftDecls_wf (liftPadLen m) m.decls 0
      have hnm_j := haux.2 j hj
      have hnm_k := haux.2 k (Nat.lt_of_succ_le hk1)
      rw [Nat.zero_add] at hnm_j hnm_k
      have hne : ((liftDecls (liftPadLen m) 0 m.decls).2.2[j]).name ≠
          ((liftDecls (liftPadLen m) 0 m.decls).2.2[k]).name := by
        rw [hnm_j, hnm_k]
        intro heq
        have hinj := mkLiftSym_inj heq
        omega
      dsimp only [addAuxDecl]
      rw [ite_eq_right hne]
      exact liftEnvPrefix_lookup_after m Δ j k hj hjk' (Nat.le_of_succ_le hk1)

/-! ## 6. Environment Simulation Invariant (`LiftEnvSim`) -/

/-- Relational invariant connecting pre-lifting `(F, ρ)` under lexical `scope` to post-lifting
`(MFEnv.empty, ρ')` under `(ar', Δcur)`:
- Outside `paramIds scope`, both `F` and `ρ` are `none`.
- Every variable in `paramIds scope` is bound to `some _` in `ρ'`.
- Value variables (`F z = none`) satisfy `ρ' z = ρ z`.
- Local function variables (`F z = some (a, Sz)`) satisfy `ρ z = none`, `a > 0`, and `ρ' z` is a
  partially-applied closure `.clo auxName (capVals.length + a) capVals` whose target `auxName` in
  `Δcur` simulates `Sz`. -/
structure LiftEnvSim (ar' : PArity) (Δcur : PEnv) (scope : List LcParam)
    (F : MFEnv) (ρ ρ' : PValEnv) : Prop where
  out_none : ∀ z, z ∉ paramIds scope → F z = none ∧ ρ z = none
  in_dom   : ∀ z ∈ paramIds scope, ∃ v, ρ' z = some v
  val_eq   : ∀ z ∈ paramIds scope, F z = none → ρ' z = ρ z
  fun_clo  : ∀ z ∈ paramIds scope, ∀ arity Sz, F z = some (arity, Sz) →
    ρ z = none ∧ 0 < arity ∧
    ∃ (auxName : String) (capVals : List PVal),
      ρ' z = some (.clo auxName (capVals.length + arity) capVals) ∧
      ar' auxName = some (capVals.length + arity) ∧
      ∀ args P E, args.length = arity → Sz args P E →
        Δcur auxName (capVals ++ args) P E

private theorem LiftEnvSim.mono_env {ar' : PArity} {Δ₁ Δ₂ : PEnv} (hΔ : PEnv.le Δ₁ Δ₂)
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δ₁ scope F ρ ρ') :
    LiftEnvSim ar' Δ₂ scope F ρ ρ' where
  out_none := h.out_none
  in_dom := h.in_dom
  val_eq := h.val_eq
  fun_clo := fun z hz arity Sz hFz => by
    rcases h.fun_clo z hz arity Sz hFz with ⟨hρ0, ha, auxName, capVals, hρ', har', hcall⟩
    exact ⟨hρ0, ha, auxName, capVals, hρ', har',
      fun args P E hlen hSz => hΔ auxName _ P E (hcall args P E hlen hSz)⟩

private theorem LiftEnvSim.scope_equiv {ar' : PArity} {Δcur : PEnv}
    {s₁ s₂ : List LcParam} (heq : ∀ z, z ∈ paramIds s₁ ↔ z ∈ paramIds s₂)
    {F : MFEnv} {ρ ρ' : PValEnv} (h : LiftEnvSim ar' Δcur s₁ F ρ ρ') :
    LiftEnvSim ar' Δcur s₂ F ρ ρ' where
  out_none := fun z hz => h.out_none z (fun hm => hz ((heq z).mp hm))
  in_dom := fun z hz => h.in_dom z ((heq z).mpr hz)
  val_eq := fun z hz => h.val_eq z ((heq z).mpr hz)
  fun_clo := fun z hz => h.fun_clo z ((heq z).mpr hz)

private theorem LiftEnvSim.lookup_some {ar' : PArity} {Δcur : PEnv}
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δcur scope F ρ ρ') {x : Nat} {v : PVal} (hx : ρ x = some v) :
    ρ' x = some v := by
  by_cases hmem : x ∈ paramIds scope
  · cases hFx : F x with
    | none => rw [h.val_eq x hmem hFx, hx]
    | some p =>
      rcases h.fun_clo x hmem p.1 p.2 hFx with ⟨hnone, _⟩
      rw [hnone] at hx
      nomatch hx
  · rw [(h.out_none x hmem).2] at hx
    nomatch hx

private theorem LiftEnvSim.evalArg_some {ar' : PArity} {Δcur : PEnv}
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δcur scope F ρ ρ') (a : LcArg) {v : PVal}
    (ha : ρ.evalArg a = some v) : ρ'.evalArg a = some v := by
  cases a with
  | erased => exact ha
  | var x => exact h.lookup_some ha

private theorem LiftEnvSim.evalArgs_some {ar' : PArity} {Δcur : PEnv}
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δcur scope F ρ ρ') :
    ∀ (as : List LcArg) {vs : List PVal},
      ρ.evalArgs as = some vs → ρ'.evalArgs as = some vs
  | [], _, ha => ha
  | a :: as, _, ha => by
    dsimp only [PValEnv.evalArgs] at ha ⊢
    cases h1 : ρ.evalArg a <;> cases h2 : ρ.evalArgs as <;> simp [h1, h2] at ha
    subst ha
    rw [h.evalArg_some a h1, h.evalArgs_some as h2]

private theorem LiftEnvSim.step_let {ar' : PArity} {Δcur : PEnv}
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δcur scope F ρ ρ') (x : Nat) (ty : LcTy) (r : PVal) :
    LiftEnvSim ar' Δcur ({ id := x, ty := ty } :: scope)
      (F.erase x) (ρ.set x r) (ρ'.set x r) where
  out_none := fun z hz => by
    dsimp only [paramIds, List.map] at hz
    have hzx : z ≠ x := fun heq => hz (List.mem_cons.mpr (.inl heq))
    have hzs : z ∉ paramIds scope := fun hm => hz (List.mem_cons.mpr (.inr hm))
    simp [MFEnv.erase, PValEnv.set, hzx, h.out_none z hzs]
  in_dom := fun z hz => by
    dsimp only [paramIds, List.map] at hz
    by_cases hzx : z = x
    · subst hzx; exact ⟨r, by simp [PValEnv.set]⟩
    · rcases List.mem_cons.mp hz with h0 | hzs
      · exact False.elim (hzx h0)
      · simp only [PValEnv.set, hzx, ↓reduceIte]
        exact h.in_dom z hzs
  val_eq := fun z hz hFz => by
    dsimp only [paramIds, List.map] at hz
    by_cases hzx : z = x
    · subst hzx; simp [PValEnv.set]
    · rcases List.mem_cons.mp hz with h0 | hzs
      · exact False.elim (hzx h0)
      · simp only [MFEnv.erase, hzx, ↓reduceIte] at hFz
        simp only [PValEnv.set, hzx, ↓reduceIte]
        exact h.val_eq z hzs hFz
  fun_clo := fun z hz arity Sz hFz => by
    dsimp only [paramIds, List.map] at hz
    by_cases hzx : z = x
    · subst hzx; simp [MFEnv.erase] at hFz
    · rcases List.mem_cons.mp hz with h0 | hzs
      · exact False.elim (hzx h0)
      · simp only [MFEnv.erase, hzx, ↓reduceIte] at hFz
        simp only [PValEnv.set, hzx, ↓reduceIte]
        exact h.fun_clo z hzs arity Sz hFz

private theorem bindAll_mem_isSome :
    ∀ (ps : List LcParam) (vs : List PVal) (ρ : PValEnv) {z : Nat},
      vs.length = ps.length → z ∈ paramIds ps → ∃ v, (ρ.bindAll ps vs) z = some v
  | [], [], _, _, _, h => nomatch h
  | p :: ps, v :: vs, ρ, z, hlen, hz => by
    dsimp only [PValEnv.bindAll]
    have hlen' : vs.length = ps.length := Nat.succ.inj hlen
    by_cases hps : z ∈ paramIds ps
    · exact bindAll_mem_isSome ps vs (ρ.set p.id v) hlen' hps
    · dsimp only [paramIds, List.map] at hz
      rcases List.mem_cons.mp hz with rfl | hr
      · rw [PValEnv.bindAll_eq_of_not_mem _ ps vs hps]
        exact ⟨v, by simp [PValEnv.set]⟩
      · exact False.elim (hps hr)

private theorem LiftEnvSim.step_params {ar' : PArity} {Δcur : PEnv}
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δcur scope F ρ ρ') (ps : List LcParam) (vs : List PVal)
    (hlen : vs.length = ps.length) :
    LiftEnvSim ar' Δcur (ps.reverse ++ scope)
      (F.eraseList (paramIds ps)) (ρ.bindAll ps vs) (ρ'.bindAll ps vs) := by
  have hmemPs : ∀ z, z ∈ paramIds (ps.reverse ++ scope) ↔ z ∈ paramIds ps ∨ z ∈ paramIds scope := by
    intro z
    simp [paramIds]
  refine {
    out_none := fun z hz => ?_
    in_dom := fun z hz => ?_
    val_eq := fun z hz hFz => ?_
    fun_clo := fun z hz arity Sz hFz => ?_
  }
  · rw [hmemPs] at hz
    have h1 : z ∉ paramIds ps := fun hm => hz (.inl hm)
    have h2 : z ∉ paramIds scope := fun hm => hz (.inr hm)
    rw [MFEnv.eraseList_eq_of_not_mem F _ h1, PValEnv.bindAll_eq_of_not_mem ρ ps vs h1]
    exact h.out_none z h2
  · rw [hmemPs] at hz
    by_cases h1 : z ∈ paramIds ps
    · exact bindAll_mem_isSome ps vs ρ' hlen h1
    · rcases hz with h0 | h2
      · exact False.elim (h1 h0)
      · rw [PValEnv.bindAll_eq_of_not_mem ρ' ps vs h1]
        exact h.in_dom z h2
  · rw [hmemPs] at hz
    by_cases h1 : z ∈ paramIds ps
    · exact PValEnv.bindAll_mem_agree ps vs ρ' ρ hlen h1
    · rcases hz with h0 | h2
      · exact False.elim (h1 h0)
      · rw [MFEnv.eraseList_eq_of_not_mem F _ h1] at hFz
        rw [PValEnv.bindAll_eq_of_not_mem ρ' ps vs h1,
            PValEnv.bindAll_eq_of_not_mem ρ ps vs h1]
        exact h.val_eq z h2 hFz
  · rw [hmemPs] at hz
    by_cases h1 : z ∈ paramIds ps
    · rw [MFEnv.eraseList_eq_none_of_mem F _ h1] at hFz
      nomatch hFz
    · rcases hz with h0 | h2
      · exact False.elim (h1 h0)
      · rw [MFEnv.eraseList_eq_of_not_mem F _ h1] at hFz
        rw [PValEnv.bindAll_eq_of_not_mem ρ ps vs h1,
            PValEnv.bindAll_eq_of_not_mem ρ' ps vs h1]
        exact h.fun_clo z h2 arity Sz hFz

private theorem LiftEnvSim.init_decl (ar' : PArity) (Δcur : PEnv)
    (ps : List LcParam) (as : List PVal) (hlen : as.length = ps.length) :
    LiftEnvSim ar' Δcur ps.reverse MFEnv.empty
      (PValEnv.empty.bindAll ps as) (PValEnv.empty.bindAll ps as) := by
  have hempty : LiftEnvSim ar' Δcur [] MFEnv.empty PValEnv.empty PValEnv.empty := {
    out_none := fun _ _ => ⟨rfl, rfl⟩
    in_dom := fun _ h => nomatch h
    val_eq := fun _ h => nomatch h
    fun_clo := fun _ h => nomatch h
  }
  have hstep := hempty.step_params ps as hlen
  have hF : MFEnv.empty.eraseList (paramIds ps) = MFEnv.empty := by
    funext i
    by_cases hi : i ∈ paramIds ps
    · exact MFEnv.eraseList_eq_none_of_mem MFEnv.empty _ hi
    · exact MFEnv.eraseList_eq_of_not_mem MFEnv.empty _ hi
  rw [List.append_nil, hF] at hstep
  exact hstep

private theorem evalArgs_caps_isSome {ar' : PArity} {Δcur : PEnv}
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δcur scope F ρ ρ') :
    ∀ (caps : List LcParam),
      (∀ p ∈ caps, p.id ∈ paramIds scope) →
      ∃ capVals, ρ'.evalArgs (caps.map fun p => LcArg.var p.id) = some capVals ∧
        capVals.length = caps.length
  | [], _ => ⟨[], rfl, rfl⟩
  | p :: cs, hsub => by
    rcases h.in_dom p.id (hsub p (List.mem_cons_self ..)) with ⟨v, hv⟩
    rcases evalArgs_caps_isSome h cs (fun q hq => hsub q (List.mem_cons_of_mem p hq)) with
      ⟨vs, hvs, hlen⟩
    refine ⟨v :: vs, ?_, by simp [hlen]⟩
    dsimp only [List.map, PValEnv.evalArgs, PValEnv.evalArg]
    rw [hv, hvs]

private theorem bindAll_append :
    ∀ (ps₁ ps₂ : List LcParam) (vs₁ vs₂ : List PVal) (ρ : PValEnv),
      vs₁.length = ps₁.length →
      ρ.bindAll (ps₁ ++ ps₂) (vs₁ ++ vs₂) = (ρ.bindAll ps₁ vs₁).bindAll ps₂ vs₂
  | [], _, [], _, _, _ => rfl
  | _ :: _, _, [], _, _, h | [], _, _ :: _, _, _, h => nomatch h
  | p :: ps₁, ps₂, v :: vs₁, vs₂, ρ, hlen =>
    bindAll_append ps₁ ps₂ vs₁ vs₂ (ρ.set p.id v) (Nat.succ.inj hlen)

private theorem bindAll_caps_lookup :
    ∀ (caps : List LcParam) (capVals : List PVal) (ρ₀ ρ' : PValEnv) {z : Nat},
      NoDupNats (paramIds caps) →
      ρ'.evalArgs (caps.map fun p => LcArg.var p.id) = some capVals →
      z ∈ paramIds caps →
      (ρ₀.bindAll caps capVals) z = ρ' z
  | [], _, _, _, _, _, _, hz => nomatch hz
  | p :: cs, capVals, ρ₀, ρ', z, hnd, hev, hz => by
    dsimp only [paramIds, List.map] at hz
    rcases hnd with ⟨hnot, hndCs⟩
    dsimp only [List.map, PValEnv.evalArgs, PValEnv.evalArg] at hev
    cases hv : ρ' p.id <;>
      cases hvs : ρ'.evalArgs (cs.map fun q => LcArg.var q.id) <;>
      simp [hv, hvs] at hev
    subst hev
    dsimp only [PValEnv.bindAll]
    rcases List.mem_cons.mp hz with rfl | hcs
    · rw [PValEnv.bindAll_eq_of_not_mem _ cs _ hnot]
      simp [PValEnv.set, hv]
    · exact bindAll_caps_lookup cs _ (ρ₀.set p.id _) ρ' hndCs hvs hcs

private theorem LiftEnvSim.enter_fun_body {ar' : PArity} {Δcur : PEnv}
    {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (h : LiftEnvSim ar' Δcur scope F ρ ρ')
    (ps : List LcParam) (body : LcMonoCode)
    (capVals args : List PVal)
    (hcapEv : ρ'.evalArgs ((computeCaps scope ps body).map fun p => LcArg.var p.id) = some capVals)
    (hcapLen : capVals.length = (computeCaps scope ps body).length)
    (hargLen : args.length = ps.length) :
    (∀ u ∈ body.freeVars,
      (if decide (u ∈ paramIds (ps.reverse ++ computeCaps scope ps body)) then
        (F.eraseList (paramIds ps)) u else none) = (F.eraseList (paramIds ps)) u) ∧
    (∀ u ∈ body.freeVars,
      (if decide (u ∈ paramIds (ps.reverse ++ computeCaps scope ps body)) then
        (ρ.bindAll ps args) u else none) = (ρ.bindAll ps args) u) ∧
    LiftEnvSim ar' Δcur (ps.reverse ++ computeCaps scope ps body)
      (fun u => if decide (u ∈ paramIds (ps.reverse ++ computeCaps scope ps body)) then
        (F.eraseList (paramIds ps)) u else none)
      (fun u => if decide (u ∈ paramIds (ps.reverse ++ computeCaps scope ps body)) then
        (ρ.bindAll ps args) u else none)
      (PValEnv.empty.bindAll (computeCaps scope ps body ++ ps) (capVals ++ args)) := by
  let caps := computeCaps scope ps body
  have hmemInner : ∀ u, u ∈ paramIds (ps.reverse ++ caps) ↔
      u ∈ paramIds ps ∨ u ∈ paramIds caps := by
    intro u; simp [paramIds]
  have hF_agree : ∀ u ∈ body.freeVars,
      (if decide (u ∈ paramIds (ps.reverse ++ caps)) then (F.eraseList (paramIds ps)) u else none) =
        (F.eraseList (paramIds ps)) u := by
    intro u hu
    by_cases hps : u ∈ paramIds ps
    · have hin : u ∈ paramIds (ps.reverse ++ caps) := (hmemInner u).mpr (.inl hps)
      simp [hin]
    · by_cases hsc : u ∈ paramIds scope
      · have hcp : u ∈ paramIds caps :=
          (mem_paramIds_computeCaps scope ps body u).mpr
            ⟨hsc, mem_eraseNats_of_not_mem hu hps⟩
        have hin : u ∈ paramIds (ps.reverse ++ caps) := (hmemInner u).mpr (.inr hcp)
        simp [hin]
      · have hout : u ∉ paramIds (ps.reverse ++ caps) := by
          rw [hmemInner]
          rintro (h1 | h2)
          · exact hps h1
          · exact hsc ((mem_paramIds_computeCaps scope ps body u).mp h2).1
        simp only [hout, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [MFEnv.eraseList_eq_of_not_mem F _ hps, (h.out_none u hsc).1]
  have hρ_agree : ∀ u ∈ body.freeVars,
      (if decide (u ∈ paramIds (ps.reverse ++ caps)) then (ρ.bindAll ps args) u else none) =
        (ρ.bindAll ps args) u := by
    intro u hu
    by_cases hps : u ∈ paramIds ps
    · have hin : u ∈ paramIds (ps.reverse ++ caps) := (hmemInner u).mpr (.inl hps)
      simp [hin]
    · by_cases hsc : u ∈ paramIds scope
      · have hcp : u ∈ paramIds caps :=
          (mem_paramIds_computeCaps scope ps body u).mpr
            ⟨hsc, mem_eraseNats_of_not_mem hu hps⟩
        have hin : u ∈ paramIds (ps.reverse ++ caps) := (hmemInner u).mpr (.inr hcp)
        simp [hin]
      · have hout : u ∉ paramIds (ps.reverse ++ caps) := by
          rw [hmemInner]
          rintro (h1 | h2)
          · exact hps h1
          · exact hsc ((mem_paramIds_computeCaps scope ps body u).mp h2).1
        simp only [hout, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [PValEnv.bindAll_eq_of_not_mem ρ ps args hps, (h.out_none u hsc).2]
  refine ⟨hF_agree, hρ_agree, ?_⟩
  have hbindSplit : PValEnv.empty.bindAll (caps ++ ps) (capVals ++ args) =
      (PValEnv.empty.bindAll caps capVals).bindAll ps args :=
    bindAll_append caps ps capVals args PValEnv.empty hcapLen
  have hndCaps : NoDupNats (paramIds caps) := nodup_paramIds_computeCaps scope ps body
  refine {
    out_none := fun z hz => by simp [hz]
    in_dom := fun z hz => ?_
    val_eq := fun z hz hFz => ?_
    fun_clo := fun z hz arity Sz hFz => ?_
  }
  · have hmemApp : z ∈ paramIds (caps ++ ps) := by
      rw [paramIds, List.map_append, List.mem_append]
      rcases (hmemInner z).mp hz with h1 | h2
      · exact .inr h1
      · exact .inl h2
    exact bindAll_mem_isSome (caps ++ ps) (capVals ++ args) PValEnv.empty
      (by simp [caps, hcapLen, hargLen]) hmemApp
  · simp only [hz, decide_true, ↓reduceIte] at hFz ⊢
    rw [hbindSplit]
    by_cases hps : z ∈ paramIds ps
    · exact PValEnv.bindAll_mem_agree ps args _ ρ hargLen hps
    · rcases (hmemInner z).mp hz with h0 | hcp
      · exact False.elim (hps h0)
      · rw [MFEnv.eraseList_eq_of_not_mem F _ hps] at hFz
        rw [PValEnv.bindAll_eq_of_not_mem _ ps args hps,
            PValEnv.bindAll_eq_of_not_mem ρ ps args hps,
            bindAll_caps_lookup caps capVals PValEnv.empty ρ' hndCaps hcapEv hcp]
        exact h.val_eq z ((mem_paramIds_computeCaps scope ps body z).mp hcp).1 hFz
  · simp only [hz, decide_true, ↓reduceIte] at hFz ⊢
    rw [hbindSplit]
    by_cases hps : z ∈ paramIds ps
    · rw [MFEnv.eraseList_eq_none_of_mem F _ hps] at hFz
      nomatch hFz
    · rcases (hmemInner z).mp hz with h0 | hcp
      · exact False.elim (hps h0)
      · rw [MFEnv.eraseList_eq_of_not_mem F _ hps] at hFz
        rw [PValEnv.bindAll_eq_of_not_mem ρ ps args hps,
            PValEnv.bindAll_eq_of_not_mem _ ps args hps,
            bindAll_caps_lookup caps capVals PValEnv.empty ρ' hndCaps hcapEv hcp]
        exact h.fun_clo z ((mem_paramIds_computeCaps scope ps body z).mp hcp).1 arity Sz hFz

/-! ## 7. Value & Code Weakest-Precondition Simulation (`MVal_lift_sim`, `liftCode_sim`) -/

/-- Slice witness: `emitted` appears inside `allAux` at offset `idx0`. -/
@[expose] def IsAuxSlice (allAux : List LcMonoDecl) (idx0 : Nat)
    (emitted : List LcMonoDecl) : Prop :=
  idx0 + emitted.length ≤ allAux.length ∧
  ∀ k (hk : k < emitted.length), allAux[idx0 + k]? = some emitted[k]

private theorem isAuxSlice_split {allAux : List LcMonoDecl} {idx0 : Nat}
    {s₁ s₂ : List LcMonoDecl} (h : IsAuxSlice allAux idx0 (s₁ ++ s₂)) :
    IsAuxSlice allAux idx0 s₁ ∧ IsAuxSlice allAux (idx0 + s₁.length) s₂ := by
  rcases h with ⟨hlen, hget⟩
  rw [List.length_append] at hlen
  refine ⟨⟨by omega, fun k hk => ?_⟩, ⟨by omega, fun k hk => ?_⟩⟩
  · have hkAll : k < (s₁ ++ s₂).length := by rw [List.length_append]; omega
    have hg := hget k hkAll
    rwa [List.getElem_append_left hk] at hg
  · have hkAll : s₁.length + k < (s₁ ++ s₂).length := by rw [List.length_append]; omega
    have hg := hget (s₁.length + k) hkAll
    have hge : s₁.length ≤ s₁.length + k := Nat.le_add_right ..
    rw [List.getElem_append_right hge] at hg
    have hadd : idx0 + (s₁.length + k) = idx0 + s₁.length + k := by omega
    rw [← hadd]
    simpa using hg

private theorem MVal_lift_sim (m : LcMonoModule) {Δ Δ_t : PEnv}
    (hΔ : PEnv.le Δ Δ_t) {scope : List LcParam} {F : MFEnv} {ρ ρ' : PValEnv}
    (hsim : LiftEnvSim (lambdaLift m).arityOf Δ_t scope F ρ ρ')
    {ty : LcTy} {v : LcMonoVal} {K₁ K₂ : PPost} {X₁ X₂ : PXPost}
    (hconsts : ∀ g ∈ valConsts v, g ∈ allModuleNames m)
    (hK : ∀ r, K₁ r → K₂ r) (hX : ∀ err, X₁ err → X₂ err)
    (h : MVal.wp m.arityOf Δ F ρ ty v K₁ X₁) :
    MVal.wp (lambdaLift m).arityOf Δ_t MFEnv.empty ρ' ty v K₂ X₂ := by
  cases v with
  | lit l => cases l <;> exact hK _ h
  | erased => exact hK _ h
  | copy x =>
    dsimp only [MVal.wp] at h ⊢
    cases hx : ρ x with
    | none => simp [hx] at h
    | some r =>
      simp only [hx] at h
      rw [hsim.lookup_some hx]
      exact hK r h
  | ctor layout as =>
    dsimp only [MVal.wp] at h ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h
      rw [hsim.evalArgs_some as has]
      cases hmk : mkMonoCtor ty layout vs with
      | none => simp [hmk] at h
      | some r => simp only [hmk] at h ⊢; exact hK r h
  | proj ci fi x =>
    dsimp only [MVal.wp] at h ⊢
    cases hx : ρ x with
    | none => simp [hx] at h
    | some xv =>
      simp only [hx] at h
      rw [hsim.lookup_some hx]
      dsimp only [Option.bind] at h ⊢
      cases hp : evalMonoProj ci fi xv with
      | none => simp [hp] at h
      | some r => simp only [hp] at h ⊢; exact hK r h
  | box t x =>
    dsimp only [MVal.wp] at h ⊢
    cases hx : ρ x with
    | none => simp [hx] at h
    | some xv =>
      simp only [hx] at h
      rw [hsim.lookup_some hx]
      dsimp only [Option.bind] at h ⊢
      cases hb : PVal.box t xv with
      | none => simp [hb] at h
      | some r => simp only [hb] at h ⊢; exact hK r h
  | unbox x =>
    dsimp only [MVal.wp] at h ⊢
    cases hx : ρ x with
    | none => simp [hx] at h
    | some xv =>
      simp only [hx] at h
      rw [hsim.lookup_some hx]
      dsimp only [Option.bind] at h ⊢
      cases hu : PVal.unbox ty xv with
      | none => simp [hu] at h
      | some r => simp only [hu] at h ⊢; exact hK r h
  | const g as =>
    have hg : g ∈ allModuleNames m := hconsts g (List.mem_singleton.mpr rfl)
    have harEq : (lambdaLift m).arityOf g = m.arityOf g := lambdaLift_arityOf_orig m hg
    dsimp only [MVal.wp] at h ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h
      rw [hsim.evalArgs_some as has, harEq]
      dsimp only
      by_cases hoob : (g == "outOfBounds._redArg") = true
      · rw [ite_eq_left hoob] at h ⊢
        cases vs with
        | nil => exact False.elim h
        | cons dv tl =>
          cases tl with
          | nil => exact hK dv h
          | cons _ _ => exact False.elim h
      · rw [ite_eq_right hoob] at h ⊢
        by_cases hprim : pIsPrimName g = true
        · rw [ite_eq_left hprim] at h ⊢
          cases hp : primP g vs with
          | some r => simp only [hp] at h ⊢; exact hK r h
          | none =>
            simp only [hp] at h ⊢
            cases hga : m.arityOf g with
            | none => simp [hga] at h
            | some a =>
              simp only [hga] at h ⊢
              by_cases hlt : vs.length < a
              · rw [ite_eq_left hlt] at h ⊢; exact hK _ h
              · rw [ite_eq_right hlt] at h; exact False.elim h
        · rw [ite_eq_right hprim] at h ⊢
          cases hga : m.arityOf g with
          | none =>
            simp only [hga] at h ⊢
            rcases h with ⟨P, E, hcall, hP, hE⟩
            exact ⟨P, E, hΔ g vs P E hcall, fun r hr => hK r (hP r hr),
              fun c hc => hX c (hE c hc)⟩
          | some a =>
            simp only [hga] at h ⊢
            by_cases hlt : vs.length < a
            · rw [ite_eq_left hlt] at h ⊢; exact hK _ h
            · rw [ite_eq_right hlt] at h ⊢
              by_cases heq : vs.length = a
              · rw [ite_eq_left heq] at h ⊢
                rcases h with ⟨P, E, hcall, hP, hE⟩
                exact ⟨P, E, hΔ g vs P E hcall, fun r hr => hK r (hP r hr),
                  fun c hc => hX c (hE c hc)⟩
              · rw [ite_eq_right heq] at h ⊢
                by_cases ha0 : a = 0
                · rw [ite_eq_left ha0] at h; exact False.elim h
                · rw [ite_eq_right ha0] at h ⊢
                  rcases h with ⟨P, E, hcall, hP, hE⟩
                  exact ⟨P, E, hΔ g (vs.take a) P E hcall,
                    fun r hr => PApply_conseq hΔ hK hX r (vs.drop a) (hP r hr),
                    fun c hc => hX c (hE c hc)⟩
  | fvar f as =>
    dsimp only [MVal.wp] at h ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h
      rw [hsim.evalArgs_some as has]
      dsimp only [MFEnv.empty]
      cases hFf : F f with
      | none =>
        rw [hFf] at h
        dsimp only at h
        cases hrf : ρ f with
        | none => simp [hrf] at h
        | some fn =>
          simp only [hrf] at h
          rw [hsim.lookup_some hrf]
          dsimp only
          by_cases hemp : vs.isEmpty = true
          · rw [ite_eq_left hemp] at h ⊢; exact hK fn h
          · rw [ite_eq_right hemp] at h ⊢
            exact PApply_conseq hΔ hK hX fn vs h
      | some entry =>
        rw [hFf] at h
        rcases entry with ⟨arity, Sf⟩
        dsimp only at h
        by_cases hbad : arity = 0 ∨ vs.length < arity
        · rw [ite_eq_left hbad] at h; exact False.elim h
        · rw [ite_eq_right hbad] at h
          have hfInScope : f ∈ paramIds scope :=
            Classical.byContradiction fun hnot => by
              rw [(hsim.out_none f hnot).1] at hFf
              nomatch hFf
          rcases hsim.fun_clo f hfInScope arity Sf hFf with
            ⟨_, harPos, auxName, capVals, hρ'f, _, hcallAux⟩
          rw [hρ'f]
          dsimp only
          have hemp : vs.isEmpty = false := by
            cases vs with
            | nil => dsimp [List.length] at hbad; omega
            | cons _ _ => rfl
          rw [ite_eq_right (by simp [hemp])]
          unfold PApply
          rw [ite_eq_right (by simp [hemp])]
          have hremEq : capVals.length + arity - capVals.length = arity :=
            Nat.add_sub_cancel_left ..
          have hrem0 : ¬ (capVals.length + arity - capVals.length = 0) := by omega
          have hnlt : ¬ (vs.length < capVals.length + arity - capVals.length) := by omega
          rw [dite_eq_right hrem0, dite_eq_right hnlt]
          by_cases heq : vs.length = arity
          · rw [ite_eq_left heq] at h
            have heq' : vs.length = capVals.length + arity - capVals.length := by omega
            rw [dite_eq_left heq']
            rcases h with ⟨P, E, hSf, hP, hE⟩
            exact ⟨P, E, hcallAux vs P E heq hSf,
              fun r hr => hK r (hP r hr), fun c hc => hX c (hE c hc)⟩
          · rw [ite_eq_right heq] at h
            have heq' : ¬ (vs.length = capVals.length + arity - capVals.length) := by omega
            rw [dite_eq_right heq', hremEq]
            rcases h with ⟨P, E, hSf, hP, hE⟩
            have htakeLen : (vs.take arity).length = arity := by simp; omega
            exact ⟨P, E, hcallAux (vs.take arity) P E htakeLen hSf,
              fun r hr => PApply_conseq hΔ hK hX r (vs.drop arity) (hP r hr),
              fun c hc => hX c (hE c hc)⟩

mutual
/-- Core bottom-up WP simulation for `liftCode`. -/
private theorem liftCode_sim (m : LcMonoModule) {Δ : PEnv} (hfresh : LiftFreshEnv m Δ) :
    ∀ (c : LcMonoCode) (scope : List LcParam) (idx0 : Nat)
      (_ : IsAuxSlice (liftDecls (liftPadLen m) 0 m.decls).2.2 idx0
        (liftCode (liftPadLen m) scope idx0 c).2.2)
      (_ : ∀ g ∈ codeConsts c, g ∈ allModuleNames m)
      {Δ_t : PEnv}
      (_ : PEnv.le (liftEnvPrefix m Δ (liftCode (liftPadLen m) scope idx0 c).2.1) Δ_t)
      {F : MFEnv} {J J' : PJEnv} {ρ ρ' : PValEnv} {Q : PPost} {X : PXPost}
      (_ : LiftEnvSim (lambdaLift m).arityOf (liftEnvPrefix m Δ idx0) scope F ρ ρ')
      (_ : ∀ j ∈ c.freeJps, ∀ vs, J j vs → J' j vs)
      (_ : MWp m.arityOf Δ F J ρ Q X c),
      MWp (lambdaLift m).arityOf Δ_t MFEnv.empty J' ρ' Q X
        (liftCode (liftPadLen m) scope idx0 c).1
  | .let_ x ty v k, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    hsim, hJ, h => by
    dsimp only [liftCode, MWp, codeConsts, LcMonoCode.freeJps] at hslice hconsts hΔ_t hJ h ⊢
    have ⟨_, hidxK, _⟩ :=
      liftCode_wf (liftPadLen m) k ({ id := x, ty := ty } :: scope) idx0
    have hidxLe : idx0 ≤ (liftCode (liftPadLen m) ({ id := x, ty := ty } :: scope) idx0 k).2.1 :=
      by omega
    have hBound : (liftCode (liftPadLen m) ({ id := x, ty := ty } :: scope) idx0 k).2.1 ≤
        (liftDecls (liftPadLen m) 0 m.decls).2.2.length := by
      rw [hidxK]; exact hslice.1
    have h0_le_t : PEnv.le (liftEnvPrefix m Δ idx0) Δ_t :=
      PEnv.le_trans (liftEnvPrefix_le m hfresh hidxLe hBound) hΔ_t
    have hΔ_le_t : PEnv.le Δ Δ_t :=
      PEnv.le_trans
        (liftEnvPrefix_le m hfresh (Nat.zero_le idx0) (Nat.le_trans hidxLe hBound)) h0_le_t
    refine MVal_lift_sim m hΔ_le_t (hsim.mono_env h0_le_t)
      (fun g hg => hconsts g (List.mem_append_left _ hg))
      (fun r hk => ?_) (fun err herr => herr) h
    have hFerase : MFEnv.empty.erase x = MFEnv.empty := by
      funext i; simp [MFEnv.erase, MFEnv.empty]
    rw [hFerase]
    exact liftCode_sim m hfresh k ({ id := x, ty := ty } :: scope) idx0 hslice
      (fun g hg => hconsts g (List.mem_append_right _ hg))
      hΔ_t (hsim.step_let x ty r) hJ hk
  | .fun_ f ps rTy body k, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    hsim, hJ, h => by
    dsimp only [liftCode, MWp, codeConsts, LcMonoCode.freeJps] at hslice hconsts hΔ_t hJ h ⊢
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at hslice hΔ_t h ⊢
      let pad := liftPadLen m
      let caps := computeCaps scope ps body
      let rb := liftCode pad (ps.reverse ++ caps) idx0 body
      let auxName := mkLiftSym pad rb.2.1
      let auxDecl : LcMonoDecl := {
        name := auxName, params := caps ++ ps, retTy := rTy, body := rb.1, inline := false
      }
      let rk := liftCode pad ({ id := f, ty := .object } :: scope) (rb.2.1 + 1) k
      have hidxB : rb.2.1 = idx0 + rb.2.2.length :=
        (liftCode_wf pad body (ps.reverse ++ caps) idx0).2.1
      have hidxK : rk.2.1 = (rb.2.1 + 1) + rk.2.2.length :=
        (liftCode_wf pad k ({ id := f, ty := .object } :: scope) (rb.2.1 + 1)).2.1
      have hslice' : IsAuxSlice (liftDecls pad 0 m.decls).2.2 idx0
          (rb.2.2 ++ [auxDecl] ++ rk.2.2) := hslice
      have hslice12 := isAuxSlice_split (s₁ := rb.2.2 ++ [auxDecl]) (s₂ := rk.2.2) hslice'
      have hsliceB_aux := isAuxSlice_split (s₁ := rb.2.2) (s₂ := [auxDecl]) hslice12.1
      have hsliceB : IsAuxSlice (liftDecls pad 0 m.decls).2.2 idx0 rb.2.2 := hsliceB_aux.1
      have hsliceAux : IsAuxSlice (liftDecls pad 0 m.decls).2.2 (idx0 + rb.2.2.length) [auxDecl] :=
        hsliceB_aux.2
      have hsliceK : IsAuxSlice (liftDecls pad 0 m.decls).2.2 (rb.2.1 + 1) rk.2.2 := by
        have hlenEq : idx0 + (rb.2.2 ++ [auxDecl]).length = rb.2.1 + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [← hlenEq]
        exact hslice12.2
      have hj_lt : rb.2.1 < (liftDecls pad 0 m.decls).2.2.length := by
        have h1 := hsliceAux.1
        simp only [List.length_singleton] at h1
        omega
      have hauxGet : (liftDecls pad 0 m.decls).2.2[rb.2.1] = auxDecl := by
        have hg := hsliceAux.2 0 (Nat.zero_lt_one)
        rw [Nat.add_zero, ← hidxB, List.getElem?_eq_getElem hj_lt] at hg
        injection hg
      have hcapsInScope : ∀ p ∈ caps, p.id ∈ paramIds scope := by
        intro p hp
        have hmem : p.id ∈ paramIds caps := List.mem_map_of_mem hp
        exact ((mem_paramIds_computeCaps scope ps body p.id).mp hmem).1
      rcases evalArgs_caps_isSome hsim caps hcapsInScope with ⟨capVals, hcapEv, hcapLen⟩
      have harAux : (lambdaLift m).arityOf auxName = some (caps.length + ps.length) := by
        have ha := lambdaLift_arityOf_aux m rb.2.1 hj_lt
        rw [hauxGet] at ha
        simpa [auxName, auxDecl] using ha
      have hpsPos : 0 < ps.length := by
        cases ps with
        | nil => simp at hemp
        | cons _ _ => exact Nat.succ_pos _
      -- Evaluate `.let_ f .object (.const auxName capArgs) rk.1` in target `MWp`
      dsimp only [MWp, MVal.wp]
      rw [hcapEv, mkLiftSym_ne_oob, mkLiftSym_not_prim, harAux]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hltArity : capVals.length < caps.length + ps.length := by omega
      rw [ite_eq_left hltArity]
      have hFerase : MFEnv.empty.erase f = MFEnv.empty := by
        funext i; simp [MFEnv.erase, MFEnv.empty]
      rw [hFerase]
      -- Establish `LiftEnvSim` at `rb.2.1 + 1` for `k`
      have hsimK : LiftEnvSim (lambdaLift m).arityOf (liftEnvPrefix m Δ (rb.2.1 + 1))
          ({ id := f, ty := .object } :: scope)
          (F.set f (ps.length, fun as P E =>
            as.length = ps.length ∧
            MWp m.arityOf Δ (F.eraseList (paramIds ps)) PJEnv.empty (ρ.bindAll ps as) P E body))
          (valEnvErase ρ f)
          (ρ'.set f (.clo auxName (caps.length + ps.length) capVals)) := by
        have hsimUp := hsim.mono_env
          (liftEnvPrefix_le m hfresh (by omega : idx0 ≤ rb.2.1 + 1) (Nat.succ_le_of_lt hj_lt))
        refine {
          out_none := fun z hz => ?_
          in_dom := fun z hz => ?_
          val_eq := fun z hz hFz => ?_
          fun_clo := fun z hz arity Sz hFz => ?_
        }
        · dsimp only [paramIds, List.map] at hz
          have hzf : z ≠ f := fun heq => hz (List.mem_cons.mpr (.inl heq))
          have hzs : z ∉ paramIds scope := fun hm => hz (List.mem_cons.mpr (.inr hm))
          simp [MFEnv.set, valEnvErase, hzf, hsimUp.out_none z hzs]
        · dsimp only [paramIds, List.map] at hz
          by_cases hzf : z = f
          · subst hzf
            exact ⟨.clo auxName (caps.length + ps.length) capVals, by simp [PValEnv.set]⟩
          · rcases List.mem_cons.mp hz with h0 | hzs
            · exact False.elim (hzf h0)
            · simp only [PValEnv.set, hzf, ↓reduceIte]
              exact hsimUp.in_dom z hzs
        · dsimp only [paramIds, List.map] at hz
          by_cases hzf : z = f
          · subst hzf; simp [MFEnv.set] at hFz
          · rcases List.mem_cons.mp hz with h0 | hzs
            · exact False.elim (hzf h0)
            · simp only [MFEnv.set, hzf, ↓reduceIte] at hFz
              simp only [PValEnv.set, valEnvErase, hzf, ↓reduceIte]
              exact hsimUp.val_eq z hzs hFz
        · dsimp only [paramIds, List.map] at hz
          by_cases hzf : z = f
          · subst hzf
            simp only [MFEnv.set, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hFz
            rcases hFz with ⟨rfl, rfl⟩
            refine ⟨by simp [valEnvErase], hpsPos, auxName, capVals, ?_, ?_, ?_⟩
            · simp [PValEnv.set, hcapLen]
            · rw [hcapLen]; exact harAux
            · intro args P E hargLen ⟨_, hbodyWp⟩
              have hlookup := liftEnvPrefix_lookup_after m Δ rb.2.1 (rb.2.1 + 1) hj_lt
                (Nat.le_refl _) (Nat.succ_le_of_lt hj_lt)
              rw [hauxGet] at hlookup
              change liftEnvPrefix m Δ (rb.2.1 + 1) auxDecl.name (capVals ++ args) P E
              rw [hlookup]
              refine ⟨by simp [auxDecl, hcapLen, hargLen], ?_⟩
              have ⟨hF_ag, hρ_ag, hsimBody⟩ :=
                hsim.enter_fun_body ps body capVals args hcapEv hcapLen hargLen
              have hbodyRestr := MWp_env_agree
                (fun u hu => (hF_ag u hu).symm)
                (fun _ _ _ h0 => h0)
                (fun u hu => (hρ_ag u hu).symm)
                hbodyWp
              exact liftCode_sim m hfresh body (ps.reverse ++ caps) idx0 hsliceB
                (fun g hg => hconsts g (List.mem_append_left _ hg))
                (PEnv.le_refl (liftEnvPrefix m Δ rb.2.1))
                hsimBody (fun _ _ _ h0 => h0) hbodyRestr
          · rcases List.mem_cons.mp hz with h0 | hzs
            · exact False.elim (hzf h0)
            · simp only [MFEnv.set, hzf, ↓reduceIte] at hFz
              simp only [PValEnv.set, valEnvErase, hzf, ↓reduceIte]
              exact hsimUp.fun_clo z hzs arity Sz hFz
      exact liftCode_sim m hfresh k ({ id := f, ty := .object } :: scope) (rb.2.1 + 1)
        hsliceK (fun g hg => hconsts g (List.mem_append_right _ hg)) hΔ_t hsimK hJ h
  | .jp j ps rTy body k, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    hsim, hJ, h => by
    dsimp only [liftCode, MWp, codeConsts, LcMonoCode.freeJps] at hslice hconsts hΔ_t hJ h ⊢
    let pad := liftPadLen m
    let rb := liftCode pad (ps.reverse ++ scope) idx0 body
    let rk := liftCode pad scope rb.2.1 k
    have hidxB : rb.2.1 = idx0 + rb.2.2.length :=
      (liftCode_wf pad body (ps.reverse ++ scope) idx0).2.1
    have hidxK : rk.2.1 = rb.2.1 + rk.2.2.length :=
      (liftCode_wf pad k scope rb.2.1).2.1
    have hslice' : IsAuxSlice (liftDecls pad 0 m.decls).2.2 idx0 (rb.2.2 ++ rk.2.2) := hslice
    have ⟨hsliceB, hsliceK0⟩ := isAuxSlice_split hslice'
    have hsliceK : IsAuxSlice (liftDecls pad 0 m.decls).2.2 rb.2.1 rk.2.2 := by
      rwa [← hidxB] at hsliceK0
    have hBound : rk.2.1 ≤ (liftDecls (liftPadLen m) 0 m.decls).2.2.length := by
      have h1 := hslice'.1
      dsimp only [pad] at h1
      simp only [List.length_append] at h1
      omega
    have hB_le_K : PEnv.le (liftEnvPrefix m Δ rb.2.1) (liftEnvPrefix m Δ rk.2.1) :=
      liftEnvPrefix_le m hfresh (by omega) hBound
    have hB_le_t : PEnv.le (liftEnvPrefix m Δ rb.2.1) Δ_t :=
      PEnv.le_trans hB_le_K hΔ_t
    have hsimK : LiftEnvSim (lambdaLift m).arityOf (liftEnvPrefix m Δ rb.2.1) scope F ρ ρ' :=
      hsim.mono_env (liftEnvPrefix_le m hfresh (by omega) (by omega))
    intro Jj hcl'
    refine liftCode_sim m hfresh k scope rb.2.1 hsliceK
      (fun g hg => hconsts g (List.mem_append_right _ hg)) hΔ_t hsimK
      (fun i hi vs hJi => ?_)
      (h Jj fun as hlen hbody => hcl' as hlen ?_)
    · dsimp only [PJEnv.set] at hJi ⊢
      by_cases hij : i = j
      · simp [hij] at hJi ⊢; exact hJi
      · simp only [hij, ↓reduceIte] at hJi ⊢
        exact hJ i (List.mem_append_right _ (mem_eraseNats_of_not_mem hi (by simp [hij]))) vs hJi
    · have hFerase : MFEnv.empty.eraseList (paramIds ps) = MFEnv.empty := by
        funext i
        by_cases hi : i ∈ paramIds ps
        · exact MFEnv.eraseList_eq_none_of_mem MFEnv.empty _ hi
        · exact MFEnv.eraseList_eq_of_not_mem MFEnv.empty _ hi
      rw [hFerase]
      refine liftCode_sim m hfresh body (ps.reverse ++ scope) idx0 hsliceB
        (fun g hg => hconsts g (List.mem_append_left _ hg)) hB_le_t
        (hsim.step_params ps as hlen) (fun i hi vs hJi => ?_) hbody
      dsimp only [PJEnv.set] at hJi ⊢
      by_cases hij : i = j
      · simp [hij] at hJi ⊢; exact hJi
      · simp only [hij, ↓reduceIte] at hJi ⊢
        exact hJ i (List.mem_append_left _ (mem_eraseNats_of_not_mem hi (by simp [hij]))) vs hJi
  | .jmp j as, _, _, _, _, _, _, _, J, J', ρ, ρ', _, _, hsim, hJ, h => by
    dsimp only [liftCode, MWp, LcMonoCode.freeJps] at hJ h ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h
      rw [hsim.evalArgs_some as has]
      exact hJ j (List.mem_singleton.mpr rfl) vs h
  | .cases x rTy alts, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    hsim, hJ, h => by
    dsimp only [liftCode, MWp, codeConsts, LcMonoCode.freeJps] at hslice hconsts hΔ_t hJ h ⊢
    cases hx : ρ x with
    | none => simp [hx] at h
    | some xv =>
      simp only [hx] at h
      rw [hsim.lookup_some hx]
      cases htag : xv.tag? with
      | none => simp [htag] at h
      | some tag =>
        simp only [htag] at h ⊢
        exact liftCtorAlts_sim m hfresh xv tag alts scope idx0 hslice hconsts hΔ_t hsim hJ
          (liftDfltAlts_sim m hfresh alts scope idx0 hslice hconsts hΔ_t hsim hJ) h
  | .ret a, _, _, _, _, _, _, _, _, _, ρ, ρ', Q, _, hsim, _, h => by
    dsimp only [liftCode, MWp] at h ⊢
    cases ha : ρ.evalArg a with
    | none => simp [ha] at h
    | some v =>
      simp only [ha] at h
      rw [hsim.evalArg_some a ha]
      exact h
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h

/-- Pass-1 `cases` alternative WP simulation for `liftAlts`. -/
private theorem liftCtorAlts_sim (m : LcMonoModule) {Δ : PEnv} (hfresh : LiftFreshEnv m Δ)
    (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcMonoAlt) (scope : List LcParam) (idx0 : Nat)
      (_ : IsAuxSlice (liftDecls (liftPadLen m) 0 m.decls).2.2 idx0
        (liftAlts (liftPadLen m) scope idx0 alts).2.2)
      (_ : ∀ g ∈ altsConsts alts, g ∈ allModuleNames m)
      {Δ_t : PEnv}
      (_ : PEnv.le (liftEnvPrefix m Δ (liftAlts (liftPadLen m) scope idx0 alts).2.1) Δ_t)
      {F : MFEnv} {J J' : PJEnv} {ρ ρ' : PValEnv} {Q : PPost} {X : PXPost}
      {kD kD' : Prop}
      (_ : LiftEnvSim (lambdaLift m).arityOf (liftEnvPrefix m Δ idx0) scope F ρ ρ')
      (_ : ∀ j ∈ LcMonoAlt.freeJpsList alts, ∀ vs, J j vs → J' j vs)
      (_ : kD → kD')
      (_ : MWpCtorAlts m.arityOf Δ F J ρ Q X xv tag alts kD),
      MWpCtorAlts (lambdaLift m).arityOf Δ_t MFEnv.empty J' ρ' Q X xv tag
        (liftAlts (liftPadLen m) scope idx0 alts).1 kD'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    _, _, hsim, hJ, hkD, h => by
    dsimp only [liftAlts, MWpCtorAlts, altsConsts, altConsts, LcMonoAlt.freeJpsList,
      LcMonoAlt.freeJps] at hslice hconsts hΔ_t hJ h ⊢
    let pad := liftPadLen m
    let rb := liftCode pad (ps.reverse ++ scope) idx0 b
    let rr := liftAlts pad scope rb.2.1 rest
    have hidxB : rb.2.1 = idx0 + rb.2.2.length :=
      (liftCode_wf pad b (ps.reverse ++ scope) idx0).2.1
    have hidxR : rr.2.1 = rb.2.1 + rr.2.2.length :=
      (liftAlts_wf pad rest scope rb.2.1).2.1
    have hslice' : IsAuxSlice (liftDecls pad 0 m.decls).2.2 idx0 (rb.2.2 ++ rr.2.2) := hslice
    have ⟨hsliceB, hsliceR0⟩ := isAuxSlice_split hslice'
    have hsliceR : IsAuxSlice (liftDecls pad 0 m.decls).2.2 rb.2.1 rr.2.2 := by
      rwa [← hidxB] at hsliceR0
    have hBound : rr.2.1 ≤ (liftDecls (liftPadLen m) 0 m.decls).2.2.length := by
      have h1 := hslice'.1
      dsimp only [pad] at h1
      simp only [List.length_append] at h1
      omega
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      dsimp only [bindAltParams] at h ⊢
      cases hfs : evalAltFields layout.ctor xv layout.fields with
      | none => simp [hfs] at h
      | some fvs =>
        simp only [hfs] at h ⊢
        by_cases hlen : (fvs.length == ps.length) = true
        · rw [ite_eq_left hlen] at h ⊢
          have hlenEq : fvs.length = ps.length := LawfulBEq.eq_of_beq hlen
          have hFerase : MFEnv.empty.eraseList (paramIds ps) = MFEnv.empty := by
            funext i
            by_cases hi : i ∈ paramIds ps
            · exact MFEnv.eraseList_eq_none_of_mem MFEnv.empty _ hi
            · exact MFEnv.eraseList_eq_of_not_mem MFEnv.empty _ hi
          rw [hFerase]
          have hB_le_t : PEnv.le (liftEnvPrefix m Δ rb.2.1) Δ_t :=
            PEnv.le_trans (liftEnvPrefix_le m hfresh (by omega) hBound) hΔ_t
          exact liftCode_sim m hfresh b (ps.reverse ++ scope) idx0 hsliceB
            (fun g hg => hconsts g (List.mem_append_left _ hg)) hB_le_t
            (hsim.step_params ps fvs hlenEq)
            (fun j hj => hJ j (List.mem_append_left _ hj)) h
        · rw [ite_eq_right hlen] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      have hsimR :=
      hsim.mono_env (liftEnvPrefix_le m hfresh (j := rb.2.1) (by omega) (by omega))
      exact liftCtorAlts_sim m hfresh xv tag rest scope rb.2.1 hsliceR
        (fun g hg => hconsts g (List.mem_append_right _ hg)) hΔ_t hsimR
        (fun j hj => hJ j (List.mem_append_right _ hj)) hkD h
  | .dflt b :: rest, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    _, _, hsim, hJ, hkD, h => by
    dsimp only [liftAlts, MWpCtorAlts, altsConsts, LcMonoAlt.freeJpsList]
      at hslice hconsts hΔ_t hJ h ⊢
    let pad := liftPadLen m
    let rb := liftCode pad scope idx0 b
    let rr := liftAlts pad scope rb.2.1 rest
    have hidxB : rb.2.1 = idx0 + rb.2.2.length :=
      (liftCode_wf pad b scope idx0).2.1
    have hidxR : rr.2.1 = rb.2.1 + rr.2.2.length :=
      (liftAlts_wf pad rest scope rb.2.1).2.1
    have hslice' : IsAuxSlice (liftDecls pad 0 m.decls).2.2 idx0 (rb.2.2 ++ rr.2.2) := hslice
    have ⟨_, hsliceR0⟩ := isAuxSlice_split hslice'
    have hsliceR : IsAuxSlice (liftDecls pad 0 m.decls).2.2 rb.2.1 rr.2.2 := by
      rwa [← hidxB] at hsliceR0
    have hBound : rr.2.1 ≤ (liftDecls (liftPadLen m) 0 m.decls).2.2.length := by
      have h1 := hslice'.1
      dsimp only [pad] at h1
      simp only [List.length_append] at h1
      omega
    have hsimR :=
      hsim.mono_env (liftEnvPrefix_le m hfresh (j := rb.2.1) (by omega) (by omega))
    exact liftCtorAlts_sim m hfresh xv tag rest scope rb.2.1 hsliceR
      (fun g hg => hconsts g (List.mem_append_right _ hg)) hΔ_t hsimR
      (fun j hj => hJ j (List.mem_append_right _ hj)) hkD h

/-- Pass-2 default alternative WP simulation for `liftAlts`. -/
private theorem liftDfltAlts_sim (m : LcMonoModule) {Δ : PEnv} (hfresh : LiftFreshEnv m Δ) :
    ∀ (alts : List LcMonoAlt) (scope : List LcParam) (idx0 : Nat)
      (_ : IsAuxSlice (liftDecls (liftPadLen m) 0 m.decls).2.2 idx0
        (liftAlts (liftPadLen m) scope idx0 alts).2.2)
      (_ : ∀ g ∈ altsConsts alts, g ∈ allModuleNames m)
      {Δ_t : PEnv}
      (_ : PEnv.le (liftEnvPrefix m Δ (liftAlts (liftPadLen m) scope idx0 alts).2.1) Δ_t)
      {F : MFEnv} {J J' : PJEnv} {ρ ρ' : PValEnv} {Q : PPost} {X : PXPost}
      (_ : LiftEnvSim (lambdaLift m).arityOf (liftEnvPrefix m Δ idx0) scope F ρ ρ')
      (_ : ∀ j ∈ LcMonoAlt.freeJpsList alts, ∀ vs, J j vs → J' j vs)
      (_ : MWpDfltAlts m.arityOf Δ F J ρ Q X alts),
      MWpDfltAlts (lambdaLift m).arityOf Δ_t MFEnv.empty J' ρ' Q X
        (liftAlts (liftPadLen m) scope idx0 alts).1
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: rest, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    hsim, hJ, h => by
    dsimp only [liftAlts, MWpDfltAlts, altsConsts, altConsts, LcMonoAlt.freeJpsList,
      LcMonoAlt.freeJps] at hslice hconsts hΔ_t hJ h ⊢
    let pad := liftPadLen m
    let rb := liftCode pad scope idx0 b
    let rr := liftAlts pad scope rb.2.1 rest
    have hidxB : rb.2.1 = idx0 + rb.2.2.length :=
      (liftCode_wf pad b scope idx0).2.1
    have hidxR : rr.2.1 = rb.2.1 + rr.2.2.length :=
      (liftAlts_wf pad rest scope rb.2.1).2.1
    have hslice' : IsAuxSlice (liftDecls pad 0 m.decls).2.2 idx0 (rb.2.2 ++ rr.2.2) := hslice
    have ⟨hsliceB, _⟩ := isAuxSlice_split hslice'
    have hBound : rr.2.1 ≤ (liftDecls (liftPadLen m) 0 m.decls).2.2.length := by
      have h1 := hslice'.1
      dsimp only [pad] at h1
      simp only [List.length_append] at h1
      omega
    have hB_le_t : PEnv.le (liftEnvPrefix m Δ rb.2.1) Δ_t :=
      PEnv.le_trans (liftEnvPrefix_le m hfresh (by omega) hBound) hΔ_t
    exact liftCode_sim m hfresh b scope idx0 hsliceB
      (fun g hg => hconsts g (List.mem_append_left _ hg)) hB_le_t hsim
      (fun j hj => hJ j (List.mem_append_left _ hj)) h
  | .alt _ ps b :: rest, scope, idx0, hslice, hconsts, Δ_t, hΔ_t, F, J, J', ρ, ρ', Q, X,
    hsim, hJ, h => by
    dsimp only [liftAlts, MWpDfltAlts, altsConsts, LcMonoAlt.freeJpsList]
      at hslice hconsts hΔ_t hJ h ⊢
    let pad := liftPadLen m
    let rb := liftCode pad (ps.reverse ++ scope) idx0 b
    let rr := liftAlts pad scope rb.2.1 rest
    have hidxB : rb.2.1 = idx0 + rb.2.2.length :=
      (liftCode_wf pad b (ps.reverse ++ scope) idx0).2.1
    have hidxR : rr.2.1 = rb.2.1 + rr.2.2.length :=
      (liftAlts_wf pad rest scope rb.2.1).2.1
    have hslice' : IsAuxSlice (liftDecls pad 0 m.decls).2.2 idx0 (rb.2.2 ++ rr.2.2) := hslice
    have ⟨_, hsliceR0⟩ := isAuxSlice_split hslice'
    have hsliceR : IsAuxSlice (liftDecls pad 0 m.decls).2.2 rb.2.1 rr.2.2 := by
      rwa [← hidxB] at hsliceR0
    have hBound : rr.2.1 ≤ (liftDecls (liftPadLen m) 0 m.decls).2.2.length := by
      have h1 := hslice'.1
      dsimp only [pad] at h1
      simp only [List.length_append] at h1
      omega
    have hsimR :=
      hsim.mono_env (liftEnvPrefix_le m hfresh (j := rb.2.1) (by omega) (by omega))
    exact liftDfltAlts_sim m hfresh rest scope rb.2.1 hsliceR
      (fun g hg => hconsts g (List.mem_append_right _ hg)) hΔ_t hsimR
      (fun j hj => hJ j (List.mem_append_right _ hj)) h
end

/-! ## 8. Module-Level Soundness (`lambdaLift_mmoduleOk`) -/

private theorem liftDecls_mem_slice (padLen : Nat) (allAux : List LcMonoDecl) :
    ∀ (ds : List LcMonoDecl) (idx0 : Nat),
      IsAuxSlice allAux idx0 (liftDecls padLen idx0 ds).2.2 →
      ∀ d' ∈ (liftDecls padLen idx0 ds).1,
        ∃ d ∈ ds, ∃ idx,
          d' = { d with body := (liftCode padLen d.params.reverse idx d.body).1 } ∧
          IsAuxSlice allAux idx (liftCode padLen d.params.reverse idx d.body).2.2
  | [], _, _, _, hd' => nomatch hd'
  | d :: ds, idx0, hslice, d', hd' => by
    dsimp only [liftDecls] at hslice hd'
    have ⟨_, hidxB, _⟩ := liftCode_wf padLen d.body d.params.reverse idx0
    have ⟨hsliceB, hsliceR0⟩ := isAuxSlice_split hslice
    rcases List.mem_cons.mp hd' with rfl | hrest
    · exact ⟨d, List.mem_cons_self .., idx0, rfl, hsliceB⟩
    · rw [← hidxB] at hsliceR0
      rcases liftDecls_mem_slice padLen allAux ds _ hsliceR0 d' hrest with
        ⟨d₀, hd₀, idx, heq, hsl⟩
      exact ⟨d₀, List.mem_cons_of_mem d hd₀, idx, heq, hsl⟩

/-- Top-level `LambdaLifting` module soundness theorem (`<= std3`):
every closed / acyclic `MModuleOk Δ m` module lifts to an `MModuleOk (liftEnvΔ m Δ) (lambdaLift m)`
module with zero local `.fun_` declarations. -/
theorem lambdaLift_mmoduleOk {Δ : PEnv} {m : LcMonoModule}
    (hfresh : LiftFreshEnv m Δ) (hok : MModuleOk Δ m) :
    MModuleOk (liftEnvΔ m Δ) (lambdaLift m) := by
  intro d' hd' as Q X hlen hΔ'
  let pad := liftPadLen m
  let r := liftDecls pad 0 m.decls
  have hfullEq : liftEnvPrefix m Δ r.2.2.length = liftEnvΔ m Δ := liftEnvPrefix_full m Δ
  rcases List.mem_append.mp hd' with hauxMem | hmainMem
  · -- Case 1: `d'` is a synthesized lifted closure declaration `r.2.2[j]`
    rcases List.getElem_of_mem hauxMem with ⟨j, hj, rfl⟩
    have hlookup := liftEnvPrefix_lookup_after m Δ j r.2.2.length hj
      (Nat.succ_le_of_lt hj) (Nat.le_refl _)
    rw [hfullEq] at hlookup
    rw [hlookup] at hΔ'
    rcases hΔ' with ⟨_, hwp_j⟩
    have hj_le_full : PEnv.le (liftEnvPrefix m Δ j) (liftEnvΔ m Δ) := by
      rw [← hfullEq]
      exact liftEnvPrefix_le m hfresh (Nat.le_of_lt hj) (Nat.le_refl _)
    exact MWp_conseq hj_le_full (fun f => MFOptLe.refl _) (PJEnv.le_refl _)
      (fun _ hr => hr) (fun _ hc => hc) hwp_j
  · -- Case 2: `d'` is a lifted original top-level declaration from `m.decls`
    have hsliceAll : IsAuxSlice r.2.2 0 r.2.2 :=
      ⟨by omega, fun k hk => by simp [List.getElem?_eq_getElem hk]⟩
    rcases liftDecls_mem_slice pad r.2.2 m.decls 0 hsliceAll d' hmainMem with
      ⟨d, hd, idx, rfl, hsliceD⟩
    dsimp only at hlen hΔ' ⊢
    rw [lambdaLift_env_eq_decl m Δ hd] at hΔ'
    have hsrc := hok d hd as Q X hlen hΔ'
    have ⟨_, hidxD, _⟩ := liftCode_wf pad d.body d.params.reverse idx
    have hEndLe : (liftCode pad d.params.reverse idx d.body).2.1 ≤ r.2.2.length := by
      rw [hidxD]; exact hsliceD.1
    have hEnd_le_full :
        PEnv.le (liftEnvPrefix m Δ (liftCode pad d.params.reverse idx d.body).2.1)
          (liftEnvΔ m Δ) := by
      rw [← hfullEq]
      exact liftEnvPrefix_le m hfresh hEndLe (Nat.le_refl _)
    have hconstsD : ∀ g ∈ codeConsts d.body, g ∈ allModuleNames m := by
      intro g hg
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, hg⟩)
    exact liftCode_sim m hfresh d.body d.params.reverse idx hsliceD hconstsD hEnd_le_full
      (LiftEnvSim.init_decl (lambdaLift m).arityOf (liftEnvPrefix m Δ idx) d.params as hlen)
      (fun _ _ _ h0 => h0) hsrc

/-- Corollary requiring zero freshness hypothesis by sanitizing the reserved `"_._."` namespace
via `cleanLiftEnv`. -/
theorem lambdaLift_mmoduleOk_clean {Δ : PEnv} {m : LcMonoModule}
    (hok : MModuleOk (cleanLiftEnv Δ) m) :
    MModuleOk (liftEnvΔ m (cleanLiftEnv Δ)) (lambdaLift m) :=
  lambdaLift_mmoduleOk (liftFreshEnv_cleanLiftEnv m Δ) hok

end LeanQbe.T.LeanLCNF.Mono
