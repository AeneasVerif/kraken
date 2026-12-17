module

public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.Scc
public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.LinkBudgetCore
public meta import LeanQbe.T.Scc

/-!
# Mixed Acyclic + Cyclic Budget-SCC Compilation Certificates (`MainCertScc`)
Noncomputable-by-default certificate layer over `MainLinkScc`, `MainCertCore`, `MainCertProof`,
and `MainCertMeta`:
* `LinkedCertScc`: closed whole-module certificate mixing `.acyc` and `.recBudgetSCC`.
* `compile_linked_budget_scc!`: parallel sub-chunked kernel checking.
-/
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false
public section

namespace LeanQbe.T

open Std Std.ExtHashMap
open LeanQbe.T.LinkRec

/-! ## 1. O(#subchunks) Slice, `supportsSource`, and `checkChunksCalls` Helpers -/

theorem budgetFns_last_mod_eq (l : List BudgetFn) (s : Nat) :
    (l.map BudgetFn.toFn).drop s = (l.drop s ++ []).map BudgetFn.toFn ++ [] := by
  rw [List.append_nil, List.append_nil, List.map_drop]
theorem budgetFns_last_eq {l : List BudgetFn} {tail : List Fn} {s k : Nat}
    (h : (l.map BudgetFn.toFn).drop (s + k) = tail) :
    (l.map BudgetFn.toFn).drop s = ((l.drop s).take k ++ []).map BudgetFn.toFn ++ tail := by
  rw [List.append_nil, List.map_take, List.map_drop]; exact slice_cons_eq h
theorem budgetFns_cons_eq {l : List BudgetFn} {curBfs : List BudgetFn} {tail : List Fn}
    {s k : Nat} (h : (l.map BudgetFn.toFn).drop (s + k) = curBfs.map BudgetFn.toFn ++ tail) :
    (l.map BudgetFn.toFn).drop s = ((l.drop s).take k ++ curBfs).map BudgetFn.toFn ++ tail := by
  rw [List.map_append, List.map_take, List.map_drop, List.append_assoc]; exact slice_cons_eq h

private theorem budgetPred_leaf {P : Fn → Prop} (bfs : List BudgetFn)
    (h : ∀ b ∈ bfs, P b.toFn) : ∀ f ∈ bfs.map BudgetFn.toFn, P f := fun f hf => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf; exact h b hb

theorem supportsAll_budget_nil (lt : LegalTarget) :
    ∀ b ∈ ([] : List BudgetFn), (b.toFn.earlyOpt).body.supportsSource lt = true :=
  fun _ hb => nomatch hb
theorem supportsAll_budget_append (lt : LegalTarget) {bs₁ bs₂ : List BudgetFn}
    (h₁ : ∀ b ∈ bs₁, (b.toFn.earlyOpt).body.supportsSource lt = true)
    (h₂ : ∀ b ∈ bs₂, (b.toFn.earlyOpt).body.supportsSource lt = true) :
    ∀ b ∈ bs₁ ++ bs₂, (b.toFn.earlyOpt).body.supportsSource lt = true :=
  fun b hb => (List.mem_append.mp hb).elim (h₁ b) (h₂ b)
theorem supportsAll_budget_leaf (lt : LegalTarget) (bfs : List BudgetFn)
    (h : ∀ b ∈ bfs, (b.toFn.earlyOpt).body.supportsSource lt = true) :
    ∀ f ∈ bfs.map BudgetFn.toFn, (f.earlyOpt).body.supportsSource lt = true :=
  budgetPred_leaf bfs h

theorem supportsTablesAll_budget_nil (lt : LegalTarget) :
    ∀ b ∈ ([] : List BudgetFn), (b.toFn.earlyOpt).body.supportsSourceTables lt = true :=
  fun _ hb => nomatch hb
theorem supportsTablesAll_budget_append (lt : LegalTarget) {bs₁ bs₂ : List BudgetFn}
    (h₁ : ∀ b ∈ bs₁, (b.toFn.earlyOpt).body.supportsSourceTables lt = true)
    (h₂ : ∀ b ∈ bs₂, (b.toFn.earlyOpt).body.supportsSourceTables lt = true) :
    ∀ b ∈ bs₁ ++ bs₂, (b.toFn.earlyOpt).body.supportsSourceTables lt = true :=
  fun b hb => (List.mem_append.mp hb).elim (h₁ b) (h₂ b)
theorem supportsTablesAll_budget_leaf (lt : LegalTarget) (bfs : List BudgetFn)
    (h : ∀ b ∈ bfs, (b.toFn.earlyOpt).body.supportsSourceTables lt = true) :
    ∀ f ∈ bfs.map BudgetFn.toFn, (f.earlyOpt).body.supportsSourceTables lt = true :=
  budgetPred_leaf bfs h

/-- Variant of `compileModuleBudgetRecAux` gating `supportsSource lt` on `bfn.toFn.earlyOpt`. -/
@[expose] def compileModuleBudgetRecAuxSupp (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (bfs : List BudgetFn) (hs : List I.Hints) :
    Except String (List I.Directive) :=
  List.casesOn bfs
    (List.casesOn hs (.ok []) fun _ _ => .error "compileModuleBudgetRec: fn/hints length mismatch")
    fun bfn bfs' =>
      List.casesOn hs (.error "compileModuleBudgetRec: fn/hints length mismatch") fun h hs' =>
        let f := bfn.toFn; let ef := f.earlyOpt
        if ef.body.supportsSource lt then
          let mf := Fn.midFromEarly lt ef
          Except.casesOn (Rega.lowerFn I h mf.ext mf)
            (fun e => .error (f.name ++ ": " ++ e))
            fun c =>
              Bool.casesOn (checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h
                  mf.ext bfn)
                (.error (f.name ++ ": budget check failed"))
                (Except.casesOn
                  (compileModuleBudgetRecAuxSupp I lt raBytes recSigs extCallees exits nX bfs' hs')
                  .error fun cs => .ok (I.postPair c ++ cs))
        else .error (f.name ++ ": unsupported source op for target")
termination_by structural bfs

private theorem budgetRecAuxSupp_spec {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} :
    ∀ {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive},
      compileModuleBudgetRecAuxSupp I lt raBytes recSigs extCallees exits nX bfs hints = .ok code →
      compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX bfs hints = .ok code ∧
        ∀ bfn ∈ bfs, (bfn.toFn.earlyOpt).body.supportsSource lt = true
  | [], [], _, h => ⟨h, fun _ hb => nomatch hb⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by
      dsimp only [compileModuleBudgetRecAuxSupp] at h; cases h
  | bfn :: bfs, hint :: hints, _, h => by
    dsimp only [compileModuleBudgetRecAuxSupp] at h
    dsimp only [compileModuleBudgetRecAux, compileStepLoop, budgetStep, Fn.mid]
    cases hs' : (bfn.toFn.earlyOpt).body.supportsSource lt <;> simp only [hs', ↓reduceIte] at h
    · cases h
    · cases hl : Rega.lowerFn I hint _ _ <;> simp only [hl] at h ⊢
      · cases h
      · cases hchk : checkAndBoundBudgetRecExt _ _ _ _ _ _ _ _ _ <;>
          simp only [hchk] at h ⊢
        · cases h
        · cases hrest : compileModuleBudgetRecAuxSupp I lt raBytes recSigs extCallees exits nX
              bfs hints <;> simp only [hrest] at h
          · cases h
          · obtain ⟨ihc, ihs⟩ := budgetRecAuxSupp_spec hrest
            dsimp only [compileModuleBudgetRecAux] at ihc; rw [ihc]
            exact ⟨h, fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ hs') (ihs b)⟩

theorem compileModuleBudgetRecAux_of_supp {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecAuxSupp I lt raBytes recSigs extCallees exits nX bfs hints =
      .ok code) :
    compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX bfs hints = .ok code :=
  (budgetRecAuxSupp_spec h).1

theorem supportsAll_of_compileModuleBudgetRecAuxSupp {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecAuxSupp I lt raBytes recSigs extCallees exits nX bfs hints =
      .ok code) :
    ∀ bfn ∈ bfs, (bfn.toFn.earlyOpt).body.supportsSource lt = true :=
  (budgetRecAuxSupp_spec h).2

@[expose] def compileModuleBudgetRecTablesAuxSupp (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (bfs : List BudgetFn) (hs : List I.Hints) : Except String (List I.Directive) :=
  List.casesOn bfs
    (List.casesOn hs (.ok []) fun _ _ =>
      .error "compileModuleBudgetRecTables: fn/hints length mismatch")
    fun bfn bfs' =>
      List.casesOn hs (.error "compileModuleBudgetRecTables: fn/hints length mismatch") fun h hs' =>
        let f := bfn.toFn
        if (f.earlyOpt).body.supportsSourceTables lt then
          let mf := f.midTables lt; let ftbls := mf.tables
          if checkTablesIn ftbls tables then
            Except.casesOn (Rega.lowerFn I h mf.ext mf ftbls)
              (fun e => .error (f.name ++ ": " ++ e))
              fun c =>
                Bool.casesOn
                  (checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h
                    mf.ext ftbls bfn)
                  (.error (f.name ++ ": budget check failed"))
                  (Except.casesOn
                    (compileModuleBudgetRecTablesAuxSupp I lt raBytes recSigs extCallees exits nX
                      tables bfs' hs')
                    .error fun cs => .ok (I.postPair c ++ cs))
          else .error (f.name ++ ": undeclared call table")
        else .error (f.name ++ ": unsupported source op for target")
termination_by structural bfs

section BudgetRecTablesSuppSpec
attribute [local irreducible] Fn.midTables Fn.earlyOpt Fn.tables Fn.ext

private theorem budgetRecTablesAuxSupp_spec {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
    {nX : Nat} {tables : List CallTable} :
    ∀ {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive},
      compileModuleBudgetRecTablesAuxSupp I lt raBytes recSigs extCallees exits nX tables
        bfs hints = .ok code →
      compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables
        bfs hints = .ok code ∧
        ∀ bfn ∈ bfs, (bfn.toFn.earlyOpt).body.supportsSourceTables lt = true
  | [], [], _, h => ⟨h, fun _ hb => nomatch hb⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    dsimp only [compileModuleBudgetRecTablesAuxSupp] at h; cases h
  | bfn :: bfs, hint :: hints, _, h => by
    dsimp only [compileModuleBudgetRecTablesAuxSupp] at h
    dsimp only [compileModuleBudgetRecTablesAux, compileStepLoop, budgetTablesStep]
    cases hs' : (bfn.toFn.earlyOpt).body.supportsSourceTables lt <;>
      simp only [hs', ↓reduceIte] at h
    · cases h
    · cases ht : checkTablesIn (bfn.toFn.midTables lt).tables tables <;>
        simp only [ht, ↓reduceIte] at h ⊢
      · cases h
      · cases hl : Rega.lowerFn I hint _ _ _ <;> simp only [hl] at h ⊢
        · cases h
        · cases hchk : checkAndBoundBudgetRecExtTables _ _ _ _ _ _ _ _ _ _ <;>
            simp only [hchk] at h ⊢
          · cases h
          · cases hrest : compileModuleBudgetRecTablesAuxSupp I lt raBytes recSigs extCallees
                exits nX tables bfs hints <;> simp only [hrest] at h
            · cases h
            · obtain ⟨ihc, ihs⟩ := budgetRecTablesAuxSupp_spec hrest
              dsimp only [compileModuleBudgetRecTablesAux] at ihc; rw [ihc]
              exact ⟨h, fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ hs') (ihs b)⟩

end BudgetRecTablesSuppSpec

theorem compileModuleBudgetRecTablesAux_of_supp {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
    {nX : Nat} {tables : List CallTable} {bfs : List BudgetFn} {hints : List I.Hints}
    {code : List I.Directive}
    (h : compileModuleBudgetRecTablesAuxSupp I lt raBytes recSigs extCallees exits nX tables
      bfs hints = .ok code) :
    compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables
      bfs hints = .ok code := (budgetRecTablesAuxSupp_spec h).1

theorem supportsTablesAll_of_compileModuleBudgetRecTablesAuxSupp {I : Isa} {lt : LegalTarget}
    {raBytes : Nat} {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} {bfs : List BudgetFn}
    {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecTablesAuxSupp I lt raBytes recSigs extCallees exits nX tables
      bfs hints = .ok code) :
    ∀ bfn ∈ bfs, (bfn.toFn.earlyOpt).body.supportsSourceTables lt = true :=
  (budgetRecTablesAuxSupp_spec h).2

@[expose] def sccChunksSigAcc {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) (chunks : List (Chunk T lt exits nX)) : List SigEntry :=
  List.casesOn chunks extSigs fun c cs => sccChunksSigAcc (c.fns.map Fn.sig ++ extSigs) cs
termination_by structural chunks

theorem checkChunksCalls_append {T : Target} {lt : LegalTarget} {nX : Nat}
    (exits : List Sym) :
    ∀ (cs₁ cs₂ : List (Chunk T lt exits nX)) (extSigs : List SigEntry),
      checkChunksCalls exits extSigs (cs₁ ++ cs₂) =
        (checkChunksCalls exits extSigs cs₁ &&
          checkChunksCalls exits (sccChunksSigAcc extSigs cs₁) cs₂)
  | [], _, _ => by simp [checkChunksCalls, sccChunksSigAcc]
  | c :: rest, cs₂, extSigs => by
      dsimp only [List.cons_append, checkChunksCalls, sccChunksSigAcc]
      rw [checkChunksCalls_append exits rest cs₂ (c.fns.map Fn.sig ++ extSigs), Bool.and_assoc]

theorem chunks_map_acyc_props {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ cs : List (CompiledChunk T lt exits nX),
      sccChunksFns (cs.map Chunk.acyc) = chunksFns cs ∧
      sccChunksCode (cs.map Chunk.acyc) = chunksCode cs ∧
      sccChunksMaxBound (cs.map Chunk.acyc) = chunksMaxBound cs ∧
      ∀ acc, checkSccChunksExt acc (cs.map Chunk.acyc) = checkChunksExt acc cs
  | [] => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | _ :: cs => let ⟨hf, hcd, hmb, hext⟩ := chunks_map_acyc_props cs
    ⟨congrArg (_ ++ ·) hf, congrArg (_ ++ ·) hcd, congrArg (Nat.max _) hmb,
      fun _ => congrArg (_ && ·) (hext _)⟩

theorem checkLinkSccList_map_acyc {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (cs : List (CompiledChunk T lt exits nX)) (h : checkLinkList L ext₀ cs = true)
    (hdisj : !(ext₀.any (fun p => ((chunksFns cs).map Fn.name).any
      (fun nm => nm == p.1.1))) = true) :
    checkLinkSccList L ext₀ (cs.map Chunk.acyc) = true := by
  obtain ⟨hf, hcd, _, hext⟩ := chunks_map_acyc_props cs
  dsimp only [checkLinkList] at h; dsimp only [checkLinkSccList, checkHostNamesOk]
  rw [hf, hcd, hext]; simp only [Bool.and_eq_true, and_assoc] at h ⊢; exact ⟨h.1, hdisj, h.2⟩

/-! ## 1b. Zero-Recompilation `weakenNoExit` / `weakenExits` Helpers -/

private theorem checkAndBoundBudgetRecExt_weaken (I : Isa) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    {exits exits' : List Sym} {nX nX' : Nat} (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (h : I.Hints) (ext : Rega.Ext) (bfn : BudgetFn)
    (hc : checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h ext bfn = true) :
    checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits' nX' h ext bfn = true := by
  unfold checkAndBoundBudgetRecExt at hc ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc ⊢
  refine ⟨⟨⟨hc.1.1.1, hc.1.1.2⟩, fun g hg => (hm g (hc.1.2 g hg)).1⟩, ?_⟩
  cases hex : ext.exits with
  | nil => simp
  | cons g _ =>
    have hnX := (hm g (hc.1.2 g (by simp [hex]))).2
    simpa [hex, ← hnX] using hc.2

private theorem compileModuleBudgetRecAux_weaken (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    {exits exits' : List Sym} {nX nX' : Nat} (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX bfs hints =
      .ok code) :
    compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits' nX' bfs hints = .ok code :=
  compileStepLoop_mono (fun bfn hint _ hst => by
    dsimp only [budgetStep] at hst ⊢
    split at hst
    · rename_i c hl hc
      simp only [hl, checkAndBoundBudgetRecExt_weaken I raBytes recSigs extCallees hm hint _ bfn
        hc, hst]
    · cases hst
    · cases hst) h

theorem compileModuleBudgetRec_weaken (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) {exits exits' : List Sym} {nX nX' : Nat}
    (maxBound : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (bfs : List BudgetFn) (hints : List I.Hints) (exportBounds : List (Sym × Nat))
    (code : List I.Directive)
    (h : compileModuleBudgetRec I lt raBytes extCallees exits nX maxBound bfs hints exportBounds =
      .ok code) :
    compileModuleBudgetRec I lt raBytes extCallees exits' nX' maxBound bfs hints exportBounds =
      .ok code := by
  unfold compileModuleBudgetRec at h ⊢; dsimp only at h ⊢
  split at h <;> rename_i hcol
  · simp at h
  · split at h <;> rename_i hstk
    · simp at h
    · simp only [hcol, Bool.false_eq_true, ↓reduceIte, hstk]
      exact compileModuleBudgetRecAux_weaken I lt raBytes _ extCallees hm h

theorem compileModuleBudgetRec_of_exits_nil (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (nX maxBound : Nat)
    (bfs : List BudgetFn) (hints : List I.Hints) (exportBounds : List (Sym × Nat))
    (code : List I.Directive)
    (h : compileModuleBudgetRec I lt raBytes extCallees [] nX maxBound bfs hints exportBounds =
      .ok code)
    (exits' : List Sym) (nX' : Nat) :
    compileModuleBudgetRec I lt raBytes extCallees exits' nX' maxBound bfs hints exportBounds =
      .ok code :=
  compileModuleBudgetRec_weaken I lt raBytes extCallees maxBound weaken_nil_hm
    bfs hints exportBounds code h

theorem compileModuleBudgetRec_mono_exits (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits exits' : List Sym) (nX maxBound : Nat)
    (hsub : ∀ s ∈ exits, s ∈ exits')
    (bfs : List BudgetFn) (hints : List I.Hints) (exportBounds : List (Sym × Nat))
    (code : List I.Directive)
    (h : compileModuleBudgetRec I lt raBytes extCallees exits nX maxBound bfs hints exportBounds =
      .ok code) :
    compileModuleBudgetRec I lt raBytes extCallees exits' nX maxBound bfs hints exportBounds =
      .ok code :=
  compileModuleBudgetRec_weaken I lt raBytes extCallees maxBound (fun s hs => ⟨hsub s hs, rfl⟩)
    bfs hints exportBounds code h

mutual
private theorem exprCheckCallsOk_mono_exits {allowed : List SigEntry} {exits exits' : List Sym}
    (hsub : ∀ s ∈ exits, s ∈ exits') {rs : List Ty} :
    ∀ (e : Expr (fun _ => Unit) (fun _ => Unit) rs),
      e.checkCallsOk allowed exits = true → e.checkCallsOk allowed exits' = true
  | .let_ _ k, h => exprCheckCallsOk_mono_exits hsub (k (Tup.units _)) h
  | .roAddr _ k, h | .fnAddr _ k, h => exprCheckCallsOk_mono_exits hsub (k ()) h
  | .load _ _ k, h => exprCheckCallsOk_mono_exits hsub (k ()) h
  | .store _ _ k, h => exprCheckCallsOk_mono_exits hsub k h
  | .call _ _ k _, h | .callTable _ _ _ k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprCheckCallsOk_mono_exits hsub (k (Tup.units _)) h.2⟩
  | .callInd _ _ k, h => exprCheckCallsOk_mono_exits hsub (k (Tup.units _)) h
  | .stackalloc _ _ body k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨exprCheckCallsOk_mono_exits hsub (body () ()) h.1,
      exprCheckCallsOk_mono_exits hsub (k (Tup.units _)) h.2⟩
  | .jnz _ t e, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨exprCheckCallsOk_mono_exits hsub t h.1, exprCheckCallsOk_mono_exits hsub e h.2⟩
  | .jump _ _, h | .ret _, h | .hlt, h => h
  | .exit f _, h => by
    simp only [Expr.checkCallsOk, List.any_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨s, hs, rfl⟩ := h; exact ⟨f, hsub f hs, rfl⟩
  | .group (sig := sig) bodies k, h => by
    simp only [Expr.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨blocksCheckCallsOk_mono_exits hsub (bodies (Tup.units sig)) h.1,
      exprCheckCallsOk_mono_exits hsub (k (Tup.units sig)) h.2⟩

private theorem blocksCheckCallsOk_mono_exits {allowed : List SigEntry} {exits exits' : List Sym}
    (hsub : ∀ s ∈ exits, s ∈ exits') {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig),
      bs.checkCallsOk allowed exits = true → bs.checkCallsOk allowed exits' = true
  | _, .nil, h => h
  | _, .cons b bs, h => by
    simp only [Blocks.checkCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨exprCheckCallsOk_mono_exits hsub (b (Tup.units _)) h.1,
      blocksCheckCallsOk_mono_exits hsub bs h.2⟩
end

private theorem checkFnsCallsOk_mono_exits {exits exits' : List Sym}
    (hsub : ∀ s ∈ exits, s ∈ exits') (extSigs : List SigEntry) :
    ∀ (allowed : List SigEntry) (fns : List Fn),
      Module.checkFnsCallsOk exits extSigs allowed fns = true →
      Module.checkFnsCallsOk exits' extSigs allowed fns = true
  | _, [], h => h
  | allowed, fn :: rest, h => by
    simp only [Module.checkFnsCallsOk, Bool.and_eq_true] at h ⊢
    exact ⟨exprCheckCallsOk_mono_exits hsub _ h.1,
      checkFnsCallsOk_mono_exits hsub extSigs (allowed ++ [fn.sig]) rest h.2⟩

@[expose] def checkWeakenSccChunk {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} (L : TargetLayout T) (exits' : List Sym) (c : Chunk T lt exits nX) : Bool :=
  L.progSmall (c.code ++ exits'.map T.frame.label) &&
  (c.fns.map Fn.name ++ exits').Nodup &&
  (c.fns.map Fn.name ++ exits').all fnNameOk

@[expose] def checkWeakenSccChunks {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} (L : TargetLayout T) (exits' : List Sym)
    (chunks : List (Chunk T lt exits nX)) : Bool :=
  chunks.all (checkWeakenSccChunk L exits')

theorem checkWeakenSccChunk_parts {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {L : TargetLayout T} {exits' : List Sym} {c : Chunk T lt exits nX}
    (h : checkWeakenSccChunk L exits' c = true) :
    L.progSmall (c.code ++ exits'.map T.frame.label) = true ∧
      (c.fns.map Fn.name ++ exits').Nodup ∧
      (c.fns.map Fn.name ++ exits').all fnNameOk = true := by
  simp only [checkWeakenSccChunk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

@[expose] noncomputable def CompiledBudgetRec.weakenBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {bfs : List BudgetFn} {hints : List T.toIsa.Hints} {exportBounds : List (Sym × Nat)}
    (c : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds)
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (hsmall : L.progSmall (c.code ++ exits'.map T.frame.label) = true)
    (hnodup : (bfs.map (fun b => b.toFn.name) ++ exits').Nodup)
    (hok : (bfs.map (fun b => b.toFn.name) ++ exits').all fnNameOk = true) :
    CompiledBudgetRec T lt extCallees exits' nX' bfs hints maxBound exportBounds :=
  let hcm' := compileModuleBudgetRec_weaken T.toIsa lt T.frame.raBytes extCallees maxBound hm
    bfs hints exportBounds c.code c.compileModuleBudgetRec_eq
  let hprog := L.prog_layoutOf (c.code ++ exits'.map T.frame.label) hsmall
  { code := c.code, compileModuleBudgetRec_eq := hcm', compile_eq := c.compile_eq
    maxBound_le := c.maxBound_le, total_ra_le := c.total_ra_le, exportBounds_le := c.exportBounds_le
    host := L.layoutOf (c.code ++ exits'.map T.frame.label) hsmall
    prog_host := hprog
    labelsUnique := fun i j l hi hj =>
      compileModuleBudgetRec_labelsUnique hcl hcm' hnodup hok i j l (hprog ▸ hi) (hprog ▸ hj) }

@[expose] noncomputable def CompiledBudgetRec.weakenNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {nX maxBound : Nat} {bfs : List BudgetFn}
    {hints : List T.toIsa.Hints} {exportBounds : List (Sym × Nat)}
    (c : CompiledBudgetRec T lt extCallees [] nX bfs hints maxBound exportBounds)
    (exits' : List Sym) (nX' : Nat)
    (hsmall : L.progSmall (c.code ++ exits'.map T.frame.label) = true)
    (hnodup : (bfs.map (fun b => b.toFn.name) ++ exits').Nodup)
    (hok : (bfs.map (fun b => b.toFn.name) ++ exits').all fnNameOk = true) :
    CompiledBudgetRec T lt extCallees exits' nX' bfs hints maxBound exportBounds :=
  c.weakenBy L hcl exits' nX' weaken_nil_hm hsmall hnodup hok

@[expose] noncomputable def CompiledBudgetRec.weakenExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {bfs : List BudgetFn} {hints : List T.toIsa.Hints} {exportBounds : List (Sym × Nat)}
    (c : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds)
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (hsmall : L.progSmall (c.code ++ exits'.map T.frame.label) = true)
    (hnodup : (bfs.map (fun b => b.toFn.name) ++ exits').Nodup)
    (hok : (bfs.map (fun b => b.toFn.name) ++ exits').all fnNameOk = true) :
    CompiledBudgetRec T lt extCallees exits' nX bfs hints maxBound exportBounds :=
  c.weakenBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) hsmall hnodup hok

@[expose] noncomputable def Chunk.weakenBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (c : Chunk T lt exits nX) : checkWeakenSccChunk L exits' c = true → Chunk T lt exits' nX' :=
  Chunk.casesOn (motive := fun c => checkWeakenSccChunk L exits' c = true → Chunk T lt exits' nX') c
    (fun cc hchk => .acyc (cc.weakenBy L hcl exits' nX' hm hchk))
    fun ext bfs hints maxB expB cbr hchk =>
      let hp := checkWeakenSccChunk_parts hchk
      let hmap : (bfs.map BudgetFn.toFn).map Fn.name = bfs.map (fun b => b.toFn.name) :=
        List.map_map (g := Fn.name) (f := BudgetFn.toFn) (l := bfs)
      .recBudgetSCC ext bfs hints maxB expB
        (cbr.weakenBy L hcl exits' nX' hm hp.1
          (Eq.mp (congrArg (fun l => (l ++ exits').Nodup) hmap) hp.2.1)
          (Eq.mp (congrArg (fun l => (l ++ exits').all fnNameOk = true) hmap) hp.2.2))

@[expose] noncomputable def Chunk.weakenNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (c : Chunk T lt [] nX)
    (hchk : checkWeakenSccChunk L exits' c = true) : Chunk T lt exits' nX' :=
  c.weakenBy L hcl exits' nX' weaken_nil_hm hchk

@[expose] noncomputable def Chunk.weakenExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits') (c : Chunk T lt exits nX)
    (hchk : checkWeakenSccChunk L exits' c = true) : Chunk T lt exits' nX :=
  c.weakenBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) hchk

@[expose] noncomputable def weakenSccChunksBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (chunks : List (Chunk T lt exits nX)) :
    checkWeakenSccChunks L exits' chunks = true → List (Chunk T lt exits' nX') :=
  List.casesOn (motive := fun cs =>
      checkWeakenSccChunks L exits' cs = true → List (Chunk T lt exits' nX')) chunks
    (fun _ => [])
    fun c rest h =>
      c.weakenBy L hcl exits' nX' hm ((Bool.and_eq_true _ _ |>.mp h).1) ::
        weakenSccChunksBy L hcl exits' nX' hm rest ((Bool.and_eq_true _ _ |>.mp h).2)
termination_by structural chunks

@[expose] noncomputable def weakenSccChunksNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (chunks : List (Chunk T lt [] nX))
    (h : checkWeakenSccChunks L exits' chunks = true) : List (Chunk T lt exits' nX') :=
  weakenSccChunksBy L hcl exits' nX' weaken_nil_hm chunks h

@[expose] noncomputable def weakenSccChunksExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) : List (Chunk T lt exits' nX) :=
  weakenSccChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h

section WeakenSccChunkLemmas
variable {T : Target} (L : TargetLayout T) (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}

private theorem chunkWeaken_eqs {exits : List Sym} {nX : Nat} (exits' : List Sym) (nX' : Nat)
    (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') (c : Chunk T lt exits nX)
    (h : checkWeakenSccChunk L exits' c = true) :
    (c.weakenBy L hcl exits' nX' hm h).fns = c.fns ∧
    (c.weakenBy L hcl exits' nX' hm h).code = c.code ∧
    (c.weakenBy L hcl exits' nX' hm h).maxBound = c.maxBound ∧
    ∀ nm, (c.weakenBy L hcl exits' nX' hm h).bound nm = c.bound nm := by
  cases c <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem weakenSccChunksBy_props {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    ∀ (chunks : List (Chunk T lt exits nX)) (h : checkWeakenSccChunks L exits' chunks = true),
      sccChunksFns (weakenSccChunksBy L hcl exits' nX' hm chunks h) = sccChunksFns chunks ∧
      sccChunksCode (weakenSccChunksBy L hcl exits' nX' hm chunks h) = sccChunksCode chunks ∧
      sccChunksMaxBound (weakenSccChunksBy L hcl exits' nX' hm chunks h) =
        sccChunksMaxBound chunks ∧
      (∀ nm, sccBound (weakenSccChunksBy L hcl exits' nX' hm chunks h) nm = sccBound chunks nm) ∧
      (weakenSccChunksBy L hcl exits' nX' hm chunks h).length = chunks.length
  | [], _ => ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | c :: rest, h => by
    obtain ⟨hf, hcd, hmb, hbd, hln⟩ :=
      weakenSccChunksBy_props exits' nX' hm rest ((Bool.and_eq_true _ _ |>.mp h).2)
    obtain ⟨cf, cc, cm, cb⟩ :=
      chunkWeaken_eqs L hcl exits' nX' hm c ((Bool.and_eq_true _ _ |>.mp h).1)
    dsimp only [weakenSccChunksBy, sccChunksFns, sccChunksCode, sccChunksMaxBound, sccBound,
      List.length_cons]
    refine ⟨by rw [cf, hf], by rw [cc, hcd], by rw [cm, hmb], fun nm => ?_, congrArg Nat.succ hln⟩
    rw [cf, cb nm]; split
    · rfl
    · exact hbd nm

theorem sccChunksFns_weakenSccChunksBy {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksFns (weakenSccChunksBy L hcl exits' nX' hm chunks h) = sccChunksFns chunks :=
  (weakenSccChunksBy_props L hcl exits' nX' hm chunks h).1
theorem sccChunksCode_weakenSccChunksBy {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksCode (weakenSccChunksBy L hcl exits' nX' hm chunks h) = sccChunksCode chunks :=
  (weakenSccChunksBy_props L hcl exits' nX' hm chunks h).2.1
theorem sccChunksMaxBound_weakenSccChunksBy {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksMaxBound (weakenSccChunksBy L hcl exits' nX' hm chunks h) = sccChunksMaxBound chunks :=
  (weakenSccChunksBy_props L hcl exits' nX' hm chunks h).2.2.1
theorem sccBound_weakenSccChunksBy {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') (nm : Sym)
    (chunks : List (Chunk T lt exits nX)) (h : checkWeakenSccChunks L exits' chunks = true) :
    sccBound (weakenSccChunksBy L hcl exits' nX' hm chunks h) nm = sccBound chunks nm :=
  (weakenSccChunksBy_props L hcl exits' nX' hm chunks h).2.2.2.1 nm
theorem length_weakenSccChunksBy {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    (weakenSccChunksBy L hcl exits' nX' hm chunks h).length = chunks.length :=
  (weakenSccChunksBy_props L hcl exits' nX' hm chunks h).2.2.2.2

theorem sccChunksFns_weakenSccChunksNoExit {nX : Nat} (exits' : List Sym) (nX' : Nat)
    (chunks : List (Chunk T lt [] nX)) (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksFns (weakenSccChunksNoExit L hcl exits' nX' chunks h) = sccChunksFns chunks :=
  sccChunksFns_weakenSccChunksBy L hcl exits' nX' weaken_nil_hm chunks h
theorem sccChunksCode_weakenSccChunksNoExit {nX : Nat} (exits' : List Sym) (nX' : Nat)
    (chunks : List (Chunk T lt [] nX)) (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksCode (weakenSccChunksNoExit L hcl exits' nX' chunks h) = sccChunksCode chunks :=
  sccChunksCode_weakenSccChunksBy L hcl exits' nX' weaken_nil_hm chunks h
theorem sccChunksMaxBound_weakenSccChunksNoExit {nX : Nat} (exits' : List Sym) (nX' : Nat)
    (chunks : List (Chunk T lt [] nX)) (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksMaxBound (weakenSccChunksNoExit L hcl exits' nX' chunks h) =
      sccChunksMaxBound chunks :=
  sccChunksMaxBound_weakenSccChunksBy L hcl exits' nX' weaken_nil_hm chunks h
theorem sccBound_weakenSccChunksNoExit {nX : Nat} (exits' : List Sym) (nX' : Nat) (nm : Sym)
    (chunks : List (Chunk T lt [] nX)) (h : checkWeakenSccChunks L exits' chunks = true) :
    sccBound (weakenSccChunksNoExit L hcl exits' nX' chunks h) nm = sccBound chunks nm :=
  sccBound_weakenSccChunksBy L hcl exits' nX' weaken_nil_hm nm chunks h
theorem length_weakenSccChunksNoExit {nX : Nat} (exits' : List Sym) (nX' : Nat)
    (chunks : List (Chunk T lt [] nX)) (h : checkWeakenSccChunks L exits' chunks = true) :
    (weakenSccChunksNoExit L hcl exits' nX' chunks h).length = chunks.length :=
  length_weakenSccChunksBy L hcl exits' nX' weaken_nil_hm chunks h

theorem sccChunksFns_weakenSccChunksExits {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (hsub : ∀ s ∈ exits, s ∈ exits') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksFns (weakenSccChunksExits L hcl exits' hsub chunks h) = sccChunksFns chunks :=
  sccChunksFns_weakenSccChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h
theorem sccChunksCode_weakenSccChunksExits {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (hsub : ∀ s ∈ exits, s ∈ exits') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksCode (weakenSccChunksExits L hcl exits' hsub chunks h) = sccChunksCode chunks :=
  sccChunksCode_weakenSccChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h
theorem sccChunksMaxBound_weakenSccChunksExits {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (hsub : ∀ s ∈ exits, s ∈ exits') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    sccChunksMaxBound (weakenSccChunksExits L hcl exits' hsub chunks h) =
      sccChunksMaxBound chunks :=
  sccChunksMaxBound_weakenSccChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h
theorem sccBound_weakenSccChunksExits {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (hsub : ∀ s ∈ exits, s ∈ exits') (nm : Sym) (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    sccBound (weakenSccChunksExits L hcl exits' hsub chunks h) nm = sccBound chunks nm :=
  sccBound_weakenSccChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) nm chunks h
theorem length_weakenSccChunksExits {exits : List Sym} {nX : Nat} (exits' : List Sym)
    (hsub : ∀ s ∈ exits, s ∈ exits') (chunks : List (Chunk T lt exits nX))
    (h : checkWeakenSccChunks L exits' chunks = true) :
    (weakenSccChunksExits L hcl exits' hsub chunks h).length = chunks.length :=
  length_weakenSccChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h

end WeakenSccChunkLemmas

private theorem chunkCallsOk_weakenBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (extSigs : List SigEntry) (c : Chunk T lt exits nX)
    (hwk : checkWeakenSccChunk L exits' c = true) (h : c.callsOk extSigs = true) :
    (c.weakenBy L hcl exits' nX' hm hwk).callsOk extSigs = true := by
  have hsub : ∀ s ∈ exits, s ∈ exits' := fun s hs => (hm s hs).1
  cases c with
  | acyc cc =>
    simp only [Chunk.weakenBy, Chunk.callsOk, CompiledChunk.weakenBy,
      Module.checkAcyclic, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkFnsCallsOk_mono_exits hsub _ [] cc.fs h.2⟩
  | recBudgetSCC _ _ _ _ _ _ =>
    simp only [Chunk.weakenBy, Chunk.callsOk, LinkRec.checkCyclic, Bool.and_eq_true,
      List.all_eq_true] at h ⊢
    exact ⟨h.1, fun fn hfn => exprCheckCallsOk_mono_exits hsub _ (h.2 fn hfn)⟩

theorem checkChunksCalls_weakenSccChunksBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    ∀ (extSigs : List SigEntry) (chunks : List (Chunk T lt exits nX))
      (hwk : checkWeakenSccChunks L exits' chunks = true),
      checkChunksCalls exits extSigs chunks = true →
      checkChunksCalls exits' extSigs (weakenSccChunksBy L hcl exits' nX' hm chunks hwk) = true
  | _, [], _, _ => rfl
  | extSigs, c :: rest, _, h => by
    dsimp only [checkChunksCalls, weakenSccChunksBy] at h ⊢
    simp only [Bool.and_eq_true, (chunkWeaken_eqs L hcl exits' nX' hm c _).1] at h ⊢
    exact ⟨chunkCallsOk_weakenBy L hcl exits' nX' hm extSigs c _ h.1,
      checkChunksCalls_weakenSccChunksBy L hcl exits' nX' hm _ rest _ h.2⟩

theorem checkChunksCalls_weakenSccChunksNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (extSigs : List SigEntry)
    (chunks : List (Chunk T lt [] nX)) (hwk : checkWeakenSccChunks L exits' chunks = true)
    (h : checkChunksCalls [] extSigs chunks = true) :
    checkChunksCalls exits' extSigs (weakenSccChunksNoExit L hcl exits' nX' chunks hwk) = true :=
  checkChunksCalls_weakenSccChunksBy L hcl exits' nX' weaken_nil_hm extSigs chunks hwk h

theorem checkChunksCalls_weakenSccChunksExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits') (extSigs : List SigEntry)
    (chunks : List (Chunk T lt exits nX)) (hwk : checkWeakenSccChunks L exits' chunks = true)
    (h : checkChunksCalls exits extSigs chunks = true) :
    checkChunksCalls exits' extSigs (weakenSccChunksExits L hcl exits' hsub chunks hwk) = true :=
  checkChunksCalls_weakenSccChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩)
    extSigs chunks hwk h

/-! ## 2. Shared Proof Core & `LinkedCertScc` / `LinkedCertSccTables` API -/

private theorem fnSpec_host_src_of_le_aux {T : Target} {lt : LegalTarget}
    {host : T.mach.Host} {sem0 : Env} {bound nX : Nat} {f : Fn}
    (hhost : T.Defined host f.name ∧
      T.FnSpec host f.name
        (legalEnv lt (Env.onlyFn f sem0) f.name (lt.legalSig f.as) (lt.legalSig f.rs)) bound nX)
    (spec : Spec f.as f.rs) (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', spec args m Q X → spec args m Q X')
    (hle : ∀ args m Q X, spec args m Q X → sem0 f.name f.as f.rs args m Q X) :
    T.Defined host f.name ∧ T.FnSpec host f.name spec bound nX :=
  ⟨hhost.1, Target.FnSpec.of_spec T (fnSpec_of_legalEnv_onlyFn has hrs hhost.2)
    fun args m Q X hs => hle args m Q _ (hnoex args m Q X _ hs)⟩

private theorem eventually_ret1_i64_of_le_aux {T : Target} {lt : LegalTarget}
    {maxStack maxMem maxBound nX : Nat} (host : T.mach.Host) (bound : Sym → Nat)
    (hble : ∀ nm, bound nm ≤ maxBound) (I : TargetInit T maxStack maxMem) {sem0 : Env} {f : Fn}
    (hhost : T.FnSpec host f.name
      (legalEnv lt (Env.onlyFn f sem0) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (bound f.name) nX)
    (hret : f.rs = [i64]) (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (spec : Spec f.as [i64]) (hnoex : ∀ args m Q X X', spec args m Q X → spec args m Q X')
    (hle : ∀ args m Q X, spec args m Q X → sem0 f.name f.as [i64] args m Q X)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : Val i64)
    (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs f.as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack) :
    Eventually (T.mach.step host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (bound f.name) bsMem args) (T.mach.labelAddr host f.name)) := by
  have hsrc := fnSpec_of_legalEnv_onlyFn has hrs hhost; rw [hret] at hsrc
  exact I.run_ret1_i64_of host bound maxBound hble
    (Target.FnSpec.of_spec T hsrc fun args m Q X hs => hle args m Q _ (hnoex args m Q X _ hs))
    bsMem args v hbs hargs hspec hQ hbound

structure LinkedCertScc (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (mod : Module)
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) (extSigs : List SigEntry := mod.externs.map Extern.sig) :
    Type 1 where
  chunks : List (Chunk T lt exits nX)
  linkCheck : checkLinkSccList L ext₀ chunks = true
  callsCheck : checkChunksCalls exits extSigs chunks = true
  fns_eq : mod.fns = sccChunksFns chunks
  supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true
  maxBound_le : sccChunksMaxBound chunks ≤ maxBound

namespace LinkedCertScc

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat} {extSigs : List SigEntry}

@[expose] noncomputable def host
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) : T.mach.Host :=
  sccHost L ext₀ cert.chunks cert.linkCheck
@[expose] noncomputable def code
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) : List T.Directive :=
  sccChunksCode cert.chunks
@[expose] noncomputable def bound
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) (nm : Sym) : Nat :=
  sccBound cert.chunks nm
@[expose] noncomputable def sem
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (Γ₀ : Env := fun _ _ _ _ _ _ _ => False) : Env :=
  semChunks extSigs Γ₀ cert.chunks
@[expose] def numChunks
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) : Nat :=
  cert.chunks.length

@[expose] noncomputable def ofLinkedCert
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (hdisj : !(ext₀.any (fun p => (mod.fns.map Fn.name).any (fun nm => nm == p.1.1))) = true)
    (hcalls : checkChunksCalls exits (mod.externs.map Extern.sig)
      (cert.chunks.map Chunk.acyc) = true) :
    LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound where
  chunks := cert.chunks.map Chunk.acyc
  linkCheck := checkLinkSccList_map_acyc L ext₀ cert.chunks cert.linkCheck
    (cert.fns_eq ▸ hdisj)
  callsCheck := hcalls
  fns_eq := (chunks_map_acyc_props cert.chunks).1 ▸ cert.fns_eq
  supportsAll := cert.supportsAll
  maxBound_le := (chunks_map_acyc_props cert.chunks).2.2.1 ▸ cert.maxBound_le

@[expose] noncomputable def append {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat} {extSigs₁ extSigs₂ extSigs : List SigEntry}
    (c₁ : LinkedCertScc T L lt hcl mod₁ ext₀ exits nX maxB₁ extSigs₁)
    (c₂ : LinkedCertScc T L lt hcl mod₂ ext₂ exits nX maxB₂ extSigs₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkSccList L ext₀ (c₁.chunks ++ c₂.chunks) = true)
    (hcalls : checkChunksCalls exits extSigs (c₁.chunks ++ c₂.chunks) = true) :
    LinkedCertScc T L lt hcl mod ext₀ exits nX (Nat.max maxB₁ maxB₂) extSigs where
  chunks := c₁.chunks ++ c₂.chunks; linkCheck := hchk; callsCheck := hcalls
  fns_eq := hmod.trans
    ((congr (congrArg List.append c₁.fns_eq) c₂.fns_eq).trans (sccChunksFns_append _ _).symm)
  supportsAll := fun f hf =>
    (List.mem_append.mp (hmod ▸ hf)).elim (c₁.supportsAll f) (c₂.supportsAll f)
  maxBound_le := (sccChunksMaxBound_append _ _).symm ▸
    Nat.max_le.mpr ⟨Nat.le_trans c₁.maxBound_le (Nat.le_max_left _ _),
      Nat.le_trans c₂.maxBound_le (Nat.le_max_right _ _)⟩

@[expose] noncomputable def weakenBy
    (c : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) (exits' : List Sym)
    (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksBy L hcl exits' nX' hm c.chunks hweaken) = true) :
    LinkedCertScc T L lt hcl mod ext₀ exits' nX' maxBound extSigs where
  chunks := weakenSccChunksBy L hcl exits' nX' hm c.chunks hweaken; linkCheck := hchk
  callsCheck := checkChunksCalls_weakenSccChunksBy L hcl exits' nX' hm extSigs c.chunks
    hweaken c.callsCheck
  fns_eq := c.fns_eq.trans
    (sccChunksFns_weakenSccChunksBy L hcl exits' nX' hm c.chunks hweaken).symm
  supportsAll := c.supportsAll
  maxBound_le :=
    (sccChunksMaxBound_weakenSccChunksBy L hcl exits' nX' hm c.chunks hweaken).symm ▸ c.maxBound_le

@[expose] noncomputable def weakenNoExit
    (c : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs) (exits' : List Sym) (nX' : Nat)
    (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksNoExit L hcl exits' nX' c.chunks hweaken) = true) :
    LinkedCertScc T L lt hcl mod ext₀ exits' nX' maxBound extSigs :=
  c.weakenBy exits' nX' weaken_nil_hm hweaken hchk

@[expose] noncomputable def weakenExits
    (c : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) (exits' : List Sym)
    (hsub : ∀ s ∈ exits, s ∈ exits') (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksExits L hcl exits' hsub c.chunks hweaken) = true) :
    LinkedCertScc T L lt hcl mod ext₀ exits' nX maxBound extSigs :=
  c.weakenBy exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) hweaken hchk

theorem weakenNoExit_numChunks (c : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs)
    (exits' : List Sym) (nX' : Nat) (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksNoExit L hcl exits' nX' c.chunks hweaken) = true) :
    (c.weakenNoExit exits' nX' hweaken hchk).numChunks = c.numChunks :=
  length_weakenSccChunksNoExit L hcl exits' nX' c.chunks hweaken
theorem weakenNoExit_code (c : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs)
    (exits' : List Sym) (nX' : Nat) (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksNoExit L hcl exits' nX' c.chunks hweaken) = true) :
    (c.weakenNoExit exits' nX' hweaken hchk).code = c.code :=
  sccChunksCode_weakenSccChunksNoExit L hcl exits' nX' c.chunks hweaken
theorem weakenNoExit_bound (c : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs)
    (exits' : List Sym) (nX' : Nat) (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksNoExit L hcl exits' nX' c.chunks hweaken) = true) (nm : Sym) :
    (c.weakenNoExit exits' nX' hweaken hchk).bound nm = c.bound nm :=
  sccBound_weakenSccChunksNoExit L hcl exits' nX' nm c.chunks hweaken

theorem weakenExits_numChunks (c : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksExits L hcl exits' hsub c.chunks hweaken) = true) :
    (c.weakenExits exits' hsub hweaken hchk).numChunks = c.numChunks :=
  length_weakenSccChunksExits L hcl exits' hsub c.chunks hweaken
theorem weakenExits_code (c : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksExits L hcl exits' hsub c.chunks hweaken) = true) :
    (c.weakenExits exits' hsub hweaken hchk).code = c.code :=
  sccChunksCode_weakenSccChunksExits L hcl exits' hsub c.chunks hweaken
theorem weakenExits_bound (c : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (hweaken : checkWeakenSccChunks L exits' c.chunks = true)
    (hchk : checkLinkSccList L ext₀
      (weakenSccChunksExits L hcl exits' hsub c.chunks hweaken) = true) (nm : Sym) :
    (c.weakenExits exits' hsub hweaken hchk).bound nm = c.bound nm :=
  sccBound_weakenSccChunksExits L hcl exits' hsub nm c.chunks hweaken

theorem bound_le_max
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) (nm : Sym) :
    cert.bound nm ≤ maxBound := Nat.le_trans (sccBound_le_max cert.chunks nm) cert.maxBound_le
theorem bound_eq_chunk
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    {c : Chunk T lt exits nX} (hc : c ∈ cert.chunks) {nm : Sym} (hnm : nm ∈ c.fns.map Fn.name) :
    cert.bound nm = c.bound nm :=
  sccBound_eq_chunk cert.chunks
    (List.nodup_append.mp (checkLinkSccList_parts cert.linkCheck).2.2.2.2.1).1 c hc hnm
theorem prog_host (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) :
    T.mach.prog cert.host = cert.code ++ exits.map T.frame.label :=
  sccProg_host L ext₀ cert.chunks cert.linkCheck
theorem code_infix_host (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) :
    cert.code.IsInfixAt (T.mach.prog cert.host) 0 :=
  sccCode_infix_host L ext₀ cert.chunks cert.linkCheck
theorem labelsUnique (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) :
    T.LabelsUnique cert.host := sccLabelsUnique L hcl ext₀ cert.chunks cert.linkCheck
theorem defined_exit_host (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    {g : Sym} (hg : g ∈ exits) : T.Defined cert.host g :=
  sccDefined_exit_host L ext₀ cert.chunks cert.linkCheck hg

theorem fnSpec_linked [PostPairOk T]
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (Γ₀ : Env) (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_ext : ∀ nm ∈ mod.fns.map Fn.name, nm ∉ extSigs.map Prod.fst)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec cert.host p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name
        (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (cert.bound f.name) nX := by
  obtain ⟨c, hc, hfc⟩ := chunkOps.mem_chunk_of_mem_allFns (cert.fns_eq ▸ hf)
  exact linkChunks_fnSpec_linked L hcl ext₀ extSigs Γ₀ cert.chunks cert.linkCheck
    cert.callsCheck hnd_ext (fun nm hm => hdisj_ext nm (cert.fns_eq ▸ hm))
    (fun g hg => hwf g (cert.fns_eq ▸ hg)) (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
    hext hext_uniq c hc f hfc

theorem fnSpec_host [PostPairOk T] (cert : LinkedCertScc T L lt hcl mod [] exits nX maxBound [])
    (hwf : ∀ f ∈ mod.fns, f.Wf) {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name
        (legalEnv lt (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
          (lt.legalSig f.as) (lt.legalSig f.rs)) (cert.bound f.name) nX :=
  cert.fnSpec_linked (fun _ _ _ _ _ _ _ => False) List.nodup_nil
    (fun _ _ hm => nomatch hm) hwf (fun _ h => nomatch h) (fun _ h => nomatch h) hf

theorem fnSpec_host_src_of_le [PostPairOk T]
    (cert : LinkedCertScc T L lt hcl mod [] exits nX maxBound [])
    (hwf : ∀ f ∈ mod.fns, f.Wf) {f : Fn} (hf : f ∈ mod.fns) (spec : Spec f.as f.rs)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', spec args m Q X → spec args m Q X')
    (hle : ∀ args m Q X, spec args m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) f.name f.as f.rs args m Q X) :
    T.Defined cert.host f.name ∧ T.FnSpec cert.host f.name spec (cert.bound f.name) nX :=
  fnSpec_host_src_of_le_aux (cert.fnSpec_host hwf hf) spec has hrs hnoex hle

theorem semChunks_of_head {c : Chunk T lt exits nX} {cs : List (Chunk T lt exits nX)}
    {extSigs : List SigEntry} {Γ₀ : Env} {f : Fn}
    (hnot : f.name ∉ (sccChunksFns cs).map Fn.name) (xs : Tup Val f.as) (m : Mem 64)
    (Q : Post f.rs) (X : XPost) (h : c.sem extSigs Γ₀ f.name f.as f.rs xs m Q X) :
    semChunks extSigs Γ₀ (c :: cs) f.name f.as f.rs xs m Q X :=
  chunkOps.sem_of_head hnot xs m Q X h

theorem recBudgetChunk_sem_of_budgetSemScc {extCallees : List (SigEntry × Nat)}
    {bfs : List BudgetFn} {hints : List T.toIsa.Hints} {maxB : Nat}
    {exportBounds : List (Sym × Nat)}
    (cbr : CompiledBudgetRec T lt extCallees exits nX bfs hints maxB exportBounds)
    {extSigs : List SigEntry} {Γ₀ : Env} {bfn : BudgetFn} (hbfn : bfn ∈ bfs) {sb : Nat}
    (hsb : sb ≤ budgetBound exportBounds maxB bfn.toFn.name)
    {xs : Tup Val bfn.toFn.as} {m : Mem 64} {Q : Post bfn.toFn.rs} {X : XPost}
    (hsem : BudgetEnv.semScc
      { fns := bfs, externs := externsOfSigs extSigs, exits := exits } Γ₀ sb
      bfn.toFn.name bfn.toFn.as bfn.toFn.rs xs m Q X) :
    (Chunk.recBudgetSCC extCallees bfs hints maxB exportBounds cbr).sem extSigs Γ₀
      bfn.toFn.name bfn.toFn.as bfn.toFn.rs xs m Q X :=
  Or.inl ⟨List.mem_map_of_mem hbfn,
    BudgetEnv.semScc_budget_mono { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
      Γ₀ hsb _ _ _ _ _ _ _ hsem⟩

theorem acycChunk_sem_of_semScc (cc : CompiledChunk T lt exits nX)
    {extSigs : List SigEntry} {Γ₀ : Env} {f : Fn} (hf : f ∈ cc.fs)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (hsem : Env.semScc { fns := cc.fs, externs := externsOfSigs extSigs, exits := exits }
      Γ₀ f.name f.as f.rs xs m Q X) :
    (Chunk.acyc cc).sem extSigs Γ₀ f.name f.as f.rs xs m Q X :=
  Or.inl ⟨List.mem_map_of_mem hf, hsem⟩

section ConcreteInit
set_option compiler.extract_closed false
set_option compiler.reuse false
variable {maxStack maxMem : Nat}

theorem run_fnSpec (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (I : TargetInit T maxStack maxMem) {nm : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hf : T.FnSpec cert.host nm spec (cert.bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post bs} {X : XPost}
    (hspec : spec args (bsMem.At 0x1000#64) Q X) {post : T.mach.State → Prop}
    (hpost : ∀ st,
      (T.mach.pc st = I.ra0 ∧ ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ Eq m' ⋆ T.Exit I.sp0 (cert.bound nm) ⋆
          Std.ExtHashMap.emp)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
        T.mach.pc st = T.mach.labelAddr cert.host sym' ∧ T.ArgsIn xs (T.mach.data st)) → post st)
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host) post
      (T.mach.mkState (I.initState (cert.bound nm) bsMem args) (T.mach.labelAddr cert.host nm)) :=
  I.run_fnSpec_of cert.host cert.bound maxBound cert.bound_le_max hf bsMem args hbs hargs hspec
    hpost hbound

theorem run_ret1 (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (I : TargetInit T maxStack maxMem) {nm : Sym} {as : List Ty} {t : Ty} {spec : Spec as [t]}
    (hf : T.FnSpec cert.host nm spec (cert.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val t) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [t]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st))
      (T.mach.mkState (I.initState (cert.bound nm) bsMem args) (T.mach.labelAddr cert.host nm)) :=
  I.run_ret1_of cert.host cert.bound maxBound cert.bound_le_max hf bsMem args v hbs hargs hspec hQ
    hbound

theorem run_ret1_i64 (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (I : TargetInit T maxStack maxMem) {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec cert.host nm spec (cert.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (cert.bound nm) bsMem args) (T.mach.labelAddr cert.host nm)) :=
  I.run_ret1_i64_of cert.host cert.bound maxBound cert.bound_le_max hf bsMem args v hbs hargs hspec
    hQ hbound

theorem eventually_ret1_i64_of_le [PostPairOk T]
    (cert : LinkedCertScc T L lt hcl mod [] exits nX maxBound [])
    (I : TargetInit T maxStack maxMem) (hwf : ∀ f ∈ mod.fns, f.Wf)
    {f : Fn} (hf : f ∈ mod.fns) (hret : f.rs = [i64])
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (spec : Spec f.as [i64])
    (hnoex : ∀ args m Q X X', spec args m Q X → spec args m Q X')
    (hle : ∀ args m Q X, spec args m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) f.name f.as [i64] args m Q X)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : Val i64)
    (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs f.as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (cert.bound f.name) bsMem args)
        (T.mach.labelAddr cert.host f.name)) :=
  eventually_ret1_i64_of_le_aux cert.host cert.bound cert.bound_le_max I
    (cert.fnSpec_host hwf hf).2 hret has hrs spec hnoex hle bsMem args v hbs hargs hspec hQ hbound

end ConcreteInit

end LinkedCertScc

/-! ## 2b. Table-Aware `LinkedCertSccTables` Certificate Structure & Proof API (`IC-4a`) -/

@[expose] def liftLegacySccChunks {T : Target} {lt : LegalTarget} (tables : List CallTable)
    {exits : List Sym} {nX : Nat} (cs : List (Chunk T lt exits nX)) :
    (∀ f ∈ sccChunksFns cs, (f.earlyOpt).body.supportsSource lt = true) →
    List (ChunkTables T lt tables exits nX) :=
  List.casesOn (motive := fun cs =>
      (∀ f ∈ sccChunksFns cs, (f.earlyOpt).body.supportsSource lt = true) →
      List (ChunkTables T lt tables exits nX)) cs
    (fun _ => [])
    fun c cs' hs =>
      .legacy c (fun f hf => hs f (List.mem_append_left _ hf)) ::
        liftLegacySccChunks tables cs' (fun f hf => hs f (List.mem_append_right _ hf))
termination_by structural cs

theorem liftLegacy_props {T : Target} {lt : LegalTarget} (tables : List CallTable)
    {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (Chunk T lt exits nX))
      (hs : ∀ f ∈ sccChunksFns cs, (f.earlyOpt).body.supportsSource lt = true),
      sccChunksFnsTables (liftLegacySccChunks tables cs hs) = sccChunksFns cs ∧
      sccChunksCodeTables (liftLegacySccChunks tables cs hs) = sccChunksCode cs ∧
      sccChunksMaxBoundTables (liftLegacySccChunks tables cs hs) = sccChunksMaxBound cs ∧
      (∀ acc, checkSccChunksExtTables acc (liftLegacySccChunks tables cs hs) =
        checkSccChunksExt acc cs) ∧
      (∀ extSigs, checkChunksCallsTables exits extSigs (liftLegacySccChunks tables cs hs) =
        checkChunksCalls exits extSigs cs) ∧
      (∀ extSigs Γ₀, semChunksTables extSigs Γ₀ (liftLegacySccChunks tables cs hs) =
        semChunks extSigs Γ₀ cs)
  | [], _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | _ :: cs, hs => by
    obtain ⟨hf, hcd, hmb, hext, hcal, hsem⟩ :=
      liftLegacy_props tables cs (fun f h => hs f (List.mem_append_right _ h))
    exact ⟨congrArg (_ ++ ·) hf, congrArg (_ ++ ·) hcd, congrArg (Nat.max _) hmb,
      fun _ => congrArg (_ && ·) (hext _), fun _ => congrArg (_ && ·) (hcal _),
      fun _ _ => hsem _ _⟩

theorem checkLinkSccListTables_liftLegacy_nil {T : Target} (L : TargetLayout T)
    {lt : LegalTarget} {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (cs : List (Chunk T lt exits nX))
    (hs : ∀ f ∈ sccChunksFns cs, (f.earlyOpt).body.supportsSource lt = true)
    (h : checkLinkSccList L ext₀ cs = true) :
    checkLinkSccListTables L [] ext₀ (liftLegacySccChunks [] cs hs) = true := by
  obtain ⟨hf, hcd, _, hext, _, _⟩ := liftLegacy_props [] cs hs
  dsimp only [checkLinkSccList, checkHostNamesOk] at h
  dsimp only [checkLinkSccListTables, sccFullCodeTables, emitTables]
  rw [List.flatMap_nil, List.append_nil, hf, hcd, hext]; simpa [Bool.and_assoc] using h

@[expose] def weakenSccChunksTables {T : Target} {lt : LegalTarget}
    {tables tables' : List CallTable} {exits : List Sym} {nX : Nat}
    (hsub : ∀ t ∈ tables, t ∈ tables') (cs : List (ChunkTables T lt tables exits nX)) :
    List (ChunkTables T lt tables' exits nX) :=
  List.casesOn cs [] fun c cs' => c.weakenTables hsub :: weakenSccChunksTables hsub cs'
termination_by structural cs

theorem weakenSccChunksTables_props {T : Target} {lt : LegalTarget}
    {tables tables' : List CallTable} {exits : List Sym} {nX : Nat}
    (hsub : ∀ t ∈ tables, t ∈ tables') :
    ∀ (cs : List (ChunkTables T lt tables exits nX)),
      sccChunksFnsTables (weakenSccChunksTables hsub cs) = sccChunksFnsTables cs ∧
      sccChunksCodeTables (weakenSccChunksTables hsub cs) = sccChunksCodeTables cs ∧
      sccChunksMaxBoundTables (weakenSccChunksTables hsub cs) = sccChunksMaxBoundTables cs ∧
      (∀ extSigs, checkChunksCallsTables exits extSigs (weakenSccChunksTables hsub cs) =
        checkChunksCallsTables exits extSigs cs) ∧
      (∀ extSigs Γ₀, semChunksTables extSigs Γ₀ (weakenSccChunksTables hsub cs) =
        semChunksTables extSigs Γ₀ cs)
  | [] => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | c :: cs => by
    obtain ⟨hf, hcd, hmb, hcal, hsem⟩ := weakenSccChunksTables_props hsub cs
    cases c <;> exact ⟨congrArg (_ ++ ·) hf, congrArg (_ ++ ·) hcd, congrArg (Nat.max _) hmb,
      fun _ => congrArg (_ && ·) (hcal _), fun _ _ => hsem _ _⟩

theorem chunksTables_map_acyc_props {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} :
    ∀ cs : List (CompiledChunkTables T lt tables exits nX),
      sccChunksFnsTables (cs.map ChunkTables.acyc) = chunksFnsTables cs ∧
      sccChunksCodeTables (cs.map ChunkTables.acyc) = chunksCodeTables cs ∧
      sccChunksMaxBoundTables (cs.map ChunkTables.acyc) = chunksMaxBoundTables cs ∧
      ∀ acc, checkSccChunksExtTables acc (cs.map ChunkTables.acyc) = checkChunksExtTables acc cs
  | [] => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | _ :: cs => let ⟨hf, hcd, hmb, hext⟩ := chunksTables_map_acyc_props cs
    ⟨congrArg (_ ++ ·) hf, congrArg (_ ++ ·) hcd, congrArg (Nat.max _) hmb,
      fun _ => congrArg (_ && ·) (hext _)⟩

structure LinkedCertSccTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (_hcl : Rega.LabelClean T.toIsa) (mod : Module) (tables : List CallTable := [])
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) (extSigs : List SigEntry := mod.externs.map Extern.sig) :
    Type 1 where
  chunks : List (ChunkTables T lt tables exits nX)
  linkCheck : checkLinkSccListTables L tables ext₀ chunks = true
  labelsUnique_pf : T.LabelsUnique (sccTablesHost L tables ext₀ chunks linkCheck)
  callsCheck : checkChunksCallsTables exits extSigs chunks = true
  fns_eq : mod.fns = sccChunksFnsTables chunks
  supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true
  maxBound_le : sccChunksMaxBoundTables chunks ≤ maxBound

namespace LinkedCertSccTables

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat} {extSigs : List SigEntry}

@[expose] noncomputable def ofClean (htcl : EmitTableClean T.toIsa)
    (chunks : List (ChunkTables T lt tables exits nX))
    (linkCheck : checkLinkSccListTables L tables ext₀ chunks = true)
    (callsCheck : checkChunksCallsTables exits extSigs chunks = true)
    (fns_eq : mod.fns = sccChunksFnsTables chunks)
    (supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (maxBound_le : sccChunksMaxBoundTables chunks ≤ maxBound) :
    LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs :=
  ⟨chunks, linkCheck, sccTablesLabelsUnique L hcl htcl tables ext₀ chunks linkCheck,
    callsCheck, fns_eq, supportsAll, maxBound_le⟩

@[expose] noncomputable def ofNil (chunks : List (ChunkTables T lt [] exits nX))
    (linkCheck : checkLinkSccListTables L [] ext₀ chunks = true)
    (callsCheck : checkChunksCallsTables exits extSigs chunks = true)
    (fns_eq : mod.fns = sccChunksFnsTables chunks)
    (supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (maxBound_le : sccChunksMaxBoundTables chunks ≤ maxBound) :
    LinkedCertSccTables T L lt hcl mod [] ext₀ exits nX maxBound extSigs :=
  ⟨chunks, linkCheck, sccTablesNilLabelsUnique L hcl ext₀ chunks linkCheck,
    callsCheck, fns_eq, supportsAll, maxBound_le⟩

@[expose] noncomputable def ofLabelsNodup (chunks : List (ChunkTables T lt tables exits nX))
    (linkCheck : checkLinkSccListTables L tables ext₀ chunks = true)
    (hnodup : L.labelsNodup (sccFullCodeTables tables chunks ++ exits.map T.frame.label) = true)
    (callsCheck : checkChunksCallsTables exits extSigs chunks = true)
    (fns_eq : mod.fns = sccChunksFnsTables chunks)
    (supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (maxBound_le : sccChunksMaxBoundTables chunks ≤ maxBound) :
    LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs :=
  ⟨chunks, linkCheck, L.labelsUnique_layoutOf _ hnodup,
    callsCheck, fns_eq, supportsAll, maxBound_le⟩

@[expose] noncomputable def host
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    T.mach.Host := sccTablesHost L tables ext₀ cert.chunks cert.linkCheck
@[expose] noncomputable def code
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    List T.Directive := sccFullCodeTables tables cert.chunks
@[expose] noncomputable def fnCode
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    List T.Directive := sccChunksCodeTables cert.chunks
@[expose] def tablesList
    (_cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    List CallTable := tables
@[expose] noncomputable def bound
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (nm : Sym) : Nat := sccBoundTables cert.chunks nm
@[expose] noncomputable def sem
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (Γ₀ : Env := fun _ _ _ _ _ _ _ => False) : Env := semChunksTables extSigs Γ₀ cert.chunks
@[expose] def numChunks
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) : Nat :=
  cert.chunks.length

@[expose] noncomputable def ofLinkedCertScc
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) :
    LinkedCertSccTables T L lt hcl mod [] ext₀ exits nX maxBound extSigs :=
  let hs : ∀ f ∈ sccChunksFns cert.chunks, (f.earlyOpt).body.supportsSource lt = true :=
    cert.fns_eq ▸ cert.supportsAll
  let cs := liftLegacySccChunks [] cert.chunks hs
  let hp := liftLegacy_props [] cert.chunks hs
  ofNil (hcl := hcl) cs (checkLinkSccListTables_liftLegacy_nil L ext₀ cert.chunks hs cert.linkCheck)
    ((hp.2.2.2.2.1 extSigs).symm ▸ cert.callsCheck) (hp.1.symm ▸ cert.fns_eq)
    (supportsTablesAll_of_supportsAll cert.supportsAll) (hp.2.2.1.symm ▸ cert.maxBound_le)

@[expose] noncomputable def ofLinkedCert (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (hdisj : !(ext₀.any (fun p => (mod.fns.map Fn.name).any (· == p.1.1))) = true)
    (hcalls : checkChunksCalls exits (mod.externs.map Extern.sig)
      (cert.chunks.map Chunk.acyc) = true) :
    LinkedCertSccTables T L lt hcl mod [] ext₀ exits nX maxBound :=
  ofLinkedCertScc (LinkedCertScc.ofLinkedCert cert hdisj hcalls)

theorem ofLinkedCertTables_linkCheck
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (hdisj : !(ext₀.any (fun p => (mod.fns.map Fn.name).any (· == p.1.1))) = true) :
    checkLinkSccListTables L tables ext₀ (cert.chunks.map ChunkTables.acyc) = true := by
  have hp := chunksTables_map_acyc_props cert.chunks
  have hl := cert.linkCheck; dsimp only [checkLinkListTables] at hl
  dsimp only [checkLinkSccListTables, sccFullCodeTables]; rw [hp.1, hp.2.1, hp.2.2.2]
  have hd : !(ext₀.any (fun p =>
      ((chunksFnsTables cert.chunks).map Fn.name).any (· == p.1.1))) = true := by
    simpa [← cert.fns_eq] using hdisj
  simp only [Bool.and_eq_true] at hl ⊢
  exact ⟨⟨⟨⟨⟨⟨hl.1.1.1.1.1, hd⟩, hl.1.1.1.1.2⟩, hl.1.1.1.2⟩, hl.1.1.2⟩, hl.1.2⟩, hl.2⟩

theorem ofLinkedCertTables_labelsUnique
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (hchk : checkLinkSccListTables L tables ext₀ (cert.chunks.map ChunkTables.acyc) = true) :
    T.LabelsUnique (sccTablesHost L tables ext₀ (cert.chunks.map ChunkTables.acyc) hchk) := by
  intro i j l hi hj
  have hp := chunksTables_map_acyc_props cert.chunks
  rw [sccTablesProg_host] at hi hj
  dsimp only [sccFullCodeTables] at hi hj; rw [hp.2.1] at hi hj
  have hpr := cert.prog_host
  dsimp only [LinkedCertTables.code, LinkedCertTables.compiled,
    linkCompiledListTablesOfUnique] at hpr
  exact cert.labelsUnique i j l (by simpa [hpr] using hi) (by simpa [hpr] using hj)

@[expose] noncomputable def ofLinkedCertTables
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (hdisj : !(ext₀.any (fun p => (mod.fns.map Fn.name).any (· == p.1.1))) = true)
    (hcalls : checkChunksCallsTables exits (mod.externs.map Extern.sig)
      (cert.chunks.map ChunkTables.acyc) = true) :
    LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound :=
  let hp := chunksTables_map_acyc_props cert.chunks
  let hchk := ofLinkedCertTables_linkCheck cert hdisj
  { chunks := cert.chunks.map ChunkTables.acyc, linkCheck := hchk, callsCheck := hcalls
    labelsUnique_pf := ofLinkedCertTables_labelsUnique cert hchk
    fns_eq := hp.1 ▸ cert.fns_eq, supportsAll := cert.supportsAll
    maxBound_le := hp.2.2.1 ▸ cert.maxBound_le }

@[expose] noncomputable def weakenTables {tables' : List CallTable}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (hsub : ∀ t ∈ tables, t ∈ tables')
    (hchk : checkLinkSccListTables L tables' ext₀ (weakenSccChunksTables hsub cert.chunks) = true)
    (hu : T.LabelsUnique
      (sccTablesHost L tables' ext₀ (weakenSccChunksTables hsub cert.chunks) hchk)) :
    LinkedCertSccTables T L lt hcl mod tables' ext₀ exits nX maxBound extSigs :=
  let hp := weakenSccChunksTables_props hsub cert.chunks
  { chunks := weakenSccChunksTables hsub cert.chunks, linkCheck := hchk, labelsUnique_pf := hu
    callsCheck := hp.2.2.2.1 extSigs ▸ cert.callsCheck, fns_eq := hp.1 ▸ cert.fns_eq
    supportsAll := cert.supportsAll, maxBound_le := hp.2.2.1 ▸ cert.maxBound_le }

@[expose] noncomputable def weakenTablesOfClean {tables' : List CallTable}
    (htcl : EmitTableClean T.toIsa)
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (hsub : ∀ t ∈ tables, t ∈ tables')
    (hchk : checkLinkSccListTables L tables' ext₀ (weakenSccChunksTables hsub cert.chunks) = true) :
    LinkedCertSccTables T L lt hcl mod tables' ext₀ exits nX maxBound extSigs :=
  cert.weakenTables hsub hchk
    (sccTablesLabelsUnique L hcl htcl tables' ext₀ (weakenSccChunksTables hsub cert.chunks) hchk)

@[expose] noncomputable def weakenTablesOfNodup {tables' : List CallTable}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (hsub : ∀ t ∈ tables, t ∈ tables')
    (hchk : checkLinkSccListTables L tables' ext₀ (weakenSccChunksTables hsub cert.chunks) = true)
    (hnodup : L.labelsNodup (sccFullCodeTables tables' (weakenSccChunksTables hsub cert.chunks) ++
      exits.map T.frame.label) = true) :
    LinkedCertSccTables T L lt hcl mod tables' ext₀ exits nX maxBound extSigs :=
  cert.weakenTables hsub hchk (L.labelsUnique_layoutOf _ hnodup)

@[expose] noncomputable def append {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat} {extSigs₁ extSigs₂ extSigs : List SigEntry}
    (c₁ : LinkedCertSccTables T L lt hcl mod₁ tables ext₀ exits nX maxB₁ extSigs₁)
    (c₂ : LinkedCertSccTables T L lt hcl mod₂ tables ext₂ exits nX maxB₂ extSigs₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkSccListTables L tables ext₀ (c₁.chunks ++ c₂.chunks) = true)
    (hu : T.LabelsUnique (sccTablesHost L tables ext₀ (c₁.chunks ++ c₂.chunks) hchk))
    (hcalls : checkChunksCallsTables exits extSigs (c₁.chunks ++ c₂.chunks) = true) :
    LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX (Nat.max maxB₁ maxB₂) extSigs where
  chunks := c₁.chunks ++ c₂.chunks; linkCheck := hchk; labelsUnique_pf := hu; callsCheck := hcalls
  fns_eq := hmod.trans
    ((congr (congrArg List.append c₁.fns_eq) c₂.fns_eq).trans (sccChunksFnsTables_append _ _).symm)
  supportsAll := fun f hf =>
    (List.mem_append.mp (hmod ▸ hf)).elim (c₁.supportsAll f) (c₂.supportsAll f)
  maxBound_le := (sccChunksMaxBoundTables_append _ _).symm ▸
    Nat.max_le.mpr ⟨Nat.le_trans c₁.maxBound_le (Nat.le_max_left _ _),
      Nat.le_trans c₂.maxBound_le (Nat.le_max_right _ _)⟩

@[expose] noncomputable def appendOfClean {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat} {extSigs₁ extSigs₂ extSigs : List SigEntry}
    (htcl : EmitTableClean T.toIsa)
    (c₁ : LinkedCertSccTables T L lt hcl mod₁ tables ext₀ exits nX maxB₁ extSigs₁)
    (c₂ : LinkedCertSccTables T L lt hcl mod₂ tables ext₂ exits nX maxB₂ extSigs₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkSccListTables L tables ext₀ (c₁.chunks ++ c₂.chunks) = true)
    (hcalls : checkChunksCallsTables exits extSigs (c₁.chunks ++ c₂.chunks) = true) :
    LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX (Nat.max maxB₁ maxB₂) extSigs :=
  c₁.append c₂ hmod hchk
    (sccTablesLabelsUnique L hcl htcl tables ext₀ (c₁.chunks ++ c₂.chunks) hchk) hcalls

@[expose] noncomputable def appendOfNodup {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat} {extSigs₁ extSigs₂ extSigs : List SigEntry}
    (c₁ : LinkedCertSccTables T L lt hcl mod₁ tables ext₀ exits nX maxB₁ extSigs₁)
    (c₂ : LinkedCertSccTables T L lt hcl mod₂ tables ext₂ exits nX maxB₂ extSigs₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkSccListTables L tables ext₀ (c₁.chunks ++ c₂.chunks) = true)
    (hnodup : L.labelsNodup
      (sccFullCodeTables tables (c₁.chunks ++ c₂.chunks) ++ exits.map T.frame.label) = true)
    (hcalls : checkChunksCallsTables exits extSigs (c₁.chunks ++ c₂.chunks) = true) :
    LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX (Nat.max maxB₁ maxB₂) extSigs :=
  c₁.append c₂ hmod hchk (L.labelsUnique_layoutOf _ hnodup) hcalls

theorem bound_le_max
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) (nm : Sym) :
    cert.bound nm ≤ maxBound := Nat.le_trans (sccBoundTables_le_max cert.chunks nm) cert.maxBound_le
theorem bound_eq_chunk
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    {c : ChunkTables T lt tables exits nX} (hc : c ∈ cert.chunks)
    {nm : Sym} (hnm : nm ∈ c.fns.map Fn.name) : cert.bound nm = c.bound nm :=
  sccBoundTables_eq_chunk cert.chunks (List.nodup_append.mp (List.nodup_append.mp
    (checkLinkSccListTables_parts cert.linkCheck).2.2.2.2.2.1).1).1 c hc hnm
theorem prog_host
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    T.mach.prog cert.host = cert.code ++ exits.map T.frame.label :=
  sccTablesProg_host L tables ext₀ cert.chunks cert.linkCheck
theorem code_infix_host
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    cert.code.IsInfixAt (T.mach.prog cert.host) 0 :=
  sccTablesCode_infix_host L tables ext₀ cert.chunks cert.linkCheck
theorem labelsUnique
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    T.LabelsUnique cert.host := cert.labelsUnique_pf
theorem defined_exit_host
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    {g : Sym} (hg : g ∈ exits) : T.Defined cert.host g :=
  sccTablesDefined_exit_host L tables ext₀ cert.chunks cert.linkCheck hg

theorem fnSpec [PostPairOkTables T]
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host) (Γ₀ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_ext : ∀ nm ∈ mod.fns.map Fn.name, nm ∉ extSigs.map Prod.fst)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g) (htables : T.TablesOk h tables)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (cert.bound f.name) nX := by
  have hp := checkLinkSccListTables_parts cert.linkCheck
  have hnd_fns := (List.nodup_append.mp (List.nodup_append.mp hp.2.2.2.2.2.1).1).1
  have hnd : ((sccChunksFnsTables cert.chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup :=
    List.nodup_append.mpr ⟨hnd_fns, hnd_ext,
      fun a ha b hb he => hdisj_ext a (cert.fns_eq ▸ ha) (he ▸ hb)⟩
  obtain ⟨c, hc_mem, hfc⟩ := chunkTablesOps.mem_chunk_of_mem_allFns (cert.fns_eq ▸ hf)
  have hres := linkChunksTables_fnSpec h ext₀ extSigs Γ₀ cert.chunks k₀
    (List.IsInfixAt.append hc).1 hu hp.1 cert.callsCheck hnd
    (fun g hg => hwf g (cert.fns_eq ▸ hg)) (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
    hext hext_uniq hp.2.1 hexits htables c hc_mem f hfc
  rw [cert.bound_eq_chunk hc_mem (List.mem_map_of_mem hfc)]; exact hres

theorem fnSpec_linked [PostPairOkTables T]
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (Γ₀ : Env) (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_ext : ∀ nm ∈ mod.fns.map Fn.name, nm ∉ extSigs.map Prod.fst)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec cert.host p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (htables : T.TablesOk cert.host tables) {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined cert.host f.name ∧ T.FnSpec cert.host f.name
      (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (cert.bound f.name) nX := by
  obtain ⟨c, hc, hfc⟩ := chunkTablesOps.mem_chunk_of_mem_allFns (cert.fns_eq ▸ hf)
  exact linkChunksTables_fnSpec_linked L tables ext₀ extSigs Γ₀ cert.chunks cert.linkCheck
    cert.labelsUnique_pf cert.callsCheck hnd_ext (fun nm hm => hdisj_ext nm (cert.fns_eq ▸ hm))
    (fun g hg => hwf g (cert.fns_eq ▸ hg)) (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
    hext hext_uniq htables c hc f hfc

theorem fnSpec_host [PostPairOkTables T]
    (cert : LinkedCertSccTables T L lt hcl mod tables [] exits nX maxBound [])
    (hwf : ∀ f ∈ mod.fns, f.Wf) (htables : T.TablesOk cert.host tables)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined cert.host f.name ∧ T.FnSpec cert.host f.name
      (legalEnv lt (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
        (lt.legalSig f.as) (lt.legalSig f.rs)) (cert.bound f.name) nX :=
  cert.fnSpec_linked (fun _ _ _ _ _ _ _ => False) List.nodup_nil
    (fun _ _ hm => nomatch hm) hwf (fun _ h => nomatch h) (fun _ h => nomatch h) htables hf

theorem fnSpec_host_src_of_le [PostPairOkTables T]
    (cert : LinkedCertSccTables T L lt hcl mod tables [] exits nX maxBound [])
    (hwf : ∀ f ∈ mod.fns, f.Wf) (htables : T.TablesOk cert.host tables)
    {f : Fn} (hf : f ∈ mod.fns) (spec : Spec f.as f.rs)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', spec args m Q X → spec args m Q X')
    (hle : ∀ args m Q X, spec args m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) f.name f.as f.rs args m Q X) :
    T.Defined cert.host f.name ∧ T.FnSpec cert.host f.name spec (cert.bound f.name) nX :=
  fnSpec_host_src_of_le_aux (cert.fnSpec_host hwf htables hf) spec has hrs hnoex hle

theorem semChunksTables_of_head {c : ChunkTables T lt tables exits nX}
    {cs : List (ChunkTables T lt tables exits nX)} {extSigs : List SigEntry} {Γ₀ : Env} {f : Fn}
    (hnot : f.name ∉ (sccChunksFnsTables cs).map Fn.name) (xs : Tup Val f.as) (m : Mem 64)
    (Q : Post f.rs) (X : XPost) (h : c.sem extSigs Γ₀ f.name f.as f.rs xs m Q X) :
    semChunksTables extSigs Γ₀ (c :: cs) f.name f.as f.rs xs m Q X :=
  chunkTablesOps.sem_of_head hnot xs m Q X h

theorem recBudgetChunkTables_sem_of_budgetSemScc {extCallees : List (SigEntry × Nat)}
    {bfs : List BudgetFn} {hints : List T.toIsa.Hints} {maxB : Nat}
    {exportBounds : List (Sym × Nat)}
    (cbr : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints maxB exportBounds)
    {extSigs : List SigEntry} {Γ₀ : Env} {bfn : BudgetFn} (hbfn : bfn ∈ bfs) {sb : Nat}
    (hsb : sb ≤ budgetBound exportBounds maxB bfn.toFn.name)
    {xs : Tup Val bfn.toFn.as} {m : Mem 64} {Q : Post bfn.toFn.rs} {X : XPost}
    (hsem : BudgetEnv.semScc
      { fns := bfs, externs := externsOfSigs extSigs, exits := exits } Γ₀ sb
      bfn.toFn.name bfn.toFn.as bfn.toFn.rs xs m Q X) :
    (ChunkTables.recBudgetSCC extCallees bfs hints maxB exportBounds cbr).sem extSigs Γ₀
      bfn.toFn.name bfn.toFn.as bfn.toFn.rs xs m Q X :=
  Or.inl ⟨List.mem_map_of_mem hbfn,
    BudgetEnv.semScc_budget_mono { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
      Γ₀ hsb _ _ _ _ _ _ _ hsem⟩

theorem acycChunkTables_sem_of_semScc (cc : CompiledChunkTables T lt tables exits nX)
    {extSigs : List SigEntry} {Γ₀ : Env} {f : Fn} (hf : f ∈ cc.fs)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (hsem : Env.semScc { fns := cc.fs, externs := externsOfSigs extSigs, exits := exits }
      Γ₀ f.name f.as f.rs xs m Q X) :
    (ChunkTables.acyc cc).sem extSigs Γ₀ f.name f.as f.rs xs m Q X :=
  Or.inl ⟨List.mem_map_of_mem hf, hsem⟩

section ConcreteInit
set_option compiler.extract_closed false
set_option compiler.reuse false
variable {maxStack maxMem : Nat}

theorem run_fnSpec
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (I : TargetInit T maxStack maxMem) {nm : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hf : T.FnSpec cert.host nm spec (cert.bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post bs} {X : XPost}
    (hspec : spec args (bsMem.At 0x1000#64) Q X) {post : T.mach.State → Prop}
    (hpost : ∀ st,
      (T.mach.pc st = I.ra0 ∧ ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ Eq m' ⋆ T.Exit I.sp0 (cert.bound nm) ⋆
          Std.ExtHashMap.emp)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
        T.mach.pc st = T.mach.labelAddr cert.host sym' ∧ T.ArgsIn xs (T.mach.data st)) → post st)
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host) post
      (T.mach.mkState (I.initState (cert.bound nm) bsMem args) (T.mach.labelAddr cert.host nm)) :=
  I.run_fnSpec_of cert.host cert.bound maxBound cert.bound_le_max hf bsMem args hbs hargs hspec
    hpost hbound

theorem run_ret1
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (I : TargetInit T maxStack maxMem) {nm : Sym} {as : List Ty} {t : Ty} {spec : Spec as [t]}
    (hf : T.FnSpec cert.host nm spec (cert.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val t) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [t]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st))
      (T.mach.mkState (I.initState (cert.bound nm) bsMem args) (T.mach.labelAddr cert.host nm)) :=
  I.run_ret1_of cert.host cert.bound maxBound cert.bound_le_max hf bsMem args v hbs hargs hspec hQ
    hbound

theorem run_ret1_i64
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (I : TargetInit T maxStack maxMem) {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec cert.host nm spec (cert.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (cert.bound nm) bsMem args) (T.mach.labelAddr cert.host nm)) :=
  I.run_ret1_i64_of cert.host cert.bound maxBound cert.bound_le_max hf bsMem args v hbs hargs hspec
    hQ hbound

theorem eventually_ret1_i64_of_le [PostPairOkTables T]
    (cert : LinkedCertSccTables T L lt hcl mod tables [] exits nX maxBound [])
    (I : TargetInit T maxStack maxMem) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (htables : T.TablesOk cert.host tables)
    {f : Fn} (hf : f ∈ mod.fns) (hret : f.rs = [i64])
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (spec : Spec f.as [i64])
    (hnoex : ∀ args m Q X X', spec args m Q X → spec args m Q X')
    (hle : ∀ args m Q X, spec args m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) f.name f.as [i64] args m Q X)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : Val i64)
    (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs f.as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (cert.bound f.name) bsMem args)
        (T.mach.labelAddr cert.host f.name)) :=
  eventually_ret1_i64_of_le_aux cert.host cert.bound cert.bound_le_max I
    (cert.fnSpec_host hwf htables hf).2 hret has hrs spec hnoex hle bsMem args v hbs hargs hspec
    hQ hbound

end ConcreteInit

end LinkedCertSccTables

/-! ## 3. Mixed Acyclic + Cyclic Budget-SCC Meta Evaluator & `compile_linked_budget_scc!` -/

section MetaScc
set_option compiler.extract_closed false
set_option compiler.reuse false

meta section

open Lean Elab Command Meta

@[noinline] private def failSccTerm {α : Type _} (msg : String) : TermElabM α := do
  throw (Exception.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def foldSccName (base : Name) : List String → Name
  | [] => base
  | s :: ss => foldSccName (Name.str base s) ss

@[noinline] private def tNm (s : String) : Name :=
  foldSccName (`LeanQbe ++ `T) (s.splitOn ".")

@[noinline] private def tc (s : String) : Lean.Expr :=
  Lean.mkConst (tNm s)

@[noinline] private def tcL (s : String) (ls : List Level) : Lean.Expr :=
  Lean.mkConst (tNm s) ls

@[noinline] private def appList (fn : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => fn
  | a :: as => appList (mkApp fn a) as

@[noinline] private def tApp (s : String) (args : List Lean.Expr) : Lean.Expr :=
  appList (tc s) args

@[noinline] private def tAppL (s : String) (ls : List Level) (args : List Lean.Expr) : Lean.Expr :=
  appList (tcL s ls) args

@[noinline] private def listTy0 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List [.zero]) a

@[noinline] private def listTy1 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List [.one]) a

@[noinline] private def listNil0 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [.zero]) a

@[noinline] private def listNil1 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [.one]) a

@[noinline] private def listCons1 (a h t : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.cons [.one]) a h t

@[noinline] private def listApp1 (a x y : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.append [.one]) a x y

@[noinline] private def eqTy2 (ty l r : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Eq [2]) ty l r

@[noinline] private def excStrTy (a : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) a

@[noinline] private def natLeProp (lhs rhs : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``LE.le [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat) lhs rhs

@[noinline] private def addSccBoolEq (nm : Name) (lhs : Lean.Expr) : CoreM Unit :=
  addKernelEqThm nm (Lean.mkConst ``Bool) lhs (Lean.mkConst ``Bool.true) .zero

@[noinline] private def elabInstScc (t : Term) (ty : Lean.Expr) : TermElabM Lean.Expr := do
  instantiateMVars (← Term.elabTerm t (some ty))

@[noinline] private def mapSccRev {α β : Type _} (f : α → β) (acc : List β) :
    List α → List β
  | [] => acc.reverse
  | x :: xs => mapSccRev f (f x :: acc) xs

@[noinline] private def mapScc {α β : Type _} (f : α → β) (xs : List α) : List β :=
  mapSccRev f [] xs

/-- Per-leaf slice data inside `.recBudgetSCC`. -/
structure EvalSccLeaf where
  startIdx : Nat
  fnCount : Nat
  isModuleLast : Bool
  hintsLit : Lean.Expr
  codeLit : Lean.Expr
  deriving Inhabited

/-- Evaluated chunk data for `compile_linked_budget_scc!`. -/
inductive EvalSccChunk where
  | acyc (startIdx fnCount : Nat) (isModuleLast : Bool)
      (extLit hintsLit codeLit boundsLit : Lean.Expr)
  | recBudgetSCC (extLit recSigsLit : Lean.Expr) (subchunks : List EvalSccLeaf)
  deriving Inhabited

/-- Complete meta evaluation output for `compile_linked_budget_scc!`. -/
structure EvalSccModuleData where
  chunks : List EvalSccChunk
  finalExtLit : Lean.Expr
  tables : List CallTable := []
  deriving Inhabited

private structure SccItem (I : Isa) where
  name : Sym
  srcSig : SigEntry
  legalSig : SigEntry
  hint : I.Hints
  code : List I.Directive
  ext : Rega.Ext
  callees : List SigEntry
  exitsOk : Bool
  budgetBounds : Nat × Nat
  fnTables : List CallTable := []

private def SccItem.callsOk {I : Isa} (it : SccItem I) (allowed : List SigEntry) : Bool :=
  it.exitsOk && it.callees.all (fun s => allowed.any (SigEntry.beq s))

private def lastCalleeIdx {I : Isa} (cals : List SigEntry) :
    Nat → List (SccItem I) → Nat → Nat
  | _, [], best => best
  | idx, it :: ys, best =>
    lastCalleeIdx cals (idx + 1) ys
      (if cals.any (SigEntry.beq it.srcSig) then idx + 1 else best)

private def expandClosedPrefix {I : Isa} (availSigs : List SigEntry)
    (rest : List (SccItem I)) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    let pref := rest.take k
    let allowed := availSigs ++ mapScc (·.srcSig) pref
    let missing := pref.foldr (fun it acc =>
      (it.callees.filter fun c => !allowed.any (SigEntry.beq c)) ++ acc) []
    if missing.isEmpty then k
    else
      let need := lastCalleeIdx missing 0 rest k
      if need <= k then k else expandClosedPrefix availSigs rest fuel need

private def closedPrefixLen {I : Isa} (availSigs : List SigEntry)
    (rest : List (SccItem I)) : Nat :=
  expandClosedPrefix availSigs rest (rest.length + 1) 1

@[nospecialize] private def evalRecItems (I : Isa) (raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (useTables : Bool := false) : List (SccItem I) → Except String Unit
  | [] => .ok ()
  | it :: rest => do
    let (maxFrame, minEntry) := it.budgetBounds
    let bfn : BudgetFn :=
      { toFn := ⟨it.name, [], [], fun _ _ _ => .hlt⟩, maxFrame, minEntry }
    let ok := if useTables then
      checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX it.hint it.ext
        it.fnTables bfn
    else checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX it.hint it.ext bfn
    if ok then evalRecItems I raBytes recSigs extCallees exits nX useTables rest
    else
      let fb := Rega.effFrame I it.hint it.ext (if useTables then it.fnTables else []) + raBytes
      if !Nat.ble fb maxFrame then
        .error (it.name ++ ": compiled effFrame+raBytes (" ++ toString fb ++ ") > maxFrame (" ++
          toString maxFrame ++ ")")
      else .error (it.name ++ ": callee/exit budget exceeds minEntry (" ++ toString minEntry ++
        ") or unknown")

@[nospecialize] private def splitRecSubchunksGo {I : Isa} (k maxDirs : Nat) (isEndAfter : Bool)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Nat → Nat → List (SccItem I) → List EvalSccLeaf → List EvalSccLeaf
  | 0, _, _, out | _, _, [], out => out.reverse
  | fuel + 1, idx, first :: rest, out =>
    let (grp, rest') := takeDirBounded k maxDirs (·.code.length) first rest
    let leaf : EvalSccLeaf := {
      startIdx := idx, fnCount := grp.length, isModuleLast := isEndAfter && rest'.isEmpty
      hintsLit := Lean.toExpr (mapScc (·.hint) grp)
      codeLit := Lean.toExpr (grp.foldr (fun x cs => x.code ++ cs) []) }
    splitRecSubchunksGo k maxDirs isEndAfter fuel (idx + grp.length) rest' (leaf :: out)

@[nospecialize] private def splitRecSubchunks {I : Isa} (k maxDirs startIdx : Nat)
    (isEndAfter : Bool) [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (xs : List (SccItem I)) : List EvalSccLeaf :=
  splitRecSubchunksGo k maxDirs isEndAfter (xs.length + 1) startIdx xs []

@[nospecialize] private def evalSccEmpty (I : Isa) (ext0 : List (SigEntry × Nat))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] : EvalSccModuleData :=
  let extLit := Lean.toExpr ext0
  { chunks := [.acyc 0 0 true extLit (Lean.toExpr ([] : List I.Hints))
      (Lean.toExpr ([] : List I.Directive)) (Lean.toExpr ([] : List (Sym × Nat)))]
    finalExtLit := extLit }

@[nospecialize] private def emitAcycSccChunk {I : Isa}
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (isLast : Bool) (startIdx : Nat) (chunkExt0 : List (SigEntry × Nat))
    (revGrp : List (SccItem I × Nat)) : EvalSccChunk :=
  let grp := revGrp.reverse
  .acyc startIdx grp.length isLast (Lean.toExpr chunkExt0) (Lean.toExpr (mapScc (·.1.hint) grp))
    (Lean.toExpr (grp.foldr (fun x cs => x.1.code ++ cs) []))
    (Lean.toExpr (mapScc (fun x => (x.1.name, x.2)) grp))

@[nospecialize] private def evalSccWalk (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (k maxBound maxDirs : Nat) (exportBounds : List (Sym × Nat)) (useTables : Bool)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (fuel idx : Nat) (availSigs : List SigEntry)
    (chunkExt0 acc : List (SigEntry × Nat)) (acycStart acycDirs : Nat)
    (acycAcc : List (SccItem I × Nat)) (rest : List (SccItem I))
    (out : List EvalSccChunk) : Except String EvalSccModuleData :=
  let flush (isLast : Bool) :=
    if acycAcc.isEmpty then out else emitAcycSccChunk isLast acycStart chunkExt0 acycAcc :: out
  match fuel, rest with
  | 0, _ | _, [] => .ok { chunks := (flush true).reverse, finalExtLit := Lean.toExpr acc }
  | fuel' + 1, it :: tl =>
    if it.callsOk availSigs then
      let nextDirs := acycDirs + it.code.length
      if !acycAcc.isEmpty && (acycAcc.length >= k || (maxDirs > 0 && nextDirs > maxDirs)) then
        evalSccWalk I raBytes exits nX k maxBound maxDirs exportBounds useTables
          fuel' idx availSigs acc acc idx 0 [] rest (flush false)
      else do
        let b ← if useTables then
          evalOneFnBoundCheckTables I raBytes exits nX maxBound acc it.name it.hint it.ext
            it.fnTables
        else evalOneFnBoundCheck I raBytes exits nX maxBound acc it.name it.hint it.ext
        let acycAcc' := (it, b) :: acycAcc; let acc' := (it.legalSig, b) :: acc
        let avail' := it.srcSig :: availSigs
        if tl.isEmpty then
          .ok {
            chunks := (emitAcycSccChunk true acycStart chunkExt0 acycAcc' :: out).reverse
            finalExtLit := Lean.toExpr acc' }
        else
          evalSccWalk I raBytes exits nX k maxBound maxDirs exportBounds useTables
            fuel' (idx + 1) avail' chunkExt0 acc' acycStart nextDirs acycAcc' tl out
    else
      let out1 := flush false; let len := closedPrefixLen availSigs rest
      let sccItems := rest.take len; let tl' := rest.drop len
      let sccSrcSigs := mapScc (·.srcSig) sccItems
      if let some bad := sccItems.find? fun x => !x.callsOk (availSigs ++ sccSrcSigs) then
        .error (bad.name ++ ": unknown callee or undeclared exit")
      else if let some hit := sccItems.find? fun x => acc.any (·.1.1 == x.name) then
        .error (hit.name ++ ": function name collides with external callee")
      else do
        let recSigs := mapScc (·.legalSig) sccItems
        let _ ← evalRecItems I raBytes recSigs acc exits nX useTables sccItems
        let leaves := splitRecSubchunks k maxDirs idx tl'.isEmpty sccItems
        if !Nat.ble maxBound (2 ^ 64) || !Nat.ble (maxBound + raBytes) (2 ^ 64) ||
            !exportBounds.all (fun p => Nat.ble p.2 maxBound) then
          .error ("recBudgetSCC(" ++ it.name ++ "): exportBounds/maxBound overflow")
        else
          let sccCh : EvalSccChunk :=
            .recBudgetSCC (Lean.toExpr acc) (Lean.toExpr recSigs) leaves
          let sccSigs := mapScc (fun s => (s, budgetBound exportBounds maxBound s.1)) recSigs
          let acc2 := sccSigs.reverse ++ acc
          evalSccWalk I raBytes exits nX k maxBound maxDirs exportBounds useTables
            fuel' (idx + len) (sccSrcSigs ++ availSigs) acc2 acc2 (idx + len) 0 [] tl'
            (sccCh :: out1)

@[nospecialize] private def evalSccItemsFromList (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (extSigs0 : List SigEntry) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (exportBounds : List (Sym × Nat))
    (allItems : List (SccItem I)) (useTables : Bool := false)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalSccModuleData :=
  evalSccWalk I raBytes exits nX (Nat.max chunkSize 1) maxBound maxDirs exportBounds useTables
    (allItems.length * 2 + 4) 0 extSigs0 ext0 ext0 0 0 [] allItems []

@[nospecialize] def evalLinkedBudgetSccChunks (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (extSigs0 : List SigEntry) (exits : List Sym)
    (nX : Nat) (bfs : List BudgetFn) (chunkSize maxBound maxDirs : Nat)
    (exportBounds : List (Sym × Nat) := [])
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalSccModuleData := do
  if bfs.isEmpty then pure (evalSccEmpty I ext0)
  else
    let allItems ← spawnLowerItems I lt hintsOf bfs (fun b => b.toFn) fun nm h c mf ext b =>
      let cals := b.toFn.callees
      SccItem.mk nm b.toFn.sig mf.sig h c ext cals (b.toFn.checkCallsOk cals exits)
        (b.maxFrame, b.minEntry) []
    evalSccItemsFromList I raBytes ext0 extSigs0 exits nX chunkSize maxBound maxDirs
      exportBounds allItems

/-- Flat `TFlatFn` meta evaluator parameterized by a `MainCertSccElab.evalLowerFlatSccItems`
lowerer so `MainCertScc` carries zero `MainFlat` import. -/
@[nospecialize] def evalLinkedBudgetSccChunksFlatFrom (I : Isa)
    (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (extSigs0 : List SigEntry)
    (exits : List Sym) (nX chunkSize maxBound maxDirs : Nat) (exportBounds : List (Sym × Nat))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (lowerItems : List (TFlatFn × Nat × Nat) →
      Except String (List (Sym × SigEntry × SigEntry × I.Hints × List I.Directive ×
        Rega.Ext × List SigEntry × Bool × Nat × Nat)))
    (items : List (TFlatFn × Nat × Nat)) :
    Except String EvalSccModuleData := do
  if items.isEmpty then pure (evalSccEmpty I ext0)
  else
    let raw ← lowerItems items
    let allItems := mapScc (fun (nm, srcSig, legSig, h, c, ext, cals, exOk, bnds) =>
      SccItem.mk nm srcSig legSig h c ext cals exOk bnds []) raw
    evalSccItemsFromList I raBytes ext0 extSigs0 exits nX chunkSize maxBound maxDirs
      exportBounds allItems

structure CertSccOptions where
  maxBT? : Option Term := none
  exportBoundsT? : Option Term := none
  extT? : Option Term := none
  extSigsT? : Option Term := none
  exitsT? : Option Term := none
  nXT? : Option Term := none
  maxDirsT? : Option Term := none
  compileT? : Option Term := none
  compileExtT? : Option Term := none
  flatT? : Option Term := none
  hintsT? : Option Term := none
  deriving Inhabited

structure CertSccInputs where
  base : CertBaseEnv
  modE : Lean.Expr
  bfsBaseE : Lean.Expr
  extSigsE : Lean.Expr
  exportBoundsE : Lean.Expr
  chunks : List EvalSccChunk
  finalExtLit : Lean.Expr
  flatBfsCtx? : Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := none
  tables : List CallTable := []
  userTablesE? : Option Lean.Expr := none

private def stepCertSccOpt (opts : CertSccOptions) (k : Name) (v : Term) :
    Option CertSccOptions :=
  match k with
  | `maxBound => some { opts with maxBT? := some v }
  | `exportBounds => some { opts with exportBoundsT? := some v }
  | `ext => some { opts with extT? := some v }
  | `extSigs => some { opts with extSigsT? := some v }
  | `exits => some { opts with exitsT? := some v }
  | `nX => some { opts with nXT? := some v }
  | `maxDirs => some { opts with maxDirsT? := some v }
  | `compile => some { opts with compileT? := some v }
  | `compileExt => some { opts with compileExtT? := some v }
  | `flat => some { opts with flatT? := some v }
  | `hints => some { opts with hintsT? := some v }
  | _ => none

def parseCertSccOptions (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) :
    CommandElabM CertSccOptions :=
  parseKvOptions "compile_linked_budget_scc!"
    "maxBound, exportBounds, ext, extSigs, exits, nX, maxDirs, compile, compileExt, flat, hints" {}
    (fun opts k v => pure (stepCertSccOpt opts k v)) optKeys optVals

private def elabSccModBase (targT layoutT ltT clT modT : Term) (opts : CertSccOptions) :
    TermElabM (CertBaseEnv × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Bool) := do
  let b ← elabCertBase targT layoutT ltT clT {
    maxBT? := opts.maxBT?, extT? := opts.extT?, exitsT? := opts.exitsT?, nXT? := opts.nXT?,
    maxDirsT? := opts.maxDirsT?, compileT? := opts.compileT?, compileExtT? := opts.compileExtT? }
  let hintsE ← match opts.hintsT? with
    | some ht =>
      elabInstScc ht (Lean.mkForall `_ .default (tc "Fn") (tApp "Isa.Hints" [b.isaE]))
    | none => elabSpillHintsFn b.isaE
  let tys := mkCertTypes
  let bModE ← Term.elabTerm modT (some (tc "BudgetModule"))
  let modE ← instantiateMVars (tApp "BudgetModule.toModule" [bModE])
  let bfsBaseE ← instantiateMVars (tApp "BudgetModule.fns" [bModE])
  let extSigsE ← instantiateMVars (← elabOptTerm opts.extSigsT? tys.listSigTy
    (mkApp4 (Lean.mkConst ``List.map [.zero, .zero]) (tc "Extern") tys.sigTy
      (tc "Extern.sig") (tApp "Module.externs" [modE])))
  let exportBoundsE ← instantiateMVars (← elabOptTerm opts.exportBoundsT? tys.listBoundsTy
    (listNil0 tys.symNatTy))
  let flat ← evalBoolOpt opts.flatT? false
  Term.synthesizeSyntheticMVarsNoPostponing
  return (b, hintsE, modE, bfsBaseE, extSigsE, exportBoundsE, flat)

private def mkFlatItemRunnerTy (outTy : Lean.Expr) : Lean.Expr :=
  let tys := mkCertTypes
  let natPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.natTy tys.natTy
  let listFlatItemTy :=
    listTy0 (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) (tc "TFlatFn") natPairTy)
  Lean.mkForall `_ .default listFlatItemTy outTy

@[nospecialize] def evalLinkedBudgetSccTablesChunks (I : Isa) (lt : LegalTarget)
    (hintsOf : Fn → I.Hints) (raBytes : Nat) (ext0 : List (SigEntry × Nat))
    (extSigs0 : List SigEntry) (exits : List Sym) (nX : Nat)
    (tablesOpt : Option (List CallTable)) (bfs : List BudgetFn)
    (chunkSize maxBound maxDirs : Nat) (exportBounds : List (Sym × Nat) := [])
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalSccModuleData := do
  if bfs.isEmpty then pure { evalSccEmpty I ext0 with tables := tablesOpt.getD [] }
  else
    let allItems ← spawnLowerItemsTables I lt hintsOf bfs (fun b => b.toFn)
        fun nm h c mf ext ftbls b =>
      let cals := b.toFn.callees
      SccItem.mk nm b.toFn.sig mf.sig h c ext cals
        (b.toFn.checkCallsOk cals exits) (b.maxFrame, b.minEntry) ftbls
    let tables ← resolveModuleTables tablesOpt (mapScc (fun it => (it.name, it.fnTables)) allItems)
    let md ← evalSccItemsFromList I raBytes ext0 extSigs0 exits nX chunkSize maxBound maxDirs
      exportBounds allItems true
    return { md with tables }

@[nospecialize] def evalLinkedBudgetSccTablesChunksFlatFrom (I : Isa)
    (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (extSigs0 : List SigEntry)
    (exits : List Sym) (nX chunkSize maxBound maxDirs : Nat) (exportBounds : List (Sym × Nat))
    (tablesOpt : Option (List CallTable))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (lowerItems : List (TFlatFn × Nat × Nat) →
      Except String (List (Sym × SigEntry × SigEntry × I.Hints × List I.Directive ×
        Rega.Ext × List CallTable × List SigEntry × Bool × Nat × Nat)))
    (items : List (TFlatFn × Nat × Nat)) :
    Except String EvalSccModuleData := do
  if items.isEmpty then pure { evalSccEmpty I ext0 with tables := tablesOpt.getD [] }
  else
    let rawItems ← lowerItems items
    let allItems := mapScc (fun (nm, srcSig, legSig, h, c, ext, ftbls, cals, exOk, bnds) =>
      SccItem.mk nm srcSig legSig h c ext cals exOk bnds ftbls) rawItems
    let tables ← resolveModuleTables tablesOpt (mapScc (fun it => (it.name, it.fnTables)) allItems)
    let md ← evalSccItemsFromList I raBytes ext0 extSigs0 exits nX chunkSize maxBound maxDirs
      exportBounds allItems true
    return { md with tables }

def elabAndEvalSccChunks (targT layoutT ltT clT modT : Term) (chunkSize : Nat)
    (opts : CertSccOptions) (tablesOptT? : Option (Option Term) := none)
    (cmd : String := "compile_linked_budget_scc!") :
    TermElabM CertSccInputs := do
  let (b, hintsE, modE, bfsBaseE, extSigsE, exportBoundsE, flat) ←
    elabSccModBase targT layoutT ltT clT modT opts
  let listTblTy := listTy0 (tc "CallTable")
  let (tablesOptE?, userTablesE?) ← match tablesOptT? with
    | none => pure (none, none)
    | some none =>
      pure (some (mkApp (Lean.mkConst ``Option.none [.zero]) listTblTy), none)
    | some (some t) =>
      let ue ← elabInstScc t listTblTy
      pure (some (mkApp2 (Lean.mkConst ``Option.some [.zero]) listTblTy ue), some ue)
  Term.synthesizeSyntheticMVarsNoPostponing
  let outTy := excStrTy (tc "EvalSccModuleData")
  let (evalRes, flatBfsCtx?) ←
    if flat then
      match (← decodeFlatBudgetSliceExpr bfsBaseE) with
      | some (flatItems, flatBfsListE, bfsEqProof, flatFnsListE, fnsEqProof) =>
        let lowerNm := tNm (if tablesOptE?.isSome then "evalLowerFlatSccItemsTables"
          else "evalLowerFlatSccItems")
        unless (← getEnv).contains lowerNm do
          failSccTerm (cmd ++ ": (flat := true) requires `import LeanQbe.T.MainCertSccElab`")
        let lowerE ← instantiateMVars (appList (Lean.mkConst lowerNm)
          [b.isaE, b.ltE, hintsE, b.exitsE])
        let baseArgs := [b.isaE, b.raE, b.ext0E, extSigsE, b.exitsE, b.nXE, mkNatLit chunkSize,
          b.maxBE, b.maxDirsE, exportBoundsE]
        let tailArgs := [b.toExprHintsInst, b.toExprDirInst, lowerE]
        let callE ← instantiateMVars <| Option.casesOn tablesOptE?
          (tApp "evalLinkedBudgetSccChunksFlatFrom" (baseArgs ++ tailArgs))
          (fun tE => tApp "evalLinkedBudgetSccTablesChunksFlatFrom" (baseArgs ++ tE :: tailArgs))
        let runner ← unsafe evalExpr
          (List (TFlatFn × Nat × Nat) → Except String EvalSccModuleData)
          (mkFlatItemRunnerTy outTy) callE
        pure (runner flatItems, some (flatBfsListE, bfsEqProof, flatFnsListE, fnsEqProof))
      | none =>
        failSccTerm (cmd ++
          ": (flat := true) requires a materialized TFlatFn/denoteFunc BudgetModule slice")
    else
      let preArgs := [b.isaE, b.ltE, hintsE, b.raE, b.ext0E, extSigsE, b.exitsE, b.nXE]
      let postArgs := [bfsBaseE, mkNatLit chunkSize, b.maxBE, b.maxDirsE, exportBoundsE,
        b.toExprHintsInst, b.toExprDirInst]
      let callE ← instantiateMVars <| Option.casesOn tablesOptE?
        (tApp "evalLinkedBudgetSccChunks" (preArgs ++ postArgs))
        (fun tE => tApp "evalLinkedBudgetSccTablesChunks" (preArgs ++ tE :: postArgs))
      pure (← unsafe evalExpr (Except String EvalSccModuleData) outTy callE, none)
  match evalRes with
  | .error e => failSccTerm (cmd ++ ": " ++ e)
  | .ok md => return {
      base := b, modE, bfsBaseE, extSigsE, exportBoundsE,
      chunks := md.chunks, finalExtLit := md.finalExtLit, flatBfsCtx?,
      tables := md.tables, userTablesE? }

private structure EmittedLeafNames where
  leaf : EvalSccLeaf
  fnsNm : Name
  hintsNm : Name
  codeNm : Name
  cmAuxNm : Name
  subNm : Name
  flatNm? : Option Name := none
  cmFlatNm? : Option Name := none
  deriving Inhabited

private inductive EmittedChunkMeta where
  | acyc (ac : AcycChunkNames)
  | recBudget (extNm recSigsNm scsNm chkNm chunkNm : Name) (leaves : Array EmittedLeafNames)
  deriving Inhabited

private def addPrivFlatDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  withCurrHeartbeats do
    let env ← getEnv
    if env.isExporting then
      let pnm := Lean.mkPrivateName env declNm
      let decl := Declaration.defnDecl {
        name := pnm, levelParams := [], type := ty, value := val,
        hints := .abbrev, safety := .safe }
      addDecl decl
      modifyEnv (Lean.addNoncomputable · pnm)
      return pnm
    else
      addCertDef declNm ty val false
      return declNm

private def privNameIfExporting (declNm : Name) : CoreM Name := do
  let env ← getEnv
  return if env.isExporting then Lean.mkPrivateName env declNm else declNm

private def privatizeSccAcyc (ac : AcycChunkNames) : CoreM AcycChunkNames := do
  let env ← getEnv
  return if env.isExporting then { ac with cmFlatNm? := ac.cmFlatNm?.map (Lean.mkPrivateName env) }
    else ac

private def emitLeavesLoop (auxNs : Name) (b : CertBaseEnv)
    (bfnTy listBfnTy bfsBaseE : Lean.Expr)
    (flatBfsCtx? : Option (Lean.Expr × Lean.Expr × Name)) (pfx : String) :
    Nat → List EvalSccLeaf → Array EmittedLeafNames → CommandElabM (Array EmittedLeafNames)
  | _, [], out => pure out
  | sj, lf :: rest, out => do
    let nm (s : String) := auxNs ++ Name.mkSimple (pfx ++ "_s" ++ toString sj ++ "_" ++ s)
    let fnsNm := nm "fns"; let hintsNm := nm "hints"; let codeNm := nm "code"
    let sliceE := mkSliceExpr bfnTy bfsBaseE lf.startIdx lf.fnCount lf.isModuleLast
    let (flatNm?, cmFlatNm?) ← liftCoreM do
      addCertDef fnsNm listBfnTy sliceE b.compileCert
      addCertDef hintsNm b.listHintsTy lf.hintsLit b.compileCert
      addCertDef codeNm b.listDirTy lf.codeLit b.compileCert
      match flatBfsCtx? with
      | some (flatBfnTy, flatBfsConstE, _) =>
        let flatSliceE :=
          mkSliceExpr flatBfnTy flatBfsConstE lf.startIdx lf.fnCount lf.isModuleLast .zero
        let flatNm ← addPrivFlatDef (nm "flat") (listTy0 flatBfnTy) flatSliceE
        let cmFlatNm ← privNameIfExporting (nm "cm_flat")
        return (some flatNm, some cmFlatNm)
      | none => return (none, none)
    let item : EmittedLeafNames := {
      leaf := lf, fnsNm, hintsNm, codeNm, cmAuxNm := nm "cm", subNm := nm "sub",
      flatNm?, cmFlatNm? }
    emitLeavesLoop auxNs b bfnTy listBfnTy bfsBaseE flatBfsCtx? pfx (sj + 1) rest (out.push item)

private def emitSccChunksPass1Loop (auxNs : Name) (b : CertBaseEnv) (tys : CertTypes)
    (bfnTy listBfnTy fnsBaseE bfsBaseE : Lean.Expr)
    (flatBfsCtx? : Option (Lean.Expr × Lean.Expr × Name)) (flatFnsBaseE? : Option Lean.Expr) :
    Nat → List EvalSccChunk → Array EmittedChunkMeta → CommandElabM (Array EmittedChunkMeta)
  | _, [], out => pure out
  | ci, ch :: rest, out => do
    let pfx := "c" ++ toString ci
    let item ← match ch with
      | .acyc startIdx fnCount isLast extLit hintsLit codeLit boundsLit =>
        let ac0 ← emitAcycChunkDefs auxNs pfx b.compileCert fnsBaseE b.listHintsTy b.listDirTy
          ⟨startIdx, fnCount, isLast, extLit, hintsLit, codeLit, boundsLit⟩ flatFnsBaseE?
        .acyc <$> liftCoreM (privatizeSccAcyc ac0)
      | .recBudgetSCC extLit recSigsLit leaves =>
        let nm (s : String) := auxNs ++ Name.mkSimple (pfx ++ "_" ++ s)
        let extNm := nm "ext"; let recSigsNm := nm "recsigs"
        liftCoreM do
          addCertDef extNm tys.listExtTy extLit b.compileCert
          addCertDef recSigsNm tys.listSigTy recSigsLit b.compileCert
        let leafArr ← emitLeavesLoop auxNs b bfnTy listBfnTy bfsBaseE flatBfsCtx? pfx 0 leaves #[]
        pure (.recBudget extNm recSigsNm (nm "scs") (nm "chk") (nm "chunk") leafArr)
    emitSccChunksPass1Loop auxNs b tys bfnTy listBfnTy fnsBaseE bfsBaseE flatBfsCtx? flatFnsBaseE?
      (ci + 1) rest (out.push item)

private def emitSccPass1 (auxNs : Name) (inp : CertSccInputs) :
    CommandElabM (Option (Lean.Expr × Lean.Expr × Name) ×
      Option (Lean.Expr × Lean.Expr × Name) × Array EmittedChunkMeta) := do
  let b := inp.base; let tys := mkCertTypes; let bfnTy := tc "BudgetFn"
  let listBfnTy := listTy1 bfnTy
  let fnsBaseE := tApp "Module.fns" [inp.modE]
  let (flatBfsCtx?, flatFnsCtx?) ← match inp.flatBfsCtx? with
    | some (flatBfsListE, bfsEqProof, flatFnsListE, fnsEqProof) =>
      let flatTy := tc "TFlatFn"
      let flatBfnTy := tc "FlatBudgetFn"
      let flatFnsNm := auxNs ++ `flatFns; let fnsFlatEqNm := auxNs ++ `fns_flat_eq
      let flatFnsConstE := Lean.mkConst flatFnsNm
      let fnsRhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
        flatTy tys.fnTy (tc "TFlatFn.toFn") flatFnsConstE
      let (flatBfsConstE, bfsFlatEqNm) ← liftCoreM do
        let flatBfsNm ← addPrivFlatDef (auxNs ++ `flatBfs) (listTy0 flatBfnTy) flatBfsListE
        let bfsFlatEqNm ← privNameIfExporting (auxNs ++ `bfs_flat_eq)
        let flatBfsConstE := Lean.mkConst flatBfsNm
        let bfsRhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
          flatBfnTy bfnTy (tc "FlatBudgetFn.toBudgetFn") flatBfsConstE
        addCertThm bfsFlatEqNm (eqTy2 listBfnTy inp.bfsBaseE bfsRhsE) bfsEqProof
        addCertDef flatFnsNm (listTy0 flatTy) flatFnsListE false
        addCertThm fnsFlatEqNm (eqTy2 tys.listFnTy fnsBaseE fnsRhsE) fnsEqProof
        return (flatBfsConstE, bfsFlatEqNm)
      pure (some (flatBfnTy, flatBfsConstE, bfsFlatEqNm),
        some (fnsBaseE, flatFnsConstE, fnsFlatEqNm))
    | none => pure (none, none)
  let emitted ← emitSccChunksPass1Loop auxNs b tys bfnTy listBfnTy fnsBaseE inp.bfsBaseE
    flatBfsCtx? (flatFnsCtx?.map (·.2.1)) 0 inp.chunks #[]
  return (flatBfsCtx?, flatFnsCtx?, emitted)

private def appTbl (tablesE? : Option Lean.Expr) (n0 nT : String)
    (pre post : List Lean.Expr) : Lean.Expr :=
  Option.casesOn tablesE?
    (tApp n0 (pre ++ post))
    (fun tE => tApp nT (pre ++ tE :: post))

private def emitRecLeafThmsLoop (b : CertBaseEnv) (tablesE? : Option Lean.Expr)
    (bfnTy budgetExcTy bfsBaseE : Lean.Expr)
    (flatBfsCtx? : Option (Lean.Expr × Lean.Expr × Name))
    (hdr : List Lean.Expr) (leaves : Array EmittedLeafNames) :
    Nat → Nat → CoreM Unit
  | 0, _ => pure ()
  | rem + 1, j => do
    let lfn := leaves[j]!
    let cmLhs := appTbl tablesE? "compileModuleBudgetRecAuxSupp"
      "compileModuleBudgetRecTablesAuxSupp" hdr [Lean.mkConst lfn.fnsNm, Lean.mkConst lfn.hintsNm]
    let cmRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero])
      (Lean.mkConst ``String) b.listDirTy (Lean.mkConst lfn.codeNm)
    match flatBfsCtx?, lfn.flatNm?, lfn.cmFlatNm? with
    | some (flatBfnTy, flatBfsConstE, bfsFlatEqNm), some flatNm, some cmFlatNm =>
      let cmFlatLhs := appTbl tablesE? "compileModuleBudgetRecAuxFlat"
        "compileModuleBudgetRecTablesAuxFlat" hdr [Lean.mkConst flatNm, Lean.mkConst lfn.hintsNm]
      addKernelEqThm cmFlatNm budgetExcTy cmFlatLhs cmRhs .zero
      let sliceEqPf := if lfn.leaf.isModuleLast then
        tAppL "map_drop_eq" [.zero, .one]
          [flatBfnTy, bfnTy, tc "FlatBudgetFn.toBudgetFn", bfsBaseE, flatBfsConstE,
            Lean.mkConst bfsFlatEqNm, mkNatLit lfn.leaf.startIdx]
      else tAppL "map_slice_eq" [.zero, .one]
          [flatBfnTy, bfnTy, tc "FlatBudgetFn.toBudgetFn", bfsBaseE, flatBfsConstE,
            Lean.mkConst bfsFlatEqNm, mkNatLit lfn.leaf.startIdx, mkNatLit lfn.leaf.fnCount]
      let cmVal := appTbl tablesE? "compileModuleBudgetRecAuxSupp_of_flat_eq"
        "compileModuleBudgetRecTablesAuxSupp_of_flat_eq" hdr
        [Lean.mkConst lfn.fnsNm, Lean.mkConst flatNm, Lean.mkConst lfn.hintsNm,
          Lean.mkConst lfn.codeNm, sliceEqPf, Lean.mkConst cmFlatNm]
      addCertThm lfn.cmAuxNm
        (mkApp3 (Lean.mkConst ``Eq [.succ .zero]) budgetExcTy cmLhs cmRhs) cmVal
    | _, _, _ => addKernelEqThm lfn.cmAuxNm budgetExcTy cmLhs cmRhs .zero
    emitRecLeafThmsLoop b tablesE? bfnTy budgetExcTy bfsBaseE flatBfsCtx? hdr leaves rem (j + 1)

private def emitSccThmsPassLoop (b : CertBaseEnv) (tablesE? : Option Lean.Expr)
    (bfnTy budgetExcTy bfsBaseE : Lean.Expr)
    (flatBfsCtx? flatFnsCtx? : Option (Lean.Expr × Lean.Expr × Name))
    (emitted : Array EmittedChunkMeta) : Nat → Nat → CoreM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    match emitted[i]! with
    | .acyc ac =>
      Option.casesOn tablesE?
        (emitAcycChunkThms b ac flatFnsCtx?)
        (fun tE => emitAcycChunkTablesThms b tE ac flatFnsCtx?)
    | .recBudget extNm recSigsNm _ _ _ leaves =>
      let hdr := [b.isaE, b.ltE, b.raE, Lean.mkConst recSigsNm, Lean.mkConst extNm,
        b.exitsE, b.nXE]
      emitRecLeafThmsLoop b tablesE? bfnTy budgetExcTy bfsBaseE flatBfsCtx? hdr leaves leaves.size 0
    emitSccThmsPassLoop b tablesE? bfnTy budgetExcTy bfsBaseE flatBfsCtx? flatFnsCtx?
      emitted rem (i + 1)

private def emitRecSubchunksLoop (b : CertBaseEnv) (tablesE? : Option Lean.Expr)
    (subTy : Lean.Expr) (extNm recSigsNm : Name) (leaves : Array EmittedLeafNames) :
    Nat → Nat → List Lean.Expr → CoreM (List Lean.Expr)
  | 0, _, acc => pure acc.reverse
  | rem + 1, j, acc => do
    let lfn := leaves[j]!
    let auxEq := appTbl tablesE? "compileModuleBudgetRecAux_of_supp"
      "compileModuleBudgetRecTablesAux_of_supp"
      [b.isaE, b.ltE, b.raE, Lean.mkConst recSigsNm, Lean.mkConst extNm, b.exitsE, b.nXE]
      [Lean.mkConst lfn.fnsNm, Lean.mkConst lfn.hintsNm, Lean.mkConst lfn.codeNm,
        Lean.mkConst lfn.cmAuxNm]
    let subVal := appTbl tablesE? "RecBudgetSubChunk.mk" "RecBudgetSubChunkTables.mk"
      [b.targE, b.ltE]
      [Lean.mkConst recSigsNm, Lean.mkConst extNm, b.exitsE, b.nXE,
        Lean.mkConst lfn.fnsNm, Lean.mkConst lfn.hintsNm, Lean.mkConst lfn.codeNm, auxEq]
    addCertDef lfn.subNm subTy subVal b.compileCert
    emitRecSubchunksLoop b tablesE? subTy extNm recSigsNm leaves rem (j + 1)
      (Lean.mkConst lfn.subNm :: acc)

private def emitSccEntriesLoop (b : CertBaseEnv) (tablesE? : Option Lean.Expr)
    (exportBoundsE chunkTy : Lean.Expr) (emitted : Array EmittedChunkMeta) :
    Nat → Nat → Array Lean.Expr → CoreM (Array Lean.Expr)
  | 0, _, out => pure out
  | rem + 1, i, out => do
    let entry ← match emitted[i]! with
      | .acyc ac =>
        match tablesE? with
        | none => do
          let cc ← emitAcycCompiledChunk b ac
          pure (tApp "Chunk.acyc" [b.targE, b.ltE, b.exitsE, b.nXE, cc])
        | some tE => do
          let cc ← emitAcycCompiledChunkTables b tE ac
          pure (tApp "ChunkTables.acyc" [b.targE, b.ltE, tE, b.exitsE, b.nXE, cc])
      | .recBudget extNm recSigsNm scsNm chkNm chunkNm leaves =>
        let subTy := appTbl tablesE? "RecBudgetSubChunk" "RecBudgetSubChunkTables"
          [b.targE, b.ltE] [Lean.mkConst recSigsNm, Lean.mkConst extNm, b.exitsE, b.nXE]
        let subConsts ←
          emitRecSubchunksLoop b tablesE? subTy extNm recSigsNm leaves leaves.size 0 []
        addCertDef scsNm (listTy1 subTy) (mkExprList 1 subTy subConsts) b.compileCert
        match tablesE? with
        | none =>
          addSccBoolEq chkNm (tApp "checkRecBudgetSubchunks"
            [b.targE, b.layoutE, b.ltE, Lean.mkConst recSigsNm, Lean.mkConst extNm, b.exitsE, b.nXE,
              b.maxBE, exportBoundsE, Lean.mkConst scsNm])
          addCertDef chunkNm chunkTy (tApp "Chunk.ofBudgetRecSubchunks"
            [b.targE, b.ltE, b.exitsE, b.nXE, b.layoutE, b.clE, Lean.mkConst recSigsNm,
              Lean.mkConst extNm, b.maxBE, exportBoundsE, Lean.mkConst scsNm, Lean.mkConst chkNm])
            b.compileCert
        | some tE =>
          addSccBoolEq chkNm (tApp "checkRecBudgetSubchunksTables"
            [b.targE, b.ltE, tE, Lean.mkConst recSigsNm, Lean.mkConst extNm, b.exitsE, b.nXE,
              b.maxBE, exportBoundsE, Lean.mkConst scsNm])
          addCertDef chunkNm chunkTy (tApp "ChunkTables.ofBudgetRecSubchunks"
            [b.targE, b.ltE, tE, b.exitsE, b.nXE, Lean.mkConst recSigsNm, Lean.mkConst extNm,
              b.maxBE, exportBoundsE, Lean.mkConst scsNm, Lean.mkConst chkNm]) b.compileCert
        pure (Lean.mkConst chunkNm)
    emitSccEntriesLoop b tablesE? exportBoundsE chunkTy emitted rem (i + 1) (out.push entry)

private def buildRecLeavesProofLoop (b : CertBaseEnv) (tablesE? : Option Lean.Expr)
    (bfnTy bfsBaseE tailFnsE : Lean.Expr) (extNm recSigsNm : Name)
    (isOuterLast : Bool) (leaves : Array EmittedLeafNames) :
    Nat → Bool → Lean.Expr → Lean.Expr → Lean.Expr → (Lean.Expr × Lean.Expr × Lean.Expr)
  | 0, _, fnsEqProof, curItemsE, curSupp => (fnsEqProof, curItemsE, curSupp)
  | j + 1, isLeafLast, fnsEqProof, curItemsE, curSupp =>
    let isT := tablesE?.isSome
    let lfn := leaves[j]!
    let leafItemsE := Lean.mkConst lfn.fnsNm
    let sE := mkNatLit lfn.leaf.startIdx; let kE := mkNatLit lfn.leaf.fnCount
    let fnsPf' := if isLeafLast then
      if isOuterLast then tApp "budgetFns_last_mod_eq" [bfsBaseE, sE]
      else tApp "budgetFns_last_eq" [bfsBaseE, tailFnsE, sE, kE, fnsEqProof]
    else tApp "budgetFns_cons_eq" [bfsBaseE, curItemsE, tailFnsE, sE, kE, fnsEqProof]
    let leafSuppVal := appTbl tablesE? "supportsAll_of_compileModuleBudgetRecAuxSupp"
      "supportsTablesAll_of_compileModuleBudgetRecTablesAuxSupp"
      [b.isaE, b.ltE, b.raE, Lean.mkConst recSigsNm, Lean.mkConst extNm, b.exitsE, b.nXE]
      [leafItemsE, Lean.mkConst lfn.hintsNm, Lean.mkConst lfn.codeNm, Lean.mkConst lfn.cmAuxNm]
    let bAppNm := if isT then "supportsTablesAll_budget_append" else "supportsAll_budget_append"
    let curSupp' := tApp bAppNm [b.ltE, leafItemsE, curItemsE, leafSuppVal, curSupp]
    buildRecLeavesProofLoop b tablesE? bfnTy bfsBaseE tailFnsE extNm recSigsNm isOuterLast leaves
      j false fnsPf' (listApp1 bfnTy leafItemsE curItemsE) curSupp'

private def buildSccProofsLoop (b : CertBaseEnv) (tablesE? : Option Lean.Expr)
    (fnTy bfnTy chunkTy fnsBaseE bfsBaseE : Lean.Expr)
    (emitted : Array EmittedChunkMeta) (chunkEntries : Array Lean.Expr) :
    Nat → Bool → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr →
    (Lean.Expr × Lean.Expr × Lean.Expr)
  | 0, _, fnsEqProof, _, suppProof, maxBProof, _ => (fnsEqProof, suppProof, maxBProof)
  | i + 1, isLast, fnsEqProof, restFnsE, suppProof, maxBProof, restChunksE =>
    let isT := tablesE?.isSome
    let suppAppendNm := if isT then "supportsTablesAll_append_pred" else "supportsAll_append_pred"
    let chunkVal := chunkEntries[i]!
    let (fnsPf', restFns', suppPf') := match emitted[i]! with
      | .acyc ac =>
        let curFnsE := Lean.mkConst ac.fnsNm
        let fPf := if isLast then tAppL "slice_last_eq" [1] [fnTy, fnsBaseE, mkNatLit ac.startIdx]
          else tAppL "slice_cons_eq" [1]
            [fnTy, fnsBaseE, restFnsE, mkNatLit ac.startIdx, mkNatLit ac.fnCount, fnsEqProof]
        let acycSupp := Option.casesOn tablesE?
          (tApp "Compiled.supportsSource"
            [b.targE, b.ltE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
              curFnsE, Lean.mkConst ac.hintsNm, b.maxBE, Lean.mkConst ac.compNm])
          (fun tE => tApp "CompiledChunkTables.supportsSourceTables"
            [b.targE, b.ltE, tE, b.exitsE, b.nXE, Lean.mkConst ac.compNm])
        (fPf, listApp1 fnTy curFnsE restFnsE,
          tApp suppAppendNm [b.ltE, curFnsE, restFnsE, acycSupp, suppProof])
      | .recBudget extNm recSigsNm _ _ chunkNm leaves =>
        let initSupp := tApp
          (if isT then "supportsTablesAll_budget_nil" else "supportsAll_budget_nil") [b.ltE]
        let (fPf, curItemsE, curSupp) := buildRecLeavesProofLoop b tablesE? bfnTy bfsBaseE
          restFnsE extNm recSigsNm isLast leaves leaves.size true fnsEqProof (listNil1 bfnTy)
          initSupp
        let scsSupp := tApp
          (if isT then "supportsTablesAll_budget_leaf" else "supportsAll_budget_leaf")
          [b.ltE, curItemsE, curSupp]
        let chunkFnsE := appTbl tablesE? "Chunk.fns" "ChunkTables.fns"
          [b.targE, b.ltE] [b.exitsE, b.nXE, Lean.mkConst chunkNm]
        (fPf, listApp1 fnTy chunkFnsE restFnsE,
          tApp suppAppendNm [b.ltE, chunkFnsE, restFnsE, scsSupp, suppProof])
    let maxPf' := appTbl tablesE? "sccChunksMaxBound_cons" "sccChunksMaxBoundTables_cons"
      [b.targE, b.ltE]
      [b.exitsE, b.nXE, b.maxBE, chunkVal, restChunksE,
        mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE, maxBProof]
    buildSccProofsLoop b tablesE? fnTy bfnTy chunkTy fnsBaseE bfsBaseE emitted chunkEntries
      i false fnsPf' restFns' suppPf' maxPf' (listCons1 chunkTy chunkVal restChunksE)

private def emitSccCertBody (certNm auxNs : Name) (inp : CertSccInputs)
    (tablesCtx? : Option (Lean.Expr × Bool × Option Lean.Expr)) : CommandElabM Unit := do
  let b := inp.base; let tys := mkCertTypes; let bfnTy := tc "BudgetFn"
  let budgetExcTy := excStrTy b.listDirTy
  let fnsBaseE := tApp "Module.fns" [inp.modE]
  let tablesE? := tablesCtx?.map Prod.fst
  let isT := tablesCtx?.isSome
  let (flatBfsCtx?, flatFnsCtx?, emitted) ← emitSccPass1 auxNs inp
  liftCoreM <| emitSccThmsPassLoop b tablesE? bfnTy budgetExcTy inp.bfsBaseE
    flatBfsCtx? flatFnsCtx? emitted emitted.size 0
  let chunkTy := appTbl tablesE? "Chunk" "ChunkTables" [b.targE, b.ltE] [b.exitsE, b.nXE]
  let chunkEntries ← liftCoreM <|
    emitSccEntriesLoop b tablesE? inp.exportBoundsE chunkTy emitted emitted.size 0 #[]
  let chunksNm := auxNs ++ `chunks
  let linkCheckNm := auxNs ++ `link_check; let callsCheckNm := auxNs ++ `calls_check
  let fnsEqNm := auxNs ++ `fns_eq; let suppAllNm := auxNs ++ `supportsAll
  let maxBLeNm := auxNs ++ `maxBound_le
  let sccChunksFnsE := appTbl tablesE? "sccChunksFns" "sccChunksFnsTables"
    [b.targE, b.ltE] [b.exitsE, b.nXE, Lean.mkConst chunksNm]
  let initSupp := tApp (if isT then "supportsTablesAll_nil" else "supportsAll_nil") [b.ltE]
  let initMax := appTbl tablesE? "sccChunksMaxBound_nil" "sccChunksMaxBoundTables_nil"
    [b.targE, b.ltE] [b.exitsE, b.nXE, b.maxBE]
  let (fnsEqProof, suppProof, maxBProof) := buildSccProofsLoop b tablesE? tys.fnTy bfnTy chunkTy
    fnsBaseE inp.bfsBaseE emitted chunkEntries emitted.size true default
    (listNil1 tys.fnTy) initSupp initMax (listNil1 chunkTy)
  liftCoreM do
    addCertDef chunksNm (listTy1 chunkTy) (mkExprList 1 chunkTy chunkEntries.toList) b.compileCert
    addSccBoolEq linkCheckNm (appTbl tablesE? "checkLinkSccList" "checkLinkSccListTables"
      [b.targE, b.layoutE, b.ltE] [b.exitsE, b.nXE, b.ext0E, Lean.mkConst chunksNm])
    addSccBoolEq callsCheckNm (appTbl tablesE? "checkChunksCalls" "checkChunksCallsTables"
      [b.targE, b.ltE] [b.nXE, b.exitsE, inp.extSigsE, Lean.mkConst chunksNm])
    addCertThm fnsEqNm (eqTy2 tys.listFnTy fnsBaseE sccChunksFnsE) fnsEqProof
  let (suppAllTy, suppAllVal) ← liftTermElabM do
    let eqFn := if isT then ``LeanQbe.T.supportsTablesAll_of_eq else ``LeanQbe.T.supportsAll_of_eq
    let sVal ← mkAppM eqFn #[Lean.mkConst fnsEqNm, suppProof]
    return (← instantiateMVars (← inferType sVal), ← instantiateMVars sVal)
  let maxBLhs := appTbl tablesE? "sccChunksMaxBound" "sccChunksMaxBoundTables"
    [b.targE, b.ltE] [b.exitsE, b.nXE, Lean.mkConst chunksNm]
  liftCoreM do
    addCertThm suppAllNm suppAllTy suppAllVal
    addCertThm maxBLeNm (natLeProp maxBLhs b.maxBE) maxBProof
  let tailArgs := [Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst callsCheckNm,
    Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
  let (certTy, certVal) ← match tablesCtx? with
    | none =>
      let hdr := [b.targE, b.layoutE, b.ltE, b.clE, inp.modE, b.ext0E, b.exitsE, b.nXE, b.maxBE,
        inp.extSigsE]
      pure (tApp "LinkedCertScc" hdr, tApp "LinkedCertScc.mk" (hdr ++ tailArgs))
    | some (tE, useNil, tCleanE?) =>
      let hdr := [b.targE, b.layoutE, b.ltE, b.clE, inp.modE, tE, b.ext0E, b.exitsE, b.nXE,
        b.maxBE, inp.extSigsE]
      let cVal ← match tCleanE? with
        | some htclE => pure <| tApp "LinkedCertSccTables.ofClean" (hdr ++ htclE :: tailArgs)
        | none =>
          if useNil then
            pure <| tApp "LinkedCertSccTables.ofNil"
              ([b.targE, b.layoutE, b.ltE, b.clE, inp.modE, b.ext0E, b.exitsE, b.nXE, b.maxBE,
                inp.extSigsE] ++ tailArgs)
          else
            let nodupNm := auxNs ++ `labels_nodup
            let nodupLhs ← liftTermElabM do
              let fullCode ← mkAppM ``LeanQbe.T.sccFullCodeTables #[tE, Lean.mkConst chunksNm]
              let exLabels ← mkAppM ``List.map #[b.labelE, b.exitsE]
              let prog ← mkAppM ``HAppend.hAppend #[fullCode, exLabels]
              instantiateMVars (← mkAppM ``LeanQbe.T.TargetLayout.labelsNodup #[b.layoutE, prog])
            liftCoreM <| addSccBoolEq nodupNm nodupLhs
            pure <| tApp "LinkedCertSccTables.ofLabelsNodup"
              (hdr ++ [Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst nodupNm,
                Lean.mkConst callsCheckNm, Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm,
                Lean.mkConst maxBLeNm])
      pure (tApp "LinkedCertSccTables" hdr, cVal)
  liftCoreM do
    addCertDef certNm certTy certVal b.compileCert
    addCertDef (certNm ++ `exportedExt) tys.listExtTy inp.finalExtLit b.compileExt

private def elabCompileLinkedBudgetScc (certId : Ident)
    (targT layoutT ltT clT modT : Term) (chunkSize : Nat)
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) : CommandElabM Unit := do
  let ns ← getCurrNamespace; let certNm := ns ++ certId.getId; let auxNs := certNm ++ `aux
  let opts ← parseCertSccOptions optKeys optVals
  let inp ← liftTermElabM <| elabAndEvalSccChunks targT layoutT ltT clT modT chunkSize opts
  emitSccCertBody certNm auxNs inp none

/-- `compile_linked_budget_scc! certName target layout legalTarget labelClean budgetMod chunkSize
[(maxBound := ...)] [(exportBounds := ...)] [(ext := ...)] [(extSigs := ...)] [(exits := ...)]
[(nX := ...)] [(maxDirs := ...)] [(compile := ...)] [(compileExt := ...)] [(flat := ...)]`
partitions `budgetMod.fns` into `.acyc` spans and closed `.recBudgetSCC` SCC chunks. -/
scoped syntax "compile_linked_budget_scc! " ident
    term:arg term:arg term:arg term:arg term:arg num
    ("(" ident " := " term ")")* : command

scoped elab_rules : command
  | `(compile_linked_budget_scc! $certId $targT $layoutT $ltT $clT $modT $chunkSizeLit
      $[($optKeys := $optVals)]*) =>
    elabCompileLinkedBudgetScc certId targT layoutT ltT clT modT chunkSizeLit.getNat optKeys optVals

private structure CertSccTablesOptions where
  scc : CertSccOptions := {}
  tablesT? : Option Term := none
  tableCleanT? : Option Term := none
  deriving Inhabited

private def parseCertSccTablesOptions
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) :
    CommandElabM CertSccTablesOptions :=
  parseKvOptions "compile_linked_budget_scc_tables!"
    "tables, tableClean, maxBound, exportBounds, ext, extSigs, exits, nX, maxDirs, \
     compile, compileExt, flat" {}
    (fun opts k v => pure <| match k with
      | `tables => some { opts with tablesT? := some v }
      | `tableClean => some { opts with tableCleanT? := some v }
      | _ => (stepCertSccOpt opts.scc k v).map fun s => { opts with scc := s }) optKeys optVals

private def elabCompileLinkedBudgetSccTables (certId : Ident)
    (targT layoutT ltT clT modT : Term) (chunkSize : Nat)
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) : CommandElabM Unit := do
  let ns ← getCurrNamespace; let certNm := ns ++ certId.getId; let auxNs := certNm ++ `aux
  let topts ← parseCertSccTablesOptions optKeys optVals
  let listTblTy := listTy0 (tc "CallTable")
  let (inp, tCleanE?) ← liftTermElabM do
    let inp ← elabAndEvalSccChunks targT layoutT ltT clT modT chunkSize
      topts.scc (some topts.tablesT?) "compile_linked_budget_scc_tables!"
    let tCleanE? ← Option.casesOn topts.tableCleanT? (pure none) fun t =>
      some <$> elabInstScc t (tApp "EmitTableClean" [inp.base.isaE])
    Term.synthesizeSyntheticMVarsNoPostponing
    return (inp, tCleanE?)
  let userTablesE? := inp.userTablesE?
  let b := inp.base; let tables := inp.tables; let tablesLitE := Lean.toExpr tables
  let tablesDefNm := certNm ++ `tables
  liftCoreM <| addCertDef tablesDefNm listTblTy (userTablesE?.getD tablesLitE) b.compileCert
  let useNil := tables.isEmpty && userTablesE?.isNone
  let tablesE := Option.casesOn userTablesE?
    (if tables.isEmpty then tablesLitE else Lean.mkConst tablesDefNm) id
  emitSccCertBody certNm auxNs inp (some (tablesE, useNil, tCleanE?))

/-- `compile_linked_budget_scc_tables! certName target layout legalTarget labelClean budgetMod
chunkSize [(tables := ...)] [(tableClean := ...)] [(maxBound := ...)] [(exportBounds := ...)]
[(ext := ...)] [(extSigs := ...)] [(exits := ...)] [(nX := ...)] [(maxDirs := ...)]
[(compile := ...)] [(compileExt := ...)] [(flat := ...)]` compiles `budgetMod` into
`LinkedCertSccTables` with single whole-module `.text` trampoline emission. -/
scoped syntax "compile_linked_budget_scc_tables! " ident
    term:arg term:arg term:arg term:arg term:arg num
    ("(" ident " := " term ")")* : command

scoped elab_rules : command
  | `(compile_linked_budget_scc_tables! $certId $targT $layoutT $ltT $clT $modT $chunkSizeLit
      $[($optKeys := $optVals)]*) =>
    elabCompileLinkedBudgetSccTables certId targT layoutT ltT clT modT chunkSizeLit.getNat
      optKeys optVals

end
end MetaScc

end LeanQbe.T
