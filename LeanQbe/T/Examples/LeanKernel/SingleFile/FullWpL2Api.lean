/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertScc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Layer-2 `LinkedCertSccTables` Budget-Stepping API (`SingleFile/FullWpL2Api`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` imports, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`) uniform stepping interface over ANY compiled Layer-2 `LinkedCertSccTables`
(shared identically across x86-64 Mode-V, x86-64 Plain, AArch64 Mode-V, and AArch64 Plain!):

- `SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt`:
  gives a monotone budget-indexed family `semAt : Env → Nat → Env` refining `semL2` at `maxB`
  where every external callee in `extSigs` is directly available and every function `f ∈ L2Mod.fns`
  steps cleanly from `Func.wp (semAt Γ₀ (k - stepCost)) f.body` to `semAt Γ₀ k f.name ...`
  whenever `minFloor ≤ k ∧ stepCost ≤ k ∧ k ≤ maxB`.
- `sfL2BudgetApi_of_linkedCertSccTables`: discharges `SfL2BudgetApi` once and for all for ANY
  `LinkedCertSccTables` whose chunks pass the computable `chunkTablesBudgetOk stepCost minFloor
  maxB`
  check (`0` `.legacy` chunks, `b.maxFrame ≤ stepCost`, `b.minEntry ≤ minFloor`,
  `maxB ≤ budgetBound expB mB b.toFn.name`).
- `sfCanonΓ_of_l2Api` / `sfCanonΓplain_of_l2Api`: lifts any `semAt Γ1b maxB` derivation directly
  into `sfCanonΓ` (Pass 2) and `sfCanonΓplain` (Pass 1)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api

open LeanQbe.T LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL2Api leaked arch imports: {arch.toList}"

public section

/-! ## 1. Arch-Free Layer-2 Budget-Stepping Interface (`SfL2BudgetApi`) -/

/-- Arch-free budget-indexed stepping API over a compiled Layer-2 `semL2 : Env → Env` (`<= std3`).
-/
structure SfL2BudgetApi (semL2 : Env → Env) (L2Mod : Module) (extSigs : List SigEntry)
    (stepCost minFloor maxB : Nat) (semAt : Env → Nat → Env) : Prop where
  hmono : ∀ Γ₁ Γ₂ k, Env.le Γ₁ Γ₂ → Env.le (semAt Γ₁ k) (semAt Γ₂ k)
  hbmono : ∀ Γ₀ k₁ k₂, k₁ ≤ k₂ → Env.le (semAt Γ₀ k₁) (semAt Γ₀ k₂)
  hsem : ∀ Γ₀, Env.le (semAt Γ₀ maxB) (semL2 Γ₀)
  hext : ∀ Γ₀ k g a b, (g, a, b) ∈ extSigs → g ∉ L2Mod.fns.map Fn.name →
    ∀ xs m Q X, Γ₀ g a b xs m Q X → semAt Γ₀ k g a b xs m Q X
  hstep : ∀ Γ₀ k (f : Fn), f ∈ L2Mod.fns → minFloor ≤ k → stepCost ≤ k → k ≤ maxB →
    ∀ xs m Q X,
      Func.wp (semAt Γ₀ (k - stepCost)) f.body xs m Q X →
      semAt Γ₀ k f.name f.as f.rs xs m Q X

/-- Convenience step helper: lift any `Func.wp` on `f ∈ L2Mod.fns` into `semAt Γ₀ k` using a
`SfL2BudgetApi` (`0` boilerplate). -/
theorem SfL2BudgetApi.step {semL2 : Env → Env} {L2Mod : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt)
    {Γ₀ : Env} {k : Nat} {f : Fn} (hf : f ∈ L2Mod.fns)
    (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (hwp : Func.wp (semAt Γ₀ (k - stepCost)) f.body xs m Q X) :
    semAt Γ₀ k f.name f.as f.rs xs m Q X :=
  api.hstep Γ₀ k f hf hfl hsc hmb xs m Q X hwp

/-- Convenience helper: lift an external Layer-1/Layer-1b `Env.Has` into `semAt Γ₀ k`. -/
theorem SfL2BudgetApi.has_ext {semL2 : Env → Env} {L2Mod : Module} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt)
    {Γ₀ : Env} {k : Nat} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hsig : (nm, as, bs) ∈ extSigs) (hnin : nm ∉ L2Mod.fns.map Fn.name)
    (hhas : Γ₀.Has nm S) :
    (semAt Γ₀ k).Has nm S :=
  fun xs m Q X hs => api.hext Γ₀ k nm as bs hsig hnin xs m Q X (hhas xs m Q X hs)

/-! ## 2. Universal `LinkedCertSccTables` Construction (`sfL2BudgetApi_of_linkedCertSccTables`) -/

/-- Computable per-chunk budget check for `sfL2BudgetApi_of_linkedCertSccTables`:
every `.acyc` chunk passes unconditionally; every `.recBudgetSCC` chunk passes iff all `BudgetFn`s
satisfy `maxFrame ≤ stepCost ∧ minEntry ≤ minFloor ∧ maxB ≤ budgetBound expB mB name`. -/
@[expose] def chunkTablesBudgetOk {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (stepCost minFloor maxB : Nat)
    (c : ChunkTables T lt tables exits nX) : Bool :=
  ChunkTables.casesOn c
    (fun _ _ => false)
    (fun _ => true)
    (fun _ bfs _ mB expB _ =>
      bfs.all fun b =>
        decide (b.maxFrame ≤ stepCost ∧ b.minEntry ≤ minFloor ∧
          maxB ≤ budgetBound expB mB b.toFn.name))

/-- Single-chunk budget-indexed semantics evaluating `.recBudgetSCC` at `min k maxB` and `.legacy`
as `⊥` (`chunkTablesBudgetOk` excludes `.legacy`). -/
@[expose] def chunkTablesSemAt {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (maxB : Nat) (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) (Γprev : Env) (k : Nat) : Env :=
  ChunkTables.casesOn c
    (fun _ _ => fun _ _ _ _ _ _ _ => False)
    (fun cc =>
      let M : Module := { fns := cc.fs, externs := externsOfSigs extSigs, exits := exits }
      Env.sccStep M (Env.semScc M Γprev) Γprev)
    (fun _ bfs _ _ _ _ =>
      let BM : BudgetModule := { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
      BudgetEnv.sccStep BM (BudgetEnv.semScc BM Γprev (Nat.min k maxB)) Γprev)

/-- Chunk-list budget-indexed semantics folding `chunkTablesSemAt` left-to-right. -/
@[expose] def semChunksTablesAt {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (maxB : Nat) (extSigs : List SigEntry) (Γ₀ : Env) (k : Nat) :
    List (ChunkTables T lt tables exits nX) → Env
  | [] => Γ₀
  | c :: cs =>
    semChunksTablesAt maxB (c.fns.map Fn.sig ++ extSigs) (chunkTablesSemAt maxB extSigs c Γ₀ k) k cs

mutual
private theorem l2_expr_callsOk_mono {a₁ a₂ : List SigEntry} {ex₁ ex₂ : List Sym}
    (ha : ∀ s ∈ a₁, s ∈ a₂) (he : ∀ x ∈ ex₁, x ∈ ex₂) {rs : List Ty} :
    ∀ {e : Expr (fun _ => Unit) (fun _ => Unit) rs},
      e.callsOk a₁ ex₁ → e.callsOk a₂ ex₂
  | .let_ _ k, h => l2_expr_callsOk_mono ha he (e := k (Tup.units _)) h
  | .roAddr _ k, h => l2_expr_callsOk_mono ha he (e := k ()) h
  | .fnAddr _ k, h => l2_expr_callsOk_mono ha he (e := k ()) h
  | .load _ _ k, h => l2_expr_callsOk_mono ha he (e := k ()) h
  | .store _ _ k, h => l2_expr_callsOk_mono ha he (e := k) h
  | .call _ _ k _, h => ⟨ha _ h.1, l2_expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩
  | .callTable _ _ _ k, h =>
    ⟨fun f hf => ha _ (h.1 f hf), l2_expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩
  | .callInd _ _ k, h => l2_expr_callsOk_mono ha he (e := k (Tup.units _)) h
  | .stackalloc _ _ body k, h =>
    ⟨l2_expr_callsOk_mono ha he (e := body () ()) h.1,
      l2_expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩
  | .jnz _ t e, h =>
    ⟨l2_expr_callsOk_mono ha he (e := t) h.1, l2_expr_callsOk_mono ha he (e := e) h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => he _ h
  | .group bs k, h =>
    ⟨l2_blocks_callsOk_mono ha he (bs := bs (Tup.units _)) h.1,
      l2_expr_callsOk_mono ha he (e := k (Tup.units _)) h.2⟩

private theorem l2_blocks_callsOk_mono {a₁ a₂ : List SigEntry} {ex₁ ex₂ : List Sym}
    (ha : ∀ s ∈ a₁, s ∈ a₂) (he : ∀ x ∈ ex₁, x ∈ ex₂) {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      bs.callsOk a₁ ex₁ → bs.callsOk a₂ ex₂
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, h =>
    ⟨l2_expr_callsOk_mono ha he (e := b (Tup.units _)) h.1,
      l2_blocks_callsOk_mono ha he (bs := bs) h.2⟩
end

mutual
private theorem l2_wp_callsOk_aux {Γ₁ Γ₂ : Env} {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P E) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → e₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} (m : Mem 64),
        wp Γ₁ Q E e₁ m → wp Γ₂ Q E e₁ m := by
  intro G D e₁ e₂ hwf hc
  cases hwf with
  | let_ _ hk =>
    intro Q E m h
    exact Op.wp_mono (fun r => l2_wp_callsOk_aux hΓ (hk r (Tup.units _)) hc m) h
  | roAddr _ _ | fnAddr _ _ | callInd _ _ _ => intro _ _ _ h; exact False.elim h
  | load _ _ hk =>
    intro Q E m ⟨v, hv, h⟩
    exact ⟨v, hv, l2_wp_callsOk_aux hΓ (hk v ()) hc m h⟩
  | store _ _ hk =>
    intro Q E m ⟨hok, h⟩
    exact ⟨hok, l2_wp_callsOk_aux hΓ hk hc _ h⟩
  | call f _ hk =>
    intro Q E m ⟨P, Ex, hG, hP, hEx⟩
    exact ⟨P, Ex, hΓ f _ _ hc.1 _ m P Ex hG,
      fun r m' hr => l2_wp_callsOk_aux hΓ (hk r (Tup.units _)) hc.2 m' (hP r m' hr), hEx⟩
  | callTable tbl _ _ hk =>
    intro Q E m ⟨f, hget, P, Ex, hG, hP, hEx⟩
    exact ⟨f, hget, P, Ex,
      hΓ f _ _ (hc.1 f (List.mem_of_getElem? hget)) _ m P Ex hG,
      fun r m' hr => l2_wp_callsOk_aux hΓ (hk r (Tup.units _)) hc.2 m' (hP r m' hr), hEx⟩
  | @stackalloc _ _ _ _ _ _ _ k₁ _ hbody hk =>
    intro Q E m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p _) m_out ∧ wp Γ₁ Q E (k₁ res) m') → done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm', l2_wp_callsOk_aux hΓ (hk res (Tup.units _)) hc.2 m' hkr⟩
    exact l2_wp_callsOk_aux hΓ (hbody p () done ()) hc.1 m_all
      (h p bs hal hlen m_all hm done hdone0)
  | jnz _ ht he =>
    intro Q E m ⟨h1, h2⟩
    exact ⟨fun c => l2_wp_callsOk_aux hΓ ht hc.1 m (h1 c),
      fun c => l2_wp_callsOk_aux hΓ he hc.2 m (h2 c)⟩
  | jump _ _ | ret _ | hlt => intro _ _ _ h; exact h
  | exit _ _ => cases hc
  | group hbs hk =>
    intro Q E m h Js hcl
    exact l2_wp_callsOk_aux hΓ (hk Js (Tup.units _)) hc.2 m
      (h Js (l2_closed_callsOk_aux hΓ (hbs Js (Tup.units _)) hc.1 hcl))

private theorem l2_closed_callsOk_aux {Γ₁ Γ₂ : Env} {allowed : List SigEntry} {rs : List Ty}
    (hΓ : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m P E, Γ₁ g a b xs m P E → Γ₂ g a b xs m P E) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → bs₂.callsOk allowed [] →
      ∀ {Q : Post rs} {E : XPost} {Js : Tup Cont sig},
        Closed Γ₂ Q E bs₁ Js → Closed Γ₁ Q E bs₁ Js := by
  intro G D sig bs₁ bs₂ hwfb hcb Q E Js hcl
  cases hwfb with
  | nil => trivial
  | cons hb hbs =>
    exact ⟨fun xs m hwp =>
        hcl.1 xs m (l2_wp_callsOk_aux hΓ (hb xs (Tup.units _)) hcb.1 m hwp),
      l2_closed_callsOk_aux hΓ hbs hcb.2 hcl.2⟩
end

private theorem l2_func_wp_callsOk_conseq {Γ₁ Γ₂ : Env} {allowed : List SigEntry} {fn : Fn}
    (hwf : fn.Wf) (hcalls : fn.callsOk allowed [])
    (hAgree : ∀ g a b, (g, a, b) ∈ allowed →
      ∀ xs m Q E, Γ₁ g a b xs m Q E → Γ₂ g a b xs m Q E)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.wp Γ₁ fn.body xs m Q X) :
    Func.wp Γ₂ fn.body xs m Q X :=
  l2_wp_callsOk_aux hAgree (hwf Val (fun _ => Unit) Cont (fun _ =>
    Unit) xs (Tup.units _)) hcalls m h

private theorem env_semScc_mono_ext {M : Module} {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    Env.le (Env.semScc M Γ₁) (Env.semScc M Γ₂) := by
  refine Env.lfp_le fun f as bs xs m Q X h => ?_
  rcases h with ⟨hsig, fn, hfn, hnm, ha, hr, hwp⟩
  refine Env.lfp_pre (sccOp_mono M Γ₂) f as bs xs m Q X ⟨hsig, fn, hfn, hnm, ha, hr, ?_⟩
  exact wp_env_mono (fun g a b x m' P E hg => by
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, hle g a b x m' P E h2⟩) _ m hwp

private theorem budget_sccOp_mono (BM : BudgetModule) (Γ : Env) :
    BudgetEnv.mono (BudgetEnv.sccOp BM Γ) :=
  BudgetEnv.mkSccOp_mono BM (BudgetEnv.const Γ)
    (evalFn := fun Γcall _ bfn => Func.wp Γcall bfn.toFn.body)
    (fun b _ _ _ _ hC _ x m' _ _ hw => wp_env_mono hC (b.toFn.body Val Cont x) m' hw)

private theorem budget_semScc_mono_ext {BM : BudgetModule} {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    BudgetEnv.le (BudgetEnv.semScc BM Γ₁) (BudgetEnv.semScc BM Γ₂) := by
  refine BudgetEnv.lfp_le fun sb f as bs xs m Q X h => ?_
  rcases h with ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩
  refine BudgetEnv.lfp_pre (budget_sccOp_mono BM Γ₂) sb f as bs xs m Q X
    ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, ?_⟩
  exact wp_env_mono (BudgetEnv.sccStep_mono (Env.le_refl _) hle) _ m hwp

private theorem chunkTablesSemAt_mono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} {maxB : Nat} {extSigs : List SigEntry}
    (c : ChunkTables T lt tables exits nX) {Γ₁ Γ₂ : Env} {k₁ k₂ : Nat}
    (hΓ : Env.le Γ₁ Γ₂) (hk : k₁ ≤ k₂) :
    Env.le (chunkTablesSemAt maxB extSigs c Γ₁ k₁) (chunkTablesSemAt maxB extSigs c Γ₂ k₂) := by
  cases c with
  | legacy _ _ => exact fun _ _ _ _ _ _ _ h => False.elim h
  | acyc cc =>
    rintro g a b x m Q X (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, env_semScc_mono_ext hΓ g a b x m Q X h2⟩
    · exact Or.inr ⟨h1, hΓ g a b x m Q X h2⟩
  | recBudgetSCC ext bfs hs mB expB cbr =>
    rintro g a b x m Q X (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ?_⟩
      have hmin : Nat.min k₁ maxB ≤ Nat.min k₂ maxB := by
        dsimp only [Nat.min_def]; split <;> split <;> omega
      have hstep1 := budget_semScc_mono_ext hΓ (Nat.min k₁ maxB) g a b x m Q X h2
      exact BudgetEnv.semScc_budget_mono _ Γ₂ hmin g a b x m Q X hstep1
    · exact Or.inr ⟨h1, hΓ g a b x m Q X h2⟩

private theorem chunkTablesSemAt_le_sem {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} {stepCost minFloor maxB : Nat} {extSigs : List SigEntry}
    (c : ChunkTables T lt tables exits nX) (hok : chunkTablesBudgetOk stepCost minFloor maxB c =
      true)
    {Γ₁ Γ₂ : Env} (hΓ : Env.le Γ₁ Γ₂) {k : Nat} :
    Env.le (chunkTablesSemAt maxB extSigs c Γ₁ k) (c.sem extSigs Γ₂) := by
  cases c with
  | legacy _ _ => simp [chunkTablesBudgetOk] at hok
  | acyc cc =>
    rintro g a b x m Q X (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, env_semScc_mono_ext hΓ g a b x m Q X h2⟩
    · exact Or.inr ⟨h1, hΓ g a b x m Q X h2⟩
  | recBudgetSCC ext bfs hs mB expB cbr =>
    rintro g a b x m Q X (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, ?_⟩
      obtain ⟨bfn, hbfn, hsig⟩ := List.mem_map.mp h1
      have hnm : bfn.toFn.name = g := (Prod.mk.inj hsig).1
      have hall := of_decide_eq_true (List.all_eq_true.mp hok bfn hbfn)
      have hleB : Nat.min k maxB ≤ budgetBound expB mB g := by
        rw [← hnm]; exact Nat.le_trans (Nat.min_le_right k maxB) hall.2.2
      exact BudgetEnv.semScc_budget_mono _ Γ₂ hleB g a b x m Q X
        (budget_semScc_mono_ext hΓ (Nat.min k maxB) g a b x m Q X h2)
    · exact Or.inr ⟨h1, hΓ g a b x m Q X h2⟩

private theorem chunkTablesSemAt_intro_ext {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {stepCost minFloor maxB : Nat}
    {extSigs : List SigEntry} (c : ChunkTables T lt tables exits nX)
    (hok : chunkTablesBudgetOk stepCost minFloor maxB c = true)
    {Γ₀ : Env} {k : Nat} {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64}
    {Q : Post b} {X : XPost} (hmem : (g, a, b) ∈ extSigs) (hΓ : Γ₀ g a b xs m Q X) :
    chunkTablesSemAt maxB extSigs c Γ₀ k g a b xs m Q X := by
  cases c with
  | legacy _ _ => simp [chunkTablesBudgetOk] at hok
  | acyc _ | recBudgetSCC _ _ _ _ _ _ =>
    simp only [chunkTablesSemAt, Env.sccStep, BudgetEnv.sccStep, BudgetModule.extSigs,
      externsOfSigs_map_sig]
    exact Or.inr ⟨hmem, hΓ⟩

private theorem chunkTablesSemAt_elim {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {maxB : Nat}
    {extSigs : List SigEntry} (c : ChunkTables T lt tables exits nX)
    {Γ₀ : Env} {k : Nat} {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64}
    {Q : Post b} {X : XPost}
    (h : chunkTablesSemAt maxB extSigs c Γ₀ k g a b xs m Q X) :
    (g, a, b) ∈ c.fns.map Fn.sig ∨ ((g, a, b) ∈ extSigs ∧ Γ₀ g a b xs m Q X) := by
  cases c with
  | legacy _ _ => exact False.elim h
  | acyc _ =>
    dsimp only [chunkTablesSemAt, Env.sccStep] at h
    rw [externsOfSigs_map_sig] at h
    exact h.imp And.left id
  | recBudgetSCC _ _ _ _ _ _ =>
    dsimp only [chunkTablesSemAt, BudgetEnv.sccStep, BudgetModule.fnSigs,
      BudgetModule.extSigs] at h
    rw [externsOfSigs_map_sig] at h
    exact h.imp (fun h1 => by dsimp only [ChunkTables.fns]; rw [List.map_map]; exact h1.1) id

private theorem semChunksTablesAt_mono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} {maxB : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₁ Γ₂ : Env} {k₁ k₂ : Nat}, Env.le Γ₁ Γ₂ → k₁ ≤ k₂ →
      Env.le (semChunksTablesAt maxB extSigs Γ₁ k₁ cs)
        (semChunksTablesAt maxB extSigs Γ₂ k₂ cs)
  | [], _, _, _, _, _, hΓ, _ => hΓ
  | c :: cs, extSigs, _, _, _, _, hΓ, hk =>
    semChunksTablesAt_mono cs (c.fns.map Fn.sig ++ extSigs)
      (chunkTablesSemAt_mono c hΓ hk) hk

private theorem semChunksTablesAt_le_semChunks {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {stepCost minFloor maxB : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₁ Γ₂ : Env} {k : Nat},
      cs.all (chunkTablesBudgetOk stepCost minFloor maxB) = true →
      Env.le Γ₁ Γ₂ →
      Env.le (semChunksTablesAt maxB extSigs Γ₁ k cs) (semChunksTables extSigs Γ₂ cs)
  | [], _, _, _, _, _, hΓ => hΓ
  | c :: cs, extSigs, _, _, _, hok, hΓ => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    exact semChunksTablesAt_le_semChunks cs (c.fns.map Fn.sig ++ extSigs) hok.2
      (chunkTablesSemAt_le_sem c hok.1 hΓ)

private theorem semChunksTablesAt_intro_ext {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {stepCost minFloor maxB : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₀ : Env} {k : Nat} {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64}
      {Q : Post b} {X : XPost},
      cs.all (chunkTablesBudgetOk stepCost minFloor maxB) = true →
      (g, a, b) ∈ extSigs → Γ₀ g a b xs m Q X →
      semChunksTablesAt maxB extSigs Γ₀ k cs g a b xs m Q X
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hΓ => hΓ
  | c :: cs, extSigs, _, _, _, _, _, _, _, _, _, hok, hmem, hΓ => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    exact semChunksTablesAt_intro_ext cs (c.fns.map Fn.sig ++ extSigs) hok.2
      (List.mem_append_right _ hmem) (chunkTablesSemAt_intro_ext c hok.1 hmem hΓ)

private theorem semChunksTablesAt_elim_not_mem {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {maxB : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₀ : Env} {k : Nat} {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64}
      {Q : Post b} {X : XPost},
      g ∉ (sccChunksFnsTables cs).map Fn.name →
      semChunksTablesAt maxB extSigs Γ₀ k cs g a b xs m Q X →
      Γ₀ g a b xs m Q X
  | [], _, _, _, _, _, _, _, _, _, _, _, h => h
  | c :: cs, extSigs, _, _, g, a, b, xs, m, Q, X, hnin, h => by
    dsimp only [sccChunksFnsTables] at hnin
    rw [List.map_append] at hnin
    have hninC : g ∉ c.fns.map Fn.name := fun hm => hnin (List.mem_append_left _ hm)
    have hninCs : g ∉ (sccChunksFnsTables cs).map Fn.name :=
      fun hm => hnin (List.mem_append_right _ hm)
    have h1 := semChunksTablesAt_elim_not_mem cs (c.fns.map Fn.sig ++ extSigs) hninCs h
    rcases chunkTablesSemAt_elim c h1 with hsig | ⟨_, hΓ⟩
    · obtain ⟨fn, hfn, heq⟩ := List.mem_map.mp hsig
      have hnm : fn.name = g := (Prod.mk.inj heq).1
      exact absurd (hnm ▸ List.mem_map_of_mem hfn) hninC
    · exact hΓ

private theorem chunkTables_callsOk_fn {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {nX : Nat} {stepCost minFloor maxB : Nat}
    {extSigs : List SigEntry} (c : ChunkTables T lt tables [] nX)
    (hok : chunkTablesBudgetOk stepCost minFloor maxB c = true)
    (hc : c.callsOk extSigs = true) {f : Fn} (hf : f ∈ c.fns) :
    f.callsOk (c.fns.map Fn.sig ++ extSigs) [] := by
  cases c with
  | legacy _ _ => simp [chunkTablesBudgetOk] at hok
  | acyc cc =>
    dsimp only [ChunkTables.callsOk, Module.checkAcyclic] at hc
    obtain ⟨_, hcalls⟩ := Bool.and_eq_true _ _ |>.mp hc
    rw [externsOfSigs_map_sig] at hcalls
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
    have hpre := Module.checkFnsCallsOk_ok [] extSigs [] cc.fs pre f post hcalls hsp
    simp only [List.nil_append] at hpre
    refine l2_expr_callsOk_mono (fun s hs => ?_) (fun _ h => h) hpre
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
      exact List.mem_append_left _ (List.mem_map_of_mem (hsp ▸ List.mem_append_left _ hg))
    · exact List.mem_append_right _ h2
  | recBudgetSCC _ bfs _ _ _ _ =>
    dsimp only [ChunkTables.callsOk, LinkRec.checkCyclic] at hc
    obtain ⟨_, hall⟩ := Bool.and_eq_true _ _ |>.mp hc
    have hchk := List.all_eq_true.mp hall f hf
    have hok' := Fn.callsOk_of_checkCallsOk hchk
    simpa [Module.sigs, externsOfSigs_map_sig, ChunkTables.fns] using hok'

private theorem chunkTablesSemAt_step {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {nX : Nat} {stepCost minFloor maxB : Nat}
    {extSigs : List SigEntry} (c : ChunkTables T lt tables [] nX)
    (hok : chunkTablesBudgetOk stepCost minFloor maxB c = true)
    {Γ₀ : Env} {k : Nat} {f : Fn} (hf : f ∈ c.fns)
    (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (hwp : Func.wp (chunkTablesSemAt maxB extSigs c Γ₀ (k - stepCost))
      f.body xs m Q X) :
    chunkTablesSemAt maxB extSigs c Γ₀ k f.name f.as f.rs xs m Q X := by
  cases c with
  | legacy _ _ => simp [chunkTablesBudgetOk] at hok
  | acyc cc =>
    let M : Module := { fns := cc.fs, externs := externsOfSigs extSigs, exits := [] }
    refine Or.inl ⟨List.mem_map_of_mem hf, ?_⟩
    exact Env.lfp_pre (sccOp_mono M Γ₀) f.name f.as f.rs xs m Q X
      ⟨List.mem_map_of_mem hf, f, hf, rfl, rfl, rfl, hwp⟩
  | recBudgetSCC ext bfs hs mB expB cbr =>
    let BM : BudgetModule := { fns := bfs, externs := externsOfSigs extSigs, exits := [] }
    obtain ⟨bfn, hbfn, hfeq⟩ := List.mem_map.mp hf
    subst hfeq
    have hall := of_decide_eq_true (List.all_eq_true.mp hok bfn hbfn)
    have hminK : Nat.min k maxB = k := Nat.min_eq_left hmb
    have hminSub : Nat.min (k - stepCost) maxB = k - stepCost :=
      Nat.min_eq_left (Nat.le_trans (Nat.sub_le k stepCost) hmb)
    have hsubLe : k - stepCost ≤ k - bfn.maxFrame := Nat.sub_le_sub_left hall.1 k
    have hsig : (bfn.toFn.name, bfn.toFn.as, bfn.toFn.rs) ∈ BM.fnSigs := by
      dsimp only [BM, BudgetModule.fnSigs]
      exact List.mem_map_of_mem hbfn
    refine Or.inl ⟨hsig, ?_⟩
    rw [hminK]
    refine BudgetEnv.lfp_pre (budget_sccOp_mono BM Γ₀) k
      bfn.toFn.name bfn.toFn.as bfn.toFn.rs xs m Q X
      ⟨bfn, hbfn, rfl, rfl, rfl, Nat.le_trans hall.1 hsc, Nat.le_trans hall.2.1 hfl, ?_⟩
    dsimp only [BudgetEnv.callSlot, BudgetEnv.const]
    have hsubMono : Env.le (chunkTablesSemAt maxB extSigs
        (.recBudgetSCC ext bfs hs mB expB cbr) Γ₀ (k - stepCost))
        (BudgetEnv.sccStep BM (BudgetEnv.semScc BM Γ₀ (k - bfn.maxFrame)) Γ₀) := by
      dsimp only [chunkTablesSemAt]
      rw [hminSub]
      exact BudgetEnv.sccStep_mono (BudgetEnv.semScc_budget_mono BM Γ₀ hsubLe) (Env.le_refl _)
    exact wp_env_mono hsubMono _ m hwp

private theorem semChunksTablesAt_step {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {nX : Nat} {stepCost minFloor maxB : Nat} :
    ∀ (cs : List (ChunkTables T lt tables [] nX)) (extSigs : List SigEntry)
      {Γ₀ : Env} {k : Nat} {f : Fn},
      cs.all (chunkTablesBudgetOk stepCost minFloor maxB) = true →
      checkChunksCallsTables [] extSigs cs = true →
      ((sccChunksFnsTables cs).map Fn.name).Nodup →
      (∀ sig ∈ extSigs, sig.1 ∉ (sccChunksFnsTables cs).map Fn.name) →
      (∀ g ∈ sccChunksFnsTables cs, g.Wf) →
      f ∈ sccChunksFnsTables cs →
      minFloor ≤ k → stepCost ≤ k → k ≤ maxB →
      ∀ xs m Q X,
        Func.wp (semChunksTablesAt maxB extSigs Γ₀ (k - stepCost) cs)
          f.body xs m Q X →
        semChunksTablesAt maxB extSigs Γ₀ k cs f.name f.as f.rs xs m Q X
  | [], _, _, _, _, _, _, _, _, _, hf, _, _, _, _, _, _, _, _ => nomatch hf
  | c :: cs, extSigs, Γ₀, k, f, hok, hcalls, hnd, hdisjExt, hwf, hf, hfl, hsc, hmb, xs, m, Q, X,
    hwp => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [checkChunksCallsTables, Bool.and_eq_true] at hcalls
    dsimp only [sccChunksFnsTables] at hnd hdisjExt hwf hf
    rw [List.map_append] at hnd hdisjExt
    obtain ⟨hndC, hndCs, hdisjCCs⟩ := List.nodup_append.mp hnd
    rcases List.mem_append.mp hf with hfC | hfCs
    · have hwfF : f.Wf := hwf f (List.mem_append_left _ hfC)
      have hfCalls : f.callsOk (c.fns.map Fn.sig ++ extSigs) [] :=
        chunkTables_callsOk_fn c hok.1 hcalls.1 hfC
      have hwpC : Func.wp (chunkTablesSemAt maxB extSigs c Γ₀ (k - stepCost))
          f.body xs m Q X := by
        refine l2_func_wp_callsOk_conseq hwfF hfCalls (fun g a b hmem x m' P E hG => ?_) hwp
        have hninCs : g ∉ (sccChunksFnsTables cs).map Fn.name := by
          rcases List.mem_append.mp hmem with h1 | h2
          · obtain ⟨fn0, hfn0, hsig⟩ := List.mem_map.mp h1
            have hnm : g = fn0.name := (Prod.mk.inj hsig).1.symm; subst hnm
            exact fun hm => hdisjCCs fn0.name (List.mem_map_of_mem hfn0) fn0.name hm rfl
          · exact fun hm => hdisjExt (g, a, b) h2 (List.mem_append_right _ hm)
        exact semChunksTablesAt_elim_not_mem cs (c.fns.map Fn.sig ++ extSigs) hninCs hG
      have hstepC := chunkTablesSemAt_step c hok.1 hfC hfl hsc hmb hwpC
      exact semChunksTablesAt_intro_ext cs (c.fns.map Fn.sig ++ extSigs) hok.2
        (List.mem_append_left _ (List.mem_map_of_mem hfC)) hstepC
    · have hdisjExt' : ∀ sig ∈ c.fns.map Fn.sig ++ extSigs,
          sig.1 ∉ (sccChunksFnsTables cs).map Fn.name := by
        intro sig hsig hm
        rcases List.mem_append.mp hsig with h1 | h2
        · obtain ⟨fn0, hfn0, rfl⟩ := List.mem_map.mp h1
          exact hdisjCCs fn0.name (List.mem_map_of_mem hfn0) fn0.name hm rfl
        · exact hdisjExt sig h2 (List.mem_append_right _ hm)
      have hwpMono : Func.wp (semChunksTablesAt maxB (c.fns.map Fn.sig ++ extSigs)
          (chunkTablesSemAt maxB extSigs c Γ₀ k) (k - stepCost) cs)
          f.body xs m Q X :=
        wp_env_mono (semChunksTablesAt_mono cs (c.fns.map Fn.sig ++ extSigs)
          (chunkTablesSemAt_mono c (Env.le_refl Γ₀) (Nat.sub_le k stepCost))
          (Nat.le_refl (k - stepCost))) _ m hwp
      exact semChunksTablesAt_step cs (c.fns.map Fn.sig ++ extSigs) hok.2 hcalls.2 hndCs
        hdisjExt' (fun g hg => hwf g (List.mem_append_right _ hg)) hfCs hfl hsc hmb
        xs m Q X hwpMono

/-- **Master Universal Layer-2 `SfL2BudgetApi` Theorem (`<= std3`, `0` ISA imports):**
for ANY compiled `LinkedCertSccTables` (`exits = []`) whose chunks pass `chunkTablesBudgetOk`,
its `semChunksTablesAt` semantics satisfies the complete `SfL2BudgetApi` stepping interface! -/
theorem sfL2BudgetApi_of_linkedCertSccTables
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {mod : Module} {tables : List CallTable} {ext₀ : List (SigEntry × Nat)}
    {nX maxBound : Nat} {extSigs : List SigEntry}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ [] nX maxBound extSigs)
    {stepCost minFloor maxB : Nat}
    (hok : cert.chunks.all (chunkTablesBudgetOk stepCost minFloor maxB) = true)
    (hnd : (mod.fns.map Fn.name).Nodup)
    (hdisjExt : ∀ sig ∈ extSigs, sig.1 ∉ mod.fns.map Fn.name)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    SfL2BudgetApi (fun Γ₀ => cert.sem Γ₀) mod extSigs stepCost minFloor maxB
      (fun Γ₀ k => semChunksTablesAt maxB extSigs Γ₀ k cert.chunks) where
  hmono _ _ _ hle := semChunksTablesAt_mono cert.chunks extSigs hle (Nat.le_refl _)
  hbmono _ _ _ hk := semChunksTablesAt_mono cert.chunks extSigs (Env.le_refl _) hk
  hsem Γ₀ := semChunksTablesAt_le_semChunks cert.chunks extSigs hok (Env.le_refl Γ₀)
  hext _ _ _ _ _ hsig _ _ _ _ _ hΓ :=
    semChunksTablesAt_intro_ext cert.chunks extSigs hok hsig hΓ
  hstep _ _ _ hf hfl hsc hmb xs m Q X hwp :=
    semChunksTablesAt_step cert.chunks extSigs hok cert.callsCheck
      (cert.fns_eq ▸ hnd) (cert.fns_eq ▸ hdisjExt) (cert.fns_eq ▸ hwf)
      (cert.fns_eq ▸ hf) hfl hsc hmb xs m Q X hwp

/-! ## 3. Lifting `SfL2BudgetApi` into `sfCanonΓ` & `sfCanonΓplain` -/

/-- Lift any Layer-2 `semAt (sfCanonΓ1b ...) maxB` derivation into Pass-2 `sfCanonΓ`. -/
theorem sfCanonΓ_of_l2Api
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {extSigs : List SigEntry} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 L2Mod extSigs stepCost minFloor maxB semAt)
    (modeV : Bool) (ro : RoState) {f : Fn} (hf : f ∈ L2Mod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {P : Post f.rs} {E : XPost}
    (h : semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) maxB
      f.name f.as f.rs xs m P (fun _ _ _ _ => False)) :
    sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
      f.name f.as f.rs xs m P E :=
  sfCanonΓ_of_L2 deps modeV ro hf (api.hsem _ f.name f.as f.rs xs m P _ h)

/-- Lift any Pass-1 Plain Layer-2 `semAt (sfCanonΓ1bPlain ...) maxB` derivation into
`sfCanonΓplain`. -/
theorem sfCanonΓplain_of_l2Api
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {extSigs : List SigEntry} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2Plain L2PlainMod extSigs stepCost minFloor maxB semAt)
    (ro : RoState) {f : Fn} (hf : f ∈ L2PlainMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {P : Post f.rs} {E : XPost}
    (h : semAt (sfCanonΓ1bPlain L1Mod ro) maxB
      f.name f.as f.rs xs m P (fun _ _ _ _ => False)) :
    sfCanonΓplain L1Mod L2PlainMod semL2Plain ro
      f.name f.as f.rs xs m P E := by
  have hL2 : semL2Plain (sfCanonΓ1bPlain L1Mod ro) f.name f.as f.rs xs m P
      (fun _ _ _ _ => False) := api.hsem _ f.name f.as f.rs xs m P _ h
  have hf2 : f.name ∈ L2PlainMod.fns.map Fn.name := List.mem_map_of_mem hf
  have h1 : sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro f.name f.as f.rs xs m P
      (fun _ _ _ _ => False) := by
    dsimp only [sfCanonΓ2Plain, extendSemEnv]
    rw [ite_eq_left hf2]
    exact hL2
  have hf2Mod : f.name ∈ L2Mod.fns.map Fn.name := by
    rw [deps.hL2Names, ← deps.hL2PlainNames]; exact hf2
  have hndAll := deps.hAllNodup
  have hdisj3a : ∀ nm ∈ L2Mod.fns.map Fn.name, nm ∉ lkSfIndLayerMod.fns.map Fn.name := by
    intro nm hnm hm
    have h1' := (List.nodup_append.mp hndAll).1
    have h2' := (List.nodup_append.mp h1').2.2 nm
      (List.mem_append_right _ hnm) nm hm rfl
    exact h2'
  have hdisj3b : ∀ nm ∈ L2Mod.fns.map Fn.name, nm ∉ lkSfAdLayerMod.fns.map Fn.name := by
    intro nm hnm hm
    exact (List.nodup_append.mp hndAll).2.2 nm
      (List.mem_append_left _ (List.mem_append_right _ hnm)) nm hm rfl
  have hnfSync : f.name ∉ (["lk_sf_sync_ctx_env"] : List Sym) := by
    intro hm
    simp only [List.mem_singleton] at hm
    have hSyncIn3a : "lk_sf_sync_ctx_env" ∈ lkSfIndLayerMod.fns.map Fn.name := by
      have hchk : (lkSfIndLayerMod.fns.map Fn.name).contains "lk_sf_sync_ctx_env" = true := by
        t_kernel_rfl
      exact List.contains_iff_mem.mp hchk
    exact hdisj3a f.name hf2Mod (hm ▸ hSyncIn3a)
  have hnfMv : f.name ∉ lkSfModeVSrc_fns.map Fn.name := by
    intro hm
    have hMvIn3b : f.name ∈ lkSfAdLayerMod.fns.map Fn.name := by
      dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns]
      simp only [List.map_append]
      exact List.mem_append_left _ (List.mem_append_right _ hm)
    exact hdisj3b f.name hf2Mod hMvIn3b
  have hSync : sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro f.name f.as f.rs xs m P
      (fun _ _ _ _ => False) := by
    dsimp only [sfCanonΓSyncPlain]
    rw [foldFnEnv_eq_of_not_mem hnfSync]
    exact h1
  dsimp only [sfCanonΓplain]
  rw [foldFnEnv_eq_of_not_mem hnfMv]
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E hSync

end

private theorem lkSfFullWpL2Api_std3_bundle : True := by
  let _ := @SfL2BudgetApi.step
  let _ := @SfL2BudgetApi.has_ext
  let _ := @sfL2BudgetApi_of_linkedCertSccTables
  let _ := @sfCanonΓ_of_l2Api
  let _ := @sfCanonΓplain_of_l2Api
  trivial

#assert_std3 lkSfFullWpL2Api_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
