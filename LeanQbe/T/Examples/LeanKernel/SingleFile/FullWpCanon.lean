/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertScc
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.FastInterp.WordBitLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Arch-Free Canonical 5-Stage Forward-WP Semantics & SWAR Bridge (`SingleFile/FullWpCanon`)

100% architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`set_option framecalc.check true`) semantic foundation for Wave 4f-Final SingleFile soundness:

1. **`LinkedCertSccTables.sem` Monotonicity (`linkedCertSccTables_sem_mono`, `_xpost_mono`):**
   proves that every `LinkedCertSccTables` semantics (`semChunksTables` over acyclic `Env.semScc`
   and cyclic `BudgetEnv.semScc`) is monotone in external environment `Γ₀` and exit postcondition
   `XPost` (via Knaster-Tarski `Env.lfp_le` and `BudgetEnv.lfp_le`).
2. **Acyclic Forward-WP Environment Combinators (`foldFnEnv`, `extendSemEnv`):**
   - `foldFnEnv ro Ψ Γ₀ fns` folds exact `Func.wpRoInd` along any topologically ordered acyclic
     function list, automatically preserving `XFree` (`hnoex`), monotonicity (`foldFnEnv_le`),
     forward WP (`foldFnEnv_wp`), and backward unfolding (`foldFnEnv_unfold_of_acyclic` via
     `Module.checkFnsCallsOk` + `wpRoInd_callsOk_conseq`).
3. **SWAR `popcnt64` Equivalence (`lk_sf_popcnt64_swar_wp`, `sfReplacePopcnt64Fn_wpRoInd`):**
   proves that AArch64's `lk_sf_popcnt64_swar` computes exact `BitVec.cpop` (`OpCode.popcnt 64`)
   and that `sfReplacePopcnt64Fn` preserves every `Func.wpRoInd` derivation — lifting every
   standard `lkSfRtLiveMod` proof automatically onto `lkSfRtLiveSwarMod` with zero duplication!
4. **Canonical 5-Stage SingleFile Semantic Environments & Complete `Sf5StageCanonBundle`:**
   discharges ALL 15 semantic WP obligations of the 2-pass 5-stage `SingleFile` DAG (`hnoexPlain`,
   `hnoex`, `hL1Plain`, `hL1bPlain`, `hL2PlainRef`, `hSyncPlain`, `hModeV`, `hL1`, `hL1b`,
   `hL2Ref`, `hL3aPre`, `hL3aPost`, `hL3bPre`, `hL3bPost`, `hbody`) unconditionally for BOTH
   standard `lkSfRtLiveMod` (X64) and SWAR `lkSfRtLiveSwarMod` (Arm64) and BOTH Plain (`Ψ1b = ⊥`)
   and Live Mode-V (`Ψ1b = sfModeVCodeSpec Γplain`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpCanon leaked arch imports: {arch.toList}"

public section

/-! ## 1. `Env.semScc`, `BudgetEnv.semScc`, & `LinkedCertSccTables.sem` Monotonicity -/

/-- Exit-postcondition monotonicity of an `Env`. -/
@[expose] def EnvXMono (Γ : Env) : Prop :=
  ∀ f as bs xs m P (E E' : XPost),
    (∀ g cs ys m', E g cs ys m' → E' g cs ys m') →
    Γ f as bs xs m P E → Γ f as bs xs m P E'

/-- Exit-insensitivity (`XFree`) of an `Env`. -/
@[expose] def EnvXFree (Γ : Env) : Prop :=
  ∀ f as bs xs m P (E E' : XPost), Γ f as bs xs m P E → Γ f as bs xs m P E'

theorem envXFree_to_xMono {Γ : Env} (h : EnvXFree Γ) : EnvXMono Γ :=
  fun f as bs xs m P E E' _ hΓ => h f as bs xs m P E E' hΓ

private theorem env_lfp_mono {Φ₁ Φ₂ : Env → Env} (hm₂ : Env.mono Φ₂)
    (h : ∀ G, Env.le (Φ₁ G) (Φ₂ G)) : Env.le (Env.lfp Φ₁) (Env.lfp Φ₂) :=
  Env.lfp_le fun f as bs xs m P E hf =>
    Env.lfp_pre hm₂ f as bs xs m P E (h (Env.lfp Φ₂) f as bs xs m P E hf)

private theorem env_sccStep_mono {M : Module} {Γ₁ Γ₂ Γext₁ Γext₂ : Env}
    (h1 : Env.le Γ₁ Γ₂) (h2 : Env.le Γext₁ Γext₂) :
    Env.le (Env.sccStep M Γ₁ Γext₁) (Env.sccStep M Γ₂ Γext₂) := by
  intro f as bs xs m Q X h
  rcases h with ⟨hf, hG⟩ | ⟨he, hE⟩
  · exact Or.inl ⟨hf, h1 f as bs xs m Q X hG⟩
  · exact Or.inr ⟨he, h2 f as bs xs m Q X hE⟩

theorem env_semScc_mono_ext (M : Module) {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    Env.le (Env.semScc M Γ₁) (Env.semScc M Γ₂) := by
  refine env_lfp_mono (sccOp_mono M Γ₂) fun G f as bs xs m Q X h => ?_
  rcases h with ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩
  exact ⟨hsig, fn, hmem, hnm, ha, hr,
    wp_env_mono (env_sccStep_mono (Env.le_refl G) hle) _ m hwp⟩

theorem env_semScc_xMono (M : Module) (Γext : Env) : EnvXMono (Env.semScc M Γext) := by
  let S := Env.semScc M Γext
  let H : Env := fun f as bs xs m P E =>
    ∀ E' : XPost, (∀ g cs ys m', E g cs ys m' → E' g cs ys m') → S f as bs xs m P E'
  have hHS : Env.le H S := fun _ _ _ _ _ _ _ h => h _ fun _ _ _ _ hx => hx
  have hpre : Env.le (Env.sccOp M Γext H) H := by
    intro f as bs xs m P E ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ E' hEE'
    have hwpS : Func.wp (Env.sccStep M S Γext) fn.body (ha ▸ xs) m (hr ▸ P) E :=
      wp_env_mono (env_sccStep_mono hHS (Env.le_refl Γext)) _ m hwp
    have hwpE' : Func.wp (Env.sccStep M S Γext) fn.body (ha ▸ xs) m (hr ▸ P) E' :=
      wp_mono (fun _ _ hq => hq) hEE' _ m hwpS
    exact Env.lfp_pre (sccOp_mono M Γext) f as bs xs m P E'
      ⟨hsig, fn, hmem, hnm, ha, hr, hwpE'⟩
  exact fun f as bs xs m P E E' hEE' hS => Env.lfp_le hpre f as bs xs m P E hS E' hEE'

theorem budgetEnv_semScc_mono_ext (BM : BudgetModule) {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    BudgetEnv.le (BudgetEnv.semScc BM Γ₁) (BudgetEnv.semScc BM Γ₂) := by
  refine BudgetEnv.lfp_mono (BudgetEnv.sccOp_mono BM Γ₂) fun G sb f as bs xs m Q X h => ?_
  rcases h with ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩
  exact ⟨bfn, hmem, hnm, ha, hr, hmax, hmin,
    wp_env_mono (BudgetEnv.sccStep_mono (Env.le_refl _) hle) _ m hwp⟩

theorem budgetEnv_semScc_xMono (BM : BudgetModule) (Γext : Env) (sb : Nat) :
    EnvXMono (BudgetEnv.semScc BM Γext sb) := by
  let S := BudgetEnv.semScc BM Γext
  let H : BudgetEnv := fun sb' f as bs xs m P E =>
    ∀ E' : XPost, (∀ g cs ys m', E g cs ys m' → E' g cs ys m') → S sb' f as bs xs m P E'
  have hHS : BudgetEnv.le H S := fun _ _ _ _ _ _ _ _ h => h _ fun _ _ _ _ hx => hx
  have hpre : BudgetEnv.le (BudgetEnv.sccOp BM Γext H) H := by
    intro sb' f as bs xs m P E ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ E' hEE'
    have hwpS : Func.wp (BudgetEnv.callSlot BM bfn (BudgetEnv.const Γext) S sb')
        bfn.toFn.body (ha ▸ xs) m (hr ▸ P) E :=
      wp_env_mono (BudgetEnv.sccStep_mono (hHS _) (Env.le_refl Γext)) _ m hwp
    have hwpE' : Func.wp (BudgetEnv.callSlot BM bfn (BudgetEnv.const Γext) S sb')
        bfn.toFn.body (ha ▸ xs) m (hr ▸ P) E' :=
      wp_mono (fun _ _ hq => hq) hEE' _ m hwpS
    exact BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono BM Γext) sb' f as bs xs m P E'
      ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwpE'⟩
  exact fun f as bs xs m P E E' hEE' hS => BudgetEnv.lfp_le hpre sb f as bs xs m P E hS E' hEE'

theorem chunk_sem_mono {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) (c : Chunk T lt exits nX) {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    Env.le (c.sem extSigs Γ₁) (c.sem extSigs Γ₂) := by
  cases c with
  | acyc cc =>
    intro f as bs xs m Q X h
    exact env_sccStep_mono (env_semScc_mono_ext _ hle) hle f as bs xs m Q X h
  | recBudgetSCC _ bfs _ maxB expB _ =>
    intro f as bs xs m Q X h
    exact BudgetEnv.sccStep_mono
      (fun g a b x m' P E hg => budgetEnv_semScc_mono_ext _ hle _ g a b x m' P E hg)
      hle f as bs xs m Q X h

theorem chunk_sem_xMono {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) (c : Chunk T lt exits nX) {Γ₀ : Env} (hxm : EnvXMono Γ₀) :
    EnvXMono (c.sem extSigs Γ₀) := by
  cases c with
  | acyc cc =>
    intro f as bs xs m P E E' hEE' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, env_semScc_xMono _ Γ₀ f as bs xs m P E E' hEE' h1⟩
    · exact Or.inr ⟨he, hxm f as bs xs m P E E' hEE' h2⟩
  | recBudgetSCC _ bfs _ maxB expB _ =>
    intro f as bs xs m P E E' hEE' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, budgetEnv_semScc_xMono _ Γ₀ _ f as bs xs m P E E' hEE' h1⟩
    · exact Or.inr ⟨he, hxm f as bs xs m P E E' hEE' h2⟩

theorem chunkTables_sem_mono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    Env.le (c.sem extSigs Γ₁) (c.sem extSigs Γ₂) := by
  cases c with
  | legacy lc _ => exact chunk_sem_mono extSigs lc hle
  | acyc cc =>
    intro f as bs xs m Q X h
    exact env_sccStep_mono (env_semScc_mono_ext _ hle) hle f as bs xs m Q X h
  | recBudgetSCC _ bfs _ maxB expB _ =>
    intro f as bs xs m Q X h
    exact BudgetEnv.sccStep_mono
      (fun g a b x m' P E hg => budgetEnv_semScc_mono_ext _ hle _ g a b x m' P E hg)
      hle f as bs xs m Q X h

theorem chunkTables_sem_xMono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) {Γ₀ : Env} (hxm : EnvXMono Γ₀) :
    EnvXMono (c.sem extSigs Γ₀) := by
  cases c with
  | legacy lc _ => exact chunk_sem_xMono extSigs lc hxm
  | acyc cc =>
    intro f as bs xs m P E E' hEE' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, env_semScc_xMono _ Γ₀ f as bs xs m P E E' hEE' h1⟩
    · exact Or.inr ⟨he, hxm f as bs xs m P E E' hEE' h2⟩
  | recBudgetSCC _ bfs _ maxB expB _ =>
    intro f as bs xs m P E E' hEE' h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, budgetEnv_semScc_xMono _ Γ₀ _ f as bs xs m P E E' hEE' h1⟩
    · exact Or.inr ⟨he, hxm f as bs xs m P E E' hEE' h2⟩

theorem semChunksTables_mono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₁ Γ₂ : Env}, Env.le Γ₁ Γ₂ →
      Env.le (semChunksTables extSigs Γ₁ cs) (semChunksTables extSigs Γ₂ cs)
  | [], _, _, _, hle => hle
  | c :: cs, extSigs, _, _, hle =>
    semChunksTables_mono cs (c.fns.map Fn.sig ++ extSigs) (chunkTables_sem_mono extSigs c hle)

theorem semChunksTables_xMono {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₀ : Env}, EnvXMono Γ₀ → EnvXMono (semChunksTables extSigs Γ₀ cs)
  | [], _, _, hxm => hxm
  | c :: cs, extSigs, _, hxm =>
    semChunksTables_xMono cs (c.fns.map Fn.sig ++ extSigs) (chunkTables_sem_xMono extSigs c hxm)

/-- Monotonicity of `LinkedCertSccTables.sem` in the lower-layer environment `Γ₀` (`<= std3`). -/
theorem linkedCertSccTables_sem_mono {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂) :
    Env.le (cert.sem Γ₁) (cert.sem Γ₂) :=
  semChunksTables_mono cert.chunks extSigs hle

/-- Exit-postcondition monotonicity of `LinkedCertSccTables.sem` for any `EnvXMono Γ₀`. -/
theorem linkedCertSccTables_sem_xMono {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    {Γ₀ : Env} (hxm : EnvXMono Γ₀) :
    EnvXMono (cert.sem Γ₀) :=
  semChunksTables_xMono cert.chunks extSigs hxm

/-! ## 2. Syntactic `noCallInd` & Callee-Scoped `wpRoInd` Transfer -/

mutual
/-- Boolean check that an `Expr` contains zero `.callInd` instructions. -/
@[expose] def exprNoCallInd {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => exprNoCallInd (k (Tup.units _))
  | .roAddr _ k => exprNoCallInd (k ())
  | .fnAddr _ k => exprNoCallInd (k ())
  | .load _ _ k => exprNoCallInd (k ())
  | .store _ _ k => exprNoCallInd k
  | .call _ _ k _ => exprNoCallInd (k (Tup.units _))
  | .callTable _ _ _ k => exprNoCallInd (k (Tup.units _))
  | .callInd _ _ _ => false
  | .stackalloc _ _ body k => exprNoCallInd (body () ()) && exprNoCallInd (k (Tup.units _))
  | .jnz _ t e => exprNoCallInd t && exprNoCallInd e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => blocksNoCallInd (bodies (Tup.units _)) && exprNoCallInd (k (Tup.units _))

@[expose] def blocksNoCallInd {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => exprNoCallInd (b (Tup.units _)) && blocksNoCallInd bs
end

/-- Boolean check that a `Fn` contains zero `.callInd` instructions. -/
@[expose] def fnNoCallInd (f : Fn) : Bool :=
  exprNoCallInd (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))

mutual
private theorem wpRoInd_callsOk_conseq_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (hΓ : ∀ g as bs, (g, as, bs) ∈ allowed →
      ∀ xs m P E, Γ₁ g as bs xs m P E → Γ₂ g as bs xs m P E) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → e₂.callsOk allowed exits →
      (exprNoCallInd e₂ = false →
        ∀ p as bs xs m P E, Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E) →
      ∀ {Q : Post rs} {X : XPost} (m : Mem 64),
        wpRoInd ro Γ₁ Ψ₁ Q X e₁ m → wpRoInd ro Γ₂ Ψ₂ Q X e₁ m := by
  intro G D e₁ e₂ hwf hc hΨ
  cases hwf with
  | let_ _ hk =>
    intro Q X m h
    dsimp only [wpRoInd] at h ⊢
    exact Op.wp_mono (fun r => wpRoInd_callsOk_conseq_aux hΓ (hk r (Tup.units _)) hc hΨ m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩
    exact ⟨p, hp, wpRoInd_callsOk_conseq_aux hΓ (hk p ()) hc hΨ m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩
    exact ⟨p, hp, wpRoInd_callsOk_conseq_aux hΓ (hk p ()) hc hΨ m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩
    exact ⟨v, hv, wpRoInd_callsOk_conseq_aux hΓ (hk v ()) hc hΨ m h⟩
  | store _ _ hk =>
    intro Q X m ⟨hok, h⟩
    exact ⟨hok, wpRoInd_callsOk_conseq_aux hΓ hk hc hΨ _ h⟩
  | call f _ hk =>
    intro Q X m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΓ f _ _ hc.1 _ m P E hG,
      fun r m' hr => wpRoInd_callsOk_conseq_aux hΓ (hk r (Tup.units _)) hc.2 hΨ m' (hP r m' hr), hE⟩
  | callTable tbl _ _ hk =>
    intro Q X m ⟨f, hf, P, E, hG, hP, hE⟩
    exact ⟨f, hf, P, E, hΓ f _ _ (hc.1 f (List.mem_of_getElem? hf)) _ m P E hG,
      fun r m' hr => wpRoInd_callsOk_conseq_aux hΓ (hk r (Tup.units _)) hc.2 hΨ m' (hP r m' hr), hE⟩
  | callInd _ _ hk =>
    intro Q X m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΨ rfl _ _ _ _ m P E hG,
      fun r m' hr => wpRoInd_callsOk_conseq_aux hΓ (hk r (Tup.units _)) hc
        (fun _ => hΨ rfl) m' (hP r m' hr), hE⟩
  | @stackalloc _ _ _ _ _ _ body₂ _ k₂ hbody hk =>
    intro Q X m ⟨hok, h⟩
    have hΨb : exprNoCallInd (body₂ () ()) = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨ (by dsimp only [exprNoCallInd]; rw [hf, Bool.false_and])
    have hΨk : exprNoCallInd (k₂ (Tup.units _)) = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨ (by dsimp only [exprNoCallInd]; rw [hf, Bool.and_false])
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    exact wpRoInd_callsOk_conseq_aux hΓ (hbody p () done ()) hc.1 hΨb m_all
      (h p bs hal hlen hdisj m_all hm done fun res m_out ⟨m', hm', hk'⟩ =>
        hdone res m_out ⟨m', hm',
          wpRoInd_callsOk_conseq_aux hΓ (hk res (Tup.units _)) hc.2 hΨk m' hk'⟩)
  | @jnz _ _ _ _ _ t₂ _ e₂ _ ht he =>
    intro Q X m ⟨h1, h2⟩
    have hΨt : exprNoCallInd t₂ = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨ (by dsimp only [exprNoCallInd]; rw [hf, Bool.false_and])
    have hΨe : exprNoCallInd e₂ = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨ (by dsimp only [exprNoCallInd]; rw [hf, Bool.and_false])
    exact ⟨fun c => wpRoInd_callsOk_conseq_aux hΓ ht hc.1 hΨt m (h1 c),
      fun c => wpRoInd_callsOk_conseq_aux hΓ he hc.2 hΨe m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ bs₂ _ k₂ hbs hk =>
    intro Q X m h Js hcl
    have hΨb : blocksNoCallInd (bs₂ (Tup.units _)) = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨ (by dsimp only [exprNoCallInd]; rw [hf, Bool.false_and])
    have hΨk : exprNoCallInd (k₂ (Tup.units _)) = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨ (by dsimp only [exprNoCallInd]; rw [hf, Bool.and_false])
    refine wpRoInd_callsOk_conseq_aux hΓ (hk Js (Tup.units _)) hc.2 hΨk m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢
    intro _ i xs m' hb
    exact hcl i xs m' (wpRoInd_callsOk_blocks_aux hΓ (hbs Js (Tup.units _)) hc.1 hΨb i xs m' hb)

private theorem wpRoInd_callsOk_blocks_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (hΓ : ∀ g as bs, (g, as, bs) ∈ allowed →
      ∀ xs m P E, Γ₁ g as bs xs m P E → Γ₂ g as bs xs m P E) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → bs₂.callsOk allowed exits →
      (blocksNoCallInd bs₂ = false →
        ∀ p as bs xs m P E, Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E) →
      ∀ {Q : Post rs} {X : XPost} {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64),
        wpRoInd ro Γ₁ Ψ₁ Q X (Blocks.get bs₁ i xs) m →
        wpRoInd ro Γ₂ Ψ₂ Q X (Blocks.get bs₁ i xs) m := by
  intro G D sig bs₁ bs₂ hwfb hcb hΨb
  cases hwfb with
  | nil => intro _ _ _ i; cases i
  | @cons _ _ _ _ _ b₂ _ bs₂' hb hbs =>
    intro Q X ts i xs m h
    have hΨ1 : exprNoCallInd (b₂ (Tup.units _)) = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨb (by dsimp only [blocksNoCallInd]; rw [hf, Bool.false_and])
    have hΨ2 : blocksNoCallInd bs₂' = false → ∀ p as bs xs m P E,
        Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E := fun hf =>
      hΨb (by dsimp only [blocksNoCallInd]; rw [hf, Bool.and_false])
    cases i with
    | here => exact wpRoInd_callsOk_conseq_aux hΓ (hb xs (Tup.units _)) hcb.1 hΨ1 m h
    | there i' => exact wpRoInd_callsOk_blocks_aux hΓ hbs hcb.2 hΨ2 i' xs m h
end

/-- Callee-scoped consequence rule for `Func.wpRoInd` using `fn.Wf`, `fn.callsOk`, and optional
`fnNoCallInd`. -/
theorem func_wpRoInd_callsOk_conseq {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {allowed : List SigEntry} {exits : List Sym} {fn : Fn}
    (hwf : fn.Wf) (hc : fn.callsOk allowed exits)
    (hΓ : ∀ g as bs, (g, as, bs) ∈ allowed →
      ∀ xs m P E, Γ₁ g as bs xs m P E → Γ₂ g as bs xs m P E)
    (hΨ : fnNoCallInd fn = false →
      ∀ p as bs xs m P E, Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wpRoInd ro Γ₁ Ψ₁ fn.body xs m Q X) :
    Func.wpRoInd ro Γ₂ Ψ₂ fn.body xs m Q X :=
  wpRoInd_callsOk_conseq_aux hΓ (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hc hΨ m hwp

/-! ## 3. Acyclic Forward-WP Environment Fold (`extendFnEnv`, `foldFnEnv`, `extendSemEnv`) -/

/-- Extend `Γ` with the exact `XFree` `Func.wpRoInd` semantics of `f` under `(ro, Ψ)`. -/
@[expose] def extendFnEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env) (f : Fn) : Env :=
  fun g as bs xs m P _ =>
    if g = f.name then
      ∃ (ha : as = f.as) (hr : bs = f.rs),
        Func.wpRoInd ro Γ Ψ f.body (ha ▸ xs) m (hr ▸ P) (fun _ _ _ _ => False)
    else
      Γ g as bs xs m P (fun _ _ _ _ => False)

/-- Fold `extendFnEnv ro Ψ` across a topologically ordered acyclic list of functions `fns`. -/
@[expose] def foldFnEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γ₀ : Env) : List Fn → Env
  | [] => fun g as bs xs m P _ => Γ₀ g as bs xs m P (fun _ _ _ _ => False)
  | f :: fs => foldFnEnv ro Ψ (extendFnEnv ro Ψ Γ₀ f) fs

/-- Extend `Γprev` on `names` using a compiled SCC semantics `sem : Env → Env` (made `XFree`). -/
@[expose] def extendSemEnv (names : List Sym) (sem : Env → Env) (Γprev : Env) : Env :=
  fun g as bs xs m P _ =>
    if g ∈ names then
      sem Γprev g as bs xs m P (fun _ _ _ _ => False)
    else
      Γprev g as bs xs m P (fun _ _ _ _ => False)

theorem extendFnEnv_xFree (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env) (f : Fn) :
    EnvXFree (extendFnEnv ro Ψ Γ f) :=
  fun _ _ _ _ _ _ _ _ h => h

theorem foldFnEnv_xFree (ro : RoState) (Ψ : CodeSpecEnv) (Γ₀ : Env) :
    ∀ fns, EnvXFree (foldFnEnv ro Ψ Γ₀ fns)
  | [] => fun _ _ _ _ _ _ _ _ h => h
  | f :: fs => foldFnEnv_xFree ro Ψ (extendFnEnv ro Ψ Γ₀ f) fs

theorem extendSemEnv_xFree (names : List Sym) (sem : Env → Env) (Γprev : Env) :
    EnvXFree (extendSemEnv names sem Γprev) :=
  fun _ _ _ _ _ _ _ _ h => h

theorem foldFnEnv_cons (ro : RoState) (Ψ : CodeSpecEnv) (Γ₀ : Env) (f : Fn) (fs : List Fn) :
    foldFnEnv ro Ψ Γ₀ (f :: fs) = foldFnEnv ro Ψ (extendFnEnv ro Ψ Γ₀ f) fs := rfl

theorem foldFnEnv_append (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env} (hx0 : EnvXFree Γ₀) :
    ∀ (xs ys : List Fn),
      foldFnEnv ro Ψ Γ₀ (xs ++ ys) = foldFnEnv ro Ψ (foldFnEnv ro Ψ Γ₀ xs) ys
  | [], [] => by
    funext g as bs xs m P E; rfl
  | [], y :: ys => by
    dsimp only [List.nil_append, foldFnEnv]
    congr 1
    funext g as bs xs m P E
    dsimp only [extendFnEnv]
    by_cases h : g = y.name
    · simp only [h, ↓reduceIte]
      apply propext
      constructor
      · rintro ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro)
          (fun g a b x m' P' E' hg => hx0 g a b x m' P' E' _ hg)
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
      · rintro ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro)
          (fun g a b x m' P' E' hg => hx0 g a b x m' P' _ E' hg)
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · simp only [h, ↓reduceIte]
  | x :: xs, ys =>
    foldFnEnv_append ro Ψ (extendFnEnv_xFree ro Ψ Γ₀ x) xs ys

/-- Domain invariant: `Γ` is identically `False` outside `dom`. -/
@[expose] def EnvDomSub (Γ : Env) (dom : List Sym) : Prop :=
  ∀ g as bs xs m P E, Γ g as bs xs m P E → g ∈ dom

theorem envDomSub_bot : EnvDomSub (fun _ _ _ _ _ _ _ => False) [] :=
  fun _ _ _ _ _ _ _ h => False.elim h

theorem envDomSub_extendFn {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {dom : List Sym}
    {f : Fn} (hdom : EnvDomSub Γ dom) :
    EnvDomSub (extendFnEnv ro Ψ Γ f) (f.name :: dom) := by
  intro g as bs xs m P E h
  dsimp only [extendFnEnv] at h
  by_cases hg : g = f.name
  · subst hg; exact List.mem_cons_self
  · rw [ite_eq_right hg] at h
    exact List.mem_cons_of_mem _ (hdom g as bs xs m P _ h)

theorem envDomSub_foldFn {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ : Env} {dom : List Sym}, EnvDomSub Γ dom →
      EnvDomSub (foldFnEnv ro Ψ Γ fns) (fns.map Fn.name ++ dom)
  | [], _, _, hdom => fun g as bs xs m P E h => hdom g as bs xs m P _ h
  | f :: fs, Γ, dom, hdom => by
    intro g as bs xs m P E h
    have h1 := envDomSub_foldFn (fns := fs) (envDomSub_extendFn (ro := ro) (Ψ := Ψ) (f := f) hdom)
      g as bs xs m P E h
    simp only [List.mem_append, List.mem_cons, List.map_cons] at h1 ⊢
    rcases h1 with hfs | rfl | hd
    · exact Or.inl (Or.inr hfs)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hd

theorem envDomSub_extendSem {names dom : List Sym} {sem : Env → Env} {Γprev : Env}
    (hdom : EnvDomSub Γprev dom) :
    EnvDomSub (extendSemEnv names sem Γprev) (names ++ dom) := by
  intro g as bs xs m P E h
  dsimp only [extendSemEnv] at h
  by_cases hg : g ∈ names
  · exact List.mem_append_left _ hg
  · rw [ite_eq_right hg] at h
    exact List.mem_append_right _ (hdom g as bs xs m P _ h)

theorem extendFnEnv_eq_of_ne {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} (hne : g ≠ f.name) {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {P : Post bs} {E : XPost} :
    extendFnEnv ro Ψ Γ f g as bs xs m P E ↔ Γ g as bs xs m P (fun _ _ _ _ => False) := by
  simp only [extendFnEnv, ite_eq_right hne]

theorem foldFnEnv_eq_of_not_mem {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ : Env} {g : Sym}, g ∉ fns.map Fn.name →
      ∀ {as bs xs m P E},
        foldFnEnv ro Ψ Γ fns g as bs xs m P E ↔ Γ g as bs xs m P (fun _ _ _ _ => False)
  | [], _, _, _, _, _, _, _, _, _ => Iff.rfl
  | f :: fs, Γ, g, hnot, as, bs, xs, m, P, E => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rw [foldFnEnv, foldFnEnv_eq_of_not_mem hnot.2, extendFnEnv_eq_of_ne hnot.1]

theorem extendFnEnv_le_of_not_mem {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {dom : List Sym}
    {f : Fn} (hx : EnvXFree Γ) (hdom : EnvDomSub Γ dom) (hnot : f.name ∉ dom) :
    Env.le Γ (extendFnEnv ro Ψ Γ f) := by
  intro g as bs xs m P E hΓ
  have hne : g ≠ f.name := fun heq => hnot (heq ▸ hdom g as bs xs m P E hΓ)
  exact (extendFnEnv_eq_of_ne hne).mpr (hx g as bs xs m P E _ hΓ)

theorem foldFnEnv_le {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ : Env} {dom : List Sym},
      EnvXFree Γ → EnvDomSub Γ dom →
      (fns.map Fn.name).Nodup → (∀ nm ∈ fns.map Fn.name, nm ∉ dom) →
      Env.le Γ (foldFnEnv ro Ψ Γ fns)
  | [], _, _, hx, _, _, _ => fun g as bs xs m P E h => hx g as bs xs m P E _ h
  | f :: fs, Γ, dom, hx, hdom, hnd, hdisj => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot : f.name ∉ dom := hdisj f.name List.mem_cons_self
    have h1 : Env.le Γ (extendFnEnv ro Ψ Γ f) := extendFnEnv_le_of_not_mem hx hdom hnot
    have h2 : Env.le (extendFnEnv ro Ψ Γ f) (foldFnEnv ro Ψ (extendFnEnv ro Ψ Γ f) fs) :=
      foldFnEnv_le (extendFnEnv_xFree ro Ψ Γ f) (envDomSub_extendFn hdom) hnd.2
        (fun nm hnm hmem => by
          rcases List.mem_cons.mp hmem with rfl | hmd
          · exact hnd.1 hnm
          · exact hdisj nm (List.mem_cons_of_mem _ hnm) hmd)
    exact fun g as bs xs m P E h => h2 g as bs xs m P E (h1 g as bs xs m P E h)

theorem extendSemEnv_le {names dom : List Sym} {sem : Env → Env} {Γprev : Env}
    (hx : EnvXFree Γprev) (hdom : EnvDomSub Γprev dom) (hdisj : ∀ nm ∈ names, nm ∉ dom) :
    Env.le Γprev (extendSemEnv names sem Γprev) := by
  intro g as bs xs m P E hΓ
  have hnot : g ∉ names := fun hm => hdisj g hm (hdom g as bs xs m P E hΓ)
  dsimp only [extendSemEnv]
  rw [ite_eq_right hnot]
  exact hx g as bs xs m P E _ hΓ

/-- Every function `f ∈ fns` in a `Nodup` disjoint `foldFnEnv` satisfies `Func.wpRoInd` under the
resulting environment `foldFnEnv ro Ψ Γ₀ fns`! -/
theorem foldFnEnv_wp {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ₀ : Env} {dom : List Sym},
      EnvXFree Γ₀ → EnvDomSub Γ₀ dom →
      (fns.map Fn.name).Nodup → (∀ nm ∈ fns.map Fn.name, nm ∉ dom) →
      ∀ f ∈ fns, ∀ xs m P E,
        foldFnEnv ro Ψ Γ₀ fns f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ fns) Ψ f.body xs m P E
  | [], _, _, _, _, _, _, _, hf => nomatch hf
  | f0 :: fs, Γ₀, dom, hx, hdom, hnd, hdisj, f, hf => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot0 : f0.name ∉ dom := hdisj f0.name List.mem_cons_self
    have hdisjFs : ∀ nm ∈ fs.map Fn.name, nm ∉ f0.name :: dom := fun nm hnm hm => by
      rcases List.mem_cons.mp hm with rfl | hd
      · exact hnd.1 hnm
      · exact hdisj nm (List.mem_cons_of_mem _ hnm) hd
    rcases List.mem_cons.mp hf with rfl | hfs
    · intro xs m P E hF
      rw [foldFnEnv, foldFnEnv_eq_of_not_mem hnd.1] at hF
      dsimp only [extendFnEnv] at hF
      rw [ite_eq_left rfl] at hF
      rcases hF with ⟨ha, hr, hwp⟩
      have hle1 : Env.le Γ₀ (extendFnEnv ro Ψ Γ₀ f) :=
        extendFnEnv_le_of_not_mem hx hdom hnot0
      have hle2 : Env.le (extendFnEnv ro Ψ Γ₀ f) (foldFnEnv ro Ψ (extendFnEnv ro Ψ Γ₀ f) fs) :=
        foldFnEnv_le (extendFnEnv_xFree ro Ψ Γ₀ f) (envDomSub_extendFn hdom) hnd.2 hdisjFs
      have hle : Env.le Γ₀ (foldFnEnv ro Ψ (extendFnEnv ro Ψ Γ₀ f) fs) :=
        fun g a b x m' Q' X' hg => hle2 g a b x m' Q' X' (hle1 g a b x m' Q' X' hg)
      exact wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hFalse => False.elim hFalse) _ m hwp
    · exact foldFnEnv_wp (extendFnEnv_xFree ro Ψ Γ₀ f0) (envDomSub_extendFn hdom)
        hnd.2 hdisjFs f hfs

/-- Direct backward introduction into `foldFnEnv`: if `fns = pre ++ f :: post`, `f.name` does not
appear in `post`, and `Func.wpRoInd` holds under `foldFnEnv ro Ψ Γ₀ pre`, then `f` enters
`foldFnEnv ro Ψ Γ₀ fns`! -/
theorem foldFnEnv_intro_split {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hx0 : EnvXFree Γ₀)
    {pre post : List Fn} {f : Fn} (hnotPost : f.name ∉ post.map Fn.name)
    {xs : Tup Val f.as} {m : Mem 64} {P : Post f.rs} {E : XPost}
    (hwp : Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ pre) Ψ f.body xs m P (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ Γ₀ (pre ++ f :: post) f.name f.as f.rs xs m P E := by
  rw [foldFnEnv_append ro Ψ hx0, foldFnEnv, foldFnEnv_eq_of_not_mem hnotPost]
  dsimp only [extendFnEnv]
  rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, hwp⟩

/-- Lift a `Func.wpRoInd` spec proof on `f ∈ pre ++ f :: post` directly into `Env.Has`. -/
theorem foldFnEnv_has_of_wpRoInd_split {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hx0 : EnvXFree Γ₀)
    {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hnotPost : f.name ∉ post.map Fn.name)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ pre) Ψ f.body xs m Q (fun _ _ _ _ => False))
    (hxf : S.XFree) :
    (foldFnEnv ro Ψ Γ₀ (pre ++ f :: post)).Has f.name S :=
  fun xs m Q _ hs =>
    foldFnEnv_intro_split hx0 hnotPost (hwp xs m Q (hxf xs m Q _ (fun _ _ _ _ => False) hs))

/-- Lift any plain `Func.wp` derivation into `Func.wpRoInd` for any `(ro, Ψ)`. -/
theorem func_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as rs : List Ty}
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

/-- Lift a standard `Func.wp` spec proof on `f ∈ pre ++ f :: post` directly into `Env.Has`. -/
theorem foldFnEnv_has_of_funcWp_split {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hx0 : EnvXFree Γ₀)
    {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hnotPost : f.name ∉ post.map Fn.name)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro Ψ Γ₀ pre) f.body xs m Q (fun _ _ _ _ => False))
    (hxf : S.XFree) :
    (foldFnEnv ro Ψ Γ₀ (pre ++ f :: post)).Has f.name S :=
  foldFnEnv_has_of_wpRoInd_split hx0 hnotPost
    (fun xs m Q hs => func_wp_to_wpRoInd (hwp xs m Q hs)) hxf

/-- Lift a `Func.wp` spec proof formulated against the *full* `foldFnEnv ro Ψ Γ₀ fns` into
`Env.Has` whenever `f` only calls functions in `pre` (or externs disjoint from `f :: post`). -/
theorem foldFnEnv_has_of_full_funcWp {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hx0 : EnvXFree Γ₀)
    {pre post : List Fn} {f : Fn} {extSigs : List (Sym × List Ty × List Ty)} {S : Spec f.as f.rs}
    (hnotPost : f.name ∉ post.map Fn.name)
    (hPreDisj : ∀ nm ∈ pre.map Fn.name, nm ∉ (f :: post).map Fn.name)
    (hExtDisj : ∀ sig ∈ extSigs, sig.1 ∉ (f :: post).map Fn.name)
    (hwf : f.Wf)
    (hcalls : f.callsOk (pre.map Fn.sig ++ extSigs) [])
    (hnoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro Ψ Γ₀ (pre ++ f :: post)) f.body xs m Q (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ Γ₀ (pre ++ f :: post)).Has f.name S := by
  refine foldFnEnv_has_of_wpRoInd_split hx0 hnotPost (fun xs m Q hs => ?_) hxf
  refine func_wpRoInd_callsOk_conseq (Ψ₁ := Ψ) (Ψ₂ := Ψ) hwf hcalls ?_
    (fun h => by rw [hnoInd] at h; cases h) (func_wp_to_wpRoInd (Ψ := Ψ) (hwp xs m Q hs))
  intro g a b hmem x m' P' E' hG
  have hnin : g ∉ (f :: post).map Fn.name := by
    rcases List.mem_append.mp hmem with hpr | hex
    · obtain ⟨fn0, hfn0, hsig⟩ := List.mem_map.mp hpr
      have hgn : g = fn0.name := (Prod.mk.inj hsig).1.symm; subst hgn
      exact hPreDisj fn0.name (List.mem_map_of_mem hfn0)
    · exact hExtDisj (g, a, b) hex
  rw [foldFnEnv_append ro Ψ hx0, foldFnEnv_eq_of_not_mem hnin] at hG
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ hG

/-! ## 4. SWAR `popcnt64` Equivalence (`lk_sf_popcnt64_swar` ↔ `OpCode.popcnt 64`) -/

private theorem cpopNatRec_gen_sf (x : BitVec 64) :
    ∀ k acc, x.cpopNatRec k acc = x.cpopNatRec k 0 + acc
  | 0, _ => by simp [BitVec.cpopNatRec]
  | k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    rw [cpopNatRec_gen_sf x k (acc + _), cpopNatRec_gen_sf x k (0 + _)]
    omega

private theorem cpopNatRec_le_gen_sf (x : BitVec 64) :
    ∀ k acc, x.cpopNatRec k acc ≤ k + acc
  | 0, _ => by simp [BitVec.cpopNatRec]
  | k + 1, acc => by
    simp only [BitVec.cpopNatRec]
    have h1 := cpopNatRec_le_gen_sf x k (acc + (x.getLsbD k).toNat)
    have h2 : (x.getLsbD k).toNat ≤ 1 := by cases x.getLsbD k <;> decide
    omega

private theorem cpop64_toNat_eq_rec_sf (x : BitVec 64) :
    x.cpop.toNat = x.cpopNatRec 64 0 := by
  dsimp only [BitVec.cpop]
  have hle := cpopNatRec_le_gen_sf x 64 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem popcntAux_eq_cpopNatRec_sf (x : BitVec 64) :
    ∀ k ≤ 64, (FastInterp.popcntAux k (UInt64.ofBitVec x)).toNat = x.cpopNatRec k 0
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [FastInterp.popcntAux, BitVec.cpopNatRec]
    rw [cpopNatRec_gen_sf x k _]
    have hlo : ((UInt64.ofBitVec x) &&& (1 : UInt64)).toNat = (x.getLsbD 0).toNat := by
      cases h0 : x.getLsbD 0 <;> (dsimp only [Bool.toNat]; wnf_omega)
    have hrec_shr : ∀ m, (x >>> 1).cpopNatRec m 0 + (x.getLsbD 0).toNat =
        x.cpopNatRec (m + 1) 0 := by
      intro m; induction m with
      | zero => simp [BitVec.cpopNatRec]
      | succ m ih =>
        conv => rhs; rw [BitVec.cpopNatRec, cpopNatRec_gen_sf x (m + 1) _]
        rw [← ih]; conv => lhs; rw [BitVec.cpopNatRec, cpopNatRec_gen_sf (x >>> 1) m _]
        rw [BitVec.getLsbD_ushiftRight, Nat.add_comm 1 m]; omega
    have hshr : (UInt64.ofBitVec x) >>> (1 : UInt64) = UInt64.ofBitVec (x >>> 1) := rfl
    have hle : (FastInterp.popcntAux k (UInt64.ofBitVec (x >>> 1))).toNat ≤ k := by
      rw [popcntAux_eq_cpopNatRec_sf (x >>> 1) k (by omega)]
      simpa using cpopNatRec_le_gen_sf (x >>> 1) k 0
    have : (x.getLsbD 0).toNat ≤ 1 := by cases x.getLsbD 0 <;> decide
    rw [hshr, UInt64.toNat_add, hlo, Nat.mod_eq_of_lt (by omega),
        popcntAux_eq_cpopNatRec_sf (x >>> 1) k (by omega)]
    have hr := hrec_shr k
    rw [BitVec.cpopNatRec, cpopNatRec_gen_sf x k (0 + (x.getLsbD k).toNat)] at hr; omega

/-- Bit-exact 64-bit SWAR popcount identity matching `lk_sf_popcnt64_swarBody` and
`OpCode.popcnt 64` (`BitVec.cpop`, `<= std3`). -/
theorem lk_sf_popcnt64_swar_val_eq_cpop (x : BitVec 64) :
    let x1 := x - ((x >>> 1#64) &&& 0x5555555555555555#64)
    let x2 := (x1 &&& 0x3333333333333333#64) + ((x1 >>> 2#64) &&& 0x3333333333333333#64)
    let x3 := (x2 + (x2 >>> 4#64)) &&& 0x0F0F0F0F0F0F0F0F#64
    ((x3 * 0x0101010101010101#64) >>> 56#64) = x.cpop := by
  dsimp only
  have hfi := FastInterp.popcnt64_eq_popcntAux (n := 64) (by decide) (Nat.le_refl 64) x
  have henc : FastInterp.enc (.bits 64) x = UInt64.ofBitVec x :=
    UInt64.toNat.inj (by rw [FastInterp.enc_bits_toNat (Nat.le_refl 64), UInt64.toNat_ofBitVec])
  have hand_all : ∀ u : UInt64, u &&& FastInterp.mask64 64 = u := fun u => by
    unfold FastInterp.mask64; wnf_bv
  rw [henc, hand_all] at hfi
  have htoNat := congrArg UInt64.toNat hfi
  rw [popcntAux_eq_cpopNatRec_sf x 64 (Nat.le_refl 64), ← cpop64_toNat_eq_rec_sf x] at htoNat
  exact BitVec.eq_of_toNat_eq htoNat

/-- Exact specification of `lk_sf_popcnt64_swar`: computes `BitVec.cpop` with zero memory effects.
-/
@[expose] def lkSfPopcnt64SwarSpec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (x.cpop, ()) m

theorem lk_sf_popcnt64_swar_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkSfPopcnt64SwarSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_popcnt64_swar.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  dsimp only [lk_sf_popcnt64_swar, lk_sf_popcnt64_swarBody, lkSfPopcnt64SwarSpec, Func.wpRoInd,
    wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64] at hQ ⊢
  have hsh : ∀ (a : BitVec 64) (k : BitVec 64), k.toNat < 64 →
      a >>> (k.toNat % 64) = a >>> k := fun a k hk => by
    rw [Nat.mod_eq_of_lt hk]; rfl
  simp only [hsh _ 1#64 (by decide), hsh _ 2#64 (by decide), hsh _ 4#64 (by decide),
    hsh _ 56#64 (by decide)]
  simpa only [lk_sf_popcnt64_swar_val_eq_cpop x] using hQ

private theorem sfReplacePopcnt64Code_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hPop : Γ.Has "lk_sf_popcnt64_swar" lkSfPopcnt64SwarSpec)
    {rs sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg Val) sig)
    (k : Tup Val ts → Expr Val Cont rs)
    (ih : ∀ r Q X m, wpRoInd ro Γ Ψ Q X (k r) m →
      wpRoInd ro Γ Ψ Q X (sfReplacePopcnt64Expr (k r)) m)
    {Q : Post rs} {X : XPost} (m : Mem 64)
    (h : wpRoInd ro Γ Ψ Q X (.let_ ⟨code, args⟩ k) m) :
    wpRoInd ro Γ Ψ Q X
      (sfReplacePopcnt64Code code args (fun r => sfReplacePopcnt64Expr (k r))) m := by
  cases code with
  | popcnt n =>
    dsimp only [sfReplacePopcnt64Code]
    by_cases hn : n = 64
    · subst hn
      simp only [↓reduceDIte]
      dsimp only [wpRoInd, Op.wp, OpCode.wp] at h ⊢
      refine ⟨fun r m' => r = ((vals args).1.cpop, ()) ∧ m' = m, fun _ _ _ _ => False,
        hPop _ m _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hf => False.elim hf⟩
      rintro r m' ⟨rfl, hmeq⟩
      cases hmeq
      exact ih ((vals args).1.cpop, ()) Q X m h
    · simp only [hn, ↓reduceDIte]
      dsimp only [wpRoInd] at h ⊢
      exact Op.wp_mono (fun r => ih r Q X m) h
  | _ =>
    dsimp only [sfReplacePopcnt64Code, wpRoInd] at h ⊢
    exact Op.wp_mono (fun r => ih r Q X m) h

private theorem sfReplacePopcnt64Blocks_get {rs : List Ty} {sig : List (List Ty)} :
    ∀ (bs : Blocks Val Cont rs sig) {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts),
      Blocks.get (sfReplacePopcnt64Blocks bs) i xs =
        sfReplacePopcnt64Expr (Blocks.get bs i xs)
  | .cons _ _, _, .here, _ => rfl
  | .cons _ bs, _, .there i', xs => sfReplacePopcnt64Blocks_get bs i' xs

/-- `sfReplacePopcnt64Expr` preserves every `wpRoInd` derivation whenever `Γ` provides
`lk_sf_popcnt64_swar : lkSfPopcnt64SwarSpec` (`<= std3`). -/
theorem sfReplacePopcnt64Expr_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hPop : Γ.Has "lk_sf_popcnt64_swar" lkSfPopcnt64SwarSpec) {rs : List Ty}
    (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost} (m : Mem 64),
      wpRoInd ro Γ Ψ Q X e m → wpRoInd ro Γ Ψ Q X (sfReplacePopcnt64Expr e) m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X m h
    cases op with
    | mk code args =>
      exact sfReplacePopcnt64Code_wpRoInd hPop code args k (fun r _ _ m' => ih r m') m h
  | roAddr _ _ ih => intro _ _ m ⟨p, hp, h⟩; exact ⟨p, hp, ih p m h⟩
  | fnAddr _ _ ih => intro _ _ m ⟨p, hp, h⟩; exact ⟨p, hp, ih p m h⟩
  | load _ _ _ ih => intro _ _ m ⟨v, hv, h⟩; exact ⟨v, hv, ih v m h⟩
  | store _ _ _ ih => intro _ _ m ⟨hok, h⟩; exact ⟨hok, ih _ h⟩
  | call _ _ _ ih =>
    intro _ _ m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hG, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | callTable _ _ _ _ ih =>
    intro _ _ m ⟨f, hf, P, E, hG, hP, hE⟩
    exact ⟨f, hf, P, E, hG, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | callInd _ _ _ ih =>
    intro _ _ m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hG, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | stackalloc _ _ _ _ ihb ihk =>
    intro _ _ m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    exact ihb p done m_all (h p bs hal hlen hdisj m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
      hdone res m_out ⟨m', hm', ihk res m' hk⟩)
  | jnz _ _ _ iht ihe => intro _ _ m ⟨h1, h2⟩; exact ⟨fun c => iht m (h1 c), fun c => ihe m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | group _ _ ihb ihk =>
    intro _ _ m h Js hcl
    refine ihk Js m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢
    intro _ i xs m' hb
    exact hcl i xs m' (by
      rw [sfReplacePopcnt64Blocks_get]
      exact ihb Js i xs m' hb)

theorem sfReplacePopcnt64Fn_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hPop : Γ.Has "lk_sf_popcnt64_swar" lkSfPopcnt64SwarSpec) {f : Fn}
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : Func.wpRoInd ro Γ Ψ f.body xs m Q X) :
    Func.wpRoInd ro Γ Ψ (sfReplacePopcnt64Fn f).body xs m Q X :=
  sfReplacePopcnt64Expr_wpRoInd hPop _ m h

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfBotCodeSpec`. -/
@[expose] def sfBotCodeSpec : CodeSpecEnv :=
  fun _ _ _ _ _ _ _ => False

private def sfSwarFn (f : Fn) : Fn :=
  if f.name == "c0_slab_alloc" || f.name == "c0_slab_free" then sfReplacePopcnt64Fn f else f

private theorem lkSfRtLiveSwarMod_fns_eq :
    lkSfRtLiveSwarMod.fns = lk_sf_popcnt64_swar :: lkSfRtLive_fns.map sfSwarFn := rfl

private theorem foldFnEnv_map_swar_le (ro : RoState) (fs : List Fn) (Γ₁ Γ₂ : Env)
    (hx1 : EnvXFree Γ₁) (hx2 : EnvXFree Γ₂) (hle : Env.le Γ₁ Γ₂)
    (hPop : Γ₂.Has "lk_sf_popcnt64_swar" lkSfPopcnt64SwarSpec)
    (hne : ∀ f ∈ fs, f.name ≠ "lk_sf_popcnt64_swar") :
    Env.le (foldFnEnv ro sfBotCodeSpec Γ₁ fs)
      (foldFnEnv ro sfBotCodeSpec Γ₂ (fs.map sfSwarFn)) := by
  induction fs generalizing Γ₁ Γ₂ with
  | nil =>
    intro g as bs xs m P E h
    exact hle g as bs xs m P _ h
  | cons f rest ih =>
    have hfNe : f.name ≠ "lk_sf_popcnt64_swar" := hne f List.mem_cons_self
    have hsfNm : (sfSwarFn f).name = f.name := by dsimp only [sfSwarFn]; split <;> rfl
    have hle' : Env.le (extendFnEnv ro sfBotCodeSpec Γ₁ f)
        (extendFnEnv ro sfBotCodeSpec Γ₂ (sfSwarFn f)) := by
      intro g as bs xs m P E h
      dsimp only [extendFnEnv] at h ⊢
      rw [hsfNm]
      by_cases hg : g = f.name
      · rw [ite_eq_left hg] at h ⊢
        rcases h with ⟨ha, hr, hwp⟩
        have hwp2 : Func.wpRoInd ro Γ₂ sfBotCodeSpec f.body (ha ▸ xs) m (hr ▸ P)
            (fun _ _ _ _ => False) :=
          wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ hp => hp)
            (fun _ _ hq => hq) (fun _ _ _ _ hf => hf) _ m hwp
        by_cases hc : (f.name == "c0_slab_alloc" || f.name == "c0_slab_free") = true
        · have hsw : sfSwarFn f = sfReplacePopcnt64Fn f := by
            dsimp only [sfSwarFn]; rw [ite_eq_left hc]
          rw [hsw]; exact ⟨ha, hr, sfReplacePopcnt64Fn_wpRoInd hPop hwp2⟩
        · have hsw : sfSwarFn f = f := by dsimp only [sfSwarFn]; rw [ite_eq_right hc]
          rw [hsw]; exact ⟨ha, hr, hwp2⟩
      · rw [ite_eq_right hg] at h ⊢
        exact hle g as bs xs m P _ h
    have hPop' : (extendFnEnv ro sfBotCodeSpec Γ₂ (sfSwarFn f)).Has "lk_sf_popcnt64_swar"
        lkSfPopcnt64SwarSpec := by
      intro xs m Q X hs
      rw [extendFnEnv_eq_of_ne (by rw [hsfNm]; exact hfNe.symm)]
      exact hPop xs m Q _ hs
    exact ih (extendFnEnv ro sfBotCodeSpec Γ₁ f) (extendFnEnv ro sfBotCodeSpec Γ₂ (sfSwarFn f))
      (extendFnEnv_xFree ro sfBotCodeSpec Γ₁ f)
      (extendFnEnv_xFree ro sfBotCodeSpec Γ₂ (sfSwarFn f))
      hle' hPop' (fun g hg => hne g (List.mem_cons_of_mem _ hg))

/-- Pass 1 (`Plain`, `hooks == NULL`): Layer-1 forward-WP environment. -/
@[expose] def sfCanonΓL1 (L1Mod : Module) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) L1Mod.fns

/-- Exact layer-1 SWAR refinement: `sfCanonΓL1 lkSfRtLiveSwarMod ro` refines
`sfCanonΓL1 lkSfRtLiveMod ro` (`Env.le`) — so EVERY proof over `lkSfRtLiveMod` transfers to
`lkSfRtLiveSwarMod` with zero duplication! -/
theorem foldFnEnv_rtLive_le_swar (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 lkSfRtLiveSwarMod ro) := by
  dsimp only [sfCanonΓL1]
  have hPop0 : (extendFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False)
      lk_sf_popcnt64_swar).Has "lk_sf_popcnt64_swar" lkSfPopcnt64SwarSpec := by
    intro xs m Q X h
    dsimp only [extendFnEnv]
    have hnm : "lk_sf_popcnt64_swar" = lk_sf_popcnt64_swar.name := rfl
    rw [ite_eq_left hnm]
    exact ⟨rfl, rfl, lk_sf_popcnt64_swar_wp ro _ _ xs m Q _ h⟩
  have hne : ∀ f ∈ lkSfRtLive_fns, f.name ≠ "lk_sf_popcnt64_swar" := by
    have hchk1 : (lkSfRtLiveNames.take 280).all (fun s => s != "lk_sf_popcnt64_swar") = true := by
      t_kernel_rfl
    have hchk2 : (lkSfRtLiveNames.drop 280).all (fun s => s != "lk_sf_popcnt64_swar") = true := by
      t_kernel_rfl
    intro f hf
    have hmem : f.name ∈ lkSfRtLiveNames :=
      List.contains_iff_mem.mp (List.mem_filter.mp hf).2
    rw [← List.take_append_drop 280 lkSfRtLiveNames] at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact bne_iff_ne.mp (List.all_eq_true.mp hchk1 f.name h1)
    · exact bne_iff_ne.mp (List.all_eq_true.mp hchk2 f.name h2)
  have hRtEq : lkSfRtLiveMod.fns = lkSfRtLive_fns := rfl
  rw [hRtEq, lkSfRtLiveSwarMod_fns_eq]
  generalize lkSfRtLive_fns = fs at hne ⊢
  rw [foldFnEnv_cons]
  exact foldFnEnv_map_swar_le ro fs (fun _ _ _ _ _ _ _ => False)
    (extendFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lk_sf_popcnt64_swar)
    (fun _ _ _ _ _ _ _ _ h => False.elim h)
    (extendFnEnv_xFree ro _ _ lk_sf_popcnt64_swar)
    (fun _ _ _ _ _ _ _ h => False.elim h) hPop0 hne

/-! ## 5. Canonical 5-Stage SingleFile Semantic Environments & Complete `Sf5StageCanonOk` -/

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfSingletonCodeSpec`. -/
@[expose] def sfSingletonCodeSpec (ro : RoState) (sym : Sym) (as0 bs0 : List Ty)
    (S : Spec as0 bs0) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ∃ (ha : as = as0) (hb : bs = bs0),
      ro.codeAddr sym = some p ∧ S (ha ▸ xs) m (hb ▸ Q) X

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfUnionCodeSpec`. -/
@[expose] def sfUnionCodeSpec (Ψ₁ Ψ₂ : CodeSpecEnv) : CodeSpecEnv :=
  fun p as bs xs m Q X => Ψ₁ p as bs xs m Q X ∨ Ψ₂ p as bs xs m Q X

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfFnsCodeSpec`. -/
@[expose] def sfFnsCodeSpec (ro : RoState) (Γ : Env) (fns : List Fn) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ∃ f ∈ fns, ∃ (ha : as = f.as) (hb : bs = f.rs),
      ro.codeAddr f.name = some p ∧ Γ f.name f.as f.rs (ha ▸ xs) m (hb ▸ Q) X

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfIndCbFns`. -/
@[expose] def sfIndCbFns : List Fn :=
  [ lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check
  , lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq ]

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfCoreVmCodeSpec`. -/
@[expose] def sfCoreVmCodeSpec (Γplain : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro => sfSingletonCodeSpec ro "lk_sf_corevm_exec_cb"
    [i64, i64, i64, i64, i64, i64] [i32]
    (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32])

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfModeVCodeSpec`. -/
@[expose] def sfModeVCodeSpec (Γplain : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro => sfSingletonCodeSpec ro "lk_sf_mode_v_cb"
    [i64, i64, i64, i64] [i64]
    (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64])

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfIndCodeSpec`. -/
@[expose] def sfIndCodeSpec (Γ : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro => sfFnsCodeSpec ro (Γ ro) sfIndCbFns

/-- Exact arch-free match to `Lk4fSingleFileCommon.lkSfAdCodeSpec`. -/
@[expose] def sfAdCodeSpec (Γplain Γ : RoState → Env) : RoState → CodeSpecEnv :=
  fun ro =>
    sfUnionCodeSpec
      (sfFnsCodeSpec ro (Γ ro) lkSfAdCbSrc_fns)
      (sfUnionCodeSpec
        (sfSingletonCodeSpec ro "lk_sf_ad_add_inductive"
          lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs
          (Γ ro "lk_sf_ad_add_inductive"
            lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs))
        (sfUnionCodeSpec
          (sfSingletonCodeSpec ro "lk_sf_corevm_exec_cb"
            [i64, i64, i64, i64, i64, i64] [i32]
            (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]))
          (sfModeVCodeSpec Γplain ro)))

/-- Pass 1 (`Plain`, `hooks == NULL`): L1 -> L1bPlain (`⊥`) -> L2Plain (`semL2Plain`) ->
SyncPlain (`[lk_sf_sync_ctx_env]`, `⊥`) -> ModeV (`lkSfModeVSrc_fns`, `sfCoreVmCodeSpec`). -/
@[expose] def sfCanonΓ1bPlain (L1Mod : Module) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 L1Mod ro) lkSfAccHookMod.fns

@[expose] def sfCanonΓ2Plain (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  extendSemEnv (L2PlainMod.fns.map Fn.name) semL2Plain (sfCanonΓ1bPlain L1Mod ro)

@[expose] def sfCanonΓSyncPlain (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) [lk_sf_sync_ctx_env]

@[expose] def sfCanonΓplain (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
    (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) lkSfModeVSrc_fns

/-- Pass 2 (`modeV = false` uses `Ψ1b = ⊥`; `modeV = true` uses `Ψ1b = sfModeVCodeSpec Γplain`):
L1 -> L1b (`Ψ1b`) -> L2 (`semL2`) -> L3aPre (`⊥`) -> L3aPost (`sfIndCodeSpec`) -> L3bPre (`⊥`)
-> L3bPost (`sfAdCodeSpec`). -/
@[expose] def sfCanonΨ1b (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (modeV : Bool) (ro : RoState) : CodeSpecEnv :=
  if modeV then sfModeVCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain) ro
  else sfBotCodeSpec

@[expose] def sfCanonΓ1b (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (modeV : Bool) (ro : RoState) : Env :=
  foldFnEnv ro (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
    (sfCanonΓL1 L1Mod ro) lkSfAccHookMod.fns

@[expose] def sfCanonΓ2 (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Env :=
  extendSemEnv (L2Mod.fns.map Fn.name) semL2
    (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro)

@[expose] def sf3aPostFns : List Fn := lkInd_fns ++ lkIndNested_fns ++ lkSfAddIndSrc_fns
@[expose] def sf3bPostFns : List Fn := lkAddDecl_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns

@[expose] def sfCanonΓ3aPre (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) lkSfIndHelperSrc_fns

@[expose] def sfCanonΓ3a (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Env :=
  foldFnEnv ro (sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
    (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) sf3aPostFns

@[expose] def sfCanonΓ3bPre (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Env :=
  foldFnEnv ro sfBotCodeSpec
    (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) lkSfAdCbSrc_fns

@[expose] def sfCanonΓ (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) : Env :=
  foldFnEnv ro
    (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) sf3bPostFns

/-- Structural metadata bundle needed to discharge all 15 `LkSf5StageWpHypWithAddrs` fields for
any `(L1Mod, L2PlainMod, L2Mod, semL2Plain, semL2)` (satisfied unconditionally by both X64 and
Arm64 SingleFile DAGs!). -/
structure Sf5StageCanonDeps (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) : Prop where
  hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf
  hL2PlainNames : L2PlainMod.fns.map Fn.name = (sccOrder lkSfTcEngine_fns).flatten.map Fn.name
  hL2Names : L2Mod.fns.map Fn.name = (sccOrder lkSfTcEngine_fns).flatten.map Fn.name
  hAllNodup : (L1Mod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
    L2Mod.fns.map Fn.name ++ lkSfIndLayerMod.fns.map Fn.name ++
    lkSfAdLayerMod.fns.map Fn.name).Nodup
  hSemPlainMono : ∀ Γ₁ Γ₂, Env.le Γ₁ Γ₂ → Env.le (semL2Plain Γ₁) (semL2Plain Γ₂)
  hSemPlainXMono : ∀ Γ₀, EnvXMono Γ₀ → EnvXMono (semL2Plain Γ₀)
  hSemMono : ∀ Γ₁ Γ₂, Env.le Γ₁ Γ₂ → Env.le (semL2 Γ₁) (semL2 Γ₂)
  hSemXMono : ∀ Γ₀, EnvXMono Γ₀ → EnvXMono (semL2 Γ₀)

/-- All 15 arch-free semantic WP obligations matching `LkSf5StageWpHypWithAddrs` 1-to-1! -/
structure Sf5StageCanonOk (L1Mod L2PlainMod L2Mod : Module)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (semL2Plain semL2 : Env → Env) : Prop where
  hnoexPlain : ∀ ro g as bs xs m P E E',
    Γplain ro g as bs xs m P E → Γplain ro g as bs xs m P E'
  hnoex : ∀ ro g as bs xs m P E E', Γ ro g as bs xs m P E → Γ ro g as bs xs m P E'
  hL1Plain : ∀ ro, RoConformsAt L1Mod ro → ∀ f ∈ L1Mod.fns, f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) sfBotCodeSpec f.body xs m P E
  hL1bPlain : ∀ ro, RoConformsAt lkSfAccHookMod ro → ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) sfBotCodeSpec f.body xs m P E
  hL2PlainRef : ∀ ro, RoConformsAt lkSfAdLayerMod ro → ∀ f ∈ L2PlainMod.fns,
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      semL2Plain (Γplain ro) f.name f.as f.rs xs m P E
  hSyncPlain : ∀ ro, ∀ f ∈ ([lk_sf_sync_ctx_env] : List Fn), f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) sfBotCodeSpec f.body xs m P E
  hModeV : ∀ ro, ∀ f ∈ lkSfModeVSrc_fns, f.Wf ∧
    ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γplain ro) (Ψmv ro) f.body xs m P E
  hL1 : ∀ ro, RoConformsAt L1Mod ro → ∀ f ∈ L1Mod.fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) sfBotCodeSpec f.body xs m P E
  hL1b : ∀ ro, RoConformsAt lkSfAccHookMod ro → ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) (Ψ1b ro) f.body xs m P E
  hL2Ref : ∀ ro, RoConformsAt lkSfAdLayerMod ro → ∀ f ∈ L2Mod.fns,
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E → semL2 (Γ ro) f.name f.as f.rs xs m P E
  hL3aPre : ∀ ro, RoConformsAt lkSfIndLayerMod ro → ∀ f ∈ lkSfIndHelperSrc_fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) sfBotCodeSpec f.body xs m P E
  hL3aPost : ∀ ro, RoConformsAt lkSfIndLayerMod ro →
    ∀ f ∈ lkInd_fns ++ lkIndNested_fns ++ lkSfAddIndSrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ3a ro) f.body xs m P E
  hL3bPre : ∀ ro, RoConformsAt lkSfAdLayerMod ro → ∀ f ∈ lkSfAdCbSrc_fns, f.Wf ∧
    ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (Γ ro) sfBotCodeSpec f.body xs m P E
  hL3bPost : ∀ ro, RoConformsAt lkSfAdLayerMod ro →
    ∀ f ∈ lkAddDecl_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ3b ro) f.body xs m P E
  hbody : ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
    (⟨fn, as, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns →
    ∀ ro, RoConformsAt lkSfAdLayerMod ro →
      ∀ xs m Q,
        Func.wpRoInd ro (Γ ro) (Ψ3b ro) body xs m Q (fun _ _ _ _ => False) →
        Γ ro fn as [i64] xs m Q (fun _ _ _ _ => False)

end

private theorem lkSfAdCbSrc_noCallInd :
    lkSfAdCbSrc_fns.all fnNoCallInd = true := by t_kernel_rfl

private theorem lkSfAdLayerMod_checkFnsCallsOk :
    Module.checkFnsCallsOk lkSfAdLayerMod.exits (lkSfAdLayerMod.externs.map Extern.sig) []
      lkSfAdLayerMod.fns = true := by t_kernel_rfl

private theorem lkSfAdLayerExterns_disj_fns :
    (lkSfAdLayerMod.externs.map Extern.name).all
      (fun nm => !(lkSfAdLayerMod.fns.map Fn.name).contains nm) = true := by t_kernel_rfl

private theorem lkSfSync_mem_indLayer : lk_sf_sync_ctx_env ∈ lkSfIndLayerMod.fns := by
  dsimp only [lkSfIndLayerMod, lkSfIndLayer_fns]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  dsimp only [lkSfIndHelperSrc_fns]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem lkSfModeV_sub_adLayer : ∀ f ∈ lkSfModeVSrc_fns, f ∈ lkSfAdLayerMod.fns := by
  intro f hf
  dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns]
  exact List.mem_append_left _ (List.mem_append_right _ hf)

private theorem nodup_split5 {α : Type _} {a b c d e : List α}
    (h : (a ++ b ++ c ++ d ++ e).Nodup) :
    a.Nodup ∧ b.Nodup ∧ c.Nodup ∧ d.Nodup ∧ e.Nodup ∧
    (∀ x ∈ b, x ∉ a) ∧
    (∀ x ∈ c, x ∉ a ++ b) ∧
    (∀ x ∈ d, x ∉ a ++ b ++ c) ∧
    (∀ x ∈ e, x ∉ a ++ b ++ c ++ d) := by
  obtain ⟨habcd, he, hdisjE⟩ := List.nodup_append.mp h
  obtain ⟨habc, hd, hdisjD⟩ := List.nodup_append.mp habcd
  obtain ⟨hab, hc, hdisjC⟩ := List.nodup_append.mp habc
  obtain ⟨ha, hb, hdisjB⟩ := List.nodup_append.mp hab
  exact ⟨ha, hb, hc, hd, he,
    fun x hx hm => hdisjB x hm x hx rfl,
    fun x hx hm => hdisjC x hm x hx rfl,
    fun x hx hm => hdisjD x hm x hx rfl,
    fun x hx hm => hdisjE x hm x hx rfl⟩

private theorem not_mem_of_not_mem_append_l {α : Type _} {xs ys : List α} {x : α}
    (h : x ∉ xs ++ ys) : x ∉ xs :=
  fun hx => h (List.mem_append_left ys hx)

private theorem not_mem_of_not_mem_append_r {α : Type _} {xs ys : List α} {x : α}
    (h : x ∉ xs ++ ys) : x ∉ ys :=
  fun hy => h (List.mem_append_right xs hy)

private theorem codeSpec_le_singleton {ro : RoState} {sym : Sym} {as0 bs0 : List Ty}
    {S₁ S₂ : Spec as0 bs0} (hle : ∀ xs m Q X, S₁ xs m Q X → S₂ xs m Q X) :
    ∀ p as bs xs m Q X,
      sfSingletonCodeSpec ro sym as0 bs0 S₁ p as bs xs m Q X →
      sfSingletonCodeSpec ro sym as0 bs0 S₂ p as bs xs m Q X :=
  fun _ _ _ _ _ _ _ ⟨ha, hb, haddr, hS⟩ => ⟨ha, hb, haddr, hle _ _ _ _ hS⟩

private theorem codeSpec_le_fns {ro : RoState} {Γ₁ Γ₂ : Env} {fns : List Fn}
    (hle : Env.le Γ₁ Γ₂) :
    ∀ p as bs xs m Q X,
      sfFnsCodeSpec ro Γ₁ fns p as bs xs m Q X → sfFnsCodeSpec ro Γ₂ fns p as bs xs m Q X :=
  fun _ _ _ _ _ _ _ ⟨f, hf, ha, hb, haddr, hΓ⟩ => ⟨f, hf, ha, hb, haddr, hle _ _ _ _ _ _ _ hΓ⟩

private theorem codeSpec_le_union {Ψ₁ Ψ₂ Ψ₁' Ψ₂' : CodeSpecEnv}
    (h1 : ∀ p as bs xs m Q X, Ψ₁ p as bs xs m Q X → Ψ₁' p as bs xs m Q X)
    (h2 : ∀ p as bs xs m Q X, Ψ₂ p as bs xs m Q X → Ψ₂' p as bs xs m Q X) :
    ∀ p as bs xs m Q X,
      sfUnionCodeSpec Ψ₁ Ψ₂ p as bs xs m Q X → sfUnionCodeSpec Ψ₁' Ψ₂' p as bs xs m Q X :=
  fun p as bs xs m Q X h => h.elim (fun a => Or.inl (h1 p as bs xs m Q X a))
    (fun b => Or.inr (h2 p as bs xs m Q X b))

private theorem sfSplit3a_fns_eq : lkSfIndLayer_fns = lkSfIndHelperSrc_fns ++ sf3aPostFns := by
  dsimp only [lkSfIndLayer_fns, sf3aPostFns]; simp only [List.append_assoc]

private theorem sfSplit3a_eq : lkSfIndLayerMod.fns = lkSfIndHelperSrc_fns ++ sf3aPostFns :=
  sfSplit3a_fns_eq

private theorem sfSplit3b_fns_eq : lkSfAdLayer_fns = lkSfAdCbSrc_fns ++ sf3bPostFns := by
  dsimp only [lkSfAdLayer_fns, sf3bPostFns]; simp only [List.append_assoc]

private theorem sfSplit3b_eq : lkSfAdLayerMod.fns = lkSfAdCbSrc_fns ++ sf3bPostFns :=
  sfSplit3b_fns_eq

private theorem list_split_unique_prefix {α : Type _} {f : α → Sym}
    {pre₁ post₁ pre₂ post₂ : List α} {x : α}
    (hnd : ((pre₂ ++ x :: post₂).map f).Nodup)
    (heq : pre₁ ++ x :: post₁ = pre₂ ++ x :: post₂) :
    pre₁ = pre₂ ∧ post₁ = post₂ := by
  have hnd₂ : (pre₂.map f ++ f x :: post₂.map f).Nodup := by
    simpa [List.map_append] using hnd
  have hnd₁ : (pre₁.map f ++ f x :: post₁.map f).Nodup := by
    rw [← heq, List.map_append] at hnd; exact hnd
  have hpre : pre₁ = pre₂ := by
    refine Classical.byContradiction fun hne => ?_
    have hlen : pre₁.length ≠ pre₂.length := by
      intro hl
      have ht := congrArg (List.take pre₂.length) heq
      rw [← hl, List.take_left, hl, List.take_left] at ht
      exact hne ht
    rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
    · have hget := congrArg (fun l => l[pre₁.length]?) heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hget
      exact (List.nodup_append.mp hnd₂).2.2 (f x)
        (List.mem_map_of_mem (List.mem_of_getElem? hget.symm)) (f x) List.mem_cons_self rfl
    · have hget := congrArg (fun l => l[pre₂.length]?) heq
      rw [List.getElem?_append_left hgt, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero] at hget
      exact (List.nodup_append.mp hnd₁).2.2 (f x)
        (List.mem_map_of_mem (List.mem_of_getElem? hget)) (f x) List.mem_cons_self rfl
  subst hpre
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left heq)).2⟩

private structure Sf5StageDisj (L1Mod L2PlainMod L2Mod : Module) : Prop where
  hnd1 : (L1Mod.fns.map Fn.name).Nodup
  hnd1b : (lkSfAccHookMod.fns.map Fn.name).Nodup
  hnd2 : (L2Mod.fns.map Fn.name).Nodup
  hnd3a : (lkSfIndLayerMod.fns.map Fn.name).Nodup
  hnd3b : (lkSfAdLayerMod.fns.map Fn.name).Nodup
  hnd3aPre : (lkSfIndHelperSrc_fns.map Fn.name).Nodup
  hnd3aPost : (sf3aPostFns.map Fn.name).Nodup
  hnd3bPre : (lkSfAdCbSrc_fns.map Fn.name).Nodup
  hnd3bPost : (sf3bPostFns.map Fn.name).Nodup
  hndMv : (lkSfModeVSrc_fns.map Fn.name).Nodup
  h2PlainEq : L2PlainMod.fns.map Fn.name = L2Mod.fns.map Fn.name
  hdisj1b : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ L1Mod.fns.map Fn.name
  hdisj2P : ∀ nm ∈ L2PlainMod.fns.map Fn.name,
    nm ∉ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name
  hdisjSync : ∀ nm ∈ (["lk_sf_sync_ctx_env"] : List Sym),
    nm ∉ L2PlainMod.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)
  hdisjMv : ∀ nm ∈ lkSfModeVSrc_fns.map Fn.name,
    nm ∉ (["lk_sf_sync_ctx_env"] : List Sym) ++
      (L2PlainMod.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))
  hdisj2 : ∀ nm ∈ L2Mod.fns.map Fn.name,
    nm ∉ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name
  hdisj3aPre : ∀ nm ∈ lkSfIndHelperSrc_fns.map Fn.name,
    nm ∉ L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)
  hdisj3aPost : ∀ nm ∈ sf3aPostFns.map Fn.name,
    nm ∉ lkSfIndHelperSrc_fns.map Fn.name ++
      (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))
  hdisj3bPre : ∀ nm ∈ lkSfAdCbSrc_fns.map Fn.name,
    nm ∉ sf3aPostFns.map Fn.name ++
      (lkSfIndHelperSrc_fns.map Fn.name ++
        (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)))
  hdisj3bPost : ∀ nm ∈ sf3bPostFns.map Fn.name,
    nm ∉ lkSfAdCbSrc_fns.map Fn.name ++
      (sf3aPostFns.map Fn.name ++
        (lkSfIndHelperSrc_fns.map Fn.name ++
          (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))))

private theorem sf5StageDisj_of_deps {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) :
    Sf5StageDisj L1Mod L2PlainMod L2Mod := by
  obtain ⟨hnd1, hnd1b, hnd2, hnd3a, hnd3b, hdisj1b, hdisj2, hdisj3a, hdisj3b⟩ :=
    nodup_split5 deps.hAllNodup
  have h2PlainEq : L2PlainMod.fns.map Fn.name = L2Mod.fns.map Fn.name :=
    deps.hL2PlainNames.trans deps.hL2Names.symm
  obtain ⟨hnd3aPre, hnd3aPost, hdisj3aPP⟩ :=
    List.nodup_append.mp (by simpa [sfSplit3a_eq, List.map_append] using hnd3a)
  obtain ⟨hnd3bPre, hnd3bPost, hdisj3bPP⟩ :=
    List.nodup_append.mp (by simpa [sfSplit3b_eq, List.map_append] using hnd3b)
  have hndMv : (lkSfModeVSrc_fns.map Fn.name).Nodup := by
    have h1 : (lkAddDecl_fns.map Fn.name ++ lkSfModeVSrc_fns.map Fn.name ++
        lkSfEntrySrc_fns.map Fn.name).Nodup := by
      simpa [sf3bPostFns, List.map_append] using hnd3bPost
    exact (List.nodup_append.mp (List.nodup_append.mp h1).1).2.1
  have hdisj2' : ∀ nm ∈ L2Mod.fns.map Fn.name,
      nm ∉ lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name := fun nm hnm hm => by
    rcases List.mem_append.mp hm with h1b | h1
    · exact hdisj2 nm hnm (List.mem_append_right _ h1b)
    · exact hdisj2 nm hnm (List.mem_append_left _ h1)
  have hdisj3a' : ∀ nm ∈ lkSfIndLayerMod.fns.map Fn.name,
      nm ∉ L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) := by
    intro nm hnm hm
    rcases List.mem_append.mp hm with h2 | h1b1
    · exact hdisj3a nm hnm (List.mem_append_right _ h2)
    · rcases List.mem_append.mp h1b1 with h1b | h1
      · exact hdisj3a nm hnm (List.mem_append_left _ (List.mem_append_right _ h1b))
      · exact hdisj3a nm hnm (List.mem_append_left _ (List.mem_append_left _ h1))
  have hdisj3b' : ∀ nm ∈ lkSfAdLayerMod.fns.map Fn.name,
      nm ∉ sf3aPostFns.map Fn.name ++ (lkSfIndHelperSrc_fns.map Fn.name ++
        (L2Mod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))) := by
    intro nm hnm hm
    rcases List.mem_append.mp hm with h3ap | hrest
    · exact hdisj3b nm hnm (List.mem_append_right _ (by
        rw [sfSplit3a_eq, List.map_append]; exact List.mem_append_right _ h3ap))
    · rcases List.mem_append.mp hrest with h3ah | hrest2
      · exact hdisj3b nm hnm (List.mem_append_right _ (by
          rw [sfSplit3a_eq, List.map_append]; exact List.mem_append_left _ h3ah))
      · rcases List.mem_append.mp hrest2 with h2 | h1b1
        · exact hdisj3b nm hnm (List.mem_append_left _ (List.mem_append_right _ h2))
        · rcases List.mem_append.mp h1b1 with h1b | h1
          · exact hdisj3b nm hnm
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1b)))
          · exact hdisj3b nm hnm
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1)))
  refine ⟨hnd1, hnd1b, hnd2, hnd3a, hnd3b, hnd3aPre, hnd3aPost, hnd3bPre, hnd3bPost, hndMv,
    h2PlainEq, hdisj1b, fun nm hnm => hdisj2' nm (h2PlainEq ▸ hnm), ?_, ?_, hdisj2', ?_, ?_,
    ?_, ?_⟩
  · intro nm hnm hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm; subst hnm
    exact hdisj3a' _ (List.mem_map_of_mem lkSfSync_mem_indLayer) (h2PlainEq ▸ hm)
  · intro nm hnm hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hnm
    have h3b : f.name ∈ lkSfAdLayerMod.fns.map Fn.name :=
      List.mem_map_of_mem (lkSfModeV_sub_adLayer f hf)
    rcases List.mem_append.mp hm with hsy | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsy
      exact hdisj3b' f.name h3b (List.mem_append_right _ (List.mem_append_left _ (by
        rw [hsy]; dsimp only [lkSfIndHelperSrc_fns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))
    · exact hdisj3b' f.name h3b (List.mem_append_right _ (List.mem_append_right _
        (h2PlainEq ▸ hrest)))
  · intro nm hnm
    exact hdisj3a' nm (by rw [sfSplit3a_eq, List.map_append]; exact List.mem_append_left _ hnm)
  · intro nm hnm hm
    rcases List.mem_append.mp hm with hpre | hrest
    · exact hdisj3aPP nm hpre nm hnm rfl
    · exact hdisj3a' nm
        (by rw [sfSplit3a_eq, List.map_append]; exact List.mem_append_right _ hnm) hrest
  · intro nm hnm
    exact hdisj3b' nm (by rw [sfSplit3b_eq, List.map_append]; exact List.mem_append_left _ hnm)
  · intro nm hnm hm
    rcases List.mem_append.mp hm with hpre | hrest
    · exact hdisj3bPP nm hpre nm hnm rfl
    · exact hdisj3b' nm
        (by rw [sfSplit3b_eq, List.map_append]; exact List.mem_append_right _ hnm) hrest

private theorem sfCanon_pass1_le {L1Mod L2PlainMod L2Mod : Module} {semL2Plain : Env → Env}
    (d : Sf5StageDisj L1Mod L2PlainMod L2Mod) (ro : RoState) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain ro
    Env.le (sfCanonΓL1 L1Mod ro) Γplain ∧
    Env.le (sfCanonΓ1bPlain L1Mod ro) Γplain ∧
    Env.le (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro) Γplain := by
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    dsimp only [sfCanonΓL1]
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  have hDom1bP : EnvDomSub (sfCanonΓ1bPlain L1Mod ro)
      (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name) := envDomSub_foldFn hDom1
  have hDom2P : EnvDomSub (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro)
      (L2PlainMod.fns.map Fn.name ++ (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name)) :=
    envDomSub_extendSem hDom1bP
  have hDomSyncP : EnvDomSub (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      (["lk_sf_sync_ctx_env"] ++
        (L2PlainMod.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ L1Mod.fns.map Fn.name))) := envDomSub_foldFn hDom2P
  have h1 := foldFnEnv_le (ro := ro) (Ψ := sfBotCodeSpec)
    (foldFnEnv_xFree _ _ _ _) hDom1 d.hnd1b d.hdisj1b
  have h2 := extendSemEnv_le (names := L2PlainMod.fns.map Fn.name) (sem := semL2Plain)
    (foldFnEnv_xFree _ _ _ _) hDom1bP d.hdisj2P
  have h3 := foldFnEnv_le (ro := ro) (Ψ := sfBotCodeSpec) (extendSemEnv_xFree _ _ _) hDom2P
    (show ([lk_sf_sync_ctx_env].map Fn.name).Nodup from
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) d.hdisjSync
  have h4 := foldFnEnv_le (ro := ro) (Ψ := sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
    (foldFnEnv_xFree _ _ _ _) hDomSyncP d.hndMv d.hdisjMv
  exact ⟨fun _ _ _ _ _ _ _ h => h4 _ _ _ _ _ _ _ (h3 _ _ _ _ _ _ _
      (h2 _ _ _ _ _ _ _ (h1 _ _ _ _ _ _ _ h))),
    fun _ _ _ _ _ _ _ h => h4 _ _ _ _ _ _ _ (h3 _ _ _ _ _ _ _ (h2 _ _ _ _ _ _ _ h)), h4⟩

private theorem sfCanon_pass2_le {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (d : Sf5StageDisj L1Mod L2PlainMod L2Mod) (modeV : Bool) (ro : RoState) :
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    Env.le (sfCanonΓL1 L1Mod ro) Γ ∧
    Env.le (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) Γ ∧
    Env.le (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) Γ ∧
    Env.le (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) Γ ∧
    Env.le (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) Γ := by
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    dsimp only [sfCanonΓL1]
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  have hDom1b := envDomSub_foldFn (ro := ro)
    (Ψ := sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro) (fns := lkSfAccHookMod.fns) hDom1
  have hDom2 := envDomSub_extendSem (names := L2Mod.fns.map Fn.name) (sem := semL2) hDom1b
  have hDom3aPre := envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec)
    (fns := lkSfIndHelperSrc_fns) hDom2
  have hDom3a := envDomSub_foldFn (ro := ro)
    (Ψ := sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
    (fns := sf3aPostFns) hDom3aPre
  have hDom3bPre := envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec)
    (fns := lkSfAdCbSrc_fns) hDom3a
  have h1 := foldFnEnv_le (ro := ro) (Ψ := sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
    (foldFnEnv_xFree _ _ _ _) hDom1 d.hnd1b d.hdisj1b
  have h2 := extendSemEnv_le (names := L2Mod.fns.map Fn.name) (sem := semL2)
    (foldFnEnv_xFree _ _ _ _) hDom1b d.hdisj2
  have h3 := foldFnEnv_le (ro := ro) (Ψ := sfBotCodeSpec)
    (extendSemEnv_xFree _ _ _) hDom2 d.hnd3aPre d.hdisj3aPre
  have h4 := foldFnEnv_le (ro := ro)
    (Ψ := sfIndCodeSpec (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
    (foldFnEnv_xFree _ _ _ _) hDom3aPre d.hnd3aPost d.hdisj3aPost
  have h5 := foldFnEnv_le (ro := ro) (Ψ := sfBotCodeSpec)
    (foldFnEnv_xFree _ _ _ _) hDom3a d.hnd3bPre d.hdisj3bPre
  have h6 := foldFnEnv_le (ro := ro)
    (Ψ := sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
    (foldFnEnv_xFree _ _ _ _) hDom3bPre d.hnd3bPost d.hdisj3bPost
  have h3aG : Env.le (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) _ :=
    fun _ _ _ _ _ _ _ h => h6 _ _ _ _ _ _ _ (h5 _ _ _ _ _ _ _ h)
  have h3apG : Env.le (sfCanonΓ3aPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) _ :=
    fun _ _ _ _ _ _ _ h => h3aG _ _ _ _ _ _ _ (h4 _ _ _ _ _ _ _ h)
  have h1bG : Env.le (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) _ :=
    fun _ _ _ _ _ _ _ h => h3apG _ _ _ _ _ _ _ (h3 _ _ _ _ _ _ _ (h2 _ _ _ _ _ _ _ h))
  exact ⟨fun _ _ _ _ _ _ _ h => h1bG _ _ _ _ _ _ _ (h1 _ _ _ _ _ _ _ h), h1bG, h3apG, h3aG, h6⟩

private theorem sfAdCodeSpec_mono_not_mem {ro : RoState} {Γplain Γ₁ Γ₂ : RoState → Env}
    {bad : List Sym}
    (hDrop : ∀ sym as0 bs0 xs m P E, sym ∉ bad →
      Γ₁ ro sym as0 bs0 xs m P E → Γ₂ ro sym as0 bs0 xs m P E)
    (hCb : ∀ f ∈ lkSfAdCbSrc_fns, f.name ∉ bad)
    (hInd : "lk_sf_ad_add_inductive" ∉ bad)
    (hCv : "lk_sf_corevm_exec_cb" ∉ bad) :
    ∀ p a b x m P E,
      sfAdCodeSpec Γplain Γ₁ ro p a b x m P E → sfAdCodeSpec Γplain Γ₂ ro p a b x m P E :=
  codeSpec_le_union
    (fun _ _ _ _ _ _ _ ⟨cb, hcb, ha, hb, haddr, hG⟩ =>
      ⟨cb, hcb, ha, hb, haddr, hDrop _ _ _ _ _ _ _ (hCb cb hcb) hG⟩)
    (codeSpec_le_union
      (codeSpec_le_singleton fun _ _ _ _ hG => hDrop _ _ _ _ _ _ _ hInd hG)
      (codeSpec_le_union
        (codeSpec_le_singleton fun _ _ _ _ hG => hDrop _ _ _ _ _ _ _ hCv hG)
        (fun _ _ _ _ _ _ _ h => h)))

private theorem sfCanon_hbody_ok {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (d : Sf5StageDisj L1Mod L2PlainMod L2Mod) (modeV : Bool)
    {fn : Sym} {as : List Ty} {body : Func as [i64]}
    (hmem : (⟨fn, as, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (ro : RoState) (xs : Tup Val as) (m : Mem 64) (Q : Post [i64])
    (hwp : Func.wpRoInd ro
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      body xs m Q (fun _ _ _ _ => False)) :
    sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro fn as [i64] xs m Q
      (fun _ _ _ _ => False) := by
  let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
  let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
  let f : Fn := ⟨fn, as, [i64], body⟩
  have hwfF : f.Wf := lkSfAdLayer_fns_wf f hmem
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hcalls : f.callsOk (pre.map Fn.sig ++ lkSfAdLayerMod.externs.map Extern.sig) [] := by
    have hEx : lkSfAdLayerMod.exits = [] := rfl
    rw [← hEx]
    simpa using Module.checkFnsCallsOk_ok lkSfAdLayerMod.exits
      (lkSfAdLayerMod.externs.map Extern.sig) [] lkSfAdLayerMod.fns pre f post
      lkSfAdLayerMod_checkFnsCallsOk hsp
  have hndSp : (pre.map Fn.name ++ f.name :: post.map Fn.name).Nodup := by
    simpa [hsp, List.map_append] using d.hnd3b
  have hnotPost : f.name ∉ post.map Fn.name :=
    (List.nodup_cons.mp (List.nodup_append.mp hndSp).2.1).1
  have hPreNotFPost : ∀ g ∈ pre.map Fn.name, g ∉ f.name :: post.map Fn.name := fun g hg hm =>
    (List.nodup_append.mp hndSp).2.2 g hg g hm rfl
  have hExtNotAd : ∀ g ∈ lkSfAdLayerMod.externs.map Extern.name,
      g ∉ lkSfAdLayerMod.fns.map Fn.name := fun g hg hm => by
    have h1 := List.all_eq_true.mp lkSfAdLayerExterns_disj_fns g hg
    have h2 : (lkSfAdLayerMod.fns.map Fn.name).contains g = true := List.contains_iff_mem.mpr hm
    rw [h2] at h1; cases h1
  have hsp2 : lkSfAdCbSrc_fns ++ sf3bPostFns = pre ++ f :: post := sfSplit3b_eq.symm.trans hsp
  by_cases hfPre : f ∈ lkSfAdCbSrc_fns
  · have hnoInd : fnNoCallInd f = true := List.all_eq_true.mp lkSfAdCbSrc_noCallInd f hfPre
    obtain ⟨pre1, post1, hsp1⟩ := List.append_of_mem hfPre
    have hEq1 : pre1 ++ f :: (post1 ++ sf3bPostFns) = pre ++ f :: post := by
      simpa [hsp1, List.append_assoc] using hsp2
    obtain ⟨hpreEq, hpostEq⟩ := list_split_unique_prefix (f := Fn.name)
      (by simpa [List.map_append] using hndSp) hEq1
    subst hpreEq
    have hnotPost1 : f.name ∉ post1.map Fn.name := fun hm =>
      hnotPost (by rw [← hpostEq, List.map_append]; exact List.mem_append_left _ hm)
    have hnot3bPost : f.name ∉ sf3bPostFns.map Fn.name := fun hm =>
      d.hdisj3bPost f.name hm (List.mem_append_left _ (List.mem_map_of_mem hfPre))
    have hAgree : ∀ g a b,
        (g, a, b) ∈ pre1.map Fn.sig ++ lkSfAdLayerMod.externs.map Extern.sig →
        ∀ x m' P' E', Γ ro g a b x m' P' E' →
          foldFnEnv ro sfBotCodeSpec
            (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
            pre1 g a b x m' P' E' := by
      intro g a b hcal x m' P' E' hG
      have hnotAfter : g ∉ (f :: post1).map Fn.name ∧ g ∉ sf3bPostFns.map Fn.name := by
        rcases List.mem_append.mp hcal with hpr | hex
        · obtain ⟨fn0, hfn0, hsig⟩ := List.mem_map.mp hpr
          have hgn : g = fn0.name := (Prod.mk.inj hsig).1.symm; subst hgn
          have hnin := hPreNotFPost fn0.name (List.mem_map_of_mem hfn0)
          rw [← hpostEq, List.map_append] at hnin
          exact ⟨fun hm => hnin (by
              rcases List.mem_cons.mp hm with rfl | hp1
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ hp1)),
            fun hm => hnin (List.mem_cons_of_mem _ (List.mem_append_right _ hm))⟩
        · obtain ⟨ex0, hex0, hsig⟩ := List.mem_map.mp hex
          have hgn : g = ex0.name := (Prod.mk.inj hsig).1.symm; subst hgn
          have hnin := hExtNotAd ex0.name (List.mem_map_of_mem hex0)
          rw [sfSplit3b_eq, List.map_append, hsp1, List.map_append] at hnin
          exact ⟨fun hm => hnin (List.mem_append_left _ (List.mem_append_right _ hm)),
            fun hm => hnin (List.mem_append_right _ hm)⟩
      have hx3a : EnvXFree (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
        foldFnEnv_xFree _ _ _ _
      dsimp only [Γ, sfCanonΓ, sfCanonΓ3bPre] at hG
      rw [foldFnEnv_eq_of_not_mem hnotAfter.2, hsp1,
        foldFnEnv_append ro sfBotCodeSpec hx3a,
        foldFnEnv_eq_of_not_mem hnotAfter.1] at hG
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ hG
    have hwpPre := func_wpRoInd_callsOk_conseq (fn := f) (Ψ₂ := sfBotCodeSpec) hwfF hcalls hAgree
      (fun hf => by rw [hnoInd] at hf; cases hf) hwp
    have hx3a' : EnvXFree (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
      foldFnEnv_xFree _ _ _ _
    dsimp only [Γ, sfCanonΓ, sfCanonΓ3bPre]
    rw [foldFnEnv_eq_of_not_mem hnot3bPost, hsp1]
    exact foldFnEnv_intro_split hx3a' hnotPost1 hwpPre
  · have hfPost : f ∈ sf3bPostFns :=
      (List.mem_append.mp (sfSplit3b_eq ▸ hmem)).resolve_left hfPre
    obtain ⟨pre2, post2, hsp2'⟩ := List.append_of_mem hfPost
    have hEq2 : (lkSfAdCbSrc_fns ++ pre2) ++ f :: post2 = pre ++ f :: post := by
      simpa [hsp2', List.append_assoc] using hsp2
    obtain ⟨hpreEq, hpostEq⟩ := list_split_unique_prefix (f := Fn.name)
      (by simpa [List.map_append] using hndSp) hEq2
    subst hpreEq; subst hpostEq
    let Ψpost := sfAdCodeSpec Γplain
      (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro
    have hAgreeΓ : ∀ g a b,
        (g, a, b) ∈ (lkSfAdCbSrc_fns ++ pre2).map Fn.sig ++
          lkSfAdLayerMod.externs.map Extern.sig →
        ∀ x m' P' E', Γ ro g a b x m' P' E' →
          foldFnEnv ro Ψpost (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
            pre2 g a b x m' P' E' := by
      intro g a b hcal x m' P' E' hG
      have hnotAfter : g ∉ (f :: post2).map Fn.name := by
        rcases List.mem_append.mp hcal with hpr | hex
        · obtain ⟨fn0, hfn0, hsig⟩ := List.mem_map.mp hpr
          have hgn : g = fn0.name := (Prod.mk.inj hsig).1.symm; subst hgn
          exact hPreNotFPost fn0.name (List.mem_map_of_mem hfn0)
        · obtain ⟨ex0, hex0, hsig⟩ := List.mem_map.mp hex
          have hgn : g = ex0.name := (Prod.mk.inj hsig).1.symm; subst hgn
          have hnin := hExtNotAd ex0.name (List.mem_map_of_mem hex0)
          rw [sfSplit3b_eq, hsp2', List.map_append, List.map_append] at hnin
          exact fun hm => hnin (List.mem_append_right _ (List.mem_append_right _ hm))
      have hx3bPre : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
        foldFnEnv_xFree _ _ _ _
      dsimp only [Γ, sfCanonΓ] at hG
      rw [hsp2', foldFnEnv_append ro _ hx3bPre,
        foldFnEnv_eq_of_not_mem hnotAfter] at hG
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ hG
    have hx3bPre : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
      foldFnEnv_xFree _ _ _ _
    have hDrop3bPost : ∀ (sym : Sym) (as0 bs0 : List Ty) (xs0 : Tup Val as0) (m0 : Mem 64)
        (P0 : Post bs0) (E0 : XPost), sym ∉ sf3bPostFns.map Fn.name →
        Γ ro sym as0 bs0 xs0 m0 P0 E0 →
        sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sym as0 bs0 xs0 m0 P0 E0 :=
          by
      intro sym as0 bs0 xs0 m0 P0 E0 hnot hG
      dsimp only [Γ, sfCanonΓ] at hG
      rw [foldFnEnv_eq_of_not_mem hnot] at hG
      exact hx3bPre sym as0 bs0 xs0 m0 P0 _ E0 hG
    have hNotAddInd : "lk_sf_ad_add_inductive" ∉ sf3bPostFns.map Fn.name := by
      have hchk : !(sf3bPostFns.map Fn.name).contains "lk_sf_ad_add_inductive" = true := by
        t_kernel_rfl
      intro hm; rw [List.contains_iff_mem.mpr hm] at hchk; cases hchk
    have hNotCoreVm : "lk_sf_corevm_exec_cb" ∉ sf3bPostFns.map Fn.name := by
      have hchk : !(sf3bPostFns.map Fn.name).contains "lk_sf_corevm_exec_cb" = true := by
        t_kernel_rfl
      intro hm; rw [List.contains_iff_mem.mpr hm] at hchk; cases hchk
    have hAgreeΨ : ∀ p a b x m' P' E',
        sfAdCodeSpec Γplain Γ ro p a b x m' P' E' → Ψpost p a b x m' P' E' :=
      sfAdCodeSpec_mono_not_mem hDrop3bPost
        (fun cb hcb hm => d.hdisj3bPost cb.name hm
          (List.mem_append_left _ (List.mem_map_of_mem hcb)))
        hNotAddInd hNotCoreVm
    have hwpPre := func_wpRoInd_callsOk_conseq (fn := f) hwfF hcalls hAgreeΓ
      (fun _ => hAgreeΨ) hwp
    dsimp only [Γ, sfCanonΓ]; rw [hsp2']
    exact foldFnEnv_intro_split hx3bPre hnotPost hwpPre

public section

/-- **Master Arch-Free 5-Stage Canonical WP Discharge (`sf5StageCanonOk_of_deps`, `<= std3`):**
constructively proves ALL 15 obligations of `Sf5StageCanonOk` (matching `LkSf5StageWpHypWithAddrs`
1-to-1!) for BOTH standard `lkSfRtLiveMod` (X64) and SWAR `lkSfRtLiveSwarMod` (Arm64) and BOTH
Plain (`modeV = false`, `Ψ1b = ⊥`) and Live Mode-V (`modeV = true`, `Ψ1b = sfModeVCodeSpec`). -/
theorem sf5StageCanonOk_of_deps {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) :
    let Γplain := sfCanonΓplain L1Mod L2PlainMod semL2Plain
    let Γ := sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV
    Sf5StageCanonOk L1Mod L2PlainMod L2Mod Γplain Γ
      (sfCoreVmCodeSpec Γplain) (sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV)
      (sfIndCodeSpec Γ) (sfAdCodeSpec Γplain Γ) semL2Plain semL2 := by
  intro Γplain Γ
  have d := sf5StageDisj_of_deps deps
  have hDom1 : ∀ ro, EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := fun ro => by
    dsimp only [sfCanonΓL1]
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  refine
    { hnoexPlain := fun _ => foldFnEnv_xFree _ _ _ _
      hnoex := fun _ => foldFnEnv_xFree _ _ _ _
      hL1Plain := fun ro _ f hf => ⟨deps.hL1Wf f hf, fun xs m P E hΓ => by
        have hf1 : f.name ∈ L1Mod.fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ lkSfModeVSrc_fns.map Fn.name := fun hm => d.hdisjMv f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hf1)))
        have h2 : f.name ∉ (["lk_sf_sync_ctx_env"] : List Sym) := fun hm =>
          d.hdisjSync f.name hm (List.mem_append_right _ (List.mem_append_right _ hf1))
        have h3 : f.name ∉ L2PlainMod.fns.map Fn.name := fun hm =>
          d.hdisj2P f.name hm (List.mem_append_right _ hf1)
        have h4 : f.name ∉ lkSfAccHookMod.fns.map Fn.name := fun hm => d.hdisj1b f.name hm hf1
        dsimp only [Γplain, sfCanonΓplain, sfCanonΓSyncPlain, sfCanonΓ2Plain, sfCanonΓ1bPlain] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2] at hΓ
        dsimp only [extendSemEnv] at hΓ
        rw [ite_eq_right h3, foldFnEnv_eq_of_not_mem h4] at hΓ
        have hwp := foldFnEnv_wp (fun _ _ _ _ _ _ _ _ h => False.elim h) envDomSub_bot
          d.hnd1 (fun _ _ h => nomatch h) f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass1_le d ro).1
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx)
          _ m hwp⟩
      hL1bPlain := fun ro _ f hf => ⟨lkSfAccHook_fns_wf f hf, fun xs m P E hΓ => by
        have hf1b : f.name ∈ lkSfAccHookMod.fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ lkSfModeVSrc_fns.map Fn.name := fun hm => d.hdisjMv f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hf1b)))
        have h2 : f.name ∉ (["lk_sf_sync_ctx_env"] : List Sym) := fun hm =>
          d.hdisjSync f.name hm (List.mem_append_right _ (List.mem_append_left _ hf1b))
        have h3 : f.name ∉ L2PlainMod.fns.map Fn.name := fun hm =>
          d.hdisj2P f.name hm (List.mem_append_left _ hf1b)
        dsimp only [Γplain, sfCanonΓplain, sfCanonΓSyncPlain, sfCanonΓ2Plain] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2] at hΓ
        dsimp only [extendSemEnv] at hΓ; rw [ite_eq_right h3] at hΓ
        have hwp := foldFnEnv_wp (foldFnEnv_xFree _ _ _ _) (hDom1 ro) d.hnd1b d.hdisj1b
          f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass1_le d ro).2.1
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx)
          _ m hwp⟩
      hL2PlainRef := fun ro _ f hf xs m P E hΓ => by
        have hf2 : f.name ∈ L2PlainMod.fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ lkSfModeVSrc_fns.map Fn.name := fun hm =>
          d.hdisjMv f.name hm (List.mem_append_right _ (List.mem_append_left _ hf2))
        have h2 : f.name ∉ (["lk_sf_sync_ctx_env"] : List Sym) := fun hm =>
          d.hdisjSync f.name hm (List.mem_append_left _ hf2)
        dsimp only [Γplain, sfCanonΓplain, sfCanonΓSyncPlain, sfCanonΓ2Plain] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2] at hΓ
        dsimp only [extendSemEnv] at hΓ; rw [ite_eq_left hf2] at hΓ
        exact deps.hSemPlainXMono (Γplain ro) (envXFree_to_xMono (foldFnEnv_xFree _ _ _ _))
          f.name f.as f.rs xs m P _ E (fun _ _ _ _ hx => False.elim hx)
          (deps.hSemPlainMono _ _ (sfCanon_pass1_le d ro).2.1 f.name f.as f.rs xs m P _ hΓ)
      hSyncPlain := fun ro f hf => ⟨by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf
        exact lk_sf_sync_ctx_env_wf, fun xs m P E hΓ => by
        have hfSy : f.name ∈ (["lk_sf_sync_ctx_env"] : List Sym) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          subst hf; exact List.mem_cons_self
        have h1 : f.name ∉ lkSfModeVSrc_fns.map Fn.name := fun hm =>
          d.hdisjMv f.name hm (List.mem_append_left _ hfSy)
        dsimp only [Γplain, sfCanonΓplain] at hΓ; rw [foldFnEnv_eq_of_not_mem h1] at hΓ
        have hwp := foldFnEnv_wp (extendSemEnv_xFree _ _ _)
          (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro)))
          (show ([lk_sf_sync_ctx_env].map Fn.name).Nodup from
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
          d.hdisjSync f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass1_le d ro).2.2
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx)
          _ m hwp⟩
      hModeV := fun ro f hf => ⟨lkSfModeVSrc_fns_wf f hf, fun xs m P E hΓ => by
        have hwp := foldFnEnv_wp (foldFnEnv_xFree _ _ _ _)
          (envDomSub_foldFn (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro))))
          d.hndMv d.hdisjMv f hf xs m P E hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
          (codeSpec_le_singleton fun _ _ _ _ h => (sfCanon_pass1_le d ro).1 _ _ _ _ _ _ _ h)
          (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
      hL1 := fun ro _ f hf => ⟨deps.hL1Wf f hf, fun xs m P E hΓ => by
        have hf1 : f.name ∈ L1Mod.fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => d.hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ hf1)))))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => d.hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ hf1))))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => d.hdisj3aPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hf1)))
        have h4 : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name := fun hm => d.hdisj3aPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _ hf1))
        have h5 : f.name ∉ L2Mod.fns.map Fn.name := fun hm =>
          d.hdisj2 f.name hm (List.mem_append_right _ hf1)
        have h6 : f.name ∉ lkSfAccHookMod.fns.map Fn.name := fun hm => d.hdisj1b f.name hm hf1
        dsimp only [Γ, sfCanonΓ, sfCanonΓ3bPre, sfCanonΓ3a, sfCanonΓ3aPre, sfCanonΓ2,
          sfCanonΓ1b] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2,
          foldFnEnv_eq_of_not_mem h3, foldFnEnv_eq_of_not_mem h4] at hΓ
        dsimp only [extendSemEnv] at hΓ
        rw [ite_eq_right h5, foldFnEnv_eq_of_not_mem h6] at hΓ
        have hwp := foldFnEnv_wp (fun _ _ _ _ _ _ _ _ h => False.elim h) envDomSub_bot
          d.hnd1 (fun _ _ h => nomatch h) f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass2_le d modeV ro).1
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx)
          _ m hwp⟩
      hL1b := fun ro _ f hf => ⟨lkSfAccHook_fns_wf f hf, fun xs m P E hΓ => by
        have hf1b : f.name ∈ lkSfAccHookMod.fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => d.hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ hf1b)))))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => d.hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ hf1b))))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => d.hdisj3aPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hf1b)))
        have h4 : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name := fun hm => d.hdisj3aPre f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf1b))
        have h5 : f.name ∉ L2Mod.fns.map Fn.name := fun hm =>
          d.hdisj2 f.name hm (List.mem_append_left _ hf1b)
        dsimp only [Γ, sfCanonΓ, sfCanonΓ3bPre, sfCanonΓ3a, sfCanonΓ3aPre, sfCanonΓ2] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2,
          foldFnEnv_eq_of_not_mem h3, foldFnEnv_eq_of_not_mem h4] at hΓ
        dsimp only [extendSemEnv] at hΓ; rw [ite_eq_right h5] at hΓ
        have hwp := foldFnEnv_wp (foldFnEnv_xFree _ _ _ _) (hDom1 ro) d.hnd1b d.hdisj1b
          f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass2_le d modeV ro).2.1
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx)
          _ m hwp⟩
      hL2Ref := fun ro _ f hf xs m P E hΓ => by
        have hf2 : f.name ∈ L2Mod.fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => d.hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ hf2))))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => d.hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hf2)))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => d.hdisj3aPost f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf2))
        have h4 : f.name ∉ lkSfIndHelperSrc_fns.map Fn.name := fun hm => d.hdisj3aPre f.name hm
          (List.mem_append_left _ hf2)
        dsimp only [Γ, sfCanonΓ, sfCanonΓ3bPre, sfCanonΓ3a, sfCanonΓ3aPre, sfCanonΓ2] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2,
          foldFnEnv_eq_of_not_mem h3, foldFnEnv_eq_of_not_mem h4] at hΓ
        dsimp only [extendSemEnv] at hΓ; rw [ite_eq_left hf2] at hΓ
        exact deps.hSemXMono (Γ ro) (envXFree_to_xMono (foldFnEnv_xFree _ _ _ _))
          f.name f.as f.rs xs m P _ E (fun _ _ _ _ hx => False.elim hx)
          (deps.hSemMono _ _ (sfCanon_pass2_le d modeV ro).2.1 f.name f.as f.rs xs m P _ hΓ)
      hL3aPre := fun ro _ f hf => ⟨lkSfIndHelperSrc_fns_wf f hf, fun xs m P E hΓ => by
        have hf3ap : f.name ∈ lkSfIndHelperSrc_fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => d.hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hf3ap)))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => d.hdisj3bPre f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf3ap))
        have h3 : f.name ∉ sf3aPostFns.map Fn.name := fun hm => d.hdisj3aPost f.name hm
          (List.mem_append_left _ hf3ap)
        dsimp only [Γ, sfCanonΓ, sfCanonΓ3bPre, sfCanonΓ3a] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2,
          foldFnEnv_eq_of_not_mem h3] at hΓ
        have hwp := foldFnEnv_wp (extendSemEnv_xFree _ _ _)
          (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro))) d.hnd3aPre d.hdisj3aPre
          f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass2_le d modeV ro).2.2.1
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx)
          _ m hwp⟩
      hL3aPost := fun ro _ f hf => ⟨lkSfIndLayer_fns_wf f (by
          rw [sfSplit3a_fns_eq]; exact List.mem_append_right _ hf), fun xs m P E hΓ => by
        have hf3a : f.name ∈ sf3aPostFns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm => d.hdisj3bPost f.name hm
          (List.mem_append_right _ (List.mem_append_left _ hf3a))
        have h2 : f.name ∉ lkSfAdCbSrc_fns.map Fn.name := fun hm => d.hdisj3bPre f.name hm
          (List.mem_append_left _ hf3a)
        dsimp only [Γ, sfCanonΓ, sfCanonΓ3bPre] at hΓ
        rw [foldFnEnv_eq_of_not_mem h1, foldFnEnv_eq_of_not_mem h2] at hΓ
        have hwp := foldFnEnv_wp (foldFnEnv_xFree _ _ _ _)
          (envDomSub_foldFn (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro))))
          d.hnd3aPost d.hdisj3aPost f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass2_le d modeV ro).2.2.2.1
          (codeSpec_le_fns (sfCanon_pass2_le d modeV ro).2.2.1) (fun _ _ hq => hq)
          (fun _ _ _ _ hx => False.elim hx) _ m hwp⟩
      hL3bPre := fun ro _ f hf => ⟨lkSfAdCbSrc_fns_wf f hf, fun xs m P E hΓ => by
        have hf3bp : f.name ∈ lkSfAdCbSrc_fns.map Fn.name := List.mem_map_of_mem hf
        have h1 : f.name ∉ sf3bPostFns.map Fn.name := fun hm =>
          d.hdisj3bPost f.name hm (List.mem_append_left _ hf3bp)
        dsimp only [Γ, sfCanonΓ] at hΓ; rw [foldFnEnv_eq_of_not_mem h1] at hΓ
        have hwp := foldFnEnv_wp (foldFnEnv_xFree _ _ _ _)
          (envDomSub_foldFn (envDomSub_foldFn
            (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro)))))
          d.hnd3bPre d.hdisj3bPre f hf xs m P _ hΓ
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (sfCanon_pass2_le d modeV ro).2.2.2.2
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx)
          _ m hwp⟩
      hL3bPost := fun ro _ f hf => ⟨lkSfAdLayer_fns_wf f (by
          rw [sfSplit3b_fns_eq]; exact List.mem_append_right _ hf), fun xs m P E hΓ => by
        have hwp := foldFnEnv_wp (foldFnEnv_xFree _ _ _ _)
          (envDomSub_foldFn (envDomSub_foldFn (envDomSub_foldFn
            (envDomSub_extendSem (envDomSub_foldFn (hDom1 ro))))))
          d.hnd3bPost d.hdisj3bPost f hf xs m P E hΓ
        have hLeB := (sfCanon_pass2_le (semL2Plain := semL2Plain) (semL2 :=
          semL2) d modeV ro).2.2.2.2
        exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
          (codeSpec_le_union (codeSpec_le_fns hLeB)
            (codeSpec_le_union (codeSpec_le_singleton fun _ _ _ _ h => hLeB _ _ _ _ _ _ _ h)
              (codeSpec_le_union (codeSpec_le_singleton fun _ _ _ _ h => hLeB _ _ _ _ _ _ _ h)
                fun _ _ _ _ _ _ _ h => h)))
          (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
      hbody := fun hmem ro _ xs m Q hwp => sfCanon_hbody_ok d modeV hmem ro xs m Q hwp }

/-- Lift any Layer-1 semantic derivation into `sfCanonΓ`. -/
theorem sfCanonΓ_of_L1 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool)
    (ro : RoState) :
    Env.le (sfCanonΓL1 L1Mod ro)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  (sfCanon_pass2_le (sf5StageDisj_of_deps deps) modeV ro).1

/-- Lift any Layer-1b semantic derivation into `sfCanonΓ`. -/
theorem sfCanonΓ_of_L1b {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool)
    (ro : RoState) :
    Env.le (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  (sfCanon_pass2_le (sf5StageDisj_of_deps deps) modeV ro).2.1

/-- Lift any Layer-3a semantic derivation into `sfCanonΓ`. -/
theorem sfCanonΓ_of_L3a {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool)
    (ro : RoState) :
    Env.le (sfCanonΓ3a L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  (sfCanon_pass2_le (sf5StageDisj_of_deps deps) modeV ro).2.2.2.1

/-- Lift any Layer-3b-pre callback semantic derivation into `sfCanonΓ`. -/
theorem sfCanonΓ_of_L3bPre {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool)
    (ro : RoState) :
    Env.le (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :=
  (sfCanon_pass2_le (sf5StageDisj_of_deps deps) modeV ro).2.2.2.2

/-- Lift any Layer-2 `semL2 (sfCanonΓ1b ...)` semantic derivation into `sfCanonΓ`. -/
theorem sfCanonΓ_of_L2 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool)
    (ro : RoState) {f : Fn} (hf : f ∈ L2Mod.fns) {xs : Tup Val f.as} {m : Mem 64}
    {P : Post f.rs} {E : XPost}
    (h : semL2 (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) f.name f.as f.rs xs m P
      (fun _ _ _ _ => False)) :
    sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro f.name f.as f.rs xs m P E := by
  have d := sf5StageDisj_of_deps deps
  have hDom1 : EnvDomSub (sfCanonΓL1 L1Mod ro) (L1Mod.fns.map Fn.name) := by
    dsimp only [sfCanonΓL1]
    simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := L1Mod.fns) envDomSub_bot
  have hDom2 := envDomSub_extendSem (names := L2Mod.fns.map Fn.name) (sem := semL2)
    (envDomSub_foldFn (ro := ro) (Ψ := sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (fns := lkSfAccHookMod.fns) hDom1)
  have h3 := foldFnEnv_le (ro := ro) (Ψ := sfBotCodeSpec)
    (extendSemEnv_xFree _ _ _) hDom2 d.hnd3aPre d.hdisj3aPre
  have h3aG := (sfCanon_pass2_le (semL2Plain := semL2Plain) (semL2 := semL2) d modeV ro).2.2.1
  have h2 : sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro f.name f.as f.rs xs m P
      (fun _ _ _ _ => False) := by
    dsimp only [sfCanonΓ2, extendSemEnv]
    rw [ite_eq_left (List.mem_map_of_mem hf)]
    exact h
  exact h3aG _ _ _ _ _ _ _ (h3 _ _ _ _ _ _ _ h2)

end

private theorem lkSfFullWpCanon_std3_bundle : True := by
  let _ := @linkedCertSccTables_sem_mono
  let _ := @linkedCertSccTables_sem_xMono
  let _ := @func_wpRoInd_callsOk_conseq
  let _ := @foldFnEnv_wp
  let _ := @lk_sf_popcnt64_swar_val_eq_cpop
  let _ := @lk_sf_popcnt64_swar_wp
  let _ := @sfReplacePopcnt64Fn_wpRoInd
  let _ := @foldFnEnv_rtLive_le_swar
  let _ := @sf5StageCanonOk_of_deps
  let _ := @sfCanonΓ_of_L1
  let _ := @sfCanonΓ_of_L1b
  let _ := @sfCanonΓ_of_L2
  let _ := @sfCanonΓ_of_L3a
  let _ := @sfCanonΓ_of_L3bPre
  trivial

#assert_std3 lkSfFullWpCanon_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
