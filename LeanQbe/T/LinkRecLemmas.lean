module

public import LeanQbe.T.LinkRec
public import LeanQbe.T.MainLemmas
public import LeanQbe.T.AbiLemmas
import LeanQbe.T.OptLemmas
import LeanQbe.T.LegalLemmas
import LeanQbe.T.RegaLemmas

/-!
# Soundness of `LeanQbe.T.LinkRec`

* **Source/IR cyclic linking**: `callsOkRec_of_checkCyclic`, signature isolation for
  `Env.ofModuleRec`, `Env.sound_rec_at`, `Env.sound_rec`, `Env.unfoldRecAt`,
  `Env.sound_rec_unfold` (by `Nat.strongRecOn`), `moduleRecOk_of_step`, and `Env.sound_rec_measure`.
* **Stack-bound & label uniqueness**: `calleesBoundRec_ge`, `calleesBoundRec_mem`,
  `checkAndBoundRecExt_spec`, `compileModuleRecAux_mem`, `compileModuleRecAux_code_labels`,
  and `compileModuleRec_labelsUnique`.
* **Machine linking (`CompiledRec` & `link_rec_compiled`)**: `compileRecChecked` (+ `WithLabels`),
  `compileRec_sound`, `link_rec_compiled`, `link_rec_compiled_host`, `link_rec_compiled_src`,
  `link_rec_compiled_src_noExit` (by `Nat.strongRecOn`), and `TargetInit.run_rec_*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LinkRec

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Cyclic `Module` Checks, Signature Isolation, and `Env.sound_rec` -/

theorem callsOkRec_of_checkCyclic {M : Module}
    (hchk : checkCyclic M = true) (hwf : ∀ fn ∈ M.fns, fn.Wf) : CallsOkRec M := by
  simp only [checkCyclic, Bool.and_eq_true, List.all_eq_true] at hchk
  exact ⟨Module.namesNodup_of_checkNamesNodup hchk.1, fun fn hfn =>
    ⟨hwf fn hfn, Fn.callsOk_of_checkCallsOk (hchk.2 fn hfn)⟩⟩

private theorem mem_fns_sig_mem_sigs {M : Module} {e : SigEntry}
    (h : e ∈ M.fns.map Fn.sig) : e ∈ M.sigs :=
  List.mem_append_left _ h

private theorem mem_externs_sig_mem_sigs {M : Module} {e : SigEntry}
    (h : e ∈ M.externs.map Extern.sig) : e ∈ M.sigs :=
  List.mem_append_right _ h

theorem Env.ofModuleRec_empty_off_sig {M : Module} (hnd : M.namesNodup)
    (Γrec : Nat → Env) (Γext : Env) {fn : Fn} (hfn : fn ∈ M.fns)
    {as bs : List Ty} (hne : (as, bs) ≠ (fn.as, fn.rs))
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    ¬ Env.ofModuleRec M Γrec Γext fn.name as bs xs m Q X := by
  rintro (⟨hsig, _⟩ | ⟨hsig, _⟩)
  · have h := mem_unique_fst (sigs_map_fst M ▸ hnd)
      (mem_fns_sig_mem_sigs hsig) (mem_fns_sig_mem_sigs (List.mem_map_of_mem hfn))
    exact hne (Prod.ext h.1 h.2)
  · have h := mem_unique_fst (sigs_map_fst M ▸ hnd)
      (mem_externs_sig_mem_sigs hsig) (mem_fns_sig_mem_sigs (List.mem_map_of_mem hfn))
    exact hne (Prod.ext h.1 h.2)

theorem Env.ofModuleRec_empty_off_extern_sig {M : Module} (hnd : M.namesNodup)
    (Γrec : Nat → Env) (Γext : Env) {ex : Extern} (hex : ex ∈ M.externs)
    {as bs : List Ty} (hne : (as, bs) ≠ (ex.as, ex.rs))
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    ¬ Env.ofModuleRec M Γrec Γext ex.name as bs xs m Q X := by
  rintro (⟨hsig, _⟩ | ⟨hsig, _⟩)
  · have h := mem_unique_fst (sigs_map_fst M ▸ hnd)
      (mem_fns_sig_mem_sigs hsig) (mem_externs_sig_mem_sigs (List.mem_map_of_mem hex))
    exact hne (Prod.ext h.1 h.2)
  · have h := mem_unique_fst (sigs_map_fst M ▸ hnd)
      (mem_externs_sig_mem_sigs hsig) (mem_externs_sig_mem_sigs (List.mem_map_of_mem hex))
    exact hne (Prod.ext h.1 h.2)

theorem Env.ofModuleRec_empty_undeclared {M : Module} (Γrec : Nat → Env) (Γext : Env)
    {f : Sym} (hf : f ∉ M.names) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    ¬ Env.ofModuleRec M Γrec Γext f as bs xs m Q X := by
  rintro (⟨hsig, _⟩ | ⟨hsig, _⟩)
  · exact hf (sigs_map_fst M ▸ List.mem_map.mpr ⟨(f, as, bs), mem_fns_sig_mem_sigs hsig, rfl⟩)
  · exact hf (sigs_map_fst M ▸
      List.mem_map.mpr ⟨(f, as, bs), mem_externs_sig_mem_sigs hsig, rfl⟩)

theorem Env.stepRec_le_ofModuleRec {M : Module} {Γrec : Nat → Env} {Γext : Env} {k : Nat}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.stepRec (M.fns.map Fn.sig) (M.externs.map Extern.sig) Γrec Γext k
      f as bs xs m Q X) :
    Env.ofModuleRec M Γrec Γext f as bs xs m Q X := by
  rcases h with ⟨hsig, k', _, hΓ⟩ | ⟨hsig, hΓ⟩
  · exact Or.inl ⟨hsig, k', hΓ⟩
  · exact Or.inr ⟨hsig, hΓ⟩

/-- Every measure-`k` spec in a `ModuleRecOk` module satisfies `Func.wp` under the closed
environment `Env.ofModuleRec M Γrec Γext`. -/
theorem Env.sound_rec_at {Γrec : Nat → Env} {Γext : Env} {M : Module}
    (hM : ModuleRecOk Γrec Γext M) :
    ∀ (k : Nat) (fn : Fn), fn ∈ M.fns → ∀ xs m Q X,
      Γrec k fn.name fn.as fn.rs xs m Q X →
      Func.wp (Env.ofModuleRec M Γrec Γext) fn.body xs m Q X := by
  intro k fn hfn xs m Q X hspec
  exact wp_env_mono (fun _ _ _ _ _ _ _ hg => Env.stepRec_le_ofModuleRec hg) _ m
    ((hM.fnsOk fn hfn).2.2 k xs m Q X hspec)

private theorem fn_name_not_mem_externs {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {as bs : List Ty} :
    (fn.name, as, bs) ∉ M.externs.map Extern.sig := by
  intro hex
  have hdisj := (List.nodup_append.mp hnd).2.2
  have h1 : fn.name ∈ M.fns.map Fn.name := List.mem_map_of_mem hfn
  obtain ⟨ex, hexm, heq⟩ := List.mem_map.mp hex
  have h2 : ex.name ∈ M.externs.map Extern.name := List.mem_map_of_mem hexm
  exact hdisj fn.name h1 ex.name h2 (congrArg Prod.fst heq).symm

/-- Closed environment satisfaction for `Env.ofModuleRec M Γrec Γext`: every function `fn ∈ M.fns`
respects `Func.wp (Env.ofModuleRec M Γrec Γext)`. -/
theorem Env.sound_rec {Γrec : Nat → Env} {Γext : Env} {M : Module}
    (hM : ModuleRecOk Γrec Γext M) :
    ∀ (fn : Fn), fn ∈ M.fns → ∀ xs m Q X,
      Env.ofModuleRec M Γrec Γext fn.name fn.as fn.rs xs m Q X →
      Func.wp (Env.ofModuleRec M Γrec Γext) fn.body xs m Q X := by
  intro fn hfn xs m Q X hspec
  rcases hspec with ⟨_, k, hΓ⟩ | ⟨hsig, _⟩
  · exact Env.sound_rec_at hM k fn hfn xs m Q X hΓ
  · exact absurd hsig (fn_name_not_mem_externs hM.nodup hfn)

/-- `k`-step semantic unfolding of `M` over fixed external environment `Γext`:
at `k = 0`, only external calls in `M.externs` are permitted; at `k + 1`, cyclic callees
in `M.fns` may invoke steps `≤ k`. -/
@[expose] def Env.unfoldRecBelow (M : Module) (Γext : Env) (n : Nat) : Env :=
  Nat.rec
    (fun f as bs xs m Q X =>
      (f, as, bs) ∈ M.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    (fun _ prev f as bs xs m Q X =>
      prev f as bs xs m Q X ∨
      ((f, as, bs) ∈ M.fns.map Fn.sig ∧ ∃ fn ∈ M.fns, fn.name = f ∧
        ∃ (ha : fn.as = as) (hr : fn.rs = bs),
          Func.wp prev fn.body (ha ▸ xs) m (hr ▸ Q) X))
    n

/-- Measure-`k` semantic environment for `M`: executes `fn ∈ M.fns` against `k` unrolled steps. -/
@[expose] def Env.unfoldRecAt (M : Module) (Γext : Env) (k : Nat) : Env :=
  Env.unfoldRecBelow M Γext (k + 1)

private theorem unfoldRecBelow_mono {M : Module} {Γext : Env} :
    ∀ {j k : Nat}, j ≤ k → ∀ f as bs xs m Q X,
      Env.unfoldRecBelow M Γext j f as bs xs m Q X →
      Env.unfoldRecBelow M Γext k f as bs xs m Q X := by
  intro j k; induction k with
  | zero => intro hjk f as bs xs m Q X h; cases Nat.le_zero.mp hjk; exact h
  | succ k ih =>
    intro hjk f as bs xs m Q X h
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact h
    · exact Or.inl (ih (Nat.lt_succ_iff.mp hlt) f as bs xs m Q X h)

/-- Strong induction on fuel `k`: every `ModuleRecOk Γrec Γext M` refines the unrolled
semantic environment `Env.unfoldRecAt M Γext k`. -/
theorem Env.sound_rec_unfold {Γrec : Nat → Env} {Γext : Env} {M : Module}
    (hM : ModuleRecOk Γrec Γext M) :
    ∀ (k : Nat) (fn : Fn), fn ∈ M.fns → ∀ xs m Q X,
      Γrec k fn.name fn.as fn.rs xs m Q X →
      Env.unfoldRecAt M Γext k fn.name fn.as fn.rs xs m Q X := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro fn hfn xs m Q X hspec
    have hwp := (hM.fnsOk fn hfn).2.2 k xs m Q X hspec
    refine Or.inr ⟨List.mem_map_of_mem hfn, fn, hfn, rfl, rfl, rfl, ?_⟩
    refine wp_env_mono (fun g as' bs' xs' m' Q' X' hg => ?_) _ m hwp
    rcases hg with ⟨hsig, j, hj, hΓ⟩ | ⟨hsig, hΓ⟩
    · obtain ⟨gfn, hgfn, hgeq⟩ := List.mem_map.mp hsig
      cases hgeq
      exact unfoldRecBelow_mono hj gfn.name gfn.as gfn.rs xs' m' Q' X'
        (ih j hj gfn hgfn xs' m' Q' X' hΓ)
    · exact unfoldRecBelow_mono (Nat.zero_le k) g as' bs' xs' m' Q' X' ⟨hsig, hΓ⟩

/-- Construct `ModuleRecOk Γrec Γext M` from `checkCyclic M = true`, per-function `Wf`, and
polymorphic-`Γ` step specs (`Γ` validating cyclic callees at `k' < k` and externs at `Γext`). -/
theorem moduleRecOk_of_step {Γrec : Nat → Env} {Γext : Env} {M : Module}
    (hchk : checkCyclic M = true) (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hstep : ∀ k : Nat, ∀ fn ∈ M.fns, ∀ (Γ : Env),
      (∀ g ∈ M.fns, ∀ k' < k, ∀ xs m Q X,
        Γrec k' g.name g.as g.rs xs m Q X → Γ g.name g.as g.rs xs m Q X) →
      (∀ ex ∈ M.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X → Γ ex.name ex.as ex.rs xs m Q X) →
      ∀ xs m Q X, Γrec k fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X) :
    ModuleRecOk Γrec Γext M := by
  obtain ⟨hnd, hok⟩ := callsOkRec_of_checkCyclic hchk hwf
  refine ⟨hnd, fun fn hfn => ?_⟩
  obtain ⟨hfwf, hfc⟩ := hok fn hfn
  refine ⟨hfwf, hfc, fun k xs m Q X hspec => ?_⟩
  refine hstep k fn hfn _ (fun g hg k' hk' xs' m' Q' X' hΓ => ?_)
    (fun ex hex xs' m' Q' X' hΓ => ?_) xs m Q X hspec
  · exact Or.inl ⟨List.mem_map_of_mem hg, k', hk', hΓ⟩
  · exact Or.inr ⟨List.mem_map_of_mem hex, hΓ⟩

private theorem spec_cast_wrap {as₁ as₂ bs₁ bs₂ : List Ty}
    (ha : as₁ = as₂) (hb : bs₁ = bs₂) {Γ : Env} {f : Sym}
    {xs : Tup Val as₁} {m : Mem 64} {Q : Post bs₁} {X : XPost}
    (h : Γ f as₂ bs₂ (ha ▸ xs) m (hb ▸ Q) X) : Γ f as₁ bs₁ xs m Q X := by
  subst ha; subst hb; exact h

private theorem envOfMeasureSpec_intro {as bs : List Ty} {P : Sym → Nat → Spec as bs}
    {k : Nat} {g : Fn} (hga : g.as = as) (hgb : g.rs = bs)
    {xs' : Tup Val as} {m' : Mem 64} {Q' : Post bs} {X' : XPost}
    (hp : P g.name k xs' m' Q' X') :
    envOfMeasureSpec P k g.name g.as g.rs (hga.symm ▸ xs') m' (hgb.symm ▸ Q') X' := by
  refine ⟨hga, hgb, ?_⟩
  subst hga; subst hgb; exact hp

/-- Convenience `Env.sound_rec` wrapper for a single-signature spec family
`P : Sym → Nat → Spec as bs`. -/
theorem Env.sound_rec_measure {as bs : List Ty} (P : Sym → Nat → Spec as bs)
    (Γext : Env) {M : Module} (hchk : checkCyclic M = true)
    (hwf : ∀ fn ∈ M.fns, fn.Wf) (hsig : ∀ fn ∈ M.fns, fn.as = as ∧ fn.rs = bs)
    (hstep : ∀ k : Nat, ∀ fn ∈ M.fns, ∀ (ha : fn.as = as) (hb : fn.rs = bs) (Γ : Env),
      (∀ g ∈ M.fns, ∀ k' < k, ∀ xs m Q X,
        P g.name k' xs m Q X → Γ g.name as bs xs m Q X) →
      (∀ ex ∈ M.externs, ∀ xs m Q X,
        Γext ex.name ex.as ex.rs xs m Q X → Γ ex.name ex.as ex.rs xs m Q X) →
      ∀ xs m Q X, P fn.name k xs m Q X →
        Func.wp Γ fn.body (ha ▸ xs) m (hb ▸ Q) X) :
    ∀ fn ∈ M.fns, ∀ xs m Q X,
      Env.ofModuleRec M (envOfMeasureSpec P) Γext fn.name fn.as fn.rs xs m Q X →
      Func.wp (Env.ofModuleRec M (envOfMeasureSpec P) Γext) fn.body xs m Q X := by
  have hM : ModuleRecOk (envOfMeasureSpec P) Γext M := by
    refine moduleRecOk_of_step hchk hwf fun k fn hfn Γ hrec hext xs m Q X hspec => ?_
    rcases hspec with ⟨ha, hb, hp⟩
    have h1 := hstep k fn hfn ha hb Γ (fun g hg k' hk' xs' m' Q' X' gp => by
      obtain ⟨hga, hgb⟩ := hsig g hg
      have h2 := hrec g hg k' hk' (hga.symm ▸ xs') m' (hgb.symm ▸ Q') X'
        (envOfMeasureSpec_intro hga hgb gp)
      exact spec_cast_wrap hga.symm hgb.symm h2) hext (ha ▸ xs) m (hb ▸ Q) X hp
    clear hp
    subst ha; subst hb; exact h1
  exact Env.sound_rec hM

/-! ## 2. Stack-Bound, Label Uniqueness, and Compiler Helpers -/

theorem calleesBoundRec_ge {F raBytes : Nat} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} :
    ∀ {gs : List SigEntry} {n : Nat},
      calleesBoundRec F raBytes recSigs extCallees gs = some n → F ≤ n := by
  intro gs; induction gs with
  | nil => intro _ h; exact Option.some.inj h ▸ Nat.le_refl F
  | cons g gs ih =>
    intro n h; dsimp only [calleesBoundRec] at h; revert h
    cases recSigs.any (SigEntry.beq g)
    · rw [ite_eq_right Bool.false_ne_true]
      cases lookupBound extCallees g with | none => intro h; cases h | some bg =>
        cases calleesBoundRec F raBytes recSigs extCallees gs with
        | none => intro h; cases h | some rest =>
          intro h; cases Option.some.inj h
          exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            (Nat.le_max_left _ rest)
    · rw [ite_eq_left rfl]; intro h
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

theorem calleesBoundRec_mem {F raBytes : Nat} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} :
    ∀ {gs : List SigEntry} {n : Nat},
      calleesBoundRec F raBytes recSigs extCallees gs = some n →
      ∀ g ∈ gs,
        (g ∈ recSigs ∧ F + raBytes ≤ n) ∨
        (g ∉ recSigs ∧ ∃ bg, lookupBound extCallees g = some bg ∧ F + raBytes + bg ≤ n) := by
  intro gs; induction gs with
  | nil => intro _ _ _ h; cases h
  | cons g₀ gs ih =>
    intro n h g hmem; dsimp only [calleesBoundRec] at h; revert h
    cases hrec : recSigs.any (SigEntry.beq g₀)
    · rw [ite_eq_right Bool.false_ne_true]
      cases hlk : lookupBound extCallees g₀ with | none => intro h; cases h | some bg =>
        cases hrest : calleesBoundRec F raBytes recSigs extCallees gs with
        | none => intro h; cases h | some rest =>
          intro h; cases Option.some.inj h
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hnr : g ∉ recSigs := fun hg =>
              Bool.false_ne_true
                (hrec.symm.trans (List.any_eq_true.mpr ⟨g, hg, SigEntry.beq_iff_eq.mpr rfl⟩))
            exact Or.inr ⟨hnr, bg, hlk, Nat.le_max_left _ _⟩
          · rcases ih hrest g hmem' with ⟨h1, h2⟩ | ⟨h1, bg', h2, h3⟩
            · exact Or.inl ⟨h1, Nat.le_trans h2 (Nat.le_max_right _ _)⟩
            · exact Or.inr ⟨h1, bg', h2, Nat.le_trans h3 (Nat.le_max_right _ _)⟩
    · rw [ite_eq_left rfl]; intro h
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · obtain ⟨s, hs, heq⟩ := List.any_eq_true.mp hrec
        exact Or.inl ⟨SigEntry.beq_iff_eq.mp heq ▸ hs, Nat.le_max_left _ _⟩
      · rcases ih hrest g hmem' with ⟨h1, h2⟩ | ⟨h1, bg, h2, h3⟩
        · exact Or.inl ⟨h1, Nat.le_trans h2 (Nat.le_max_right _ _)⟩
        · exact Or.inr ⟨h1, bg, h2, Nat.le_trans h3 (Nat.le_max_right _ _)⟩

theorem checkAndBoundRecExt_spec {I : Isa} {raBytes : Nat} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {h : I.Hints}
    {ext : Rega.Ext} {b step : Nat}
    (hc : checkAndBoundRecExt I raBytes recSigs extCallees exits nX h ext = some (b, step)) :
    step = I.frame.frameSize h.totalSlots + raBytes ∧
      I.frame.frameSize h.totalSlots ≤ b ∧
      (∀ g ∈ ext.callees,
        (g ∈ recSigs ∧ I.frame.frameSize h.totalSlots + raBytes ≤ b) ∨
        (g ∉ recSigs ∧ ∃ bg, lookupBound extCallees g = some bg ∧
          I.frame.frameSize h.totalSlots + raBytes + bg ≤ b)) ∧
      (∀ g ∈ ext.exits, g ∈ exits ∧ nX ≤ b) := by
  dsimp only [checkAndBoundRecExt] at hc
  cases hcb : calleesBoundRec (I.frame.frameSize h.totalSlots) raBytes recSigs extCallees
      ext.callees with
  | none => rw [hcb] at hc; cases hc
  | some n₁ =>
    rw [hcb] at hc; dsimp only at hc
    cases hex : ext.exits.all (fun g => exits.contains g) with
    | false => rw [hex] at hc; cases hc
    | true =>
      rw [hex, ite_eq_left rfl] at hc
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      have hge := calleesBoundRec_ge hcb
      have hle_b : n₁ ≤ if ext.exits.isEmpty then n₁ else Nat.max n₁ nX := by
        cases ext.exits.isEmpty
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _
      refine ⟨rfl, Nat.le_trans hge hle_b, fun g hg => ?_, fun g hg => ?_⟩
      · rcases calleesBoundRec_mem hcb g hg with ⟨h1, h2⟩ | ⟨h1, bg, h2, h3⟩
        · exact Or.inl ⟨h1, Nat.le_trans h2 hle_b⟩
        · exact Or.inr ⟨h1, bg, h2, Nat.le_trans h3 hle_b⟩
      · refine ⟨List.contains_iff_mem.mp (List.all_eq_true.mp hex g hg), ?_⟩
        have hne : ext.exits.isEmpty = false := by
          cases he : ext.exits with | nil => rw [he] at hg; cases hg | cons _ _ => rfl
        rw [hne, ite_eq_right Bool.false_ne_true]; exact Nat.le_max_right _ _

private theorem compileModuleRecAux_cons_elim {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f : Fn} {fs : List Fn} {hint : I.Hints} {hs : List I.Hints}
    {res : List I.Directive × Nat × Nat}
    (h : compileModuleRecAux I lt raBytes recSigs extCallees exits nX (f :: fs) (hint :: hs) =
      .ok res)
    {P : List I.Directive × Nat × Nat → Prop}
    (hk : ∀ c bf sf cs brest srest,
      Rega.lowerFn I hint (f.mid lt).ext (f.mid lt) = .ok c →
      checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint (f.mid lt).ext =
        some (bf, sf) →
      compileModuleRecAux I lt raBytes recSigs extCallees exits nX fs hs =
        .ok (cs, brest, srest) →
      P (I.postPair c ++ cs, Nat.max bf brest, Nat.max sf srest)) : P res := by
  dsimp only [compileModuleRecAux] at h; revert h
  cases hl : Rega.lowerFn I hint (f.mid lt).ext (f.mid lt) with
  | error _ => intro h; cases h | ok c =>
    cases hchk : checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint (f.mid lt).ext with
    | none => intro h; cases h | some bfsf =>
      rcases bfsf with ⟨bf, sf⟩; dsimp only
      cases hrest : compileModuleRecAux I lt raBytes recSigs extCallees exits nX fs hs with
      | error _ => intro h; cases h | ok r =>
        rcases r with ⟨cs, brest, srest⟩; intro h
        exact Except.ok.inj h ▸ hk c bf sf cs brest srest hl hchk hrest

private theorem compileModuleRec_elim {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {base step : Nat}
    (h : compileModuleRec I lt raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, base, step))
    {P : Prop}
    (hk : extCallees.any (fun p => fs.any (fun f => f.name == p.1.1)) = false →
      compileModuleRecAux I lt raBytes
        (fs.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)))
        extCallees exits nX fs hints = .ok (code, base, step) →
      base + fuel * step ≤ maxBound → maxBound ≤ 2 ^ 64 →
      base + fuel * step + raBytes ≤ 2 ^ 64 → P) : P := by
  dsimp only [compileModuleRec] at h; revert h
  cases hcol : extCallees.any (fun p => fs.any (fun f => f.name == p.1.1))
  · rw [ite_eq_right Bool.false_ne_true]
    cases haux : compileModuleRecAux I lt raBytes
        (fs.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)))
        extCallees exits nX fs hints with
    | error _ => intro h; cases h | ok r =>
      rcases r with ⟨c', b', s'⟩; dsimp only
      cases hbd : (Nat.ble (b' + fuel * s') maxBound && Nat.ble maxBound (2 ^ 64) &&
          Nat.ble (b' + fuel * s' + raBytes) (2 ^ 64))
      · rw [ite_eq_right Bool.false_ne_true]; intro h; cases h
      · rw [ite_eq_left rfl]; intro h
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true] at hbd
        exact hk hcol haux (Nat.le_of_ble_eq_true hbd.1.1) (Nat.le_of_ble_eq_true hbd.1.2)
          (Nat.le_of_ble_eq_true hbd.2)
  · rw [ite_eq_left rfl]; intro h; cases h

theorem compileRec_of_compileModuleRecAux {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
    {nX : Nat} :
    ∀ {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {b s : Nat},
      compileModuleRecAux I lt raBytes recSigs extCallees exits nX fs hints = .ok (code, b, s) →
      compile I lt fs hints = .ok code := by
  intro fs; induction fs with
  | nil =>
    intro hints _ _ _ h; cases hints with
    | cons _ _ => cases h | nil => rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩; rfl
  | cons f fs ih =>
    intro hints _ _ _ h; cases hints with
    | nil => cases h | cons hint hs =>
      refine compileModuleRecAux_cons_elim h
        (P := fun r => compile I lt (f :: fs) (hint :: hs) = .ok r.1)
        fun c _ _ cs _ _ hl _ hrest => ?_
      have h1 : compileFn I lt hint f = .ok (I.postPair c) := by
        dsimp only [compileFn, compileFnWithMid]; rw [hl]
      have h2 := ih hrest
      dsimp only [compile] at h2 ⊢; dsimp only [compileList]; rw [h1, h2]

theorem compileRec_of_compileModuleRec {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {b s : Nat}
    (h : compileModuleRec I lt raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, b, s)) :
    compile I lt fs hints = .ok code :=
  compileModuleRec_elim h fun _ haux _ _ _ => compileRec_of_compileModuleRecAux haux

private theorem isInfixAt_append_right {α : Type} {c cs a : List α} {k : Nat}
    (h : a.IsInfixAt cs k) : a.IsInfixAt (c ++ cs) (c.length + k) := by
  obtain ⟨tail, htail⟩ := h
  exact ⟨tail, by rw [← List.drop_drop, List.drop_left' rfl, htail]⟩

theorem compileModuleRecAux_mem {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
    {nX : Nat} :
    ∀ {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {base step : Nat},
      compileModuleRecAux I lt raBytes recSigs extCallees exits nX fs hints =
        .ok (code, base, step) →
      ∀ f ∈ fs, ∃ hint c k_f bf sf,
        Rega.lowerFn I hint (f.mid lt).ext (f.mid lt) = .ok c ∧
        (I.postPair c).IsInfixAt code k_f ∧ k_f ≤ code.length ∧
        checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint (f.mid lt).ext =
          some (bf, sf) ∧
        bf ≤ base ∧ sf ≤ step := by
  intro fs; induction fs with
  | nil => intro _ _ _ _ _ _ hf; cases hf
  | cons g fs ih =>
    intro hints _ _ _ h f hf; cases hints with
    | nil => cases h | cons hint hs =>
      refine compileModuleRecAux_cons_elim h
        (P := fun r => ∃ hint c k_f bf sf,
          Rega.lowerFn I hint (f.mid lt).ext (f.mid lt) = .ok c ∧
          (I.postPair c).IsInfixAt r.1 k_f ∧ k_f ≤ r.1.length ∧
          checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint (f.mid lt).ext =
            some (bf, sf) ∧ bf ≤ r.2.1 ∧ sf ≤ r.2.2)
        fun c bf sf cs brest srest hl hchk hrest => ?_
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact ⟨hint, c, 0, bf, sf, hl, ⟨cs, rfl⟩, Nat.zero_le _, hchk,
          Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      · obtain ⟨hint', c', k', bf', sf', hl', hinf', hklen', hchk', hbf', hsf'⟩ := ih hrest f hf'
        exact ⟨hint', c', (I.postPair c).length + k', bf', sf', hl',
          isInfixAt_append_right hinf',
          by rw [List.length_append]; exact Nat.add_le_add_left hklen' _,
          hchk', Nat.le_trans hbf' (Nat.le_max_right _ _), Nat.le_trans hsf' (Nat.le_max_right _ _)⟩

private theorem label_disj_rec_cons {T : Target} {f : Fn} {fs : List Fn}
    {c cs : List T.Directive}
    (hnd : ∀ g ∈ fs, g.name ≠ f.name) (hfok : fnNameOk f.name = true)
    (hfsok : fs.all (fun g => fnNameOk g.name) = true)
    (hc_mem : ∀ (i : Nat) (l : Sym), c[i]? = some (T.frame.label l) →
      l = f.name ∨ ∃ a, l = Rega.lname f.name a)
    (hcs_mem : ∀ (i : Nat) (l : Sym), cs[i]? = some (T.frame.label l) →
      ∃ g ∈ fs, l = g.name ∨ ∃ a, l = Rega.lname g.name a)
    (i₁ j₁ : Nat) (l : Sym)
    (hi₁ : c[i₁]? = some (T.frame.label l)) (hj₁ : cs[j₁]? = some (T.frame.label l)) : False := by
  obtain ⟨g, hg, hlg⟩ := hcs_mem j₁ l hj₁; have hgok := List.all_eq_true.mp hfsok g hg
  rcases hc_mem i₁ l hi₁ with rfl | ⟨_, rfl⟩ <;> rcases hlg with hgl | ⟨_, hgl⟩
  · exact hnd g hg hgl.symm
  · exact lname_ne_cross hfok hgl.symm
  · exact lname_ne_cross hgok hgl
  · exact hnd g hg (lname_inj_cross hfok hgok hgl).1.symm

theorem compileModuleRecAux_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (lt : LegalTarget) (raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints}
      {code : List T.Directive} {b s : Nat},
      compileModuleRecAux T.toIsa lt raBytes recSigs extCallees exits nX fs hints =
        .ok (code, b, s) →
      (fs.map Fn.name).Nodup → fs.all (fun f => fnNameOk f.name) = true →
      (∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
      (∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        code[j]? = some (T.frame.label l) → i = j) := by
  intro fs; induction fs with
  | nil =>
    intro hints _ _ _ hcm _ _; cases hints with
    | cons _ _ => cases hcm | nil =>
      rcases Prod.mk.inj (Except.ok.inj hcm) with ⟨rfl, _⟩
      exact ⟨(fun _ _ hi => by cases hi), (fun _ _ _ hi => by cases hi)⟩
  | cons f fs ih =>
    intro hints _ _ _ hcm hnd hok; cases hints with
    | nil => cases hcm | cons _ _ =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
      simp only [List.all_cons, Bool.and_eq_true] at hok
      refine compileModuleRecAux_cons_elim hcm
        (P := fun r =>
          (∀ (i : Nat) (l : Sym), r.1[i]? = some (T.frame.label l) →
            ∃ g ∈ f :: fs, l = g.name ∨ ∃ a, l = Rega.lname g.name a) ∧
          (∀ (i j : Nat) (l : Sym), r.1[i]? = some (T.frame.label l) →
            r.1[j]? = some (T.frame.label l) → i = j))
        fun c _ _ _ _ _ hl _ hrest => ?_
      obtain ⟨ih_mem, ih_uniq⟩ := ih hrest hnd.2 hok.2
      have hc_mem := lowerFn_postPair_label_mem hcl hl
      exact ⟨fun i l hi => by
          rcases append_label_mem T.frame.label hc_mem ih_mem i l hi with h1 | ⟨g, hg, h2⟩
          · exact ⟨f, List.mem_cons_self, h1⟩
          · exact ⟨g, List.mem_cons_of_mem f hg, h2⟩,
        append_label_unique T.frame.label (lowerFn_postPair_labelsUnique hcl hl) ih_uniq
          (label_disj_rec_cons hnd.1 hok.1 hok.2 hc_mem ih_mem)⟩

theorem compileModuleRec_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    {lt : LegalTarget} {raBytes : Nat} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX fuel maxBound : Nat} {fs : List Fn} {hints : List T.toIsa.Hints}
    {code : List T.Directive} {base step : Nat}
    (hcm : compileModuleRec T.toIsa lt raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, base, step))
    (hnd : (fs.map Fn.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j :=
  compileModuleRec_elim hcm fun _ haux _ _ _ => by
    have hnd_split := List.nodup_append.mp hnd
    simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok
    obtain ⟨hmem, huniq⟩ := compileModuleRecAux_code_labels hcl lt raBytes _ extCallees exits nX
      haux hnd_split.1 hok.1
    refine append_label_unique T.frame.label huniq
      (fun i j l hi hj => nodup_getElem?_inj hnd_split.2.1 (exits_label_getElem? hcl hi)
        (exits_label_getElem? hcl hj)) fun i₁ k₂ l hi₁ hk₂ => ?_
    have hmemE := List.mem_of_getElem? (exits_label_getElem? hcl hk₂)
    obtain ⟨f, hf, rfl | ⟨_, hl_eq⟩⟩ := hmem i₁ l hi₁
    · exact hnd_split.2.2 f.name (List.mem_map_of_mem hf) f.name hmemE rfl
    · exact lname_ne_cross (List.all_eq_true.mp hok.2 l hmemE) hl_eq.symm

theorem compileModuleRec_bounds_le {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {base step : Nat}
    (h : compileModuleRec I lt raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, base, step)) :
    base + fuel * step ≤ maxBound ∧ maxBound ≤ 2 ^ 64 ∧ base + fuel * step + raBytes ≤ 2 ^ 64 :=
  compileModuleRec_elim h fun _ _ h1 h2 h3 => ⟨h1, h2, h3⟩

theorem checkCompileRecResult_parts {D : Type} {label : Sym → D} {progSmall : List D → Bool}
    {res : Except String (List D × Nat × Nat)} {fnNames exits : List Sym}
    (h : checkCompileRecResult label progSmall res fnNames exits = true) :
    res = .ok (extractRecCode res, extractRecBase res, extractRecStep res) ∧
      fnNames.all fnNameOk = true ∧ exits.all fnNameOk = true ∧
      (fnNames ++ exits).Nodup ∧ progSmall (extractRecCode res ++ exits.map label) = true := by
  cases res with
  | error _ => dsimp only [checkCompileRecResult] at h; cases h
  | ok cbs =>
    rcases cbs with ⟨c, b, s⟩
    dsimp only [checkCompileRecResult] at h; simp only [Bool.and_eq_true] at h
    unfold extractRecCode extractRecBase extractRecStep
    exact ⟨rfl, h.1.1.1, h.1.1.2, stringsNodup_nodup h.1.2, h.2⟩

theorem checkCompileRecWithLabels_parts {D : Type} {label : Sym → D}
    {labelsNodup progSmall : List D → Bool}
    {res : Except String (List D × Nat × Nat)} {exits : List Sym}
    (h : checkCompileRecResultWithLabels label labelsNodup progSmall res exits = true) :
    res = .ok (extractRecCode res, extractRecBase res, extractRecStep res) ∧
      labelsNodup (extractRecCode res ++ exits.map label) = true ∧
      progSmall (extractRecCode res ++ exits.map label) = true := by
  cases res with
  | error _ => dsimp only [checkCompileRecResultWithLabels] at h; cases h
  | ok cbs =>
    rcases cbs with ⟨c, b, s⟩
    dsimp only [checkCompileRecResultWithLabels] at h; simp only [Bool.and_eq_true] at h
    unfold extractRecCode extractRecBase extractRecStep
    exact ⟨rfl, h.1, h.2⟩

/-! ## 3. `CompiledRec`, `checkCompileRec`, and `link_rec_compiled` -/

set_option genSizeOf false in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Bundle of a compiled cyclic/mutually-recursive typed module on target `T`, constructed from a
single kernel evaluation of `checkCompileRec` (or `checkCompileRecWithLabels`). -/
structure CompiledRec (T : Target) (lt : LegalTarget) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX fuel : Nat) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048) where
  code : List T.Directive
  baseBound : Nat
  stepBound : Nat
  compileModuleRec_eq :
    compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, baseBound, stepBound)
  compile_eq : compile T.toIsa lt fs hints = .ok code
  bound_le : baseBound + fuel * stepBound ≤ maxBound
  maxBound_le : maxBound ≤ 2 ^ 64
  total_ra_le : baseBound + fuel * stepBound + T.frame.raBytes ≤ 2 ^ 64
  host : T.mach.Host
  prog_host : T.mach.prog host = code ++ exits.map T.frame.label
  labelsUnique : T.LabelsUnique host

namespace CompiledRec

variable {T : Target} {lt : LegalTarget} {extCallees : List (SigEntry × Nat)}
  {exits : List Sym} {nX fuel : Nat} {fs : List Fn} {hints : List T.toIsa.Hints}
  {maxBound : Nat}

/-- Stack bound at recursion measure `k`: `baseBound + k * stepBound`. -/
@[expose] def boundAt (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    (k : Nat) : Nat :=
  M.baseBound + k * M.stepBound

theorem boundAt_mono (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) : M.boundAt k₁ ≤ M.boundAt k₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_right M.stepBound hk) M.baseBound

theorem boundAt_le_max (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) : M.boundAt k ≤ maxBound :=
  Nat.le_trans (M.boundAt_mono hk) M.bound_le

theorem total_ra_le_at (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) : M.boundAt k + T.frame.raBytes ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.add_le_add_right (M.boundAt_mono hk) _) M.total_ra_le

theorem code_infix_host (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound) :
    M.code.IsInfixAt (T.mach.prog M.host) 0 := by
  rw [M.prog_host]; exact ⟨exits.map T.frame.label, rfl⟩

theorem defined_exit_host (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    {g : Sym} (hg : g ∈ exits) : T.Defined M.host g := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  refine ⟨M.code.length + i, ?_⟩
  rw [M.prog_host, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem hi]; rfl

end CompiledRec

/-- Single boolean predicate checked once by `t_kernel_rfl` for a cyclic/recursive module. -/
@[expose] def checkCompileRec (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel : Nat)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) : Bool :=
  checkCompileRecResult T.frame.label L.progSmall
    (compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints)
    (fs.map Fn.name) exits

/-- Construct `CompiledRec` from `checkCompileRec = true` and `hcl : Rega.LabelClean T.toIsa`. -/
@[expose] def compileRecChecked (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX fuel : Nat) (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (h : checkCompileRec T L lt extCallees exits nX fuel fs hints maxBound = true) :
    CompiledRec T lt extCallees exits nX fuel fs hints maxBound where
  code := extractRecCode
    (compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints)
  baseBound := extractRecBase
    (compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints)
  stepBound := extractRecStep
    (compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints)
  compileModuleRec_eq := (checkCompileRecResult_parts h).1
  compile_eq := compileRec_of_compileModuleRec (checkCompileRecResult_parts h).1
  bound_le := (compileModuleRec_bounds_le (checkCompileRecResult_parts h).1).1
  maxBound_le := (compileModuleRec_bounds_le (checkCompileRecResult_parts h).1).2.1
  total_ra_le := (compileModuleRec_bounds_le (checkCompileRecResult_parts h).1).2.2
  host := L.layoutOf
    (extractRecCode (compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel
        maxBound fs hints) ++ exits.map T.frame.label)
    (checkCompileRecResult_parts h).2.2.2.2
  prog_host := L.prog_layoutOf _ _
  labelsUnique := by
    have hp := checkCompileRecResult_parts h
    intro i j l hi hj; rw [L.prog_layoutOf _ hp.2.2.2.2] at hi hj
    exact compileModuleRec_labelsUnique hcl hp.1 hp.2.2.2.1
      (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.2.1, hp.2.2.1⟩) i j l hi hj

/-- Variant boolean predicate checking label uniqueness via `L.labelsNodup`. -/
@[expose] def checkCompileRecWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel : Nat)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) : Bool :=
  checkCompileRecResultWithLabels T.frame.label L.labelsNodup L.progSmall
    (compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints)
    exits

private def mkCompiledRecCore {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (code : List T.Directive) (baseBound stepBound : Nat)
    (hcm : compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, baseBound, stepBound))
    (hsm : L.progSmall (code ++ exits.map T.frame.label) = true)
    (hu : T.LabelsUnique (L.layoutOf (code ++ exits.map T.frame.label) hsm)) :
    CompiledRec T lt extCallees exits nX fuel fs hints maxBound where
  code := code; baseBound := baseBound; stepBound := stepBound
  compileModuleRec_eq := hcm; compile_eq := compileRec_of_compileModuleRec hcm
  bound_le := (compileModuleRec_bounds_le hcm).1
  maxBound_le := (compileModuleRec_bounds_le hcm).2.1
  total_ra_le := (compileModuleRec_bounds_le hcm).2.2
  host := L.layoutOf (code ++ exits.map T.frame.label) hsm
  prog_host := L.prog_layoutOf _ _; labelsUnique := hu

/-- Construct `CompiledRec` via `L.labelsNodup` and `L.labelsUnique_layoutOf`. -/
def compileRecCheckedWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel : Nat)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (h : checkCompileRecWithLabels T L lt extCallees exits nX fuel fs hints maxBound = true) :
    CompiledRec T lt extCallees exits nX fuel fs hints maxBound :=
  let res := compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints
  let hp := checkCompileRecWithLabels_parts h
  mkCompiledRecCore L (extractRecCode res) (extractRecBase res) (extractRecStep res) hp.1 hp.2.2
    (L.labelsUnique_layoutOf hp.2.2 hp.2.1)

/-- Metadata-only validity check over pre-evaluated literal `(code, baseBound, stepBound)` for a
cyclic module, avoiding repeated kernel `compileModuleRec` evaluation. -/
@[expose] def checkCompileRecLit {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (code : List D) (baseBound stepBound : Nat) (fnNames exits : List Sym) : Bool :=
  checkCompileRecResult label progSmall (.ok (code, baseBound, stepBound)) fnNames exits

/-- Variant of `checkCompileRecLit` checking label uniqueness via `labelsNodup`. -/
@[expose] def checkCompileRecWithLabelsLit {D : Type} (label : Sym → D)
    (labelsNodup progSmall : List D → Bool)
    (code : List D) (baseBound stepBound : Nat) (exits : List Sym) : Bool :=
  checkCompileRecResultWithLabels label labelsNodup progSmall (.ok (code, baseBound, stepBound))
    exits

theorem checkCompileRec_of_staged (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints}
    {code : List T.Directive} {baseBound stepBound : Nat}
    (hcm : compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, baseBound, stepBound))
    (hchk : checkCompileRecLit T.frame.label L.progSmall code baseBound stepBound
      (fs.map Fn.name) exits = true) :
    checkCompileRec T L lt extCallees exits nX fuel fs hints maxBound = true := by
  unfold checkCompileRec
  rw [hcm]
  exact hchk

theorem checkCompileRecWithLabels_of_staged (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints}
    {code : List T.Directive} {baseBound stepBound : Nat}
    (hcm : compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, baseBound, stepBound))
    (hchk : checkCompileRecWithLabelsLit T.frame.label L.labelsNodup L.progSmall code
      baseBound stepBound exits = true) :
    checkCompileRecWithLabels T L lt extCallees exits nX fuel fs hints maxBound = true := by
  unfold checkCompileRecWithLabels
  rw [hcm]
  exact hchk

theorem checkCompileRec_overflow_of_staged (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel fuel' maxBound : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints}
    {code : List T.Directive} {baseBound stepBound : Nat}
    (hcm : compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, baseBound, stepBound))
    (hover : Nat.ble (baseBound + fuel' * stepBound) maxBound = false) :
    checkCompileRec T L lt extCallees exits nX fuel' fs hints maxBound = false :=
  compileModuleRec_elim hcm fun hcol haux _ _ _ => by
    dsimp only [checkCompileRec, compileModuleRec]
    rw [hcol, ite_eq_right Bool.false_ne_true, haux]; dsimp only
    rw [hover, Bool.false_and, Bool.false_and, ite_eq_right Bool.false_ne_true]; rfl

/-- Construct a literal-backed `CompiledRec` bundle from pre-evaluated `(code, baseBound,
stepBound)` literals, a single `compileModuleRec` kernel proof `hcm`, and a fast metadata check
`hchk`. -/
def compileRecStaged (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX fuel : Nat) (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (code : List T.Directive) (baseBound stepBound : Nat)
    (hcm : compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, baseBound, stepBound))
    (hchk : checkCompileRecLit T.frame.label L.progSmall code baseBound stepBound
      (fs.map Fn.name) exits = true) :
    CompiledRec T lt extCallees exits nX fuel fs hints maxBound :=
  let hp := checkCompileRecResult_parts hchk
  let hsm : L.progSmall (code ++ exits.map T.frame.label) = true := by
    have h' := hp.2.2.2.2; unfold extractRecCode at h'; exact h'
  mkCompiledRecCore L code baseBound stepBound hcm hsm fun i j l hi hj => by
    rw [L.prog_layoutOf _ hsm] at hi hj
    exact compileModuleRec_labelsUnique hcl hcm hp.2.2.2.1
      (List.all_append.trans ((Bool.and_eq_true _ _).mpr ⟨hp.2.1, hp.2.2.1⟩)) i j l hi hj

private theorem compileModuleRec_disjoint {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {base step : Nat}
    (h : compileModuleRec I lt raBytes extCallees exits nX fuel maxBound fs hints =
      .ok (code, base, step)) :
    (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) ∧
      compileModuleRecAux I lt raBytes
        (fs.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)))
        extCallees exits nX fs hints = .ok (code, base, step) :=
  compileModuleRec_elim h fun hcol haux _ _ _ =>
    ⟨fun p hp hmem => by
      obtain ⟨f, hf, hnm⟩ := List.mem_map.mp hmem
      exact Bool.false_ne_true (hcol.symm.trans (List.any_eq_true.mpr
        ⟨p, hp, List.any_eq_true.mpr ⟨f, hf, beq_iff_eq.mpr hnm⟩⟩)),
     haux⟩

/-- Concatenate an acyclic `compileModule` program with a cyclic `compileModuleRec` program
whose function names are pairwise distinct and `fnNameOk`, yielding `T.LabelsUnique`. -/
theorem compileModule_append_rec_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (host : T.mach.Host) {lt₁ lt₂ : LegalTarget} {raBytes₁ raBytes₂ : Nat}
    {ext₁ ext₂ : List (SigEntry × Nat)} {exits₁ exits₂ : List Sym} {nX₁ nX₂ fuel maxBound : Nat}
    {fs₁ fs₂ : List Fn} {hints₁ hints₂ : List T.toIsa.Hints}
    {code₁ code₂ : List T.Directive} {bounds₁ : List (Sym × Nat)} {base₂ step₂ : Nat}
    (hprog : T.mach.prog host = code₁ ++ code₂)
    (hcm₁ : compileModule T.toIsa lt₁ raBytes₁ ext₁ exits₁ nX₁ fs₁ hints₁ = .ok (code₁, bounds₁))
    (hcm₂ : compileModuleRec T.toIsa lt₂ raBytes₂ ext₂ exits₂ nX₂ fuel maxBound fs₂ hints₂ =
      .ok (code₂, base₂, step₂))
    (hnd : (fs₁.map Fn.name ++ fs₂.map Fn.name).Nodup)
    (hok : (fs₁.map Fn.name ++ fs₂.map Fn.name).all fnNameOk = true) :
    T.LabelsUnique host := by
  have hnd_s := List.nodup_append.mp hnd
  simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok
  obtain ⟨_, haux₂⟩ := compileModuleRec_disjoint hcm₂
  obtain ⟨hmem₁, huniq₁⟩ := compileModule_code_labels hcl lt₁ raBytes₁ exits₁ nX₁ hcm₁ hnd_s.1 hok.1
  obtain ⟨hmem₂, huniq₂⟩ :=
    compileModuleRecAux_code_labels hcl lt₂ raBytes₂ _ ext₂ exits₂ nX₂ haux₂ hnd_s.2.1 hok.2
  intro i j l hi hj; rw [hprog] at hi hj
  refine append_label_unique T.frame.label huniq₁ huniq₂ (fun i₁ j₂ l hi₁ hj₂ => ?_) i j l hi hj
  obtain ⟨f₁, hf₁, rfl | ⟨_, rfl⟩⟩ := hmem₁ i₁ l hi₁ <;>
    obtain ⟨f₂, hf₂, hnm | ⟨_, hnm⟩⟩ := hmem₂ j₂ _ hj₂
  · exact hnd_s.2.2 f₁.name (List.mem_map_of_mem hf₁) f₂.name (List.mem_map_of_mem hf₂) hnm
  · exact lname_ne_cross (List.all_eq_true.mp hok.1 f₁ hf₁) hnm.symm
  · exact lname_ne_cross (List.all_eq_true.mp hok.2 f₂ hf₂) hnm
  · exact hnd_s.2.2 f₁.name (List.mem_map_of_mem hf₁) f₂.name (List.mem_map_of_mem hf₂)
      (lname_inj_cross (List.all_eq_true.mp hok.1 f₁ hf₁) (List.all_eq_true.mp hok.2 f₂ hf₂) hnm).1

private theorem infix_trans {α : Type} {a b c : List α} {k₁ k₂ : Nat}
    (hk1 : k₁ ≤ b.length) (h1 : a.IsInfixAt b k₁) (h2 : b.IsInfixAt c k₂) :
    a.IsInfixAt c (k₂ + k₁) := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  refine ⟨t1 ++ t2, ?_⟩
  have hd : (b ++ t2).drop k₁ = b.drop k₁ ++ t2 := by
    rw [List.drop_append, Nat.sub_eq_zero_of_le hk1, List.drop_zero]
  rw [← List.drop_drop, ← ht2, hd, ← ht1, List.append_assoc]

private theorem fnSpec_of_spec_rec {T : Target} {h : T.mach.Host} {sym : Sym} {as bs : List Ty}
    {spec₁ spec₂ : Spec as bs} {n nX : Nat}
    (him : ∀ args m Q X, spec₂ args m Q X → spec₁ args m Q X)
    (hf : T.FnSpec h sym spec₁ n nX) : T.FnSpec h sym spec₂ n nX :=
  fun args m Q X hs => hf args m Q X (him args m Q X hs)

private theorem legalEnv_onlyFn_elim {lt : LegalTarget} {f : Fn} (Γ : Env)
    {xs' : Tup Val (lt.legalSig f.as)} {m : Mem 64}
    {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (h : legalEnv lt (Env.onlyFn f Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs)
      xs' m Q' X')
    {R : Prop}
    (hk : ∀ (xs : Tup Val f.as) (P : Post f.rs) (E' : XPost),
      encodeTup lt f.as xs = xs' → (∀ r m₁, legalPost lt P r m₁ → Q' r m₁) →
      (∀ g cs ys m₁, legalXPost lt E' g cs ys m₁ → X' g cs ys m₁) →
      Γ f.name f.as f.rs xs m P E' → R) : R := by
  rcases h with ⟨as, bs, has, hbs, xs, P, E', hxs, hQ, hX, _, ha, hb, hΓ⟩
  subst ha; subst hb
  exact hk xs P E' (by simpa only [cast_eq] using hxs)
    (fun r m₁ hp => by have := hQ r m₁ hp; rwa [cast_eq] at this) hX hΓ

private theorem compileFn_stepRec_mid {lt : LegalTarget} {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (recSigs extSigs : List SigEntry) (Γrec : Nat → Env) (Γext : Env) (k : Nat)
    (hsound : ∀ xs m P E', Γrec k f.name f.as f.rs xs m P E' →
      Func.wp (Env.stepRec recSigs extSigs Γrec Γext k) f.body xs m P E') :
    ∀ xs' m Q' X',
      legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs)
        xs' m Q' X' →
      Func.spec (legalEnv lt (Env.stepRec recSigs extSigs Γrec Γext k))
        (f.mid lt).body xs' m Q' X' := fun xs' m Q' X' h =>
  legalEnv_onlyFn_elim (Γrec k) h fun xs P E' hxs hQ hX hΓ =>
    @fn_mid_spec lt f hwf hsupp (Env.stepRec recSigs extSigs Γrec Γext k)
      xs xs' hxs m P E' Q' X' hQ hX (hsound xs m P E' hΓ)

private theorem compileFn_correct_stepRec (T : Target) [PostPairOk T]
    (host : T.mach.Host) (lt : LegalTarget)
    (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (recSigs extSigs : List SigEntry) (Γrec : Nat → Env) (Γext : Env) (k : Nat)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (f.mid lt) = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.frame T hints ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hsound : ∀ xs m P E', Γrec k f.name f.as f.rs xs m P E' →
      Func.wp (Env.stepRec recSigs extSigs Γrec Γext k) f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g
        (legalEnv lt (Env.stepRec recSigs extSigs Γrec Γext k) g as bs) (bound g) nX ∧
      Rega.frame T hints + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      n nX :=
  fnSpec_of_spec_rec
    (compileFn_stepRec_mid hwf hsupp recSigs extSigs Γrec Γext k hsound)
    (PostPairOk.lowerFn_correct host hints E (f.mid lt)
      (legalEnv lt (Env.stepRec recSigs extSigs Γrec Γext k)) n nX bound
      (fn_mid_wf hwf) hl hc hu (Nat.le_trans (Rega.effFrame_le T.toIsa hints E) hfr) hn
      (fun g as bs hg =>
        ⟨(hcal g as bs hg).1, Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (Rega.effFrame_le T.toIsa hints E) _) _) (hcal g as bs hg).2⟩)
      hex)

private theorem legalEnv_stepRec_nil_empty {lt : LegalTarget} {mod : Module}
    (hnd : mod.namesNodup) {Γrec : Nat → Env} {Γext : Env}
    {g : Sym} (hg : g ∈ mod.fns.map Fn.name) {as bs : List Ty}
    {xs' : Tup Val as} {m : Mem 64} {Q' : Post bs} {X' : XPost} :
    ¬ legalEnv lt (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext 0)
      g as bs xs' m Q' X' := by
  rintro ⟨as₀, bs₀, _, _, xs₀, P₀, E₀, _, _, _, hstep⟩
  rcases hstep with ⟨_, k', hk', _⟩ | ⟨hsig, _⟩
  · exact Nat.not_lt_zero _ hk'
  · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hg
    exact fn_name_not_mem_externs hnd hfn hsig

private theorem legalEnv_stepRec_succ_mem {lt : LegalTarget} {mod : Module}
    (hnd : mod.namesNodup) {Γrec : Nat → Env} {Γext : Env} {m_k : Nat}
    {gfn : Fn} (hgfn : gfn ∈ mod.fns)
    {xs' : Tup Val (lt.legalSig gfn.as)} {m0 : Mem 64}
    {Q' : Post (lt.legalSig gfn.rs)} {X' : XPost}
    (h : legalEnv lt
      (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext (m_k + 1))
      gfn.name (lt.legalSig gfn.as) (lt.legalSig gfn.rs) xs' m0 Q' X') :
    ∃ k' ≤ m_k,
      legalEnv lt (Env.onlyFn gfn (Γrec k')) gfn.name
        (lt.legalSig gfn.as) (lt.legalSig gfn.rs) xs' m0 Q' X' := by
  rcases h with ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hstep⟩
  rcases hstep with ⟨hsig, k', hk', hΓ⟩ | ⟨hsig, _⟩
  · have hfnsNd : (mod.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
    have hmapFst : (mod.fns.map Fn.sig).map Prod.fst = mod.fns.map Fn.name := by
      rw [List.map_map]; rfl
    obtain ⟨ha, hb⟩ := mem_unique_fst (hmapFst ▸ hfnsNd) hsig (List.mem_map_of_mem hgfn)
    subst ha; subst hb
    exact ⟨k', Nat.lt_succ_iff.mp hk', gfn.as, gfn.rs, has₀, hbs₀, xs₀, P₀, E₀,
      hxs₀, hQ₀, hX₀, rfl, rfl, rfl, hΓ⟩
  · exact absurd hsig (fn_name_not_mem_externs hnd hgfn)

private theorem legalEnv_stepRec_ext {lt : LegalTarget} {mod : Module}
    {Γrec : Nat → Env} {Γext : Env} {k : Nat} {g : Sym} (hg : g ∉ mod.fns.map Fn.name)
    {as bs : List Ty} {xs' : Tup Val as} {m0 : Mem 64} {Q' : Post bs} {X' : XPost}
    (h : legalEnv lt (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
      g as bs xs' m0 Q' X') :
    legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) g as bs xs' m0 Q' X' := by
  rcases h with ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hstep⟩
  rcases hstep with ⟨hsig, _⟩ | ⟨hsig, hΓ⟩
  · obtain ⟨fn, hfn, hfeq⟩ := List.mem_map.mp hsig
    have hnm : fn.name = g := congrArg Prod.fst hfeq
    exact absurd (hnm ▸ List.mem_map_of_mem hfn) hg
  · exact ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hsig, hΓ⟩

private noncomputable def recCallBound (mod : Module) (extCallees : List (SigEntry × Nat))
    (baseBound stepBound k : Nat) (g : Sym) : Nat :=
  if (mod.fns.map Fn.name).contains g then
    Nat.casesOn k 0 (fun m => baseBound + m * stepBound)
  else
    Option.casesOn (extCallees.find? (fun q => q.1.1 == g)) 0 Prod.snd

private theorem bound_le_tot_ra {baseBound stepBound k fuel raBytes : Nat} (hk : k ≤ fuel)
    (htot : baseBound + fuel * stepBound + raBytes ≤ 2 ^ 64) :
    baseBound + k * stepBound + raBytes ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right stepBound hk) baseBound) raBytes) htot

private theorem step_succ_bound_le {frame raBytes baseBound m stepBound : Nat}
    (hsf : frame + raBytes ≤ stepBound) :
    frame + raBytes + (baseBound + m * stepBound) ≤ baseBound + (m + 1) * stepBound := by
  rw [Nat.succ_mul, Nat.add_comm (frame + raBytes), Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left hsf _) _

private theorem compileRec_sound_hcal (T : Target) (host : T.mach.Host) (lt : LegalTarget)
    (mod : Module) (hnd : mod.namesNodup) (Γrec : Nat → Env) (Γext : Env)
    (extCallees : List (SigEntry × Nat)) (nX fuel baseBound stepBound k : Nat)
    (hk : k ≤ fuel) (htot_ra : baseBound + fuel * stepBound + T.frame.raBytes ≤ 2 ^ 64)
    (hdisj : ∀ p ∈ extCallees, p.1.1 ∉ mod.fns.map Fn.name)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1
        (legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2)
        p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (ih : ∀ k' < k, k' ≤ fuel → ∀ f ∈ mod.fns, T.Defined host f.name ∧
      T.FnSpec host f.name
        (legalEnv lt (Env.onlyFn f (Γrec k')) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (baseBound + k' * stepBound) nX)
    {hint : T.toIsa.Hints} {ext : Rega.Ext} {bf sf : Nat}
    (hsf_eq : sf = Rega.frame T hint + T.frame.raBytes)
    (hbf : bf ≤ baseBound) (hsf : sf ≤ stepBound)
    (hcal_b : ∀ g ∈ ext.callees,
      (g ∈ mod.fns.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)) ∧
        Rega.frame T hint + T.frame.raBytes ≤ bf) ∨
      (g ∉ mod.fns.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)) ∧
        ∃ bg, lookupBound extCallees g = some bg ∧
          Rega.frame T hint + T.frame.raBytes + bg ≤ bf)) :
    ∀ g as bs, (g, as, bs) ∈ ext.callees →
      T.FnSpec host g
        (legalEnv lt (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig)
          Γrec Γext k) g as bs)
        (recCallBound mod extCallees baseBound stepBound k g) nX ∧
      Rega.frame T hint + T.frame.raBytes + recCallBound mod extCallees baseBound stepBound k g ≤
        baseBound + k * stepBound := by
  intro g as bs hg
  rcases hcal_b (g, as, bs) hg with ⟨hrec_sig, hstep_b⟩ | ⟨_, bg, hlk, hbg_b⟩
  · obtain ⟨gfn, hgfn, hgeq⟩ := List.mem_map.mp hrec_sig
    rcases Prod.mk.inj hgeq with ⟨rfl, hsig_ab⟩; rcases Prod.mk.inj hsig_ab with ⟨rfl, rfl⟩
    have hmem_nm : gfn.name ∈ mod.fns.map Fn.name := List.mem_map_of_mem hgfn
    have hcon : (mod.fns.map Fn.name).contains gfn.name = true := List.contains_iff_mem.mpr hmem_nm
    cases k with
    | zero =>
      refine ⟨fun _ _ _ _ hleg => absurd hleg (legalEnv_stepRec_nil_empty hnd hmem_nm), ?_⟩
      dsimp only [recCallBound]; rw [hcon, ite_eq_left rfl]
      change Rega.frame T hint + T.frame.raBytes + 0 ≤ baseBound + 0 * stepBound
      rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]; exact Nat.le_trans hstep_b hbf
    | succ m =>
      have hbd : recCallBound mod extCallees baseBound stepBound (m + 1) gfn.name =
          baseBound + m * stepBound := by
        dsimp only [recCallBound]; rw [hcon, ite_eq_left rfl]
      rw [hbd]
      refine ⟨?_, step_succ_bound_le (hsf_eq ▸ hsf)⟩
      intro args m0 Q X hleg s ra R hargs hra hspE hmem
      obtain ⟨k', hk', hleg'⟩ := legalEnv_stepRec_succ_mem hnd hgfn hleg
      have hm_le : m ≤ fuel := Nat.le_trans (Nat.le_succ m) hk
      have hih := (ih k' (Nat.lt_succ_iff.mpr hk') (Nat.le_trans hk' hm_le) gfn hgfn).2
      have hmle : baseBound + k' * stepBound ≤ baseBound + m * stepBound :=
        Nat.add_le_add_left (Nat.mul_le_mul_right stepBound hk') baseBound
      exact (Target.FnSpec.mono_stack T hih hmle (bound_le_tot_ra hm_le htot_ra))
        args m0 Q X hleg' s ra R hargs hra hspE hmem
  · have hmem_ext : ((g, as, bs), bg) ∈ extCallees := lookupBound_mem hlk
    have hnot_nm : g ∉ mod.fns.map Fn.name := hdisj ((g, as, bs), bg) hmem_ext
    have hcon : (mod.fns.map Fn.name).contains g = false :=
      Bool.eq_false_iff.mpr fun hc => hnot_nm (List.contains_iff_mem.mp hc)
    have hbd : recCallBound mod extCallees baseBound stepBound k g = bg := by
      dsimp only [recCallBound]; rw [hcon, ite_eq_right Bool.false_ne_true]
      cases hfnd : extCallees.find? (fun q => q.1.1 == g) with
      | none => exact absurd (beq_iff_eq.mpr rfl) (List.find?_eq_none.mp hfnd _ hmem_ext)
      | some q =>
        exact hext_uniq q (List.mem_of_find?_eq_some hfnd) _ hmem_ext
          (beq_iff_eq.mp (find?_pred (p := fun q : SigEntry × Nat => q.1.1 == g) hfnd))
    rw [hbd]
    exact ⟨Target.FnSpec.of_spec T (hext ((g, as, bs), bg) hmem_ext)
      (fun _ _ _ _ hleg => legalEnv_stepRec_ext hnot_nm hleg),
      Nat.le_trans hbg_b (Nat.le_trans hbf (Nat.le_add_right _ _))⟩

/-- Core strong-induction soundness theorem for `compileModuleRec` over any host `h` containing
`code` at `k₀` with `T.LabelsUnique h`. -/
theorem compileRec_sound (T : Target) [PostPairOk T] (host : T.mach.Host) (lt : LegalTarget)
    (mod : Module) (Γrec : Nat → Env) (Γext : Env)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel maxBound : Nat)
    (hints : List T.toIsa.Hints) (code : List T.Directive) (baseBound stepBound k₀ : Nat)
    (hcm : compileModuleRec T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
      mod.fns hints = .ok (code, baseBound, stepBound))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1
        (legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2)
        p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined host g) :
    ∀ k ≤ fuel, ∀ f ∈ mod.fns, T.Defined host f.name ∧
      T.FnSpec host f.name
        (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (baseBound + k * stepBound) nX := by
  have hnd := Module.namesNodup_of_checkNamesNodup ((Bool.and_eq_true _ _).mp hcyc).1
  obtain ⟨hdisj, haux⟩ := compileModuleRec_disjoint hcm
  obtain ⟨_, _, htot_ra⟩ := compileModuleRec_bounds_le hcm
  intro k; induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk f hf
    obtain ⟨hint, c, k_f, bf, sf, hl, hinf, hklen, hchk, hbf, hsf⟩ :=
      compileModuleRecAux_mem haux f hf
    have hc_f : (T.toIsa.postPair c).IsInfixAt (T.mach.prog host) (k₀ + k_f) :=
      infix_trans hklen hinf hc
    obtain ⟨hsf_eq, hfr_b, hcal_b, hex_b⟩ := checkAndBoundRecExt_spec hchk
    exact ⟨defined_of_lowerFn_postPair (f := f.mid lt) hl hc_f,
      compileFn_correct_stepRec T host lt hint (f.mid lt).ext f
        (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k
        (baseBound + k * stepBound) nX (recCallBound mod extCallees baseBound stepBound k)
        (hwf f hf) (hsupp f hf) hl hc_f hu
        (Nat.le_trans hfr_b (Nat.le_trans hbf (Nat.le_add_right _ _)))
        (bound_le_tot_ra hk htot_ra) (hrec k hk f hf)
        (compileRec_sound_hcal T host lt mod hnd Γrec Γext extCallees nX fuel baseBound stepBound
          k hk htot_ra hdisj hext hext_uniq ih hsf_eq hbf hsf hcal_b)
        (fun g hg => ⟨hexits g (hex_b g hg).1,
          Nat.le_trans (hex_b g hg).2 (Nat.le_trans hbf (Nat.le_add_right _ _))⟩)⟩

/-- Transfer `T.FnSpec` from `legalEnv lt (Env.onlyFn f Γ)` directly to source `Γ` when
`lt.legalSig` fixes `(f.as, f.rs)`. -/
theorem fnSpec_of_legalEnv_onlyFn {T : Target} {host : T.mach.Host} {lt : LegalTarget}
    {f : Fn} {Γ : Env} {n nX : Nat}
    (has : lt.legalSig f.as = f.as) (hbs : lt.legalSig f.rs = f.rs)
    (hf : T.FnSpec host f.name
      (legalEnv lt (Env.onlyFn f Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX) :
    T.FnSpec host f.name
      (fun args m Q X => Γ f.name f.as f.rs args m Q
        (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')) n nX := by
  intro args m Q X hΓ s ra R hargs hra hspE hmemS
  let args' : Tup Val (lt.legalSig f.as) := cast (congrArg (Tup Val) has.symm) args
  let Q' : Post (lt.legalSig f.rs) := fun ys m' => Q (cast (congrArg (Tup Val) hbs) ys) m'
  have hleg : legalEnv lt (Env.onlyFn f Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs)
      args' m Q' X := by
    refine ⟨f.as, f.rs, rfl, rfl, args, Q,
      (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'),
      ?_, ?_, ?_, rfl, rfl, rfl, hΓ⟩
    · rw [cast_eq]; exact encodeTup_eq_cast_of_legalSig_eq has args
    · rintro r m₁ ⟨xs, rfl, hq⟩
      dsimp only [Q']
      rw [cast_eq, encodeTup_eq_cast_of_legalSig_eq hbs xs, cast_cast_eq]; exact hq
    · rintro g cs' ys m₁ ⟨cs, hcs, xs, hy, hx⟩
      subst hcs; subst hy; exact hx
  have hargs' : T.ArgsIn args' s := (T.argsIn_cast has.symm args s).mpr hargs
  refine eventually_weaken _ _ _ _ ?_ (hf args' m Q' X hleg s ra R hargs' hra hspE hmemS)
  rintro st (⟨hpc, rets', m', hQ', hrets', hrest, hm'⟩ | hEx)
  · exact Or.inl ⟨hpc, cast (congrArg (Tup Val) hbs) rets', m', hQ',
      (T.retsIn_cast hbs rets' (T.mach.data st)).mpr hrets', hrest, hm'⟩
  · exact Or.inr hEx

/-- **Main cyclic-linking theorem:** measure-indexed linking over any `CompiledRec` certificate and
compatible host `h`. -/
theorem link_rec_compiled {T : Target} [PostPairOk T] {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host)
    (Γrec : Nat → Env) (Γext : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1
        (legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2)
        p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g) :
    ∀ k ≤ fuel, ∀ f ∈ mod.fns, T.Defined h f.name ∧
      T.FnSpec h f.name
        (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (M.boundAt k) nX :=
  compileRec_sound T h lt mod Γrec Γext extCallees exits nX fuel maxBound hints
    M.code M.baseBound M.stepBound k₀ (hfs ▸ M.compileModuleRec_eq) hc hu hcyc hwf hsupp hrec
    hext hext_uniq hexits

/-- Specialization of `link_rec_compiled` to `M.host` with `extCallees = []`. -/
theorem link_rec_compiled_host {T : Target} [PostPairOk T] {lt : LegalTarget}
    {exits : List Sym} {nX fuel : Nat} {fs : List Fn} {hints : List T.toIsa.Hints}
    {maxBound : Nat}
    (M : CompiledRec T lt [] exits nX fuel fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γrec : Nat → Env) (Γext : Env)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X) :
    ∀ k ≤ fuel, ∀ f ∈ mod.fns, T.Defined M.host f.name ∧
      T.FnSpec M.host f.name
        (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (M.boundAt k) nX :=
  link_rec_compiled M mod hfs M.host Γrec Γext 0 M.code_infix_host M.labelsUnique hcyc hwf hsupp
    hrec (fun _ h => False.elim (List.not_mem_nil h)) (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ hg => M.defined_exit_host hg)

/-- Source-level specialization of `link_rec_compiled_host` when `lt.legalSig` fixes
`(f.as, f.rs)`. -/
theorem link_rec_compiled_src {T : Target} [PostPairOk T] {lt : LegalTarget}
    {exits : List Sym} {nX fuel : Nat} {fs : List Fn} {hints : List T.toIsa.Hints}
    {maxBound : Nat}
    (M : CompiledRec T lt [] exits nX fuel fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γrec : Nat → Env) (Γext : Env)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    {k : Nat} (hk : k ≤ fuel) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hbs : lt.legalSig f.rs = f.rs) :
    T.Defined M.host f.name ∧
      T.FnSpec M.host f.name
        (fun args m Q X => Γrec k f.name f.as f.rs args m Q
          (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'))
        (M.boundAt k) nX :=
  let h := link_rec_compiled_host M mod hfs Γrec Γext hcyc hwf hsupp hrec k hk f hf
  ⟨h.1, fnSpec_of_legalEnv_onlyFn has hbs h.2⟩

/-- Non-exiting source-level specialization of `link_rec_compiled_host`. -/
theorem link_rec_compiled_src_noExit {T : Target} [PostPairOk T] {lt : LegalTarget}
    {exits : List Sym} {nX fuel : Nat} {fs : List Fn} {hints : List T.toIsa.Hints}
    {maxBound : Nat}
    (M : CompiledRec T lt [] exits nX fuel fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γrec : Nat → Env) (Γext : Env)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    {k : Nat} (hk : k ≤ fuel) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hbs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γrec k f.name f.as f.rs args m Q X →
      Γrec k f.name f.as f.rs args m Q X') :
    T.Defined M.host f.name ∧ T.FnSpec M.host f.name (Γrec k f.name f.as f.rs) (M.boundAt k) nX :=
  let h := link_rec_compiled_src M mod hfs Γrec Γext hcyc hwf hsupp hrec hk hf has hbs
  ⟨h.1, Target.FnSpec.of_spec T h.2 fun args m Q X hx => hnoex args m Q X _ hx⟩

/-! ## 4. Concrete `TargetInit` Helpers for `CompiledRec` -/

section TargetInitRec

variable {T : Target} {maxStack maxMem : Nat} (I : TargetInit T maxStack maxMem)
  {lt : LegalTarget} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
  {nX fuel : Nat} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}

/-- Run a function `nm` in `M.host` at measure `k ≤ fuel` from
`I.initState (M.boundAt k) bsMem args`. -/
theorem run_rec_fnSpec (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) {nm : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hf : T.FnSpec M.host nm spec (M.boundAt k) nX)
    (bsMem : List UInt8) (args : Tup Val as) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post bs} {X : XPost}
    (hspec : spec args (bsMem.At 0x1000#64) Q X) {post : T.mach.State → Prop}
    (hpost : ∀ st, (T.mach.pc st = I.ra0 ∧ ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ Eq m' ⋆ T.Exit I.sp0 (M.boundAt k) ⋆ Std.ExtHashMap.emp)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
        T.mach.pc st = T.mach.labelAddr M.host sym' ∧ T.ArgsIn xs (T.mach.data st)) → post st)
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host) post
      (T.mach.mkState (I.initState (M.boundAt k) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_fnSpec_of M.host (fun _ => M.boundAt k) maxBound (fun _ => M.boundAt_le_max hk)
    hf bsMem args hbs hargs hspec hpost hbound

/-- Run a non-exiting function in `CompiledRec` returning a singleton `(v, ()) : Tup Val [t]`. -/
theorem run_rec_ret1 (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) {nm : Sym} {as : List Ty} {t : Ty} {spec : Spec as [t]}
    (hf : T.FnSpec M.host nm spec (M.boundAt k) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val t) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [t]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()))
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st))
      (T.mach.mkState (I.initState (M.boundAt k) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_of M.host (fun _ => M.boundAt k) maxBound (fun _ => M.boundAt_le_max hk)
    hf bsMem args v hbs hargs hspec hQ hbound

/-- Specialization of `run_rec_ret1` to `i64`, projecting the return value to `I.ret0`. -/
theorem run_rec_ret1_i64 (M : CompiledRec T lt extCallees exits nX fuel fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec M.host nm spec (M.boundAt k) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()))
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (M.boundAt k) bsMem args) (T.mach.labelAddr M.host nm)) :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, I.retsIn_singleton v _ h.2⟩)
    (run_rec_ret1 I M hk hf bsMem args v hbs hargs hspec hQ hbound)

end TargetInitRec

/-! ## 5. Table-Aware (`*Tables`) Cyclic Linking & `CompiledRecTables` (`IC-4a`) -/

private theorem compileModuleRecTablesAux_cons_elim {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} {f : Fn} {fs : List Fn} {hint : I.Hints} {hs : List I.Hints}
    {res : List I.Directive × Nat × Nat}
    (h : compileModuleRecTablesAux I lt raBytes recSigs extCallees exits nX tables
      (f :: fs) (hint :: hs) = .ok res)
    {P : List I.Directive × Nat × Nat → Prop}
    (hk : ∀ c bf sf cs brest srest,
      checkTablesIn (f.midTables lt).tables tables = true →
      Rega.lowerFn I hint (f.midTables lt).ext (f.midTables lt) (f.midTables lt).tables = .ok c →
      checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint (f.midTables lt).ext =
        some (bf, sf) →
      compileModuleRecTablesAux I lt raBytes recSigs extCallees exits nX tables fs hs =
        .ok (cs, brest, srest) →
      P (I.postPair c ++ cs, Nat.max bf brest, Nat.max sf srest)) : P res := by
  dsimp only [compileModuleRecTablesAux] at h; revert h
  cases ht : checkTablesIn (f.midTables lt).tables tables
  · intro h; cases h
  · rw [ite_eq_left rfl]
    cases hl : Rega.lowerFn I hint (f.midTables lt).ext (f.midTables lt)
        (f.midTables lt).tables with
    | error _ => intro h; cases h | ok c =>
      cases hchk : checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint
          (f.midTables lt).ext with
      | none => intro h; cases h | some bfsf =>
        rcases bfsf with ⟨bf, sf⟩; dsimp only
        cases hrest : compileModuleRecTablesAux I lt raBytes recSigs extCallees exits nX tables
            fs hs with
        | error _ => intro h; cases h | ok r =>
          rcases r with ⟨cs, brest, srest⟩; intro h
          exact Except.ok.inj h ▸ hk c bf sf cs brest srest ht hl hchk hrest

private theorem compileModuleRecTables_elim {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List I.Hints}
    {code : List I.Directive} {base step : Nat}
    (h : compileModuleRecTables I lt raBytes extCallees exits nX fuel maxBound tables fs hints =
      .ok (code, base, step))
    {P : Prop}
    (hk : ∀ fnCode, code = fnCode ++ emitTables I tables →
      extCallees.any (fun p => fs.any (fun f => f.name == p.1.1)) = false →
      compileModuleRecTablesAux I lt raBytes
        (fs.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)))
        extCallees exits nX tables fs hints = .ok (fnCode, base, step) →
      base + fuel * step ≤ maxBound → maxBound ≤ 2 ^ 64 →
      base + fuel * step + raBytes ≤ 2 ^ 64 → P) : P := by
  dsimp only [compileModuleRecTables] at h; revert h
  cases hcol : extCallees.any (fun p => fs.any (fun f => f.name == p.1.1))
  · rw [ite_eq_right Bool.false_ne_true]
    cases haux : compileModuleRecTablesAux I lt raBytes
        (fs.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)))
        extCallees exits nX tables fs hints with
    | error _ => intro h; cases h | ok r =>
      rcases r with ⟨fnCode, b', s'⟩; dsimp only
      cases hbd : (Nat.ble (b' + fuel * s') maxBound && Nat.ble maxBound (2 ^ 64) &&
          Nat.ble (b' + fuel * s' + raBytes) (2 ^ 64))
      · rw [ite_eq_right Bool.false_ne_true]; intro h; cases h
      · rw [ite_eq_left rfl]; intro h
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨h1, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true] at hbd
        exact hk fnCode h1.symm hcol haux (Nat.le_of_ble_eq_true hbd.1.1)
          (Nat.le_of_ble_eq_true hbd.1.2) (Nat.le_of_ble_eq_true hbd.2)
  · rw [ite_eq_left rfl]; intro h; cases h

private theorem compileTables_of_compileModuleRecTablesAux {I : Isa} {lt : LegalTarget}
    {raBytes : Nat} {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} :
    ∀ {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {base step : Nat},
      compileModuleRecTablesAux I lt raBytes recSigs extCallees exits nX tables fs hints =
        .ok (code, base, step) →
      compileTables I lt fs hints = .ok code := by
  intro fs; induction fs with
  | nil =>
    intro hints _ _ _ h; cases hints with
    | cons _ _ => cases h | nil => rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩; rfl
  | cons f fs ih =>
    intro hints _ _ _ h; cases hints with
    | nil => cases h | cons hint hs =>
      refine compileModuleRecTablesAux_cons_elim h
        (P := fun r => compileTables I lt (f :: fs) (hint :: hs) = .ok r.1)
        fun c _ _ _ _ _ _ hl _ hrest => ?_
      have h1 : compileFnTables I lt hint f = .ok (I.postPair c) := by
        dsimp only [compileFnTables, compileFnWithMidTables]; rw [hl]
      have h2 := ih hrest
      dsimp only [compileTables] at h2 ⊢; dsimp only [compileList]; rw [h1, h2]

private theorem compileModuleRecTablesAux_mem {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
    {nX : Nat} {tables : List CallTable} :
    ∀ {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {base step : Nat},
      compileModuleRecTablesAux I lt raBytes recSigs extCallees exits nX tables fs hints =
        .ok (code, base, step) →
      ∀ f ∈ fs, ∃ hint c k_f bf sf,
        checkTablesIn (f.midTables lt).tables tables = true ∧
        Rega.lowerFn I hint (f.midTables lt).ext (f.midTables lt) (f.midTables lt).tables = .ok c ∧
        (I.postPair c).IsInfixAt code k_f ∧ k_f ≤ code.length ∧
        checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint (f.midTables lt).ext =
          some (bf, sf) ∧
        bf ≤ base ∧ sf ≤ step := by
  intro fs; induction fs with
  | nil => intro _ _ _ _ _ _ hf; cases hf
  | cons f₀ fs ih =>
    intro hints _ _ _ h f hf; cases hints with
    | nil => cases h | cons hint₀ hs =>
      refine compileModuleRecTablesAux_cons_elim h
        (P := fun r => ∃ hint c k_f bf sf,
          checkTablesIn (f.midTables lt).tables tables = true ∧
          Rega.lowerFn I hint (f.midTables lt).ext (f.midTables lt) (f.midTables lt).tables =
            .ok c ∧
          (I.postPair c).IsInfixAt r.1 k_f ∧ k_f ≤ r.1.length ∧
          checkAndBoundRecExt I raBytes recSigs extCallees exits nX hint (f.midTables lt).ext =
            some (bf, sf) ∧ bf ≤ r.2.1 ∧ sf ≤ r.2.2)
        fun c₀ bf₀ sf₀ cs brest srest ht hl₀ hchk₀ hrest => ?_
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact ⟨hint₀, c₀, 0, bf₀, sf₀, ht, hl₀, ⟨cs, rfl⟩, Nat.zero_le _, hchk₀,
          Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      · obtain ⟨hint, c, k_f, bf, sf, htf, hlf, hinf, hklen, hchkf, hbf, hsf⟩ := ih hrest f hf'
        exact ⟨hint, c, (I.postPair c₀).length + k_f, bf, sf, htf, hlf,
          isInfixAt_append_right hinf,
          by rw [List.length_append]; exact Nat.add_le_add_left hklen _,
          hchkf, Nat.le_trans hbf (Nat.le_max_right _ _), Nat.le_trans hsf (Nat.le_max_right _ _)⟩

theorem compileModuleRecTables_bounds_le {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List I.Hints}
    {code : List I.Directive} {base step : Nat}
    (h : compileModuleRecTables I lt raBytes extCallees exits nX fuel maxBound tables fs hints =
      .ok (code, base, step)) :
    base + fuel * step ≤ maxBound ∧ maxBound ≤ 2 ^ 64 ∧ base + fuel * step + raBytes ≤ 2 ^ 64 :=
  compileModuleRecTables_elim h fun _ _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩

private theorem compileModuleRecTables_disjoint {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List I.Hints}
    {code : List I.Directive} {base step : Nat}
    (h : compileModuleRecTables I lt raBytes extCallees exits nX fuel maxBound tables fs hints =
      .ok (code, base, step)) :
    ∃ fnCode, code = fnCode ++ emitTables I tables ∧
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) ∧
      compileModuleRecTablesAux I lt raBytes
        (fs.map (fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)))
        extCallees exits nX tables fs hints = .ok (fnCode, base, step) :=
  compileModuleRecTables_elim h fun fnCode hce hcol haux _ _ _ =>
    ⟨fnCode, hce, fun p hp hmem => by
      obtain ⟨f, hf, hnm⟩ := List.mem_map.mp hmem
      exact Bool.false_ne_true (hcol.symm.trans (List.any_eq_true.mpr
        ⟨p, hp, List.any_eq_true.mpr ⟨f, hf, beq_iff_eq.mpr hnm⟩⟩)),
     haux⟩

theorem compileModuleRecTables_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (htcl : EmitTableClean T.toIsa) {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel maxBound : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints}
    {code : List T.Directive} {base step : Nat}
    (hcm : compileModuleRecTables T.toIsa lt raBytes extCallees exits nX fuel maxBound tables
      fs hints = .ok (code, base, step))
    (hnd : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j := by
  obtain ⟨fnCode, rfl, _, haux⟩ := compileModuleRecTables_disjoint hcm
  have hnd_fn := (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
  have hok_fn : fs.all (fun f => fnNameOk f.name) = true := by
    simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok; exact hok.1.1
  obtain ⟨hmem, huniq⟩ := compileListTables_code_labels hcl (fun _ fn => fn.midTables lt)
    (fun _ _ => rfl) (compileTables_of_compileModuleRecTablesAux haux) hnd_fn hok_fn
  exact append_tables_exits_labelsUnique hcl htcl hmem huniq hnd hok

theorem checkCompileRecTablesResult_parts {D : Type} {label : Sym → D}
    {progSmall : List D → Bool} {res : Except String (List D × Nat × Nat)}
    {fnNames tableNames exits : List Sym}
    (h : checkCompileRecTablesResult label progSmall res fnNames tableNames exits = true) :
    res = .ok (extractRecCode res, extractRecBase res, extractRecStep res) ∧
      fnNames.all fnNameOk = true ∧ tableNames.all fnNameOk = true ∧ exits.all fnNameOk = true ∧
      (fnNames ++ tableNames ++ exits).Nodup ∧
      progSmall (extractRecCode res ++ exits.map label) = true := by
  cases res with
  | error _ => dsimp only [checkCompileRecTablesResult] at h; cases h
  | ok cbs =>
    rcases cbs with ⟨c, b, s⟩
    dsimp only [checkCompileRecTablesResult] at h; simp only [Bool.and_eq_true] at h
    unfold extractRecCode extractRecBase extractRecStep
    exact ⟨rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, stringsNodup_nodup h.1.2, h.2⟩

theorem checkCompileRecTablesWithLabels_parts {D : Type} {label : Sym → D}
    {labelsNodup progSmall : List D → Bool} {res : Except String (List D × Nat × Nat)}
    {fnNames tableNames exits : List Sym}
    (h : checkCompileRecTablesResultWithLabels label labelsNodup progSmall res
      fnNames tableNames exits = true) :
    res = .ok (extractRecCode res, extractRecBase res, extractRecStep res) ∧
      (fnNames ++ tableNames ++ exits).Nodup ∧
      labelsNodup (extractRecCode res ++ exits.map label) = true ∧
      progSmall (extractRecCode res ++ exits.map label) = true := by
  cases res with
  | error _ => dsimp only [checkCompileRecTablesResultWithLabels] at h; cases h
  | ok cbs =>
    rcases cbs with ⟨c, b, s⟩
    dsimp only [checkCompileRecTablesResultWithLabels] at h; simp only [Bool.and_eq_true] at h
    unfold extractRecCode extractRecBase extractRecStep
    exact ⟨rfl, stringsNodup_nodup h.1.1, h.1.2, h.2⟩

private theorem compileFnTables_stepRec_mid {lt : LegalTarget} {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSourceTables lt = true)
    (recSigs extSigs : List SigEntry) (Γrec : Nat → Env) (Γext : Env) (k : Nat)
    (hsound : ∀ xs m P E', Γrec k f.name f.as f.rs xs m P E' →
      Func.wp (Env.stepRec recSigs extSigs Γrec Γext k) f.body xs m P E') :
    ∀ xs' m Q' X',
      legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs)
        xs' m Q' X' →
      Func.spec (legalEnv lt (Env.stepRec recSigs extSigs Γrec Γext k))
        (f.midTables lt).body xs' m Q' X' := fun xs' m Q' X' h =>
  legalEnv_onlyFn_elim (Γrec k) h fun xs P E' hxs hQ hX hΓ =>
    @fn_midTables_spec lt f hwf hsupp (Env.stepRec recSigs extSigs Γrec Γext k)
      xs xs' hxs m P E' Q' X' hQ hX (hsound xs m P E' hΓ)

private theorem compileFnTables_correct_stepRec (T : Target) [PostPairOkTables T]
    (host : T.mach.Host) (lt : LegalTarget)
    (hints : T.toIsa.Hints) (E : Rega.Ext) (fnTables : List CallTable) (f : Fn)
    (recSigs extSigs : List SigEntry) (Γrec : Nat → Env) (Γext : Env) (k : Nat)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSourceTables lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (f.midTables lt) fnTables = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.frame T hints ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hsound : ∀ xs m P E', Γrec k f.name f.as f.rs xs m P E' →
      Func.wp (Env.stepRec recSigs extSigs Γrec Γext k) f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g
        (legalEnv lt (Env.stepRec recSigs extSigs Γrec Γext k) g as bs) (bound g) nX ∧
      Rega.frame T hints + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host fnTables) :
    T.FnSpec host f.name
      (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      n nX :=
  fnSpec_of_spec_rec
    (compileFnTables_stepRec_mid hwf hsupp recSigs extSigs Γrec Γext k hsound)
    (PostPairOkTables.lowerFn_tables_correct host hints E fnTables (f.midTables lt)
      (legalEnv lt (Env.stepRec recSigs extSigs Γrec Γext k)) n nX bound
      (fn_midTables_wf hwf) hl hc hu
      (Nat.le_trans (Rega.effFrame_le T.toIsa hints E fnTables) hfr) hn
      (fun g as bs hg =>
        ⟨(hcal g as bs hg).1, Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (Rega.effFrame_le T.toIsa hints E fnTables) _) _) (hcal g as bs hg).2⟩)
      hex htables)

/-- Core strong-induction soundness theorem for `compileModuleRecTables` over any host `h`
containing `code` at `k₀` with `T.LabelsUnique h` and `T.TablesOk h tables` (`<= std3`). -/
theorem compileModuleRecTables_sound (T : Target) [PostPairOkTables T] (host : T.mach.Host)
    (lt : LegalTarget) (mod : Module) (Γrec : Nat → Env) (Γext : Env)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel maxBound : Nat)
    (tables : List CallTable) (hints : List T.toIsa.Hints) (code : List T.Directive)
    (baseBound stepBound k₀ : Nat)
    (hcm : compileModuleRecTables T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
      tables mod.fns hints = .ok (code, baseBound, stepBound))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1
        (legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2)
        p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host tables) :
    ∀ k ≤ fuel, ∀ f ∈ mod.fns, T.Defined host f.name ∧
      T.FnSpec host f.name
        (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (baseBound + k * stepBound) nX := by
  have hnd := Module.namesNodup_of_checkNamesNodup ((Bool.and_eq_true _ _).mp hcyc).1
  obtain ⟨fnCode, rfl, hdisj, haux⟩ := compileModuleRecTables_disjoint hcm
  obtain ⟨hfn_c, _⟩ := List.IsInfixAt.append hc
  obtain ⟨_, _, htot_ra⟩ := compileModuleRecTables_bounds_le hcm
  intro k; induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk f hf
    obtain ⟨hint, c, k_f, bf, sf, htin, hl, hinf, hklen, hchk, hbf, hsf⟩ :=
      compileModuleRecTablesAux_mem haux f hf
    have hc_f : (T.toIsa.postPair c).IsInfixAt (T.mach.prog host) (k₀ + k_f) :=
      infix_trans hklen hinf hfn_c
    obtain ⟨hsf_eq, hfr_b, hcal_b, hex_b⟩ := checkAndBoundRecExt_spec hchk
    exact ⟨defined_of_lowerFn_tables_postPair (f := f.midTables lt) hl hc_f,
      compileFnTables_correct_stepRec T host lt hint (f.midTables lt).ext
        (f.midTables lt).tables f (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k
        (baseBound + k * stepBound) nX (recCallBound mod extCallees baseBound stepBound k)
        (hwf f hf) (hsupp f hf) hl hc_f hu
        (Nat.le_trans hfr_b (Nat.le_trans hbf (Nat.le_add_right _ _)))
        (bound_le_tot_ra hk htot_ra) (hrec k hk f hf)
        (compileRec_sound_hcal T host lt mod hnd Γrec Γext extCallees nX fuel baseBound stepBound
          k hk htot_ra hdisj hext hext_uniq ih hsf_eq hbf hsf hcal_b)
        (fun g hg => ⟨hexits g (hex_b g hg).1,
          Nat.le_trans (hex_b g hg).2 (Nat.le_trans hbf (Nat.le_add_right _ _))⟩)
        (htables.mono (checkTablesIn_sub htin))⟩

/-- Alias of `compileModuleRecTables_sound` matching `compileRec_sound` naming. -/
abbrev compileRecTables_sound := @compileModuleRecTables_sound

set_option genSizeOf false in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Table-aware bundle of a compiled cyclic/mutually-recursive typed module on target `T`. -/
structure CompiledRecTables (T : Target) (lt : LegalTarget) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX fuel : Nat) (tables : List CallTable) (fs : List Fn)
    (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) where
  code : List T.Directive
  baseBound : Nat
  stepBound : Nat
  compileModuleRecTables_eq :
    compileModuleRecTables T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
      tables fs hints = .ok (code, baseBound, stepBound)
  bound_le : baseBound + fuel * stepBound ≤ maxBound
  maxBound_le : maxBound ≤ 2 ^ 64
  total_ra_le : baseBound + fuel * stepBound + T.frame.raBytes ≤ 2 ^ 64
  host : T.mach.Host
  prog_host : T.mach.prog host = code ++ exits.map T.frame.label
  labelsUnique : T.LabelsUnique host

namespace CompiledRecTables

variable {T : Target} {lt : LegalTarget} {extCallees : List (SigEntry × Nat)}
  {exits : List Sym} {nX fuel : Nat} {tables : List CallTable} {fs : List Fn}
  {hints : List T.toIsa.Hints} {maxBound : Nat}

@[expose] def boundAt
    (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound) (k : Nat) :
    Nat :=
  M.baseBound + k * M.stepBound

theorem boundAt_mono (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) : M.boundAt k₁ ≤ M.boundAt k₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_right M.stepBound hk) M.baseBound

theorem boundAt_le_max
    (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) : M.boundAt k ≤ maxBound :=
  Nat.le_trans (M.boundAt_mono hk) M.bound_le

theorem code_infix_host
    (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound) :
    M.code.IsInfixAt (T.mach.prog M.host) 0 := by
  rw [M.prog_host]; exact ⟨exits.map T.frame.label, rfl⟩

theorem defined_exit_host
    (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound)
    {g : Sym} (hg : g ∈ exits) : T.Defined M.host g := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  refine ⟨M.code.length + i, ?_⟩
  rw [M.prog_host, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem hi]; rfl

end CompiledRecTables

@[expose] def checkCompileRecTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048) : Bool :=
  checkCompileRecTablesResult T.frame.label L.progSmall
    (compileModuleRecTables T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
      tables fs hints)
    (fs.map Fn.name) (tables.map CallTable.name) exits

private def mkCompiledRecTablesCore {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (code : List T.Directive) (baseBound stepBound : Nat)
    (hcm : compileModuleRecTables T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
      tables fs hints = .ok (code, baseBound, stepBound))
    (hsm : L.progSmall (code ++ exits.map T.frame.label) = true)
    (hu : T.LabelsUnique (L.layoutOf (code ++ exits.map T.frame.label) hsm)) :
    CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound where
  code := code; baseBound := baseBound; stepBound := stepBound
  compileModuleRecTables_eq := hcm
  bound_le := (compileModuleRecTables_bounds_le hcm).1
  maxBound_le := (compileModuleRecTables_bounds_le hcm).2.1
  total_ra_le := (compileModuleRecTables_bounds_le hcm).2.2
  host := L.layoutOf (code ++ exits.map T.frame.label) hsm
  prog_host := L.prog_layoutOf _ _; labelsUnique := hu

def compileRecCheckedTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (htcl : EmitTableClean T.toIsa)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048)
    (h : checkCompileRecTables T L lt extCallees exits nX fuel tables fs hints maxBound = true) :
    CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound :=
  let res := compileModuleRecTables T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
    tables fs hints
  let hp := checkCompileRecTablesResult_parts h
  mkCompiledRecTablesCore L (extractRecCode res) (extractRecBase res) (extractRecStep res) hp.1
    hp.2.2.2.2.2 fun i j l hi hj => by
      rw [L.prog_layoutOf _ hp.2.2.2.2.2] at hi hj
      exact compileModuleRecTables_labelsUnique hcl htcl hp.1 hp.2.2.2.2.1
        (List.all_append.trans ((Bool.and_eq_true _ _).mpr
          ⟨List.all_append.trans ((Bool.and_eq_true _ _).mpr ⟨hp.2.1, hp.2.2.1⟩), hp.2.2.2.1⟩))
        i j l hi hj

@[expose] def checkCompileRecTablesWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048) : Bool :=
  checkCompileRecTablesResultWithLabels T.frame.label L.labelsNodup L.progSmall
    (compileModuleRecTables T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
      tables fs hints)
    (fs.map Fn.name) (tables.map CallTable.name) exits

def compileRecCheckedTablesWithLabels (T : Target) (L : TargetLayout T)
    (lt : LegalTarget) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX fuel : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048)
    (h : checkCompileRecTablesWithLabels T L lt extCallees exits nX fuel tables fs hints
      maxBound = true) :
    CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound :=
  let res := compileModuleRecTables T.toIsa lt T.frame.raBytes extCallees exits nX fuel maxBound
    tables fs hints
  let hp := checkCompileRecTablesWithLabels_parts h
  mkCompiledRecTablesCore L (extractRecCode res) (extractRecBase res) (extractRecStep res) hp.1
    hp.2.2.2 (L.labelsUnique_layoutOf hp.2.2.2 hp.2.2.1)

/-- Measure-indexed linking theorem over any `CompiledRecTables` certificate and host `h`. -/
theorem link_rec_tables_compiled {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host)
    (Γrec : Nat → Env) (Γext : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1
        (legalEnv lt (Env.restrict Γext (mod.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2)
        p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) :
    ∀ k ≤ fuel, ∀ f ∈ mod.fns, T.Defined h f.name ∧
      T.FnSpec h f.name
        (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (M.boundAt k) nX :=
  compileModuleRecTables_sound T h lt mod Γrec Γext extCallees exits nX fuel maxBound tables hints
    M.code M.baseBound M.stepBound k₀ (hfs ▸ M.compileModuleRecTables_eq) hc hu hcyc hwf hsupp
    hrec hext hext_uniq hexits htables

theorem link_rec_tables_compiled_host {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {exits : List Sym} {nX fuel : Nat} {tables : List CallTable} {fs : List Fn}
    {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRecTables T lt [] exits nX fuel tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γrec : Nat → Env) (Γext : Env)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    (htables : T.TablesOk M.host tables) :
    ∀ k ≤ fuel, ∀ f ∈ mod.fns, T.Defined M.host f.name ∧
      T.FnSpec M.host f.name
        (legalEnv lt (Env.onlyFn f (Γrec k)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (M.boundAt k) nX :=
  link_rec_tables_compiled M mod hfs M.host Γrec Γext 0 M.code_infix_host M.labelsUnique hcyc
    hwf hsupp hrec (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h)) (fun _ hg => M.defined_exit_host hg) htables

theorem link_rec_tables_compiled_src_noExit {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {exits : List Sym} {nX fuel : Nat} {tables : List CallTable} {fs : List Fn}
    {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRecTables T lt [] exits nX fuel tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γrec : Nat → Env) (Γext : Env)
    (hcyc : checkCyclic mod = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hrec : ∀ k ≤ fuel, ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γrec k f.name f.as f.rs xs m Q X →
      Func.wp (Env.stepRec (mod.fns.map Fn.sig) (mod.externs.map Extern.sig) Γrec Γext k)
        f.body xs m Q X)
    (htables : T.TablesOk M.host tables)
    {k : Nat} (hk : k ≤ fuel) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hbs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γrec k f.name f.as f.rs args m Q X →
      Γrec k f.name f.as f.rs args m Q X') :
    T.Defined M.host f.name ∧
      T.FnSpec M.host f.name (Γrec k f.name f.as f.rs) (M.boundAt k) nX :=
  let h := link_rec_tables_compiled_host M mod hfs Γrec Γext hcyc hwf hsupp hrec htables k hk f hf
  ⟨h.1, Target.FnSpec.of_spec T (fnSpec_of_legalEnv_onlyFn has hbs h.2)
    fun args m Q X hx => hnoex args m Q X _ hx⟩

theorem run_rec_tables_fnSpec {T : Target} {maxStack maxMem : Nat}
    (I : TargetInit T maxStack maxMem) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) {nm : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hf : T.FnSpec M.host nm spec (M.boundAt k) nX)
    (bsMem : List UInt8) (args : Tup Val as) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post bs} {X : XPost}
    (hspec : spec args (bsMem.At 0x1000#64) Q X) {post : T.mach.State → Prop}
    (hpost : ∀ st, (T.mach.pc st = I.ra0 ∧ ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ Eq m' ⋆ T.Exit I.sp0 (M.boundAt k) ⋆ Std.ExtHashMap.emp)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
        T.mach.pc st = T.mach.labelAddr M.host sym' ∧ T.ArgsIn xs (T.mach.data st)) → post st)
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host) post
      (T.mach.mkState (I.initState (M.boundAt k) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_fnSpec_of M.host (fun _ => M.boundAt k) maxBound (fun _ => M.boundAt_le_max hk)
    hf bsMem args hbs hargs hspec hpost hbound

theorem run_rec_tables_ret1_i64 {T : Target} {maxStack maxMem : Nat}
    (I : TargetInit T maxStack maxMem) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX fuel : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRecTables T lt extCallees exits nX fuel tables fs hints maxBound)
    {k : Nat} (hk : k ≤ fuel) {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec M.host nm spec (M.boundAt k) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()))
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (M.boundAt k) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_i64_of M.host (fun _ => M.boundAt k) maxBound (fun _ => M.boundAt_le_max hk)
    hf bsMem args v hbs hargs hspec hQ hbound

end LeanQbe.T.LinkRec

namespace LeanQbe.T

/-- Top-level alias of `LinkRec.compileModuleRecTables_sound`. -/
abbrev compileModuleRecTables_sound := @LinkRec.compileModuleRecTables_sound

end LeanQbe.T

