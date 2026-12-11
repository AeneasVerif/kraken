module

public import LeanQbe.T.MainLink
public import LeanQbe.T.LinkBudgetLfp
public import LeanQbe.T.LinkUtil
import LeanQbe.T.OptLemmas
import LeanQbe.T.LegalLemmas
import LeanQbe.T.RegaLemmas

/-!
# Target-Parameterized Budget-SCC Linking & `Chunk` Sub-Chunking (`MainLinkScc`)

Target-independent compositional compilation and linking over `MainLink` and `LinkBudgetLfp`
(`BudgetModule`, `CompiledBudgetRec`, `BudgetRecChunkTables`, `Chunk`, `ChunkTables`), sharing one
`BudgetEnv.lfp` linking core (`link_scc_budget_lfp_core`), `compileStepLoop`, and `SccChunkOps`
across 0-table and table-aware certificates.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std Std.ExtHashMap
open LeanQbe.T.LinkRec
open LeanQbe.T.LinkScc

/-! ## 1. `machEnv`, `pullEnv`, and Shared SCC Linking Helpers -/

@[expose] def machEnv (T : Target) (h : T.mach.Host) (n nX : Nat) : Env :=
  fun sym _as bs args m Q X =>
    ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
      T.ArgsIn args s → T.frameSpec.raReg s ra →
      T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
      (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ R) →
      Eventually (T.mach.step h)
        (fun st =>
          (T.mach.pc st = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64),
            Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
            (T.mach.mem (T.mach.data st) =⋆
              Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ T.Defined h sym' ∧ T.mach.pc st = T.mach.labelAddr h sym' ∧
            T.ArgsIn xs (T.mach.data st) ∧
            T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
            ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧ T.frameSpec.raReg (T.mach.data st) ra' ∧
              (T.mach.mem (T.mach.data st) =⋆
                Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆ F ⋆ R)))
        (T.mach.mkState s (T.mach.labelAddr h sym))

@[expose] def pullEnv (lt : LegalTarget) (G : Env) : Env :=
  fun f as bs xs m P E =>
    G f (lt.legalSig as) (lt.legalSig bs) (encodeTup lt as xs) m (legalPost lt P) (legalXPost lt E)

theorem fnSpec_iff_machEnv {T : Target} {h : T.mach.Host} {sym : Sym} {as bs : List Ty}
    {spec : Spec as bs} {n nX : Nat} :
    T.FnSpec h sym spec n nX ↔
      ∀ args m Q X, spec args m Q X → machEnv T h n nX sym as bs args m Q X := Iff.rfl

theorem machEnv_conseq (T : Target) (h : T.mach.Host) (n nX : Nat) :
    ∀ f as bs xs m (Q Q' : Post bs) (X X' : XPost),
      (∀ r m', Q r m' → Q' r m') → (∀ g cs ys m', X g cs ys m' → X' g cs ys m') →
      machEnv T h n nX f as bs xs m Q X → machEnv T h n nX f as bs xs m Q' X' := by
  intro f as bs xs m Q Q' X X' hQ hX hm s ra R ha hra hsp hmem
  refine eventually_weaken _ _ _ _ ?_ (hm s ra R ha hra hsp hmem)
  rintro st (⟨hpc, rets, m', hq, hrets, hrest, hmem'⟩ |
    ⟨sym', cs, xs', m', hx, hd, hpc, has, hsp', ra', n', F, hn', hb', hra', hmem'⟩)
  · exact Or.inl ⟨hpc, rets, m', hQ rets m' hq, hrets, hrest, hmem'⟩
  · exact Or.inr ⟨sym', cs, xs', m', hX sym' cs xs' m' hx, hd, hpc, has, hsp',
      ra', n', F, hn', hb', hra', hmem'⟩

theorem legalEnv_pullEnv_le (lt : LegalTarget) {G : Env}
    (hconseq : ∀ f as bs xs m (Q Q' : Post bs) (X X' : XPost),
      (∀ r m', Q r m' → Q' r m') → (∀ g cs ys m', X g cs ys m' → X' g cs ys m') →
      G f as bs xs m Q X → G f as bs xs m Q' X') :
    Env.le (legalEnv lt (pullEnv lt G)) G := by
  rintro f as' bs' xs' m Q' X' ⟨as, bs, has, hbs, xs, P, E, hxs, hQ, hX, hpull⟩
  subst has; subst hbs
  have hxs' : encodeTup lt as xs = xs' := by simpa only [cast_eq] using hxs
  have hQ' : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁ := fun r m₁ hp => by
    have := hQ r m₁ hp; rwa [cast_eq] at this
  subst hxs'
  exact hconseq f (lt.legalSig as) (lt.legalSig bs) (encodeTup lt as xs) m
    (legalPost lt P) Q' (legalXPost lt E) X' hQ' hX hpull

private theorem compileFn_body_correct (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn) (Γcall : Env)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (f.mid lt) = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (legalEnv lt Γcall g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    ∀ xs m P E', Func.wp Γcall f.body xs m P E' →
      machEnv T host n nX f.name (lt.legalSig f.as) (lt.legalSig f.rs)
        (encodeTup lt f.as xs) m (legalPost lt P) (legalXPost lt E') :=
  fun xs m P E' hwp =>
    PostPairOk.lowerFn_correct host hints E (f.mid lt) (legalEnv lt Γcall) n nX bound
      (fn_mid_wf hwf) hl hc hu hfr hn hcal hex
      (encodeTup lt f.as xs) m (legalPost lt P) (legalXPost lt E')
      (@fn_mid_spec lt f hwf hsupp Γcall xs (encodeTup lt f.as xs) rfl m P E'
        (legalPost lt P) (legalXPost lt E') (fun _ _ h => h) (fun _ _ _ _ h => h) hwp)

private theorem compileFnTables_body_correct (T : Target) [PostPairOkTables T]
    (host : T.mach.Host) (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext)
    (fnTables : List CallTable) (f : Fn) (Γcall : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSourceTables lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (f.midTables lt) fnTables = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E fnTables ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (legalEnv lt Γcall g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E fnTables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host fnTables) :
    ∀ xs m P E', Func.wp Γcall f.body xs m P E' →
      machEnv T host n nX f.name (lt.legalSig f.as) (lt.legalSig f.rs)
        (encodeTup lt f.as xs) m (legalPost lt P) (legalXPost lt E') :=
  fun xs m P E' hwp =>
    PostPairOkTables.lowerFn_tables_correct host hints E fnTables (f.midTables lt)
      (legalEnv lt Γcall) n nX bound (fn_midTables_wf hwf) hl hc hu hfr hn hcal hex htables
      (encodeTup lt f.as xs) m (legalPost lt P) (legalXPost lt E')
      (@fn_midTables_spec lt f hwf hsupp Γcall xs (encodeTup lt f.as xs) rfl m P E'
        (legalPost lt P) (legalXPost lt E') (fun _ _ h => h) (fun _ _ _ _ h => h) hwp)

private theorem extCallee_fnSpec {T : Target} {h : T.mach.Host} {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {extSigs : List SigEntry} {fnNames : List Sym}
    {Γcall Γext : Env} {nX : Nat}
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γext extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hdisj : ∀ p ∈ extCallees, p.1.1 ∉ fnNames)
    (hstep : ∀ g, g ∉ fnNames → ∀ as bs xs m Q X,
      legalEnv lt Γcall g as bs xs m Q X →
      legalEnv lt (Env.restrict Γext extSigs) g as bs xs m Q X)
    {g : Sym} {as' bs' : List Ty} {bg : Nat}
    (hlk : lookupBound extCallees (g, as', bs') = some bg) :
    fnNames.contains g = false ∧
      (match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0) = bg ∧
      T.FnSpec h g (legalEnv lt Γcall g as' bs') bg nX := by
  have hmem := lookupBound_mem hlk; have hnot : g ∉ fnNames := hdisj ((g, as', bs'), bg) hmem
  refine ⟨by simpa [List.contains_eq_mem] using hnot, ?_,
    Target.FnSpec.of_spec T (hext ((g, as', bs'), bg) hmem) (hstep g hnot as' bs')⟩
  cases hfnd : extCallees.find? (fun q => q.1.1 == g) with
  | none => exfalso; have := List.find?_eq_none.mp hfnd ((g, as', bs'), bg) hmem; simp at this
  | some q =>
      exact hext_uniq q (List.mem_of_find?_eq_some hfnd) ((g, as', bs'), bg) hmem
        (beq_iff_eq.mp (find?_pred (p := fun q : SigEntry × Nat => q.1.1 == g) hfnd))

private theorem recCallee_sccStep_fnSpec {T : Target} {h : T.mach.Host} {lt : LegalTarget}
    {M : Module} (hnd : M.namesNodup) {Γrec Γext : Env} {b nX : Nat} {gfn : Fn}
    (hgfn : gfn ∈ M.fns) (hrec : Env.le Γrec (pullEnv lt (machEnv T h b nX))) :
    T.FnSpec h gfn.name
      (legalEnv lt (Env.sccStep M Γrec Γext) gfn.name (lt.legalSig gfn.as) (lt.legalSig gfn.rs))
      b nX := by
  intro args' m0 Q' X' ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hst⟩
  rcases hst with ⟨_, hG⟩ | ⟨hmemE, _⟩
  · exact legalEnv_pullEnv_le lt (machEnv_conseq T h b nX) gfn.name _ _ args' m0 Q' X'
      ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hrec gfn.name as₀ bs₀ xs₀ m0 P₀ E₀ hG⟩
  · exact absurd hmemE (fn_name_not_mem_externs_mod hnd hgfn)

private theorem link_scc_extract_fnSpec {T : Target} {h : T.mach.Host} {lt : LegalTarget}
    {b nX : Nat} {f : Fn} {S : Env}
    (hle : ∀ xs₀ m P₀ E₀, S f.name f.as f.rs xs₀ m P₀ E₀ →
      pullEnv lt (machEnv T h b nX) f.name f.as f.rs xs₀ m P₀ E₀) :
    T.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f S) f.name (lt.legalSig f.as) (lt.legalSig f.rs)) b nX := by
  intro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, _, ha, hb, hsem⟩
  subst ha; subst hb
  exact legalEnv_pullEnv_le lt (machEnv_conseq T h b nX)
    f.name (lt.legalSig f.as) (lt.legalSig f.rs) args m Q X
    ⟨f.as, f.rs, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hle xs₀ m P₀ E₀ hsem⟩

private theorem link_scc_extCallee_step {T : Target} {h : T.mach.Host} {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {extSigs : List SigEntry} {fnNames : List Sym}
    {Γcall Γext : Env} {nX : Nat} {g : Sym} {as' bs' : List Ty} {bg F sb : Nat}
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γext extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hdisj : ∀ p ∈ extCallees, p.1.1 ∉ fnNames)
    (hstep : ∀ g, g ∉ fnNames → ∀ as bs xs m Q X,
      legalEnv lt Γcall g as bs xs m Q X →
      legalEnv lt (Env.restrict Γext extSigs) g as bs xs m Q X)
    (hlk : lookupBound extCallees (g, as', bs') = some bg)
    (hle : F + T.frame.raBytes + bg ≤ sb) (brec : Nat) :
    T.FnSpec h g (legalEnv lt Γcall g as' bs')
      (if fnNames.contains g then brec
        else match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0) nX ∧
      F + T.frame.raBytes + (if fnNames.contains g then brec
        else match extCallees.find? (fun q => q.1.1 == g) with
          | some q => q.2 | none => 0) ≤ sb := by
  obtain ⟨hcon, hbd, hfn⟩ := extCallee_fnSpec hext hext_uniq hdisj hstep hlk
  simp only [hcon, Bool.false_eq_true, ↓reduceIte, hbd]; exact ⟨hfn, hle⟩

private theorem defined_exit_of_prog_eq {T : Target} {host : T.mach.Host}
    {code : List T.Directive} {exits : List Sym}
    (hprog : T.mach.prog host = code ++ exits.map T.frame.label)
    {g : Sym} (hg : g ∈ exits) : T.Defined host g := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  refine ⟨code.length + i, ?_⟩
  rw [hprog, List.getElem?_append_right (by omega), List.getElem?_map]; simp [hi]

/-! ## 2. `compileStepLoop`, `CompiledBudgetRec`, and `link_scc_budget_lfp` -/

@[expose] def compileStepLoop {α : Type _} {I : Isa}
    (step : α → I.Hints → Except String (List I.Directive)) (err : String) :
    List α → List I.Hints → Except String (List I.Directive)
  | [], [] => .ok []
  | x :: xs, h :: hs =>
    match step x h with
    | .ok c =>
      match compileStepLoop step err xs hs with
      | .ok cs => .ok (c ++ cs) | .error e => .error e
    | .error e => .error e
  | _, _ => .error err

theorem compileStepLoop_mono {α : Type _} {I : Isa}
    {step₁ step₂ : α → I.Hints → Except String (List I.Directive)} {err : String}
    (hmono : ∀ x h c, step₁ x h = .ok c → step₂ x h = .ok c) :
    ∀ {xs : List α} {hs : List I.Hints} {code : List I.Directive},
      compileStepLoop step₁ err xs hs = .ok code → compileStepLoop step₂ err xs hs = .ok code
  | [], [], _, h => h
  | [], _ :: _, _, h | _ :: _, [], _, h => by dsimp only [compileStepLoop] at h; cases h
  | x :: xs, hint :: hs, _, h => by
    dsimp only [compileStepLoop] at h ⊢
    cases hst : step₁ x hint with
    | error _ => simp [hst] at h
    | ok c =>
      rw [hst] at h; rw [hmono x hint c hst]; dsimp only
      cases hrest : compileStepLoop step₁ err xs hs with
      | error _ => simp [hrest] at h
      | ok _ => rw [hrest] at h; rw [compileStepLoop_mono hmono hrest]; exact h

theorem compileStepLoop_append {α : Type _} {I : Isa}
    {step : α → I.Hints → Except String (List I.Directive)} {err : String} :
    ∀ {xs₁ xs₂ : List α} {hs₁ hs₂ : List I.Hints} {c₁ c₂ : List I.Directive},
      compileStepLoop step err xs₁ hs₁ = .ok c₁ →
      compileStepLoop step err xs₂ hs₂ = .ok c₂ →
      compileStepLoop step err (xs₁ ++ xs₂) (hs₁ ++ hs₂) = .ok (c₁ ++ c₂)
  | [], _, [], _, _, _, h₁, h₂ => by
    dsimp only [compileStepLoop] at h₁; simp only [Except.ok.injEq] at h₁; subst h₁; exact h₂
  | [], _, _ :: _, _, _, _, h₁, _ | _ :: _, _, [], _, _, _, h₁, _ => by
    dsimp only [compileStepLoop] at h₁; cases h₁
  | x :: xs₁, xs₂, h :: hs₁, hs₂, _, _, h₁, h₂ => by
    rw [List.cons_append, List.cons_append]; dsimp only [compileStepLoop] at h₁ ⊢
    cases hst : step x h with
    | error _ => simp [hst] at h₁
    | ok c =>
      simp only [hst] at h₁ ⊢
      cases hrest : compileStepLoop step err xs₁ hs₁ with
      | error _ => simp [hrest] at h₁
      | ok _ =>
        simp only [hrest, Except.ok.injEq] at h₁; subst h₁
        rw [compileStepLoop_append hrest h₂, List.append_assoc]

theorem compileStepLoop_mem {α : Type _} {I : Isa}
    {step : α → I.Hints → Except String (List I.Directive)} {err : String} :
    ∀ {xs : List α} {hs : List I.Hints} {code : List I.Directive},
      compileStepLoop step err xs hs = .ok code →
      ∀ x ∈ xs, ∃ hint c k_f, step x hint = .ok c ∧ c.IsInfixAt code k_f ∧ k_f ≤ code.length
  | [], _, _, _, _, hx => nomatch hx
  | _ :: _, [], _, h, _, _ => by dsimp only [compileStepLoop] at h; cases h
  | x0 :: xs, hint :: hs, _, h, x, hx => by
    dsimp only [compileStepLoop] at h
    cases hst : step x0 hint with
    | error _ => simp [hst] at h
    | ok c0 =>
      rw [hst] at h
      cases hrest : compileStepLoop step err xs hs with
      | error _ => simp [hrest] at h
      | ok cs =>
        simp only [hrest, Except.ok.injEq] at h; subst h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hint, c0, 0, hst, ⟨cs, rfl⟩, Nat.zero_le _⟩
        · obtain ⟨hint', c', k', hst', ⟨tail, htail⟩, hklen'⟩ := compileStepLoop_mem hrest x hx'
          refine ⟨hint', c', c0.length + k', hst', ⟨tail, ?_⟩, by simp; exact hklen'⟩
          rw [← List.drop_drop, List.drop_left' rfl, htail]

theorem compileStepLoop_compileList {α : Type _} {I : Isa} (toFn : α → Fn)
    (compileOne : I.Hints → Fn → Except String (List I.Directive))
    {step : α → I.Hints → Except String (List I.Directive)} {err : String}
    (hstep : ∀ x h c, step x h = .ok c → compileOne h (toFn x) = .ok c) :
    ∀ {xs : List α} {hs : List I.Hints} {code : List I.Directive},
      compileStepLoop step err xs hs = .ok code →
      compileList I compileOne (xs.map toFn) hs = .ok code
  | [], [], _, h => by dsimp only [compileStepLoop] at h; cases h; rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by dsimp only [compileStepLoop] at h; cases h
  | x :: xs, hint :: hs, _, h => by
    dsimp only [compileStepLoop] at h
    cases hst : step x hint with
    | error _ => simp [hst] at h
    | ok c =>
      rw [hst] at h
      cases hrest : compileStepLoop step err xs hs with
      | error _ => simp [hrest] at h
      | ok cs =>
        simp only [hrest, Except.ok.injEq] at h; subst h
        dsimp only [List.map, compileList]
        simp [hstep x hint c hst, compileStepLoop_compileList toFn compileOne hstep hrest]

private theorem ext_disj_of_forall {α : Type _} (getName : α → Sym)
    {ext : List (SigEntry × Nat)} {xs : List α} (hdisj : ∀ p ∈ ext, p.1.1 ∉ xs.map getName) :
    ext.any (fun p => xs.any (fun x => getName x == p.1.1)) = false := by
  cases hne : ext.any (fun p => xs.any (fun x => getName x == p.1.1)) with
  | false => rfl
  | true =>
      obtain ⟨p, hp, hf⟩ := List.any_eq_true.mp hne
      obtain ⟨x, hxm, hnm⟩ := List.any_eq_true.mp hf
      exact absurd ((beq_iff_eq.mp hnm) ▸ List.mem_map_of_mem hxm) (hdisj p hp)

private theorem ext_disj_names_to_items {α : Type _} (getName : α → Sym)
    {extCallees : List (SigEntry × Nat)} {xs : List α}
    (h : !(extCallees.any (fun p => (xs.map getName).any (fun nm => nm == p.1.1))) = true) :
    (extCallees.any (fun p => xs.any (fun x => getName x == p.1.1))) = false :=
  bool_not_eq_false (by simpa [List.any_map, Function.comp_def] using h)

private theorem ext_disj_of_not_any {ext₀ : List (SigEntry × Nat)} {fnNames : List Sym}
    (h : !(ext₀.any (fun p => fnNames.any (fun nm => nm == p.1.1))) = true) :
    ∀ p ∈ ext₀, p.1.1 ∉ fnNames := fun p hp hmem => by
  have hfalse := bool_not_eq_false h
  rw [List.any_eq_true.mpr ⟨p, hp, List.any_eq_true.mpr ⟨p.1.1, hmem, by simp⟩⟩] at hfalse
  cases hfalse

@[expose] def sigListBeq : List SigEntry → List SigEntry → Bool
  | [], [] => true
  | a :: as, b :: bs => SigEntry.beq a b && sigListBeq as bs
  | _, _ => false

theorem sigListBeq_eq : ∀ {xs ys : List SigEntry}, sigListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      dsimp only [sigListBeq] at h; simp only [Bool.and_eq_true, SigEntry.beq_iff_eq] at h
      rw [h.1, sigListBeq_eq h.2]

@[expose] def checkHostNamesOk {T : Target} (L : TargetLayout T) (exits : List Sym)
    (fnNames : List Sym) (code : List T.Directive) : Bool :=
  fnNames.all fnNameOk && exits.all fnNameOk && stringsNodup (fnNames ++ exits) &&
  L.progSmall (code ++ exits.map T.frame.label)

@[expose] def checkAndBoundBudgetRecMid (I : Isa) (raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (h : I.Hints) (mf : Fn) (bfn : BudgetFn) : Bool :=
  checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h mf.ext bfn

@[expose] def checkAndBoundBudgetRec (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (bfn : BudgetFn) (h : I.Hints) : Bool :=
  checkAndBoundBudgetRecMid I raBytes recSigs extCallees exits nX h (bfn.toFn.mid lt) bfn

@[expose] def checkAndBoundBudgetRecMidTables (I : Isa) (raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (h : I.Hints) (mf : Fn) (bfn : BudgetFn) : Bool :=
  checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h mf.ext mf.tables bfn

@[expose] def checkAndBoundBudgetRecTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (bfn : BudgetFn) (h : I.Hints) : Bool :=
  checkAndBoundBudgetRecMidTables I raBytes recSigs extCallees exits nX h
    (bfn.toFn.midTables lt) bfn

@[expose] def budgetStep (I : Isa) (lt : LegalTarget) (raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (bfn : BudgetFn) (h : I.Hints) : Except String (List I.Directive) :=
  let f := bfn.toFn; let mf := f.mid lt
  match Rega.lowerFn I h mf.ext mf,
        checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h mf.ext bfn with
  | .ok c, true => .ok (I.postPair c)
  | .error e, _ => .error s!"{f.name}: {e}"
  | _, false => .error s!"{f.name}: frame/callee budget exceeded or unknown callee/exit"

@[expose] def compileModuleBudgetRecAux (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) :
    List BudgetFn → List I.Hints → Except String (List I.Directive) :=
  compileStepLoop (budgetStep I lt raBytes recSigs extCallees exits nX)
    "compileModuleBudgetRec: fn/hints length mismatch"

@[expose] def compileModuleBudgetRec (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (bfs : List BudgetFn) (hints : List I.Hints) (exportBounds : List (Sym × Nat) := []) :
    Except String (List I.Directive) :=
  let recSigs := bfs.map fun b => (b.toFn.name, lt.legalSig b.toFn.as, lt.legalSig b.toFn.rs)
  if extCallees.any (fun p => bfs.any (fun b => b.toFn.name == p.1.1)) then
    .error "compileModuleBudgetRec: external callee collides with module function"
  else if !(Nat.ble maxBound (2 ^ 64) && Nat.ble (maxBound + raBytes) (2 ^ 64) &&
      exportBounds.all (fun p => Nat.ble p.2 maxBound)) then
    .error s!"compileModuleBudgetRec: stack bound overflow (maxBound={maxBound})"
  else compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX bfs hints

@[expose] def budgetRecSigsOf (lt : LegalTarget) (bfs : List BudgetFn) : List SigEntry :=
  bfs.map fun b => (b.toFn.name, lt.legalSig b.toFn.as, lt.legalSig b.toFn.rs)

@[expose] def sigBoundsBudgetRecOf (lt : LegalTarget) (bfs : List BudgetFn)
    (exportBounds : List (Sym × Nat)) (maxBound : Nat) : List (SigEntry × Nat) :=
  bfs.map fun b =>
    ((b.toFn.name, lt.legalSig b.toFn.as, lt.legalSig b.toFn.rs),
      budgetBound exportBounds maxBound b.toFn.name)

@[expose] def checkCompileBudgetRecResult {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (res : Except String (List D)) (fnNames exits : List Sym) : Bool :=
  match res with
  | .error _ => false
  | .ok code => fnNames.all fnNameOk && exits.all fnNameOk &&
      stringsNodup (fnNames ++ exits) && progSmall (code ++ exits.map label)

@[expose] def extractBudgetRecCode {D : Type} : Except String (List D) → List D
  | .ok c => c | .error _ => []

attribute [irreducible] extractBudgetRecCode

private theorem checkBudgetCallees_spec {F raBytes minEntry : Nat} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} {gs : List SigEntry}
    (h : checkBudgetCallees F raBytes minEntry recSigs extCallees gs = true) :
    ∀ g ∈ gs, g ∈ recSigs ∨ (g ∉ recSigs ∧ ∃ bg, lookupBound extCallees g = some bg ∧
      F + raBytes + bg ≤ minEntry) := by
  intro g hg; have hall := List.all_eq_true.mp h g hg
  by_cases hrec : recSigs.any (SigEntry.beq g) = true
  · obtain ⟨s, hs, heq⟩ := List.any_eq_true.mp hrec
    exact Or.inl ((SigEntry.beq_iff_eq.mp heq) ▸ hs)
  · have hrec_f := Bool.eq_false_iff.mpr hrec
    rw [hrec_f] at hall; simp only [Bool.false_eq_true, ↓reduceIte] at hall
    have hnr : g ∉ recSigs := fun hm =>
      hrec (List.any_eq_true.mpr ⟨g, hm, SigEntry.beq_iff_eq.mpr rfl⟩)
    cases hlk : lookupBound extCallees g with
    | none => rw [hlk] at hall; simp at hall
    | some bg => rw [hlk] at hall; exact Or.inr ⟨hnr, bg, rfl, Nat.le_of_ble_eq_true hall⟩

private theorem checkAndBoundBudgetRecExtTables_spec {I : Isa} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {h : I.Hints} {ext : Rega.Ext} {fnTables : List CallTable} {bfn : BudgetFn}
    (hc : checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h ext fnTables
      bfn = true) :
    Rega.effFrame I h ext fnTables + raBytes ≤ bfn.maxFrame ∧
      (∀ g ∈ ext.callees, g ∈ recSigs ∨
        (g ∉ recSigs ∧ ∃ bg, lookupBound extCallees g = some bg ∧
          Rega.effFrame I h ext fnTables + raBytes + bg ≤ bfn.minEntry)) ∧
      (∀ g ∈ ext.exits, g ∈ exits ∧ nX ≤ bfn.minEntry) := by
  dsimp only [checkAndBoundBudgetRecExtTables] at hc; simp only [Bool.and_eq_true] at hc
  refine ⟨Nat.le_of_ble_eq_true hc.1.1.1, checkBudgetCallees_spec hc.1.1.2, fun g hg => ?_⟩
  have hne : ext.exits.isEmpty = false := by cases he : ext.exits <;> simp_all
  have hor := hc.2; rw [hne] at hor; simp only [Bool.false_or] at hor
  exact ⟨by simpa using List.all_eq_true.mp hc.1.2 g hg, Nat.le_of_ble_eq_true hor⟩

private theorem checkAndBoundBudgetRecExt_spec {I : Isa} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {h : I.Hints} {ext : Rega.Ext} {bfn : BudgetFn}
    (hc : checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h ext bfn = true) :
    Rega.effFrame I h ext + raBytes ≤ bfn.maxFrame ∧
      (∀ g ∈ ext.callees, g ∈ recSigs ∨
        (g ∉ recSigs ∧ ∃ bg, lookupBound extCallees g = some bg ∧
          Rega.effFrame I h ext + raBytes + bg ≤ bfn.minEntry)) ∧
      (∀ g ∈ ext.exits, g ∈ exits ∧ nX ≤ bfn.minEntry) :=
  checkAndBoundBudgetRecExtTables_spec (fnTables := []) hc

private theorem checkBudgetCallees_mono_lookupBound {F raBytes minEntry : Nat}
    {recSigs : List SigEntry} {ext₁ ext₂ : List (SigEntry × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    {gs : List SigEntry} (hc : checkBudgetCallees F raBytes minEntry recSigs ext₁ gs = true) :
    checkBudgetCallees F raBytes minEntry recSigs ext₂ gs = true := by
  dsimp only [checkBudgetCallees] at hc ⊢; rw [List.all_eq_true] at hc ⊢
  intro g hg; have h1 := hc g hg
  by_cases hrec : recSigs.any (SigEntry.beq g) = true
  · simp only [hrec, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr hrec, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hlk : lookupBound ext₁ g with
    | none => rw [hlk] at h1; simp at h1
    | some bg => rw [hlk] at h1; rw [hmono g bg hlk]; exact h1

private theorem checkAndBoundBudgetRecExtTables_mono_lookupBound {I : Isa} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees₁ extCallees₂ : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {h : I.Hints} {ext : Rega.Ext} {fnTables : List CallTable}
    {bfn : BudgetFn}
    (hmono : ∀ g bg, lookupBound extCallees₁ g = some bg → lookupBound extCallees₂ g = some bg)
    (hc : checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees₁ exits nX h ext fnTables
      bfn = true) :
    checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees₂ exits nX h ext fnTables
      bfn = true := by
  dsimp only [checkAndBoundBudgetRecExtTables] at hc ⊢; simp only [Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨hc.1.1.1, checkBudgetCallees_mono_lookupBound hmono hc.1.1.2⟩, hc.1.2⟩, hc.2⟩

private theorem checkAndBoundBudgetRecExt_mono_lookupBound {I : Isa} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees₁ extCallees₂ : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {h : I.Hints} {ext : Rega.Ext} {bfn : BudgetFn}
    (hmono : ∀ g bg, lookupBound extCallees₁ g = some bg → lookupBound extCallees₂ g = some bg)
    (hc : checkAndBoundBudgetRecExt I raBytes recSigs extCallees₁ exits nX h ext bfn = true) :
    checkAndBoundBudgetRecExt I raBytes recSigs extCallees₂ exits nX h ext bfn = true :=
  checkAndBoundBudgetRecExtTables_mono_lookupBound (fnTables := []) hmono hc

theorem compileModuleBudgetRecAux_mono_lookupBound {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {exits : List Sym} {nX : Nat} {ext₁ ext₂ : List (SigEntry × Nat)}
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    (h : compileModuleBudgetRecAux I lt raBytes recSigs ext₁ exits nX bfs hints = .ok code) :
    compileModuleBudgetRecAux I lt raBytes recSigs ext₂ exits nX bfs hints = .ok code :=
  compileStepLoop_mono (fun bfn hint _ hst => by
    dsimp only [budgetStep] at hst ⊢
    split at hst
    · rename_i c hl hc; simp only [hl, checkAndBoundBudgetRecExt_mono_lookupBound hmono hc, hst]
    · cases hst
    · cases hst) h

theorem compileModuleBudgetRec_mono_lookupBound {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {ext₁ ext₂ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {bfs : List BudgetFn} {hints : List I.Hints} {exportBounds : List (Sym × Nat)}
    {code : List I.Directive}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    (hdisj : ∀ p ∈ ext₂, p.1.1 ∉ bfs.map (fun b => b.toFn.name))
    (h : compileModuleBudgetRec I lt raBytes ext₁ exits nX maxBound
      bfs hints exportBounds = .ok code) :
    compileModuleBudgetRec I lt raBytes ext₂ exits nX maxBound
      bfs hints exportBounds = .ok code := by
  dsimp only [compileModuleBudgetRec] at h ⊢; split at h
  · simp at h
  · rw [ext_disj_of_forall (fun b : BudgetFn => b.toFn.name) hdisj]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hov : (!(Nat.ble maxBound (2 ^ 64) && Nat.ble (maxBound + raBytes) (2 ^ 64) &&
        exportBounds.all (fun p => Nat.ble p.2 maxBound))) = true
    · simp [hov] at h
    · simp only [hov] at h ⊢; exact compileModuleBudgetRecAux_mono_lookupBound hmono h

theorem compile_of_compileModuleBudgetRec {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {bfs : List BudgetFn} {hints : List I.Hints} {exportBounds : List (Sym × Nat)}
    {code : List I.Directive}
    (h : compileModuleBudgetRec I lt raBytes extCallees exits nX maxBound bfs hints exportBounds =
      .ok code) : compile I lt (bfs.map BudgetFn.toFn) hints = .ok code := by
  dsimp only [compileModuleBudgetRec] at h
  split at h; · simp at h
  split at h; · simp at h
  refine compileStepLoop_compileList BudgetFn.toFn (compileFn I lt) (fun bfn hint _ hst => ?_) h
  dsimp only [budgetStep] at hst
  split at hst
  · rename_i c' hl _; simp only [Except.ok.injEq] at hst; rw [← hst]
    simp [compileFn, compileFnWithMid, hl]
  · cases hst
  · cases hst

theorem compileModuleBudgetRec_bounds_le {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {bfs : List BudgetFn} {hints : List I.Hints} {exportBounds : List (Sym × Nat)}
    {code : List I.Directive}
    (h : compileModuleBudgetRec I lt raBytes extCallees exits nX maxBound bfs hints exportBounds =
      .ok code) :
    maxBound ≤ 2 ^ 64 ∧ maxBound + raBytes ≤ 2 ^ 64 ∧
      exportBounds.all (fun p => Nat.ble p.2 maxBound) = true := by
  dsimp only [compileModuleBudgetRec] at h
  split at h; · simp at h
  split at h; · simp at h
  · rename_i hok; simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hok
    exact ⟨Nat.le_of_ble_eq_true hok.1.1, Nat.le_of_ble_eq_true hok.1.2, hok.2⟩

private theorem compileModuleBudgetRecAux_mem {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX bfs hints = .ok code) :
    ∀ bfn ∈ bfs, ∃ hint c k_f,
      Rega.lowerFn I hint (bfn.toFn.mid lt).ext (bfn.toFn.mid lt) = .ok c ∧
      (I.postPair c).IsInfixAt code k_f ∧ k_f ≤ code.length ∧
      checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX hint
        (bfn.toFn.mid lt).ext bfn = true := by
  intro bfn hbfn
  obtain ⟨hint, c, k_f, hst, hinf, hklen⟩ := compileStepLoop_mem h bfn hbfn
  dsimp only [budgetStep] at hst
  split at hst
  · rename_i c0 hl hc; simp only [Except.ok.injEq] at hst; subst hst
    exact ⟨hint, c0, k_f, hl, hinf, hklen, hc⟩
  · cases hst
  · cases hst

theorem compileModuleBudgetRec_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    {lt : LegalTarget} {raBytes : Nat} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat} {bfs : List BudgetFn} {hints : List T.toIsa.Hints}
    {exportBounds : List (Sym × Nat)} {code : List T.Directive}
    (hcm : compileModuleBudgetRec T.toIsa lt raBytes extCallees exits nX maxBound bfs hints
      exportBounds = .ok code)
    (hnd : (bfs.map (fun b => b.toFn.name) ++ exits).Nodup)
    (hok : (bfs.map (fun b => b.toFn.name) ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j :=
  compile_labelsUnique hcl (compile_of_compileModuleBudgetRec hcm)
    (by simpa [List.map_map, Function.comp_def] using hnd)
    (by simpa [List.map_map, Function.comp_def] using hok)

private theorem compileModuleBudgetRec_disjoint {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {bfs : List BudgetFn} {hints : List I.Hints} {exportBounds : List (Sym × Nat)}
    {code : List I.Directive}
    (h : compileModuleBudgetRec I lt raBytes extCallees exits nX maxBound bfs hints exportBounds =
      .ok code) :
    (∀ p ∈ extCallees, p.1.1 ∉ bfs.map (fun b => b.toFn.name)) ∧
      compileModuleBudgetRecAux I lt raBytes
        (bfs.map fun b => (b.toFn.name, lt.legalSig b.toFn.as, lt.legalSig b.toFn.rs))
        extCallees exits nX bfs hints = .ok code := by
  dsimp only [compileModuleBudgetRec] at h; split at h; · simp at h
  · rename_i hno; split at h; · simp at h
    · refine ⟨fun p hp hm => ?_, h⟩
      obtain ⟨b, hb, hnm⟩ := List.mem_map.mp hm
      exact hno (List.any_eq_true.mpr ⟨p, hp, List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr hnm⟩⟩)

private theorem budgetBound_le_max {exportBounds : List (Sym × Nat)} {maxBound : Nat}
    (hexp : exportBounds.all (fun p => Nat.ble p.2 maxBound) = true) (nm : Sym) :
    budgetBound exportBounds maxBound nm ≤ maxBound := by
  dsimp only [budgetBound]
  cases hlk : lookupFnBound exportBounds nm with
  | none => exact Nat.le_refl _
  | some _ => exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hexp _ (lookupFnBound_mem hlk))

structure CompiledBudgetRec (T : Target) (lt : LegalTarget) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (bfs : List BudgetFn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048) (exportBounds : List (Sym × Nat) := []) where
  code : List T.Directive
  compileModuleBudgetRec_eq :
    compileModuleBudgetRec T.toIsa lt T.frame.raBytes extCallees exits nX maxBound
      bfs hints exportBounds = .ok code
  compile_eq : compile T.toIsa lt (bfs.map BudgetFn.toFn) hints = .ok code
  maxBound_le : maxBound ≤ 2 ^ 64
  total_ra_le : maxBound + T.frame.raBytes ≤ 2 ^ 64
  exportBounds_le : exportBounds.all (fun p => Nat.ble p.2 maxBound) = true
  host : T.mach.Host
  prog_host : T.mach.prog host = code ++ exits.map T.frame.label
  labelsUnique : T.LabelsUnique host

namespace CompiledBudgetRec
variable {T : Target} {lt : LegalTarget} {extCallees : List (SigEntry × Nat)}
  {exits : List Sym} {nX : Nat} {bfs : List BudgetFn} {hints : List T.toIsa.Hints}
  {maxBound : Nat} {exportBounds : List (Sym × Nat)}
@[expose] def bound
    (_M : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds)
    (nm : Sym) : Nat := budgetBound exportBounds maxBound nm
@[expose] def sigBounds
    (_M : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds) :
    List (SigEntry × Nat) := sigBoundsBudgetRecOf lt bfs exportBounds maxBound
theorem bound_le_max
    (M : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds)
    (nm : Sym) : M.bound nm ≤ maxBound := budgetBound_le_max M.exportBounds_le nm
theorem bound_ra_le
    (M : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds)
    (nm : Sym) : M.bound nm + T.frame.raBytes ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.add_le_add_right (M.bound_le_max nm) _) M.total_ra_le
theorem code_infix_host
    (M : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds) :
    M.code.IsInfixAt (T.mach.prog M.host) 0 := by
  rw [M.prog_host]; exact ⟨exits.map T.frame.label, rfl⟩
theorem defined_exit_host
    (M : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds)
    {g : Sym} (hg : g ∈ exits) : T.Defined M.host g :=
  defined_exit_of_prog_eq M.prog_host hg
end CompiledBudgetRec

@[expose] def checkCompileBudgetRecLit {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (code : List D) (fnNames exits : List Sym) : Bool :=
  checkCompileBudgetRecResult label progSmall (.ok code) fnNames exits

theorem checkCompileBudgetRecLit_parts {D : Type} {label : Sym → D}
    {progSmall : List D → Bool} {code : List D} {fnNames exits : List Sym}
    (h : checkCompileBudgetRecLit label progSmall code fnNames exits = true) :
    fnNames.all fnNameOk = true ∧ exits.all fnNameOk = true ∧
      (fnNames ++ exits).Nodup ∧ progSmall (code ++ exits.map label) = true := by
  simp only [checkCompileBudgetRecLit, checkCompileBudgetRecResult, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, stringsNodup_nodup h.1.2, h.2⟩

@[expose] def compileCheckedBudgetRecLit (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (bfs : List BudgetFn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (exportBounds : List (Sym × Nat) := []) (code : List T.Directive)
    (hcm : compileModuleBudgetRec T.toIsa lt T.frame.raBytes extCallees exits nX maxBound
      bfs hints exportBounds = .ok code)
    (hchk : checkCompileBudgetRecLit T.frame.label L.progSmall code
      (bfs.map (fun b => b.toFn.name)) exits = true) :
    CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds where
  code := code; compileModuleBudgetRec_eq := hcm
  compile_eq := compile_of_compileModuleBudgetRec hcm
  maxBound_le := (compileModuleBudgetRec_bounds_le hcm).1
  total_ra_le := (compileModuleBudgetRec_bounds_le hcm).2.1
  exportBounds_le := (compileModuleBudgetRec_bounds_le hcm).2.2
  host := L.layoutOf (code ++ exits.map T.frame.label) (checkCompileBudgetRecLit_parts hchk).2.2.2
  prog_host := L.prog_layoutOf _ _
  labelsUnique := by
    have hp := checkCompileBudgetRecLit_parts hchk; intro i j l hi hj
    rw [L.prog_layoutOf _ hp.2.2.2] at hi hj
    exact compileModuleBudgetRec_labelsUnique hcl hcm hp.2.2.1
      (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.1, hp.2.1⟩) i j l hi hj

structure RecBudgetSubChunk (T : Target) (lt : LegalTarget) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) : Type 1 where
  bfs : List BudgetFn
  hints : List T.toIsa.Hints
  code : List T.Directive
  compileAux_eq :
    compileModuleBudgetRecAux T.toIsa lt T.frame.raBytes
      recSigs extCallees exits nX bfs hints = .ok code

@[expose] def recBudgetSubchunksBfs {T : Target} {lt : LegalTarget} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX)) : List BudgetFn :=
  scs.foldr (fun sc acc => sc.bfs ++ acc) []
@[expose] def recBudgetSubchunksHints {T : Target} {lt : LegalTarget} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX)) : List T.toIsa.Hints :=
  scs.foldr (fun sc acc => sc.hints ++ acc) []
@[expose] def recBudgetSubchunksCode {T : Target} {lt : LegalTarget} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX)) : List T.Directive :=
  scs.foldr (fun sc acc => sc.code ++ acc) []

theorem compileModuleBudgetRecAux_append {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {bfs₁ bfs₂ : List BudgetFn} {hints₁ hints₂ : List I.Hints} {c₁ c₂ : List I.Directive}
    (h₁ : compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX bfs₁ hints₁ = .ok c₁)
    (h₂ : compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX bfs₂ hints₂ = .ok c₂) :
    compileModuleBudgetRecAux I lt raBytes recSigs extCallees exits nX
      (bfs₁ ++ bfs₂) (hints₁ ++ hints₂) = .ok (c₁ ++ c₂) :=
  compileStepLoop_append h₁ h₂

theorem compileModuleBudgetRecAux_subchunks_eq {T : Target} {lt : LegalTarget}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} :
    ∀ scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX),
      compileModuleBudgetRecAux T.toIsa lt T.frame.raBytes recSigs extCallees exits nX
        (recBudgetSubchunksBfs scs) (recBudgetSubchunksHints scs) = .ok (recBudgetSubchunksCode scs)
  | [] => rfl
  | sc :: scs => compileModuleBudgetRecAux_append sc.compileAux_eq
      (compileModuleBudgetRecAux_subchunks_eq scs)

@[expose] def checkRecBudgetSubchunks {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    (maxBound : Nat) (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX)) : Bool :=
  let bfs := recBudgetSubchunksBfs scs; let fnNames := bfs.map (fun b => b.toFn.name)
  sigListBeq recSigs (budgetRecSigsOf lt bfs) &&
  !(extCallees.any (fun p => fnNames.any (fun nm => nm == p.1.1))) &&
  Nat.ble maxBound (2 ^ 64) && Nat.ble (maxBound + T.frame.raBytes) (2 ^ 64) &&
  exportBounds.all (fun p => Nat.ble p.2 maxBound) &&
  checkHostNamesOk L exits fnNames (recBudgetSubchunksCode scs)

theorem linkBudgetRecSubchunks_cm {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    (maxBound : Nat) (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX))
    (h : checkRecBudgetSubchunks L maxBound exportBounds scs = true) :
    compileModuleBudgetRec T.toIsa lt T.frame.raBytes extCallees exits nX maxBound
      (recBudgetSubchunksBfs scs) (recBudgetSubchunksHints scs) exportBounds =
      .ok (recBudgetSubchunksCode scs) := by
  dsimp only [checkRecBudgetSubchunks] at h; simp only [Bool.and_eq_true] at h
  have haux := (congrArg (fun r => compileModuleBudgetRecAux T.toIsa lt T.frame.raBytes r
    extCallees exits nX (recBudgetSubchunksBfs scs) (recBudgetSubchunksHints scs))
    (sigListBeq_eq h.1.1.1.1.1)).symm.trans (compileModuleBudgetRecAux_subchunks_eq scs)
  dsimp only [budgetRecSigsOf] at haux; dsimp only [compileModuleBudgetRec]
  simp only [ext_disj_names_to_items (fun b : BudgetFn => b.toFn.name) h.1.1.1.1.2,
    Bool.false_eq_true, ↓reduceIte, h.1.1.1.2, h.1.1.2, h.1.2, Bool.and_self, Bool.not_true]
  exact haux

theorem linkBudgetRecSubchunks_chk {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    (maxBound : Nat) (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX))
    (h : checkRecBudgetSubchunks L maxBound exportBounds scs = true) :
    checkCompileBudgetRecLit T.frame.label L.progSmall (recBudgetSubchunksCode scs)
      ((recBudgetSubchunksBfs scs).map (fun b => b.toFn.name)) exits = true := by
  dsimp only [checkRecBudgetSubchunks, checkHostNamesOk] at h; simp only [Bool.and_eq_true] at h
  simp only [checkCompileBudgetRecLit, checkCompileBudgetRecResult, Bool.and_eq_true]; exact h.2

@[expose] def linkBudgetRecSubchunks {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa) {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} (maxBound : Nat) (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX))
    (h : checkRecBudgetSubchunks L maxBound exportBounds scs = true) :
    CompiledBudgetRec T lt extCallees exits nX (recBudgetSubchunksBfs scs)
      (recBudgetSubchunksHints scs) maxBound exportBounds :=
  compileCheckedBudgetRecLit T L lt hcl extCallees exits nX (recBudgetSubchunksBfs scs)
    (recBudgetSubchunksHints scs) maxBound exportBounds (recBudgetSubchunksCode scs)
    (linkBudgetRecSubchunks_cm L maxBound exportBounds scs h)
    (linkBudgetRecSubchunks_chk L maxBound exportBounds scs h)

private theorem wp_evalMono :
    BudgetFn.EvalMono (fun Γcall _ bfn => Func.wp Γcall bfn.toFn.body) :=
  fun bfn _ _ _ _ hC _ xs m _ _ hwp => wp_env_mono hC (bfn.toFn.body Val Cont xs) m hwp

private theorem legalEnv_budgetCallSlot_ext {BM : BudgetModule} {lt : LegalTarget}
    {bfn : BudgetFn} {Γext : BudgetEnv} {G : BudgetEnv} {sb : Nat}
    {g : Sym} (hg : g ∉ BM.fns.map (fun b => b.toFn.name))
    {as bs : List Ty} {xs' : Tup Val as} {m0 : Mem 64} {Q' : Post bs} {X' : XPost}
    (h : legalEnv lt (BudgetEnv.callSlot BM bfn Γext G sb) g as bs xs' m0 Q' X') :
    legalEnv lt (Env.restrict (Γext (sb - bfn.maxFrame)) BM.extSigs) g as bs xs' m0 Q' X' := by
  rcases h with ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hstep⟩
  rcases hstep with ⟨hsig, _⟩ | ⟨hsig, hΓ⟩
  · obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hsig
    have hnm : b.toFn.name = g := congrArg Prod.fst hbeq
    exact absurd (hnm ▸ List.mem_map_of_mem hb) hg
  · exact ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hsig, hΓ⟩

/-- Shared `BudgetEnv.lfp` SCC linking core parameterized over per-function lowering witnesses. -/
private theorem link_scc_budget_lfp_core {T : Target} {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    (BM : BudgetModule) (h : T.mach.Host) (Γext : Env)
    (hcyc : checkCyclic BM.toModule = true)
    (hdisj : ∀ p ∈ extCallees, p.1.1 ∉ BM.fns.map (fun b => b.toFn.name))
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γext BM.extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (extOf : BudgetFn → Rega.Ext) (effOf : T.toIsa.Hints → BudgetFn → Nat)
    (hmem : ∀ bfn ∈ BM.fns, ∃ hint,
      T.Defined h bfn.toFn.name ∧
      effOf hint bfn + T.frame.raBytes ≤ bfn.maxFrame ∧
      (∀ g ∈ (extOf bfn).callees, g ∈ budgetRecSigsOf lt BM.fns ∨
        (g ∉ budgetRecSigsOf lt BM.fns ∧ ∃ bg, lookupBound extCallees g = some bg ∧
          effOf hint bfn + T.frame.raBytes + bg ≤ bfn.minEntry)) ∧
      (∀ g ∈ (extOf bfn).exits, g ∈ exits ∧ nX ≤ bfn.minEntry) ∧
      (∀ (Γcall : Env) (sb : Nat) (bound : Sym → Nat), effOf hint bfn ≤ sb →
        sb + T.frame.raBytes ≤ 2 ^ 64 →
        (∀ g as' bs', (g, as', bs') ∈ (extOf bfn).callees →
          T.FnSpec h g (legalEnv lt Γcall g as' bs') (bound g) nX ∧
          effOf hint bfn + T.frame.raBytes + bound g ≤ sb) →
        (∀ g ∈ (extOf bfn).exits, T.Defined h g ∧ nX ≤ sb) →
        ∀ xs m P E, Func.wp Γcall bfn.toFn.body xs m P E →
          machEnv T h sb nX bfn.toFn.name (lt.legalSig bfn.toFn.as) (lt.legalSig bfn.toFn.rs)
            (encodeTup lt bfn.toFn.as xs) m (legalPost lt P) (legalXPost lt E))) :
    ∀ sb, sb + T.frame.raBytes ≤ 2 ^ 64 → ∀ bfn ∈ BM.fns,
      T.Defined h bfn.toFn.name ∧ T.FnSpec h bfn.toFn.name
        (legalEnv lt (Env.onlyFn bfn.toFn (BudgetEnv.semScc BM Γext sb))
          bfn.toFn.name (lt.legalSig bfn.toFn.as) (lt.legalSig bfn.toFn.rs)) sb nX := by
  have hnd := Module.namesNodup_of_checkNamesNodup ((Bool.and_eq_true _ _).mp hcyc).1
  let cap := 2 ^ 64 - T.frame.raBytes
  let G : BudgetEnv := fun sb => pullEnv lt (machEnv T h sb nX)
  have hpre : ∀ sb, sb ≤ cap → Env.le (BudgetEnv.sccOp BM Γext G sb) (G sb) := by
    intro sb hsb_cap f as bs xs m P E hΦ
    rcases hΦ with ⟨bfn, hbfn, rfl, rfl, rfl, hmax, hmin, hwp⟩
    obtain ⟨hint, _, hfr_max, hcal_b, hex_b, hbody⟩ := hmem bfn hbfn
    let bound : Sym → Nat := fun g =>
      if (BM.fns.map (fun b => b.toFn.name)).contains g then sb - bfn.maxFrame
      else match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0
    have hcal : ∀ g as' bs', (g, as', bs') ∈ (extOf bfn).callees →
        T.FnSpec h g (legalEnv lt (BudgetEnv.callSlot BM bfn (BudgetEnv.const Γext) G sb) g as' bs')
          (bound g) nX ∧
        effOf hint bfn + T.frame.raBytes + bound g ≤ sb := by
      intro g as' bs' hg
      rcases hcal_b (g, as', bs') hg with hrec_sig | ⟨_, bg, hlk, _⟩
      · obtain ⟨gbfn, hgbfn, hgeq⟩ := List.mem_map.mp hrec_sig
        rcases Prod.mk.inj hgeq with ⟨rfl, hsig_ab⟩; rcases Prod.mk.inj hsig_ab with ⟨rfl, rfl⟩
        have hcon : (BM.fns.map (fun b => b.toFn.name)).contains gbfn.toFn.name = true := by
          simpa using List.mem_map_of_mem hgbfn
        dsimp only [bound]; simp only [hcon, ↓reduceIte]
        have hstep_eq : BudgetEnv.callSlot BM bfn (BudgetEnv.const Γext) G sb =
            Env.sccStep BM.toModule (G (sb - bfn.maxFrame)) Γext := by
          funext _ _ _ _ _ _ _
          simp [BudgetEnv.callSlot, BudgetEnv.sccStep, Env.sccStep, BudgetModule.fnSigs,
            BudgetModule.extSigs, BudgetModule.toModule, List.map_map, Function.comp_def,
            ParamEnv.const]
        exact ⟨hstep_eq ▸ recCallee_sccStep_fnSpec hnd (List.mem_map_of_mem hgbfn) (Env.le_refl _),
          by omega⟩
      · exact link_scc_extCallee_step hext hext_uniq hdisj
          (fun g hnot _ _ _ _ _ _ hleg => (legalEnv_budgetCallSlot_ext
            (Γext := BudgetEnv.const Γext) hnot hleg :
              legalEnv lt (Env.restrict Γext BM.extSigs) _ _ _ _ _ _ _))
          hlk (by omega) (sb - bfn.maxFrame)
    exact hbody (BudgetEnv.callSlot BM bfn (BudgetEnv.const Γext) G sb) sb bound
      (by omega) (by dsimp only [cap] at hsb_cap; omega) hcal
      (fun g hg => ⟨hexits g (hex_b g hg).1, Nat.le_trans (hex_b g hg).2 hmin⟩) xs m P E hwp
  have hlfp := BudgetEnv.lfp_le_of_prefix_below
    (BudgetEnv.mkSccOp_budgetLocal BM (BudgetEnv.const Γext) wp_evalMono) cap G hpre
  intro sb hsb bfn hbfn
  have hsb_cap : sb ≤ cap := by dsimp only [cap]; omega
  obtain ⟨_, hdef, _⟩ := hmem bfn hbfn
  exact ⟨hdef, link_scc_extract_fnSpec fun xs₀ m P₀ E₀ hsem =>
    hlfp sb hsb_cap bfn.toFn.name bfn.toFn.as bfn.toFn.rs xs₀ m P₀ E₀ hsem⟩

/-- **Single-shot `BudgetEnv.lfp` SCC linking theorem (`link_scc_budget_lfp`).** -/
theorem link_scc_budget_lfp {T : Target} [PostPairOk T] {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {bfs : List BudgetFn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    {exportBounds : List (Sym × Nat)}
    (M : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds)
    (BM : BudgetModule) (hbfs : BM.fns = bfs) (h : T.mach.Host) (Γext : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcyc : checkCyclic BM.toModule = true) (hwf : ∀ bfn ∈ BM.fns, bfn.toFn.Wf)
    (hsupp : ∀ bfn ∈ BM.fns, (bfn.toFn.earlyOpt).body.supportsSource lt = true)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γext BM.extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g) :
    ∀ sb, sb + T.frame.raBytes ≤ 2 ^ 64 → ∀ bfn ∈ BM.fns,
      T.Defined h bfn.toFn.name ∧ T.FnSpec h bfn.toFn.name
        (legalEnv lt (Env.onlyFn bfn.toFn (BudgetEnv.semScc BM Γext sb))
          bfn.toFn.name (lt.legalSig bfn.toFn.as) (lt.legalSig bfn.toFn.rs)) sb nX := by
  obtain ⟨hdisj, haux⟩ := compileModuleBudgetRec_disjoint
    (show compileModuleBudgetRec T.toIsa lt T.frame.raBytes extCallees exits nX maxBound
      BM.fns hints exportBounds = .ok M.code from hbfs ▸ M.compileModuleBudgetRec_eq)
  refine link_scc_budget_lfp_core BM h Γext hcyc hdisj hext hext_uniq hexits
    (fun bfn => (bfn.toFn.mid lt).ext)
    (fun hint bfn => Rega.effFrame T.toIsa hint (bfn.toFn.mid lt).ext) fun bfn hbfn => ?_
  obtain ⟨hint, c, k_f, hl, hinf, hklen, hchk⟩ := compileModuleBudgetRecAux_mem haux bfn hbfn
  obtain ⟨hfr_max, hcal_b, hex_b⟩ := checkAndBoundBudgetRecExt_spec hchk
  have hinf' := list_isInfixAt_trans hklen hinf hc
  exact ⟨hint, defined_of_lowerFn_postPair (f := bfn.toFn.mid lt) hl hinf', hfr_max, hcal_b, hex_b,
    fun Γcall sb bound hfr hsb hcal hex =>
      compileFn_body_correct T h lt hint (bfn.toFn.mid lt).ext bfn.toFn Γcall sb nX bound
        (hwf bfn hbfn) (hsupp bfn hbfn) hl hinf' hu hfr hsb hcal hex⟩

theorem link_scc_budget_lfp_host {T : Target} [PostPairOk T] {lt : LegalTarget}
    {exits : List Sym} {nX : Nat}
    {bfs : List BudgetFn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    {exportBounds : List (Sym × Nat)}
    (M : CompiledBudgetRec T lt [] exits nX bfs hints maxBound exportBounds)
    (BM : BudgetModule) (hbfs : BM.fns = bfs) (Γext : Env)
    (hcyc : checkCyclic BM.toModule = true) (hwf : ∀ bfn ∈ BM.fns, bfn.toFn.Wf)
    (hsupp : ∀ bfn ∈ BM.fns, (bfn.toFn.earlyOpt).body.supportsSource lt = true) :
    ∀ sb, sb + T.frame.raBytes ≤ 2 ^ 64 → ∀ bfn ∈ BM.fns,
      T.Defined M.host bfn.toFn.name ∧ T.FnSpec M.host bfn.toFn.name
        (legalEnv lt (Env.onlyFn bfn.toFn (BudgetEnv.semScc BM Γext sb))
          bfn.toFn.name (lt.legalSig bfn.toFn.as) (lt.legalSig bfn.toFn.rs)) sb nX :=
  link_scc_budget_lfp M BM hbfs M.host Γext 0 M.code_infix_host M.labelsUnique hcyc hwf hsupp
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ hg => M.defined_exit_host hg)

/-! ## 3. Generic SCC Chunk-List Engine (`SccChunkOps`) -/

@[expose] def externsOfSigs (sigs : List SigEntry) : List Extern :=
  sigs.map fun s => ⟨s.1, s.2.1, s.2.2⟩

theorem externsOfSigs_map_sig (sigs : List SigEntry) :
    (externsOfSigs sigs).map Extern.sig = sigs := by
  induction sigs with
  | nil => rfl
  | cons s _ ih => rcases s with ⟨nm, as, bs⟩; simpa [externsOfSigs, Extern.sig] using ih

structure SccChunkOps (T : Target) (lt : LegalTarget) (exits : List Sym) (nX : Nat)
    (C : Type 1) : Type 2 where
  fns : C → List Fn
  code : C → List T.Directive
  maxBound : C → Nat
  extCallees : C → List (SigEntry × Nat)
  sigBounds : C → List (SigEntry × Nat)
  bound : C → Sym → Nat
  callsOk : List SigEntry → C → Bool
  sem : List SigEntry → C → Env → Env
  allFns : List C → List Fn
  allCode : List C → List T.Directive
  allMaxBound : List C → Nat
  checkExt : List (SigEntry × Nat) → List C → Bool
  checkCalls : List SigEntry → List C → Bool
  listBound : List C → Sym → Nat
  listSem : List SigEntry → Env → List C → Env
  allFns_nil : allFns [] = [] := by intros; rfl
  allFns_cons : ∀ c cs, allFns (c :: cs) = fns c ++ allFns cs := by intros; rfl
  allCode_nil : allCode [] = [] := by intros; rfl
  allCode_cons : ∀ c cs, allCode (c :: cs) = code c ++ allCode cs := by intros; rfl
  allMaxBound_nil : allMaxBound [] = 0 := by intros; rfl
  allMaxBound_cons : ∀ c cs, allMaxBound (c :: cs) = Nat.max (maxBound c) (allMaxBound cs) := by
    intros; rfl
  checkExt_cons : ∀ acc c cs, checkExt acc (c :: cs) =
    (checkExtCompat acc (extCallees c) && checkExt ((sigBounds c).reverse ++ acc) cs) := by
    intros; rfl
  checkCalls_cons : ∀ es c cs, checkCalls es (c :: cs) =
    (callsOk es c && checkCalls ((fns c).map Fn.sig ++ es) cs) := by intros; rfl
  listBound_nil : ∀ nm, listBound [] nm = 0 := by intros; rfl
  listBound_cons : ∀ c cs nm, listBound (c :: cs) nm =
    (if ((fns c).map Fn.name).contains nm then bound c nm else listBound cs nm) := by
    intros; rfl
  listSem_nil : ∀ es Γ₀, listSem es Γ₀ [] = Γ₀ := by intros; rfl
  listSem_cons : ∀ es Γ₀ c cs, listSem es Γ₀ (c :: cs) =
    listSem ((fns c).map Fn.sig ++ es) (sem es c Γ₀) cs := by intros; rfl
  bound_le : ∀ c nm, bound c nm ≤ maxBound c
  mem_sigBounds : ∀ c {p}, p ∈ sigBounds c →
    ∃ g ∈ fns c, p = ((g.name, lt.legalSig g.as, lt.legalSig g.rs), bound c g.name)
  sem_intro_ext : ∀ c {extSigs Γ₀ f as bs xs m Q X},
    (f, as, bs) ∈ extSigs → Γ₀ f as bs xs m Q X → sem extSigs c Γ₀ f as bs xs m Q X
  sem_elim : ∀ c {extSigs Γ₀ f as bs xs m Q X},
    sem extSigs c Γ₀ f as bs xs m Q X →
    (f, as, bs) ∈ (fns c).map Fn.sig ∨ ((f, as, bs) ∈ extSigs ∧ Γ₀ f as bs xs m Q X)

namespace SccChunkOps

variable {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} {C : Type 1}
  (O : SccChunkOps T lt exits nX C)

theorem sem_iff_of_not_mem (c : C) {extSigs : List SigEntry} {Γ₀ : Env}
    {f : Sym} {as bs : List Ty} (hnot : f ∉ (O.fns c).map Fn.name) (hmem : (f, as, bs) ∈ extSigs)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    O.sem extSigs c Γ₀ f as bs xs m Q X ↔ Γ₀ f as bs xs m Q X :=
  ⟨fun h => (O.sem_elim c h).elim
    (fun hs => by
      obtain ⟨g, hg, he⟩ := List.mem_map.mp hs
      have hnm : g.name = f := congrArg Prod.fst he
      exact absurd (hnm ▸ List.mem_map_of_mem hg) hnot) And.right,
    O.sem_intro_ext c hmem⟩

theorem allFns_append : ∀ (cs₁ cs₂ : List C),
    O.allFns (cs₁ ++ cs₂) = O.allFns cs₁ ++ O.allFns cs₂
  | [], _ => by rw [List.nil_append, O.allFns_nil, List.nil_append]
  | c :: cs₁, cs₂ => by
      rw [List.cons_append, O.allFns_cons, O.allFns_cons, allFns_append cs₁ cs₂, List.append_assoc]

theorem allCode_append : ∀ (cs₁ cs₂ : List C),
    O.allCode (cs₁ ++ cs₂) = O.allCode cs₁ ++ O.allCode cs₂
  | [], _ => by rw [List.nil_append, O.allCode_nil, List.nil_append]
  | c :: cs₁, cs₂ => by
      rw [List.cons_append, O.allCode_cons, O.allCode_cons, allCode_append cs₁ cs₂,
        List.append_assoc]

theorem maxBound_append : ∀ (cs₁ cs₂ : List C),
    O.allMaxBound (cs₁ ++ cs₂) = Nat.max (O.allMaxBound cs₁) (O.allMaxBound cs₂)
  | [], _ => by rw [List.nil_append, O.allMaxBound_nil]; simp
  | c :: cs₁, cs₂ => by
      rw [List.cons_append, O.allMaxBound_cons, O.allMaxBound_cons, maxBound_append cs₁ cs₂]
      exact (Nat.max_assoc _ _ _).symm

theorem mem_chunk_of_mem_allFns {f : Fn} :
    ∀ {chunks : List C}, f ∈ O.allFns chunks → ∃ c ∈ chunks, f ∈ O.fns c
  | [], h => by rw [O.allFns_nil] at h; nomatch h
  | c₀ :: _, h => by
      rw [O.allFns_cons] at h
      exact (List.mem_append.mp h).elim (fun h0 => ⟨c₀, List.mem_cons_self, h0⟩) fun hcs => by
        obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_allFns hcs
        exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

private theorem mem_allFns_of_mem {c : C} :
    ∀ {cs : List C}, c ∈ cs → ∀ {g : Fn}, g ∈ O.fns c → g ∈ O.allFns cs
  | [], hc, _, _ => nomatch hc
  | _ :: _, hc, _, hg => by
      rw [O.allFns_cons]
      rcases List.mem_cons.mp hc with rfl | hds
      · exact List.mem_append_left _ hg
      · exact List.mem_append_right _ (mem_allFns_of_mem hds hg)

theorem listBound_le_max :
    ∀ (chunks : List C) (nm : Sym), O.listBound chunks nm ≤ O.allMaxBound chunks
  | [], nm => by rw [O.listBound_nil, O.allMaxBound_nil]; exact Nat.le_refl 0
  | c :: cs, nm => by
      rw [O.listBound_cons, O.allMaxBound_cons]; split
      · exact Nat.le_trans (O.bound_le c nm) (Nat.le_max_left _ _)
      · exact Nat.le_trans (listBound_le_max cs nm) (Nat.le_max_right _ _)

theorem listBound_eq_chunk :
    ∀ (chunks : List C), ((O.allFns chunks).map Fn.name).Nodup →
      ∀ c ∈ chunks, ∀ {nm : Sym}, nm ∈ (O.fns c).map Fn.name → O.listBound chunks nm = O.bound c nm
  | [], _, _, hc, _, _ => nomatch hc
  | c₀ :: cs, hnd, c, hc, nm, hnm => by
      rw [O.allFns_cons, List.map_append] at hnd
      have hnd_s := List.nodup_append.mp hnd
      rw [O.listBound_cons]
      rcases List.mem_cons.mp hc with rfl | hcs
      · have hcon : ((O.fns c).map Fn.name).contains nm = true := by
          simpa [List.contains_eq_mem] using hnm
        simp only [hcon, ↓reduceIte]
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hnm
        have hnot0 : f.name ∉ (O.fns c₀).map Fn.name := fun h0 => hnd_s.2.2 f.name h0 f.name
          (List.mem_map_of_mem (O.mem_allFns_of_mem hcs hf)) rfl
        have hcon : ((O.fns c₀).map Fn.name).contains f.name = false := by
          simpa [List.contains_eq_mem] using hnot0
        simp only [hcon, Bool.false_eq_true, ↓reduceIte]
        exact listBound_eq_chunk cs hnd_s.2.1 c hcs (List.mem_map_of_mem hf)

private theorem code_labels (hcl : Rega.LabelClean T.toIsa)
    (hchunk : ∀ (c : C), ((O.fns c).map Fn.name).Nodup →
      (O.fns c).all (fun f => fnNameOk f.name) = true →
      (∀ (i : Nat) (l : Sym), (O.code c)[i]? = some (T.frame.label l) →
        ∃ f ∈ O.fns c, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
      (∀ (i j : Nat) (l : Sym), (O.code c)[i]? = some (T.frame.label l) →
        (O.code c)[j]? = some (T.frame.label l) → i = j)) :
    ∀ (chunks : List C),
      ((O.allFns chunks).map Fn.name).Nodup →
      (O.allFns chunks).all (fun f => fnNameOk f.name) = true →
      (∀ (i : Nat) (l : Sym), (O.allCode chunks)[i]? = some (T.frame.label l) →
        ∃ f ∈ O.allFns chunks, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
      (∀ (i j : Nat) (l : Sym), (O.allCode chunks)[i]? = some (T.frame.label l) →
        (O.allCode chunks)[j]? = some (T.frame.label l) → i = j)
  | [], _, _ => ⟨fun _ _ hi => by rw [O.allCode_nil] at hi; simp at hi,
      fun _ _ _ hi => by rw [O.allCode_nil] at hi; simp at hi⟩
  | c :: cs, hnd, hok => by
      rw [O.allFns_cons, List.map_append] at hnd
      rw [O.allFns_cons, List.all_append, Bool.and_eq_true] at hok
      have hnd_s := List.nodup_append.mp hnd
      obtain ⟨hc_mem, hc_uniq⟩ := hchunk c hnd_s.1 hok.1
      obtain ⟨ih_mem, ih_uniq⟩ := code_labels hcl hchunk cs hnd_s.2.1 hok.2
      have hdisj : ∀ {i₁ j₁ : Nat} {l : Sym}, (O.code c)[i₁]? = some (T.frame.label l) →
          (O.allCode cs)[j₁]? = some (T.frame.label l) → False := by
        intro i₁ j₁ l hi₁ hj₁
        obtain ⟨f₁, hf₁, rfl | ⟨a, rfl⟩⟩ := hc_mem i₁ l hi₁ <;>
          obtain ⟨f₂, hf₂, hnm | ⟨b, hnm⟩⟩ := ih_mem j₁ _ hj₁
        · exact hnd_s.2.2 f₁.name (List.mem_map_of_mem hf₁) f₂.name (List.mem_map_of_mem hf₂) hnm
        · exact lname_ne_cross (List.all_eq_true.mp hok.1 f₁ hf₁) hnm.symm
        · exact lname_ne_cross (List.all_eq_true.mp hok.2 f₂ hf₂) hnm
        · exact hnd_s.2.2 f₁.name (List.mem_map_of_mem hf₁) f₂.name (List.mem_map_of_mem hf₂)
            (lname_inj_cross (List.all_eq_true.mp hok.1 f₁ hf₁)
              (List.all_eq_true.mp hok.2 f₂ hf₂) hnm).1
      constructor
      · intro i l hi; rw [O.allCode_cons] at hi; rw [O.allFns_cons]
        by_cases hlt : i < (O.code c).length
        · rw [List.getElem?_append_left hlt] at hi
          obtain ⟨f, hf, hl⟩ := hc_mem i l hi; exact ⟨f, List.mem_append_left _ hf, hl⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
          obtain ⟨f, hf, hl⟩ := ih_mem (i - (O.code c).length) l hi
          exact ⟨f, List.mem_append_right _ hf, hl⟩
      · intro i j l hi hj; rw [O.allCode_cons] at hi hj
        by_cases hic : i < (O.code c).length <;> by_cases hjc : j < (O.code c).length
        · rw [List.getElem?_append_left hic] at hi; rw [List.getElem?_append_left hjc] at hj
          exact hc_uniq i j l hi hj
        · rw [List.getElem?_append_left hic] at hi
          rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj; exact (hdisj hi hj).elim
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
          rw [List.getElem?_append_left hjc] at hj; exact (hdisj hj hi).elim
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
          rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj
          have heq := ih_uniq (i - (O.code c).length) (j - (O.code c).length) l hi hj; omega

theorem sem_agree_earlier :
    ∀ (cs : List C) (extSigs : List SigEntry) (Γ₀ : Env) {f : Fn},
      f.name ∉ (O.allFns cs).map Fn.name → f.sig ∈ extSigs →
      ∀ xs m Q X, O.listSem extSigs Γ₀ cs f.name f.as f.rs xs m Q X ↔
        Γ₀ f.name f.as f.rs xs m Q X
  | [], _, _, _, _, _, _, _, _, _ => by rw [O.listSem_nil]
  | c :: cs, extSigs, Γ₀, f, hnot, hmem, xs, m, Q, X => by
      rw [O.allFns_cons, List.map_append, List.mem_append, not_or] at hnot
      rw [O.listSem_cons, sem_agree_earlier cs ((O.fns c).map Fn.sig ++ extSigs)
        (O.sem extSigs c Γ₀) hnot.2 (List.mem_append_right _ hmem) xs m Q X]
      exact O.sem_iff_of_not_mem c hnot.1 hmem xs m Q X

theorem sem_of_head {c : C} {cs : List C} {extSigs : List SigEntry} {Γ₀ : Env} {f : Fn}
    (hnot : f.name ∉ (O.allFns cs).map Fn.name) (xs : Tup Val f.as) (m : Mem 64)
    (Q : Post f.rs) (X : XPost) (h : O.sem extSigs c Γ₀ f.name f.as f.rs xs m Q X) :
    O.listSem extSigs Γ₀ (c :: cs) f.name f.as f.rs xs m Q X := by
  rw [O.listSem_cons]
  rcases O.sem_elim c h with hsig | ⟨hex, _⟩
  · exact (O.sem_agree_earlier cs ((O.fns c).map Fn.sig ++ extSigs) (O.sem extSigs c Γ₀)
      hnot (List.mem_append_left _ hsig) xs m Q X).mpr h
  · exact (O.sem_agree_earlier cs ((O.fns c).map Fn.sig ++ extSigs) (O.sem extSigs c Γ₀)
      hnot (List.mem_append_right _ hex) xs m Q X).mpr h

private theorem sig_decomp {h : T.mach.Host} (c : C) (cs : List C)
    (acc : List (SigEntry × Nat)) (extSigs : List SigEntry) (Γcur : Env)
    (hnd : (((O.fns c).map Fn.name ++ (O.allFns cs).map Fn.name) ++ extSigs.map Prod.fst).Nodup)
    (hchunk_spec : ∀ g ∈ O.fns c, T.Defined h g.name ∧ T.FnSpec h g.name
      (legalEnv lt (Env.onlyFn g (O.sem extSigs c Γcur)) g.name
        (lt.legalSig g.as) (lt.legalSig g.rs)) (O.bound c g.name) nX)
    (hacc : ∀ p ∈ acc,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γcur extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hacc_uniq : ∀ p ∈ acc, ∀ q ∈ acc, p.1.1 = q.1.1 → p.2 = q.2)
    (hdisj_c_ext : ∀ p ∈ acc, p.1.1 ∉ (O.fns c).map Fn.name)
    (hacc_disj : ∀ p ∈ acc, p.1.1 ∉ (O.fns c ++ O.allFns cs).map Fn.name) :
    ((O.allFns cs).map Fn.name ++ ((O.fns c).map Fn.sig ++ extSigs).map Prod.fst).Nodup ∧
    (∀ p ∈ (O.sigBounds c).reverse ++ acc, T.FnSpec h p.1.1
      (legalEnv lt (Env.restrict (O.sem extSigs c Γcur) ((O.fns c).map Fn.sig ++ extSigs))
        p.1.1 p.1.2.1 p.1.2.2) p.2 nX) ∧
    (∀ p ∈ (O.sigBounds c).reverse ++ acc, ∀ q ∈ (O.sigBounds c).reverse ++ acc,
      p.1.1 = q.1.1 → p.2 = q.2) ∧
    (∀ p ∈ (O.sigBounds c).reverse ++ acc, p.1.1 ∉ (O.allFns cs).map Fn.name) := by
  have hnd_1 := List.nodup_append.mp hnd; have hnd_fns := List.nodup_append.mp hnd_1.1
  have hmapFst : ((O.fns c).map Fn.sig ++ extSigs).map Prod.fst =
      (O.fns c).map Fn.name ++ extSigs.map Prod.fst := by simp [List.map_append, Fn.sig]
  have hndS : (((O.fns c).map Fn.sig ++ extSigs).map Prod.fst).Nodup := by
    rw [hmapFst]; exact List.nodup_append.mpr ⟨hnd_fns.1, hnd_1.2.1,
      fun a ha b hb he => hnd_1.2.2 a (List.mem_append_left _ ha) b hb he⟩
  have hsigB : ∀ p ∈ (O.sigBounds c).reverse, ∃ g ∈ O.fns c,
      p = ((g.name, lt.legalSig g.as, lt.legalSig g.rs), O.bound c g.name) :=
    fun p hp => O.mem_sigBounds c (List.mem_reverse.mp hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmapFst]; refine List.nodup_append.mpr ⟨hnd_fns.2.1, by rw [← hmapFst]; exact hndS,
      fun a ha b hb he => (List.mem_append.mp hb).elim (fun h => hnd_fns.2.2 b h a ha he.symm)
        (fun h => hnd_1.2.2 a (List.mem_append_right _ ha) b h he)⟩
  · intro p hp; rcases List.mem_append.mp hp with hp_c | hp_acc
    · obtain ⟨g, hg, rfl⟩ := hsigB p hp_c
      refine Target.FnSpec.of_spec T (hchunk_spec g hg).2 fun _ _ _ _ ⟨_, _, has₀, hbs₀,
          _, _, _, hxs₀, hQ₀, hX₀, hmemS, hΓ⟩ => ?_
      obtain ⟨rfl, rfl⟩ := mem_unique_fst hndS hmemS
        (List.mem_append_left _ (List.mem_map_of_mem hg))
      exact ⟨g.as, g.rs, has₀, hbs₀, _, _, _, hxs₀, hQ₀, hX₀, rfl, rfl, rfl, hΓ⟩
    · refine Target.FnSpec.of_spec T (hacc p hp_acc) fun _ _ _ _ ⟨_, _, has₀, hbs₀,
          xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hmemS, hΓ⟩ => ?_
      have hnot_fn := hdisj_c_ext p hp_acc
      rcases List.mem_append.mp hmemS with hm_c | hm_e
      · obtain ⟨fn, hfn, heq⟩ := List.mem_map.mp hm_c
        exact absurd ((congrArg Prod.fst heq) ▸ List.mem_map_of_mem hfn) hnot_fn
      · exact ⟨_, _, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hm_e,
          (O.sem_iff_of_not_mem c hnot_fn hm_e _ _ _ _).mp hΓ⟩
  · intro p hp q hq hnm; rcases List.mem_append.mp hp with hp_c | hp_acc <;>
        rcases List.mem_append.mp hq with hq_c | hq_acc
    · obtain ⟨g₁, hg₁, rfl⟩ := hsigB p hp_c; obtain ⟨g₂, hg₂, rfl⟩ := hsigB q hq_c
      rw [fn_eq_of_mem_fns hnd_fns.1 hg₁ hg₂ hnm]
    · obtain ⟨g₁, hg₁, rfl⟩ := hsigB p hp_c
      exact absurd (hnm ▸ List.mem_map_of_mem hg₁) (hdisj_c_ext q hq_acc)
    · obtain ⟨g₂, hg₂, rfl⟩ := hsigB q hq_c
      exact absurd (hnm.symm ▸ List.mem_map_of_mem hg₂) (hdisj_c_ext p hp_acc)
    · exact hacc_uniq p hp_acc q hq_acc hnm
  · intro p hp hm; rcases List.mem_append.mp hp with hp_c | hp_acc
    · obtain ⟨g, hg, rfl⟩ := hsigB p hp_c
      exact hnd_fns.2.2 g.name (List.mem_map_of_mem hg) g.name hm rfl
    · exact hacc_disj p hp_acc (by rw [List.map_append]; exact List.mem_append_right _ hm)

private theorem link_fnSpec (h : T.mach.Host) (suppPred : Fn → Prop)
    (hstep : ∀ (c : C) (k₀ : Nat) (acc : List (SigEntry × Nat)) (extSigs : List SigEntry)
      (Γcur : Env), (O.code c).IsInfixAt (T.mach.prog h) k₀ →
      (∀ g bg, lookupBound (O.extCallees c) g = some bg → lookupBound acc g = some bg) →
      O.callsOk extSigs c = true → ((O.fns c).map Fn.name).Nodup → (extSigs.map Prod.fst).Nodup →
      (∀ a ∈ (O.fns c).map Fn.name, ∀ b ∈ extSigs.map Prod.fst, a ≠ b) →
      (∀ g ∈ O.fns c, g.Wf) → (∀ g ∈ O.fns c, suppPred g) →
      (∀ p ∈ acc,
        T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γcur extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ acc, ∀ q ∈ acc, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ acc, p.1.1 ∉ (O.fns c).map Fn.name) →
      ∀ g ∈ O.fns c, T.Defined h g.name ∧ T.FnSpec h g.name
        (legalEnv lt (Env.onlyFn g (O.sem extSigs c Γcur)) g.name
          (lt.legalSig g.as) (lt.legalSig g.rs)) (O.bound c g.name) nX) :
    ∀ (ext₀ : List (SigEntry × Nat)) (extSigs : List SigEntry) (Γ₀ : Env)
      (chunks : List C) (k₀ : Nat),
      (O.allCode chunks).IsInfixAt (T.mach.prog h) k₀ →
      O.checkExt ext₀ chunks = true →
      O.checkCalls extSigs chunks = true →
      ((O.allFns chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup →
      (∀ f ∈ O.allFns chunks, f.Wf) →
      (∀ f ∈ O.allFns chunks, suppPred f) →
      (∀ p ∈ ext₀,
        T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ ext₀, p.1.1 ∉ (O.allFns chunks).map Fn.name) →
      ∀ c ∈ chunks, ∀ f ∈ O.fns c, T.Defined h f.name ∧ T.FnSpec h f.name
        (legalEnv lt (Env.onlyFn f (O.listSem extSigs Γ₀ chunks)) f.name
          (lt.legalSig f.as) (lt.legalSig f.rs)) (O.bound c f.name) nX
  | _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, hc => nomatch hc
  | ext₀, extSigs, Γ₀, c :: cs, k₀, hc, hchkExt, hcalls, hnd, hwf, hsupp, hext, hext_uniq,
      hext_disj, c', hc' => by
      intro f hf
      rw [O.checkExt_cons, Bool.and_eq_true] at hchkExt
      rw [O.checkCalls_cons, Bool.and_eq_true] at hcalls
      rw [O.allCode_cons] at hc
      obtain ⟨hinf_c, hinf_cs⟩ := List.IsInfixAt.append hc
      have hnd_top : (((O.fns c).map Fn.name ++ (O.allFns cs).map Fn.name) ++
          extSigs.map Prod.fst).Nodup := by rwa [O.allFns_cons, List.map_append] at hnd
      have hnd_1 := List.nodup_append.mp hnd_top; have hnd_fns := List.nodup_append.mp hnd_1.1
      have hdisj_c_ext : ∀ p ∈ ext₀, p.1.1 ∉ (O.fns c).map Fn.name := fun p hp hm =>
        hext_disj p hp (by rw [O.allFns_cons, List.map_append]; exact List.mem_append_left _ hm)
      have hchunk_spec := hstep c k₀ ext₀ extSigs Γ₀ hinf_c
        (checkExtCompat_lookupBound hchkExt.1) hcalls.1 hnd_fns.1 hnd_1.2.1
        (fun a ha b hb he => hnd_1.2.2 a (List.mem_append_left _ ha) b hb he)
        (fun g hg => hwf g (by rw [O.allFns_cons]; exact List.mem_append_left _ hg))
        (fun g hg => hsupp g (by rw [O.allFns_cons]; exact List.mem_append_left _ hg))
        hext hext_uniq hdisj_c_ext
      rcases List.mem_cons.mp hc' with rfl | hcs
      · refine ⟨(hchunk_spec f hf).1, Target.FnSpec.of_spec T (hchunk_spec f hf).2
          fun _ _ _ _ ⟨_, _, has₀, hbs₀, _, _, _, hxs₀, hQ₀, hX₀, _, ha, hb, hsem⟩ => ?_⟩
        subst ha; subst hb; rw [O.listSem_cons] at hsem
        have hnot_rest : f.name ∉ (O.allFns cs).map Fn.name := fun hm =>
          hnd_fns.2.2 f.name (List.mem_map_of_mem hf) f.name hm rfl
        exact ⟨f.as, f.rs, has₀, hbs₀, _, _, _, hxs₀, hQ₀, hX₀, rfl, rfl, rfl,
          (O.sem_agree_earlier cs ((O.fns c').map Fn.sig ++ extSigs) (O.sem extSigs c' Γ₀)
            hnot_rest (List.mem_append_left _ (List.mem_map_of_mem hf)) _ _ _ _).mp hsem⟩
      · have hext_disj' : ∀ p ∈ ext₀, p.1.1 ∉ (O.fns c ++ O.allFns cs).map Fn.name := by
          rwa [← O.allFns_cons]
        obtain ⟨hnd_cs, hacc', hacc_uniq', hacc_disj'⟩ :=
          O.sig_decomp c cs ext₀ extSigs Γ₀ hnd_top hchunk_spec hext hext_uniq
            hdisj_c_ext hext_disj'
        rw [O.listSem_cons]
        exact link_fnSpec h suppPred hstep ((O.sigBounds c).reverse ++ ext₀)
          ((O.fns c).map Fn.sig ++ extSigs) (O.sem extSigs c Γ₀) cs (k₀ + (O.code c).length)
          hinf_cs hchkExt.2 hcalls.2 hnd_cs
          (fun g hg => hwf g (by rw [O.allFns_cons]; exact List.mem_append_right _ hg))
          (fun g hg => hsupp g (by rw [O.allFns_cons]; exact List.mem_append_right _ hg))
          hacc' hacc_uniq' hacc_disj' c' hcs f hf

end SccChunkOps

private theorem acyc_module_step_setup {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {fs : List Fn} {extSigs : List SigEntry} {exits : List Sym} {nX : Nat}
    {acc : List (SigEntry × Nat)} {Γcur : Env}
    (hnd_fns : (fs.map Fn.name).Nodup) (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_fns_ext : ∀ a ∈ fs.map Fn.name, ∀ b ∈ extSigs.map Prod.fst, a ≠ b)
    (hacc : ∀ p ∈ acc,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γcur extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hdisj_c_ext : ∀ p ∈ acc, p.1.1 ∉ fs.map Fn.name) :
    let M : Module := { fns := fs, externs := externsOfSigs extSigs, exits := exits }
    let Γnext : Env := Env.sccStep M (Env.semScc M Γcur) Γcur
    M.namesNodup ∧
    (∀ g ∈ M.fns, ∀ xs m Q X, Γnext g.name g.as g.rs xs m Q X → Func.wp Γnext g.body xs m Q X) ∧
    (∀ p ∈ acc, T.FnSpec h p.1.1 (legalEnv lt (Env.ofModule M Γnext) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    := by
  let M : Module := { fns := fs, externs := externsOfSigs extSigs, exits := exits }
  let Γnext : Env := Env.sccStep M (Env.semScc M Γcur) Γcur
  have hMnd : M.namesNodup := by
    rw [Module.namesNodup, Module.names,
      show M.externs.map Extern.name = extSigs.map Prod.fst by
        simp [M, externsOfSigs, List.map_map, Function.comp_def]]
    exact List.nodup_append.mpr ⟨hnd_fns, hnd_ext, hdisj_fns_ext⟩
  refine ⟨hMnd, ?_, ?_⟩
  · intro g hg xs m Q X hΓ; rcases hΓ with ⟨_, hg_sem⟩ | ⟨hex_mem, _⟩
    · rcases Env.lfp_post (sccOp_mono M Γcur) g.name g.as g.rs xs m Q X hg_sem with
        ⟨_, fn, hfn, hnm, _, _, hwp⟩
      obtain rfl := fn_eq_of_mem_fns hnd_fns hfn hg hnm; exact hwp
    · exact absurd hex_mem (fn_name_not_mem_externs_mod hMnd hg)
  · intro p hp; refine Target.FnSpec.of_spec T (hacc p hp) fun _ _ _ _ hleg => ?_
    rcases hleg with ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hsig, hΓ⟩
    have hnot_fnsig : (p.1.1, as₀, bs₀) ∉ M.fns.map Fn.sig := fun hm => by
      obtain ⟨fn, hfn, heq⟩ := List.mem_map.mp hm
      exact hdisj_c_ext p hp ((congrArg Prod.fst heq) ▸ List.mem_map_of_mem hfn)
    rcases List.mem_append.mp hsig with hm_fn | hm_ex
    · exact absurd hm_fn hnot_fnsig
    · rw [externsOfSigs_map_sig] at hm_ex
      rcases hΓ with ⟨_, _⟩ | ⟨_, hΓcur⟩
      · exact absurd ‹_› hnot_fnsig
      · exact ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hm_ex, hΓcur⟩

private theorem acyc_module_step_finish {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {fs : List Fn} {extSigs : List SigEntry} {exits : List Sym} {nX : Nat} {Γcur : Env}
    {boundFn : Sym → Nat} (hnd_fns : (fs.map Fn.name).Nodup)
    (hsound : ∀ g ∈ fs, ∃ g' ∈ fs, g.name = g'.name ∧ T.Defined h g.name ∧
      T.FnSpec h g.name
        (legalEnv lt (Env.ofModule { fns := fs, externs := externsOfSigs extSigs, exits := exits }
          (Env.sccStep { fns := fs, externs := externsOfSigs extSigs, exits := exits }
            (Env.semScc { fns := fs, externs := externsOfSigs extSigs, exits := exits } Γcur) Γcur))
          g.name (lt.legalSig g'.as) (lt.legalSig g'.rs)) (boundFn g.name) nX) :
    ∀ g ∈ fs, T.Defined h g.name ∧ T.FnSpec h g.name
      (legalEnv lt (Env.onlyFn g
        (Env.sccStep { fns := fs, externs := externsOfSigs extSigs, exits := exits }
          (Env.semScc { fns := fs, externs := externsOfSigs extSigs, exits := exits } Γcur) Γcur))
        g.name (lt.legalSig g.as) (lt.legalSig g.rs)) (boundFn g.name) nX := by
  intro g hg
  obtain ⟨g', hg', hnm, hdef, hspec⟩ := hsound g hg
  obtain rfl := fn_eq_of_mem_fns hnd_fns hg hg' hnm
  refine ⟨hdef, Target.FnSpec.of_spec T hspec fun _ _ _ _ ⟨_, _, has₀, hbs₀, _, _, _,
      hxs₀, hQ₀, hX₀, _, ha, hb, hΓn⟩ => ?_⟩
  subst ha; subst hb
  exact ⟨g.as, g.rs, has₀, hbs₀, _, _, _, hxs₀, hQ₀, hX₀,
    List.mem_append_left _ (List.mem_map_of_mem hg), hΓn⟩

private theorem budget_module_step_finish {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {bfs : List BudgetFn} {extSigs : List SigEntry} {exits : List Sym} {nX maxB : Nat}
    {expB : List (Sym × Nat)} {Γcur : Env}
    (hcalls_c : LinkRec.checkCyclic
      { fns := bfs.map BudgetFn.toFn, externs := externsOfSigs extSigs, exits := exits } = true)
    (hres : ∀ sb, sb + T.frame.raBytes ≤ 2 ^ 64 → ∀ bfn ∈ bfs,
      T.Defined h bfn.toFn.name ∧ T.FnSpec h bfn.toFn.name
        (legalEnv lt (Env.onlyFn bfn.toFn
          (BudgetEnv.semScc { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
            Γcur sb))
          bfn.toFn.name (lt.legalSig bfn.toFn.as) (lt.legalSig bfn.toFn.rs)) sb nX)
    (hra_le : ∀ nm, budgetBound expB maxB nm + T.frame.raBytes ≤ 2 ^ 64) :
    ∀ g ∈ bfs.map BudgetFn.toFn, T.Defined h g.name ∧ T.FnSpec h g.name
      (legalEnv lt (Env.onlyFn g
        (BudgetEnv.sccStep { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
          (fun f as bs xs m Q X =>
            BudgetEnv.semScc { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
              Γcur (budgetBound expB maxB f) f as bs xs m Q X) Γcur))
        g.name (lt.legalSig g.as) (lt.legalSig g.rs)) (budgetBound expB maxB g.name) nX := by
  have hMnd := Module.namesNodup_of_checkNamesNodup ((Bool.and_eq_true _ _).mp hcalls_c).1
  intro g hg; obtain ⟨bg, hbg, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hdef, hspec⟩ := hres (budgetBound expB maxB bg.toFn.name) (hra_le bg.toFn.name) bg hbg
  refine ⟨hdef, Target.FnSpec.of_spec T hspec fun _ _ _ _ ⟨_, _, has₀, hbs₀, _, _, _,
      hxs₀, hQ₀, hX₀, _, ha, hb, hstep⟩ => ?_⟩
  subst ha; subst hb
  rcases hstep with ⟨_, hsem⟩ | ⟨hmemE, _⟩
  · exact ⟨bg.toFn.as, bg.toFn.rs, has₀, hbs₀, _, _, _, hxs₀, hQ₀, hX₀, rfl, rfl, rfl, hsem⟩
  · exact absurd hmemE (fn_name_not_mem_externs_mod hMnd (List.mem_map_of_mem hbg))

/-! ## 4. Mixed Acyclic + Cyclic Budget-SCC `Chunk` Linking -/

inductive Chunk (T : Target) (lt : LegalTarget) (exits : List Sym) (nX : Nat) : Type 1 where
  | acyc (c : CompiledChunk T lt exits nX) : Chunk T lt exits nX
  | recBudgetSCC (extCallees : List (SigEntry × Nat)) (bfs : List BudgetFn)
      (hints : List T.toIsa.Hints) (maxBound : Nat) (exportBounds : List (Sym × Nat))
      (compiled : CompiledBudgetRec T lt extCallees exits nX bfs hints maxBound exportBounds) :
      Chunk T lt exits nX

namespace Chunk

variable {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}

@[expose] def ofBudgetRecSubchunks (L : TargetLayout T) (hcl : Rega.LabelClean T.toIsa)
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} (maxBound : Nat)
    (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunk T lt recSigs extCallees exits nX))
    (h : checkRecBudgetSubchunks L maxBound exportBounds scs = true) : Chunk T lt exits nX :=
  .recBudgetSCC extCallees (recBudgetSubchunksBfs scs) (recBudgetSubchunksHints scs)
    maxBound exportBounds (linkBudgetRecSubchunks L hcl maxBound exportBounds scs h)

@[expose] def fns (c : Chunk T lt exits nX) : List Fn :=
  Chunk.casesOn c (·.fs) (fun _ bfs _ _ _ _ => bfs.map BudgetFn.toFn)
@[expose] def hints (c : Chunk T lt exits nX) : List T.toIsa.Hints :=
  Chunk.casesOn c (·.hints) (fun _ _ h _ _ _ => h)
@[expose] def code (c : Chunk T lt exits nX) : List T.Directive :=
  Chunk.casesOn c (·.compiled.code) (fun _ _ _ _ _ m => m.code)
@[expose] def maxBound (c : Chunk T lt exits nX) : Nat :=
  Chunk.casesOn c (·.maxBound) (fun _ _ _ mb _ _ => mb)
@[expose] def extCallees (c : Chunk T lt exits nX) : List (SigEntry × Nat) :=
  Chunk.casesOn c (·.extCallees) (fun ext _ _ _ _ _ => ext)
@[expose] def sigBounds (c : Chunk T lt exits nX) : List (SigEntry × Nat) :=
  Chunk.casesOn c (·.compiled.sigBounds) (fun _ _ _ _ _ m => m.sigBounds)
@[expose] def bound (c : Chunk T lt exits nX) (nm : Sym) : Nat :=
  Chunk.casesOn c (fun m => m.compiled.bound nm) (fun _ _ _ _ _ m => m.bound nm)

end Chunk

@[expose] def sccChunksFns {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (Chunk T lt exits nX) → List Fn
  | [] => [] | c :: cs => c.fns ++ sccChunksFns cs
@[expose] def sccChunksHints {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (Chunk T lt exits nX) → List T.toIsa.Hints
  | [] => [] | c :: cs => c.hints ++ sccChunksHints cs
@[expose] def sccChunksCode {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (Chunk T lt exits nX) → List T.Directive
  | [] => [] | c :: cs => c.code ++ sccChunksCode cs
@[expose] def sccChunksMaxBound {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (Chunk T lt exits nX) → Nat
  | [] => 0 | c :: cs => Nat.max c.maxBound (sccChunksMaxBound cs)

@[expose] def checkSccChunksExt {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc : List (SigEntry × Nat)) : List (Chunk T lt exits nX) → Bool
  | [] => true
  | c :: cs => checkExtCompat acc c.extCallees && checkSccChunksExt (c.sigBounds.reverse ++ acc) cs

@[expose] def checkLinkSccList {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (Chunk T lt exits nX)) : Bool :=
  let fnNames := (sccChunksFns chunks).map Fn.name
  checkSccChunksExt ext₀ chunks && !(ext₀.any (fun p => fnNames.any (fun nm => nm == p.1.1))) &&
  checkHostNamesOk L exits fnNames (sccChunksCode chunks)

@[expose] def Chunk.callsOk {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) (c : Chunk T lt exits nX) : Bool :=
  Chunk.casesOn c
    (fun m => Module.checkAcyclic { fns := m.fs, externs := externsOfSigs extSigs, exits := exits })
    (fun _ bfs _ _ _ _ =>
      LinkRec.checkCyclic
        { fns := bfs.map BudgetFn.toFn, externs := externsOfSigs extSigs, exits := exits })

@[expose] def checkChunksCalls {T : Target} {lt : LegalTarget} {nX : Nat} (exits : List Sym) :
    List SigEntry → List (Chunk T lt exits nX) → Bool
  | _, [] => true
  | extSigs, c :: rest =>
      c.callsOk extSigs && checkChunksCalls exits (c.fns.map Fn.sig ++ extSigs) rest

@[expose] def sccBound {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (Chunk T lt exits nX) → Sym → Nat
  | [], _ => 0
  | c :: cs, nm => if (c.fns.map Fn.name).contains nm then c.bound nm else sccBound cs nm

@[expose] def Chunk.sem {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) : Chunk T lt exits nX → Env → Env
  | .acyc c, Γprev =>
      let M : Module := { fns := c.fs, externs := externsOfSigs extSigs, exits := exits }
      Env.sccStep M (Env.semScc M Γprev) Γprev
  | .recBudgetSCC _ bfs _ maxB exportBounds _, Γprev =>
      let BM : BudgetModule := { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
      BudgetEnv.sccStep BM (fun f as bs xs m Q X =>
        BudgetEnv.semScc BM Γprev (budgetBound exportBounds maxB f) f as bs xs m Q X) Γprev

@[expose] def semChunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (extSigs : List SigEntry) (Γ₀ : Env) : List (Chunk T lt exits nX) → Env
  | [] => Γ₀ | c :: cs => semChunks (c.fns.map Fn.sig ++ extSigs) (c.sem extSigs Γ₀) cs

theorem Chunk.sem_intro_ext {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (c : Chunk T lt exits nX) {extSigs : List SigEntry} {Γ₀ : Env}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hmem : (f, as, bs) ∈ extSigs) (hΓ : Γ₀ f as bs xs m Q X) :
    c.sem extSigs Γ₀ f as bs xs m Q X := by
  cases c <;>
    simp [Chunk.sem, Env.sccStep, BudgetEnv.sccStep, BudgetModule.extSigs, externsOfSigs_map_sig]
  all_goals exact Or.inr ⟨hmem, hΓ⟩

theorem Chunk.sem_elim {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (c : Chunk T lt exits nX) {extSigs : List SigEntry} {Γ₀ : Env}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : c.sem extSigs Γ₀ f as bs xs m Q X) :
    (f, as, bs) ∈ c.fns.map Fn.sig ∨ ((f, as, bs) ∈ extSigs ∧ Γ₀ f as bs xs m Q X) := by
  cases c with
  | acyc _ =>
      dsimp only [Chunk.sem, Env.sccStep] at h; rw [externsOfSigs_map_sig] at h
      exact h.imp And.left id
  | recBudgetSCC _ _ _ _ _ _ =>
      dsimp only [Chunk.sem, BudgetEnv.sccStep, BudgetModule.fnSigs, BudgetModule.extSigs] at h
      rw [externsOfSigs_map_sig] at h
      exact h.imp (fun ⟨h1, _⟩ => by dsimp only [Chunk.fns]; rwa [List.map_map]) id

theorem Chunk.mem_sigBounds {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (c : Chunk T lt exits nX) {p : SigEntry × Nat} (hp : p ∈ c.sigBounds) :
    ∃ g ∈ c.fns, p = ((g.name, lt.legalSig g.as, lt.legalSig g.rs), c.bound g.name) := by
  cases c <;> simp only [Chunk.sigBounds, Compiled.sigBounds,
    CompiledBudgetRec.sigBounds, sigBoundsBudgetRecOf, List.mem_map] at hp
  · obtain ⟨g, hg, rfl⟩ := hp; exact ⟨g, hg, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := hp; exact ⟨b.toFn, List.mem_map_of_mem hb, rfl⟩

@[expose, reducible] def chunkOps {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    SccChunkOps T lt exits nX (Chunk T lt exits nX) where
  fns := Chunk.fns; code := Chunk.code; maxBound := Chunk.maxBound
  extCallees := Chunk.extCallees; sigBounds := Chunk.sigBounds; bound := Chunk.bound
  callsOk := Chunk.callsOk; sem := Chunk.sem; allFns := sccChunksFns; allCode := sccChunksCode
  allMaxBound := sccChunksMaxBound; checkExt := checkSccChunksExt
  checkCalls := checkChunksCalls exits; listBound := sccBound; listSem := semChunks
  bound_le c nm := by cases c with
    | acyc m => exact m.compiled.bound_le_max nm
    | recBudgetSCC _ _ _ _ _ m => exact m.bound_le_max nm
  mem_sigBounds := Chunk.mem_sigBounds
  sem_intro_ext := Chunk.sem_intro_ext
  sem_elim := Chunk.sem_elim

theorem Chunk.sem_iff_of_not_mem {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (c : Chunk T lt exits nX) {extSigs : List SigEntry} {Γ₀ : Env}
    {f : Sym} {as bs : List Ty} (hnot : f ∉ c.fns.map Fn.name) (hmem : (f, as, bs) ∈ extSigs)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    c.sem extSigs Γ₀ f as bs xs m Q X ↔ Γ₀ f as bs xs m Q X :=
  chunkOps.sem_iff_of_not_mem c hnot hmem xs m Q X

theorem sccChunksFns_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (cs₁ cs₂ : List (Chunk T lt exits nX)) :
    sccChunksFns (cs₁ ++ cs₂) = sccChunksFns cs₁ ++ sccChunksFns cs₂ :=
  chunkOps.allFns_append cs₁ cs₂

theorem sccChunksCode_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (cs₁ cs₂ : List (Chunk T lt exits nX)) :
    sccChunksCode (cs₁ ++ cs₂) = sccChunksCode cs₁ ++ sccChunksCode cs₂ :=
  chunkOps.allCode_append cs₁ cs₂

theorem sccChunksMaxBound_nil {T : Target} {lt : LegalTarget} {exits : List Sym} {nX B : Nat} :
    sccChunksMaxBound ([] : List (Chunk T lt exits nX)) ≤ B := Nat.zero_le B

theorem sccChunksMaxBound_cons {T : Target} {lt : LegalTarget} {exits : List Sym} {nX B : Nat}
    {c : Chunk T lt exits nX} {cs : List (Chunk T lt exits nX)}
    (hc : c.maxBound ≤ B) (hcs : sccChunksMaxBound cs ≤ B) :
    sccChunksMaxBound (c :: cs) ≤ B := Nat.max_le.mpr ⟨hc, hcs⟩

theorem sccChunksMaxBound_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (cs₁ cs₂ : List (Chunk T lt exits nX)) :
    sccChunksMaxBound (cs₁ ++ cs₂) = Nat.max (sccChunksMaxBound cs₁) (sccChunksMaxBound cs₂) :=
  chunkOps.maxBound_append cs₁ cs₂

theorem checkLinkSccList_parts {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    {chunks : List (Chunk T lt exits nX)}
    (h : checkLinkSccList L ext₀ chunks = true) :
    checkSccChunksExt ext₀ chunks = true ∧
      (∀ p ∈ ext₀, p.1.1 ∉ (sccChunksFns chunks).map Fn.name) ∧
      ((sccChunksFns chunks).map Fn.name).all fnNameOk = true ∧ exits.all fnNameOk = true ∧
      ((sccChunksFns chunks).map Fn.name ++ exits).Nodup ∧
      L.progSmall (sccChunksCode chunks ++ exits.map T.frame.label) = true := by
  dsimp only [checkLinkSccList, checkHostNamesOk] at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, ext_disj_of_not_any h.1.2, h.2.1.1.1, h.2.1.1.2, stringsNodup_nodup h.2.1.2, h.2.2⟩

@[expose] def sccHost {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (Chunk T lt exits nX))
    (h : checkLinkSccList L ext₀ chunks = true) : T.mach.Host :=
  L.layoutOf (sccChunksCode chunks ++ exits.map T.frame.label) (checkLinkSccList_parts h).2.2.2.2.2
theorem sccProg_host {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (Chunk T lt exits nX)) (h : checkLinkSccList L ext₀ chunks = true) :
    T.mach.prog (sccHost L ext₀ chunks h) = sccChunksCode chunks ++ exits.map T.frame.label :=
  L.prog_layoutOf _ _
theorem sccCode_infix_host {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (Chunk T lt exits nX)) (h : checkLinkSccList L ext₀ chunks = true) :
    (sccChunksCode chunks).IsInfixAt (T.mach.prog (sccHost L ext₀ chunks h)) 0 := by
  rw [sccProg_host]; exact ⟨exits.map T.frame.label, rfl⟩
theorem sccDefined_exit_host {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (Chunk T lt exits nX)) (h : checkLinkSccList L ext₀ chunks = true)
    {g : Sym} (hg : g ∈ exits) : T.Defined (sccHost L ext₀ chunks h) g :=
  defined_exit_of_prog_eq (sccProg_host L ext₀ chunks h) hg

private theorem sccChunks_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (chunks : List (Chunk T lt exits nX))
    (hnd : ((sccChunksFns chunks).map Fn.name).Nodup)
    (hok : (sccChunksFns chunks).all (fun f => fnNameOk f.name) = true) :
    (∀ (i : Nat) (l : Sym), (sccChunksCode chunks)[i]? = some (T.frame.label l) →
      ∃ f ∈ sccChunksFns chunks, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
    (∀ (i j : Nat) (l : Sym), (sccChunksCode chunks)[i]? = some (T.frame.label l) →
      (sccChunksCode chunks)[j]? = some (T.frame.label l) → i = j) :=
  chunkOps.code_labels hcl (fun c hnd1 hok1 => by
    cases c with
    | acyc cc => exact compileWith_code_labels hcl lt cc.compiled.compile_eq hnd1 hok1
    | recBudgetSCC _ _ _ _ _ cbr => exact compile_code_labels hcl lt cbr.compile_eq hnd1 hok1)
    chunks hnd hok

theorem sccLabelsUnique {T : Target} (L : TargetLayout T) (hcl : Rega.LabelClean T.toIsa)
    {lt : LegalTarget} {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (Chunk T lt exits nX)) (h : checkLinkSccList L ext₀ chunks = true) :
    T.LabelsUnique (sccHost L ext₀ chunks h) := by
  have hp := checkLinkSccList_parts h
  have hnd_s := List.nodup_append.mp hp.2.2.2.2.1
  have hok_fns : (sccChunksFns chunks).all (fun f => fnNameOk f.name) = true := by
    simpa [List.all_map, Function.comp_def] using hp.2.2.1
  obtain ⟨hmem, huniq⟩ := sccChunks_code_labels hcl chunks hnd_s.1 hok_fns
  have hok_all : ((sccChunksFns chunks).map Fn.name ++ exits).all fnNameOk = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.2.2.1, hp.2.2.2.1⟩
  intro i j l hi hj; rw [sccProg_host] at hi hj
  exact append_exits_labelsUnique hcl hmem huniq hp.2.2.2.2.1 hok_all i j l hi hj

theorem sccBound_le_max {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (chunks : List (Chunk T lt exits nX)) (nm : Sym) :
    sccBound chunks nm ≤ sccChunksMaxBound chunks := chunkOps.listBound_le_max chunks nm

theorem sccBound_eq_chunk {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (chunks : List (Chunk T lt exits nX)) (hnd : ((sccChunksFns chunks).map Fn.name).Nodup) :
    ∀ c ∈ chunks, ∀ {nm : Sym}, nm ∈ c.fns.map Fn.name → sccBound chunks nm = c.bound nm :=
  chunkOps.listBound_eq_chunk chunks hnd

theorem semChunks_agree_earlier {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (cs : List (Chunk T lt exits nX)) (extSigs : List SigEntry) (Γ₀ : Env) {f : Fn} :
    f.name ∉ (sccChunksFns cs).map Fn.name → f.sig ∈ extSigs →
    ∀ xs m Q X, semChunks extSigs Γ₀ cs f.name f.as f.rs xs m Q X ↔
      Γ₀ f.name f.as f.rs xs m Q X :=
  chunkOps.sem_agree_earlier cs extSigs Γ₀

private theorem chunk_step_wp {T : Target} [PostPairOk T] {lt : LegalTarget}
    {exits : List Sym} {nX : Nat}
    (h : T.mach.Host) (c : Chunk T lt exits nX) (k₀ : Nat) (acc : List (SigEntry × Nat))
    (extSigs : List SigEntry) (Γcur : Env) (hinf_c : c.code.IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h)
    (hcompat : ∀ g bg, lookupBound c.extCallees g = some bg → lookupBound acc g = some bg)
    (hcalls_c : c.callsOk extSigs = true) (hnd_fns : (c.fns.map Fn.name).Nodup)
    (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_fns_ext : ∀ a ∈ c.fns.map Fn.name, ∀ b ∈ extSigs.map Prod.fst, a ≠ b)
    (hwf : ∀ g ∈ c.fns, g.Wf) (hsupp : ∀ g ∈ c.fns, (g.earlyOpt).body.supportsSource lt = true)
    (hacc : ∀ p ∈ acc,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γcur extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hacc_uniq : ∀ p ∈ acc, ∀ q ∈ acc, p.1.1 = q.1.1 → p.2 = q.2)
    (hdisj_c_ext : ∀ p ∈ acc, p.1.1 ∉ c.fns.map Fn.name)
    (hexits : ∀ g ∈ exits, T.Defined h g) :
    ∀ g ∈ c.fns, T.Defined h g.name ∧ T.FnSpec h g.name
      (legalEnv lt (Env.onlyFn g (c.sem extSigs Γcur)) g.name (lt.legalSig g.as) (lt.legalSig g.rs))
      (c.bound g.name) nX := by
  cases c with
  | acyc cc =>
      obtain ⟨_, hwp_step, hext_M⟩ :=
        acyc_module_step_setup hnd_fns hnd_ext hdisj_fns_ext hacc hdisj_c_ext
      have hsound := compile_sound T h lt
        { fns := cc.fs, externs := externsOfSigs extSigs, exits := exits } _ acc exits nX cc.hints
        cc.compiled.code cc.compiled.bounds k₀
        (compileModule_mono_lookupBound hcompat cc.compiled.compileModule_eq)
        hinf_c hu hcalls_c hwf hsupp hwp_step hext_M ⟨hacc_uniq, hdisj_c_ext⟩ hexits
      exact acyc_module_step_finish hnd_fns fun g hg =>
        hsound (g.name, cc.compiled.bound g.name) (cc.compiled.bound_mem (List.mem_map_of_mem hg))
  | recBudgetSCC ext bfs hints maxB expB cbr =>
      have hdisj_b : ∀ p ∈ acc, p.1.1 ∉ bfs.map (fun b => b.toFn.name) := fun p hp hm =>
        hdisj_c_ext p hp (by dsimp only [Chunk.fns]; rwa [List.map_map])
      let M_acc : CompiledBudgetRec T lt acc exits nX bfs hints maxB expB :=
        { cbr with compileModuleBudgetRec_eq :=
            compileModuleBudgetRec_mono_lookupBound hcompat hdisj_b cbr.compileModuleBudgetRec_eq }
      have hext_M : ∀ p ∈ acc, T.FnSpec h p.1.1
          (legalEnv lt (Env.restrict Γcur ((externsOfSigs extSigs).map Extern.sig))
            p.1.1 p.1.2.1 p.1.2.2) p.2 nX :=
        fun p hp => by rw [externsOfSigs_map_sig]; exact hacc p hp
      exact budget_module_step_finish hcalls_c
        (link_scc_budget_lfp M_acc { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
          rfl h Γcur k₀ hinf_c hu hcalls_c
          (fun b hb => hwf b.toFn (List.mem_map_of_mem hb))
          (fun b hb => hsupp b.toFn (List.mem_map_of_mem hb)) hext_M hacc_uniq hexits)
        cbr.bound_ra_le

theorem linkChunks_fnSpec {T : Target} [PostPairOk T] {lt : LegalTarget}
    {exits : List Sym} {nX : Nat}
    (h : T.mach.Host) (ext₀ : List (SigEntry × Nat)) (extSigs : List SigEntry) (Γ₀ : Env)
    (chunks : List (Chunk T lt exits nX)) (k₀ : Nat)
    (hc : (sccChunksCode chunks).IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hchkExt : checkSccChunksExt ext₀ chunks = true)
    (hcalls : checkChunksCalls exits extSigs chunks = true)
    (hnd : ((sccChunksFns chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup)
    (hwf : ∀ f ∈ sccChunksFns chunks, f.Wf)
    (hsupp : ∀ f ∈ sccChunksFns chunks, (f.earlyOpt).body.supportsSource lt = true)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext₀, p.1.1 ∉ (sccChunksFns chunks).map Fn.name)
    (hexits : ∀ g ∈ exits, T.Defined h g) :
    ∀ c ∈ chunks, ∀ f ∈ c.fns, T.Defined h f.name ∧ T.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (semChunks extSigs Γ₀ chunks)) f.name
        (lt.legalSig f.as) (lt.legalSig f.rs)) (c.bound f.name) nX :=
  chunkOps.link_fnSpec h (fun f => (f.earlyOpt).body.supportsSource lt = true)
    (fun c k acc es Γ hinf hcp hcl hnf hne hdf hw hs ha huq hdc =>
      chunk_step_wp h c k acc es Γ hinf hu hcp hcl hnf hne hdf hw hs ha huq hdc hexits)
    ext₀ extSigs Γ₀ chunks k₀ hc hchkExt hcalls hnd hwf hsupp hext hext_uniq hext_disj

theorem linkChunks_fnSpec_linked {T : Target} [PostPairOk T] (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (extSigs : List SigEntry) (Γ₀ : Env)
    (chunks : List (Chunk T lt exits nX)) (hchk : checkLinkSccList L ext₀ chunks = true)
    (hcalls : checkChunksCalls exits extSigs chunks = true)
    (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_ext : ∀ nm ∈ (sccChunksFns chunks).map Fn.name, nm ∉ extSigs.map Prod.fst)
    (hwf : ∀ f ∈ sccChunksFns chunks, f.Wf)
    (hsupp : ∀ f ∈ sccChunksFns chunks, (f.earlyOpt).body.supportsSource lt = true)
    (hext : ∀ p ∈ ext₀, T.FnSpec (sccHost L ext₀ chunks hchk) p.1.1
      (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) :
    ∀ c ∈ chunks, ∀ f ∈ c.fns,
      T.Defined (sccHost L ext₀ chunks hchk) f.name ∧
      T.FnSpec (sccHost L ext₀ chunks hchk) f.name
        (legalEnv lt (Env.onlyFn f (semChunks extSigs Γ₀ chunks)) f.name
          (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBound chunks f.name) nX := by
  have hp := checkLinkSccList_parts hchk
  have hnd_fns := (List.nodup_append.mp hp.2.2.2.2.1).1
  have hnd : ((sccChunksFns chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup :=
    List.nodup_append.mpr ⟨hnd_fns, hnd_ext, fun a ha b hb he => hdisj_ext a ha (he ▸ hb)⟩
  intro c hc f hf
  have hres := linkChunks_fnSpec (sccHost L ext₀ chunks hchk) ext₀ extSigs Γ₀ chunks 0
    (sccCode_infix_host L ext₀ chunks hchk) (sccLabelsUnique L hcl ext₀ chunks hchk)
    hp.1 hcalls hnd hwf hsupp hext hext_uniq hp.2.1
    (fun _ hg => sccDefined_exit_host L ext₀ chunks hchk hg) c hc f hf
  rw [sccBound_eq_chunk chunks hnd_fns c hc (List.mem_map_of_mem hf)]; exact hres

theorem linkChunks_fnSpec_host {T : Target} [PostPairOk T] (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (chunks : List (Chunk T lt exits nX)) (hchk : checkLinkSccList L [] chunks = true)
    (hcalls : checkChunksCalls exits [] chunks = true) (hwf : ∀ f ∈ sccChunksFns chunks, f.Wf)
    (hsupp : ∀ f ∈ sccChunksFns chunks, (f.earlyOpt).body.supportsSource lt = true) :
    ∀ c ∈ chunks, ∀ f ∈ c.fns,
      T.Defined (sccHost L [] chunks hchk) f.name ∧
      T.FnSpec (sccHost L [] chunks hchk) f.name
        (legalEnv lt (Env.onlyFn f (semChunks [] (fun _ _ _ _ _ _ _ => False) chunks))
          f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBound chunks f.name) nX :=
  linkChunks_fnSpec_linked L hcl [] [] (fun _ _ _ _ _ _ _ => False) chunks hchk hcalls
    List.nodup_nil (fun _ _ hm => nomatch hm) hwf hsupp
    (fun _ h => nomatch h) (fun _ h => nomatch h)

/-! ## 5. Table-Aware (`*Tables`) Budget-SCC & Mixed `ChunkTables` Linking (`IC-4a`) -/

@[expose] def budgetTablesStep (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (tables : List CallTable) (bfn : BudgetFn) (h : I.Hints) :
    Except String (List I.Directive) :=
  let f := bfn.toFn; let mf := f.midTables lt; let ftbls := mf.tables
  if checkTablesIn ftbls tables then
    match Rega.lowerFn I h mf.ext mf ftbls,
          checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h mf.ext
            ftbls bfn with
    | .ok c, true => .ok (I.postPair c)
    | .error e, _ => .error s!"{f.name}: {e}"
    | _, false => .error s!"{f.name}: frame/callee budget exceeded or unknown callee/exit"
  else .error s!"{f.name}: undeclared call table"

@[expose] def compileModuleBudgetRecTablesAux (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (tables : List CallTable) :
    List BudgetFn → List I.Hints → Except String (List I.Directive) :=
  compileStepLoop (budgetTablesStep I lt raBytes recSigs extCallees exits nX tables)
    "compileModuleBudgetRecTables: fn/hints length mismatch"

@[expose] def compileModuleBudgetRecTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (tables : List CallTable) (bfs : List BudgetFn) (hints : List I.Hints)
    (exportBounds : List (Sym × Nat) := []) : Except String (List I.Directive) :=
  let recSigs := bfs.map fun b => (b.toFn.name, lt.legalSig b.toFn.as, lt.legalSig b.toFn.rs)
  if extCallees.any (fun p => bfs.any (fun b => b.toFn.name == p.1.1)) then
    .error "compileModuleBudgetRecTables: external callee collides with module function"
  else if !(Nat.ble maxBound (2 ^ 64) && Nat.ble (maxBound + raBytes) (2 ^ 64) &&
      exportBounds.all (fun p => Nat.ble p.2 maxBound)) then
    .error s!"compileModuleBudgetRecTables: stack bound overflow (maxBound={maxBound})"
  else
    match compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables
        bfs hints with
    | .ok fnCode => .ok (fnCode ++ emitTables I tables)
    | .error e => .error e

theorem compileModuleBudgetRecTablesAux_mono {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {exits : List Sym} {nX : Nat} {t₁ t₂ : List CallTable}
    {ext₁ ext₂ : List (SigEntry × Nat)} (htsub : ∀ t ∈ t₁, t ∈ t₂)
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecTablesAux I lt raBytes recSigs ext₁ exits nX t₁ bfs hints =
      .ok code) :
    compileModuleBudgetRecTablesAux I lt raBytes recSigs ext₂ exits nX t₂ bfs hints = .ok code :=
  compileStepLoop_mono (fun bfn hint _ hst => by
    dsimp only [budgetTablesStep] at hst ⊢
    split at hst
    · rename_i ht; simp only [checkTablesIn_mono htsub ht, ↓reduceIte]
      split at hst
      · rename_i c hl hc
        simp only [hl, checkAndBoundBudgetRecExtTables_mono_lookupBound hmono hc, hst]
      · cases hst
      · cases hst
    · cases hst) h

theorem compileModuleBudgetRecTablesAux_append {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
    {nX : Nat} {tables : List CallTable}
    {bfs₁ bfs₂ : List BudgetFn} {hints₁ hints₂ : List I.Hints} {c₁ c₂ : List I.Directive}
    (h₁ : compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables bfs₁
      hints₁ = .ok c₁)
    (h₂ : compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables bfs₂
      hints₂ = .ok c₂) :
    compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables
      (bfs₁ ++ bfs₂) (hints₁ ++ hints₂) = .ok (c₁ ++ c₂) :=
  compileStepLoop_append h₁ h₂

theorem compileTables_of_compileModuleBudgetRecTablesAux {I : Isa} {lt : LegalTarget}
    {raBytes : Nat} {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables bfs hints =
      .ok code) :
    compileTables I lt (bfs.map BudgetFn.toFn) hints = .ok code :=
  compileStepLoop_compileList BudgetFn.toFn (compileFnTables I lt) (fun bfn hint _ hst => by
    dsimp only [budgetTablesStep] at hst
    split at hst
    · split at hst
      · rename_i c' hl _; simp only [Except.ok.injEq] at hst; rw [← hst]
        dsimp only [compileFnTables, compileFnWithMidTables]; rw [hl]
      · cases hst
      · cases hst
    · cases hst) h

private theorem compileModuleBudgetRecTablesAux_mem {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
    {nX : Nat} {tables : List CallTable}
    {bfs : List BudgetFn} {hints : List I.Hints} {code : List I.Directive}
    (h : compileModuleBudgetRecTablesAux I lt raBytes recSigs extCallees exits nX tables bfs hints =
      .ok code) :
    ∀ bfn ∈ bfs, ∃ hint c k_f,
      checkTablesIn (bfn.toFn.midTables lt).tables tables = true ∧
      Rega.lowerFn I hint (bfn.toFn.midTables lt).ext (bfn.toFn.midTables lt)
        (bfn.toFn.midTables lt).tables = .ok c ∧
      (I.postPair c).IsInfixAt code k_f ∧ k_f ≤ code.length ∧
      checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX hint
        (bfn.toFn.midTables lt).ext (bfn.toFn.midTables lt).tables bfn = true := by
  intro bfn hbfn
  obtain ⟨hint, c, k_f, hst, hinf, hklen⟩ := compileStepLoop_mem h bfn hbfn
  dsimp only [budgetTablesStep] at hst
  split at hst
  · rename_i ht
    split at hst
    · rename_i c0 hl hc; simp only [Except.ok.injEq] at hst; subst hst
      exact ⟨hint, c0, k_f, ht, hl, hinf, hklen, hc⟩
    · cases hst
    · cases hst
  · cases hst

structure BudgetRecChunkTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) (bfs : List BudgetFn)
    (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (exportBounds : List (Sym × Nat) := []) where
  code : List T.Directive
  compileAux_eq :
    compileModuleBudgetRecTablesAux T.toIsa lt T.frame.raBytes (budgetRecSigsOf lt bfs)
      extCallees exits nX tables bfs hints = .ok code
  disj_ext : ∀ p ∈ extCallees, p.1.1 ∉ bfs.map (fun b => b.toFn.name)
  maxBound_le : maxBound ≤ 2 ^ 64
  total_ra_le : maxBound + T.frame.raBytes ≤ 2 ^ 64
  exportBounds_le : exportBounds.all (fun p => Nat.ble p.2 maxBound) = true

namespace BudgetRecChunkTables

variable {T : Target} {lt : LegalTarget} {tables : List CallTable}
  {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {bfs : List BudgetFn}
  {hints : List T.toIsa.Hints} {maxBound : Nat} {exportBounds : List (Sym × Nat)}

@[expose] def bound
    (_M : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints maxBound exportBounds)
    (nm : Sym) : Nat := budgetBound exportBounds maxBound nm

@[expose] def sigBounds
    (_M : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints maxBound exportBounds) :
    List (SigEntry × Nat) := sigBoundsBudgetRecOf lt bfs exportBounds maxBound

theorem bound_le_max
    (M : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints maxBound exportBounds)
    (nm : Sym) : M.bound nm ≤ maxBound := budgetBound_le_max M.exportBounds_le nm

theorem bound_ra_le
    (M : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints maxBound exportBounds)
    (nm : Sym) : M.bound nm + T.frame.raBytes ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.add_le_add_right (M.bound_le_max nm) _) M.total_ra_le

@[expose] def weakenTables {tables' : List CallTable}
    (M : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints maxBound exportBounds)
    (hsub : ∀ t ∈ tables, t ∈ tables') :
    BudgetRecChunkTables T lt tables' extCallees exits nX bfs hints maxBound exportBounds :=
  ⟨M.code, compileModuleBudgetRecTablesAux_mono hsub (fun _ _ h => h) M.compileAux_eq,
    M.disj_ext, M.maxBound_le, M.total_ra_le, M.exportBounds_le⟩

end BudgetRecChunkTables

structure RecBudgetSubChunkTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) : Type 1 where
  bfs : List BudgetFn
  hints : List T.toIsa.Hints
  code : List T.Directive
  compileAux_eq : compileModuleBudgetRecTablesAux T.toIsa lt T.frame.raBytes recSigs extCallees
    exits nX tables bfs hints = .ok code

section RecBudgetSubchunksTables
variable {T : Target} {lt : LegalTarget} {tables : List CallTable} {recSigs : List SigEntry}
  {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}

@[expose] def recBudgetSubchunksTablesBfs
    (scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX)) :
    List BudgetFn := scs.foldr (fun sc acc => sc.bfs ++ acc) []
@[expose] def recBudgetSubchunksTablesHints
    (scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX)) :
    List T.toIsa.Hints := scs.foldr (fun sc acc => sc.hints ++ acc) []
@[expose] def recBudgetSubchunksTablesCode
    (scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX)) :
    List T.Directive := scs.foldr (fun sc acc => sc.code ++ acc) []

theorem compileModuleBudgetRecTablesAux_subchunks_eq :
    ∀ scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX),
      compileModuleBudgetRecTablesAux T.toIsa lt T.frame.raBytes recSigs extCallees exits nX
        tables (recBudgetSubchunksTablesBfs scs) (recBudgetSubchunksTablesHints scs) =
        .ok (recBudgetSubchunksTablesCode scs)
  | [] => rfl
  | sc :: scs => compileModuleBudgetRecTablesAux_append sc.compileAux_eq
      (compileModuleBudgetRecTablesAux_subchunks_eq scs)

@[expose] def checkRecBudgetSubchunksTables (maxBound : Nat) (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX)) : Bool :=
  let bfs := recBudgetSubchunksTablesBfs scs; let fnNames := bfs.map (fun b => b.toFn.name)
  sigListBeq recSigs (budgetRecSigsOf lt bfs) &&
  !(extCallees.any (fun p => fnNames.any (fun nm => nm == p.1.1))) &&
  Nat.ble maxBound (2 ^ 64) && Nat.ble (maxBound + T.frame.raBytes) (2 ^ 64) &&
  exportBounds.all (fun p => Nat.ble p.2 maxBound)

theorem checkRecBudgetSubchunksTables_parts {maxBound : Nat} {exportBounds : List (Sym × Nat)}
    {scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX)}
    (h : checkRecBudgetSubchunksTables maxBound exportBounds scs = true) :
    recSigs = budgetRecSigsOf lt (recBudgetSubchunksTablesBfs scs) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ (recBudgetSubchunksTablesBfs scs).map (fun b => b.toFn.name)) ∧
      maxBound ≤ 2 ^ 64 ∧ maxBound + T.frame.raBytes ≤ 2 ^ 64 ∧
      exportBounds.all (fun p => Nat.ble p.2 maxBound) = true := by
  dsimp only [checkRecBudgetSubchunksTables] at h; simp only [Bool.and_eq_true] at h
  exact ⟨sigListBeq_eq h.1.1.1.1, ext_disj_of_not_any h.1.1.1.2,
    Nat.le_of_ble_eq_true h.1.1.2, Nat.le_of_ble_eq_true h.1.2, h.2⟩

@[expose] def linkBudgetRecSubchunksTables (maxBound : Nat) (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX))
    (h : checkRecBudgetSubchunksTables maxBound exportBounds scs = true) :
    BudgetRecChunkTables T lt tables extCallees exits nX (recBudgetSubchunksTablesBfs scs)
      (recBudgetSubchunksTablesHints scs) maxBound exportBounds where
  code := recBudgetSubchunksTablesCode scs
  compileAux_eq :=
    (checkRecBudgetSubchunksTables_parts h).1 ▸ compileModuleBudgetRecTablesAux_subchunks_eq scs
  disj_ext := (checkRecBudgetSubchunksTables_parts h).2.1
  maxBound_le := (checkRecBudgetSubchunksTables_parts h).2.2.1
  total_ra_le := (checkRecBudgetSubchunksTables_parts h).2.2.2.1
  exportBounds_le := (checkRecBudgetSubchunksTables_parts h).2.2.2.2

end RecBudgetSubchunksTables

/-- **Single-shot table-aware `BudgetEnv.lfp` SCC linking theorem.** -/
theorem link_scc_budget_tables_lfp {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {tables : List CallTable} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {bfs : List BudgetFn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    {exportBounds : List (Sym × Nat)}
    (M : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints maxBound exportBounds)
    (BM : BudgetModule) (hbfs : BM.fns = bfs) (h : T.mach.Host) (Γext : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcyc : checkCyclic BM.toModule = true) (hwf : ∀ bfn ∈ BM.fns, bfn.toFn.Wf)
    (hsupp : ∀ bfn ∈ BM.fns, (bfn.toFn.earlyOpt).body.supportsSourceTables lt = true)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γext BM.extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) :
    ∀ sb, sb + T.frame.raBytes ≤ 2 ^ 64 → ∀ bfn ∈ BM.fns,
      T.Defined h bfn.toFn.name ∧ T.FnSpec h bfn.toFn.name
        (legalEnv lt (Env.onlyFn bfn.toFn (BudgetEnv.semScc BM Γext sb))
          bfn.toFn.name (lt.legalSig bfn.toFn.as) (lt.legalSig bfn.toFn.rs)) sb nX := by
  have haux : compileModuleBudgetRecTablesAux T.toIsa lt T.frame.raBytes
      (budgetRecSigsOf lt BM.fns) extCallees exits nX tables BM.fns hints = .ok M.code :=
    hbfs ▸ M.compileAux_eq
  refine link_scc_budget_lfp_core BM h Γext hcyc (hbfs ▸ M.disj_ext) hext hext_uniq hexits
    (fun bfn => (bfn.toFn.midTables lt).ext)
    (fun hint bfn =>
      Rega.effFrame T.toIsa hint (bfn.toFn.midTables lt).ext (bfn.toFn.midTables lt).tables)
    fun bfn hbfn => ?_
  obtain ⟨hint, c, k_f, htin, hl, hinf, hklen, hchk⟩ :=
    compileModuleBudgetRecTablesAux_mem haux bfn hbfn
  obtain ⟨hfr_max, hcal_b, hex_b⟩ := checkAndBoundBudgetRecExtTables_spec hchk
  have hinf' := list_isInfixAt_trans hklen hinf hc
  exact ⟨hint, defined_of_lowerFn_tables_postPair (f := bfn.toFn.midTables lt) hl hinf',
    hfr_max, hcal_b, hex_b, fun Γcall sb bound hfr hsb hcal hex =>
      compileFnTables_body_correct T h lt hint (bfn.toFn.midTables lt).ext
        (bfn.toFn.midTables lt).tables bfn.toFn Γcall sb nX bound
        (hwf bfn hbfn) (hsupp bfn hbfn) hl hinf' hu hfr hsb hcal hex
        (htables.mono (checkTablesIn_sub htin))⟩

inductive ChunkTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (exits : List Sym) (nX : Nat) : Type 1 where
  | legacy (c : Chunk T lt exits nX)
      (hsupp : ∀ f ∈ c.fns, (f.earlyOpt).body.supportsSource lt = true) :
      ChunkTables T lt tables exits nX
  | acyc (c : CompiledChunkTables T lt tables exits nX) : ChunkTables T lt tables exits nX
  | recBudgetSCC (extCallees : List (SigEntry × Nat)) (bfs : List BudgetFn)
      (hints : List T.toIsa.Hints) (maxBound : Nat) (exportBounds : List (Sym × Nat))
      (compiled : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints
        maxBound exportBounds) :
      ChunkTables T lt tables exits nX

namespace ChunkTables

variable {T : Target} {lt : LegalTarget} {tables : List CallTable} {exits : List Sym} {nX : Nat}

@[expose] def ofBudgetRecSubchunks {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} (maxBound : Nat) (exportBounds : List (Sym × Nat))
    (scs : List (RecBudgetSubChunkTables T lt tables recSigs extCallees exits nX))
    (h : checkRecBudgetSubchunksTables maxBound exportBounds scs = true) :
    ChunkTables T lt tables exits nX :=
  .recBudgetSCC extCallees (recBudgetSubchunksTablesBfs scs) (recBudgetSubchunksTablesHints scs)
    maxBound exportBounds (linkBudgetRecSubchunksTables maxBound exportBounds scs h)

@[expose] def fns : ChunkTables T lt tables exits nX → List Fn
  | .legacy c _ => c.fns | .acyc m => m.fs | .recBudgetSCC _ bfs _ _ _ _ => bfs.map BudgetFn.toFn
@[expose] def hints : ChunkTables T lt tables exits nX → List T.toIsa.Hints
  | .legacy c _ => c.hints | .acyc m => m.hints | .recBudgetSCC _ _ h _ _ _ => h
@[expose] def code : ChunkTables T lt tables exits nX → List T.Directive
  | .legacy c _ => c.code | .acyc m => m.code | .recBudgetSCC _ _ _ _ _ m => m.code
@[expose] def maxBound : ChunkTables T lt tables exits nX → Nat
  | .legacy c _ => c.maxBound | .acyc m => m.maxBound | .recBudgetSCC _ _ _ mb _ _ => mb
@[expose] def extCallees : ChunkTables T lt tables exits nX → List (SigEntry × Nat)
  | .legacy c _ => c.extCallees | .acyc m => m.extCallees | .recBudgetSCC ext _ _ _ _ _ => ext
@[expose] def sigBounds : ChunkTables T lt tables exits nX → List (SigEntry × Nat)
  | .legacy c _ => c.sigBounds | .acyc m => m.sigBounds | .recBudgetSCC _ _ _ _ _ m => m.sigBounds
@[expose] def bound (c : ChunkTables T lt tables exits nX) (nm : Sym) : Nat :=
  match c with
  | .legacy m _ => m.bound nm | .acyc m => m.bound nm | .recBudgetSCC _ _ _ _ _ m => m.bound nm

@[expose] def weakenTables {tables' : List CallTable}
    (c : ChunkTables T lt tables exits nX) (hsub : ∀ t ∈ tables, t ∈ tables') :
    ChunkTables T lt tables' exits nX :=
  match c with
  | .legacy lc hs => .legacy lc hs
  | .acyc cc => .acyc (cc.weakenTables hsub)
  | .recBudgetSCC ext bfs hs maxB expB m => .recBudgetSCC ext bfs hs maxB expB (m.weakenTables hsub)

@[expose] def callsOk (extSigs : List SigEntry) : ChunkTables T lt tables exits nX → Bool
  | .legacy c _ => c.callsOk extSigs
  | .acyc m =>
      Module.checkAcyclic { fns := m.fs, externs := externsOfSigs extSigs, exits := exits }
  | .recBudgetSCC _ bfs _ _ _ _ =>
      LinkRec.checkCyclic
        { fns := bfs.map BudgetFn.toFn, externs := externsOfSigs extSigs, exits := exits }

@[expose] def sem (extSigs : List SigEntry) : ChunkTables T lt tables exits nX → Env → Env
  | .legacy c _, Γprev => c.sem extSigs Γprev
  | .acyc c, Γprev =>
      let M : Module := { fns := c.fs, externs := externsOfSigs extSigs, exits := exits }
      Env.sccStep M (Env.semScc M Γprev) Γprev
  | .recBudgetSCC _ bfs _ maxB exportBounds _, Γprev =>
      let BM : BudgetModule := { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
      BudgetEnv.sccStep BM (fun f as bs xs m Q X =>
        BudgetEnv.semScc BM Γprev (budgetBound exportBounds maxB f) f as bs xs m Q X) Γprev

theorem sem_intro_ext (c : ChunkTables T lt tables exits nX) {extSigs : List SigEntry}
    {Γ₀ : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hmem : (f, as, bs) ∈ extSigs) (hΓ : Γ₀ f as bs xs m Q X) :
    c.sem extSigs Γ₀ f as bs xs m Q X := by
  cases c with
  | legacy lc _ => exact lc.sem_intro_ext hmem hΓ
  | acyc _ | recBudgetSCC _ _ _ _ _ _ =>
    simp [ChunkTables.sem, Env.sccStep, BudgetEnv.sccStep, BudgetModule.extSigs,
      externsOfSigs_map_sig]; exact Or.inr ⟨hmem, hΓ⟩

theorem sem_elim (c : ChunkTables T lt tables exits nX) {extSigs : List SigEntry}
    {Γ₀ : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : c.sem extSigs Γ₀ f as bs xs m Q X) :
    (f, as, bs) ∈ c.fns.map Fn.sig ∨ ((f, as, bs) ∈ extSigs ∧ Γ₀ f as bs xs m Q X) := by
  cases c with
  | legacy lc _ => exact lc.sem_elim h
  | acyc _ =>
    dsimp only [ChunkTables.sem, Env.sccStep] at h; rw [externsOfSigs_map_sig] at h
    exact h.imp And.left id
  | recBudgetSCC _ _ _ _ _ _ =>
    dsimp only [ChunkTables.sem, BudgetEnv.sccStep, BudgetModule.fnSigs, BudgetModule.extSigs] at h
    rw [externsOfSigs_map_sig] at h
    exact h.imp (fun ⟨h1, _⟩ => by dsimp only [ChunkTables.fns]; rwa [List.map_map]) id

theorem mem_sigBounds (c : ChunkTables T lt tables exits nX) {p : SigEntry × Nat}
    (hp : p ∈ c.sigBounds) :
    ∃ g ∈ c.fns, p = ((g.name, lt.legalSig g.as, lt.legalSig g.rs), c.bound g.name) := by
  cases c with
  | legacy lc _ => exact lc.mem_sigBounds hp
  | acyc _ =>
    simp only [ChunkTables.sigBounds, CompiledChunkTables.sigBounds, sigBoundsOf,
      List.mem_map] at hp; obtain ⟨g, hg, rfl⟩ := hp; exact ⟨g, hg, rfl⟩
  | recBudgetSCC _ _ _ _ _ _ =>
    simp only [ChunkTables.sigBounds, BudgetRecChunkTables.sigBounds, sigBoundsBudgetRecOf,
      List.mem_map] at hp; obtain ⟨b, hb, rfl⟩ := hp; exact ⟨b.toFn, List.mem_map_of_mem hb, rfl⟩

end ChunkTables

@[expose] def sccChunksFnsTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (ChunkTables T lt tables exits nX) → List Fn
  | [] => [] | c :: cs => c.fns ++ sccChunksFnsTables cs
@[expose] def sccChunksHintsTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (ChunkTables T lt tables exits nX) → List T.toIsa.Hints
  | [] => [] | c :: cs => c.hints ++ sccChunksHintsTables cs
@[expose] def sccChunksCodeTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (ChunkTables T lt tables exits nX) → List T.Directive
  | [] => [] | c :: cs => c.code ++ sccChunksCodeTables cs
@[expose] def sccFullCodeTables {T : Target} {lt : LegalTarget} (tables : List CallTable)
    {exits : List Sym} {nX : Nat} (cs : List (ChunkTables T lt tables exits nX)) :
    List T.Directive :=
  sccChunksCodeTables cs ++ emitTables T.toIsa tables
@[expose] def sccChunksMaxBoundTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (ChunkTables T lt tables exits nX) → Nat
  | [] => 0 | c :: cs => Nat.max c.maxBound (sccChunksMaxBoundTables cs)

@[expose] def checkSccChunksExtTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (acc : List (SigEntry × Nat)) :
    List (ChunkTables T lt tables exits nX) → Bool
  | [] => true
  | c :: cs =>
    checkExtCompat acc c.extCallees && checkSccChunksExtTables (c.sigBounds.reverse ++ acc) cs

@[expose] def checkChunksCallsTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {nX : Nat} (exits : List Sym) :
    List SigEntry → List (ChunkTables T lt tables exits nX) → Bool
  | _, [] => true
  | extSigs, c :: rest =>
    c.callsOk extSigs && checkChunksCallsTables exits (c.fns.map Fn.sig ++ extSigs) rest

@[expose] def sccBoundTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (ChunkTables T lt tables exits nX) → Sym → Nat
  | [], _ => 0
  | c :: cs, nm => if (c.fns.map Fn.name).contains nm then c.bound nm else sccBoundTables cs nm

@[expose] def semChunksTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (extSigs : List SigEntry) (Γ₀ : Env) :
    List (ChunkTables T lt tables exits nX) → Env
  | [] => Γ₀ | c :: cs => semChunksTables (c.fns.map Fn.sig ++ extSigs) (c.sem extSigs Γ₀) cs

@[expose, reducible] def chunkTablesOps {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    SccChunkOps T lt exits nX (ChunkTables T lt tables exits nX) where
  fns := ChunkTables.fns; code := ChunkTables.code; maxBound := ChunkTables.maxBound
  extCallees := ChunkTables.extCallees; sigBounds := ChunkTables.sigBounds
  bound := ChunkTables.bound; callsOk := ChunkTables.callsOk; sem := ChunkTables.sem
  allFns := sccChunksFnsTables; allCode := sccChunksCodeTables
  allMaxBound := sccChunksMaxBoundTables; checkExt := checkSccChunksExtTables
  checkCalls := checkChunksCallsTables exits; listBound := sccBoundTables
  listSem := semChunksTables
  bound_le c nm := by cases c with
    | legacy lc _ => exact chunkOps.bound_le lc nm
    | acyc m => exact m.bound_le nm
    | recBudgetSCC _ _ _ _ _ m => exact m.bound_le_max nm
  mem_sigBounds := ChunkTables.mem_sigBounds
  sem_intro_ext := ChunkTables.sem_intro_ext
  sem_elim := ChunkTables.sem_elim

theorem ChunkTables.sem_iff_of_not_mem {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (c : ChunkTables T lt tables exits nX) {extSigs : List SigEntry}
    {Γ₀ : Env} {f : Sym} {as bs : List Ty} (hnot : f ∉ c.fns.map Fn.name)
    (hmem : (f, as, bs) ∈ extSigs) (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    c.sem extSigs Γ₀ f as bs xs m Q X ↔ Γ₀ f as bs xs m Q X :=
  chunkTablesOps.sem_iff_of_not_mem c hnot hmem xs m Q X

theorem sccChunksFnsTables_append {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (cs₁ cs₂ : List (ChunkTables T lt tables exits nX)) :
    sccChunksFnsTables (cs₁ ++ cs₂) = sccChunksFnsTables cs₁ ++ sccChunksFnsTables cs₂ :=
  chunkTablesOps.allFns_append cs₁ cs₂

theorem sccChunksMaxBoundTables_nil {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX B : Nat} :
    sccChunksMaxBoundTables ([] : List (ChunkTables T lt tables exits nX)) ≤ B := Nat.zero_le B

theorem sccChunksMaxBoundTables_cons {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX B : Nat} {c : ChunkTables T lt tables exits nX}
    {cs : List (ChunkTables T lt tables exits nX)}
    (hc : c.maxBound ≤ B) (hcs : sccChunksMaxBoundTables cs ≤ B) :
    sccChunksMaxBoundTables (c :: cs) ≤ B := Nat.max_le.mpr ⟨hc, hcs⟩

theorem sccChunksMaxBoundTables_append {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (cs₁ cs₂ : List (ChunkTables T lt tables exits nX)) :
    sccChunksMaxBoundTables (cs₁ ++ cs₂) =
      Nat.max (sccChunksMaxBoundTables cs₁) (sccChunksMaxBoundTables cs₂) :=
  chunkTablesOps.maxBound_append cs₁ cs₂

@[expose] def checkLinkSccListTables {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (tables : List CallTable) {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (ChunkTables T lt tables exits nX)) : Bool :=
  let fnNames := (sccChunksFnsTables chunks).map Fn.name
  let tableNames := tables.map CallTable.name
  let prog := sccFullCodeTables tables chunks ++ exits.map T.frame.label
  checkSccChunksExtTables ext₀ chunks &&
  !(ext₀.any (fun p => fnNames.any (fun nm => nm == p.1.1))) &&
  fnNames.all fnNameOk && tableNames.all fnNameOk && exits.all fnNameOk &&
  stringsNodup (fnNames ++ tableNames ++ exits) && L.progSmall prog

theorem checkLinkSccListTables_parts {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    {chunks : List (ChunkTables T lt tables exits nX)}
    (h : checkLinkSccListTables L tables ext₀ chunks = true) :
    checkSccChunksExtTables ext₀ chunks = true ∧
      (∀ p ∈ ext₀, p.1.1 ∉ (sccChunksFnsTables chunks).map Fn.name) ∧
      ((sccChunksFnsTables chunks).map Fn.name).all fnNameOk = true ∧
      (tables.map CallTable.name).all fnNameOk = true ∧
      exits.all fnNameOk = true ∧
      ((sccChunksFnsTables chunks).map Fn.name ++ tables.map CallTable.name ++ exits).Nodup ∧
      L.progSmall (sccFullCodeTables tables chunks ++ exits.map T.frame.label) = true := by
  dsimp only [checkLinkSccListTables] at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, ext_disj_of_not_any h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    stringsNodup_nodup h.1.2, h.2⟩

@[expose] def sccTablesHost {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (tables : List CallTable) {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (ChunkTables T lt tables exits nX))
    (h : checkLinkSccListTables L tables ext₀ chunks = true) : T.mach.Host :=
  L.layoutOf (sccFullCodeTables tables chunks ++ exits.map T.frame.label)
    (checkLinkSccListTables_parts h).2.2.2.2.2.2

theorem sccTablesProg_host {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (tables : List CallTable) {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (ChunkTables T lt tables exits nX))
    (h : checkLinkSccListTables L tables ext₀ chunks = true) :
    T.mach.prog (sccTablesHost L tables ext₀ chunks h) =
      sccFullCodeTables tables chunks ++ exits.map T.frame.label :=
  L.prog_layoutOf _ _

theorem sccTablesCode_infix_host {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (tables : List CallTable) {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (ChunkTables T lt tables exits nX))
    (h : checkLinkSccListTables L tables ext₀ chunks = true) :
    (sccFullCodeTables tables chunks).IsInfixAt
      (T.mach.prog (sccTablesHost L tables ext₀ chunks h)) 0 := by
  rw [sccTablesProg_host]; exact ⟨exits.map T.frame.label, rfl⟩

theorem sccTablesDefined_exit_host {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (tables : List CallTable) {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (ChunkTables T lt tables exits nX))
    (h : checkLinkSccListTables L tables ext₀ chunks = true) {g : Sym} (hg : g ∈ exits) :
    T.Defined (sccTablesHost L tables ext₀ chunks h) g :=
  defined_exit_of_prog_eq (sccTablesProg_host L tables ext₀ chunks h) hg

private theorem sccChunksTables_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    {lt : LegalTarget} {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (chunks : List (ChunkTables T lt tables exits nX))
    (hnd : ((sccChunksFnsTables chunks).map Fn.name).Nodup)
    (hok : (sccChunksFnsTables chunks).all (fun f => fnNameOk f.name) = true) :
    (∀ (i : Nat) (l : Sym), (sccChunksCodeTables chunks)[i]? = some (T.frame.label l) →
      ∃ f ∈ sccChunksFnsTables chunks, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
    (∀ (i j : Nat) (l : Sym), (sccChunksCodeTables chunks)[i]? = some (T.frame.label l) →
      (sccChunksCodeTables chunks)[j]? = some (T.frame.label l) → i = j) :=
  chunkTablesOps.code_labels hcl (fun c hnd1 hok1 => by
    cases c with
    | legacy lc _ =>
      have h1 := sccChunks_code_labels hcl [lc]
        (by simpa [sccChunksFns, ChunkTables.fns] using hnd1)
        (by simpa [sccChunksFns, ChunkTables.fns] using hok1)
      simpa [sccChunksCode, sccChunksFns, ChunkTables.code, ChunkTables.fns] using h1
    | acyc cc =>
      exact compileListTables_code_labels hcl (fun h fn => Fn.midWithTables lt h.crossData fn)
        (fun _ _ => rfl) (compileWithTables_of_compileModuleTablesAux cc.compileAux_eq) hnd1 hok1
    | recBudgetSCC _ _ _ _ _ cbr =>
      exact compileListTables_code_labels hcl (fun _ fn => fn.midTables lt) (fun _ _ => rfl)
        (compileTables_of_compileModuleBudgetRecTablesAux cbr.compileAux_eq) hnd1 hok1)
    chunks hnd hok

theorem sccTablesLabelsUnique {T : Target} (L : TargetLayout T) (hcl : Rega.LabelClean T.toIsa)
    (htcl : EmitTableClean T.toIsa) {lt : LegalTarget} (tables : List CallTable)
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (ChunkTables T lt tables exits nX))
    (h : checkLinkSccListTables L tables ext₀ chunks = true) :
    T.LabelsUnique (sccTablesHost L tables ext₀ chunks h) := by
  have hp := checkLinkSccListTables_parts h
  have hnd_fn := (List.nodup_append.mp (List.nodup_append.mp hp.2.2.2.2.2.1).1).1
  have hok_fns : (sccChunksFnsTables chunks).all (fun f => fnNameOk f.name) = true := by
    simpa [List.all_map, Function.comp_def] using hp.2.2.1
  obtain ⟨hmem, huniq⟩ := sccChunksTables_code_labels hcl chunks hnd_fn hok_fns
  have hok_all : ((sccChunksFnsTables chunks).map Fn.name ++ tables.map CallTable.name ++
      exits).all fnNameOk = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨⟨hp.2.2.1, hp.2.2.2.1⟩, hp.2.2.2.2.1⟩
  intro i j l hi hj; rw [sccTablesProg_host] at hi hj
  exact append_tables_exits_labelsUnique hcl htcl hmem huniq hp.2.2.2.2.2.1 hok_all i j l hi hj

theorem sccTablesNilLabelsUnique {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (ChunkTables T lt [] exits nX))
    (h : checkLinkSccListTables L [] ext₀ chunks = true) :
    T.LabelsUnique (sccTablesHost L [] ext₀ chunks h) := by
  have hp := checkLinkSccListTables_parts h
  have hnd_fn := (List.nodup_append.mp (List.nodup_append.mp hp.2.2.2.2.2.1).1).1
  have hok_fns : (sccChunksFnsTables chunks).all (fun f => fnNameOk f.name) = true := by
    simpa [List.all_map, Function.comp_def] using hp.2.2.1
  obtain ⟨hmem, huniq⟩ := sccChunksTables_code_labels hcl chunks hnd_fn hok_fns
  have hnd_fe : ((sccChunksFnsTables chunks).map Fn.name ++ exits).Nodup := by
    simpa using hp.2.2.2.2.2.1
  have hok_fe : ((sccChunksFnsTables chunks).map Fn.name ++ exits).all fnNameOk = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.2.2.1, hp.2.2.2.2.1⟩
  intro i j l hi hj; rw [sccTablesProg_host] at hi hj
  dsimp only [sccFullCodeTables, emitTables] at hi hj
  rw [List.flatMap_nil, List.append_nil] at hi hj
  exact append_exits_labelsUnique hcl hmem huniq hnd_fe hok_fe i j l hi hj

theorem sccBoundTables_le_max {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (chunks : List (ChunkTables T lt tables exits nX)) (nm : Sym) :
    sccBoundTables chunks nm ≤ sccChunksMaxBoundTables chunks :=
  chunkTablesOps.listBound_le_max chunks nm

theorem sccBoundTables_eq_chunk {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (chunks : List (ChunkTables T lt tables exits nX))
    (hnd : ((sccChunksFnsTables chunks).map Fn.name).Nodup) :
    ∀ c ∈ chunks, ∀ {nm : Sym}, nm ∈ c.fns.map Fn.name → sccBoundTables chunks nm = c.bound nm :=
  chunkTablesOps.listBound_eq_chunk chunks hnd

theorem semChunksTables_agree_earlier {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (cs : List (ChunkTables T lt tables exits nX))
    (extSigs : List SigEntry) (Γ₀ : Env) {f : Fn} :
    f.name ∉ (sccChunksFnsTables cs).map Fn.name → f.sig ∈ extSigs →
    ∀ xs m Q X, semChunksTables extSigs Γ₀ cs f.name f.as f.rs xs m Q X ↔
      Γ₀ f.name f.as f.rs xs m Q X :=
  chunkTablesOps.sem_agree_earlier cs extSigs Γ₀

private theorem chunkTables_step_wp {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (h : T.mach.Host) (c : ChunkTables T lt tables exits nX) (k₀ : Nat)
    (acc : List (SigEntry × Nat)) (extSigs : List SigEntry) (Γcur : Env)
    (hinf_c : c.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcompat : ∀ g bg, lookupBound c.extCallees g = some bg → lookupBound acc g = some bg)
    (hcalls_c : c.callsOk extSigs = true) (hnd_fns : (c.fns.map Fn.name).Nodup)
    (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_fns_ext : ∀ a ∈ c.fns.map Fn.name, ∀ b ∈ extSigs.map Prod.fst, a ≠ b)
    (hwf : ∀ g ∈ c.fns, g.Wf)
    (hsupp : ∀ g ∈ c.fns, (g.earlyOpt).body.supportsSourceTables lt = true)
    (hacc : ∀ p ∈ acc,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γcur extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hacc_uniq : ∀ p ∈ acc, ∀ q ∈ acc, p.1.1 = q.1.1 → p.2 = q.2)
    (hdisj_c_ext : ∀ p ∈ acc, p.1.1 ∉ c.fns.map Fn.name)
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) :
    ∀ g ∈ c.fns, T.Defined h g.name ∧ T.FnSpec h g.name
      (legalEnv lt (Env.onlyFn g (c.sem extSigs Γcur)) g.name
        (lt.legalSig g.as) (lt.legalSig g.rs))
      (c.bound g.name) nX := by
  cases c with
  | legacy lc hsupp0 =>
    letI : PostPairOk T := PostPairOkTables.toPostPairOk
    exact chunk_step_wp h lc k₀ acc extSigs Γcur hinf_c hu hcompat hcalls_c hnd_fns hnd_ext
      hdisj_fns_ext hwf hsupp0 hacc hacc_uniq hdisj_c_ext hexits
  | acyc cc =>
    obtain ⟨hMnd, hwp_step, hext_M⟩ :=
      acyc_module_step_setup hnd_fns hnd_ext hdisj_fns_ext hacc hdisj_c_ext
    have hMod := (Module.moduleOk_of_checkAcyclic hcalls_c hwf hwp_step).ofModule
    have hsound := compileTablesAux_sound_aux T h lt
      { fns := cc.fs, externs := externsOfSigs extSigs, exits := exits } _ hMnd exits nX tables
      hexits htables (compileModuleTablesAux_mono_lookupBound hcompat cc.compileAux_eq) hinf_c hu
      hnd_fns
      (fun f hf => by
        obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
        exact ⟨hf, hwf f hf, hsupp f hf, (hMod.fnsOk pre f post hsplit).2.2⟩)
      hext_M hacc_uniq hdisj_c_ext
    exact acyc_module_step_finish hnd_fns fun g hg =>
      hsound (g.name, cc.bound g.name) (cc.bound_mem (List.mem_map_of_mem hg))
  | recBudgetSCC ext bfs hints maxB expB cbr =>
    have hdisj_b : ∀ p ∈ acc, p.1.1 ∉ bfs.map (fun b => b.toFn.name) := fun p hp hm =>
      hdisj_c_ext p hp (by dsimp only [ChunkTables.fns]; rwa [List.map_map])
    let M_acc : BudgetRecChunkTables T lt tables acc exits nX bfs hints maxB expB :=
      { cbr with
        compileAux_eq := compileModuleBudgetRecTablesAux_mono (fun _ ht => ht) hcompat
          cbr.compileAux_eq
        disj_ext := hdisj_b }
    have hext_M : ∀ p ∈ acc, T.FnSpec h p.1.1
        (legalEnv lt (Env.restrict Γcur ((externsOfSigs extSigs).map Extern.sig))
          p.1.1 p.1.2.1 p.1.2.2) p.2 nX :=
      fun p hp => by rw [externsOfSigs_map_sig]; exact hacc p hp
    exact budget_module_step_finish hcalls_c
      (link_scc_budget_tables_lfp M_acc
        { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
        rfl h Γcur k₀ hinf_c hu hcalls_c
        (fun b hb => hwf b.toFn (List.mem_map_of_mem hb))
        (fun b hb => hsupp b.toFn (List.mem_map_of_mem hb)) hext_M hacc_uniq hexits htables)
      cbr.bound_ra_le

theorem linkChunksTables_fnSpec {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (h : T.mach.Host) (ext₀ : List (SigEntry × Nat)) (extSigs : List SigEntry) (Γ₀ : Env)
    (chunks : List (ChunkTables T lt tables exits nX)) (k₀ : Nat)
    (hc : (sccChunksCodeTables chunks).IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hchkExt : checkSccChunksExtTables ext₀ chunks = true)
    (hcalls : checkChunksCallsTables exits extSigs chunks = true)
    (hnd : ((sccChunksFnsTables chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup)
    (hwf : ∀ f ∈ sccChunksFnsTables chunks, f.Wf)
    (hsupp : ∀ f ∈ sccChunksFnsTables chunks, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec h p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext₀, p.1.1 ∉ (sccChunksFnsTables chunks).map Fn.name)
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) :
    ∀ c ∈ chunks, ∀ f ∈ c.fns, T.Defined h f.name ∧ T.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables extSigs Γ₀ chunks)) f.name
        (lt.legalSig f.as) (lt.legalSig f.rs)) (c.bound f.name) nX :=
  chunkTablesOps.link_fnSpec h (fun f => (f.earlyOpt).body.supportsSourceTables lt = true)
    (fun c k acc es Γ hinf hcp hcl hnf hne hdf hw hs ha huq hdc =>
      chunkTables_step_wp h c k acc es Γ hinf hu hcp hcl hnf hne hdf hw hs ha huq hdc
        hexits htables)
    ext₀ extSigs Γ₀ chunks k₀ hc hchkExt hcalls hnd hwf hsupp hext hext_uniq hext_disj

theorem linkChunksTables_fnSpec_linked {T : Target} [PostPairOkTables T] (L : TargetLayout T)
    {lt : LegalTarget} (tables : List CallTable) {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (extSigs : List SigEntry) (Γ₀ : Env)
    (chunks : List (ChunkTables T lt tables exits nX))
    (hchk : checkLinkSccListTables L tables ext₀ chunks = true)
    (hu : T.LabelsUnique (sccTablesHost L tables ext₀ chunks hchk))
    (hcalls : checkChunksCallsTables exits extSigs chunks = true)
    (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_ext : ∀ nm ∈ (sccChunksFnsTables chunks).map Fn.name, nm ∉ extSigs.map Prod.fst)
    (hwf : ∀ f ∈ sccChunksFnsTables chunks, f.Wf)
    (hsupp : ∀ f ∈ sccChunksFnsTables chunks, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hext : ∀ p ∈ ext₀, T.FnSpec (sccTablesHost L tables ext₀ chunks hchk) p.1.1
      (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (htables : T.TablesOk (sccTablesHost L tables ext₀ chunks hchk) tables) :
    ∀ c ∈ chunks, ∀ f ∈ c.fns,
      T.Defined (sccTablesHost L tables ext₀ chunks hchk) f.name ∧
      T.FnSpec (sccTablesHost L tables ext₀ chunks hchk) f.name
        (legalEnv lt (Env.onlyFn f (semChunksTables extSigs Γ₀ chunks)) f.name
          (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBoundTables chunks f.name) nX := by
  have hp := checkLinkSccListTables_parts hchk
  have hnd_fns := (List.nodup_append.mp (List.nodup_append.mp hp.2.2.2.2.2.1).1).1
  have hnd : ((sccChunksFnsTables chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup :=
    List.nodup_append.mpr ⟨hnd_fns, hnd_ext, fun a ha b hb he => hdisj_ext a ha (he ▸ hb)⟩
  intro c hc f hf
  have hinf := (List.IsInfixAt.append (sccTablesCode_infix_host L tables ext₀ chunks hchk)).1
  have hres := linkChunksTables_fnSpec (sccTablesHost L tables ext₀ chunks hchk) ext₀ extSigs Γ₀
    chunks 0 hinf hu hp.1 hcalls hnd hwf hsupp hext hext_uniq hp.2.1
    (fun _ hg => sccTablesDefined_exit_host L tables ext₀ chunks hchk hg) htables c hc f hf
  rw [sccBoundTables_eq_chunk chunks hnd_fns c hc (List.mem_map_of_mem hf)]; exact hres

theorem linkChunksTables_fnSpec_host {T : Target} [PostPairOkTables T] (L : TargetLayout T)
    {lt : LegalTarget} (tables : List CallTable) {exits : List Sym} {nX : Nat}
    (chunks : List (ChunkTables T lt tables exits nX))
    (hchk : checkLinkSccListTables L tables [] chunks = true)
    (hu : T.LabelsUnique (sccTablesHost L tables [] chunks hchk))
    (hcalls : checkChunksCallsTables exits [] chunks = true)
    (hwf : ∀ f ∈ sccChunksFnsTables chunks, f.Wf)
    (hsupp : ∀ f ∈ sccChunksFnsTables chunks, (f.earlyOpt).body.supportsSourceTables lt = true)
    (htables : T.TablesOk (sccTablesHost L tables [] chunks hchk) tables) :
    ∀ c ∈ chunks, ∀ f ∈ c.fns,
      T.Defined (sccTablesHost L tables [] chunks hchk) f.name ∧
      T.FnSpec (sccTablesHost L tables [] chunks hchk) f.name
        (legalEnv lt (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) chunks))
          f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBoundTables chunks f.name) nX :=
  linkChunksTables_fnSpec_linked L tables [] [] (fun _ _ _ _ _ _ _ => False) chunks hchk hu hcalls
    List.nodup_nil (fun _ _ hm => nomatch hm) hwf hsupp
    (fun _ h => nomatch h) (fun _ h => nomatch h) htables

end LeanQbe.T
