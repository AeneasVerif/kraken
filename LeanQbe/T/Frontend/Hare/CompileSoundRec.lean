/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.LinkRec
public import LeanQbe.T.LinkLfp
public import LeanQbe.T.LinkBudgetLfp
public import LeanQbe.T.FlatInterp
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.LinkScc
import LeanQbe.T.WPLemmas

/-!
# End-to-End Recursive Compiler Correctness Proof (`Hare.CompileSoundRec`)

Proves total-correctness preservation for arbitrary self-recursive, mutually recursive, and
mixed (`letFn` + `letMutRec`) Hare Core PHOAS modules (`<= std3`, `0` sorry, `0` unsafe,
`0` IR/backend/Claims edits):

- **`ClosedModule.toT_rec_ok_with` / `ClosedModule.toT_rec_ok`**:
  every well-formed `ClosedModule` satisfying `M.WpRec specs` compiles via unchanged `M.toT`
  to a verified `LinkRec.ModuleRecOk Γrec bot M.toT` whose exported symbols refine `specs`
  at every fuel `k`. Reuses `Expr.Sim.toT_wp` verbatim via `Expr.Sim.mapFn_left` (preserving
  LIFO `defer_`, `HF-01` `never`-call unwinding, and `"hare_abort"` exits automatically).
- **`ClosedModule.toT_semScc` / `ClosedModule.toT_semScc_closed`**:
  embeds `ModuleRecOk` into the canonical least-fixed-point semantics `Env.semScc M.toT bot`.
- **`moduleRecOk_stripExits` / `moduleRecOk_le_budgetSemScc` / `ClosedModule.toT_budgetSemScc`**:
  embeds `ModuleRecOk` into stack-budgeted `BudgetEnv.semScc BM bot sb` for dual-arch
  `compile_linked_budget_scc!` + host-free `byteSem` lowering.
- **`moduleEnvSound_of_moduleRecOk`**:
  bridges `LinkRec.ModuleRecOk` directly to `FlatInterp.ModuleEnvSound` for symbolic
  `interpModule_sound` execution.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Ty Arg Tup TRel Member Sym Cont Env XPost Fn Func SigEntry vals)

/-! ## 1. Fuel-Indexed Recursive Specification Translation -/

public section

/-- Packaged fuel-indexed Hare function specification paired with its emitted target symbol. -/
structure AnyRecHareSpec where
  sym : Sym
  as : List HareTy
  r : HareTy
  spec : RecFnSpec as r

/-- Fuel-indexed contract environment built from an ordered list of compiled Hare specs. -/
def envOfRecSpecs (Fs : List AnyRecHareSpec) (k : Nat) : Env :=
  fun f as bs xs m Q X =>
    ∃ S ∈ Fs, f = S.sym ∧
      ∃ (has : HareTy.toQbeTysList S.as = as) (hbs : S.r.toQbeTys = bs),
        fnSpecToT (S.spec k) (has ▸ xs) m (fun rv m' => Q (hbs ▸ rv) m') X

/-- Simulation relation between a fuel-indexed Hare `RecFnSpec` and its target symbol in `Γrec`. -/
def RecFnOk (recSigs : List SigEntry) (Γrec : Nat → Env) :
    ∀ (as : List HareTy) (r : HareTy), RecFnSpec as r → HFn as r → Prop :=
  fun as r S sym =>
    (sym, HareTy.toQbeTysList as, r.toQbeTys) ∈ recSigs ∧
    ∀ k, FnOk (Γrec k) as r (S k) sym

/-- Build the ordered `List AnyRecHareSpec` corresponding to a `letMutRec` group. -/
def groupRecSpecs (seen : List Sym) :
    {sigs : List FnSig} → Tup (fun _ : FnSig => String) sigs →
    FnTup RecFnSpec sigs → List AnyRecHareSpec
  | [], (), () => []
  | (as, r) :: _, (nm, nms), (S, Ss) =>
      let sym := freshSym seen nm
      ⟨sym, as, r, S⟩ :: groupRecSpecs (sym :: seen) nms Ss

/-- Ordered recursive module-WP witness recording every `letFn` and `letMutRec` emitted symbol
and `RecFnSpec`. -/
def Module.WpRecWith {exports : List FnSig} (Fs : List AnyRecHareSpec) (seen : List Sym)
    (m : Module Val Label RecFnSpec exports) (specs : FnTup RecFnSpec exports) : Prop :=
  match m with
  | .letFn (as := as) (r := r) name body rest =>
      match Fs with
      | S :: Fs' =>
          let sym := freshSym seen name
          ∃ (F : RecFnSpec as r),
            S = ⟨sym, as, r, F⟩ ∧
            (∀ k args m Q A, F k args m Q A → Func.wpBodyAt k body args m Q A) ∧
            Module.WpRecWith Fs' (sym :: seen) (rest F) specs
      | [] => False
  | .letMutRec names bodies rest =>
      ∃ (Ss : FnTup RecFnSpec _) (FsRest : List AnyRecHareSpec),
        Fs = groupRecSpecs seen names Ss ++ FsRest ∧
        FnBodies.WpRec (bodies Ss) Ss ∧
        Module.WpRecWith FsRest (allocGroupSyms seen names).2.2 (rest Ss) specs
  | .export_ fns =>
      match Fs with
      | [] =>
          TRel (fun _ spec f => ∀ k args m Q A, spec k args m Q A → f k args m Q A) specs fns
      | _ :: _ => False

end

/-! ## 2. Zero-Reproof Transfer via `Expr.Sim.mapFn_left` & `Expr.Sim.toT_wp` -/

public section

private abbrev botEnv : Env := fun _ _ _ _ _ _ _ => False

private def recSigsOfSpecs (Fs : List AnyRecHareSpec) : List SigEntry :=
  Fs.map (fun S => (S.sym, HareTy.toQbeTysList S.as, S.r.toQbeTys))

private theorem RecFnOk.below_stepRec {recSigs extSigs : List SigEntry}
    {Γrec : Nat → Env} {Γext : Env}
    {k : Nat} {as : List HareTy} {r : HareTy} {S : RecFnSpec as r} {sym : HFn as r}
    (h : RecFnOk recSigs Γrec as r S sym) :
    FnOk (LinkRec.Env.stepRec recSigs extSigs Γrec Γext k) as r (S.below k) sym :=
  fun args xs m P E hrel ⟨k', hlt, hSk'⟩ =>
    Or.inl ⟨h.1, k', hlt, h.2 k' args xs m P E hrel hSk'⟩

private theorem envOfRecSpecs_recFnOk {Fs : List AnyRecHareSpec} {S : AnyRecHareSpec}
    (hmem : S ∈ Fs) :
    RecFnOk (recSigsOfSpecs Fs) (envOfRecSpecs Fs) S.as S.r S.spec S.sym := by
  refine ⟨List.mem_map.mpr ⟨S, hmem, rfl⟩, fun k args _ _ P E hrel hS => ?_⟩
  exact ⟨S, hmem, rfl, rfl, rfl, args, P, E, hrel, hS,
    fun v _ _ hr hp => ⟨v, hr, hp⟩,
    fun a _ he => ⟨a, rfl, rfl, he⟩⟩

private theorem groupRecSpecs_length :
    ∀ {sigs : List FnSig} (seen : List Sym) (names : Tup (fun _ : FnSig => String) sigs)
      (Ss : FnTup RecFnSpec sigs),
      (groupRecSpecs seen names Ss).length = sigs.length
  | [], _, (), () => rfl
  | _ :: _, seen, (nm, nms), (_, Ss) =>
      congrArg Nat.succ (groupRecSpecs_length (freshSym seen nm :: seen) nms Ss)

private theorem groupRecSpecs_sigs :
    ∀ {sigs : List FnSig} (seen : List Sym) (names : Tup (fun _ : FnSig => String) sigs)
      (Ss : FnTup RecFnSpec sigs),
      (groupRecSpecs seen names Ss).map (fun S => (S.sym, S.as, S.r)) =
        (allocGroupSyms seen names).2.1
  | [], _, (), () => rfl
  | (_, _) :: _, seen, (nm, nms), (_, Ss) => by
      dsimp only [groupRecSpecs, allocGroupSyms, List.map_cons]
      exact congrArg _ (groupRecSpecs_sigs (freshSym seen nm :: seen) nms Ss)

private theorem groupRecSpecs_trel {FsAll : List AnyRecHareSpec} :
    ∀ {sigs : List FnSig} (seen : List Sym) (names : Tup (fun _ : FnSig => String) sigs)
      (Ss : FnTup RecFnSpec sigs),
      (∀ S ∈ groupRecSpecs seen names Ss, S ∈ FsAll) →
      TRel (fun sig S sym => RecFnOk (recSigsOfSpecs FsAll) (envOfRecSpecs FsAll) sig.1 sig.2 S sym)
        Ss (allocGroupSyms seen names).1
  | [], _, (), (), _ => .nil
  | (_, _) :: _, seen, (nm, nms), (_, Ss), hsub => by
      dsimp only [groupRecSpecs] at hsub
      dsimp only [allocGroupSyms]
      exact .cons (envOfRecSpecs_recFnOk (hsub _ List.mem_cons_self))
        (groupRecSpecs_trel (freshSym seen nm :: seen) nms Ss
          (fun S hS => hsub S (List.mem_cons_of_mem _ hS)))

private theorem trel_true_of_group :
    ∀ {sigs : List FnSig} (Ss : FnTup RecFnSpec sigs) (syms : FnTup HFn sigs),
      TRel (fun _ _ _ => True) Ss syms
  | [], (), () => .nil
  | _ :: _, (_, Ss), (_, syms) => .cons trivial (trel_true_of_group Ss syms)

private theorem trel_eq_self :
    ∀ {sigs : List FnSig} (syms : FnTup HFn sigs),
      TRel (fun _ f₁ f₂ => f₁ = f₂) syms syms
  | [], () => .nil
  | _ :: _, (_, syms) => .cons rfl (trel_eq_self syms)

private theorem trel_recFnOk_mono {Γrec : Nat → Env} :
    ∀ {exports : List FnSig}
      {specs fs₁ : FnTup RecFnSpec exports} {fs₂ : FnTup HFn exports},
      TRel (fun _ spec f => ∀ k args m Q A, spec k args m Q A → f k args m Q A) specs fs₁ →
      TRel (fun sig f₁ f₂ => ∀ k, FnOk (Γrec k) sig.1 sig.2 (f₁ k) f₂) fs₁ fs₂ →
      TRel (fun sig spec sym => ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym) specs fs₂
  | [], (), (), (), .nil, .nil => .nil
  | _ :: _, _, _, _, .cons hab hrest, .cons hf hfs =>
      .cons (fun k args xs m P E hrel hS => hf k args xs m P E hrel (hab k args m P E hS))
        (trel_recFnOk_mono hrest hfs)

private theorem trel_recFnOk_to_fnOk {recSigs : List SigEntry} {Γrec : Nat → Env} :
    ∀ {exports : List FnSig} {fs₁ : FnTup RecFnSpec exports} {fs₂ : FnTup HFn exports},
      TRel (fun sig f₁ f₂ => RecFnOk recSigs Γrec sig.1 sig.2 f₁ f₂) fs₁ fs₂ →
      TRel (fun sig f₁ f₂ => ∀ k, FnOk (Γrec k) sig.1 sig.2 (f₁ k) f₂) fs₁ fs₂
  | [], (), (), .nil => .nil
  | _ :: _, _, _, .cons hf hfs => .cons hf.2 (trel_recFnOk_to_fnOk hfs)

private theorem module_wpRec_exists_with {exports : List FnSig} :
    ∀ {m₁ : Module Val Label RecFnSpec exports}
      {m₂ : Module (fun _ => Unit) (fun _ => Unit) HFn exports},
      Module.Sim (L₁ := Label) (L₂ := fun _ => Unit) (fun _ _ _ => True) (fun _ _ _ _ => True)
        m₁ m₂ →
      ∀ (seen : List Sym) {specs : FnTup RecFnSpec exports},
        Module.WpRec m₁ specs → ∃ Fs, Module.WpRecWith Fs seen m₁ specs
  | _, _, .letFn name _ hk, seen, _, ⟨F, hF, hrest⟩ =>
      let sym := freshSym seen name
      let ⟨Fs, hFs⟩ := module_wpRec_exists_with (hk F sym trivial) (sym :: seen) hrest
      ⟨⟨sym, _, _, F⟩ :: Fs, F, rfl, hF, hFs⟩
  | _, _, .letMutRec names _ hk, seen, _, ⟨Ss, hBs, hrest⟩ =>
      let res := allocGroupSyms seen names
      let ⟨FsRest, hRest⟩ :=
        module_wpRec_exists_with (hk Ss res.1 (trel_true_of_group Ss res.1)) res.2.2 hrest
      ⟨groupRecSpecs seen names Ss ++ FsRest, Ss, FsRest, rfl, hBs, hRest⟩
  | _, _, .export_ _, _, _, hw => ⟨[], hw⟩

private theorem fnBodies_toT_walk {recSigs : List SigEntry} {Γrec : Nat → Env} :
    ∀ {sigs : List FnSig} (seen : List Sym) (names : Tup (fun _ : FnSig => String) sigs)
      {bs₁ : FnBodies Val Label RecFnSpec sigs}
      {bs₂ : FnBodies (HVar QVal) (HLabel Cont) HFn sigs}
      {Ss : FnTup RecFnSpec sigs},
      FnBodies.Sim VarRel (RecFnOk recSigs Γrec) bs₁ bs₂ →
      FnBodies.WpRec bs₁ Ss →
      ∀ (idx : Nat) (S : AnyRecHareSpec),
        (groupRecSpecs seen names Ss)[idx]? = some S →
        ∀ (k : Nat) (xs : Tup QVal (HareTy.toQbeTysList S.as)) (m : Mem 64)
          (Q : QPost S.r.toQbeTys) (X : XPost),
          fnSpecToT (S.spec k) xs m Q X →
          LeanQbe.T.wp (LinkRec.Env.stepRec recSigs [] Γrec botEnv k) Q X
            (FnBodies.fnBody S.as S.r xs idx bs₂) m
  | [], _, (), _, _, (), .nil, _, _, _, hget, _, _, _, _, _, _ => by cases hget
  | (_, _) :: _, seen, (nm, nms), _, _, (F, Ss), .cons hb hrest, hWp,
      idx, S, hget, k, xs, m, Q, X, hspec => by
      obtain ⟨hF, hWpRest⟩ := hWp
      cases idx with
      | zero =>
          dsimp only [groupRecSpecs] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          obtain ⟨args, P, E, hrel, hS, hP, hE⟩ := hspec
          dsimp only [FnBodies.fnBody]
          simp only [and_self, ↓reduceDIte]
          have hxs : TRel VarRel args (splitArgTup _ (tupVarsToArgs xs)) :=
            trel_splitArgTup_of_valRelList (by rwa [vals_tupVarsToArgs])
          have hsim :=
            (hb LabelSim args _ hxs).mapFn_left
              (fun _ _ (S' : RecFnSpec _ _) => S'.below k)
              (fun _ _ _ _ h => h.below_stepRec (extSigs := []) (Γext := botEnv))
          exact hsim.toT_wp .nil
            (fun v xv m' hr hp => hP v (vals xv) m' hr hp)
            (fun v xv m' hr hp => hP v (vals xv) m' hr hp)
            hE (hF k args m P E hS)
      | succ idx =>
          dsimp only [groupRecSpecs] at hget
          simp only [List.getElem?_cons_succ] at hget
          exact fnBodies_toT_walk (freshSym seen nm :: seen) nms hrest hWpRest idx S hget
            k xs m Q X hspec

private theorem module_toT_rec_walk {exports : List FnSig} {FsAll : List AnyRecHareSpec} :
    ∀ {m₁ : Module Val Label RecFnSpec exports}
      {m₂ : Module (HVar QVal) (HLabel Cont) HFn exports}
      {m₀ : Module (fun _ => Unit) (fun _ => Unit) HFn exports},
      Module.Sim VarRel (RecFnOk (recSigsOfSpecs FsAll) (envOfRecSpecs FsAll)) m₁ m₂ →
      Module.Sim (L₁ := fun _ => Unit) (L₂ := HLabel Cont)
        (fun _ _ _ => True) (fun _ _ f₁ f₂ => f₁ = f₂) m₀ m₂ →
      ∀ (j : Nat) (seen : List Sym) (Fs : List AnyRecHareSpec)
        {specs : FnTup RecFnSpec exports},
        (∀ S ∈ Fs, S ∈ FsAll) →
        Module.WpRecWith Fs seen m₁ specs →
        Module.fnSigs seen m₀ = Fs.map (fun S => (S.sym, S.as, S.r)) ∧
        (∀ (idx : Nat) (S : AnyRecHareSpec), Fs[idx]? = some S →
          ∀ (k : Nat) (xs : Tup QVal (HareTy.toQbeTysList S.as)) (m : Mem 64)
            (Q : QPost S.r.toQbeTys) (X : XPost),
            fnSpecToT (S.spec k) xs m Q X →
            LeanQbe.T.wp
              (LinkRec.Env.stepRec (recSigsOfSpecs FsAll) [] (envOfRecSpecs FsAll) botEnv k) Q X
              (Module.fnBody S.as S.r xs (j + idx) j seen m₂) m) ∧
        TRel (fun sig spec sym => ∀ k, FnOk (envOfRecSpecs FsAll k) sig.1 sig.2 (spec k) sym)
          specs (Module.exportSyms seen m₀)
  | _, _, _, .letFn name hb hk, .letFn _ _ hk0, j, seen, Fs, _, hsub, hw => by
      cases Fs with
      | nil => exact hw.elim
      | cons S Fs' =>
          obtain ⟨F, rfl, hF, hw'⟩ := hw
          let sym := freshSym seen name
          have hok : RecFnOk (recSigsOfSpecs FsAll) (envOfRecSpecs FsAll) _ _ F sym :=
            envOfRecSpecs_recFnOk (hsub _ List.mem_cons_self)
          obtain ⟨hsigs, hbodies, hexps⟩ :=
            module_toT_rec_walk (hk F sym hok) (hk0 sym sym rfl) (j + 1) (sym :: seen) Fs'
              (fun S' hS' => hsub S' (List.mem_cons_of_mem _ hS')) hw'
          refine ⟨congrArg ((sym, _, _) :: ·) hsigs, ?_, hexps⟩
          intro idx S' hget k xs m Q X hspec
          cases idx with
          | zero =>
              cases hget
              obtain ⟨args, P, E, hrel, hS, hP, hE⟩ := hspec
              rw [Nat.add_zero]
              dsimp only [Module.fnBody]
              simp only [↓reduceIte, and_self, ↓reduceDIte]
              have hxs : TRel VarRel args (splitArgTup _ (tupVarsToArgs xs)) :=
                trel_splitArgTup_of_valRelList (by rwa [vals_tupVarsToArgs])
              have hsim :=
                (hb LabelSim args _ hxs).mapFn_left
                  (fun _ _ (S'' : RecFnSpec _ _) => S''.below k)
                  (fun _ _ _ _ h => h.below_stepRec (extSigs := []) (Γext := botEnv))
              exact hsim.toT_wp .nil
                (fun v xv m' hr hp => hP v (vals xv) m' hr hp)
                (fun v xv m' hr hp => hP v (vals xv) m' hr hp)
                hE (hF k args m P E hS)
          | succ idx =>
              have hne : j ≠ j + 1 + idx := fun h =>
                Nat.lt_irrefl j (by
                  calc j < j + 1 := Nat.lt_succ_self j
                    _ ≤ j + 1 + idx := Nat.le_add_right _ _
                    _ = j := h.symm)
              have hadd : j + (idx + 1) = j + 1 + idx := by
                rw [Nat.add_assoc, Nat.add_comm idx 1, ← Nat.add_assoc]
              dsimp only [Module.fnBody]
              simp only [hadd, hne, ↓reduceIte]
              exact hbodies idx S' hget k xs m Q X hspec
  | _, _, _, .letMutRec (sigs := sigs) names hbs hk, .letMutRec _ _ hk0,
      j, seen, Fs, _, hsub, hw => by
      obtain ⟨Ss, FsRest, rfl, hBs, hw'⟩ := hw
      let res := allocGroupSyms seen names
      have hsubGrp : ∀ S ∈ groupRecSpecs seen names Ss, S ∈ FsAll :=
        fun S hS => hsub S (List.mem_append_left _ hS)
      have hsubRest : ∀ S ∈ FsRest, S ∈ FsAll :=
        fun S hS => hsub S (List.mem_append_right _ hS)
      have hgrpTrel := groupRecSpecs_trel (FsAll := FsAll) seen names Ss hsubGrp
      obtain ⟨hsigs, hbodies, hexps⟩ :=
        module_toT_rec_walk (hk Ss res.1 hgrpTrel) (hk0 res.1 res.1 (trel_eq_self res.1))
          (j + sigs.length) res.2.2 FsRest hsubRest hw'
      refine ⟨?_, ?_, hexps⟩
      · dsimp only [Module.fnSigs]
        rw [List.map_append, groupRecSpecs_sigs seen names Ss, hsigs]
      · intro idx S' hget k xs m Q X hspec
        have hlen : (groupRecSpecs seen names Ss).length = sigs.length :=
          groupRecSpecs_length seen names Ss
        dsimp only [Module.fnBody]
        by_cases hlt : idx < sigs.length
        · have hcond : j ≤ j + idx ∧ j + idx < j + sigs.length :=
            ⟨Nat.le_add_right j idx, Nat.add_lt_add_left hlt j⟩
          simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [List.getElem?_append_left (hlen.symm ▸ hlt)] at hget
          exact fnBodies_toT_walk seen names (hbs Ss res.1 hgrpTrel) hBs idx S' hget
            k xs m Q X hspec
        · have hge : sigs.length ≤ idx := Nat.le_of_not_lt hlt
          have hcond : ¬ (j ≤ j + idx ∧ j + idx < j + sigs.length) :=
            fun ⟨_, h⟩ => hlt (Nat.lt_of_add_lt_add_left h)
          simp only [hcond, ↓reduceIte]
          rw [List.getElem?_append_right (hlen.symm ▸ hge), hlen] at hget
          have hadd : j + idx = (j + sigs.length) + (idx - sigs.length) := by
            rw [Nat.add_assoc, Nat.add_sub_of_le hge]
          rw [hadd]
          exact hbodies (idx - sigs.length) S' hget k xs m Q X hspec
  | _, _, _, .export_ hfs, .export_ hfs0, _, _, Fs, _, _, hw => by
      cases Fs with
      | cons => exact hw.elim
      | nil =>
          have hEq : ∀ {es : List FnSig} {a b : FnTup HFn es},
              TRel (fun _ f₁ f₂ => f₁ = f₂) a b → a = b := by
            intro es a b h
            induction h with
            | nil => rfl
            | cons h1 _ ih => subst h1; subst ih; rfl
          rw [hEq hfs0]
          exact ⟨rfl, fun _ _ h => by simp at h,
            trel_recFnOk_mono hw (trel_recFnOk_to_fnOk hfs)⟩

private theorem mem_unique_anyRecSpec :
    ∀ {Fs : List AnyRecHareSpec}, (Fs.map AnyRecHareSpec.sym).Nodup →
      ∀ {S₁ S₂ : AnyRecHareSpec}, S₁ ∈ Fs → S₂ ∈ Fs → S₁.sym = S₂.sym → S₁ = S₂
  | [], _, _, _, h, _, _ => nomatch h
  | a :: rest, hnd, S₁, S₂, h1, h2, heq => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd (heq ▸ List.mem_map.mpr ⟨S₂, h2', rfl⟩) hnd.1
      · exact absurd (heq.symm ▸ List.mem_map.mpr ⟨S₁, h1', rfl⟩) hnd.1
      · exact mem_unique_anyRecSpec hnd.2 h1' h2' heq

private theorem map_zipIdx_fns_sig {exports : List FnSig} (Fs : List AnyRecHareSpec)
    {M : ClosedModule exports}
    (hsigs : Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn) =
      Fs.map (fun S => (S.sym, S.as, S.r))) :
    M.toT.fns.map Fn.sig = recSigsOfSpecs Fs := by
  unfold ClosedModule.toT recSigsOfSpecs
  simp only [List.map_map, Function.comp_def, Fn.sig, hsigs]
  have go : ∀ (k : Nat) (xs : List AnyRecHareSpec),
      ((xs.map (fun S => (S.sym, S.as, S.r))).zipIdx k).map
        (fun x => (x.1.1, HareTy.toQbeTysList x.1.2.1, x.1.2.2.toQbeTys)) =
      xs.map (fun S => (S.sym, HareTy.toQbeTysList S.as, S.r.toQbeTys)) := by
    intro k xs
    induction xs generalizing k with
    | nil => rfl
    | cons hd tl ih => exact congrArg (_ :: ·) (ih (k + 1))
  exact go 0 Fs

private theorem envOfRecSpecs_le_restrict {exports : List FnSig} {Fs : List AnyRecHareSpec}
    {M : ClosedModule exports}
    (hsigs : Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn) =
      Fs.map (fun S => (S.sym, S.as, S.r))) (k : Nat) :
    LeanQbe.T.Env.le (envOfRecSpecs Fs k)
      (LeanQbe.T.Env.restrict (envOfRecSpecs Fs k) (M.toT.fns.map Fn.sig)) := by
  intro f as bs xs m Q X hΓ
  refine ⟨?_, hΓ⟩
  rw [map_zipIdx_fns_sig Fs hsigs]
  obtain ⟨S, hmem, rfl, rfl, rfl, _⟩ := hΓ
  exact List.mem_map.mpr ⟨S, hmem, rfl⟩

/-! ## 3. Headline Recursive Compiler Correctness Theorems (`<= std3`) -/

/-- **End-to-End Recursive Compiler Correctness with Explicit Spec List
(`ClosedModule.toT_rec_ok_with`).** -/
theorem ClosedModule.toT_rec_ok_with {exports : List FnSig} (M : ClosedModule exports)
    (Fs : List AnyRecHareSpec) {specs : FnTup RecFnSpec exports}
    (hwf : M.Wf)
    (hw : Module.WpRecWith Fs [hareAbortSym] (M Val Label RecFnSpec) specs) :
    LinkRec.ModuleRecOk (envOfRecSpecs Fs) (fun _ _ _ _ _ _ _ => False) M.toT ∧
      TRel (fun sig spec sym => ∀ k, FnOk (envOfRecSpecs Fs k) sig.1 sig.2 (spec k) sym)
        specs M.exportSyms := by
  obtain ⟨hsigs, hbodies, hexps⟩ :=
    module_toT_rec_walk (FsAll := Fs)
      (hwf.toSim VarRel (RecFnOk (recSigsOfSpecs Fs) (envOfRecSpecs Fs)))
      (hwf.toSim (fun _ _ _ => True) (fun _ _ f₁ f₂ => f₁ = f₂))
      0 [hareAbortSym] Fs (fun _ h => h) hw
  have hfnSigs : M.toT.fns.map Fn.sig = recSigsOfSpecs Fs := map_zipIdx_fns_sig Fs hsigs
  have hndSyms : (Fs.map AnyRecHareSpec.sym).Nodup := by
    have hnd := M.toT_namesNodup
    have hmap : M.toT.names = Fs.map AnyRecHareSpec.sym := by
      unfold LeanQbe.T.Module.names ClosedModule.toT
      simp only [List.map_nil, List.append_nil, List.map_map, Function.comp_def, hsigs]
      have go : ∀ (k : Nat) (xs : List AnyRecHareSpec),
          ((xs.map (fun S => (S.sym, S.as, S.r))).zipIdx k).map (fun x => x.1.1) =
            xs.map AnyRecHareSpec.sym := by
        intro k xs
        induction xs generalizing k with
        | nil => rfl
        | cons hd tl ih => exact congrArg (hd.sym :: ·) (ih (k + 1))
      exact go 0 Fs
    rwa [LeanQbe.T.Module.namesNodup, hmap] at hnd
  have hrec := M.toT_callsOkRec hwf
  refine ⟨⟨hrec.1, fun fn hfn => ?_⟩, hexps⟩
  have ⟨hfnWf, hfnCalls⟩ := hrec.2 fn hfn
  refine ⟨hfnWf, hfnCalls, ?_⟩
  simp only [ClosedModule.toT, List.mem_map] at hfn
  obtain ⟨⟨⟨sym, as, r⟩, i⟩, hmemZip, rfl⟩ := hfn
  have hi := List.mem_zipIdx_iff_getElem?.mp hmemZip
  rw [hsigs, List.getElem?_map] at hi
  obtain ⟨S, hS, hSeq⟩ := Option.map_eq_some_iff.mp hi
  rcases S with ⟨sym', as', r', spec'⟩
  simp only [Prod.mk.injEq] at hSeq
  rcases hSeq with ⟨rfl, rfl, rfl⟩
  intro k xs m Q X hΓ
  obtain ⟨S', hS'mem, hsymEq, has, hbs, hspec⟩ := hΓ
  have hSmem : (⟨sym', as', r', spec'⟩ : AnyRecHareSpec) ∈ Fs := List.mem_of_getElem? hS
  have hEqS : S' = ⟨sym', as', r', spec'⟩ :=
    mem_unique_anyRecSpec hndSyms hS'mem hSmem hsymEq.symm
  subst hEqS
  cases has; cases hbs
  have hbody := hbodies i ⟨sym', as', r', spec'⟩ hS k xs m Q X hspec
  dsimp only [LeanQbe.T.Func.wp]
  have hextNil : M.toT.externs.map LeanQbe.T.Extern.sig = [] := rfl
  rw [hfnSigs, hextNil]
  simpa only [Nat.zero_add] using hbody

/-- **Headline Recursive Compiler Correctness Theorem (`ClosedModule.toT_rec_ok`, `<= std3`).**
Every well-formed Hare Core `ClosedModule` (`letFn`, `letRec`, `letRec2`, `letMutRec`)
satisfying `M.WpRec specs` compiles via `M.toT` to a verified `LinkRec.ModuleRecOk Γrec bot M.toT`
whose exported symbols refine `specs` at every fuel `k`. -/
theorem ClosedModule.toT_rec_ok {exports : List FnSig} (M : ClosedModule exports)
    {specs : FnTup RecFnSpec exports}
    (hwf : M.Wf) (hwp : M.WpRec specs) :
    ∃ Γrec : Nat → Env,
      LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) M.toT ∧
      TRel (fun sig spec sym => ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym)
        specs M.exportSyms := by
  obtain ⟨Fs, hFs⟩ :=
    module_wpRec_exists_with (hwf.toSim (fun _ _ _ => True) (fun _ _ _ _ => True))
      [hareAbortSym] hwp
  exact ⟨envOfRecSpecs Fs, M.toT_rec_ok_with Fs hwf hFs⟩

/-! ## 4. Canonical `Env.semScc`, `BudgetEnv.semScc`, & `FlatInterp.ModuleEnvSound` Bridges -/

/-- Lift any `LinkRec.ModuleRecOk` into canonical least-fixed-point semantics `Env.semScc`. -/
private theorem moduleRecOk_le_semScc {Γrec : Nat → Env} {Γext : Env} {M : LeanQbe.T.Module}
    (hM : LinkRec.ModuleRecOk Γrec Γext M) :
    ∀ k, LeanQbe.T.Env.le (LeanQbe.T.Env.restrict (Γrec k) (M.fns.map Fn.sig))
      (LeanQbe.T.Env.semScc M Γext) := by
  have hScc : LinkScc.ModuleSccOk LinkScc.natRecIdx Γrec Γext false M :=
    { nodup := hM.nodup
      fnsOk := fun fn hfn =>
        let ⟨hwf, hcalls, hwp⟩ := hM.fnsOk fn hfn
        ⟨hwf, hcalls, fun k xs m Q X hΓ =>
          LeanQbe.T.wp_env_mono (fun g as bs xs' m' Q' X' hg => by
            rcases hg with ⟨hsig, k', hlt, hΓ'⟩ | ⟨hsig, hΓ'⟩
            · exact Or.inl ⟨hsig, k', hlt, Or.inl rfl, hΓ'⟩
            · exact Or.inr ⟨hsig, hΓ'⟩) _ m (hwp k xs m Q X hΓ)⟩ }
  exact LeanQbe.T.moduleSccOk_le_semScc hScc

private theorem fnOk_env_mono {Γ₁ Γ₂ : Env} (hle : LeanQbe.T.Env.le Γ₁ Γ₂)
    {as : List HareTy} {r : HareTy} {S : FnSpec as r} {sym : HFn as r}
    (h : FnOk Γ₁ as r S sym) : FnOk Γ₂ as r S sym :=
  fun args xs m P E hrel hS => hle _ _ _ _ _ _ _ (h args xs m P E hrel hS)

private theorem trel_fnOk_env_mono {Γrec : Nat → Env} {Γ₂ : Env}
    (hle : ∀ k, LeanQbe.T.Env.le (Γrec k) Γ₂) :
    ∀ {exports : List FnSig} {specs : FnTup RecFnSpec exports} {syms : FnTup HFn exports},
      TRel (fun sig spec sym => ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym) specs syms →
      TRel (fun sig spec sym => ∀ k, FnOk Γ₂ sig.1 sig.2 (spec k) sym) specs syms
  | [], (), (), .nil => .nil
  | _ :: _, _, _, .cons h hr =>
      .cons (fun k => fnOk_env_mono (hle k) (h k)) (trel_fnOk_env_mono hle hr)

/-- **Canonical Least-Fixed-Point Compiler Soundness (`ClosedModule.toT_semScc`, `<= std3`).** -/
private theorem closedModule_rec_witness {exports : List FnSig} (M : ClosedModule exports)
    {specs : FnTup RecFnSpec exports} (hwf : M.Wf) (hwp : M.WpRec specs) :
    ∃ Fs : List AnyRecHareSpec,
      Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn) =
        Fs.map (fun S => (S.sym, S.as, S.r)) ∧
      LinkRec.ModuleRecOk (envOfRecSpecs Fs) (fun _ _ _ _ _ _ _ => False) M.toT ∧
      TRel (fun sig spec sym => ∀ k, FnOk (envOfRecSpecs Fs k) sig.1 sig.2 (spec k) sym)
        specs M.exportSyms := by
  obtain ⟨Fs, hFs⟩ :=
    module_wpRec_exists_with (hwf.toSim (fun _ _ _ => True) (fun _ _ _ _ => True))
      [hareAbortSym] hwp
  obtain ⟨hsigs, _, _⟩ :=
    module_toT_rec_walk (FsAll := Fs)
      (hwf.toSim VarRel (RecFnOk (recSigsOfSpecs Fs) (envOfRecSpecs Fs)))
      (hwf.toSim (fun _ _ _ => True) (fun _ _ f₁ f₂ => f₁ = f₂))
      0 [hareAbortSym] Fs (fun _ h => h) hFs
  obtain ⟨hModRec, hExps⟩ := M.toT_rec_ok_with Fs hwf hFs
  exact ⟨Fs, hsigs, hModRec, hExps⟩

theorem ClosedModule.toT_semScc {exports : List FnSig} (M : ClosedModule exports)
    {specs : FnTup RecFnSpec exports}
    (hwf : M.Wf) (hwp : M.WpRec specs) :
    TRel (fun sig spec sym =>
      ∀ k, FnOk (LeanQbe.T.Env.semScc M.toT (fun _ _ _ _ _ _ _ => False))
        sig.1 sig.2 (spec k) sym)
      specs M.exportSyms := by
  obtain ⟨Fs, hsigs, hModRec, hExps⟩ := closedModule_rec_witness M hwf hwp
  exact trel_fnOk_env_mono
    (fun k => LeanQbe.T.Env.le_trans (envOfRecSpecs_le_restrict hsigs k)
      (moduleRecOk_le_semScc hModRec k)) hExps

private theorem trel_fnOk_closed {Γ : Env} :
    ∀ {es : List FnSig} {ss : FnTup RecFnSpec es} {syms : FnTup HFn es},
      TRel (fun sig spec sym => ∀ k, FnOk Γ sig.1 sig.2 (spec k) sym) ss syms →
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec.closed sym) ss syms
  | [], (), (), .nil => .nil
  | _ :: _, _, _, .cons h hr =>
      .cons (fun args xs m P E hrel ⟨k, hk⟩ => h k args xs m P E hrel hk)
        (trel_fnOk_closed hr)

/-- Existentially closed (fuel-erased) `Env.semScc` corollary (`ClosedModule.toT_semScc_closed`). -/
theorem ClosedModule.toT_semScc_closed {exports : List FnSig} (M : ClosedModule exports)
    {specs : FnTup RecFnSpec exports}
    (hwf : M.Wf) (hwp : M.WpRec specs) :
    TRel (fun sig spec sym =>
      FnOk (LeanQbe.T.Env.semScc M.toT (fun _ _ _ _ _ _ _ => False))
        sig.1 sig.2 spec.closed sym)
      specs M.exportSyms :=
  trel_fnOk_closed (M.toT_semScc hwf hwp)

/-- Strip unused `"hare_abort"` exit declaration from a `ModuleRecOk` module when
`checkCyclic { M with exits := [] } = true`. -/
theorem moduleRecOk_stripExits {Γrec : Nat → Env} {Γext : Env} {M : LeanQbe.T.Module}
    (hM : LinkRec.ModuleRecOk Γrec Γext M)
    (hchk : LinkRec.checkCyclic { M with exits := [] } = true) :
    LinkRec.ModuleRecOk Γrec Γext { M with exits := [] } := by
  have hrec := LinkRec.callsOkRec_of_checkCyclic hchk (fun fn hfn => (hM.fnsOk fn hfn).1)
  exact ⟨hrec.1, fun fn hfn =>
    ⟨(hrec.2 fn hfn).1, (hrec.2 fn hfn).2, (hM.fnsOk fn hfn).2.2⟩⟩

private theorem fnsOk_le_budgetSemScc {Γrec : Nat → Env} {BM : LeanQbe.T.BudgetModule}
    {base step : Nat} (M_fns : List Fn)
    (hFns : BM.toModule.fns = M_fns)
    (hfns : ∀ fn ∈ M_fns, ∀ k xs m Q X, Γrec k fn.name fn.as fn.rs xs m Q X →
      LeanQbe.T.Func.wp (LinkRec.Env.stepRec (M_fns.map Fn.sig) [] Γrec botEnv k)
        fn.body xs m Q X)
    (hBnd : ∀ bfn ∈ BM.fns, bfn.minEntry ≤ base ∧ bfn.maxFrame ≤ step) :
    ∀ k sb, max base step + k * step ≤ sb →
      LeanQbe.T.Env.le (LeanQbe.T.Env.restrict (Γrec k) BM.fnSigs)
        (LeanQbe.T.BudgetEnv.semScc BM (fun _ _ _ _ _ _ _ => False) sb) := by
  have hfnSigsBM : BM.fnSigs = M_fns.map Fn.sig := by
    rw [← hFns]
    simp [LeanQbe.T.BudgetModule.toModule, LeanQbe.T.BudgetModule.fnSigs,
      List.map_map, Function.comp_def]
  refine LeanQbe.T.BudgetEnv.lfp_wf_mkSccOp Nat.lt_wfRel.wf (fun k => max base step + k * step)
    BM (LeanQbe.T.BudgetEnv.const botEnv)
    (evalFn := fun Γcall _ bfn => LeanQbe.T.Func.wp Γcall bfn.toFn.body)
    (fun bfn _ _ _ _ hC _ xs m _ _ hwp => LeanQbe.T.wp_env_mono hC _ m hwp) Γrec ?_
  intro k sb hsb bfn hmem Γcall _ hcall _ _ _ xs m Q X hΓ
  have ⟨hmin, hmax⟩ := hBnd bfn hmem
  refine ⟨Nat.le_trans hmax (Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hsb)),
    Nat.le_trans hmin (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hsb)), ?_⟩
  have hwp := hfns bfn.toFn (hFns ▸ List.mem_map_of_mem hmem) k xs m Q X hΓ
  refine LeanQbe.T.wp_env_mono (fun g as' bs' xs' m' Q' X' hg => ?_) _ m hwp
  rcases hg with ⟨hsig, k', hlt, hΓ'⟩ | ⟨_, hFalse⟩
  · have hmul : (k' + 1) * step ≤ k * step := Nat.mul_le_mul_right step hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hreq : max base step + k' * step ≤ sb - bfn.maxFrame :=
      Nat.le_sub_of_add_le (by
        calc max base step + k' * step + bfn.maxFrame
            ≤ max base step + (k' * step + step) :=
              Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left hmax _
          _ ≤ max base step + k * step := Nat.add_le_add_left hmul _
          _ ≤ sb := hsb)
    exact hcall k' hlt hreq g as' bs' xs' m' Q' X' ⟨hfnSigsBM ▸ hsig, hΓ'⟩
  · exact False.elim hFalse

/-- Embed any `LinkRec.ModuleRecOk` over a `BudgetModule` into `BudgetEnv.semScc` via
`BudgetEnv.lfp_wf_mkSccOp`. -/
theorem moduleRecOk_le_budgetSemScc {Γrec : Nat → Env} {BM : LeanQbe.T.BudgetModule}
    {base step : Nat}
    (hM : LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) BM.toModule)
    (hExt : BM.externs = [])
    (hBnd : ∀ bfn ∈ BM.fns, bfn.minEntry ≤ base ∧ bfn.maxFrame ≤ step) :
    ∀ k sb, max base step + k * step ≤ sb →
      LeanQbe.T.Env.le (LeanQbe.T.Env.restrict (Γrec k) BM.fnSigs)
        (LeanQbe.T.BudgetEnv.semScc BM (fun _ _ _ _ _ _ _ => False) sb) :=
  have hExtM : BM.toModule.externs.map LeanQbe.T.Extern.sig = [] := by
    simp [LeanQbe.T.BudgetModule.toModule, hExt]
  fnsOk_le_budgetSemScc BM.toModule.fns rfl
    (fun fn hfn k xs m Q X h => hExtM ▸ (hM.fnsOk fn hfn).2.2 k xs m Q X h) hBnd

private theorem trel_fnOk_budget {Γrec : Nat → Env} {G : Nat → Env} {base step : Nat}
    (hle : ∀ k sb, max base step + k * step ≤ sb → LeanQbe.T.Env.le (Γrec k) (G sb)) :
    ∀ {es : List FnSig} {ss : FnTup RecFnSpec es} {syms : FnTup HFn es},
      TRel (fun sig spec sym => ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym) ss syms →
      TRel (fun sig spec sym =>
        ∀ k sb, max base step + k * step ≤ sb → FnOk (G sb) sig.1 sig.2 (spec k) sym) ss syms
  | [], (), (), .nil => .nil
  | _ :: _, _, _, .cons h hr =>
      .cons (fun k sb hsb => fnOk_env_mono (hle k sb hsb) (h k)) (trel_fnOk_budget hle hr)

/-- **Stack-Budgeted Recursive Compiler Soundness (`ClosedModule.toT_budgetSemScc`, `<= std3`).**
Directly lifts a recursive Hare `ClosedModule` into `BudgetEnv.semScc BM bot sb` for any
`BudgetModule` matching `M.toT`'s functions (with or without stripped `exits`). -/
theorem ClosedModule.toT_budgetSemScc {exports : List FnSig} (M : ClosedModule exports)
    (BM : LeanQbe.T.BudgetModule) {base step : Nat}
    {specs : FnTup RecFnSpec exports}
    (hwf : M.Wf) (hwp : M.WpRec specs)
    (hFns : BM.toModule.fns = M.toT.fns)
    (_hExt : BM.externs = [])
    (hBnd : ∀ bfn ∈ BM.fns, bfn.minEntry ≤ base ∧ bfn.maxFrame ≤ step) :
    TRel (fun sig spec sym =>
      ∀ k sb, max base step + k * step ≤ sb →
        FnOk (LeanQbe.T.BudgetEnv.semScc BM (fun _ _ _ _ _ _ _ => False) sb)
          sig.1 sig.2 (spec k) sym)
      specs M.exportSyms := by
  obtain ⟨Fs, hsigs, hModRec, hExps⟩ := closedModule_rec_witness M hwf hwp
  have hfnSigsBM : BM.fnSigs = M.toT.fns.map Fn.sig := by
    rw [← hFns]
    simp [LeanQbe.T.BudgetModule.toModule, LeanQbe.T.BudgetModule.fnSigs,
      List.map_map, Function.comp_def]
  have hbudget := fnsOk_le_budgetSemScc M.toT.fns hFns
    (fun fn hfn => (hModRec.fnsOk fn hfn).2.2) hBnd
  exact trel_fnOk_budget
    (fun k sb hsb =>
      LeanQbe.T.Env.le_trans (by rw [hfnSigsBM]; exact envOfRecSpecs_le_restrict hsigs k)
        (hbudget k sb hsb))
    hExps

/-- Bridge any closed `LinkRec.ModuleRecOk` (`M.externs = []`) directly to
`FlatInterp.ModuleEnvSound` for symbolic `interpModule_sound` execution. -/
theorem moduleEnvSound_of_moduleRecOk {Γrec : Nat → Env} {M : LeanQbe.T.Module}
    (hM : LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) M)
    (_hext : M.externs = []) :
    LeanQbe.T.ModuleEnvSound
      (LinkRec.Env.ofModuleRec M Γrec (fun _ _ _ _ _ _ _ => False)) M := by
  unfold LeanQbe.T.ModuleEnvSound
  intro f as bs xs m P E hspec
  rcases hspec with ⟨hsig, k, hΓ⟩ | ⟨_, hFalse⟩
  · obtain ⟨fn, hfn, hsig_eq⟩ := List.mem_map.mp hsig
    have hname : fn.name = f := congrArg (·.1) hsig_eq
    have has : fn.as = as := congrArg (·.2.1) hsig_eq
    have hrs : fn.rs = bs := congrArg (·.2.2) hsig_eq
    subst hname has hrs
    have hlook := LeanQbe.T.lookupFn_of_mem hM.nodup hfn
    have hwp := LinkRec.Env.sound_rec_at hM k fn hfn xs m P E hΓ
    have hrenorm := LeanQbe.T.Func.renorm_spec (hM.fnsOk fn hfn).1 hwp
    exact ⟨fn.body, hlook, hrenorm⟩
  · exact False.elim hFalse

end

end LeanQbe.T.Frontend.Hare
