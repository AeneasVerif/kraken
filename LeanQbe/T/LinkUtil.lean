module

public import LeanQbe.T.MainLemmas
import LeanQbe.T.RegaLemmas

/-!
# Shared Linking, Label-Uniqueness, & Sequential Loop Utilities (`LinkUtil`)

Pure utilities shared across `MainLinkScc`, `MainCertProof`, and `MainCertScc`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. List, Boolean, & Infix Helpers -/

theorem list_isInfixAt_trans {α : Type _} {a b c : List α} {k₁ k₂ : Nat}
    (hk1 : k₁ ≤ b.length) (h1 : a.IsInfixAt b k₁) (h2 : b.IsInfixAt c k₂) :
    a.IsInfixAt c (k₂ + k₁) := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  refine ⟨t1 ++ t2, ?_⟩
  have hd : (b ++ t2).drop k₁ = b.drop k₁ ++ t2 := by
    rw [List.drop_append, show k₁ - b.length = 0 by omega, List.drop_zero]
  rw [← List.drop_drop, ← ht2, hd, ← ht1, List.append_assoc]

theorem bool_not_eq_false {p : Bool} (h : (!p) = true) : p = false := by
  cases p <;> simp at h ⊢

theorem fn_name_not_mem_externs_mod {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {as bs : List Ty} :
    (fn.name, as, bs) ∉ M.externs.map Extern.sig := by
  intro hex
  obtain ⟨ex, hexm, heq⟩ := List.mem_map.mp hex
  exact (List.nodup_append.mp hnd).2.2 fn.name (List.mem_map_of_mem hfn) ex.name
    (List.mem_map_of_mem hexm) (congrArg Prod.fst heq).symm

/-! ## 2. Shared Label-Uniqueness Proofs -/

private def compileBy (I : Isa) (fnMid : Fn → I.Hints → Fn) :
    List Fn → List I.Hints → Except String (List I.Directive)
  | [], [] => .ok []
  | f :: fs, h :: hs =>
    let mf := fnMid f h
    let c1 : Except String (List I.Directive) :=
      match Rega.lowerFn I h mf.ext mf with
      | .ok c => .ok (I.postPair c)
      | .error e => .error e
    match c1, compileBy I fnMid fs hs with
    | .ok c, .ok cs => .ok (c ++ cs)
    | .error e, _ => .error s!"{f.name}: {e}"
    | _, .error e => .error e
  | _, _ => .error "compile: fn/hints length mismatch"

private theorem compileBy_eq_compile (I : Isa) (lt : LegalTarget) :
    ∀ fs hs, compileBy I (fun f _ => f.mid lt) fs hs = compile I lt fs hs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: fs, _ :: hs => by
    dsimp only [compileBy, compile, compileFn]; rw [compileBy_eq_compile I lt fs hs]; rfl

private theorem compileBy_eq_compileWith (I : Isa) (lt : LegalTarget) :
    ∀ fs hs, compileBy I (fun f h => Fn.midWith lt h.crossData f) fs hs = compileWith I lt fs hs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: fs, _ :: hs => by
    dsimp only [compileBy, compileWith, compileFnWith]
    rw [compileBy_eq_compileWith I lt fs hs]; rfl

private theorem compileBy_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (fnMid : Fn → T.toIsa.Hints → Fn) (hname : ∀ f h, (fnMid f h).name = f.name) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {code : List T.Directive},
      compileBy T.toIsa fnMid fs hints = .ok code →
      (fs.map Fn.name).Nodup → fs.all (fun f => fnNameOk f.name) = true →
      (∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
      (∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        code[j]? = some (T.frame.label l) → i = j)
  | [], [], _, hcm, _, _ => by
    dsimp only [compileBy] at hcm; cases hcm; exact ⟨by simp, by simp⟩
  | [], _ :: _, _, hcm, _, _ | _ :: _, [], _, hcm, _, _ => by
    dsimp only [compileBy] at hcm; cases hcm
  | f :: fs, h :: hs, _, hcm, hnd, hok => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.all_cons, Bool.and_eq_true] at hok; dsimp only [compileBy] at hcm
    split at hcm
    · rename_i c cs hl hrest
      simp only [Except.ok.injEq] at hcm; subst hcm
      obtain ⟨ih_mem, ih_uniq⟩ := compileBy_code_labels hcl fnMid hname hrest hnd.2 hok.2
      cases hlow : Rega.lowerFn T.toIsa h (fnMid f h).ext (fnMid f h) with
      | error _ => simp [hlow] at hl
      | ok origCode =>
        simp only [hlow, Except.ok.injEq] at hl; subst hl
        have hc_mem : ∀ (i : Nat) (l : Sym),
            (T.toIsa.postPair origCode)[i]? = some (T.frame.label l) →
            l = f.name ∨ ∃ a, l = Rega.lname f.name a := fun i l hi => by
          simpa [hname f h] using lowerFn_postPair_label_mem hcl hlow i l hi
        refine ⟨fun i l hi => (append_label_mem T.frame.label hc_mem ih_mem i l hi).elim
          (⟨f, List.mem_cons_self, ·⟩) (fun ⟨g, hg, hl'⟩ => ⟨g, List.mem_cons_of_mem f hg, hl'⟩),
          append_label_unique T.frame.label (lowerFn_postPair_labelsUnique hcl hlow) ih_uniq
            fun i₁ j₁ l hi₁ hj₁ => ?_⟩
        obtain ⟨g, hg, hlg⟩ := ih_mem j₁ l hj₁; have hgok := List.all_eq_true.mp hok.2 g hg
        rcases hc_mem i₁ l hi₁ with rfl | ⟨a, rfl⟩ <;> rcases hlg with hgl | ⟨b, hgl⟩
        · exact hnd.1 g hg hgl.symm
        · exact lname_ne_cross hok.1 hgl.symm
        · exact lname_ne_cross hgok hgl
        · exact hnd.1 g hg (lname_inj_cross hok.1 hgok hgl).1.symm
    · simp at hcm
    · simp at hcm

theorem compile_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa) (lt : LegalTarget)
    {fs : List Fn} {hints : List T.toIsa.Hints} {code : List T.Directive}
    (hcm : compile T.toIsa lt fs hints = .ok code)
    (hnd : (fs.map Fn.name).Nodup) (hok : fs.all (fun f => fnNameOk f.name) = true) :
    (∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
      ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
    (∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
      code[j]? = some (T.frame.label l) → i = j) :=
  compileBy_code_labels hcl (fun f _ => f.mid lt) (fun _ _ => rfl)
    ((compileBy_eq_compile T.toIsa lt fs hints).symm ▸ hcm) hnd hok

theorem compileWith_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa) (lt : LegalTarget)
    {fs : List Fn} {hints : List T.toIsa.Hints} {code : List T.Directive}
    (hcm : compileWith T.toIsa lt fs hints = .ok code)
    (hnd : (fs.map Fn.name).Nodup) (hok : fs.all (fun f => fnNameOk f.name) = true) :
    (∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
      ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
    (∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
      code[j]? = some (T.frame.label l) → i = j) :=
  compileBy_code_labels hcl (fun f h => Fn.midWith lt h.crossData f) (fun _ _ => rfl)
    ((compileBy_eq_compileWith T.toIsa lt fs hints).symm ▸ hcm) hnd hok

theorem append_exits_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    {fs : List Fn} {exits : List Sym} {code : List T.Directive}
    (hmem : ∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
      ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a)
    (huniq : ∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
      code[j]? = some (T.frame.label l) → i = j)
    (hnd : (fs.map Fn.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j := by
  have hnd_split := List.nodup_append.mp hnd
  simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok
  refine append_label_unique T.frame.label huniq
    (fun i j l hi hj => nodup_getElem?_inj hnd_split.2.1 (exits_label_getElem? hcl hi)
      (exits_label_getElem? hcl hj))
    fun i₁ k₂ l hi₁ hk₂ => ?_
  have hmemE := List.mem_of_getElem? (exits_label_getElem? hcl hk₂)
  obtain ⟨f, hf, rfl | ⟨_, rfl⟩⟩ := hmem i₁ l hi₁
  · exact hnd_split.2.2 f.name (List.mem_map_of_mem hf) f.name hmemE rfl
  · exact lname_ne_cross (List.all_eq_true.mp hok.2 _ hmemE) rfl

theorem compile_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}
    {fs : List Fn} {hints : List T.toIsa.Hints} {exits : List Sym} {code : List T.Directive}
    (hcm : compile T.toIsa lt fs hints = .ok code) (hnd : (fs.map Fn.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j := by
  have hok_fns : fs.all (fun f => fnNameOk f.name) = true := by
    simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok; exact hok.1
  obtain ⟨hmem, huniq⟩ := compile_code_labels hcl lt hcm (List.nodup_append.mp hnd).1 hok_fns
  exact append_exits_labelsUnique hcl hmem huniq hnd hok

/-! ## 3. Monoidal Sequential Compiler-Loop Engine (`compileSeqLoop`) -/

@[expose] def compileSeqLoop {α β : Type _} {I : Isa} (unit : β) (combine : β → β → β)
    (step : α → I.Hints → Except String (List I.Directive × β)) (errMismatch : String) :
    List α → List I.Hints → Except String (List I.Directive × β)
  | [], [] => .ok ([], unit)
  | x :: xs, h :: hs =>
      match step x h with
      | .ok (c, v) =>
          match compileSeqLoop unit combine step errMismatch xs hs with
          | .ok (cs, vrest) => .ok (c ++ cs, combine v vrest)
          | .error e => .error e
      | .error e => .error e
  | _, _ => .error errMismatch

theorem compileSeqLoop_append {α β : Type _} {I : Isa} {unit : β} {combine : β → β → β}
    (hunit : ∀ b, combine unit b = b)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    {step : α → I.Hints → Except String (List I.Directive × β)} {err : String} :
    ∀ {xs₁ xs₂ : List α} {hs₁ hs₂ : List I.Hints} {c₁ c₂ : List I.Directive} {v₁ v₂ : β},
      compileSeqLoop unit combine step err xs₁ hs₁ = .ok (c₁, v₁) →
      compileSeqLoop unit combine step err xs₂ hs₂ = .ok (c₂, v₂) →
      compileSeqLoop unit combine step err (xs₁ ++ xs₂) (hs₁ ++ hs₂) =
        .ok (c₁ ++ c₂, combine v₁ v₂)
  | [], _, [], _, _, _, _, _, h₁, h₂ => by
      dsimp only [compileSeqLoop] at h₁; simp only [Except.ok.injEq, Prod.mk.injEq] at h₁
      rcases h₁ with ⟨rfl, rfl⟩; simpa [hunit] using h₂
  | [], _, _ :: _, _, _, _, _, _, h₁, _ | _ :: _, _, [], _, _, _, _, _, h₁, _ => by
      dsimp only [compileSeqLoop] at h₁; cases h₁
  | x :: xs₁, xs₂, h :: hs₁, hs₂, _, _, _, _, h₁, h₂ => by
      rw [List.cons_append, List.cons_append]; dsimp only [compileSeqLoop] at h₁ ⊢
      cases hst : step x h with
      | error _ => simp [hst] at h₁
      | ok p =>
          simp only [hst] at h₁ ⊢
          cases hrest : compileSeqLoop unit combine step err xs₁ hs₁ with
          | error _ => simp [hrest] at h₁
          | ok _ =>
              simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h₁; rcases h₁ with ⟨rfl, rfl⟩
              rw [compileSeqLoop_append hunit hassoc hrest h₂]
              simp only [List.append_assoc, hassoc]

theorem compileSeqLoop_mono {α β : Type _} {I : Isa} {unit : β} {combine : β → β → β}
    {step₁ step₂ : α → I.Hints → Except String (List I.Directive × β)} {err : String}
    (hmono : ∀ x h c v, step₁ x h = .ok (c, v) → step₂ x h = .ok (c, v)) :
    ∀ {xs : List α} {hs : List I.Hints} {res : List I.Directive × β},
      compileSeqLoop unit combine step₁ err xs hs = .ok res →
      compileSeqLoop unit combine step₂ err xs hs = .ok res
  | [], [], _, h => h
  | [], _ :: _, _, h | _ :: _, [], _, h => by dsimp only [compileSeqLoop] at h; cases h
  | x :: xs, hint :: hs, _, h => by
      dsimp only [compileSeqLoop] at h ⊢
      cases hst : step₁ x hint with
      | error _ => simp [hst] at h
      | ok p =>
          rw [hst] at h; rw [hmono x hint p.1 p.2 hst]; dsimp only
          cases hrest : compileSeqLoop unit combine step₁ err xs hs with
          | error _ => simp [hrest] at h
          | ok _ => rw [hrest] at h; rw [compileSeqLoop_mono hmono hrest]; exact h

theorem compileSeqLoop_mem {α β : Type _} {I : Isa} {unit : β} {combine : β → β → β}
    {step : α → I.Hints → Except String (List I.Directive × β)} {err : String} :
    ∀ {xs : List α} {hs : List I.Hints} {code : List I.Directive} {v : β},
      compileSeqLoop unit combine step err xs hs = .ok (code, v) →
      ∀ x ∈ xs, ∃ hint c k_f vx,
        step x hint = .ok (c, vx) ∧ c.IsInfixAt code k_f ∧ k_f ≤ code.length
  | [], _, _, _, _, _, hx => nomatch hx
  | _ :: _, [], _, _, h, _, _ => by dsimp only [compileSeqLoop] at h; cases h
  | x0 :: xs, hint :: hs, _, _, h, x, hx => by
      dsimp only [compileSeqLoop] at h
      cases hst : step x0 hint with
      | error _ => simp [hst] at h
      | ok p =>
          rw [hst] at h
          cases hrest : compileSeqLoop unit combine step err xs hs with
          | error _ => simp [hrest] at h
          | ok res =>
              simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hint, p.1, 0, p.2, hst, ⟨res.1, rfl⟩, Nat.zero_le _⟩
              · obtain ⟨hint', c', k', vx', hst', ⟨tail, htail⟩, hklen'⟩ :=
                  compileSeqLoop_mem hrest x hx'
                refine ⟨hint', c', p.1.length + k', vx', hst', ⟨tail, ?_⟩, by simp; exact hklen'⟩
                rw [← List.drop_drop, List.drop_left' rfl, htail]

theorem compileSeqLoop_compile {α β : Type _} {I : Isa} {lt : LegalTarget} (toFn : α → Fn)
    {unit : β} {combine : β → β → β}
    {step : α → I.Hints → Except String (List I.Directive × β)} {err : String}
    (hstep : ∀ x h c v, step x h = .ok (c, v) → compileFn I lt h (toFn x) = .ok c) :
    ∀ {xs : List α} {hs : List I.Hints} {code : List I.Directive} {v : β},
      compileSeqLoop unit combine step err xs hs = .ok (code, v) →
      compile I lt (xs.map toFn) hs = .ok code
  | [], [], _, _, h => by
      dsimp only [compileSeqLoop] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by dsimp only [compileSeqLoop] at h; cases h
  | x :: xs, hint :: hs, _, _, h => by
      dsimp only [compileSeqLoop] at h
      cases hst : step x hint with
      | error _ => simp [hst] at h
      | ok p =>
          rw [hst] at h
          cases hrest : compileSeqLoop unit combine step err xs hs with
          | error _ => simp [hrest] at h
          | ok _ =>
              simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
              have hrec := compileSeqLoop_compile toFn hstep hrest
              dsimp only [compile] at hrec ⊢
              simp only [List.map_cons, compileList, hstep x hint p.1 p.2 hst, hrec]

theorem compileSeqLoop_supp_of {α β : Type _} {I : Isa} {lt : LegalTarget} (toFn : α → Fn)
    {unit : β} {combine : β → β → β}
    {stepSupp stepMid : α → I.Hints → Except String (List I.Directive × β)} {err : String}
    (hsupp_gate : ∀ x h res, stepSupp x h = .ok res →
      ((toFn x).earlyOpt).body.supportsSource lt = true ∧ stepMid x h = .ok res) :
    ∀ {xs : List α} {hs : List I.Hints} {res : List I.Directive × β},
      compileSeqLoop unit combine stepSupp err xs hs = .ok res →
      compileSeqLoop unit combine stepMid err xs hs = .ok res ∧
        ∀ x ∈ xs, ((toFn x).earlyOpt).body.supportsSource lt = true
  | [], [], _, h => ⟨h, fun _ hx => nomatch hx⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by dsimp only [compileSeqLoop] at h; cases h
  | x :: xs, hint :: hs, _, h => by
      dsimp only [compileSeqLoop] at h ⊢
      cases hst : stepSupp x hint with
      | error _ => simp [hst] at h
      | ok p =>
          rw [hst] at h; obtain ⟨hs_x, hm_x⟩ := hsupp_gate x hint p hst; rw [hm_x]; dsimp only
          cases hrest : compileSeqLoop unit combine stepSupp err xs hs with
          | error _ => simp [hrest] at h
          | ok _ =>
              rw [hrest] at h
              obtain ⟨ih_mid, ih_supp⟩ := compileSeqLoop_supp_of toFn hsupp_gate hrest
              rw [ih_mid]; refine ⟨h, fun y hy => ?_⟩
              rcases List.mem_cons.mp hy with rfl | hy'; exact hs_x; exact ih_supp y hy'

end LeanQbe.T
