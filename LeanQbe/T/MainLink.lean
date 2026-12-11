module

public import LeanQbe.T.MainLemmas

/-!
# Compositional Multi-Chunk Compilation & Linking Certificates (`MainLink`)

Enables large typed-IR modules to compile and certify per-chunk in parallel before linking in
O(N) metadata-only kernel time without re-running `compileFn` or `Rega.lowerFn`, unifying the
accumulator-threaded compiler and chunk-bounds engines across 0-table (`Compiled` / `CompiledChunk`)
and table-aware (`CompiledTables` / `CompiledChunkTables`) certificates.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. Signature-bound export, lookup helpers, & generic accumulator compiler engine -/

@[expose] def Compiled.sigBounds {T : Target} {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : Compiled T lt extCallees exits nX fs hints maxBound) : List (SigEntry × Nat) :=
  fs.map fun f => ((f.name, lt.legalSig f.as, lt.legalSig f.rs), M.bound f.name)

@[expose] def sigBoundsOf (lt : LegalTarget) (fs : List Fn) (bounds : List (Sym × Nat)) :
    List (SigEntry × Nat) :=
  fs.map fun f =>
    ((f.name, lt.legalSig f.as, lt.legalSig f.rs), (lookupFnBound bounds f.name).getD 0)

theorem sigBoundsOf_eq {T : Target} {lt : LegalTarget} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : Compiled T lt extCallees exits nX fs hints maxBound) :
    M.sigBounds = sigBoundsOf lt fs M.bounds := rfl

theorem sigBoundsOf_names (lt : LegalTarget) (fs : List Fn) (bounds : List (Sym × Nat)) :
    (sigBoundsOf lt fs bounds).map (fun p => p.1.1) = fs.map Fn.name := by
  dsimp only [sigBoundsOf]; simp [List.map_map, Function.comp_def]

theorem lookupFnBound_append_left :
    ∀ {bs₁ bs₂ : List (Sym × Nat)} {nm : Sym},
      nm ∈ bs₁.map Prod.fst → lookupFnBound (bs₁ ++ bs₂) nm = lookupFnBound bs₁ nm
  | [], _, _, h => nomatch h
  | (k, _) :: bs₁, _, nm, h => by
    dsimp only [lookupFnBound]; simp only [List.cons_append, List.find?]
    cases hbeq : k == nm
    · rcases List.mem_cons.mp h with rfl | h'
      · simp at hbeq
      · exact lookupFnBound_append_left h'
    · rfl

theorem lookupFnBound_append_right :
    ∀ {bs₁ bs₂ : List (Sym × Nat)} {nm : Sym},
      nm ∉ bs₁.map Prod.fst → lookupFnBound (bs₁ ++ bs₂) nm = lookupFnBound bs₂ nm
  | [], _, _, _ => rfl
  | (k, _) :: _, _, nm, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    dsimp only [lookupFnBound]
    simp only [List.cons_append, List.find?, beq_false_of_ne (Ne.symm h.1)]
    exact lookupFnBound_append_right h.2

private theorem sigBoundsOf_cons (lt : LegalTarget) (f : Fn) (fs : List Fn)
    (b : Nat) (bs : List (Sym × Nat)) (hnd : f.name ∉ fs.map Fn.name) :
    sigBoundsOf lt (f :: fs) ((f.name, b) :: bs) =
      ((f.mid lt).sig, b) :: sigBoundsOf lt fs bs := by
  have hhead : ((f.name, lt.legalSig f.as, lt.legalSig f.rs),
      (lookupFnBound ((f.name, b) :: bs) f.name).getD 0) = ((f.mid lt).sig, b) := by
    dsimp only [Fn.mid, Fn.midFromEarly, Fn.earlyOpt, Fn.sig, lookupFnBound]; simp
  dsimp only [sigBoundsOf]; rw [List.map_cons, hhead]
  refine congrArg (_ :: ·) (List.map_congr_left fun g hg => ?_)
  have hne : (f.name == g.name) = false :=
    beq_false_of_ne fun e => hnd (e ▸ List.mem_map_of_mem hg)
  dsimp only [lookupFnBound]; simp [hne]

private theorem lookupBound_cons_swap :
    ∀ {xs ys : List (SigEntry × Nat)} {p : SigEntry × Nat},
      (∀ q ∈ xs, q.1.1 ≠ p.1.1) → ∀ (g : SigEntry),
      lookupBound (xs ++ p :: ys) g = lookupBound (p :: (xs ++ ys)) g
  | [], _, _, _, _ => rfl
  | q :: xs, ys, p, hnd, g => by
    have hq_ne : q.1.1 ≠ p.1.1 := hnd q List.mem_cons_self
    have ih := lookupBound_cons_swap (ys := ys) (fun r hr => hnd r (List.mem_cons_of_mem q hr)) g
    cases hp : SigEntry.beq p.1 g <;> cases hq : SigEntry.beq q.1 g
    · dsimp only [lookupBound] at ih ⊢; simpa only [List.cons_append, List.find?, hq, hp] using ih
    · dsimp only [lookupBound]; simp only [List.cons_append, List.find?, hq, hp]
    · dsimp only [lookupBound] at ih ⊢; simpa only [List.cons_append, List.find?, hq, hp] using ih
    · exact absurd (congrArg Prod.fst ((SigEntry.beq_iff_eq.mp hq).trans
        (SigEntry.beq_iff_eq.mp hp).symm)) hq_ne

private theorem calleesBound_mono_lookupBound {F raBytes : Nat}
    {ext₁ ext₂ : List (SigEntry × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) :
    ∀ {gs : List SigEntry} {n : Nat},
      calleesBound F raBytes ext₁ gs = some n → calleesBound F raBytes ext₂ gs = some n
  | [], _, h => h
  | g :: gs, _, h => by
    dsimp only [calleesBound] at h ⊢
    cases h1 : lookupBound ext₁ g with
    | none => simp [h1] at h
    | some bg =>
      cases h2 : calleesBound F raBytes ext₁ gs with
      | none => simp [h1, h2] at h
      | some rest =>
        simp only [h1, h2, Option.some.injEq] at h
        rw [hmono g bg h1, calleesBound_mono_lookupBound hmono h2]; dsimp only; rw [h]

private theorem checkAndBoundExt_mono_lookupBound {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {ext₁ ext₂ : List (SigEntry × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    {h : I.Hints} {ext : Rega.Ext} {b : Nat}
    (hc : checkAndBoundExt I raBytes exits nX ext₁ h ext = some b) :
    checkAndBoundExt I raBytes exits nX ext₂ h ext = some b := by
  dsimp only [checkAndBoundExt] at hc ⊢
  cases hcb : calleesBound (Rega.effFrame I h ext) raBytes ext₁ ext.callees with
  | none => simp [hcb] at hc
  | some _ => rw [hcb] at hc; rw [calleesBound_mono_lookupBound hmono hcb]; exact hc

private theorem lookupBound_cons_mono {s : SigEntry} {b : Nat}
    {ext₁ ext₂ : List (SigEntry × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) :
    ∀ g bg,
      lookupBound ((s, b) :: ext₁) g = some bg → lookupBound ((s, b) :: ext₂) g = some bg := by
  intro g bg hg; dsimp only [lookupBound] at hg ⊢; simp only [List.find?] at hg ⊢
  cases hbeq : SigEntry.beq s g <;> simp only [hbeq] at hg ⊢
  · exact hmono g bg hg
  · exact hg

/-- Shared accumulator-threaded compiler core underlying both `compileModule` (`tables = []`) and
`compileModuleTablesAux` (arbitrary `tables`). -/
private def compileAcc {I : Isa} (lt : LegalTarget)
    (step : List (SigEntry × Nat) → Fn → I.Hints → Option (List I.Directive × Nat))
    (ext : List (SigEntry × Nat)) :
    List Fn → List I.Hints → Option (List I.Directive × List (Sym × Nat))
  | [], [] => some ([], [])
  | f :: fs, h :: hs =>
    match step ext f h with
    | some (c, b) =>
      match compileAcc lt step (((f.mid lt).sig, b) :: ext) fs hs with
      | some (cs, bs) => some (c ++ cs, (f.name, b) :: bs)
      | none => none
    | none => none
  | _, _ => none

private theorem compileAcc_bounds_names {I : Isa} {lt : LegalTarget}
    {step : List (SigEntry × Nat) → Fn → I.Hints → Option (List I.Directive × Nat)} :
    ∀ {ext : List (SigEntry × Nat)} {fs : List Fn} {hs : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileAcc lt step ext fs hs = some (code, bounds) → bounds.map Prod.fst = fs.map Fn.name
  | _, [], [], _, _, h => by dsimp only [compileAcc] at h; cases h; rfl
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by dsimp only [compileAcc] at h; cases h
  | _, f :: _, _ :: _, _, _, h => by
    dsimp only [compileAcc] at h
    split at h
    · split at h
      · rename_i hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        simpa [List.map_cons] using compileAcc_bounds_names hrest
      · cases h
    · cases h

private theorem compileAcc_mono {I : Isa} {lt : LegalTarget}
    {step₁ step₂ : List (SigEntry × Nat) → Fn → I.Hints → Option (List I.Directive × Nat)}
    (hstep : ∀ {ext₁ ext₂ : List (SigEntry × Nat)} (f : Fn) (h : I.Hints) {cb},
      (∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) →
      step₁ ext₁ f h = some cb → step₂ ext₂ f h = some cb) :
    ∀ {ext₁ ext₂ : List (SigEntry × Nat)} {fs : List Fn} {hs : List I.Hints} {res},
      (∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) →
      compileAcc lt step₁ ext₁ fs hs = some res → compileAcc lt step₂ ext₂ fs hs = some res
  | _, _, [], [], _, _, h => h
  | _, _, [], _ :: _, _, _, h | _, _, _ :: _, [], _, _, h => by
    dsimp only [compileAcc] at h; cases h
  | ext₁, ext₂, f :: fs, hint :: hs, _, hmono, h => by
    dsimp only [compileAcc] at h ⊢
    cases hs1 : step₁ ext₁ f hint with
    | none => simp [hs1] at h
    | some cb =>
      rcases cb with ⟨c, b⟩
      rw [hs1] at h; rw [hstep f hint hmono hs1]; dsimp only at h ⊢
      cases hrest : compileAcc lt step₁ (((f.mid lt).sig, b) :: ext₁) fs hs with
      | none => simp [hrest] at h
      | some _ => rw [hrest] at h; rwa [compileAcc_mono hstep (lookupBound_cons_mono hmono) hrest]

private theorem compileAcc_append {I : Isa} {lt : LegalTarget}
    {step : List (SigEntry × Nat) → Fn → I.Hints → Option (List I.Directive × Nat)}
    (hstep : ∀ {ext₁ ext₂ : List (SigEntry × Nat)} (f : Fn) (h : I.Hints) {cb},
      (∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) →
      step ext₁ f h = some cb → step ext₂ f h = some cb) :
    ∀ {ext₀ ext₂ : List (SigEntry × Nat)} {fs₁ : List Fn} {hs₁ : List I.Hints}
      {fs₂ : List Fn} {hs₂ : List I.Hints} {c₁ c₂ : List I.Directive} {b₁ b₂ : List (Sym × Nat)},
      compileAcc lt step ext₀ fs₁ hs₁ = some (c₁, b₁) →
      compileAcc lt step ext₂ fs₂ hs₂ = some (c₂, b₂) →
      (fs₁.map Fn.name).Nodup →
      (∀ g bg, lookupBound ext₂ g = some bg →
        lookupBound (sigBoundsOf lt fs₁ b₁ ++ ext₀) g = some bg) →
      compileAcc lt step ext₀ (fs₁ ++ fs₂) (hs₁ ++ hs₂) = some (c₁ ++ c₂, b₁ ++ b₂)
  | _, _, [], [], _, _, _, _, _, _, h₁, h₂, _, hsig => by
    dsimp only [compileAcc] at h₁; cases h₁; simp only [List.nil_append]
    exact compileAcc_mono hstep (by dsimp only [sigBoundsOf] at hsig; simpa using hsig) h₂
  | _, _, [], _ :: _, _, _, _, _, _, _, h₁, _, _, _
  | _, _, _ :: _, [], _, _, _, _, _, _, h₁, _, _, _ => by dsimp only [compileAcc] at h₁; cases h₁
  | ext₀, ext₂, f :: fs₁, hint :: hs₁, fs₂, hs₂, _, _, _, _, h₁, h₂, hnd, hsig => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [compileAcc, List.cons_append] at h₁ ⊢
    cases hs1 : step ext₀ f hint with
    | none => simp [hs1] at h₁
    | some cb =>
      rcases cb with ⟨c, b⟩; simp only [hs1] at h₁ ⊢
      cases hrest : compileAcc lt step (((f.mid lt).sig, b) :: ext₀) fs₁ hs₁ with
      | none => simp [hrest] at h₁
      | some res =>
        rcases res with ⟨cs₁, bs₁⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h₁; rcases h₁ with ⟨rfl, rfl⟩
        have hsb := sigBoundsOf_cons lt f fs₁ b bs₁ hnd.1
        have hsig' : ∀ g bg, lookupBound ext₂ g = some bg →
            lookupBound (sigBoundsOf lt fs₁ bs₁ ++ (((f.mid lt).sig, b) :: ext₀)) g = some bg := by
          intro g bg hg
          rw [lookupBound_cons_swap (fun q hq e => by
            have hmem := List.mem_map_of_mem (f := fun p => p.1.1) hq
            rw [sigBoundsOf_names] at hmem
            have hfeq : q.1.1 = f.name := e
            exact hnd.1 (hfeq ▸ hmem)) g]
          have h0 := hsig g bg hg; rwa [hsb, List.cons_append] at h0
        rw [compileAcc_append hstep hrest h₂ hnd.2 hsig']
        simp only [List.append_assoc, List.cons_append]

private def stepNoTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (exits : List Sym) (nX : Nat) (ext : List (SigEntry × Nat)) (f : Fn) (h : I.Hints) :
    Option (List I.Directive × Nat) :=
  let ef := f.earlyOpt
  if ef.body.supportsSource lt then
    let mf := Fn.midFromEarlyWith lt h.crossData ef
    match Rega.lowerFn I h mf.ext mf, checkAndBoundExt I raBytes exits nX ext h mf.ext with
    | .ok c, some b => some (I.postPair c, b)
    | _, _ => none
  else none

private theorem compileModule_iff_acc {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} :
    ∀ {ext : List (SigEntry × Nat)} {fs : List Fn} {hs : List I.Hints} {cb},
      compileModule I lt raBytes ext exits nX fs hs = .ok cb ↔
        compileAcc lt (stepNoTables I lt raBytes exits nX) ext fs hs = some cb
  | _, [], [], _ => by simp [compileModule, compileAcc]
  | _, [], _ :: _, _ | _, _ :: _, [], _ => by simp [compileModule, compileAcc]
  | ext, f :: fs, h :: hs, cb => by
    dsimp only [compileModule, compileAcc, stepNoTables]
    cases hs' : f.earlyOpt.body.supportsSource lt with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases hl : Rega.lowerFn I h _ _ with
      | error _ => simp
      | ok c =>
        cases hc : checkAndBoundExt I raBytes exits nX ext h _ with
        | none => simp
        | some b =>
          dsimp only
          have hsig : (Fn.midFromEarlyWith lt h.crossData f.earlyOpt).sig = (f.mid lt).sig :=
            fn_midWith_sig lt h.crossData f
          rw [hsig]
          have ih := fun {r} => @compileModule_iff_acc I lt raBytes exits nX
            (((f.mid lt).sig, b) :: ext) fs hs r
          cases hr : compileModule I lt raBytes (((f.mid lt).sig, b) :: ext) exits nX fs hs with
          | error _ =>
            have hnone : compileAcc lt (stepNoTables I lt raBytes exits nX)
                (((f.mid lt).sig, b) :: ext) fs hs = none := by
              cases ha : compileAcc lt (stepNoTables I lt raBytes exits nX)
                  (((f.mid lt).sig, b) :: ext) fs hs with
              | none => rfl
              | some r => rw [ih.mpr ha] at hr; cases hr
            simp [hnone]
          | ok r => rcases r with ⟨cs, bs⟩; rw [ih.mp hr]; simp

private theorem stepNoTables_mono {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {ext₁ ext₂ : List (SigEntry × Nat)} (f : Fn) (h : I.Hints) {cb}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    (hs : stepNoTables I lt raBytes exits nX ext₁ f h = some cb) :
    stepNoTables I lt raBytes exits nX ext₂ f h = some cb := by
  dsimp only [stepNoTables] at hs ⊢
  split at hs
  · rename_i hsup; simp only [hsup, ↓reduceIte]
    split at hs
    · rename_i c b hl hc
      simp only [hl, checkAndBoundExt_mono_lookupBound hmono hc, hs]
    · cases hs
  · cases hs

theorem compileModule_bounds_names {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {extCallees : List (SigEntry × Nat)} {fs : List Fn}
    {hints : List I.Hints} {code : List I.Directive} {bounds : List (Sym × Nat)}
    (h : compileModule I lt raBytes extCallees exits nX fs hints = .ok (code, bounds)) :
    bounds.map Prod.fst = fs.map Fn.name :=
  compileAcc_bounds_names (compileModule_iff_acc.mp h)

theorem compileModule_mono_lookupBound {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {ext₁ ext₂ : List (SigEntry × Nat)} {fs : List Fn}
    {hints : List I.Hints} {code : List I.Directive} {bounds : List (Sym × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    (h : compileModule I lt raBytes ext₁ exits nX fs hints = .ok (code, bounds)) :
    compileModule I lt raBytes ext₂ exits nX fs hints = .ok (code, bounds) :=
  compileModule_iff_acc.mpr (compileAcc_mono stepNoTables_mono hmono (compileModule_iff_acc.mp h))

theorem compileModule_append {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {ext₀ ext₂ : List (SigEntry × Nat)}
    {fs₁ : List Fn} {hints₁ : List I.Hints} {fs₂ : List Fn} {hints₂ : List I.Hints}
    {code₁ code₂ : List I.Directive} {bounds₁ bounds₂ : List (Sym × Nat)}
    (h₁ : compileModule I lt raBytes ext₀ exits nX fs₁ hints₁ = .ok (code₁, bounds₁))
    (h₂ : compileModule I lt raBytes ext₂ exits nX fs₂ hints₂ = .ok (code₂, bounds₂))
    (hnd : (fs₁.map Fn.name).Nodup)
    (hsig : ∀ g bg, lookupBound ext₂ g = some bg →
      lookupBound (sigBoundsOf lt fs₁ bounds₁ ++ ext₀) g = some bg) :
    compileModule I lt raBytes ext₀ exits nX (fs₁ ++ fs₂) (hints₁ ++ hints₂) =
      .ok (code₁ ++ code₂, bounds₁ ++ bounds₂) :=
  compileModule_iff_acc.mpr (compileAcc_append stepNoTables_mono
    (compileModule_iff_acc.mp h₁) (compileModule_iff_acc.mp h₂) hnd hsig)

/-! ## 2. Literal-backed `Compiled` constructors (`checkCompileLit`, `compileCheckedLit`) -/

@[expose] def checkCompileLit {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (code : List D) (bounds : List (Sym × Nat))
    (fnNames exits : List Sym) (maxBound : Nat) : Bool :=
  checkCompileResult label progSmall (.ok (code, bounds)) fnNames exits maxBound

@[expose] def checkCompileLitWithLabels {D : Type} (label : Sym → D)
    (labelsNodup progSmall : List D → Bool)
    (code : List D) (bounds : List (Sym × Nat))
    (fnNames exits : List Sym) (maxBound : Nat) : Bool :=
  checkCompileResultWithLabels label labelsNodup progSmall (.ok (code, bounds))
    fnNames exits maxBound

private theorem extractCode_ok {D : Type} (c : List D) (b : List (Sym × Nat)) :
    extractCode (.ok (c, b)) = c := by unfold extractCode; rfl

private theorem extractBounds_ok {D : Type} (c : List D) (b : List (Sym × Nat)) :
    extractBounds (.ok (c, b)) = b := by unfold extractBounds; rfl

theorem lit_bound_mem {D : Type} {code : List D} {bounds : List (Sym × Nat)}
    {fnNames : List Sym} (hall : fnNames.all (fun nm => (lookupFnBound bounds nm).isSome) = true)
    {nm : Sym} (hnm : nm ∈ fnNames) :
    (nm, (lookupFnBound bounds nm).getD 0) ∈ bounds := by
  have hm := bound_mem_of_all (res := .ok (code, bounds)) rfl hall hnm
  rwa [extractBounds_ok] at hm

theorem lit_bound_le {D : Type} {code : List D} {bounds : List (Sym × Nat)} {maxB : Nat}
    (hle : bounds.all (fun p => Nat.ble p.2 maxB) = true) (nm : Sym) :
    (lookupFnBound bounds nm).getD 0 ≤ maxB := by
  have hl := bound_le_of_all (res := .ok (code, bounds)) rfl hle nm
  rwa [extractBounds_ok] at hl

@[expose] def compileCheckedLit (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (code : List T.Directive) (bounds : List (Sym × Nat))
    (hcm : compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints =
      .ok (code, bounds))
    (hchk : checkCompileLit T.frame.label L.progSmall code bounds (fs.map Fn.name) exits
      maxBound = true) :
    Compiled T lt extCallees exits nX fs hints maxBound where
  code := code
  bounds := bounds
  compileModule_eq := hcm
  compile_eq := compileWith_of_compileModule hcm
  bound_mem hnm :=
    let hp := checkCompileResult_parts hchk
    lit_bound_mem (code := code) (by simpa [extractBounds_ok] using hp.2.2.2.2.2.2) hnm
  bound_le nm :=
    let hp := checkCompileResult_parts hchk
    lit_bound_le (code := code) (by simpa [extractBounds_ok] using hp.2.2.2.2.2.1) nm
  host := L.layoutOf (code ++ exits.map T.frame.label)
    (by simpa [extractCode_ok] using (checkCompileResult_parts hchk).2.2.2.2.1)
  prog_host := L.prog_layoutOf _ _
  labelsUnique := by
    have hp := checkCompileResult_parts hchk
    intro i j l hi hj
    rw [L.prog_layoutOf _ (by simpa [extractCode_ok] using hp.2.2.2.2.1)] at hi hj
    exact compileModule_labelsUnique hcl hcm hp.2.2.2.1
      (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.2.1, hp.2.2.1⟩) i j l hi hj

@[expose] def compileCheckedLitWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (code : List T.Directive) (bounds : List (Sym × Nat))
    (hcm : compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints =
      .ok (code, bounds))
    (hchk : checkCompileLitWithLabels T.frame.label L.labelsNodup L.progSmall code bounds
      (fs.map Fn.name) exits maxBound = true) :
    Compiled T lt extCallees exits nX fs hints maxBound where
  code := code
  bounds := bounds
  compileModule_eq := hcm
  compile_eq := compileWith_of_compileModule hcm
  bound_mem hnm :=
    let hp := checkWithLabels_parts hchk
    lit_bound_mem (code := code) (by simpa [extractBounds_ok] using hp.2.2.2.2) hnm
  bound_le nm :=
    let hp := checkWithLabels_parts hchk
    lit_bound_le (code := code) (by simpa [extractBounds_ok] using hp.2.2.2.1) nm
  host := L.layoutOf (code ++ exits.map T.frame.label)
    (by simpa [extractCode_ok] using (checkWithLabels_parts hchk).2.2.1)
  prog_host := L.prog_layoutOf _ _
  labelsUnique := L.labelsUnique_layoutOf
    (by simpa [extractCode_ok] using (checkWithLabels_parts hchk).2.2.1)
    (by simpa [extractCode_ok] using (checkWithLabels_parts hchk).2.1)

/-! ## 3. Pairwise O(N) metadata-only linker (`checkLink`, `linkCompiled`) -/

@[expose] def checkLink {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂) : Bool :=
  let fnNames := fs₁.map Fn.name ++ fs₂.map Fn.name
  let prog := M₁.code ++ M₂.code ++ exits.map T.frame.label
  fnNames.all fnNameOk && exits.all fnNameOk && stringsNodup (fnNames ++ exits) && L.progSmall prog

@[expose] def checkLinkWithLabels {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂) : Bool :=
  let fnNames := fs₁.map Fn.name ++ fs₂.map Fn.name
  let prog := M₁.code ++ M₂.code ++ exits.map T.frame.label
  stringsNodup (fnNames ++ exits) && L.labelsNodup prog && L.progSmall prog

theorem checkLink_parts {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    {M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁}
    {M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂}
    (h : checkLink L M₁ M₂ = true) :
    ((fs₁ ++ fs₂).map Fn.name).all fnNameOk = true ∧ exits.all fnNameOk = true ∧
      ((fs₁ ++ fs₂).map Fn.name ++ exits).Nodup ∧
      L.progSmall (M₁.code ++ M₂.code ++ exits.map T.frame.label) = true := by
  dsimp only [checkLink] at h; simp only [Bool.and_eq_true] at h
  exact ⟨by simpa [List.map_append] using h.1.1.1, h.1.1.2,
    by simpa [List.map_append] using stringsNodup_nodup h.1.2, h.2⟩

theorem checkLinkWithLabels_parts {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    {M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁}
    {M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂}
    (h : checkLinkWithLabels L M₁ M₂ = true) :
    ((fs₁ ++ fs₂).map Fn.name ++ exits).Nodup ∧
      L.labelsNodup (M₁.code ++ M₂.code ++ exits.map T.frame.label) = true ∧
      L.progSmall (M₁.code ++ M₂.code ++ exits.map T.frame.label) = true := by
  dsimp only [checkLinkWithLabels] at h; simp only [Bool.and_eq_true] at h
  exact ⟨by simpa [List.map_append] using stringsNodup_nodup h.1.1, h.1.2, h.2⟩

theorem compileModule_pair_eq {T : Target} {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    (hnd : ((fs₁ ++ fs₂).map Fn.name ++ exits).Nodup) :
    compileModule T.toIsa lt T.frame.raBytes ext₀ exits nX (fs₁ ++ fs₂) (hints₁ ++ hints₂) =
      .ok (M₁.code ++ M₂.code, M₁.bounds ++ M₂.bounds) := by
  have hfns : (fs₁.map Fn.name ++ fs₂.map Fn.name).Nodup := by
    simpa [List.map_append] using (List.nodup_append.mp hnd).1
  exact compileModule_append M₁.compileModule_eq M₂.compileModule_eq
    (List.nodup_append.mp hfns).1 (fun _ _ hg => by simpa [sigBoundsOf_eq] using hg)

theorem pair_bound_mem {T : Target} {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    {nm : Sym} (hnm : nm ∈ (fs₁ ++ fs₂).map Fn.name) :
    (nm, (lookupFnBound (M₁.bounds ++ M₂.bounds) nm).getD 0) ∈ M₁.bounds ++ M₂.bounds := by
  have hb1 := compileModule_bounds_names M₁.compileModule_eq
  rw [List.map_append, List.mem_append] at hnm
  rcases hnm with h1 | h2
  · rw [lookupFnBound_append_left (hb1 ▸ h1)]; exact List.mem_append_left _ (M₁.bound_mem h1)
  · by_cases hm1 : nm ∈ M₁.bounds.map Prod.fst
    · rw [lookupFnBound_append_left hm1]; exact List.mem_append_left _ (M₁.bound_mem (hb1 ▸ hm1))
    · rw [lookupFnBound_append_right hm1]; exact List.mem_append_right _ (M₂.bound_mem h2)

theorem pair_bound_le {T : Target} {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    (nm : Sym) :
    (lookupFnBound (M₁.bounds ++ M₂.bounds) nm).getD 0 ≤ Nat.max maxB₁ maxB₂ := by
  by_cases hm1 : nm ∈ M₁.bounds.map Prod.fst
  · rw [lookupFnBound_append_left hm1]; exact Nat.le_trans (M₁.bound_le nm) (Nat.le_max_left _ _)
  · rw [lookupFnBound_append_right hm1]; exact Nat.le_trans (M₂.bound_le nm) (Nat.le_max_right _ _)

@[expose] def linkCompiled {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa)
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    (h : checkLink L M₁ M₂ = true) :
    Compiled T lt ext₀ exits nX (fs₁ ++ fs₂) (hints₁ ++ hints₂) (Nat.max maxB₁ maxB₂) where
  code := M₁.code ++ M₂.code
  bounds := M₁.bounds ++ M₂.bounds
  compileModule_eq := compileModule_pair_eq M₁ M₂ (checkLink_parts h).2.2.1
  compile_eq := compileWith_of_compileModule (compileModule_pair_eq M₁ M₂ (checkLink_parts h).2.2.1)
  bound_mem := pair_bound_mem M₁ M₂
  bound_le := pair_bound_le M₁ M₂
  host := L.layoutOf (M₁.code ++ M₂.code ++ exits.map T.frame.label) (checkLink_parts h).2.2.2
  prog_host := L.prog_layoutOf _ _
  labelsUnique := by
    have hp := checkLink_parts h
    intro i j l hi hj; rw [L.prog_layoutOf _ hp.2.2.2] at hi hj
    exact compileModule_labelsUnique hcl (compileModule_pair_eq M₁ M₂ hp.2.2.1) hp.2.2.1
      (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.1, hp.2.1⟩) i j l hi hj

@[expose] def linkCompiledWithLabels {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    (h : checkLinkWithLabels L M₁ M₂ = true) :
    Compiled T lt ext₀ exits nX (fs₁ ++ fs₂) (hints₁ ++ hints₂) (Nat.max maxB₁ maxB₂) where
  code := M₁.code ++ M₂.code
  bounds := M₁.bounds ++ M₂.bounds
  compileModule_eq := compileModule_pair_eq M₁ M₂ (checkLinkWithLabels_parts h).1
  compile_eq :=
    compileWith_of_compileModule (compileModule_pair_eq M₁ M₂ (checkLinkWithLabels_parts h).1)
  bound_mem := pair_bound_mem M₁ M₂
  bound_le := pair_bound_le M₁ M₂
  host := L.layoutOf (M₁.code ++ M₂.code ++ exits.map T.frame.label)
    (checkLinkWithLabels_parts h).2.2
  prog_host := L.prog_layoutOf _ _
  labelsUnique :=
    L.labelsUnique_layoutOf (checkLinkWithLabels_parts h).2.2 (checkLinkWithLabels_parts h).2.1

theorem linkCompiled_bound_left {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    (h : checkLink L M₁ M₂ = true) {nm : Sym} (hnm : nm ∈ fs₁.map Fn.name) :
    (linkCompiled L hcl M₁ M₂ h).bound nm = M₁.bound nm := by
  dsimp only [Compiled.bound, linkCompiled]
  rw [lookupFnBound_append_left (compileModule_bounds_names M₁.compileModule_eq ▸ hnm)]

theorem linkCompiled_bound_right {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    (h : checkLink L M₁ M₂ = true) {nm : Sym} (hnm : nm ∈ fs₂.map Fn.name) :
    (linkCompiled L hcl M₁ M₂ h).bound nm = M₂.bound nm := by
  have hfns : (fs₁.map Fn.name ++ fs₂.map Fn.name).Nodup := by
    simpa [List.map_append] using (List.nodup_append.mp (checkLink_parts h).2.2.1).1
  have hnot : nm ∉ M₁.bounds.map Prod.fst := by
    rw [compileModule_bounds_names M₁.compileModule_eq]
    exact fun h1 => (List.nodup_append.mp hfns).2.2 nm h1 nm hnm rfl
  dsimp only [Compiled.bound, linkCompiled]; rw [lookupFnBound_append_right hnot]

/-! ## 4. Multi-chunk list linking (`CompiledChunk`, `checkLinkList`, `linkCompiledList`) -/

structure CompiledChunk (T : Target) (lt : LegalTarget) (exits : List Sym) (nX : Nat) where
  extCallees : List (SigEntry × Nat)
  fs : List Fn
  hints : List T.toIsa.Hints
  maxBound : Nat
  compiled : Compiled T lt extCallees exits nX fs hints maxBound

@[expose] def chunksCode {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (CompiledChunk T lt exits nX) → List T.Directive
  | [] => [] | c :: cs => c.compiled.code ++ chunksCode cs

@[expose] def chunksFns {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (CompiledChunk T lt exits nX) → List Fn
  | [] => [] | c :: cs => c.fs ++ chunksFns cs

@[expose] def chunksHints {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (CompiledChunk T lt exits nX) → List T.toIsa.Hints
  | [] => [] | c :: cs => c.hints ++ chunksHints cs

@[expose] def chunksBounds {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (CompiledChunk T lt exits nX) → List (Sym × Nat)
  | [] => [] | c :: cs => c.compiled.bounds ++ chunksBounds cs

@[expose] def chunksMaxBound {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    List (CompiledChunk T lt exits nX) → Nat
  | [] => 0 | c :: cs => Nat.max c.maxBound (chunksMaxBound cs)

@[expose] def sigEntryNatBeq (a b : SigEntry × Nat) : Bool :=
  SigEntry.beq a.1 b.1 && (a.2 == b.2)

theorem sigEntryNatBeq_iff_eq {a b : SigEntry × Nat} :
    sigEntryNatBeq a b = true ↔ a = b := by
  rcases a with ⟨sa, na⟩; rcases b with ⟨sb, nb⟩
  dsimp only [sigEntryNatBeq]; simp [SigEntry.beq_iff_eq]

@[expose] def extListBeq : List (SigEntry × Nat) → List (SigEntry × Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => sigEntryNatBeq a b && extListBeq as bs
  | _, _ => false

theorem extListBeq_eq : ∀ {xs ys : List (SigEntry × Nat)}, extListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    dsimp only [extListBeq] at h; simp only [Bool.and_eq_true, sigEntryNatBeq_iff_eq] at h
    rw [h.1, extListBeq_eq h.2]

@[expose] def checkExtCompat (acc ext : List (SigEntry × Nat)) : Bool :=
  extListBeq ext acc || ext.all (fun p => lookupBound acc p.1 == some p.2)

theorem checkExtCompat_lookupBound {acc ext : List (SigEntry × Nat)}
    (h : checkExtCompat acc ext = true) :
    ∀ g bg, lookupBound ext g = some bg → lookupBound acc g = some bg := by
  rcases Bool.or_eq_true _ _ |>.mp h with heq | hall
  · rw [extListBeq_eq heq]; exact fun _ _ hg => hg
  · exact fun g bg hg => beq_iff_eq.mp (List.all_eq_true.mp hall (g, bg) (lookupBound_mem hg))

theorem find?_reverse_of_pairwise {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Pairwise (fun a b => ¬ (p a = true ∧ p b = true)) →
      xs.reverse.find? p = xs.find? p
  | [], _ => rfl
  | x :: xs, hpw => by
    have hpw' := List.pairwise_cons.mp hpw
    rw [List.reverse_cons, List.find?_append, find?_reverse_of_pairwise p hpw'.2]
    cases hx : p x
    · simp [hx]
    · simp [hx, List.find?_eq_none.mpr fun y hy hpy => hpw'.1 y hy ⟨hx, hpy⟩]

theorem lookupBound_reverse_append {xs acc : List (SigEntry × Nat)}
    (hnd : (xs.map (fun p => p.1.1)).Nodup) (g : SigEntry) :
    lookupBound (xs.reverse ++ acc) g = lookupBound (xs ++ acc) g := by
  have hpw : xs.Pairwise (fun a b =>
      ¬ (SigEntry.beq a.1 g = true ∧ SigEntry.beq b.1 g = true)) := by
    refine (List.pairwise_map.mp hnd).imp fun hab hboth => ?_
    rw [SigEntry.beq_iff_eq, SigEntry.beq_iff_eq] at hboth
    exact hab (by rw [hboth.1, hboth.2])
  dsimp only [lookupBound]
  rw [List.find?_append, List.find?_append, find?_reverse_of_pairwise _ hpw]

/-! ### Generic chunk-list lemmas shared by `CompiledChunk` and `CompiledChunkTables` -/

section GenericChunkBounds

private theorem genChunks_bound_mem {α : Type _}
    (getFs : α → List Fn) (getBounds : α → List (Sym × Nat))
    (allFns : List α → List Fn) (allBounds : List α → List (Sym × Nat))
    (hfn_nil : allFns [] = []) (hfn_cons : ∀ c cs, allFns (c :: cs) = getFs c ++ allFns cs)
    (hb_cons : ∀ c cs, allBounds (c :: cs) = getBounds c ++ allBounds cs)
    (hnames : ∀ c, (getBounds c).map Prod.fst = (getFs c).map Fn.name)
    (hmem : ∀ c {nm}, nm ∈ (getFs c).map Fn.name →
      (nm, (lookupFnBound (getBounds c) nm).getD 0) ∈ getBounds c) :
    ∀ (chunks : List α) {nm : Sym}, nm ∈ (allFns chunks).map Fn.name →
      (nm, (lookupFnBound (allBounds chunks) nm).getD 0) ∈ allBounds chunks
  | [], _, h => by rw [hfn_nil] at h; nomatch h
  | c :: cs, nm, h => by
    rw [hfn_cons, List.map_append, List.mem_append] at h
    rw [hb_cons, List.mem_append]
    rcases h with hc | hcs
    · rw [lookupFnBound_append_left (hnames c ▸ hc)]; exact Or.inl (hmem c hc)
    · by_cases hm : nm ∈ (getBounds c).map Prod.fst
      · rw [lookupFnBound_append_left hm]; exact Or.inl (hmem c (hnames c ▸ hm))
      · rw [lookupFnBound_append_right hm]
        exact Or.inr (genChunks_bound_mem getFs getBounds allFns allBounds hfn_nil hfn_cons hb_cons
          hnames hmem cs hcs)

private theorem genChunks_bound_le {α : Type _}
    (getBounds : α → List (Sym × Nat)) (getMax : α → Nat)
    (allBounds : List α → List (Sym × Nat)) (allMax : List α → Nat)
    (hb_nil : allBounds [] = [])
    (hb_cons : ∀ c cs, allBounds (c :: cs) = getBounds c ++ allBounds cs)
    (hm_nil : allMax [] = 0) (hm_cons : ∀ c cs, allMax (c :: cs) = Nat.max (getMax c) (allMax cs))
    (hle : ∀ c nm, (lookupFnBound (getBounds c) nm).getD 0 ≤ getMax c) :
    ∀ (chunks : List α) (nm : Sym), (lookupFnBound (allBounds chunks) nm).getD 0 ≤ allMax chunks
  | [], _ => by rw [hb_nil, hm_nil]; exact Nat.le_refl 0
  | c :: cs, nm => by
    rw [hb_cons, hm_cons]
    by_cases hm : nm ∈ (getBounds c).map Prod.fst
    · rw [lookupFnBound_append_left hm]; exact Nat.le_trans (hle c nm) (Nat.le_max_left _ _)
    · rw [lookupFnBound_append_right hm]
      exact Nat.le_trans (genChunks_bound_le getBounds getMax allBounds allMax hb_nil hb_cons
        hm_nil hm_cons hle cs nm) (Nat.le_max_right _ _)

private theorem genMem_allFns {α : Type _} (getFs : α → List Fn) (allFns : List α → List Fn)
    (hfn_cons : ∀ c cs, allFns (c :: cs) = getFs c ++ allFns cs)
    {c : α} {nm : Sym} (hnm : nm ∈ (getFs c).map Fn.name) :
    ∀ {cs : List α}, c ∈ cs → nm ∈ (allFns cs).map Fn.name
  | [], h => nomatch h
  | _ :: _, h => by
    rw [hfn_cons, List.map_append, List.mem_append]
    exact (List.mem_cons.mp h).elim (fun e => Or.inl (e ▸ hnm))
      (fun hds => Or.inr (genMem_allFns getFs allFns hfn_cons hnm hds))

private theorem genChunks_bound_eq {α : Type _}
    (getFs : α → List Fn) (getBounds : α → List (Sym × Nat))
    (allFns : List α → List Fn) (allBounds : List α → List (Sym × Nat))
    (hfn_cons : ∀ c cs, allFns (c :: cs) = getFs c ++ allFns cs)
    (hb_cons : ∀ c cs, allBounds (c :: cs) = getBounds c ++ allBounds cs)
    (hnames : ∀ c, (getBounds c).map Prod.fst = (getFs c).map Fn.name) :
    ∀ (chunks : List α), ((allFns chunks).map Fn.name).Nodup →
      ∀ c ∈ chunks, ∀ {nm : Sym}, nm ∈ (getFs c).map Fn.name →
        (lookupFnBound (allBounds chunks) nm).getD 0 = (lookupFnBound (getBounds c) nm).getD 0
  | [], _, _, hc, _, _ => nomatch hc
  | c₀ :: cs, hnd, c, hc, nm, hnm => by
    rw [hfn_cons, List.map_append] at hnd
    have hnd_s := List.nodup_append.mp hnd
    rw [hb_cons]
    rcases List.mem_cons.mp hc with rfl | hcs
    · rw [lookupFnBound_append_left (hnames c ▸ hnm)]
    · have hnot0 : nm ∉ (getBounds c₀).map Prod.fst := by
        rw [hnames c₀]
        exact fun h0 => hnd_s.2.2 nm h0 nm (genMem_allFns getFs allFns hfn_cons hnm hcs) rfl
      rw [lookupFnBound_append_right hnot0]
      exact genChunks_bound_eq getFs getBounds allFns allBounds hfn_cons hb_cons hnames cs
        hnd_s.2.1 c hcs hnm

private theorem genChunks_compileAcc {I : Isa} {lt : LegalTarget} {α : Type _}
    {step : List (SigEntry × Nat) → Fn → I.Hints → Option (List I.Directive × Nat)}
    (hstep : ∀ {ext₁ ext₂ : List (SigEntry × Nat)} (f : Fn) (h : I.Hints) {cb},
      (∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) →
      step ext₁ f h = some cb → step ext₂ f h = some cb)
    (getExt : α → List (SigEntry × Nat)) (getFs : α → List Fn) (getHs : α → List I.Hints)
    (getCode : α → List I.Directive) (getBounds : α → List (Sym × Nat))
    (allFns : List α → List Fn) (allHs : List α → List I.Hints)
    (allCode : List α → List I.Directive) (allBounds : List α → List (Sym × Nat))
    (chkExt : List (SigEntry × Nat) → List α → Bool)
    (hnil : allFns [] = [] ∧ allHs [] = [] ∧ allCode [] = [] ∧ allBounds [] = [])
    (hcons : ∀ ext c cs, allFns (c :: cs) = getFs c ++ allFns cs ∧
      allHs (c :: cs) = getHs c ++ allHs cs ∧ allCode (c :: cs) = getCode c ++ allCode cs ∧
      allBounds (c :: cs) = getBounds c ++ allBounds cs ∧
      chkExt ext (c :: cs) = (checkExtCompat ext (getExt c) &&
        chkExt ((sigBoundsOf lt (getFs c) (getBounds c)).reverse ++ ext) cs))
    (hcm : ∀ c, compileAcc lt step (getExt c) (getFs c) (getHs c) = some (getCode c, getBounds c)) :
    ∀ {ext₀ : List (SigEntry × Nat)} (chunks : List α),
      chkExt ext₀ chunks = true → ((allFns chunks).map Fn.name).Nodup →
      compileAcc lt step ext₀ (allFns chunks) (allHs chunks) =
        some (allCode chunks, allBounds chunks)
  | _, [], _, _ => by rw [hnil.1, hnil.2.1, hnil.2.2.1, hnil.2.2.2]; rfl
  | ext₀, c :: cs, hchk, hnd => by
    obtain ⟨hfn, hhs, hcd, hbs, hce⟩ := hcons ext₀ c cs
    rw [hce, Bool.and_eq_true] at hchk
    rw [hfn, List.map_append] at hnd
    have hnd_s := List.nodup_append.mp hnd
    have hc_ext := compileAcc_mono hstep (checkExtCompat_lookupBound hchk.1) (hcm c)
    have hcs_ext := genChunks_compileAcc hstep getExt getFs getHs getCode getBounds allFns allHs
      allCode allBounds chkExt hnil hcons hcm cs hchk.2 hnd_s.2.1
    have hnames : ((sigBoundsOf lt (getFs c) (getBounds c)).map (fun p => p.1.1)).Nodup := by
      rw [sigBoundsOf_names]; exact hnd_s.1
    rw [hfn, hhs, hcd, hbs]
    exact compileAcc_append hstep hc_ext hcs_ext hnd_s.1
      fun g _ hg => by rw [lookupBound_reverse_append hnames g] at hg; exact hg

end GenericChunkBounds

@[expose] def checkChunksExt {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc : List (SigEntry × Nat)) : List (CompiledChunk T lt exits nX) → Bool
  | [] => true
  | c :: cs =>
    checkExtCompat acc c.extCallees && checkChunksExt (c.compiled.sigBounds.reverse ++ acc) cs

@[expose] def checkLinkList {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (CompiledChunk T lt exits nX)) : Bool :=
  let fnNames := (chunksFns chunks).map Fn.name
  let prog := chunksCode chunks ++ exits.map T.frame.label
  checkChunksExt ext₀ chunks && fnNames.all fnNameOk && exits.all fnNameOk &&
  stringsNodup (fnNames ++ exits) && L.progSmall prog

@[expose] def checkLinkListWithLabels {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (CompiledChunk T lt exits nX)) : Bool :=
  let fnNames := (chunksFns chunks).map Fn.name
  let prog := chunksCode chunks ++ exits.map T.frame.label
  checkChunksExt ext₀ chunks && stringsNodup (fnNames ++ exits) &&
  L.labelsNodup prog && L.progSmall prog

theorem checkLinkList_parts {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    {chunks : List (CompiledChunk T lt exits nX)} (h : checkLinkList L ext₀ chunks = true) :
    checkChunksExt ext₀ chunks = true ∧ ((chunksFns chunks).map Fn.name).all fnNameOk = true ∧
      exits.all fnNameOk = true ∧ ((chunksFns chunks).map Fn.name ++ exits).Nodup ∧
      L.progSmall (chunksCode chunks ++ exits.map T.frame.label) = true := by
  dsimp only [checkLinkList] at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, stringsNodup_nodup h.1.2, h.2⟩

theorem checkLinkListWithLabels_parts {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    {chunks : List (CompiledChunk T lt exits nX)}
    (h : checkLinkListWithLabels L ext₀ chunks = true) :
    checkChunksExt ext₀ chunks = true ∧ ((chunksFns chunks).map Fn.name ++ exits).Nodup ∧
      L.labelsNodup (chunksCode chunks ++ exits.map T.frame.label) = true ∧
      L.progSmall (chunksCode chunks ++ exits.map T.frame.label) = true := by
  dsimp only [checkLinkListWithLabels] at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, stringsNodup_nodup h.1.1.2, h.1.2, h.2⟩

theorem compileModule_chunks_eq {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    (chunks : List (CompiledChunk T lt exits nX))
    (hchk : checkChunksExt ext₀ chunks = true)
    (hnd : ((chunksFns chunks).map Fn.name).Nodup) :
    compileModule T.toIsa lt T.frame.raBytes ext₀ exits nX
      (chunksFns chunks) (chunksHints chunks) = .ok (chunksCode chunks, chunksBounds chunks) :=
  compileModule_iff_acc.mpr <|
    genChunks_compileAcc stepNoTables_mono (·.extCallees) (·.fs) (·.hints) (·.compiled.code)
      (·.compiled.bounds) chunksFns chunksHints chunksCode chunksBounds checkChunksExt
      ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun c => compileModule_iff_acc.mp c.compiled.compileModule_eq) chunks hchk hnd

theorem chunks_bound_mem {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (chunks : List (CompiledChunk T lt exits nX)) {nm : Sym}
    (h : nm ∈ (chunksFns chunks).map Fn.name) :
    (nm, (lookupFnBound (chunksBounds chunks) nm).getD 0) ∈ chunksBounds chunks :=
  genChunks_bound_mem (·.fs) (·.compiled.bounds) chunksFns chunksBounds rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun c => compileModule_bounds_names c.compiled.compileModule_eq)
    (fun c => c.compiled.bound_mem) chunks h

theorem chunks_bound_le {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (chunks : List (CompiledChunk T lt exits nX)) (nm : Sym) :
    (lookupFnBound (chunksBounds chunks) nm).getD 0 ≤ chunksMaxBound chunks :=
  genChunks_bound_le (·.compiled.bounds) (·.maxBound) chunksBounds chunksMaxBound rfl
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun c => c.compiled.bound_le) chunks nm

@[expose] def linkCompiledList {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa) {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunk T lt exits nX))
    (h : checkLinkList L ext₀ chunks = true) :
    Compiled T lt ext₀ exits nX (chunksFns chunks) (chunksHints chunks)
      (chunksMaxBound chunks) where
  code := chunksCode chunks
  bounds := chunksBounds chunks
  compileModule_eq := compileModule_chunks_eq chunks (checkLinkList_parts h).1
    (List.nodup_append.mp (checkLinkList_parts h).2.2.2.1).1
  compile_eq := compileWith_of_compileModule
    (compileModule_chunks_eq chunks (checkLinkList_parts h).1
      (List.nodup_append.mp (checkLinkList_parts h).2.2.2.1).1)
  bound_mem := chunks_bound_mem chunks
  bound_le := chunks_bound_le chunks
  host := L.layoutOf (chunksCode chunks ++ exits.map T.frame.label)
    (checkLinkList_parts h).2.2.2.2
  prog_host := L.prog_layoutOf _ _
  labelsUnique := by
    have hp := checkLinkList_parts h
    intro i j l hi hj; rw [L.prog_layoutOf _ hp.2.2.2.2] at hi hj
    exact compileModule_labelsUnique hcl
      (compileModule_chunks_eq chunks hp.1 (List.nodup_append.mp hp.2.2.2.1).1) hp.2.2.2.1
      (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.2.1, hp.2.2.1⟩) i j l hi hj

@[expose] def linkCompiledListWithLabels {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (CompiledChunk T lt exits nX))
    (h : checkLinkListWithLabels L ext₀ chunks = true) :
    Compiled T lt ext₀ exits nX (chunksFns chunks) (chunksHints chunks)
      (chunksMaxBound chunks) where
  code := chunksCode chunks
  bounds := chunksBounds chunks
  compileModule_eq := compileModule_chunks_eq chunks (checkLinkListWithLabels_parts h).1
    (List.nodup_append.mp (checkLinkListWithLabels_parts h).2.1).1
  compile_eq := compileWith_of_compileModule
    (compileModule_chunks_eq chunks (checkLinkListWithLabels_parts h).1
      (List.nodup_append.mp (checkLinkListWithLabels_parts h).2.1).1)
  bound_mem := chunks_bound_mem chunks
  bound_le := chunks_bound_le chunks
  host := L.layoutOf (chunksCode chunks ++ exits.map T.frame.label)
    (checkLinkListWithLabels_parts h).2.2.2
  prog_host := L.prog_layoutOf _ _
  labelsUnique := L.labelsUnique_layoutOf
    (checkLinkListWithLabels_parts h).2.2.2 (checkLinkListWithLabels_parts h).2.2.1

theorem linkCompiledList_bound {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {exits : List Sym} {nX : Nat}
    {ext₀ : List (SigEntry × Nat)} {chunks : List (CompiledChunk T lt exits nX)}
    (h : checkLinkList L ext₀ chunks = true) {c : CompiledChunk T lt exits nX}
    (hc : c ∈ chunks) {nm : Sym} (hnm : nm ∈ c.fs.map Fn.name) :
    (linkCompiledList L hcl ext₀ chunks h).bound nm = c.compiled.bound nm :=
  genChunks_bound_eq (α := CompiledChunk T lt exits nX) (·.fs) (·.compiled.bounds)
    chunksFns chunksBounds (fun _ _ => rfl) (fun _ _ => rfl)
    (fun c => compileModule_bounds_names c.compiled.compileModule_eq) chunks
    (List.nodup_append.mp (checkLinkList_parts h).2.2.2.1).1 c hc hnm

/-! ## 5. End-to-end `FnSpec` linking theorems over concatenated hosts -/

theorem linkCompiled_fnSpec {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa)
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs₁ : List Fn} {hints₁ : List T.toIsa.Hints} {maxB₁ : Nat}
    {fs₂ : List Fn} {hints₂ : List T.toIsa.Hints} {maxB₂ : Nat}
    (M₁ : Compiled T lt ext₀ exits nX fs₁ hints₁ maxB₁)
    (M₂ : Compiled T lt (M₁.sigBounds ++ ext₀) exits nX fs₂ hints₂ maxB₂)
    (hchk : checkLink L M₁ M₂ = true)
    (mod : Module) (hfs : mod.fns = fs₁ ++ fs₂) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec (linkCompiled L hcl M₁ M₂ hchk).host p.1.1
        (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined (linkCompiled L hcl M₁ M₂ hchk).host f.name ∧
      T.FnSpec (linkCompiled L hcl M₁ M₂ hchk).host f.name
        (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        ((linkCompiled L hcl M₁ M₂ hchk).bound f.name) nX :=
  let linked := linkCompiled L hcl M₁ M₂ hchk
  linked.fnSpec mod hfs linked.host Γ 0 linked.code_infix_host linked.labelsUnique
    hacyc hwf hsupp hwp hext hext_uniq (fun _ hg => linked.defined_exit_host hg) hf

theorem linkCompiledList_fnSpec {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa) {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunk T lt exits nX))
    (hchk : checkLinkList L ext₀ chunks = true)
    (mod : Module) (hfs : mod.fns = chunksFns chunks) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec (linkCompiledList L hcl ext₀ chunks hchk).host p.1.1
        (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined (linkCompiledList L hcl ext₀ chunks hchk).host f.name ∧
      T.FnSpec (linkCompiledList L hcl ext₀ chunks hchk).host f.name
        (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        ((linkCompiledList L hcl ext₀ chunks hchk).bound f.name) nX :=
  let linked := linkCompiledList L hcl ext₀ chunks hchk
  linked.fnSpec mod hfs linked.host Γ 0 linked.code_infix_host linked.labelsUnique
    hacyc hwf hsupp hwp hext hext_uniq (fun _ hg => linked.defined_exit_host hg) hf

/-! ## 6. Table-Aware (`*Tables`) `CompiledTables` & Multi-Chunk Linking (`IC-4a`) -/

private def stepTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (ext : List (SigEntry × Nat)) (f : Fn) (h : I.Hints) : Option (List I.Directive × Nat) :=
  let ef := f.earlyOpt
  if ef.body.supportsSourceTables lt then
    let mf := Fn.midFromEarlyWithTables lt h.crossData ef
    if checkTablesIn mf.tables tables then
      match Rega.lowerFn I h mf.ext mf mf.tables,
            checkAndBoundExtTables I raBytes exits nX ext h mf.ext mf.tables with
      | .ok c, some b => some (I.postPair c, b)
      | _, _ => none
    else none
  else none

private theorem compileModuleTablesAux_iff_acc {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} :
    ∀ {ext : List (SigEntry × Nat)} {fs : List Fn} {hs : List I.Hints} {cb},
      compileModuleTablesAux I lt raBytes ext exits nX tables fs hs = .ok cb ↔
        compileAcc lt (stepTables I lt raBytes exits nX tables) ext fs hs = some cb
  | _, [], [], _ => by simp [compileModuleTablesAux, compileAcc]
  | _, [], _ :: _, _ | _, _ :: _, [], _ => by simp [compileModuleTablesAux, compileAcc]
  | ext, f :: fs, h :: hs, cb => by
    dsimp only [compileModuleTablesAux, compileAcc, stepTables]
    cases hs' : f.earlyOpt.body.supportsSourceTables lt with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases ht : checkTablesIn _ tables with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        cases hl : Rega.lowerFn I h _ _ _ with
        | error _ => simp
        | ok c =>
          cases hc : checkAndBoundExtTables I raBytes exits nX ext h _ _ with
          | none => simp
          | some b =>
            dsimp only
            have hsig : (Fn.midFromEarlyWithTables lt h.crossData f.earlyOpt).sig =
                (f.mid lt).sig := rfl
            rw [hsig]
            have ih := fun {r} => @compileModuleTablesAux_iff_acc I lt raBytes exits nX tables
              (((f.mid lt).sig, b) :: ext) fs hs r
            cases hr : compileModuleTablesAux I lt raBytes (((f.mid lt).sig, b) :: ext) exits nX
                tables fs hs with
            | error _ =>
              have hnone : compileAcc lt (stepTables I lt raBytes exits nX tables)
                  (((f.mid lt).sig, b) :: ext) fs hs = none := by
                cases ha : compileAcc lt (stepTables I lt raBytes exits nX tables)
                    (((f.mid lt).sig, b) :: ext) fs hs with
                | none => rfl
                | some r => rw [ih.mpr ha] at hr; cases hr
              simp [hnone]
            | ok r => rcases r with ⟨cs, bs⟩; rw [ih.mp hr]; simp

private theorem checkAndBoundExtTables_mono_lookupBound {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {ext₁ ext₂ : List (SigEntry × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    {h : I.Hints} {ext : Rega.Ext} {fnTables : List CallTable} {b : Nat}
    (hc : checkAndBoundExtTables I raBytes exits nX ext₁ h ext fnTables = some b) :
    checkAndBoundExtTables I raBytes exits nX ext₂ h ext fnTables = some b := by
  dsimp only [checkAndBoundExtTables] at hc ⊢
  cases hcb : calleesBound (Rega.effFrame I h ext fnTables) raBytes ext₁ ext.callees with
  | none => simp [hcb] at hc
  | some _ => rw [hcb] at hc; rw [calleesBound_mono_lookupBound hmono hcb]; exact hc

private theorem stepTables_mono {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {t₁ t₂ : List CallTable} (htsub : ∀ t ∈ t₁, t ∈ t₂)
    {ext₁ ext₂ : List (SigEntry × Nat)} (f : Fn) (h : I.Hints) {cb}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    (hs : stepTables I lt raBytes exits nX t₁ ext₁ f h = some cb) :
    stepTables I lt raBytes exits nX t₂ ext₂ f h = some cb := by
  dsimp only [stepTables] at hs ⊢
  split at hs
  · rename_i hsup; simp only [hsup, ↓reduceIte]
    split at hs
    · rename_i ht; simp only [checkTablesIn_mono htsub ht, ↓reduceIte]
      split at hs
      · rename_i c b hl hc
        simp only [hl, checkAndBoundExtTables_mono_lookupBound hmono hc, hs]
      · cases hs
    · cases hs
  · cases hs

theorem compileWithTables_of_compileModuleTablesAux {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleTablesAux I lt raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) → compileWithTables I lt fs hints = .ok code
  | _, [], [], _, _, h => by dsimp only [compileModuleTablesAux] at h; cases h; rfl
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by
    dsimp only [compileModuleTablesAux] at h; cases h
  | _, f :: fs, hint :: _, _, _, h => by
    have hacc := compileModuleTablesAux_iff_acc.mp h
    dsimp only [compileAcc] at hacc
    split at hacc
    · rename_i c b hst
      split at hacc
      · rename_i cs bs hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at hacc; rcases hacc with ⟨rfl, rfl⟩
        dsimp only [stepTables] at hst
        split at hst
        · split at hst
          · split at hst
            · rename_i c0 _ hl _
              simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨rfl, _⟩
              have h1 : compileFnWithTables I lt hint f = .ok (I.postPair c0) := by
                dsimp only [compileFnWithTables, compileFnWithMidTables, Fn.midWithTables]; rw [hl]
              have h2 := compileWithTables_of_compileModuleTablesAux
                (compileModuleTablesAux_iff_acc.mpr hrest)
              dsimp only [compileWithTables] at h2; dsimp only [compileWithTables, compileList]
              simp [h1, h2]
            · cases hst
          · cases hst
        · cases hst
      · cases hacc
    · cases hacc

theorem compileModuleTables_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (htcl : EmitTableClean T.toIsa) {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints}
    {code : List T.Directive} {bounds : List (Sym × Nat)}
    (hcm : compileModuleTables T.toIsa lt raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds))
    (hnd : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j := by
  dsimp only [compileModuleTables] at hcm
  split at hcm
  · rename_i fnCode bs haux
    simp only [Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
    have hnd_fn := (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
    have hok_fn : fs.all (fun f => fnNameOk f.name) = true := by
      simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok; exact hok.1.1
    obtain ⟨hmem, huniq⟩ := compileListTables_code_labels hcl
      (fun h fn => Fn.midWithTables lt h.crossData fn) (fun _ _ => rfl)
      (compileWithTables_of_compileModuleTablesAux haux) hnd_fn hok_fn
    exact append_tables_exits_labelsUnique hcl htcl hmem huniq hnd hok
  · cases hcm

theorem compileModuleTablesAux_bounds_names {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} {extCallees : List (SigEntry × Nat)}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {bounds : List (Sym × Nat)}
    (h : compileModuleTablesAux I lt raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds)) : bounds.map Prod.fst = fs.map Fn.name :=
  compileAcc_bounds_names (compileModuleTablesAux_iff_acc.mp h)

theorem compileModuleTables_bounds_names {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {bounds : List (Sym × Nat)}
    (h : compileModuleTables I lt raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds)) : bounds.map Prod.fst = fs.map Fn.name := by
  dsimp only [compileModuleTables] at h
  split at h
  · rename_i haux; simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ compileModuleTablesAux_bounds_names haux
  · cases h

theorem checkCompileTablesResult_parts {D : Type} {label : Sym → D} {progSmall : List D → Bool}
    {res : Except String (List D × List (Sym × Nat))}
    {fnNames tableNames exits : List Sym} {maxBound : Nat}
    (h : checkCompileTablesResult label progSmall res fnNames tableNames exits maxBound = true) :
    res = .ok (extractCode res, extractBounds res) ∧ fnNames.all fnNameOk = true ∧
      tableNames.all fnNameOk = true ∧ exits.all fnNameOk = true ∧
      (fnNames ++ tableNames ++ exits).Nodup ∧
      progSmall (extractCode res ++ exits.map label) = true ∧
      (extractBounds res).all (fun p => Nat.ble p.2 maxBound) = true ∧
      fnNames.all (fun nm => (lookupFnBound (extractBounds res) nm).isSome) = true := by
  cases res with
  | error _ => dsimp only [checkCompileTablesResult] at h; cases h
  | ok cb =>
    rcases cb with ⟨c, b⟩; dsimp only [checkCompileTablesResult] at h
    simp only [Bool.and_eq_true] at h; unfold extractCode extractBounds
    exact ⟨rfl, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, stringsNodup_nodup h.1.1.1.2,
      h.1.1.2, h.1.2, h.2⟩

theorem checkTablesWithLabels_parts {D : Type} {label : Sym → D}
    {labelsNodup progSmall : List D → Bool} {res : Except String (List D × List (Sym × Nat))}
    {fnNames tableNames exits : List Sym} {maxBound : Nat}
    (h : checkCompileTablesResultWithLabels label labelsNodup progSmall res
      fnNames tableNames exits maxBound = true) :
    res = .ok (extractCode res, extractBounds res) ∧
      (fnNames ++ tableNames ++ exits).Nodup ∧
      labelsNodup (extractCode res ++ exits.map label) = true ∧
      progSmall (extractCode res ++ exits.map label) = true ∧
      (extractBounds res).all (fun p => Nat.ble p.2 maxBound) = true ∧
      fnNames.all (fun nm => (lookupFnBound (extractBounds res) nm).isSome) = true := by
  cases res with
  | error _ => dsimp only [checkCompileTablesResultWithLabels] at h; cases h
  | ok cb =>
    rcases cb with ⟨c, b⟩; dsimp only [checkCompileTablesResultWithLabels] at h
    simp only [Bool.and_eq_true] at h; unfold extractCode extractBounds
    exact ⟨rfl, stringsNodup_nodup h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

structure CompiledTables (T : Target) (lt : LegalTarget) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable) (fs : List Fn)
    (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) where
  code : List T.Directive
  bounds : List (Sym × Nat)
  compileModuleTables_eq :
    compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds)
  bound_mem : ∀ {nm : Sym}, nm ∈ fs.map Fn.name → (nm, (lookupFnBound bounds nm).getD 0) ∈ bounds
  bound_le : ∀ (nm : Sym), (lookupFnBound bounds nm).getD 0 ≤ maxBound
  host : T.mach.Host
  prog_host : T.mach.prog host = code ++ exits.map T.frame.label
  labelsUnique : T.LabelsUnique host

namespace CompiledTables

variable {T : Target} {lt : LegalTarget} {extCallees : List (SigEntry × Nat)}
  {exits : List Sym} {nX : Nat} {tables : List CallTable} {fs : List Fn}
  {hints : List T.toIsa.Hints} {maxBound : Nat}

@[expose] def bound (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    (nm : Sym) : Nat := (lookupFnBound M.bounds nm).getD 0

@[expose] def sigBounds (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound) :
    List (SigEntry × Nat) := sigBoundsOf lt fs M.bounds

theorem bound_mem_of_mem (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    {nm : Sym} (hnm : nm ∈ fs.map Fn.name) : (nm, M.bound nm) ∈ M.bounds := M.bound_mem hnm

theorem bound_le_max (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    (nm : Sym) : M.bound nm ≤ maxBound := M.bound_le nm

theorem code_infix_host (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound) :
    M.code.IsInfixAt (T.mach.prog M.host) 0 := by
  rw [M.prog_host]; exact ⟨exits.map T.frame.label, rfl⟩

theorem defined_exit_host (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    {g : Sym} (hg : g ∈ exits) : T.Defined M.host g := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  refine ⟨M.code.length + i, ?_⟩
  rw [M.prog_host, List.getElem?_append_right (by omega), List.getElem?_map]; simp [hi]

theorem supportsSourceTables
    (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound) :
    ∀ f ∈ fs, (f.earlyOpt).body.supportsSourceTables lt = true :=
  compileModuleTables_supportsSourceTables M.compileModuleTables_eq

theorem fnSpec [PostPairOkTables T]
    (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1 (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g) (htables : T.TablesOk h tables)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpec h f.name
      (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (M.bound f.name) nX := by
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compileTables_sound T h lt mod Γ extCallees exits nX tables hints M.code M.bounds k₀
      (hfs ▸ M.compileModuleTables_eq) hc hu hacyc hwf (hfs ▸ M.supportsSourceTables) hwp
      hext hext_uniq hexits htables (f.name, M.bound f.name)
      (M.bound_mem (hfs ▸ List.mem_map_of_mem hf))
  have hMnd : (mod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp (mod.namesNodup_of_checkNamesNodup
      ((Bool.and_eq_true _ _).mp hacyc).1)).1
  have heqf : f = f' := fn_eq_of_mem_fns hMnd hf hf' hnm
  subst heqf; exact ⟨hdef, hspec⟩

theorem fnSpec_host [PostPairOkTables T]
    (M : CompiledTables T lt [] exits nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (htables : T.TablesOk M.host tables) {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined M.host f.name ∧ T.FnSpec M.host f.name
      (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (M.bound f.name) nX :=
  M.fnSpec mod hfs M.host Γ 0 M.code_infix_host M.labelsUnique hacyc hwf hwp
    (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ hg => M.defined_exit_host hg) htables hf

theorem fnSpec_host_src [PostPairOkTables T]
    (M : CompiledTables T lt [] exits nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (htables : T.TablesOk M.host tables) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hbs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined M.host f.name ∧
      T.FnSpec M.host f.name (Γ f.name f.as f.rs) (M.bound f.name) nX := by
  obtain ⟨hdef, hspec⟩ := M.fnSpec_host mod hfs Γ hacyc hwf hwp htables hf
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit has hbs
    (List.mem_append_left _ (List.mem_map_of_mem hf)) hnoex hspec⟩

theorem fnSpec_noExit_id [PostPairOkTables T]
    (M : CompiledTables T lt [] [] nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (htables : T.TablesOk h tables) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined h f.name ∧ T.FnSpec h f.name (Γ f.name f.as f.rs) (M.bound f.name) nX := by
  obtain ⟨hdef, hspec⟩ := M.fnSpec mod hfs h Γ k₀ hc hu hacyc hwf hwp
    (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ h => nomatch h) htables hf
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem hf)) hnoex hspec⟩

end CompiledTables

@[expose] def checkCompileTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048) : Bool :=
  checkCompileTablesResult T.frame.label L.progSmall
    (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints)
    (fs.map Fn.name) (tables.map CallTable.name) exits maxBound

@[expose] def compileCheckedTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (htcl : EmitTableClean T.toIsa)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048)
    (h : checkCompileTables T L lt extCallees exits nX tables fs hints maxBound = true) :
    CompiledTables T lt extCallees exits nX tables fs hints maxBound where
  code := extractCode
    (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints)
  bounds := extractBounds
    (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints)
  compileModuleTables_eq := (checkCompileTablesResult_parts h).1
  bound_mem hnm := bound_mem_of_all (checkCompileTablesResult_parts h).1
    (checkCompileTablesResult_parts h).2.2.2.2.2.2.2 hnm
  bound_le := bound_le_of_all (checkCompileTablesResult_parts h).1
    (checkCompileTablesResult_parts h).2.2.2.2.2.2.1
  host := L.layoutOf
    (extractCode (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs
      hints) ++ exits.map T.frame.label)
    (checkCompileTablesResult_parts h).2.2.2.2.2.1
  prog_host := L.prog_layoutOf _ _
  labelsUnique := by
    have hp := checkCompileTablesResult_parts h
    intro i j l hi hj; rw [L.prog_layoutOf _ hp.2.2.2.2.2.1] at hi hj
    exact compileModuleTables_labelsUnique hcl htcl hp.1 hp.2.2.2.2.1
      (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨⟨hp.2.1, hp.2.2.1⟩, hp.2.2.2.1⟩)
      i j l hi hj

@[expose] def checkCompileTablesWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048) : Bool :=
  checkCompileTablesResultWithLabels T.frame.label L.labelsNodup L.progSmall
    (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints)
    (fs.map Fn.name) (tables.map CallTable.name) exits maxBound

@[expose] def compileCheckedTablesWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048)
    (h : checkCompileTablesWithLabels T L lt extCallees exits nX tables fs hints maxBound = true) :
    CompiledTables T lt extCallees exits nX tables fs hints maxBound where
  code := extractCode
    (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints)
  bounds := extractBounds
    (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints)
  compileModuleTables_eq := (checkTablesWithLabels_parts h).1
  bound_mem hnm := bound_mem_of_all (checkTablesWithLabels_parts h).1
    (checkTablesWithLabels_parts h).2.2.2.2.2 hnm
  bound_le := bound_le_of_all (checkTablesWithLabels_parts h).1
    (checkTablesWithLabels_parts h).2.2.2.2.1
  host := L.layoutOf
    (extractCode (compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables fs
      hints) ++ exits.map T.frame.label)
    (checkTablesWithLabels_parts h).2.2.2.1
  prog_host := L.prog_layoutOf _ _
  labelsUnique := L.labelsUnique_layoutOf (checkTablesWithLabels_parts h).2.2.2.1
    (checkTablesWithLabels_parts h).2.2.1

section CompiledTablesInit

variable {T : Target} {maxStack maxMem : Nat} (I : TargetInit T maxStack maxMem)
  {lt : LegalTarget} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
  {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}

theorem TargetInit.run_tables_fnSpec
    (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    {nm : Sym} {as bs : List Ty} {spec : Spec as bs} (hf : T.FnSpec M.host nm spec (M.bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post bs} {X : XPost}
    (hspec : spec args (bsMem.At 0x1000#64) Q X) {post : T.mach.State → Prop}
    (hpost : ∀ st, (T.mach.pc st = I.ra0 ∧ ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ Eq m' ⋆ T.Exit I.sp0 (M.bound nm) ⋆ Std.ExtHashMap.emp)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
        T.mach.pc st = T.mach.labelAddr M.host sym' ∧ T.ArgsIn xs (T.mach.data st)) → post st)
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host) post
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_fnSpec_of M.host M.bound maxBound M.bound_le_max hf bsMem args hbs hargs hspec hpost hbound

theorem TargetInit.run_tables_ret1_sep
    (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    {nm : Sym} {as : List Ty} {t : Ty} {spec : Spec as [t]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val t) (P : Mem 64 → Prop) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post [t]}
    (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m')
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ P ⋆ T.Exit I.sp0 (M.bound nm) ⋆ Std.ExtHashMap.emp))
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_sep_of M.host M.bound maxBound M.bound_le_max hf bsMem args v P hbs hargs hspec hQ
    hbound

theorem TargetInit.run_tables_ret1
    (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    {nm : Sym} {as : List Ty} {t : Ty} {spec : Spec as [t]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val t) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [t]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st))
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_of M.host M.bound maxBound M.bound_le_max hf bsMem args v hbs hargs hspec hQ hbound

theorem TargetInit.run_tables_ret1_i64
    (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_i64_of M.host M.bound maxBound M.bound_le_max hf bsMem args v hbs hargs hspec hQ hbound

theorem TargetInit.run_tables_ret1_sep_i64
    (M : CompiledTables T lt extCallees exits nX tables fs hints maxBound)
    {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (P : Mem 64 → Prop) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post [i64]}
    (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m')
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v ∧
        (T.mach.mem (T.mach.data st) =⋆ P ⋆ T.Exit I.sp0 (M.bound nm) ⋆ Std.ExtHashMap.emp))
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_sep_i64_of M.host M.bound maxBound M.bound_le_max hf bsMem args v P hbs hargs hspec
    hQ hbound

end CompiledTablesInit

/-! ### `compileModuleTablesAux` Monotonicity, Append, & `CompiledChunkTables` -/

theorem compileModuleTablesAux_mono {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {t₁ t₂ : List CallTable} (htsub : ∀ t ∈ t₁, t ∈ t₂)
    {ext₁ ext₂ : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
    {code : List I.Directive} {bounds : List (Sym × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    (h : compileModuleTablesAux I lt raBytes ext₁ exits nX t₁ fs hints = .ok (code, bounds)) :
    compileModuleTablesAux I lt raBytes ext₂ exits nX t₂ fs hints = .ok (code, bounds) :=
  compileModuleTablesAux_iff_acc.mpr
    (compileAcc_mono (stepTables_mono htsub) hmono (compileModuleTablesAux_iff_acc.mp h))

theorem compileModuleTablesAux_mono_lookupBound {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {ext₁ ext₂ : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
    {code : List I.Directive} {bounds : List (Sym × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    (h : compileModuleTablesAux I lt raBytes ext₁ exits nX tables fs hints = .ok (code, bounds)) :
    compileModuleTablesAux I lt raBytes ext₂ exits nX tables fs hints = .ok (code, bounds) :=
  compileModuleTablesAux_mono (fun _ ht => ht) hmono h

theorem compileModuleTablesAux_append {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {ext₀ ext₂ : List (SigEntry × Nat)} {fs₁ : List Fn} {hints₁ : List I.Hints}
    {fs₂ : List Fn} {hints₂ : List I.Hints} {code₁ code₂ : List I.Directive}
    {bounds₁ bounds₂ : List (Sym × Nat)}
    (h₁ : compileModuleTablesAux I lt raBytes ext₀ exits nX tables fs₁ hints₁ =
      .ok (code₁, bounds₁))
    (h₂ : compileModuleTablesAux I lt raBytes ext₂ exits nX tables fs₂ hints₂ =
      .ok (code₂, bounds₂))
    (hnd : (fs₁.map Fn.name).Nodup)
    (hsig : ∀ g bg, lookupBound ext₂ g = some bg →
      lookupBound (sigBoundsOf lt fs₁ bounds₁ ++ ext₀) g = some bg) :
    compileModuleTablesAux I lt raBytes ext₀ exits nX tables (fs₁ ++ fs₂) (hints₁ ++ hints₂) =
      .ok (code₁ ++ code₂, bounds₁ ++ bounds₂) :=
  compileModuleTablesAux_iff_acc.mpr (compileAcc_append (stepTables_mono (fun _ ht => ht))
    (compileModuleTablesAux_iff_acc.mp h₁) (compileModuleTablesAux_iff_acc.mp h₂) hnd hsig)

structure CompiledChunkTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (exits : List Sym) (nX : Nat) where
  extCallees : List (SigEntry × Nat)
  fs : List Fn
  hints : List T.toIsa.Hints
  maxBound : Nat
  code : List T.Directive
  bounds : List (Sym × Nat)
  compileAux_eq :
    compileModuleTablesAux T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds)
  bound_mem : ∀ {nm : Sym}, nm ∈ fs.map Fn.name → (nm, (lookupFnBound bounds nm).getD 0) ∈ bounds
  bound_le : ∀ (nm : Sym), (lookupFnBound bounds nm).getD 0 ≤ maxBound

namespace CompiledChunkTables

variable {T : Target} {lt : LegalTarget} {tables : List CallTable} {exits : List Sym} {nX : Nat}

@[expose] def bound (c : CompiledChunkTables T lt tables exits nX) (nm : Sym) : Nat :=
  (lookupFnBound c.bounds nm).getD 0

@[expose] def sigBounds (c : CompiledChunkTables T lt tables exits nX) : List (SigEntry × Nat) :=
  sigBoundsOf lt c.fs c.bounds

theorem supportsSourceTables (c : CompiledChunkTables T lt tables exits nX) :
    ∀ f ∈ c.fs, (f.earlyOpt).body.supportsSourceTables lt = true :=
  compileModuleTablesAux_supportsSourceTables c.compileAux_eq

@[expose] def weakenTables {tables' : List CallTable}
    (c : CompiledChunkTables T lt tables exits nX) (hsub : ∀ t ∈ tables, t ∈ tables') :
    CompiledChunkTables T lt tables' exits nX :=
  ⟨c.extCallees, c.fs, c.hints, c.maxBound, c.code, c.bounds,
    compileModuleTablesAux_mono hsub (fun _ _ h => h) c.compileAux_eq, c.bound_mem, c.bound_le⟩

end CompiledChunkTables

@[expose] def checkChunkTablesBounds (bounds : List (Sym × Nat)) (fnNames : List Sym)
    (maxBound : Nat) : Bool :=
  bounds.all (fun p => Nat.ble p.2 maxBound) &&
  fnNames.all (fun nm => (lookupFnBound bounds nm).isSome)

theorem checkChunkTablesBounds_parts {bounds : List (Sym × Nat)} {fnNames : List Sym}
    {maxBound : Nat} (h : checkChunkTablesBounds bounds fnNames maxBound = true) :
    bounds.all (fun p => Nat.ble p.2 maxBound) = true ∧
      fnNames.all (fun nm => (lookupFnBound bounds nm).isSome) = true :=
  Bool.and_eq_true _ _ |>.mp h

@[expose] def compileChunkTablesLit (T : Target) (lt : LegalTarget)
    (tables : List CallTable) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat)
    (code : List T.Directive) (bounds : List (Sym × Nat))
    (hcm : compileModuleTablesAux T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds))
    (hchk : checkChunkTablesBounds bounds (fs.map Fn.name) maxBound = true) :
    CompiledChunkTables T lt tables exits nX :=
  ⟨extCallees, fs, hints, maxBound, code, bounds, hcm,
    lit_bound_mem (code := code) (checkChunkTablesBounds_parts hchk).2,
    lit_bound_le (code := code) (checkChunkTablesBounds_parts hchk).1⟩

@[expose] def chunksCodeTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (CompiledChunkTables T lt tables exits nX) →
    List T.Directive
  | [] => [] | c :: cs => c.code ++ chunksCodeTables cs

@[expose] def chunksFnsTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (CompiledChunkTables T lt tables exits nX) → List Fn
  | [] => [] | c :: cs => c.fs ++ chunksFnsTables cs

@[expose] def chunksHintsTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (CompiledChunkTables T lt tables exits nX) →
    List T.toIsa.Hints
  | [] => [] | c :: cs => c.hints ++ chunksHintsTables cs

@[expose] def chunksBoundsTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (CompiledChunkTables T lt tables exits nX) →
    List (Sym × Nat)
  | [] => [] | c :: cs => c.bounds ++ chunksBoundsTables cs

@[expose] def chunksMaxBoundTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} : List (CompiledChunkTables T lt tables exits nX) → Nat
  | [] => 0 | c :: cs => Nat.max c.maxBound (chunksMaxBoundTables cs)

@[expose] def checkChunksExtTables {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (acc : List (SigEntry × Nat)) :
    List (CompiledChunkTables T lt tables exits nX) → Bool
  | [] => true
  | c :: cs =>
    checkExtCompat acc c.extCallees && checkChunksExtTables (c.sigBounds.reverse ++ acc) cs

@[expose] def checkLinkListTables {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (tables : List CallTable) {exits : List Sym} {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (chunks : List (CompiledChunkTables T lt tables exits nX)) : Bool :=
  let fnNames := (chunksFnsTables chunks).map Fn.name
  let tableNames := tables.map CallTable.name
  let prog := (chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label
  checkChunksExtTables ext₀ chunks && fnNames.all fnNameOk && tableNames.all fnNameOk &&
  exits.all fnNameOk && stringsNodup (fnNames ++ tableNames ++ exits) && L.progSmall prog

theorem checkLinkListTables_parts {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    {chunks : List (CompiledChunkTables T lt tables exits nX)}
    (h : checkLinkListTables L tables ext₀ chunks = true) :
    checkChunksExtTables ext₀ chunks = true ∧
      ((chunksFnsTables chunks).map Fn.name).all fnNameOk = true ∧
      (tables.map CallTable.name).all fnNameOk = true ∧ exits.all fnNameOk = true ∧
      ((chunksFnsTables chunks).map Fn.name ++ tables.map CallTable.name ++ exits).Nodup ∧
      L.progSmall ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++
        exits.map T.frame.label) = true := by
  dsimp only [checkLinkListTables] at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, stringsNodup_nodup h.1.2, h.2⟩

theorem compileModuleTablesAux_chunks_eq {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    (chunks : List (CompiledChunkTables T lt tables exits nX))
    (hchk : checkChunksExtTables ext₀ chunks = true)
    (hnd : ((chunksFnsTables chunks).map Fn.name).Nodup) :
    compileModuleTablesAux T.toIsa lt T.frame.raBytes ext₀ exits nX tables
      (chunksFnsTables chunks) (chunksHintsTables chunks) =
      .ok (chunksCodeTables chunks, chunksBoundsTables chunks) :=
  compileModuleTablesAux_iff_acc.mpr <|
    genChunks_compileAcc (stepTables_mono (fun _ ht => ht)) (·.extCallees) (·.fs) (·.hints)
      (·.code) (·.bounds) chunksFnsTables chunksHintsTables chunksCodeTables chunksBoundsTables
      checkChunksExtTables ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun c => compileModuleTablesAux_iff_acc.mp c.compileAux_eq) chunks hchk hnd

theorem compileModuleTables_chunks_eq {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    (chunks : List (CompiledChunkTables T lt tables exits nX))
    (hchk : checkChunksExtTables ext₀ chunks = true)
    (hnd : ((chunksFnsTables chunks).map Fn.name).Nodup) :
    compileModuleTables T.toIsa lt T.frame.raBytes ext₀ exits nX tables
      (chunksFnsTables chunks) (chunksHintsTables chunks) =
      .ok (chunksCodeTables chunks ++ emitTables T.toIsa tables, chunksBoundsTables chunks) := by
  dsimp only [compileModuleTables]; rw [compileModuleTablesAux_chunks_eq chunks hchk hnd]

theorem chunksTables_bound_mem {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (chunks : List (CompiledChunkTables T lt tables exits nX))
    {nm : Sym} (h : nm ∈ (chunksFnsTables chunks).map Fn.name) :
    (nm, (lookupFnBound (chunksBoundsTables chunks) nm).getD 0) ∈ chunksBoundsTables chunks :=
  genChunks_bound_mem (·.fs) (·.bounds) chunksFnsTables chunksBoundsTables rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun c => compileModuleTablesAux_bounds_names c.compileAux_eq)
    (fun c => c.bound_mem) chunks h

theorem chunksTables_bound_le {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (chunks : List (CompiledChunkTables T lt tables exits nX))
    (nm : Sym) :
    (lookupFnBound (chunksBoundsTables chunks) nm).getD 0 ≤ chunksMaxBoundTables chunks :=
  genChunks_bound_le (·.bounds) (·.maxBound) chunksBoundsTables chunksMaxBoundTables rfl
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun c => c.bound_le) chunks nm

@[expose] def linkCompiledListTablesOfUnique {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunkTables T lt tables exits nX))
    (h : checkLinkListTables L tables ext₀ chunks = true)
    (hu : T.LabelsUnique (L.layoutOf
      ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)
      (checkLinkListTables_parts h).2.2.2.2.2)) :
    CompiledTables T lt ext₀ exits nX tables (chunksFnsTables chunks) (chunksHintsTables chunks)
      (chunksMaxBoundTables chunks) where
  code := chunksCodeTables chunks ++ emitTables T.toIsa tables
  bounds := chunksBoundsTables chunks
  compileModuleTables_eq := compileModuleTables_chunks_eq chunks (checkLinkListTables_parts h).1
    (List.nodup_append.mp (List.nodup_append.mp
      (checkLinkListTables_parts h).2.2.2.2.1).1).1
  bound_mem := chunksTables_bound_mem chunks
  bound_le := chunksTables_bound_le chunks
  host := L.layoutOf
    ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)
    (checkLinkListTables_parts h).2.2.2.2.2
  prog_host := L.prog_layoutOf _ _
  labelsUnique := hu

theorem linkCompiledListTables_labelsUnique {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa) (htcl : EmitTableClean T.toIsa)
    {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunkTables T lt tables exits nX))
    (h : checkLinkListTables L tables ext₀ chunks = true) :
    T.LabelsUnique (L.layoutOf
      ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)
      (checkLinkListTables_parts h).2.2.2.2.2) := by
  have hp := checkLinkListTables_parts h
  intro i j l hi hj; rw [L.prog_layoutOf _ hp.2.2.2.2.2] at hi hj
  exact compileModuleTables_labelsUnique hcl htcl
    (compileModuleTables_chunks_eq chunks hp.1
      (List.nodup_append.mp (List.nodup_append.mp hp.2.2.2.2.1).1).1) hp.2.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨⟨hp.2.1, hp.2.2.1⟩, hp.2.2.2.1⟩)
    i j l hi hj

theorem linkCompiledListTables_nil_labelsUnique {T : Target} (L : TargetLayout T)
    {lt : LegalTarget} (hcl : Rega.LabelClean T.toIsa) {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunkTables T lt [] exits nX))
    (h : checkLinkListTables L [] ext₀ chunks = true) :
    T.LabelsUnique (L.layoutOf
      ((chunksCodeTables chunks ++ emitTables T.toIsa []) ++ exits.map T.frame.label)
      (checkLinkListTables_parts h).2.2.2.2.2) := by
  have hp := checkLinkListTables_parts h
  have hnd1 := List.nodup_append.mp hp.2.2.2.2.1
  have hnd_fn := (List.nodup_append.mp hnd1.1).1
  obtain ⟨hmem, huniq⟩ := compileListTables_code_labels hcl
    (fun h fn => Fn.midWithTables lt h.crossData fn) (fun _ _ => rfl)
    (compileWithTables_of_compileModuleTablesAux
      (compileModuleTablesAux_chunks_eq chunks hp.1 hnd_fn)) hnd_fn
    (by simpa [List.all_map, Function.comp_def] using hp.2.1)
  intro i j l hi hj
  rw [L.prog_layoutOf _ hp.2.2.2.2.2] at hi hj
  dsimp only [emitTables] at hi hj; rw [List.flatMap_nil, List.append_nil] at hi hj
  refine append_label_unique T.frame.label huniq
    (fun i j l hi hj => nodup_getElem?_inj hnd1.2.1 (exits_label_getElem? hcl hi)
      (exits_label_getElem? hcl hj))
    (fun i₁ k₂ l hi₁ hk₂ => ?_) i j l hi hj
  have hmemE := List.mem_of_getElem? (exits_label_getElem? hcl hk₂)
  obtain ⟨f, hf, rfl | ⟨_, hl_eq⟩⟩ := hmem i₁ l hi₁
  · exact hnd1.2.2 f.name (List.mem_append_left _ (List.mem_map_of_mem hf)) f.name hmemE rfl
  · exact lname_ne_cross (List.all_eq_true.mp hp.2.2.2.1 l hmemE) hl_eq.symm

@[expose] def linkCompiledListTables {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa) (htcl : EmitTableClean T.toIsa)
    {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunkTables T lt tables exits nX))
    (h : checkLinkListTables L tables ext₀ chunks = true) :
    CompiledTables T lt ext₀ exits nX tables (chunksFnsTables chunks) (chunksHintsTables chunks)
      (chunksMaxBoundTables chunks) :=
  linkCompiledListTablesOfUnique L ext₀ chunks h
    (linkCompiledListTables_labelsUnique L hcl htcl ext₀ chunks h)

theorem linkCompiledListTables_bound {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat}
    {ext₀ : List (SigEntry × Nat)} {chunks : List (CompiledChunkTables T lt tables exits nX)}
    (h : checkLinkListTables L tables ext₀ chunks = true)
    (hu : T.LabelsUnique (L.layoutOf
      ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)
      (checkLinkListTables_parts h).2.2.2.2.2))
    {c : CompiledChunkTables T lt tables exits nX} (hc : c ∈ chunks)
    {nm : Sym} (hnm : nm ∈ c.fs.map Fn.name) :
    (linkCompiledListTablesOfUnique L ext₀ chunks h hu).bound nm = c.bound nm :=
  genChunks_bound_eq (α := CompiledChunkTables T lt tables exits nX) (·.fs) (·.bounds)
    chunksFnsTables chunksBoundsTables (fun _ _ => rfl) (fun _ _ => rfl)
    (fun c => compileModuleTablesAux_bounds_names c.compileAux_eq) chunks
    (List.nodup_append.mp (List.nodup_append.mp
      (checkLinkListTables_parts h).2.2.2.2.1).1).1 c hc hnm

theorem linkCompiledListTables_fnSpec {T : Target} [PostPairOkTables T] {L : TargetLayout T}
    {lt : LegalTarget} {tables : List CallTable} {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunkTables T lt tables exits nX))
    (hchk : checkLinkListTables L tables ext₀ chunks = true)
    (hu : T.LabelsUnique (L.layoutOf
      ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)
      (checkLinkListTables_parts hchk).2.2.2.2.2))
    (mod : Module) (hfs : mod.fns = chunksFnsTables chunks) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec (linkCompiledListTablesOfUnique L ext₀ chunks hchk hu).host p.1.1
        (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    (htables : T.TablesOk (linkCompiledListTablesOfUnique L ext₀ chunks hchk hu).host tables)
    {f : Fn} (hf : f ∈ mod.fns) :
    let linked := linkCompiledListTablesOfUnique L ext₀ chunks hchk hu
    T.Defined linked.host f.name ∧
      T.FnSpec linked.host f.name
        (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
        (linked.bound f.name) nX :=
  let linked := linkCompiledListTablesOfUnique L ext₀ chunks hchk hu
  linked.fnSpec mod hfs linked.host Γ 0 linked.code_infix_host linked.labelsUnique
    hacyc hwf hwp hext hext_uniq (fun _ hg => linked.defined_exit_host hg) htables hf

end LeanQbe.T
