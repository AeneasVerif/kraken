module

public import LeanQbe.T.MainLink

/-!
# Core `LinkedCert` Data & Kernel-Reducible Shape Interface (`MainCertCore`)

Pure, `Lean`-meta-free core definitions and structural slice/chunk composition lemmas for
`LinkedCert` and `LinkedCertTables`. Proof bodies stay opaque in `.olean.private`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. O(#chunks) list-slicing, `supportsSource`, `LegalSigAll`, & stack-bound helpers -/

theorem drop_take_append_drop {α : Type _} (l : List α) (s k : Nat) :
    (l.drop s).take k ++ l.drop (s + k) = l.drop s := by
  rw [show l.drop (s + k) = (l.drop s).drop k by rw [List.drop_drop, Nat.add_comm],
    List.take_append_drop]

theorem slice_cons_eq {α : Type _} {l rest : List α} {s k : Nat}
    (h : l.drop (s + k) = rest) : l.drop s = (l.drop s).take k ++ rest := by
  rw [← h, drop_take_append_drop]

theorem slice_last_eq {α : Type _} (l : List α) (s : Nat) :
    l.drop s = l.drop s ++ [] := (List.append_nil _).symm

@[expose] def checkSupportsChunk (lt : LegalTarget) (fs : List Fn) : Bool :=
  fs.all (fun f => (f.earlyOpt).body.supportsSource lt)

theorem supportsAll_nil {lt : LegalTarget} :
    ∀ f ∈ ([] : List Fn), (f.earlyOpt).body.supportsSource lt = true := fun _ h => nomatch h

theorem supportsAll_of_all {lt : LegalTarget} {fs : List Fn}
    (h : checkSupportsChunk lt fs = true) :
    ∀ f ∈ fs, (f.earlyOpt).body.supportsSource lt = true := fun f hf => List.all_eq_true.mp h f hf

theorem supportsAll_append {lt : LegalTarget} {fs₁ fs₂ : List Fn}
    (h₁ : checkSupportsChunk lt fs₁ = true)
    (h₂ : ∀ f ∈ fs₂, (f.earlyOpt).body.supportsSource lt = true) :
    ∀ f ∈ fs₁ ++ fs₂, (f.earlyOpt).body.supportsSource lt = true := fun f hf =>
  (List.mem_append.mp hf).elim (List.all_eq_true.mp h₁ f) (h₂ f)

theorem supportsAll_append_pred {lt : LegalTarget} {fs₁ fs₂ : List Fn}
    (h₁ : ∀ f ∈ fs₁, (f.earlyOpt).body.supportsSource lt = true)
    (h₂ : ∀ f ∈ fs₂, (f.earlyOpt).body.supportsSource lt = true) :
    ∀ f ∈ fs₁ ++ fs₂, (f.earlyOpt).body.supportsSource lt = true := fun f hf =>
  (List.mem_append.mp hf).elim (h₁ f) (h₂ f)

theorem supportsAll_of_eq {lt : LegalTarget} {fs₁ fs₂ : List Fn} (heq : fs₁ = fs₂)
    (h : ∀ f ∈ fs₂, (f.earlyOpt).body.supportsSource lt = true) :
    ∀ f ∈ fs₁, (f.earlyOpt).body.supportsSource lt = true := heq ▸ h

theorem supportsAll_of_chunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (CompiledChunk T lt exits nX)),
      ∀ f ∈ chunksFns cs, (f.earlyOpt).body.supportsSource lt = true
  | [], _, hf => nomatch hf
  | c :: cs, f, hf =>
    (List.mem_append.mp hf).elim (c.compiled.supportsSource f) (supportsAll_of_chunks cs f)

@[expose] def LegalSigAll (lt : LegalTarget) (fs : List Fn) : Prop :=
  ∀ f ∈ fs, lt.legalSig f.as = f.as ∧ lt.legalSig f.rs = f.rs

@[expose] def checkLegalSigAll (lt : LegalTarget) (fs : List Fn) : Bool :=
  fs.all (fun f => (lt.legalSig f.as == f.as) && (lt.legalSig f.rs == f.rs))

theorem legalSigAll_of_check {lt : LegalTarget} {fs : List Fn}
    (h : checkLegalSigAll lt fs = true) : LegalSigAll lt fs := fun f hf => by
  have h' := List.all_eq_true.mp h f hf
  rwa [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h'

theorem chunksMaxBound_nil {T : Target} {lt : LegalTarget} {exits : List Sym} {nX B : Nat} :
    chunksMaxBound ([] : List (CompiledChunk T lt exits nX)) ≤ B := Nat.zero_le B

theorem chunksMaxBound_cons {T : Target} {lt : LegalTarget} {exits : List Sym} {nX B : Nat}
    {c : CompiledChunk T lt exits nX} {cs : List (CompiledChunk T lt exits nX)}
    (hc : c.maxBound ≤ B) (hcs : chunksMaxBound cs ≤ B) :
    chunksMaxBound (c :: cs) ≤ B := Nat.max_le.mpr ⟨hc, hcs⟩

theorem chunksFns_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksFns (cs₁ ++ cs₂) = chunksFns cs₁ ++ chunksFns cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.fs ++ chunksFns (cs₁ ++ cs₂) = (c.fs ++ chunksFns cs₁) ++ chunksFns cs₂
    rw [chunksFns_append cs₁ cs₂, List.append_assoc]

theorem chunksMaxBound_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksMaxBound (cs₁ ++ cs₂) = Nat.max (chunksMaxBound cs₁) (chunksMaxBound cs₂)
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show Nat.max c.maxBound (chunksMaxBound (cs₁ ++ cs₂)) =
      Nat.max (Nat.max c.maxBound (chunksMaxBound cs₁)) (chunksMaxBound cs₂)
    rw [chunksMaxBound_append cs₁ cs₂]
    exact (Nat.max_assoc c.maxBound (chunksMaxBound cs₁) (chunksMaxBound cs₂)).symm

theorem chunksMaxBound_append_le {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {maxB₁ maxB₂ : Nat} {cs₁ cs₂ : List (CompiledChunk T lt exits nX)}
    (h₁ : chunksMaxBound cs₁ ≤ maxB₁) (h₂ : chunksMaxBound cs₂ ≤ maxB₂) :
    chunksMaxBound (cs₁ ++ cs₂) ≤ Nat.max maxB₁ maxB₂ := by
  rw [chunksMaxBound_append]
  exact Nat.max_le.mpr
    ⟨Nat.le_trans h₁ (Nat.le_max_left _ _), Nat.le_trans h₂ (Nat.le_max_right _ _)⟩

theorem linkedCert_fns_eq_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {mod₁ mod₂ mod : Module} {cs₁ cs₂ : List (CompiledChunk T lt exits nX)}
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (h₁ : mod₁.fns = chunksFns cs₁) (h₂ : mod₂.fns = chunksFns cs₂) :
    mod.fns = chunksFns (cs₁ ++ cs₂) := by
  rw [hmod, h₁, h₂, chunksFns_append]

theorem bound_mem_of_getElem {bs : List (Sym × Nat)} {i : Nat} (hi : i < bs.length) :
    bs[i] ∈ bs := List.getElem_mem hi

theorem lookupFnBound_of_mem_nodup {bs : List (Sym × Nat)} {nm : Sym} {b : Nat}
    (hnd : (bs.map Prod.fst).Nodup) (hmem : (nm, b) ∈ bs) :
    lookupFnBound bs nm = some b := by
  induction bs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd; dsimp only [lookupFnBound, List.find?]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [beq_self_eq_true]; rfl
    · have hne : (hd.1 == nm) = false := beq_false_of_ne fun e =>
        hnd.1 (by cases e; exact List.mem_map.mpr ⟨(hd.1, b), hmem', rfl⟩)
      rw [hne]; exact ih hnd.2 hmem'

theorem lookupFnBound_getElem_nodup {bs : List (Sym × Nat)} (hnd : (bs.map Prod.fst).Nodup)
    {i : Nat} (hi : i < bs.length) :
    lookupFnBound bs bs[i].1 = some bs[i].2 :=
  lookupFnBound_of_mem_nodup hnd (List.getElem_mem hi)

theorem mem_of_take_drop {α : Type _} {l : List α} {s k i : Nat} (hi : i < k)
    (hbound : s + i < l.length) : l[s + i] ∈ (l.drop s).take k := by
  have hlt : s + i - s < ((l.drop s).take k).length := by
    rw [List.length_take, List.length_drop]; omega
  have h_idx : ((l.drop s).take k)[s + i - s]'hlt = l[s + i] := by
    rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  rw [← h_idx]; exact List.getElem_mem hlt

theorem mem_of_chunksFns {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {cs : List (CompiledChunk T lt exits nX)} {c : CompiledChunk T lt exits nX}
    (hc : c ∈ cs) {f : Fn} (hf : f ∈ c.fs) : f ∈ chunksFns cs := by
  induction cs with
  | nil => nomatch hc
  | cons _ _ ih =>
    exact (List.mem_cons.mp hc).elim (fun e => List.mem_append_left _ (e ▸ hf))
      (fun h => List.mem_append_right _ (ih h))

private theorem bounds_length_of_names {bs : List (Sym × Nat)} {fns : List Fn}
    (hnames : bs.map Prod.fst = fns.map Fn.name) : bs.length = fns.length := by
  have h := congrArg List.length hnames; rwa [List.length_map, List.length_map] at h

private theorem bounds_getElem_fst_of_names {bs : List (Sym × Nat)} {fns : List Fn}
    (hnames : bs.map Prod.fst = fns.map Fn.name) {i : Nat} (hi : i < fns.length) :
    (bs[i]'(by rw [bounds_length_of_names hnames]; exact hi)).1 = fns[i].name := by
  have hi_b : i < bs.length := by rw [bounds_length_of_names hnames]; exact hi
  have h := congrArg (fun (l : List Sym) => l[i]?) hnames
  rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi_b),
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hi),
      List.getElem_map, List.getElem_map] at h
  exact Option.some.inj h

private theorem bound_at_idx_of_lookup {bs : List (Sym × Nat)}
    (hnd : (bs.map Prod.fst).Nodup) {i : Nat} (hi : i < bs.length) :
    (lookupFnBound bs bs[i].1).getD 0 = bs[i].2 := by
  rw [lookupFnBound_getElem_nodup hnd hi]; rfl

/-! ## 2. `LinkedCert`: chunked literal-backed module compilation certificate -/

structure LinkedCert (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (mod : Module)
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) where
  chunks : List (CompiledChunk T lt exits nX)
  linkCheck : checkLinkList L ext₀ chunks = true
  fns_eq : mod.fns = chunksFns chunks
  supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true
  maxBound_le : chunksMaxBound chunks ≤ maxBound

namespace LinkedCert

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

@[expose] noncomputable def compiled (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    Compiled T lt ext₀ exits nX (chunksFns cert.chunks)
      (chunksHints cert.chunks) (chunksMaxBound cert.chunks) :=
  linkCompiledList L hcl ext₀ cert.chunks cert.linkCheck

@[expose] noncomputable def host (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    T.mach.Host := cert.compiled.host
@[expose] noncomputable def code (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    List T.Directive := cert.compiled.code
@[expose] noncomputable def bounds (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    List (Sym × Nat) := cert.compiled.bounds
@[expose] noncomputable def bound (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (nm : Sym) : Nat := cert.compiled.bound nm

theorem bounds_names (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    cert.bounds.map Prod.fst = mod.fns.map Fn.name := by
  rw [show cert.bounds = cert.compiled.bounds from rfl,
    compileModule_bounds_names cert.compiled.compileModule_eq,
    congrArg (List.map Fn.name) cert.fns_eq.symm]

theorem bounds_nodup (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (hnd : (mod.fns.map Fn.name).Nodup) : (cert.bounds.map Prod.fst).Nodup :=
  cert.bounds_names ▸ hnd

theorem bounds_length (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    cert.bounds.length = mod.fns.length := bounds_length_of_names cert.bounds_names

theorem bounds_getElem_fst (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    {i : Nat} (hi : i < mod.fns.length) :
    (cert.bounds[i]'(by rw [cert.bounds_length]; exact hi)).1 = mod.fns[i].name :=
  bounds_getElem_fst_of_names cert.bounds_names hi

theorem bound_at_idx (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (hnd : (cert.bounds.map Prod.fst).Nodup) {i : Nat} (hi : i < cert.bounds.length) :
    cert.bound cert.bounds[i].1 = cert.bounds[i].2 :=
  bound_at_idx_of_lookup hnd hi

theorem bound_at_fn_idx (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (hnd : (mod.fns.map Fn.name).Nodup) {i : Nat} (hi : i < mod.fns.length) :
    cert.bound mod.fns[i].name = (cert.bounds[i]'(by rw [cert.bounds_length]; exact hi)).2 := by
  have h_idx := cert.bound_at_idx (cert.bounds_nodup hnd) (by rw [cert.bounds_length]; exact hi)
  rwa [cert.bounds_getElem_fst hi] at h_idx

@[expose] def numChunks (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) : Nat :=
  cert.chunks.length

@[expose] noncomputable def append {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat}
    (c₁ : LinkedCert T L lt hcl mod₁ ext₀ exits nX maxB₁)
    (c₂ : LinkedCert T L lt hcl mod₂ ext₂ exits nX maxB₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkList L ext₀ (c₁.chunks ++ c₂.chunks) = true) :
    LinkedCert T L lt hcl mod ext₀ exits nX (Nat.max maxB₁ maxB₂) where
  chunks := c₁.chunks ++ c₂.chunks; linkCheck := hchk
  fns_eq := linkedCert_fns_eq_append hmod c₁.fns_eq c₂.fns_eq
  supportsAll := supportsAll_of_eq hmod (supportsAll_append_pred c₁.supportsAll c₂.supportsAll)
  maxBound_le := chunksMaxBound_append_le c₁.maxBound_le c₂.maxBound_le

end LinkedCert

/-! ## 3. Zero-Recompilation `weakenNoExit` & `weakenExits` Combinators -/

private theorem checkAndBoundExt_weaken (I : Isa) (raBytes : Nat)
    {exits exits' : List Sym} {nX nX' : Nat} (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (bounds : List (SigEntry × Nat)) (hHint : I.Hints) (ext : Rega.Ext) {n : Nat}
    (h : checkAndBoundExt I raBytes exits nX bounds hHint ext = some n) :
    checkAndBoundExt I raBytes exits' nX' bounds hHint ext = some n := by
  unfold checkAndBoundExt at h ⊢
  split at h; · contradiction
  dsimp only at h ⊢; split at h
  · rename_i hAll
    simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hAll
    have hAll' : (ext.exits.all fun g => exits'.contains g) = true := by
      simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact fun g hg => (hm g (hAll g hg)).1
    simp only [hAll', ↓reduceIte]
    cases hex : ext.exits with
    | nil => simpa [hex] using h
    | cons g _ =>
      have hnX := (hm g (hAll g (by simp [hex]))).2
      simpa [hex, ← hnX] using h
  · contradiction

theorem compileModule_weaken (isa : Isa) (lt : LegalTarget) (raBytes : Nat)
    {exits exits' : List Sym} {nX nX' : Nat} (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    ∀ (extCallees : List (SigEntry × Nat)) (fs : List Fn) (hints : List isa.Hints)
      (code : List isa.Directive) (bounds : List (Sym × Nat)),
      compileModule isa lt raBytes extCallees exits nX fs hints = .ok (code, bounds) →
      compileModule isa lt raBytes extCallees exits' nX' fs hints = .ok (code, bounds)
  | _, [], [], _, _, h => h
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by simp [compileModule] at h
  | extCallees, f :: fs, h0 :: hs, _, _, h => by
    dsimp only [compileModule] at h ⊢
    cases hsupp : f.earlyOpt.body.supportsSource lt
    · simp [hsupp] at h
    · simp only [hsupp, ↓reduceIte] at h ⊢
      cases hlow : Rega.lowerFn isa h0 (Fn.midFromEarlyWith lt h0.crossData f.earlyOpt).ext
          (Fn.midFromEarlyWith lt h0.crossData f.earlyOpt)
      · simp [hlow] at h
      · simp only [hlow] at h ⊢
        cases hcb : checkAndBoundExt isa raBytes exits nX extCallees h0
            (Fn.midFromEarlyWith lt h0.crossData f.earlyOpt).ext
        · simp [hcb] at h
        · rename_i b
          simp only [hcb, checkAndBoundExt_weaken isa raBytes hm extCallees h0 _ hcb] at h ⊢
          cases hrest : compileModule isa lt raBytes
              (((Fn.midFromEarlyWith lt h0.crossData f.earlyOpt).sig, b) :: extCallees)
              exits nX fs hs
          · simp [hrest] at h
          · rename_i res; simp only [hrest] at h
            simpa [compileModule_weaken isa lt raBytes hm _ fs hs res.1 res.2 hrest] using h

theorem weaken_nil_hm {exits' : List Sym} {nX nX' : Nat} :
    ∀ s ∈ ([] : List Sym), s ∈ exits' ∧ nX = nX' := fun _ h => nomatch h

theorem compileModule_of_exits_nil (isa : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (nX : Nat)
    (fs : List Fn) (hints : List isa.Hints) (code : List isa.Directive)
    (bounds : List (Sym × Nat))
    (h : compileModule isa lt raBytes extCallees [] nX fs hints = .ok (code, bounds))
    (exits' : List Sym) (nX' : Nat) :
    compileModule isa lt raBytes extCallees exits' nX' fs hints = .ok (code, bounds) :=
  compileModule_weaken isa lt raBytes weaken_nil_hm extCallees fs hints code bounds h

theorem compileModule_mono_exits (isa : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits exits' : List Sym) (nX : Nat)
    (hsub : ∀ s ∈ exits, s ∈ exits')
    (fs : List Fn) (hints : List isa.Hints) (code : List isa.Directive)
    (bounds : List (Sym × Nat))
    (h : compileModule isa lt raBytes extCallees exits nX fs hints = .ok (code, bounds)) :
    compileModule isa lt raBytes extCallees exits' nX fs hints = .ok (code, bounds) :=
  compileModule_weaken isa lt raBytes (fun s hs => ⟨hsub s hs, rfl⟩)
    extCallees fs hints code bounds h

@[expose] def checkWeakenExitsChunk {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} (L : TargetLayout T) (exits' : List Sym)
    (ch : CompiledChunk T lt exits nX) : Bool :=
  L.progSmall (ch.compiled.code ++ exits'.map T.frame.label) &&
  (ch.fs.map Fn.name ++ exits').Nodup &&
  (ch.fs.map Fn.name ++ exits').all fnNameOk

@[expose] def checkWeakenExitsChunks {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} (L : TargetLayout T) (exits' : List Sym)
    (chunks : List (CompiledChunk T lt exits nX)) : Bool :=
  chunks.all (checkWeakenExitsChunk L exits')

theorem checkWeakenExitsChunk_parts {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {L : TargetLayout T} {exits' : List Sym}
    {ch : CompiledChunk T lt exits nX} (h : checkWeakenExitsChunk L exits' ch = true) :
    L.progSmall (ch.compiled.code ++ exits'.map T.frame.label) = true ∧
      (ch.fs.map Fn.name ++ exits').Nodup ∧
      (ch.fs.map Fn.name ++ exits').all fnNameOk = true := by
  simp only [checkWeakenExitsChunk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

@[expose] noncomputable def Compiled.weakenBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {fs : List Fn}
    {hints : List T.toIsa.Hints} {maxBound : Nat}
    (c : Compiled T lt extCallees exits nX fs hints maxBound)
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (hsmall : L.progSmall (c.code ++ exits'.map T.frame.label) = true)
    (hnodup : (fs.map Fn.name ++ exits').Nodup)
    (hok : (fs.map Fn.name ++ exits').all fnNameOk = true) :
    Compiled T lt extCallees exits' nX' fs hints maxBound :=
  let hcm' := compileModule_weaken T.toIsa lt T.frame.raBytes hm extCallees fs hints c.code
    c.bounds c.compileModule_eq
  { code := c.code, bounds := c.bounds, compileModule_eq := hcm', compile_eq := c.compile_eq
    bound_mem := c.bound_mem, bound_le := c.bound_le
    host := L.layoutOf (c.code ++ exits'.map T.frame.label) hsmall
    prog_host := L.prog_layoutOf (c.code ++ exits'.map T.frame.label) hsmall
    labelsUnique := fun i j l hi hj => by
      rw [L.prog_layoutOf (c.code ++ exits'.map T.frame.label) hsmall] at hi hj
      exact compileModule_labelsUnique hcl hcm' hnodup hok i j l hi hj }

@[expose] noncomputable def Compiled.weakenNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {nX : Nat} {fs : List Fn}
    {hints : List T.toIsa.Hints} {maxBound : Nat}
    (c : Compiled T lt extCallees [] nX fs hints maxBound) (exits' : List Sym) (nX' : Nat)
    (hsmall : L.progSmall (c.code ++ exits'.map T.frame.label) = true)
    (hnodup : (fs.map Fn.name ++ exits').Nodup)
    (hok : (fs.map Fn.name ++ exits').all fnNameOk = true) :
    Compiled T lt extCallees exits' nX' fs hints maxBound :=
  c.weakenBy L hcl exits' nX' weaken_nil_hm hsmall hnodup hok

@[expose] noncomputable def Compiled.weakenExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {fs : List Fn}
    {hints : List T.toIsa.Hints} {maxBound : Nat}
    (c : Compiled T lt extCallees exits nX fs hints maxBound)
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (hsmall : L.progSmall (c.code ++ exits'.map T.frame.label) = true)
    (hnodup : (fs.map Fn.name ++ exits').Nodup)
    (hok : (fs.map Fn.name ++ exits').all fnNameOk = true) :
    Compiled T lt extCallees exits' nX fs hints maxBound :=
  c.weakenBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) hsmall hnodup hok

@[expose] noncomputable def CompiledChunk.weakenBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (ch : CompiledChunk T lt exits nX) (hchk : checkWeakenExitsChunk L exits' ch = true) :
    CompiledChunk T lt exits' nX' :=
  let hp := checkWeakenExitsChunk_parts hchk
  ⟨ch.extCallees, ch.fs, ch.hints, ch.maxBound,
    ch.compiled.weakenBy L hcl exits' nX' hm hp.1 hp.2.1 hp.2.2⟩

@[expose] noncomputable def CompiledChunk.weakenNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (ch : CompiledChunk T lt [] nX)
    (hchk : checkWeakenExitsChunk L exits' ch = true) : CompiledChunk T lt exits' nX' :=
  ch.weakenBy L hcl exits' nX' weaken_nil_hm hchk

@[expose] noncomputable def CompiledChunk.weakenExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits') (ch : CompiledChunk T lt exits nX)
    (hchk : checkWeakenExitsChunk L exits' ch = true) : CompiledChunk T lt exits' nX :=
  ch.weakenBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) hchk

@[expose] noncomputable def weakenChunksBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    (chunks : List (CompiledChunk T lt exits nX)) →
    checkWeakenExitsChunks L exits' chunks = true → List (CompiledChunk T lt exits' nX')
  | [], _ => []
  | ch :: rest, h =>
    ch.weakenBy L hcl exits' nX' hm ((Bool.and_eq_true _ _ |>.mp h).1) ::
      weakenChunksBy L hcl exits' nX' hm rest ((Bool.and_eq_true _ _ |>.mp h).2)

@[expose] noncomputable def weakenChunksNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (chunks : List (CompiledChunk T lt [] nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) : List (CompiledChunk T lt exits' nX') :=
  weakenChunksBy L hcl exits' nX' weaken_nil_hm chunks h

@[expose] noncomputable def weakenChunksExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (chunks : List (CompiledChunk T lt exits nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) : List (CompiledChunk T lt exits' nX) :=
  weakenChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h

theorem chunksFns_weakenChunksBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    ∀ (chunks : List (CompiledChunk T lt exits nX))
      (h : checkWeakenExitsChunks L exits' chunks = true),
      chunksFns (weakenChunksBy L hcl exits' nX' hm chunks h) = chunksFns chunks
  | [], _ => rfl
  | _ :: rest, _ => congrArg (_ ++ ·) (chunksFns_weakenChunksBy L hcl exits' nX' hm rest _)

theorem chunksBounds_weakenChunksBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    ∀ (chunks : List (CompiledChunk T lt exits nX))
      (h : checkWeakenExitsChunks L exits' chunks = true),
      chunksBounds (weakenChunksBy L hcl exits' nX' hm chunks h) = chunksBounds chunks
  | [], _ => rfl
  | ch :: rest, _ => congrArg (ch.compiled.bounds ++ ·)
      (chunksBounds_weakenChunksBy L hcl exits' nX' hm rest _)

theorem chunksMaxBound_weakenChunksBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    ∀ (chunks : List (CompiledChunk T lt exits nX))
      (h : checkWeakenExitsChunks L exits' chunks = true),
      chunksMaxBound (weakenChunksBy L hcl exits' nX' hm chunks h) = chunksMaxBound chunks
  | [], _ => rfl
  | _ :: rest, _ => congrArg (Nat.max _) (chunksMaxBound_weakenChunksBy L hcl exits' nX' hm rest _)

theorem length_weakenChunksBy {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX') :
    ∀ (chunks : List (CompiledChunk T lt exits nX))
      (h : checkWeakenExitsChunks L exits' chunks = true),
      (weakenChunksBy L hcl exits' nX' hm chunks h).length = chunks.length
  | [], _ => rfl
  | _ :: rest, _ => congrArg Nat.succ (length_weakenChunksBy L hcl exits' nX' hm rest _)

theorem chunksFns_weakenChunksNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (chunks : List (CompiledChunk T lt [] nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) :
    chunksFns (weakenChunksNoExit L hcl exits' nX' chunks h) = chunksFns chunks :=
  chunksFns_weakenChunksBy L hcl exits' nX' weaken_nil_hm chunks h

theorem chunksBounds_weakenChunksNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (chunks : List (CompiledChunk T lt [] nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) :
    chunksBounds (weakenChunksNoExit L hcl exits' nX' chunks h) = chunksBounds chunks :=
  chunksBounds_weakenChunksBy L hcl exits' nX' weaken_nil_hm chunks h

theorem chunksMaxBound_weakenChunksNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (chunks : List (CompiledChunk T lt [] nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) :
    chunksMaxBound (weakenChunksNoExit L hcl exits' nX' chunks h) = chunksMaxBound chunks :=
  chunksMaxBound_weakenChunksBy L hcl exits' nX' weaken_nil_hm chunks h

theorem chunksFns_weakenChunksExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (chunks : List (CompiledChunk T lt exits nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) :
    chunksFns (weakenChunksExits L hcl exits' hsub chunks h) = chunksFns chunks :=
  chunksFns_weakenChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h

theorem chunksMaxBound_weakenChunksExits {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (chunks : List (CompiledChunk T lt exits nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) :
    chunksMaxBound (weakenChunksExits L hcl exits' hsub chunks h) = chunksMaxBound chunks :=
  chunksMaxBound_weakenChunksBy L hcl exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) chunks h

namespace LinkedCert

@[expose] noncomputable def weakenBy {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB : Nat} (c : LinkedCert T L lt hcl mod ext₀ exits nX maxB)
    (exits' : List Sym) (nX' : Nat) (hm : ∀ s ∈ exits, s ∈ exits' ∧ nX = nX')
    (hweaken : checkWeakenExitsChunks L exits' c.chunks = true)
    (hchk : checkLinkList L ext₀ (weakenChunksBy L hcl exits' nX' hm c.chunks hweaken) = true) :
    LinkedCert T L lt hcl mod ext₀ exits' nX' maxB where
  chunks := weakenChunksBy L hcl exits' nX' hm c.chunks hweaken
  linkCheck := hchk
  fns_eq := by rw [chunksFns_weakenChunksBy]; exact c.fns_eq
  supportsAll := c.supportsAll
  maxBound_le := by rw [chunksMaxBound_weakenChunksBy]; exact c.maxBound_le

@[expose] noncomputable def weakenNoExit {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {nX maxB : Nat} (c : LinkedCert T L lt hcl mod ext₀ [] nX maxB)
    (exits' : List Sym) (nX' : Nat)
    (hweaken : checkWeakenExitsChunks L exits' c.chunks = true)
    (hchk : checkLinkList L ext₀ (weakenChunksNoExit L hcl exits' nX' c.chunks hweaken) = true) :
    LinkedCert T L lt hcl mod ext₀ exits' nX' maxB :=
  c.weakenBy exits' nX' weaken_nil_hm hweaken hchk

@[expose] noncomputable def weakenExits {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB : Nat} (c : LinkedCert T L lt hcl mod ext₀ exits nX maxB)
    (exits' : List Sym) (hsub : ∀ s ∈ exits, s ∈ exits')
    (hweaken : checkWeakenExitsChunks L exits' c.chunks = true)
    (hchk : checkLinkList L ext₀
      (weakenChunksExits L hcl exits' hsub c.chunks hweaken) = true) :
    LinkedCert T L lt hcl mod ext₀ exits' nX maxB :=
  c.weakenBy exits' nX (fun s hs => ⟨hsub s hs, rfl⟩) hweaken hchk

theorem weakenNoExit_bounds {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {nX maxB : Nat} (c : LinkedCert T L lt hcl mod ext₀ [] nX maxB)
    (exits' : List Sym) (nX' : Nat)
    (hweaken : checkWeakenExitsChunks L exits' c.chunks = true)
    (hchk : checkLinkList L ext₀ (weakenChunksNoExit L hcl exits' nX' c.chunks hweaken) = true) :
    (c.weakenNoExit exits' nX' hweaken hchk).bounds = c.bounds := by
  simp only [LinkedCert.bounds, LinkedCert.weakenNoExit, LinkedCert.weakenBy, LinkedCert.compiled,
    linkCompiledList, chunksBounds_weakenChunksBy]

theorem length_weakenChunksNoExit {T : Target} (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    (exits' : List Sym) (nX' : Nat) (chunks : List (CompiledChunk T lt [] nX))
    (h : checkWeakenExitsChunks L exits' chunks = true) :
    (weakenChunksNoExit L hcl exits' nX' chunks h).length = chunks.length :=
  length_weakenChunksBy L hcl exits' nX' weaken_nil_hm chunks h

theorem weakenNoExit_numChunks {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {nX maxB : Nat} (c : LinkedCert T L lt hcl mod ext₀ [] nX maxB)
    (exits' : List Sym) (nX' : Nat)
    (hweaken : checkWeakenExitsChunks L exits' c.chunks = true)
    (hchk : checkLinkList L ext₀ (weakenChunksNoExit L hcl exits' nX' c.chunks hweaken) = true) :
    (c.weakenNoExit exits' nX' hweaken hchk).numChunks = c.numChunks :=
  length_weakenChunksNoExit L hcl exits' nX' c.chunks hweaken

end LinkedCert

/-! ## 4. Table-Aware `LinkedCertTables` Data & Shape Interface (`IC-4a`) -/

mutual
private theorem tflat_supportsSourceTables_of_supportsSource (lt : LegalTarget) {rs : List Ty} :
    ∀ (e : TFlat rs), e.supportsSource lt = true → e.supportsSourceTables lt = true
  | .roAddr _ k, h => tflat_supportsSourceTables_of_supportsSource lt k h
  | .fnAddr _ k, h => by
    first
    | exact tflat_supportsSourceTables_of_supportsSource lt k h
    | simp [TFlat.supportsSource] at h
  | .let_ _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h => by
    simp only [TFlat.supportsSource, TFlat.supportsSourceTables, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tflat_supportsSourceTables_of_supportsSource lt k h.2⟩
  | .callTable _ _ _ _ _, h => by simp [TFlat.supportsSource] at h
  | .callInd _ _ _ k, h => by
    first
    | simp [TFlat.supportsSource] at h
    | (simp only [TFlat.supportsSource, TFlat.supportsSourceTables, Bool.and_eq_true] at h ⊢
       exact ⟨h.1, tflat_supportsSourceTables_of_supportsSource lt k h.2⟩)
  | .stackalloc _ _ _ body k, h => by
    simp only [TFlat.supportsSource, TFlat.supportsSourceTables, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, tflat_supportsSourceTables_of_supportsSource lt body h.1.2⟩,
      tflat_supportsSourceTables_of_supportsSource lt k h.2⟩
  | .jnz _ t e, h => by
    simp only [TFlat.supportsSource, TFlat.supportsSourceTables, Bool.and_eq_true] at h ⊢
    exact ⟨tflat_supportsSourceTables_of_supportsSource lt t h.1,
      tflat_supportsSourceTables_of_supportsSource lt e h.2⟩
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => h
  | .group bodies k, h => by
    simp only [TFlat.supportsSource, TFlat.supportsSourceTables, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, tblocks_supportsSourceTables_of_supportsSource lt bodies h.1.2⟩,
      tflat_supportsSourceTables_of_supportsSource lt k h.2⟩

private theorem tblocks_supportsSourceTables_of_supportsSource (lt : LegalTarget) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
      bs.supportsSource lt = true → bs.supportsSourceTables lt = true
  | _, .nil, h => h
  | _, .cons b bs, h => by
    simp only [TBlocks.supportsSource, TBlocks.supportsSourceTables, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, tflat_supportsSourceTables_of_supportsSource lt b h.1.2⟩,
      tblocks_supportsSourceTables_of_supportsSource lt bs h.2⟩
end

private theorem func_supportsSourceTables_of_supportsSource {lt : LegalTarget} {as rs : List Ty}
    {f : Func as rs} (h : f.supportsSource lt = true) : f.supportsSourceTables lt = true := by
  simp only [Func.supportsSource, Func.supportsSourceTables, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, tflat_supportsSourceTables_of_supportsSource lt _ h.2⟩

@[expose] def checkSupportsChunkTables (lt : LegalTarget) (fs : List Fn) : Bool :=
  fs.all (fun f => (f.earlyOpt).body.supportsSourceTables lt)

theorem supportsTablesAll_nil {lt : LegalTarget} :
    ∀ f ∈ ([] : List Fn), (f.earlyOpt).body.supportsSourceTables lt = true := fun _ h => nomatch h

theorem supportsTablesAll_of_all {lt : LegalTarget} {fs : List Fn}
    (h : checkSupportsChunkTables lt fs = true) :
    ∀ f ∈ fs, (f.earlyOpt).body.supportsSourceTables lt = true :=
  fun f hf => List.all_eq_true.mp h f hf

theorem supportsTablesAll_append {lt : LegalTarget} {fs₁ fs₂ : List Fn}
    (h₁ : checkSupportsChunkTables lt fs₁ = true)
    (h₂ : ∀ f ∈ fs₂, (f.earlyOpt).body.supportsSourceTables lt = true) :
    ∀ f ∈ fs₁ ++ fs₂, (f.earlyOpt).body.supportsSourceTables lt = true := fun f hf =>
  (List.mem_append.mp hf).elim (List.all_eq_true.mp h₁ f) (h₂ f)

theorem supportsTablesAll_append_pred {lt : LegalTarget} {fs₁ fs₂ : List Fn}
    (h₁ : ∀ f ∈ fs₁, (f.earlyOpt).body.supportsSourceTables lt = true)
    (h₂ : ∀ f ∈ fs₂, (f.earlyOpt).body.supportsSourceTables lt = true) :
    ∀ f ∈ fs₁ ++ fs₂, (f.earlyOpt).body.supportsSourceTables lt = true := fun f hf =>
  (List.mem_append.mp hf).elim (h₁ f) (h₂ f)

theorem supportsTablesAll_of_eq {lt : LegalTarget} {fs₁ fs₂ : List Fn} (heq : fs₁ = fs₂)
    (h : ∀ f ∈ fs₂, (f.earlyOpt).body.supportsSourceTables lt = true) :
    ∀ f ∈ fs₁, (f.earlyOpt).body.supportsSourceTables lt = true := heq ▸ h

theorem supportsTablesAll_of_supportsAll {lt : LegalTarget} {fs : List Fn}
    (h : ∀ f ∈ fs, (f.earlyOpt).body.supportsSource lt = true) :
    ∀ f ∈ fs, (f.earlyOpt).body.supportsSourceTables lt = true :=
  fun f hf => func_supportsSourceTables_of_supportsSource (h f hf)

theorem supportsTablesAll_of_chunks {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (CompiledChunkTables T lt tables exits nX)),
      ∀ f ∈ chunksFnsTables cs, (f.earlyOpt).body.supportsSourceTables lt = true
  | [], _, hf => nomatch hf
  | c :: cs, f, hf =>
    (List.mem_append.mp hf).elim (c.supportsSourceTables f) (supportsTablesAll_of_chunks cs f)

theorem chunksMaxBoundTables_nil {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX B : Nat} :
    chunksMaxBoundTables ([] : List (CompiledChunkTables T lt tables exits nX)) ≤ B :=
  Nat.zero_le B

theorem chunksMaxBoundTables_cons {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX B : Nat} {c : CompiledChunkTables T lt tables exits nX}
    {cs : List (CompiledChunkTables T lt tables exits nX)}
    (hc : c.maxBound ≤ B) (hcs : chunksMaxBoundTables cs ≤ B) :
    chunksMaxBoundTables (c :: cs) ≤ B := Nat.max_le.mpr ⟨hc, hcs⟩

theorem chunksFnsTables_append {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunkTables T lt tables exits nX)),
      chunksFnsTables (cs₁ ++ cs₂) = chunksFnsTables cs₁ ++ chunksFnsTables cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.fs ++ chunksFnsTables (cs₁ ++ cs₂) = (c.fs ++ chunksFnsTables cs₁) ++ chunksFnsTables cs₂
    rw [chunksFnsTables_append cs₁ cs₂, List.append_assoc]

theorem chunksMaxBoundTables_append {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunkTables T lt tables exits nX)),
      chunksMaxBoundTables (cs₁ ++ cs₂) =
        Nat.max (chunksMaxBoundTables cs₁) (chunksMaxBoundTables cs₂)
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show Nat.max c.maxBound (chunksMaxBoundTables (cs₁ ++ cs₂)) =
      Nat.max (Nat.max c.maxBound (chunksMaxBoundTables cs₁)) (chunksMaxBoundTables cs₂)
    rw [chunksMaxBoundTables_append cs₁ cs₂]
    exact (Nat.max_assoc c.maxBound (chunksMaxBoundTables cs₁) (chunksMaxBoundTables cs₂)).symm

theorem chunksMaxBoundTables_append_le {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX maxB₁ maxB₂ : Nat}
    {cs₁ cs₂ : List (CompiledChunkTables T lt tables exits nX)}
    (h₁ : chunksMaxBoundTables cs₁ ≤ maxB₁) (h₂ : chunksMaxBoundTables cs₂ ≤ maxB₂) :
    chunksMaxBoundTables (cs₁ ++ cs₂) ≤ Nat.max maxB₁ maxB₂ := by
  rw [chunksMaxBoundTables_append]
  exact Nat.max_le.mpr
    ⟨Nat.le_trans h₁ (Nat.le_max_left _ _), Nat.le_trans h₂ (Nat.le_max_right _ _)⟩

theorem linkedCertTables_fns_eq_append {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} {mod₁ mod₂ mod : Module}
    {cs₁ cs₂ : List (CompiledChunkTables T lt tables exits nX)}
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (h₁ : mod₁.fns = chunksFnsTables cs₁) (h₂ : mod₂.fns = chunksFnsTables cs₂) :
    mod.fns = chunksFnsTables (cs₁ ++ cs₂) := by
  rw [hmod, h₁, h₂, chunksFnsTables_append]

@[expose] def weakenChunksTables {T : Target} {lt : LegalTarget} {tables tables' : List CallTable}
    {exits : List Sym} {nX : Nat} (hsub : ∀ t ∈ tables, t ∈ tables') :
    List (CompiledChunkTables T lt tables exits nX) →
    List (CompiledChunkTables T lt tables' exits nX)
  | [] => []
  | c :: cs => c.weakenTables hsub :: weakenChunksTables hsub cs

theorem chunksFnsTables_weakenChunksTables {T : Target} {lt : LegalTarget}
    {tables tables' : List CallTable} {exits : List Sym} {nX : Nat}
    (hsub : ∀ t ∈ tables, t ∈ tables') :
    ∀ (cs : List (CompiledChunkTables T lt tables exits nX)),
      chunksFnsTables (weakenChunksTables hsub cs) = chunksFnsTables cs
  | [] => rfl
  | _ :: cs => congrArg (_ ++ ·) (chunksFnsTables_weakenChunksTables hsub cs)

theorem chunksMaxBoundTables_weakenChunksTables {T : Target} {lt : LegalTarget}
    {tables tables' : List CallTable} {exits : List Sym} {nX : Nat}
    (hsub : ∀ t ∈ tables, t ∈ tables') :
    ∀ (cs : List (CompiledChunkTables T lt tables exits nX)),
      chunksMaxBoundTables (weakenChunksTables hsub cs) = chunksMaxBoundTables cs
  | [] => rfl
  | _ :: cs => congrArg (Nat.max _) (chunksMaxBoundTables_weakenChunksTables hsub cs)

structure LinkedCertTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (_hcl : Rega.LabelClean T.toIsa) (mod : Module) (tables : List CallTable := [])
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) where
  chunks : List (CompiledChunkTables T lt tables exits nX)
  linkCheck : checkLinkListTables L tables ext₀ chunks = true
  labelsUnique_pf : T.LabelsUnique (L.layoutOf
    ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)
    (checkLinkListTables_parts linkCheck).2.2.2.2.2)
  fns_eq : mod.fns = chunksFnsTables chunks
  supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true
  maxBound_le : chunksMaxBoundTables chunks ≤ maxBound

namespace LinkedCertTables

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

@[expose] noncomputable def ofClean (htcl : EmitTableClean T.toIsa)
    (chunks : List (CompiledChunkTables T lt tables exits nX))
    (linkCheck : checkLinkListTables L tables ext₀ chunks = true)
    (fns_eq : mod.fns = chunksFnsTables chunks)
    (supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (maxBound_le : chunksMaxBoundTables chunks ≤ maxBound) :
    LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound :=
  ⟨chunks, linkCheck, linkCompiledListTables_labelsUnique L hcl htcl ext₀ chunks linkCheck,
    fns_eq, supportsAll, maxBound_le⟩

@[expose] noncomputable def ofNil
    (chunks : List (CompiledChunkTables T lt [] exits nX))
    (linkCheck : checkLinkListTables L [] ext₀ chunks = true)
    (fns_eq : mod.fns = chunksFnsTables chunks)
    (supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (maxBound_le : chunksMaxBoundTables chunks ≤ maxBound) :
    LinkedCertTables T L lt hcl mod [] ext₀ exits nX maxBound :=
  ⟨chunks, linkCheck, linkCompiledListTables_nil_labelsUnique L hcl ext₀ chunks linkCheck,
    fns_eq, supportsAll, maxBound_le⟩

@[expose] noncomputable def ofLabelsNodup
    (chunks : List (CompiledChunkTables T lt tables exits nX))
    (linkCheck : checkLinkListTables L tables ext₀ chunks = true)
    (hnodup : L.labelsNodup
      ((chunksCodeTables chunks ++ emitTables T.toIsa tables) ++ exits.map T.frame.label) = true)
    (fns_eq : mod.fns = chunksFnsTables chunks)
    (supportsAll : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (maxBound_le : chunksMaxBoundTables chunks ≤ maxBound) :
    LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound :=
  ⟨chunks, linkCheck, L.labelsUnique_layoutOf _ hnodup, fns_eq, supportsAll, maxBound_le⟩

@[expose] noncomputable def compiled
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) :
    CompiledTables T lt ext₀ exits nX tables (chunksFnsTables cert.chunks)
      (chunksHintsTables cert.chunks) (chunksMaxBoundTables cert.chunks) :=
  linkCompiledListTablesOfUnique L ext₀ cert.chunks cert.linkCheck cert.labelsUnique_pf

@[expose] noncomputable def host
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) : T.mach.Host :=
  cert.compiled.host
@[expose] noncomputable def code
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) : List T.Directive :=
  cert.compiled.code
@[expose] noncomputable def fnCode
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) : List T.Directive :=
  chunksCodeTables cert.chunks
@[expose] def tablesList
    (_cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) : List CallTable :=
  tables
@[expose] noncomputable def bounds
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) : List (Sym × Nat) :=
  cert.compiled.bounds
@[expose] noncomputable def bound
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) (nm : Sym) : Nat :=
  cert.compiled.bound nm

theorem bounds_names (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) :
    cert.bounds.map Prod.fst = mod.fns.map Fn.name := by
  rw [show cert.bounds = cert.compiled.bounds from rfl,
    compileModuleTables_bounds_names cert.compiled.compileModuleTables_eq,
    congrArg (List.map Fn.name) cert.fns_eq.symm]

theorem bounds_nodup (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (hnd : (mod.fns.map Fn.name).Nodup) : (cert.bounds.map Prod.fst).Nodup :=
  cert.bounds_names ▸ hnd

theorem bounds_length (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) :
    cert.bounds.length = mod.fns.length := bounds_length_of_names cert.bounds_names

theorem bounds_getElem_fst (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    {i : Nat} (hi : i < mod.fns.length) :
    (cert.bounds[i]'(by rw [cert.bounds_length]; exact hi)).1 = mod.fns[i].name :=
  bounds_getElem_fst_of_names cert.bounds_names hi

theorem bound_at_idx (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (hnd : (cert.bounds.map Prod.fst).Nodup) {i : Nat} (hi : i < cert.bounds.length) :
    cert.bound cert.bounds[i].1 = cert.bounds[i].2 :=
  bound_at_idx_of_lookup hnd hi

theorem bound_at_fn_idx (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (hnd : (mod.fns.map Fn.name).Nodup) {i : Nat} (hi : i < mod.fns.length) :
    cert.bound mod.fns[i].name = (cert.bounds[i]'(by rw [cert.bounds_length]; exact hi)).2 := by
  have h_idx := cert.bound_at_idx (cert.bounds_nodup hnd) (by rw [cert.bounds_length]; exact hi)
  rwa [cert.bounds_getElem_fst hi] at h_idx

@[expose] def numChunks
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) : Nat :=
  cert.chunks.length

@[expose] noncomputable def weakenTables {tables' : List CallTable}
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (hsub : ∀ t ∈ tables, t ∈ tables')
    (hchk : checkLinkListTables L tables' ext₀ (weakenChunksTables hsub cert.chunks) = true)
    (hu : T.LabelsUnique (L.layoutOf
      ((chunksCodeTables (weakenChunksTables hsub cert.chunks) ++ emitTables T.toIsa tables') ++
        exits.map T.frame.label)
      (checkLinkListTables_parts hchk).2.2.2.2.2)) :
    LinkedCertTables T L lt hcl mod tables' ext₀ exits nX maxBound where
  chunks := weakenChunksTables hsub cert.chunks; linkCheck := hchk; labelsUnique_pf := hu
  fns_eq := by rw [chunksFnsTables_weakenChunksTables]; exact cert.fns_eq
  supportsAll := cert.supportsAll
  maxBound_le := by rw [chunksMaxBoundTables_weakenChunksTables]; exact cert.maxBound_le

@[expose] noncomputable def append {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat}
    (c₁ : LinkedCertTables T L lt hcl mod₁ tables ext₀ exits nX maxB₁)
    (c₂ : LinkedCertTables T L lt hcl mod₂ tables ext₂ exits nX maxB₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkListTables L tables ext₀ (c₁.chunks ++ c₂.chunks) = true)
    (hu : T.LabelsUnique (L.layoutOf
      ((chunksCodeTables (c₁.chunks ++ c₂.chunks) ++ emitTables T.toIsa tables) ++
        exits.map T.frame.label)
      (checkLinkListTables_parts hchk).2.2.2.2.2)) :
    LinkedCertTables T L lt hcl mod tables ext₀ exits nX (Nat.max maxB₁ maxB₂) where
  chunks := c₁.chunks ++ c₂.chunks; linkCheck := hchk; labelsUnique_pf := hu
  fns_eq := linkedCertTables_fns_eq_append hmod c₁.fns_eq c₂.fns_eq
  supportsAll := supportsTablesAll_of_eq hmod
    (supportsTablesAll_append_pred c₁.supportsAll c₂.supportsAll)
  maxBound_le := chunksMaxBoundTables_append_le c₁.maxBound_le c₂.maxBound_le

@[expose] noncomputable def appendOfClean {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat} (htcl : EmitTableClean T.toIsa)
    (c₁ : LinkedCertTables T L lt hcl mod₁ tables ext₀ exits nX maxB₁)
    (c₂ : LinkedCertTables T L lt hcl mod₂ tables ext₂ exits nX maxB₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkListTables L tables ext₀ (c₁.chunks ++ c₂.chunks) = true) :
    LinkedCertTables T L lt hcl mod tables ext₀ exits nX (Nat.max maxB₁ maxB₂) :=
  c₁.append c₂ hmod hchk
    (linkCompiledListTables_labelsUnique L hcl htcl ext₀ (c₁.chunks ++ c₂.chunks) hchk)

@[expose] noncomputable def appendOfNodup {mod₁ mod₂ mod : Module} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat}
    (c₁ : LinkedCertTables T L lt hcl mod₁ tables ext₀ exits nX maxB₁)
    (c₂ : LinkedCertTables T L lt hcl mod₂ tables ext₂ exits nX maxB₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk : checkLinkListTables L tables ext₀ (c₁.chunks ++ c₂.chunks) = true)
    (hnodup : L.labelsNodup
      ((chunksCodeTables (c₁.chunks ++ c₂.chunks) ++ emitTables T.toIsa tables) ++
        exits.map T.frame.label) = true) :
    LinkedCertTables T L lt hcl mod tables ext₀ exits nX (Nat.max maxB₁ maxB₂) :=
  c₁.append c₂ hmod hchk (L.labelsUnique_layoutOf _ hnodup)

end LinkedCertTables

/-! ## Stack-Argument + CallTable Verified Certificate (`LinkedCertTablesStack`, `IC-5`) -/

/-- Verified compilation certificate for `compileModuleTablesStack` (`>6`-arg x64 / `>8`-arg Arm64
stack-passed arguments + `.callTable` indirect dispatch, `0` diff on `LeanQbe/Claims/*`). -/
structure LinkedCertTablesStack (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (_hcl : Rega.LabelClean T.toIsa) (mod : Module) (tables : List CallTable := [])
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) where
  hints : List T.toIsa.Hints
  code : List T.Directive
  bounds : List (Sym × Nat)
  compile_eq :
    compileModuleTablesStack T.toIsa lt T.frame.raBytes ext₀ exits nX tables mod.fns hints =
      .ok (code, bounds)
  small : L.progSmall (code ++ exits.map T.frame.label) = true
  labelsUnique_pf : T.LabelsUnique (L.layoutOf (code ++ exits.map T.frame.label) small)
  bounds_le : ∀ p ∈ bounds, p.2 ≤ maxBound
  bounds_cov : ∀ f ∈ mod.fns, (lookupFnBound bounds f.name).isSome = true

namespace LinkedCertTablesStack

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

@[expose] noncomputable def ofCheck (htcl : EmitTableClean T.toIsa) (hints : List T.toIsa.Hints)
    (hchk : checkCompileTablesResult T.frame.label L.progSmall
      (compileModuleTablesStack T.toIsa lt T.frame.raBytes ext₀ exits nX tables mod.fns hints)
      (mod.fns.map Fn.name) (tables.map CallTable.name) exits maxBound = true) :
    LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound :=
  have hp := checkCompileTablesResult_parts hchk
  let res := compileModuleTablesStack T.toIsa lt T.frame.raBytes ext₀ exits nX tables mod.fns hints
  have hok : ((mod.fns.map Fn.name ++ tables.map CallTable.name) ++ exits).all fnNameOk = true := by
    simp only [List.all_append, Bool.and_eq_true]; exact ⟨⟨hp.2.1, hp.2.2.1⟩, hp.2.2.2.1⟩
  have hu : T.LabelsUnique (L.layoutOf (extractCode res ++ exits.map T.frame.label)
      hp.2.2.2.2.2.1) := by
    intro i j l hi hj
    rw [L.prog_layoutOf] at hi hj
    exact compileModuleTablesStack_labelsUnique hcl htcl hp.1 hp.2.2.2.2.1 hok i j l hi hj
  { hints
    code := extractCode res
    bounds := extractBounds res
    compile_eq := hp.1
    small := hp.2.2.2.2.2.1
    labelsUnique_pf := hu
    bounds_le := fun p hpm => Nat.ble_eq.mp (List.all_eq_true.mp hp.2.2.2.2.2.2.1 p hpm)
    bounds_cov := fun f hf =>
      List.all_eq_true.mp hp.2.2.2.2.2.2.2 f.name (List.mem_map_of_mem hf) }

@[expose] noncomputable def ofCheckWithLabels (hints : List T.toIsa.Hints)
    (hchk : checkCompileTablesResultWithLabels T.frame.label L.labelsNodup L.progSmall
      (compileModuleTablesStack T.toIsa lt T.frame.raBytes ext₀ exits nX tables mod.fns hints)
      (mod.fns.map Fn.name) (tables.map CallTable.name) exits maxBound = true) :
    LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound :=
  have hp := checkTablesWithLabels_parts hchk
  let res := compileModuleTablesStack T.toIsa lt T.frame.raBytes ext₀ exits nX tables mod.fns hints
  { hints
    code := extractCode res
    bounds := extractBounds res
    compile_eq := hp.1
    small := hp.2.2.2.1
    labelsUnique_pf := L.labelsUnique_layoutOf hp.2.2.2.1 hp.2.2.1
    bounds_le := fun p hpm => Nat.ble_eq.mp (List.all_eq_true.mp hp.2.2.2.2.1 p hpm)
    bounds_cov := fun f hf =>
      List.all_eq_true.mp hp.2.2.2.2.2 f.name (List.mem_map_of_mem hf) }

@[expose] noncomputable def host
    (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound) : T.mach.Host :=
  L.layoutOf (cert.code ++ exits.map T.frame.label) cert.small

@[expose] def bound
    (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound) (nm : Sym) : Nat :=
  (lookupFnBound cert.bounds nm).getD 0

theorem bounds_names (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound) :
    cert.bounds.map Prod.fst = mod.fns.map Fn.name :=
  compileModuleTablesStack_bounds_names cert.compile_eq

theorem bounds_nodup (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound)
    (hnd : (mod.fns.map Fn.name).Nodup) : (cert.bounds.map Prod.fst).Nodup :=
  cert.bounds_names ▸ hnd

theorem bound_mem_of_mem
    (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound)
    {f : Fn} (hf : f ∈ mod.fns) : (f.name, cert.bound f.name) ∈ cert.bounds := by
  have hcov := cert.bounds_cov f hf
  cases hlk : lookupFnBound cert.bounds f.name with
  | none => rw [hlk] at hcov; cases hcov
  | some b =>
    have hb : cert.bound f.name = b := by dsimp only [bound]; rw [hlk]; rfl
    rw [hb]
    dsimp only [lookupFnBound] at hlk
    cases hfnd : cert.bounds.find? (fun p => p.1 == f.name) with
    | none => rw [hfnd] at hlk; cases hlk
    | some p =>
      rw [hfnd] at hlk; simp only [Option.map_some, Option.some.injEq] at hlk
      have hm := List.mem_of_find?_eq_some hfnd
      have hnm : p.1 = f.name := beq_iff_eq.mp (by simpa using List.find?_some hfnd)
      rcases p with ⟨a, c⟩; dsimp only at hnm hlk; subst hnm; subst hlk; exact hm

theorem bound_le_max (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound)
    {f : Fn} (hf : f ∈ mod.fns) : cert.bound f.name ≤ maxBound :=
  cert.bounds_le _ (cert.bound_mem_of_mem hf)

theorem prog_host (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound) :
    T.mach.prog cert.host = cert.code ++ exits.map T.frame.label :=
  L.prog_layoutOf _ cert.small

theorem code_infix_host
    (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound) :
    cert.code.IsInfixAt (T.mach.prog cert.host) 0 := by
  rw [cert.prog_host]
  exact List.isInfixAt_iff_getElem?.mpr fun i hi => by
    simp [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem labelsUnique (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound) :
    T.LabelsUnique cert.host := cert.labelsUnique_pf

theorem defined_exit_host
    (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound)
    {g : Sym} (hg : g ∈ exits) : T.Defined cert.host g := by
  obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
  refine ⟨cert.code.length + k, ?_⟩
  rw [cert.prog_host, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hk, hgk]; rfl

theorem supportsAll (cert : LinkedCertTablesStack T L lt hcl mod tables ext₀ exits nX maxBound) :
    ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSourceTables lt = true :=
  compileModuleTablesStack_supportsSourceTables cert.compile_eq

end LinkedCertTablesStack

end LeanQbe.T
