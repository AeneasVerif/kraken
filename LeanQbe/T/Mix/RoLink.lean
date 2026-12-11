/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLemmas
public import LeanQbe.T.RodataLemmas
import LeanQbe.T.RegaLemmas4

/-!
# Arch-Free SLRO Compilation & Linking Certificates (`LeanQbe.T.Mix.RoLink`)

Pure, architecture-independent (`0` `Amd64`, `0` `Arm64`, `0` `Live`/`Spill`, `<= std3`) SLRO
compilation and multi-chunk linking certificates threading `Func.wpRo` / `Target.FnSpecRo`,
non-empty `ext₀` external callees, `.callTable` trampolines, `.stackalloc`, and `.rodata`
(`Target.RoAddrOk` / `RoState.Conforms`):

* `PostPairOkTablesRo`: target-generic SLRO + tables post-lowering soundness contract (auto-proved
  when `postPair? = none` via `Rega.lowerFn_tables_ro_correct`, instantiated for `x64Target` and
  `armTarget` in `{Amd64,Arm64}/Native/RealizeRo.lean`).
* `compileModuleRoAux` / `compileModuleRo`: direct acyclic SLRO module compiler supporting
  `.roAddr`, `.callTable`, `.stackalloc`, open `extCallees`, and `exits`.
* `compileRo_sound`: soundness theorem lifting `compileModuleRo` directly to `Target.FnSpecRo`.
* `CompiledRo`, `checkCompileRo`, `compileCheckedRo`: single-chunk SLRO compilation certificate.
* `CompiledChunkRo`, `LinkedCertTablesRo`, `LinkedCertTablesRo.fnSpecRo`,
  `LinkedCertTablesRo.fnSpecRo_of_moduleOkRo`: multi-chunk SLRO linking certificate with
  `CallTable` trampoline infix extraction (`tables_infix`) and open external-callee threading.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Mix

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. `Target.FnSpecRo` Contravariance & `PostPairOkTablesRo` Contract -/

/-- Contravariance of `Target.FnSpecRo` in the function specification. -/
theorem fnSpecRo_of_spec {T : Target} {h : T.mach.Host} {ro : RoState} {sym : Sym}
    {as bs : List Ty} {spec₁ spec₂ : Spec as bs} {n nX : Nat}
    (him : ∀ args m Q X, spec₂ args m Q X → spec₁ args m Q X)
    (hf : T.FnSpecRo h ro sym spec₁ n nX) : T.FnSpecRo h ro sym spec₂ n nX :=
  fun args m Q X hs => hf args m Q X (him args m Q X hs)

/-- Target-generic tables + SLRO `.rodata` soundness contract for `Isa.postPair?`. -/
class PostPairOkTablesRo (T : Target) : Prop where
  label_mem : ∀ (ds : List T.Directive) (l : Sym),
    T.frame.label l ∈ ds → T.frame.label l ∈ T.toIsa.postPair ds
  lowerFn_tables_ro_correct :
    ∀ (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext)
      (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env)
      (n nX : Nat) (bound : Sym → Nat) {origCode : List T.Directive} {k₀ : Nat},
      f.Wf → Rega.lowerFn T.toIsa hints E f tables = .ok origCode →
      (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀ →
      T.LabelsUnique host → Rega.effFrame T.toIsa hints E tables ≤ n →
      n + T.frame.raBytes ≤ 2 ^ 64 →
      (∀ g as bs, (g, as, bs) ∈ E.callees →
        T.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
          Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n) →
      (∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) →
      T.TablesOk host tables → T.RoAddrOk host ro →
      T.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX

/-- Default `PostPairOkTablesRo` for any target whose `postPair? = none`. -/
theorem postPairOkTablesRo_of_none (T : Target) (hnone : T.toIsa.postPair? = none) :
    PostPairOkTablesRo T where
  label_mem ds _ hm := by
    dsimp [Isa.postPair]; rw [hnone]; exact hm
  lowerFn_tables_ro_correct host hints E tables ro f Γ n nX bound {_ _}
      hwf hl hc hu hfr hn hcal hex htables hro := by
    dsimp [Isa.postPair] at hc; rw [hnone] at hc
    exact Rega.lowerFn_tables_ro_correct T host hints E tables ro f Γ n nX bound
      hwf hl hc hu hfr hn hcal hex htables hro

/-! ## 2. Direct SLRO Module Compiler (`compileModuleRoAux`, `compileModuleRo`) -/

/-- Per-chunk function-list SLRO lowering driver (before appending `emitTables I tables`),
directly lowering source functions with `.roAddr`, `.callTable`, `.stackalloc`, open `extCallees`,
and `exits`. -/
@[expose] def compileModuleRoAux (I : Isa) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) :
    List Fn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    let ext := f.ext
    let ftbls := f.tables
    if checkTablesIn ftbls tables then
      match Rega.lowerFn I h ext f ftbls,
            checkAndBoundExtTables I raBytes exits nX extCallees h ext ftbls with
      | .ok c, some b =>
        match compileModuleRoAux I raBytes ((f.sig, b) :: extCallees)
            exits nX tables fs hs with
        | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
        | .error e => .error e
      | .error e, _ => .error s!"{f.name}: {e}"
      | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
    else
      .error s!"{f.name}: undeclared call table"
  | _, _ => .error "compileModuleRo: fn/hints length mismatch"

/-- Compile an acyclic callee-first list of SLRO functions supporting `.roAddr`, `.callTable`,
`.stackalloc`, and open `extCallees`, appending `.text` trampoline tables `emitTables I tables`. -/
@[expose] def compileModuleRo (I : Isa) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  match compileModuleRoAux I raBytes extCallees exits nX tables fs hs with
  | .ok (cs, bs) => .ok (cs ++ emitTables I tables, bs)
  | .error e => .error e

theorem compileModuleRoAux_bounds_names {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hs : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleRoAux I raBytes extCallees exits nX tables fs hs = .ok (code, bounds) →
      bounds.map Prod.fst = fs.map Fn.name
  | _, [], [], _, _, h => by dsimp only [compileModuleRoAux] at h; cases h; rfl
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by
    dsimp only [compileModuleRoAux] at h; cases h
  | extCallees, f :: fs, hint :: hs, _, _, h => by
    dsimp only [compileModuleRoAux] at h
    cases ht : checkTablesIn f.tables tables with
    | false => simp [ht] at h
    | true =>
      simp only [ht, ↓reduceIte] at h
      cases hl : Rega.lowerFn I hint f.ext f f.tables with
      | error _ => simp [hl] at h
      | ok c =>
        cases hcb : checkAndBoundExtTables I raBytes exits nX extCallees hint f.ext f.tables with
        | none => simp [hl, hcb] at h
        | some b =>
          simp only [hl, hcb] at h
          cases hrest : compileModuleRoAux I raBytes ((f.sig, b) :: extCallees)
              exits nX tables fs hs with
          | error _ => simp [hrest] at h
          | ok res =>
            rcases res with ⟨cs, bs⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            simpa [List.map_cons] using compileModuleRoAux_bounds_names hrest

/-! ## 3. Soundness of `compileModuleRoAux` & `compileModuleRo` (`<= std3`) -/

private theorem lowerFn_tables_head_eq_ro {I : Isa} {h : I.Hints} {E : Rega.Ext}
    {tables : List CallTable} {f : Fn} {c : List I.Directive}
    (hl : Rega.lowerFn I h E f tables = .ok c) : c.head? = some (I.frame.label f.name) := by
  unfold Rega.lowerFn at hl; split at hl; · cases hl
  · cases hal : I.assignArgs f.as with
    | none => simp [hal] at hl
    | some argLocs =>
      cases hrl : I.assignRets f.rs with
      | none => simp [hal, hrl] at hl
      | some _ =>
        simp only [hal, hrl] at hl
        cases hb : Rega.bindAbiParams I argLocs 0
            { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
        | none => simp [hb] at hl
        | some _ =>
          simp only [hb] at hl; split at hl
          · simp only [Except.ok.injEq] at hl; subst hl; rfl
          · cases hl

private theorem defined_of_lowerFn_tables_ro {T : Target} [PostPairOkTablesRo T]
    {host : T.mach.Host} {hints : T.toIsa.Hints} {E : Rega.Ext}
    {tables : List CallTable} {f : Fn} {origCode : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀) :
    T.Defined host f.name := by
  have hhd := lowerFn_tables_head_eq_ro hl
  have hmem0 : T.frame.label f.name ∈ origCode := by
    cases origCode with | nil => simp at hhd | cons _ _ => simp at hhd; subst hhd; simp
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (PostPairOkTablesRo.label_mem origCode f.name hmem0)
  have hilt : i < (T.toIsa.postPair origCode).length := by
    cases Nat.lt_or_ge i (T.toIsa.postPair origCode).length with
    | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hi
  rw [List.getElem?_eq_getElem hilt] at hi
  exact ⟨k₀ + i, (List.isInfixAt_iff_getElem?.mp hc i hilt).trans hi⟩

theorem compileRoAux_sound {T : Target} [PostPairOkTablesRo T]
    (host : T.mach.Host) (ro : RoState) (Γ : Env)
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host tables)
    (hro : T.RoAddrOk host ro) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
      {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat},
      compileModuleRoAux T.toIsa T.frame.raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) →
      code.IsInfixAt (T.mach.prog host) k₀ → T.LabelsUnique host →
      (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, f.Wf ∧
        ∀ xs m P E, Γ f.name f.as f.rs xs m P E → Func.wpRo ro Γ f.body xs m P E) →
      (∀ p ∈ extCallees, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
        T.FnSpecRo host ro p.1 (Γ f.name f.as f.rs) p.2 nX
  | [], [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, hp => by
    dsimp only [compileModuleRoAux] at hcm; cases hcm; cases hp
  | [], _ :: _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, _ => by
    dsimp only [compileModuleRoAux] at hcm; cases hcm
  | f :: fs, hint :: hints, extCallees, _, _, _, hcm, hc, hu, hfsnd, hfns,
      hext, hext_eq, hext_disj, p, hp => by
    have hfsnd' := List.nodup_cons.mp hfsnd
    obtain ⟨hfwf, hfwp⟩ := hfns f List.mem_cons_self
    dsimp only [compileModuleRoAux] at hcm
    cases htin : checkTablesIn f.tables tables with
    | false => simp [htin] at hcm
    | true =>
      simp only [htin, ↓reduceIte] at hcm
      cases hl : Rega.lowerFn T.toIsa hint f.ext f f.tables with
      | error _ => simp [hl] at hcm
      | ok c =>
        cases hchk : checkAndBoundExtTables T.toIsa T.frame.raBytes exits nX extCallees
            hint f.ext f.tables with
        | none => simp [hl, hchk] at hcm
        | some b =>
          simp only [hl, hchk] at hcm
          cases hrest : compileModuleRoAux T.toIsa T.frame.raBytes
              ((f.sig, b) :: extCallees) exits nX tables fs hints with
          | error _ => simp [hrest] at hcm
          | ok res =>
            rcases res with ⟨cs, bs⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm
            rcases hcm with ⟨rfl, rfl⟩
            obtain ⟨hc_inf, hcs_inf⟩ := List.IsInfixAt.append hc
            obtain ⟨hfr, hn, hcal_b, hex_b⟩ := checkAndBoundExtTables_spec hchk
            let bound : Sym → Nat := fun g =>
              match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0
            have hcal : ∀ g as bs', (g, as, bs') ∈ f.ext.callees →
                T.FnSpecRo host ro g (Γ g as bs') (bound g) nX ∧
                Rega.effFrame T.toIsa hint f.ext f.tables + T.frame.raBytes + bound g ≤ b := by
              intro g as bs' hg
              obtain ⟨bg, hlk, hle⟩ := hcal_b (g, as, bs') hg
              have hmem := lookupBound_mem hlk
              have hbd_eq : bound g = bg := by
                dsimp only [bound]
                cases hfnd : extCallees.find? (fun q => q.1.1 == g) with
                | none => have hnot := List.find?_eq_none.mp hfnd _ hmem; simp at hnot
                | some q =>
                  exact hext_eq q (List.mem_of_find?_eq_some hfnd) _ hmem
                    (beq_iff_eq.mp (find?_pred (p := fun q : SigEntry × Nat => q.1.1 == g) hfnd))
              rw [hbd_eq]; exact ⟨hext _ hmem, hle⟩
            have hex : ∀ g ∈ f.ext.exits, T.Defined host g ∧ nX ≤ b :=
              fun g hg => ⟨hexits g (hex_b g hg).1, (hex_b g hg).2⟩
            have hfdef : T.Defined host f.name := defined_of_lowerFn_tables_ro hl hc_inf
            have hfspec : T.FnSpecRo host ro f.name (Γ f.name f.as f.rs) b nX :=
              fnSpecRo_of_spec hfwp
                (PostPairOkTablesRo.lowerFn_tables_ro_correct host hint f.ext f.tables ro f Γ
                  b nX bound hfwf hl hc_inf hu hfr hn hcal hex
                  (htables.mono (checkTablesIn_sub htin)) hro)
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨f, List.mem_cons_self, rfl, hfdef, hfspec⟩
            · have hext' : ∀ q ∈ (f.sig, b) :: extCallees,
                  T.FnSpecRo host ro q.1.1 (Γ q.1.1 q.1.2.1 q.1.2.2) q.2 nX := by
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hfspec
                · exact hext q hq'
              have hext_disj' : ∀ q ∈ (f.sig, b) :: extCallees, q.1.1 ∉ fs.map Fn.name := by
                intro q hq hm
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hfsnd'.1 hm
                · exact hext_disj q hq' (List.mem_cons_of_mem f.name hm)
              have hext_eq' : ∀ q₁ ∈ (f.sig, b) :: extCallees, ∀ q₂ ∈ (f.sig, b) :: extCallees,
                  q₁.1.1 = q₂.1.1 → q₁.2 = q₂.2 := by
                intro q₁ hq₁ q₂ hq₂ hsym
                rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;>
                  rcases List.mem_cons.mp hq₂ with rfl | hq₂'
                · rfl
                · exact absurd (hsym.symm ▸ List.mem_cons_self) (hext_disj q₂ hq₂')
                · exact absurd (hsym ▸ List.mem_cons_self) (hext_disj q₁ hq₁')
                · exact hext_eq q₁ hq₁' q₂ hq₂' hsym
              obtain ⟨g, hg, heqn, hgdef, hgspec⟩ :=
                compileRoAux_sound host ro Γ exits nX tables hexits htables hro
                  hrest hcs_inf hu hfsnd'.2 (fun g hg => hfns g (List.mem_cons_of_mem f hg))
                  hext' hext_eq' hext_disj' p hp'
              exact ⟨g, List.mem_cons_of_mem f hg, heqn, hgdef, hgspec⟩

theorem compileRo_sound {T : Target} [PostPairOkTablesRo T]
    (host : T.mach.Host) (ro : RoState) (M : Module) (Γ : Env)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (hints : List T.toIsa.Hints)
    (code : List T.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleRo T.toIsa T.frame.raBytes extCallees exits nX tables M.fns hints =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hnd : (M.fns.map Fn.name).Nodup)
    (hwf : ∀ f ∈ M.fns, f.Wf)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wpRo ro Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ T.Defined host p.1 ∧
      T.FnSpecRo host ro p.1 (Γ f.name f.as f.rs) p.2 nX := by
  dsimp only [compileModuleRo] at hcm
  cases haux : compileModuleRoAux T.toIsa T.frame.raBytes extCallees exits nX tables M.fns
      hints with
  | error _ => rw [haux] at hcm; cases hcm
  | ok res =>
    rcases res with ⟨fnCode, bs⟩
    rw [haux] at hcm
    simp only [Except.ok.injEq, Prod.mk.injEq] at hcm
    rcases hcm with ⟨rfl, rfl⟩
    exact compileRoAux_sound host ro Γ exits nX tables hexits htables hro
      haux (List.IsInfixAt.append hc).1 hu hnd (fun f hf => ⟨hwf f hf, hwp f hf⟩)
      hext hext_uniq.1 hext_uniq.2

/-! ## 4. Single-Chunk SLRO Compilation Certificate (`CompiledRo`) -/

/-- Single-chunk SLRO compilation certificate supporting `.roAddr`, `.callTable`, `.stackalloc`,
open `extCallees`, and `exits`. -/
structure CompiledRo (T : Target) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) where
  fnCode : List T.Directive
  bounds : List (Sym × Nat)
  compileAux_eq :
    compileModuleRoAux T.toIsa T.frame.raBytes extCallees exits nX tables fs hints =
      .ok (fnCode, bounds)
  bound_mem : ∀ {nm : Sym}, nm ∈ fs.map Fn.name → (nm, (lookupFnBound bounds nm).getD 0) ∈ bounds
  bound_le : ∀ (nm : Sym), (lookupFnBound bounds nm).getD 0 ≤ maxBound

namespace CompiledRo

variable {T : Target} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
  {nX : Nat} {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints}
  {maxBound : Nat}

/-- Full emitted `.text` directives: function bodies followed by `.callTable` trampolines. -/
@[expose] def code (M : CompiledRo T extCallees exits nX tables fs hints maxBound) :
    List T.Directive :=
  M.fnCode ++ emitTables T.toIsa tables

/-- Stack bound of function `nm` in `M`. -/
@[expose] def bound (M : CompiledRo T extCallees exits nX tables fs hints maxBound) (nm : Sym) :
    Nat :=
  (lookupFnBound M.bounds nm).getD 0

theorem compileRo_eq (M : CompiledRo T extCallees exits nX tables fs hints maxBound) :
    compileModuleRo T.toIsa T.frame.raBytes extCallees exits nX tables fs hints =
      .ok (M.code, M.bounds) := by
  dsimp only [compileModuleRo, code]; rw [M.compileAux_eq]

theorem bound_le_max (M : CompiledRo T extCallees exits nX tables fs hints maxBound) (nm : Sym) :
    M.bound nm ≤ maxBound := M.bound_le nm

theorem bounds_names (M : CompiledRo T extCallees exits nX tables fs hints maxBound) :
    M.bounds.map Prod.fst = fs.map Fn.name :=
  compileModuleRoAux_bounds_names M.compileAux_eq

/-- Exported `(SigEntry, bound)` pairs for chaining into downstream chunks. -/
@[expose] def sigBounds (M : CompiledRo T extCallees exits nX tables fs hints maxBound) :
    List (SigEntry × Nat) :=
  fs.map fun f => (f.sig, M.bound f.name)

/-- The emitted trampoline tables sit at `k₀ + M.fnCode.length` whenever `M.code` is an infix
at `k₀`. -/
theorem tables_infix (M : CompiledRo T extCallees exits nX tables fs hints maxBound)
    {prog : List T.Directive} {k₀ : Nat} (hc : M.code.IsInfixAt prog k₀) :
    (emitTables T.toIsa tables).IsInfixAt prog (k₀ + M.fnCode.length) :=
  (List.IsInfixAt.append hc).2

/-- Extract `Target.FnSpecRo` for any function `f ∈ mod.fns` on any host embedding `M.code`. -/
theorem fnSpecRo [PostPairOkTablesRo T]
    (M : CompiledRo T extCallees exits nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (ro : RoState) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hnd : (mod.fns.map Fn.name).Nodup)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wpRo ro Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees, T.FnSpecRo h ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpecRo h ro f.name (Γ f.name f.as f.rs) (M.bound f.name) nX := by
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compileRo_sound h ro mod Γ extCallees exits nX tables hints M.code M.bounds k₀
      (hfs ▸ M.compileRo_eq) hc hu hnd hwf hwp hext hext_uniq hexits htables hro
      (f.name, M.bound f.name) (M.bound_mem (hfs ▸ List.mem_map_of_mem hf))
  have hfeq := fn_eq_of_mem_fns hnd hf hf' hnm; subst hfeq; exact ⟨hdef, hspec⟩

/-- Convenience specialization of `CompiledRo.fnSpecRo` directly from `ModuleOkRo Γ mod`. -/
theorem fnSpecRo_of_moduleOkRo [PostPairOkTablesRo T]
    (M : CompiledRo T extCallees exits nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (ro : RoState)
    (Γ : RoState → Env) (hMod : ModuleOkRo Γ mod) (hconf : RoState.Conforms mod ro)
    (k₀ : Nat) (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hext : ∀ p ∈ extCallees, T.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) (M.bound f.name) nX := by
  have hnd : (mod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hMod.allNodup).1).1
  have hwf : ∀ g ∈ mod.fns, g.Wf := fun g hg => by
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hg
    exact (hMod.fnsOk ro hconf pre g post hsplit).1
  have hwp : ∀ g ∈ mod.fns, ∀ xs m Q X,
      Γ ro g.name g.as g.rs xs m Q X → Func.wpRo ro (Γ ro) g.body xs m Q X := fun g hg => by
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hg
    exact (hMod.fnsOk ro hconf pre g post hsplit).2.2.2
  exact M.fnSpecRo mod hfs h ro (Γ ro) k₀ hc hu hnd hwf hwp hext hext_uniq hexits htables hro hf

end CompiledRo

/-- Decidable single-chunk validity check for `compileModuleRoAux`. -/
@[expose] def checkCompileRo (T : Target) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) : Bool :=
  match compileModuleRoAux T.toIsa T.frame.raBytes extCallees exits nX tables fs hints with
  | .error _ => false
  | .ok (_, bounds) =>
    bounds.all (fun p => Nat.ble p.2 maxBound) &&
    (fs.map Fn.name).all (fun nm => (lookupFnBound bounds nm).isSome)

/-- Construct a `CompiledRo` certificate from pre-materialized literal `fnCode` and `bounds`
(avoiding kernel re-evaluation of `compileModuleRoAux` in downstream checks). -/
@[expose] def compileCheckedRoLit (T : Target) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (fnCode : List T.Directive) (bounds : List (Sym × Nat))
    (hcm : compileModuleRoAux T.toIsa T.frame.raBytes extCallees exits nX tables fs hints =
      .ok (fnCode, bounds))
    (hmeta : (bounds.all (fun p => Nat.ble p.2 maxBound) &&
      (fs.map Fn.name).all (fun nm => (lookupFnBound bounds nm).isSome)) = true) :
    CompiledRo T extCallees exits nX tables fs hints maxBound where
  fnCode := fnCode
  bounds := bounds
  compileAux_eq := hcm
  bound_mem := fun hnm => by
    have hp := (Bool.and_eq_true _ _).mp hmeta
    have his := List.all_eq_true.mp hp.2 _ hnm
    cases hlk : lookupFnBound bounds _ with
    | none => simp [hlk] at his
    | some _ => exact lookupFnBound_mem hlk
  bound_le := fun nm => by
    have hp := (Bool.and_eq_true _ _).mp hmeta
    cases hlk : lookupFnBound bounds nm with
    | none => simp
    | some v =>
      simpa using Nat.le_of_ble_eq_true
        (List.all_eq_true.mp hp.1 (nm, v) (lookupFnBound_mem hlk))

/-- Construct a `CompiledRo` certificate from `checkCompileRo = true`. -/
@[expose] def compileCheckedRo (T : Target) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (h : checkCompileRo T extCallees exits nX tables fs hints maxBound = true) :
    CompiledRo T extCallees exits nX tables fs hints maxBound := by
  unfold checkCompileRo at h
  cases hres : compileModuleRoAux T.toIsa T.frame.raBytes extCallees exits nX tables fs hints with
  | error _ => rw [hres] at h; cases h
  | ok cb =>
    rcases cb with ⟨fnCode, bounds⟩
    rw [hres] at h
    simp only [Bool.and_eq_true] at h
    exact {
      fnCode
      bounds
      compileAux_eq := hres
      bound_mem := fun hnm => by
        have his := List.all_eq_true.mp h.2 _ hnm
        cases hlk : lookupFnBound bounds _ with
        | none => simp [hlk] at his
        | some _ => exact lookupBound_mem_sym hlk
      bound_le := fun nm => by
        cases hlk : lookupFnBound bounds nm with
        | none => simp
        | some v =>
          simpa using Nat.le_of_ble_eq_true
            (List.all_eq_true.mp h.1 (nm, v) (lookupFnBound_mem hlk))
    }
where
  lookupBound_mem_sym {bs : List (Sym × Nat)} {nm : Sym} {v : Nat}
      (hlk : lookupFnBound bs nm = some v) : (nm, v) ∈ bs :=
    lookupFnBound_mem hlk

/-! ## 5. Multi-Chunk SLRO Linking Certificate (`CompiledChunkRo` & `LinkedCertTablesRo`) -/

/-- One pre-compiled SLRO chunk participating in a multi-chunk `LinkedCertTablesRo`. -/
structure CompiledChunkRo (T : Target) (tables : List CallTable)
    (exits : List Sym) (nX : Nat) where
  extCallees : List (SigEntry × Nat)
  fs : List Fn
  hints : List T.toIsa.Hints
  maxBound : Nat
  compiled : CompiledRo T extCallees exits nX tables fs hints maxBound

@[expose] def chunksFnsRo {T : Target} {tables : List CallTable} {exits : List Sym} {nX : Nat} :
    List (CompiledChunkRo T tables exits nX) → List Fn
  | [] => []
  | c :: cs => c.fs ++ chunksFnsRo cs

@[expose] def chunksHintsRo {T : Target} {tables : List CallTable} {exits : List Sym} {nX : Nat} :
    List (CompiledChunkRo T tables exits nX) → List T.toIsa.Hints
  | [] => []
  | c :: cs => c.hints ++ chunksHintsRo cs

@[expose] def chunksFnCodeRo {T : Target} {tables : List CallTable} {exits : List Sym} {nX : Nat} :
    List (CompiledChunkRo T tables exits nX) → List T.Directive
  | [] => []
  | c :: cs => c.compiled.fnCode ++ chunksFnCodeRo cs

@[expose] def chunksBoundsRo {T : Target} {tables : List CallTable} {exits : List Sym} {nX : Nat} :
    List (CompiledChunkRo T tables exits nX) → List (Sym × Nat)
  | [] => []
  | c :: cs => c.compiled.bounds ++ chunksBoundsRo cs

@[expose] def chunksMaxBoundRo {T : Target} {tables : List CallTable} {exits : List Sym}
    {nX : Nat} : List (CompiledChunkRo T tables exits nX) → Nat
  | [] => 0
  | c :: cs => Nat.max c.maxBound (chunksMaxBoundRo cs)

private theorem sigBoundsRo_cons (f : Fn) (fs : List Fn) (b : Nat) (bs : List (Sym × Nat))
    (hnd : f.name ∉ fs.map Fn.name) :
    (f :: fs).map (fun g => (g.sig, (lookupFnBound ((f.name, b) :: bs) g.name).getD 0)) =
      (f.sig, b) :: fs.map (fun g => (g.sig, (lookupFnBound bs g.name).getD 0)) := by
  have hhd : (f.sig, (lookupFnBound ((f.name, b) :: bs) f.name).getD 0) = (f.sig, b) := by
    dsimp only [lookupFnBound]; simp
  rw [List.map_cons, hhd]
  refine congrArg (_ :: ·) (List.map_congr_left fun g hg => ?_)
  have hne : (f.name == g.name) = false :=
    beq_false_of_ne fun e => hnd (e ▸ List.mem_map_of_mem hg)
  dsimp only [lookupFnBound]; simp [hne]

private theorem lookupBound_cons_swap_ro :
    ∀ {xs ys : List (SigEntry × Nat)} {p : SigEntry × Nat},
      (∀ q ∈ xs, q.1.1 ≠ p.1.1) → ∀ (g : SigEntry),
      lookupBound (xs ++ p :: ys) g = lookupBound (p :: (xs ++ ys)) g
  | [], _, _, _, _ => rfl
  | q :: xs, ys, p, hnd, g => by
    have hq_ne : q.1.1 ≠ p.1.1 := hnd q List.mem_cons_self
    have ih := lookupBound_cons_swap_ro (ys := ys)
      (fun r hr => hnd r (List.mem_cons_of_mem q hr)) g
    cases hp : SigEntry.beq p.1 g <;> cases hq : SigEntry.beq q.1 g
    · dsimp only [lookupBound] at ih ⊢; simpa only [List.cons_append, List.find?, hq, hp] using ih
    · dsimp only [lookupBound]; simp only [List.cons_append, List.find?, hq, hp]
    · dsimp only [lookupBound] at ih ⊢; simpa only [List.cons_append, List.find?, hq, hp] using ih
    · exact absurd (congrArg Prod.fst ((SigEntry.beq_iff_eq.mp hq).trans
        (SigEntry.beq_iff_eq.mp hp).symm)) hq_ne

private theorem calleesBound_mono_ro {F raBytes : Nat} {ext₁ ext₂ : List (SigEntry × Nat)}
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
        rw [hmono g bg h1, calleesBound_mono_ro hmono h2]; dsimp only; rw [h]

private theorem checkAndBoundExtTables_mono_ro {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {ext₁ ext₂ : List (SigEntry × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg)
    {h : I.Hints} {ext : Rega.Ext} {ftbls : List CallTable} {b : Nat}
    (hc : checkAndBoundExtTables I raBytes exits nX ext₁ h ext ftbls = some b) :
    checkAndBoundExtTables I raBytes exits nX ext₂ h ext ftbls = some b := by
  dsimp only [checkAndBoundExtTables] at hc ⊢
  cases hcb : calleesBound (Rega.effFrame I h ext ftbls) raBytes ext₁ ext.callees with
  | none => simp [hcb] at hc
  | some _ => rw [hcb] at hc; rw [calleesBound_mono_ro hmono hcb]; exact hc

private theorem lookupBound_cons_mono_ro {s : SigEntry} {b : Nat}
    {ext₁ ext₂ : List (SigEntry × Nat)}
    (hmono : ∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) :
    ∀ g bg,
      lookupBound ((s, b) :: ext₁) g = some bg → lookupBound ((s, b) :: ext₂) g = some bg := by
  intro g bg hg; dsimp only [lookupBound] at hg ⊢; simp only [List.find?] at hg ⊢
  cases hbeq : SigEntry.beq s g <;> simp only [hbeq] at hg ⊢
  · exact hmono g bg hg
  · exact hg

theorem compileModuleRoAux_mono {I : Isa} {raBytes : Nat} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} :
    ∀ {ext₁ ext₂ : List (SigEntry × Nat)} {fs : List Fn} {hs : List I.Hints}
      {res : List I.Directive × List (Sym × Nat)},
      (∀ g bg, lookupBound ext₁ g = some bg → lookupBound ext₂ g = some bg) →
      compileModuleRoAux I raBytes ext₁ exits nX tables fs hs = .ok res →
      compileModuleRoAux I raBytes ext₂ exits nX tables fs hs = .ok res
  | _, _, [], [], _, _, h => h
  | _, _, [], _ :: _, _, _, h | _, _, _ :: _, [], _, _, h => by
    dsimp only [compileModuleRoAux] at h; cases h
  | ext₁, ext₂, f :: fs, hint :: hs, _, hmono, h => by
    dsimp only [compileModuleRoAux] at h ⊢
    cases ht : checkTablesIn f.tables tables with
    | false => simp [ht] at h
    | true =>
      simp only [ht, ↓reduceIte] at h ⊢
      cases hl : Rega.lowerFn I hint f.ext f f.tables with
      | error _ => simp [hl] at h
      | ok c =>
        cases hcb : checkAndBoundExtTables I raBytes exits nX ext₁ hint f.ext f.tables with
        | none => simp [hl, hcb] at h
        | some b =>
          rw [hl, hcb] at h
          rw [checkAndBoundExtTables_mono_ro hmono hcb]
          dsimp only at h ⊢
          cases hrest : compileModuleRoAux I raBytes ((f.sig, b) :: ext₁) exits nX tables fs hs with
          | error _ => simp [hrest] at h
          | ok _ =>
            rw [hrest] at h
            rwa [compileModuleRoAux_mono (lookupBound_cons_mono_ro hmono) hrest]

theorem compileModuleRoAux_append {I : Isa} {raBytes : Nat} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} :
    ∀ {ext₀ ext₂ : List (SigEntry × Nat)} {fs₁ : List Fn} {hs₁ : List I.Hints}
      {fs₂ : List Fn} {hs₂ : List I.Hints} {c₁ c₂ : List I.Directive} {b₁ b₂ : List (Sym × Nat)},
      compileModuleRoAux I raBytes ext₀ exits nX tables fs₁ hs₁ = .ok (c₁, b₁) →
      compileModuleRoAux I raBytes ext₂ exits nX tables fs₂ hs₂ = .ok (c₂, b₂) →
      (fs₁.map Fn.name).Nodup →
      (∀ g bg, lookupBound ext₂ g = some bg →
        lookupBound (fs₁.map (fun f => (f.sig, (lookupFnBound b₁ f.name).getD 0)) ++ ext₀) g =
          some bg) →
      compileModuleRoAux I raBytes ext₀ exits nX tables (fs₁ ++ fs₂) (hs₁ ++ hs₂) =
        .ok (c₁ ++ c₂, b₁ ++ b₂)
  | _, _, [], [], _, _, _, _, _, _, h₁, h₂, _, hsig => by
    dsimp only [compileModuleRoAux] at h₁; cases h₁; simp only [List.nil_append]
    exact compileModuleRoAux_mono (by simpa using hsig) h₂
  | _, _, [], _ :: _, _, _, _, _, _, _, h₁, _, _, _
  | _, _, _ :: _, [], _, _, _, _, _, _, h₁, _, _, _ => by
    dsimp only [compileModuleRoAux] at h₁; cases h₁
  | ext₀, ext₂, f :: fs₁, hint :: hs₁, fs₂, hs₂, _, _, _, _, h₁, h₂, hnd, hsig => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [compileModuleRoAux, List.cons_append] at h₁ ⊢
    cases ht : checkTablesIn f.tables tables with
    | false => simp [ht] at h₁
    | true =>
      simp only [ht, ↓reduceIte] at h₁ ⊢
      cases hl : Rega.lowerFn I hint f.ext f f.tables with
      | error _ => simp [hl] at h₁
      | ok c =>
        cases hcb : checkAndBoundExtTables I raBytes exits nX ext₀ hint f.ext f.tables with
        | none => simp [hl, hcb] at h₁
        | some b =>
          simp only [hl, hcb] at h₁ ⊢
          cases hrest : compileModuleRoAux I raBytes ((f.sig, b) :: ext₀)
              exits nX tables fs₁ hs₁ with
          | error _ => simp [hrest] at h₁
          | ok res =>
            rcases res with ⟨cs₁, bs₁⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h₁
            rcases h₁ with ⟨rfl, rfl⟩
            have hsb := sigBoundsRo_cons f fs₁ b bs₁ hnd.1
            have hsig' : ∀ g bg, lookupBound ext₂ g = some bg →
                lookupBound
                  (fs₁.map (fun g => (g.sig, (lookupFnBound bs₁ g.name).getD 0)) ++
                    ((f.sig, b) :: ext₀)) g = some bg := by
              intro g bg hg
              rw [lookupBound_cons_swap_ro (fun q hq e => by
                rcases List.mem_map.mp hq with ⟨fn, hfn, rfl⟩
                dsimp only [Fn.sig] at e
                exact hnd.1 (e ▸ List.mem_map_of_mem hfn)) g]
              have h0 := hsig g bg hg
              rwa [hsb, List.cons_append] at h0
            rw [compileModuleRoAux_append hrest h₂ hnd.2 hsig']
            simp only [List.append_assoc, List.cons_append]

/-- Check that every `(sig, b)` entry of `sub` resolves identically in `sup`. -/
@[expose] def checkExtSubsetRo (sub sup : List (SigEntry × Nat)) : Bool :=
  sub.all fun p => lookupBound sup p.1 == some p.2

private theorem lookupBound_sub_of_check {sub sup : List (SigEntry × Nat)}
    (h : checkExtSubsetRo sub sup = true) :
    ∀ g bg, lookupBound sub g = some bg → lookupBound sup g = some bg := by
  intro g bg hlk
  have hmem := lookupBound_mem hlk
  have hall := List.all_eq_true.mp h (g, bg) hmem
  exact beq_iff_eq.mp hall

/-- Check that every chunk in `cs` has its `extCallees` covered by accumulated prior chunks plus
`ext₀`, and that all chunk function names are pairwise distinct. -/
@[expose] def checkLinkChunksRo {T : Target} {tables : List CallTable} {exits : List Sym}
    {nX : Nat} : List (SigEntry × Nat) → List (CompiledChunkRo T tables exits nX) → Bool
  | _, [] => true
  | acc, c :: cs =>
    checkExtSubsetRo c.extCallees acc &&
    checkLinkChunksRo (c.compiled.sigBounds ++ acc) cs

@[expose] def checkLinkListRo {T : Target} {tables : List CallTable} {exits : List Sym}
    {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (cs : List (CompiledChunkRo T tables exits nX)) : Bool :=
  stringsNodup ((chunksFnsRo cs).map Fn.name) && checkLinkChunksRo ext₀ cs

theorem linkChunksRo_aux {T : Target} {tables : List CallTable} {exits : List Sym}
    {nX : Nat} :
    ∀ (ext₀ : List (SigEntry × Nat)) (cs : List (CompiledChunkRo T tables exits nX)),
      ((chunksFnsRo cs).map Fn.name).Nodup →
      checkLinkChunksRo ext₀ cs = true →
      compileModuleRoAux T.toIsa T.frame.raBytes ext₀ exits nX tables
        (chunksFnsRo cs) (chunksHintsRo cs) =
        .ok (chunksFnCodeRo cs, chunksBoundsRo cs)
  | _, [], _, _ => rfl
  | ext₀, c :: cs, hnd, hchk => by
    simp only [checkLinkChunksRo, Bool.and_eq_true] at hchk
    simp only [chunksFnsRo, List.map_append] at hnd
    obtain ⟨hndC, hndRest, _⟩ := List.nodup_append.mp hnd
    have hc1 := compileModuleRoAux_mono (lookupBound_sub_of_check hchk.1) c.compiled.compileAux_eq
    have hrest := linkChunksRo_aux (c.compiled.sigBounds ++ ext₀) cs hndRest hchk.2
    exact compileModuleRoAux_append hc1 hrest hndC (fun _ _ h => h)

private theorem lookupFnBound_append_left_ro :
    ∀ {bs₁ bs₂ : List (Sym × Nat)} {nm : Sym},
      nm ∈ bs₁.map Prod.fst → lookupFnBound (bs₁ ++ bs₂) nm = lookupFnBound bs₁ nm
  | [], _, _, h => nomatch h
  | (k, _) :: bs₁, _, nm, h => by
    dsimp only [lookupFnBound]; simp only [List.cons_append, List.find?]
    cases hbeq : k == nm
    · rcases List.mem_cons.mp h with rfl | h'
      · simp at hbeq
      · exact lookupFnBound_append_left_ro h'
    · rfl

private theorem lookupFnBound_append_right_ro :
    ∀ {bs₁ bs₂ : List (Sym × Nat)} {nm : Sym},
      nm ∉ bs₁.map Prod.fst → lookupFnBound (bs₁ ++ bs₂) nm = lookupFnBound bs₂ nm
  | [], _, _, _ => rfl
  | (k, _) :: _, _, nm, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    dsimp only [lookupFnBound]
    simp only [List.cons_append, List.find?, beq_false_of_ne (Ne.symm h.1)]
    exact lookupFnBound_append_right_ro h.2

theorem chunksBoundsRo_mem {T : Target} {tables : List CallTable} {exits : List Sym}
    {nX : Nat} :
    ∀ (cs : List (CompiledChunkRo T tables exits nX)),
      ((chunksFnsRo cs).map Fn.name).Nodup →
      ∀ {nm : Sym}, nm ∈ (chunksFnsRo cs).map Fn.name →
        (nm, (lookupFnBound (chunksBoundsRo cs) nm).getD 0) ∈ chunksBoundsRo cs
  | [], _, _, h => nomatch h
  | c :: cs, hnd, nm, hmem => by
    simp only [chunksFnsRo, List.map_append] at hnd hmem
    obtain ⟨_, hndRest, hdisj⟩ := List.nodup_append.mp hnd
    have hnames : c.compiled.bounds.map Prod.fst = c.fs.map Fn.name := c.compiled.bounds_names
    dsimp only [chunksBoundsRo]
    rcases List.mem_append.mp hmem with hmC | hmR
    · rw [lookupFnBound_append_left_ro (hnames ▸ hmC)]
      exact List.mem_append_left _ (c.compiled.bound_mem hmC)
    · have hnotB : nm ∉ c.compiled.bounds.map Prod.fst := by
        rw [hnames]; intro h1; exact hdisj nm h1 nm hmR rfl
      rw [lookupFnBound_append_right_ro hnotB]
      exact List.mem_append_right _ (chunksBoundsRo_mem cs hndRest hmR)

theorem chunksBoundsRo_le {T : Target} {tables : List CallTable} {exits : List Sym}
    {nX : Nat} :
    ∀ (cs : List (CompiledChunkRo T tables exits nX)) (nm : Sym),
      (lookupFnBound (chunksBoundsRo cs) nm).getD 0 ≤ chunksMaxBoundRo cs
  | [], _ => Nat.le_refl 0
  | c :: cs, nm => by
    dsimp only [chunksBoundsRo, chunksMaxBoundRo]
    by_cases hm : nm ∈ c.compiled.bounds.map Prod.fst
    · rw [lookupFnBound_append_left_ro hm]
      exact Nat.le_trans (c.compiled.bound_le nm) (Nat.le_max_left _ _)
    · rw [lookupFnBound_append_right_ro hm]
      exact Nat.le_trans (chunksBoundsRo_le cs nm) (Nat.le_max_right _ _)

/-- Link a validated list of SLRO chunks into a single `CompiledRo`. -/
@[expose] def linkCompiledListRo {T : Target} {tables : List CallTable} {exits : List Sym}
    {nX : Nat} (ext₀ : List (SigEntry × Nat))
    (cs : List (CompiledChunkRo T tables exits nX))
    (hchk : checkLinkListRo ext₀ cs = true) :
    CompiledRo T ext₀ exits nX tables (chunksFnsRo cs) (chunksHintsRo cs) (chunksMaxBoundRo cs) :=
  let hparts := Bool.and_eq_true _ _ |>.mp hchk
  let hnd := stringsNodup_nodup hparts.1
  { fnCode := chunksFnCodeRo cs
    bounds := chunksBoundsRo cs
    compileAux_eq := linkChunksRo_aux ext₀ cs hnd hparts.2
    bound_mem := chunksBoundsRo_mem cs hnd
    bound_le := chunksBoundsRo_le cs }

/-- Multi-chunk SLRO module compilation & linking certificate supporting `.rodata`, `.callTable`,
`.stackalloc`, open `ext₀` external callees, and `exits`. -/
structure LinkedCertTablesRo (T : Target) (mod : Module) (tables : List CallTable := [])
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) where
  chunks : List (CompiledChunkRo T tables exits nX)
  linkCheck : checkLinkListRo ext₀ chunks = true
  fns_eq : mod.fns = chunksFnsRo chunks
  maxBound_le : chunksMaxBoundRo chunks ≤ maxBound

namespace LinkedCertTablesRo

variable {T : Target} {mod : Module} {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

@[expose] def compiled (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound) :
    CompiledRo T ext₀ exits nX tables (chunksFnsRo cert.chunks)
      (chunksHintsRo cert.chunks) (chunksMaxBoundRo cert.chunks) :=
  linkCompiledListRo ext₀ cert.chunks cert.linkCheck

@[expose] def fnCode (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound) :
    List T.Directive :=
  cert.compiled.fnCode

@[expose] def code (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound) :
    List T.Directive :=
  cert.compiled.code

@[expose] def tablesList (_cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound) :
    List CallTable :=
  tables

@[expose] def bounds (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound) :
    List (Sym × Nat) :=
  cert.compiled.bounds

@[expose] def bound (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound) (nm : Sym) :
    Nat :=
  cert.compiled.bound nm

theorem bound_le_max (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound) (nm : Sym) :
    cert.bound nm ≤ maxBound :=
  Nat.le_trans (cert.compiled.bound_le_max nm) cert.maxBound_le

theorem tables_infix (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound)
    {prog : List T.Directive} {k₀ : Nat} (hc : cert.code.IsInfixAt prog k₀) :
    (emitTables T.toIsa tables).IsInfixAt prog (k₀ + cert.fnCode.length) :=
  cert.compiled.tables_infix hc

/-- Convenience 1-chunk `LinkedCertTablesRo` builder from a single `CompiledRo`. -/
@[expose] def ofSingle {hints : List T.toIsa.Hints}
    (M : CompiledRo T ext₀ exits nX tables mod.fns hints maxBound)
    (hlink : checkLinkListRo ext₀ [⟨ext₀, mod.fns, hints, maxBound, M⟩] = true) :
    LinkedCertTablesRo T mod tables ext₀ exits nX maxBound where
  chunks := [⟨ext₀, mod.fns, hints, maxBound, M⟩]
  linkCheck := hlink
  fns_eq := by simp [chunksFnsRo]
  maxBound_le := by simp [chunksMaxBoundRo]

/-- Extract `Target.FnSpecRo` for any function `f ∈ mod.fns` on any host embedding `cert.code`,
threading non-empty `ext₀`, `tables`, `exits`, and SLRO `ro`. -/
theorem fnSpecRo [PostPairOkTablesRo T]
    (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (ro : RoState) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hnd : (mod.fns.map Fn.name).Nodup)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wpRo ro Γ f.body xs m Q X)
    (hext : ∀ p ∈ ext₀, T.FnSpecRo h ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpecRo h ro f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.compiled.fnSpecRo mod cert.fns_eq h ro Γ k₀ hc hu hnd hwf hwp hext hext_uniq hexits
    htables hro hf

/-- Extract `Target.FnSpecRo` directly from `ModuleOkRo Γ mod` and `RoState.Conforms mod ro`. -/
theorem fnSpecRo_of_moduleOkRo [PostPairOkTablesRo T]
    (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (ro : RoState) (Γ : RoState → Env)
    (hMod : ModuleOkRo Γ mod) (hconf : RoState.Conforms mod ro)
    (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hext : ∀ p ∈ ext₀, T.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.compiled.fnSpecRo_of_moduleOkRo mod cert.fns_eq h ro Γ hMod hconf k₀ hc hu
    hext hext_uniq hexits htables hro hf

end LinkedCertTablesRo

end LeanQbe.T.Mix

end
