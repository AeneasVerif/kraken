/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertScc

/-!
# Unified Generalized Module Compilation Certificates (`LeanQbe.T.MainCertGen`)

Pure, architecture-independent (`0` `Amd64`/`Arm64`, `0` `Live`/`Spill`/`MainHints`, `<= std3`)
unified compilation certificates collapsing `LinkedCert`, `LinkedCertTables`, `LinkedCertScc`,
`LinkedCertSccTables`, and direct SLRO + `fnAddr` + `callInd` certificates behind `LinkedCertGen`:

* `DirectCertGen`: multi-chunk direct generalized certificate (`CompiledChunkGen`) with
  `tables_infix`, `fnSpecGen_of_moduleOkRoInd`, and `fnSpecGen_of_stratified`.
* `LinkedCertGen`: unified certificate sum with zero-recompilation coercions
  `LinkedCert.toGen`, `LinkedCertTables.toGen`, `LinkedCertScc.toGen`, and
  `LinkedCertSccTables.toGen`, leaving all legacy `LinkedCert*` types and `LeanQbe/Claims/*`
  untouched.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std Std.ExtHashMap

/-! ## 1. Direct Generalized Certificate (`DirectCertGen`) -/

/-- Multi-chunk direct generalized module certificate (`ctx.runMid = false`) supporting `.roAddr`,
`.fnAddr`, `.callTable`, `.callInd`, `.stackalloc`, and open external callees. -/
structure DirectCertGen (T : Target) (ctx : CompileCtx) (mod : Module)
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) where
  chunks : List (CompiledChunkGen T ctx exits nX)
  linkCheck : checkLinkListGenAux ext₀ chunks = true
  fns_eq : mod.fns = chunks.flatMap (·.fns)
  maxBound_le : chunks.foldl (fun acc c => Nat.max acc c.maxBound) 0 ≤ maxBound

namespace DirectCertGen

variable {T : Target} {ctx : CompileCtx} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

/-- Linked single `CompiledGen` obtained with zero recompilation. -/
@[expose] def compiled (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound) :
    CompiledGen T ctx ext₀ exits nX
      (cert.chunks.flatMap (·.fns))
      (cert.chunks.flatMap (·.hints))
      (cert.chunks.foldl (fun acc c => Nat.max acc c.maxBound) 0) :=
  linkCompiledListGen ext₀ cert.chunks cert.linkCheck

/-- Emitted function code before any trailing trampoline tables. -/
@[expose] def fnCode (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound) : List T.Directive :=
  cert.compiled.fnCode

/-- Full emitted directive stream (`fnCode`, plus `emitTables` when `ctx.tables` is non-empty). -/
@[expose] def code (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound) : List T.Directive :=
  cert.compiled.code

/-- Verified per-function stack-bound map. -/
@[expose] def bounds (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound) : List (Sym × Nat) :=
  cert.compiled.bounds

/-- Verified stack bound of function `nm`. -/
@[expose] def bound (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound) (nm : Sym) : Nat :=
  cert.compiled.bound nm

theorem bound_le_max (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound) (nm : Sym) :
    cert.bound nm ≤ maxBound :=
  Nat.le_trans (cert.compiled.bound_le_max nm) cert.maxBound_le

theorem bounds_names (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound) :
    cert.bounds.map Prod.fst = mod.fns.map Fn.name := by
  rw [show cert.bounds = cert.compiled.bounds from rfl,
    compileModuleGenDirectAux_bounds_names cert.compiled.direct_eq,
    congrArg (List.map Fn.name) cert.fns_eq.symm]

theorem bounds_nodup (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound)
    (hnd : (mod.fns.map Fn.name).Nodup) : (cert.bounds.map Prod.fst).Nodup :=
  cert.bounds_names ▸ hnd

theorem tables_infix (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound)
    {prog : List T.Directive} {k₀ : Nat} (hc : cert.code.IsInfixAt prog k₀) :
    (emitTables T.toIsa ctx.tables).IsInfixAt prog (k₀ + cert.fnCode.length) :=
  cert.compiled.tables_infix hc

private theorem bound_mem_of_fn_mem {fs : List Fn} {bs : List (Sym × Nat)}
    (hnames : bs.map Prod.fst = fs.map Fn.name) (hnd : (fs.map Fn.name).Nodup)
    {f : Fn} (hf : f ∈ fs) :
    (f.name, (lookupFnBound bs f.name).getD 0) ∈ bs := by
  have hmemName : f.name ∈ bs.map Prod.fst := hnames ▸ List.mem_map_of_mem hf
  obtain ⟨p, hpMem, hpFst⟩ := List.mem_map.mp hmemName
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpMem
  have hndBs : (bs.map Prod.fst).Nodup := hnames ▸ hnd
  have hlk := lookupFnBound_getElem_nodup hndBs hi
  rw [hpFst] at hlk
  have hget : (lookupFnBound bs f.name).getD 0 = bs[i].2 := by rw [hlk]; rfl
  rw [hget, ← hpFst]
  exact List.getElem_mem hi

private theorem fn_eq_of_name_eq :
    ∀ {fs : List Fn} (_hnd : (fs.map Fn.name).Nodup) {f f' : Fn},
      f ∈ fs → f' ∈ fs → f'.name = f.name → f' = f
  | [], _, _, _, hf, _, _ => nomatch hf
  | g :: rest, hnd, f, f', hf, hf', hnm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hfR <;> rcases List.mem_cons.mp hf' with rfl | hf'R
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem hf'R) hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem hfR) hnd.1
    · exact fn_eq_of_name_eq hnd.2 hfR hf'R hnm

/-- Single-chunk helper constructor for `DirectCertGen`. -/
@[expose] def ofSingle (hints : List T.toIsa.Hints) (fnCode : List T.Directive)
    (bounds : List (Sym × Nat))
    (hdir : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes ext₀ exits nX mod.fns hints =
      .ok (fnCode, bounds))
    (hle : ∀ p ∈ bounds, p.2 ≤ maxBound) :
    DirectCertGen T ctx mod ext₀ exits nX maxBound where
  chunks := [CompiledChunkGen.mk ext₀ mod.fns hints maxBound ⟨fnCode, bounds, hdir, hle⟩]
  linkCheck := by simp [checkLinkListGenAux]
  fns_eq := by simp
  maxBound_le := by simp

/-- Lift `ModuleOkRoInd Γ Ψ mod` to `Target.FnSpecGen` for every function `f ∈ mod.fns` on any
host embedding `cert.code`. -/
theorem fnSpecGen_of_moduleOkRoInd [PostPairOkGen T]
    (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound)
    {host : T.mach.Host} {ro : RoState} {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv}
    {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ mod)
    (hconf : RoState.ConformsAt mod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : cert.code.IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcs : ctx.caps.allowCallInd = true → T.CodeSpecOk host ro (Ψ ro) ctx.indBudget nX)
    (hext : ∀ p ∈ ext₀, T.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_eq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined host f.name ∧
      T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (cert.bound f.name) nX := by
  have hfnCode_inf : cert.fnCode.IsInfixAt (T.mach.prog host) k₀ := by
    dsimp only [DirectCertGen.code, CompiledGen.code] at hc
    cases hts : ctx.tables with
    | nil => rw [hts] at hc; exact hc
    | cons _ _ => rw [hts] at hc; exact (List.IsInfixAt.append hc).1
  have hndFns : (mod.fns.map Fn.name).Nodup := by
    have hnd := hmod.allNodup
    dsimp only [Module.allNamesNodup, Module.allNames, Module.names] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
  have hfnsOk : ∀ g ∈ mod.fns, g.Wf ∧
      ∀ xs m P E, Γ ro g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ ro) g.body xs m P E := by
    intro g hg
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hg
    obtain ⟨hwf, _, _, hwp⟩ := hmod.fnsOk ro hconf hcodeConf pre g post hsp
    exact ⟨hwf, hwp⟩
  have hdir : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes ext₀ exits nX mod.fns
      (cert.chunks.flatMap (·.hints)) = .ok (cert.fnCode, cert.bounds) := by
    rw [cert.fns_eq]; exact cert.compiled.direct_eq
  have hpMem : (f.name, cert.bound f.name) ∈ cert.bounds :=
    bound_mem_of_fn_mem cert.bounds_names hndFns hf
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compileGenDirectAux_sound ctx host ro (Γ ro) (Ψ ro) exits nX hexits htables hro hca hcs
      hdir hfnCode_inf hu hndFns hfnsOk hext hext_eq hext_disj (f.name, cert.bound f.name) hpMem
  have hfeq : f' = f := fn_eq_of_name_eq hndFns hf hf' hnm.symm
  subst hfeq
  exact ⟨hdef, hspec⟩

/-- Lift a stratified indirect-call module directly to `Target.FnSpecGen` for every `f ∈ mod.fns`
in one single pass, allowing each function to call any preceding function whose compiled bound
is `≤ ctx.indBudget` as well as any external callback in `Ψ_ext`. -/
theorem fnSpecGen_of_stratified [PostPairOkGen T]
    (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound)
    {host : T.mach.Host} {ro : RoState} {Γ : Env} {Ψ_ext : CodeSpecEnv} {k₀ : Nat}
    (hindFit : ctx.indBudget + T.frame.raBytes ≤ 2 ^ 64)
    (hc : cert.code.IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host)
    (hndFns : (mod.fns.map Fn.name).Nodup)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcsExt : T.CodeSpecOk host ro Ψ_ext ctx.indBudget nX)
    (hfns : ∀ pre f post, mod.fns = pre ++ f :: post →
      f.Wf ∧
      ∀ xs m P E, Γ f.name f.as f.rs xs m P E →
        Func.wpRoInd ro Γ
          (codeSpecOfBounds ro Γ ctx.indBudget
            ((pre.zipWith (fun g b => (g.sig, b))
              (cert.bounds.take pre.length |>.map Prod.snd)).reverse ++ ext₀) Ψ_ext)
          f.body xs m P E)
    (hext : ∀ p ∈ ext₀, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_eq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined host f.name ∧
      T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
        (Γ f.name f.as f.rs) (cert.bound f.name) nX := by
  have hfnCode_inf : cert.fnCode.IsInfixAt (T.mach.prog host) k₀ := by
    dsimp only [DirectCertGen.code, CompiledGen.code] at hc
    cases hts : ctx.tables with
    | nil => rw [hts] at hc; exact hc
    | cons _ _ => rw [hts] at hc; exact (List.IsInfixAt.append hc).1
  have hdir : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes ext₀ exits nX mod.fns
      (cert.chunks.flatMap (·.hints)) = .ok (cert.fnCode, cert.bounds) := by
    rw [cert.fns_eq]; exact cert.compiled.direct_eq
  have hpMem : (f.name, cert.bound f.name) ∈ cert.bounds :=
    bound_mem_of_fn_mem cert.bounds_names hndFns hf
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compileGenDirectAux_sound_stratified ctx host ro Γ Ψ_ext exits nX hindFit hexits htables
      hro hca hcsExt hdir hfnCode_inf hu hndFns hfns hext hext_eq hext_disj
      (f.name, cert.bound f.name) hpMem
  have hfeq : f' = f := fn_eq_of_name_eq hndFns hf hf' hnm.symm
  subst hfeq
  exact ⟨hdef, hspec⟩

end DirectCertGen

/-! ## 2. Unified `LinkedCertGen` & Zero-Recompilation Legacy Coercions -/

/-- Unified module compilation certificate subsuming direct SLRO/`fnAddr`/`callInd` compilation
and all four legacy `LinkedCert*` flavors without modifying any legacy certificate type. -/
inductive LinkedCertGen (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (ctx : CompileCtx) (mod : Module)
    (ext₀ : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0)
    (maxBound : Nat := 2048) (extSigs : List SigEntry := mod.externs.map Extern.sig) : Type 1 where
  | direct (cert : DirectCertGen T ctx mod ext₀ exits nX maxBound)
  | legacy (hctx : ctx = CompileCtx.legacy)
      (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
  | legacyTables (hctx : ctx = CompileCtx.tablesOnly ctx.tables)
      (cert : LinkedCertTables T L lt hcl mod ctx.tables ext₀ exits nX maxBound)
  | legacyScc (hctx : ctx = CompileCtx.legacy)
      (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
  | legacySccTables (hctx : ctx = CompileCtx.tablesOnly ctx.tables)
      (cert : LinkedCertSccTables T L lt hcl mod ctx.tables ext₀ exits nX maxBound extSigs)

/-- Zero-recompilation coercion from legacy `LinkedCert` into `LinkedCertGen`. -/
@[expose] noncomputable def LinkedCert.toGen {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound) :
    LinkedCertGen T L lt hcl CompileCtx.legacy mod ext₀ exits nX maxBound :=
  .legacy rfl cert

/-- Zero-recompilation coercion from legacy `LinkedCertTables` into `LinkedCertGen`. -/
@[expose] noncomputable def LinkedCertTables.toGen {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) :
    LinkedCertGen T L lt hcl (CompileCtx.tablesOnly tables) mod ext₀ exits nX maxBound :=
  .legacyTables rfl cert

/-- Zero-recompilation coercion from legacy `LinkedCertScc` into `LinkedCertGen`. -/
@[expose] noncomputable def LinkedCertScc.toGen {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) :
    LinkedCertGen T L lt hcl CompileCtx.legacy mod ext₀ exits nX maxBound extSigs :=
  .legacyScc rfl cert

/-- Zero-recompilation coercion from legacy `LinkedCertSccTables` into `LinkedCertGen`. -/
@[expose] noncomputable def LinkedCertSccTables.toGen {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) :
    LinkedCertGen T L lt hcl (CompileCtx.tablesOnly tables) mod ext₀ exits nX maxBound extSigs :=
  .legacySccTables rfl cert

namespace LinkedCertGen

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {ctx : CompileCtx} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
  {extSigs : List SigEntry}

/-- Full emitted directive stream across all five `LinkedCertGen` variants. -/
@[expose] noncomputable def code
    (cert : LinkedCertGen T L lt hcl ctx mod ext₀ exits nX maxBound extSigs) : List T.Directive :=
  match cert with
  | .direct c => c.code
  | .legacy _ c => c.code
  | .legacyTables _ c => c.code
  | .legacyScc _ c => c.code
  | .legacySccTables _ c => c.code

/-- Function-body directive stream before trailing `emitTables`. -/
@[expose] noncomputable def fnCode
    (cert : LinkedCertGen T L lt hcl ctx mod ext₀ exits nX maxBound extSigs) : List T.Directive :=
  match cert with
  | .direct c => c.fnCode
  | .legacy _ c => c.code
  | .legacyTables _ c => chunksCodeTables c.chunks
  | .legacyScc _ c => c.code
  | .legacySccTables _ c => sccChunksCodeTables c.chunks

/-- Verified per-function stack bound across all five `LinkedCertGen` variants. -/
@[expose] noncomputable def bound
    (cert : LinkedCertGen T L lt hcl ctx mod ext₀ exits nX maxBound extSigs) (nm : Sym) : Nat :=
  match cert with
  | .direct c => c.bound nm
  | .legacy _ c => c.bound nm
  | .legacyTables _ c => c.bound nm
  | .legacyScc _ c => c.bound nm
  | .legacySccTables _ c => c.bound nm

/-- Extract `emitTables T.toIsa ctx.tables` infix placement for any direct `LinkedCertGen`. -/
theorem tables_infix {c : DirectCertGen T ctx mod ext₀ exits nX maxBound}
    {prog : List T.Directive} {k₀ : Nat}
    (hc : (LinkedCertGen.direct (L := L) (lt := lt) (hcl := hcl)
      (extSigs := extSigs) c).code.IsInfixAt prog k₀) :
    (emitTables T.toIsa ctx.tables).IsInfixAt prog (k₀ + c.fnCode.length) :=
  c.tables_infix hc

/-- Direct `ModuleOkRoInd` soundness lift on `LinkedCertGen.direct`. -/
theorem fnSpecGen_of_moduleOkRoInd [PostPairOkGen T]
    {c : DirectCertGen T ctx mod ext₀ exits nX maxBound}
    {host : T.mach.Host} {ro : RoState} {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv}
    {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ mod)
    (hconf : RoState.ConformsAt mod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : (LinkedCertGen.direct (L := L) (lt := lt) (hcl := hcl)
      (extSigs := extSigs) c).code.IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcs : ctx.caps.allowCallInd = true → T.CodeSpecOk host ro (Ψ ro) ctx.indBudget nX)
    (hext : ∀ p ∈ ext₀, T.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_eq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined host f.name ∧
      T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (c.bound f.name) nX :=
  c.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu hexits htables hro hca hcs
    hext hext_eq hext_disj hf

end LinkedCertGen

end LeanQbe.T
