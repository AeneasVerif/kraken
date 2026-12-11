/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.BenchmarkCertKit

/-!
# Arch-Neutral Dual-Architecture Certificate Kit (`LeanQbe.T.DualArchCertKit`)

Strictly architecture-independent (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports,
`0` `Live`/`Spill`/`MainHints` imports, `0` `meta import`, `<= std3`) target descriptors and
paired `SegChunks` / `LinkedCert` / `LinkedCertScc` containers enabling single-file
dual-architecture compilation certificates across Waves 3–8 (declarative command macros
`cert_target_*!` and `dual_*_cert!` live in `LeanQbe.T.DualArchCertElab`).

`BenchAbi.certTarget` and `DualAbiTargets.certTargets` are `@[expose, reducible]`, and
`MainCertMeta.whnfReducibleProj` reduces structure projections on `CertTarget`,
`DualCertTargets`, and `DualAbiTargets` directly to pure `Isa` and `LegalTarget` constants with
`meta import *.Isa` alone (`0` `meta import *.Targ`, preserving firewall Rule M2).
-/

set_option autoImplicit false

namespace LeanQbe.T

open LeanQbe.T.BenchmarkCertKit

public section

/-! ## 1. Arch-Neutral `CertTarget` & `DualCertTargets` Descriptors -/

/-- Arch-neutral target bundle packaging `(T, L, lt, hcl)` for single- and dual-architecture
`SegChunks`, `LinkedCert`, `LinkedCertScc`, and `Compiled` certificate assembly. -/
structure CertTarget where
  T : Target
  L : TargetLayout T
  lt : LegalTarget
  hcl : Rega.LabelClean T.toIsa

/-- Project the reducible `CertTarget` bundle out of any `BenchAbi`. -/
@[expose, reducible] def BenchmarkCertKit.BenchAbi.certTarget (A : BenchAbi) : CertTarget :=
  ⟨A.T, A.L, A.lt, A.hcl⟩

/-- Pair of arch-neutral `CertTarget` descriptors (e.g., SysV x86-64 and AAPCS64 Arm64) for
simultaneous dual-architecture certificate generation and linking. -/
structure DualCertTargets where
  fst : CertTarget
  snd : CertTarget

/-- Pair two `BenchAbi` instances together with their `PostPairOk` witnesses. -/
structure DualAbiTargets where
  fst : BenchAbi
  snd : BenchAbi
  postPairFst : PostPairOk fst.T
  postPairSnd : PostPairOk snd.T

/-- Reducible `DualCertTargets` projection of `DualAbiTargets`. -/
@[expose, reducible] def DualAbiTargets.certTargets (A : DualAbiTargets) : DualCertTargets :=
  ⟨A.fst.certTarget, A.snd.certTarget⟩

/-! ## 2. Paired `DualSegChunks` & `DualLinkedCert` Containers -/

/-- Paired dual-architecture `SegChunks` bundle over `τ : DualCertTargets`. -/
structure DualSegChunks (τ : DualCertTargets) (exits : List Sym := [])
    (nX : Nat := 0) (maxBound : Nat := 2048) where
  fst : SegChunks τ.fst.T τ.fst.lt exits nX maxBound
  snd : SegChunks τ.snd.T τ.snd.lt exits nX maxBound

namespace DualSegChunks

variable {τ : DualCertTargets} {exits : List Sym} {nX maxBound : Nat}

/-- Empty dual-architecture segment chunk bundle. -/
@[expose] def empty : DualSegChunks τ exits nX maxBound :=
  ⟨SegChunks.empty, SegChunks.empty⟩

/-- Concatenate two `DualSegChunks` bundles across both architectures. -/
@[expose] noncomputable def append (s₁ s₂ : DualSegChunks τ exits nX maxBound) :
    DualSegChunks τ exits nX maxBound :=
  ⟨s₁.fst.append s₂.fst, s₁.snd.append s₂.snd⟩

/-- Extract the first-architecture `SegChunks` list. -/
@[expose] def fstList (segs : List (DualSegChunks τ exits nX maxBound)) :
    List (SegChunks τ.fst.T τ.fst.lt exits nX maxBound) :=
  segs.map (·.fst)

/-- Extract the second-architecture `SegChunks` list. -/
@[expose] def sndList (segs : List (DualSegChunks τ exits nX maxBound)) :
    List (SegChunks τ.snd.T τ.snd.lt exits nX maxBound) :=
  segs.map (·.snd)

/-- Zip two equal-length per-architecture `SegChunks` lists into `List (DualSegChunks ...)`. -/
@[expose] def ofPairs :
    List (SegChunks τ.fst.T τ.fst.lt exits nX maxBound) →
    List (SegChunks τ.snd.T τ.snd.lt exits nX maxBound) →
    List (DualSegChunks τ exits nX maxBound)
  | s₁ :: r₁, s₂ :: r₂ => ⟨s₁, s₂⟩ :: ofPairs r₁ r₂
  | _, _ => []

/-- Fold a `List (DualSegChunks ...)` into a single `DualSegChunks`. -/
@[expose] noncomputable def ofList (segs : List (DualSegChunks τ exits nX maxBound)) :
    DualSegChunks τ exits nX maxBound :=
  ⟨SegChunks.ofList (fstList segs), SegChunks.ofList (sndList segs)⟩

/-- When each paired segment covers the same `fns`, `allFns` agrees across both targets. -/
theorem allFns_fst_eq_snd :
    ∀ (segs : List (DualSegChunks τ exits nX maxBound)),
      (∀ s ∈ segs, s.fst.fns = s.snd.fns) →
      SegChunks.allFns (fstList segs) = SegChunks.allFns (sndList segs)
  | [], _ => rfl
  | s :: rest, h => by
    show s.fst.fns ++ SegChunks.allFns (fstList rest) =
      s.snd.fns ++ SegChunks.allFns (sndList rest)
    rw [h s List.mem_cons_self,
      allFns_fst_eq_snd rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

end DualSegChunks

/-- Paired dual-architecture `LinkedCert` over `τ : DualCertTargets` for a shared `mod : Module`
(allowing target-specific initial extern bound tables `extFst` and `extSnd`). -/
structure DualLinkedCert (τ : DualCertTargets) (mod : Module)
    (extFst : List (SigEntry × Nat) := []) (extSnd : List (SigEntry × Nat) := [])
    (exits : List Sym := []) (nX : Nat := 0) (maxBound : Nat := 2048) where
  fst : LinkedCert τ.fst.T τ.fst.L τ.fst.lt τ.fst.hcl mod extFst exits nX maxBound
  snd : LinkedCert τ.snd.T τ.snd.L τ.snd.lt τ.snd.hcl mod extSnd exits nX maxBound

namespace DualLinkedCert

variable {τ : DualCertTargets} {mod : Module}
  {extFst extSnd : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

/-- Assemble a `DualLinkedCert` from two per-target `SegChunks` lists. -/
@[expose] noncomputable def ofSegs
    (segs₁ : List (SegChunks τ.fst.T τ.fst.lt exits nX maxBound))
    (segs₂ : List (SegChunks τ.snd.T τ.snd.lt exits nX maxBound))
    (hfns₁ : mod.fns = SegChunks.allFns segs₁)
    (hfns₂ : mod.fns = SegChunks.allFns segs₂)
    (hlink₁ : checkLinkList τ.fst.L extFst (SegChunks.allChunks segs₁) = true)
    (hlink₂ : checkLinkList τ.snd.L extSnd (SegChunks.allChunks segs₂) = true) :
    DualLinkedCert τ mod extFst extSnd exits nX maxBound :=
  ⟨LinkedCert.ofSegs segs₁ hfns₁ hlink₁, LinkedCert.ofSegs segs₂ hfns₂ hlink₂⟩

/-- Assemble a `DualLinkedCert` from a `List (DualSegChunks ...)` sharing `s.fst.fns = s.snd.fns`,
requiring only a single `mod.fns = SegChunks.allFns (DualSegChunks.fstList segs)` proof. -/
@[expose] noncomputable def ofDualSegs
    (segs : List (DualSegChunks τ exits nX maxBound))
    (hfns : mod.fns = SegChunks.allFns (DualSegChunks.fstList segs))
    (hpair : ∀ s ∈ segs, s.fst.fns = s.snd.fns)
    (hlink₁ : checkLinkList τ.fst.L extFst
      (SegChunks.allChunks (DualSegChunks.fstList segs)) = true)
    (hlink₂ : checkLinkList τ.snd.L extSnd
      (SegChunks.allChunks (DualSegChunks.sndList segs)) = true) :
    DualLinkedCert τ mod extFst extSnd exits nX maxBound :=
  ofSegs (DualSegChunks.fstList segs) (DualSegChunks.sndList segs) hfns
    (hfns.trans (DualSegChunks.allFns_fst_eq_snd segs hpair)) hlink₁ hlink₂

/-- Transport a `DualLinkedCert` across `mod.fns = mod'.fns` with zero recompilation. -/
@[expose] noncomputable def castFns {mod' : Module}
    (cert : DualLinkedCert τ mod extFst extSnd exits nX maxBound)
    (h : mod.fns = mod'.fns) :
    DualLinkedCert τ mod' extFst extSnd exits nX maxBound where
  fst := { cert.fst with
    fns_eq := h.symm.trans cert.fst.fns_eq
    supportsAll := fun f hf => cert.fst.supportsAll f (h.symm ▸ hf) }
  snd := { cert.snd with
    fns_eq := h.symm.trans cert.snd.fns_eq
    supportsAll := fun f hf => cert.snd.supportsAll f (h.symm ▸ hf) }

/-- Append two `DualLinkedCert` slices along `hmod : mod.fns = mod₁.fns ++ mod₂.fns`. -/
@[expose] noncomputable def append {mod₁ mod₂ : Module}
    {extFst₂ extSnd₂ : List (SigEntry × Nat)} {maxB₁ maxB₂ : Nat}
    (c₁ : DualLinkedCert τ mod₁ extFst extSnd exits nX maxB₁)
    (c₂ : DualLinkedCert τ mod₂ extFst₂ extSnd₂ exits nX maxB₂)
    (hmod : mod.fns = mod₁.fns ++ mod₂.fns)
    (hchk₁ : checkLinkList τ.fst.L extFst (c₁.fst.chunks ++ c₂.fst.chunks) = true)
    (hchk₂ : checkLinkList τ.snd.L extSnd (c₁.snd.chunks ++ c₂.snd.chunks) = true) :
    DualLinkedCert τ mod extFst extSnd exits nX (Nat.max maxB₁ maxB₂) :=
  ⟨c₁.fst.append c₂.fst hmod hchk₁, c₁.snd.append c₂.snd hmod hchk₂⟩

/-- Literal-backed `Compiled` bundle for the first target of a zero-extern `DualLinkedCert`. -/
@[expose] def toCompiledFst (cert : DualLinkedCert τ mod [] [] exits nX maxBound) :
    Compiled τ.fst.T τ.fst.lt [] exits nX mod.fns (chunksHints cert.fst.chunks) maxBound :=
  linkedCert_to_compiled cert.fst

/-- Literal-backed `Compiled` bundle for the second target of a zero-extern `DualLinkedCert`. -/
@[expose] def toCompiledSnd (cert : DualLinkedCert τ mod [] [] exits nX maxBound) :
    Compiled τ.snd.T τ.snd.lt [] exits nX mod.fns (chunksHints cert.snd.chunks) maxBound :=
  linkedCert_to_compiled cert.snd

/-- Convert a zero-extern `DualLinkedCert` over `(A₁.certTarget, A₂.certTarget)` into a
`DualBenchCompiledBundle`. -/
@[expose, reducible] def toDualBenchBundle (A₁ A₂ : BenchAbi)
    (cert : DualLinkedCert ⟨A₁.certTarget, A₂.certTarget⟩ mod [] [] exits nX maxBound) :
    DualBenchCompiledBundle A₁ A₂ mod exits nX maxBound :=
  DualBenchCompiledBundle.ofCerts A₁ A₂ cert.fst cert.snd

/-- Paired `compileModule = .ok (code, bounds)` theorem across both targets. -/
theorem compileModule_pair (cert : DualLinkedCert τ mod extFst extSnd exits nX maxBound) :
    compileModule τ.fst.T.toIsa τ.fst.lt τ.fst.T.frame.raBytes extFst exits nX
        mod.fns (chunksHints cert.fst.chunks) = .ok (cert.fst.code, cert.fst.bounds) ∧
      compileModule τ.snd.T.toIsa τ.snd.lt τ.snd.T.frame.raBytes extSnd exits nX
        mod.fns (chunksHints cert.snd.chunks) = .ok (cert.snd.code, cert.snd.bounds) :=
  ⟨linkedCert_compileModule cert.fst, linkedCert_compileModule cert.snd⟩

/-- Paired `checkCompileLit = true` theorem across both targets. -/
theorem checkLit_pair (cert : DualLinkedCert τ mod [] [] exits nX maxBound) :
    checkCompileLit τ.fst.T.frame.label τ.fst.L.progSmall cert.fst.code cert.fst.bounds
        (mod.fns.map Fn.name) exits maxBound = true ∧
      checkCompileLit τ.snd.T.frame.label τ.snd.L.progSmall cert.snd.code cert.snd.bounds
        (mod.fns.map Fn.name) exits maxBound = true :=
  ⟨linkedCert_checkLit cert.fst, linkedCert_checkLit cert.snd⟩

/-- Paired `checkCompile = true` theorem across both targets. -/
theorem checkCompile_pair (cert : DualLinkedCert τ mod [] [] exits nX maxBound) :
    checkCompile τ.fst.T τ.fst.L τ.fst.lt [] exits nX
        mod.fns (chunksHints cert.fst.chunks) maxBound = true ∧
      checkCompile τ.snd.T τ.snd.L τ.snd.lt [] exits nX
        mod.fns (chunksHints cert.snd.chunks) maxBound = true :=
  ⟨linkedCert_checkCompile cert.fst, linkedCert_checkCompile cert.snd⟩

/-- Paired `LegalSigAll` from boolean `checkLegalSigAll` checks on both targets. -/
theorem legalSigAll_pair
    (h₁ : checkLegalSigAll τ.fst.lt mod.fns = true)
    (h₂ : checkLegalSigAll τ.snd.lt mod.fns = true) :
    LegalSigAll τ.fst.lt mod.fns ∧ LegalSigAll τ.snd.lt mod.fns :=
  ⟨legalSigAll_of_check h₁, legalSigAll_of_check h₂⟩

/-- Lift both sides of a zero-extern `DualLinkedCert` into `LinkedCertScc`. -/
@[expose] noncomputable def toSccPair
    (cert : DualLinkedCert τ mod [] [] exits nX maxBound)
    (hcalls₁ : checkChunksCalls exits (mod.externs.map Extern.sig)
      (cert.fst.chunks.map Chunk.acyc) = true)
    (hcalls₂ : checkChunksCalls exits (mod.externs.map Extern.sig)
      (cert.snd.chunks.map Chunk.acyc) = true) :
    LinkedCertScc τ.fst.T τ.fst.L τ.fst.lt τ.fst.hcl mod [] exits nX maxBound
        (mod.externs.map Extern.sig) ×
      LinkedCertScc τ.snd.T τ.snd.L τ.snd.lt τ.snd.hcl mod [] exits nX maxBound
        (mod.externs.map Extern.sig) :=
  (LinkedCertScc.ofLinkedCert cert.fst rfl hcalls₁,
   LinkedCertScc.ofLinkedCert cert.snd rfl hcalls₂)

/-- Paired host-parametric `Defined ∧ FnSpec` across both targets for any no-exit `DualLinkedCert`.
-/
theorem fnSpec_noExit_pair [PostPairOk τ.fst.T] [PostPairOk τ.snd.T]
    (cert : DualLinkedCert τ mod [] [] [] nX maxBound)
    (h₁ : τ.fst.T.mach.Host) (h₂ : τ.snd.T.mach.Host) (Γ : Env) (k₁ k₂ : Nat)
    (hc₁ : cert.fst.code.IsInfixAt (τ.fst.T.mach.prog h₁) k₁)
    (hc₂ : cert.snd.code.IsInfixAt (τ.snd.T.mach.prog h₂) k₂)
    (hu₁ : τ.fst.T.LabelsUnique h₁) (hu₂ : τ.snd.T.LabelsUnique h₂)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hleg₁ : LegalSigAll τ.fst.lt mod.fns) (hleg₂ : LegalSigAll τ.snd.lt mod.fns)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    (τ.fst.T.Defined h₁ f.name ∧
        τ.fst.T.FnSpec h₁ f.name (Γ f.name f.as f.rs) (cert.fst.bound f.name) nX) ∧
      (τ.snd.T.Defined h₂ f.name ∧
        τ.snd.T.FnSpec h₂ f.name (Γ f.name f.as f.rs) (cert.snd.bound f.name) nX) :=
  ⟨cert.fst.fnSpec_noExit_of_legalSigAll h₁ Γ k₁ hc₁ hu₁ hacyc hwf hleg₁ hwp hf hnoex,
   cert.snd.fnSpec_noExit_of_legalSigAll h₂ Γ k₂ hc₂ hu₂ hacyc hwf hleg₂ hwp hf hnoex⟩

end DualLinkedCert

end

end LeanQbe.T
