module

public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.LinkRec
import LeanQbe.T.MainLinkScc

/-!
# SysV x86-64 `LinkedCert` & `LinkedCertScc` `CodeBlob` Soundness Bridge (`CodeBlobCertBridge`)

Isolates the IR-pipeline `LinkedCert` / `LinkedCertScc` composition theorems
(`linkedCert_codeBlob_sound`, `linkedCertScc_codeBlob_sound`) from
`LeanQbe.T.Amd64.AsmV2.CodeImageBridge` so downstream native image shards importing
`CodeImageBridge` / `ImageCheck` stay decoupled from `Amd64.TargLemmas` and `MainLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open Kraken (Labels)
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.LinkRec
open LeanQbe.T.Amd64

private theorem mem_chunk_of_mem_scc_v2 {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {f : Fn} :
    ∀ {chunks : List (Chunk T lt exits nX)},
      f ∈ sccChunksFns chunks → ∃ c ∈ chunks, f ∈ c.fns
  | [], h => by cases h
  | c₀ :: cs, h => by
    rcases List.mem_append.mp h with h0 | hcs
    · exact ⟨c₀, List.mem_cons_self, h0⟩
    · obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_scc_v2 hcs
      exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

/-- Zero-reproof composition upgrading any closed x64 `LinkedCert` onto `CodeBlob` +
verbatim Intel XED `DecodeRel` + `Host.ofLayout` `FnSpec` for EVERY `baseAddr : Int64`
(including `baseAddr = 0` for offset-0 `CodeBlob`). -/
public theorem linkedCert_codeBlob_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {rc : RelaxChoices} {entry? : Option String} {blob : CodeBlob}
    (hasm : assembleX64With rc cert.code entry? = .ok blob) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ (effProg : _root_.Program) (k₀ : Nat) (h : _root_.Host),
      h.prog = effProg ∧
      h.layout.toSpec = mkX64V2Layout rc effProg baseAddr ∧
      cert.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout.toSpec blob ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨effProg, k₀, _, hinf, har, hdig, ⟨hsz, hu⟩, href⟩ :=
    assembleX64With_refines hasm baseAddr
  let layout := mkX64V2Layout rc effProg baseAddr
  let h : _root_.Host := mkX64V2Host effProg layout hsz
  have huT : x64Target.LabelsUnique h := fun i j l hi hj => hu i j l hi hj
  refine ⟨effProg, k₀, h, rfl, rfl, hinf, har, hdig, hu, href, fun f hf => ?_⟩
  exact cert.fnSpec h Γ k₀ hinf huT hacyc hwf hwp
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) hf

/-- Zero-reproof composition upgrading any mixed acyclic + cyclic budget-SCC x64
`LinkedCertScc` onto `CodeBlob` + verbatim Intel XED `DecodeRel` + `Host.ofLayout` `FnSpec`. -/
public theorem linkedCertScc_codeBlob_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {rc : RelaxChoices} {entry? : Option String} {blob : CodeBlob}
    (hasm : assembleX64With rc cert.code entry? = .ok blob) (baseAddr : Int64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ (effProg : _root_.Program) (k₀ : Nat) (h : _root_.Host),
      h.prog = effProg ∧
      h.layout.toSpec = mkX64V2Layout rc effProg baseAddr ∧
      cert.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout.toSpec blob ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨effProg, k₀, _, hinf, har, hdig, ⟨hsz, hu⟩, href⟩ :=
    assembleX64With_refines hasm baseAddr
  let layout := mkX64V2Layout rc effProg baseAddr
  let h : _root_.Host := mkX64V2Host effProg layout hsz
  have huT : x64Target.LabelsUnique h := fun i j l hi hj => hu i j l hi hj
  refine ⟨effProg, k₀, h, rfl, rfl, hinf, har, hdig, hu, href, fun f hf => ?_⟩
  have hp := checkLinkSccList_parts cert.linkCheck
  have hnd_fns := (List.nodup_append.mp hp.2.2.2.2.1).1
  have hnd :
      ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
    simpa using hnd_fns
  have hc : (sccChunksCode cert.chunks).IsInfixAt (x64Target.mach.prog h) k₀ := hinf
  obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_scc_v2 (cert.fns_eq ▸ hf)
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False)
    cert.chunks k₀ hc huT hp.1 cert.callsCheck hnd
    (fun g hg => hwf g (cert.fns_eq ▸ hg))
    (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
    (fun _ hx => nomatch hx) c hcin f hfcin
  rw [cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)]
  exact hres

end LeanQbe.T.Amd64.AsmV2
