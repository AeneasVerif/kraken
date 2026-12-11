/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.DualArchCertKit
public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.MainCertInlineProof
import LeanQbe.T.AbiLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Arch-Neutral Certificate & Non-Vacuity Kit (`Examples.ExampleCertCommonKit`)

Strictly architecture-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0`
`Kissat` imports, `0` `MainHints`/`Spill`/`Live` imports, `<= std3`) foundation unifying the 10
duplicated `*CertCommon.lean` bridges across `Arisca`, `Cec` (`CecCertCommon`, `Bmc`, `FrontDoor`,
`FrontDoor19`, `Witness`), `Kissat` (`CertParamCommon`, `CertParamDual`, `KissatPlainCertCommon`),
and `LeanLCNF` (`LcnfC0CertCommon`, `LcnfC0DemoCertCommon`):

1. **Balanced slice-tree & `LinkedCert` metadata/bound bridges** (`slice_drop_take_add`,
   `slice_drop_take_drop`, `mkCertTree4`, `mkCertTree5`, `mkCertTree6`,
   `namesNodup_of_checkAcyclic`, `cert_bounds_len_of`, `cert_entry_bound_of_idx`,
   `cert_to_scc_of`, `target_emit_eq`, `target_checkLit`, `target_checkCompile`).
2. **`ModuleOk` & `optInlinePolicy` `FnSpec` extractors + `EntrySpecPack`**
   (`module_fnSpec_legal_of_moduleOk`, `module_fnSpec_src_of_moduleOk`,
   `module_fnSpec_src_at_idx_of_moduleOk`, `module_fnSpec_noExit_of_moduleOk`,
   `host_module_fnSpec_noExit_of_moduleOk`, `fnSpec_of_optInlinePolicy_cert`,
   `fnSpec_of_optInlinePolicy_compile`, `EntrySpecPack`).
3. **Multi-argument (`1..6` `i64`) `BenchAbi` / `ArchClaimTarget` `Eventually` & 3-way verdict
   combinators** (`sep_exists_eq`, `abi_ret1_q_args1/2/3/5/6`, `Verdict3Codes`,
   `abi_verdict3_of_fnspec`, `abi_verdict3_answer_of_fnspec`).
4. **Function-bound, variable-window, existential-`Mem 64`, `[i8]`, & zero-padded slab runners**
   (`abi_nv_run_ret1_of_fnSpec`, `abi_nv_run_ret1_sep_of_fnSpec`,
   `target_nv_run_ret1_of_moduleOk`, `target_nv_run_ret1_sep_of_moduleOk`,
   `abi_exists_nv_of_fnSpec`, `abi_padRt_of_returns`, `abi_run_ret1_sep_i64_mem`,
   `abi_run_ret1_sep_i8_mem`).
5. **`DualClaimTargets`**: pairs two `ArchClaimTarget`s and lifts any `ArchClaimTarget` theorem
   across a `DualLinkedCert` in one step (`DualClaimTargets.liftCert`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.ExampleCertCommonKit

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.Examples.ArchClaimBundle

/-! ## 1. Balanced Slice-Tree Assembly & `LinkedCert` Metadata / Stack-Bound Helpers -/

/-- Split `(l.drop s).take (i + j)` into adjacent `drop`/`take` slices. -/
theorem slice_drop_take_add {α : Type _} (l : List α) (s i j : Nat) :
    (l.drop s).take (i + j) = (l.drop s).take i ++ (l.drop (s + i)).take j := by
  rw [List.take_add, List.drop_drop]

/-- Split `l.drop s` at prefix length `i` into `(l.drop s).take i ++ l.drop (s + i)`. -/
theorem slice_drop_take_drop {α : Type _} (l : List α) (s i : Nat) :
    l.drop s = (l.drop s).take i ++ l.drop (s + i) := by
  have h := (List.take_append_drop i (l.drop s)).symm
  rwa [List.drop_drop] at h

/-- Assemble 4 contiguous `LinkedCert` slices (`[0, n0)`, `[n0, n0+n1)`, `[n0+n1, n0+n1+n2)`,
`[n0+n1+n2, ...)`) into a whole-module `LinkedCert` via `(c0 ++ c1) ++ (c2 ++ c3)`. -/
@[expose] noncomputable def mkCertTree4 {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {exits : List Sym} {nX maxB : Nat}
    {ext1 ext2 ext3 : List (SigEntry × Nat)}
    {flatFns : List Fn} {mod m0 m1 m2 m3 : Module} (n0 n1 n2 : Nat)
    (hmod : mod.fns = flatFns)
    (hm0 : m0.fns = flatFns.take n0)
    (hm1 : m1.fns = (flatFns.drop n0).take n1)
    (hm2 : m2.fns = (flatFns.drop (n0 + n1)).take n2)
    (hm3 : m3.fns = flatFns.drop (n0 + n1 + n2))
    (c0 : LinkedCert T L lt hcl m0 [] exits nX maxB)
    (c1 : LinkedCert T L lt hcl m1 ext1 exits nX maxB)
    (c2 : LinkedCert T L lt hcl m2 ext2 exits nX maxB)
    (c3 : LinkedCert T L lt hcl m3 ext3 exits nX maxB)
    (hlink01 : checkLinkList L [] (c0.chunks ++ c1.chunks) = true)
    (hlink23 : checkLinkList L ext2 (c2.chunks ++ c3.chunks) = true)
    (hlink03 : checkLinkList L [] ((c0.chunks ++ c1.chunks) ++ (c2.chunks ++ c3.chunks)) = true) :
    LinkedCert T L lt hcl mod [] exits nX maxB :=
  let mod01 : Module := { fns := flatFns.take (n0 + n1) }
  let mod23 : Module := { fns := flatFns.drop (n0 + n1) }
  let c01 := c0.append c1 (mod := mod01)
    (by simp only [mod01, hm0, hm1]; exact List.take_add) hlink01
  let c23 := c2.append c3 (mod := mod23)
    (by simp only [mod23, hm2, hm3]; exact slice_drop_take_drop flatFns (n0 + n1) n2) hlink23
  Nat.max_self maxB ▸ Nat.max_self maxB ▸
    c01.append c23 (mod := mod)
      (by simp only [mod01, mod23]; exact hmod.trans (List.take_append_drop (n0 + n1) flatFns).symm)
      hlink03

/-- Assemble 5 contiguous `LinkedCert` slices into a whole-module `LinkedCert` via a balanced tree
`((c0 ++ c1) ++ (c2 ++ c3)) ++ c4` (unifying `Arisca.Build.CertCommon.mkAriscaCertTree`). -/
@[expose] noncomputable def mkCertTree5 {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {exits : List Sym} {nX maxB : Nat}
    {ext1 ext2 ext3 ext4 : List (SigEntry × Nat)}
    {flatFns : List Fn} {mod m0 m1 m2 m3 m4 : Module} (n0 n1 n2 n3 : Nat)
    (hmod : mod.fns = flatFns)
    (hm0 : m0.fns = flatFns.take n0)
    (hm1 : m1.fns = (flatFns.drop n0).take n1)
    (hm2 : m2.fns = (flatFns.drop (n0 + n1)).take n2)
    (hm3 : m3.fns = (flatFns.drop (n0 + n1 + n2)).take n3)
    (hm4 : m4.fns = flatFns.drop (n0 + n1 + n2 + n3))
    (c0 : LinkedCert T L lt hcl m0 [] exits nX maxB)
    (c1 : LinkedCert T L lt hcl m1 ext1 exits nX maxB)
    (c2 : LinkedCert T L lt hcl m2 ext2 exits nX maxB)
    (c3 : LinkedCert T L lt hcl m3 ext3 exits nX maxB)
    (c4 : LinkedCert T L lt hcl m4 ext4 exits nX maxB)
    (hlink01 : checkLinkList L [] (c0.chunks ++ c1.chunks) = true)
    (hlink23 : checkLinkList L ext2 (c2.chunks ++ c3.chunks) = true)
    (hlink03 : checkLinkList L [] ((c0.chunks ++ c1.chunks) ++ (c2.chunks ++ c3.chunks)) = true)
    (hlink04 : checkLinkList L []
      (((c0.chunks ++ c1.chunks) ++ (c2.chunks ++ c3.chunks)) ++ c4.chunks) = true) :
    LinkedCert T L lt hcl mod [] exits nX maxB :=
  let mod01 : Module := { fns := flatFns.take (n0 + n1) }
  let mod23 : Module := { fns := (flatFns.drop (n0 + n1)).take (n2 + n3) }
  let mod03 : Module := { fns := flatFns.take ((n0 + n1) + (n2 + n3)) }
  let c01 := c0.append c1 (mod := mod01)
    (by simp only [mod01, hm0, hm1]; exact List.take_add) hlink01
  let c23 := c2.append c3 (mod := mod23)
    (by simp only [mod23, hm2, hm3]; exact slice_drop_take_add flatFns (n0 + n1) n2 n3) hlink23
  let c03 := c01.append c23 (mod := mod03)
    (by simp only [mod03, mod01, mod23]; exact List.take_add) hlink03
  have h4eq : mod.fns = mod03.fns ++ m4.fns := by
    simp only [mod03, hm4, ← Nat.add_assoc]
    exact hmod.trans (List.take_append_drop (n0 + n1 + n2 + n3) flatFns).symm
  have hmax : Nat.max (Nat.max (Nat.max maxB maxB) (Nat.max maxB maxB)) maxB = maxB := by
    simp
  hmax ▸ c03.append c4 (mod := mod) h4eq hlink04

/-- Assemble 6 contiguous `LinkedCert` slices into a whole-module `LinkedCert` via a depth-3
balanced binary tree `((c0 ++ c1) ++ (c2 ++ c3)) ++ (c4 ++ c5)`. -/
@[expose] noncomputable def mkCertTree6 {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {exits : List Sym} {nX maxB : Nat}
    {ext1 ext2 ext3 ext4 ext5 : List (SigEntry × Nat)}
    {flatFns : List Fn} {mod m0 m1 m2 m3 m4 m5 : Module} (n0 n1 n2 n3 n4 : Nat)
    (hmod : mod.fns = flatFns)
    (hm0 : m0.fns = flatFns.take n0)
    (hm1 : m1.fns = (flatFns.drop n0).take n1)
    (hm2 : m2.fns = (flatFns.drop (n0 + n1)).take n2)
    (hm3 : m3.fns = (flatFns.drop (n0 + n1 + n2)).take n3)
    (hm4 : m4.fns = (flatFns.drop (n0 + n1 + n2 + n3)).take n4)
    (hm5 : m5.fns = flatFns.drop (n0 + n1 + n2 + n3 + n4))
    (c0 : LinkedCert T L lt hcl m0 [] exits nX maxB)
    (c1 : LinkedCert T L lt hcl m1 ext1 exits nX maxB)
    (c2 : LinkedCert T L lt hcl m2 ext2 exits nX maxB)
    (c3 : LinkedCert T L lt hcl m3 ext3 exits nX maxB)
    (c4 : LinkedCert T L lt hcl m4 ext4 exits nX maxB)
    (c5 : LinkedCert T L lt hcl m5 ext5 exits nX maxB)
    (hlink01 : checkLinkList L [] (c0.chunks ++ c1.chunks) = true)
    (hlink23 : checkLinkList L ext2 (c2.chunks ++ c3.chunks) = true)
    (hlink45 : checkLinkList L ext4 (c4.chunks ++ c5.chunks) = true)
    (hlink03 : checkLinkList L [] ((c0.chunks ++ c1.chunks) ++ (c2.chunks ++ c3.chunks)) = true)
    (hlink05 : checkLinkList L []
      (((c0.chunks ++ c1.chunks) ++ (c2.chunks ++ c3.chunks)) ++
        (c4.chunks ++ c5.chunks)) = true) :
    LinkedCert T L lt hcl mod [] exits nX maxB :=
  let mod01 : Module := { fns := flatFns.take (n0 + n1) }
  let mod23 : Module := { fns := (flatFns.drop (n0 + n1)).take (n2 + n3) }
  let mod45 : Module := { fns := flatFns.drop (n0 + n1 + n2 + n3) }
  let mod03 : Module := { fns := flatFns.take ((n0 + n1) + (n2 + n3)) }
  let c01 := c0.append c1 (mod := mod01)
    (by simp only [mod01, hm0, hm1]; exact List.take_add) hlink01
  let c23 := c2.append c3 (mod := mod23)
    (by simp only [mod23, hm2, hm3]; exact slice_drop_take_add flatFns (n0 + n1) n2 n3) hlink23
  let c45 := c4.append c5 (mod := mod45)
    (by simp only [mod45, hm4, hm5]; exact slice_drop_take_drop flatFns (n0 + n1 + n2 + n3) n4)
    hlink45
  let c03 := c01.append c23 (mod := mod03)
    (by simp only [mod03, mod01, mod23]; exact List.take_add) hlink03
  have h5eq : mod.fns = mod03.fns ++ mod45.fns := by
    simp only [mod03, mod45, ← Nat.add_assoc]
    exact hmod.trans (List.take_append_drop (n0 + n1 + n2 + n3) flatFns).symm
  have hmax : Nat.max (Nat.max (Nat.max maxB maxB) (Nat.max maxB maxB)) (Nat.max maxB maxB) =
      maxB := by simp
  hmax ▸ c03.append c45 (mod := mod) h5eq hlink05

/-- Recover `(mod.fns.map Fn.name).Nodup` from `mod.checkAcyclic = true` when `mod.externs = []`. -/
theorem namesNodup_of_checkAcyclic {mod : Module} (hext : mod.externs = [])
    (hacyc : mod.checkAcyclic = true) : (mod.fns.map Fn.name).Nodup := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacyc
  have hnd := Module.namesNodup_of_checkNamesNodup hacyc.1
  simpa [Module.namesNodup, Module.names, hext] using hnd

/-- Deduce `cert.bounds.length = n` from `mod.fns.length = n`. -/
theorem cert_bounds_len_of {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB n : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxB) (hlen : mod.fns.length = n) :
    cert.bounds.length = n :=
  cert.bounds_length.trans hlen

/-- Extract `cert.bound entryNm = b` from `(cert.bounds[idx]').2 = b` at function index `idx`. -/
theorem cert_entry_bound_of_idx {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxB)
    (hnd : (mod.fns.map Fn.name).Nodup) {idx : Nat} (hidx : idx < mod.fns.length)
    {entryNm : Sym} (hnm : (mod.fns[idx]'hidx).name = entryNm) {b : Nat}
    (hb : (cert.bounds[idx]'(by rw [cert.bounds_length]; exact hidx)).2 = b) :
    cert.bound entryNm = b := by
  have h := cert.bound_at_fn_idx hnd hidx
  rw [hnm] at h
  exact h.trans hb

/-- Lift any zero-extern `LinkedCert` with `mod.externs = []` into `LinkedCertScc`. -/
@[expose] noncomputable def cert_to_scc_of {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] exits nX maxB) (hext : mod.externs = [] := by rfl)
    (hcalls : checkChunksCalls exits [] (cert.chunks.map Chunk.acyc) = true) :
    LinkedCertScc T L lt hcl mod [] exits nX maxB [] :=
  have hcalls' : checkChunksCalls exits (mod.externs.map Extern.sig)
      (cert.chunks.map Chunk.acyc) = true := by simpa [hext] using hcalls
  have hempty : mod.externs.map Extern.sig = [] := by simp [hext]
  hempty ▸ LinkedCertScc.ofLinkedCert cert rfl hcalls'

/-- `compileModule` emission identity over `τ : ArchClaimTarget` (unifying `*_emit_eq_of_target`
across `Arisca` and all 5 `Cec` `CertCommon` suites). -/
theorem target_emit_eq (τ : ArchClaimTarget) {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl mod ext₀ exits nX maxB) :
    compileModule τ.abi.T.toIsa τ.abi.lt τ.abi.T.frame.raBytes ext₀ exits nX
        mod.fns (chunksHints cert.chunks) =
      .ok (cert.code, cert.bounds) :=
  linkedCert_compileModule cert

/-- `checkCompileLit = true` over `τ : ArchClaimTarget`. -/
theorem target_checkLit (τ : ArchClaimTarget) {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl mod [] exits nX maxB) :
    checkCompileLit τ.abi.T.frame.label τ.abi.L.progSmall cert.code cert.bounds
      (mod.fns.map Fn.name) exits maxB = true :=
  linkedCert_checkLit cert

/-- `checkCompile = true` over `τ : ArchClaimTarget`. -/
theorem target_checkCompile (τ : ArchClaimTarget) {mod : Module} {exits : List Sym}
    {nX maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl mod [] exits nX maxB) :
    checkCompile τ.abi.T τ.abi.L τ.abi.lt [] exits nX mod.fns (chunksHints cert.chunks) maxB =
      true :=
  linkedCert_checkCompile cert

/-! ## 2. `ModuleOk` & `optInlinePolicy` `FnSpec` Bridges and `EntrySpecPack` -/

/--Whole-module legalized `Defined ∧ FnSpec` on `cert.host` from `ModuleOk Γ mod` (allowing
non-empty `exits` and `nX`, unifying `LcnfC0CertCommon.rtC0Core_all_fnSpec_of`). -/
theorem module_fnSpec_legal_of_moduleOk {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] exits nX maxB) {Γ : Env} (hM : ModuleOk Γ mod)
    {fn : Fn} (hfn : fn ∈ mod.fns) :
    T.Defined cert.host fn.name ∧
      T.FnSpec cert.host fn.name
        (legalEnv lt (Env.ofModule mod Γ) fn.name (lt.legalSig fn.as) (lt.legalSig fn.rs))
        (cert.bound fn.name) nX := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  exact cert.fnSpec_host Γ hacyc hwf hwp hfn

/-- Whole-module source-signature `Defined ∧ FnSpec` on `cert.host` from `ModuleOk Γ mod` and
`LegalSigAll lt mod.fns` (allowing abnormal `exits`, unifying `rtC0Core_all_fnSpec_src_of`). -/
theorem module_fnSpec_src_of_moduleOk {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] exits nX maxB) {Γ : Env} (hM : ModuleOk Γ mod)
    (hleg : LegalSigAll lt mod.fns) {fn : Fn} (hfn : fn ∈ mod.fns) :
    T.Defined cert.host fn.name ∧
      T.FnSpec cert.host fn.name
        (fun args m Q X => Γ fn.name fn.as fn.rs args m Q
          (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'))
        (cert.bound fn.name) nX := by
  obtain ⟨hdef, hsp⟩ := module_fnSpec_legal_of_moduleOk cert hM hfn
  obtain ⟨has, hrs⟩ := hleg fn hfn
  have hmem : (fn.name, fn.as, fn.rs) ∈ mod.sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq has hrs hmem hsp⟩

/-- Index-accessed source-signature `Defined ∧ FnSpec` on `cert.host` from `ModuleOk Γ mod`. -/
theorem module_fnSpec_src_at_idx_of_moduleOk {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] exits nX maxB) {Γ : Env} (hM : ModuleOk Γ mod)
    (hleg : LegalSigAll lt mod.fns) {i : Nat} (hi : i < mod.fns.length) :
    T.Defined cert.host (mod.fns[i]).name ∧
      T.FnSpec cert.host (mod.fns[i]).name
        (fun args m Q X =>
          Γ (mod.fns[i]).name (mod.fns[i]).as (mod.fns[i]).rs args m Q
            (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'))
        (cert.bound (mod.fns[i]).name) nX :=
  module_fnSpec_src_of_moduleOk cert hM hleg (List.getElem_mem hi)

/-- Host-parametric no-exit `Defined ∧ FnSpec` from `ModuleOk Γ mod` and `LegalSigAll`
(unifying `Arisca.Build.CertCommon.arisca_module_fnSpec_of_moduleOk_abi` & `Cec` `*_fnSpec`). -/
theorem module_fnSpec_noExit_of_moduleOk {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] [] nX maxB)
    (hleg : LegalSigAll lt mod.fns) (hh : T.mach.Host) {Γ : Env} (hM : ModuleOk Γ mod)
    (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh)
    {f : Fn} (hf : f ∈ mod.fns) (hnoex : InlNoExit Γ f) :
    T.Defined hh f.name ∧ T.FnSpec hh f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  exact cert.fnSpec_noExit_of_legalSigAll hh Γ k₀ hc hu hacyc hwf hleg hwp hf hnoex

/-- Self-contained `cert.host` specialization of `module_fnSpec_noExit_of_moduleOk`. -/
theorem host_module_fnSpec_noExit_of_moduleOk {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] [] nX maxB)
    (hleg : LegalSigAll lt mod.fns) {Γ : Env} (hM : ModuleOk Γ mod)
    {f : Fn} (hf : f ∈ mod.fns) (hnoex : InlNoExit Γ f) :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  module_fnSpec_noExit_of_moduleOk cert hleg cert.host hM 0 cert.code_infix_host
    cert.labelsUnique hf hnoex

/-- Extract `Defined ∧ FnSpec` for a single entry function `f ∈ mod.fns` from a `LinkedCert` over
`mod.optInlinePolicy policy` using ONLY `f`'s signature legality (`0` `LegalSigAll` obligation on
internal callees — unifying `Kissat.CertParamCommon.EntryFnPack.ofAbi`). -/
theorem fnSpec_of_optInlinePolicy_cert {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {policy : InlinePolicy}
    {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl (mod.optInlinePolicy policy) [] [] nX maxB)
    {Γ : Env} (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (hnoex : InlNoExit Γ f)
    (hh : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh) :
    T.Defined hh f.name ∧ T.FnSpec hh f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.fnSpec_noExit_id_optInlinePolicy hh Γ k₀ hc hu hM hf has hrs hnoex

/-- Extract `Defined ∧ FnSpec` for a single entry function `f ∈ mod.fns` from raw
`compileModuleOptInlinePolicy ... = .ok (code, bounds)` using ONLY `f`'s signature legality
(unifying `Kissat.CertParamCommon.EntryFnPack.ofCompile`). -/
theorem fnSpec_of_optInlinePolicy_compile {T : Target} [PostPairOk T] {lt : LegalTarget}
    {mod : Module} {Γ : Env} {policy : InlinePolicy}
    {hints : List T.toIsa.Hints} {code : List T.Directive} {bounds : List (Sym × Nat)}
    (hh : T.mach.Host) (k₀ : Nat)
    (hcm : compileModuleOptInlinePolicy T.toIsa lt T.frame.raBytes [] [] 0 mod hints policy =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh)
    (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) (hnoex : InlNoExit Γ f)
    {b : Nat} (hb : (f.name, b) ∈ bounds) :
    T.Defined hh f.name ∧ T.FnSpec hh f.name (Γ f.name f.as f.rs) b 0 := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compile_sound_optInlinePolicy T hh lt mod Γ [] [] 0 policy hints code bounds k₀ hcm hc hu
      hacyc hwf (Compiled.compileModule_supportsSource hcm) hwp
      (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      (fun _ h => nomatch h) (f.name, b) hb
  have heq := fn_eq_of_mem_fns (List.nodup_append.mp hM.nodup).1 hf' hf hnm.symm
  subst heq
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem hf')) hnoex hspec⟩

/-- Solver-agnostic bundled `T.FnSpec` witness for an entry point `entryFn` at stack bound `b`
(generalizing `Kissat.CertParamCommon.EntryFnPack`). -/
structure EntrySpecPack (T : Target) (hh : T.mach.Host) {as bs : List Ty}
    (entryFn : Sym) (spec : Spec as bs) (b : Nat) (nX : Nat := 0) : Prop where
  hfn : T.FnSpec hh entryFn spec b nX

namespace EntrySpecPack

/-- Weaken an `EntrySpecPack`'s stack bound from `b` to `maxB ≥ b`. -/
theorem mono {T : Target} {hh : T.mach.Host} {as bs : List Ty} {entryFn : Sym}
    {spec : Spec as bs} {b maxB nX : Nat}
    (p : EntrySpecPack T hh entryFn spec b nX) (hble : b ≤ maxB)
    (hmax : maxB + T.frame.raBytes ≤ 2 ^ 64) :
    EntrySpecPack T hh entryFn spec maxB nX :=
  ⟨Target.FnSpec.mono_stack T p.hfn hble hmax⟩

/-- Build an `EntrySpecPack` from a `LinkedCert` and `ModuleOk Γ mod` at concrete signature
`(as, bs)`. -/
theorem ofModuleOk {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] [] nX maxB)
    {Γ : Env} (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns)
    {entryFn : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hnm : f.name = entryFn) (has_eq : f.as = as) (hrs_eq : f.rs = bs)
    (hspec_eq : Γ entryFn as bs = spec)
    (has : lt.legalSig as = as) (hrs : lt.legalSig bs = bs) (hnoex : InlNoExit Γ f)
    (hh : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh) :
    EntrySpecPack T hh entryFn spec (cert.bound entryFn) nX := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts hM
  have hfn := (cert.fnSpec_noExit_id hh Γ k₀ hc hu hacyc hwf hwp hf
    (has_eq ▸ has) (hrs_eq ▸ hrs) hnoex).2
  have hcast := abi_fnSpec_cast hfn has_eq hrs_eq (hnm ▸ hspec_eq)
  exact ⟨hnm ▸ hcast⟩

/-- Build an `EntrySpecPack` from a `LinkedCert` over `mod.optInlinePolicy policy`. -/
theorem ofOptInlineCert {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {policy : InlinePolicy} {nX maxB : Nat}
    (cert : LinkedCert T L lt hcl (mod.optInlinePolicy policy) [] [] nX maxB)
    {Γ : Env} (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns)
    {entryFn : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hnm : f.name = entryFn) (has_eq : f.as = as) (hrs_eq : f.rs = bs)
    (hspec_eq : Γ entryFn as bs = spec)
    (has : lt.legalSig as = as) (hrs : lt.legalSig bs = bs) (hnoex : InlNoExit Γ f)
    (hh : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh) :
    EntrySpecPack T hh entryFn spec (cert.bound entryFn) nX := by
  have hfn := (fnSpec_of_optInlinePolicy_cert cert hM hf (has_eq ▸ has) (hrs_eq ▸ hrs)
    hnoex hh k₀ hc hu).2
  have hcast := abi_fnSpec_cast hfn has_eq hrs_eq (hnm ▸ hspec_eq)
  exact ⟨hnm ▸ hcast⟩

/-- Build an `EntrySpecPack` from raw `compileModuleOptInlinePolicy ... = .ok (code, bounds)`. -/
theorem ofOptInlineCompile {T : Target} [PostPairOk T] {lt : LegalTarget}
    {mod : Module} {Γ : Env} {policy : InlinePolicy}
    {hints : List T.toIsa.Hints} {code : List T.Directive} {bounds : List (Sym × Nat)}
    (hh : T.mach.Host) (k₀ : Nat)
    (hcm : compileModuleOptInlinePolicy T.toIsa lt T.frame.raBytes [] [] 0 mod hints policy =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog hh) k₀) (hu : T.LabelsUnique hh)
    (hM : ModuleOk Γ mod) {f : Fn} (hf : f ∈ mod.fns)
    {entryFn : Sym} {as bs : List Ty} {spec : Spec as bs}
    (hnm : f.name = entryFn) (has_eq : f.as = as) (hrs_eq : f.rs = bs)
    (hspec_eq : Γ entryFn as bs = spec)
    (has : lt.legalSig as = as) (hrs : lt.legalSig bs = bs) (hnoex : InlNoExit Γ f)
    {b : Nat} (hb : (entryFn, b) ∈ bounds) :
    EntrySpecPack T hh entryFn spec b 0 := by
  have hfn := (fnSpec_of_optInlinePolicy_compile hh k₀ hcm hc hu hM hf
    (has_eq ▸ has) (hrs_eq ▸ hrs) hnoex (hnm ▸ hb)).2
  have hcast := abi_fnSpec_cast hfn has_eq hrs_eq (hnm ▸ hspec_eq)
  exact ⟨hnm ▸ hcast⟩

end EntrySpecPack

/-! ## 3. Multi-Argument `BenchAbi` `Eventually` & 3-Way Verdict Combinators -/

/-- Extract the concrete sub-heap `m` satisfying `P m` from `(P ⋆ Q) M` (unifying
`KissatAbiCommon.sep_exists_eq`). -/
theorem sep_exists_eq {P Q : Mem 64 → Prop} {M : Mem 64}
    (h : (P ⋆ Q) M) : ∃ m : Mem 64, P m ∧ (Eq m ⋆ Q) M := by
  obtain ⟨m, q, hu, hd, hm, hq⟩ := sep_iff.mp h
  exact ⟨m, hm, sep_iff.mpr ⟨m, q, hu, hd, rfl, hq⟩⟩

/-- Generic `BenchAbi` `Eventually` lift over a separated heap footprint
`(Footprint ⋆ A.entryFrame s ra b ⋆ R)` establishing `(Footprint' ⋆ A.exitFrame s b ⋆ R)` and
return-value predicate `RetPred (A.retGpr _)`. -/
theorem abi_of_returns_footprint (A : BenchAbi) (hh : A.T.mach.Host)
    {sym : Sym} {b nX : Nat} {as : List Ty} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec hh sym spec b nX)
    {args : Tup Val as} {Footprint : Mem 64 → Prop}
    {OutPred : BitVec 64 → Mem 64 → Prop}
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (Footprint ⋆ A.entryFrame s ra b ⋆ R) (A.T.mach.mem s))
    (hspec : ∀ m, Footprint m →
      spec args m (fun r m' => OutPred r.1 m') (fun _ _ _ _ => False)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ m', OutPred (A.retGpr (A.T.mach.data st)) m' ∧
          (Eq m' ⋆ A.exitFrame s b ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  exact abi_of_returns_ret1_q A hh hfn (hspec m hm) s ra R hargs hsp hmEq

/-- 1-argument `i64` `Q : Post [i64]` `BenchAbi` lift (for `AigerWitness` `aig_check_witness`). -/
theorem abi_ret1_q_args1 (A : BenchAbi) (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat}
    {spec : Spec [i64] [i64]} (hfn : A.T.FnSpec hh sym spec b nX)
    (a0 : BitVec 64) {m : Mem 64} {Q : Post [i64]}
    (hspec : spec (a0, ()) m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = a0) (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧ A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ m', Q (A.retGpr (A.T.mach.data st), ()) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) :=
  abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_1 h0) hsp hmem

/-- 3-argument `i64` `Q : Post [i64]` `BenchAbi` lift (for `Bmc`, `CecFrontDoor`, `CecFrontDoor19`).
-/
theorem abi_ret1_q_args3 (A : BenchAbi) (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat}
    {spec : Spec [i64, i64, i64] [i64]} (hfn : A.T.FnSpec hh sym spec b nX)
    (a0 a1 a2 : BitVec 64) {m : Mem 64} {Q : Post [i64]}
    (hspec : spec (a0, a1, a2, ()) m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = a0) (h1 : A.argAt 1 s = a1) (h2 : A.argAt 2 s = a2)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧ A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ m', Q (A.retGpr (A.T.mach.data st), ()) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) :=
  abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_3 h0 h1 h2) hsp hmem

/-- 5-argument `i64` `Q : Post [i64]` `BenchAbi` lift (for `Kissat` & `BitblastKb` solvers). -/
theorem abi_ret1_q_args5 (A : BenchAbi) (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat}
    {spec : Spec [i64, i64, i64, i64, i64] [i64]} (hfn : A.T.FnSpec hh sym spec b nX)
    (a0 a1 a2 a3 a4 : BitVec 64) {m : Mem 64} {Q : Post [i64]}
    (hspec : spec (a0, a1, a2, a3, a4, ()) m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = a0) (h1 : A.argAt 1 s = a1) (h2 : A.argAt 2 s = a2)
    (h3 : A.argAt 3 s = a3) (h4 : A.argAt 4 s = a4)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧ A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ m', Q (A.retGpr (A.T.mach.data st), ()) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) :=
  abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_5 h0 h1 h2 h3 h4) hsp hmem

/-- 6-argument `i64` `Q : Post [i64]` `BenchAbi` lift (for `Arisca`, `Cec`, `BitblastArisca`). -/
theorem abi_ret1_q_args6 (A : BenchAbi) (hh : A.T.mach.Host) {sym : Sym} {b nX : Nat}
    {spec : Spec [i64, i64, i64, i64, i64, i64] [i64]} (hfn : A.T.FnSpec hh sym spec b nX)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) {m : Mem 64} {Q : Post [i64]}
    (hspec : spec (a0, a1, a2, a3, a4, a5, ()) m Q (fun _ _ _ _ => False))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = a0) (h1 : A.argAt 1 s = a1) (h2 : A.argAt 2 s = a2)
    (h3 : A.argAt 3 s = a3) (h4 : A.argAt 4 s = a4) (h5 : A.argAt 5 s = a5)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧ A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ m', Q (A.retGpr (A.T.mach.data st), ()) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) :=
  abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_6 h0 h1 h2 h3 h4 h5) hsp hmem

/-- Standard 3-way solver/checker return codes (`20#64` = UNSAT/Accept, `10#64` = SAT/CEX,
`0#64` = Unknown/Reject) shared across `Kissat`, `Bitblast`, `Arisca`, and `Cec`. -/
structure Verdict3Codes where
  reject : BitVec 64 := 0#64
  sat : BitVec 64 := 10#64
  accept : BitVec 64 := 20#64

/-- Canonical `(0#64, 10#64, 20#64)` solver/checker verdict codes. -/
@[expose, reducible] def stdVerdict3 : Verdict3Codes := {}

/-- Generic 3-way verdict (`reject` / `sat` / `accept`) + heap-footprint soundness lift over
`BenchAbi` (unifying `Kissat` UNSAT + Dual SAT/UNSAT and `Cec` 3-way soundness). -/
theorem abi_verdict3_of_fnspec (A : BenchAbi) (hh : A.T.mach.Host)
    {sym : Sym} {b nX : Nat} {as : List Ty} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec hh sym spec b nX) (codes : Verdict3Codes := stdVerdict3)
    {args : Tup Val as} {PreMem PostMem : Mem 64 → Prop} {PAcc PSat : Prop}
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (PreMem ⋆ A.entryFrame s ra b ⋆ R) (A.T.mach.mem s))
    (hspec : ∀ m, PreMem m →
      spec args m
        (fun r m' =>
          (r.1 = codes.reject ∨ r.1 = codes.sat ∨ r.1 = codes.accept) ∧
          (r.1 = codes.accept → PAcc) ∧ (r.1 = codes.sat → PSat) ∧ PostMem m')
        (fun _ _ _ _ => False)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = codes.reject ∨
          A.retGpr (A.T.mach.data st) = codes.sat ∨
          A.retGpr (A.T.mach.data st) = codes.accept) ∧
        (A.retGpr (A.T.mach.data st) = codes.accept → PAcc) ∧
        (A.retGpr (A.T.mach.data st) = codes.sat → PSat) ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧ A.spRestored s (A.T.mach.data st) ∧
        (PostMem ⋆ A.exitFrame s b ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_footprint A hh hfn
      (OutPred := fun rc m' =>
        (rc = codes.reject ∨ rc = codes.sat ∨ rc = codes.accept) ∧
        (rc = codes.accept → PAcc) ∧ (rc = codes.sat → PSat) ∧ PostMem m')
      s ra R hargs hsp hmem hspec)
  rintro st ⟨hpc, hcs, hspR, m', ⟨hdom, hacc, hsat, hpm⟩, hm'⟩
  exact ⟨hpc, hdom, hacc, hsat, hcs, hspR, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hpm)) hm'⟩

/-- Answer-only projection of `abi_verdict3_of_fnspec` (dropping exit-frame / callee-saved terms).
-/
theorem abi_verdict3_answer_of_fnspec (A : BenchAbi) (hh : A.T.mach.Host)
    {sym : Sym} {b nX : Nat} {as : List Ty} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec hh sym spec b nX) (codes : Verdict3Codes := stdVerdict3)
    {args : Tup Val as} {PreMem PostMem : Mem 64 → Prop} {PAcc PSat : Prop}
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.T.ArgsIn args s) (hsp : A.stackPre s ra)
    (hmem : (PreMem ⋆ A.entryFrame s ra b ⋆ R) (A.T.mach.mem s))
    (hspec : ∀ m, PreMem m →
      spec args m
        (fun r m' =>
          (r.1 = codes.reject ∨ r.1 = codes.sat ∨ r.1 = codes.accept) ∧
          (r.1 = codes.accept → PAcc) ∧ (r.1 = codes.sat → PSat) ∧ PostMem m')
        (fun _ _ _ _ => False)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = codes.reject ∨
          A.retGpr (A.T.mach.data st) = codes.sat ∨
          A.retGpr (A.T.mach.data st) = codes.accept) ∧
        (A.retGpr (A.T.mach.data st) = codes.accept → PAcc) ∧
        (A.retGpr (A.T.mach.data st) = codes.sat → PSat))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) :=
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, hdom, hacc, hsat, _⟩ => ⟨hpc, hdom, hacc, hsat⟩)
    (abi_verdict3_of_fnspec A hh hfn codes s ra R hargs hsp hmem hspec)

/-! ## 4. Function-Bound, Variable-Window, Existential-NV, `[i8]`, & Padded-Slab Runners -/

/-- Run an established `A.T.FnSpec` on `cert.host` requiring only `cert.bound nm ≤ A.maxStack`
(even when `maxB > A.maxStack`), projecting `A.retGpr = v` and pure witness `φ`
(unifying `Cec` `NV-1` and `Bitblast.KbNvCommon` runners). -/
theorem abi_nv_run_ret1_of_fnSpec (A : BenchAbi) {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl mod ext₀ exits nX maxB)
    {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec cert.host nm spec (cert.bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (v : BitVec 64) {φ : Prop}
    (hbound : cert.bound nm ≤ A.maxStack) (hbs : bsMem.length ≤ A.maxMem)
    (hargs : (A.T.assignArgs as).isSome = true)
    {Q : Post [i64]} (hs : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ φ) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = v ∧ φ)
      (A.T.mach.mkState (A.init.initState (cert.bound nm) bsMem args)
        (A.T.mach.labelAddr cert.host nm)) := by
  refine nv_run_of_fnSpec cert A.init hfn bsMem args hbound hbs hargs hs fun st h => ?_
  rcases h with ⟨hpc, rets, m', hq, hrets, _⟩ | ⟨_, _, _, _, hx, _⟩
  · obtain ⟨rfl, hφ⟩ := hQ rets m' hq
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets, hφ⟩
  · exact hx.elim

/-- Separation-preserving variant of `abi_nv_run_ret1_of_fnSpec` projecting
`P ⋆ A.initExitFrame (cert.bound nm) ⋆ emp` (unifying `CecCertCommon.cec_nv_kitten_run_of_target`
and `Bitblast.KbNvCommon.kb_nv_cdcl_run_of_cert`). -/
theorem abi_nv_run_ret1_sep_of_fnSpec (A : BenchAbi) {mod : Module}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl mod ext₀ exits nX maxB)
    {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec cert.host nm spec (cert.bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (v : BitVec 64) (P : Mem 64 → Prop)
    (hbound : cert.bound nm ≤ A.maxStack) (hbs : bsMem.length ≤ A.maxMem)
    (hargs : (A.T.assignArgs as).isSome = true)
    {Q : Post [i64]} (hs : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m') :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = v ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ P ⋆ A.initExitFrame (cert.bound nm) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (cert.bound nm) bsMem args)
        (A.T.mach.labelAddr cert.host nm)) := by
  refine nv_run_of_fnSpec cert A.init hfn bsMem args hbound hbs hargs hs fun st h => ?_
  rcases h with ⟨hpc, rets, m', hq, hrets, _, hm⟩ | ⟨_, _, _, _, hx, _⟩
  · obtain ⟨rfl, hP⟩ := hQ rets m' hq
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets,
      sep_mono_mid (fun _ hex => A.initExitFrame_of_exit hex)
        (sep_mono (fun _ => sep_mono (fun _ e => e ▸ hP)) hm)⟩
  · exact hx.elim

/-- End-to-end `ArchClaimTarget` + `ModuleOk` concrete non-vacuity runner requiring only
`cert.bound f.name ≤ τ.abi.maxStack` and `bsMem.length ≤ τ.abi.maxMem`. -/
theorem target_nv_run_ret1_of_moduleOk (τ : ArchClaimTarget) {mod : Module} {nX maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl mod [] [] nX maxB)
    {Γ : Env} (hM : ModuleOk Γ mod) (hleg : LegalSigAll τ.abi.lt mod.fns)
    {f : Fn} (hf : f ∈ mod.fns) (hret : f.rs = [i64]) (hnoex : InlNoExit Γ f)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : BitVec 64) {φ : Prop}
    (hbound : cert.bound f.name ≤ τ.abi.maxStack) (hbs : bsMem.length ≤ τ.abi.maxMem)
    (hargs : (τ.abi.T.assignArgs f.as).isSome = true)
    {Q : Post [i64]}
    (hs : Γ f.name f.as [i64] args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ φ) :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st => τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = v ∧ φ)
      (τ.abi.T.mach.mkState (τ.abi.init.initState (cert.bound f.name) bsMem args)
        (τ.abi.T.mach.labelAddr cert.host f.name)) := by
  letI := τ.postPairOk
  have hfn := abi_fnSpec_cast
    (host_module_fnSpec_noExit_of_moduleOk cert hleg hM hf hnoex).2 rfl hret rfl
  exact abi_nv_run_ret1_of_fnSpec τ.abi cert hfn bsMem args v hbound hbs hargs hs hQ

/-- Separation-preserving `ArchClaimTarget` + `ModuleOk` concrete non-vacuity runner. -/
theorem target_nv_run_ret1_sep_of_moduleOk (τ : ArchClaimTarget) {mod : Module} {nX maxB : Nat}
    (cert : LinkedCert τ.abi.T τ.abi.L τ.abi.lt τ.abi.hcl mod [] [] nX maxB)
    {Γ : Env} (hM : ModuleOk Γ mod) (hleg : LegalSigAll τ.abi.lt mod.fns)
    {f : Fn} (hf : f ∈ mod.fns) (hret : f.rs = [i64]) (hnoex : InlNoExit Γ f)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : BitVec 64) (P : Mem 64 → Prop)
    (hbound : cert.bound f.name ≤ τ.abi.maxStack) (hbs : bsMem.length ≤ τ.abi.maxMem)
    (hargs : (τ.abi.T.assignArgs f.as).isSome = true)
    {Q : Post [i64]}
    (hs : Γ f.name f.as [i64] args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m') :
    Eventually (τ.abi.T.mach.step cert.host)
      (fun st => τ.abi.T.mach.pc st = τ.abi.init.ra0 ∧
        τ.abi.retGpr (τ.abi.T.mach.data st) = v ∧
        (τ.abi.T.mach.mem (τ.abi.T.mach.data st) =⋆
          P ⋆ τ.abi.initExitFrame (cert.bound f.name) ⋆ emp))
      (τ.abi.T.mach.mkState (τ.abi.init.initState (cert.bound f.name) bsMem args)
        (τ.abi.T.mach.labelAddr cert.host f.name)) := by
  letI := τ.postPairOk
  have hfn := abi_fnSpec_cast
    (host_module_fnSpec_noExit_of_moduleOk cert hleg hM hf hnoex).2 rfl hret rfl
  exact abi_nv_run_ret1_sep_of_fnSpec τ.abi cert hfn bsMem args v P hbound hbs hargs hs hQ

/-- Construct an existential concrete `Mem 64` non-vacuity witness (`∃ s ra R, Pre ∧ Eventually`)
on arbitrary host `hh` from `A.init.initState b bs args` (unifying
`Kissat.CertParamCommon.unsat_nonvacuous_of_fnspec`). -/
theorem abi_exists_nv_of_fnSpec (A : BenchAbi) (hh : A.T.mach.Host)
    {sym : Sym} {b nX : Nat} {as : List Ty} {spec : Spec as [i64]}
    (hfn : A.T.FnSpec hh sym spec b nX) (hb : b ≤ A.maxStack)
    (bs : List UInt8) (args : Tup Val as) (hbs : bs.length ≤ A.maxMem)
    (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {PreMem : Mem 64 → Prop} (hpre : PreMem (bs.At 0x1000#64))
    (hentry : ∀ s m, A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) A.init.ra0 b m →
      A.entryFrame s A.init.ra0 b m)
    (hsp0 : A.stackPre (A.init.initState b bs args) A.init.ra0)
    (v : BitVec 64) {φ : Prop}
    (hspec : spec args (bs.At 0x1000#64) (fun r _ => r = (v, ()) ∧ φ) (fun _ _ _ _ => False)) :
    ∃ (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop),
      A.T.ArgsIn args s ∧ A.stackPre s ra ∧
      (PreMem ⋆ A.entryFrame s ra b ⋆ R) (A.T.mach.mem s) ∧
      Eventually (A.T.mach.step hh)
        (fun st => A.T.mach.pc st = ra ∧ A.retGpr (A.T.mach.data st) = v ∧ φ)
        (A.T.mach.mkState s (A.T.mach.labelAddr hh sym)) := by
  let s := A.init.initState b bs args
  have h1 := A.init.mem_entry b bs args hb hbs
  rw [← A.init.get_sp b bs args] at h1
  have h1' : (Eq (bs.At 0x1000#64) ⋆ A.entryFrame s A.init.ra0 b ⋆ emp) (A.T.mach.mem s) :=
    sep_mono_mid (fun m he => hentry s m he) h1
  have hdm : (PreMem ⋆ A.entryFrame s A.init.ra0 b ⋆ emp) (A.T.mach.mem s) :=
    sep_mono (fun _ => sep_mono (fun _ e => e ▸ hpre)) h1'
  have hain := A.init.argsIn b bs args hargs
  refine ⟨s, A.init.ra0, emp, hain, hsp0, hdm, ?_⟩
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn hspec s A.init.ra0 emp hain hsp0 h1')
  rintro st ⟨hpc, _, _, _, ⟨heq, hφ⟩, _⟩
  exact ⟨hpc, congrArg Prod.fst heq, hφ⟩

/-- Run any `A.T`-compiled non-exiting `[i64]`-returning function on `A.init` with `rtMem` placed
after a `padLen`-byte zero-padding gap at `0x1000#64`, preserving `region 0x1000#64 padLen` and
`A.initExitFrame b` (unifying `LcnfC0CertCommon.abi_padRt_of_returns`). -/
theorem abi_padRt_of_returns (A : BenchAbi) (hh : A.T.mach.Host) {sym : Sym} {b nX padLen : Nat}
    {rtBytes : List UInt8} {rtBase : BitVec 64} {rtMem : Mem 64} {as : List Ty}
    {spec : Spec as [i64]} (hfn : A.T.FnSpec hh sym spec b nX) (args : Tup Val as)
    (hb : b ≤ A.maxStack) (hfit : padLen + rtBytes.length ≤ A.maxMem)
    (h264 : padLen + rtBytes.length ≤ 2 ^ 64) (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    (hbase : (0x1000#64 : BitVec 64) + BitVec.ofNat 64 padLen = rtBase)
    (hrt : rtMem = rtBytes.At rtBase) {Q : Post [i64]}
    (hspec : spec args rtMem Q (fun _ _ _ _ => False)) :
    let padBytes := List.replicate padLen (0 : UInt8)
    let s0 := A.init.initState b (padBytes ++ rtBytes) args
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        ∃ m', Q (A.retGpr (A.T.mach.data st), ()) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.initExitFrame b ⋆
            region 0x1000#64 padLen))
      (A.T.mach.mkState s0 (A.T.mach.labelAddr hh sym)) := by
  intro padBytes s0
  have hpad : padBytes.length = padLen := List.length_replicate
  have hlenBs : (padBytes ++ rtBytes).length ≤ A.maxMem := by
    rw [List.length_append, hpad]; exact hfit
  have hlen2 : padBytes.length + rtBytes.length ≤ 2 ^ 64 := by
    rw [hpad]; exact h264
  have hsp : A.T.mach.getGpr s0 A.T.frame.sp = A.init.sp0 := A.init.get_sp b _ args
  have hm := A.init.mem_entry b (padBytes ++ rtBytes) args hb hlenBs
  have hsep := Mem.At_append_sep padBytes rtBytes 0x1000#64 hlen2
  rw [hpad, hbase, ← hrt] at hsep
  rw [← hsp] at hm
  have hm' :
      (A.T.mach.mem s0 =⋆ Eq rtMem ⋆ A.T.Entry (A.T.mach.getGpr s0 A.T.frame.sp) A.init.ra0 b ⋆
        Eq (padBytes.At 0x1000#64)) := by
    have hm1 :
        (A.T.mach.mem s0 =⋆ (Eq (padBytes.At 0x1000#64) ⋆ Eq rtMem) ⋆
          A.T.Entry (A.T.mach.getGpr s0 A.T.frame.sp) A.init.ra0 b ⋆ emp) := by
      rw [← hsep]; exact hm
    exact sep_cast hm1 (by simp only [sep_emp]; ac_rfl)
  refine eventually_weaken _ _ _ _ ?_
    (hfn args rtMem Q (fun _ _ _ _ => False) hspec s0 A.init.ra0
      (Eq (padBytes.At 0x1000#64)) (A.init.argsIn b _ args hargs)
      (A.init.raReg b _ args) (by rw [hsp]; exact A.init.spEntry) hm')
  rintro st (⟨hpc, ⟨r, ⟨⟩⟩, m', hQ, hrets, _, hmOut⟩ | ⟨_, _, _, _, hx, _⟩)
  · rw [← A.retGpr_eq_of_retsIn hrets] at hQ
    rw [hsp] at hmOut
    have hmExit := sep_mono_mid (fun _ hex => A.initExitFrame_of_exit hex) hmOut
    exact ⟨hpc, m', hQ, sep_mono_r (fun _ h => ⟨padBytes, hpad, h.symm⟩) hmExit⟩
  · exact hx.elim

/-- Generalization of `abi_run_ret1_sep_i64` for `LinkedCert` allowing `bytes.length ≤ A.maxMem`
(unifying `LcnfC0CertCommon.abi_run_ret1_sep_i64_mem`). -/
theorem abi_run_ret1_sep_i64_mem (A : BenchAbi) {mod : Module} {exits : List Sym} {nX maxB : Nat}
    {as : List Ty} (cert : LinkedCert A.T A.L A.lt A.hcl mod [] exits nX maxB)
    {sym : Sym} {spec : Spec as [i64]} (hfn : A.T.FnSpec cert.host sym spec (cert.bound sym) nX)
    (bytes : List UInt8) (xs : Tup Val as) (v : BitVec 64) (P : Mem 64 → Prop)
    (hlen : bytes.length ≤ A.maxMem) (hbound : maxB ≤ A.maxStack := by omega)
    (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec xs (bytes.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m') :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = v ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ P ⋆ A.initExitFrame (cert.bound sym) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (cert.bound sym) bytes xs)
        (A.T.mach.labelAddr cert.host sym)) :=
  abi_nv_run_ret1_sep_of_fnSpec A cert hfn bytes xs v P
    (Nat.le_trans (cert.bound_le_max sym) hbound) hlen hargs hspec hQ

/-- Generalization of `LinkedCert.run_ret1_sep` with `bytes.length ≤ A.maxMem` and `[i8]` output
projected via `(A.retGpr _).setWidth 8 = v` (unifying `LcnfC0CertCommon.abi_run_ret1_sep_i8_mem`).
-/
theorem abi_run_ret1_sep_i8_mem (A : BenchAbi) {mod : Module} {exits : List Sym} {nX maxB : Nat}
    {as : List Ty} (cert : LinkedCert A.T A.L A.lt A.hcl mod [] exits nX maxB)
    {sym : Sym} {spec : Spec as [i8]} (hfn : A.T.FnSpec cert.host sym spec (cert.bound sym) nX)
    (bytes : List UInt8) (xs : Tup Val as) (v : BitVec 8) (P : Mem 64 → Prop)
    (hlen : bytes.length ≤ A.maxMem) (hbound : maxB ≤ A.maxStack := by omega)
    (hargs : (A.T.toIsa.assignArgs as).isSome = true)
    (h8 : ∀ v' s', A.T.RetsIn (bs := [i8]) (v', ()) s' → (A.retGpr s').setWidth 8 = v')
    {Q : Post [i8]} (hspec : spec xs (bytes.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m') :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧
        (A.retGpr (A.T.mach.data st)).setWidth 8 = v ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆ P ⋆ A.initExitFrame (cert.bound sym) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (cert.bound sym) bytes xs)
        (A.T.mach.labelAddr cert.host sym)) := by
  refine eventually_weaken _ _ _ _ ?_
    (cert.run_ret1_sep A.init hfn bytes xs v P hlen hargs hspec hQ hbound)
  rintro st ⟨hpc, hrets, hm⟩
  exact ⟨hpc, h8 v _ hrets, sep_mono_mid (fun _ hex => A.initExitFrame_of_exit hex) hm⟩

/-! ## 5. `DualClaimTargets`: Dual-Architecture `ArchClaimTarget` Lifting -/

/-- Paired dual-architecture `ArchClaimTarget` bundle (e.g. `x64ArchTarget` + `arm64ArchTarget`)
connecting `DualArchCertKit.DualLinkedCert` directly to `ArchClaimTarget`-parameterized soundness
and `NV-1` execution theorems. -/
structure DualClaimTargets where
  fst : ArchClaimTarget
  snd : ArchClaimTarget

namespace DualClaimTargets

/-- Project the reducible `DualCertTargets` descriptor for `DualLinkedCert`. -/
@[expose, reducible] def certTargets (τ : DualClaimTargets) : DualCertTargets :=
  ⟨τ.fst.abi.certTarget, τ.snd.abi.certTarget⟩

/-- Project `DualAbiTargets` from `DualClaimTargets`. -/
@[expose, reducible] def abiTargets (τ : DualClaimTargets) : DualAbiTargets :=
  ⟨τ.fst.abi, τ.snd.abi, τ.fst.postPairOk, τ.snd.postPairOk⟩

/-- Lift any `ArchClaimTarget`-parameterized certificate theorem simultaneously onto both sides
of a `DualLinkedCert`. -/
theorem liftCert (τ : DualClaimTargets) {mod : Module}
    {extFst extSnd : List (SigEntry × Nat)} {exits : List Sym} {nX maxB : Nat}
    (cert : DualLinkedCert τ.certTargets mod extFst extSnd exits nX maxB)
    {Claim : ∀ (t : ArchClaimTarget) {ext₀},
      LinkedCert t.abi.T t.abi.L t.abi.lt t.abi.hcl mod ext₀ exits nX maxB → Prop}
    (thm : ∀ (t : ArchClaimTarget) {ext₀}
      (c : LinkedCert t.abi.T t.abi.L t.abi.lt t.abi.hcl mod ext₀ exits nX maxB), Claim t c) :
    Claim τ.fst cert.fst ∧ Claim τ.snd cert.snd :=
  ⟨thm τ.fst cert.fst, thm τ.snd cert.snd⟩

/-- Paired `ModuleOk` concrete non-vacuity runner across both targets of a zero-extern
`DualLinkedCert`. -/
theorem nv_run_ret1_pair_of_moduleOk (τ : DualClaimTargets) {mod : Module} {nX maxB : Nat}
    (cert : DualLinkedCert τ.certTargets mod [] [] [] nX maxB)
    {Γ : Env} (hM : ModuleOk Γ mod)
    (hleg₁ : LegalSigAll τ.fst.abi.lt mod.fns) (hleg₂ : LegalSigAll τ.snd.abi.lt mod.fns)
    {f : Fn} (hf : f ∈ mod.fns) (hret : f.rs = [i64]) (hnoex : InlNoExit Γ f)
    (bsMem : List UInt8) (args : Tup Val f.as) (v : BitVec 64) {φ : Prop}
    (hbound₁ : cert.fst.bound f.name ≤ τ.fst.abi.maxStack)
    (hbound₂ : cert.snd.bound f.name ≤ τ.snd.abi.maxStack)
    (hbs₁ : bsMem.length ≤ τ.fst.abi.maxMem) (hbs₂ : bsMem.length ≤ τ.snd.abi.maxMem)
    (hargs₁ : (τ.fst.abi.T.assignArgs f.as).isSome = true)
    (hargs₂ : (τ.snd.abi.T.assignArgs f.as).isSome = true)
    {Q : Post [i64]}
    (hs : Γ f.name f.as [i64] args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ φ) :
    Eventually (τ.fst.abi.T.mach.step cert.fst.host)
        (fun st => τ.fst.abi.T.mach.pc st = τ.fst.abi.init.ra0 ∧
          τ.fst.abi.retGpr (τ.fst.abi.T.mach.data st) = v ∧ φ)
        (τ.fst.abi.T.mach.mkState (τ.fst.abi.init.initState (cert.fst.bound f.name) bsMem args)
          (τ.fst.abi.T.mach.labelAddr cert.fst.host f.name)) ∧
      Eventually (τ.snd.abi.T.mach.step cert.snd.host)
        (fun st => τ.snd.abi.T.mach.pc st = τ.snd.abi.init.ra0 ∧
          τ.snd.abi.retGpr (τ.snd.abi.T.mach.data st) = v ∧ φ)
        (τ.snd.abi.T.mach.mkState (τ.snd.abi.init.initState (cert.snd.bound f.name) bsMem args)
          (τ.snd.abi.T.mach.labelAddr cert.snd.host f.name)) :=
  ⟨target_nv_run_ret1_of_moduleOk τ.fst cert.fst hM hleg₁ hf hret hnoex bsMem args v
      hbound₁ hbs₁ hargs₁ hs hQ,
   target_nv_run_ret1_of_moduleOk τ.snd cert.snd hM hleg₂ hf hret hnoex bsMem args v
      hbound₂ hbs₂ hargs₂ hs hQ⟩

end DualClaimTargets

end LeanQbe.T.Examples.ExampleCertCommonKit
