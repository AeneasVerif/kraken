/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.AbiLemmas
public import LeanQbe.T.LeanLCNF.LcnfC0FullFlat
public import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Target-Generic Certificate Bridges for LCNF C0 Runtime & Demos (`LcnfC0CertCommon`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0`
`MainHints`/`Spill`/`Live`, `<= std3`) shared theorem layer factored out of the dual-arch
`LcnfC0FullCert{X64,Arm64}` and `LcnfC0*DemoCert{X64,Arm64}` modules:

1. **80-function `rtC0CoreMod` bridges** (`rtC0CoreCert_bounds_len_of`,
   `rtC0Core_all_fnSpec_of`, `rtC0Core_all_fnSpec_src_of`, `rtC0Core_fnSpec_src_at_idx_of`,
   `rtC0Core_alloc_fnSpec_of`, `rtC0Core_extra_fnSpecs_of`, `rtC0Core_nat_slow_fnSpec_of`,
   `rtC0Core_nat_to_str_fnSpec_of`, `rtC0CoreScc_of`).
2. **Demo membership & `BenchAbi` padded-slab execution helpers** (`lcnfProg_mem_of_getElem`,
   `lcnfLinked_mem_of_prog`, `abi_padRt_dmem_entry`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.CertCommon

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.LeanLCNF Kraken
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-! ## 1. Target-Generic `rtC0CoreMod` `LinkedCert` & `FnSpec` Bridges -/

section RtCore

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}

private theorem rtC0CoreMod_hwp :
    ∀ fn ∈ rtC0CoreMod.fns, ∀ xs m Q X,
      rtC0CoreEnv fn.name fn.as fn.rs xs m Q X → Func.wp rtC0CoreEnv fn.body xs m Q X := by
  intro fn hfn xs m Q X hc
  obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hfn
  exact (rtC0CoreMod_moduleOk.fnsOk pre fn post hsp).2.2 xs m Q X hc

/-- Every `rtC0CoreMod` `LinkedCert` has exactly `80` recorded stack-bound entries. -/
theorem rtC0CoreCert_bounds_len_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048) :
    cert.bounds.length = 80 :=
  cert.bounds_length.trans rtC0CoreFns_length

/-- Lift an `80`-fn `rtC0CoreMod` `LinkedCert` into `LinkedCertScc` with `exits := rtExitSyms`. -/
@[expose] noncomputable def rtC0CoreScc_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    (hcalls : checkChunksCalls rtExitSyms [] (cert.chunks.map Chunk.acyc) = true) :
    LinkedCertScc T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048 [] :=
  LinkedCertScc.ofLinkedCert cert rfl hcalls

section RtCoreSpec

variable [PostPairOk T]

/-- Whole-module legalized `T.Defined` + `T.FnSpec` across all `80` runtime functions on
`cert.host` (`nX = 64`). -/
theorem rtC0Core_all_fnSpec_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    T.Defined cert.host fn.name ∧
    T.FnSpec cert.host fn.name
      (legalEnv lt (Env.ofModule rtC0CoreMod rtC0CoreEnv)
        fn.name (lt.legalSig fn.as) (lt.legalSig fn.rs))
      (cert.bound fn.name) 64 :=
  cert.fnSpec_host rtC0CoreEnv rtC0CoreMod_checkAcyclic rtC0CoreMod_fns_wf rtC0CoreMod_hwp hfn

/-- Whole-module source-signature `T.Defined` + `T.FnSpec` across all `80` runtime functions on
`cert.host` (`nX = 64`). -/
theorem rtC0Core_all_fnSpec_src_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    (hleg : LegalSigAll lt rtC0CoreMod.fns) {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    T.Defined cert.host fn.name ∧
    T.FnSpec cert.host fn.name
      (fun args m Q X => rtC0CoreEnv fn.name fn.as fn.rs args m Q
        (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'))
      (cert.bound fn.name) 64 := by
  obtain ⟨hdef, hsp⟩ := rtC0Core_all_fnSpec_of cert hfn
  obtain ⟨has, hrs⟩ := hleg fn hfn
  have hmem : (fn.name, fn.as, fn.rs) ∈ rtC0CoreMod.sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq has hrs hmem hsp⟩

/-- Index-accessed source-signature `T.Defined` + `T.FnSpec` for any `i < 80`. -/
theorem rtC0Core_fnSpec_src_at_idx_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    (hleg : LegalSigAll lt rtC0CoreMod.fns) {i : Nat} (hi : i < rtC0CoreMod.fns.length) :
    T.Defined cert.host (rtC0CoreMod.fns[i]).name ∧
    T.FnSpec cert.host (rtC0CoreMod.fns[i]).name
      (fun args m Q X =>
        rtC0CoreEnv (rtC0CoreMod.fns[i]).name (rtC0CoreMod.fns[i]).as (rtC0CoreMod.fns[i]).rs
          args m Q (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'))
      (cert.bound (rtC0CoreMod.fns[i]).name) 64 :=
  rtC0Core_all_fnSpec_src_of cert hleg (List.getElem_mem hi)

/-- Unwrapped machine-level `T.FnSpec` for `lcnf_alloc` (`[i64, i64] → [i64]`). -/
theorem rtC0Core_alloc_fnSpec_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    (hleg : LegalSigAll lt rtC0CoreMod.fns) :
    T.Defined cert.host "lcnf_alloc" ∧
    T.FnSpec cert.host "lcnf_alloc" lcnfAllocRemSpec (cert.bound "lcnf_alloc") 64 :=
  let h := rtC0Core_fnSpec_src_at_idx_of cert hleg (i := 0) (by decide)
  ⟨h.1, Target.FnSpec.of_spec T h.2 fun _ _ _ _ hs => rtC0CoreEnv_lcnf_alloc hs⟩

/-- Combined machine-level `T.FnSpec` bundle for `lcnf_dec_ref_cold`, `lcnf_clo_under`, and
`lcnf_ba_empty` on `cert.host`. -/
theorem rtC0Core_extra_fnSpecs_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    (hleg : LegalSigAll lt rtC0CoreMod.fns) :
    (T.Defined cert.host "lcnf_dec_ref_cold" ∧
      T.FnSpec cert.host "lcnf_dec_ref_cold" lcnfDecRefColdSpec
        (cert.bound "lcnf_dec_ref_cold") 64) ∧
    (T.Defined cert.host "lcnf_clo_under" ∧
      T.FnSpec cert.host "lcnf_clo_under" lcnfCloUnderSpec
        (cert.bound "lcnf_clo_under") 64) ∧
    (T.Defined cert.host "lcnf_ba_empty" ∧
      T.FnSpec cert.host "lcnf_ba_empty"
        (fun args m Q X => rtC0CoreEnv "lcnf_ba_empty" [i64] [i64] args m Q
          (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'))
        (cert.bound "lcnf_ba_empty") 64) := by
  have hdec := rtC0Core_fnSpec_src_at_idx_of cert hleg (i := 2) (by decide)
  have hclo := rtC0Core_fnSpec_src_at_idx_of cert hleg (i := 4) (by decide)
  have hba := rtC0Core_fnSpec_src_at_idx_of cert hleg (i := 46) (by decide)
  refine ⟨⟨hdec.1, Target.FnSpec.of_spec T hdec.2
      fun _ _ _ _ h => rtC0CoreEnv_lcnf_dec_ref_cold h⟩,
    ⟨hclo.1, Target.FnSpec.of_spec T hclo.2
      fun _ _ _ _ h => rtC0CoreEnv_lcnf_clo_under h⟩,
    hba⟩

/-- Unwrapped machine-level `T.FnSpec` for `lcnf_nat_slow` (`[i64, i64, i64, i64] → [i64]`). -/
theorem rtC0Core_nat_slow_fnSpec_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    (hleg : LegalSigAll lt rtC0CoreMod.fns) :
    T.Defined cert.host "lcnf_nat_slow" ∧
    T.FnSpec cert.host "lcnf_nat_slow" lcnfNatSlowSpec (cert.bound "lcnf_nat_slow") 64 :=
  let h := rtC0Core_fnSpec_src_at_idx_of cert hleg (i := 34) (by decide)
  ⟨h.1, Target.FnSpec.of_spec T h.2 fun _ _ _ _ hs =>
    Runtime.Spec.BigNum.has_lcnf_nat_slow rtC0CoreEnv_sat_bignum _ _ _ _ hs⟩

/-- Unwrapped machine-level `T.FnSpec` for `lcnf_nat_to_str` (`[i64, i64] → [i64]`) against
`lcnfNatToStrSpec`. -/
theorem rtC0Core_nat_to_str_fnSpec_of
    (cert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 2048)
    (hleg : LegalSigAll lt rtC0CoreMod.fns)
    (hleg2 : lt.legalSig [i64, i64] = [i64, i64] := by decide) :
    T.Defined cert.host "lcnf_nat_to_str" ∧
    T.FnSpec cert.host "lcnf_nat_to_str" lcnfNatToStrSpec (cert.bound "lcnf_nat_to_str") 64 := by
  have hsrc := rtC0Core_fnSpec_src_at_idx_of cert hleg (i := 79) (by decide)
  refine ⟨hsrc.1, Target.FnSpec.of_spec T hsrc.2 ?_⟩
  rintro ⟨rt, n, ⟨⟩⟩ m Q X ⟨st, val, objs, R, hIn, hwf, hm, hrest⟩
  refine Runtime.Spec.Strings.has_lcnf_nat_to_str rtC0CoreEnv_sat_strings _ _ _ _ ?_
  refine ⟨st, val, objs, R, hIn, hwf, hm, ?_⟩
  by_cases hsc : (n &&& 1#64) ≠ 0#64
  · simp only [eq_true hsc, ↓reduceIte] at hrest ⊢
    exact hrest
  · simp only [eq_false hsc, ↓reduceIte] at hrest ⊢
    rcases hrest with ⟨nObj, hmem, haddr, hcanon, hrc, hcn⟩
    refine ⟨nObj, hmem, haddr, hcanon, hrc, ?_⟩
    by_cases hzero : trimZeroLimbsLen nObj.limbs nObj.arrSize = 0
    · simp only [eq_true hzero, ↓reduceIte] at hcn ⊢
      exact hcn
    · simp only [eq_false hzero, ↓reduceIte] at hcn ⊢
      by_cases hoob : mpzMaxLimbsNat < trimZeroLimbsLen nObj.limbs nObj.arrSize
      · simp only [eq_true hoob, ↓reduceIte] at hcn ⊢
        exact legal_xpost_of_legalSig_eq hleg2 hcn
      · simp only [eq_false hoob, ↓reduceIte] at hcn ⊢
        exact hcn

end RtCoreSpec

end RtCore

/-! ## 2. Demo Membership & `BenchAbi` Padded-Slab Memory Helpers -/

/-- Any `tf ∈ tfs` yields `tf.toFn ∈ (lcnfProgMod tfs).fns`. -/
theorem lcnfProg_mem_of_mem {tfs : List Frontend.C0.TFlatFn} {tf : Frontend.C0.TFlatFn}
    (htf : tf ∈ tfs) : tf.toFn ∈ (lcnfProgMod tfs).fns :=
  List.mem_map.mpr ⟨tf, htf, rfl⟩

/-- Any `f ∈ (lcnfProgMod tfs).fns` belongs to `(linkLcnfWithRtC0 tfs withFloats).fns`. -/
theorem lcnfLinked_mem_of_prog {tfs : List Frontend.C0.TFlatFn} {withFloats : Bool} {f : Fn}
    (hf : f ∈ (lcnfProgMod tfs).fns) : f ∈ (linkLcnfWithRtC0 tfs withFloats).fns :=
  List.mem_append_right _ hf

/-- Run any `A.T`-compiled non-exiting function on `A.init` with `rtMem` after a `padLen`-byte
zero-padding gap at `0x1000#64` (preserving `region 0x1000#64 padLen` and `A.initExitFrame`). -/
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

/-- Generalization of `abi_run_ret1_sep_i64` for `LinkedCert` allowing `bytes.length ≤ A.maxMem`.
-/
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
        (A.T.mach.labelAddr cert.host sym)) := by
  refine eventually_weaken _ _ _ _ ?_
    (cert.run_ret1_sep A.init hfn bytes xs v P hlen hargs hspec hQ hbound)
  rintro st ⟨hpc, hrets, hm⟩
  exact ⟨hpc, A.retGpr_eq_of_retsIn hrets,
    sep_mono_mid (fun _ hex => A.initExitFrame_of_exit hex) hm⟩

/-- Generalization of `LinkedCert.run_ret1_sep` with `bytes.length ≤ A.maxMem` and `[i8]` output
projected via `A.retGpr`. -/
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

end LeanQbe.T.LeanLCNF.CertCommon
