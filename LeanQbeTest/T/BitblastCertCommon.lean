/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Driver
import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Module
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
public import LeanQbe.T.Examples.Bitblast.Build.Flat
import LeanQbe.T.Examples.Bitblast.Proofs.Driver
import LeanQbe.T.Logic.C0StepRules
import Kraken.Mem
import Kraken.Separation
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Proofs.Full
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Native.Std3Guard

/-!
# Shared Arch-Free Proof & Dual-Arch ABI Bridge for `Bitblast` Certificates (`BitblastCertCommon`)

Provides:
1. Refinement from `Bitblast`'s UNSAT-only `kissatSolveBytesUnsatSpec` extern contract to
   `Kissat.Spec.Solver.solveBytesSpec` (`kissatSolveBytesUnsatSpec_refines_solveBytesSpec`),
2. Closed `65`-function `bitblastLinkedMod` (`kissatUnsatStubMod` + `64`-fn `bitblastModule`, `0`
   externs, `0` exits) and `ModuleOk bitblastLinkedEnv bitblastLinkedMod` (`<= std3`, arch-free),
3. Concrete `0x1000#64` `nvProgBytes` slab witnesses fitting `x64Init` / `armInit` (`4148 ≤ 8192`),
4. Arch-generic `ArchKissatAbi` machine-code `FnSpec`, `Eventually` UNSAT soundness, and concrete
   `Mem 64` non-vacuity combinators shared by `BitblastCertX64` and `BitblastCertArm64`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BitblastCertCommon

open Std Std.Internal.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.C0Step
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Build

private def kissatExternEntry : SpecEntry :=
  ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], kissatSolveBytesUnsatSpec, true⟩

private theorem ofTable_mem_of_nodup {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons e' es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : e'.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact ih hmem hnd.2 ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

/-- Refinement from Bitblast's UNSAT-only `kissat_solve_bytes` extern contract to
`Kissat.Spec.Solver.solveBytesSpec`. -/
theorem kissatSolveBytesUnsatSpec_refines_solveBytesSpec
    {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : kissatSolveBytesUnsatSpec xs m Q X) :
    LeanQbe.T.Examples.Kissat.Spec.Solver.solveBytesSpec xs m Q X := by
  rcases xs with ⟨cnfPtr, cnfLen, workPtr, workCap, _fuel, ⟨⟩⟩
  obtain ⟨cnfBytes, R, hcl, hcfit, hwfit, hm, hQ⟩ := h
  refine ⟨(cnfBytes, workCap.toNat), R, ⟨?_, by simp, hcfit, hwfit⟩, hm,
    fun ⟨r, ()⟩ () m' ⟨_, hr20, _⟩ hm' => hQ r m' hm' hr20⟩
  apply BitVec.eq_of_toNat_eq
  rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Conservative UNSAT-safe `kissat_solve_bytes` unit (`ret 0#64` = budget exhausted) closing
`bitblastFlatMod`'s extern slot without recompiling `Kissat.Src`. -/
@[expose] def kissatUnsatStubBody : Func [i64, i64, i64, i64, i64] [i64] :=
  fun _ _ _ => .ret (.imm 0#64, ())

@[expose] def kissatUnsatStubFn : Fn :=
  ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], kissatUnsatStubBody⟩

@[expose] def kissatUnsatStubMod : Module :=
  { fns := [kissatUnsatStubFn] }

theorem kissatUnsatStubBody_wf : kissatUnsatStubBody.Wf := by t_wf_reify

/-- Closed `65`-function linked `Module` (`kissatUnsatStubMod.fns ++ bitblastModule.fns`,
`0` externs, `0` exits). -/
@[expose] def bitblastLinkedMod : Module :=
  { fns := kissatUnsatStubMod.fns ++ bitblastModule.fns, externs := [], exits := [] }

theorem bitblastLinkedMod_fns_eq :
    bitblastLinkedMod.fns = kissatUnsatStubMod.fns ++ bitblastModule.fns := rfl

theorem bitblastLinkedMod_fns_flat_eq :
    bitblastLinkedMod.fns = kissatUnsatStubMod.fns ++ bitblastFlatMod.fns :=
  congrArg (kissatUnsatStubMod.fns ++ ·) bitblastFlatMod_fns_eq.symm

theorem bitblastLinkedMod_checkAcyclic : bitblastLinkedMod.checkAcyclic = true := by
  t_kernel_rfl

theorem bitblastLinkedMod_wf : ∀ f ∈ bitblastLinkedMod.fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with hs | hb
  · simp only [kissatUnsatStubMod, List.mem_singleton] at hs
    exact hs ▸ kissatUnsatStubBody_wf
  · exact bitblastModule_wf f hb

/-- Canonical `Env` for `bitblastLinkedMod` (`bitblastEnv` already covers `kissat_solve_bytes` and
all `64` Bitblast functions). -/
abbrev bitblastLinkedEnv : Env := bitblastEnv

theorem bitblastLinkedEnv_noExit (f : Sym) (as bs : List Ty) (xs : Tup Val as)
    (m : Mem 64) (Q : Post bs) (X X' : XPost)
    (h : bitblastLinkedEnv f as bs xs m Q X) :
    bitblastLinkedEnv f as bs xs m Q X' :=
  bitblastEnv_noExit f as bs xs m Q X X' h

theorem bitblastLinkedEnv_sound :
    ∀ fn ∈ bitblastLinkedMod.fns, ∀ xs m Q X,
      bitblastLinkedEnv fn.name fn.as fn.rs xs m Q X →
      Func.wp bitblastLinkedEnv fn.body xs m Q X := by
  intro fn hfn xs m Q X hs
  rcases List.mem_append.mp hfn with hstub | hbb
  · simp only [kissatUnsatStubMod, List.mem_singleton] at hstub
    subst hstub
    have hk : kissatExternEntry.eff xs m Q X :=
      ofTable_mem_of_nodup (tbl := bitblastSpecTable) (e := kissatExternEntry)
        (by simp [kissatExternEntry, bitblastSpecTable]) bitblastSpecTable_nodup hs
    rcases xs with ⟨_, _, _, _, _, ⟨⟩⟩
    obtain ⟨_, _, _, _, _, hm, hQ⟩ := hk
    dsimp only [Func.wp, kissatUnsatStubFn, kissatUnsatStubBody, wp, vals, Arg.val]
    exact hQ 0#64 m hm (fun h20 => nomatch h20)
  · obtain ⟨b1, b2, hb⟩ := List.mem_iff_append.mp hbb
    have hwp := bitblast_moduleOk.wp_restrict hb hs
    have hwf := (bitblast_moduleOk.fnsOk b1 fn b2 hb).1
    have hcalls := (bitblast_moduleOk.fnsOk b1 fn b2 hb).2.1
    exact wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls (fun _ _ _ _ _ _ _ _ hG => hG.2) m hwp

theorem bitblastLinkedEnv_moduleOk : ModuleOk bitblastLinkedEnv bitblastLinkedMod :=
  Module.moduleOk_of_checkAcyclic bitblastLinkedMod_checkAcyclic
    bitblastLinkedMod_wf bitblastLinkedEnv_sound

theorem bitblastLinked_bvSolveBytesSpec
    {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : bvSolveBytesSpec xs m Q X) :
    bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  bitblastEnv_row_at 63
    ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], bvSolveBytesSpec, true⟩
    (by rfl) (fun _ _ _ _ hs => hs) xs m Q X h

/-! ## Concrete `0x1000#64` Non-Vacuity Slab (`4148 ≤ 8192` bytes) -/

@[expose] def nvSlabPtr : BitVec 64 := 0x1000#64
@[expose] def nvSlabWorkPtr : BitVec 64 := 0x1034#64
@[expose] def nvSlabBytes : List UInt8 := nvProgBytes ++ List.replicate 0x1000 (0 : UInt8)

theorem nvSlabBytes_length : nvSlabBytes.length = 4148 := by
  rw [nvSlabBytes, List.length_append, List.length_replicate]; decide

theorem nvSlabBytes_le_8192 : nvSlabBytes.length ≤ 8192 := by
  rw [nvSlabBytes_length]; decide

theorem nvSlab_trivialUnsat :
    bvSolveTrivialUnsatCond nvSlabPtr nvProgBytes nvSlabWorkPtr nvWorkCap nvFuel := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    nvProgBytes_valid, ⟨by decide, by decide⟩, ?_, by decide⟩
  intro i hi
  have h3 : u32At nvProgBytes 3 = 1 := by decide
  have hi0 : i = 0 := by omega
  subst hi0; decide

theorem nvSlab_sep :
    (bytes nvSlabPtr nvProgBytes ⋆ region nvSlabWorkPtr nvWorkCap.toNat ⋆
      (ExtHashMap.emp : Mem 64 → Prop)) (nvSlabBytes.At nvSlabPtr) := by
  have hl_p : nvProgBytes.length = 52 := rfl
  have hl_rep : (List.replicate 0x1000 (0 : UInt8)).length = 0x1000 := List.length_replicate
  have hlen : nvProgBytes.length + (List.replicate 0x1000 (0 : UInt8)).length ≤ 2 ^ 64 := by
    rw [hl_p, hl_rep]; decide
  have hsep := Mem.At_append_sep nvProgBytes (List.replicate 0x1000 (0 : UInt8)) nvSlabPtr hlen
  have hself : Eq (nvSlabBytes.At nvSlabPtr) (nvSlabBytes.At nvSlabPtr) := rfl
  have hadr : nvSlabPtr + BitVec.ofNat 64 nvProgBytes.length = nvSlabWorkPtr := by rw [hl_p]; rfl
  rw [show nvSlabBytes = nvProgBytes ++ List.replicate 0x1000 (0 : UInt8) from rfl,
    hsep, hadr] at hself
  have h1 : (bytes nvSlabPtr nvProgBytes ⋆ region nvSlabWorkPtr nvWorkCap.toNat)
      (nvSlabBytes.At nvSlabPtr) := by
    rw [sep_comm] at hself ⊢
    exact sep_mono (P := Eq ((List.replicate 0x1000 (0 : UInt8)).At nvSlabWorkPtr))
      (fun _ h => ⟨List.replicate 0x1000 (0 : UInt8), hl_rep, h.symm⟩) hself
  simpa [Std.ExtHashMap.sep_emp] using h1

theorem nvSlab_bvSolveBytesSpec (Q : Post [i64]) (X : XPost)
    (hQ : ∀ m',
      (bytes nvSlabPtr nvProgBytes ⋆ region nvSlabWorkPtr nvWorkCap.toNat ⋆
        (ExtHashMap.emp : Mem 64 → Prop)) m' →
      (∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat) →
      Q (20#64, ⟨⟩) m') :
    bvSolveBytesSpec (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ⟨⟩)
      (nvSlabBytes.At nvSlabPtr) Q X :=
  ⟨nvProgBytes, ExtHashMap.emp, rfl, nvSlab_sep, fun r m' hm' hunsat htriv => by
    have hr : r = 20#64 := htriv nvSlab_trivialUnsat
    subst hr; exact hQ m' hm' (hunsat rfl)⟩

/-! ## Target-Generic Prefix Sub-Modules & Dual-Arch `ArchKissatAbi` Combinators -/

@[expose] noncomputable def bitblastPref1Mod : Module := { fns := bitblastFlatMod.fns.take 22 }
@[expose] noncomputable def bitblastPref2Mod : Module := { fns := bitblastFlatMod.fns.take 33 }
@[expose] noncomputable def bitblastPref3Mod : Module := { fns := bitblastFlatMod.fns.take 44 }
@[expose] noncomputable def bitblastPref4Mod : Module := { fns := bitblastFlatMod.fns.take 54 }
@[expose] def nvUnsatArgs : Tup Val [i64, i64, i64, i64, i64] :=
  (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ())

theorem bvSolveBytesFn_mem_linked : bvSolveBytesFn ∈ bitblastLinkedMod.fns :=
  List.mem_append_right _
    (List.mem_of_getElem? (rfl : bitblastModule.fns[63]? = some bvSolveBytesFn))

theorem bitblastCert_bounds_len {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    (cert : LinkedCert T L lt hcl bitblastLinkedMod [] [] 0 2048) :
    cert.bounds.length = 65 :=
  cert.bounds_length.trans rfl

theorem bitblastCert_maxBound_le {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    (cert : LinkedCert T L lt hcl bitblastLinkedMod [] [] 0 2048) :
    cert.bound "bv_solve_bytes" ≤ 2048 :=
  cert.bound_le_max "bv_solve_bytes"

theorem bitblast_bv_solve_bytes_fnSpec_of {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    (cert : LinkedCert T L lt hcl bitblastLinkedMod [] [] 0 2048)
    (hleg : LegalSigAll lt bitblastLinkedMod.fns)
    (hh : T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog hh) k₀)
    (hu : T.LabelsUnique hh) :
    T.Defined hh "bv_solve_bytes" ∧
    T.FnSpec hh "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (cert.bound "bv_solve_bytes") 0 :=
  cert.fnSpec_noExit_of_legalSigAll hh bitblastLinkedEnv k₀ hc hu
    bitblastLinkedMod_checkAcyclic bitblastLinkedMod_wf hleg
    bitblastLinkedEnv_sound bvSolveBytesFn_mem_linked
    (fun args m Q X X' h => bitblastLinkedEnv_noExit _ _ _ args m Q X X' h)

theorem bitblast_host_bv_solve_bytes_fnSpec_of {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    (cert : LinkedCert T L lt hcl bitblastLinkedMod [] [] 0 2048)
    (hleg : LegalSigAll lt bitblastLinkedMod.fns) :
    T.Defined cert.host "bv_solve_bytes" ∧
    T.FnSpec cert.host "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (cert.bound "bv_solve_bytes") 0 :=
  cert.fnSpec_host_of_legalSigAll bitblastLinkedEnv
    bitblastLinkedMod_checkAcyclic bitblastLinkedMod_wf hleg
    bitblastLinkedEnv_sound bvSolveBytesFn_mem_linked
    (fun args m Q X X' h => bitblastLinkedEnv_noExit _ _ _ args m Q X X' h)

@[expose] def bvSolveUnsatPost (progPtr workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (Rm : Mem 64 → Prop) : Post [i64] :=
  fun (r, ()) m' =>
    (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
    (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
    (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel → r = 20#64)

theorem bitblast_unsat_of_abi (A : ArchKissatAbi) (hh : A.T.mach.Host) {b : Nat}
    (hfnspec : A.T.FnSpec hh "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]) b 0)
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hargs : A.T.ArgsIn (as := [i64, i64, i64, i64, i64])
      (progPtr, progLen, workPtr, workCap, fuel, ()) s)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          (A.retGpr (A.T.mach.data st) = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            A.retGpr (A.T.mach.data st) = 20#64) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "bv_solve_bytes")) := by
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem' :
      (A.T.mach.mem s =⋆ Eq m ⋆ A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra b ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmem
  have hspec : bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (progPtr, progLen, workPtr, workCap, fuel, ()) m
      (bvSolveUnsatPost progPtr workPtr workCap fuel progBytes Rm) (fun _ _ _ _ => False) :=
    bitblastLinked_bvSolveBytesSpec
      ⟨progBytes, Rm, hplen, hm, fun _ _ hm' hunsat htriv => ⟨hm', hunsat, htriv⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (hfnspec (progPtr, progLen, workPtr, workCap, fuel, ()) m _ (fun _ _ _ _ => False)
      hspec s ra R hargs hra hspE hmem')
  rintro st (⟨hpc, ⟨r, ⟨⟩⟩, m', ⟨hm', hunsat, htriv⟩, hrets, hrest, hm''⟩ | ⟨_, _, _, _, hx, _⟩)
  · have hret : A.retGpr (A.T.mach.data st) = r := A.retGpr_eq_of_retsIn hrets
    rw [hret]
    exact ⟨hpc, A.calleeSpOk_of_restored hrest, m', hm', hunsat, htriv,
      sep_mono_mid (fun _ hex => A.exitFrame_of_exit hex) hm''⟩
  · exact hx.elim

theorem bitblast_nv_unsat_run_of {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxStack : Nat}
    (cert : LinkedCert T L lt hcl bitblastLinkedMod [] [] 0 2048)
    (I : TargetInit T maxStack 8192)
    (hf : T.FnSpec cert.host "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (cert.bound "bv_solve_bytes") 0)
    (hargs : (T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true)
    (hbound : 2048 ≤ maxStack) :
    Eventually (T.mach.step cert.host)
      (fun st =>
        T.mach.pc st = I.ra0 ∧
        T.mach.getGpr (T.mach.data st) I.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (T.mach.mkState
        (I.initState (cert.bound "bv_solve_bytes") nvSlabBytes nvUnsatArgs)
        (T.mach.labelAddr cert.host "bv_solve_bytes")) := by
  let Q : Post [i64] := fun (r, ()) _ =>
    r = 20#64 ∧ ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat
  have hspec := bitblastLinked_bvSolveBytesSpec
    (nvSlab_bvSolveBytesSpec Q (fun _ _ _ _ => False) (fun _ _ hu => ⟨rfl, hu⟩))
  refine cert.run_fnSpec I hf nvSlabBytes nvUnsatArgs nvSlabBytes_le_8192 hargs hspec
    (fun st h => ?_) hbound
  rcases h with ⟨hpc, ⟨⟨r, _⟩, _, ⟨hr20, hu⟩, hrets, _⟩⟩ | ⟨_, _, _, _, hf', _⟩
  · subst hr20; exact ⟨hpc, I.retsIn_singleton 20#64 (T.mach.data st) hrets, hu⟩
  · exact False.elim hf'

@[expose] def checkBitblastLinkedInvariants : Bool :=
  (bitblastLinkedMod.fns.length == 65) && bitblastLinkedMod.externs.isEmpty &&
  bitblastLinkedMod.exits.isEmpty && (bitblastLinkedMod.checkAcyclic == true) &&
  (nvSlabBytes.length == 4148) && (BVProg.parse nvProgBytes).isSome

@[expose] def checkBitblastEmitAsm (isa : Isa) (lt : LegalTarget)
    (printCode : List isa.Directive → String) : Bool :=
  match Driver.compileFns isa lt bitblastModule.fns with
  | .ok ds =>
    let s := Driver.emitAsm printCode bitblastModule.fns ds
    s.contains "bv_solve_bytes:" && s.contains "kissat_solve_bytes"
  | .error _ => false

#guard checkBitblastLinkedInvariants
#assert_std3 bitblastLinkedMod_fns_eq
#assert_std3 bitblastLinkedMod_checkAcyclic
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``bitblastLinkedMod_wf, ``ofTable_mem_of_nodup,
  ``kissatSolveBytesUnsatSpec_refines_solveBytesSpec, ``bitblastLinkedMod_fns_flat_eq,
  ``bitblastLinkedEnv_noExit, ``bitblastLinkedEnv_sound, ``bitblastLinkedEnv_moduleOk,
  ``bitblastLinked_bvSolveBytesSpec, ``nvSlabBytes_length, ``nvSlabBytes_le_8192,
  ``nvSlab_trivialUnsat, ``nvSlab_sep, ``nvSlab_bvSolveBytesSpec, ``bvSolveBytesFn_mem_linked,
  ``bitblast_bv_solve_bytes_fnSpec_of, ``bitblast_host_bv_solve_bytes_fnSpec_of,
  ``bitblast_unsat_of_abi, ``bitblast_nv_unsat_run_of]

end LeanQbeTest.T.BitblastCertCommon
