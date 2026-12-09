/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.CheckCert
public import LeanQbe.T.Examples.Sundance.Ref.Corpus
public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Examples.NvBridgeKit
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Dual-Arch `Realization` Bundle & Concrete NV Witnesses (`Sundance.Proofs.DualArchCert`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`, `0`
`sorry`, `0` `unsafe`):
1. Minimal concrete accept (`1#64`) & reject (`0#64`) wire fixtures (`nvAcceptProbBytes`,
   `nvAcceptCertBytes`, `nvRejectProbBytes`, `nvRejectCertBytes`) and `SlabMem` slabs (`depth = 9`,
   `256` B scratch).
2. Kernel-verified `NvKit.InterpPin.runCall` reductions (`t_kernel_rfl`) and arch-agnostic
   `BenchAbi` arbitrary-host `Eventually` witnesses (`sundance_check_bytes_nv_accept_of_host`,
   `sundance_check_bytes_nv_reject_of_host`) ready for both x86-64 and AArch64 `byteSem` lifts.
3. Parametric `Realization sem sundanceUnit` soundness lifts (`CodeImage.Spec`, `Returns ->
   SundanceUnsat`, self-certifying solver gate soundness, consistency, totality) and the paired
   `DualArchRealization x64Sem arm64Sem` certificate bundle.
4. `#assert_std3` kernel axiom audits on all exported definitions and theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.DualArchCert

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit LeanQbe.T.NvKit
open LeanQbe.T.Examples.NvBridgeKit
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Ref.Corpus
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Proofs
open LeanQbe.T.Examples.Sundance.Proofs.Lib

/-! ## 1. Minimal Concrete Accept (`1#64`) & Reject (`0#64`) Fixtures (`NV-0`) -/

@[expose] public section

/-- Scratch workspace size (`256` B ≥ `SC_STATE_BYTES = 128` B) for concrete `ByteSteps`
witnesses. -/
def nvWorkLen : Nat := 256

/-- Base data-memory address for the concrete `NV` slabs (`0x1000`). -/
def nvWorkPtr : BitVec 64 := 0x1000#64

/-- Scratch capacity register value (`256`). -/
def nvWorkCap : BitVec 64 := 256#64

/-- Minimal UNSAT `SundanceProb`: `(assert false)` with `1` sort (`Bool`) and `1` node
(`0: false`). -/
def nvAcceptProb : SundanceProb :=
  mkSundanceProb #[mkSort 0 .bool] #[] #[mkNode .boolFalse .inline0 0 0 0] #[] #[] #[0] #[]

/-- Minimal 1-step accepting `SundanceCert`: `StepOp.assume` deriving node `0` (`false`) from
assertion `0`. -/
def nvAcceptCert : SundanceCert :=
  mkSundanceCert #[] #[] #[] #[] #[] #[mkStep .assume 0 #[] #[0]] [] 0 256

/-- Encoded `CPC1` `PROB` bytes for `nvAcceptProb` (`104` bytes). -/
def nvAcceptProbBytes : List UInt8 := encodeProbBytes nvAcceptProb

/-- Encoded `CPCP` `CERT` bytes for `nvAcceptCert` (`88` bytes). -/
def nvAcceptCertBytes : List UInt8 := encodeCertBytes nvAcceptCert

/-- Malformed 4-byte `PROB` payload (`[0, 0, 0, 0]`, invalid magic) rejected with `rc = 0#64`. -/
def nvRejectProbBytes : List UInt8 := [0, 0, 0, 0]

/-- Empty `CERT` payload for the concrete rejection witness. -/
def nvRejectCertBytes : List UInt8 := []

/-- Zero-filled `256`-byte scratch buffer for concrete `NV` witnesses. -/
def nvWorkBs : List UInt8 := List.replicate nvWorkLen (0 : UInt8)

/-- Address of `prob` inside the concrete slabs (`0x1000 + 256 = 0x1100`). -/
def nvProbPtr : BitVec 64 := 0x1100#64

/-- Address of `cert` inside the accept slab (`0x1100 + 104 = 0x1168`). -/
def nvAcceptCertPtr : BitVec 64 := 0x1168#64

/-- Address of `cert` inside the reject slab (`0x1100 + 4 = 0x1104`). -/
def nvRejectCertPtr : BitVec 64 := 0x1104#64

/-- Contiguous `448`-byte accept slab (`work ++ prob ++ cert`). -/
def nvAcceptSlabBytes : List UInt8 := (nvWorkBs ++ nvAcceptProbBytes) ++ nvAcceptCertBytes

/-- Contiguous `260`-byte reject slab (`work ++ bad_prob`). -/
def nvRejectSlabBytes : List UInt8 := nvWorkBs ++ nvRejectProbBytes

/-- Concrete `Mem 64` image for the accept witness (`448` bytes at `0x1000`). -/
def nvAcceptMem : Mem 64 := nvAcceptSlabBytes.At nvWorkPtr

/-- Concrete `Mem 64` image for the reject witness (`260` bytes at `0x1000`). -/
def nvRejectMem : Mem 64 := nvRejectSlabBytes.At nvWorkPtr

end -- @[expose] public section

public theorem nvAcceptProbBytes_length : nvAcceptProbBytes.length = 104 := rfl

public theorem nvAcceptCertBytes_length : nvAcceptCertBytes.length = 88 := by
  decide +kernel

public theorem nvRejectProbBytes_length : nvRejectProbBytes.length = 4 := rfl

public theorem nvWorkBs_length : nvWorkBs.length = 256 := List.length_replicate

public theorem nvAcceptProbBytes_decode :
    decodeProbBytes? nvAcceptProbBytes = some nvAcceptProb := by
  t_kernel_rfl

public theorem nvAcceptDom :
    sundanceDom nvWorkLen #[nvAcceptProbBytes, nvAcceptCertBytes] = true :=
  sundanceDom_of_len_le (by
    rw [nvAcceptProbBytes_length, nvAcceptCertBytes_length]
    unfold nvWorkLen maxNativeArenaBytes
    decide)

public theorem nvRejectDom :
    sundanceDom nvWorkLen #[nvRejectProbBytes, nvRejectCertBytes] = true :=
  sundanceDom_of_len_le (by
    rw [nvRejectProbBytes_length]
    unfold nvWorkLen nvRejectCertBytes maxNativeArenaBytes
    decide)

/-! ## 2. Kernel-Verified `NV-1` Execution & `BenchAbi` Arbitrary-Host Machine Lifts -/

private def sundanceNvTbl : List TFlatFn :=
  reifyFns (Validate.fns ++ driver_fns)

private def nvAcceptSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 9
  , len := 448
  , tree := BTree.setBytesAux 9
      (BTree.setBytesAux 9 (BTree.zero 9) 256 nvAcceptProbBytes) 360 nvAcceptCertBytes }

private def nvRejectSlab : SlabMem :=
  { base := nvWorkPtr
  , depth := 9
  , len := 260
  , tree := BTree.setBytesAux 9 (BTree.zero 9) 256 nvRejectProbBytes }

private theorem nvAcceptSlab_rel : nvAcceptSlab.Rel nvAcceptMem := by
  refine ⟨by decide, by decide, ?_, fun p => ?_⟩
  · dsimp only [nvAcceptSlab]
    exact BTree.setBytesAux_wf
      (BTree.setBytesAux_wf (BTree.zero_wf 9) 256 nvAcceptProbBytes)
      360 nvAcceptCertBytes
  have hl_w : nvWorkBs.length = 256 := nvWorkBs_length
  have hl_p : nvAcceptProbBytes.length = 104 := nvAcceptProbBytes_length
  have hl_c : nvAcceptCertBytes.length = 88 := nvAcceptCertBytes_length
  have hl_wp : (nvWorkBs ++ nvAcceptProbBytes).length = 360 := by
    rw [List.length_append, hl_w, hl_p]
  have hlen : nvAcceptSlabBytes.length = 448 := by
    rw [nvAcceptSlabBytes, List.length_append, hl_wp, hl_c]
  dsimp only [nvAcceptMem]
  rw [get?_At nvAcceptSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvAcceptSlab]
  suffices h : ∀ idx : Nat,
      nvAcceptSlabBytes[idx]? =
        if idx < 448 then
          some (BTree.get 9
            (BTree.setBytesAux 9
              (BTree.setBytesAux 9 (BTree.zero 9) 256 nvAcceptProbBytes)
              360 nvAcceptCertBytes) idx)
        else none from h _
  intro idx
  have hwf1 := BTree.setBytesAux_wf (BTree.zero_wf 9) 256 nvAcceptProbBytes
  by_cases hlt : idx < 448
  · simp only [hlt, ↓reduceIte]
    rw [nvAcceptSlabBytes]
    by_cases hwp : idx < 360
    · rw [List.getElem?_append_left (by omega)]
      rw [BTree.get_setBytesAux_out hwf1 (by rw [hl_c]; decide) (by omega) (Or.inl hwp)]
      by_cases hw : idx < 256
      · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
        simp only [nvWorkLen, hw, ↓reduceIte]
        rw [BTree.get_setBytesAux_out (BTree.zero_wf 9) (by rw [hl_p]; decide) (by omega)
          (Or.inl hw), BTree.get_zero]
      · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
        have hB := BTree.get_setBytesAux_in (BTree.zero_wf 9) (off := 256) (k := idx - 256)
          (bs := nvAcceptProbBytes) (by rw [hl_p]; decide) (by omega)
        rw [show 256 + (idx - 256) = idx by omega] at hB
        rw [hB]
    · rw [List.getElem?_append_right (by omega), hl_wp, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in hwf1 (off := 360) (k := idx - 360)
        (bs := nvAcceptCertBytes) (by rw [hl_c]; decide) (by omega)
      rw [show 360 + (idx - 360) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem nvRejectSlab_rel : nvRejectSlab.Rel nvRejectMem := by
  refine ⟨by decide, by decide,
    BTree.setBytesAux_wf (BTree.zero_wf 9) 256 nvRejectProbBytes, fun p => ?_⟩
  have hl_w : nvWorkBs.length = 256 := nvWorkBs_length
  have hl_p : nvRejectProbBytes.length = 4 := nvRejectProbBytes_length
  have hlen : nvRejectSlabBytes.length = 260 := by
    rw [nvRejectSlabBytes, List.length_append, hl_w, hl_p]
  dsimp only [nvRejectMem]
  rw [get?_At nvRejectSlabBytes nvWorkPtr p (by rw [hlen]; decide)]
  dsimp only [nvRejectSlab]
  suffices h : ∀ idx : Nat,
      nvRejectSlabBytes[idx]? =
        if idx < 260 then
          some (BTree.get 9 (BTree.setBytesAux 9 (BTree.zero 9) 256 nvRejectProbBytes) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 260
  · simp only [hlt, ↓reduceIte]
    rw [nvRejectSlabBytes]
    by_cases hw : idx < 256
    · rw [List.getElem?_append_left (by omega), nvWorkBs, List.getElem?_replicate]
      simp only [nvWorkLen, hw, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 9) (by rw [hl_p]; decide) (by omega)
        (Or.inl hw), BTree.get_zero]
    · rw [List.getElem?_append_right (by omega), hl_w, List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 9) (off := 256) (k := idx - 256)
        (bs := nvRejectProbBytes) (by rw [hl_p]; decide) (by omega)
      rw [show 256 + (idx - 256) = idx by omega] at hB
      rw [hB]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private def runSlabAccept : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, 104#64, nvAcceptCertPtr, 88#64, nvWorkPtr, nvWorkCap, ())
  (runCall (bs := [i64]) sundanceNvTbl 500 "sundance_check_bytes" args nvAcceptSlab).map (·.1.1)

private def runSlabReject : Option (BitVec 64) :=
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (nvProbPtr, 4#64, nvRejectCertPtr, 0#64, nvWorkPtr, nvWorkCap, ())
  (runCall (bs := [i64]) sundanceNvTbl 500 "sundance_check_bytes" args nvRejectSlab).map (·.1.1)

private theorem runSlabAccept_eq : runSlabAccept = some 1#64 := by
  t_kernel_rfl

private theorem runSlabReject_eq : runSlabReject = some 0#64 := by
  t_kernel_rfl

private theorem runCall_accept_exists :
    ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        sundanceNvTbl 500 "sundance_check_bytes"
        (nvProbPtr, 104#64, nvAcceptCertPtr, 88#64, nvWorkPtr, nvWorkCap, ()) nvAcceptSlab =
      some ((1#64, ()), s') := by
  have h := runSlabAccept_eq
  dsimp only [runSlabAccept] at h
  cases hr : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      sundanceNvTbl 500 "sundance_check_bytes"
      (nvProbPtr, 104#64, nvAcceptCertPtr, 88#64, nvWorkPtr, nvWorkCap, ()) nvAcceptSlab with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨s', rfl⟩

private theorem runCall_reject_exists :
    ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        sundanceNvTbl 500 "sundance_check_bytes"
        (nvProbPtr, 4#64, nvRejectCertPtr, 0#64, nvWorkPtr, nvWorkCap, ()) nvRejectSlab =
      some ((0#64, ()), s') := by
  have h := runSlabReject_eq
  dsimp only [runSlabReject] at h
  cases hr : runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      sundanceNvTbl 500 "sundance_check_bytes"
      (nvProbPtr, 4#64, nvRejectCertPtr, 0#64, nvWorkPtr, nvWorkCap, ()) nvRejectSlab with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨s', rfl⟩

private theorem sundanceNvTbl_in_mod :
    ∀ e ∈ sundanceNvTbl, e.toFn ∈ sundanceCheckModule.fns :=
  reifyFns_in sundanceCheckModule_ok (fun f hf => by
    simp only [sundanceCheckModule, sundanceCheckFns, sundanceCheckNewFns]
    rcases List.mem_append.mp hf with hv | hd
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hv))))
    · exact List.mem_append_right _ (List.mem_append_right _ hd))

private theorem sundanceCheckEnv_noExit_entry :
    ∀ xs m Q X X',
      sundanceCheckEnv "sundance_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X →
      sundanceCheckEnv "sundance_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X' := by
  intro xs m Q X X' h
  have hmem : "sundance_check_bytes" ∈ sundanceCheckNewFns.map Fn.name := by
    simp [sundanceCheckNewFns, driver_fns, sundance_check_bytes]
  have htab := (Env.override_pos hmem).mp h
  refine (Env.override_pos hmem).mpr ?_
  have hno := Env.ofTable_noExit (List.all_eq_true.mp sundanceCheckNewSpecs_noExit)
    "sundance_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X X' htab
  exact hno

private noncomputable def sundanceNvEnv : Env :=
  fun f as bs xs m Q X =>
    sundanceCheckEnv f as bs xs m Q X ∨ slabEnv sundanceNvTbl f as bs xs m Q X

private theorem sundanceNvEnv_wp :
    ∀ f ∈ sundanceCheckModule.fns, ∀ xs m Q X,
      sundanceNvEnv f.name f.as f.rs xs m Q X → Func.wp sundanceNvEnv f.body xs m Q X := by
  have hwp := moduleOk_wp sundanceCheckModule_ok
  have hnd := (List.nodup_append.mp sundanceCheckModule_ok.nodup).1
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp f hf xs m Q X hOrig)
  · exact slabEnv_wp_of_mem hnd sundanceNvTbl_in_mod
      (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

private theorem sundanceNvEnv_noExit_entry :
    ∀ xs m Q X X',
      sundanceNvEnv "sundance_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X →
      sundanceNvEnv "sundance_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X' := by
  intro xs m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (sundanceCheckEnv_noExit_entry xs m Q X X' h1)
  · exact Or.inr h2

private theorem sundance_nv_of_host_core (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl sundanceCheckModule [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (a0 a1 a2 a3 a4 a5 retVal : BitVec 64)
    (m0 : Mem 64) (slab0 : SlabMem) (hrel : slab0.Rel m0)
    (hrun : ∃ s', runCall (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        sundanceNvTbl 500 "sundance_check_bytes" (a0, a1, a2, a3, a4, a5, ()) slab0 =
      some ((retVal, ()), s'))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = a0) (h1 : A.argAt 1 s = a1)
    (h2 : A.argAt 2 s = a2) (h3 : A.argAt 3 s = a3)
    (h4 : A.argAt 4 s = a4) (h5 : A.argAt 5 s = a5)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m0 ⋆ A.entryFrame s ra (cert.bound "sundance_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st => A.T.mach.pc st = ra ∧ A.retGpr (A.T.mach.data st) = retVal)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "sundance_check_bytes")) := by
  have hlegAs : A.lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
    legalSig_six_i64 A.legalSig_i64
  have hfn :=
    (cert.fnSpec_noExit_id hh sundanceNvEnv k₀ hc hu
      (moduleOk_checkAcyclic sundanceCheckModule_ok)
      (moduleOk_wf sundanceCheckModule_ok)
      sundanceNvEnv_wp
      sundance_check_bytes_mem hlegAs A.legalSig_i64
      sundanceNvEnv_noExit_entry).2
  obtain ⟨_, hrc⟩ := hrun
  have hwit : sundanceNvEnv
      "sundance_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (a0, a1, a2, a3, a4, a5, ()) m0
      (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) :=
    Or.inr (slabEnv_of_runCall hrel hrc _)
  have hargs : A.T.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (a0, a1, a2, a3, a4, a5, ()) s :=
    A.argsIn_6 h0 h1 h2 h3 h4 h5
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem' : (A.T.mach.mem s =⋆ Eq m0 ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra (cert.bound "sundance_check_bytes") ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn (a0, a1, a2, a3, a4, a5, ()) m0 (fun rets _ => rets = (retVal, ()))
      (fun _ _ _ _ => False) hwit s ra R hargs hra hspE hmem')
  rintro st (⟨hpc, _, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩
  · exact hx.elim

/-- Arch-agnostic arbitrary-host accepting (`1#64`) `Eventually` witness for
`sundance_check_bytes` on `nvAcceptMem` (`nvAcceptProbBytes`, `nvAcceptCertBytes`). -/
public theorem sundance_check_bytes_nv_accept_of_host (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl sundanceCheckModule [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = nvProbPtr) (h1 : A.argAt 1 s = 104#64)
    (h2 : A.argAt 2 s = nvAcceptCertPtr) (h3 : A.argAt 3 s = 88#64)
    (h4 : A.argAt 4 s = nvWorkPtr) (h5 : A.argAt 5 s = nvWorkCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆
      Eq nvAcceptMem ⋆ A.entryFrame s ra (cert.bound "sundance_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st => A.T.mach.pc st = ra ∧ A.retGpr (A.T.mach.data st) = 1#64)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "sundance_check_bytes")) :=
  sundance_nv_of_host_core A cert hh k₀ hc hu
    nvProbPtr 104#64 nvAcceptCertPtr 88#64 nvWorkPtr nvWorkCap 1#64
    nvAcceptMem nvAcceptSlab nvAcceptSlab_rel runCall_accept_exists
    s ra R h0 h1 h2 h3 h4 h5 hsp hmem

/-- Arch-agnostic arbitrary-host rejecting (`0#64`) `Eventually` witness for
`sundance_check_bytes` on `nvRejectMem` (`nvRejectProbBytes`, `nvRejectCertBytes`). -/
public theorem sundance_check_bytes_nv_reject_of_host (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl sundanceCheckModule [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = nvProbPtr) (h1 : A.argAt 1 s = 4#64)
    (h2 : A.argAt 2 s = nvRejectCertPtr) (h3 : A.argAt 3 s = 0#64)
    (h4 : A.argAt 4 s = nvWorkPtr) (h5 : A.argAt 5 s = nvWorkCap)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆
      Eq nvRejectMem ⋆ A.entryFrame s ra (cert.bound "sundance_check_bytes") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st => A.T.mach.pc st = ra ∧ A.retGpr (A.T.mach.data st) = 0#64)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "sundance_check_bytes")) :=
  sundance_nv_of_host_core A cert hh k₀ hc hu
    nvProbPtr 4#64 nvRejectCertPtr 0#64 nvWorkPtr nvWorkCap 0#64
    nvRejectMem nvRejectSlab nvRejectSlab_rel runCall_reject_exists
    s ra R h0 h1 h2 h3 h4 h5 hsp hmem

/-! ## 3. Parametric `Realization sem sundanceUnit` & `DualArchRealization` Bundle -/

/-- Lift any `Realization sem sundanceUnit` exporting `"sundance_check_bytes"` to a host-free
`CodeImage.Spec`. -/
public theorem realization_spec {sem : NativeSem} (R : Realization sem sundanceUnit)
    (hfn : "sundance_check_bytes" ∈ R.exports) (workLen : Nat := 65536) :
    R.image.Spec sem (sundanceDom workLen) "sundance_check_bytes"
      (sundanceAbi workLen) sundancePost :=
  R.lift hfn (sundance_callSpec workLen)

/-- Lift any `Realization sem sundanceUnit` directly to end-to-end `SundanceUnsat` soundness:
whenever the machine-code image returns `obs.rc = 1#64` on a decoded `PROB` buffer `probBytes`,
`SundanceUnsat prob` holds (`<= std3`). -/
public theorem realization_unsat_sound {sem : NativeSem} (R : Realization sem sundanceUnit)
    (hfn : "sundance_check_bytes" ∈ R.exports) {workLen : Nat}
    {probBytes certBytes : List UInt8} {prob : SundanceProb} {obs : NativeObs}
    (hdom : sundanceDom workLen #[probBytes, certBytes] = true)
    (hret : R.image.Returns sem "sundance_check_bytes" (sundanceAbi workLen)
      #[probBytes, certBytes] obs)
    (hrc : obs.rc = 1#64)
    (hdec : decodeProbBytes? probBytes = some prob) :
    SundanceUnsat prob :=
  sundance_check_bytes_unsat_sound
    (R.returns (P := sundanceProc workLen) (ins := #[probBytes, certBytes]) hfn hdom hret)
    hrc (by simp) hdec

/-- Consistency of any `Realization sem sundanceUnit` on every admitted input. -/
public theorem realization_consistent {sem : NativeSem} (R : Realization sem sundanceUnit)
    (hfn : "sundance_check_bytes" ∈ R.exports) (workLen : Nat := 65536)
    {ins : NativeInputs} (hdom : sundanceDom workLen ins = true) :
    ¬ QbeCallSpec sundanceUnit "sundance_check_bytes" (sundanceAbi workLen)
        (sundanceDom workLen) (fun _ _ => False) :=
  R.consistent (P := sundanceProc workLen) hfn hdom

/-- Totality of any `Realization sem sundanceUnit` on every admitted input. -/
public theorem realization_exists_returns {sem : NativeSem} (R : Realization sem sundanceUnit)
    (hfn : "sundance_check_bytes" ∈ R.exports) (workLen : Nat := 65536)
    {ins : NativeInputs} (hdom : sundanceDom workLen ins = true) :
    ∃ obs, R.image.Returns sem "sundance_check_bytes" (sundanceAbi workLen) ins obs ∧
      (sundanceProc workLen).Returns ins obs ∧ sundancePost ins obs :=
  R.exists_returns (P := sundanceProc workLen) hfn hdom

/-- **Self-certifying solver gate soundness theorem**: any untrusted solver producing a candidate
certificate `certBytes` and gating certified `UNSAT` (`20#64`) on an accepting native `byteSem`
execution (`rc = 1#64`) of `sundance_check_bytes` can only certify genuinely `SundanceUnsat`
problems (`<= std3`, zero search-engine verification required!). -/
public theorem certified_gate_unsat_sound {sem : NativeSem} (R : Realization sem sundanceUnit)
    (hfn : "sundance_check_bytes" ∈ R.exports) {workLen : Nat}
    (emitCert : List UInt8 → List UInt8)
    {probBytes : List UInt8} {prob : SundanceProb}
    (hdom : sundanceDom workLen #[probBytes, emitCert probBytes] = true)
    (hgate : R.image.Returns sem "sundance_check_bytes" (sundanceAbi workLen)
      #[probBytes, emitCert probBytes] { rc := 1#64 })
    (hdec : decodeProbBytes? probBytes = some prob) :
    SundanceUnsat prob :=
  realization_unsat_sound R hfn hdom hgate rfl hdec

/-- Dual-architecture host-free `byteSem` certificate bundle pairing an `x86-64` realization
(`x64Sem.arch = .x86_64`) and an `AArch64` realization (`arm64Sem.arch = .aarch64`) of
`sundanceUnit` (`sundance_check_bytes`). -/
public structure DualArchRealization (x64Sem arm64Sem : NativeSem) where
  hx64Arch   : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real    : Realization x64Sem sundanceUnit
  arm64Real  : Realization arm64Sem sundanceUnit
  hx64Entry  : "sundance_check_bytes" ∈ x64Real.exports
  harmEntry  : "sundance_check_bytes" ∈ arm64Real.exports

namespace DualArchRealization

/-- Dual-arch `CodeImage.Spec` for `sundance_check_bytes` on both x86-64 and AArch64. -/
public theorem dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchRealization x64Sem arm64Sem) (workLen : Nat := 65536) :
    C.x64Real.image.Spec x64Sem (sundanceDom workLen) "sundance_check_bytes"
      (sundanceAbi workLen) sundancePost ∧
    C.arm64Real.image.Spec arm64Sem (sundanceDom workLen) "sundance_check_bytes"
      (sundanceAbi workLen) sundancePost :=
  ⟨realization_spec C.x64Real C.hx64Entry workLen,
   realization_spec C.arm64Real C.harmEntry workLen⟩

/-- Dual-arch end-to-end `SundanceUnsat` soundness: an accepting (`1#64`) return on EITHER
architecture certifies `SundanceUnsat prob`, and both architectures stay in `{0#64, 1#64}`. -/
public theorem dual_unsat_sound {x64Sem arm64Sem : NativeSem}
    (C : DualArchRealization x64Sem arm64Sem) {workLen : Nat}
    {probBytes certBytes : List UInt8} {prob : SundanceProb}
    {obsX obsA : NativeObs}
    (hdom : sundanceDom workLen #[probBytes, certBytes] = true)
    (hrX : C.x64Real.image.Returns x64Sem "sundance_check_bytes" (sundanceAbi workLen)
      #[probBytes, certBytes] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "sundance_check_bytes" (sundanceAbi workLen)
      #[probBytes, certBytes] obsA)
    (hdec : decodeProbBytes? probBytes = some prob) :
    (obsX.rc = 0#64 ∨ obsX.rc = 1#64) ∧
    (obsA.rc = 0#64 ∨ obsA.rc = 1#64) ∧
    ((obsX.rc = 1#64 ∨ obsA.rc = 1#64) → SundanceUnsat prob) := by
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := sundanceProc workLen) (ins := #[probBytes, certBytes])
      C.hx64Entry hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := sundanceProc workLen) (ins := #[probBytes, certBytes])
      C.harmEntry hdom hrA)
  refine ⟨hpX.1, hpA.1, fun h1 => ?_⟩
  rcases h1 with hX | hA
  · exact realization_unsat_sound C.x64Real C.hx64Entry hdom hrX hX hdec
  · exact realization_unsat_sound C.arm64Real C.harmEntry hdom hrA hA hdec

/-- Dual-arch totality: every admitted input has both an x86-64 and an AArch64 `byteSem` run
satisfying `sundancePost`. -/
public theorem dual_exists_returns {x64Sem arm64Sem : NativeSem}
    (C : DualArchRealization x64Sem arm64Sem) (workLen : Nat := 65536)
    {ins : NativeInputs} (hdom : sundanceDom workLen ins = true) :
    (∃ obs, C.x64Real.image.Returns x64Sem "sundance_check_bytes" (sundanceAbi workLen) ins obs ∧
      (sundanceProc workLen).Returns ins obs ∧ sundancePost ins obs) ∧
    (∃ obs,
      C.arm64Real.image.Returns arm64Sem "sundance_check_bytes" (sundanceAbi workLen) ins obs ∧
      (sundanceProc workLen).Returns ins obs ∧ sundancePost ins obs) :=
  ⟨realization_exists_returns C.x64Real C.hx64Entry workLen hdom,
   realization_exists_returns C.arm64Real C.harmEntry workLen hdom⟩

/-- Dual-arch self-certifying solver gate soundness on both x86-64 and AArch64. -/
public theorem certified_gate_dual_sound {x64Sem arm64Sem : NativeSem}
    (C : DualArchRealization x64Sem arm64Sem) {workLen : Nat}
    (emitCert : List UInt8 → List UInt8)
    {probBytes : List UInt8} {prob : SundanceProb}
    (hdom : sundanceDom workLen #[probBytes, emitCert probBytes] = true)
    (hgate :
      C.x64Real.image.Returns x64Sem "sundance_check_bytes" (sundanceAbi workLen)
        #[probBytes, emitCert probBytes] { rc := 1#64 } ∨
      C.arm64Real.image.Returns arm64Sem "sundance_check_bytes" (sundanceAbi workLen)
        #[probBytes, emitCert probBytes] { rc := 1#64 })
    (hdec : decodeProbBytes? probBytes = some prob) :
    SundanceUnsat prob :=
  hgate.elim
    (fun hX => certified_gate_unsat_sound C.x64Real C.hx64Entry emitCert hdom hX hdec)
    (fun hA => certified_gate_unsat_sound C.arm64Real C.harmEntry emitCert hdom hA hdec)

end DualArchRealization

/-! ## 4. Strict `<= std3` Kernel Axiom Audits -/

#assert_std3 nvAcceptProbBytes_decode
#assert_std3 nvAcceptDom
#assert_std3 nvRejectDom
#assert_std3 sundance_check_bytes_nv_accept_of_host
#assert_std3 sundance_check_bytes_nv_reject_of_host
#assert_std3 realization_spec
#assert_std3 realization_unsat_sound
#assert_std3 realization_consistent
#assert_std3 realization_exists_returns
#assert_std3 certified_gate_unsat_sound
#assert_std3 DualArchRealization.dual_spec
#assert_std3 DualArchRealization.dual_unsat_sound
#assert_std3 DualArchRealization.dual_exists_returns
#assert_std3 DualArchRealization.certified_gate_dual_sound

end LeanQbe.T.Examples.Sundance.Proofs.DualArchCert
