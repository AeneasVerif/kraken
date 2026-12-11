/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AriscaCertWasmFull
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Arisca.Build.GuestFlat
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG0
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG1
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG2
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG3
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG4
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG5
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG6
public import LeanQbe.T.Arm64.AriscaCertWasmGuestG7
import LeanQbe.T.FlatLemmas

/-! # Assembled Arm64 `LinkedCertScc` for `arisca_certgen_cpp.wasm` (`310` Fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuest

open Std Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def guestArm64Groups :
    List (GuestGroup armTarget armLegalTarget 30720 armDirSize) :=
  [AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]

@[expose] noncomputable def guestArm64Segs :
    List (SegChunks armTarget armLegalTarget [] 0 30720) :=
  guestArm64Groups.map (·.seg)

theorem guestArm64_fns_eq :
    guestTopoFlatMod.fns = SegChunks.allFns guestArm64Segs := by
  dsimp only [guestTopoFlatMod, guestTopoFns, guestArm64Segs, guestArm64Groups,
    List.map, GuestGroup.seg, SegChunks.allFns,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  rw [List.append_nil,
    ← AriscaCertWasmGuestG0.fns_eq,
    ← AriscaCertWasmGuestG1.fns_eq,
    ← AriscaCertWasmGuestG2.fns_eq,
    ← AriscaCertWasmGuestG3.fns_eq,
    ← AriscaCertWasmGuestG4.fns_eq,
    ← AriscaCertWasmGuestG5.fns_eq,
    ← AriscaCertWasmGuestG6.fns_eq,
    ← AriscaCertWasmGuestG7.fns_eq]
  simp only [List.append_assoc]

private theorem guestArm64_chainExt : chainedExtFrom [] guestArm64Groups := by
  dsimp only [guestArm64Groups, chainedExtFrom, GuestGroup.extIn, GuestGroup.seg,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  have h0 : chunksNextExt [] AriscaCertWasmGuestG0.seg.chunks = AriscaCertWasmGuestAcc.ext1 :=
      AriscaCertWasmGuestG0.nextExt_eq
  have h1 : chunksNextExt (chunksNextExt [] AriscaCertWasmGuestG0.seg.chunks)
      AriscaCertWasmGuestG1.seg.chunks = AriscaCertWasmGuestAcc.ext2 := by
    rw [h0]; exact AriscaCertWasmGuestG1.nextExt_eq
  have h2 : chunksNextExt (chunksNextExt (chunksNextExt [] AriscaCertWasmGuestG0.seg.chunks)
      AriscaCertWasmGuestG1.seg.chunks) AriscaCertWasmGuestG2.seg.chunks =
      AriscaCertWasmGuestAcc.ext3 := by
    rw [h1]; exact AriscaCertWasmGuestG2.nextExt_eq
  have h3 : chunksNextExt (chunksNextExt (chunksNextExt (chunksNextExt []
      AriscaCertWasmGuestG0.seg.chunks) AriscaCertWasmGuestG1.seg.chunks)
      AriscaCertWasmGuestG2.seg.chunks) AriscaCertWasmGuestG3.seg.chunks =
      AriscaCertWasmGuestAcc.ext4 := by
    rw [h2]; exact AriscaCertWasmGuestG3.nextExt_eq
  have h4 : chunksNextExt (chunksNextExt (chunksNextExt (chunksNextExt (chunksNextExt []
      AriscaCertWasmGuestG0.seg.chunks) AriscaCertWasmGuestG1.seg.chunks)
      AriscaCertWasmGuestG2.seg.chunks) AriscaCertWasmGuestG3.seg.chunks)
      AriscaCertWasmGuestG4.seg.chunks = AriscaCertWasmGuestAcc.ext5 := by
    rw [h3]; exact AriscaCertWasmGuestG4.nextExt_eq
  have h5 : chunksNextExt (chunksNextExt (chunksNextExt (chunksNextExt (chunksNextExt
      (chunksNextExt [] AriscaCertWasmGuestG0.seg.chunks) AriscaCertWasmGuestG1.seg.chunks)
      AriscaCertWasmGuestG2.seg.chunks) AriscaCertWasmGuestG3.seg.chunks)
      AriscaCertWasmGuestG4.seg.chunks) AriscaCertWasmGuestG5.seg.chunks =
      AriscaCertWasmGuestAcc.ext6 := by
    rw [h4]; exact AriscaCertWasmGuestG5.nextExt_eq
  have h6 : chunksNextExt (chunksNextExt (chunksNextExt (chunksNextExt (chunksNextExt
      (chunksNextExt (chunksNextExt [] AriscaCertWasmGuestG0.seg.chunks)
      AriscaCertWasmGuestG1.seg.chunks) AriscaCertWasmGuestG2.seg.chunks)
      AriscaCertWasmGuestG3.seg.chunks) AriscaCertWasmGuestG4.seg.chunks)
      AriscaCertWasmGuestG5.seg.chunks) AriscaCertWasmGuestG6.seg.chunks =
      AriscaCertWasmGuestAcc.ext7 := by
    rw [h5]; exact AriscaCertWasmGuestG6.nextExt_eq
  exact ⟨rfl, h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, trivial⟩

private theorem guestArm64_chainSigs : chainedSigsFrom [] guestArm64Groups := by
  dsimp only [guestArm64Groups, chainedSigsFrom, GuestGroup.sigsIn, GuestGroup.seg,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  have h0 : chunksNextSigs [] (AriscaCertWasmGuestG0.seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs1 := AriscaCertWasmGuestG0.nextSigs_eq
  have h1 : chunksNextSigs (chunksNextSigs [] (AriscaCertWasmGuestG0.seg.chunks.map Chunk.acyc))
      (AriscaCertWasmGuestG1.seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs2 := by
    rw [h0]; exact AriscaCertWasmGuestG1.nextSigs_eq
  have h2 : chunksNextSigs (chunksNextSigs (chunksNextSigs []
      (AriscaCertWasmGuestG0.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG1.seg.chunks.map
      Chunk.acyc)) (AriscaCertWasmGuestG2.seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs3 := by
    rw [h1]; exact AriscaCertWasmGuestG2.nextSigs_eq
  have h3 : chunksNextSigs (chunksNextSigs (chunksNextSigs (chunksNextSigs []
      (AriscaCertWasmGuestG0.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG1.seg.chunks.map
      Chunk.acyc)) (AriscaCertWasmGuestG2.seg.chunks.map Chunk.acyc))
      (AriscaCertWasmGuestG3.seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs4 := by
    rw [h2]; exact AriscaCertWasmGuestG3.nextSigs_eq
  have h4 : chunksNextSigs (chunksNextSigs (chunksNextSigs (chunksNextSigs (chunksNextSigs []
      (AriscaCertWasmGuestG0.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG1.seg.chunks.map
      Chunk.acyc)) (AriscaCertWasmGuestG2.seg.chunks.map Chunk.acyc))
      (AriscaCertWasmGuestG3.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG4.seg.chunks.map
      Chunk.acyc) = AriscaCertWasmGuestAcc.sigs5 := by
    rw [h3]; exact AriscaCertWasmGuestG4.nextSigs_eq
  have h5 : chunksNextSigs (chunksNextSigs (chunksNextSigs (chunksNextSigs (chunksNextSigs
      (chunksNextSigs [] (AriscaCertWasmGuestG0.seg.chunks.map Chunk.acyc))
      (AriscaCertWasmGuestG1.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG2.seg.chunks.map
      Chunk.acyc)) (AriscaCertWasmGuestG3.seg.chunks.map Chunk.acyc))
      (AriscaCertWasmGuestG4.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG5.seg.chunks.map
      Chunk.acyc) = AriscaCertWasmGuestAcc.sigs6 := by
    rw [h4]; exact AriscaCertWasmGuestG5.nextSigs_eq
  have h6 : chunksNextSigs (chunksNextSigs (chunksNextSigs (chunksNextSigs (chunksNextSigs
      (chunksNextSigs (chunksNextSigs [] (AriscaCertWasmGuestG0.seg.chunks.map Chunk.acyc))
      (AriscaCertWasmGuestG1.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG2.seg.chunks.map
      Chunk.acyc)) (AriscaCertWasmGuestG3.seg.chunks.map Chunk.acyc))
      (AriscaCertWasmGuestG4.seg.chunks.map Chunk.acyc)) (AriscaCertWasmGuestG5.seg.chunks.map
      Chunk.acyc)) (AriscaCertWasmGuestG6.seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs7 := by
    rw [h5]; exact AriscaCertWasmGuestG6.nextSigs_eq
  exact ⟨rfl, h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, trivial⟩

private theorem guestArm64_names_nodup :
    stringsNodup (guestArm64Groups.map (·.names)).flatten = true := by
  dsimp only [guestArm64Groups, List.map, GuestGroup.names,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  t_kernel_rfl

theorem guestArm64_link :
    checkLinkList armLayout [] (SegChunks.allChunks guestArm64Segs) = true :=
  checkLinkList_of_groups armLayout armDirSize (fun _ => rfl)
    guestArm64Groups guestArm64_chainExt guestArm64_names_nodup (by decide)

/-- Full `310`-function kernel-checked Arm64 `LinkedCert` for `guestTopoFlatMod`. -/
@[expose] noncomputable def guestArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      guestTopoFlatMod [] [] 0 30720 :=
  LinkedCert.ofSegs guestArm64Segs guestArm64_fns_eq guestArm64_link

theorem guestArm64_calls :
    checkChunksCalls [] ([] : List SigEntry)
      (guestArm64Cert.chunks.map Chunk.acyc) = true := by
  dsimp only [guestArm64Cert, LinkedCert.ofSegs, guestArm64Segs,
    List.map_nil, externsOfSigs]
  exact checkChunksCalls_groups guestArm64Groups [] guestArm64_chainSigs

/-- Full `310`-function kernel-checked Arm64 `LinkedCertScc` (`maxBound := 30720`). -/
@[expose] noncomputable def guestArm64CertScc :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      guestTopoFlatMod [] [] 0 30720 [] :=
  LinkedCertScc.ofLinkedCert guestArm64Cert rfl guestArm64_calls

theorem guestArm64_acyc : ∀ c ∈ guestArm64CertScc.chunks, ∃ cc, c = .acyc cc :=
  fun _ hc => let ⟨cc, _, hcc⟩ := List.mem_map.mp hc; ⟨cc, hcc.symm⟩

private theorem guestArm64_fn309_ne_nil :
    AriscaCertWasmGuestFn309.cert.chunks ≠ [] := by
  intro h
  have hl : AriscaCertWasmGuestFn309.cert.chunks.length = 1 := by t_kernel_rfl
  simp [h] at hl

private theorem guestArm64_entry_c_mem :
    AriscaCertWasmGuestFn309.cert.chunks.head guestArm64_fn309_ne_nil ∈
      guestArm64Cert.chunks := by
  dsimp only [guestArm64Cert, LinkedCert.ofSegs, guestArm64Segs,
    guestArm64Groups, List.map, GuestGroup.seg, SegChunks.allChunks,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_left _ ?_
  dsimp only [AriscaCertWasmGuestG7.group, AriscaCertWasmGuestG7.seg,
    SegChunks.ofList, AriscaCertWasmGuestG7.segs, SegChunks.allChunks]
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  refine List.mem_append_right _ ?_
  exact List.mem_append_left _ (List.head_mem guestArm64_fn309_ne_nil)

/-- Verified `Arm64` stack bound `5440 B` for `"arisca_wasm_solve_aig"`. -/
theorem guestArm64_entry_bound_val :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" = 5440 := by
  have hc : Chunk.acyc (AriscaCertWasmGuestFn309.cert.chunks.head guestArm64_fn309_ne_nil) ∈
      guestArm64CertScc.chunks :=
    List.mem_map_of_mem guestArm64_entry_c_mem
  have hnmEq :
      (Chunk.acyc
        (AriscaCertWasmGuestFn309.cert.chunks.head guestArm64_fn309_ne_nil)).fns.map
        Fn.name = ["arisca_wasm_solve_aig"] := by
    t_kernel_rfl
  have hnm : "arisca_wasm_solve_aig" ∈
      (Chunk.acyc
        (AriscaCertWasmGuestFn309.cert.chunks.head guestArm64_fn309_ne_nil)).fns.map
        Fn.name := by
    rw [hnmEq]; exact List.mem_cons_self
  have hbnd :
      (Chunk.acyc
        (AriscaCertWasmGuestFn309.cert.chunks.head guestArm64_fn309_ne_nil)).bound
      "arisca_wasm_solve_aig" = 5440 := by
    t_kernel_rfl
  exact (guestArm64CertScc.bound_eq_chunk hc hnm).trans hbnd

theorem guestArm64_entry_bound_le :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" ≤ 30720 := by
  rw [guestArm64_entry_bound_val]; decide

section Generic

/-- Closed Arm64 direct `FnSpec` theorem composing `guestArm64CertScc`
with `ariscaArm64WasmFullCert`. -/
theorem ariscaArm64WasmGuest_linked_fnSpec [hh : Host]
    (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    (armTarget.Defined hh "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_aig"
        ariscaFullSolveAndCheckAigSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (armTarget.Defined hh "arisca_full_solve_and_check_bytes" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_bytes"
        ariscaFullSolveAndCheckBytesSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  linked_certScc_full_fnSpec_of_validate_renorm guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok
    guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome guestWmEntryWf_type
    guestTopoFlatMod_entry_mem guestArm64CertScc guestArm64_acyc
    guestArm64_entry_bound_le (by decide) ariscaArm64WasmFullCert hh k_g k_h
    hc_g hc_h hu rfl rfl rfl

/-- Closed AAPCS64 Arm64 Kraken `Eventually` soundness theorem combining `guestArm64CertScc`
(`310` fns, `5440 B ≤ 30,720 B`) with `ariscaArm64WasmFullCert` (`47` host fns, `≤ 32,768 B`). -/
theorem ariscaArm64WasmGuest_bytes_eventually [hh : Host]
    (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.X0).toBitVec = bytesDescPtr) (hx1 : (s.regs.X1).toBitVec = vmCtx)
    (hx2 : (s.regs.X2).toBitVec = fuel) (hx3 : (s.regs.X3).toBitVec = workPtr)
    (hx4 : (s.regs.X4).toBitVec = workLen)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
          (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24,
            .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ m',
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64
                (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
              (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆
              Rext))
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ := by
  have hspPre := arm64BenchAbi.raReg_spEntry_of_stackPre ⟨hra, hsp⟩
  have hmemEntry : (armTarget.mach.mem s =⋆ Eq m ⋆
      armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) := by
    dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds, get]
    simp only [region_zero, Std.ExtHashMap.sep_emp]
    exact hmemS
  have hFn := (ariscaArm64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu).2.2
  have hEv := linked_full_bytes_sound_of_fnSpec hFn
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes
    memBase memLen memCap R haigLen hmemPre s ra Rext
    (arm64BenchAbi.argsIn_5 hx0 hx1 hx2 hx3 hx4) hspPre.1 hspPre.2 hmemEntry
  refine eventually_weaken _ _ _ _ ?_ hEv
  rintro st ⟨hpc, ret, m', h20, hinv, hrets, hrest, hm'⟩
  have hx0r : (st.data.regs.getXReg .X0).toBitVec = ret := arm64BenchAbi.retGpr_eq_of_retsIn hrets
  have hmOut : (st.data.dmem =⋆ Eq m' ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) := by
    dsimp only [Target.Exit, armTarget, armFrame, get] at hm'
    simp only [Nat.add_zero] at hm'
    exact hm'
  exact ⟨hpc, fun r hr => arm64BenchAbi.calleeSavedOk_of_restored hrest r hr,
    arm64BenchAbi.spRestored_of_restored hrest, m', by rw [hx0r]; exact h20, hinv, hmOut⟩

end Generic

end LeanQbe.T.Arm64.AriscaCertWasmGuest
