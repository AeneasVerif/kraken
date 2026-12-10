/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AriscaCertWasmFull
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Arisca.Build.GuestFlat
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG0
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG1
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG2
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG3
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG4
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG5
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG6
public import LeanQbe.T.Amd64.AriscaCertWasmGuestG7
import LeanQbe.T.FlatLemmas

/-! # Assembled Amd64 `LinkedCertScc` for `arisca_certgen_cpp.wasm` (`310` Fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuest

open Std Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def guestX64Groups :
    List (GuestGroup x64Target x64LegalTarget 30720 x64DirSize) :=
  [AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]

@[expose] noncomputable def guestX64Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 30720) :=
  guestX64Groups.map (·.seg)

theorem guestX64_fns_eq :
    guestTopoFlatMod.fns = SegChunks.allFns guestX64Segs := by
  dsimp only [guestTopoFlatMod, guestTopoFns, guestX64Segs, guestX64Groups,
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

private theorem guestX64_chainExt : chainedExtFrom [] guestX64Groups := by
  dsimp only [guestX64Groups, chainedExtFrom, GuestGroup.extIn, GuestGroup.seg,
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

private theorem guestX64_chainSigs : chainedSigsFrom [] guestX64Groups := by
  dsimp only [guestX64Groups, chainedSigsFrom, GuestGroup.sigsIn, GuestGroup.seg,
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

private theorem guestX64_names_nodup :
    stringsNodup (guestX64Groups.map (·.names)).flatten = true := by
  dsimp only [guestX64Groups, List.map, GuestGroup.names,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  t_kernel_rfl

theorem guestX64_link :
    checkLinkList x64Layout [] (SegChunks.allChunks guestX64Segs) = true :=
  checkLinkList_of_groups x64Layout x64DirSize (fun _ => rfl)
    guestX64Groups guestX64_chainExt guestX64_names_nodup (by decide)

/-- Full `310`-function kernel-checked Amd64 `LinkedCert` for `guestTopoFlatMod`. -/
@[expose] noncomputable def guestX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      guestTopoFlatMod [] [] 0 30720 :=
  LinkedCert.ofSegs guestX64Segs guestX64_fns_eq guestX64_link

theorem guestX64_calls :
    checkChunksCalls [] ([] : List SigEntry)
      (guestX64Cert.chunks.map Chunk.acyc) = true := by
  dsimp only [guestX64Cert, LinkedCert.ofSegs, guestX64Segs,
    List.map_nil, externsOfSigs]
  exact checkChunksCalls_groups guestX64Groups [] guestX64_chainSigs

/-- Full `310`-function kernel-checked Amd64 `LinkedCertScc` (`maxBound := 30720`). -/
@[expose] noncomputable def guestX64CertScc :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      guestTopoFlatMod [] [] 0 30720 [] :=
  LinkedCertScc.ofLinkedCert guestX64Cert rfl guestX64_calls

theorem guestX64_acyc : ∀ c ∈ guestX64CertScc.chunks, ∃ cc, c = .acyc cc :=
  fun _ hc => let ⟨cc, _, hcc⟩ := List.mem_map.mp hc; ⟨cc, hcc.symm⟩

private theorem guestX64_fn309_ne_nil :
    AriscaCertWasmGuestFn309.cert.chunks ≠ [] := by
  intro h
  have hl : AriscaCertWasmGuestFn309.cert.chunks.length = 1 := by t_kernel_rfl
  simp [h] at hl

private theorem guestX64_entry_c_mem :
    AriscaCertWasmGuestFn309.cert.chunks.head guestX64_fn309_ne_nil ∈
      guestX64Cert.chunks := by
  dsimp only [guestX64Cert, LinkedCert.ofSegs, guestX64Segs,
    guestX64Groups, List.map, GuestGroup.seg, SegChunks.allChunks,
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
  exact List.mem_append_left _ (List.head_mem guestX64_fn309_ne_nil)

/-- Verified `Amd64` stack bound `6352 B` for `"arisca_wasm_solve_aig"`. -/
theorem guestX64_entry_bound_val :
    guestX64CertScc.bound "arisca_wasm_solve_aig" = 6352 := by
  have hc : Chunk.acyc (AriscaCertWasmGuestFn309.cert.chunks.head guestX64_fn309_ne_nil) ∈
      guestX64CertScc.chunks :=
    List.mem_map_of_mem guestX64_entry_c_mem
  have hnmEq :
      (Chunk.acyc
        (AriscaCertWasmGuestFn309.cert.chunks.head guestX64_fn309_ne_nil)).fns.map
        Fn.name = ["arisca_wasm_solve_aig"] := by
    t_kernel_rfl
  have hnm : "arisca_wasm_solve_aig" ∈
      (Chunk.acyc
        (AriscaCertWasmGuestFn309.cert.chunks.head guestX64_fn309_ne_nil)).fns.map
        Fn.name := by
    rw [hnmEq]; exact List.mem_cons_self
  have hbnd :
      (Chunk.acyc
        (AriscaCertWasmGuestFn309.cert.chunks.head guestX64_fn309_ne_nil)).bound
      "arisca_wasm_solve_aig" = 6352 := by
    t_kernel_rfl
  exact (guestX64CertScc.bound_eq_chunk hc hnm).trans hbnd

theorem guestX64_entry_bound_le :
    guestX64CertScc.bound "arisca_wasm_solve_aig" ≤ 30720 := by
  rw [guestX64_entry_bound_val]; decide

section Generic

/-- Closed Amd64 direct `FnSpec` theorem composing `guestX64CertScc`
with `ariscaX64WasmFullCert`. -/
theorem ariscaX64WasmGuest_linked_fnSpec [hh : Host]
    (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    (x64Target.Defined hh "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_aig"
        ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined hh "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_bytes"
        ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  linked_certScc_full_fnSpec_of_validate_renorm guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok
    guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome guestWmEntryWf_type
    guestTopoFlatMod_entry_mem guestX64CertScc guestX64_acyc
    guestX64_entry_bound_le (by decide) ariscaX64WasmFullCert hh k_g k_h
    hc_g hc_h hu rfl rfl rfl

/-- Closed SysV x86-64 Kraken `Eventually` soundness theorem combining `guestX64CertScc`
(`310` fns, `6352 B ≤ 30,720 B`) with `ariscaX64WasmFullCert` (`47` host fns, `≤ 32,768 B`). -/
theorem ariscaX64WasmGuest_bytes_eventually [hh : Host]
    (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h)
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
    (hrdi : s.regs.get64 .rdi = bytesDescPtr) (hrsi : s.regs.get64 .rsi = vmCtx)
    (hrdx : s.regs.get64 .rdx = fuel) (hrcx : s.regs.get64 .rcx = workPtr)
    (hr8 : s.regs.get64 .r8 = workLen)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m',
          (st.data.regs.get64 .rax = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64
                (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
              (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" + 8) ⋆
              Rext))
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ := by
  have hFn := (ariscaX64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu).2.2
  have hEv := linked_full_bytes_sound_of_fnSpec hFn
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes
    memBase memLen memCap R haigLen hmemPre s ra Rext
    (x64BenchAbi.argsIn_5 hrdi hrsi hrdx hrcx hr8) trivial hsp hmemS
  refine eventually_weaken _ _ _ _ ?_ hEv
  rintro st ⟨hpc, ret, m', h20, hinv, hrets, hrest, hm'⟩
  have hrax : st.data.regs.get64 .rax = ret := x64BenchAbi.retGpr_eq_of_retsIn hrets
  exact ⟨hpc, fun r hr => hrest.1 r hr, hrest.2, m', by rw [hrax]; exact h20, hinv, hm'⟩

end Generic

end LeanQbe.T.Amd64.AriscaCertWasmGuest
