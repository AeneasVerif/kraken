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
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Examples.Arisca.Build.CertWasmKit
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

theorem guestX64_fns_eq : guestTopoFlatMod.fns = SegChunks.allFns guestX64Segs := by
  dsimp only [guestTopoFlatMod, guestTopoFns, guestX64Segs, guestX64Groups,
    List.map, GuestGroup.seg, SegChunks.allFns,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  rw [List.append_nil, ← AriscaCertWasmGuestG0.fns_eq, ← AriscaCertWasmGuestG1.fns_eq,
    ← AriscaCertWasmGuestG2.fns_eq, ← AriscaCertWasmGuestG3.fns_eq,
    ← AriscaCertWasmGuestG4.fns_eq, ← AriscaCertWasmGuestG5.fns_eq,
    ← AriscaCertWasmGuestG6.fns_eq, ← AriscaCertWasmGuestG7.fns_eq]
  simp only [List.append_assoc]

private theorem guestX64_chainExt : chainedExtFrom [] guestX64Groups :=
  chainedExtFrom_8 AriscaCertWasmGuestG0.group AriscaCertWasmGuestG1.group
    AriscaCertWasmGuestG2.group AriscaCertWasmGuestG3.group
    AriscaCertWasmGuestG4.group AriscaCertWasmGuestG5.group
    AriscaCertWasmGuestG6.group AriscaCertWasmGuestG7.group
    rfl rfl rfl rfl rfl rfl rfl rfl
    AriscaCertWasmGuestG0.nextExt_eq AriscaCertWasmGuestG1.nextExt_eq
    AriscaCertWasmGuestG2.nextExt_eq AriscaCertWasmGuestG3.nextExt_eq
    AriscaCertWasmGuestG4.nextExt_eq AriscaCertWasmGuestG5.nextExt_eq
    AriscaCertWasmGuestG6.nextExt_eq

private theorem guestX64_chainSigs : chainedSigsFrom [] guestX64Groups :=
  chainedSigsFrom_8 AriscaCertWasmGuestG0.group AriscaCertWasmGuestG1.group
    AriscaCertWasmGuestG2.group AriscaCertWasmGuestG3.group
    AriscaCertWasmGuestG4.group AriscaCertWasmGuestG5.group
    AriscaCertWasmGuestG6.group AriscaCertWasmGuestG7.group
    rfl rfl rfl rfl rfl rfl rfl rfl
    AriscaCertWasmGuestG0.nextSigs_eq AriscaCertWasmGuestG1.nextSigs_eq
    AriscaCertWasmGuestG2.nextSigs_eq AriscaCertWasmGuestG3.nextSigs_eq
    AriscaCertWasmGuestG4.nextSigs_eq AriscaCertWasmGuestG5.nextSigs_eq
    AriscaCertWasmGuestG6.nextSigs_eq

theorem guestX64_link :
    checkLinkList x64Layout [] (SegChunks.allChunks guestX64Segs) = true :=
  checkLinkList_of_groups x64Layout x64DirSize (fun _ => rfl)
    guestX64Groups guestX64_chainExt guestAllNames_nodup (by decide)

@[expose] noncomputable def guestX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean guestTopoFlatMod [] [] 0 30720 :=
  LinkedCert.ofSegs guestX64Segs guestX64_fns_eq guestX64_link

theorem guestX64_calls :
    checkChunksCalls [] ([] : List SigEntry) (guestX64Cert.chunks.map Chunk.acyc) = true := by
  dsimp only [guestX64Cert, LinkedCert.ofSegs, guestX64Segs, List.map_nil, externsOfSigs]
  exact checkChunksCalls_groups guestX64Groups [] guestX64_chainSigs

@[expose] noncomputable def guestX64CertScc :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      guestTopoFlatMod [] [] 0 30720 [] :=
  LinkedCertScc.ofLinkedCert guestX64Cert rfl guestX64_calls

theorem guestX64_acyc : ∀ c ∈ guestX64CertScc.chunks, ∃ cc, c = .acyc cc :=
  linkedCertScc_acyc_of_map guestX64CertScc rfl

private theorem guestX64_fn309_ne_nil :
    AriscaCertWasmGuestFnG7.cert309.chunks ≠ [] := by
  intro h
  have hl : AriscaCertWasmGuestFnG7.cert309.chunks.length = 1 := by t_kernel_rfl
  simp [h] at hl

theorem guestX64_entry_bound_val :
    guestX64CertScc.bound "arisca_wasm_solve_aig" = 6272 := by
  have hg7 : AriscaCertWasmGuestG7.seg ∈ guestX64Segs := by
    dsimp only [guestX64Segs, guestX64Groups, List.map, GuestGroup.seg,
      AriscaCertWasmGuestG7.group]
    simp only [List.mem_cons, true_or, or_true]
  have hfn309 : AriscaCertWasmGuestFnG7.cert309 ∈ AriscaCertWasmGuestG7.segs := by
    unfold AriscaCertWasmGuestG7.segs
    simp only [List.mem_cons, true_or, or_true]
  have hnmEq :
      (Chunk.acyc (AriscaCertWasmGuestFnG7.cert309.chunks.head guestX64_fn309_ne_nil)).fns.map
        Fn.name = ["arisca_wasm_solve_aig"] := by t_kernel_rfl
  exact guestCertScc_bound_of_mem_seg guestX64Cert guestX64CertScc rfl rfl hg7 rfl hfn309
    guestX64_fn309_ne_nil (by rw [hnmEq]; exact List.mem_cons_self) (by t_kernel_rfl)

theorem guestX64_entry_bound_le :
    guestX64CertScc.bound "arisca_wasm_solve_aig" ≤ 30720 := by
  rw [guestX64_entry_bound_val]; decide

section Generic

theorem ariscaX64WasmGuest_linked_fnSpec [hh : Host]
    (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    wasmFullDualEntriesSpec ariscaX64WasmFullCert hh :=
  linked_certScc_full_fnSpec_of_validate_renorm guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome
    guestWmEntryWf_type guestTopoFlatMod_entry_mem guestX64CertScc guestX64_acyc
    guestX64_entry_bound_le (by decide) ariscaX64WasmFullCert hh k_g k_h
    hc_g hc_h hu rfl rfl rfl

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
      (wasmFullBytesPost x64BenchAbi bytesDescPtr vmCtx workPtr workLen aigPtr aigLen spec
        aigBytes memBase memLen memCap R s ra
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") Rext)
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  wasmFull_bytes_eventually_of_fnSpec x64BenchAbi hh
    (ariscaX64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu).2.2
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hrdi hrsi hrdx hrcx hr8 hsp hmemS

end Generic

end LeanQbe.T.Amd64.AriscaCertWasmGuest
