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
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Examples.Arisca.Build.CertWasmKit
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

theorem guestArm64_fns_eq : guestTopoFlatMod.fns = SegChunks.allFns guestArm64Segs := by
  dsimp only [guestTopoFlatMod, guestTopoFns, guestArm64Segs, guestArm64Groups,
    List.map, GuestGroup.seg, SegChunks.allFns,
    AriscaCertWasmGuestG0.group, AriscaCertWasmGuestG1.group, AriscaCertWasmGuestG2.group,
    AriscaCertWasmGuestG3.group, AriscaCertWasmGuestG4.group, AriscaCertWasmGuestG5.group,
    AriscaCertWasmGuestG6.group, AriscaCertWasmGuestG7.group]
  rw [List.append_nil, ← AriscaCertWasmGuestG0.fns_eq, ← AriscaCertWasmGuestG1.fns_eq,
    ← AriscaCertWasmGuestG2.fns_eq, ← AriscaCertWasmGuestG3.fns_eq,
    ← AriscaCertWasmGuestG4.fns_eq, ← AriscaCertWasmGuestG5.fns_eq,
    ← AriscaCertWasmGuestG6.fns_eq, ← AriscaCertWasmGuestG7.fns_eq]
  simp only [List.append_assoc]

private theorem guestArm64_chainExt : chainedExtFrom [] guestArm64Groups :=
  chainedExtFrom_8 AriscaCertWasmGuestG0.group AriscaCertWasmGuestG1.group
    AriscaCertWasmGuestG2.group AriscaCertWasmGuestG3.group
    AriscaCertWasmGuestG4.group AriscaCertWasmGuestG5.group
    AriscaCertWasmGuestG6.group AriscaCertWasmGuestG7.group
    rfl rfl rfl rfl rfl rfl rfl rfl
    AriscaCertWasmGuestG0.nextExt_eq AriscaCertWasmGuestG1.nextExt_eq
    AriscaCertWasmGuestG2.nextExt_eq AriscaCertWasmGuestG3.nextExt_eq
    AriscaCertWasmGuestG4.nextExt_eq AriscaCertWasmGuestG5.nextExt_eq
    AriscaCertWasmGuestG6.nextExt_eq

private theorem guestArm64_chainSigs : chainedSigsFrom [] guestArm64Groups :=
  chainedSigsFrom_8 AriscaCertWasmGuestG0.group AriscaCertWasmGuestG1.group
    AriscaCertWasmGuestG2.group AriscaCertWasmGuestG3.group
    AriscaCertWasmGuestG4.group AriscaCertWasmGuestG5.group
    AriscaCertWasmGuestG6.group AriscaCertWasmGuestG7.group
    rfl rfl rfl rfl rfl rfl rfl rfl
    AriscaCertWasmGuestG0.nextSigs_eq AriscaCertWasmGuestG1.nextSigs_eq
    AriscaCertWasmGuestG2.nextSigs_eq AriscaCertWasmGuestG3.nextSigs_eq
    AriscaCertWasmGuestG4.nextSigs_eq AriscaCertWasmGuestG5.nextSigs_eq
    AriscaCertWasmGuestG6.nextSigs_eq

theorem guestArm64_link :
    checkLinkList armLayout [] (SegChunks.allChunks guestArm64Segs) = true :=
  checkLinkList_of_groups armLayout armDirSize (fun _ => rfl)
    guestArm64Groups guestArm64_chainExt guestAllNames_nodup (by decide)

@[expose] noncomputable def guestArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean guestTopoFlatMod [] [] 0 30720 :=
  LinkedCert.ofSegs guestArm64Segs guestArm64_fns_eq guestArm64_link

theorem guestArm64_calls :
    checkChunksCalls [] ([] : List SigEntry) (guestArm64Cert.chunks.map Chunk.acyc) = true := by
  dsimp only [guestArm64Cert, LinkedCert.ofSegs, guestArm64Segs, List.map_nil, externsOfSigs]
  exact checkChunksCalls_groups guestArm64Groups [] guestArm64_chainSigs

@[expose] noncomputable def guestArm64CertScc :
    LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      guestTopoFlatMod [] [] 0 30720 [] :=
  LinkedCertScc.ofLinkedCert guestArm64Cert rfl guestArm64_calls

theorem guestArm64_acyc : ∀ c ∈ guestArm64CertScc.chunks, ∃ cc, c = .acyc cc :=
  linkedCertScc_acyc_of_map guestArm64CertScc rfl

private theorem guestArm64_fn309_ne_nil :
    AriscaCertWasmGuestFnG7.cert309.chunks ≠ [] := by
  intro h
  have hl : AriscaCertWasmGuestFnG7.cert309.chunks.length = 1 := by t_kernel_rfl
  simp [h] at hl

theorem guestArm64_entry_bound_val :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" = 6656 := by
  have hg7 : AriscaCertWasmGuestG7.seg ∈ guestArm64Segs := by
    dsimp only [guestArm64Segs, guestArm64Groups, List.map, GuestGroup.seg,
      AriscaCertWasmGuestG7.group]
    simp only [List.mem_cons, true_or, or_true]
  have hfn309 : AriscaCertWasmGuestFnG7.cert309 ∈ AriscaCertWasmGuestG7.segs := by
    unfold AriscaCertWasmGuestG7.segs
    simp only [List.mem_cons, true_or, or_true]
  have hnmEq :
      (Chunk.acyc (AriscaCertWasmGuestFnG7.cert309.chunks.head guestArm64_fn309_ne_nil)).fns.map
        Fn.name = ["arisca_wasm_solve_aig"] := by t_kernel_rfl
  exact guestCertScc_bound_of_mem_seg guestArm64Cert guestArm64CertScc rfl rfl hg7 rfl hfn309
    guestArm64_fn309_ne_nil (by rw [hnmEq]; exact List.mem_cons_self) (by t_kernel_rfl)

theorem guestArm64_entry_bound_le :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" ≤ 30720 := by
  rw [guestArm64_entry_bound_val]; decide

section Generic

theorem ariscaArm64WasmGuest_linked_fnSpec [hh : Host]
    (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    wasmFullDualEntriesSpec ariscaArm64WasmFullCert hh :=
  linked_certScc_full_fnSpec_of_validate_renorm guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome
    guestWmEntryWf_type guestTopoFlatMod_entry_mem guestArm64CertScc guestArm64_acyc
    guestArm64_entry_bound_le (by decide) ariscaArm64WasmFullCert hh k_g k_h
    hc_g hc_h hu rfl rfl rfl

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
      (wasmFullBytesPost arm64BenchAbi bytesDescPtr vmCtx workPtr workLen aigPtr aigLen spec
        aigBytes memBase memLen memCap R s ra
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") Rext)
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  wasmFull_bytes_eventually_of_fnSpec arm64BenchAbi hh
    (ariscaArm64WasmGuest_linked_fnSpec k_g k_h hc_g hc_h hu).2.2
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hx0 hx1 hx2 hx3 hx4 ⟨hra, hsp⟩ hmemS

end Generic

end LeanQbe.T.Arm64.AriscaCertWasmGuest
