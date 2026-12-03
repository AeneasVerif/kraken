/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Proofs.CertBridge
public import LeanQbe.T.Examples.Arisca.Proofs.FullNvMem
public import LeanQbe.T.Examples.Arisca.Proofs.FullNvCore
import LeanQbe.T.Examples.Arisca.Build.Flat
import LeanQbe.T.FlatInterp
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Concrete Rejecting (`0#64`) & Accepting (`20#64`) Machine Witnesses (`Arisca.Proofs.FullNv`)

Constructs two unconditional, kernel-reduced (`t_kernel_rfl`, `<= std3`) concrete execution
witnesses of `arisca_check_bytes` lifted through `FullNvCore.ariscaSlabEnv_moduleOk` to any
compiled `LinkedCert` over `BenchAbi`:
1. **`arisca_check_bytes_reject_nv_abi`**: concrete `ariscaNvPayload` (`nvArtBytes = [0,0,0,0]`) on
   `cert.host`, proving exact rejection return value **`A.retGpr = 0#64`** (`AR_REJECT`) +
   `Mem 64` `⋆`-framing.
2. **`arisca_check_bytes_accept_mul2_abi`**: concrete valid `2x2`-bit unsigned multiplier AIGER
   (`48` B) + ART v1.5 certificate (`248` B, `spec = 0`) + `16,000` B scratch at `0x10000#64`,
   verified via `16` compositional `CallHint` checkpoints (`<= 8,000` steps each), proving exact
   unconditional acceptance **`A.retGpr = 20#64`** (`AR_ACCEPT`) + callee-saved/SP/`Mem 64`
   framing on any host embedding `cert.code`.

Strictly arch-free (`0` `public section`, `0` `Arisca.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.FullNv

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.ProofUtil Kraken
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Build.CertCommon
open LeanQbe.T.Examples.Arisca.Build.ariscaFlatMod.flat
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge
open LeanQbe.T.Examples.Arisca.Proofs.FullNvMem
open LeanQbe.T.Examples.Arisca.Proofs.FullNvCore

/-! ## 0. Arch-Agnostic `BenchAbi` Concrete-Return Slab Lifts -/

private theorem tupNatRel_i64_6 (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    TupNatRel (ts := [i64, i64, i64, i64, i64, i64]) (a0, a1, a2, a3, a4, a5, ())
      [a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat] :=
  TupNatRel.cons (t := i64) rfl
    (TupNatRel.cons (t := i64) rfl
      (TupNatRel.cons (t := i64) rfl
        (TupNatRel.cons (t := i64) rfl
          (TupNatRel.cons (t := i64) rfl
            (TupNatRel.cons (t := i64) rfl .nil)))))

private theorem ret_eq_of_tupNatRel_i64 {r : Tup Val [i64]} {retN : Nat}
    (hr : TupNatRel r [retN]) : r.1 = BitVec.ofNat 64 retN := by
  rcases r with ⟨v, ⟨⟩⟩
  rcases hr with _ | ⟨hv, hnil⟩; cases hnil
  simp only [natOfVal, Option.some.injEq] at hv
  subst hv; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section AbiSlab

variable (A : BenchAbi) [PostPairOk A.T]

/-- Lift any verified `SlabRuns` trace of `"arisca_check_bytes"` onto ANY host embedding
`cert.code`, asserting the EXACT concrete return value `A.retGpr = BitVec.ofNat 64 retN`,
callee-saved/SP preservation, and `Mem 64` `⋆`-framing. -/
public theorem arisca_slab_entry_eventually_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (aigBytes artBytes : List UInt8) (workLen : Nat)
    (aigPtr aigLen artPtr artLen workPtr workCap : BitVec 64)
    (s0 s' : SlabMem) (retN : Nat)
    (hrel0 : s0.Rel ((aigBytes ++ artBytes ++ List.replicate workLen (0 : UInt8)).At aigPtr))
    (hrun : SlabRuns "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      [aigPtr.toNat, aigLen.toNat, artPtr.toNat, artLen.toNat, workPtr.toNat, workCap.toNat]
      s0 [retN] s')
    (hlen' : aigBytes.length + artBytes.length + workLen = s'.len)
    (hro' : (WTree.getBytes s'.tree 0 (aigBytes.length + artBytes.length) ==
      aigBytes ++ artBytes) = true)
    (haigPtr : aigPtr = BitVec.ofNat 64 s'.base)
    (hartPtr : artPtr = aigPtr + BitVec.ofNat 64 aigBytes.length)
    (hworkPtr : workPtr = artPtr + BitVec.ofNat 64 artBytes.length)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = aigPtr) (h1 : A.argAt 1 s = aigLen)
    (h2 : A.argAt 2 s = artPtr) (h3 : A.argAt 3 s = artLen)
    (h4 : A.argAt 4 s = workPtr) (h5 : A.argAt 5 s = workCap)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq ((aigBytes ++ artBytes ++ List.replicate workLen (0 : UInt8)).At aigPtr) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.retGpr (A.T.mach.data st) = BitVec.ofNat 64 retN ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ region workPtr workLen) ⋆
          A.exitFrame s (cert.bound "arisca_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  have hspec : ariscaSlabEnv "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (aigPtr, aigLen, artPtr, artLen, workPtr, workCap, ())
      ((aigBytes ++ artBytes ++ List.replicate workLen (0 : UInt8)).At aigPtr)
      (fun r m' =>
        r.1 = BitVec.ofNat 64 retN ∧
        (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ region workPtr workLen) m')
      (fun _ _ _ _ => False) :=
    ⟨_, [retN], s0, s', tupNatRel_i64_6 aigPtr aigLen artPtr artLen workPtr workCap, hrel0, hrun,
      fun r m' hr hm' =>
        ⟨ret_eq_of_tupNatRel_i64 hr,
          slabMem_sep_of_ro hm' aigBytes artBytes workLen hlen' (beq_iff_eq.mp hro')
            aigPtr artPtr workPtr haigPtr hartPtr hworkPtr⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (arisca_entry_eventually_of_moduleOk_abi A cert hleg hh ariscaSlabEnv ariscaSlabEnv_moduleOk
      ariscaSlabEnv_inlNoExit k₀ hc hu aigPtr aigLen artPtr artLen workPtr workCap
      hspec s ra R h0 h1 h2 h3 h4 h5 hsp hmem)
  rintro st ⟨hpc, hcs, hsp', m', ⟨hret, hm'⟩, hdmem⟩
  exact ⟨hpc, hret, hcs, hsp', sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hdmem⟩

/-- Lift a verified `SlabRuns` trace over `ariscaNvPayload` (`TargetInit`) onto `cert.host`,
asserting the exact concrete return value `A.retGpr = BitVec.ofNat 64 retN` + `Mem 64` framing. -/
public theorem arisca_slab_run_nv_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (s0 s' : SlabMem) (retN : Nat)
    (hrel0 : s0.Rel (ariscaNvPayload.At 0x1000#64))
    (hrun : SlabRuns "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      [0x1000, 18, 0x1012, 4, 0x1016, 0x1000] s0 [retN] s')
    (hlen' : nvAigBytes.length + nvArtBytes.length + ariscaNvWorkCap.toNat = s'.len)
    (hro' : (WTree.getBytes s'.tree 0 (nvAigBytes.length + nvArtBytes.length) ==
      nvAigBytes ++ nvArtBytes) = true)
    (hbase' : ariscaNvAigPtr = BitVec.ofNat 64 s'.base) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = BitVec.ofNat 64 retN ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (bytes ariscaNvAigPtr nvAigBytes ⋆ bytes ariscaNvArtPtr nvArtBytes ⋆
            region ariscaNvWorkPtr ariscaNvWorkCap.toNat) ⋆
          A.initExitFrame (cert.bound "arisca_check_bytes") ⋆ emp))
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cert.bound "arisca_check_bytes") ariscaNvPayload ariscaNvArgs)
        (A.T.mach.labelAddr cert.host "arisca_check_bytes")) := by
  have hfn := (arisca_entry_fnSpec_of_moduleOk_abi A cert hleg cert.host ariscaSlabEnv
    ariscaSlabEnv_moduleOk ariscaSlabEnv_inlNoExit 0 cert.code_infix_host cert.labelsUnique).2
  have hspec : ariscaSlabEnv "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      ariscaNvArgs (ariscaNvPayload.At 0x1000#64)
      (fun r m' =>
        r.1 = BitVec.ofNat 64 retN ∧
        (bytes ariscaNvAigPtr nvAigBytes ⋆ bytes ariscaNvArtPtr nvArtBytes ⋆
          region ariscaNvWorkPtr ariscaNvWorkCap.toNat) m')
      (fun _ _ _ _ => False) :=
    ⟨_, [retN], s0, s',
      tupNatRel_i64_6 ariscaNvAigPtr nvAigLen ariscaNvArtPtr nvArtLen ariscaNvWorkPtr
        ariscaNvWorkCap,
      hrel0, hrun,
      fun r m' hr hm' =>
        ⟨ret_eq_of_tupNatRel_i64 hr,
          slabMem_sep_of_ro hm' nvAigBytes nvArtBytes ariscaNvWorkCap.toNat hlen'
            (beq_iff_eq.mp hro') ariscaNvAigPtr ariscaNvArtPtr ariscaNvWorkPtr
            hbase' rfl rfl⟩⟩
  refine cert.run_fnSpec A.init hfn ariscaNvPayload ariscaNvArgs
    (Nat.le_trans ariscaNvPayload_length A.maxMem_ge)
    (A.assignArgs_i64 6 (by decide)) hspec ?_ A.maxStack_ge
  rintro st (⟨hpc, ⟨r, ⟨⟩⟩, m', ⟨hret, hm'⟩, hrets, hdmem⟩ | ⟨_, _, _, _, hx, _⟩)
  · rw [← A.retGpr_eq_of_retsIn hrets] at hret
    exact ⟨hpc, hret,
      sep_mono_mid (fun _ hex => A.initExitFrame_of_exit hex)
        (sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hdmem)⟩
  · exact hx.elim

end AbiSlab

/-! ## 1. Concrete `2x2` Unsigned Multiplier AIGER & ART v1.5 Witness Data -/

/-- Encode a little-endian 32-bit word into `4` bytes. -/
@[expose] public def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-- Concrete `2x2`-bit unsigned multiplier binary AIGER (`aig 14 4 0 4 10`, `48` bytes). -/
@[expose] public def nvMul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

/-- Concrete valid ART v1.5 certificate (`62` 32-bit words, `spec = 0` unsigned multiplier). -/
@[expose] public def nvMul2ArtWords : List UInt32 :=
  [ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
  , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
  , 0, 1, 2, 3, 8, 18, 22, 20
  , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
  , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
  , 22, 18, 14, 12, 10, 8 ]

/-- Byte encoding of `nvMul2ArtWords` (`248` bytes). -/
@[expose] public def nvMul2ArtBytes : List UInt8 := nvMul2ArtWords.flatMap u32BytesLE

/-- Concrete `Mem 64` base pointer for `nvMul2AigBytes` (`0x10000#64`, disjoint from stack). -/
@[expose] public def nvMul2AigPtr : BitVec 64 := 0x10000#64

/-- Concrete length of `nvMul2AigBytes` (`48` bytes). -/
@[expose] public def nvMul2AigLen : BitVec 64 := 48#64

/-- Concrete `Mem 64` pointer for `nvMul2ArtBytes` (`0x10030#64`). -/
@[expose] public def nvMul2ArtPtr : BitVec 64 := 0x10030#64

/-- Concrete length of `nvMul2ArtBytes` (`248` bytes). -/
@[expose] public def nvMul2ArtLen : BitVec 64 := 248#64

/-- Concrete `Mem 64` pointer for the `16,000`-byte scratch workspace (`0x10128#64`). -/
@[expose] public def nvMul2WorkPtr : BitVec 64 := 0x10128#64

/-- Concrete scratch workspace capacity (`16,000` bytes). -/
@[expose] public def nvMul2WorkCap : BitVec 64 := 16000#64

/-- Concrete `16,296`-byte contiguous slab payload (`nvMul2AigBytes ++ nvMul2ArtBytes ++ zeros`). -/
@[expose] public def nvMul2Payload : List UInt8 :=
  nvMul2AigBytes ++ nvMul2ArtBytes ++ List.replicate 16000 (0 : UInt8)

/-- `nvMul2ArtBytes` certifies unsigned multiplication (`spec = 0`). -/
public theorem nvMul2Art_spec0 : wordAt nvMul2ArtBytes 2 = 0 := rfl

/-- Exact byte length of `nvMul2AigBytes` (`48` bytes). -/
public theorem nvMul2AigBytes_length : nvMul2AigBytes.length = 48 := rfl

/-- Exact byte length of `nvMul2ArtBytes` (`248` bytes). -/
public theorem nvMul2ArtBytes_length : nvMul2ArtBytes.length = 248 := by
  simp only [nvMul2ArtBytes, List.length_flatMap, u32BytesLE, List.length_cons, List.length_nil]
  decide

/-- Exact byte length of `nvMul2Payload` (`16,296` bytes). -/
public theorem nvMul2Payload_length : nvMul2Payload.length = 16296 := by
  dsimp only [nvMul2Payload]
  rw [List.length_append, List.length_append, List.length_replicate,
    nvMul2AigBytes_length, nvMul2ArtBytes_length]

/-! ## 2. Rejecting Concrete Witness (`ariscaNvPayload`, `nvArtBytes = [0,0,0,0]` → `0#64`) -/

private def nvRejectSlab : SlabMem :=
  { base := 0x1000, len := 4118
  , tree := WTree.setBytes (WTree.setBytes (WTree.zero 4) 0 nvAigBytes) 18 nvArtBytes }

private noncomputable def checkRejectRun : Bool :=
  match interpNH [] 15000 [] (pushRevN [0x1000, 18, 0x1012, 4, 0x1016, 0x1000] [])
      f44.body nvRejectSlab with
  | some (r, s') =>
    natListBeq r [0] && Nat.beq s'.base 0x1000 && Nat.beq s'.len 4118 &&
    (WTree.getBytes s'.tree 0 22 == nvAigBytes ++ nvArtBytes)
  | none => false

private theorem chk_reject : checkRejectRun = true := by t_kernel_rfl

private theorem nvReject_spec_witness :
    ∃ s' : SlabMem,
      SlabRuns "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
        [0x1000, 18, 0x1012, 4, 0x1016, 0x1000] nvRejectSlab [0] s' ∧
      nvRejectSlab.Rel (ariscaNvPayload.At 0x1000#64) ∧
      nvAigBytes.length + nvArtBytes.length + ariscaNvWorkCap.toNat = s'.len ∧
      (WTree.getBytes s'.tree 0 (nvAigBytes.length + nvArtBytes.length) ==
        nvAigBytes ++ nvArtBytes) = true ∧
      ariscaNvAigPtr = BitVec.ofNat 64 s'.base := by
  have hchk := chk_reject
  unfold checkRejectRun at hchk
  cases hi : interpNH [] 15000 [] (pushRevN [0x1000, 18, 0x1012, 4, 0x1016, 0x1000] [])
      f44.body nvRejectSlab with
  | none => rw [hi] at hchk; cases hchk
  | some p =>
    rcases p with ⟨r, s'⟩
    rw [hi] at hchk
    simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
    rcases hchk with ⟨⟨⟨hr, hbase⟩, hlen⟩, hro⟩
    rw [natListBeq_eq hr] at hi
    refine ⟨s', .mk "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] f44 [] 15000
        [0x1000, 18, 0x1012, 4, 0x1016, 0x1000] [0] nvRejectSlab s'
        rfl rfl rfl (fun _ h => by cases h) hi,
      slabMem_rel_setBytes2 0x1000 nvAigBytes nvArtBytes 0x1000 (by decide) (by decide),
      by rw [hlen]; rfl, hro, by rw [hbase]; rfl⟩

/-- Concrete arbitrary-host `0#64` (`AR_REJECT`) execution witness for `"arisca_check_bytes"` on
`ariscaNvPayload` (`nvArtBytes = [0,0,0,0]`) over ANY host embedding `cert.code`. -/
public theorem arisca_check_bytes_reject_nv_host_abi (A : BenchAbi) [PostPairOk A.T]
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = ariscaNvAigPtr) (h1 : A.argAt 1 s = nvAigLen)
    (h2 : A.argAt 2 s = ariscaNvArtPtr) (h3 : A.argAt 3 s = nvArtLen)
    (h4 : A.argAt 4 s = ariscaNvWorkPtr) (h5 : A.argAt 5 s = ariscaNvWorkCap)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (ariscaNvPayload.At ariscaNvAigPtr) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.retGpr (A.T.mach.data st) = 0#64 ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (bytes ariscaNvAigPtr nvAigBytes ⋆ bytes ariscaNvArtPtr nvArtBytes ⋆
            region ariscaNvWorkPtr ariscaNvWorkCap.toNat) ⋆
          A.exitFrame s (cert.bound "arisca_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  obtain ⟨s', hrun, hrel0, hlen, hro, hbase⟩ := nvReject_spec_witness
  exact arisca_slab_entry_eventually_abi A cert hleg hh k₀ hc hu
    nvAigBytes nvArtBytes ariscaNvWorkCap.toNat
    ariscaNvAigPtr nvAigLen ariscaNvArtPtr nvArtLen ariscaNvWorkPtr ariscaNvWorkCap
    nvRejectSlab s' 0 hrel0 hrun hlen hro hbase rfl rfl s ra R h0 h1 h2 h3 h4 h5 hsp hmem

/-- Concrete closed-host `0#64` (`AR_REJECT`) execution witness for `"arisca_check_bytes"` on
`ariscaNvPayload` (`nvArtBytes = [0,0,0,0]`) over `cert.host`. -/
public theorem arisca_check_bytes_reject_nv_abi (A : BenchAbi) [PostPairOk A.T]
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = 0#64 ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (bytes ariscaNvAigPtr nvAigBytes ⋆ bytes ariscaNvArtPtr nvArtBytes ⋆
            region ariscaNvWorkPtr ariscaNvWorkCap.toNat) ⋆
          A.initExitFrame (cert.bound "arisca_check_bytes") ⋆ emp))
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cert.bound "arisca_check_bytes") ariscaNvPayload ariscaNvArgs)
        (A.T.mach.labelAddr cert.host "arisca_check_bytes")) := by
  obtain ⟨s', hrun, hrel0, hlen, hro, hbase⟩ := nvReject_spec_witness
  exact arisca_slab_run_nv_abi A cert hleg nvRejectSlab s' 0 hrel0 hrun hlen hro hbase

/-! ## 3. Checkpointed Accepting `2x2` Multiplier Witness (`20#64`, `AR_ACCEPT`) -/

private def nvMul2Slab : SlabMem :=
  { base := 0x10000, len := 16296
  , tree := WTree.setBytes (WTree.setBytes (WTree.zero 4) 0 nvMul2AigBytes) 48 nvMul2ArtBytes }

private def st_0 : SlabMem :=
  nvMul2Slab.setWords [ (37, 65832), (38, 16000), (39, 776) ]

private def st_1 : SlabMem :=
  st_0.setWords
  [ (39, 912), (42, 66608), (44, 66728), (114, 60129542144), (115, 42949672964), (116, 4)
  , (139, 25769803778), (140, 34359738370), (141, 25769803780), (142, 34359738372)
  , (143, 60129542156), (144, 64424509453), (145, 90194313235), (146, 77309411344)
  , (147, 81604378641), (148, 115964117017), (149, 94489280522), (150, 103079215132) ]

private def st_2 : SlabMem :=
  st_1.setWords
  [ (39, 11688), (40, 15), (45, 65584), (46, 62), (47, 30), (48, 66744), (49, 66952)
  , (50, 66968), (51, 66792), (52, 66840), (53, 66888), (54, 66936), (55, 66984), (56, 67624)
  , (57, 68264), (58, 68520), (59, 69032), (60, 70056), (61, 70400), (62, 70528), (74, 70656)
  , (75, 70728), (76, 70864), (77, 71000), (79, 204), (80, 71816), (81, 72296), (82, 71888)
  , (83, 72368), (84, 72024), (85, 72504), (86, 72160), (87, 72640), (88, 72776), (89, 73592)
  , (91, 204), (92, 74408), (93, 74480), (94, 74616), (95, 74752), (96, 74888), (97, 74960)
  , (98, 75032), (99, 75104), (100, 75176), (101, 75992), (102, 76016), (103, 76360)
  , (104, 76088), (105, 76224), (106, 76432), (107, 76568), (108, 76704), (109, 204)
  , (114, 60129542148), (117, 51539607556), (118, 6), (119, 6), (120, 17), (121, 73014444032)
  , (123, 73014444049), (151, 17179869186), (152, 34359738374), (153, 51539607562)
  , (154, 68719476750), (155, 94489280530), (156, 120259084312), (163, 18446744073709551615)
  , (164, 18446744073709551615), (165, 18446744073709551615), (166, 18446744073709551615)
  , (167, 18446744073709551615), (168, 18446744073709551615), (169, 18446744073709551615)
  , (170, 18446744073709551615), (171, 18446744073709551615), (172, 18446744073709551615)
  , (173, 18446744073709551615), (174, 18446744073709551615), (177, 4294967296)
  , (178, 12884901890), (179, 77309411336), (180, 85899345942) ]

private def st_3 : SlabMem :=
  st_2.setWords
  [ (47, 34), (63, 10), (64, 12), (69, 10), (70, 12), (72, 8), (78, 3), (119, 4294967302)
  , (124, 17179869184), (126, 2), (128, 4294967296), (129, 3), (132, 4), (133, 8)
  , (165, 18446744069414584321), (181, 4294967301), (182, 3), (261, 1), (341, 5), (373, 8)
  , (438, 1), (455, 1), (536, 1), (565, 2), (566, 4), (608, 1), (649, 1), (683, 2), (684, 4) ]

private def st_5 : SlabMem :=
  st_3.setWords
  [ (47, 38), (78, 6), (119, 8589934598), (124, 21474836480), (126, 3), (129, 4), (132, 6)
  , (133, 10), (159, 4294967296), (165, 4294967297), (181, 4294967302), (182, 4), (341, 6)
  , (566, 6), (640, 12884901888), (650, 1), (684, 8589934596), (685, 25769803776) ]

private def st_7 : SlabMem :=
  st_5.setWords
  [ (47, 42), (78, 9), (119, 12884901894), (124, 25769803776), (125, 4294967296), (126, 2)
  , (128, 8589934592), (129, 3), (131, 8589934592), (132, 4), (133, 12), (160, 2)
  , (166, 18446744069414584321), (181, 8589934599), (182, 3), (341, 7), (565, 8589934594)
  , (566, 4), (641, 6), (651, 1), (686, 8589934594), (687, 4) ]

private def st_9 : SlabMem :=
  st_7.setWords
  [ (47, 46), (78, 12), (119, 17179869190), (124, 30064771072), (126, 3), (129, 4), (132, 6)
  , (133, 14), (160, 12884901890), (166, 4294967297), (181, 8589934600), (182, 4), (341, 8)
  , (566, 6), (641, 38654705670), (652, 1), (687, 8589934596), (688, 25769803778) ]

private def st_11 : SlabMem :=
  st_9.setWords
  [ (47, 51), (73, 6), (78, 21), (119, 34359738374), (124, 34359738368), (125, 21474836489)
  , (126, 6), (128, 25769803776), (129, 7), (131, 42949672960), (132, 12), (133, 16)
  , (161, 21474836484), (167, 12884901889), (173, 34359738377), (181, 38654705675)
  , (182, 30064771078), (183, 7), (261, 4294967297), (341, 38654705674), (342, 11), (373, 1)
  , (374, 8), (375, 6), (550, 1), (551, 1), (557, 18446744073709551614), (565, 42949672961)
  , (566, 12), (567, 4294967296), (568, 12), (570, 68719476737), (605, 68719476737), (609, 1)
  , (610, 14), (642, 64424509452), (643, 81604378641), (653, 1), (654, 1), (655, 1), (656, 14)
  , (689, 42949672962), (690, 4294967308), (691, 4294967306), (692, 4294967308), (693, 16) ]

private def st_13 : SlabMem :=
  st_11.setWords
  [ (47, 56), (78, 30), (119, 51539607558), (124, 42949672960), (125, 30064771083), (126, 8)
  , (128, 34359738368), (129, 9), (131, 60129542144), (132, 16), (133, 20), (162, 38654705672)
  , (168, 12884901889), (174, 42949672971), (181, 51539607566), (182, 38654705672), (183, 9)
  , (341, 51539607565), (342, 14), (565, 60129542145), (566, 16), (568, 16)
  , (570, 85899345921), (605, 85899345921), (644, 103079215125), (645, 120259084314), (657, 1)
  , (658, 1), (659, 1), (660, 14), (693, 8589934608), (694, 68719476750), (695, 60129542145)
  , (696, 68719476737), (697, 85899345921) ]

private def st_14 : SlabMem :=
  st_13.setWords
  [ (47, 57), (90, 20), (110, 70692), (111, 70800), (112, 70936), (113, 71000)
  , (120, 4294967313), (121, 73014444040), (122, 34359738368), (124, 42949672963)
  , (845, 8589934592), (846, 17179869190), (847, 47244640264), (848, 73014444046)
  , (854, 1152921504606846976), (855, 128), (856, 8388608), (857, 274877906944)
  , (858, 1073741825), (859, 35184372088833), (860, 1073774592), (861, 35184372121600)
  , (871, 1), (872, 2), (873, 8), (874, 4), (875, 15), (876, 14), (877, 14), (878, 12)
  , (905, 34359738369), (906, 77309411329), (907, 94489280513), (908, 85899345921), (909, 2)
  , (910, 8589934596), (911, 25769803776), (912, 8589934594), (913, 8589934596)
  , (914, 25769803778), (1109, 8589934592), (1110, 25769803780), (1111, 47244640264)
  , (1112, 73014444046), (1118, 1152921504606846976), (1119, 128), (1120, 274877906944)
  , (1121, 8388608), (1122, 1073741825), (1123, 35184372088833), (1124, 1073774592)
  , (1125, 35184372121600), (1135, 1), (1136, 2), (1137, 4), (1138, 8), (1139, 15), (1140, 14)
  , (1141, 14), (1142, 12), (1169, 4294967296), (1170, 8589934595), (1171, 21474836484)
  , (1172, 30064771078) ]

private def st_15 : SlabMem :=
  st_14.setWords
  [ (90, 26), (120, 17), (122, 12884901888), (785, 85899345920), (786, 8589934614)
  , (787, 47244640264), (788, 73014444046), (794, 1152921504606846976), (795, 2199023255552)
  , (796, 72057594037927936), (797, 128), (798, 1073741825), (799, 35184372088833)
  , (800, 1073774592), (801, 35184372121600), (811, 1), (812, 4), (813, 4), (814, 2)
  , (815, 15), (816, 14), (817, 14), (818, 12), (915, 60129542145), (916, 68719476737)
  , (917, 85899345921), (1109, 94489280532), (1110, 25769803800), (1118, 2199023255552)
  , (1119, 72057594037927936), (1120, 8388608), (1135, 4), (1136, 4), (1137, 8)
  , (1170, 8589934594), (1187, 3), (1197, 4294967297), (1205, 18) ]

private def st_16 : SlabMem :=
  st_15.setWords [ (47, 58), (110, 70676), (111, 70768), (112, 70904) ]

private def st_17 : SlabMem :=
  st_16.setWords
  [ (90, 32), (120, 4294967313), (845, 111669149696), (846, 85899345948), (855, 2048)
  , (856, 67108864), (857, 2199023255552), (873, 2), (918, 42949672961), (919, 51539607553)
  , (920, 68719476737), (1109, 120259084314), (1110, 25769803806), (1118, 2048)
  , (1119, 67108864), (1120, 72057594037927936), (1135, 2), (1136, 2), (1137, 12), (1197, 0) ]

private def st_18 : SlabMem :=
  st_17.setWords [ (47, 59), (110, 70668), (111, 70752), (112, 70888), (124, 42949672961) ]

private def st_19 : SlabMem :=
  st_18.setWords
  [ (90, 35), (120, 17), (121, 73014444038), (122, 4294967296), (785, 111669149696)
  , (786, 34359738396), (787, 60129542155), (795, 2048), (796, 67108864), (797, 1073741825)
  , (798, 35184372088833), (799, 1073774592), (812, 2), (813, 2), (814, 15), (815, 14)
  , (921, 8589934594), (922, 6), (1109, 120259084320), (1118, 35184372121600), (1135, 4) ]

private def st_20 : SlabMem :=
  st_19.setWords [ (47, 60), (110, 70664), (111, 70744), (112, 70880) ]

private def st_21 : SlabMem :=
  st_20.setWords
  [ (90, 38), (120, 4294967313), (121, 73014444036), (846, 47244640264), (856, 1073741825)
  , (857, 35184372088833), (873, 15), (874, 14), (922, 8589934598), (923, 17179869186)
  , (1109, 120259084323), (1118, 1073774592), (1135, 2), (1187, 2) ]

private def st_22 : SlabMem :=
  st_21.setWords [ (47, 61), (110, 70660), (111, 70736), (112, 70872) ]

private def st_23 : SlabMem :=
  st_22.setWords
  [ (90, 41), (120, 17), (121, 73014444034), (785, 34359738368), (795, 1073741825), (812, 15)
  , (924, 2), (925, 6), (1109, 120259084326), (1118, 35184372088833), (1187, 1) ]

private def st_24 : SlabMem :=
  st_23.setWords [ (47, 62), (110, 70656), (111, 70728), (112, 70864) ]

private def st_25 : SlabMem :=
  st_24.setWords
  [ (90, 44), (120, 4294967313), (121, 73014444032), (925, 8589934598), (926, 17179869184)
  , (1109, 120259084329), (1118, 1073741825), (1135, 1), (1187, 0) ]

private theorem chk_g0 : stepCheck f39 [] 4000 [65832] st_2 [1] st_3 = true := by t_kernel_rfl
private theorem chk_g1 : stepCheck f39 [] 4000 [65832] st_3 [1] st_5 = true := by t_kernel_rfl
private theorem chk_g2 : stepCheck f39 [] 4000 [65832] st_5 [1] st_7 = true := by t_kernel_rfl
private theorem chk_g3 : stepCheck f39 [] 4000 [65832] st_7 [1] st_9 = true := by t_kernel_rfl
private theorem chk_g4 : stepCheck f39 [] 6000 [65832] st_9 [1] st_11 = true := by t_kernel_rfl
private theorem chk_g5 : stepCheck f39 [] 6000 [65832] st_11 [1] st_13 = true := by t_kernel_rfl
private theorem chk_a0 : stepCheck f25 [] 3000 [65832, 22] st_14 [1] st_15 = true := by t_kernel_rfl
private theorem chk_a1 : stepCheck f25 [] 3000 [65832, 18] st_16 [1] st_17 = true := by t_kernel_rfl
private theorem chk_a2 : stepCheck f25 [] 3000 [65832, 14] st_18 [1] st_19 = true := by t_kernel_rfl
private theorem chk_a3 : stepCheck f25 [] 3000 [65832, 12] st_20 [1] st_21 = true := by t_kernel_rfl
private theorem chk_a4 : stepCheck f25 [] 3000 [65832, 10] st_22 [1] st_23 = true := by t_kernel_rfl
private theorem chk_a5 : stepCheck f25 [] 3000 [65832, 8] st_24 [1] st_25 = true := by t_kernel_rfl

private def aigHints : List CallHint :=
  [ ⟨"ar_do_gate", [i64], [.bool], [65832], st_2, [1], st_3⟩
  , ⟨"ar_do_gate", [i64], [.bool], [65832], st_3, [1], st_5⟩
  , ⟨"ar_do_gate", [i64], [.bool], [65832], st_5, [1], st_7⟩
  , ⟨"ar_do_gate", [i64], [.bool], [65832], st_7, [1], st_9⟩
  , ⟨"ar_do_gate", [i64], [.bool], [65832], st_9, [1], st_11⟩
  , ⟨"ar_do_gate", [i64], [.bool], [65832], st_11, [1], st_13⟩
  , ⟨"ar_apply", [i64, i32], [.bool], [65832, 22], st_14, [1], st_15⟩
  , ⟨"ar_apply", [i64, i32], [.bool], [65832, 18], st_16, [1], st_17⟩
  , ⟨"ar_apply", [i64, i32], [.bool], [65832, 14], st_18, [1], st_19⟩
  , ⟨"ar_apply", [i64, i32], [.bool], [65832, 12], st_20, [1], st_21⟩
  , ⟨"ar_apply", [i64, i32], [.bool], [65832, 10], st_22, [1], st_23⟩
  , ⟨"ar_apply", [i64, i32], [.bool], [65832, 8], st_24, [1], st_25⟩ ]

private theorem chk_check_aig :
    stepCheck f42 aigHints 4000 [65832, 65584, 248] st_1 [1] st_25 = true := by t_kernel_rfl

private def mainHints : List CallHint :=
  [ ⟨"arisca_check_aig", [i64, i64, i64], [.bool], [65832, 65584, 248], st_1, [1], st_25⟩ ]

private theorem chk_check_main :
    stepCheck f43 mainHints 2000 [65832, 65536, 48, 65584, 248] st_0 [1] st_25 = true := by
  t_kernel_rfl

private def bytesHints : List CallHint :=
  [ ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool],
      [65832, 65536, 48, 65584, 248], st_0, [1], st_25⟩ ]

private theorem chk_check_bytes :
    stepCheck f44 bytesHints 8000 [0x10000, 48, 0x10030, 248, 0x10128, 16000]
      nvMul2Slab [20] st_25 = true := by t_kernel_rfl

private theorem chk_ro_preserved :
    (WTree.getBytes st_25.tree 0 296 == nvMul2AigBytes ++ nvMul2ArtBytes) = true := by
  t_kernel_rfl

private theorem nvMul2_slabRuns :
    SlabRuns "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      [0x10000, 48, 0x10030, 248, 0x10128, 16000] nvMul2Slab [20] st_25 := by
  have hg0 := SlabRuns.of_stepCheck (f := "ar_do_gate") rfl rfl rfl (fun _ h => by cases h) chk_g0
  have hg1 := SlabRuns.of_stepCheck (f := "ar_do_gate") rfl rfl rfl (fun _ h => by cases h) chk_g1
  have hg2 := SlabRuns.of_stepCheck (f := "ar_do_gate") rfl rfl rfl (fun _ h => by cases h) chk_g2
  have hg3 := SlabRuns.of_stepCheck (f := "ar_do_gate") rfl rfl rfl (fun _ h => by cases h) chk_g3
  have hg4 := SlabRuns.of_stepCheck (f := "ar_do_gate") rfl rfl rfl (fun _ h => by cases h) chk_g4
  have hg5 := SlabRuns.of_stepCheck (f := "ar_do_gate") rfl rfl rfl (fun _ h => by cases h) chk_g5
  have ha0 := SlabRuns.of_stepCheck (f := "ar_apply") rfl rfl rfl (fun _ h => by cases h) chk_a0
  have ha1 := SlabRuns.of_stepCheck (f := "ar_apply") rfl rfl rfl (fun _ h => by cases h) chk_a1
  have ha2 := SlabRuns.of_stepCheck (f := "ar_apply") rfl rfl rfl (fun _ h => by cases h) chk_a2
  have ha3 := SlabRuns.of_stepCheck (f := "ar_apply") rfl rfl rfl (fun _ h => by cases h) chk_a3
  have ha4 := SlabRuns.of_stepCheck (f := "ar_apply") rfl rfl rfl (fun _ h => by cases h) chk_a4
  have ha5 := SlabRuns.of_stepCheck (f := "ar_apply") rfl rfl rfl (fun _ h => by cases h) chk_a5
  have hAigHints : ∀ h ∈ aigHints, SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post := by
    intro h hh
    simp only [aigHints, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
    · exact ha4
    · exact ha5
  have hAig := SlabRuns.of_stepCheck (f := "arisca_check_aig") rfl rfl rfl hAigHints chk_check_aig
  have hMainHints : ∀ h ∈ mainHints, SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post := by
    intro h hh
    simp only [mainHints, List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh; exact hAig
  have hMain := SlabRuns.of_stepCheck (f := "ar_check_main") rfl rfl rfl hMainHints chk_check_main
  have hBytesHints : ∀ h ∈ bytesHints, SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post := by
    intro h hh
    simp only [bytesHints, List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh; exact hMain
  exact SlabRuns.of_stepCheck (f := "arisca_check_bytes") rfl rfl rfl hBytesHints chk_check_bytes

/-- Genuine unconditional accepting (`20#64` = `AR_ACCEPT`) machine-code execution witness for
compiled `"arisca_check_bytes"` on the concrete `2x2` unsigned multiplier (`nvMul2AigBytes` +
`nvMul2ArtBytes`, `spec = 0`), over ANY host embedding `cert.code`. -/
public theorem arisca_check_bytes_accept_mul2_abi (A : BenchAbi) [PostPairOk A.T]
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = nvMul2AigPtr) (h1 : A.argAt 1 s = nvMul2AigLen)
    (h2 : A.argAt 2 s = nvMul2ArtPtr) (h3 : A.argAt 3 s = nvMul2ArtLen)
    (h4 : A.argAt 4 s = nvMul2WorkPtr) (h5 : A.argAt 5 s = nvMul2WorkCap)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (nvMul2Payload.At nvMul2AigPtr) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.retGpr (A.T.mach.data st) = 20#64 ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (bytes nvMul2AigPtr nvMul2AigBytes ⋆ bytes nvMul2ArtPtr nvMul2ArtBytes ⋆
            region nvMul2WorkPtr nvMul2WorkCap.toNat) ⋆
          A.exitFrame s (cert.bound "arisca_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  have hrel0 : nvMul2Slab.Rel (nvMul2Payload.At nvMul2AigPtr) := by
    have h := slabMem_rel_setBytes2 0x10000 nvMul2AigBytes nvMul2ArtBytes 16000
      (by decide) (by rw [nvMul2AigBytes_length, nvMul2ArtBytes_length]; decide)
    rw [nvMul2AigBytes_length, nvMul2ArtBytes_length] at h
    exact h
  exact arisca_slab_entry_eventually_abi A cert hleg hh k₀ hc hu
    nvMul2AigBytes nvMul2ArtBytes 16000
    nvMul2AigPtr nvMul2AigLen nvMul2ArtPtr nvMul2ArtLen nvMul2WorkPtr nvMul2WorkCap
    nvMul2Slab st_25 20 hrel0 nvMul2_slabRuns
    (by rw [nvMul2AigBytes_length, nvMul2ArtBytes_length]; rfl)
    (by rw [nvMul2AigBytes_length, nvMul2ArtBytes_length]; exact chk_ro_preserved)
    rfl
    (by rw [nvMul2AigBytes_length]; rfl)
    (by rw [nvMul2ArtBytes_length]; rfl)
    s ra R h0 h1 h2 h3 h4 h5 hsp hmem

end LeanQbe.T.Examples.Arisca.Proofs.FullNv
