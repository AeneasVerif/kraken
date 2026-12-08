module

public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbeTest.T.LcnfC0CertCommon
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# Shared AAPCS64 Arm64 Slab-Memory Helpers for `LcnfC0` Machine Execution Tests

Disjointness, initial stack-frame, and register/ABI framing lemmas shared between
`LcnfC0FullCertArm64Test` and `LcnfC0LinkedArm64Test`. Imports Arm64 modules only.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LcnfC0SlabArm64Common

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Arm64 Kraken
open LeanQbe.T.LeanLCNF.Runtime.Spec

export LeanQbeTest.T.LcnfC0CertCommon (nvBnRtWf_ok nvBnNatA_rep_ok nvBnNatB_rep_ok)

theorem mem_At_disjoint_armInitMem {base : BitVec 64} {bs : List UInt8}
    {n b : Nat} (hbase : 0x1000 ≤ base.toNat) (hfit : base.toNat + n < 2 ^ 64)
    (hlen : bs.length = n) (hb : b ≤ 2048) :
    (bs.At base).inter (armInitMem b []) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro k
  rw [inter_eq, mem_inter_iff]
  rintro ⟨h1, h2⟩
  rw [mem_At_iff] at h1
  rw [armInitMem, armInitMemAt, mem_At_iff] at h2
  rcases h1 with ⟨i, hi, rfl⟩
  rcases h2 with ⟨j, hj, heq⟩
  rw [hlen] at hi
  simp only [List.length_append, List.length_nil, Nat.add_zero, stackZeros_length] at hj
  have hL : (base + BitVec.ofNat 64 i).toNat ≥ 0x1000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hR : ((0x1000#64 - BitVec.ofNat 64 b) + BitVec.ofNat 64 j).toNat < 0x1000 := by
    have hsp : (0x1000#64 : BitVec 64).toNat = 0x1000 := by decide
    have hsub : (0x1000#64 - BitVec.ofNat 64 b).toNat = 0x1000 - b := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [heq] at hL
  omega

theorem armInitMem_empty_entry {b : Nat} (hb : b ≤ 2048) :
    region (0x1000#64 - BitVec.ofNat 64 b) b (armInitMem b []) := by
  have hm := armInitMem_entry b [] hb (by decide)
  have hnil : ([].At 0x1000#64 : Mem 64) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [mem_At_iff] at hk
    rcases hk with ⟨_, hi, _⟩
    simp at hi
  rw [hnil, eq_empty_eq_emp, emp_sep, sep_emp] at hm
  dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds] at hm
  simp only [region_zero, sep_emp] at hm
  exact hm

theorem slab_machine_dmem_entry {as : List Ty} {mem : Mem 64} (b : Nat)
    (hb : b ≤ 2048) (hdisj : mem.inter (armInitMem b []) = ∅) (args : Tup Val as) :
    ((mem.union (armInitState b [] args).dmem) =⋆
      Eq mem ⋆
      region ((armInitState b [] args).regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆
      emp) := by
  have hsp : (armInitState (as := as) b [] args).regs.SP.toBitVec = 0x1000#64 :=
    armInit.get_sp b [] args
  have hdmem : (armInitState (as := as) b [] args).dmem = armInitMem b [] := rfl
  rw [hsp, hdmem, sep_emp]
  exact sep_iff.mpr ⟨_, _, rfl, hdisj, rfl, armInitMem_empty_entry hb⟩

theorem slab_machine_argsIn {as : List Ty} (mem : Mem 64) (b : Nat) (args : Tup Val as)
    (hassign : (armTarget.toIsa.assignArgs as).isSome = true) :
    armTarget.ArgsIn args { armInitState b [] args with
      dmem := mem.union (armInitState b [] args).dmem } :=
  armInit.argsIn b [] args hassign

theorem slab_machine_x30_ok {as : List Ty} (mem : Mem 64) (b : Nat) (args : Tup Val as) :
    { armInitState b [] args with
      dmem := mem.union (armInitState b [] args).dmem }.regs.X30 = (0x1234 : Int64).toUInt64 :=
  UInt64.toBitVec_inj.mp (armInit.raReg b [] args)

theorem slab_machine_sp_ok {as : List Ty} (mem : Mem 64) (b : Nat) (args : Tup Val as) :
    { armInitState b [] args with
      dmem := mem.union (armInitState b [] args).dmem }.regs.SP.toNat % 16 = 0 := by
  have hsp : (armInitState (as := as) b [] args).regs.SP.toBitVec = 0x1000#64 :=
    armInit.get_sp b [] args
  change (armInitState (as := as) b [] args).regs.SP.toBitVec.toNat % 16 = 0
  rw [hsp]
  decide

theorem nvBnMem_disjoint_armInitMem {b : Nat} (hb : b ≤ 2048) :
    nvBnMem.inter (armInitMem b []) = ∅ := by
  have hlen : (nvBnRtBytes ++ nvBnHeapBytes).length = 34392 := by
    simp only [List.length_append, nvBnRtBytes, nvBnHeapBytes, nvBnObjBytes, bytes64_length,
      List.length_cons, List.length_nil, List.length_replicate, nvBnHdrWords, nvBnRtState,
      nvBnWorkCap, nvBnRem, nvBnScrCap, nvBnScrLimbs, rtExtraSlots, rtGlobalSlots,
      nvBnNatA, nvBnNatB, nvBnIntNegA, nvBnIntPosB]
    decide
  exact mem_At_disjoint_armInitMem (by decide) (by decide) hlen hb

theorem nvDagMem_disjoint_armInitMem {b : Nat} (hb : b ≤ 2048) :
    nvDagMem.inter (armInitMem b []) = ∅ := by
  have hlen : (nvRtBytes ++ nvDagBytes).length = 33912 := by
    simp only [List.length_append, nvRtBytes, nvDagBytes, nvObjABytes, nvObjBBytes, nvObjCBytes,
      nvObjPBytes, nvObjUBytes, bytes64_length, List.length_cons, List.length_nil,
      List.length_replicate, nvHdrWords, nvRtState, initRtC0State, nvWorkCap, nvRem,
      rtExtraSlots, rtGlobalSlots, rtNumClasses, nvObjA, nvObjB, nvObjC, nvObjP, nvObjU]
  exact mem_At_disjoint_armInitMem (by decide) (by decide) hlen hb


#assert_std3 armInitMem_empty_entry
#assert_std3 slab_machine_dmem_entry
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``slab_machine_argsIn, ``slab_machine_x30_ok, ``slab_machine_sp_ok,
  ``mem_At_disjoint_armInitMem, ``nvBnMem_disjoint_armInitMem, ``nvDagMem_disjoint_armInitMem]

end LeanQbeTest.T.LcnfC0SlabArm64Common
