module

public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbeTest.T.LcnfC0CertCommon
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# Shared SysV x64 Slab-Memory Helpers for `LcnfC0` Machine Execution Tests

Disjointness, initial stack-frame, and register/ABI framing lemmas shared between
`LcnfC0FullCertTest` and `LcnfC0LinkedX64Test`. Imports x86-64 modules only.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LcnfC0SlabX64Common

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.Amd64 Kraken
open LeanQbe.T.LeanLCNF.Runtime.Spec

export LeanQbeTest.T.LcnfC0CertCommon (nvBnRtWf_ok nvBnNatA_rep_ok nvBnNatB_rep_ok)

theorem mem_At_disjoint_x64InitMem {base : BitVec 64} {bs : List UInt8}
    {n b : Nat} (hbase : 0x1000 ≤ base.toNat) (hfit : base.toNat + n < 2 ^ 64)
    (hlen : bs.length = n) (hb : b ≤ 2048) :
    (bs.At base).inter (x64InitMem b 0x1234 []) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro k
  rw [inter_eq, mem_inter_iff]
  rintro ⟨h1, h2⟩
  rw [mem_At_iff] at h1
  rw [x64InitMem, x64InitMemAt, mem_At_iff] at h2
  rcases h1 with ⟨i, hi, rfl⟩
  rcases h2 with ⟨j, hj, heq⟩
  rw [hlen] at hi
  simp only [List.length_append, List.length_nil, Nat.add_zero, stackZeros_length,
    Int.toBytes_length] at hj
  have hL : (base + BitVec.ofNat 64 i).toNat ≥ 0x1000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hR : ((0x0ff8#64 - BitVec.ofNat 64 b) + BitVec.ofNat 64 j).toNat < 0x1000 := by
    have hsp : (0x0ff8#64 : BitVec 64).toNat = 0x0ff8 := by decide
    have hsub : (0x0ff8#64 - BitVec.ofNat 64 b).toNat = 0x0ff8 - b := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [heq] at hL
  omega

theorem x64InitMem_empty_entry {b : Nat} (hb : b ≤ 2048) :
    (region (0x0ff8#64 - BitVec.ofNat 64 b) b ⋆ cell64 0x0ff8#64 0x1234#64)
      (x64InitMem b 0x1234 []) := by
  have hm := x64InitMem_entry b 0x1234 [] hb (by decide)
  have hnil : ([].At 0x1000#64 : Mem 64) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [mem_At_iff] at hk
    rcases hk with ⟨_, hi, _⟩
    simp at hi
  rw [hnil, eq_empty_eq_emp, emp_sep, sep_emp] at hm
  exact hm

theorem slab_machine_dmem_entry {as : List Ty} {mem : Mem 64} (b : Nat)
    (hb : b ≤ 2048) (hdisj : mem.inter (x64InitMem b 0x1234 []) = ∅) (args : Tup Val as) :
    ((mem.union (x64InitState b [] args).dmem) =⋆
      Eq mem ⋆
      (region ((x64InitState b [] args).regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 ((x64InitState b [] args).regs.get64 .rsp) (0x1234#64)) ⋆
      emp) := by
  have hsp : (x64InitState (as := as) b [] args).regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp b [] args
  have hdmem : (x64InitState (as := as) b [] args).dmem = x64InitMem b 0x1234 [] := rfl
  rw [hsp, hdmem, sep_emp]
  exact sep_iff.mpr ⟨_, _, rfl, hdisj, rfl, x64InitMem_empty_entry hb⟩

theorem slab_machine_argsIn {as : List Ty} (mem : Mem 64) (b : Nat) (args : Tup Val as)
    (hassign : (x64Target.toIsa.assignArgs as).isSome = true) :
    x64Target.ArgsIn args { x64InitState b [] args with
      dmem := mem.union (x64InitState b [] args).dmem } :=
  x64Init.argsIn b [] args hassign

theorem slab_machine_rsp_ok {as : List Ty} (mem : Mem 64) (b : Nat) (args : Tup Val as) :
    (({ x64InitState b [] args with
        dmem := mem.union (x64InitState b [] args).dmem }.regs.get64 .rsp + 8#64).toNat %
      16 = 0) := by
  have hsp : (x64InitState (as := as) b [] args).regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp b [] args
  change ((x64InitState (as := as) b [] args).regs.get64 .rsp + 8#64).toNat % 16 = 0
  rw [hsp]
  decide

theorem nvBnMem_disjoint_x64InitMem {b : Nat} (hb : b ≤ 2048) :
    nvBnMem.inter (x64InitMem b 0x1234 []) = ∅ := by
  have hlen : (nvBnRtBytes ++ nvBnHeapBytes).length = 34392 := by
    simp only [List.length_append, nvBnRtBytes, nvBnHeapBytes, nvBnObjBytes, bytes64_length,
      List.length_cons, List.length_nil, List.length_replicate, nvBnHdrWords, nvBnRtState,
      nvBnWorkCap, nvBnRem, nvBnScrCap, nvBnScrLimbs, rtExtraSlots, rtGlobalSlots,
      nvBnNatA, nvBnNatB, nvBnIntNegA, nvBnIntPosB]
    decide
  exact mem_At_disjoint_x64InitMem (by decide) (by decide) hlen hb

theorem nvDagMem_disjoint_x64InitMem {b : Nat} (hb : b ≤ 2048) :
    nvDagMem.inter (x64InitMem b 0x1234 []) = ∅ := by
  have hlen : (nvRtBytes ++ nvDagBytes).length = 33912 := by
    simp only [List.length_append, nvRtBytes, nvDagBytes, nvObjABytes, nvObjBBytes, nvObjCBytes,
      nvObjPBytes, nvObjUBytes, bytes64_length, List.length_cons, List.length_nil,
      List.length_replicate, nvHdrWords, nvRtState, initRtC0State, nvWorkCap, nvRem,
      rtExtraSlots, rtGlobalSlots, rtNumClasses, nvObjA, nvObjB, nvObjC, nvObjP, nvObjU]
  exact mem_At_disjoint_x64InitMem (by decide) (by decide) hlen hb


#assert_std3 x64InitMem_empty_entry
#assert_std3 slab_machine_dmem_entry
#assert_std3 slab_machine_argsIn
#assert_std3 slab_machine_rsp_ok
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``mem_At_disjoint_x64InitMem, ``nvBnMem_disjoint_x64InitMem, ``nvDagMem_disjoint_x64InitMem]

end LeanQbeTest.T.LcnfC0SlabX64Common
