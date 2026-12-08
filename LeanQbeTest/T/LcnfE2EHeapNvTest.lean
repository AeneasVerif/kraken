module

import LeanQbe.T.LeanLCNF.Sem.E2E
import LeanQbe.T.LeanLCNF.Sem.Tactic
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.LeanLCNF.LcnfC0Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.Bootstrap0.Splice0
import LeanQbe.T.FlatInterp
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainCertScc
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbeTest.T.LcnfC0SlabX64Common
meta import Lean
meta import LeanQbe.T.LeanLCNF.BasicElab
meta import LeanQbe.T.LeanLCNF.C0ExternElab
meta import LeanQbe.T.LeanLCNF.Lower1
meta import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Bootstrap0.Splice0
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
meta import LeanQbe.T.MainCertScc
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.LcnfC0SlabX64Common

/-!
# End-to-End `LeanLCNF` Heap-Allocating Non-Vacuity Suite (`LcnfE2EHeapNvTest`)

Proves concrete non-vacuous end-to-end `LeanLCNF → LeanQbe` compilation and execution theorems
(`<= std3` axioms, `0` sorry, `0` warnings) on real `lcnf_of_lean!`-extracted first-order Lean 4
data structures allocating, traversing, and Perceus-deallocating heap objects:

1. **Recursive `List Nat` construction + fold/sum + Perceus RC deallocation** (`mkListLoop`,
   `listSumLoop`, `listBuildSumFree`).
2. **Recursive binary `NvTree` construction + two-branch fold/sum + Perceus RC deallocation**
   (`mkTree`, `treeSum`, `treeBuildSumFree`).
3. **`Array Nat` & `ByteArray` heap allocation + loop traversal + Perceus RC deallocation**
   (`arrSumLoop`, `arrBuildAndSum`, `baChecksumLoop`, `baBuildAndChecksum`).
4. **Big-`Nat` (`≥ 2^63`) once-cell literal & multi-limb heap arithmetic**
   (`bigNatOnceMod`, `bigNatMul`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfE2EHeapNvTest

open Std Std.ExtHashMap Kraken
open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbeTest.T.Common.AxiomAudit
open LeanQbeTest.T.LcnfC0SlabX64Common

/-! ## 0. Architecture Isolation Audit -/

#eval show Lean.CoreM Unit from do
  checkNoForbiddenMods "LcnfE2EHeapNvTest" (← Lean.getEnv).allImportedModuleNames
    isForbiddenArmMod

/-! ## 1. Concrete Empty-Heap Runtime Fixture & Ranked `DecColdRel` Zero-Leak Lemma -/

/-- Empty-heap `HState` backed by `nvBnRtState` (`256B` bump arena, `8`-slot DFS worklist,
`32`-limb BigNum scratch buffer, `objs = []`). -/
def nvEmptyState : HState :=
  { st := nvBnRtState, objs := [], scr := nvBnScr, scrLimbs := nvBnScrLimbs }

/-- Concrete `34,264`-byte `Mem 64` image at `nvBnRtBase` (`0x100000#64`) with `0` initial heap
objects. -/
def nvEmptyMem : Mem 64 := nvBnRtBytes.At nvBnRtBase

theorem nvEmptyState_inv : HInv nvBnRtBase nvEmptyState := nvBnRtWf_ok

theorem nvEmptyState_heapClean : HeapClean nvBnRtBase nvEmptyState := by
  refine ⟨⟨nvEmptyState_inv, ?_, ?_, ?_, ?_⟩, List.nodup_nil⟩
  · intro _ ho; cases ho
  · intro _ ho; cases ho
  · decide
  · intro _ ho; cases ho

private theorem nvEmpty_sep_append {P Q : Mem 64 → Prop} {a : BitVec 64}
    {bs1 bs2 : List UInt8} {n1 n2 : Nat}
    (h1 : bs1.length = n1) (h2 : bs2.length = n2) (hfit : n1 + n2 ≤ 2 ^ 64)
    (hp : P (bs1.At a)) (hq : Q (bs2.At (a + BitVec.ofNat 64 n1))) :
    (P ⋆ Q) ((bs1 ++ bs2).At a) := by
  have hs := (congrFun (Mem.At_append_sep bs1 bs2 a (by omega)) ((bs1 ++ bs2).At a)).mp rfl
  exact sep_mono (fun _ h => h ▸ hp) (sep_mono_r (fun _ h => h ▸ (h1 ▸ hq)) hs)

private theorem nvEmptySmallPools_emp (n : Nat) :
    smallPoolsAt (List.replicate rtNumClasses 0#64) (fun _ => []) n = emp := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have heq : (List.replicate rtNumClasses 0#64).getD k 0#64 = 0#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    have hslot : smallPoolSlot k 0#64 [] = emp := by
      funext m
      unfold smallPoolSlot
      split <;> simp [smallFreeList]
    simp only [smallPoolsAt, ih, heq, hslot, sep_emp]

theorem nvEmptyRtBytes_length : nvBnRtBytes.length = 34264 := by
  simp only [nvBnRtBytes, List.length_append, bytes64_length, List.length_replicate,
    nvBnRtState, rtExtraSlots, rtGlobalSlots, rtNumClasses, nvBnHdrWords,
    nvBnWorkCap, nvBnRem, nvBnScrLimbs, nvBnScrCap, List.length_cons, List.length_nil]

theorem nvEmptyMem_ok : nvEmptyState.mem nvBnRtBase nvEmptyMem := by
  let b0 := bytes64 nvBnRtState.extraArgs
  let b1 := bytes64 nvBnRtState.globals
  let b2 := bytes64 nvBnRtState.freeList
  let b3 := bytes64 (nvBnHdrWords nvBnRtState.hdr)
  let bMeta := bytes64 [nvBnScr, BitVec.ofNat 64 nvBnScrCap]
  let b4 := bytes64 nvBnRtState.workBuf
  let b5 := List.replicate nvBnRem (0 : UInt8)
  let b6 := bytes64 nvBnScrLimbs
  have hl0 : b0.length = 256 := by
    dsimp only [b0]; rw [bytes64_length, nvBnRtState.extraLen]; decide
  have hl1 : b1.length = 32768 := by
    dsimp only [b1]; rw [bytes64_length, nvBnRtState.globalsLen]; decide
  have hl2 : b2.length = 512 := by
    dsimp only [b2]; rw [bytes64_length, nvBnRtState.freeListLen]; decide
  have hl3 : b3.length = 136 := by dsimp only [b3]; rw [bytes64_length]; decide
  have hlMeta : bMeta.length = 16 := by dsimp only [bMeta]; rw [bytes64_length]; decide
  have hl4 : b4.length = 64 := by
    dsimp only [b4]; rw [bytes64_length, nvBnRtState.workLen]; decide
  have hl5 : b5.length = 256 := List.length_replicate
  have hl6 : b6.length = 256 := by
    dsimp only [b6]
    rw [bytes64_length, show nvBnScrLimbs.length = 32 from List.length_replicate]
  have h0 : array64 nvBnRtBase nvBnRtState.extraArgs (b0.At nvBnRtBase) :=
    array64_bytes nvBnRtBase nvBnRtState.extraArgs (by rw [nvBnRtState.extraLen]; decide)
  have h1 : array64 (nvBnRtBase + BitVec.ofNat 64 rtGlobalsOff) nvBnRtState.globals
      (b1.At (nvBnRtBase + BitVec.ofNat 64 256)) :=
    array64_bytes _ nvBnRtState.globals (by rw [nvBnRtState.globalsLen]; decide)
  have h2 : array64 (nvBnRtBase + 33024#64) nvBnRtState.freeList
      (b2.At (nvBnRtBase + BitVec.ofNat 64 33024)) :=
    array64_bytes _ nvBnRtState.freeList (by rw [nvBnRtState.freeListLen]; decide)
  have h3 : LcnfC0Rt.At nvBnRtBase nvBnRtState.hdr
      (b3.At (nvBnRtBase + BitVec.ofNat 64 33536)) := by
    have ha := array64_bytes (nvBnRtBase + 33536#64) (nvBnHdrWords nvBnRtState.hdr) (by decide)
    unfold nvBnHdrWords at ha
    simp only [array64, cell64_eq_cell, sep_emp, BitVec.add_assoc] at ha
    unfold LcnfC0Rt.At
    exact sep_cast ha (by ac_rfl)
  have hMeta :
      (cell64 (nvBnRtBase + 33672#64) nvBnScr ⋆
        cell64 (nvBnRtBase + 33680#64) (BitVec.ofNat 64 nvBnScrLimbs.length))
      (bMeta.At (nvBnRtBase + BitVec.ofNat 64 33672)) := by
    have ha := array64_bytes (nvBnRtBase + 33672#64) [nvBnScr, BitVec.ofNat 64 nvBnScrCap]
      (by decide)
    rw [show nvBnScrLimbs.length = nvBnScrCap from List.length_replicate]
    simpa [array64, sep_emp, BitVec.add_assoc] using ha
  have h4 : array64 nvBnRtState.hdr.s_work nvBnRtState.workBuf
      (b4.At (nvBnRtBase + BitVec.ofNat 64 33688)) :=
    array64_bytes _ nvBnRtState.workBuf (by rw [nvBnRtState.workLen]; decide)
  have h5 : region nvBnRtState.hdr.s_cur nvBnRtState.rem
      (b5.At (nvBnRtBase + BitVec.ofNat 64 33752)) := by
    have hr : nvBnRtState.rem = nvBnRem := by decide
    rw [hr]
    exact ⟨b5, hl5, rfl⟩
  have h6 : array64 nvBnScr nvBnScrLimbs (b6.At (nvBnRtBase + BitVec.ofNat 64 34008)) :=
    array64_bytes _ nvBnScrLimbs
      (by rw [show nvBnScrLimbs.length = 32 from List.length_replicate]; decide)
  have h01 := nvEmpty_sep_append hl0 hl1 (by decide) h0 h1
  have h012 := nvEmpty_sep_append (by simp [hl0, hl1] : (b0 ++ b1).length = 33024)
    hl2 (by decide) h01 h2
  have h0123 := nvEmpty_sep_append (by simp [hl0, hl1, hl2] : ((b0 ++ b1) ++ b2).length = 33536)
    hl3 (by decide) h012 h3
  have h0123m := nvEmpty_sep_append
    (by simp [hl0, hl1, hl2, hl3] : (((b0 ++ b1) ++ b2) ++ b3).length = 33672)
    hlMeta (by decide) h0123 hMeta
  have h0123m4 := nvEmpty_sep_append
    (by simp [hl0, hl1, hl2, hl3, hlMeta] :
      ((((b0 ++ b1) ++ b2) ++ b3) ++ bMeta).length = 33688)
    hl4 (by decide) h0123m h4
  have h0123m45 := nvEmpty_sep_append
    (by simp [hl0, hl1, hl2, hl3, hlMeta, hl4] :
      (((((b0 ++ b1) ++ b2) ++ b3) ++ bMeta) ++ b4).length = 33752)
    hl5 (by decide) h0123m4 h5
  have hAll := nvEmpty_sep_append
    (by simp [hl0, hl1, hl2, hl3, hlMeta, hl4, hl5] :
      ((((((b0 ++ b1) ++ b2) ++ b3) ++ bMeta) ++ b4) ++ b5).length = 34008)
    hl6 (by decide) h0123m45 h6
  have hsm : smallPoolsAt nvBnRtState.freeList nvBnRtState.smallPools rtNumClasses = emp :=
    nvEmptySmallPools_emp rtNumClasses
  have hlg : largeFreeList nvBnRtState.hdr.s_large_free nvBnRtState.largeNodes = emp := by
    funext m'; simp [largeFreeList, largeSeg, nvBnRtState]
  dsimp only [HState.mem, nvEmptyState, lcnfHeap, bigNumRtInv, rtC0Inv]
  rw [sep_emp, hsm, hlg, sep_emp, sep_emp]
  exact sep_cast hAll (by ac_rfl)

theorem nvEmptyMem_disjoint_x64InitMem {b : Nat} (hb : b ≤ 2048) :
    nvEmptyMem.inter (x64InitMem b 0x1234 []) = ∅ :=
  mem_At_disjoint_x64InitMem (by decide) (by decide) nvEmptyRtBytes_length hb

private theorem foldl_refs_mono (a : BitVec 64) :
    ∀ (xs : List LcnfObj) (acc : Nat),
      acc ≤ xs.foldl (fun k p => if p.rc = 0#32 then k else k + p.childFields.count a) acc
  | [], acc => Nat.le_refl acc
  | p :: ps, acc => by
    simp only [List.foldl_cons]
    split
    · exact foldl_refs_mono a ps acc
    · exact Nat.le_trans (Nat.le_add_right acc _) (foldl_refs_mono a ps _)

private theorem foldl_refs_pos_of_mem {a : BitVec 64} :
    ∀ (xs : List LcnfObj) (acc : Nat),
      (∀ q ∈ xs, q.rc ≠ 0#32) →
      ∀ p ∈ xs, a ∈ p.childFields →
        acc + 1 ≤ xs.foldl (fun k q => if q.rc = 0#32 then k else k + q.childFields.count a) acc
  | [], _, _, _, hp, _ => nomatch hp
  | q :: qs, acc, hnz, p, hp, ha => by
    have hqnz : q.rc ≠ 0#32 := hnz q List.mem_cons_self
    simp only [List.foldl_cons, ite_eq_right hqnz]
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hcnt : 1 ≤ p.childFields.count a := List.count_pos_iff.mpr ha
      exact Nat.le_trans (by omega) (foldl_refs_mono a qs _)
    · have ih := foldl_refs_pos_of_mem qs (acc + q.childFields.count a)
        (fun x hx => hnz x (List.mem_cons_of_mem _ hx)) p hp' ha
      omega

/-- Ranked Perceus `lcnf_dec_ref_cold` complete-deallocation theorem:
if every object in `objs` has `rc = 1#32` and either equals `root` or is a child of a lower-ranked
object in `objs`, then `DecColdRel root objs objs'` proves **`objs' = []`** (zero live objects). -/
theorem decColdRel_ranked_nil {root : BitVec 64} {objs objs' : List LcnfObj}
    (rank : BitVec 64 → Nat)
    (hrc1 : ∀ o ∈ objs, o.rc = 1#32)
    (hparent : ∀ o ∈ objs, o.addr ≠ root →
      ∃ p ∈ objs, o.addr ∈ p.childFields ∧ rank p.addr < rank o.addr)
    (hrel : DecColdRel root objs objs') :
    objs' = [] := by
  have habsent : ∀ (r : Nat), ∀ o ∈ objs, rank o.addr = r → ∀ o' ∈ objs', o'.addr ≠ o.addr := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro o ho hr o' ho' heq
      by_cases hroot : o.addr = root
      · exact (hrel.2.2.2.2.1 o' ho').2.1 (heq.trans hroot)
      · obtain ⟨p, hp, hchild, hlt⟩ := hparent o ho hroot
        have hp_abs : ∀ p' ∈ objs', p'.addr ≠ p.addr := ih (rank p.addr) (hr ▸ hlt) p hp rfl
        have hp_not_in : (objs'.map LcnfObj.addr).contains p.addr = false := by
          cases hc : (objs'.map LcnfObj.addr).contains p.addr
          · rfl
          · exfalso
            obtain ⟨a, haMem, haEq⟩ := List.contains_iff_exists_mem_beq.mp hc
            obtain ⟨p', hp'Mem, rfl⟩ := List.mem_map.mp haMem
            exact hp_abs p' hp'Mem (beq_iff_eq.mp haEq).symm
        have hp_freed : p ∈ freedObjs objs objs' :=
          List.mem_filter.mpr ⟨hp, by
            change (!(objs'.map LcnfObj.addr).contains p.addr) = true
            rw [hp_not_in]; rfl⟩
        have hfnz : ∀ q ∈ freedObjs objs objs', q.rc ≠ 0#32 := by
          intro q hq
          have hqMem : q ∈ objs := (List.mem_filter.mp hq).1
          rw [hrc1 q hqMem]; decide
        have hrefs_pos : 1 ≤ nonPersistRefs (freedObjs objs objs') o.addr :=
          foldl_refs_pos_of_mem (freedObjs objs objs') 0 hfnz p hp_freed hchild
        obtain ⟨o0, ho0, _, _, _, _, _, _, _, _, _, _, _, _, hrc_disj⟩ :=
          (hrel.2.2.2.2.1 o' ho').2.2
        have ho0_rc1 : o0.rc = 1#32 := hrc1 o0 ho0
        have ho'_pos : 1 ≤ o'.rc.toNat := by
          rcases hrc_disj with ⟨hz, _⟩ | ⟨_, hpos, _⟩
          · rw [ho0_rc1] at hz; cases hz
          · cases htn : o'.rc.toNat with
            | zero =>
              have hz : o'.rc = 0#32 := BitVec.eq_of_toNat_eq (by simpa using htn)
              rw [hz] at hpos; revert hpos; decide
            | succ k => omega
        have ho_pos : 0 < o.rc.toInt := by rw [hrc1 o ho]; decide
        have hdrop := (hrel.2.2.2.2.2.2.2.2 o ho ho_pos).1 o' ho' heq
        have ho_toNat : o.rc.toNat = 1 := by rw [hrc1 o ho]; rfl
        omega
  cases objs' with
  | nil => rfl
  | cons o' rest =>
    obtain ⟨o, ho, hoa, _⟩ := (hrel.2.2.2.2.1 o' List.mem_cons_self).2.2
    exact absurd hoa.symm (habsent (rank o.addr) o ho rfl o' List.mem_cons_self)

/-- Singleton special case of `decColdRel_ranked_nil`: dropping a single `rc = 1` object yields
`objs' = []`. -/
theorem decColdRel_singleton_nil {o : LcnfObj} {objs' : List LcnfObj} (hrc : o.rc = 1#32)
    (hrel : DecColdRel o.addr [o] objs') : objs' = [] :=
  decColdRel_ranked_nil (fun _ => 0)
    (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hrc)
    (fun x hx hne => by rcases List.mem_singleton.mp hx with rfl; exact absurd rfl hne)
    hrel

/-! ## 2. Extracted First-Order Heap-Allocating Lean 4 Programs -/

namespace ListWorkload

@[noinline] public def mkListLoop (n : Nat) (acc : List Nat) : List Nat :=
  if _h : n = 0 then acc else mkListLoop (n - 1) (n :: acc)
termination_by n

@[noinline] public def listSumLoop (xs : @& List Nat) (acc : Nat) : Nat :=
  match xs with
  | [] => acc
  | x :: rest => listSumLoop rest (acc + x)

@[noinline] public def listBuildSumFree (n : Nat) : Nat :=
  listSumLoop (mkListLoop n []) 0

end ListWorkload

namespace TreeWorkload

public inductive NvTree where
  | leaf : NvTree
  | node : Nat → NvTree → NvTree → NvTree
  deriving DecidableEq, Repr

public def NvTree.depth : NvTree → Nat
  | .leaf => 0
  | .node _ l r => 1 + Nat.max l.depth r.depth

@[noinline] public def mkTree (d v : Nat) : NvTree :=
  if _h : d = 0 then .leaf
  else .node v (mkTree (d - 1) (2 * v)) (mkTree (d - 1) (2 * v + 1))
termination_by d

@[noinline] public def treeSum (t : @& NvTree) : Nat :=
  match t with
  | .leaf => 0
  | .node v l r => v + treeSum l + treeSum r

@[noinline] public def treeBuildSumFree (d v : Nat) : Nat :=
  treeSum (mkTree d v)

end TreeWorkload

namespace ContainerWorkload

@[noinline] public def arrSumLoop (arr : @& Array Nat) (i acc : Nat) : Nat :=
  if _h : i < arr.size then arrSumLoop arr (i + 1) (acc + arr[i]!)
  else acc
termination_by arr.size - i

@[noinline] public def arrBuildAndSum (a b c : Nat) : Nat :=
  let arr := (((Array.emptyWithCapacity 4).push a).push b).push c
  arrSumLoop arr 0 0

@[noinline] public def baChecksumLoop (ba : @& ByteArray) (i : Nat) (acc : UInt64) : UInt64 :=
  if _h : i < ba.size then
    baChecksumLoop ba (i + 1) (acc * 31 + (ba.get! i).toUInt64)
  else acc
termination_by ba.size - i

@[noinline] public def baBuildAndChecksum (cap : Nat) (b0 b1 b2 : UInt8) : UInt64 :=
  let ba := (((ByteArray.emptyWithCapacity cap).push b0).push b1).push b2
  baChecksumLoop ba 0 0

end ContainerWorkload

namespace BigNatWorkload

public def bigLitVal : Nat := 2 ^ 65 + 7

@[noinline] public def bigNatMul (a b : Nat) : Nat :=
  a * b

end BigNatWorkload

lcnf_of_lean! mkListLcMod [ListWorkload.mkListLoop]
splice_lcnf_tflat! mkListTfs mkListLcMod

lcnf_of_lean! listSumLcMod [ListWorkload.listSumLoop]
splice_lcnf_tflat! listSumTfs listSumLcMod

lcnf_of_lean! listFullLcMod
  [ListWorkload.mkListLoop, ListWorkload.listSumLoop, ListWorkload.listBuildSumFree]
splice_lcnf_tflat! listFullTfs listFullLcMod

lcnf_of_lean! mkTreeLcMod [TreeWorkload.mkTree]
splice_lcnf_tflat_scc! mkTreeTfs [TreeWorkload.mkTree]
lcnf_lower_thm! mkTreeTfs mkTreeLcMod

lcnf_of_lean! treeSumLcMod [TreeWorkload.treeSum]
splice_lcnf_tflat_scc! treeSumTfs [TreeWorkload.treeSum]
lcnf_lower_thm! treeSumTfs treeSumLcMod

lcnf_of_lean! treeFullLcMod
  [TreeWorkload.mkTree, TreeWorkload.treeSum, TreeWorkload.treeBuildSumFree]
splice_lcnf_tflat_scc! treeFullTfs
  [TreeWorkload.mkTree, TreeWorkload.treeSum, TreeWorkload.treeBuildSumFree]
lcnf_lower_thm! treeFullTfs treeFullLcMod

lcnf_of_lean! arrLoopLcMod [ContainerWorkload.arrSumLoop]
splice_lcnf_tflat! arrLoopTfs arrLoopLcMod

lcnf_of_lean! arrFullLcMod [ContainerWorkload.arrSumLoop, ContainerWorkload.arrBuildAndSum]
splice_lcnf_tflat! arrFullTfs arrFullLcMod

lcnf_of_lean! baLoopLcMod [ContainerWorkload.baChecksumLoop]
splice_lcnf_tflat! baLoopTfs baLoopLcMod

lcnf_of_lean! baFullLcMod [ContainerWorkload.baChecksumLoop, ContainerWorkload.baBuildAndChecksum]
splice_lcnf_tflat! baFullTfs baFullLcMod

lcnf_of_lean! bigMulLcMod [BigNatWorkload.bigNatMul]
splice_lcnf_tflat! bigMulTfs bigMulLcMod

def listFullLinkedMod : Module := linkLcnfWithRtC0 listFullTfs false
def treeFullLinkedMod : Module := linkLcnfWithRtC0 treeFullTfs false
def arrFullLinkedMod : Module := linkLcnfWithRtC0 arrFullTfs false
def baFullLinkedMod : Module := linkLcnfWithRtC0 baFullTfs false
def bigMulLinkedMod : Module := linkLcnfWithRtC0 bigMulTfs false

/-! ## 3. Concrete End-to-End `interpModule` Zero-Leak Verification Across All 5 Families -/

private def checkStats (m : Mem 64) (allocs frees live pers : UInt64) : Bool :=
  loadVal m i64 (nvBnRtBase + 33608#64) == some allocs.toBitVec &&
  loadVal m i64 (nvBnRtBase + 33616#64) == some frees.toBitVec &&
  loadVal m i64 (nvBnRtBase + 33624#64) == some live.toBitVec &&
  loadVal m i64 (nvBnRtBase + 33640#64) == some pers.toBitVec

/-- Concrete IR+Runtime run 1: `listBuildSumFree 4` allocates 4 `List.cons` heap nodes (`96B`),
folds `[1, 2, 3, 4] → 10`, and Perceus-frees all 4 nodes (`allocs=4, frees=4, live=0`). -/
def checkListBuildSumFree4 : Bool :=
  let sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.listBuildSumFree"
  match interpModule listFullLinkedMod 80000 sym [i64, i64] [i64]
      (nvBnRtBase, boxNat 4, ()) nvEmptyMem with
  | .ok (ret, ()) m1 =>
    ret == boxNat (ListWorkload.listBuildSumFree 4) &&
    ret == boxNat 10 &&
    checkStats m1 4 4 0 0
  | _ => false

/-- Concrete IR+Runtime run 2: `treeBuildSumFree 2 1` allocates 3 binary-tree `NvTree.node`
objects (`96B`), two-branch folds `1 + 2 + 3 = 6`, and DFS-worklist frees all 3 nodes
(`allocs=3, frees=3, live=0`), then `treeBuildSumFree 3 1` reuses those 3 freelist cells + bumps 4
more (`7` nodes total, `sum = 28`, `allocs=10, frees=10, live=0, reused=3`). -/
def checkTreeBuildSumFree : Bool :=
  let sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.TreeWorkload.treeBuildSumFree"
  match interpModule treeFullLinkedMod 120000 sym [i64, i64, i64] [i64]
      (nvBnRtBase, boxNat 2, boxNat 1, ()) nvEmptyMem with
  | .ok (r1, ()) m1 =>
    let ok1 := r1 == boxNat (TreeWorkload.treeBuildSumFree 2 1) &&
      r1 == boxNat 6 && checkStats m1 3 3 0 0
    match interpModule treeFullLinkedMod 200000 sym [i64, i64, i64] [i64]
        (nvBnRtBase, boxNat 3, boxNat 1, ()) m1 with
    | .ok (r2, ()) m2 =>
      let reusedOk := loadVal m2 i64 (nvBnRtBase + 33648#64) == some 3#64
      ok1 && r2 == boxNat (TreeWorkload.treeBuildSumFree 3 1) &&
      r2 == boxNat 28 && checkStats m2 10 10 0 0 && reusedOk
    | _ => false
  | _ => false

/-- Concrete IR+Runtime run 3: `arrBuildAndSum 10 20 30` allocates an `Array Nat` (`56B`), pushes
3 elements in-place, traverses via `arrSumLoop`, and Perceus-frees the array
(`allocs=1, frees=1, live=0, ret=boxNat 60`). -/
def checkArrBuildAndSum : Bool :=
  let sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrBuildAndSum"
  match interpModule arrFullLinkedMod 80000 sym [i64, i64, i64, i64] [i64]
      (nvBnRtBase, boxNat 10, boxNat 20, boxNat 30, ()) nvEmptyMem with
  | .ok (ret, ()) m1 =>
    ret == boxNat (ContainerWorkload.arrBuildAndSum 10 20 30) &&
    ret == boxNat 60 &&
    checkStats m1 1 1 0 0
  | _ => false

/-- Concrete IR+Runtime run 4: `baBuildAndChecksum 8 5 7 11` allocates a `ByteArray` (`32B`),
pushes 3 bytes in-place, runs `baChecksumLoop`, and Perceus-frees the `ByteArray`
(`allocs=1, frees=1, live=0, ret=5033`). -/
def checkBaBuildAndChecksum : Bool :=
  let sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baBuildAndChecksum"
  match interpModule baFullLinkedMod 80000 sym [i64, i64, i8, i8, i8] [i64]
      (nvBnRtBase, boxNat 8, 5#8, 7#8, 11#8, ()) nvEmptyMem with
  | .ok (ret, ()) m1 =>
    ret == (ContainerWorkload.baBuildAndChecksum 8 5 7 11).toBitVec &&
    ret == 5033#64 &&
    checkStats m1 1 1 0 0
  | _ => false

/-- Concrete IR+Runtime run 5: `bigNatMul (2^40) (2^40)` overflows the fixnum fast path into
`lcnf_nat_slow`, allocating a 2-limb heap `MPZ` (`[0, 65536] = 2^80`), and `lcnf_dec_ref_cold`
reclaims it to `live = 0`. -/
def checkBigNatMul2Pow80 : Bool :=
  let sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.BigNatWorkload.bigNatMul"
  match interpModule bigMulLinkedMod 80000 sym [i64, i64, i64] [i64]
      (nvBnRtBase, boxNat (2 ^ 40), boxNat (2 ^ 40), ()) nvEmptyMem with
  | .ok (mpzPtr, ()) m1 =>
    let mpzOk := (mpzPtr &&& 1#64) == 0#64 &&
      loadVal m1 i64 (mpzPtr + 16#64) == some 0#64 &&
      loadVal m1 i64 (mpzPtr + 24#64) == some 65536#64 &&
      checkStats m1 1 0 1 0
    match interpModule rtC0CoreMod 20000 "lcnf_dec_ref_cold" [i64, i64] []
        (nvBnRtBase, mpzPtr, ()) m1 with
    | .ok () m2 => mpzOk && checkStats m2 1 1 0 0
    | _ => false
  | _ => false

#guard checkListBuildSumFree4
#guard checkTreeBuildSumFree
#guard checkArrBuildAndSum
#guard checkBaBuildAndChecksum
#guard checkBigNatMul2Pow80

/-! ## 4. Perceus Heap-Allocating E2E Proofs & SysV x86-64 `Eventually` Runs -/

/-! ### 4.1 Recursive `List Nat` Construction (`mkListLoop`, `lean_fn_compiled_loop`) -/

def mkListSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.mkListLoop"
def mkListLinkedMod : Module := linkLcnfWithRtC0 mkListTfs false

linked_seg_cert! mkListX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod mkListTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 1)

theorem mkList_wf :
    mkListLcMod.inFirstOrderFragment = true ∧
    RcCheck mkListLcMod = true ∧
    perceusModWf mkListLcMod = true ∧
    mkListLinkedMod.checkAcyclic = true :=
  ⟨by decide, by decide, by decide, by t_kernel_rfl⟩

theorem mkListLinkedMod_x64_legalSig : LegalSigAll x64LegalTarget mkListLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def mkListPEnv : Nat → PEnv
  | 0 => PEnv.bot
  | k + 1 => fun fn pvs Q _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.mkListLoop" ∧
    ∃ (n : Nat) (acc : List Nat),
      n < k + 1 ∧ pvs = [PEnc.enc n, PEnc.enc acc] ∧
      Q (PEnc.enc (ListWorkload.mkListLoop n acc))

def mkListResEnv : Nat → PResEnv
  | 0 => PResEnv.bot
  | k + 1 => fun fn pvs rem wr rcr Pr _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.mkListLoop" ∧
    ∃ (n : Nat) (acc : List Nat),
      n < k + 1 ∧ n < 2 ^ 63 ∧ 24 * n ≤ rem ∧ n ≤ wr ∧
      pvs = [PEnc.enc n, PEnc.enc acc] ∧
      Pr (PEnc.enc (ListWorkload.mkListLoop n acc)) (rem - 24 * n) (wr - n) rcr

private theorem mkListLoop_zero (acc : List Nat) :
    ListWorkload.mkListLoop 0 acc = acc := by
  rw [ListWorkload.mkListLoop]
  simp

private theorem mkListLoop_succ (m : Nat) (acc : List Nat) :
    ListWorkload.mkListLoop (m + 1) acc = ListWorkload.mkListLoop m ((m + 1) :: acc) := by
  rw [ListWorkload.mkListLoop]
  simp

private theorem mkListLoop_4_eq : ListWorkload.mkListLoop 4 [] = [1, 2, 3, 4] := by
  rw [mkListLoop_succ, mkListLoop_succ, mkListLoop_succ, mkListLoop_succ, mkListLoop_zero]

private theorem mkList_pModuleOk : PModuleOkIdx mkListPEnv mkListLcMod := by
  refine ⟨?_, fun k d hd pvs Q _ _ hΔ => ?_⟩
  · intro k fn pvs Q _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, n, acc, hn, hpvs, hq⟩
      exact ⟨rfl, n, acc, Nat.lt_succ_of_lt hn, hpvs, hq⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, n, acc, hn, has, hq⟩
      subst has
      cases n with
      | zero =>
        lcnf_sim
        simpa [mkListLoop_zero] using hq
      | succ m =>
        lcnf_sim
        lcnf_call (fun r => r = PEnc.enc (ListWorkload.mkListLoop m ((m + 1) :: acc)))
        · cases k' with
          | zero => omega
          | succ k'' => exact ⟨rfl, m, (m + 1) :: acc, by omega, rfl, rfl⟩
        · intro r hr; rw [hr]; lcnf_sim
          simpa [mkListLoop_succ] using hq

private theorem mkList_pResOk : PResOkIdx mkListResEnv mkListLcMod := by
  refine ⟨?_, fun k d hd pvs rem wr rcr Pr _ _ hΔ => ?_⟩
  · intro k fn pvs rem wr rcr Pr _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, n, acc, hn, hn63, hrem, hwr, hpvs, hpr⟩
      exact ⟨rfl, n, acc, Nat.lt_succ_of_lt hn, hn63, hrem, hwr, hpvs, hpr⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, n, acc, hn, hn63, hrem, hwr, has, hpr⟩
      subst has
      cases n with
      | zero =>
        lcnf_res_sim
        simpa [mkListLoop_zero] using hpr
      | succ m =>
        lcnf_res_sim
        refine PRWp_let_ok rfl (PRValWp_ctor_alloc rfl rfl rfl (by change 24 ≤ rem; omega)
          (by omega) ?_)
        lcnf_res_sim
        lcnf_res_call (fun r rem' wr' rcr' =>
          r = PEnc.enc (ListWorkload.mkListLoop m ((m + 1) :: acc)) ∧
          rem' = (rem - 24) - 24 * m ∧ wr' = (wr - 1) - m ∧ rcr' = rcr)
        · cases k' with
          | zero => omega
          | succ k'' =>
            have hm24 : 24 * (m + 1) = 24 * m + 24 := Nat.mul_succ 24 m
            exact ⟨rfl, m, (m + 1) :: acc, by omega, by omega,
              by change 24 * m ≤ rem - 24; omega, by omega,
              rfl, rfl, rfl, rfl, rfl⟩
        · rintro r _ _ _ ⟨hr, rfl, rfl, rfl⟩
          rw [hr]; lcnf_res_sim
          have hremEq : rem - 24 - 24 * m = rem - 24 * (m + 1) := by
            rw [Nat.sub_sub, show 24 + 24 * m = 24 * (m + 1) from by rw [Nat.mul_succ]; omega]
          have hwrEq : wr - 1 - m = wr - (m + 1) := by omega
          rw [hremEq, hwrEq, ← mkListLoop_succ]
          exact hpr

private theorem mkList_lowerD :
    lowerDecl (firstOrderLEnv mkListLcMod) mkListLcMod.decls[0] = .ok mkListTfs.tf_0 := by
  t_kernel_rfl

private theorem listNat_enc_inj' {xs ys : List Nat}
    (h : ([PEnc.enc xs] : List PVal) = [PEnc.enc ys]) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [PEnc.enc, PVal.ofList] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [PEnc.enc, PVal.ofList] at h
    | cons y ys =>
      change ([PVal.ctor 1 [.nat x, PVal.ofList (xs.map PEnc.enc)] []] : List PVal) =
        [PVal.ctor 1 [.nat y, PVal.ofList (ys.map PEnc.enc)] []] at h
      injection h with h0
      injection h0 with _ h1
      injection h1 with hx h2
      injection h2 with hrest
      injection hx with hx'
      subst hx'
      exact congrArg (x :: ·) (ih (congrArg ([·]) hrest))

/-- Arbitrary-host verified compilation theorem for `ListWorkload.mkListLoop` via
`lean_fn_compiled_loop`, tracking exact `24 * n`-byte bump-arena and `n`-object `workCap` usage. -/
theorem mkList_compiled
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxB : Nat}
    (cert : LinkedCert T L lt hcl mkListLinkedMod [] rtExitSyms 64 maxB)
    (h : T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h) (hexits : ∀ g ∈ rtExitSyms, T.Defined h g)
    (hleg : LegalSigAll lt mkListLinkedMod.fns) (nBound : Nat) :
    T.Defined h mkListSym ∧
      T.FnSpec h mkListSym
        (encSpec2 (mkListLcMod.decls[0])
          (fun n (_ : List Nat) rem wr _ => n ≤ nBound ∧ n < 2 ^ 63 ∧ 24 * n ≤ rem ∧ n ≤ wr)
          ListWorkload.mkListLoop)
        (cert.bound mkListSym) 64 := by
  have hd : mkListLcMod.decls[0] ∈ mkListLcMod.decls := List.getElem_mem (by decide)
  have htf : mkListTfs.tf_0 ∈ mkListTfs := by simp [mkListTfs]
  exact lean_fn_compiled_loop mkList_wf.1 mkList_wf.2.1 mkList_wf.2.2.1 mkListTfs_lower
    mkList_wf.2.2.2 mkList_pModuleOk (nBound + 1) cert h k₀ hc hu hexits hleg hd htf
    mkList_lowerD mkList_pResOk
    (fun pvs rem₀ wr₀ rcr₀ ⟨n, acc, hpvs, hn, hn63, hrem, hwr⟩ =>
      ⟨fun r => r = PEnc.enc (ListWorkload.mkListLoop n acc),
       fun r rem' wr' _ => r = PEnc.enc (ListWorkload.mkListLoop n acc) ∧
         rem' = rem₀ - 24 * n ∧ wr' = wr₀ - n,
       ⟨rfl, n, acc, Nat.lt_succ_of_le hn, hpvs, rfl⟩,
       ⟨rfl, n, acc, Nat.lt_succ_of_le hn, hn63, hrem, hwr, hpvs, ⟨rfl, rfl, rfl⟩⟩,
       fun r _ _ _ hr _ n' acc' hpvs' => by
         rw [hpvs] at hpvs'
         injection hpvs' with h1 h2
         injection h1 with hn'
         subst hn'
         obtain rfl := listNat_enc_inj' h2
         exact ⟨hr, trivial⟩⟩)
    rfl rfl

private theorem nvEmpty_rcInv_mkList {n : Nat} (hn : n < 2 ^ 63) :
    RcInv nvBnRtBase
      (entryRcFrame (mkListLcMod.decls[0]) [PEnc.enc n, PEnc.enc ([] : List Nat)]
        [Word.i64 (boxNat n), Word.i64 1#64] [] [])
      nvEmptyState := by
  have hvars : (entryRcFrame (mkListLcMod.decls[0])
      [PEnc.enc n, PEnc.enc ([] : List Nat)]
      [Word.i64 (boxNat n), Word.i64 1#64] [] []).ctx.vars =
    [{ id := 1, ty := .tobject, owned := 1 },
     { id := 2, ty := .tobject, owned := 1 }] := rfl
  have hnd : ((entryRcFrame (mkListLcMod.decls[0])
      [PEnc.enc n, PEnc.enc ([] : List Nat)]
      [Word.i64 (boxNat n), Word.i64 1#64] [] []).ctx.vars.map RcVar.id).Nodup := by
    rw [hvars]; decide
  refine ⟨nvEmptyState_heapClean, hnd,
    ⟨fun _ h => by simp [nvEmptyState] at h, fun _ h => by simp [nvEmptyState] at h⟩, ?_, ?_⟩
  · intro v hv _
    rw [hvars] at hv
    rcases List.mem_cons.mp hv with rfl | hv2
    · refine ⟨.nat n, Word.i64 (boxNat n), rfl, rfl, ?_, ?_⟩
      · refine ⟨boxNat n, rfl, ?_, (fun h => by cases h), fun _ => boxNat_and1_ne_zero n⟩
        simp [ObjRep, natRep, hn, boxNat]
      · intro _
        exact ⟨boxNat n, rfl, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), fun _ _ _ hev => absurd hev (boxNat_and1_ne_zero n)⟩
    · rcases List.mem_singleton.mp hv2 with rfl
      refine ⟨.ctor 0 [] [], Word.i64 1#64, rfl, rfl, ?_, ?_⟩
      · refine ⟨1#64, rfl, Or.inl ⟨rfl, rfl, by decide, rfl⟩,
          (fun h => by cases h), fun _ => by decide⟩
      · intro _
        exact ⟨1#64, rfl, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), fun _ _ _ hev => absurd hev (by decide)⟩
  · intro p hp
    cases hp

/-- Concrete SysV x86-64 machine execution (`Eventually`) of `mkListLoop 4 []` starting from empty
heap `nvEmptyMem` (`objs = []`), proving `%rax = p` points to a heap-allocated 4-node `List Nat`
`[1, 2, 3, 4]` satisfying `ValRep` and Perceus `HandlesRcSound [p] σ'.objs` (`0` leaked objects). -/
theorem mkList_4_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hlink : checkLinkList x64Layout [] (rtCert.chunks ++ mkListX64ProgCert.chunks) = true) :
    let cert := linkRtC0Cert rtCert mkListX64ProgCert hlink
    let b := cert.bound mkListSym
    let args : Tup Val [i64, i64, i64] := (nvBnRtBase, boxNat 4, 1#64, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (p : BitVec 64) (σ' : HState) (m' : Mem 64),
          st.data.regs.get64 .rax = p ∧
          (p &&& 1#64) = 0#64 ∧
          HeapClean nvBnRtBase σ' ∧
          ValRep .tobject (PEnc.enc [1, 2, 3, 4]) (Word.i64 p) σ'.objs ∧
          HandlesRcSound [p] σ'.objs ∧
          (σ'.mem nvBnRtBase) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label mkListSym⟩ := by
  intro cert b args s0
  letI : Host := cert.host
  have hfn := (mkList_compiled cert cert.host 0 cert.code_infix_host cert.labelsUnique
    (fun _ hg => cert.defined_exit_host hg) mkListLinkedMod_x64_legalSig 4).2
  have hb : b ≤ 2048 := Nat.le_trans (cert.bound_le_max mkListSym) (by decide)
  let Q : Post [i64] := fun (p, ()) m' =>
    ∃ σ' : HState,
      (p &&& 1#64) = 0#64 ∧
      HeapClean nvBnRtBase σ' ∧
      ValRep .tobject (PEnc.enc [1, 2, 3, 4]) (Word.i64 p) σ'.objs ∧
      HandlesRcSound [p] σ'.objs ∧
      (σ'.mem nvBnRtBase) m'
  have hspec : (encSpec2 (mkListLcMod.decls[0])
      (fun n (_ : List Nat) rem wr _ => n ≤ 4 ∧ n < 2 ^ 63 ∧ 24 * n ≤ rem ∧ n ≤ wr)
      ListWorkload.mkListLoop)
      args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, [PEnc.enc (4 : Nat), PEnc.enc ([] : List Nat)], [], [],
      256, 8, 0, by decide, nvEmptyState_inv, by rw [sep_emp]; exact nvEmptyMem_ok,
      nvEmpty_rcInv_mkList (by decide), (fun _ h => nomatch h),
      ⟨by decide, by decide, by decide⟩, rfl,
      ⟨4, [], rfl, Nat.le_refl _, by decide, by decide, by decide⟩, ?_⟩
    intro r rw σ' _ _ _ hwty hpost hclean _ hvr hsnd _ m' _ hm'
    rw [sep_emp] at hm'
    obtain ⟨hrEq, _⟩ := hpost 4 [] rfl
    rw [hrEq, mkListLoop_4_eq] at hvr
    have hret : mkListLcMod.decls[0].retTy = .tobject := rfl
    rw [hret] at hvr hsnd hwty
    have hvr' := hvr
    unfold ValRep at hvr'
    simp only [show LcTy.tobject.isScalar = false from rfl, Bool.false_eq_true, ↓reduceIte] at hvr'
    rcases hvr' with ⟨p, rfl, hobj, _, _⟩
    have hev : (p &&& 1#64) = 0#64 := by
      rcases hobj with ⟨hc, _⟩ | ⟨_, o, _, hoa, howf, _⟩
      · cases hc
      · exact hoa ▸ obj_addr_and1_zero howf
    have hrh : retHandles .tobject (Word.i64 p) = [p] := by
      unfold retHandles
      have hbe : (p &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
      simp [LcTy.needsRc, LcTy.isScalar, Word.toBV64?, Word.i64, hbe]
    rw [hrh, List.append_nil, List.append_nil] at hsnd
    cases hwty
    exact ⟨σ', hev, hclean, hvr, hsnd, hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨p, ⟨⟩⟩, m', ⟨σ', hev, hclean, hvr, hsnd, hmem'⟩, hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  rw [hsp] at hdmem
  exact ⟨hpc, p, σ', m', x64Init.retsIn_singleton p st.data hrets,
    hev, hclean, hvr, hsnd, hmem', hdmem⟩

/-! ### 4.2 Recursive Binary `NvTree` Construction (`mkTree`, `lean_fn_compiled_scc`) -/

def mkTreeSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.TreeWorkload.mkTree"
def mkTreeLinkedMod : Module := linkLcnfWithRtC0 mkTreeTfs false

def encNvTree : TreeWorkload.NvTree → PVal
  | .leaf => .ctor 0 [] []
  | .node v l r => .ctor 1 [PEnc.enc v, encNvTree l, encNvTree r] []

instance : PEnc TreeWorkload.NvTree where
  enc := encNvTree
  lcTy := .tobject

def treeNodes : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + 2 * treeNodes d

def mkTreeMaxFrame : Nat := 80
def mkTreeMinEntry : Nat := 384
def mkTreeDepthBudget : Nat := 8
def mkTreeExportBound : Nat := mkTreeMinEntry + mkTreeDepthBudget * mkTreeMaxFrame

def mkTreeBudgetFn : BudgetFn :=
  { toFn := mkTreeTfs.tf_0.toFn, maxFrame := mkTreeMaxFrame, minEntry := mkTreeMinEntry }

def mkTreeBudgetMod : BudgetModule :=
  { fns := [mkTreeBudgetFn], externs := [], exits := rtExitSyms }

compile_linked_budget_scc! mkTreeX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  mkTreeBudgetMod 1 (maxBound := mkTreeExportBound)
  (exportBounds := [(mkTreeSym, mkTreeExportBound)])
  (ext := rtC0CoreAllExt) (extSigs := rtC0CoreMod.fns.map Fn.sig)
  (exits := rtExitSyms) (nX := 64) (flat := true)

theorem mkTree_wf :
    mkTreeLcMod.inFirstOrderFragment = true ∧
    RcCheck mkTreeLcMod = true ∧
    perceusModWf mkTreeLcMod = true :=
  ⟨by decide, by decide, by decide⟩

private theorem mkTree_zero (v : Nat) : TreeWorkload.mkTree 0 v = .leaf := by
  rw [TreeWorkload.mkTree]; simp

private theorem mkTree_succ (m v : Nat) :
    TreeWorkload.mkTree (m + 1) v =
      .node v (TreeWorkload.mkTree m (2 * v)) (TreeWorkload.mkTree m (2 * v + 1)) := by
  rw [TreeWorkload.mkTree]; simp

private theorem mkTree_2_1_eq :
    TreeWorkload.mkTree 2 1 = .node 1 (.node 2 .leaf .leaf) (.node 3 .leaf .leaf) := by
  rw [mkTree_succ, mkTree_succ, mkTree_succ, mkTree_zero, mkTree_zero, mkTree_zero, mkTree_zero]

def mkTreePEnv : Nat → PEnv
  | 0 => PEnv.bot
  | k + 1 => fun fn pvs Q _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.TreeWorkload.mkTree" ∧
    ∃ d v : Nat, d < k + 1 ∧ pvs = [PEnc.enc d, PEnc.enc v] ∧
      Q (PEnc.enc (TreeWorkload.mkTree d v))

def mkTreeResEnv : Nat → PResEnv
  | 0 => PResEnv.bot
  | k + 1 => fun fn pvs rem wr rcr Pr _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.TreeWorkload.mkTree" ∧
    ∃ d v : Nat,
      d < k + 1 ∧ d < 2 ^ 63 ∧ (v + 1) * 2 ^ d < 2 ^ 63 ∧
      32 * treeNodes d ≤ rem ∧ treeNodes d ≤ wr ∧ treeNodes d ≤ rcr ∧
      pvs = [PEnc.enc d, PEnc.enc v] ∧
      Pr (PEnc.enc (TreeWorkload.mkTree d v))
        (rem - 32 * treeNodes d) (wr - treeNodes d) (rcr - treeNodes d)

private theorem mkTree_pModuleOk : PModuleOkIdx mkTreePEnv mkTreeLcMod := by
  refine ⟨?_, fun k d hd pvs Q _ _ hΔ => ?_⟩
  · intro k fn pvs Q _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, dp, v, hdp, hpvs, hq⟩
      exact ⟨rfl, dp, v, Nat.lt_succ_of_lt hdp, hpvs, hq⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, dp, v, hdp, has, hq⟩
      subst has
      cases dp with
      | zero =>
        lcnf_sim
        simpa [mkTree_zero, LcTy.isScalar, PEnc.enc, encNvTree] using hq
      | succ m =>
        lcnf_sim
        cases k' with
        | zero => omega
        | succ k'' =>
          lcnf_call (fun r => r = PEnc.enc (TreeWorkload.mkTree m (2 * v)))
          · exact ⟨rfl, m, 2 * v, by omega, rfl, rfl⟩
          · intro rl hrl; rw [hrl]; lcnf_sim
            lcnf_call (fun r => r = PEnc.enc (TreeWorkload.mkTree m (2 * v + 1)))
            · exact ⟨rfl, m, 2 * v + 1, by omega, rfl, rfl⟩
            · intro rr hrr; rw [hrr]; lcnf_sim
              simpa [mkTree_succ, PEnc.enc, encNvTree] using hq

private theorem mkTree_pResOk : PResOkIdx mkTreeResEnv mkTreeLcMod := by
  refine ⟨?_, fun k d hd pvs rem wr rcr Pr _ _ hΔ => ?_⟩
  · intro k fn pvs rem wr rcr Pr _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, dp, v, hdp, hd63, hv63, hrem, hwr, hrcr, hpvs, hpr⟩
      exact ⟨rfl, dp, v, Nat.lt_succ_of_lt hdp, hd63, hv63, hrem, hwr, hrcr, hpvs, hpr⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, dp, v, hdp, hd63, hv63, hrem, hwr, hrcr, has, hpr⟩
      subst has
      cases dp with
      | zero =>
        lcnf_res_sim
        simpa [mkTree_zero, treeNodes, LcTy.isScalar, PEnc.enc, encNvTree] using hpr
      | succ m =>
        have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hv_scale : (v + 1) * 2 ^ (m + 1) = (2 * v + 2) * 2 ^ m := by
          have h2 : 2 * v + 2 = (v + 1) * 2 := by omega
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (v + 1) (2 ^ m), Nat.mul_assoc, h2,
            Nat.mul_comm]
        have hv_l : (2 * v + 1) * 2 ^ m < 2 ^ 63 := by
          have : (2 * v + 1) * 2 ^ m ≤ (2 * v + 2) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
          omega
        have hv_r : (2 * v + 1 + 1) * 2 ^ m < 2 ^ 63 := by
          have : 2 * v + 1 + 1 = 2 * v + 2 := by omega
          rw [this, ← hv_scale]
          exact hv63
        have hv2p1_63 : 2 * v + 1 < 2 ^ 63 := by
          have : 2 * v + 1 ≤ (2 * v + 1) * 2 ^ m := Nat.le_mul_of_pos_right _ hpow_pos
          omega
        have hv2_63 : 2 * v < 2 ^ 63 := by omega
        have hv1_63 : v < 2 ^ 63 := by omega
        have htn : treeNodes (m + 1) = 1 + 2 * treeNodes m := rfl
        have h32 : 32 * treeNodes (m + 1) = 32 + 32 * treeNodes m + 32 * treeNodes m := by
          rw [htn, Nat.mul_add, Nat.mul_one, Nat.two_mul, Nat.mul_add, ← Nat.add_assoc]
        have hrem_l : 32 * treeNodes m ≤ rem := by omega
        have hrem_r : 32 * treeNodes m ≤ rem - 32 * treeNodes m := by omega
        have hrem_node : 32 ≤ rem - 32 * treeNodes m - 32 * treeNodes m := by omega
        have hrcr1 : 1 ≤ rcr := by rw [htn] at hrcr; omega
        lcnf_res_sim
        cases k' with
        | zero => omega
        | succ k'' =>
          lcnf_res_call (fun r rem1 wr1 rcr1 =>
            r = PEnc.enc (TreeWorkload.mkTree m (2 * v)) ∧
            rem1 = rem - 32 * treeNodes m ∧ wr1 = wr - treeNodes m ∧
            rcr1 = (rcr - 1) - treeNodes m)
          · exact ⟨rfl, m, 2 * v, by omega, by omega, hv_l, hrem_l, by omega,
              by rw [htn] at hrcr; omega, rfl, rfl, rfl, rfl, rfl⟩
          · rintro rl _ _ _ ⟨hrl, rfl, rfl, rfl⟩
            rw [hrl]; lcnf_res_sim
            lcnf_res_call (fun r rem2 wr2 rcr2 =>
              r = PEnc.enc (TreeWorkload.mkTree m (2 * v + 1)) ∧
              rem2 = (rem - 32 * treeNodes m) - 32 * treeNodes m ∧
              wr2 = (wr - treeNodes m) - treeNodes m ∧
              rcr2 = ((rcr - 1) - treeNodes m) - treeNodes m)
            · exact ⟨rfl, m, 2 * v + 1, by omega, by omega, hv_r, hrem_r, by omega,
                by rw [htn] at hrcr; omega, rfl, rfl, rfl, rfl, rfl⟩
            · rintro rr _ _ _ ⟨hrr, rfl, rfl, rfl⟩
              rw [hrr]; lcnf_res_sim
              refine PRWp_let_ok rfl (PRValWp_ctor_alloc rfl rfl rfl
                (by change 32 ≤ rem - 32 * treeNodes m - 32 * treeNodes m; exact hrem_node)
                (by omega) ?_)
              lcnf_res_sim
              have hremEq : rem - 32 * treeNodes m - 32 * treeNodes m - 32 =
                  rem - 32 * treeNodes (m + 1) := by omega
              have hwrEq : wr - treeNodes m - treeNodes m - 1 =
                  wr - treeNodes (m + 1) := by rw [htn]; omega
              have hrcrEq : rcr - 1 - treeNodes m - treeNodes m =
                  rcr - treeNodes (m + 1) := by rw [htn]; omega
              dsimp only [LcCtor.byteSize]
              rw [hremEq, hwrEq, hrcrEq]
              simpa [mkTree_succ, PEnc.enc, encNvTree] using hpr

private theorem mkTree_lowerD :
    lowerDecl (firstOrderLEnv mkTreeLcMod) mkTreeLcMod.decls[0] = .ok mkTreeTfs.tf_0 := by
  t_kernel_rfl

private theorem mkTreeLinkedMod_fns_wf : ∀ f ∈ mkTreeLinkedMod.fns, f.Wf := by
  intro f hf
  simp only [mkTreeLinkedMod, linkLcnfWithRtC0, List.mem_append] at hf
  rcases hf with hrt | hprog
  · exact rtC0CoreMod_fns_wf f hrt
  · obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hprog
    exact tf.toFn_wf

/-- Arbitrary-host verified compilation theorem for two-branch recursive `TreeWorkload.mkTree` via
`lean_fn_compiled_scc`, tracking exact `32 * (2^d - 1)`-byte bump-arena and `workCap` usage. -/
theorem mkTree_compiled
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBound maxBrt : Nat}
    (cert : LinkedCertScc T L lt hcl mkTreeLinkedMod [] rtExitSyms 64 maxBound [])
    (h : T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h) (hexits : ∀ g ∈ rtExitSyms, T.Defined h g)
    (rtCert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 maxBrt)
    (hcalls_rt : checkChunksCalls rtExitSyms [] (rtCert.chunks.map Chunk.acyc) = true)
    (hchunks : ∃ (maxB : Nat) (ext : List (SigEntry × Nat)) (hints : List T.toIsa.Hints)
      (exportBounds : List (Sym × Nat))
      (cbr : CompiledBudgetRec T lt ext rtExitSyms 64 [mkTreeBudgetFn] hints maxB exportBounds),
      cert.chunks =
        (rtCert.chunks.map Chunk.acyc ++ []) ++
          [Chunk.recBudgetSCC ext [mkTreeBudgetFn] hints maxB exportBounds cbr])
    (hk_bound : mkTreeMinEntry + mkTreeDepthBudget * mkTreeMaxFrame ≤ cert.bound mkTreeSym)
    (has : lt.legalSig mkTreeBudgetFn.toFn.as = mkTreeBudgetFn.toFn.as)
    (hrs : lt.legalSig mkTreeBudgetFn.toFn.rs = mkTreeBudgetFn.toFn.rs) :
    T.Defined h mkTreeSym ∧
      T.FnSpec h mkTreeSym
        (encSpec2 (mkTreeLcMod.decls[0])
          (fun d v rem wr rcr =>
            d < mkTreeDepthBudget ∧ d < 2 ^ 63 ∧ (v + 1) * 2 ^ d < 2 ^ 63 ∧
            32 * treeNodes d ≤ rem ∧ treeNodes d ≤ wr ∧ treeNodes d ≤ rcr)
          TreeWorkload.mkTree)
        (cert.bound mkTreeSym) 64 := by
  rcases hchunks with ⟨maxB, ext, hints, exportBounds, cbr, hchunks⟩
  have hd : mkTreeLcMod.decls[0] ∈ mkTreeLcMod.decls := List.getElem_mem (by decide)
  have hf_linked : mkTreeBudgetFn.toFn ∈ mkTreeLinkedMod.fns := by
    simp [mkTreeLinkedMod, linkLcnfWithRtC0_fns_eq, lcnfProgMod, mkTreeTfs,
      Frontend.C0.tflatFnsToFns, mkTreeBudgetFn]
  let reqB (k : Nat) : Nat := mkTreeMinEntry + k * mkTreeMaxFrame
  exact lean_fn_compiled_scc cert h k₀ hc hu hexits rtCert hcalls_rt
    cbr [] [] hchunks mkTreeLinkedMod_fns_wf
    mkTree_wf.1 mkTree_wf.2.1 mkTree_wf.2.2 mkTree_pModuleOk mkTreeDepthBudget reqB
    (fun bfn hbfn => by
      rcases List.mem_singleton.mp hbfn with rfl
      exact ⟨_, hd, mkTreeTfs.tf_0, mkTree_lowerD, rfl⟩)
    (fun bfn hbfn idx sb hsb => by
      rcases List.mem_singleton.mp hbfn with rfl
      refine ⟨by dsimp [reqB, mkTreeBudgetFn, mkTreeMaxFrame, mkTreeMinEntry] at hsb ⊢; omega,
        by dsimp [reqB, mkTreeBudgetFn, mkTreeMinEntry] at hsb ⊢; omega,
        fun j hj => by
          dsimp [reqB, mkTreeBudgetFn, mkTreeMaxFrame, mkTreeMinEntry] at hsb ⊢
          have hmul : (j + 1) * 80 ≤ idx * 80 := Nat.mul_le_mul_right 80 hj
          omega⟩)
    (fun _ d₀ hd₀ => by
      rcases List.mem_singleton.mp hd₀ with rfl
      exact Or.inl List.mem_cons_self)
    hd mkTree_lowerD List.mem_cons_self rfl hf_linked hk_bound (by simp [sccChunksFns]) has hrs
    mkTree_pResOk
    (fun pvs rem₀ wr₀ rcr₀ ⟨d, v, hpvs, hdB, hd63, hv63, hrem, hwr, hrcr⟩ =>
      ⟨fun r => r = PEnc.enc (TreeWorkload.mkTree d v),
       fun r rem' wr' rcr' => r = PEnc.enc (TreeWorkload.mkTree d v) ∧
         rem' = rem₀ - 32 * treeNodes d ∧ wr' = wr₀ - treeNodes d ∧
         rcr' = rcr₀ - treeNodes d,
       ⟨rfl, d, v, hdB, hpvs, rfl⟩,
       ⟨rfl, d, v, hdB, hd63, hv63, hrem, hwr, hrcr, hpvs, ⟨rfl, rfl, rfl, rfl⟩⟩,
       fun r _ _ _ hr _ d' v' hpvs' => by
         rw [hpvs] at hpvs'
         obtain ⟨rfl, rfl⟩ := by simpa [PEnc.enc] using hpvs'
         exact ⟨hr, trivial⟩⟩)
    rfl rfl

private theorem nvEmpty_rcInv_mkTree {d v : Nat} (hd : d < 2 ^ 63) (hv : v < 2 ^ 63) :
    RcInv nvBnRtBase
      (entryRcFrame (mkTreeLcMod.decls[0]) [PEnc.enc d, PEnc.enc v]
        [Word.i64 (boxNat d), Word.i64 (boxNat v)] [] [])
      nvEmptyState := by
  have hvars : (entryRcFrame (mkTreeLcMod.decls[0]) [PEnc.enc d, PEnc.enc v]
      [Word.i64 (boxNat d), Word.i64 (boxNat v)] [] []).ctx.vars =
    [{ id := 1, ty := .tobject, borrowed := true },
     { id := 2, ty := .tobject, owned := 1 }] := rfl
  have hnd : ((entryRcFrame (mkTreeLcMod.decls[0]) [PEnc.enc d, PEnc.enc v]
      [Word.i64 (boxNat d), Word.i64 (boxNat v)] [] []).ctx.vars.map RcVar.id).Nodup := by
    rw [hvars]; decide
  refine ⟨nvEmptyState_heapClean, hnd,
    ⟨fun _ h => by simp [nvEmptyState] at h, fun _ h => by simp [nvEmptyState] at h⟩, ?_, ?_⟩
  · intro u hu _
    rw [hvars] at hu
    rcases List.mem_cons.mp hu with rfl | hu2
    · refine ⟨.nat d, Word.i64 (boxNat d), rfl, rfl, ?_, ?_⟩
      · refine ⟨boxNat d, rfl, ?_, (fun h => by cases h), fun _ => boxNat_and1_ne_zero d⟩
        simp [ObjRep, natRep, hd, boxNat]
      · intro _
        exact ⟨boxNat d, rfl, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), fun _ _ _ hev => absurd hev (boxNat_and1_ne_zero d)⟩
    · rcases List.mem_singleton.mp hu2 with rfl
      refine ⟨.nat v, Word.i64 (boxNat v), rfl, rfl, ?_, ?_⟩
      · refine ⟨boxNat v, rfl, ?_, (fun h => by cases h), fun _ => boxNat_and1_ne_zero v⟩
        simp [ObjRep, natRep, hv, boxNat]
      · intro _
        exact ⟨boxNat v, rfl, (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), fun _ _ _ hev => absurd hev (boxNat_and1_ne_zero v)⟩
  · intro p hp
    cases hp

/-- Concrete SysV x86-64 machine execution (`Eventually`) of two-branch recursive `mkTree 2 1`
starting from empty heap `nvEmptyMem` (`objs = []`), proving `%rax = p` points to a heap-allocated
3-node binary tree (`.node 1 (.node 2 .leaf .leaf) (.node 3 .leaf .leaf)`, `96` bytes) satisfying
`ValRep` and Perceus `HandlesRcSound [p] σ'.objs` (`0` leaked objects). -/
theorem mkTree_2_1_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hcalls_rt : checkChunksCalls rtExitSyms [] (rtCert.chunks.map Chunk.acyc) = true)
    (hlink : checkLinkSccList x64Layout []
      ((LinkedCertScc.ofLinkedCert rtCert rfl hcalls_rt).chunks ++
        mkTreeX64ProgCert.chunks) = true)
    (hcalls : checkChunksCalls rtExitSyms []
      ((LinkedCertScc.ofLinkedCert rtCert rfl hcalls_rt).chunks ++
        mkTreeX64ProgCert.chunks) = true) :
    let rtScc : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
        rtC0CoreMod [] rtExitSyms 64 2048 [] :=
      LinkedCertScc.ofLinkedCert rtCert rfl hcalls_rt
    let cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
        mkTreeLinkedMod [] rtExitSyms 64 (Nat.max 2048 mkTreeExportBound) [] :=
      rtScc.append mkTreeX64ProgCert rfl hlink hcalls
    let b := cert.bound mkTreeSym
    let args : Tup Val [i64, i64, i64] := (nvBnRtBase, boxNat 2, boxNat 1, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (p : BitVec 64) (σ' : HState) (m' : Mem 64),
          st.data.regs.get64 .rax = p ∧
          (p &&& 1#64) = 0#64 ∧
          HeapClean nvBnRtBase σ' ∧
          ValRep .tobject
            (PEnc.enc (TreeWorkload.NvTree.node 1 (.node 2 .leaf .leaf) (.node 3 .leaf .leaf)))
            (Word.i64 p) σ'.objs ∧
          HandlesRcSound [p] σ'.objs ∧
          (σ'.mem nvBnRtBase) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label mkTreeSym⟩ := by
  intro rtScc cert b args s0
  letI : Host := cert.host
  have hbd_eq : cert.bound mkTreeSym = 1024 := by
    have hcm : mkTreeX64ProgCert.chunks[0] ∈ cert.chunks := by
      dsimp only [cert, LinkedCertScc.append]
      exact List.mem_append_right _ List.mem_cons_self
    have hfm : mkTreeSym ∈ (mkTreeX64ProgCert.chunks[0]).fns.map Fn.name := by decide
    rw [cert.bound_eq_chunk hcm hfm]
    rfl
  have hfn := (mkTree_compiled cert cert.host 0 cert.code_infix_host cert.labelsUnique
    (fun _ hg => cert.defined_exit_host hg) rtCert hcalls_rt
    ⟨_, _, _, _, _, by simp [cert, rtScc, LinkedCertScc.append, LinkedCertScc.ofLinkedCert]; rfl⟩
    (by rw [hbd_eq]; decide) (by decide) (by decide)).2
  have hb : b ≤ 2048 := by dsimp only [b]; rw [hbd_eq]; decide
  let Q : Post [i64] := fun (p, ()) m' =>
    ∃ σ' : HState,
      (p &&& 1#64) = 0#64 ∧
      HeapClean nvBnRtBase σ' ∧
      ValRep .tobject
        (PEnc.enc (TreeWorkload.NvTree.node 1 (.node 2 .leaf .leaf) (.node 3 .leaf .leaf)))
        (Word.i64 p) σ'.objs ∧
      HandlesRcSound [p] σ'.objs ∧
      (σ'.mem nvBnRtBase) m'
  have hspec : (encSpec2 (mkTreeLcMod.decls[0])
      (fun d v rem wr rcr =>
        d < mkTreeDepthBudget ∧ d < 2 ^ 63 ∧ (v + 1) * 2 ^ d < 2 ^ 63 ∧
        32 * treeNodes d ≤ rem ∧ treeNodes d ≤ wr ∧ treeNodes d ≤ rcr)
      TreeWorkload.mkTree)
      args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, [PEnc.enc (2 : Nat), PEnc.enc (1 : Nat)], [], [],
      256, 8, 8, by decide, nvEmptyState_inv, by rw [sep_emp]; exact nvEmptyMem_ok,
      nvEmpty_rcInv_mkTree (by decide) (by decide), (fun _ h => nomatch h),
      ⟨by decide, by decide, by decide⟩, rfl,
      ⟨2, 1, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
    intro r rw σ' _ _ _ hwty hpost hclean _ hvr hsnd _ m' _ hm'
    rw [sep_emp] at hm'
    obtain ⟨hrEq, _⟩ := hpost 2 1 rfl
    rw [hrEq, mkTree_2_1_eq] at hvr
    have hret : mkTreeLcMod.decls[0].retTy = .tobject := rfl
    rw [hret] at hvr hsnd hwty
    have hvr' := hvr
    unfold ValRep at hvr'
    simp only [show LcTy.tobject.isScalar = false from rfl, Bool.false_eq_true, ↓reduceIte] at hvr'
    rcases hvr' with ⟨p, rfl, hobj, _, _⟩
    have hev : (p &&& 1#64) = 0#64 := by
      rcases hobj with ⟨hc, _⟩ | ⟨_, o, _, hoa, howf, _⟩
      · cases hc
      · exact hoa ▸ obj_addr_and1_zero howf
    have hrh : retHandles .tobject (Word.i64 p) = [p] := by
      unfold retHandles
      have hbe : (p &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
      simp [LcTy.needsRc, LcTy.isScalar, Word.toBV64?, Word.i64, hbe]
    rw [hrh, List.append_nil, List.append_nil] at hsnd
    cases hwty
    exact ⟨σ', hev, hclean, hvr, hsnd, hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨p, ⟨⟩⟩, m', ⟨σ', hev, hclean, hvr, hsnd, hmem'⟩, hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  rw [hsp] at hdmem
  exact ⟨hpc, p, σ', m', x64Init.retsIn_singleton p st.data hrets,
    hev, hclean, hvr, hsnd, hmem', hdmem⟩

/-! ## 5. Full Heap-Allocate → Traverse → Perceus `lcnf_dec_ref_cold` Zero-Leak E2E Proofs -/

/-! ### 5.1 Multi-Limb Big-`Nat` Heap Arithmetic (`bigNatMul`: `2^40 * 2^40 = 2^80 ≥ 2^63`) -/

def bigMulSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.BigNatWorkload.bigNatMul"

linked_seg_cert! bigMulX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod bigMulTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 1)

theorem bigMul_fo : bigMulLcMod.inFirstOrderFragment = true := by decide
theorem bigMul_acyc : bigMulLinkedMod.checkAcyclic = true := by t_kernel_rfl
theorem bigMulLinkedMod_x64_legalSig : LegalSigAll x64LegalTarget bigMulLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def bigMulSpec : HSpec := fun ws σ Q _ =>
  ∃ a b : Nat,
    a < 2 ^ 63 ∧ b < 2 ^ 63 ∧ 2 ^ 63 ≤ a * b ∧
    ws = [Word.i64 (boxNat a), Word.i64 (boxNat b)] ∧
    natArithOk 3 a b σ.scrLimbs.length σ.st ∧
    ∀ res st' scrLimbs' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
      natRep res (BigNatWorkload.bigNatMul a b) objs' →
      (∀ o ∈ σ.objs, o ∈ objs') →
      Q (Word.i64 res) { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }

def bigMulDelta : HEnv := fun nm ws σ Q X =>
  if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.BigNatWorkload.bigNatMul" then bigMulSpec ws σ Q X
  else False

private theorem bigMulDelta_retTyped : HEnv.RetTyped bigMulLcMod bigMulDelta := by
  intro d hd _ _ Q₁ Q₂ _ _ hQ _ hS
  rcases List.mem_singleton.mp hd with rfl
  simp only [bigMulDelta, bigMulSpec] at hS ⊢
  rcases hS with ⟨a, b, ha, hb, hab, rfl, hok, hcont⟩
  exact ⟨a, b, ha, hb, hab, rfl, hok, fun res st' scrL' objs' h1 h2 h3 h4 =>
    hQ _ _ rfl (hcont res st' scrL' objs' h1 h2 h3 h4)⟩

private theorem boxNat_and_one_eq {n : Nat} (hn : n < 2 ^ 63) :
    (boxNat n &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 * n + 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_and, boxNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  change (2 * n + 1) &&& 1 = 1
  rw [Nat.and_one_is_mod]; omega

private theorem boxNat_and_boxNat_odd {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (((boxNat a &&& boxNat b) &&& 1#64) == 0#64) = false := by
  rw [BitVec.and_assoc, boxNat_and_one_eq hb, boxNat_and_one_eq ha]
  decide

private theorem bigMul_hModuleOk : HModuleOk bigMulDelta bigMulLcMod := by
  intro d hd rt as σ Q X _ _ hcall
  rcases List.mem_singleton.mp hd with rfl
  simp only [bigMulDelta, bigMulSpec] at hcall
  rcases hcall with ⟨a, b, ha, hb, hab, rfl, hok, hcont⟩
  let ρ0 := HValEnv.empty.bindAll bigMulLcMod.d0.params [Word.i64 (boxNat a), Word.i64 (boxNat b)]
  have heval : ρ0.evalArgsOwn [.var 1, .var 2] =
      some [Word.i64 (boxNat a), Word.i64 (boxNat b)] := rfl
  have hnp : isPrimName "Nat.mul" = true := rfl
  have hsd : splitDot "Nat.mul" = ["Nat", "mul"] := rfl
  have hodd := boxNat_and_boxNat_odd ha hb
  have hsa : (boxNat a >>> 1).toNat = a := boxNat_rshift1_toNat ha
  have hsb : (boxNat b >>> 1).toNat = b := boxNat_rshift1_toNat hb
  have hfast : natBinFast? "mul" (boxNat a) (boxNat b) = none := by
    simp only [natBinFast?, hodd, Bool.false_eq_true, ↓reduceIte, hsa, hsb]
    exact ite_eq_right (by omega)
  change HWp bigMulDelta rt .tobject HJEnv.empty ρ0 Q X bigMulLcMod.d0.body σ
  dsimp only [bigMulLcMod.d0]
  rw [HWp.eq_1, HVal.wp.eq_10, heval]
  dsimp only
  rw [ite_eq_left hnp]
  simp only [HPrim.wp, hsd, HNatPrimWp, natBinSlowInfo?, Word.toBV64?, Word.i64]
  rw [hfast, ite_eq_right (by decide)]
  refine ⟨a, b, by simp [natRep, ha, boxNat], Or.inr (by simp [natRep, hb, boxNat]), hok, ?_⟩
  intro res st' scrLimbs' objs' hm1 hm2 _ hpost
  have hrep : natRep res (BigNatWorkload.bigNatMul a b) objs' := by
    simpa [natArithPost, natArithRes, BigNatWorkload.bigNatMul] using hpost.1
  have hret : (ρ0.set 3 .tobject (Word.i64 res)).evalArgAt (.var 3) .tobject =
      some (Word.i64 res) := rfl
  simp only [BitVec.setWidth_eq]
  change HWp bigMulDelta rt .tobject HJEnv.empty (ρ0.set 3 .tobject (Word.i64 res)) Q X
    (.ret (.var 3)) { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
  rw [HWp.eq_5, hret]
  exact hcont res st' scrLimbs' objs' hm1 hm2 hrep hpost.2

/-- Closed `0`-hypothesis `ModuleOk` for `BigNatWorkload.bigNatMul` linked with `rtC0CoreMod`. -/
theorem bigMul_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv bigMulLcMod bigMulDelta)) bigMulLinkedMod :=
  lowerModule_moduleOk bigMul_fo bigMulTfs_lower bigMul_acyc bigMulDelta_retTyped
    bigMul_hModuleOk (fun d hd => by rcases List.mem_singleton.mp hd with rfl; decide)

/-- Concrete SysV x86-64 machine execution (`Eventually`) of `bigNatMul (2^40) (2^40)`
from empty heap `nvEmptyMem` (`objs = []`), proving `%rax = p` is an aligned heap `MPZ` pointer
(`(p &&& 1#64) = 0#64`) representing `2^80 ≥ 2^63` (`mpzTag`, `natRep p (2^80) objs'`). -/
theorem bigMul_2pow80_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hlink : checkLinkList x64Layout [] (rtCert.chunks ++ bigMulX64ProgCert.chunks) = true) :
    let cert := linkRtC0Cert rtCert bigMulX64ProgCert hlink
    let b := cert.bound bigMulSym
    let args : Tup Val [i64, i64, i64] := (nvBnRtBase, boxNat (2 ^ 40), boxNat (2 ^ 40), ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (p : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
          (objs' : List LcnfObj) (obj : LcnfObj) (m' : Mem 64),
          st.data.regs.get64 .rax = p ∧
          (p &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = p ∧ obj.tag = mpzTag ∧
          natRep p (BigNatWorkload.bigNatMul (2 ^ 40) (2 ^ 40)) objs' ∧
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label bigMulSym⟩ := by
  intro cert b args s0
  letI : Host := cert.host
  have hprogWp : ∀ fn ∈ (lcnfProgMod bigMulTfs).fns, ∀ xs m Q X,
      liftEnv bigMulLcMod bigMulDelta fn.name fn.as fn.rs xs m Q X →
      Func.wp (linkRtC0Env (liftEnv bigMulLcMod bigMulDelta)) fn.body xs m Q X := by
    intro fn hfn xs m Q X hsp
    have hdisj := lcnfProgMod_disjoint_rt_of_nodup
      (linkLcnfWithRtC0_nodup_of_checkAcyclic bigMul_acyc) fn hfn
    have hfLink : fn ∈ bigMulLinkedMod.fns := by
      rw [bigMulLinkedMod, linkLcnfWithRtC0_fns_eq]; exact List.mem_append_right _ hfn
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfLink
    exact (bigMul_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X
      ((linkRtC0Env_prog _ hdisj).mpr hsp)
  let topSpec : Spec [i64, i64, i64] [i64] :=
    liftDeclSpec (bigMulDelta bigMulLcMod.d0.name) bigMulLcMod.d0.params bigMulLcMod.d0.retTy
  have hfn := (linkRtC0Cert_fnSpec_of_spec cert (liftEnv bigMulLcMod bigMulDelta)
    bigMul_acyc bigMulLinkedMod_x64_legalSig hprogWp
    (f := bigMulTfs.tf_0.toFn) (by simp [lcnfProgMod, bigMulTfs, Frontend.C0.tflatFnsToFns])
    (fun _ _ _ _ _ h => h)
    (spec := topSpec)
    (fun _ _ _ _ hs => ⟨bigMulLcMod.d0, List.mem_cons_self, rfl, rfl, rfl, hs⟩)).2
  have hb : b ≤ 2048 := Nat.le_trans (cert.bound_le_max bigMulSym) (by decide)
  let Q : Post [i64] := fun (p, ()) m' =>
    ∃ (st' : RtC0State) (scrLimbs' : List (BitVec 64)) (objs' : List LcnfObj) (obj : LcnfObj),
      (p &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = p ∧ obj.tag = mpzTag ∧
      natRep p (BigNatWorkload.bigNatMul (2 ^ 40) (2 ^ 40)) objs' ∧
      (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m'
  have hspec : topSpec args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, by decide, nvEmptyState_inv,
      by rw [sep_emp]; exact nvEmptyMem_ok, 2 ^ 40, 2 ^ 40, by decide, by decide, by decide,
      rfl, ?_, ?_⟩
    · dsimp only [natArithOk]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      have hcap : nvBnScrLimbs.length = 32 := List.length_replicate
      rw [show nvEmptyState.scrLimbs = nvBnScrLimbs from rfl, hcap]
      exact ⟨by decide, by decide, fun _ => Or.inr (by decide)⟩
    · intro res st' scrLimbs' objs' _ _ hrep _
      refine ⟨rfl, fun m' _ hm' => ?_⟩
      rw [sep_emp] at hm'
      have hge : ¬(BigNatWorkload.bigNatMul (2 ^ 40) (2 ^ 40) < 2 ^ 63) := by
        unfold BigNatWorkload.bigNatMul; decide
      have hrep' := hrep
      simp only [natRep, hge, ↓reduceIte] at hrep'
      rcases hrep' with ⟨halign, obj, hobjMem, hobjAddr, _, htag, _⟩
      exact ⟨st', scrLimbs', objs', obj, halign, hobjMem, hobjAddr, htag, hrep, hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨p, ⟨⟩⟩, m', ⟨st', scrLimbs', objs', obj, h1, h2, h3, h4, h5, hinv⟩,
    hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  rw [hsp] at hdmem
  exact ⟨hpc, p, st', scrLimbs', objs', obj, m', x64Init.retsIn_singleton p st.data hrets,
    h1, h2, h3, h4, h5, hinv, hdmem⟩

/-! ### 5.2 Shared Tier-H Inline Arithmetic & Perceus Cold-Deallocation Helpers -/

private theorem boxNat_odd (n : Nat) : (boxNat n &&& 1#64) ≠ 0#64 :=
  boxNat_and1_ne_zero n

private theorem hdec1_boxNat (n : Nat) {K : HState → Prop} {σ : HState} (hk : K σ) :
    HDecN (boxNat n) .tobject true 1 K σ := by
  refine ⟨?_, fun σ' hrel => ?_⟩
  · unfold HDec1Pre
    rw [ite_eq_right (by decide), ite_eq_left (boxNat_odd n)]
    exact ⟨rfl, rfl⟩
  · unfold HDec1Rel at hrel
    rw [ite_eq_right (by decide), ite_eq_left (boxNat_odd n)] at hrel
    exact hrel ▸ hk

private theorem hdec1_excl_singleton {p : BitVec 64} {o : LcnfObj} {σ : HState}
    {K : HState → Prop}
    (hobjs : σ.objs = [o]) (ha : o.addr = p) (hwf : o.Wf) (hrc1 : o.rc = 1#32)
    (hwc : 1 ≤ σ.st.workCap) (hcf : ∀ f ∈ o.childFields, (f &&& 1#64) ≠ 0#64)
    (hk : ∀ st' : RtC0State, st'.PreservesMeta σ.st → st'.rem = σ.st.rem →
      K { σ with st := st', objs := [] }) :
    HDecN p .object false 1 K σ := by
  have hev : (p &&& 1#64) = 0#64 := ha ▸ obj_addr_and1_zero hwf
  refine ⟨?_, fun σ' hrel => ?_⟩
  · unfold HDec1Pre
    rw [ite_eq_right (by decide), ite_eq_right (fun h => h hev)]
    refine ⟨o, by rw [hobjs]; exact List.mem_cons_self, ha, hwf, fun _ =>
      ⟨by rw [hobjs]; exact hwc,
       fun obj hmem => by rw [hobjs] at hmem; rcases List.mem_singleton.mp hmem with rfl; exact hwf,
       fun obj hmem f hf hfev => by
         rw [hobjs] at hmem; rcases List.mem_singleton.mp hmem with rfl
         exact absurd hfev (hcf f hf),
       And.intro
         (fun q hq hqz => by
           rw [hobjs] at hq; rcases List.mem_singleton.mp hq with rfl
           rw [hrc1] at hqz; exact absurd hqz (by decide))
         (fun y hy _ => by
           rw [hobjs] at hy
           obtain rfl := (List.mem_singleton.mp hy).symm
           have hcnt : o.childFields.count o.addr = 0 :=
             List.count_eq_zero.mpr (fun hm => hcf o.addr hm (ha ▸ hev))
           rw [hobjs, hrc1, ← ha]
           simp only [nonPersistRefs, List.foldl, hrc1, hcnt, ↓reduceIte]
           decide)⟩⟩
  · unfold HDec1Rel at hrel
    rw [ite_eq_right (by decide), ite_eq_right (fun h => h hev)] at hrel
    rcases hrel with ⟨o0, ho0, _, hrc0, _⟩ | ⟨idx, hidx, _, hgt1, _⟩ |
        ⟨hmeta, hrem, hscr, hscrL, hcold⟩
    · rw [hobjs] at ho0; rcases List.mem_singleton.mp ho0 with rfl
      rw [hrc1] at hrc0; exact absurd hrc0 (by decide)
    · have hi0 : idx = 0 := by rw [hobjs] at hidx; simp at hidx; exact hidx
      subst hi0
      have h1 : σ.objs[0] = o := by simp [hobjs]
      rw [h1, hrc1] at hgt1; exact absurd hgt1 (by decide)
    · rw [hobjs, ← ha] at hcold
      have hemp : σ'.objs = [] := decColdRel_singleton_nil hrc1 hcold
      have hσ' : σ' = { σ with st := σ'.st, objs := [] } := by
        cases σ'; cases σ; dsimp only at hscr hscrL hemp; subst hscr hscrL hemp; rfl
      rw [hσ']
      exact hk σ'.st hmeta hrem

private theorem tagged_ofNat64_eq_boxNat {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n <<< 1) ||| 1#64) = boxNat n := by
  have hlt : 2 * n + 1 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    boxNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, Nat.mul_comm n 2]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
      rfl
    simp only [Nat.testBit_or, h1, Bool.or_false]
    rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * n + 1) / 2 = n from by omega,
      show 2 * n / 2 = n from by omega]

private theorem natBinFast_add_eq {a b : Nat} (hab : a + b < 2 ^ 63) :
    natBinFast? "add" (boxNat a) (boxNat b) = some (Word.i64 (boxNat (a + b))) := by
  have hodd := boxNat_and_boxNat_odd (a := a) (b := b) (by omega) (by omega)
  have hsum : (boxNat a - 1#64) + boxNat b = boxNat (a + b) := by unfold boxNat; bv_omega
  have hnlt : ¬(boxNat (a + b) < boxNat b) := by
    change ¬((boxNat (a + b)).toNat < (boxNat b).toNat)
    rw [boxNat, boxNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp [natBinFast?, hodd, hsum, hnlt]

private theorem natBinFast_decLt_eq {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    natBinFast? "decLt" (boxNat a) (boxNat b) =
      some (Word.i8 (if a < b then 1#8 else 0#8)) := by
  have hodd := boxNat_and_boxNat_odd ha hb
  have hlt_iff : (boxNat a < boxNat b) ↔ (a < b) := by
    change (boxNat a).toNat < (boxNat b).toNat ↔ a < b
    rw [boxNat, boxNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp [natBinFast?, hodd, hlt_iff]

private theorem arrCanon_wf {o : LcnfObj} (h : ArrCanon o) : o.Wf := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hmax : arrMaxCap = 33554428 := rfl
  refine ⟨h1, h2, h3, by rw [h4]; decide, by rw [h5]; decide, by rw [h6]; decide, ?_, ?_, ?_, ?_⟩
  · dsimp only [LcnfObj.totalBytes]; rw [ite_eq_left h6]
    change 16 ≤ 24 + 8 * o.cap; omega
  · dsimp only [LcnfObj.totalBytes]; rw [ite_eq_left h6]
    change 24 + 8 * o.cap < 268435456; omega
  · dsimp only [LcnfObj.totalBytes]; rw [ite_eq_left h6]; omega
  · rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6]
    exact ⟨h7, by omega⟩

private theorem preservesMeta_trans {s0 s1 s2 : RtC0State}
    (h01 : s1.PreservesMeta s0) (h12 : s2.PreservesMeta s1) : s2.PreservesMeta s0 :=
  ⟨h01.1.trans h12.1, h01.2.1.trans h12.2.1, h01.2.2.1.trans h12.2.2.1,
   h01.2.2.2.1.trans h12.2.2.2.1, h01.2.2.2.2.1.trans h12.2.2.2.2.1,
   h01.2.2.2.2.2.1.trans h12.2.2.2.2.2.1, h01.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.1,
   h01.2.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.2.1,
   h01.2.2.2.2.2.2.2.2.trans h12.2.2.2.2.2.2.2.2⟩

private theorem harr_push_excl {p v : BitVec 64} {cap : Nat} {elems : List (BitVec 64)}
    {σ : HState} {K : HPost} {X : HXPost}
    (hobjs : σ.objs = [mkArrObj p 1#32 cap elems])
    (hcan : ArrCanon (mkArrObj p 1#32 cap elems))
    (hlt : elems.length < cap)
    (hk : ArrCanon (mkArrObj p 1#32 cap (elems ++ [v])) →
      K (Word.i64 p) { σ with objs := [mkArrObj p 1#32 cap (elems ++ [v])] }) :
    HArrayPrimWp "push" [Word.i64 1#64, Word.i64 p, Word.i64 v] K X σ := by
  dsimp only [HArrayPrimWp, Word.toBV64?, Word.i64]
  refine ⟨0, by rw [hobjs]; exact Nat.zero_lt_succ 0, ?_⟩
  have hget : σ.objs[0]'(by rw [hobjs]; exact Nat.zero_lt_succ 0) = mkArrObj p 1#32 cap elems := by
    simp [hobjs]
  have herase : σ.objs.eraseIdx 0 = [] := by simp [hobjs]
  simp only [hget, herase]
  refine ⟨rfl, hcan, (fun _ hy => nomatch hy), (fun h => absurd rfl h), ?_⟩
  rw [ite_eq_right (by dsimp [mkArrObj]; omega)]
  refine ⟨fun h => by rcases h with h1 | h2; exact absurd rfl h1; dsimp [mkArrObj] at h2; omega,
    fun r1 st1' ch1 _ _ _ _ hinp hcan' hch _ => ?_⟩
  obtain ⟨hr, hst⟩ := hinp rfl hlt
  subst hr hst
  obtain rfl := hch rfl
  have hcap : arrEnsureCap elems.length cap 1#64 = cap := by
    unfold arrEnsureCap; simp [hlt]
  dsimp only [mkArrObj] at hcan' ⊢
  rw [hcap] at hcan' ⊢
  exact hk hcan'

/-! ### 5.3 `Array Nat` Heap Alloc + Push + Loop + Cold-Free (`arrBuildAndSum` → `objs' = []`) -/

def arrBuildSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrBuildAndSum"

linked_seg_cert! arrFullX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod arrFullTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 2)

theorem arrFull_fo : arrFullLcMod.inFirstOrderFragment = true := by decide
theorem arrFull_acyc : arrFullLinkedMod.checkAcyclic = true := by t_kernel_rfl
theorem arrFullLinkedMod_x64_legalSig : LegalSigAll x64LegalTarget arrFullLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

private theorem drop_eq_cons_getElem {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs.drop i = xs[i] :: xs.drop (i + 1)
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => drop_eq_cons_getElem xs i (Nat.lt_of_succ_lt_succ hi)

private theorem arrBuildAndSum_eq_add (a b c : Nat) :
    ContainerWorkload.arrBuildAndSum a b c = a + b + c := by
  unfold ContainerWorkload.arrBuildAndSum
  let arr : Array Nat := #[a, b, c]
  change ContainerWorkload.arrSumLoop arr 0 0 = a + b + c
  have hs0 : ContainerWorkload.arrSumLoop arr 0 0 = ContainerWorkload.arrSumLoop arr 1 (0 + a) := by
    rw [ContainerWorkload.arrSumLoop]; simp [arr]
  have hs1 : ContainerWorkload.arrSumLoop arr 1 (0 + a) =
      ContainerWorkload.arrSumLoop arr 2 (0 + a + b) := by
    rw [ContainerWorkload.arrSumLoop]; simp [arr]
  have hs2 : ContainerWorkload.arrSumLoop arr 2 (0 + a + b) =
      ContainerWorkload.arrSumLoop arr 3 (0 + a + b + c) := by
    rw [ContainerWorkload.arrSumLoop]; simp [arr]
  have hs3 : ContainerWorkload.arrSumLoop arr 3 (0 + a + b + c) = 0 + a + b + c := by
    rw [ContainerWorkload.arrSumLoop]; simp [arr]
  rw [hs0, hs1, hs2, hs3]; omega

def arrSumLoopIdxSpec : Nat → HSpec
  | 0 => fun _ _ _ _ => False
  | k + 1 => fun ws σ Q _ =>
    ∃ (arr : BitVec 64) (arrObj : LcnfObj) (xs : List Nat) (i acc : Nat),
      ws = [Word.i64 arr, Word.i64 (boxNat i), Word.i64 (boxNat acc)] ∧
      arrObj ∈ σ.objs ∧ arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      arrObj.fields = xs.map boxNat ∧ (∀ x ∈ xs, x < 2 ^ 63) ∧
      xs.length - i ≤ k ∧ i ≤ xs.length ∧ xs.length < 2 ^ 63 ∧
      acc + sumNatList (xs.drop i) < 2 ^ 63 ∧
      Q (Word.i64 (boxNat (acc + sumNatList (xs.drop i)))) σ

def arrBuildIdxSpec : Nat → HSpec
  | k => fun ws σ Q _ =>
    5 ≤ k ∧
    ∃ a b c : Nat,
      ws = [Word.i64 (boxNat a), Word.i64 (boxNat b), Word.i64 (boxNat c)] ∧
      a + b + c < 2 ^ 63 ∧ σ.objs = [] ∧
      1 ≤ σ.st.workCap ∧ canAllocBytes σ.st (arrAllocBytes 4) ∧
      ∀ st' : RtC0State, st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        Q (Word.i64 (boxNat (a + b + c))) { σ with st := st', objs := [] }

def arrFullDelta (k : Nat) : HEnv := fun nm ws σ Q X =>
  if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" then
    arrSumLoopIdxSpec k ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrBuildAndSum" then
    arrBuildIdxSpec k ws σ Q X
  else False

private theorem arrFullDelta_le (k : Nat) : (arrFullDelta k).le (arrFullDelta (k + 1)) := by
  intro fn ws σ Q X h
  dsimp only [arrFullDelta] at h ⊢
  by_cases h0 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop"
  · rw [ite_eq_left h0] at h ⊢
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨arr, o, xs, i, acc, hws, ho, ha, hc, hwf, hf, hxs, hrem, hi, hlen, hsum, hq⟩
      exact ⟨arr, o, xs, i, acc, hws, ho, ha, hc, hwf, hf, hxs, by omega, hi, hlen, hsum, hq⟩
  · rw [ite_eq_right h0] at h ⊢
    by_cases h1 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrBuildAndSum"
    · rw [ite_eq_left h1] at h ⊢
      dsimp only [arrBuildIdxSpec] at h ⊢
      exact ⟨by omega, h.2⟩
    · rw [ite_eq_right h1] at h
      exact False.elim h

private theorem arrFullDelta_retTyped (k : Nat) : HEnv.RetTyped arrFullLcMod (arrFullDelta k) := by
  intro d hd _ _ Q₁ Q₂ _ _ hQ _ hS
  dsimp only [arrFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hS
    | succ k' =>
      simp only [arrFullDelta, arrSumLoopIdxSpec] at hS ⊢
      rcases hS with ⟨arr, o, xs, i, acc, rfl, ho, ha, hc, hwf, hf, hxs, hrem, hi, hlen, hsum, hq⟩
      exact ⟨arr, o, xs, i, acc, rfl, ho, ha, hc, hwf, hf, hxs, hrem, hi, hlen, hsum,
        hQ _ _ rfl hq⟩
  · rcases List.mem_singleton.mp hd1 with rfl
    have hne : arrFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" := by decide
    simp only [arrFullDelta, ite_eq_right (fun h => hne h), arrBuildIdxSpec] at hS ⊢
    rcases hS with ⟨hk, a, b, c, rfl, habc, hobjs, hwc, hca, hcont⟩
    exact ⟨hk, a, b, c, rfl, habc, hobjs, hwc, hca, fun st' h1 h2 => hQ _ _ rfl (hcont st' h1 h2)⟩

private theorem arrFull_hModuleOkIdx : HModuleOkIdx arrFullDelta arrFullLcMod := by
  refine ⟨arrFullDelta_le, fun k d hd rt as σ Q X _ _ hcall => ?_⟩
  dsimp only [arrFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hcall
    | succ k' =>
      simp only [arrFullDelta, arrSumLoopIdxSpec] at hcall
      rcases hcall with
        ⟨arr, arrObj, xs, i, acc, rfl, ho, ha, hcan, hwf, hfields, hxs63, hrem, hi, hlen63,
         hsum63, hq⟩
      dsimp only [arrFullLcMod.d0, HValEnv.bindAll]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.size" = true from rfl,
        HPrim.wp, show splitDot "Array.size" = ["Array", "size"] from rfl,
        HArrayPrimWp, Word.toBV64?, Word.i64]
      left
      refine ⟨arrObj, ho, ha, hcan, ?_⟩
      have hflen : arrObj.fields.length = xs.length := by rw [hfields, List.length_map]
      rw [hflen, tagged_ofNat64_eq_boxNat hlen63]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.decLt" = true from rfl,
        HPrim.wp, show splitDot "Nat.decLt" = ["Nat", "decLt"] from rfl,
        HNatPrimWp, natBinSlowInfo?, Word.toBV64?]
      rw [natBinFast_decLt_eq (by omega) hlen63]
      dsimp only
      by_cases hilt : i < xs.length
      · rw [HWp.eq_4]
        refine ⟨1, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8, hilt]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
        rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.add" = true from rfl,
          HPrim.wp, show splitDot "Nat.add" = ["Nat", "add"] from rfl,
          HNatPrimWp, natBinSlowInfo?, Word.toBV64?, Word.i64,
          show BitVec.ofNat 64 (2 * 1 + 1) = boxNat 1 from rfl]
        rw [natBinFast_add_eq (by omega : i + 1 < 2 ^ 63)]
        dsimp only
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte,
          show isPrimName "Array.get!InternalBorrowed" = true from rfl, HPrim.wp,
          show splitDot "Array.get!InternalBorrowed" = ["Array", "get!InternalBorrowed"] from rfl,
          HArrayPrimWp, Word.toBV64?]
        left
        refine ⟨arrObj, ho, ha, hcan, hwf, ?_⟩
        have hi_shr : (boxNat i >>> 1).toNat = i := boxNat_rshift1_toNat (by omega)
        have hi_fld : i < arrObj.fields.length := hflen ▸ hilt
        have hget : arrObj.fields[i]'hi_fld = boxNat (xs[i]'hilt) := by simp [hfields]
        simp only [ite_eq_left (boxNat_odd i), hi_shr, dite_eq_left hi_fld, hget]
        rw [HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat i ?_
        have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := drop_eq_cons_getElem xs i hilt
        have hsum_step : acc + sumNatList (xs.drop i) =
            (acc + xs[i]) + sumNatList (xs.drop (i + 1)) := by
          rw [hdrop, sumNatList]; omega
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.add" = true from rfl,
          HPrim.wp, show splitDot "Nat.add" = ["Nat", "add"] from rfl,
          HNatPrimWp, natBinSlowInfo?, Word.toBV64?, Word.i64]
        rw [natBinFast_add_eq (by omega : acc + xs[i] < 2 ^ 63)]
        dsimp only
        rw [HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat acc ?_
        cases k' with
        | zero => omega
        | succ k'' =>
          rw [HWp.eq_1, HVal.wp.eq_10]
          simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
            Nat.reduceEqDiff, ↓reduceIte,
            show isPrimName "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" = false
              from by decide, Bool.false_eq_true]
          rw [ite_eq_left (by decide)]
          refine ⟨fun r σ' => r = Word.i64 (boxNat (acc + sumNatList (xs.drop i))) ∧ σ' = σ,
            fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
          · dsimp only [arrFullDelta, arrSumLoopIdxSpec]
            exact ⟨arr, arrObj, xs, i + 1, acc + xs[i], rfl, ho, ha, hcan, hwf, hfields, hxs63,
              by omega, by omega, hlen63, by omega, ⟨by rw [hsum_step], rfl⟩⟩
          · rintro r σ' ⟨rfl, rfl⟩
            refine ⟨Word.i64 (boxNat (acc + sumNatList (xs.drop i))), rfl, ?_⟩
            rw [HWp.eq_5]
            simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy,
              LcTy.width, Word.i64]
            exact hq
      · have hi_eq : i = xs.length := by omega
        subst hi_eq
        rw [HWp.eq_4]
        refine ⟨0, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_left rfl, HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat xs.length ?_
        rw [HWp.eq_5]
        simp only [HValEnv.evalArgAt, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte, LcTy.toTTy,
          LcTy.width]
        simpa [List.drop_length, sumNatList, Word.i64, Word.toWidth] using hq
  · -- arrBuildAndSum
    rcases List.mem_singleton.mp hd1 with rfl
    have hne : arrFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" := by decide
    simp only [arrFullDelta, ite_eq_right (fun h => hne h), arrBuildIdxSpec] at hcall
    rcases hcall with ⟨hk, a, b, c, rfl, habc, hobjs, hwc, hca, hcont⟩
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [arrFullLcMod.d1, HValEnv.bindAll]
      -- let 4 := 4
      rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
      -- let 5 := Array.emptyWithCapacity [erased, 4]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        ↓reduceIte, show isPrimName "Array.emptyWithCapacity" = true from rfl,
        HPrim.wp, show splitDot "Array.emptyWithCapacity" = ["Array", "emptyWithCapacity"] from rfl,
        HArrayPrimWp, Word.toBV64?, Word.i64,
        show BitVec.ofNat 64 (2 * 4 + 1) = boxNat 4 from rfl]
      rw [ite_eq_left (boxNat_odd 4),
        show (boxNat 4 >>> 1).toNat = 4 from by decide,
        ite_eq_left (show 4 ≤ arrMaxCap by decide)]
      left
      refine ⟨hca, fun p st1 hp0 hp8 hmeta1 hrem1 hcan0 => ?_⟩
      let o0 := mkArrObj p 1#32 4 []
      let σ1 : HState := { σ with st := st1, objs := [o0] }
      have hobjs1 : { σ with st := st1, objs := o0 :: σ.objs } = σ1 := by simp [σ1, hobjs]
      rw [hobjs1]
      -- let 6 := Array.push [erased, 5, 1]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.push" = true from rfl,
        HPrim.wp, show splitDot "Array.push" = ["Array", "push"] from rfl]
      left
      refine harr_push_excl rfl hcan0 (by simp) fun hcan1 => ?_
      -- let 7 := Array.push [erased, 6, 2]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.push" = true from rfl,
        HPrim.wp, show splitDot "Array.push" = ["Array", "push"] from rfl]
      left
      refine harr_push_excl rfl hcan1 (by simp) fun hcan2 => ?_
      -- let 8 := Array.push [erased, 7, 3]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.push" = true from rfl,
        HPrim.wp, show splitDot "Array.push" = ["Array", "push"] from rfl]
      left
      refine harr_push_excl rfl hcan2 (by simp) fun hcan3 => ?_
      let o3 := mkArrObj p 1#32 4 [boxNat a, boxNat b, boxNat c]
      let σ3 : HState := { σ with st := st1, objs := [o3] }
      have ho3_wf : o3.Wf := arrCanon_wf hcan3
      -- let 9 := 0
      rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
      -- let 10 := arrSumLoop [8, 9, 9]
      cases hk4 : k' with
      | zero => omega
      | succ k'' =>
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte,
          show isPrimName "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" = false
            from by decide, Bool.false_eq_true,
          show BitVec.ofNat 64 (2 * 0 + 1) = boxNat 0 from rfl]
        rw [ite_eq_left (by decide)]
        refine ⟨fun r σ' => r = Word.i64 (boxNat (a + b + c)) ∧ σ' = σ3,
          fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
        · dsimp only [arrFullDelta, arrSumLoopIdxSpec]
          refine ⟨p, o3, [a, b, c], 0, 0, rfl, List.mem_cons_self, rfl, hcan3,
            (fun o ho => by rcases List.mem_singleton.mp ho with rfl; exact ho3_wf),
            rfl, (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega),
            by simp; omega, Nat.zero_le _, by simp, by simp [sumNatList]; omega, ?_⟩
          exact ⟨by congr 2; simp [sumNatList]; omega, rfl⟩
        · rintro r σ' ⟨rfl, rfl⟩
          refine ⟨Word.i64 (boxNat (a + b + c)), rfl, ?_⟩
          -- dec 8 1 false -> decColdRel_singleton_nil -> objs' = []!
          rw [HWp.eq_12]
          simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
            Word.toBV64?, Word.i64, Option.map]
          have hwc1 : 1 ≤ st1.workCap := by
            have hwEq : σ.st.workCap = st1.workCap := congrArg BitVec.toNat hmeta1.2.2.2.2.2.1
            omega
          refine hdec1_excl_singleton (σ := σ3) rfl rfl ho3_wf rfl hwc1
            (fun f hf => by
              simp [o3, mkArrObj, LcnfObj.childFields, arrayTag] at hf
              rcases hf with rfl | rfl | rfl
              · exact boxNat_and1_ne_zero a
              · exact boxNat_and1_ne_zero b
              · exact boxNat_and1_ne_zero c)
            (fun st2 hmeta2 hrem2 => ?_)
          rw [HWp.eq_5]
          simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy]
          exact hcont st2 (preservesMeta_trans hmeta1 hmeta2) (hrem2 ▸ hrem1)

/-- Closed `0`-hypothesis `ModuleOk` for `ContainerWorkload.{arrSumLoop, arrBuildAndSum}` linked
with `rtC0CoreMod`. -/
theorem arrFull_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv arrFullLcMod (arrFullDelta 8))) arrFullLinkedMod :=
  lowerModule_moduleOk_idx arrFull_fo arrFullTfs_lower arrFull_acyc arrFullDelta_retTyped
    arrFull_hModuleOkIdx 8

/-- Concrete SysV x86-64 machine execution (`Eventually`) of `arrBuildAndSum 10 20 30` from empty
heap `nvEmptyMem` (`objs = []`), proving `%rax = boxNat 60 = 121#64` **and** `objs' = []`
(`lcnfHeap [] = emp` — complete Perceus `Array` deallocation, `0` memory leaks). -/
theorem arrFull_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hlink : checkLinkList x64Layout [] (rtCert.chunks ++ arrFullX64ProgCert.chunks) = true) :
    let cert := linkRtC0Cert rtCert arrFullX64ProgCert hlink
    let b := cert.bound arrBuildSym
    let args : Tup Val [i64, i64, i64, i64] :=
      (nvBnRtBase, boxNat 10, boxNat 20, boxNat 30, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        st.data.regs.get64 .rax = boxNat (ContainerWorkload.arrBuildAndSum 10 20 30) ∧
        ∃ (st' : RtC0State) (m' : Mem 64),
          (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label arrBuildSym⟩ := by
  intro cert b args s0
  letI : Host := cert.host
  have hprogWp : ∀ fn ∈ (lcnfProgMod arrFullTfs).fns, ∀ xs m Q X,
      liftEnv arrFullLcMod (arrFullDelta 8) fn.name fn.as fn.rs xs m Q X →
      Func.wp (linkRtC0Env (liftEnv arrFullLcMod (arrFullDelta 8))) fn.body xs m Q X := by
    intro fn hfn xs m Q X hsp
    have hdisj := lcnfProgMod_disjoint_rt_of_nodup
      (linkLcnfWithRtC0_nodup_of_checkAcyclic arrFull_acyc) fn hfn
    have hfLink : fn ∈ arrFullLinkedMod.fns := by
      rw [arrFullLinkedMod, linkLcnfWithRtC0_fns_eq]; exact List.mem_append_right _ hfn
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfLink
    exact (arrFull_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X
      ((linkRtC0Env_prog _ hdisj).mpr hsp)
  let topSpec : Spec [i64, i64, i64, i64] [i64] :=
    liftDeclSpec (arrFullDelta 8 arrFullLcMod.d1.name) arrFullLcMod.d1.params arrFullLcMod.d1.retTy
  have hne : arrFullLcMod.d1.name ≠
      "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" := by decide
  have hfn := (linkRtC0Cert_fnSpec_of_spec cert (liftEnv arrFullLcMod (arrFullDelta 8))
    arrFull_acyc arrFullLinkedMod_x64_legalSig hprogWp
    (f := arrFullTfs.tf_1.toFn) (by simp [lcnfProgMod, arrFullTfs, Frontend.C0.tflatFnsToFns])
    (fun _ _ _ _ _ h => h)
    (spec := topSpec)
    (fun _ _ _ _ hs => by
      have hd1 : arrFullLcMod.d1 ∈ arrFullLcMod.decls :=
        List.mem_cons_of_mem _ List.mem_cons_self
      exact ⟨arrFullLcMod.d1, hd1, rfl, rfl, rfl, hs⟩)).2
  have hb : b ≤ 2048 := Nat.le_trans (cert.bound_le_max arrBuildSym) (by decide)
  let Q : Post [i64] := fun (r, ()) m' =>
    r = boxNat (ContainerWorkload.arrBuildAndSum 10 20 30) ∧
    ∃ st' : RtC0State, (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m'
  have hspec : topSpec args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, by decide, nvEmptyState_inv,
      by rw [sep_emp]; exact nvEmptyMem_ok, ?_⟩
    simp only [arrFullDelta, ite_eq_right (fun h => hne h), arrBuildIdxSpec]
    refine ⟨by decide, 10, 20, 30, rfl, by decide, rfl,
      by decide, Or.inr (by decide), fun st' _ _ => ⟨rfl, fun m' _ hm' => ?_⟩⟩
    rw [sep_emp] at hm'
    dsimp only [Q, Word.i64]
    exact ⟨by rw [arrBuildAndSum_eq_add], st', hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨hrEq, st', hinv⟩, hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  have hrax := x64Init.retsIn_singleton r st.data hrets
  rw [hrEq] at hrax
  rw [hsp] at hdmem
  exact ⟨hpc, hrax, st', m', hinv, hdmem⟩

/-! ### 5.4 `ByteArray` Heap Alloc + Push + Checksum + Cold-Free (`baBuildAndChecksum`) -/

def baBuildSym : Sym :=
  mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baBuildAndChecksum"

linked_seg_cert! baFullX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod baFullTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 2)

theorem baFull_fo : baFullLcMod.inFirstOrderFragment = true := by decide
theorem baFull_acyc : baFullLinkedMod.checkAcyclic = true := by t_kernel_rfl
theorem baFullLinkedMod_x64_legalSig : LegalSigAll x64LegalTarget baFullLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def baFoldHash : List UInt8 → BitVec 64 → BitVec 64
  | [], acc => acc
  | b :: bs, acc =>
    baFoldHash bs (acc * 31#64 + ((BitVec.ofNat 64 b.toNat).setWidth 8).setWidth 64)

private theorem baCanon_wf {o : LcnfObj} (h : BaCanon o) : o.Wf := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hmax : baMaxCap = 268435416 := rfl
  refine ⟨h1, h2, h3, by rw [h4]; decide, by rw [h5]; decide, by rw [h6]; decide, ?_, ?_, ?_, ?_⟩
  · dsimp only [LcnfObj.totalBytes, align8]
    rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6, h5]
    change 16 ≤ (24 + 1 % 128 * o.cap + 7) / 8 * 8; omega
  · dsimp only [LcnfObj.totalBytes, align8]
    rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6, h5]
    change (24 + 1 % 128 * o.cap + 7) / 8 * 8 < 268435456; omega
  · dsimp only [LcnfObj.totalBytes, align8]
    rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6]; omega
  · rw [ite_eq_right (by rw [h6]; decide), ite_eq_right (by rw [h6]; decide), ite_eq_left h6, h5]
    refine ⟨by omega, ?_, by simp [ ← h7]; omega⟩
    have hlt24 : o.cap ≤ 268435416 := h9
    omega

private theorem hba_push_excl {p : BitVec 64} {b : BitVec 8} {cap : Nat} {bs : List UInt8}
    {σ : HState} {K : HPost} {X : HXPost}
    (hobjs : σ.objs = [mkBaObj p 1#32 cap bs])
    (hcan : BaCanon (mkBaObj p 1#32 cap bs))
    (hlt : bs.length < cap)
    (hk : BaCanon (mkBaObj p 1#32 cap (bs ++ [UInt8.ofNat b.toNat])) →
      K (Word.i64 p) { σ with objs := [mkBaObj p 1#32 cap (bs ++ [UInt8.ofNat b.toNat])] }) :
    HByteArrayPrimWp "push" [Word.i64 p, Word.i8 b] K X σ := by
  have hb8 : (Word.i8 b).toBits? 8 = some b := rfl
  simp only [HByteArrayPrimWp, Word.toBV64?, Word.i64, hb8]
  refine ⟨0, by rw [hobjs]; exact Nat.zero_lt_succ 0, ?_⟩
  have hget : σ.objs[0]'(by rw [hobjs]; exact Nat.zero_lt_succ 0) = mkBaObj p 1#32 cap bs := by
    simp [hobjs]
  simp only [hget]
  refine ⟨rfl, hcan, ?_⟩
  rw [ite_eq_right (by dsimp [mkBaObj]; omega)]
  refine ⟨fun h => by rcases h with h1 | h2; exact absurd rfl h1; dsimp [mkBaObj] at h2; omega,
    fun r1 st1' _ _ _ _ hinp hcan' => ?_⟩
  obtain ⟨hr, hst⟩ := hinp rfl hlt
  cases hr; cases hst
  have hcap : baEnsureCap bs.length cap 1#64 = cap := by
    unfold baEnsureCap; simp [hlt]
  dsimp only [mkBaObj] at hcan' ⊢
  rw [hcap] at hcan' ⊢
  simp only [↓reduceIte, hobjs, List.set]
  exact hk hcan'

private theorem baBuildAndChecksum_8_5_7_11 :
    (ContainerWorkload.baBuildAndChecksum 8 5 7 11).toBitVec = 5033#64 := by
  unfold ContainerWorkload.baBuildAndChecksum
  let ba : ByteArray := (((ByteArray.emptyWithCapacity 8).push 5).push 7).push 11
  have hsz : ba.size = 3 := rfl
  have hg0 : ba.get! 0 = 5 := rfl; have hg1 : ba.get! 1 = 7 := rfl; have hg2 : ba.get! 2 = 11 := rfl
  change (ContainerWorkload.baChecksumLoop ba 0 0).toBitVec = 5033#64
  have hs0 : ContainerWorkload.baChecksumLoop ba 0 0 = ContainerWorkload.baChecksumLoop ba 1 5 := by
    rw [ContainerWorkload.baChecksumLoop]; simp [hsz, hg0]
  have hs1 : ContainerWorkload.baChecksumLoop ba 1 5 =
      ContainerWorkload.baChecksumLoop ba 2 162 := by
    rw [ContainerWorkload.baChecksumLoop]; simp [hsz, hg1]
  have hs2 : ContainerWorkload.baChecksumLoop ba 2 162 =
      ContainerWorkload.baChecksumLoop ba 3 5033 := by
    rw [ContainerWorkload.baChecksumLoop]; simp [hsz, hg2]
  have hs3 : ContainerWorkload.baChecksumLoop ba 3 5033 = 5033 := by
    rw [ContainerWorkload.baChecksumLoop]; simp [hsz]
  rw [hs0, hs1, hs2, hs3]; rfl

def baChecksumLoopIdxSpec : Nat → HSpec
  | 0 => fun _ _ _ _ => False
  | k + 1 => fun ws σ Q _ =>
    ∃ (ba : BitVec 64) (baObj : LcnfObj) (bs : List UInt8) (i : Nat) (acc : BitVec 64),
      ws = [Word.i64 ba, Word.i64 (boxNat i), Word.i64 acc] ∧
      baObj ∈ σ.objs ∧ baObj.addr = ba ∧ BaCanon baObj ∧
      baObj.scalarData = bs ∧
      bs.length - i ≤ k ∧ i ≤ bs.length ∧ bs.length < 2 ^ 63 ∧
      Q (Word.i64 (baFoldHash (bs.drop i) acc)) σ

def baBuildIdxSpec : Nat → HSpec
  | k => fun ws σ Q _ =>
    5 ≤ k ∧
    ∃ b0 b1 b2 : BitVec 8,
      ws = [Word.i64 (boxNat 8), Word.i8 b0, Word.i8 b1, Word.i8 b2] ∧
      σ.objs = [] ∧ 1 ≤ σ.st.workCap ∧ canAllocBytes σ.st (baAllocBytes 8) ∧
      ∀ st' : RtC0State, st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let bs := [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat]
        Q (Word.i64 (baFoldHash bs 0#64)) { σ with st := st', objs := [] }

def baFullDelta (k : Nat) : HEnv := fun nm ws σ Q X =>
  if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" then
    baChecksumLoopIdxSpec k ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baBuildAndChecksum" then
    baBuildIdxSpec k ws σ Q X
  else False

private theorem baFullDelta_le (k : Nat) : (baFullDelta k).le (baFullDelta (k + 1)) := by
  intro fn ws σ Q X h
  dsimp only [baFullDelta] at h ⊢
  by_cases h0 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop"
  · rw [ite_eq_left h0] at h ⊢
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨ba, o, bs, i, acc, hws, ho, ha, hc, hd, hrem, hi, hlen, hq⟩
      exact ⟨ba, o, bs, i, acc, hws, ho, ha, hc, hd, by omega, hi, hlen, hq⟩
  · rw [ite_eq_right h0] at h ⊢
    by_cases h1 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baBuildAndChecksum"
    · rw [ite_eq_left h1] at h ⊢
      dsimp only [baBuildIdxSpec] at h ⊢
      exact ⟨by omega, h.2⟩
    · rw [ite_eq_right h1] at h
      exact False.elim h

private theorem baFullDelta_retTyped (k : Nat) : HEnv.RetTyped baFullLcMod (baFullDelta k) := by
  intro d hd _ _ Q₁ Q₂ _ _ hQ _ hS
  dsimp only [baFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hS
    | succ k' =>
      simp only [baFullDelta, baChecksumLoopIdxSpec] at hS ⊢
      rcases hS with ⟨ba, o, bs, i, acc, rfl, ho, ha, hc, hd, hrem, hi, hlen, hq⟩
      exact ⟨ba, o, bs, i, acc, rfl, ho, ha, hc, hd, hrem, hi, hlen, hQ _ _ rfl hq⟩
  · rcases List.mem_singleton.mp hd1 with rfl
    have hne : baFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" := by decide
    simp only [baFullDelta, ite_eq_right (fun h => hne h), baBuildIdxSpec] at hS ⊢
    rcases hS with ⟨hk, b0, b1, b2, rfl, hobjs, hwc, hca, hcont⟩
    exact ⟨hk, b0, b1, b2, rfl, hobjs, hwc, hca, fun st' h1 h2 => hQ _ _ rfl (hcont st' h1 h2)⟩

private theorem hprim_u64_mul (rt a b : BitVec 64) (K : HPost) (X : HXPost) (σ : HState) :
    HPrim.wp rt "UInt64.mul" [⟨.bits 64, a⟩, ⟨.bits 64, b⟩] K X σ = K ⟨.bits 64, a * b⟩ σ := rfl

private theorem hprim_u8_to_u64 (rt : BitVec 64) (a : BitVec 8) (K : HPost) (X : HXPost)
    (σ : HState) :
    HPrim.wp rt "UInt8.toUInt64" [Word.i8 a] K X σ = K (Word.i64 (a.setWidth 64)) σ := rfl

private theorem hprim_u64_add (rt a b : BitVec 64) (K : HPost) (X : HXPost) (σ : HState) :
    HPrim.wp rt "UInt64.add" [⟨.bits 64, a⟩, Word.i64 b] K X σ = K ⟨.bits 64, a + b⟩ σ := rfl

private theorem baFull_hModuleOkIdx : HModuleOkIdx baFullDelta baFullLcMod := by
  refine ⟨baFullDelta_le, fun k d hd rt as σ Q X _ _ hcall => ?_⟩
  dsimp only [baFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hcall
    | succ k' =>
      simp only [baFullDelta, baChecksumLoopIdxSpec] at hcall
      rcases hcall with ⟨ba, baObj, bs, i, acc, rfl, ho, ha, hcan, hdata, hrem, hi, hlen63, hq⟩
      dsimp only [baFullLcMod.d0, HValEnv.bindAll]
      -- let 4 := ByteArray.size [1]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.size" = true from rfl,
        HPrim.wp, show splitDot "ByteArray.size" = ["ByteArray", "size"] from rfl,
        HByteArrayPrimWp, Word.toBV64?, Word.i64]
      left
      refine ⟨baObj, ho, ha, hcan, ?_⟩
      have hasz : baObj.arrSize = bs.length := by rw [hcan.2.2.2.2.2.2.1, hdata]
      rw [hasz, tagged_ofNat64_eq_boxNat hlen63]
      -- let 5 := Nat.decLt [2, 4]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.decLt" = true from rfl,
        HPrim.wp, show splitDot "Nat.decLt" = ["Nat", "decLt"] from rfl,
        HNatPrimWp, natBinSlowInfo?, Word.toBV64?]
      rw [natBinFast_decLt_eq (by omega) hlen63]
      dsimp only
      by_cases hilt : i < bs.length
      · rw [HWp.eq_4]
        refine ⟨1, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8, hilt]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        -- let 6 := 1; let 7 := Nat.add [2, 6]
        rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.add" = true from rfl,
          HPrim.wp, show splitDot "Nat.add" = ["Nat", "add"] from rfl,
          HNatPrimWp, natBinSlowInfo?, Word.toBV64?, Word.i64,
          show BitVec.ofNat 64 (2 * 1 + 1) = boxNat 1 from rfl]
        rw [natBinFast_add_eq (by omega : i + 1 < 2 ^ 63)]
        dsimp only
        -- let 8 := scalar 31; let 9 := UInt64.mul [3, 8]
        rw [HWp.eq_1, HVal.wp.eq_2]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "UInt64.mul" = true from rfl,
          LcTy.toTTy, LcTy.width, hprim_u64_mul]
        -- let 10 := ByteArray.get! [1, 2]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.get!" = true from rfl,
          HPrim.wp, show splitDot "ByteArray.get!" = ["ByteArray", "get!"] from rfl,
          HByteArrayPrimWp, Word.toBV64?]
        left
        refine ⟨baObj, ho, ha, hcan, ?_⟩
        have hi_shr : (boxNat i >>> 1).toNat = i := boxNat_rshift1_toNat (by omega)
        have hget : baGetVal baObj.scalarData (boxNat i) 0#64 = BitVec.ofNat 64 bs[i].toNat := by
          unfold baGetVal
          rw [hdata, ite_eq_right (by decide), ite_eq_left (boxNat_odd i), hi_shr,
            dite_eq_left hilt]
        rw [hget]
        -- dec 2 1 true
        rw [HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat i ?_
        -- let 11 := UInt8.toUInt64 [10]; let 12 := UInt64.add [9, 11]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          ↓reduceIte, show isPrimName "UInt8.toUInt64" = true from rfl, hprim_u8_to_u64]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "UInt64.add" = true from rfl,
          hprim_u64_add]
        have hdrop : bs.drop i = bs[i] :: bs.drop (i + 1) := drop_eq_cons_getElem bs i hilt
        let acc' := acc * 31#64 + ((BitVec.ofNat 64 bs[i].toNat).setWidth 8).setWidth 64
        have hhash_step : baFoldHash (bs.drop i) acc = baFoldHash (bs.drop (i + 1)) acc' := by
          rw [hdrop]; rfl
        cases k' with
        | zero => omega
        | succ k'' =>
          rw [HWp.eq_1, HVal.wp.eq_10]
          simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
            Nat.reduceEqDiff, ↓reduceIte,
            show isPrimName
              "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" = false
              from by decide, Bool.false_eq_true]
          rw [ite_eq_left (by decide)]
          refine ⟨fun r σ' => r = Word.i64 (baFoldHash (bs.drop i) acc) ∧ σ' = σ,
            fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
          · dsimp only [baFullDelta, baChecksumLoopIdxSpec]
            exact ⟨ba, baObj, bs, i + 1, acc', rfl, ho, ha, hcan, hdata,
              by omega, by omega, hlen63, ⟨by rw [hhash_step], rfl⟩⟩
          · rintro r σ' ⟨rfl, rfl⟩
            refine ⟨Word.i64 (baFoldHash (bs.drop i) acc), rfl, ?_⟩
            rw [HWp.eq_5]
            simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy,
              LcTy.width, Word.i64]
            exact hq
      · have hi_eq : i = bs.length := by omega
        subst hi_eq
        rw [HWp.eq_4]
        refine ⟨0, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_left rfl, HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat bs.length ?_
        rw [HWp.eq_5]
        simp only [HValEnv.evalArgAt, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte, LcTy.toTTy,
          LcTy.width]
        simpa [List.drop_length, baFoldHash, Word.i64, Word.toWidth] using hq
  · -- baBuildAndChecksum
    rcases List.mem_singleton.mp hd1 with rfl
    have hne : baFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" := by decide
    simp only [baFullDelta, ite_eq_right (fun h => hne h), baBuildIdxSpec] at hcall
    rcases hcall with ⟨hk, b0, b1, b2, rfl, hobjs, hwc, hca, hcont⟩
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [baFullLcMod.d1, HValEnv.bindAll]
      -- let 5 := ByteArray.emptyWithCapacity [1]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte,
        show isPrimName "ByteArray.emptyWithCapacity" = true from rfl, HPrim.wp,
        show splitDot "ByteArray.emptyWithCapacity" = ["ByteArray", "emptyWithCapacity"] from rfl,
        HByteArrayPrimExtWp, Word.toBV64?, Word.i64]
      right
      rw [ite_eq_left (boxNat_odd 8),
        show (boxNat 8 >>> 1).toNat = 8 from by decide,
        ite_eq_left (show 8 ≤ baMaxCap by decide)]
      refine ⟨hca, fun p st1 hp0 hp8 hmeta1 hrem1 hcan0 => ?_⟩
      let o0 := mkBaObj p 1#32 8 []
      let σ1 : HState := { σ with st := st1, objs := [o0] }
      have hobjs1 : { σ with st := st1, objs := o0 :: σ.objs } = σ1 := by simp [σ1, hobjs]
      rw [hobjs1]
      -- let 6 := ByteArray.push [5, 2]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.push" = true from rfl,
        HPrim.wp, show splitDot "ByteArray.push" = ["ByteArray", "push"] from rfl]
      left
      refine hba_push_excl rfl hcan0 (by simp) fun hcan1 => ?_
      -- let 7 := ByteArray.push [6, 3]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.push" = true from rfl,
        HPrim.wp, show splitDot "ByteArray.push" = ["ByteArray", "push"] from rfl]
      left
      refine hba_push_excl rfl hcan1 (by simp) fun hcan2 => ?_
      -- let 8 := ByteArray.push [7, 4]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.push" = true from rfl,
        HPrim.wp, show splitDot "ByteArray.push" = ["ByteArray", "push"] from rfl]
      left
      refine hba_push_excl rfl hcan2 (by simp) fun hcan3 => ?_
      let bs3 := [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat]
      let o3 := mkBaObj p 1#32 8 bs3
      let σ3 : HState := { σ with st := st1, objs := [o3] }
      have ho3_wf : o3.Wf := baCanon_wf hcan3
      -- let 9 := nat 0; let 10 := scalar 0
      rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
      rw [HWp.eq_1, HVal.wp.eq_2]
      -- let 11 := baChecksumLoop [8, 9, 10]
      cases hk4 : k' with
      | zero => omega
      | succ k'' =>
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte,
          show isPrimName
            "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" = false
            from by decide, Bool.false_eq_true,
          show BitVec.ofNat 64 (2 * 0 + 1) = boxNat 0 from rfl,
          LcTy.toTTy, LcTy.width]
        rw [ite_eq_left (by decide)]
        refine ⟨fun r σ' => r = Word.i64 (baFoldHash bs3 0#64) ∧ σ' = σ3,
          fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
        · dsimp only [baFullDelta, baChecksumLoopIdxSpec]
          refine ⟨p, o3, bs3, 0, 0#64, rfl, List.mem_cons_self, rfl, hcan3, rfl,
            by simp [bs3]; omega, Nat.zero_le _, by simp [bs3], ⟨by simp, rfl⟩⟩
        · rintro r σ' ⟨rfl, rfl⟩
          refine ⟨Word.i64 (baFoldHash bs3 0#64), rfl, ?_⟩
          -- dec 8 1 false -> decColdRel_singleton_nil -> objs' = []!
          rw [HWp.eq_12]
          simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
            Word.toBV64?, Word.i64, Option.map]
          have hwc1 : 1 ≤ st1.workCap := by
            have hwEq : σ.st.workCap = st1.workCap := congrArg BitVec.toNat hmeta1.2.2.2.2.2.1
            omega
          refine hdec1_excl_singleton (σ := σ3) rfl rfl ho3_wf rfl hwc1
            (fun f hf => by simp [o3, mkBaObj, LcnfObj.childFields, sarrayTag] at hf)
            (fun st2 hmeta2 hrem2 => ?_)
          rw [HWp.eq_5]
          simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy, LcTy.width]
          exact hcont st2 (preservesMeta_trans hmeta1 hmeta2) (hrem2 ▸ hrem1)

/-- Closed `0`-hypothesis `ModuleOk` for `ContainerWorkload.{baChecksumLoop, baBuildAndChecksum}`
linked with `rtC0CoreMod`. -/
theorem baFull_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv baFullLcMod (baFullDelta 8))) baFullLinkedMod :=
  lowerModule_moduleOk_idx baFull_fo baFullTfs_lower baFull_acyc baFullDelta_retTyped
    baFull_hModuleOkIdx 8

/-- Concrete SysV x86-64 machine execution (`Eventually`) of `baBuildAndChecksum 8 5 7 11` from
empty heap `nvEmptyMem` (`objs = []`), proving `%rax = 5033#64` **and** `objs' = []`
(`lcnfHeap [] = emp` — complete Perceus `ByteArray` deallocation, `0` memory leaks). -/
theorem baFull_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hlink : checkLinkList x64Layout [] (rtCert.chunks ++ baFullX64ProgCert.chunks) = true) :
    let cert := linkRtC0Cert rtCert baFullX64ProgCert hlink
    let b := cert.bound baBuildSym
    let args : Tup Val [i64, i64, i8, i8, i8] := (nvBnRtBase, boxNat 8, 5#8, 7#8, 11#8, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        st.data.regs.get64 .rax = (ContainerWorkload.baBuildAndChecksum 8 5 7 11).toBitVec ∧
        ∃ (st' : RtC0State) (m' : Mem 64),
          (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label baBuildSym⟩ := by
  intro cert b args s0
  letI : Host := cert.host
  have hprogWp : ∀ fn ∈ (lcnfProgMod baFullTfs).fns, ∀ xs m Q X,
      liftEnv baFullLcMod (baFullDelta 8) fn.name fn.as fn.rs xs m Q X →
      Func.wp (linkRtC0Env (liftEnv baFullLcMod (baFullDelta 8))) fn.body xs m Q X := by
    intro fn hfn xs m Q X hsp
    have hdisj := lcnfProgMod_disjoint_rt_of_nodup
      (linkLcnfWithRtC0_nodup_of_checkAcyclic baFull_acyc) fn hfn
    have hfLink : fn ∈ baFullLinkedMod.fns := by
      rw [baFullLinkedMod, linkLcnfWithRtC0_fns_eq]; exact List.mem_append_right _ hfn
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfLink
    exact (baFull_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X
      ((linkRtC0Env_prog _ hdisj).mpr hsp)
  let topSpec : Spec [i64, i64, i8, i8, i8] [i64] :=
    liftDeclSpec (baFullDelta 8 baFullLcMod.d1.name) baFullLcMod.d1.params baFullLcMod.d1.retTy
  have hne : baFullLcMod.d1.name ≠
      "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" := by decide
  have hfn := (linkRtC0Cert_fnSpec_of_spec cert (liftEnv baFullLcMod (baFullDelta 8))
    baFull_acyc baFullLinkedMod_x64_legalSig hprogWp
    (f := baFullTfs.tf_1.toFn) (by simp [lcnfProgMod, baFullTfs, Frontend.C0.tflatFnsToFns])
    (fun _ _ _ _ _ h => h)
    (spec := topSpec)
    (fun _ _ _ _ hs => by
      have hd1 : baFullLcMod.d1 ∈ baFullLcMod.decls :=
        List.mem_cons_of_mem _ List.mem_cons_self
      exact ⟨baFullLcMod.d1, hd1, rfl, rfl, rfl, hs⟩)).2
  have hb : b ≤ 2048 := Nat.le_trans (cert.bound_le_max baBuildSym) (by decide)
  let Q : Post [i64] := fun (r, ()) m' =>
    r = (ContainerWorkload.baBuildAndChecksum 8 5 7 11).toBitVec ∧
    ∃ st' : RtC0State, (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m'
  have hspec : topSpec args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, by decide, nvEmptyState_inv,
      by rw [sep_emp]; exact nvEmptyMem_ok, ?_⟩
    simp only [baFullDelta, ite_eq_right (fun h => hne h), baBuildIdxSpec]
    refine ⟨by decide, 5#8, 7#8, 11#8, rfl, rfl, by decide, Or.inr (by decide),
      fun st' _ _ => ⟨rfl, fun m' _ hm' => ?_⟩⟩
    rw [sep_emp] at hm'
    dsimp only [Q, Word.i64]
    exact ⟨by rw [baBuildAndChecksum_8_5_7_11]; decide, st', hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨hrEq, st', hinv⟩, hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  have hrax := x64Init.retsIn_singleton r st.data hrets
  rw [hrEq] at hrax
  rw [hsp] at hdmem
  exact ⟨hpc, hrax, st', m', hinv, hdmem⟩

/-! ### 5.5 Recursive `List Nat` Heap Traversal & Fold (`listSumLoop`, `lean_fn_compiled_loop`) -/

def listSumSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.listSumLoop"
def listSumLinkedMod : Module := linkLcnfWithRtC0 listSumTfs false

theorem listSum_wf :
    listSumLcMod.inFirstOrderFragment = true ∧
    RcCheck listSumLcMod = true ∧
    perceusModWf listSumLcMod = true ∧
    listSumLinkedMod.checkAcyclic = true :=
  ⟨by decide, by decide, by decide, by t_kernel_rfl⟩

def listSumPEnv : Nat → PEnv
  | 0 => PEnv.bot
  | k + 1 => fun fn pvs Q _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.listSumLoop" ∧
    ∃ (xs : List Nat) (acc : Nat),
      xs.length < k + 1 ∧ pvs = [PEnc.enc xs, PEnc.enc acc] ∧
      Q (PEnc.enc (ListWorkload.listSumLoop xs acc))

def listSumResEnv : Nat → PResEnv
  | 0 => PResEnv.bot
  | k + 1 => fun fn pvs rem wr rcr Pr _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.listSumLoop" ∧
    ∃ (xs : List Nat) (acc : Nat),
      xs.length < k + 1 ∧ acc + sumNatList xs < 2 ^ 63 ∧
      pvs = [PEnc.enc xs, PEnc.enc acc] ∧
      Pr (PEnc.enc (ListWorkload.listSumLoop xs acc)) rem wr rcr

private theorem listSum_pModuleOk : PModuleOkIdx listSumPEnv listSumLcMod := by
  refine ⟨?_, fun k d hd pvs Q _ _ hΔ => ?_⟩
  · intro k fn pvs Q _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, xs, acc, hlen, hpvs, hq⟩
      exact ⟨rfl, xs, acc, Nat.lt_succ_of_lt hlen, hpvs, hq⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, xs, acc, hlen, has, hq⟩
      subst has
      cases xs with
      | nil => dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_sim; exact hq
      | cons x rest =>
        dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_sim
        lcnf_call (fun r => r = PEnc.enc (ListWorkload.listSumLoop rest (acc + x)))
        · cases k' with
          | zero => dsimp at hlen; omega
          | succ k'' => exact ⟨rfl, rest, acc + x, by dsimp at hlen; omega, rfl, rfl⟩
        · intro r hr; rw [hr]; lcnf_sim; exact hq

private theorem listSum_pResOk : PResOkIdx listSumResEnv listSumLcMod := by
  refine ⟨?_, fun k d hd pvs rem wr rcr Pr _ _ hΔ => ?_⟩
  · intro k fn pvs rem wr rcr Pr _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, xs, acc, hlen, hsum, hpvs, hpr⟩
      exact ⟨rfl, xs, acc, Nat.lt_succ_of_lt hlen, hsum, hpvs, hpr⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, xs, acc, hlen, hsum, has, hpr⟩
      subst has
      cases xs with
      | nil => dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_res_sim; exact hpr
      | cons x rest =>
        dsimp only [sumNatList] at hsum
        dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_res_sim
        lcnf_res_call (fun r rem' wr' rcr' =>
          r = PEnc.enc (ListWorkload.listSumLoop rest (acc + x)) ∧
          rem' = rem ∧ wr' = wr ∧ rcr' = rcr)
        · cases k' with
          | zero => dsimp at hlen; omega
          | succ k'' =>
            exact ⟨rfl, rest, acc + x, by dsimp at hlen; omega, by omega, rfl, rfl, rfl, rfl, rfl⟩
        · rintro r _ _ _ ⟨hr, rfl, rfl, rfl⟩; rw [hr]; lcnf_res_sim; exact hpr

private theorem listSum_lowerD :
    lowerDecl (firstOrderLEnv listSumLcMod) listSumLcMod.decls[0] = .ok listSumTfs.tf_0 := by
  t_kernel_rfl

/-- Arbitrary-host verified compilation theorem for `ListWorkload.listSumLoop` via
`lean_fn_compiled_loop`, proving borrowed recursive `List Nat` traversal & fold in `0` bytes of
heap allocation while preserving `HeapClean` and Perceus `HandlesRcSound`. -/
theorem listSum_compiled
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxB : Nat}
    (cert : LinkedCert T L lt hcl listSumLinkedMod [] rtExitSyms 64 maxB)
    (h : T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h) (hexits : ∀ g ∈ rtExitSyms, T.Defined h g)
    (hleg : LegalSigAll lt listSumLinkedMod.fns) (lenBound : Nat) :
    T.Defined h listSumSym ∧
      T.FnSpec h listSumSym
        (encSpec2 (listSumLcMod.decls[0])
          (fun (xs : List Nat) (acc : Nat) _ _ _ =>
            xs.length ≤ lenBound ∧ acc + sumNatList xs < 2 ^ 63)
          ListWorkload.listSumLoop)
        (cert.bound listSumSym) 64 := by
  have hd : listSumLcMod.decls[0] ∈ listSumLcMod.decls := List.getElem_mem (by decide)
  have htf : listSumTfs.tf_0 ∈ listSumTfs := by simp [listSumTfs]
  exact lean_fn_compiled_loop listSum_wf.1 listSum_wf.2.1 listSum_wf.2.2.1 listSumTfs_lower
    listSum_wf.2.2.2 listSum_pModuleOk (lenBound + 1) cert h k₀ hc hu hexits hleg hd htf
    listSum_lowerD listSum_pResOk
    (fun pvs rem₀ wr₀ rcr₀ ⟨xs, acc, hpvs, hlen, hsum⟩ =>
      ⟨fun r => r = PEnc.enc (ListWorkload.listSumLoop xs acc),
       fun r rem' wr' _ => r = PEnc.enc (ListWorkload.listSumLoop xs acc) ∧
         rem' = rem₀ ∧ wr' = wr₀,
       ⟨rfl, xs, acc, Nat.lt_succ_of_le hlen, hpvs, rfl⟩,
       ⟨rfl, xs, acc, Nat.lt_succ_of_le hlen, hsum, hpvs, ⟨rfl, rfl, rfl⟩⟩,
       fun r _ _ _ hr _ xs' acc' hpvs' => by
         rw [hpvs] at hpvs'
         injection hpvs' with h1 h2
         obtain rfl := listNat_enc_inj' (congrArg ([·]) h1)
         injection h2 with hacc
         injection hacc with hacc'
         subst hacc'
         exact ⟨hr, trivial⟩⟩)
    rfl rfl

/-! ## 6. Kernel Axiom Audit (`<= std3`, `0` `unsafe`) -/

#eval checkAllowedAxioms
  [ ``nvEmptyMem_ok, ``nvEmptyMem_disjoint_x64InitMem
  , ``decColdRel_ranked_nil, ``decColdRel_singleton_nil
  , ``mkList_compiled, ``mkList_4_x64_run, ``listSum_compiled
  , ``mkTree_compiled, ``mkTree_2_1_x64_run
  , ``bigMul_moduleOk, ``bigMul_2pow80_x64_run
  , ``arrFull_moduleOk, ``arrFull_x64_run
  , ``baFull_moduleOk, ``baFull_x64_run ]

end LeanQbeTest.T.LcnfE2EHeapNvTest

end
