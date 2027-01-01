module

public import LeanQbe.T.LeanLCNF.Sem.E2E
import LeanQbe.T.LeanLCNF.Sem.Tactic
public import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.LeanLCNF.Splice
public import LeanQbe.T.FlatInterp
public import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainCertSccElab
import LeanQbeTest.T.Common.AxiomAudit
public import LeanQbeTest.T.LcnfC0SlabX64Common
meta import Lean
meta import LeanQbe.T.LeanLCNF.BasicElab
meta import LeanQbe.T.LeanLCNF.C0ExternElab
meta import LeanQbe.T.LeanLCNF.Lower1
meta import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.LeanLCNF.Splice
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

1. **Recursive `List Nat` construction + Perceus RC deallocation** (`mkListLoop`, `listSumLoop`,
   `listBuildSumFree`; `listSumLoop` E2E proof in `LcnfE2EHeapNvExtraTest`).
2. **Recursive binary `NvTree` construction + two-branch fold/sum + Perceus RC deallocation**
   (`mkTree`, `treeSum`, `treeBuildSumFree`).
3. **`Array Nat` & `ByteArray` heap allocation + loop traversal + Perceus RC deallocation**
   (`arrSumLoop`, `arrBuildAndSum`, `baChecksumLoop`, `baBuildAndChecksum`; full E2E proofs in
   `LcnfE2EHeapNvExtraTest`).
4. **Big-`Nat` (`≥ 2^63`) once-cell literal & multi-limb heap arithmetic**
   (`bigNatOnceMod`, `bigNatMul`; full `bigNatMul` E2E proof in `LcnfE2EHeapNvExtraTest`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfE2EHeapNvTest

open Kraken.X64
open Std Std.ExtHashMap
open Kraken (Labels)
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
@[expose] public def nvEmptyState : HState :=
  { st := nvBnRtState, objs := [], scr := nvBnScr, scrLimbs := nvBnScrLimbs }

/-- Concrete `34,264`-byte `Mem 64` image at `nvBnRtBase` (`0x100000#64`) with `0` initial heap
objects. -/
@[expose] public def nvEmptyMem : Mem 64 := nvBnRtBytes.At nvBnRtBase

public theorem nvEmptyState_inv : HInv nvBnRtBase nvEmptyState := nvBnRtWf_ok

public theorem nvEmptyState_heapClean : HeapClean nvBnRtBase nvEmptyState := by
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

public theorem nvEmptyRtBytes_length : nvBnRtBytes.length = 34264 := by
  simp only [nvBnRtBytes, List.length_append, bytes64_length, List.length_replicate,
    nvBnRtState, rtExtraSlots, rtGlobalSlots, rtNumClasses, nvBnHdrWords,
    nvBnWorkCap, nvBnRem, nvBnScrLimbs, nvBnScrCap, List.length_cons, List.length_nil]

public theorem nvEmptyMem_ok : nvEmptyState.mem nvBnRtBase nvEmptyMem := by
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

public theorem nvEmptyMem_disjoint_x64InitMem {b : Nat} (hb : b ≤ 2048) :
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
public theorem decColdRel_ranked_nil {root : BitVec 64} {objs objs' : List LcnfObj}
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
public theorem decColdRel_singleton_nil {o : LcnfObj} {objs' : List LcnfObj} (hrc : o.rc = 1#32)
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

@[noinline, expose] public def listSumLoop (xs : @& List Nat) (acc : Nat) : Nat :=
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

@[noinline, expose] public def arrSumLoop (arr : @& Array Nat) (i acc : Nat) : Nat :=
  if _h : i < arr.size then arrSumLoop arr (i + 1) (acc + arr[i]!)
  else acc
termination_by arr.size - i

@[noinline, expose] public def arrBuildAndSum (a b c : Nat) : Nat :=
  let arr := (((Array.emptyWithCapacity 4).push a).push b).push c
  arrSumLoop arr 0 0

@[noinline, expose]
public def baChecksumLoop (ba : @& ByteArray) (i : Nat) (acc : UInt64) : UInt64 :=
  if _h : i < ba.size then
    baChecksumLoop ba (i + 1) (acc * 31 + (ba.get! i).toUInt64)
  else acc
termination_by ba.size - i

@[noinline, expose] public def baBuildAndChecksum (cap : Nat) (b0 b1 b2 : UInt8) : UInt64 :=
  let ba := (((ByteArray.emptyWithCapacity cap).push b0).push b1).push b2
  baChecksumLoop ba 0 0

end ContainerWorkload

namespace BigNatWorkload

public def bigLitVal : Nat := 2 ^ 65 + 7

@[noinline, expose] public def bigNatMul (a b : Nat) : Nat :=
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
@[expose] public def arrFullLinkedMod : Module := linkLcnfWithRtC0 arrFullTfs false
@[expose] public def baFullLinkedMod : Module := linkLcnfWithRtC0 baFullTfs false
@[expose] public def bigMulLinkedMod : Module := linkLcnfWithRtC0 bigMulTfs false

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

public theorem listNat_enc_inj' {xs ys : List Nat}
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
      ⟨s0, Labels.label! mkListSym⟩ := by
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
def mkTreeMinEntry : Nat := 408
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
      ⟨s0, Labels.label! mkTreeSym⟩ := by
  intro rtScc cert b args s0
  letI : Host := cert.host
  have hbd_eq : cert.bound mkTreeSym = mkTreeExportBound := by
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

/-! ## 5. Kernel Axiom Audit (`<= std3`, `0` `unsafe`) -/

#eval checkAllowedAxioms
  [ ``nvEmptyMem_ok, ``nvEmptyMem_disjoint_x64InitMem
  , ``decColdRel_ranked_nil, ``decColdRel_singleton_nil
  , ``mkList_compiled, ``mkList_4_x64_run
  , ``mkTree_compiled, ``mkTree_2_1_x64_run ]

end LeanQbeTest.T.LcnfE2EHeapNvTest

end
