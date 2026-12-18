/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.PureGprFullUnit
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Examples.BRep.Proofs.TopoNameWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Arch-Free Full Multi-Level BVH & Arbitrary `n_c > 0` `TopoName` Native Bridges & Witnesses
  (`BRep/Proofs/CallSpecsFull.lean`)

Eliminates both flat-buffer `NativeAbi` specializations (`#2` leaf-only BVH and `#11` `n_c = 0`
empty-output `TopoName` lineage) at the closed `brepPureGprFullUnit.nativeSpec` layer, ready for
direct host-free dual-arch `stepB` / `ByteSteps` machine-code lifting in
`{Amd64,Arm64}/NativeBRepSoundness.lean`:
1. `brepCheckBvhCoverTree_full_nativeSpec`: full arbitrary-depth multi-level BVH cover trees
   (`BvhTreeCoverWf`, `SPLIT_A` + `SPLIT_B`) -> `SetDisjoint3` over `ℝ³`.
2. `brepTopoNameCheckLineage_full_nativeSpec`: full arbitrary `n_c > 0` Boolean face-lineage arrays
   -> `TopoLineageCertOk` (orientation-flip XOR parity, provenance preservation, and split-face
   `cellRank` uniqueness).
3. Completeness (`rc = 1#64`) QBE-IR WP & `nativeSpec` theorems
   (`brepCheckBvhCoverTree_ok_nativeSpec`, `brepTopoNameCheckLineage_ok_nativeSpec`).
4. Concrete, non-empty, self-contained pointer-graph non-vacuity witnesses:
   * Depth-2 `3 + 3`-node multi-level BVH (`witBvhNodesA`, `witBvhNodesB`, `witBvhItems`,
     `witBvhSteps`, `witBvhPayload`) exercising BOTH `SPLIT_A (1)` and `SPLIT_B (2)` and returning
     `BREP_OK (1#64)`!
   * Genuine `n_c = 3` (`n_a = 2, n_b = 1, n_fmap = 4, featId = 7`) Boolean face-lineage witness
     (`witLinNamesA`, `witLinNamesB`, `witLinNamesC`, `witLinFmap`, `witLineagePayload`)
     exercising dropped faces, split sub-faces with distinct `cellRank`, and cavity `flipOrient = 1`
     returning `BREP_OK (1#64)`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.CertCheck
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Src.TopoName
open LeanQbe.T.Examples.BRep.Src.CertStage1
open LeanQbe.T.Examples.BRep.Src.PureGprFull
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Arch-Free `brepPureGprFullUnit.nativeSpec` Full Pointer-Graph Bridges -/

private theorem brepPureGprFullSpecs_nodup_f :
    (brepPureGprFullSpecs.map SpecEntry.name).Nodup := by
  have h1 : brepPureGprFullSpecs.map SpecEntry.name = brepPureGprFullMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepPureGprFullSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]
  exact (List.nodup_append.mp brepPureGprFullMod_ok.nodup).1

private theorem brepPureGprFullEnv_has_f {e : SpecEntry}
    (hmem : e ∈ brepPureGprFullSpecs) (hnoex : e.noExit = false) :
    brepPureGprFullEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self brepPureGprFullSpecs_nodup_f).has_of_noExit_false hmem hnoex

@[expose] public section

/-- 5-arg `NativeArg` list matching `brep_check_bvh_cover_tree` (`[i64, i64, i64, i64, i64]`). -/
def brepBvhFullNativeArgs : List NativeArg :=
  [.ptr 0, .ptr 1, .imm 0, .ptr 2, .imm 0]

/-- 4-arg `NativeArg` list matching `brep_toponame_check_lineage` (`[i64, i64, i64, i64]`). -/
def brepLineageFullNativeArgs : List NativeArg :=
  [.ptr 0, .ptr 1, .imm 0, .imm 0]

/-- Exact Stage-3 Boolean face-lineage postcondition (definitionally equal to
`MasterSoundness.TopoLineageCertOk`, decoupled from `GroebnerSet3Bridge`/`QqbarMath`). -/
def TopoLineageFullOk (namesA namesB namesC : List TopoNameModel)
    (fmap : List FaceMapEntryModel) (featId : Nat) : Prop :=
  0 < fmap.length ∧
  featId < 2 ^ 32 ∧
  (fmap.filter fun e => e.kept == 1).length = namesC.length ∧
  (∀ (i : Nat) (hi : i < fmap.length),
    let e := fmap[i]'hi
    e.kept ≤ 1 ∧
    e.originShell ≤ 1 ∧
    (e.kept = 1 →
      e.outFace = ((fmap.take i).filter fun x => x.kept == 1).length ∧
      ∃ (hOut : e.outFace < namesC.length),
        let ch := namesC[e.outFace]'hOut
        (e.originShell = 0 ∧
          ∃ (hA : e.originFace < namesA.length),
            TopoLineagePreserved (namesA[e.originFace]'hA) ch e.flipOrient featId e.outFace) ∨
        (e.originShell = 1 ∧
          ∃ (hB : e.originFace < namesB.length),
            TopoLineagePreserved (namesB[e.originFace]'hB) ch e.flipOrient featId e.outFace))) ∧
  (∀ (j i : Nat) (hj : j < fmap.length) (hi : i < fmap.length),
    j ≠ i →
    (fmap[j]'hj).kept = 1 → (fmap[i]'hi).kept = 1 →
    (fmap[j]'hj).originShell = (fmap[i]'hi).originShell →
    (fmap[j]'hj).originFace = (fmap[i]'hi).originFace →
    ∀ (hOutJ : (fmap[j]'hj).outFace < namesC.length)
      (hOutI : (fmap[i]'hi).outFace < namesC.length),
      (namesC[(fmap[j]'hj).outFace]'hOutJ).key.cellRank ≠
        (namesC[(fmap[i]'hi).outFace]'hOutI).key.cellRank)

end

private theorem brepCheckBvhCoverTree_mem_mod :
    (⟨"brep_check_bvh_cover_tree",
      nativeSig brepBvhFullNativeArgs,
      [i64], brep_check_bvh_cover_tree.body⟩ : Fn) ∈ brepPureGprFullUnit.mod.fns := by
  change brep_check_bvh_cover_tree ∈ brepPureGprFullMod.fns
  simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepCertCheckV2_fns]

private theorem brepTopoNameCheckLineage_mem_mod :
    (⟨"brep_toponame_check_lineage",
      nativeSig brepLineageFullNativeArgs,
      [i64], brep_toponame_check_lineage.body⟩ : Fn) ∈ brepPureGprFullUnit.mod.fns := by
  change brep_toponame_check_lineage ∈ brepPureGprFullMod.fns
  simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepTopoName_fns]

private theorem brepPureGprFull_fn_wp {f : Fn} (hf : f ∈ brepPureGprFullMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepPureGprFullEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepPureGprFullEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepPureGprFullMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

public section

/-- **Full Multi-Level BVH Cover-Tree `nativeSpec` (`brepPureGprFullUnit`):**
Lifts `brep_check_bvh_cover_tree` over arbitrary-depth pointer-linked BVH trees
(`BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB`, supporting arbitrary `SPLIT_A` & `SPLIT_B`
internal nodes) directly into `brepPureGprFullUnit.nativeSpec`. -/
theorem brepCheckBvhCoverTree_full_nativeSpec
    {viewPtr itemsPtr stepsPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hWfA : BvhTreeCoverWf nodesA) (hWfB : BvhTreeCoverWf nodesB)
    (hIt56 : items.length < 2 ^ 56) (hSt56 : steps.length < 2 ^ 56)
    (hItemsDisj : ∀ it ∈ items,
      ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
        SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet)
    (hm : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
           DisjointItemArrayAt itemsPtr items ⋆
           BvhCoverStepArrayAt stepsPtr steps ⋆ R) m) :
    brepPureGprFullUnit.nativeSpec "brep_check_bvh_cover_tree"
      brepBvhFullNativeArgs
      (viewPtr, itemsPtr, BitVec.ofNat 64 items.length, stepsPtr, BitVec.ofNat 64 steps.length, ())
      m
      (fun rets m' =>
        m' = m ∧
        (rets.1 = 1#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 →
          ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
            SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet))
      X := by
  have hHas : brepPureGprFullEnv.Has "brep_check_bvh_cover_tree" brepCheckBvhCoverTreeSpec :=
    brepPureGprFullEnv_has_f
      (e := ⟨"brep_check_bvh_cover_tree", [i64, i64, i64, i64, i64], [i64],
        brepCheckBvhCoverTreeSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepCertCheckV2Specs]) rfl
  have hItToNat : (BitVec.ofNat 64 items.length).toNat = items.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hIt56 (by decide))]
  have hStToNat : (BitVec.ofNat 64 steps.length).toNat = steps.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hSt56 (by decide))]
  refine ⟨brep_check_bvh_cover_tree.body, brepCheckBvhCoverTree_mem_mod, ?_⟩
  exact brepPureGprFull_fn_wp brepCheckBvhCoverTree_mem_mod
    (hHas (viewPtr, itemsPtr, BitVec.ofNat 64 items.length,
        stepsPtr, BitVec.ofNat 64 steps.length, ()) m _ _
      ⟨nodesA, nodesB, surfsA, surfsB, items, steps, R, hWfA, hWfB,
        hItToNat.symm, hIt56, hStToNat.symm, hSt56, hItemsDisj, hm,
        fun rc hrc hdisj => ⟨rfl, hrc, hdisj⟩⟩)

/-- **Full Arbitrary `n_c > 0` `TopoName` Lineage `nativeSpec` (`brepPureGprFullUnit`):**
Lifts `brep_toponame_check_lineage` over arbitrary pointer-linked `namesA`, `namesB`, `namesC`
tables (`n_c = namesC.length` arbitrary, including `n_c > 0` with split sub-faces and orientation
flips) directly into `brepPureGprFullUnit.nativeSpec`. -/
theorem brepTopoNameCheckLineage_full_nativeSpec
    {viewPtr fmapPtr featId : BitVec 64}
    {namesA namesB namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hLenF : fmap.length < 2 ^ 58)
    (hView : TopoLineageViewAt viewPtr namesA namesB namesC m)
    (hFmap : (FaceMapArrayAt fmapPtr fmap ⋆ R) m) :
    brepPureGprFullUnit.nativeSpec "brep_toponame_check_lineage"
      brepLineageFullNativeArgs
      (viewPtr, fmapPtr, BitVec.ofNat 64 fmap.length, featId, ())
      m
      (fun rets m' =>
        m' = m ∧
        (rets.1 = 1#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 → TopoLineageFullOk namesA namesB namesC fmap featId.toNat))
      X := by
  have hHas : brepPureGprFullEnv.Has "brep_toponame_check_lineage" brepTopoNameCheckLineageSpec :=
    brepPureGprFullEnv_has_f
      (e := ⟨"brep_toponame_check_lineage", [i64, i64, i64, i64], [i64],
        brepTopoNameCheckLineageSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepTopoNameSpecs]) rfl
  refine ⟨brep_toponame_check_lineage.body, brepTopoNameCheckLineage_mem_mod, ?_⟩
  exact brepPureGprFull_fn_wp brepTopoNameCheckLineage_mem_mod
    (hHas (viewPtr, fmapPtr, BitVec.ofNat 64 fmap.length, featId, ()) m _ _
      ⟨namesA, namesB, namesC, fmap, R, hLenF, rfl, hView, hFmap,
        fun rc hrc hok => ⟨rfl, hrc, hok⟩⟩)

end

/-! ## 2. Completeness (`rc = 1#64`) QBE-IR WP & `nativeSpec` Theorems -/

@[expose] public section

/-- Structural validity predicate for a bottom-up multi-level BVH cover-tree certificate
(covering `LEAF`, `SPLIT_A`, and `SPLIT_B` steps terminating at root pair `(0, 0)`). -/
def FullBvhCoverStepsValid (nodesA nodesB : List BvhNodeModel)
    (items : List DisjointItemModel) (steps : List BvhCoverStepModel) : Prop :=
  0 < nodesA.length ∧ 0 < nodesB.length ∧ 0 < steps.length ∧
  (∀ (k : Nat) (hk : k < steps.length),
    let s := steps[k]'hk
    s.nodeA < nodesA.length ∧ s.nodeB < nodesB.length ∧
    ((s.kind = 0#32 ∧ ∃ hIdx : s.child0 < items.length,
        (items[s.child0]'hIdx).nodeA = s.nodeA ∧
        (items[s.child0]'hIdx).nodeB = s.nodeB) ∨
     (s.kind = 1#32 ∧ s.child0 < k ∧ s.child1 < k ∧
        ∃ (ha : s.nodeA < nodesA.length)
          (hc0 : s.child0 < steps.length) (hc1 : s.child1 < steps.length),
          ((nodesA[s.nodeA]'ha).flags &&& 1#32) = 0#32 ∧
          (steps[s.child0]'hc0).nodeA = (nodesA[s.nodeA]'ha).leftOrFirst ∧
          (steps[s.child0]'hc0).nodeB = s.nodeB ∧
          (steps[s.child1]'hc1).nodeA = (nodesA[s.nodeA]'ha).rightOrCnt ∧
          (steps[s.child1]'hc1).nodeB = s.nodeB) ∨
     (s.kind = 2#32 ∧ s.child0 < k ∧ s.child1 < k ∧
        ∃ (hb : s.nodeB < nodesB.length)
          (hc0 : s.child0 < steps.length) (hc1 : s.child1 < steps.length),
          ((nodesB[s.nodeB]'hb).flags &&& 1#32) = 0#32 ∧
          (steps[s.child0]'hc0).nodeA = s.nodeA ∧
          (steps[s.child0]'hc0).nodeB = (nodesB[s.nodeB]'hb).leftOrFirst ∧
          (steps[s.child1]'hc1).nodeA = s.nodeA ∧
          (steps[s.child1]'hc1).nodeB = (nodesB[s.nodeB]'hb).rightOrCnt))) ∧
  (∃ hLast : steps.length - 1 < steps.length,
    (steps[steps.length - 1]'hLast).nodeA = 0 ∧
    (steps[steps.length - 1]'hLast).nodeB = 0)

end

private theorem wp_load32_f {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_f {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem lt_pow64_of_56_f {n : Nat} (h : n < 2 ^ 56) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem lt_pow64_of_58_f {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem lt_pow64_of_32_f {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem bv64_ofNat_toNat_f {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv32_zext64_toNat_f (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (lt_pow64_of_32_f hn)]

private theorem bv64_mul_const_f (base k : BitVec 64) (c : Nat) :
    base + k * BitVec.ofNat 64 c = base + BitVec.ofNat 64 (c * k.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_mul_mod]

private theorem bv64_add1_toNat_f {k : BitVec 64} {n : Nat}
    (hk : k.toNat < n) (hn : n < 2 ^ 64) : (k + 1#64).toNat = k.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk hn)]

private theorem nat_sub_step_f {k : BitVec 64} {n : Nat}
    (hk : k.toNat < n) (hn : n < 2 ^ 64) : n - (k + 1#64).toNat < n - k.toNat := by
  rw [bv64_add1_toNat_f hk hn]
  exact Nat.sub_lt_sub_left hk (Nat.lt_succ_self _)

private theorem nat_le_succ_of_lt_f {k : BitVec 64} {n : Nat}
    (hk : k.toNat < n) (hn : n < 2 ^ 64) : (k + 1#64).toNat ≤ n := by
  rw [bv64_add1_toNat_f hk hn]; exact hk

private theorem nat_eq_zero_or_one_f {x : Nat} (h : x ≤ 1) : x = 0 ∨ x = 1 := by
  cases x with
  | zero => exact Or.inl rfl
  | succ x' =>
    cases x' with
    | zero => exact Or.inr rfl
    | succ x'' => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero x'')

private theorem nat_not_add_lt_f {k c : Nat} (h : k + c < c) : False :=
  Nat.not_lt_of_ge (Nat.le_add_left c k) h

private theorem sepArrayAt_split_f {α : Type} (stride : Nat)
    (elemAt : BitVec 64 → α → Mem 64 → Prop)
    (arrAt : BitVec 64 → List α → Mem 64 → Prop)
    (hNil : ∀ p, arrAt p [] = emp)
    (hCons : ∀ p x rest,
      arrAt p (x :: rest) = (elemAt p x ⋆ arrAt (p + BitVec.ofNat 64 stride) rest)) :
    ∀ {p : BitVec 64} (xs : List α) (i : Nat) (hi : i < xs.length),
      arrAt p xs =
        (elemAt (p + BitVec.ofNat 64 (stride * i)) (xs[i]'hi) ⋆
         (arrAt p (xs.take i) ⋆
          arrAt (p + BitVec.ofNat 64 (stride * (i + 1))) (xs.drop (i + 1))))
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | p, x :: rest, 0, _ => by
      funext m
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, Nat.zero_add, Nat.mul_one, hNil, hCons]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | p, x :: rest, i + 1, hi => by
      have ih := sepArrayAt_split_f stride elemAt arrAt hNil hCons
        (p := p + BitVec.ofNat 64 stride) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * i) =
          p + BitVec.ofNat 64 (stride * (i + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm stride, ← Nat.mul_succ]
      have h2 : p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * (i + 1)) =
          p + BitVec.ofNat 64 (stride * (i + 1 + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm stride, ← Nat.mul_succ]
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons, hCons]
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem bvhCoverStepArrayAt_loads_f {p : BitVec 64} {ss : List BvhCoverStepModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BvhCoverStepArrayAt p ss ⋆ R) m) (k : BitVec 64) (hk : k.toNat < ss.length) :
    let s := ss[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    s.nodeA < 2 ^ 32 ∧ s.nodeB < 2 ^ 32 ∧ s.child0 < 2 ^ 32 ∧ s.child1 < 2 ^ 32 ∧
    loadVal m i32 q = some s.kind ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 s.nodeA) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 s.nodeB) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 s.child0) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 s.child1) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) :=
    bv64_mul_const_f p k 32
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := sepArrayAt_split_f 32 BvhCoverStepAt BvhCoverStepArrayAt
    (fun _ => rfl) (fun _ _ _ => rfl) (p := p) ss k.toNat hk
  let RestS : Mem 64 → Prop :=
    BvhCoverStepArrayAt p (ss.take k.toNat) ⋆
    BvhCoverStepArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1))) (ss.drop (k.toNat + 1)) ⋆ R
  have hm1 : (BvhCoverStepAt q (ss[k.toNat]'hk) ⋆ RestS) m := by
    rw [hsp] at hm; dsimp [RestS]; fperm hm
  rcases sep_iff.mp hm1 with ⟨mS, mR, hd, hu, ⟨hA, hB, hC0, hC1, hCs⟩, hmR⟩
  have hflat : (cell (t := i32) q (ss[k.toNat]'hk).kind ⋆
      cell (t := i32) (q + 4#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).nodeA) ⋆
      cell (t := i32) (q + 8#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).nodeB) ⋆
      cell (t := i32) (q + 12#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).child0) ⋆
      cell (t := i32) (q + 16#64) (BitVec.ofNat 32 (ss[k.toNat]'hk).child1) ⋆
      cell (t := i32) (q + 20#64) (ss[k.toNat]'hk).pad0 ⋆
      cell64 (q + 24#64) (ss[k.toNat]'hk).pad1 ⋆ RestS) m := by
    have h0 := sep_iff.mpr ⟨mS, mR, hd, hu, hCs, hmR⟩; fperm h0
  refine ⟨hA, hB, hC0, hC1, loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat), loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat), loadVal_cell (by decide) (by fperm hflat)⟩

private theorem disjointItemArrayAt_loads_f {p : BitVec 64} {its : List DisjointItemModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (DisjointItemArrayAt p its ⋆ R) m) (k : BitVec 64) (hk : k.toNat < its.length) :
    let it := its[k.toNat]'hk
    let q := p + k * (40 : BitVec 64)
    it.nodeA < 2 ^ 32 ∧ it.nodeB < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 it.nodeA) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 it.nodeB) := by
  dsimp only
  have hptr : p + k * (40 : BitVec 64) = p + BitVec.ofNat 64 (40 * k.toNat) :=
    bv64_mul_const_f p k 40
  rw [hptr]
  let q := p + BitVec.ofNat 64 (40 * k.toNat)
  have hsp := sepArrayAt_split_f 40 DisjointItemAt DisjointItemArrayAt
    (fun _ => rfl) (fun _ _ _ => rfl) (p := p) its k.toNat hk
  let RestI : Mem 64 → Prop :=
    DisjointItemArrayAt p (its.take k.toNat) ⋆
    DisjointItemArrayAt (p + BitVec.ofNat 64 (40 * (k.toNat + 1))) (its.drop (k.toNat + 1)) ⋆ R
  have hm1 : (DisjointItemAt q (its[k.toNat]'hk) ⋆ RestI) m := by
    rw [hsp] at hm; dsimp [RestI]; fperm hm
  rcases sep_iff.mp hm1 with ⟨mI, mR, hd, hu, ⟨hA, hB, hCi⟩, hmR⟩
  have hflat : (cell (t := i32) q (BitVec.ofNat 32 (its[k.toNat]'hk).nodeA) ⋆
      cell (t := i32) (q + 4#64) (BitVec.ofNat 32 (its[k.toNat]'hk).nodeB) ⋆
      cell (t := i32) (q + 8#64) (its[k.toNat]'hk).reason ⋆
      cell (t := i32) (q + 12#64) (its[k.toNat]'hk).meta32 ⋆
      cell64 (q + 16#64) (its[k.toNat]'hk).sepNx ⋆
      cell64 (q + 24#64) (its[k.toNat]'hk).sepNy ⋆
      cell64 (q + 32#64) (its[k.toNat]'hk).sepNz ⋆ RestI) m := by
    have h0 := sep_iff.mpr ⟨mI, mR, hd, hu, hCi, hmR⟩; fperm h0
  refine ⟨hA, hB, loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat)⟩

private theorem bvhNodeArrayAt_loads_f {p : BitVec 64} {surfs : List (Pt3 → CReal)}
    {ns : List BvhNodeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BvhNodeArrayAt p surfs ns ⋆ R) m) (k : BitVec 64) (hk : k.toNat < ns.length) :
    let n := ns[k.toNat]'hk
    let q := p + k * (64 : BitVec 64)
    n.leftOrFirst < 2 ^ 32 ∧ n.rightOrCnt < 2 ^ 32 ∧
    loadVal m i32 (q + 48#64) = some (BitVec.ofNat 32 n.leftOrFirst) ∧
    loadVal m i32 (q + 52#64) = some (BitVec.ofNat 32 n.rightOrCnt) ∧
    loadVal m i32 (q + 56#64) = some n.flags := by
  dsimp only
  have hptr : p + k * (64 : BitVec 64) = p + BitVec.ofNat 64 (64 * k.toNat) :=
    bv64_mul_const_f p k 64
  rw [hptr]
  let q := p + BitVec.ofNat 64 (64 * k.toNat)
  have hsp := sepArrayAt_split_f 64
    (fun a n => BvhNodeAt a n surfs) (fun a => BvhNodeArrayAt a surfs)
    (fun _ => rfl) (fun _ _ _ => rfl) (p := p) ns k.toNat hk
  let RestN : Mem 64 → Prop :=
    BvhNodeArrayAt p surfs (ns.take k.toNat) ⋆
    BvhNodeArrayAt (p + BitVec.ofNat 64 (64 * (k.toNat + 1))) surfs (ns.drop (k.toNat + 1)) ⋆ R
  have hm1 : (BvhNodeAt q (ns[k.toNat]'hk) surfs ⋆ RestN) m := by
    rw [hsp] at hm; dsimp [RestN]; fperm hm
  rcases sep_iff.mp hm1 with ⟨mN, mR, hd, hu, ⟨pad, hL, hR, _, _, hCn⟩, hmR⟩
  have hflat : (IvBox3RawAt q (ns[k.toNat]'hk).bbox ⋆
      cell (t := i32) (q + 48#64) (BitVec.ofNat 32 (ns[k.toNat]'hk).leftOrFirst) ⋆
      cell (t := i32) (q + 52#64) (BitVec.ofNat 32 (ns[k.toNat]'hk).rightOrCnt) ⋆
      cell (t := i32) (q + 56#64) (ns[k.toNat]'hk).flags ⋆
      cell (t := i32) (q + 60#64) pad ⋆ RestN) m := by
    have h0 := sep_iff.mpr ⟨mN, mR, hd, hu, hCn, hmR⟩; fperm h0
  refine ⟨hL, hR, loadVal_cell (by decide) (by fperm hflat),
    loadVal_cell (by decide) (by fperm hflat), loadVal_cell (by decide) (by fperm hflat)⟩

private theorem faceMapArrayAt_loads_f {p : BitVec 64} {es : List FaceMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FaceMapArrayAt p es ⋆ R) m) (k : BitVec 64) (hk : k.toNat < es.length) :
    let e := es[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    e.originShell < 2 ^ 32 ∧ e.originFace < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outFace < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 e.originShell) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 e.originFace) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 e.kept) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 e.outFace) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 e.flipOrient) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) :=
    bv64_mul_const_f p k 32
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := sepArrayAt_split_f 32 FaceMapEntryAt FaceMapArrayAt
    (fun _ => rfl) (fun _ _ _ => rfl) (p := p) es k.toNat hk
  have hm1 : (FaceMapEntryAt q (es[k.toNat]'hk) ⋆
      (FaceMapArrayAt p (es.take k.toNat) ⋆
       FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mE, mR, hd, hu, hE, hmR⟩
  rcases hE with ⟨hSh, hOf, _, hKp, hOut, hFl, _, _, hArr⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (es[k.toNat]'hk).originShell, BitVec.ofNat 32 (es[k.toNat]'hk).originFace
      , BitVec.ofNat 32 (es[k.toNat]'hk).inOther, BitVec.ofNat 32 (es[k.toNat]'hk).kept
      , BitVec.ofNat 32 (es[k.toNat]'hk).outFace, BitVec.ofNat 32 (es[k.toNat]'hk).flipOrient
      , BitVec.ofNat 32 (es[k.toNat]'hk).uvLoopsOk, BitVec.ofNat 32 (es[k.toNat]'hk).noCrossOk ] ⋆
      (FaceMapArrayAt p (es.take k.toNat) ⋆
       FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩
  refine ⟨hSh, hOf, hKp, hOut, hFl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 4) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 5) (by decide) (by simp) harr

private theorem wp_bvh_load_internal_ok {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {bvh idx : BitVec 64} {fl lv rv : BitVec 32}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hFl : loadVal m i32 (bvh + idx * 64#64 + 56#64) = some fl)
    (hL : loadVal m i32 (bvh + idx * 64#64 + 48#64) = some lv)
    (hR : loadVal m i32 (bvh + idx * 64#64 + 52#64) = some rv)
    (hInt : fl &&& 1#32 = 0#32)
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 lv, ()) (BitVec.zeroExtend 64 rv, ())) m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (.var idx, .imm 64, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var bvh, .var p1.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var p2.1, .imm 56, ()) } fun p3 =>
       .load i32 (.var p3.1) fun ld1 =>
       .let_ { sig := [i32, i32], code := OpCode.and i32,
               args := (.var ld1, .imm 1, ()) } fun p4 =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (.var p4.1, .imm 0, ()) } fun p5 =>
       .jnz (.var p5.1) (.ret (.imm 6, ()))
         (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (.var idx, .imm 64, ()) } fun q1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var bvh, .var q1.1, ()) } fun q2 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var q2.1, .imm 48, ()) } fun q3 =>
          .load i32 (.var q3.1) fun ld2 =>
          .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ld2, ()) } fun pl =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (.var idx, .imm 64, ()) } fun r1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var bvh, .var r1.1, ()) } fun r2 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (.var r2.1, .imm 52, ()) } fun r3 =>
          .load i32 (.var r3.1) fun ld3 =>
          .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ld3, ()) } fun pr =>
          k pl pr)) m := by
  fsteps_straight; refine wp_load32_f hFl ?_
  fsteps_straight
  fguard_split hNe, _ => exact absurd hInt hNe
  fsteps_straight; refine wp_load32_f hL ?_
  fsteps_straight; refine wp_load32_f hR ?_
  fsteps_straight; exact hk

private theorem wp_check_u32_zext_eq_ok {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base idx expected : BitVec 64} {stride off : Nat} {v : BitVec 32}
    {k : Expr Val Cont [i64]}
    (hLd : loadVal m i32 (base + idx * BitVec.ofNat 64 stride + BitVec.ofNat 64 off) = some v)
    (hEq : BitVec.zeroExtend 64 v = expected)
    (hk : wp Γ Q X k m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (.var idx, .imm stride, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var base, .var p1.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (.var p2.1, .imm off, ()) } fun p3 =>
       .load i32 (.var p3.1) fun ld =>
       .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ld, ()) } fun vz =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (.var vz.1, .var expected, ()) } fun cmp =>
       .jnz (.var cmp.1) (.ret (.imm 6, ())) k) m := by
  fsteps_straight; refine wp_load32_f hLd ?_
  fsteps_straight
  fguard_split hNe, _ => exact absurd hEq hNe
  fsteps_straight; exact hk

private theorem bv64_zext32_not_ge_of_lt {x bound : Nat} (hx : x < 2 ^ 32) (hb : bound < 2 ^ 56)
    (hlt : x < bound) : ¬ (bound % 2 ^ 64 ≤ x % 2 ^ 32 % 2 ^ 64) := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (lt_pow64_of_32_f hx),
    Nat.mod_eq_of_lt (lt_pow64_of_56_f hb)]
  exact Nat.not_le_of_gt hlt

private theorem bv64_zext32_not_ge_raw {x bound : Nat} (hx : x < 2 ^ 32) (hlt : x < bound) :
    ¬ (bound ≤ x % 2 ^ 32 % 2 ^ 64) := by
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (lt_pow64_of_32_f hx)]
  exact Nat.not_le_of_gt hlt

private theorem bv64_ofNat_ne0_of_pos {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 56) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_pow64_of_56_f hlt)] at h1
  exact Nat.ne_of_gt hpos h1

/-- **Completeness WP for `brep_check_bvh_cover_tree`:**
Any valid bottom-up multi-level BVH cover-tree certificate (`FullBvhCoverStepsValid`, including
arbitrary `SPLIT_A` and `SPLIT_B` internal steps) provably returns `BREP_OK (1#64)`! -/
public theorem brep_check_bvh_cover_tree_ok_wp (Γ : Env)
    {viewPtr itemsPtr stepsPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hIt56 : items.length < 2 ^ 56) (hSt56 : steps.length < 2 ^ 56)
    (hValid : FullBvhCoverStepsValid nodesA nodesB items steps)
    (hm : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
           DisjointItemArrayAt itemsPtr items ⋆
           BvhCoverStepArrayAt stepsPtr steps ⋆ R) m) :
    Func.wp Γ brep_check_bvh_cover_tree.body
      (viewPtr, itemsPtr, BitVec.ofNat 64 items.length, stepsPtr, BitVec.ofNat 64 steps.length, ())
      m (fun rets m' => m' = m ∧ rets.1 = 1#64) (fun _ _ _ _ => False) := by
  dsimp [brep_check_bvh_cover_tree]
  rcases hValid with ⟨hAPos, hBPos, hStPos, hStepsOk, hLastLt, hLastA0, hLastB0⟩
  have hmUnp : ∃ (pa pb sa sb : BitVec 64),
      nodesA.length < 2 ^ 56 ∧ nodesB.length < 2 ^ 56 ∧
      (cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
       cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
       cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
       cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
       BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
       SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆ BvhCoverStepArrayAt stepsPtr steps ⋆ R) m := by
    have hm1 : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
        (DisjointItemArrayAt itemsPtr items ⋆ BvhCoverStepArrayAt stepsPtr steps ⋆ R)) m := by
      fperm hm
    rcases sep_iff.mp hm1 with ⟨mV, mRest, hd, hu, ⟨pa, pb, sa, sb, hA56, hB56, _, _, hV⟩, hmRest⟩
    refine ⟨pa, pb, sa, sb, hA56, hB56, ?_⟩
    have h0 := sep_iff.mpr ⟨mV, mRest, hd, hu, hV, hmRest⟩; fperm h0
  rcases hmUnp with ⟨pa, pb, sa, sb, hA56, hB56, hmRaw⟩
  clear hm
  have hItLen : (BitVec.ofNat 64 items.length).toNat = items.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_56_f hIt56)
  have hStLen : (BitVec.ofNat 64 steps.length).toNat = steps.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_56_f hSt56)
  have hALen : (BitVec.ofNat 64 nodesA.length).toNat = nodesA.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_56_f hA56)
  have hBLen : (BitVec.ofNat 64 nodesB.length).toNat = nodesB.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_56_f hB56)
  have hLdPa : loadVal m i64 viewPtr = some pa :=
    loadVal_cell64 (fperm% hmRaw : (cell64 viewPtr pa ⋆ _) m)
  have hLdPb : loadVal m i64 (viewPtr + 8#64) = some pb :=
    loadVal_cell64 (fperm% hmRaw : (cell64 (viewPtr + 8#64) pb ⋆ _) m)
  have hLdNa : loadVal m i64 (viewPtr + 32#64) = some (BitVec.ofNat 64 nodesA.length) :=
    loadVal_cell64 (fperm% hmRaw :
      (cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆ _) m)
  have hLdNb : loadVal m i64 (viewPtr + 40#64) = some (BitVec.ofNat 64 nodesB.length) :=
    loadVal_cell64 (fperm% hmRaw :
      (cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆ _) m)
  let BaseV : Mem 64 → Prop :=
    cell64 viewPtr pa ⋆ cell64 (viewPtr + 8#64) pb ⋆
    cell64 (viewPtr + 16#64) sa ⋆ cell64 (viewPtr + 24#64) sb ⋆
    cell64 (viewPtr + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
    cell64 (viewPtr + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
    SurfProxyArrayAt sa surfsA ⋆ SurfProxyArrayAt sb surfsB ⋆ R
  have hmSteps : (BvhCoverStepArrayAt stepsPtr steps ⋆
      (BaseV ⋆ BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
       DisjointItemArrayAt itemsPtr items)) m := by dsimp [BaseV]; exact fperm% hmRaw
  have hmItems : (DisjointItemArrayAt itemsPtr items ⋆
      (BaseV ⋆ BvhNodeArrayAt pa surfsA nodesA ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆
       BvhCoverStepArrayAt stepsPtr steps)) m := by dsimp [BaseV]; exact fperm% hmRaw
  have hmNodesA : (BvhNodeArrayAt pa surfsA nodesA ⋆
      (BaseV ⋆ BvhNodeArrayAt pb surfsB nodesB ⋆ DisjointItemArrayAt itemsPtr items ⋆
       BvhCoverStepArrayAt stepsPtr steps)) m := by dsimp [BaseV]; exact fperm% hmRaw
  have hmNodesB : (BvhNodeArrayAt pb surfsB nodesB ⋆
      (BaseV ⋆ BvhNodeArrayAt pa surfsA nodesA ⋆ DisjointItemArrayAt itemsPtr items ⋆
       BvhCoverStepArrayAt stepsPtr steps)) m := by dsimp [BaseV]; exact fperm% hmRaw
  unfold Func.wp brep_check_bvh_cover_tree_body; dsimp only
  fsteps_straight
  fguard_split hSt0, _ => exact absurd hSt0 (bv64_ofNat_ne0_of_pos hStPos hSt56)
  fsteps_straight; refine wp_load64_f hLdNa ?_
  fsteps_straight
  fguard_split hA0, _ => exact absurd hA0 (bv64_ofNat_ne0_of_pos hAPos hA56)
  fsteps_straight; refine wp_load64_f hLdNb ?_
  fsteps_straight
  fguard_split hB0, _ => exact absurd hB0 (bv64_ofNat_ne0_of_pos hBPos hB56)
  fsteps_straight; refine wp_load64_f hLdPa ?_
  fsteps_straight; refine wp_load64_f hLdPb ?_
  fsteps_straight; refine wp_load64_f hLdNa ?_
  fsteps_straight; refine wp_load64_f hLdNb ?_
  fsteps_straight
  floop_inv
    (inv := fun (k, ()) ml => ml = m ∧ k.toNat ≤ steps.length)
    (μ := fun (k, ()) => steps.length - k.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _⟩
  · rename_i ih hkLe
    fguard => hkLtBv hkGeBv
    · have hkLt : k.toNat < steps.length := by rwa [hStLen] at hkLtBv
      rcases bvhCoverStepArrayAt_loads_f hmSteps k hkLt with
        ⟨hNa32, hNb32, hC032, hC132, hLdKind, hLdNaS, hLdNbS, hLdC0, hLdC1⟩
      rcases hStepsOk k.toNat hkLt with ⟨hna, hnb, hKindCases⟩
      let st := steps[k.toNat]'hkLt
      fsteps_straight; refine wp_load32_f hLdKind ?_
      fsteps_straight; refine wp_load32_f hLdNaS ?_
      fsteps_straight; refine wp_load32_f hLdNbS ?_
      fsteps_straight
      fguard_split hNaGe, _ =>
        rw [bv32_zext64_toNat_f _ hNa32, hALen] at hNaGe
        exact False.elim (Nat.not_le_of_gt hna hNaGe)
      fguard_split hNbGe, _ =>
        rw [bv32_zext64_toNat_f _ hNb32, hBLen] at hNbGe
        exact False.elim (Nat.not_le_of_gt hnb hNbGe)
      fsteps_straight
      apply wp_join_group (ts := []) (P := fun _ ml => m = ml)
      · rintro _J0 ⟨⟩ ml rfl
        dsimp only [Blocks.get]; fsteps_straight
        exact ih (k + 1#64, ()) m (nat_sub_step_f hkLt (lt_pow64_of_56_f hSt56))
          ⟨rfl, nat_le_succ_of_lt_f hkLt (lt_pow64_of_56_f hSt56)⟩
      · intro J0 hJ0
        fguard => hk0 hkNe0
        · -- BREP_COVER_LEAF (kind == 0)
          rcases hKindCases with ⟨_, hIdxLt, hEqA, hEqB⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · let idxBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
            have hIdxToNat : idxBv.toNat = st.child0 := bv32_zext64_toNat_f _ hC032
            rcases disjointItemArrayAt_loads_f hmItems idxBv (hIdxToNat.symm ▸ hIdxLt) with
              ⟨_, _, hLdItA, hLdItB⟩
            fsteps_straight; refine wp_load32_f hLdC0 ?_
            fsteps_straight
            fguard_split hIdxGe, _ =>
              rw [bv32_zext64_toNat_f _ hC032, hItLen] at hIdxGe
              exact False.elim (Nat.not_le_of_gt hIdxLt hIdxGe)
            fsteps_straight; refine wp_load32_f hLdItA ?_
            fsteps_straight
            fguard_split hItANe, _ =>
              exact False.elim (hItANe (by simp [hIdxToNat, st, hEqA]))
            fsteps_straight; refine wp_load32_f hLdItB ?_
            fsteps_straight
            fguard_split hItBNe, _ =>
              exact False.elim (hItBNe (by simp [hIdxToNat, st, hEqB]))
            fsteps_straight; exact hJ0 () m rfl
          · exact absurd hk0 (by rw [h1]; decide)
          · exact absurd hk0 (by rw [h2]; decide)
        · -- SPLIT_A (1) or SPLIT_B (2)
          rcases hKindCases with ⟨h0, _⟩ |
              ⟨h1, hC0Lt, hC1Lt, ha', hc0', hc1', hIntA, hS0A, hS0B, hS1A, hS1B⟩ |
              ⟨h2, hC0Lt, hC1Lt, hb', hc0', hc1', hIntB, hS0A, hS0B, hS1A, hS1B⟩
          · exact absurd h0 hkNe0
          · let c0Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
            let c1Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child1)
            let naBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeA)
            have hC0ToNat : c0Bv.toNat = st.child0 := bv32_zext64_toNat_f _ hC032
            have hC1ToNat : c1Bv.toNat = st.child1 := bv32_zext64_toNat_f _ hC132
            have hNaToNat : naBv.toNat = st.nodeA := bv32_zext64_toNat_f _ hNa32
            rcases bvhCoverStepArrayAt_loads_f hmSteps c0Bv (hC0ToNat.symm ▸ hc0') with
              ⟨_, _, _, _, _, hLdS0A, hLdS0B, _, _⟩
            rcases bvhCoverStepArrayAt_loads_f hmSteps c1Bv (hC1ToNat.symm ▸ hc1') with
              ⟨_, _, _, _, _, hLdS1A, hLdS1B, _, _⟩
            rcases bvhNodeArrayAt_loads_f hmNodesA naBv (hNaToNat.symm ▸ ha') with
              ⟨_, _, hLdLA, hLdRA, hLdFlA⟩
            fsteps_straight; refine wp_load32_f hLdC0 ?_
            fsteps_straight; refine wp_load32_f hLdC1 ?_
            fsteps_straight
            fguard_split hC0Ge, _ =>
              rw [bv32_zext64_toNat_f _ hC032] at hC0Ge
              exact False.elim (Nat.not_le_of_gt hC0Lt hC0Ge)
            fguard_split hC1Ge, _ =>
              rw [bv32_zext64_toNat_f _ hC132] at hC1Ge
              exact False.elim (Nat.not_le_of_gt hC1Lt hC1Ge)
            fsteps_straight
            apply wp_join_group (ts := []) (P := fun _ ml => m = ml)
            · rintro _J1 ⟨⟩ ml rfl
              dsimp only [Blocks.get]; fsteps_straight; exact hJ0 () m rfl
            · intro J1 hJ1
              fguard
              refine wp_bvh_load_internal_ok hLdFlA hLdLA hLdRA
                (by simp [hNaToNat, st, hIntA])
                (wp_check_u32_zext_eq_ok (stride := 32) (off := 4) hLdS0A
                  (by simp [hC0ToNat, hNaToNat, st, hS0A])
                (wp_check_u32_zext_eq_ok (stride := 32) (off := 8) hLdS0B
                  (by simp [hC0ToNat, st, hS0B])
                (wp_check_u32_zext_eq_ok (stride := 32) (off := 4) hLdS1A
                  (by simp [hC1ToNat, hNaToNat, st, hS1A])
                (wp_check_u32_zext_eq_ok (stride := 32) (off := 8) hLdS1B
                  (by simp [hC1ToNat, st, hS1B])
                  (by fsteps_straight; exact hJ1 () m rfl)))))
          · let c0Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
            let c1Bv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child1)
            let nbBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeB)
            have hC0ToNat : c0Bv.toNat = st.child0 := bv32_zext64_toNat_f _ hC032
            have hC1ToNat : c1Bv.toNat = st.child1 := bv32_zext64_toNat_f _ hC132
            have hNbToNat : nbBv.toNat = st.nodeB := bv32_zext64_toNat_f _ hNb32
            rcases bvhCoverStepArrayAt_loads_f hmSteps c0Bv (hC0ToNat.symm ▸ hc0') with
              ⟨_, _, _, _, _, hLdS0A, hLdS0B, _, _⟩
            rcases bvhCoverStepArrayAt_loads_f hmSteps c1Bv (hC1ToNat.symm ▸ hc1') with
              ⟨_, _, _, _, _, hLdS1A, hLdS1B, _, _⟩
            rcases bvhNodeArrayAt_loads_f hmNodesB nbBv (hNbToNat.symm ▸ hb') with
              ⟨_, _, hLdLB, hLdRB, hLdFlB⟩
            fsteps_straight; refine wp_load32_f hLdC0 ?_
            fsteps_straight; refine wp_load32_f hLdC1 ?_
            fsteps_straight
            fguard_split hC0Ge, _ =>
              rw [bv32_zext64_toNat_f _ hC032] at hC0Ge
              exact False.elim (Nat.not_le_of_gt hC0Lt hC0Ge)
            fguard_split hC1Ge, _ =>
              rw [bv32_zext64_toNat_f _ hC132] at hC1Ge
              exact False.elim (Nat.not_le_of_gt hC1Lt hC1Ge)
            fsteps_straight
            apply wp_join_group (ts := []) (P := fun _ ml => m = ml)
            · rintro _J1 ⟨⟩ ml rfl
              dsimp only [Blocks.get]; fsteps_straight; exact hJ0 () m rfl
            · intro J1 hJ1
              fguard => hkEq1 _
              · exact absurd hkEq1 (by rw [h2]; decide)
              · fsteps_straight
                fguard
                refine wp_bvh_load_internal_ok hLdFlB hLdLB hLdRB
                  (by simp [hNbToNat, st, hIntB])
                  (wp_check_u32_zext_eq_ok (stride := 32) (off := 4) hLdS0A
                    (by simp [hC0ToNat, st, hS0A])
                  (wp_check_u32_zext_eq_ok (stride := 32) (off := 8) hLdS0B
                    (by simp [hC0ToNat, hNbToNat, st, hS0B])
                  (wp_check_u32_zext_eq_ok (stride := 32) (off := 4) hLdS1A
                    (by simp [hC1ToNat, st, hS1A])
                  (wp_check_u32_zext_eq_ok (stride := 32) (off := 8) hLdS1B
                    (by simp [hC1ToNat, hNbToNat, st, hS1B])
                    (by fsteps_straight; exact hJ1 () m rfl)))))
    · have hLastToNat : (BitVec.ofNat 64 steps.length - 1#64).toNat = steps.length - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hStLen]; exact hStPos)), hStLen]; rfl
      rcases bvhCoverStepArrayAt_loads_f hmSteps (BitVec.ofNat 64 steps.length - 1#64)
          (hLastToNat.symm ▸ hLastLt) with
        ⟨_, _, _, _, _, hLdLastA, hLdLastB, _, _⟩
      fsteps_straight; refine wp_load32_f hLdLastA ?_
      fsteps_straight
      fguard_split hLastANe, _ => exact False.elim (hLastANe (by simp [hLastToNat, hLastA0]))
      fsteps_straight; refine wp_load32_f hLdLastB ?_
      fsteps_straight
      fguard_split hLastBNe, _ => exact False.elim (hLastBNe (by simp [hLastToNat, hLastB0]))
      fsteps_straight; exact ⟨rfl, rfl⟩

/-- **Completeness `nativeSpec` for `brep_check_bvh_cover_tree` (`rc = 1#64`).** -/
public theorem brepCheckBvhCoverTree_ok_nativeSpec
    {viewPtr itemsPtr stepsPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hIt56 : items.length < 2 ^ 56) (hSt56 : steps.length < 2 ^ 56)
    (hValid : FullBvhCoverStepsValid nodesA nodesB items steps)
    (hm : (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
           DisjointItemArrayAt itemsPtr items ⋆
           BvhCoverStepArrayAt stepsPtr steps ⋆ R) m) :
    brepPureGprFullUnit.nativeSpec "brep_check_bvh_cover_tree"
      brepBvhFullNativeArgs
      (viewPtr, itemsPtr, BitVec.ofNat 64 items.length, stepsPtr, BitVec.ofNat 64 steps.length, ())
      m (fun rets m' => m' = m ∧ rets.1 = 1#64) X :=
  ⟨brep_check_bvh_cover_tree.body, brepCheckBvhCoverTree_mem_mod,
    brep_check_bvh_cover_tree_ok_wp brepPureGprFullEnv hIt56 hSt56 hValid hm⟩

private theorem bv64_mul32_f (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change (i.toNat * 32) % 2 ^ 64 = (32 * i.toNat) % 2 ^ 64
  rw [Nat.mul_comm]

private theorem bv64_xor_bit_f (p f : Nat) (hp : p ≤ 1) (hf : f ≤ 1) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 (if f = 0 then p else 1 - p)) =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 p) ^^^ BitVec.zeroExtend 64 (BitVec.ofNat 32 f) := by
  rcases nat_eq_zero_or_one_f hp with rfl | rfl <;>
    rcases nat_eq_zero_or_one_f hf with rfl | rfl <;> decide

private theorem filter_take_succ_len_f {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]

private theorem filter_take_len_le_f {α : Type} (p : α → Bool) (xs : List α) (i : Nat) :
    ((xs.take i).filter p).length ≤ i :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; exact Nat.min_le_left _ _)

private theorem zext32_not_gt_const_f {a c : Nat} (ha : a < 2 ^ 32) (hle : a ≤ c) :
    ¬ c < (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat := by
  rw [bv32_zext64_toNat_f _ ha]; exact Nat.not_lt_of_ge hle

private theorem zext32_eq_of_eq_f {a b : Nat} (h : a = b) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) := by
  rw [h]

private theorem zext32_eq_bv64_f {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) (h : a = b.toNat) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b := by
  apply BitVec.eq_of_toNat_eq; rw [bv32_zext64_toNat_f _ ha, h]

private theorem bv32_ofNat_ne_f {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact hne h1

private theorem zext32_eq_const_iff_f {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 c ↔ a = c := by
  constructor
  · intro h; have h1 := congrArg BitVec.toNat h
    rwa [bv32_zext64_toNat_f _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h1
  · intro h; subst h; apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_f _ ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_pow64_of_32_f ha)]

private noncomputable abbrev eLd64OffF {rs : List Ty} (p off : BitVec 64)
    (k : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm off, ())) fun a =>
  Expr.load i64 (Arg.var a.1) k

private noncomputable abbrev eLd32ZF {rs : List Ty} (p off : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm off, ())) fun a =>
  Expr.load i32 (Arg.var a.1) fun r =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var r, ())) k

private noncomputable abbrev eIdx32ZF {rs : List Ty} (fp idx off : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm 32#64, ())) fun m =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp, Arg.var m.1, ())) fun a =>
  eLd32ZF a.1 off k

private noncomputable abbrev eJnzRetF (op : CmpOp) (a b : Arg Val i64) (retV : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool rfl) (a, b, ())) fun c =>
  Expr.jnz (Arg.var c.1) (Expr.ret (Arg.imm retV, ())) k

private theorem wp_load6_view_f {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {vp pa pb pc na nb nc : BitVec 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont rs}
    (lv0 : loadVal m i64 vp = some pa) (lv1 : loadVal m i64 (vp + 8#64) = some pb)
    (lv2 : loadVal m i64 (vp + 16#64) = some pc) (lv3 : loadVal m i64 (vp + 24#64) = some na)
    (lv4 : loadVal m i64 (vp + 32#64) = some nb) (lv5 : loadVal m i64 (vp + 40#64) = some nc)
    (hk : wp Γ Q X (k pa pb pc na nb nc) m) :
    wp Γ Q X (Expr.load i64 (Arg.var vp) fun v0 => eLd64OffF vp 8#64 fun v1 =>
      eLd64OffF vp 16#64 fun v2 => eLd64OffF vp 24#64 fun v3 =>
      eLd64OffF vp 32#64 fun v4 => eLd64OffF vp 40#64 fun v5 => k v0 v1 v2 v3 v4 v5) m := by
  dsimp only [eLd64OffF]
  apply wp_load64_f lv0; fsteps_straight; apply wp_load64_f lv1; fsteps_straight
  apply wp_load64_f lv2; fsteps_straight; apply wp_load64_f lv3; fsteps_straight
  apply wp_load64_f lv4; fsteps_straight; apply wp_load64_f lv5; exact hk

private theorem wp_check_u32_eq_off_ok {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pc pp off : BitVec 64} {vc vp : Nat} {k : Expr Val Cont [i64]}
    (lc : loadVal m i32 (pc + off) = some (BitVec.ofNat 32 vc))
    (lp : loadVal m i32 (pp + off) = some (BitVec.ofNat 32 vp))
    (heq : vc = vp) (hk : wp Γ Q X k m) :
    wp Γ Q X (eLd32ZF pc off fun zc => eLd32ZF pp off fun zp =>
      eJnzRetF CmpOp.ne (Arg.var zc.1) (Arg.var zp.1) 6#64 k) m := by
  subst heq
  dsimp only [eLd32ZF, eJnzRetF]
  fsteps_straight; apply wp_load32_f lc; fsteps_straight; apply wp_load32_f lp
  fguard; exact hk

private theorem wp_check_u32_eq_zero_ok {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pc pp : BitVec 64} {vc vp : Nat} {k : Expr Val Cont [i64]}
    (lc : loadVal m i32 pc = some (BitVec.ofNat 32 vc))
    (lp : loadVal m i32 pp = some (BitVec.ofNat 32 vp))
    (heq : vc = vp) (hk : wp Γ Q X k m) :
    wp Γ Q X
      (Expr.load i32 (Arg.var pc) fun rc =>
       Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var rc, ())) fun zc =>
       Expr.load i32 (Arg.var pp) fun rp =>
       Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var rp, ())) fun zp =>
       eJnzRetF CmpOp.ne (Arg.var zc.1) (Arg.var zp.1) 6#64 k) m := by
  subst heq
  dsimp only [eJnzRetF]
  apply wp_load32_f lc; fsteps_straight; apply wp_load32_f lp
  fguard; exact hk

private theorem wp_check_u32_val_off_ok {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {pc off expVal : BitVec 64} {vc : Nat} {k : Expr Val Cont [i64]}
    (lc : loadVal m i32 (pc + off) = some (BitVec.ofNat 32 vc))
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 vc) = expVal)
    (hk : wp Γ Q X k m) :
    wp Γ Q X (eLd32ZF pc off fun zc =>
      eJnzRetF CmpOp.ne (Arg.var zc.1) (Arg.var expVal) 6#64 k) m := by
  dsimp only [eLd32ZF, eJnzRetF]
  fsteps_straight; apply wp_load32_f lc
  fguard; exact hk

/-- **Completeness WP for `brep_toponame_check_lineage` (Arbitrary `n_c > 0`):**
Any valid Boolean face-lineage certificate (`TopoLineageCertOk`, including arbitrary `n_c > 0`,
split sub-faces with distinct `cellRank`, and cavity orientation flips) provably returns
`BREP_OK (1#64)`! -/
public theorem brep_toponame_check_lineage_ok_wp (Γ : Env)
    {viewPtr fmapPtr featId : BitVec 64}
    {namesA namesB namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLenF : fmap.length < 2 ^ 58)
    (hView : TopoLineageViewAt viewPtr namesA namesB namesC m)
    (hFmap : (FaceMapArrayAt fmapPtr fmap ⋆ R) m)
    (hCert : TopoLineageFullOk namesA namesB namesC fmap featId.toNat) :
    Func.wp Γ brep_toponame_check_lineage.body
      (viewPtr, fmapPtr, BitVec.ofNat 64 fmap.length, featId, ()) m
      (fun rets m' => m' = m ∧ rets.1 = 1#64) (fun _ _ _ _ => False) := by
  dsimp [brep_toponame_check_lineage]
  rcases hView with ⟨pa, pb, pc, lv0, lv1, lv2, lv3, lv4, lv5,
    ⟨hLenA, hArrA⟩, ⟨hLenB, hArrB⟩, ⟨hLenC, hArrC⟩⟩
  rcases hCert with ⟨hFmapPos, hFeat32, hCov, hEntries, hUniq⟩
  have hLenF64 : (BitVec.ofNat 64 fmap.length).toNat = fmap.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_58_f hLenF)
  have hLenA64 : (BitVec.ofNat 64 namesA.length).toNat = namesA.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_58_f hLenA)
  have hLenB64 : (BitVec.ofNat 64 namesB.length).toNat = namesB.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_58_f hLenB)
  have hLenC64 : (BitVec.ofNat 64 namesC.length).toNat = namesC.length :=
    bv64_ofNat_toNat_f (lt_pow64_of_58_f hLenC)
  unfold Func.wp brep_toponame_check_lineage_body; dsimp only
  fguard_split hFmap0, _ =>
    have h1 := congrArg BitVec.toNat hFmap0
    rw [hLenF64] at h1
    exact False.elim (Nat.ne_of_gt hFmapPos h1)
  fguard_split hFeatGe, _ =>
    change (4294967296 : BitVec 64).toNat ≤ featId.toNat at hFeatGe
    have hc : (4294967296 : BitVec 64).toNat = 2 ^ 32 := rfl
    rw [hc] at hFeatGe
    exact False.elim (Nat.not_le_of_gt hFeat32 hFeatGe)
  apply wp_load6_view_f lv0 lv1 lv2 lv3 lv4 lv5
  fsteps_straight
  floop_inv
    (inv := fun (outCnt, i, ()) ml =>
      ml = m ∧ i.toNat ≤ fmap.length ∧
      outCnt.toNat = ((fmap.take i.toNat).filter fun e => e.kept == 1).length)
    (μ := fun (_, i, ()) => fmap.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, by simp⟩
  · rename_i ih hiLe hOutEq
    fguard => hiLtBv hiGeBv
    · have hiLt : i.toNat < fmap.length := by rwa [hLenF64] at hiLtBv
      have hOutLeI : outCnt.toNat ≤ i.toNat := hOutEq ▸ filter_take_len_le_f _ fmap i.toNat
      have hi1Nat : (i + 1#64).toNat = i.toNat + 1 :=
        bv64_add1_toNat_f hiLt (lt_pow64_of_58_f hLenF)
      have hOut1Nat : (outCnt + 1#64).toNat = outCnt.toNat + 1 :=
        bv64_add1_toNat_f (Nat.lt_of_le_of_lt hOutLeI hiLt) (lt_pow64_of_58_f hLenF)
      let e := fmap[i.toNat]'hiLt
      rcases hEntries i.toNat hiLt with ⟨hKpLe1, hShLe1, hKpInfo⟩
      rcases faceMapArrayAt_loads_f hFmap i hiLt with
        ⟨hSh32, hOf32, hKp32, hOut32, hFl32, lSh, lOf, lKp, lOut, lFl⟩
      fsteps_straight; apply wp_load32_f lKp; fsteps_straight; apply wp_load32_f lSh
      fguard_split hKpGt, _ => exact absurd hKpGt (zext32_not_gt_const_f hKp32 hKpLe1)
      fguard_split hShGt, _ => exact absurd hShGt (zext32_not_gt_const_f hSh32 hShLe1)
      fsteps_straight
      apply wp_join_group (ts := [i64])
        (P := fun (outNxt, ()) ml =>
          m = ml ∧ outNxt.toNat = outCnt.toNat + (if e.kept == 1 then 1 else 0))
      · rintro _J0 ⟨outNxt, ⟨⟩⟩ ml ⟨rfl, hOutN⟩
        dsimp only [Blocks.get]; fsteps_straight
        exact ih (outNxt, i + 1#64, ()) m
          (nat_sub_step_f hiLt (lt_pow64_of_58_f hLenF))
          ⟨rfl, nat_le_succ_of_lt_f hiLt (lt_pow64_of_58_f hLenF), by
            change outNxt.toNat = ((fmap.take (i + 1#64).toNat).filter fun e => e.kept == 1).length
            rw [hi1Nat, filter_take_succ_len_f _ fmap i.toNat hiLt, ← hOutEq]; exact hOutN⟩
      · intro J0 hJ0
        fguard => hKp1Bv hKpNe1Bv
        · have hKp1 : e.kept = 1 := (zext32_eq_const_iff_f hKp32 (by decide)).mp hKp1Bv
          rcases hKpInfo hKp1 with ⟨hOutEqF, hOutLt, hSrc⟩
          have hOutEqC : e.outFace = outCnt.toNat := hOutEqF.trans hOutEq.symm
          have hFlLe1 : e.flipOrient ≤ 1 := by
            rcases hSrc with ⟨_, _, hLin⟩ | ⟨_, _, hLin⟩ <;> exact hLin.2.1
          fsteps_straight; apply wp_load32_f lOf; fsteps_straight; apply wp_load32_f lOut
          fsteps_straight; apply wp_load32_f lFl
          fguard_split hFlGt, _ => exact absurd hFlGt (zext32_not_gt_const_f hFl32 hFlLe1)
          fguard_split hOutNe, _ => exact absurd (zext32_eq_bv64_f hOut32 hOutEqC) hOutNe
          fguard_split hOutGe, _ =>
            rw [bv32_zext64_toNat_f _ hOut32, hLenC64] at hOutGe
            exact False.elim (Nat.not_le_of_gt hOutLt hOutGe)
          fsteps_straight
          apply wp_join_group (ts := [i64])
            (P := fun (parPtr, ()) ml =>
              m = ml ∧ ∃ parM : TopoNameModel,
                TopoNameAt parPtr parM m ∧
                TopoLineagePreserved parM (namesC[e.outFace]'hOutLt) e.flipOrient
                  featId.toNat e.outFace)
          · rintro _J1 ⟨parPtr, ⟨⟩⟩ ml ⟨rfl, parM, hPar, hLin⟩
            dsimp only [Blocks.get]
            have hCh : TopoNameAt
                (pc + BitVec.zeroExtend 64 (BitVec.ofNat 32 e.outFace) * (32 : BitVec 64))
                (namesC[e.outFace]'hOutLt) m := by
              rw [bv64_mul32_f, bv32_zext64_toNat_f _ hOut32]; exact hArrC e.outFace hOutLt
            rcases hPar with ⟨_, _, _, _, _, hp5, _, _, lp0, lp1, lp2, lp3, _, lp5, lp6, _⟩
            rcases hCh with ⟨_, hc1, _, _, hc4, _, _, hc7, lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7⟩
            rcases hLin with ⟨hpOriLe1, _, hKind0, hEqKind, hEqCreator, hToolOk, hEqSurf,
              hEqOrig, hEqOri, hEqIdx⟩
            fsteps_straight; apply wp_load32_f lp5
            fguard_split hpOriGt, _ => exact absurd hpOriGt (zext32_not_gt_const_f hp5 hpOriLe1)
            fsteps_straight; apply wp_load32_f lc6
            fguard_split hKindNe0, _ =>
              exact absurd ((zext32_eq_const_iff_f (hKind0.symm ▸ (by decide : 0 < 2 ^ 32))
                (by decide)).mpr hKind0) hKindNe0
            fsteps_straight; apply wp_load32_f lp6
            fguard_split hKindNeP, _ => exact absurd (zext32_eq_of_eq_f hEqKind) hKindNeP
            apply wp_check_u32_eq_zero_ok lc0 lp0 hEqCreator
            fsteps_straight; apply wp_load32_f lc1; fsteps_straight
            apply wp_join_group (ts := []) (P := fun _ ml => m = ml)
            · rintro _J2 ⟨⟩ ml rfl
              dsimp only [Blocks.get]
              apply wp_check_u32_eq_off_ok lc2 lp2 hEqSurf
              apply wp_check_u32_eq_off_ok lc3 lp3 hEqOrig
              apply wp_check_u32_val_off_ok lc5
                (by rw [hEqOri]; exact bv64_xor_bit_f _ _ hpOriLe1 hFlLe1)
              apply wp_check_u32_val_off_ok lc7 (by rw [hEqIdx])
              fsteps_straight; apply wp_load32_f lc4; fsteps_straight
              clear lp0 lp1 lp2 lp3 lp5 lp6 lc0 lc1 lc2 lc3 lc4 lc5 lc6 lc7
                lSh lOf lKp lOut lFl
              floop_inv
                (inv := fun (j, ()) ml => ml = m ∧ j.toNat ≤ i.toNat)
                (μ := fun (j, ()) => i.toNat - j.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _⟩
              · rename_i ihJ hjLe
                fguard => hjLt hjGe
                · have hjLtF : j.toNat < fmap.length := Nat.lt_trans hjLt hiLt
                  rcases faceMapArrayAt_loads_f hFmap j hjLtF with
                    ⟨hjSh32, hjOf32, hjKp32, hjOut32, _, ljSh, ljOf, ljKp, ljOut, _⟩
                  let ej := fmap[j.toNat]'hjLtF
                  fsteps_straight
                  apply wp_join_group (ts := []) (P := fun _ ml => m = ml)
                  · rintro _J3 ⟨⟩ ml rfl
                    dsimp only [Blocks.get]; fsteps_straight
                    exact ihJ (j + 1#64, ()) m
                      (nat_sub_step_f hjLt (Nat.lt_trans hiLt (lt_pow64_of_58_f hLenF)))
                      ⟨rfl, nat_le_succ_of_lt_f hjLt (Nat.lt_trans hiLt (lt_pow64_of_58_f hLenF))⟩
                  · intro J3 hJ3
                    fsteps_straight; apply wp_load32_f ljKp
                    fguard => hjKp1Bv _
                    · have hjKp1 : ej.kept = 1 := by
                        have h1 := congrArg BitVec.toNat hjKp1Bv
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjKp32] at h1; exact h1
                      fsteps_straight; apply wp_load32_f ljSh
                      fguard => hjShEq _
                      · have hjSh : ej.originShell = e.originShell := by
                          have h1 := congrArg BitVec.toNat hjShEq
                          rwa [bv32_zext64_toNat_f _ hjSh32, bv32_zext64_toNat_f _ hSh32] at h1
                        fsteps_straight; apply wp_load32_f ljOf
                        fguard => hjOfEq _
                        · have hjOf : ej.originFace = e.originFace := by
                            have h1 := congrArg BitVec.toNat hjOfEq
                            rwa [bv32_zext64_toNat_f _ hjOf32, bv32_zext64_toNat_f _ hOf32] at h1
                          rcases (hEntries j.toNat hjLtF).2.2 hjKp1 with ⟨_, hOutJ, _⟩
                          fsteps_straight; apply wp_load32_f ljOut
                          have hChJ : TopoNameAt
                              (pc + BitVec.zeroExtend 64 (BitVec.ofNat 32 ej.outFace) *
                                (32 : BitVec 64)) (namesC[ej.outFace]'hOutJ) m := by
                            rw [bv64_mul32_f, bv32_zext64_toNat_f _ hjOut32]
                            exact hArrC ej.outFace hOutJ
                          rcases hChJ with ⟨_, _, _, _, hjRk32, _, _, _,
                            _, _, _, _, ljRk, _, _, _⟩
                          fsteps_straight; apply wp_load32_f ljRk
                          fguard_split hjRkEq, _ =>
                            have hRkNe := hUniq j.toNat i.toNat hjLtF hiLt (Nat.ne_of_lt hjLt)
                              hjKp1 hKp1 hjSh hjOf hOutJ hOutLt
                            exact absurd hjRkEq (bv32_ofNat_ne_f hjRk32 hc4 hRkNe)
                          fsteps_straight; exact hJ3 () m rfl
                        · fsteps_straight; exact hJ3 () m rfl
                      · fsteps_straight; exact hJ3 () m rfl
                    · fsteps_straight; exact hJ3 () m rfl
                · fsteps_straight
                  exact hJ0 (outCnt + 1#64, ()) m ⟨rfl, by simp [hKp1, hOut1Nat]⟩
            · intro J2 hJ2
              fsteps_straight; apply wp_load32_f lp1
              fguard => hToolNePar hToolEqPar
              · fguard_split hToolNeFeat, _ =>
                  rcases hToolOk with hP | hF
                  · exact absurd (zext32_eq_of_eq_f hP) hToolNePar
                  · exact absurd (zext32_eq_bv64_f hc1 hF) hToolNeFeat
                fsteps_straight; exact hJ2 () m rfl
              · fsteps_straight; exact hJ2 () m rfl
          · intro J1 hJ1
            fguard => hSh0Bv hShNe0Bv
            · have hSh0 : e.originShell = 0 := (zext32_eq_const_iff_f hSh32 (by decide)).mp hSh0Bv
              rcases hSrc with ⟨_, hA, hLinA⟩ | ⟨hSh1, _, _⟩
              · fguard_split hOfGeA, _ =>
                  rw [bv32_zext64_toNat_f _ hOf32, hLenA64] at hOfGeA
                  exact False.elim (Nat.not_le_of_gt hA hOfGeA)
                fsteps_straight
                refine hJ1 _ m ⟨rfl, namesA[e.originFace]'hA, ?_, hLinA⟩
                rw [bv64_mul32_f, bv32_zext64_toNat_f _ hOf32]; exact hArrA e.originFace hA
              · exact absurd (hSh0.symm.trans hSh1) (by decide)
            · have hShNe0 : e.originShell ≠ 0 := fun h0 =>
                hShNe0Bv ((zext32_eq_const_iff_f hSh32 (by decide)).mpr h0)
              rcases hSrc with ⟨hSh0, _, _⟩ | ⟨_, hB, hLinB⟩
              · exact absurd hSh0 hShNe0
              · fguard_split hOfGeB, _ =>
                  rw [bv32_zext64_toNat_f _ hOf32, hLenB64] at hOfGeB
                  exact False.elim (Nat.not_le_of_gt hB hOfGeB)
                fsteps_straight
                refine hJ1 _ m ⟨rfl, namesB[e.originFace]'hB, ?_, hLinB⟩
                rw [bv64_mul32_f, bv32_zext64_toNat_f _ hOf32]; exact hArrB e.originFace hB
        · have hKp0 : e.kept = 0 := by
            have hne1 : e.kept ≠ 1 := fun h1 =>
              hKpNe1Bv ((zext32_eq_const_iff_f hKp32 (by decide)).mpr h1)
            rcases nat_eq_zero_or_one_f hKpLe1 with h0 | h1
            · exact h0
            · exact absurd h1 hne1
          fsteps_straight; exact hJ0 (outCnt, ()) m ⟨rfl, by simp [hKp0]⟩
    · have hEnd : i.toNat = fmap.length := Nat.le_antisymm hiLe (by rwa [hLenF64] at hiGeBv)
      fguard_split hOutNeC, _ =>
        exact absurd (BitVec.eq_of_toNat_eq
          (by rw [hOutEq, hEnd, List.take_length, hCov, hLenC64])) hOutNeC
      fsteps_straight; exact ⟨rfl, rfl⟩

/-- **Completeness `nativeSpec` for `brep_toponame_check_lineage` (`rc = 1#64`).** -/
public theorem brepTopoNameCheckLineage_ok_nativeSpec
    {viewPtr fmapPtr featId : BitVec 64}
    {namesA namesB namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hLenF : fmap.length < 2 ^ 58)
    (hView : TopoLineageViewAt viewPtr namesA namesB namesC m)
    (hFmap : (FaceMapArrayAt fmapPtr fmap ⋆ R) m)
    (hCert : TopoLineageFullOk namesA namesB namesC fmap featId.toNat) :
    brepPureGprFullUnit.nativeSpec "brep_toponame_check_lineage"
      brepLineageFullNativeArgs
      (viewPtr, fmapPtr, BitVec.ofNat 64 fmap.length, featId, ())
      m (fun rets m' => m' = m ∧ rets.1 = 1#64) X :=
  ⟨brep_toponame_check_lineage.body, brepTopoNameCheckLineage_mem_mod,
    brep_toponame_check_lineage_ok_wp brepPureGprFullEnv hLenF hView hFmap hCert⟩

/-! ## 3. Pure Little-Endian Struct Encoders & Concrete Non-Vacuity Witnesses -/

@[expose] public section

/-- Encode a 32-bit word into 4 little-endian bytes (matching `cell (t := i32)`). -/
def encU32 (v : BitVec 32) : List UInt8 :=
  Int.toBytes 4 v.toInt

/-- Encode a 64-bit word into 8 little-endian bytes (matching `cell64`). -/
def encU64 (v : BitVec 64) : List UInt8 :=
  Int.toBytes 8 v.toInt

/-- Encode a 48-byte `BrepIvBox3` struct. -/
def encIvBox3 (b : IvBox3Keys) : List UInt8 :=
  encU64 b.xmin_k ++ encU64 b.xmax_k ++
  encU64 b.ymin_k ++ encU64 b.ymax_k ++
  encU64 b.zmin_k ++ encU64 b.zmax_k

/-- Encode a 64-byte `BrepBvhNode` struct. -/
def encBvhNodeRaw (bbox : IvBox3Keys) (leftOrFirst rightOrCnt : Nat) (flags : BitVec 32) :
    List UInt8 :=
  encIvBox3 bbox ++ encU32 (BitVec.ofNat 32 leftOrFirst) ++
  encU32 (BitVec.ofNat 32 rightOrCnt) ++ encU32 flags ++ encU32 0#32

/-- Encode a 40-byte `BrepDisjointItem` struct. -/
def encDisjointItem (it : DisjointItemModel) : List UInt8 :=
  encU32 (BitVec.ofNat 32 it.nodeA) ++ encU32 (BitVec.ofNat 32 it.nodeB) ++
  encU32 it.reason ++ encU32 it.meta32 ++
  encU64 it.sepNx ++ encU64 it.sepNy ++ encU64 it.sepNz

/-- Encode a 32-byte `BrepBvhCoverStep` struct. -/
def encBvhCoverStep (s : BvhCoverStepModel) : List UInt8 :=
  encU32 s.kind ++ encU32 (BitVec.ofNat 32 s.nodeA) ++ encU32 (BitVec.ofNat 32 s.nodeB) ++
  encU32 (BitVec.ofNat 32 s.child0) ++ encU32 (BitVec.ofNat 32 s.child1) ++
  encU32 s.pad0 ++ encU64 s.pad1

/-- Encode a 32-byte `BrepTopoName` struct. -/
def encTopoName (t : TopoNameModel) : List UInt8 :=
  encU32 (BitVec.ofNat 32 t.key.creatorFeature) ++
  encU32 (BitVec.ofNat 32 t.key.toolFeature) ++
  encU32 (BitVec.ofNat 32 t.key.surfKind) ++
  encU32 (BitVec.ofNat 32 t.key.originFace) ++
  encU32 (BitVec.ofNat 32 t.key.cellRank) ++
  encU32 (BitVec.ofNat 32 t.key.orientBit) ++
  encU32 (BitVec.ofNat 32 t.key.entityKind) ++
  encU32 (BitVec.ofNat 32 t.entityIdx)

/-- Encode a 32-byte `BrepFaceMapEntry` struct. -/
def encFaceMapEntry (e : FaceMapEntryModel) : List UInt8 :=
  encU32 (BitVec.ofNat 32 e.originShell) ++
  encU32 (BitVec.ofNat 32 e.originFace) ++
  encU32 (BitVec.ofNat 32 e.inOther) ++
  encU32 (BitVec.ofNat 32 e.kept) ++
  encU32 (BitVec.ofNat 32 e.outFace) ++
  encU32 (BitVec.ofNat 32 e.flipOrient) ++
  encU32 (BitVec.ofNat 32 e.uvLoopsOk) ++
  encU32 (BitVec.ofNat 32 e.noCrossOk)

/-! ### 3A. Witness 1: Depth-2 `3 + 3`-Node Multi-Level BVH Cover Tree (`SPLIT_A` + `SPLIT_B`) -/

def witKey0 : BitVec 64 := f64BitsToKey 0x0000000000000000#64
def witKey1 : BitVec 64 := f64BitsToKey 0x3FF0000000000000#64
def witKey2 : BitVec 64 := f64BitsToKey 0x4000000000000000#64
def witKey3 : BitVec 64 := f64BitsToKey 0x4008000000000000#64
def witKey4 : BitVec 64 := f64BitsToKey 0x4010000000000000#64
def witKey5 : BitVec 64 := f64BitsToKey 0x4014000000000000#64

def witBoxA0 : IvBox3Keys := ⟨witKey0, witKey2, witKey0, witKey1, witKey0, witKey1⟩
def witBoxA1 : IvBox3Keys := ⟨witKey0, witKey1, witKey0, witKey1, witKey0, witKey1⟩
def witBoxA2 : IvBox3Keys := ⟨witKey1, witKey2, witKey0, witKey1, witKey0, witKey1⟩
def witBoxB0 : IvBox3Keys := ⟨witKey3, witKey5, witKey0, witKey1, witKey0, witKey1⟩
def witBoxB1 : IvBox3Keys := ⟨witKey3, witKey4, witKey0, witKey1, witKey0, witKey1⟩
def witBoxB2 : IvBox3Keys := ⟨witKey4, witKey5, witKey0, witKey1, witKey0, witKey1⟩

/-- Depth-2 BVH tree A: internal root `0` (`flags = 0`, `[0,2]×[0,1]×[0,1]`) splitting into
leaf `1` (`[0,1]×[0,1]×[0,1]`) and leaf `2` (`[1,2]×[0,1]×[0,1]`). -/
noncomputable def witBvhNodesA : List BvhNodeModel :=
  [ { bbox := witBoxA0, leftOrFirst := 1, rightOrCnt := 2, flags := 0#32
    , pointSet := BoxSet3 witBoxA0.toBox3Rat }
  , { bbox := witBoxA1, leftOrFirst := 0, rightOrCnt := 0, flags := 1#32
    , pointSet := BoxSet3 witBoxA1.toBox3Rat }
  , { bbox := witBoxA2, leftOrFirst := 0, rightOrCnt := 0, flags := 1#32
    , pointSet := BoxSet3 witBoxA2.toBox3Rat } ]

/-- Depth-2 BVH tree B: internal root `0` (`flags = 0`, `[3,5]×[0,1]×[0,1]`) splitting into
leaf `1` (`[3,4]×[0,1]×[0,1]`) and leaf `2` (`[4,5]×[0,1]×[0,1]`). -/
noncomputable def witBvhNodesB : List BvhNodeModel :=
  [ { bbox := witBoxB0, leftOrFirst := 1, rightOrCnt := 2, flags := 0#32
    , pointSet := BoxSet3 witBoxB0.toBox3Rat }
  , { bbox := witBoxB1, leftOrFirst := 0, rightOrCnt := 0, flags := 1#32
    , pointSet := BoxSet3 witBoxB1.toBox3Rat }
  , { bbox := witBoxB2, leftOrFirst := 0, rightOrCnt := 0, flags := 1#32
    , pointSet := BoxSet3 witBoxB2.toBox3Rat } ]

/-- Four leaf-pair disjointness items covering `(A1,B1), (A1,B2), (A2,B1), (A2,B2)`
(`reason := 1#32` = `BREP_PRUNE_AABB`, matching `brep_check_disjoint_items_all`). -/
def witBvhItems : List DisjointItemModel :=
  [ ⟨1, 1, 1#32, 0#32, 0#64, 0#64, 0#64⟩
  , ⟨1, 2, 1#32, 0#32, 0#64, 0#64, 0#64⟩
  , ⟨2, 1, 1#32, 0#32, 0#64, 0#64, 0#64⟩
  , ⟨2, 2, 1#32, 0#32, 0#64, 0#64, 0#64⟩ ]

/-- Seven bottom-up cover-tree steps exercising BOTH `SPLIT_B (2)` and `SPLIT_A (1)` up to
root pair `(0, 0)`. -/
def witBvhSteps : List BvhCoverStepModel :=
  [ ⟨0#32, 1, 1, 0, 0, 0#32, 0#64⟩
  , ⟨0#32, 1, 2, 1, 0, 0#32, 0#64⟩
  , ⟨2#32, 1, 0, 0, 1, 0#32, 0#64⟩
  , ⟨0#32, 2, 1, 2, 0, 0#32, 0#64⟩
  , ⟨0#32, 2, 2, 3, 0, 0#32, 0#64⟩
  , ⟨2#32, 2, 0, 3, 4, 0#32, 0#64⟩
  , ⟨1#32, 0, 0, 2, 5, 0#32, 0#64⟩ ]

/-- Contiguous `816`-byte self-relocated memory image of the depth-2 BVH witness rooted at `base`:
`view@0 (48B) | nodesA@48 (192B) | nodesB@240 (192B) | items@432 (160B) | steps@592 (224B)`. -/
def witBvhPayload (base : BitVec 64) : List UInt8 :=
  (encU64 (base + 48#64) ++ encU64 (base + 240#64) ++
   encU64 (base + 432#64) ++ encU64 (base + 432#64) ++
   encU64 3#64 ++ encU64 3#64) ++
  (encBvhNodeRaw witBoxA0 1 2 0#32 ++
   encBvhNodeRaw witBoxA1 0 0 1#32 ++
   encBvhNodeRaw witBoxA2 0 0 1#32) ++
  (encBvhNodeRaw witBoxB0 1 2 0#32 ++
   encBvhNodeRaw witBoxB1 0 0 1#32 ++
   encBvhNodeRaw witBoxB2 0 0 1#32) ++
  (witBvhItems.flatMap encDisjointItem) ++
  (witBvhSteps.flatMap encBvhCoverStep)

/-! ### 3B. Witness 2: Genuine `n_c = 3 > 0` Boolean Face-Lineage (Split Sub-Faces + Flip) -/

def witLinNamesA : List TopoNameModel :=
  [ { key := ⟨0, 1, 1, 1, 0, 0, 0⟩, entityIdx := 0 }
  , { key := ⟨0, 1, 1, 2, 1, 0, 1⟩, entityIdx := 1 } ]

def witLinNamesB : List TopoNameModel :=
  [ { key := ⟨0, 2, 2, 1, 0, 0, 0⟩, entityIdx := 0 } ]

def witLinNamesC : List TopoNameModel :=
  [ { key := ⟨0, 1, 7, 1, 0, 0, 0⟩, entityIdx := 0 }
  , { key := ⟨0, 1, 7, 1, 0, 1, 0⟩, entityIdx := 1 }
  , { key := ⟨0, 2, 2, 1, 0, 0, 1⟩, entityIdx := 2 } ]

def witLinFmap : List FaceMapEntryModel :=
  [ ⟨0, 0, 0, 1, 0, 0, 1, 1⟩
  , ⟨0, 1, 1, 0, 0, 0, 1, 1⟩
  , ⟨0, 0, 0, 1, 1, 0, 1, 1⟩
  , ⟨1, 0, 1, 1, 2, 1, 1, 1⟩ ]

def witLinFeatId : BitVec 64 := 7#64

/-- Contiguous `368`-byte self-relocated memory image of the `n_c = 3` Boolean lineage witness
rooted at `base`:
`view@0 (48B) | namesA@48 (64B) | namesB@112 (32B) | namesC@144 (96B) | fmap@240 (128B)`. -/
def witLineagePayload (base : BitVec 64) : List UInt8 :=
  (encU64 (base + 48#64) ++ encU64 (base + 112#64) ++
   encU64 (base + 144#64) ++ encU64 2#64 ++ encU64 1#64 ++ encU64 3#64) ++
  (witLinNamesA.flatMap encTopoName) ++
  (witLinNamesB.flatMap encTopoName) ++
  (witLinNamesC.flatMap encTopoName) ++
  (witLinFmap.flatMap encFaceMapEntry)

end

private theorem encU32_len (v : BitVec 32) : (encU32 v).length = 4 := Int.toBytes_length 4 _
private theorem encU64_len (v : BitVec 64) : (encU64 v).length = 8 := Int.toBytes_length 8 _

private theorem encU32_At (p : BitVec 64) (v : BitVec 32) :
    Eq ((encU32 v).At p) = cell (t := i32) p v := by
  change Eq ((Int.toBytes 4 v.toInt).At p) = Eq ((Int.toBytes 4 (v.setWidth 32).toInt).At p)
  simp only [BitVec.setWidth_eq]

private theorem encU64_At (p : BitVec 64) (v : BitVec 64) :
    Eq ((encU64 v).At p) = cell64 p v := rfl

private theorem sep_append_At {p : BitVec 64} {b1 b2 : List UInt8}
    {P1 P2 : Mem 64 → Prop} (hfit : b1.length + b2.length ≤ 2 ^ 64)
    (h1 : ∀ m, Eq (b1.At p) m → P1 m)
    (h2 : ∀ m, Eq (b2.At (p + BitVec.ofNat 64 b1.length)) m → P2 m) :
    ∀ m, Eq ((b1 ++ b2).At p) m → (P1 ⋆ P2) m := by
  intro m hm
  rw [eq_append_At p b1 b2 hfit] at hm
  exact sep_mono h1 (sep_mono_r h2 hm)

private theorem sep_both {P1 Q1 P2 Q2 : Mem 64 → Prop}
    (h1 : ∀ m, P1 m → Q1 m) (h2 : ∀ m, P2 m → Q2 m) :
    ∀ m, (P1 ⋆ P2) m → (Q1 ⋆ Q2) m :=
  fun _ hm => sep_mono h1 (sep_mono_r h2 hm)

private theorem encIvBox3_len (b : IvBox3Keys) : (encIvBox3 b).length = 48 := by
  simp [encIvBox3, encU64_len]

private theorem encIvBox3_At (p : BitVec 64) (b : IvBox3Keys) :
    Eq ((encIvBox3 b).At p) = IvBox3RawAt p b := by
  unfold encIvBox3 IvBox3RawAt
  simp only [List.append_assoc, array64, sep_emp]
  repeat rw [eq_append_At _ _ _ (by simp [encU64_len])]
  simp only [encU64_len, encU64_At, BitVec.add_assoc]
  rfl

private theorem encBvhNodeRaw_len (b : IvBox3Keys) (l r : Nat) (fl : BitVec 32) :
    (encBvhNodeRaw b l r fl).length = 64 := by
  simp [encBvhNodeRaw, encIvBox3_len, encU32_len]

private theorem encBvhNodeRaw_At (p : BitVec 64) (b : IvBox3Keys) (l r : Nat) (fl : BitVec 32)
    (hl : l < 2 ^ 32) (hr : r < 2 ^ 32) :
    ∀ m, Eq ((encBvhNodeRaw b l r fl).At p) m →
      BvhNodeAt p ⟨b, l, r, fl, BoxSet3 b.toBox3Rat⟩ [] m := by
  intro m hm
  refine ⟨0#32, hl, hr, fun _ h => h, fun _ _ hlt => absurd hlt (Nat.not_lt_zero _), ?_⟩
  unfold encBvhNodeRaw at hm
  simp only [List.append_assoc] at hm
  repeat rw [eq_append_At _ _ _ (by simp [encIvBox3_len, encU32_len])] at hm
  simp only [encIvBox3_len, encU32_len, encIvBox3_At, encU32_At, BitVec.add_assoc] at hm
  fperm hm

private theorem encDisjointItem_len (it : DisjointItemModel) :
    (encDisjointItem it).length = 40 := by
  simp [encDisjointItem, encU32_len, encU64_len]

private theorem encDisjointItem_At (p : BitVec 64) (it : DisjointItemModel)
    (ha : it.nodeA < 2 ^ 32) (hb : it.nodeB < 2 ^ 32) :
    ∀ m, Eq ((encDisjointItem it).At p) m → DisjointItemAt p it m := by
  intro m hm
  refine ⟨ha, hb, ?_⟩
  unfold encDisjointItem at hm
  simp only [List.append_assoc] at hm
  repeat rw [eq_append_At _ _ _ (by simp [encU32_len, encU64_len])] at hm
  simp only [encU32_len, encU64_len, encU32_At, encU64_At, BitVec.add_assoc] at hm
  fperm hm

private theorem encBvhCoverStep_len (s : BvhCoverStepModel) :
    (encBvhCoverStep s).length = 32 := by
  simp [encBvhCoverStep, encU32_len, encU64_len]

private theorem encBvhCoverStep_At (p : BitVec 64) (s : BvhCoverStepModel)
    (ha : s.nodeA < 2 ^ 32) (hb : s.nodeB < 2 ^ 32)
    (hc0 : s.child0 < 2 ^ 32) (hc1 : s.child1 < 2 ^ 32) :
    ∀ m, Eq ((encBvhCoverStep s).At p) m → BvhCoverStepAt p s m := by
  intro m hm
  refine ⟨ha, hb, hc0, hc1, ?_⟩
  unfold encBvhCoverStep at hm
  simp only [List.append_assoc] at hm
  repeat rw [eq_append_At _ _ _ (by simp [encU32_len, encU64_len])] at hm
  simp only [encU32_len, encU32_At, encU64_At, BitVec.add_assoc] at hm
  fperm hm

private theorem encTopoName_len (t : TopoNameModel) : (encTopoName t).length = 32 := by
  simp [encTopoName, encU32_len]

private theorem encTopoName_At (p : BitVec 64) (t : TopoNameModel)
    (h0 : t.key.creatorFeature < 2 ^ 32) (h1 : t.key.toolFeature < 2 ^ 32)
    (h2 : t.key.surfKind < 2 ^ 32) (h3 : t.key.originFace < 2 ^ 32)
    (h4 : t.key.cellRank < 2 ^ 32) (h5 : t.key.orientBit < 2 ^ 32)
    (h6 : t.key.entityKind < 2 ^ 32) (h7 : t.entityIdx < 2 ^ 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq ((encTopoName t).At p) ⋆ R) m) :
    TopoNameAt p t m := by
  unfold encTopoName at hm
  simp only [List.append_assoc] at hm
  repeat rw [eq_append_At _ _ _ (by simp [encU32_len])] at hm
  simp only [encU32_len, encU32_At, BitVec.add_assoc] at hm
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    loadVal_cell (by decide) (by fperm hm),
    loadVal_cell (by decide) (by fperm hm),
    loadVal_cell (by decide) (by fperm hm),
    loadVal_cell (by decide) (by fperm hm),
    loadVal_cell (by decide) (by fperm hm),
    loadVal_cell (by decide) (by fperm hm),
    loadVal_cell (by decide) (by fperm hm),
    loadVal_cell (by decide) (by fperm hm)⟩

private theorem encFaceMapEntry_len (e : FaceMapEntryModel) : (encFaceMapEntry e).length = 32 := by
  simp [encFaceMapEntry, encU32_len]

private theorem encFaceMapEntry_At (p : BitVec 64) (e : FaceMapEntryModel)
    (h0 : e.originShell < 2 ^ 32) (h1 : e.originFace < 2 ^ 32)
    (h2 : e.inOther < 2 ^ 32) (h3 : e.kept < 2 ^ 32)
    (h4 : e.outFace < 2 ^ 32) (h5 : e.flipOrient < 2 ^ 32)
    (h6 : e.uvLoopsOk < 2 ^ 32) (h7 : e.noCrossOk < 2 ^ 32) :
    ∀ m, Eq ((encFaceMapEntry e).At p) m → FaceMapEntryAt p e m := by
  intro m hm
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  unfold encFaceMapEntry at hm
  simp only [List.append_assoc] at hm
  repeat rw [eq_append_At _ _ _ (by simp [encU32_len])] at hm
  simp only [encU32_len, encU32_At, BitVec.add_assoc] at hm
  simpa [array, Ty.bytes, Ty.size, i32, sep_emp, BitVec.add_assoc] using hm

private theorem box_split_x (klo kmid khi ky0 ky1 kz0 kz1 : BitVec 64) (pt : Pt3)
    (h : InBox3 pt (IvBox3Keys.mk klo khi ky0 ky1 kz0 kz1).toBox3Rat) :
    InBox3 pt (IvBox3Keys.mk klo kmid ky0 ky1 kz0 kz1).toBox3Rat ∨
    InBox3 pt (IvBox3Keys.mk kmid khi ky0 ky1 kz0 kz1).toBox3Rat := by
  rcases h with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
  rcases CReal.le_total pt.1 (CReal.ofRat (keyToRat kmid)) with hle | hge
  · exact Or.inl ⟨hx0, hle, hy0, hy1, hz0, hz1⟩
  · exact Or.inr ⟨hge, hx1, hy0, hy1, hz0, hz1⟩

private theorem ivBox3_wf_of_dec {b : IvBox3Keys}
    (h : (keyIsFinite b.xmin_k && keyIsFinite b.xmax_k && keyIsFinite b.ymin_k &&
          keyIsFinite b.ymax_k && keyIsFinite b.zmin_k && keyIsFinite b.zmax_k &&
          decide (b.xmin_k ≤ b.xmax_k) && decide (b.ymin_k ≤ b.ymax_k) &&
          decide (b.zmin_k ≤ b.zmax_k)) = true) : b.Wf := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

public section

/-- Non-vacuity witness: `witBvhNodesA` is a valid depth-2 BVH tree (`BvhTreeCoverWf`). -/
theorem witBvhNodesA_wf : BvhTreeCoverWf witBvhNodesA := by
  intro k hk; dsimp only; intro hInt
  match k with
  | 0 =>
    refine ⟨by simp [witBvhNodesA], by simp [witBvhNodesA], fun pt hpt =>
      box_split_x witKey0 witKey1 witKey2 witKey0 witKey1 witKey0 witKey1 pt hpt⟩
  | 1 => simp [witBvhNodesA] at hInt
  | 2 => simp [witBvhNodesA] at hInt
  | k + 3 => simp only [witBvhNodesA, List.length_cons, List.length_nil] at hk
             exact absurd hk nat_not_add_lt_f

/-- Non-vacuity witness: `witBvhNodesB` is a valid depth-2 BVH tree (`BvhTreeCoverWf`). -/
theorem witBvhNodesB_wf : BvhTreeCoverWf witBvhNodesB := by
  intro k hk; dsimp only; intro hInt
  match k with
  | 0 =>
    refine ⟨by simp [witBvhNodesB], by simp [witBvhNodesB], fun pt hpt =>
      box_split_x witKey3 witKey4 witKey5 witKey0 witKey1 witKey0 witKey1 pt hpt⟩
  | 1 => simp [witBvhNodesB] at hInt
  | 2 => simp [witBvhNodesB] at hInt
  | k + 3 => simp only [witBvhNodesB, List.length_cons, List.length_nil] at hk
             exact absurd hk nat_not_add_lt_f

/-- Non-vacuity witness: all 4 leaf pairs in `witBvhItems` are strictly `SetDisjoint3` in `ℝ³`. -/
theorem witBvhItems_disjoint :
    ∀ it ∈ witBvhItems,
      ∃ (ha : it.nodeA < witBvhNodesA.length) (hb : it.nodeB < witBvhNodesB.length),
        SetDisjoint3 (witBvhNodesA[it.nodeA]'ha).pointSet (witBvhNodesB[it.nodeB]'hb).pointSet := by
  intro it hit
  simp only [witBvhItems, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact ⟨by simp [witBvhNodesA], by simp [witBvhNodesB],
      ivbox3Keys_overlaps_false_sound witBoxA1 witBoxB1
        (ivBox3_wf_of_dec (by decide)) (ivBox3_wf_of_dec (by decide)) (by decide)⟩
  · exact ⟨by simp [witBvhNodesA], by simp [witBvhNodesB],
      ivbox3Keys_overlaps_false_sound witBoxA1 witBoxB2
        (ivBox3_wf_of_dec (by decide)) (ivBox3_wf_of_dec (by decide)) (by decide)⟩
  · exact ⟨by simp [witBvhNodesA], by simp [witBvhNodesB],
      ivbox3Keys_overlaps_false_sound witBoxA2 witBoxB1
        (ivBox3_wf_of_dec (by decide)) (ivBox3_wf_of_dec (by decide)) (by decide)⟩
  · exact ⟨by simp [witBvhNodesA], by simp [witBvhNodesB],
      ivbox3Keys_overlaps_false_sound witBoxA2 witBoxB2
        (ivBox3_wf_of_dec (by decide)) (ivBox3_wf_of_dec (by decide)) (by decide)⟩

/-- Non-vacuity witness: the 7-step depth-2 cover tree (4 `LEAF`, 2 `SPLIT_B`, 1 `SPLIT_A`)
satisfies `FullBvhCoverStepsValid`. -/
theorem witBvhSteps_valid :
    FullBvhCoverStepsValid witBvhNodesA witBvhNodesB witBvhItems witBvhSteps := by
  refine ⟨by simp [witBvhNodesA], by simp [witBvhNodesB], by decide, fun k hk => ?_,
    by decide, rfl, rfl⟩
  match k with
  | 0 =>
    exact ⟨by simp [witBvhNodesA, witBvhSteps], by simp [witBvhNodesB, witBvhSteps],
      Or.inl ⟨rfl, by simp [witBvhItems, witBvhSteps], rfl, rfl⟩⟩
  | 1 =>
    exact ⟨by simp [witBvhNodesA, witBvhSteps], by simp [witBvhNodesB, witBvhSteps],
      Or.inl ⟨rfl, by simp [witBvhItems, witBvhSteps], rfl, rfl⟩⟩
  | 2 =>
    exact ⟨by simp [witBvhNodesA, witBvhSteps], by simp [witBvhNodesB, witBvhSteps],
      Or.inr (Or.inr ⟨rfl, by simp [witBvhSteps], by simp [witBvhSteps],
        by simp [witBvhNodesB, witBvhSteps], by simp [witBvhSteps], by simp [witBvhSteps],
        by simp [witBvhNodesB, witBvhSteps], rfl, rfl, rfl, rfl⟩)⟩
  | 3 =>
    exact ⟨by simp [witBvhNodesA, witBvhSteps], by simp [witBvhNodesB, witBvhSteps],
      Or.inl ⟨rfl, by simp [witBvhItems, witBvhSteps], rfl, rfl⟩⟩
  | 4 =>
    exact ⟨by simp [witBvhNodesA, witBvhSteps], by simp [witBvhNodesB, witBvhSteps],
      Or.inl ⟨rfl, by simp [witBvhItems, witBvhSteps], rfl, rfl⟩⟩
  | 5 =>
    exact ⟨by simp [witBvhNodesA, witBvhSteps], by simp [witBvhNodesB, witBvhSteps],
      Or.inr (Or.inr ⟨rfl, by simp [witBvhSteps], by simp [witBvhSteps],
        by simp [witBvhNodesB, witBvhSteps], by simp [witBvhSteps], by simp [witBvhSteps],
        by simp [witBvhNodesB, witBvhSteps], rfl, rfl, rfl, rfl⟩)⟩
  | 6 =>
    exact ⟨by simp [witBvhNodesA, witBvhSteps], by simp [witBvhNodesB, witBvhSteps],
      Or.inr (Or.inl ⟨rfl, by simp [witBvhSteps], by simp [witBvhSteps],
        by simp [witBvhNodesA, witBvhSteps], by simp [witBvhSteps], by simp [witBvhSteps],
        by simp [witBvhNodesA, witBvhSteps], rfl, rfl, rfl, rfl⟩)⟩
  | k + 7 => simp only [witBvhSteps, List.length_cons, List.length_nil] at hk
             exact absurd hk nat_not_add_lt_f

/-- Exact byte size (`816` B) of the self-contained depth-2 multi-level BVH witness payload. -/
theorem witBvhPayload_length (base : BitVec 64) : (witBvhPayload base).length = 816 := by
  simp [witBvhPayload, witBvhItems, witBvhSteps, encU64_len, encBvhNodeRaw_len,
    encDisjointItem_len, encBvhCoverStep_len]

/-- Concrete heap-layout soundness of `witBvhPayload base`: establishes full `BvhPairViewAt`,
`DisjointItemArrayAt`, and `BvhCoverStepArrayAt` in `((witBvhPayload base).At base)`. -/
theorem witBvhPayload_heap (base : BitVec 64) :
    (BvhPairViewAt base witBvhNodesA witBvhNodesB [] [] ⋆
     DisjointItemArrayAt (base + 432#64) witBvhItems ⋆
     BvhCoverStepArrayAt (base + 592#64) witBvhSteps)
      ((witBvhPayload base).At base) := by
  let bView := encU64 (base + 48#64) ++ encU64 (base + 240#64) ++
    encU64 (base + 432#64) ++ encU64 (base + 432#64) ++ encU64 3#64 ++ encU64 3#64
  let bA := encBvhNodeRaw witBoxA0 1 2 0#32 ++
    encBvhNodeRaw witBoxA1 0 0 1#32 ++ encBvhNodeRaw witBoxA2 0 0 1#32
  let bB := encBvhNodeRaw witBoxB0 1 2 0#32 ++
    encBvhNodeRaw witBoxB1 0 0 1#32 ++ encBvhNodeRaw witBoxB2 0 0 1#32
  let bIt := witBvhItems.flatMap encDisjointItem
  let bSt := witBvhSteps.flatMap encBvhCoverStep
  have hlV : bView.length = 48 := by simp [bView, encU64_len]
  have hlA : bA.length = 192 := by simp [bA, encBvhNodeRaw_len]
  have hlB : bB.length = 192 := by simp [bB, encBvhNodeRaw_len]
  have hlIt : bIt.length = 160 := by simp [bIt, witBvhItems, encDisjointItem_len]
  have hlSt : bSt.length = 224 := by simp [bSt, witBvhSteps, encBvhCoverStep_len]
  have hm0 : Eq ((bView ++ bA ++ bB ++ bIt ++ bSt).At base) ((witBvhPayload base).At base) := rfl
  rw [eq_append_At _ _ _ (by simp [hlV, hlA, hlB, hlIt, hlSt]),
    eq_append_At _ _ _ (by simp [hlV, hlA, hlB, hlIt]),
    eq_append_At _ _ _ (by simp [hlV, hlA, hlB]),
    eq_append_At _ _ _ (by simp [hlV, hlA])] at hm0
  simp only [List.length_append, hlV, hlA, hlB, hlIt] at hm0
  have hViewCells : ∀ m1, Eq (bView.At base) m1 →
      (cell64 base (base + 48#64) ⋆ cell64 (base + 8#64) (base + 240#64) ⋆
       cell64 (base + 16#64) (base + 432#64) ⋆ cell64 (base + 24#64) (base + 432#64) ⋆
       cell64 (base + 32#64) 3#64 ⋆ cell64 (base + 40#64) 3#64) m1 := by
    intro m1 hm1
    dsimp only [bView] at hm1
    simp only [List.append_assoc] at hm1
    repeat rw [eq_append_At _ _ _ (by simp [encU64_len])] at hm1
    simp only [encU64_len, encU64_At, BitVec.add_assoc, BitVec.reduceAdd] at hm1
    exact fperm% hm1
  have hNodesA : ∀ m1, Eq (bA.At (base + 48#64)) m1 →
      BvhNodeArrayAt (base + 48#64) [] witBvhNodesA m1 := by
    intro m1 hm1
    dsimp only [bA] at hm1
    simp only [List.append_assoc] at hm1
    repeat rw [eq_append_At _ _ _ (by simp [encBvhNodeRaw_len])] at hm1
    simp only [encBvhNodeRaw_len, BitVec.add_assoc, BitVec.reduceAdd] at hm1
    simp only [witBvhNodesA, BvhNodeArrayAt, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
    exact sep_both (encBvhNodeRaw_At _ _ _ _ _ (by decide) (by decide))
      (sep_both (encBvhNodeRaw_At _ _ _ _ _ (by decide) (by decide))
        (encBvhNodeRaw_At _ _ _ _ _ (by decide) (by decide))) m1 hm1
  have hNodesB : ∀ m1, Eq (bB.At (base + 240#64)) m1 →
      BvhNodeArrayAt (base + 240#64) [] witBvhNodesB m1 := by
    intro m1 hm1
    dsimp only [bB] at hm1
    simp only [List.append_assoc] at hm1
    repeat rw [eq_append_At _ _ _ (by simp [encBvhNodeRaw_len])] at hm1
    simp only [encBvhNodeRaw_len, BitVec.add_assoc, BitVec.reduceAdd] at hm1
    simp only [witBvhNodesB, BvhNodeArrayAt, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
    exact sep_both (encBvhNodeRaw_At _ _ _ _ _ (by decide) (by decide))
      (sep_both (encBvhNodeRaw_At _ _ _ _ _ (by decide) (by decide))
        (encBvhNodeRaw_At _ _ _ _ _ (by decide) (by decide))) m1 hm1
  have hItems : ∀ m1, Eq (bIt.At (base + 432#64)) m1 →
      DisjointItemArrayAt (base + 432#64) witBvhItems m1 := by
    intro m1 hm1
    dsimp only [bIt] at hm1
    simp only [witBvhItems, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm1
    repeat rw [eq_append_At _ _ _ (by simp [encDisjointItem_len])] at hm1
    simp only [encDisjointItem_len, BitVec.add_assoc, BitVec.reduceAdd] at hm1
    simp only [witBvhItems, DisjointItemArrayAt, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
    exact sep_both (encDisjointItem_At _ _ (by decide) (by decide))
      (sep_both (encDisjointItem_At _ _ (by decide) (by decide))
        (sep_both (encDisjointItem_At _ _ (by decide) (by decide))
          (encDisjointItem_At _ _ (by decide) (by decide)))) m1 hm1
  have hSteps : ∀ m1, Eq (bSt.At (base + 592#64)) m1 →
      BvhCoverStepArrayAt (base + 592#64) witBvhSteps m1 := by
    intro m1 hm1
    dsimp only [bSt] at hm1
    simp only [witBvhSteps, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm1
    repeat rw [eq_append_At _ _ _ (by simp [encBvhCoverStep_len])] at hm1
    simp only [encBvhCoverStep_len, BitVec.add_assoc, BitVec.reduceAdd] at hm1
    simp only [witBvhSteps, BvhCoverStepArrayAt, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
    exact sep_both (encBvhCoverStep_At _ _ (by decide) (by decide) (by decide) (by decide))
      (sep_both (encBvhCoverStep_At _ _ (by decide) (by decide) (by decide) (by decide))
        (sep_both (encBvhCoverStep_At _ _ (by decide) (by decide) (by decide) (by decide))
          (sep_both (encBvhCoverStep_At _ _ (by decide) (by decide) (by decide) (by decide))
            (sep_both (encBvhCoverStep_At _ _ (by decide) (by decide) (by decide) (by decide))
              (sep_both (encBvhCoverStep_At _ _ (by decide) (by decide) (by decide) (by decide))
                (encBvhCoverStep_At _ _ (by decide) (by decide) (by decide) (by decide))))))) m1 hm1
  have h2 :=
    sep_both (sep_both (sep_both (sep_both hViewCells hNodesA) hNodesB) hItems) hSteps _ hm0
  have hView : ∀ m1,
      (((cell64 base (base + 48#64) ⋆ cell64 (base + 8#64) (base + 240#64) ⋆
         cell64 (base + 16#64) (base + 432#64) ⋆ cell64 (base + 24#64) (base + 432#64) ⋆
         cell64 (base + 32#64) 3#64 ⋆ cell64 (base + 40#64) 3#64) ⋆
        BvhNodeArrayAt (base + 48#64) [] witBvhNodesA) ⋆
       BvhNodeArrayAt (base + 240#64) [] witBvhNodesB) m1 →
      BvhPairViewAt base witBvhNodesA witBvhNodesB [] [] m1 := fun m1 hm1 => by
    refine ⟨base + 48#64, base + 240#64, base + 432#64, base + 432#64,
      by simp [witBvhNodesA], by simp [witBvhNodesB], by decide, by decide, ?_⟩
    have hLenA : witBvhNodesA.length = 3 := rfl
    have hLenB : witBvhNodesB.length = 3 := rfl
    rw [hLenA, hLenB]
    simp only [SurfProxyArrayAt, sep_emp]
    exact fperm% hm1
  exact sep_mono (fun _ h => sep_mono hView h) h2

/-- Non-vacuity `nativeSpec` execution witness: running `brep_check_bvh_cover_tree` on the
depth-2 `3 + 3`-node multi-level BVH payload provably returns `BREP_OK (1#64)`! -/
theorem witBvh_nativeSpec_ok (base : BitVec 64) {X : XPost} :
    brepPureGprFullUnit.nativeSpec "brep_check_bvh_cover_tree"
      brepBvhFullNativeArgs
      (base, base + 432#64, 4#64, base + 592#64, 7#64, ())
      ((witBvhPayload base).At base)
      (fun rets m' => m' = (witBvhPayload base).At base ∧ rets.1 = 1#64) X := by
  have hm : (BvhPairViewAt base witBvhNodesA witBvhNodesB [] [] ⋆
      DisjointItemArrayAt (base + 432#64) witBvhItems ⋆
      BvhCoverStepArrayAt (base + 592#64) witBvhSteps ⋆ emp) ((witBvhPayload base).At base) := by
    simpa [sep_emp] using witBvhPayload_heap base
  exact brepCheckBvhCoverTree_ok_nativeSpec (by decide) (by decide) witBvhSteps_valid hm

/-- Non-vacuity witness: `witLinNamesC` has `n_c = 3 > 0` and satisfies `TopoLineageCertOk`
with split sub-faces (`cellRank` 0 vs 1) and cavity orientation flip (`flipOrient = 1`). -/
theorem witLineage_certOk :
    TopoLineageFullOk witLinNamesA witLinNamesB witLinNamesC witLinFmap 7 := by
  refine ⟨by decide, by decide, by decide, fun i hi => ?_, fun j i hj hi hne hkj hki hsh hof => ?_⟩
  · match i with
    | 0 =>
      refine ⟨by simp [witLinFmap], by simp [witLinFmap], fun _ =>
        ⟨rfl, by simp [witLinFmap, witLinNamesC],
          Or.inl ⟨rfl, by simp [witLinFmap, witLinNamesA], ?_⟩⟩⟩
      exact ⟨by simp [witLinFmap, witLinNamesA], by simp [witLinFmap],
        rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl⟩
    | 1 => refine ⟨by simp [witLinFmap], by simp [witLinFmap], fun h => by simp [witLinFmap] at h⟩
    | 2 =>
      refine ⟨by simp [witLinFmap], by simp [witLinFmap], fun _ =>
        ⟨rfl, by simp [witLinFmap, witLinNamesC],
          Or.inl ⟨rfl, by simp [witLinFmap, witLinNamesA], ?_⟩⟩⟩
      exact ⟨by simp [witLinFmap, witLinNamesA], by simp [witLinFmap],
        rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, rfl⟩
    | 3 =>
      refine ⟨by simp [witLinFmap], by simp [witLinFmap], fun _ =>
        ⟨rfl, by simp [witLinFmap, witLinNamesC],
          Or.inr ⟨rfl, by simp [witLinFmap, witLinNamesB], ?_⟩⟩⟩
      exact ⟨by simp [witLinFmap, witLinNamesB], by simp [witLinFmap],
        rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩
    | i + 4 => simp only [witLinFmap, List.length_cons, List.length_nil] at hi
               exact absurd hi nat_not_add_lt_f
  · intro hOutJ hOutI
    match j, i with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hne
    | 1, _ => simp [witLinFmap] at hkj
    | _, 1 => simp [witLinFmap] at hki
    | 0, 2 => simp [witLinFmap, witLinNamesC]
    | 2, 0 => simp [witLinFmap, witLinNamesC]
    | 0, 3 | 3, 0 | 2, 3 | 3, 2 => simp [witLinFmap] at hsh
    | j + 4, _ => simp only [witLinFmap, List.length_cons, List.length_nil] at hj
                  exact absurd hj nat_not_add_lt_f
    | _, i + 4 => simp only [witLinFmap, List.length_cons, List.length_nil] at hi
                  exact absurd hi nat_not_add_lt_f

/-- Exact byte size (`368` B) of the self-contained `n_c = 3` Boolean lineage witness payload. -/
theorem witLineagePayload_length (base : BitVec 64) : (witLineagePayload base).length = 368 := by
  simp [witLineagePayload, witLinNamesA, witLinNamesB, witLinNamesC, witLinFmap,
    encU64_len, encTopoName_len, encFaceMapEntry_len]

/-- Concrete heap-layout soundness of `witLineagePayload base`: establishes full
`TopoLineageViewAt` (`n_c = 3 > 0`) and `FaceMapArrayAt` in `((witLineagePayload base).At base)`.
-/
theorem witLineagePayload_heap (base : BitVec 64) :
    TopoLineageViewAt base witLinNamesA witLinNamesB witLinNamesC
      ((witLineagePayload base).At base) ∧
    ∃ R : Mem 64 → Prop,
      (FaceMapArrayAt (base + 240#64) witLinFmap ⋆ R) ((witLineagePayload base).At base) := by
  let m := (witLineagePayload base).At base
  let bView := encU64 (base + 48#64) ++ encU64 (base + 112#64) ++
    encU64 (base + 144#64) ++ encU64 2#64 ++ encU64 1#64 ++ encU64 3#64
  let bA := witLinNamesA.flatMap encTopoName
  let bB := witLinNamesB.flatMap encTopoName
  let bC := witLinNamesC.flatMap encTopoName
  let bFm := witLinFmap.flatMap encFaceMapEntry
  have hlV : bView.length = 48 := by simp [bView, encU64_len]
  have hlA : bA.length = 64 := by simp [bA, witLinNamesA, encTopoName_len]
  have hlB : bB.length = 32 := by simp [bB, witLinNamesB, encTopoName_len]
  have hlC : bC.length = 96 := by simp [bC, witLinNamesC, encTopoName_len]
  have hlFm : bFm.length = 128 := by simp [bFm, witLinFmap, encFaceMapEntry_len]
  have hm0 : Eq ((bView ++ bA ++ bB ++ bC ++ bFm).At base) m := rfl
  rw [eq_append_At _ _ _ (by simp [hlV, hlA, hlB, hlC, hlFm]),
    eq_append_At _ _ _ (by simp [hlV, hlA, hlB, hlC]),
    eq_append_At _ _ _ (by simp [hlV, hlA, hlB]),
    eq_append_At _ _ _ (by simp [hlV, hlA])] at hm0
  simp only [List.length_append, hlV, hlA, hlB, hlC] at hm0
  have hViewSplit : Eq (bView.At base) =
      (cell64 base (base + 48#64) ⋆ cell64 (base + 8#64) (base + 112#64) ⋆
       cell64 (base + 16#64) (base + 144#64) ⋆ cell64 (base + 24#64) 2#64 ⋆
       cell64 (base + 32#64) 1#64 ⋆ cell64 (base + 40#64) 3#64) := by
    funext m1; dsimp only [bView]; simp only [List.append_assoc]
    repeat rw [eq_append_At _ _ _ (by simp [encU64_len])]
    simp only [encU64_len, encU64_At, BitVec.add_assoc, BitVec.reduceAdd]
    exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩
  have hASplit : Eq (bA.At (base + 48#64)) =
      (Eq ((encTopoName ⟨⟨0, 1, 1, 1, 0, 0, 0⟩, 0⟩).At (base + 48#64)) ⋆
       Eq ((encTopoName ⟨⟨0, 1, 1, 2, 1, 0, 1⟩, 1⟩).At (base + 80#64))) := by
    dsimp only [bA]
    simp only [witLinNamesA, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [eq_append_At _ _ _ (by simp [encTopoName_len])]
    simp only [encTopoName_len, BitVec.add_assoc, BitVec.reduceAdd]
  have hBSplit : Eq (bB.At (base + 112#64)) =
      Eq ((encTopoName ⟨⟨0, 2, 2, 1, 0, 0, 0⟩, 0⟩).At (base + 112#64)) := by
    dsimp only [bB]; simp only [witLinNamesB, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hCSplit : Eq (bC.At (base + 144#64)) =
      (Eq ((encTopoName ⟨⟨0, 1, 7, 1, 0, 0, 0⟩, 0⟩).At (base + 144#64)) ⋆
       Eq ((encTopoName ⟨⟨0, 1, 7, 1, 0, 1, 0⟩, 1⟩).At (base + 176#64)) ⋆
       Eq ((encTopoName ⟨⟨0, 2, 2, 1, 0, 0, 1⟩, 2⟩).At (base + 208#64))) := by
    funext m1; dsimp only [bC]
    simp only [witLinNamesC, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    repeat rw [eq_append_At _ _ _ (by simp [encTopoName_len])]
    simp only [encTopoName_len, BitVec.add_assoc, BitVec.reduceAdd]
    exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩
  have hmView : (cell64 base (base + 48#64) ⋆ cell64 (base + 8#64) (base + 112#64) ⋆
      cell64 (base + 16#64) (base + 144#64) ⋆ cell64 (base + 24#64) 2#64 ⋆
      cell64 (base + 32#64) 1#64 ⋆ cell64 (base + 40#64) 3#64 ⋆
      (Eq (bA.At (base + 48#64)) ⋆ Eq (bB.At (base + 112#64)) ⋆
       Eq (bC.At (base + 144#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := by
    have hV : (Eq (bView.At base) ⋆ (Eq (bA.At (base + 48#64)) ⋆ Eq (bB.At (base + 112#64)) ⋆
        Eq (bC.At (base + 144#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := fperm% hm0
    rw [hViewSplit] at hV; exact fperm% hV
  have hmA : (Eq ((encTopoName ⟨⟨0, 1, 1, 1, 0, 0, 0⟩, 0⟩).At (base + 48#64)) ⋆
      Eq ((encTopoName ⟨⟨0, 1, 1, 2, 1, 0, 1⟩, 1⟩).At (base + 80#64)) ⋆
      (Eq (bView.At base) ⋆ Eq (bB.At (base + 112#64)) ⋆
       Eq (bC.At (base + 144#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := by
    have hA : (Eq (bA.At (base + 48#64)) ⋆ (Eq (bView.At base) ⋆ Eq (bB.At (base + 112#64)) ⋆
        Eq (bC.At (base + 144#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := fperm% hm0
    rw [hASplit] at hA; exact fperm% hA
  have hmB : (Eq ((encTopoName ⟨⟨0, 2, 2, 1, 0, 0, 0⟩, 0⟩).At (base + 112#64)) ⋆
      (Eq (bView.At base) ⋆ Eq (bA.At (base + 48#64)) ⋆
       Eq (bC.At (base + 144#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := by
    have hB : (Eq (bB.At (base + 112#64)) ⋆ (Eq (bView.At base) ⋆ Eq (bA.At (base + 48#64)) ⋆
        Eq (bC.At (base + 144#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := fperm% hm0
    rwa [hBSplit] at hB
  have hmC : (Eq ((encTopoName ⟨⟨0, 1, 7, 1, 0, 0, 0⟩, 0⟩).At (base + 144#64)) ⋆
      Eq ((encTopoName ⟨⟨0, 1, 7, 1, 0, 1, 0⟩, 1⟩).At (base + 176#64)) ⋆
      Eq ((encTopoName ⟨⟨0, 2, 2, 1, 0, 0, 1⟩, 2⟩).At (base + 208#64)) ⋆
      (Eq (bView.At base) ⋆ Eq (bA.At (base + 48#64)) ⋆
       Eq (bB.At (base + 112#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := by
    have hC : (Eq (bC.At (base + 144#64)) ⋆ (Eq (bView.At base) ⋆ Eq (bA.At (base + 48#64)) ⋆
        Eq (bB.At (base + 112#64)) ⋆ Eq (bFm.At (base + 240#64)))) m := fperm% hm0
    rw [hCSplit] at hC; exact fperm% hC
  have hView : TopoLineageViewAt base witLinNamesA witLinNamesB witLinNamesC m := by
    refine ⟨base + 48#64, base + 112#64, base + 144#64,
      loadVal_cell (by decide) (fperm% hmView : (cell64 base (base + 48#64) ⋆ _) m),
      loadVal_cell (by decide) (fperm% hmView : (cell64 (base + 8#64) (base + 112#64) ⋆ _) m),
      loadVal_cell (by decide) (fperm% hmView : (cell64 (base + 16#64) (base + 144#64) ⋆ _) m),
      by simpa [witLinNamesA] using
        loadVal_cell (t := i64) (v := 2#64) (by decide)
          (fperm% hmView : (cell64 (base + 24#64) 2#64 ⋆ _) m),
      by simpa [witLinNamesB] using
        loadVal_cell (t := i64) (v := 1#64) (by decide)
          (fperm% hmView : (cell64 (base + 32#64) 1#64 ⋆ _) m),
      by simpa [witLinNamesC] using
        loadVal_cell (t := i64) (v := 3#64) (by decide)
          (fperm% hmView : (cell64 (base + 40#64) 3#64 ⋆ _) m),
      ⟨by decide, fun i hi => ?_⟩,
      ⟨by decide, fun i hi => ?_⟩,
      ⟨by decide, fun i hi => ?_⟩⟩
    · match i with
      | 0 =>
        simpa [witLinNamesA, BitVec.add_zero] using
          encTopoName_At (base + 48#64) ⟨⟨0, 1, 1, 1, 0, 0, 0⟩, 0⟩
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
            (fperm% hmA : (Eq ((encTopoName _).At (base + 48#64)) ⋆ _) m)
      | 1 =>
        simpa [witLinNamesA, BitVec.add_assoc, BitVec.reduceAdd] using
          encTopoName_At (base + 80#64) ⟨⟨0, 1, 1, 2, 1, 0, 1⟩, 1⟩
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
            (fperm% hmA : (Eq ((encTopoName _).At (base + 80#64)) ⋆ _) m)
      | i + 2 =>
        simp only [witLinNamesA, List.length_cons, List.length_nil] at hi
        exact absurd hi nat_not_add_lt_f
    · match i with
      | 0 =>
        simpa [witLinNamesB, BitVec.add_zero] using
          encTopoName_At (base + 112#64) ⟨⟨0, 2, 2, 1, 0, 0, 0⟩, 0⟩
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) hmB
      | i + 1 => simp [witLinNamesB] at hi
    · match i with
      | 0 =>
        simpa [witLinNamesC, BitVec.add_zero] using
          encTopoName_At (base + 144#64) ⟨⟨0, 1, 7, 1, 0, 0, 0⟩, 0⟩
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
            (fperm% hmC : (Eq ((encTopoName _).At (base + 144#64)) ⋆ _) m)
      | 1 =>
        simpa [witLinNamesC, BitVec.add_assoc, BitVec.reduceAdd] using
          encTopoName_At (base + 176#64) ⟨⟨0, 1, 7, 1, 0, 1, 0⟩, 1⟩
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
            (fperm% hmC : (Eq ((encTopoName _).At (base + 176#64)) ⋆ _) m)
      | 2 =>
        simpa [witLinNamesC, BitVec.add_assoc, BitVec.reduceAdd] using
          encTopoName_At (base + 208#64) ⟨⟨0, 2, 2, 1, 0, 0, 1⟩, 2⟩
            (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
            (fperm% hmC : (Eq ((encTopoName _).At (base + 208#64)) ⋆ _) m)
      | i + 3 =>
        simp only [witLinNamesC, List.length_cons, List.length_nil] at hi
        exact absurd hi nat_not_add_lt_f
  have hFm : ∀ m1, Eq (bFm.At (base + 240#64)) m1 →
      FaceMapArrayAt (base + 240#64) witLinFmap m1 := by
    intro m1 hm1
    dsimp only [bFm] at hm1
    simp only [witLinFmap, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm1
    repeat rw [eq_append_At _ _ _ (by simp [encFaceMapEntry_len])] at hm1
    simp only [encFaceMapEntry_len, BitVec.add_assoc, BitVec.reduceAdd] at hm1
    simp only [witLinFmap, FaceMapArrayAt, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
    exact sep_both (encFaceMapEntry_At _ _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (sep_both (encFaceMapEntry_At _ _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide))
        (sep_both (encFaceMapEntry_At _ _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide))
          (encFaceMapEntry_At _ _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)))) m1 hm1
  have hRe : (Eq (bFm.At (base + 240#64)) ⋆ (Eq (bView.At base) ⋆ Eq (bA.At (base + 48#64)) ⋆
      Eq (bB.At (base + 112#64)) ⋆ Eq (bC.At (base + 144#64)))) m := fperm% hm0
  exact ⟨hView, _, sep_mono hFm hRe⟩

/-- Non-vacuity `nativeSpec` execution witness: running `brep_toponame_check_lineage` on the
`n_c = 3` Boolean face-lineage payload provably returns `BREP_OK (1#64)`! -/
theorem witLineage_nativeSpec_ok (base : BitVec 64) {X : XPost} :
    brepPureGprFullUnit.nativeSpec "brep_toponame_check_lineage"
      brepLineageFullNativeArgs
      (base, base + 240#64, 4#64, witLinFeatId, ())
      ((witLineagePayload base).At base)
      (fun rets m' => m' = (witLineagePayload base).At base ∧ rets.1 = 1#64) X := by
  obtain ⟨hView, R, hFmap⟩ := witLineagePayload_heap base
  exact brepTopoNameCheckLineage_ok_nativeSpec (by decide) hView hFmap witLineage_certOk

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 brepCheckBvhCoverTree_full_nativeSpec
#assert_std3 brepTopoNameCheckLineage_full_nativeSpec
#assert_std3 brep_check_bvh_cover_tree_ok_wp
#assert_std3 brepCheckBvhCoverTree_ok_nativeSpec
#assert_std3 brep_toponame_check_lineage_ok_wp
#assert_std3 brepTopoNameCheckLineage_ok_nativeSpec
#assert_std3 witBvhNodesA_wf
#assert_std3 witBvhNodesB_wf
#assert_std3 witBvhItems_disjoint
#assert_std3 witBvhSteps_valid
#assert_std3 witBvhPayload_length
#assert_std3 witBvhPayload_heap
#assert_std3 witBvh_nativeSpec_ok
#assert_std3 witLineage_certOk
#assert_std3 witLineagePayload_length
#assert_std3 witLineagePayload_heap
#assert_std3 witLineage_nativeSpec_ok

end

end LeanQbe.T.Examples.BRep.Proofs
