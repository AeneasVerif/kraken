/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# `ConstMap` (`PHashMap` + `ImportedTree` + `ConstTrie`) Lookup WP Proofs (`Env/ProofsUpstream`)

Zero-`sorry`, `0`-`Accel/`-import, `Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP
proofs closing the full read-only upstream `Lean.Kernel.Environment` lookup stack (`7` fns):
- `lk_up_phashmap_find_wp` (32-way HAMT `entries` + `collision`),
- `lk_up_trie_find_child_wp` (hash-sorted lower-bound binary search + `lastPartEq` scan),
- `lk_up_ctrie_find_wp`, `lk_up_itree_find_wp` (strict fail-closed on unforced `LkThunk`),
- `lk_up_ctrie_find_noalloc_wp`, `lk_up_itree_find_noalloc_wp`,
- `lk_up_env_find_wp` (`map₂` local override checked BEFORE imported `map₁.tree`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open scoped LeanQbe.T.FC

private theorem bv_add_assoc_eq' (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

private theorem bv64_mul8_eq (i : BitVec 64) (hi : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

private theorem bv64_shr1_div2 (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem bv64_shr_shift5 (h : BitVec 64) (d : Nat) (hd : d < 14) :
    (h >>> BitVec.ofNat 64 (5 * d)) >>> (5 : BitVec 64) =
      h >>> BitVec.ofNat 64 (5 * (d + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.ushiftRight_eq', BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (5 : BitVec 64).toNat = 5 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← Nat.shiftRight_add,
    show 5 * d + 5 = 5 * (d + 1) by omega]

private theorem lkUpNameHashSpec_of_upName {m : Mem 64} {p : BitVec 64} {nm : LkName}
    (h : UpNameAt m p nm) {Q : Post [i64]} {X : XPost} (hQ : Q (nm.hash, ()) m) :
    lkUpNameHashSpec (p, ()) m Q X := by
  dsimp only [lkUpNameHashSpec]
  cases nm with
  | anonymous => rw [h, ite_eq_left rfl]; exact hQ
  | str _ _ =>
    rcases h with ⟨hp0, hns, _, _, _, _, _, hch, _, _⟩
    have hne1 : p ≠ 1#64 := fun he => by subst he; exact absurd hns (by decide)
    have hnb : ¬ (p = 0#64 ∨ isTaggedScalar p = true) := by
      rintro (rfl | hst)
      · exact hp0 rfl
      · rw [hst] at hns; exact absurd hns (by decide)
    rw [ite_eq_right hne1, ite_eq_right hnb]; exact ⟨_, hch, hQ⟩
  | num _ _ =>
    rcases h with ⟨hp0, hns, _, _, _, _, _, hch, _, _⟩
    have hne1 : p ≠ 1#64 := fun he => by subst he; exact absurd hns (by decide)
    have hnb : ¬ (p = 0#64 ∨ isTaggedScalar p = true) := by
      rintro (rfl | hst)
      · exact hp0 rfl
      · rw [hst] at hns; exact absurd hns (by decide)
    rw [ite_eq_right hne1, ite_eq_right hnb]; exact ⟨_, hch, hQ⟩

public section

/-! ## 1. Read-Only `PersistentHashMap` (`lk_up_phashmap_find`) -/

/-- Pure 32-way `PersistentHashMap.Node` model (`entries` or `collision`). -/
inductive UpPHMNode where
  | entries (es : List (Option (Sum (LkName × BitVec 64) UpPHMNode)))
  | collision (ks : List LkName) (vs : List (BitVec 64))

@[expose] def upPhmColFind (ks : List LkName) (vs : List (BitVec 64)) (key : LkName) : BitVec 64 :=
  match ks, vs with
  | k :: ks', v :: vs' => if k = key then v else upPhmColFind ks' vs' key
  | _, _ => 0#64

@[expose] def upPhmFindPure (node : UpPHMNode) (key : LkName) (h : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | d + 1 =>
    match node with
    | .entries es =>
      match es[(h &&& 31#64).toNat]? with
      | some (some (.inl (k, v))) => if k = key then v else 0#64
      | some (some (.inr sub)) => upPhmFindPure sub key (h >>> 5) d
      | _ => 0#64
    | .collision ks vs => upPhmColFind ks vs key

/-- Read-only heap realization of `PersistentHashMap.Node` in `m`. -/
@[expose] def UpPHMNodeAt (m : Mem 64) (p : BitVec 64) : UpPHMNode → Prop
  | .entries es =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    (∃ hdr : LeanObjHdr, hdr.tag = 0#8 ∧ UpHdrAt m p hdr) ∧
    ∃ (arrP : BitVec 64) (rawEs : List (BitVec 64)),
      UpCell64 m (p + 8#64) arrP ∧ UpArrayAt m arrP rawEs ∧ rawEs.length = es.length ∧
      ∀ (i : Nat) (hi : i < es.length) (hiR : i < rawEs.length),
        let ep := rawEs[i]'hiR
        match hEq : es[i] with
        | none => ep = 0#64 ∨ isTaggedScalar ep = true
        | some (.inl (k, v)) =>
          ep ≠ 0#64 ∧ isTaggedScalar ep = false ∧
          (∃ ehdr : LeanObjHdr, ehdr.tag = 0#8 ∧ UpHdrAt m ep ehdr) ∧
          ∃ kp : BitVec 64, UpCell64 m (ep + 8#64) kp ∧ UpCell64 m (ep + 16#64) v ∧
            UpNameAt m kp k
        | some (.inr sub) =>
          ep ≠ 0#64 ∧ isTaggedScalar ep = false ∧
          (∃ ehdr : LeanObjHdr, ehdr.tag = 1#8 ∧ UpHdrAt m ep ehdr) ∧
          ∃ subP : BitVec 64, UpCell64 m (ep + 8#64) subP ∧ UpPHMNodeAt m subP sub
  | .collision ks vs =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ks.length = vs.length ∧
    (∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt m p hdr) ∧
    ∃ (ksP vsP : BitVec 64) (kPtrs : List (BitVec 64)),
      UpCell64 m (p + 8#64) ksP ∧ UpCell64 m (p + 16#64) vsP ∧
      UpArrayAt m ksP kPtrs ∧ UpArrayAt m vsP vs ∧ kPtrs.length = ks.length ∧
      ∀ (i : Nat) (hi : i < ks.length) (hiK : i < kPtrs.length), UpNameAt m (kPtrs[i]'hiK) ks[i]
termination_by n => sizeOf n
decreasing_by
  have hm := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  rw [hEq] at hm
  simp only [UpPHMNode.entries.sizeOf_spec, Option.some.sizeOf_spec, Sum.inr.sizeOf_spec] at *
  omega

@[expose] def lkUpPHashMapFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, root, name, ()) m Q _ =>
    ∃ (uNode : UpPHMNode) (nm : LkName),
      UpPHMNodeAt m root uNode ∧ UpNameAt m name nm ∧
      Q (upPhmFindPure uNode nm nm.hash 14, ()) m

private theorem upPhmColFind_drop (ks : List LkName) (vs : List (BitVec 64)) (key : LkName)
    (i : Nat) (hi : i < ks.length) (hlen : ks.length = vs.length) :
    upPhmColFind (ks.drop i) (vs.drop i) key =
      if ks[i] = key then vs[i]'(by omega)
      else upPhmColFind (ks.drop (i + 1)) (vs.drop (i + 1)) key := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons (by omega : i < vs.length)]
  rfl

theorem lk_up_phashmap_find_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHash : Γ.Has "lk_up_name_hash" lkUpNameHashSpec)
    (hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkUpPHashMapFindSpec xs m Q X → Func.wp Γ lk_up_phashmap_find.body xs m Q X := by
  dsimp [lk_up_phashmap_find]; rintro ⟨pool, root0, name, ⟨⟩⟩ m Q X ⟨uNode0, nm, hRoot0, hNm, hQ⟩
  have hnm0 : name ≠ 0#64 := hNm.ne_zero
  unfold Func.wp lk_up_phashmap_find_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
      refine lkUpNameHashSpec_of_upName hNm ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_while_record (ts := [i64, i64, i32])
            (α := BitVec 64 × BitVec 64 × BitVec 32 × UpPHMNode)
            (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => 14 - s.2.2.1.toNat)
            (fun s => s.2.2.1.toNat ≤ 14 ∧ UpPHMNodeAt m s.1 s.2.2.2 ∧
              upPhmFindPure s.2.2.2 nm s.2.1 (14 - s.2.2.1.toNat) =
                upPhmFindPure uNode0 nm nm.hash 14)
            (fun _ => Eq m) emp
            (fun _L hL => hL (root0, nm.hash, 0#32, uNode0) m
              ⟨Nat.zero_le _, hRoot0, by simp⟩ (by rw [sep_emp]))
            fun _L ⟨node, h, depth, curN⟩ m1 ⟨hdle, hcur, hres⟩ hm1 ih => ?_
          rw [sep_emp] at hm1; subst hm1
          dsimp only [Blocks.get] at hdle hcur hres ⊢
          by_cases hdlt : depth.toNat < 14
          · have hult : depth.ult 14#32 = true := by simp [BitVec.ult, hdlt]
            have hrem : 14 - depth.toNat = (14 - (depth.toNat + 1)) + 1 := by omega
            cases curN with
            | entries es =>
              unfold UpPHMNodeAt at hcur
              rcases hcur with ⟨hn0, hnns, ⟨hdr, ht0, ⟨Fh, hmh⟩⟩, arrP, rawEs,
                ⟨Fa, hca⟩, ⟨ha0, hans, halen, ⟨ahdr, aht, ⟨Fah, hmah⟩⟩, ⟨Fasz, hcasz⟩, haEl⟩,
                hrel, hEntries⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                rw [ite_eq_left ⟨hn0, hnns⟩]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                  rw [ite_eq_right (by rw [hnns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩
                  rw [ht0]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨arrP, Fa,
                      by simpa [bv_add_assoc_eq' node 8#64 0#64 8#64 (by decide)] using hca, ?_⟩
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                      rw [ite_eq_left ⟨ha0, hans⟩]
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                        rw [ite_eq_right (by rw [hans]; decide)]; refine ⟨ahdr, Fah, hmah, ?_⟩
                        rw [aht]
                        have hsz_tn : (BitVec.ofNat 64 rawEs.length).toNat = rawEs.length := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        by_cases hjlt : (h &&& 31#64).toNat < rawEs.length
                        · have hjlt_es : (h &&& 31#64).toNat < es.length := by omega
                          have hju : (h &&& 31#64).ult (BitVec.ofNat 64 rawEs.length) = true := by
                            simp only [BitVec.ult, hsz_tn, decide_eq_true_eq]; exact hjlt
                          have hjnge :
                              (BitVec.ofNat 64 rawEs.length).ule (h &&& 31#64) = false := by
                            simp only [BitVec.ule, hsz_tn, decide_eq_false_iff_not]; omega
                          obtain ⟨Fej, hcej⟩ := haEl (h &&& 31#64).toNat hjlt
                          have hjm8 : (h &&& 31#64) * 8#64 =
                              BitVec.ofNat 64 ((h &&& 31#64).toNat * 8) :=
                            bv64_mul8_eq (h &&& 31#64) (by omega)
                          rw [← hjm8] at hcej
                          have hspecJ := hEntries (h &&& 31#64).toNat hjlt_es hjlt
                          dsimp only at hspecJ
                          rw [hrem] at hres; conv at hres => lhs; unfold upPhmFindPure
                          dsimp only at hres
                          rw [List.getElem?_eq_getElem hjlt_es] at hres
                          cases hesj : es[(h &&& 31#64).toNat]'hjlt_es with
                          | none =>
                            rw [hesj] at hspecJ hres; dsimp only at hres
                            rw [← hres] at hQ
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hPtr
                              dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                              have hnp : ¬ (rawEs[(h &&& 31#64).toNat] ≠ 0#64 ∧
                                  isTaggedScalar rawEs[(h &&& 31#64).toNat] = false) := by
                                rintro ⟨h0, hns⟩; rcases hspecJ with h0' | hst
                                · exact h0 h0'
                                · rw [hst] at hns; exact absurd hns (by decide)
                              rw [ite_eq_right hnp]; sym => fsteps
                          | some s =>
                            cases s with
                            | inl kv =>
                              rcases kv with ⟨k, v⟩
                              rw [hesj] at hspecJ hres; dsimp only at hres
                              rcases hspecJ with ⟨he0, hens, ⟨ehdr, eht, ⟨Feh, hmeh⟩⟩,
                                kp, ⟨Fkp, hckp⟩, ⟨Fv, hcv⟩, hkp⟩
                              have hkp0 : kp ≠ 0#64 := hkp.ne_zero
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hPtr
                                dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                                rw [ite_eq_left ⟨he0, hens⟩]
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hTag
                                  dsimp only [vals, Arg.val, lkObjTagSpec]
                                  rw [ite_eq_right (by rw [hens]; decide)]
                                  refine ⟨ehdr, Feh, hmeh, ?_⟩; rw [eht]
                                  sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨kp, Fkp,
                                      by simpa [bv_add_assoc_eq' _ 8#64 0#64 8#64 rfl] using hckp,
                                      ?_⟩
                                    sym => fsteps; ftactic =>
                                      apply wp_call_of_spec; apply hNameEq
                                      dsimp only [vals, Arg.val, lkNameEqSpec]
                                      refine ⟨k, nm, hkp, hNm, ?_⟩
                                      by_cases hkn : k = nm
                                      · rw [ite_eq_left hkn] at hres ⊢; rw [← hres] at hQ
                                        sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; apply hGet
                                          dsimp only [vals, Arg.val, lkCtorGetSpec]
                                          exact ⟨v, Fv,
                                            by simpa [bv_add_assoc_eq' _ 8#64 8#64 16#64 rfl]
                                              using hcv,
                                            hQ⟩
                                      · rw [ite_eq_right hkn] at hres ⊢; rw [← hres] at hQ
                                        sym => fsteps
                            | inr sub =>
                              rw [hesj] at hspecJ hres; dsimp only at hres
                              rcases hspecJ with ⟨he0, hens, ⟨ehdr, eht, ⟨Feh, hmeh⟩⟩,
                                subP, ⟨FsP, hcsP⟩, hsub⟩
                              have hd1 : (depth + 1#32).toNat = depth.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hPtr
                                dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                                rw [ite_eq_left ⟨he0, hens⟩]
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hTag
                                  dsimp only [vals, Arg.val, lkObjTagSpec]
                                  rw [ite_eq_right (by rw [hens]; decide)]
                                  refine ⟨ehdr, Feh, hmeh, ?_⟩; rw [eht]
                                  sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨subP, FsP,
                                      by simpa [bv_add_assoc_eq' _ 8#64 0#64 8#64 rfl] using hcsP,
                                      ?_⟩
                                    sym => fsteps; tactic =>
                                      exact ih (subP, h >>> 5#64, depth + 1#32, sub) m
                                        (by dsimp only; rw [hd1]; omega)
                                        ⟨by rw [hd1]; omega, hsub,
                                         by dsimp only; rw [hd1]; exact hres⟩
                                        (by rw [sep_emp])
                        · have hjnge : (BitVec.ofNat 64 rawEs.length).ule (h &&& 31#64) = true := by
                            simp only [BitVec.ule, hsz_tn, decide_eq_true_eq]; omega
                          have hju : (h &&& 31#64).ult (BitVec.ofNat 64 rawEs.length) = false := by
                            simp only [BitVec.ult, hsz_tn, decide_eq_false_iff_not]; omega
                          rw [hrem] at hres; conv at hres => lhs; unfold upPhmFindPure
                          dsimp only at hres
                          rw [List.getElem?_eq_none
                            (by omega : es.length ≤ (h &&& 31#64).toNat)] at hres
                          dsimp only at hres; rw [← hres] at hQ
                          sym => fsteps
            | collision ks vs =>
              unfold UpPHMNodeAt at hcur
              rcases hcur with ⟨hn0, hnns, hkveq, ⟨hdr, ht1, ⟨Fh, hmh⟩⟩,
                ksP, vsP, kPtrs, ⟨Fks, hcks⟩, ⟨Fvs, hcvs⟩,
                ⟨hk0, hkns, hklen, ⟨khdr, kht, ⟨Fkh, hmkh⟩⟩, ⟨Fksz, hcksz⟩, hkEl⟩,
                ⟨hv0, hvns, hvlen, ⟨vhdr, vht, ⟨Fvh, hmvh⟩⟩, ⟨Fvsz, hcvsz⟩, hvEl⟩,
                hkpl, hkNames⟩
              have hszEq : BitVec.ofNat 64 kPtrs.length = BitVec.ofNat 64 vs.length := by
                rw [hkpl, hkveq]
              rw [hrem] at hres; conv at hres => lhs; unfold upPhmFindPure
              dsimp only at hres
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                rw [ite_eq_left ⟨hn0, hnns⟩]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                  rw [ite_eq_right (by rw [hnns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩
                  rw [ht1]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨ksP, Fks,
                      by simpa [bv_add_assoc_eq' node 8#64 0#64 8#64 (by decide)] using hcks, ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨vsP, Fvs,
                        by simpa [bv_add_assoc_eq' node 8#64 8#64 16#64 (by decide)] using hcvs, ?_⟩
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                        rw [ite_eq_left ⟨hk0, hkns⟩]
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; apply hPtr
                          dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                          rw [ite_eq_left ⟨hv0, hvns⟩]
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hTag
                            dsimp only [vals, Arg.val, lkObjTagSpec]
                            rw [ite_eq_right (by rw [hkns]; decide)]; refine ⟨khdr, Fkh, hmkh, ?_⟩
                            rw [kht]
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hTag
                              dsimp only [vals, Arg.val, lkObjTagSpec]
                              rw [ite_eq_right (by rw [hvns]; decide)]
                              refine ⟨vhdr, Fvh, hmvh, ?_⟩; rw [vht]
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_while_record (ts := [i64]) (α := BitVec 64)
                                  (fun i => (i, ())) (fun i => ks.length - i.toNat)
                                  (fun i => i.toNat ≤ ks.length ∧
                                    upPhmColFind (ks.drop i.toNat) (vs.drop i.toNat) nm =
                                      upPhmFindPure uNode0 nm nm.hash 14)
                                  (fun _ => Eq m) emp
                                  (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, by simpa using hres⟩
                                    (by rw [sep_emp]))
                                  fun _L i m2 ⟨hile, hcol⟩ hm2 ih2 => ?_
                                rw [sep_emp] at hm2; subst hm2
                                dsimp only [Blocks.get] at hile hcol ⊢
                                by_cases hilt : i.toNat < ks.length
                                · have hult2 : i.ult (BitVec.ofNat 64 kPtrs.length) = true := by
                                    rw [hkpl]; simp only [BitVec.ult, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by omega : ks.length < 2 ^ 64),
                                      decide_eq_true_eq]
                                    exact hilt
                                  obtain ⟨Fki, hcki⟩ := hkEl i.toNat (by omega)
                                  have him8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
                                    bv64_mul8_eq i (by omega)
                                  rw [← him8] at hcki
                                  have hkni := hkNames i.toNat hilt (by omega)
                                  have hkpi0 : kPtrs[i.toNat]'(by omega) ≠ 0#64 := hkni.ne_zero
                                  rw [upPhmColFind_drop ks vs nm i.toNat hilt hkveq] at hcol
                                  sym => fsteps; ftactic =>
                                    apply wp_call_of_spec; apply hNameEq
                                    dsimp only [vals, Arg.val, lkNameEqSpec]
                                    refine ⟨ks[i.toNat]'hilt, nm, hkni, hNm, ?_⟩
                                    by_cases hkeq : ks[i.toNat]'hilt = nm
                                    · rw [ite_eq_left hkeq] at hcol ⊢; rw [← hcol] at hQ
                                      obtain ⟨Fvi, hcvi⟩ := hvEl i.toNat (by omega)
                                      rw [← him8] at hcvi
                                      sym => fsteps
                                    · rw [ite_eq_right hkeq] at hcol ⊢
                                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                        rw [BitVec.toNat_add,
                                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]
                                      have hnext := ih2 (i + 1#64) m (by rw [hi1]; omega)
                                        ⟨by rw [hi1]; omega, by rw [hi1]; exact hcol⟩
                                        (by rw [sep_emp])
                                      clear ih2 hQ; sym => fsteps
                                · have hult2 : i.ult (BitVec.ofNat 64 kPtrs.length) = false := by
                                    rw [hkpl]; simp only [BitVec.ult, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by omega : ks.length < 2 ^ 64),
                                      decide_eq_false_iff_not]
                                    omega
                                  rw [List.drop_eq_nil_of_le (by omega),
                                    List.drop_eq_nil_of_le (by omega)] at hcol
                                  dsimp only [upPhmColFind] at hcol; rw [← hcol] at hQ
                                  sym => fsteps
          · have hult : depth.ult 14#32 = false := by simp [BitVec.ult, hdlt]
            have hz : 14 - depth.toNat = 0 := by omega
            rw [hz] at hres; conv at hres => lhs; unfold upPhmFindPure
            rw [← hres] at hQ
            sym => fsteps

/-! ## 2. Hash-Sorted Binary Search + Scan (`lk_up_trie_find_child`) -/

@[expose] def upTrieLowerBound (cs : List (BitVec 64 × LkName)) (h : BitVec 64)
    (lo hi : Nat) : Nat :=
  if _hlt : lo < hi then
    let mid := lo + (hi - lo) / 2
    match cs[mid]? with
    | some (_, knm) =>
      if knm.hash.toNat < h.toNat then upTrieLowerBound cs h (mid + 1) hi
      else upTrieLowerBound cs h lo mid
    | none => lo
  else lo
termination_by hi - lo

@[expose] def upTrieScanRun (cs : List (BitVec 64 × LkName)) (target : LkName) (j : Nat) :
    BitVec 64 :=
  if _hlt : j < cs.length then
    let (elem, knm) := cs[j]
    if knm.hash = target.hash then
      if lkNameLastPartEq knm target then elem
      else upTrieScanRun cs target (j + 1)
    else 0#64
  else 0#64
termination_by cs.length - j

@[expose] def upTrieFindChildPure (cs : List (BitVec 64 × LkName)) (target : LkName) : BitVec 64 :=
  if cs.isEmpty then 0#64
  else upTrieScanRun cs target (upTrieLowerBound cs target.hash 0 cs.length)

/-- Read-only element-key witness for a single `ConstTrie` or `ImportedTree` child element. -/
@[expose] def UpTrieElemKeyAt (m : Mem 64) (isItree : Bool) (elem : BitVec 64)
    (knm : LkName) : Prop :=
  elem ≠ 0#64 ∧ isTaggedScalar elem = false ∧
  if isItree then
    ∃ (hdr : LeanObjHdr), UpHdrAt m elem hdr ∧
      if hdr.tag = 0#8 then
        ∃ (tr kPtr : BitVec 64), tr ≠ 0#64 ∧ isTaggedScalar tr = false ∧
          UpCell64 m (elem + 16#64) tr ∧ UpCell64 m (tr + 8#64) kPtr ∧ UpNameAt m kPtr knm
      else
        ∃ kPtr : BitVec 64, UpCell64 m (elem + 8#64) kPtr ∧ UpNameAt m kPtr knm
  else
    ∃ kPtr : BitVec 64, UpCell64 m (elem + 8#64) kPtr ∧ UpNameAt m kPtr knm

@[expose] def UpTrieChildrenAt (m : Mem 64) (isItree : Bool) (arrP : BitVec 64)
    (cs : List (BitVec 64 × LkName)) : Prop :=
  UpArrayAt m arrP (cs.map Prod.fst) ∧
  ∀ (i : Nat) (hi : i < cs.length), UpTrieElemKeyAt m isItree cs[i].1 cs[i].2

@[expose] def lkUpTrieFindChildSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (_pool, arrP, target, isItree, ()) m Q _ =>
    ∃ (cs : List (BitVec 64 × LkName)) (tnm : LkName),
      UpTrieChildrenAt m (isItree ≠ 0#32) arrP cs ∧ UpNameAt m target tnm ∧
      Q (upTrieFindChildPure cs tnm, ()) m

private theorem lkUpTrieElemKeySpec_of_at {m : Mem 64} {isItree : BitVec 32}
    {elem : BitVec 64} {knm : LkName} (h : UpTrieElemKeyAt m (isItree ≠ 0#32) elem knm)
    {Q : Post [i64]} {X : XPost}
    (hQ : ∀ kPtr, UpNameAt m kPtr knm → Q (kPtr, ()) m) :
    lkUpTrieElemKeySpec (elem, isItree, ()) m Q X := by
  rcases h with ⟨he0, hens, hbr⟩
  dsimp only [lkUpTrieElemKeySpec]
  have hnb : ¬ (elem = 0#64 ∨ isTaggedScalar elem = true) := by
    rintro (rfl | hst)
    · exact he0 rfl
    · rw [hst] at hens; exact absurd hens (by decide)
  rw [ite_eq_right hnb]
  by_cases hi : isItree = 0#32
  · subst hi; simp only [ne_eq, not_true_eq_false, decide_false, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨kPtr, hck, hnm⟩; exact ⟨kPtr, hck, hQ kPtr hnm⟩
  · simp only [hi, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hbr ⊢
    rcases hbr with ⟨hdr, hmh, hbr2⟩; refine ⟨hdr, hmh, ?_⟩
    by_cases h0 : hdr.tag = 0#8
    · rw [ite_eq_left h0] at hbr2 ⊢
      rcases hbr2 with ⟨tr, kPtr, htr0, htrns, hctr, hck, hnm⟩
      refine ⟨tr, hctr, ?_⟩
      have htnb : ¬ (tr = 0#64 ∨ isTaggedScalar tr = true) := by
        rintro (rfl | hst)
        · exact htr0 rfl
        · rw [hst] at htrns; exact absurd htrns (by decide)
      rw [ite_eq_right htnb]; exact ⟨kPtr, hck, hQ kPtr hnm⟩
    · rw [ite_eq_right h0] at hbr2 ⊢
      rcases hbr2 with ⟨kPtr, hck, hnm⟩; exact ⟨kPtr, hck, hQ kPtr hnm⟩

theorem lk_up_trie_find_child_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hHash : Γ.Has "lk_up_name_hash" lkUpNameHashSpec)
    (hElemKey : Γ.Has "lk_up_trie_elem_key" lkUpTrieElemKeySpec)
    (hLastEq : Γ.Has "lk_up_name_last_part_eq" lkUpNameLastPartEqSpec) :
    ∀ xs m Q X, lkUpTrieFindChildSpec xs m Q X →
      Func.wp Γ lk_up_trie_find_child.body xs m Q X := by
  dsimp [lk_up_trie_find_child]; rintro ⟨pool, arrP, target, isI, ⟨⟩⟩ m Q X ⟨cs, tnm, hCh, hTnm, hQ⟩
  rcases hCh with ⟨⟨ha0, hans, halen, ⟨ahdr, aht, ⟨Fah, hmah⟩⟩, ⟨Fasz, hcasz⟩, haElRaw⟩, hElem⟩
  rw [List.length_map] at halen hcasz
  have haEl : ∀ (i : Nat) (hi : i < cs.length),
      UpCell64 m (arrP + 24#64 + BitVec.ofNat 64 (i * 8)) cs[i].1 := fun i hi => by
    have h := haElRaw i (by simp [hi])
    rwa [List.getElem_map] at h
  unfold Func.wp lk_up_trie_find_child_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
    rw [ite_eq_left ⟨ha0, hans⟩]
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by rw [hans]; decide)]; refine ⟨ahdr, Fah, hmah, ?_⟩
      rw [aht]
      by_cases hsz0 : cs.length = 0
      · have hbv0 : BitVec.ofNat 64 cs.length = 0#64 := by simp [hsz0]
        have hemp : cs.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hsz0
        unfold upTrieFindChildPure at hQ; rw [ite_eq_left hemp] at hQ
        rw [hbv0] at hcasz; sym => fsteps
      · have hbv_ne0 : BitVec.ofNat 64 cs.length ≠ 0#64 := fun h => hsz0 (by
          have := congrArg BitVec.toNat h
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cs.length < 2 ^ 64)] using this)
        have hemp : cs.isEmpty = false := by
          cases h : cs.isEmpty
          · rfl
          · exact absurd (List.isEmpty_iff_length_eq_zero.mp h) hsz0
        unfold upTrieFindChildPure at hQ; rw [ite_eq_right (by rw [hemp]; decide)] at hQ
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
          refine lkUpNameHashSpec_of_upName hTnm ?_
          sym => fsteps_nogrp; ftactic =>
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
              (fun s => (s.1, s.2, ())) (fun s => s.2.toNat - s.1.toNat)
              (fun s => s.1.toNat ≤ s.2.toNat ∧ s.2.toNat ≤ cs.length ∧
                upTrieLowerBound cs tnm.hash s.1.toNat s.2.toNat =
                  upTrieLowerBound cs tnm.hash 0 cs.length)
              (fun _ => Eq m) emp
              (fun _L hL => hL (0#64, BitVec.ofNat 64 cs.length) m
                ⟨Nat.zero_le _, by simp [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : cs.length < 2 ^ 64)],
                 by simp [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : cs.length < 2 ^ 64)]⟩
                (by rw [sep_emp]))
              fun _L ⟨lo, hi⟩ m1 ⟨hlh, hhi, hlb⟩ hm1 ih => ?_
            rw [sep_emp] at hm1; subst hm1
            dsimp only [Blocks.get] at hlh hhi hlb ⊢
            by_cases hlt : lo.toNat < hi.toNat
            · have hult : lo.ult hi = true := by simp [BitVec.ult, hlt]
              let mid := lo + ((hi - lo) >>> 1#64)
              have hmid_tn : mid.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
                have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
                  BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hlh)
                have hshr : ((hi - lo) >>> 1#64).toNat = (hi.toNat - lo.toNat) / 2 := by
                  rw [bv64_shr1_div2, hsub]
                dsimp only [mid]
                rw [BitVec.toNat_add, hshr, Nat.mod_eq_of_lt (by omega)]
              have hmid_lt : mid.toNat < cs.length := by omega
              obtain ⟨Fmid, hcmid⟩ := haEl mid.toNat hmid_lt
              have hmm8 : mid * 8#64 = BitVec.ofNat 64 (mid.toNat * 8) :=
                bv64_mul8_eq mid (by omega)
              rw [← hmm8] at hcmid
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hElemKey; dsimp only [vals, Arg.val]
                refine lkUpTrieElemKeySpec_of_at (hElem mid.toNat hmid_lt) fun ckP hckNm => ?_
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
                  refine lkUpNameHashSpec_of_upName hckNm ?_
                  conv at hlb => lhs; unfold upTrieLowerBound
                  rw [dite_eq_left hlt] at hlb
                  dsimp only at hlb
                  rw [← hmid_tn, List.getElem?_eq_getElem hmid_lt] at hlb
                  dsimp only at hlb
                  by_cases hhlt : cs[mid.toNat].2.hash.toNat < tnm.hash.toNat
                  · have hult_h : cs[mid.toNat].2.hash.ult tnm.hash = true := by
                      simp [BitVec.ult, hhlt]
                    rw [ite_eq_left hhlt] at hlb
                    have hm1 : (mid + 1#64).toNat = mid.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym => fsteps; tactic =>
                      exact ih (mid + 1#64, hi) m (by dsimp only at hlh hhi ⊢; rw [hm1]; omega)
                        ⟨by dsimp only at hlh hhi ⊢; rw [hm1]; omega, hhi,
                         by dsimp only; rw [hm1]; exact hlb⟩
                        (by rw [sep_emp])
                  · have hult_h : cs[mid.toNat].2.hash.ult tnm.hash = false := by
                      simp [BitVec.ult, hhlt]
                    rw [ite_eq_right hhlt] at hlb
                    sym => fsteps; tactic =>
                      exact ih (lo, mid) m (by dsimp only at hlh hhi ⊢; omega)
                        ⟨by dsimp only at hlh hhi ⊢; omega, by dsimp only at hlh hhi ⊢; omega, hlb⟩
                        (by rw [sep_emp])
            · have hult : lo.ult hi = false := by simp [BitVec.ult, hlt]
              conv at hlb => lhs; unfold upTrieLowerBound
              rw [dite_eq_right hlt] at hlb
              rw [← hlb] at hQ
              sym => fsteps_nogrp; ftactic =>
                refine wp_while_record (ts := [i64]) (α := BitVec 64)
                  (fun j => (j, ())) (fun j => cs.length - j.toNat)
                  (fun j => j.toNat ≤ cs.length ∧
                    upTrieScanRun cs tnm j.toNat = upTrieScanRun cs tnm lo.toNat)
                  (fun _ => Eq m) emp
                  (fun _L hL => hL lo m ⟨by omega, rfl⟩ (by rw [sep_emp]))
                  fun _L j m2 ⟨hjle, hscan⟩ hm2 ih2 => ?_
                rw [sep_emp] at hm2; subst hm2
                dsimp only [Blocks.get] at hjle hscan ⊢
                by_cases hjlt : j.toNat < cs.length
                · have hult2 : j.ult (BitVec.ofNat 64 cs.length) = true := by
                    simp only [BitVec.ult, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : cs.length < 2 ^ 64), decide_eq_true_eq]
                    exact hjlt
                  obtain ⟨Fj, hcj⟩ := haEl j.toNat hjlt
                  have hjm8 : j * 8#64 = BitVec.ofNat 64 (j.toNat * 8) := bv64_mul8_eq j (by omega)
                  rw [← hjm8] at hcj
                  conv at hscan => lhs; unfold upTrieScanRun
                  rw [dite_eq_left hjlt] at hscan; dsimp only at hscan
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hElemKey; dsimp only [vals, Arg.val]
                    refine lkUpTrieElemKeySpec_of_at (hElem j.toNat hjlt) fun ckP hckNm => ?_
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
                      refine lkUpNameHashSpec_of_upName hckNm ?_
                      by_cases hheq : cs[j.toNat].2.hash = tnm.hash
                      · rw [ite_eq_left hheq] at hscan
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hLastEq
                          dsimp only [vals, Arg.val, lkUpNameLastPartEqSpec]
                          refine ⟨cs[j.toNat].2, tnm, hckNm, hTnm, ?_⟩
                          by_cases hlpe : lkNameLastPartEq cs[j.toNat].2 tnm = true
                          · rw [hlpe] at hscan ⊢; simp only [↓reduceIte] at hscan ⊢
                            rw [← hscan] at hQ; sym => fsteps
                          · have hlpf : lkNameLastPartEq cs[j.toNat].2 tnm = false :=
                              Bool.eq_false_iff.mpr hlpe
                            rw [hlpf] at hscan ⊢
                            simp only [Bool.false_eq_true, ↓reduceIte] at hscan ⊢
                            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hnext := ih2 (j + 1#64) m (by rw [hj1]; omega)
                              ⟨by rw [hj1]; omega, by rw [hj1]; exact hscan⟩ (by rw [sep_emp])
                            clear ih2 hQ; sym => fsteps
                      · rw [ite_eq_right hheq] at hscan; rw [← hscan] at hQ
                        sym => fsteps
                · have hult2 : j.ult (BitVec.ofNat 64 cs.length) = false := by
                    simp only [BitVec.ult, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : cs.length < 2 ^ 64), decide_eq_false_iff_not]
                    omega
                  conv at hscan => lhs; unfold upTrieScanRun
                  rw [dite_eq_right hjlt] at hscan; rw [← hscan] at hQ
                  sym => fsteps

/-! ## 3. `ConstTrie`, `ImportedTree`, & `Kernel.Environment` Lookup WP Proofs (`5` fns) -/

/-- Pure `ConstTrie` model carrying each child's key and pointer/subtree. -/
inductive UpCTrie where
  | leaf (key : LkName) (val : BitVec 64)
  | inner (key : LkName) (cs : List (BitVec 64 × UpCTrie))
  | node (key : LkName) (val : BitVec 64) (cs : List (BitVec 64 × UpCTrie))

@[expose] def UpCTrie.key : UpCTrie → LkName
  | .leaf k _ | .inner k _ | .node k _ _ => k

@[expose] def upCTrieChildPairs (cs : List (BitVec 64 × UpCTrie)) : List (BitVec 64 × LkName) :=
  cs.map (fun p => (p.1, p.2.key))

private theorem upCTrieChildPairs_map_fst (cs : List (BitVec 64 × UpCTrie)) :
    (upCTrieChildPairs cs).map Prod.fst = cs.map Prod.fst := by
  simp [upCTrieChildPairs, List.map_map, Function.comp_def]

@[expose] def upCTrieFindPure (tr : UpCTrie) (path : List LkName) : Nat → BitVec 64
  | 0 =>
    match tr with
    | .leaf _ v | .node _ v _ => v
    | .inner _ _ => 0#64
  | idx + 1 =>
    match tr with
    | .leaf _ _ => 0#64
    | .inner _ cs | .node _ _ cs =>
      match path[idx]? with
      | none => 0#64
      | some comp =>
        let nxt := upTrieFindChildPure (upCTrieChildPairs cs) comp
        match cs.find? (fun p => p.1 == nxt) with
        | some (_, sub) => if nxt = 0#64 then 0#64 else upCTrieFindPure sub path idx
        | none => 0#64

/-- Read-only heap realization of `ConstTrie` in `m` (with distinct non-zero child pointers). -/
@[expose] def UpCTrieAt (m : Mem 64) (p : BitVec 64) (t : UpCTrie) : Prop :=
  (measure (α := UpCTrie) sizeOf).wf.fix (C := fun _ => BitVec 64 → Prop) (fun t ih p =>
    match t with
    | .leaf k v =>
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (∃ hdr : LeanObjHdr, hdr.tag = 0#8 ∧ UpHdrAt m p hdr) ∧
      ∃ kp : BitVec 64, UpCell64 m (p + 8#64) kp ∧ UpCell64 m (p + 16#64) v ∧ UpNameAt m kp k
    | .inner k cs =>
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt m p hdr) ∧
      ∃ (kp arrP : BitVec 64),
        UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧ UpCell64 m (p + 16#64) arrP ∧
        UpTrieChildrenAt m false arrP (upCTrieChildPairs cs) ∧
        (∀ q, (hq : q ∈ cs) → ih q.2 (by
          show sizeOf q.2 < sizeOf (UpCTrie.inner k cs)
          have hm := List.sizeOf_lt_of_mem hq
          cases q
          simp only [UpCTrie.inner.sizeOf_spec, Prod.mk.sizeOf_spec] at *
          omega) q.1) ∧
        (cs.map Prod.fst).Nodup
    | .node k v cs =>
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (∃ hdr : LeanObjHdr, hdr.tag = 2#8 ∧ UpHdrAt m p hdr) ∧
      ∃ (kp arrP : BitVec 64),
        UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧
        UpCell64 m (p + 16#64) v ∧ UpCell64 m (p + 24#64) arrP ∧
        UpTrieChildrenAt m false arrP (upCTrieChildPairs cs) ∧
        (∀ q, (hq : q ∈ cs) → ih q.2 (by
          show sizeOf q.2 < sizeOf (UpCTrie.node k v cs)
          have hm := List.sizeOf_lt_of_mem hq
          cases q
          simp only [UpCTrie.node.sizeOf_spec, Prod.mk.sizeOf_spec] at *
          omega) q.1) ∧
        (cs.map Prod.fst).Nodup) t p

private theorem UpCTrieAt_leaf (m : Mem 64) (p : BitVec 64) (k : LkName) (v : BitVec 64) :
    UpCTrieAt m p (.leaf k v) =
      (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
       (∃ hdr : LeanObjHdr, hdr.tag = 0#8 ∧ UpHdrAt m p hdr) ∧
       ∃ kp : BitVec 64, UpCell64 m (p + 8#64) kp ∧
         UpCell64 m (p + 16#64) v ∧ UpNameAt m kp k) := by
  unfold UpCTrieAt; rw [WellFounded.fix_eq]

private theorem UpCTrieAt_inner (m : Mem 64) (p : BitVec 64) (k : LkName)
    (cs : List (BitVec 64 × UpCTrie)) :
    UpCTrieAt m p (.inner k cs) =
      (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
       (∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt m p hdr) ∧
       ∃ (kp arrP : BitVec 64),
         UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧ UpCell64 m (p + 16#64) arrP ∧
         UpTrieChildrenAt m false arrP (upCTrieChildPairs cs) ∧
         (∀ q, q ∈ cs → UpCTrieAt m q.1 q.2) ∧
         (cs.map Prod.fst).Nodup) := by
  unfold UpCTrieAt; rw [WellFounded.fix_eq]

private theorem UpCTrieAt_node (m : Mem 64) (p : BitVec 64) (k : LkName) (v : BitVec 64)
    (cs : List (BitVec 64 × UpCTrie)) :
    UpCTrieAt m p (.node k v cs) =
      (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
       (∃ hdr : LeanObjHdr, hdr.tag = 2#8 ∧ UpHdrAt m p hdr) ∧
       ∃ (kp arrP : BitVec 64),
         UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧
         UpCell64 m (p + 16#64) v ∧ UpCell64 m (p + 24#64) arrP ∧
         UpTrieChildrenAt m false arrP (upCTrieChildPairs cs) ∧
         (∀ q, q ∈ cs → UpCTrieAt m q.1 q.2) ∧
         (cs.map Prod.fst).Nodup) := by
  unfold UpCTrieAt; rw [WellFounded.fix_eq]

private theorem upTrieScanRun_mem {cs : List (BitVec 64 × LkName)} {t : LkName} {j : Nat}
    (hne : upTrieScanRun cs t j ≠ 0#64) :
    upTrieScanRun cs t j ∈ cs.map Prod.fst := by
  unfold upTrieScanRun at hne ⊢
  by_cases hlt : j < cs.length
  · simp only [hlt, ↓reduceDIte] at hne ⊢
    by_cases hh : cs[j].2.hash = t.hash
    · simp only [hh, ↓reduceIte] at hne ⊢
      by_cases hlp : lkNameLastPartEq cs[j].2 t = true
      · simp only [hlp, ↓reduceIte]
        exact List.mem_map.mpr ⟨cs[j], List.getElem_mem hlt, rfl⟩
      · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        exact upTrieScanRun_mem hne
    · simp only [hh, ↓reduceIte] at hne; exact absurd rfl hne
  · simp only [hlt, ↓reduceDIte] at hne; exact absurd rfl hne
termination_by cs.length - j

private theorem upTrieFindChildPure_mem {cs : List (BitVec 64 × LkName)} {t : LkName}
    (hne : upTrieFindChildPure cs t ≠ 0#64) :
    upTrieFindChildPure cs t ∈ cs.map Prod.fst := by
  unfold upTrieFindChildPure at hne ⊢
  by_cases hemp : cs.isEmpty = true
  · simp only [hemp, ↓reduceIte] at hne; exact absurd rfl hne
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hne ⊢; exact upTrieScanRun_mem hne

private theorem list_find_of_mem_map_fst {α : Type} {cs : List (BitVec 64 × α)} {x : BitVec 64}
    (hmem : x ∈ cs.map Prod.fst) :
    ∃ a, cs.find? (fun p => p.1 == x) = some (x, a) ∧ (x, a) ∈ cs := by
  induction cs with
  | nil => simp at hmem
  | cons hd tl ih =>
    by_cases he : hd.1 = x
    · subst he; exact ⟨hd.2, by simp [List.find?], List.mem_cons_self⟩
    · simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with h0 | h1
      · exact absurd h0.symm he
      · obtain ⟨a, hf, hm⟩ := ih h1
        exact ⟨a, by simp [List.find?, beq_false_of_ne he, hf], List.mem_cons_of_mem hd hm⟩

@[expose] def lkUpCTrieFindSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, tr, pathBuf, idx, ()) m Q _ =>
    ∃ (uTr : UpCTrie) (pathPtrs : List (BitVec 64)) (pathNms : List LkName),
      UpCTrieAt m tr uTr ∧
      idx.toNat ≤ pathPtrs.length ∧ pathPtrs.length = pathNms.length ∧
      pathPtrs.length < 2 ^ 61 ∧
      (∀ i (hi : i < pathPtrs.length) (hiN : i < pathNms.length),
        UpCell64 m (pathBuf + BitVec.ofNat 64 (i * 8)) pathPtrs[i] ∧
        UpNameAt m pathPtrs[i] pathNms[i]) ∧
      Q (upCTrieFindPure uTr pathNms idx.toNat, ()) m

theorem lk_up_ctrie_find_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFindCh : Γ.Has "lk_up_trie_find_child" lkUpTrieFindChildSpec) :
    ∀ xs m Q X, lkUpCTrieFindSpec xs m Q X → Func.wp Γ lk_up_ctrie_find.body xs m Q X := by
  dsimp [lk_up_ctrie_find]
  rintro ⟨pool, tr0, pbuf, idx0, ⟨⟩⟩ m Q X ⟨uTr0, pPtrs, pNms, hTr0, hle0, hplen, hplt, hPath, hQ⟩
  unfold Func.wp lk_up_ctrie_find_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × UpCTrie)
      (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
      (fun s => s.2.1.toNat ≤ pPtrs.length ∧ UpCTrieAt m s.1 s.2.2 ∧
        upCTrieFindPure s.2.2 pNms s.2.1.toNat = upCTrieFindPure uTr0 pNms idx0.toNat)
      (fun _ => Eq m) emp
      (fun _L hL => hL (tr0, idx0, uTr0) m ⟨hle0, hTr0, rfl⟩ (by rw [sep_emp]))
      fun _L ⟨tr, idx, curT⟩ m1 ⟨hile, hcur, hres⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hile hcur hres ⊢
    cases curT with
    | leaf k v =>
      rw [UpCTrieAt_leaf] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, _, ⟨Fv, hcv⟩, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upCTrieFindPure] at hres
            rw [← hres] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              exact ⟨v, Fv, by simpa [bv_add_assoc_eq' tr 8#64 8#64 16#64 rfl] using hcv, hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; dsimp only [upCTrieFindPure] at hres; rw [← hres] at hQ
            sym => fsteps
    | inner k cs =>
      rw [UpCTrieAt_inner] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, arrP, _, _, ⟨Fa, hca⟩, hCh, hSubs, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upCTrieFindPure] at hres
            rw [← hres] at hQ; sym => fsteps
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hm1_lt : (idx - 1#64).toNat < pPtrs.length := by omega
            obtain ⟨⟨Fp, hcp⟩, hpn⟩ := hPath (idx - 1#64).toNat hm1_lt (by omega)
            have hm8 : (idx - 1#64) * 8#64 = BitVec.ofNat 64 ((idx - 1#64).toNat * 8) :=
              bv64_mul8_eq (idx - 1#64) (by omega)
            rw [← hm8] at hcp
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upCTrieFindPure
            dsimp only at hres
            rw [← hm1_tn,
              List.getElem?_eq_getElem (by omega : (idx - 1#64).toNat < pNms.length)] at hres
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨arrP, Fa,
                by simpa [bv_add_assoc_eq' tr 8#64 8#64 16#64 (by decide)] using hca, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hFindCh
                dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                refine ⟨upCTrieChildPairs cs, pNms[(idx - 1#64).toNat]'(by omega),
                  by simpa using hCh, hpn, ?_⟩
                let nxt := upTrieFindChildPure (upCTrieChildPairs cs) pNms[(idx - 1#64).toNat]
                by_cases hnx0 : nxt = 0#64
                · have hres0 : 0#64 = upCTrieFindPure uTr0 pNms idx0.toNat := by
                    cases hf : cs.find? (fun p => p.1 == nxt) with
                    | none => rw [hf] at hres; exact hres
                    | some pr =>
                      rw [hf] at hres; dsimp only at hres
                      rw [ite_eq_left hnx0] at hres; exact hres
                  rw [← hres0] at hQ; sym => fsteps
                · have hmem : nxt ∈ cs.map Prod.fst := by
                    have hm := upTrieFindChildPure_mem hnx0
                    rw [← upCTrieChildPairs_map_fst]; exact hm
                  obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                  rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                  sym => fsteps; tactic =>
                    exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                      ⟨by dsimp only; rw [hm1_tn]; omega, hSubs (nxt, sub) hsubMem, hres⟩
                      (by rw [sep_emp])
    | node k v cs =>
      rw [UpCTrieAt_node] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, arrP, _, _, ⟨Fv, hcv⟩, ⟨Fa, hca⟩,
        hCh, hSubs, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upCTrieFindPure] at hres
            rw [← hres] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              exact ⟨v, Fv, by simpa [bv_add_assoc_eq' tr 8#64 8#64 16#64 rfl] using hcv, hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hm1_lt : (idx - 1#64).toNat < pPtrs.length := by omega
            obtain ⟨⟨Fp, hcp⟩, hpn⟩ := hPath (idx - 1#64).toNat hm1_lt (by omega)
            have hm8 : (idx - 1#64) * 8#64 = BitVec.ofNat 64 ((idx - 1#64).toNat * 8) :=
              bv64_mul8_eq (idx - 1#64) (by omega)
            rw [← hm8] at hcp
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upCTrieFindPure
            dsimp only at hres
            rw [← hm1_tn,
              List.getElem?_eq_getElem (by omega : (idx - 1#64).toNat < pNms.length)] at hres
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨arrP, Fa,
                by simpa [bv_add_assoc_eq' tr 8#64 16#64 24#64 (by decide)] using hca, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hFindCh
                dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                refine ⟨upCTrieChildPairs cs, pNms[(idx - 1#64).toNat]'(by omega),
                  by simpa using hCh, hpn, ?_⟩
                let nxt := upTrieFindChildPure (upCTrieChildPairs cs) pNms[(idx - 1#64).toNat]
                by_cases hnx0 : nxt = 0#64
                · have hres0 : 0#64 = upCTrieFindPure uTr0 pNms idx0.toNat := by
                    cases hf : cs.find? (fun p => p.1 == nxt) with
                    | none => rw [hf] at hres; exact hres
                    | some pr =>
                      rw [hf] at hres; dsimp only at hres
                      rw [ite_eq_left hnx0] at hres; exact hres
                  rw [← hres0] at hQ; sym => fsteps
                · have hmem : nxt ∈ cs.map Prod.fst := by
                    have hm := upTrieFindChildPure_mem hnx0
                    rw [← upCTrieChildPairs_map_fst]; exact hm
                  obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                  rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                  sym => fsteps; tactic =>
                    exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                      ⟨by dsimp only; rw [hm1_tn]; omega, hSubs (nxt, sub) hsubMem, hres⟩
                      (by rw [sep_emp])

/-- Pure `ImportedTree` model (`lazy` with `cs? = none` models an unforced `LkThunk`, failing
closed without ever calling its closure!). -/
inductive UpITree where
  | mod (tr : UpCTrie)
  | merged (key : LkName) (val? : Option (BitVec 64)) (cs : List (BitVec 64 × UpITree))
  | lazy (key : LkName) (val? : Option (BitVec 64)) (cs? : Option (List (BitVec 64 × UpITree)))

@[expose] def UpITree.key : UpITree → LkName
  | .mod tr => tr.key
  | .merged k _ _ | .lazy k _ _ => k

@[expose] def upITreeChildPairs (cs : List (BitVec 64 × UpITree)) : List (BitVec 64 × LkName) :=
  cs.map (fun p => (p.1, p.2.key))

private theorem upITreeChildPairs_map_fst (cs : List (BitVec 64 × UpITree)) :
    (upITreeChildPairs cs).map Prod.fst = cs.map Prod.fst := by
  simp [upITreeChildPairs, List.map_map, Function.comp_def]

@[expose] def upITreeFindPure (t : UpITree) (path : List LkName) (idx : Nat) : BitVec 64 :=
  match t with
  | .mod tr => upCTrieFindPure tr path idx
  | .merged _ val? cs =>
    match idx with
    | 0 => val?.getD 0#64
    | k + 1 =>
      match path[k]? with
      | none => 0#64
      | some comp =>
        let nxt := upTrieFindChildPure (upITreeChildPairs cs) comp
        match cs.find? (fun p => p.1 == nxt) with
        | some (_, sub) => if nxt = 0#64 then 0#64 else upITreeFindPure sub path k
        | none => 0#64
  | .lazy _ val? cs? =>
    match idx with
    | 0 => val?.getD 0#64
    | k + 1 =>
      match cs? with
      | none => 2#64
      | some cs =>
        match path[k]? with
        | none => 0#64
        | some comp =>
          let nxt := upTrieFindChildPure (upITreeChildPairs cs) comp
          match cs.find? (fun p => p.1 == nxt) with
          | some (_, sub) => if nxt = 0#64 then 0#64 else upITreeFindPure sub path k
          | none => 0#64
termination_by idx

/-- Read-only `Option (ConstantInfo × Nat)` realization in `m`. -/
@[expose] def UpOptPairValAt (m : Mem 64) (opt : BitVec 64) : Option (BitVec 64) → Prop
  | none => opt = 0#64 ∨ isTaggedScalar opt = true
  | some v =>
    opt ≠ 0#64 ∧ isTaggedScalar opt = false ∧
    (∃ ohdr : LeanObjHdr, ohdr.tag = 1#8 ∧ UpHdrAt m opt ohdr) ∧
    ∃ pair : BitVec 64, pair ≠ 0#64 ∧ isTaggedScalar pair = false ∧
      UpCell64 m (opt + 8#64) pair ∧ UpCell64 m (pair + 8#64) v

/-- Read-only heap realization of `ImportedTree` in `m`. -/
@[expose] def UpITreeAt (m : Mem 64) (p : BitVec 64) (t : UpITree) : Prop :=
  (measure (α := UpITree) sizeOf).wf.fix (C := fun _ => BitVec 64 → Prop) (fun t ih p =>
    match t with
    | .mod tr =>
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (∃ hdr : LeanObjHdr, hdr.tag = 0#8 ∧ UpHdrAt m p hdr) ∧
      ∃ trP : BitVec 64, UpCell64 m (p + 16#64) trP ∧ UpCTrieAt m trP tr
    | .merged k val? cs =>
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt m p hdr) ∧
      ∃ (kp optP csP : BitVec 64),
        UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧
        UpCell64 m (p + 16#64) optP ∧ UpOptPairValAt m optP val? ∧
        UpCell64 m (p + 24#64) csP ∧
        UpTrieChildrenAt m true csP (upITreeChildPairs cs) ∧
        (∀ q, (hq : q ∈ cs) → ih q.2 (by
          show sizeOf q.2 < sizeOf (UpITree.merged k val? cs)
          have hm := List.sizeOf_lt_of_mem hq
          cases q
          simp only [UpITree.merged.sizeOf_spec, Prod.mk.sizeOf_spec] at *
          omega) q.1) ∧
        (cs.map Prod.fst).Nodup
    | .lazy k val? cs? =>
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (∃ hdr : LeanObjHdr, hdr.tag = 2#8 ∧ UpHdrAt m p hdr) ∧
      ∃ (kp optP thP : BitVec 64),
        UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧
        UpCell64 m (p + 16#64) optP ∧ UpOptPairValAt m optP val? ∧
        UpCell64 m (p + 24#64) thP ∧
        thP ≠ 0#64 ∧ isTaggedScalar thP = false ∧
        (∃ thdr : LeanObjHdr, thdr.tag = 251#8 ∧ UpHdrAt m thP thdr) ∧
        match cs? with
        | none => UpCell64 m (thP + 8#64) 0#64
        | some cs =>
          ∃ csP : BitVec 64, csP ≠ 0#64 ∧ UpCell64 m (thP + 8#64) csP ∧
            UpTrieChildrenAt m true csP (upITreeChildPairs cs) ∧
            (∀ q, (hq : q ∈ cs) → ih q.2 (by
              show sizeOf q.2 < sizeOf (UpITree.lazy k val? (some cs))
              have hm := List.sizeOf_lt_of_mem hq
              cases q
              simp only [UpITree.lazy.sizeOf_spec, Option.some.sizeOf_spec,
                Prod.mk.sizeOf_spec] at *
              omega) q.1) ∧
            (cs.map Prod.fst).Nodup) t p

private theorem UpITreeAt_mod (m : Mem 64) (p : BitVec 64) (tr : UpCTrie) :
    UpITreeAt m p (.mod tr) =
      (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
       (∃ hdr : LeanObjHdr, hdr.tag = 0#8 ∧ UpHdrAt m p hdr) ∧
       ∃ trP : BitVec 64, UpCell64 m (p + 16#64) trP ∧ UpCTrieAt m trP tr) := by
  unfold UpITreeAt; rw [WellFounded.fix_eq]

private theorem UpITreeAt_merged (m : Mem 64) (p : BitVec 64) (k : LkName)
    (val? : Option (BitVec 64)) (cs : List (BitVec 64 × UpITree)) :
    UpITreeAt m p (.merged k val? cs) =
      (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
       (∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt m p hdr) ∧
       ∃ (kp optP csP : BitVec 64),
         UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧
         UpCell64 m (p + 16#64) optP ∧ UpOptPairValAt m optP val? ∧
         UpCell64 m (p + 24#64) csP ∧
         UpTrieChildrenAt m true csP (upITreeChildPairs cs) ∧
         (∀ q, q ∈ cs → UpITreeAt m q.1 q.2) ∧
         (cs.map Prod.fst).Nodup) := by
  unfold UpITreeAt; rw [WellFounded.fix_eq]

private theorem UpITreeAt_lazy (m : Mem 64) (p : BitVec 64) (k : LkName)
    (val? : Option (BitVec 64)) (cs? : Option (List (BitVec 64 × UpITree))) :
    UpITreeAt m p (.lazy k val? cs?) =
      (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
       (∃ hdr : LeanObjHdr, hdr.tag = 2#8 ∧ UpHdrAt m p hdr) ∧
       ∃ (kp optP thP : BitVec 64),
         UpCell64 m (p + 8#64) kp ∧ UpNameAt m kp k ∧
         UpCell64 m (p + 16#64) optP ∧ UpOptPairValAt m optP val? ∧
         UpCell64 m (p + 24#64) thP ∧
         thP ≠ 0#64 ∧ isTaggedScalar thP = false ∧
         (∃ thdr : LeanObjHdr, thdr.tag = 251#8 ∧ UpHdrAt m thP thdr) ∧
         match cs? with
         | none => UpCell64 m (thP + 8#64) 0#64
         | some cs =>
           ∃ csP : BitVec 64, csP ≠ 0#64 ∧ UpCell64 m (thP + 8#64) csP ∧
             UpTrieChildrenAt m true csP (upITreeChildPairs cs) ∧
             (∀ q, q ∈ cs → UpITreeAt m q.1 q.2) ∧
             (cs.map Prod.fst).Nodup) := by
  unfold UpITreeAt; rw [WellFounded.fix_eq]; cases cs? <;> rfl

@[expose] def lkUpITreeFindSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, tree, pathBuf, idx, ()) m Q _ =>
    ∃ (uT : UpITree) (pathPtrs : List (BitVec 64)) (pathNms : List LkName),
      UpITreeAt m tree uT ∧
      idx.toNat ≤ pathPtrs.length ∧ pathPtrs.length = pathNms.length ∧
      pathPtrs.length < 2 ^ 61 ∧
      (∀ i (hi : i < pathPtrs.length) (hiN : i < pathNms.length),
        UpCell64 m (pathBuf + BitVec.ofNat 64 (i * 8)) pathPtrs[i] ∧
        UpNameAt m pathPtrs[i] pathNms[i]) ∧
      Q (upITreeFindPure uT pathNms idx.toNat, ()) m

theorem lk_up_itree_find_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFindCh : Γ.Has "lk_up_trie_find_child" lkUpTrieFindChildSpec)
    (hCTrie : Γ.Has "lk_up_ctrie_find" lkUpCTrieFindSpec) :
    ∀ xs m Q X, lkUpITreeFindSpec xs m Q X → Func.wp Γ lk_up_itree_find.body xs m Q X := by
  dsimp [lk_up_itree_find]
  rintro ⟨pool, t0, pbuf, idx0, ⟨⟩⟩ m Q X ⟨uT0, pPtrs, pNms, hT0, hle0, hplen, hplt, hPath, hQ⟩
  unfold Func.wp lk_up_itree_find_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × UpITree)
      (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
      (fun s => s.2.1.toNat ≤ pPtrs.length ∧ UpITreeAt m s.1 s.2.2 ∧
        upITreeFindPure s.2.2 pNms s.2.1.toNat = upITreeFindPure uT0 pNms idx0.toNat)
      (fun _ => Eq m) emp
      (fun _L hL => hL (t0, idx0, uT0) m ⟨hle0, hT0, rfl⟩ (by rw [sep_emp]))
      fun _L ⟨tree, idx, curT⟩ m1 ⟨hile, hcur, hres⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hile hcur hres ⊢
    cases curT with
    | mod tr =>
      rw [UpITreeAt_mod] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, trP, ⟨Ftr, hctr⟩, htr⟩
      conv at hres => lhs; unfold upITreeFindPure
      rw [← hres] at hQ
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨trP, Ftr,
              by simpa [bv_add_assoc_eq' tree 8#64 8#64 16#64 (by decide)] using hctr, ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hCTrie; dsimp only [vals, Arg.val, lkUpCTrieFindSpec]
              exact ⟨tr, pPtrs, pNms, htr, hile, hplen, hplt, hPath, hQ⟩
    | merged k val? cs =>
      rw [UpITreeAt_merged] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, optP, csP, _, _,
        ⟨Fopt, hcopt⟩, hOpt, ⟨Fcs, hccs⟩, hCh, hSubs, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upITreeFindPure] at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨optP, Fopt,
                by simpa [bv_add_assoc_eq' tree 8#64 8#64 16#64 (by decide)] using hcopt, ?_⟩
              cases val? with
              | none =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  have hnp : ¬ (optP ≠ 0#64 ∧ isTaggedScalar optP = false) := by
                    rintro ⟨h0, hns⟩; rcases hOpt with rfl | hst
                    · exact h0 rfl
                    · rw [hst] at hns; exact absurd hns (by decide)
                  rw [ite_eq_right hnp]; sym => fsteps
              | some v =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                rcases hOpt with ⟨ho0, hons, ⟨ohdr, oht, ⟨Foh, hmoh⟩⟩,
                  pair, hp0, hpns, ⟨Fpr, hcpr⟩, ⟨Fv, hcv⟩⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  rw [ite_eq_left ⟨ho0, hons⟩]
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                    rw [ite_eq_right (by rw [hons]; decide)]; refine ⟨ohdr, Foh, hmoh, ?_⟩; rw [oht]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨pair, Fpr,
                        by simpa [bv_add_assoc_eq' optP 8#64 0#64 8#64 (by decide)] using hcpr, ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                        rw [ite_eq_left ⟨hp0, hpns⟩]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGet
                          dsimp only [vals, Arg.val, lkCtorGetSpec]
                          exact ⟨v, Fv,
                            by simpa [bv_add_assoc_eq' pair 8#64 0#64 8#64 (by decide)] using hcv,
                            hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hm1_lt : (idx - 1#64).toNat < pPtrs.length := by omega
            obtain ⟨⟨Fp, hcp⟩, hpn⟩ := hPath (idx - 1#64).toNat hm1_lt (by omega)
            have hm8 : (idx - 1#64) * 8#64 = BitVec.ofNat 64 ((idx - 1#64).toNat * 8) :=
              bv64_mul8_eq (idx - 1#64) (by omega)
            rw [← hm8] at hcp
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upITreeFindPure
            dsimp only at hres
            rw [← hm1_tn,
              List.getElem?_eq_getElem (by omega : (idx - 1#64).toNat < pNms.length)] at hres
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨csP, Fcs,
                by simpa [bv_add_assoc_eq' tree 8#64 16#64 24#64 (by decide)] using hccs, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hFindCh
                dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                refine ⟨upITreeChildPairs cs, pNms[(idx - 1#64).toNat]'(by omega),
                  by simpa using hCh, hpn, ?_⟩
                let nxt := upTrieFindChildPure (upITreeChildPairs cs) pNms[(idx - 1#64).toNat]
                by_cases hnx0 : nxt = 0#64
                · have hres0 : 0#64 = upITreeFindPure uT0 pNms idx0.toNat := by
                    cases hf : cs.find? (fun p => p.1 == nxt) with
                    | none => rw [hf] at hres; exact hres
                    | some pr =>
                      rw [hf] at hres; dsimp only at hres
                      rw [ite_eq_left hnx0] at hres; exact hres
                  rw [← hres0] at hQ; sym => fsteps
                · have hmem : nxt ∈ cs.map Prod.fst := by
                    have hm := upTrieFindChildPure_mem hnx0
                    rw [← upITreeChildPairs_map_fst]; exact hm
                  obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                  rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                  sym => fsteps; tactic =>
                    exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                      ⟨by dsimp only; rw [hm1_tn]; omega, hSubs (nxt, sub) hsubMem, hres⟩
                      (by rw [sep_emp])
    | lazy k val? cs? =>
      rw [UpITreeAt_lazy] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, optP, thP, _, _,
        ⟨Fopt, hcopt⟩, hOpt, ⟨Fth, hcth⟩, hth0, hthns, ⟨thdr, thtg, ⟨Fthh, hmth⟩⟩, hThVal⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upITreeFindPure] at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨optP, Fopt,
                by simpa [bv_add_assoc_eq' tree 8#64 8#64 16#64 (by decide)] using hcopt, ?_⟩
              cases val? with
              | none =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  have hnp : ¬ (optP ≠ 0#64 ∧ isTaggedScalar optP = false) := by
                    rintro ⟨h0, hns⟩; rcases hOpt with rfl | hst
                    · exact h0 rfl
                    · rw [hst] at hns; exact absurd hns (by decide)
                  rw [ite_eq_right hnp]; sym => fsteps
              | some v =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                rcases hOpt with ⟨ho0, hons, ⟨ohdr, oht, ⟨Foh, hmoh⟩⟩,
                  pair, hp0, hpns, ⟨Fpr, hcpr⟩, ⟨Fv, hcv⟩⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  rw [ite_eq_left ⟨ho0, hons⟩]
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                    rw [ite_eq_right (by rw [hons]; decide)]; refine ⟨ohdr, Foh, hmoh, ?_⟩; rw [oht]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨pair, Fpr,
                        by simpa [bv_add_assoc_eq' optP 8#64 0#64 8#64 (by decide)] using hcpr, ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                        rw [ite_eq_left ⟨hp0, hpns⟩]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGet
                          dsimp only [vals, Arg.val, lkCtorGetSpec]
                          exact ⟨v, Fv,
                            by simpa [bv_add_assoc_eq' pair 8#64 0#64 8#64 (by decide)] using hcv,
                            hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hm1_lt : (idx - 1#64).toNat < pPtrs.length := by omega
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upITreeFindPure
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨thP, Fth,
                by simpa [bv_add_assoc_eq' tree 8#64 16#64 24#64 (by decide)] using hcth, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                rw [ite_eq_left ⟨hth0, hthns⟩]
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                  rw [ite_eq_right (by rw [hthns]; decide)]
                  refine ⟨thdr, Fthh, hmth, ?_⟩; rw [thtg]
                  cases cs? with
                  | none =>
                    dsimp only at hres; rw [← hres] at hQ
                    rcases hThVal with ⟨Ftv, hctv⟩
                    sym => fsteps
                  | some cs =>
                    rcases hThVal with ⟨csP, hcs0, ⟨Ftv, hctv⟩, hCh, hSubs, _⟩
                    obtain ⟨⟨Fp, hcp⟩, hpn⟩ := hPath (idx - 1#64).toNat hm1_lt (by omega)
                    have hm8 : (idx - 1#64) * 8#64 = BitVec.ofNat 64 ((idx - 1#64).toNat * 8) :=
                      bv64_mul8_eq (idx - 1#64) (by omega)
                    rw [← hm8] at hcp
                    rw [← hm1_tn,
                      List.getElem?_eq_getElem
                        (by omega : (idx - 1#64).toNat < pNms.length)] at hres
                    dsimp only at hres
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hFindCh
                      dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                      refine ⟨upITreeChildPairs cs, pNms[(idx - 1#64).toNat]'(by omega),
                        by simpa using hCh, hpn, ?_⟩
                      let nxt := upTrieFindChildPure (upITreeChildPairs cs) pNms[(idx - 1#64).toNat]
                      by_cases hnx0 : nxt = 0#64
                      · have hres0 : 0#64 = upITreeFindPure uT0 pNms idx0.toNat := by
                          cases hf : cs.find? (fun p => p.1 == nxt) with
                          | none => rw [hf] at hres; exact hres
                          | some pr =>
                            rw [hf] at hres; dsimp only at hres
                            rw [ite_eq_left hnx0] at hres; exact hres
                        rw [← hres0] at hQ; sym => fsteps
                      · have hmem : nxt ∈ cs.map Prod.fst := by
                          have hm := upTrieFindChildPure_mem hnx0
                          rw [← upITreeChildPairs_map_fst]; exact hm
                        obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                        rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                        sym => fsteps; tactic =>
                          exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                            ⟨by dsimp only at hile ⊢; rw [hm1_tn]; omega,
                             hSubs (nxt, sub) hsubMem, hres⟩ (by rw [sep_emp])

@[expose] def lkUpCTrieFindNoallocSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, tr, name, idx, ()) m Q _ =>
    ∃ (uTr : UpCTrie) (nm : LkName),
      UpCTrieAt m tr uTr ∧ UpNameAt m name nm ∧ idx.toNat ≤ lkNameDepth nm ∧
      Q (upCTrieFindPure uTr (lkNameSuffixes nm) idx.toNat, ()) m

theorem lk_up_ctrie_find_noalloc_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAnc : Γ.Has "lk_up_name_ancestor" lkUpNameAncestorSpec)
    (hFindCh : Γ.Has "lk_up_trie_find_child" lkUpTrieFindChildSpec) :
    ∀ xs m Q X, lkUpCTrieFindNoallocSpec xs m Q X →
      Func.wp Γ lk_up_ctrie_find_noalloc.body xs m Q X := by
  dsimp [lk_up_ctrie_find_noalloc]
  rintro ⟨pool, tr0, name, idx0, ⟨⟩⟩ m Q X ⟨uTr0, nm, hTr0, hNm, hle0, hQ⟩
  unfold Func.wp lk_up_ctrie_find_noalloc_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × UpCTrie)
      (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
      (fun s => s.2.1.toNat ≤ lkNameDepth nm ∧ UpCTrieAt m s.1 s.2.2 ∧
        upCTrieFindPure s.2.2 (lkNameSuffixes nm) s.2.1.toNat =
          upCTrieFindPure uTr0 (lkNameSuffixes nm) idx0.toNat)
      (fun _ => Eq m) emp
      (fun _L hL => hL (tr0, idx0, uTr0) m ⟨hle0, hTr0, rfl⟩ (by rw [sep_emp]))
      fun _L ⟨tr, idx, curT⟩ m1 ⟨hile, hcur, hres⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hile hcur hres ⊢
    cases curT with
    | leaf k v =>
      rw [UpCTrieAt_leaf] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, _, ⟨Fv, hcv⟩, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upCTrieFindPure] at hres
            rw [← hres] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              exact ⟨v, Fv, by simpa [bv_add_assoc_eq' tr 8#64 8#64 16#64 rfl] using hcv, hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; dsimp only [upCTrieFindPure] at hres; rw [← hres] at hQ
            sym => fsteps
    | inner k cs =>
      rw [UpCTrieAt_inner] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, arrP, _, _, ⟨Fa, hca⟩, hCh, hSubs, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upCTrieFindPure] at hres
            rw [← hres] at hQ; sym => fsteps
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hltS : (idx - 1#64).toNat < (lkNameSuffixes nm).length := by
              rw [lkNameSuffixes_length]; omega
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upCTrieFindPure
            dsimp only at hres
            rw [← hm1_tn, List.getElem?_eq_getElem hltS, lkNameSuffixes_getElem nm _ hltS] at hres
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hAnc; dsimp only [vals, Arg.val, lkUpNameAncestorSpec]
              refine ⟨nm, hNm, by change (idx - 1#64).toNat ≤ _; rw [hm1_tn]; omega,
                fun compP hcomp => ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨arrP, Fa,
                  by simpa [bv_add_assoc_eq' tr 8#64 8#64 16#64 (by decide)] using hca, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFindCh
                  dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                  refine ⟨upCTrieChildPairs cs, lkNameAncestor nm (idx - 1#64).toNat,
                    by simpa using hCh, hcomp, ?_⟩
                  let nxt := upTrieFindChildPure (upCTrieChildPairs cs)
                    (lkNameAncestor nm (idx - 1#64).toNat)
                  by_cases hnx0 : nxt = 0#64
                  · have hres0 : 0#64 = upCTrieFindPure uTr0 (lkNameSuffixes nm) idx0.toNat := by
                      cases hf : cs.find? (fun p => p.1 == nxt) with
                      | none => rw [hf] at hres; exact hres
                      | some pr =>
                        rw [hf] at hres; dsimp only at hres
                        rw [ite_eq_left hnx0] at hres; exact hres
                    rw [← hres0] at hQ; sym => fsteps
                  · have hmem : nxt ∈ cs.map Prod.fst := by
                      have hm := upTrieFindChildPure_mem hnx0
                      rw [← upCTrieChildPairs_map_fst]; exact hm
                    obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                    rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                    sym => fsteps; tactic =>
                      exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                        ⟨by dsimp only; rw [hm1_tn]; omega, hSubs (nxt, sub) hsubMem, hres⟩
                        (by rw [sep_emp])
    | node k v cs =>
      rw [UpCTrieAt_node] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, arrP, _, _, ⟨Fv, hcv⟩, ⟨Fa, hca⟩,
        hCh, hSubs, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upCTrieFindPure] at hres
            rw [← hres] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              exact ⟨v, Fv, by simpa [bv_add_assoc_eq' tr 8#64 8#64 16#64 rfl] using hcv, hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hltS : (idx - 1#64).toNat < (lkNameSuffixes nm).length := by
              rw [lkNameSuffixes_length]; omega
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upCTrieFindPure
            dsimp only at hres
            rw [← hm1_tn, List.getElem?_eq_getElem hltS, lkNameSuffixes_getElem nm _ hltS] at hres
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hAnc; dsimp only [vals, Arg.val, lkUpNameAncestorSpec]
              refine ⟨nm, hNm, by change (idx - 1#64).toNat ≤ _; rw [hm1_tn]; omega,
                fun compP hcomp => ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨arrP, Fa,
                  by simpa [bv_add_assoc_eq' tr 8#64 16#64 24#64 (by decide)] using hca, ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFindCh
                  dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                  refine ⟨upCTrieChildPairs cs, lkNameAncestor nm (idx - 1#64).toNat,
                    by simpa using hCh, hcomp, ?_⟩
                  let nxt := upTrieFindChildPure (upCTrieChildPairs cs)
                    (lkNameAncestor nm (idx - 1#64).toNat)
                  by_cases hnx0 : nxt = 0#64
                  · have hres0 : 0#64 = upCTrieFindPure uTr0 (lkNameSuffixes nm) idx0.toNat := by
                      cases hf : cs.find? (fun p => p.1 == nxt) with
                      | none => rw [hf] at hres; exact hres
                      | some pr =>
                        rw [hf] at hres; dsimp only at hres
                        rw [ite_eq_left hnx0] at hres; exact hres
                    rw [← hres0] at hQ; sym => fsteps
                  · have hmem : nxt ∈ cs.map Prod.fst := by
                      have hm := upTrieFindChildPure_mem hnx0
                      rw [← upCTrieChildPairs_map_fst]; exact hm
                    obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                    rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                    sym => fsteps; tactic =>
                      exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                        ⟨by dsimp only; rw [hm1_tn]; omega, hSubs (nxt, sub) hsubMem, hres⟩
                        (by rw [sep_emp])

@[expose] def lkUpITreeFindNoallocSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, tree, name, idx, ()) m Q _ =>
    ∃ (uT : UpITree) (nm : LkName),
      UpITreeAt m tree uT ∧ UpNameAt m name nm ∧ idx.toNat ≤ lkNameDepth nm ∧
      Q (upITreeFindPure uT (lkNameSuffixes nm) idx.toNat, ()) m

theorem lk_up_itree_find_noalloc_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAnc : Γ.Has "lk_up_name_ancestor" lkUpNameAncestorSpec)
    (hFindCh : Γ.Has "lk_up_trie_find_child" lkUpTrieFindChildSpec)
    (hCTrie : Γ.Has "lk_up_ctrie_find_noalloc" lkUpCTrieFindNoallocSpec) :
    ∀ xs m Q X, lkUpITreeFindNoallocSpec xs m Q X →
      Func.wp Γ lk_up_itree_find_noalloc.body xs m Q X := by
  dsimp [lk_up_itree_find_noalloc]
  rintro ⟨pool, t0, name, idx0, ⟨⟩⟩ m Q X ⟨uT0, nm, hT0, hNm, hle0, hQ⟩
  unfold Func.wp lk_up_itree_find_noalloc_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × UpITree)
      (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
      (fun s => s.2.1.toNat ≤ lkNameDepth nm ∧ UpITreeAt m s.1 s.2.2 ∧
        upITreeFindPure s.2.2 (lkNameSuffixes nm) s.2.1.toNat =
          upITreeFindPure uT0 (lkNameSuffixes nm) idx0.toNat)
      (fun _ => Eq m) emp
      (fun _L hL => hL (t0, idx0, uT0) m ⟨hle0, hT0, rfl⟩ (by rw [sep_emp]))
      fun _L ⟨tree, idx, curT⟩ m1 ⟨hile, hcur, hres⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hile hcur hres ⊢
    cases curT with
    | mod tr =>
      rw [UpITreeAt_mod] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, trP, ⟨Ftr, hctr⟩, htr⟩
      conv at hres => lhs; unfold upITreeFindPure
      rw [← hres] at hQ
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨trP, Ftr,
              by simpa [bv_add_assoc_eq' tree 8#64 8#64 16#64 (by decide)] using hctr, ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hCTrie
              dsimp only [vals, Arg.val, lkUpCTrieFindNoallocSpec]
              exact ⟨tr, nm, htr, hNm, hile, hQ⟩
    | merged k val? cs =>
      rw [UpITreeAt_merged] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, optP, csP, _, _,
        ⟨Fopt, hcopt⟩, hOpt, ⟨Fcs, hccs⟩, hCh, hSubs, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upITreeFindPure] at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨optP, Fopt,
                by simpa [bv_add_assoc_eq' tree 8#64 8#64 16#64 (by decide)] using hcopt, ?_⟩
              cases val? with
              | none =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  have hnp : ¬ (optP ≠ 0#64 ∧ isTaggedScalar optP = false) := by
                    rintro ⟨h0, hns⟩; rcases hOpt with rfl | hst
                    · exact h0 rfl
                    · rw [hst] at hns; exact absurd hns (by decide)
                  rw [ite_eq_right hnp]; sym => fsteps
              | some v =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                rcases hOpt with ⟨ho0, hons, ⟨ohdr, oht, ⟨Foh, hmoh⟩⟩,
                  pair, hp0, hpns, ⟨Fpr, hcpr⟩, ⟨Fv, hcv⟩⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  rw [ite_eq_left ⟨ho0, hons⟩]
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                    rw [ite_eq_right (by rw [hons]; decide)]; refine ⟨ohdr, Foh, hmoh, ?_⟩; rw [oht]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨pair, Fpr,
                        by simpa [bv_add_assoc_eq' optP 8#64 0#64 8#64 (by decide)] using hcpr, ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                        rw [ite_eq_left ⟨hp0, hpns⟩]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGet
                          dsimp only [vals, Arg.val, lkCtorGetSpec]
                          exact ⟨v, Fv,
                            by simpa [bv_add_assoc_eq' pair 8#64 0#64 8#64 (by decide)] using hcv,
                            hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hltS : (idx - 1#64).toNat < (lkNameSuffixes nm).length := by
              rw [lkNameSuffixes_length]; omega
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upITreeFindPure
            dsimp only at hres
            rw [← hm1_tn, List.getElem?_eq_getElem hltS, lkNameSuffixes_getElem nm _ hltS] at hres
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨csP, Fcs,
                by simpa [bv_add_assoc_eq' tree 8#64 16#64 24#64 (by decide)] using hccs, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hAnc; dsimp only [vals, Arg.val, lkUpNameAncestorSpec]
                refine ⟨nm, hNm, by change (idx - 1#64).toNat ≤ _; rw [hm1_tn]; omega,
                  fun compP hcomp => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hFindCh
                  dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                  refine ⟨upITreeChildPairs cs, lkNameAncestor nm (idx - 1#64).toNat,
                    by simpa using hCh, hcomp, ?_⟩
                  let nxt := upTrieFindChildPure (upITreeChildPairs cs)
                    (lkNameAncestor nm (idx - 1#64).toNat)
                  by_cases hnx0 : nxt = 0#64
                  · have hres0 : 0#64 = upITreeFindPure uT0 (lkNameSuffixes nm) idx0.toNat := by
                      cases hf : cs.find? (fun p => p.1 == nxt) with
                      | none => rw [hf] at hres; exact hres
                      | some pr =>
                        rw [hf] at hres; dsimp only at hres
                        rw [ite_eq_left hnx0] at hres; exact hres
                    rw [← hres0] at hQ; sym => fsteps
                  · have hmem : nxt ∈ cs.map Prod.fst := by
                      have hm := upTrieFindChildPure_mem hnx0
                      rw [← upITreeChildPairs_map_fst]; exact hm
                    obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                    rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                    sym => fsteps; tactic =>
                      exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                        ⟨by dsimp only; rw [hm1_tn]; omega, hSubs (nxt, sub) hsubMem, hres⟩
                        (by rw [sep_emp])
    | lazy k val? cs? =>
      rw [UpITreeAt_lazy] at hcur
      rcases hcur with ⟨ht0, htns, ⟨hdr, htg, ⟨Fh, hmh⟩⟩, _, optP, thP, _, _,
        ⟨Fopt, hcopt⟩, hOpt, ⟨Fth, hcth⟩, hth0, hthns, ⟨thdr, thtg, ⟨Fthh, hmth⟩⟩, hThVal⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
        rw [ite_eq_left ⟨ht0, htns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right (by rw [htns]; decide)]; refine ⟨hdr, Fh, hmh, ?_⟩; rw [htg]
          by_cases hiz : idx = 0#64
          · subst hiz
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, upITreeFindPure] at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨optP, Fopt,
                by simpa [bv_add_assoc_eq' tree 8#64 8#64 16#64 (by decide)] using hcopt, ?_⟩
              cases val? with
              | none =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  have hnp : ¬ (optP ≠ 0#64 ∧ isTaggedScalar optP = false) := by
                    rintro ⟨h0, hns⟩; rcases hOpt with rfl | hst
                    · exact h0 rfl
                    · rw [hst] at hns; exact absurd hns (by decide)
                  rw [ite_eq_right hnp]; sym => fsteps
              | some v =>
                dsimp only [Option.getD] at hres; rw [← hres] at hQ
                rcases hOpt with ⟨ho0, hons, ⟨ohdr, oht, ⟨Foh, hmoh⟩⟩,
                  pair, hp0, hpns, ⟨Fpr, hcpr⟩, ⟨Fv, hcv⟩⟩
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  rw [ite_eq_left ⟨ho0, hons⟩]
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                    rw [ite_eq_right (by rw [hons]; decide)]; refine ⟨ohdr, Foh, hmoh, ?_⟩; rw [oht]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨pair, Fpr,
                        by simpa [bv_add_assoc_eq' optP 8#64 0#64 8#64 (by decide)] using hcpr, ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                        rw [ite_eq_left ⟨hp0, hpns⟩]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGet
                          dsimp only [vals, Arg.val, lkCtorGetSpec]
                          exact ⟨v, Fv,
                            by simpa [bv_add_assoc_eq' pair 8#64 0#64 8#64 (by decide)] using hcv,
                            hQ⟩
          · have hpos : 0 < idx.toNat := by
              cases h : idx.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hiz
              | succ _ => exact Nat.succ_pos _
            have hm1_tn : (idx - 1#64).toNat = idx.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hltS : (idx - 1#64).toNat < (lkNameSuffixes nm).length := by
              rw [lkNameSuffixes_length]; omega
            have hpred : idx.toNat = (idx.toNat - 1) + 1 := by omega
            rw [hpred] at hres; conv at hres => lhs; unfold upITreeFindPure
            dsimp only at hres
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨thP, Fth,
                by simpa [bv_add_assoc_eq' tree 8#64 16#64 24#64 (by decide)] using hcth, ?_⟩
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                rw [ite_eq_left ⟨hth0, hthns⟩]
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                  rw [ite_eq_right (by rw [hthns]; decide)]
                  refine ⟨thdr, Fthh, hmth, ?_⟩; rw [thtg]
                  cases cs? with
                  | none =>
                    dsimp only at hres; rw [← hres] at hQ
                    rcases hThVal with ⟨Ftv, hctv⟩
                    sym => fsteps
                  | some cs =>
                    rcases hThVal with ⟨csP, hcs0, ⟨Ftv, hctv⟩, hCh, hSubs, _⟩
                    rw [← hm1_tn, List.getElem?_eq_getElem hltS,
                      lkNameSuffixes_getElem nm _ hltS] at hres
                    dsimp only at hres
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hAnc
                      dsimp only [vals, Arg.val, lkUpNameAncestorSpec]
                      refine ⟨nm, hNm, by change (idx - 1#64).toNat ≤ _; rw [hm1_tn]; omega,
                        fun compP hcomp => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hFindCh
                        dsimp only [vals, Arg.val, lkUpTrieFindChildSpec]
                        refine ⟨upITreeChildPairs cs, lkNameAncestor nm (idx - 1#64).toNat,
                          by simpa using hCh, hcomp, ?_⟩
                        let nxt := upTrieFindChildPure (upITreeChildPairs cs)
                          (lkNameAncestor nm (idx - 1#64).toNat)
                        by_cases hnx0 : nxt = 0#64
                        · have hres0 :
                              0#64 = upITreeFindPure uT0 (lkNameSuffixes nm) idx0.toNat := by
                            cases hf : cs.find? (fun p => p.1 == nxt) with
                            | none => rw [hf] at hres; exact hres
                            | some pr =>
                              rw [hf] at hres; dsimp only at hres
                              rw [ite_eq_left hnx0] at hres; exact hres
                          rw [← hres0] at hQ; sym => fsteps
                        · have hmem : nxt ∈ cs.map Prod.fst := by
                            have hm := upTrieFindChildPure_mem hnx0
                            rw [← upITreeChildPairs_map_fst]; exact hm
                          obtain ⟨sub, hfind, hsubMem⟩ := list_find_of_mem_map_fst hmem
                          rw [hfind] at hres; dsimp only at hres; rw [ite_eq_right hnx0] at hres
                          sym => fsteps; tactic =>
                            exact ih (nxt, idx - 1#64, sub) m (by dsimp only; rw [hm1_tn]; omega)
                              ⟨by dsimp only; rw [hm1_tn]; omega, hSubs (nxt, sub) hsubMem, hres⟩
                              (by rw [sep_emp])

/-- Pure upstream `Kernel.Environment` lookup model (`localRoot` overrides `importedTree`). -/
structure UpEnvModel where
  localRoot : UpPHMNode
  importedTree : UpITree
  localPersist : BitVec 64 → Bool

@[expose] def upEnvFindPure (uenv : UpEnvModel) (nm : LkName) : BitVec 64 :=
  let loc := upPhmFindPure uenv.localRoot nm nm.hash 14
  if loc ≠ 0#64 then
    if uenv.localPersist loc then loc else 2#64
  else
    upITreeFindPure uenv.importedTree (lkNameSuffixes nm) (lkNameDepth nm)

@[expose] def UpEnvAt (m : Mem 64) (kenv : BitVec 64) (uenv : UpEnvModel) : Prop :=
  kenv ≠ 0#64 ∧ isTaggedScalar kenv = false ∧
  ∃ (cmap locRoot iconsts treeP : BitVec 64),
    cmap ≠ 0#64 ∧ isTaggedScalar cmap = false ∧
    iconsts ≠ 0#64 ∧ isTaggedScalar iconsts = false ∧
    treeP ≠ 0#64 ∧ isTaggedScalar treeP = false ∧
    UpCell64 m (kenv + 8#64) cmap ∧
    UpCell64 m (cmap + 16#64) locRoot ∧
    UpPHMNodeAt m locRoot uenv.localRoot ∧
    UpCell64 m (cmap + 8#64) iconsts ∧
    UpCell64 m (iconsts + 16#64) treeP ∧
    UpITreeAt m treeP uenv.importedTree ∧
    (∀ nm : LkName,
      let v := upPhmFindPure uenv.localRoot nm nm.hash 14
      v ≠ 0#64 →
        (isTaggedScalar v = true ∧ uenv.localPersist v = false) ∨
        (isTaggedScalar v = false ∧
          ∃ w : BitVec 64, UpCell64 m v w ∧
            ((w &&& 0xFFFFFFFF#64) == 0#64) = uenv.localPersist v))

/-- Read-only specification for `lk_up_env_find(rt, kenv, name)` (zero-alloc path `rt = 0`,
plus zero-alloc fast paths for `name = anonymous` or local `map₂` hit). -/
@[expose] def lkUpEnvFindSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, kenv, name, ()) m Q _ =>
    if kenv = 0#64 ∨ isTaggedScalar kenv = true ∨ name = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (uenv : UpEnvModel) (nm : LkName),
        UpEnvAt m kenv uenv ∧ UpNameAt m name nm ∧ lkNameDepth nm < 2 ^ 64 ∧
        (rt = 0#64 ∨ nm = .anonymous ∨ upPhmFindPure uenv.localRoot nm nm.hash 14 ≠ 0#64) ∧
        Q (upEnvFindPure uenv nm, ()) m

theorem lk_up_env_find_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPhm : Γ.Has "lk_up_phashmap_find" lkUpPHashMapFindSpec)
    (hITree : Γ.Has "lk_up_itree_find" lkUpITreeFindSpec)
    (hITreeNo : Γ.Has "lk_up_itree_find_noalloc" lkUpITreeFindNoallocSpec) :
    ∀ xs m Q X, lkUpEnvFindSpec xs m Q X → Func.wp Γ lk_up_env_find.body xs m Q X := by
  dsimp [lk_up_env_find]; rintro ⟨rt, kenv, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_up_env_find_body; dsimp only [lkUpEnvFindSpec] at hspec
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
    by_cases hbad : kenv = 0#64 ∨ isTaggedScalar kenv = true ∨ name = 0#64
    · rw [ite_eq_left hbad] at hspec
      by_cases hkp : kenv ≠ 0#64 ∧ isTaggedScalar kenv = false
      · rw [ite_eq_left hkp]
        have hn0 : name = 0#64 := by
          rcases hbad with rfl | hst | rfl
          · exact absurd rfl hkp.1
          · rw [hst] at hkp; exact absurd hkp.2 (by decide)
          · rfl
        subst hn0; sym => fsteps
      · rw [ite_eq_right hkp]; sym => fsteps
    · rw [ite_eq_right hbad] at hspec
      have ⟨hk0, hrest⟩ := not_or.mp hbad
      have ⟨hksc, hn0⟩ := not_or.mp hrest
      have hkns : isTaggedScalar kenv = false := Bool.eq_false_iff.mpr hksc
      rw [ite_eq_left ⟨hk0, hkns⟩]
      rcases hspec with ⟨uenv, nm,
        ⟨_, _, cmap, locRoot, iconsts, treeP, hcm0, hcmns, hic0, hicns, htr0, htrns,
         ⟨Fcm, hccm⟩, ⟨Flr, hclr⟩, hLoc, ⟨Fic, hcic⟩, ⟨Ftr, hctr⟩, hTree, hMap2P⟩,
        hNm, hdl, hMode, hQ⟩
      unfold upEnvFindPure at hQ
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨cmap, Fcm,
          by simpa [bv_add_assoc_eq' kenv 8#64 0#64 8#64 (by decide)] using hccm, ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
          rw [ite_eq_left ⟨hcm0, hcmns⟩]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨locRoot, Flr,
              by simpa [bv_add_assoc_eq' cmap 8#64 8#64 16#64 (by decide)] using hclr, ?_⟩
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hPhm; dsimp only [vals, Arg.val, lkUpPHashMapFindSpec]
              refine ⟨uenv.localRoot, nm, hLoc, hNm, ?_⟩
              by_cases hloc : upPhmFindPure uenv.localRoot nm nm.hash 14 = 0#64
              · simp only [hloc, not_true_eq_false, ↓reduceIte] at hQ
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨iconsts, Fic,
                    by simpa [bv_add_assoc_eq' cmap 8#64 0#64 8#64 (by decide)] using hcic, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                    rw [ite_eq_left ⟨hic0, hicns⟩]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨treeP, Ftr,
                        by simpa [bv_add_assoc_eq' iconsts 8#64 8#64 16#64 rfl] using hctr, ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                        rw [ite_eq_left ⟨htr0, htrns⟩]
                        by_cases han : name = 1#64
                        · subst han
                          have hnmA : nm = .anonymous := upNameAt_det hNm rfl
                          subst hnmA
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hITree
                            dsimp only [vals, Arg.val, lkUpITreeFindSpec]
                            exact ⟨uenv.importedTree, [], [], hTree, Nat.zero_le _, rfl, by decide,
                              fun _ hi _ => absurd hi (Nat.not_lt_zero _),
                              by simpa [lkNameDepth, lkNameSuffixes, vals, Arg.val] using hQ⟩
                        · have hrt0 : rt = 0#64 := by
                            rcases hMode with rfl | rfl | hne
                            · rfl
                            · exact absurd hNm han
                            · exact absurd hloc hne
                          subst hrt0
                          sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_while_record (ts := [i64, i64])
                                (α := BitVec 64 × BitVec 64 × LkName)
                                (fun s => (s.1, s.2.1, ())) (fun s => lkNameDepth s.2.2)
                                (fun s => UpNameAt m s.2.1 s.2.2 ∧
                                  s.1.toNat + lkNameDepth s.2.2 = lkNameDepth nm)
                                (fun _ => Eq m) emp
                                (fun _L hL =>
                                  hL (0#64, name, nm) m ⟨hNm, by simp⟩ (by rw [sep_emp]))
                                fun _L ⟨d, cur, cnm⟩ m2 ⟨hcur, hsum⟩ hm2 ih2 => ?_
                              rw [sep_emp] at hm2; subst hm2
                              dsimp only [Blocks.get] at hcur hsum ⊢
                              cases cnm with
                              | anonymous =>
                                rw [hcur]
                                have hd_eq : d.toNat = lkNameDepth nm := by
                                  simpa [lkNameDepth] using hsum
                                sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; apply hITreeNo
                                  dsimp only [vals, Arg.val, lkUpITreeFindNoallocSpec]
                                  exact ⟨uenv.importedTree, nm, hTree, hNm, by omega,
                                    by rw [hd_eq]; exact hQ⟩
                              | str pre bs =>
                                rcases hcur with ⟨hc0, hcns, _, pp, _, ⟨Fp, hcp⟩, _, _, hpp, _⟩
                                have hne1 : cur ≠ 1#64 := fun h => by
                                  subst h; exact absurd hcns (by decide)
                                have hd1 : (d + 1#64).toNat = d.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by simp [lkNameDepth] at hsum; omega)]
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hPtr
                                  dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                                  rw [ite_eq_left ⟨hc0, hcns⟩]
                                  sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨pp, Fp,
                                      by simpa [bv_add_assoc_eq' cur 8#64 0#64 8#64 rfl] using hcp,
                                      ?_⟩
                                    sym => fsteps; tactic =>
                                      exact ih2 (d + 1#64, pp, pre) m
                                        (by dsimp only [lkNameDepth]; omega)
                                        ⟨hpp, by
                                          dsimp only at hsum ⊢; rw [hd1]
                                          simp [lkNameDepth] at hsum; omega⟩
                                        (by rw [sep_emp])
                              | num pre v =>
                                rcases hcur with ⟨hc0, hcns, _, pp, _, ⟨Fp, hcp⟩, _, _, hpp, _⟩
                                have hne1 : cur ≠ 1#64 := fun h => by
                                  subst h; exact absurd hcns (by decide)
                                have hd1 : (d + 1#64).toNat = d.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by simp [lkNameDepth] at hsum; omega)]
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hPtr
                                  dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                                  rw [ite_eq_left ⟨hc0, hcns⟩]
                                  sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨pp, Fp,
                                      by simpa [bv_add_assoc_eq' cur 8#64 0#64 8#64 rfl] using hcp,
                                      ?_⟩
                                    sym => fsteps; tactic =>
                                      exact ih2 (d + 1#64, pp, pre) m
                                        (by dsimp only [lkNameDepth]; omega)
                                        ⟨hpp, by
                                          dsimp only at hsum ⊢; rw [hd1]
                                          simp [lkNameDepth] at hsum; omega⟩
                                        (by rw [sep_emp])
              · rw [ite_eq_left hloc] at hQ
                have hp := hMap2P nm hloc
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                  rcases hp with ⟨hsc, hpf⟩ | ⟨hns, w, ⟨Fw, hcw⟩, hpw⟩
                  · have hnp : ¬ (upPhmFindPure uenv.localRoot nm nm.hash 14 ≠ 0#64 ∧
                        isTaggedScalar (upPhmFindPure uenv.localRoot nm nm.hash 14) = false) := by
                      rintro ⟨_, hns⟩; rw [hsc] at hns; exact absurd hns (by decide)
                    rw [ite_eq_right hnp]; simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hQ
                    sym => fsteps
                  · rw [ite_eq_left ⟨hloc, hns⟩]
                    by_cases hrc : (w &&& 0xFFFFFFFF#64) = 0#64
                    · have hpt : uenv.localPersist (upPhmFindPure uenv.localRoot nm nm.hash 14) =
                          true := by simpa [hrc] using hpw.symm
                      simp only [hpt, ↓reduceIte] at hQ
                      sym => fsteps
                    · have hpf : uenv.localPersist (upPhmFindPure uenv.localRoot nm nm.hash 14) =
                          false := by
                        rw [← hpw]; exact beq_eq_false_iff_ne.mpr hrc
                      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hQ
                      sym => fsteps

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
