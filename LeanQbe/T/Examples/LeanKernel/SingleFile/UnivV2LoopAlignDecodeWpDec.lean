/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpOps
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — `lk_dec` on `lkDecodeModelV2NoMd` & `wpGuard` Combinator
(`SingleFile/UnivV2LoopAlignDecodeWpDec`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. `lk_dec_obj_v2NoMd_wp` (discharging `lkDecObjSpec lkDecodeModelV2NoMd` on compiled `lk_dec.body`
   with full ST RC worklist conservation + `V2NoMdHeap` preservation) & `lkDecObjNoMd_{1..5}_wp`.
2. Generic `wpGuard` / `wp_and_wpGuard_transfer` / `wpGuard_of_noCall` call-guard combinators
   for transferring `Func.wp Γ₁` onto a guarded callee spec `Γ₂ target`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpDec

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsLeanObjDecOom Core.Spec Core.ProofsTwoZone
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeHelpersWp
open SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivDecodeBridgeWpOps
open SingleFile.UnivDecodeBridgeWpDec
open SingleFile.UnivDecodeBridgeWpDec2
open SingleFile.UnivV2LoopInvAlignState
open SingleFile.UnivV2LoopAlignDecodeWpDecGeom
open SingleFile.UnivV2LoopAlignDecodeWpOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDecodeWpDec leaked arch imports: {arch.toList}"

/-! ## 1. `lk_dec_obj_v2NoMd_wp` & Multi-Argument OOM Rollback Combinators -/

private theorem not_reach_of_no_root_no_inEdge' {rest : Bag} {H0 Hc : LkHeapMap}
    {addrsC : List (BitVec 64)} {c : BitVec 64}
    (hdom : ∀ q, (∃ o, Hc q = some o) ↔ q ∈ addrsC)
    (hle : LkHeapLeOn (HeapReach H0 (fun r => 0 < rest r)) H0 Hc)
    (hrest0 : rest c = 0) (hir0 : internalRefsAux Hc c addrsC = 0) :
    ¬ HeapReach H0 (fun r => 0 < rest r) c := by
  intro hreach
  cases hreach with
  | root hr => omega
  | @step u v hu hstep =>
    rcases hstep with ⟨_, _, _, ⟨_, _, ⟨ou, hou, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨_, ⟨_, _, ⟨ou, _, hou, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · obtain ⟨ou', hou', hp', _, _, _⟩ := hle u ou hu hou
      have := internalRefsAux_pos_of_child ((hdom u).mp ⟨ou', hou'⟩) hou'
        (by rw [hp', hpay]; exact hmem)
      omega
    · cases hp
    · obtain ⟨ou', hou', hp', _, _, _⟩ := hle u ou hu hou
      have := internalRefsAux_pos_of_child ((hdom u).mp ⟨ou', hou'⟩) hou'
        (by rw [hp', hpay]; exact hmem)
      omega
    · cases hp

private theorem lkDecode_decChildOom_preserves_noMd {rest : Bag} {H0 Hc Hqc : LkHeapMap}
    {Qc remCh : List (BitVec 64)} {c : BitVec 64} {budget : Nat}
    (hinv : LkDecodeDropInv rest H0 Hc Qc Hqc (c :: remCh) budget)
    (hnmC : V2NoMdHeap Hc) (hnmQ : V2NoMdHeap Hqc) :
    LkDecChildOomPost Hc Hqc LkPersistMap.empty Qc c
      (fun H1 Q1 Hq1 => LkDecodeDropInv rest H0 H1 Q1 Hq1 remCh budget ∧
        V2NoMdHeap H1 ∧ V2NoMdHeap Hq1) := by
  rcases hinv with ⟨addrsC, hnd, hqnd, hbud, hdom, hdomQ, hdisj, hwf, hle, hrl, hnoD,
    hremL, hqL, hrc⟩
  unfold LkDecChildOomPost
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip]
    refine ⟨⟨addrsC, hnd, hqnd, hbud, hdom, hdomQ, hdisj, hwf, hle, hrl, hnoD,
      fun x hx => hremL x (List.mem_cons_of_mem c hx), hqL, fun q o ho => ?_⟩, hnmC, hnmQ⟩
    have hqc : c ≠ q := fun heq => by
      subst heq; have := hwf c o ho
      rcases hskip with rfl | hsc
      · exact this.1 rfl
      · rw [hsc] at this; cases this.2
    have hcnt : countPtr q (c :: remCh) = countPtr q remCh := by simp [countPtr, hqc]
    rw [← hcnt]; exact hrc q o ho
  · rw [ite_eq_right hskip]; simp only [LkPersistMap.empty]
    rcases hremL c List.mem_cons_self with rfl | hsc | ⟨ec, hHc⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    rw [hHc]; dsimp only
    have hc_mem : c ∈ addrsC := (hdom c).mp ⟨ec, hHc⟩
    by_cases hlast : lkRcIsLastRef ec.hdr.rc = true
    · rw [ite_eq_left hlast]
      have hrc_ec := hrc c ec hHc
      have hrc1 : ec.hdr.rc = 1#32 := by
        rcases hrc_ec with hst | ⟨_, _, hlt31⟩
        · rw [hst] at hlast; cases hlast
        · unfold lkRcIsLastRef lkRcLastMt at hlast
          simp only [Bool.or_eq_true, beq_iff_eq] at hlast
          rcases hlast with h1 | hM1
          · exact h1
          · rw [hM1] at hlt31; simp at hlt31
      have ⟨hrest_c, hir_c, hrem_c, hq_c⟩ :
          rest c = 0 ∧ internalRefsAux Hc c addrsC = 0 ∧
          countPtr c remCh = 0 ∧ internalRefsAux Hqc c Qc = 0 := by
        rcases hrc_ec with hst | ⟨heq, _, _⟩
        · rw [hrc1] at hst; cases hst
        · rw [hrc1] at heq; simp only [countPtr, ite_true] at heq
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at heq; omega
      have hc_notReach : ¬ HeapReach H0 (fun r => 0 < rest r) c :=
        not_reach_of_no_root_no_inEdge' hdom hle hrest_c hir_c
      have hc_notQ : c ∉ Qc := fun hmemQ => by
        obtain ⟨_, hq⟩ := (hdomQ c).mpr hmemQ
        rcases hdisj c with h1 | h2
        · rw [hHc] at h1; cases h1
        · rw [hq] at h2; cases h2
      constructor
      · have hlen_er : (addrsC.erase c).length + 1 = addrsC.length := by
          rw [List.length_erase_of_mem hc_mem]; have := List.length_pos_of_mem hc_mem; omega
        have hqnd' : (Qc ++ [c]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hqnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
            fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hc_notQ hx⟩
        have hc_not_rem : c ∉ remCh := fun hm => by have := countPtr_pos_of_mem hm; omega
        have hc_not_inH : ∀ q o, Hc q = some o → c ∉ o.pay.children := fun q o hq hm => by
          have := internalRefsAux_pos_of_child ((hdom q).mp ⟨o, hq⟩) hq hm; omega
        have hc_not_inQ : ∀ q o, Hqc q = some o → c ∉ o.pay.children := fun q o hq hm => by
          have := internalRefsAux_pos_of_child ((hdomQ q).mp ⟨o, hq⟩) hq hm; omega
        have hlive_er : ∀ x, x ≠ c → LkDecodeLiveAt Hc x → LkDecodeLiveAt (Hc.erase c) x := by
          intro x hne hx; rcases hx with rfl | hsc | ⟨ox, hox⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr ⟨ox, by rw [lkHeapMap_erase_ne _ hne]; exact hox⟩)
        refine ⟨⟨addrsC.erase c, List.Nodup.erase c hnd, hqnd', by simp; omega,
          fun q => by
            by_cases hqc : q = c
            · subst hqc; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                fun h => absurd h (List.Nodup.not_mem_erase hnd)⟩
            · simp only [lkHeapMap_erase_ne _ hqc, List.mem_erase_of_ne hqc]; exact hdom q,
          fun q => by
            by_cases hqc : q = c
            · subst hqc; simp [lkHeapMap_insert_self]
            · simp only [lkHeapMap_insert_ne _ hqc, List.mem_append, List.mem_singleton,
                hqc, or_false]; exact hdomQ q,
          fun q => by
            by_cases hqc : q = c
            · subst hqc; exact Or.inl (lkHeapMap_erase_self _ _)
            · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_insert_ne _ hqc]; exact hdisj q,
          fun q o hq => by
            by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqc] at hq; exact hwf q o hq,
          hle.trans (lkHeapLeOn_of_free hc_notReach),
          fun r hr => hlive_er r (fun heq => by subst heq; omega) (hrl r hr),
          fun q o hq x hx => by
            by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqc] at hq
              exact hlive_er x (fun heq => hc_not_inH q o hq (heq ▸ hx)) (hnoD q o hq x hx),
          fun x hx => hlive_er x (fun heq => hc_not_rem (heq ▸ hx))
            (hremL x (List.mem_cons_of_mem c hx)),
          fun q o hq x hx => by
            by_cases hqc : q = c
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
              exact hlive_er x (fun heq => hc_not_inH c ec hHc (heq ▸ hx)) (hnoD c ec hHc x hx)
            · rw [lkHeapMap_insert_ne _ hqc] at hq
              exact hlive_er x (fun heq => hc_not_inQ q o hq (heq ▸ hx)) (hqL q o hq x hx),
          fun q o hq => ?_⟩, v2NoMdHeap_erase hnmC c, v2NoMdHeap_insert_from hnmQ hnmC hHc⟩
        by_cases hqc : q = c
        · subst hqc; simp [LkHeapMap.erase] at hq
        rw [lkHeapMap_erase_ne _ hqc] at hq
        have hir_er : internalRefsAux (Hc.erase c) q (addrsC.erase c) =
            internalRefsAux Hc q (addrsC.erase c) :=
          internalRefsAux_congr fun r hr => lkHeapMap_erase_ne Hc (ne_of_mem_erase_nodup hnd hr)
        have hspH := internalRefsAux_split_mem (H := Hc) (p := q) hnd hc_mem hHc
        have hspQ : internalRefsAux (Hqc.insert c ec) q (Qc ++ [c]) =
            countPtr q ec.pay.children + internalRefsAux Hqc q Qc := by
          have hmem' : c ∈ Qc ++ [c] := by simp
          rw [internalRefsAux_split_mem hqnd' hmem' (lkHeapMap_insert_self _ _ _)]
          have herEq : (Qc ++ [c]).erase c = Qc := by
            have aux : ∀ L : List (BitVec 64), c ∉ L → (L ++ [c]).erase c = L := by
              intro L; induction L with
              | nil => intro _; simp
              | cons a as ih =>
                intro hnot; simp only [List.mem_cons, not_or] at hnot
                have hbeq : (a == c) = false := beq_false_of_ne (Ne.symm hnot.1)
                simp only [List.cons_append, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte,
                  ih hnot.2]
            exact aux Qc hc_notQ
          rw [herEq, internalRefsAux_congr fun r hr =>
            lkHeapMap_insert_ne Hqc (p := c) (q := r)
              (fun heq => hc_notQ (by rw [← heq]; exact hr)) ec]
        have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by
          simp [countPtr, Ne.symm hqc]
        have hsum : rest q + internalRefsAux (Hc.erase c) q (addrsC.erase c) + countPtr q remCh +
            internalRefsAux (Hqc.insert c ec) q (Qc ++ [c]) =
            rest q + internalRefsAux Hc q addrsC + countPtr q (c :: remCh) +
            internalRefsAux Hqc q Qc := by rw [hir_er, hspH, hspQ, hcnt_c]; omega
        rw [hsum]; exact hrc q o hq
      · let ec' : LkHeapObj := { ec with hdr := { ec.hdr with rc := lkRcStuckSt } }
        let H1 : LkHeapMap := Hc.insert c ec'
        have hle1 : Hc ⊆_heap H1 := lkHeapLe_of_rcUpdate hHc
        have hchSame : ∀ q, internalRefsAux H1 q addrsC = internalRefsAux Hc q addrsC := fun q =>
          internalRefsAux_congr_children fun r _ => by
            dsimp only [H1]; by_cases hrc' : r = c
            · subst r; rw [lkHeapMap_insert_self, hHc]; rfl
            · rw [lkHeapMap_insert_ne _ hrc']
        have hlive1 : ∀ x, LkDecodeLiveAt Hc x → LkDecodeLiveAt H1 x := fun x hx => by
          rcases hx with rfl | hsc | ⟨ox, hox⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · obtain ⟨ox', hox', _⟩ := hle1 x ox trivial hox; exact Or.inr (Or.inr ⟨ox', hox'⟩)
        refine ⟨⟨addrsC, hnd, hqnd, hbud,
          fun q => by
            by_cases hqc : q = c
            · subst q; simp [lkHeapMap_insert_self, hc_mem]
            · simp [lkHeapMap_insert_ne _ hqc, hdom q],
          hdomQ,
          fun q => by
            by_cases hqc : q = c
            · subst q; exact Or.inr ((hdisj c).resolve_left (by simp [hHc]))
            · rw [lkHeapMap_insert_ne _ hqc]; exact hdisj q,
          fun q o hq => by
            by_cases hqc : q = c
            · subst q; exact hwf c ec hHc
            · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hwf q o hq,
          hle.trans hle1.to_on,
          fun r hr => hlive1 r (hrl r hr),
          fun q o hq x hx => by
            by_cases hqc : q = c
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
              exact hlive1 x (hnoD c ec hHc x hx)
            · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hlive1 x (hnoD q o hq x hx),
          fun x hx => hlive1 x (hremL x (List.mem_cons_of_mem c hx)),
          fun q o hq x hx => hlive1 x (hqL q o hq x hx),
          fun q o hq => ?_⟩, v2NoMdHeap_rcUpdate hnmC hHc, hnmQ⟩
        by_cases hqc : q = c
        · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq; exact Or.inl rfl
        · rw [lkHeapMap_insert_ne _ hqc] at hq
          have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by
            simp [countPtr, Ne.symm hqc]
          rw [hchSame q, ← hcnt_c]; exact hrc q o hq
    · rw [ite_eq_right hlast]
      let ec' : LkHeapObj := { ec with hdr := lkDecRc1 ec.hdr }
      have hH1Eq : Hc.decSharedAt c = Hc.insert c ec' := by
        dsimp only [ec', LkHeapMap.decSharedAt]; rw [hHc]
      have hle1 : Hc ⊆_heap Hc.decSharedAt c := lkHeapLe_of_decSharedAt Hc c
      have hchSame : ∀ q,
          internalRefsAux (Hc.decSharedAt c) q addrsC = internalRefsAux Hc q addrsC := fun q =>
        internalRefsAux_congr_children fun r _ => by
          rw [hH1Eq]; by_cases hrc' : r = c
          · subst r; rw [lkHeapMap_insert_self, hHc]; rfl
          · rw [lkHeapMap_insert_ne _ hrc']
      have hlive1 : ∀ x, LkDecodeLiveAt Hc x → LkDecodeLiveAt (Hc.decSharedAt c) x := fun x hx => by
        rcases hx with rfl | hsc | ⟨ox, hox⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨ox', hox', _⟩ := hle1 x ox trivial hox; exact Or.inr (Or.inr ⟨ox', hox'⟩)
      refine ⟨⟨addrsC, hnd, hqnd, hbud,
        fun q => by
          rw [hH1Eq]; by_cases hqc : q = c
          · subst q; simp [lkHeapMap_insert_self, hc_mem]
          · simp [lkHeapMap_insert_ne _ hqc, hdom q],
        hdomQ,
        fun q => by
          rw [hH1Eq]; by_cases hqc : q = c
          · subst q; exact Or.inr ((hdisj c).resolve_left (by simp [hHc]))
          · rw [lkHeapMap_insert_ne _ hqc]; exact hdisj q,
        fun q o hq => by
          rw [hH1Eq] at hq; by_cases hqc : q = c
          · subst q; exact hwf c ec hHc
          · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hwf q o hq,
        hle.trans hle1.to_on,
        fun r hr => hlive1 r (hrl r hr),
        fun q o hq x hx => by
          rw [hH1Eq] at hq; by_cases hqc : q = c
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
            exact hlive1 x (hnoD c ec hHc x hx)
          · rw [lkHeapMap_insert_ne _ hqc] at hq; exact hlive1 x (hnoD q o hq x hx),
        fun x hx => hlive1 x (hremL x (List.mem_cons_of_mem c hx)),
        fun q o hq x hx => hlive1 x (hqL q o hq x hx),
        fun q o hq => ?_⟩, v2NoMdHeap_decSharedAt hnmC c, hnmQ⟩
      rw [hchSame q]; rw [hH1Eq] at hq
      by_cases hqc : q = c
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        rcases hrc c ec hHc with hst | ⟨heq, hgt0, hlt31⟩
        · left; dsimp only [ec']
          rw [lkDecRc1_stickyDrop_frozen ec.hdr (by rw [hst]; decide) (by rw [hst]; decide)]
          exact hst
        · right
          have hne1 : ec.hdr.rc ≠ 1#32 := fun h1 => by
            unfold lkRcIsLastRef at hlast; simp [h1] at hlast
          have hgt1 : 1 < ec.hdr.rc.toNat := by
            have : ec.hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h); omega
          have ⟨hstep, _, _⟩ := lkDecRc1_shared_eq ec.hdr hgt1 hlt31
          dsimp only [ec']; rw [hstep]
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ ec.hdr.rc.toNat; omega)]
          simp only [countPtr, ite_true] at heq
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1]; omega
      · rw [lkHeapMap_insert_ne _ hqc] at hq
        have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by simp [countPtr, Ne.symm hqc]
        rw [← hcnt_c]; exact hrc q o hq

private theorem lkDecode_decChildrenOom_preserves_noMd {rest : Bag} {H0 : LkHeapMap}
    {budget : Nat} :
    ∀ {cs : List (BitVec 64)} {Hc Hqc : LkHeapMap} {Qc : List (BitVec 64)},
      LkDecodeDropInv rest H0 Hc Qc Hqc cs budget → V2NoMdHeap Hc → V2NoMdHeap Hqc →
      LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc cs
        (fun H1 Q1 Hq1 => LkDecodeDropInv rest H0 H1 Q1 Hq1 [] budget ∧
          V2NoMdHeap H1 ∧ V2NoMdHeap Hq1)
  | [], _, _, _, hinv, h1, h2 => ⟨hinv, h1, h2⟩
  | _ :: _, _, _, _, hinv, h1, h2 =>
    lkDecChildOomPost_mono (lkDecode_decChildOom_preserves_noMd hinv h1 h2)
      fun _ _ _ ⟨h1', hnm1, hnmQ1⟩ => lkDecode_decChildrenOom_preserves_noMd h1' hnm1 hnmQ1

private theorem lkDecode_worklistDrop_noMd_ok {rest : Bag} {H0 : LkHeapMap} :
    ∀ (k : Nat) (cur : BitVec 64) (o_cur : LkHeapObj) (Hc Hqc : LkHeapMap) (Qc : List (BitVec 64)),
      LkDecodeDropInv rest H0 Hc Qc Hqc o_cur.pay.children k →
      V2NoMdHeap Hc → V2NoMdHeap Hqc →
      LkWorklistDropOomSafe LkPersistMap.empty
        (fun H' => LkDecodeDropPost rest H0 H' ∧ V2NoMdHeap H') k cur o_cur Hc Qc Hqc
  | 0, _, o_cur, Hc, Hqc, Qc, hinv, hnmC, hnmQ => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (lkDecode_decChildrenOom_preserves_noMd hinv hnmC hnmQ)
      fun H1 Q1 Hq1 ⟨h1, hnm1, _⟩ => ?_
    rcases h1 with ⟨addrs1, hnd1, _, hbud1, hdom1, hdomQ1, _, _, hle1, hrl1, hnoD1, _, _, hrc1⟩
    have hqNil : Q1 = [] := List.length_eq_zero_iff.mp (by omega)
    subst hqNil
    have hqEmp : Hq1 = LkHeapMap.empty := by
      funext q; cases hq : Hq1 q with
      | none => rfl
      | some o => exact False.elim (by simpa using (hdomQ1 q).mp ⟨o, hq⟩)
    subst hqEmp
    refine ⟨rfl, rfl, ⟨hle1, hrl1, hnoD1, fun addrs' hnd' hdom' q o ho => ?_⟩, hnm1⟩
    have hperm := internalRefsAux_perm (H := H1) (p := q) hnd' hnd1
      (fun x => (hdom' x).symm.trans (hdom1 x))
    rw [hperm]; simpa [countPtr, internalRefsAux] using hrc1 q o ho
  | k + 1, _, o_cur, Hc, Hqc, Qc, hinv, hnmC, hnmQ => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (lkDecode_decChildrenOom_preserves_noMd hinv hnmC hnmQ)
      fun H1 Q1 Hq1 ⟨h1, hnm1, hnmQ1⟩ => ?_
    rcases h1 with ⟨addrs1, hnd1, hqnd1, hbud1, hdom1, hdomQ1, hdisj1, hwf1,
      hle1, hrl1, hnoD1, _, hqL1, hrc1⟩
    cases hrev : Q1.reverse with
    | nil =>
      have hqNil : Q1 = [] := by simpa using congrArg List.reverse hrev
      subst hqNil
      have hqEmp : Hq1 = LkHeapMap.empty := by
        funext q; cases hq : Hq1 q with
        | none => rfl
        | some o => exact False.elim (by simpa using (hdomQ1 q).mp ⟨o, hq⟩)
      subst hqEmp
      left; refine ⟨rfl, rfl, ⟨hle1, hrl1, hnoD1, fun addrs' hnd' hdom' q o ho => ?_⟩, hnm1⟩
      have hperm := internalRefsAux_perm (H := H1) (p := q) hnd' hnd1
        (fun x => (hdom' x).symm.trans (hdom1 x))
      rw [hperm]; simpa [countPtr, internalRefsAux] using hrc1 q o ho
    | cons nxt revTail =>
      have hqEq : Q1 = revTail.reverse ++ [nxt] := by
        have h0 := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_cons] at h0; exact h0
      subst hqEq
      have hnxt_mem : nxt ∈ revTail.reverse ++ [nxt] := by simp
      obtain ⟨o_nxt, hHq1_nxt⟩ := (hdomQ1 nxt).mpr hnxt_mem
      have hqnd' : revTail.reverse.Nodup ∧ nxt ∉ revTail.reverse := by
        rw [List.nodup_append] at hqnd1
        exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
      right; refine ⟨revTail.reverse, nxt, o_nxt, rfl, hHq1_nxt, ?_⟩
      refine lkDecode_worklistDrop_noMd_ok k nxt o_nxt H1 (Hq1.erase nxt) revTail.reverse
        ⟨addrs1, hnd1, hqnd'.1, by simp at hbud1 ⊢; omega, hdom1,
         fun q => by
           by_cases hqn : q = nxt
           · subst hqn
             exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h, fun h => absurd h hqnd'.2⟩
           · have h0 := hdomQ1 q
             simp only [lkHeapMap_erase_ne _ hqn, List.mem_append, List.mem_singleton, hqn,
               or_false] at h0 ⊢; exact h0,
         fun q => by
           by_cases hqn : q = nxt
           · subst hqn; exact Or.inr (lkHeapMap_erase_self _ _)
           · rw [lkHeapMap_erase_ne _ hqn]; exact hdisj1 q,
         hwf1, hle1, hrl1, hnoD1,
         fun c hc => hqL1 nxt o_nxt hHq1_nxt c hc,
         fun q o hq c hc => by
           by_cases hqn : q = nxt
           · subst hqn; simp [LkHeapMap.erase] at hq
           · rw [lkHeapMap_erase_ne _ hqn] at hq; exact hqL1 q o hq c hc,
         fun q o hq => ?_⟩ hnm1 (v2NoMdHeap_erase hnmQ1 nxt)
      have hspQ : internalRefsAux Hq1 q (revTail.reverse ++ [nxt]) =
          countPtr q o_nxt.pay.children + internalRefsAux (Hq1.erase nxt) q revTail.reverse := by
        rw [internalRefsAux_split_mem hqnd1 hnxt_mem hHq1_nxt]
        have herEq : (revTail.reverse ++ [nxt]).erase nxt = revTail.reverse := by
          have aux : ∀ L : List (BitVec 64), nxt ∉ L → (L ++ [nxt]).erase nxt = L := by
            intro L; induction L with
            | nil => intro _; simp
            | cons a as ih =>
              intro hnot; simp only [List.mem_cons, not_or] at hnot
              have hbeq : (a == nxt) = false := beq_false_of_ne (Ne.symm hnot.1)
              simp only [List.cons_append, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte,
                ih hnot.2]
          exact aux revTail.reverse hqnd'.2
        rw [herEq, internalRefsAux_congr fun r hr =>
          (lkHeapMap_erase_ne Hq1 (p := nxt) (q := r)
            (fun heq => hqnd'.2 (by rw [← heq]; exact hr))).symm]
      have hsum : rest q + internalRefsAux H1 q addrs1 + countPtr q o_nxt.pay.children +
          internalRefsAux (Hq1.erase nxt) q revTail.reverse =
          rest q + internalRefsAux H1 q addrs1 + countPtr q [] +
          internalRefsAux Hq1 q (revTail.reverse ++ [nxt]) := by
        rw [hspQ]; simp only [countPtr]; omega
      rw [hsum]; exact hrc1 q o hq

private theorem lkDecodeZone_unpack' {G : List RegionEntry → Prop} {rt : BitVec 64}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {raw : RawMap} {extraObjs : Nat}
    {popLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkDecodeZoneCoreGeomInv G rt H Hq Q raw extraObjs popLive ⋆ F) m) :
    ∃ w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive, G w.regs ∧ (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hGw, hw⟩, hF⟩ := sep_iff.mp hm
  exact ⟨w, hGw, sep_iff.mpr ⟨m1, m2, hu, hd, hw, hF⟩⟩

public section

/-- **Master `lk_dec` Discharge onto `lkDecodeModelV2NoMdGeom G` (`lk_dec_obj_v2NoMd_wp`):**
unconditionally discharges `lkDecObjSpec (lkDecodeModelV2NoMdGeom G)` against compiled `lk_dec.body`
with full ST RC worklist conservation, `V2NoMdHeap` preservation, and `SameRegionsGeom`-invariant
`G w.regs` preservation! -/
theorem lk_dec_obj_v2NoMd_wp {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" (lkDropChildrenGeomSpec G))
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecObjSpec (lkDecodeModelV2NoMdGeom G) xs m Qpost X →
      Func.wp Γ lk_dec.body xs m Qpost X := by
  rintro ⟨rt, o, ⟨⟩⟩ m Qpost X ⟨⟨H, raw⟩, rest, R, hm, hk⟩
  dsimp only [lkDecodeModelV2NoMdGeom] at hm
  obtain ⟨m1, m2, hu, hd, ⟨⟨w, hGw, hrl, hnd, hrc, hwmem⟩, hmpzW, hmpzB, h10⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hGw hrl hnd hrc hwmem hmpzW hmpzB h10
  have hnm : V2NoMdHeap H := ⟨hmpzW, hmpzB, h10⟩
  have hmCore : (LkDecodeZoneCoreGeomInv G rt H LkHeapMap.empty [] raw 0 AllocMap.empty ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, hGw, hwmem⟩, hR⟩
  apply lk_dec_geom_wp hG Γ hDropChildren hFree (rt, o, ()) m Qpost X
  refine ⟨H, raw, R, hmCore, ?_⟩
  rcases hrl o (bagAdd_pos_left (bagSingle_pos o)) with rfl | hsc | ⟨eo, hHo⟩
  · left
    refine ⟨Or.inl rfl, fun m' hm' => ?_⟩
    have hEq : H.decSharedAt 0#64 = H := by
      unfold LkHeapMap.decSharedAt
      cases h0 : H 0#64 with
      | none => rfl
      | some o0 => exact absurd rfl (w.objWf 0#64 o0 (Or.inl h0)).1
    rw [hEq] at hm'
    obtain ⟨w', hGw', hmW'⟩ := lkDecodeZone_unpack' hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    refine lkV2NoMdGeomInv_pack w' hGw' (fun q hq => hrl q (bagAdd_pos_right hq)) hnd
      (fun q obj hq => ?_) hmW' hnm
    have hperm := internalRefsAux_perm (H := H) (p := q) w'.nd w.nd
      (fun x => (w'.domH x).symm.trans (w.domH x))
    have hq0 : q ≠ 0#64 := (w.objWf q obj (Or.inl hq)).1
    have hb : bagAdd (bagSingle 0#64) rest q = rest q := by simp [bagAdd, bagSingle, hq0]
    rw [hperm, ← hb]; exact hrc q obj hq
  · left
    refine ⟨Or.inr (Or.inl hsc), fun m' hm' => ?_⟩
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt
      cases h0 : H o with
      | none => rfl
      | some o0 => have h1 := (w.objWf o o0 (Or.inl h0)).2.1; rw [hsc] at h1; cases h1
    rw [hEq] at hm'
    obtain ⟨w', hGw', hmW'⟩ := lkDecodeZone_unpack' hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    refine lkV2NoMdGeomInv_pack w' hGw' (fun q hq => hrl q (bagAdd_pos_right hq)) hnd
      (fun q obj hq => ?_) hmW' hnm
    have hperm := internalRefsAux_perm (H := H) (p := q) w'.nd w.nd
      (fun x => (w'.domH x).symm.trans (w.domH x))
    have hqo : q ≠ o := fun heq => by
      subst heq; have h1 := (w.objWf q obj (Or.inl hq)).2.1; rw [hsc] at h1; cases h1
    have hb : bagAdd (bagSingle o) rest q = rest q := by simp [bagAdd, bagSingle, hqo]
    rw [hperm, ← hb]; exact hrc q obj hq
  · by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · right
      have hrc_eo := hrc o eo hHo
      have hrc1 : eo.hdr.rc = 1#32 := by
        rcases hrc_eo with hst | ⟨_, _, hlt31⟩
        · rw [hst] at hlast; cases hlast
        · unfold lkRcIsLastRef lkRcLastMt at hlast
          simp only [Bool.or_eq_true, beq_iff_eq] at hlast
          rcases hlast with h1 | hM1
          · exact h1
          · rw [hM1] at hlt31; simp at hlt31
      have ⟨hrest_o, hir_o⟩ : rest o = 0 ∧ internalRefsAux H o w.addrs = 0 := by
        rcases hrc_eo with hst | ⟨heq, _, _⟩
        · rw [hrc1] at hst; cases hst
        · rw [hrc1] at heq; simp only [bagAdd, bagSingle, ite_true] at heq
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at heq; omega
      have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
      have ho_notReach : ¬ HeapReach H (fun r => 0 < rest r) o :=
        not_reach_of_no_root_no_inEdge' w.domH (LkHeapLeOn.refl _ H) hrest_o hir_o
      have ho_not_inH : ∀ q obj, H q = some obj → o ∉ obj.pay.children := fun q obj hq hm => by
        have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨obj, hq⟩) hq hm; omega
      have hlive_er : ∀ x, x ≠ o → LkDecodeLiveAt H x → LkDecodeLiveAt (H.erase o) x := by
        intro x hne hx; rcases hx with rfl | hsc | ⟨ox, hox⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨ox, by rw [lkHeapMap_erase_ne _ hne]; exact hox⟩)
      have hDrop0 : LkDecodeDropInv rest H (H.erase o) [] LkHeapMap.empty eo.pay.children
          (w.addrs.erase o).length := by
        refine ⟨w.addrs.erase o, List.Nodup.erase o w.nd, List.nodup_nil, by simp,
          fun q => by
            by_cases hqo : q = o
            · subst hqo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
            · simp only [lkHeapMap_erase_ne _ hqo, List.mem_erase_of_ne hqo]; exact w.domH q,
          fun _ => by simp [LkHeapMap.empty], fun _ => Or.inr rfl,
          fun q obj hq => by
            by_cases hqo : q = o
            · subst hqo; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqo] at hq
              have hw := w.objWf q obj (Or.inl hq); exact ⟨hw.1, hw.2.1⟩,
          lkHeapLeOn_of_free ho_notReach,
          fun r hr => hlive_er r (fun heq => by subst heq; omega) (hrl r (bagAdd_pos_right hr)),
          fun q obj hq c hc => by
            by_cases hqo : q = o
            · subst hqo; simp [LkHeapMap.erase] at hq
            · rw [lkHeapMap_erase_ne _ hqo] at hq
              exact hlive_er c (fun heq => ho_not_inH q obj hq (heq ▸ hc)) (hnd q obj hq c hc),
          fun c hc => hlive_er c (fun heq => ho_not_inH o eo hHo (heq ▸ hc)) (hnd o eo hHo c hc),
          fun _ _ h => by simp [LkHeapMap.empty] at h,
          fun q obj hq => ?_⟩
        by_cases hqo : q = o
        · subst hqo; simp [LkHeapMap.erase] at hq
        rw [lkHeapMap_erase_ne _ hqo] at hq
        have hir_er : internalRefsAux (H.erase o) q (w.addrs.erase o) =
            internalRefsAux H q (w.addrs.erase o) :=
          internalRefsAux_congr fun r hr => lkHeapMap_erase_ne H (ne_of_mem_erase_nodup w.nd hr)
        have hsp := internalRefsAux_split_mem (H := H) (p := q) w.nd ho_mem hHo
        have hsum : rest q + internalRefsAux (H.erase o) q (w.addrs.erase o) +
            countPtr q eo.pay.children + internalRefsAux LkHeapMap.empty q [] =
            bagAdd (bagSingle o) rest q + internalRefsAux H q w.addrs := by
          rw [hir_er, hsp]; simp only [internalRefsAux, bagAdd, bagSingle, ite_eq_right hqo,
            Nat.zero_add, Nat.add_zero]; omega
        rw [hsum]; exact hrc q obj hq
      refine ⟨eo, (w.addrs.erase o).length, fun H' => LkDecodeDropPost rest H H' ∧ V2NoMdHeap H',
        hHo, hlast, lkDecode_worklistDrop_noMd_ok _ o eo (H.erase o) LkHeapMap.empty [] hDrop0
          (v2NoMdHeap_erase hnm o) v2NoMdHeap_empty,
        fun H' m' ⟨⟨hle', hrl', hnoD', hrc'⟩, hnm'⟩ hm' => ?_⟩
      obtain ⟨w', hGw', hmW'⟩ := lkDecodeZone_unpack' hm'
      refine hk 1#32 (H', raw) bagEmpty m'
        ⟨fun q v hq hd =>
            lkDecodeDenNz_mono_on hle' (heapClosed_reach H _) (TwoZoneReach.root hq) hd,
         fun _ _ _ h => h⟩ ?_
      rw [bagAdd_empty_left]
      exact lkV2NoMdGeomInv_pack w' hGw' hrl' hnoD' (hrc' w'.addrs w'.nd w'.domH) hmW' hnm'
    · left
      refine ⟨Or.inr (Or.inr ⟨eo, hHo, Bool.eq_false_iff.mpr hlast⟩), fun m' hm' => ?_⟩
      let H' := H.decSharedAt o
      have hle' : H ⊆_heap H' := lkHeapLe_of_decSharedAt H o
      obtain ⟨w', hGw', hmW'⟩ := lkDecodeZone_unpack' hm'
      refine hk 0#32 (H', raw) bagEmpty m'
        ⟨fun q v _ hd => lkDecodeDenNz_mono hle' hd, fun _ _ _ h => h⟩ ?_
      rw [bagAdd_empty_left]
      have hH'Eq : H.decSharedAt o = H.insert o { eo with hdr := lkDecRc1 eo.hdr } := by
        dsimp only [LkHeapMap.decSharedAt]; rw [hHo]
      have hlive' : ∀ x, LkDecodeLiveAt H x → LkDecodeLiveAt H' x := fun x hx => by
        rcases hx with rfl | hsc | ⟨ox, hox⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · obtain ⟨ox', hox', _⟩ := hle' x ox trivial hox; exact Or.inr (Or.inr ⟨ox', hox'⟩)
      have hchSame : ∀ q, internalRefsAux H' q w'.addrs = internalRefsAux H q w.addrs := fun q => by
        have hdomEq : ∀ x, x ∈ w'.addrs ↔ x ∈ w.addrs := fun x => by
          rw [← w'.domH x, ← w.domH x, hH'Eq]
          by_cases hxo : x = o
          · subst x; simp [lkHeapMap_insert_self, hHo]
          · simp [lkHeapMap_insert_ne _ hxo]
        rw [internalRefsAux_perm (H := H') (p := q) w'.nd w.nd hdomEq]
        exact internalRefsAux_congr_children fun r _ => by
          dsimp only [H']; rw [hH'Eq]; by_cases hro : r = o
          · subst r; rw [lkHeapMap_insert_self, hHo]; rfl
          · rw [lkHeapMap_insert_ne _ hro]
      refine lkV2NoMdGeomInv_pack w' hGw' (fun r hr => hlive' r (hrl r (bagAdd_pos_right hr)))
        (fun q obj hq c hc => by
           dsimp only [H'] at hq; rw [hH'Eq] at hq; by_cases hqo : q = o
           · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
             exact hlive' c (hnd o eo hHo c hc)
           · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hlive' c (hnd q obj hq c hc))
        (fun q obj hq => ?_) hmW' (v2NoMdHeap_decSharedAt hnm o)
      rw [hchSame q]; dsimp only [H'] at hq; rw [hH'Eq] at hq
      by_cases hqo : q = o
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        rcases hrc o eo hHo with hst | ⟨heq, hgt0, hlt31⟩
        · left; rw [lkDecRc1_stickyDrop_frozen eo.hdr (by rw [hst]; decide) (by rw [hst]; decide)]
          exact hst
        · right
          have hne1 : eo.hdr.rc ≠ 1#32 := fun h1 => hlast (by unfold lkRcIsLastRef; simp [h1])
          have hgt1 : 1 < eo.hdr.rc.toNat := by
            have : eo.hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h); omega
          have ⟨hstep, _, _⟩ := lkDecRc1_shared_eq eo.hdr hgt1 hlt31
          rw [hstep, BitVec.toNat_sub_of_le
            (by rw [BitVec.le_def]; change 1 ≤ eo.hdr.rc.toNat; omega)]
          simp only [bagAdd, bagSingle, ite_true] at heq
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1]; omega
      · rw [lkHeapMap_insert_ne _ hqo] at hq
        have hb : bagAdd (bagSingle o) rest q = rest q := by simp [bagAdd, bagSingle, hqo]
        rw [← hb]; exact hrc q obj hq

theorem lkDecObjNoMd_1_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    {rt a : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle a) rest) ⋆ R) m)
    (hoom : ∀ st' extra m', (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
      (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecObjSpec]
  exact ⟨st, rest, R, hm, fun _ st' extra m' hp hm' => hoom st' extra m' hp hm'⟩

theorem lkDecObjNoMd_2_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    {rt a b : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b) rest)) ⋆ R) m)
    (hoom : ∀ st' extra m', (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
      (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var b, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecObjSpec]
  refine ⟨st, bagAdd (bagSingle b) rest, R, hm, fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
  have hsw : bagAdd ex1 (bagAdd (bagSingle b) rest) = bagAdd (bagSingle b) (bagAdd ex1 rest) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw] at hm1
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecObjSpec]
  refine ⟨st1, bagAdd ex1 rest, R, hm1, fun _ st2 ex2 m2 hp2 hm2 => ?_⟩
  rw [← bagAdd_assoc] at hm2
  exact hoom st2 (bagAdd ex2 ex1) m2
    ((DecodeModel.PreservesRoots.of_add_right hp1).trans
      (DecodeModel.PreservesRoots.of_add_right hp2)) hm2

theorem lkDecObjNoMd_3_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    {rt a b c : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
      (bagAdd (bagSingle c) rest))) ⋆ R) m)
    (hoom : ∀ st' extra m', (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
      (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var b, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var c, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecObjSpec]
  refine ⟨st, bagAdd (bagSingle b) (bagAdd (bagSingle c) rest), R, hm,
    fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
  have hsw : bagAdd ex1 (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest)) =
      bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd ex1 rest)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw] at hm1
  exact lkDecObjNoMd_2_wp hDec hm1 fun st2 ex2 m2 hp2 hm2 =>
    hoom st2 (bagAdd ex2 ex1) m2
      ((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hp1)).trans
        (DecodeModel.PreservesRoots.of_add_right hp2)) (by rwa [← bagAdd_assoc] at hm2)

theorem lkDecObjNoMd_4_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    {rt a b c d : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
      (bagAdd (bagSingle c) (bagAdd (bagSingle d) rest)))) ⋆ R) m)
    (hoom : ∀ st' extra m', (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
      (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var b, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var c, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var d, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecObjSpec]
  refine ⟨st, bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd (bagSingle d) rest)), R, hm,
    fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
  have hsw : bagAdd ex1 (bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd (bagSingle d) rest))) =
      bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd (bagSingle d) (bagAdd ex1 rest))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw] at hm1
  exact lkDecObjNoMd_3_wp hDec hm1 fun st2 ex2 m2 hp2 hm2 =>
    hoom st2 (bagAdd ex2 ex1) m2
      ((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right
        (DecodeModel.PreservesRoots.of_add_right hp1))).trans
        (DecodeModel.PreservesRoots.of_add_right hp2)) (by rwa [← bagAdd_assoc] at hm2)

theorem lkDecObjNoMd_5_wp {G : List RegionEntry → Prop} {Γ : Env}
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec (lkDecodeModelV2NoMdGeom G)))
    {rt a b c d e : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkV2NoMdGeomInv G rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
      (bagAdd (bagSingle c) (bagAdd (bagSingle d) (bagAdd (bagSingle e) rest))))) ⋆ R) m)
    (hoom : ∀ st' extra m', (lkDecodeModelV2NoMdGeom G).PreservesRoots st st' rest →
      (lkV2NoMdGeomInv G rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var b, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var c, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var d, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var e, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecObjSpec]
  refine ⟨st, bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd (bagSingle d)
    (bagAdd (bagSingle e) rest))), R, hm, fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
  have hsw : bagAdd ex1 (bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd (bagSingle d)
      (bagAdd (bagSingle e) rest)))) =
      bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd (bagSingle d)
        (bagAdd (bagSingle e) (bagAdd ex1 rest)))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw] at hm1
  exact lkDecObjNoMd_4_wp hDec hm1 fun st2 ex2 m2 hp2 hm2 =>
    hoom st2 (bagAdd ex2 ex1) m2
      ((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right
        (DecodeModel.PreservesRoots.of_add_right
          (DecodeModel.PreservesRoots.of_add_right hp1)))).trans
        (DecodeModel.PreservesRoots.of_add_right hp2)) (by rwa [← bagAdd_assoc] at hm2)

/-! ## 2. Generic Call-Guard Combinator (`wpGuard` / `wp_and_wpGuard_transfer`) -/

mutual
/-- Lightweight call-guard predicate certifying that every call to `target` satisfies `G`
(while branches that never call `target` close in 1 step via `wpGuard_of_noCall`). -/
@[expose] def wpGuard (target : Sym) (as_t : List Ty) (G : Tup Val as_t → Mem 64 → Prop)
    (Γ_info : Env) {rs : List Ty} : Expr Val Cont rs → Mem 64 → Prop
  | .let_ op k, m => op.wp fun r => wpGuard target as_t G Γ_info (k r) m
  | .roAddr _ _, _ | .fnAddr _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ => True
  | .load t a k, m => ∀ v, loadVal m t a.val = some v → wpGuard target as_t G Γ_info (k v) m
  | .store (t := t) v a k, m => wpGuard target as_t G Γ_info k (storeMem m t a.val v.val)
  | .call f (as := as) (bs := bs) args k _, m =>
      (∀ _ : f = target, ∀ ha : as = as_t, G (ha ▸ vals args) m) ∧
      ((∀ r m', wpGuard target as_t G Γ_info (k r) m') ∨
       ∃ P : Post bs, Γ_info f as bs (vals args) m P (fun _ _ _ _ => False) ∧
         ∀ r m', P r m' → wpGuard target as_t G Γ_info (k r) m')
  | .callTable tbl _ _ k, _ =>
      (∀ f ∈ tbl.targets, f ≠ target) ∧ ∀ r m', wpGuard target as_t G Γ_info (k r) m'
  | .callInd _ _ _, _ | .stackalloc _ _ _ _, _ => False
  | .jnz c t e, m =>
      (c.val = true → wpGuard target as_t G Γ_info t m) ∧
      (c.val = false → wpGuard target as_t G Γ_info e m)
  | .jump j args, m => j (vals args) m
  | .group bodies k, m =>
      ∃ Js, HoareGuard target as_t G Γ_info (bodies Js) Js ∧
        wpGuard target as_t G Γ_info (k Js) m

/-- Hoare-style loop-invariant closure for `wpGuard`. -/
@[expose] def HoareGuard (target : Sym) (as_t : List Ty) (G : Tup Val as_t → Mem 64 → Prop)
    (Γ_info : Env) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks Val Cont rs sig → Tup Cont sig → Prop
  | [], .nil, () => True
  | _ :: _, .cons b bs, Js =>
      (∀ xs m, Js.1 xs m → wpGuard target as_t G Γ_info (b xs) m) ∧
        HoareGuard target as_t G Γ_info bs Js.2
end

end

private def wgDiagV (G : Ctx Val Val) : Prop := ∀ p ∈ G, p.2.1 = p.2.2

private theorem wgDiagV_cons {G : Ctx Val Val} {t : Ty} {v : Val t} (hG : wgDiagV G) :
    wgDiagV (⟨t, v, v⟩ :: G) := fun p hp =>
  (List.mem_cons.mp hp).elim (fun h => by subst h; rfl) (hG p)

private theorem wgDiagV_zip_append {G : Ctx Val Val} {ts : List Ty} {xs : Tup Val ts}
    (hG : wgDiagV G) : wgDiagV (Tup.zip xs xs ++ G) := by
  induction ts with
  | nil => exact hG
  | cons _ _ ih => exact wgDiagV_cons (ih (xs := xs.2))

private theorem wgDiagV_zip_self {ts : List Ty} (xs : Tup Val ts) : wgDiagV (Tup.zip xs xs) := by
  simpa using wgDiagV_zip_append (G := []) (xs := xs) (fun _ h => nomatch h)

private theorem wg_argRel_eq {G : Ctx Val Val} (hG : wgDiagV G) {t : Ty} {a₁ a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases h with | var hm => exact hG _ hm | imm => rfl

private theorem wg_trel_eq {G : Ctx Val Val} (hG : wgDiagV G) :
    ∀ {ts : List Ty} {as₁ as₂ : Tup (Arg Val) ts},
      TRel (ArgRel G) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), .cons ha hr => Prod.ext (wg_argRel_eq hG ha) (wg_trel_eq hG hr)

private theorem wg_opRel_eq {G : Ctx Val Val} (hG : wgDiagV G) {ts : List Ty}
    {op₁ op₂ : Op Val ts} (h : OpRel G op₁ op₂) : op₁.wp = op₂.wp := by
  cases h with | mk _ hargs => funext P; dsimp only [Op.wp]; rw [wg_trel_eq hG hargs]

private theorem wg_op_conj {ts : List Ty} (op : Op Val ts) {P Q : Tup Val ts → Prop}
    (hp : op.wp P) (hq : op.wp Q) : op.wp (fun r => P r ∧ Q r) := by
  cases op with | mk code args => exact OpCode.wp_conj code (vals args) hp hq

private abbrev WgCont3 (ts : List Ty) : Type := Cont ts × Cont ts × Cont ts

private def wgZipKey : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Tup Cont sig →
    Tup WgCont3 sig
  | [], (), (), () => ()
  | _ :: _, (a, as), (b, bs), (c, cs) => ((a, b, c), wgZipKey as bs cs)

private def wgWrapJs : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Tup Cont sig
  | [], (), () => ()
  | _ :: _, (J₂, Js₂), (J₃, Js₃) => (fun xs m => J₂ xs m → J₃ xs m, wgWrapJs Js₂ Js₃)

private def WgD1 (D : Ctx WgCont3 Cont) : Prop := ∀ p ∈ D, p.2.2 = p.2.1.1
private def WgD2 (D : Ctx WgCont3 Cont) : Prop := ∀ p ∈ D, p.2.2 = p.2.1.2.1
private def WgD3 (D : Ctx WgCont3 Cont) : Prop :=
  ∀ p ∈ D, p.2.2 = p.2.1.2.2 ∧ ∀ xs m, p.2.1.1 xs m → p.2.1.2.1 xs m → p.2.2 xs m

private theorem wgD1_zip {D : Ctx WgCont3 Cont} (hD : WgD1 D) :
    ∀ {sig : List (List Ty)} (A B C : Tup Cont sig), WgD1 (Tup.zip (wgZipKey A B C) A ++ D)
  | [], (), (), () => hD
  | _ :: _, (_, as), (_, bs), (_, cs) => fun p hp =>
    (List.mem_cons.mp hp).elim (fun h => by subst h; rfl) (wgD1_zip hD as bs cs p)

private theorem wgD2_zip {D : Ctx WgCont3 Cont} (hD : WgD2 D) :
    ∀ {sig : List (List Ty)} (A B C : Tup Cont sig), WgD2 (Tup.zip (wgZipKey A B C) B ++ D)
  | [], (), (), () => hD
  | _ :: _, (_, as), (_, bs), (_, cs) => fun p hp =>
    (List.mem_cons.mp hp).elim (fun h => by subst h; rfl) (wgD2_zip hD as bs cs p)

private theorem wgD3_zip {D : Ctx WgCont3 Cont} (hD : WgD3 D) :
    ∀ {sig : List (List Ty)} (Js₂ Js₃ : Tup Cont sig),
      WgD3 (Tup.zip (wgZipKey (wgWrapJs Js₂ Js₃) Js₂ Js₃) Js₃ ++ D)
  | [], (), () => hD
  | _ :: _, (_, Js₂), (_, Js₃) => fun p hp =>
    (List.mem_cons.mp hp).elim (fun h => by subst h; exact ⟨rfl, fun _ _ h1 h2 => h1 h2⟩)
      (wgD3_zip hD Js₂ Js₃ p)

mutual
private theorem wp_and_wpGuard_aux {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ₁ Γ_info Γ₂ : Env} {rs : List Ty}
    (hNe : ∀ g a b xs m P E, g ≠ target → Γ₁ g a b xs m P E → Γ₂ g a b xs m P E)
    (hAt : ∀ a b xs m P E, Γ₁ target a b xs m P E →
      (∀ ha : a = as_t, G_call (ha ▸ xs) m) → Γ₂ target a b xs m P E)
    (hConj : ∀ g a b xs m P₁ P₂ E,
      (∀ _ : g = target, ∀ ha : a = as_t, G_call (ha ▸ xs) m) →
      Γ₁ g a b xs m P₁ E → Γ_info g a b xs m P₂ (fun _ _ _ _ => False) →
      Γ₂ g a b xs m (fun r m' => P₁ r m' ∧ P₂ r m') E) :
    ∀ {G : Ctx Val Val} {D₁ D₂ D₃ : Ctx WgCont3 Cont}
      {eK : Expr Val WgCont3 rs} {e₁ e₂ e₃ : Expr Val Cont rs},
      Wf G D₁ eK e₁ → Wf G D₂ eK e₂ → Wf G D₃ eK e₃ →
      wgDiagV G → WgD1 D₁ → WgD2 D₂ → WgD3 D₃ →
      ∀ {Q : Post rs} {X : XPost} {m : Mem 64},
        wp Γ₁ Q X e₁ m → wpGuard target as_t G_call Γ_info e₂ m → wp Γ₂ Q X e₃ m := by
  intro G D₁ D₂ D₃ eK e₁ e₂ e₃ h1 h2 h3 hG hD1 hD2 hD3 Q X m hwp1 hgd2
  cases h1 with
  | let_ hop1 hk1 =>
    cases h2 with | let_ hop2 hk2 =>
    cases h3 with | let_ hop3 hk3 =>
    have heq1 := wg_opRel_eq hG hop1; have heq2 := wg_opRel_eq hG hop2
    have heq3 := wg_opRel_eq hG hop3
    dsimp only [wp] at hwp1 ⊢; dsimp only [wpGuard] at hgd2
    rw [← heq1] at hwp1; rw [← heq2] at hgd2; rw [← heq3]
    exact Op.wp_mono (fun r ⟨hw, hg⟩ => wp_and_wpGuard_aux hNe hAt hConj
      (hk1 r r) (hk2 r r) (hk3 r r) (wgDiagV_zip_append hG) hD1 hD2 hD3 hw hg)
      (wg_op_conj _ hwp1 hgd2)
  | roAddr _ _ | fnAddr _ _ | callInd _ _ _ => exact False.elim hwp1
  | stackalloc _ _ _ => cases h2 with | stackalloc _ _ _ => exact False.elim hgd2
  | load _ ha1 hk1 =>
    cases h2 with | load _ ha2 hk2 =>
    cases h3 with | load _ ha3 hk3 =>
    rcases hwp1 with ⟨v, hv, hkw1⟩
    rw [← wg_argRel_eq hG ha1] at hv
    have hgd' := hgd2 v (by rw [← wg_argRel_eq hG ha2]; exact hv)
    exact ⟨v, by rw [← wg_argRel_eq hG ha3]; exact hv,
      wp_and_wpGuard_aux hNe hAt hConj (hk1 v v) (hk2 v v) (hk3 v v)
        (wgDiagV_cons hG) hD1 hD2 hD3 hkw1 hgd'⟩
  | store hv1 ha1 hk1 =>
    cases h2 with | store hv2 ha2 hk2 =>
    cases h3 with | store hv3 ha3 hk3 =>
    rcases hwp1 with ⟨hok1, hkw1⟩
    have ha1e := wg_argRel_eq hG ha1; have ha2e := wg_argRel_eq hG ha2
    have ha3e := wg_argRel_eq hG ha3; have hv1e := wg_argRel_eq hG hv1
    have hv2e := wg_argRel_eq hG hv2; have hv3e := wg_argRel_eq hG hv3
    rw [← ha1e] at hok1; rw [← ha1e, ← hv1e] at hkw1
    dsimp only [wpGuard] at hgd2; rw [← ha2e, ← hv2e] at hgd2
    exact ⟨ha3e ▸ hok1, (by
      rw [← ha3e, ← hv3e]
      exact wp_and_wpGuard_aux hNe hAt hConj hk1 hk2 hk3 hG hD1 hD2 hD3 hkw1 hgd2)⟩
  | call f hargs1 hk1 =>
    cases h2 with | call _ hargs2 hk2 =>
    cases h3 with | call _ hargs3 hk3 =>
    rcases hwp1 with ⟨P₁, E₁, hG1, hP1, hE1⟩
    rcases hgd2 with ⟨hGt, hAll | ⟨P₂, hInfo, hP2⟩⟩
    · have hA1 := wg_trel_eq hG hargs1; have hA2 := wg_trel_eq hG hargs2
      have hA3 := wg_trel_eq hG hargs3
      rw [← hA1] at hG1; rw [← hA2] at hGt
      have hG2 := show Γ₂ f _ _ _ m P₁ E₁ from by
        by_cases hf : f = target
        · subst hf; exact hAt _ _ _ m P₁ E₁ hG1 (hGt rfl)
        · exact hNe f _ _ _ m P₁ E₁ hf hG1
      exact ⟨P₁, E₁, hA3 ▸ hG2, fun r m' hp1 =>
        wp_and_wpGuard_aux hNe hAt hConj (hk1 r r) (hk2 r r) (hk3 r r)
          (wgDiagV_zip_append hG) hD1 hD2 hD3 (hP1 r m' hp1) (hAll r m'), hE1⟩
    · have hA1 := wg_trel_eq hG hargs1; have hA2 := wg_trel_eq hG hargs2
      have hA3 := wg_trel_eq hG hargs3
      rw [← hA1] at hG1; rw [← hA2] at hGt hInfo
      exact ⟨fun r m' => P₁ r m' ∧ P₂ r m', E₁, hA3 ▸ hConj f _ _ _ m P₁ P₂ E₁ hGt hG1 hInfo,
        fun r m' ⟨hp1, hp2⟩ => wp_and_wpGuard_aux hNe hAt hConj (hk1 r r) (hk2 r r) (hk3 r r)
          (wgDiagV_zip_append hG) hD1 hD2 hD3 (hP1 r m' hp1) (hP2 r m' hp2), hE1⟩
  | callTable _ hidx1 hargs1 hk1 =>
    cases h2 with | callTable _ _ _ hk2 =>
    cases h3 with | callTable _ hidx3 hargs3 hk3 =>
    rcases hwp1 with ⟨f, hf, P₁, E₁, hG1, hP1, hE1⟩
    rcases hgd2 with ⟨hneT, hAll⟩
    have hfNe : f ≠ target := hneT f (List.mem_of_getElem? hf)
    have hi1 := wg_argRel_eq hG hidx1; have hi3 := wg_argRel_eq hG hidx3
    have hA1 := wg_trel_eq hG hargs1; have hA3 := wg_trel_eq hG hargs3
    exact ⟨f, by rw [← hi3, hi1]; exact hf, P₁, E₁,
      by rw [← hA3, hA1]; exact hNe f _ _ _ m P₁ E₁ hfNe hG1,
      fun r m' hp1 => wp_and_wpGuard_aux hNe hAt hConj (hk1 r r) (hk2 r r) (hk3 r r)
        (wgDiagV_zip_append hG) hD1 hD2 hD3 (hP1 r m' hp1) (hAll r m'), hE1⟩
  | jnz hc1 ht1 he1 =>
    cases h2 with | jnz hc2 ht2 he2 =>
    cases h3 with | jnz hc3 ht3 he3 =>
    have hc1e := wg_argRel_eq hG hc1; have hc2e := wg_argRel_eq hG hc2
    have hc3e := wg_argRel_eq hG hc3
    exact ⟨fun c => wp_and_wpGuard_aux hNe hAt hConj ht1 ht2 ht3 hG hD1 hD2 hD3
        (hwp1.1 (hc1e ▸ hc3e.symm ▸ c)) (hgd2.1 (hc2e ▸ hc3e.symm ▸ c)),
      fun c => wp_and_wpGuard_aux hNe hAt hConj he1 he2 he3 hG hD1 hD2 hD3
        (hwp1.2 (hc1e ▸ hc3e.symm ▸ c)) (hgd2.2 (hc2e ▸ hc3e.symm ▸ c))⟩
  | jump hj1 hargs1 =>
    cases h2 with | jump hj2 hargs2 =>
    cases h3 with | jump hj3 hargs3 =>
    have h1eq := hD1 _ hj1; have h2eq := hD2 _ hj2; have ⟨h3eq, hrel⟩ := hD3 _ hj3
    dsimp only at h1eq h2eq h3eq hrel; dsimp only [wp] at hwp1 ⊢; dsimp only [wpGuard] at hgd2
    rw [h1eq, ← wg_trel_eq hG hargs1] at hwp1; rw [h2eq, ← wg_trel_eq hG hargs2] at hgd2
    rw [← wg_trel_eq hG hargs3]; exact hrel _ m hwp1 hgd2
  | ret hvs1 =>
    cases h2 with | ret _ =>
    cases h3 with | ret hvs3 =>
    dsimp only [wp] at hwp1 ⊢; rw [← wg_trel_eq hG hvs1] at hwp1; rw [← wg_trel_eq hG hvs3]
    exact hwp1
  | exit _ hargs1 =>
    cases h2 with | exit _ _ =>
    cases h3 with | exit _ hargs3 =>
    dsimp only [wp] at hwp1 ⊢; rw [← wg_trel_eq hG hargs1] at hwp1; rw [← wg_trel_eq hG hargs3]
    exact hwp1
  | hlt => cases h3 with | hlt => exact hwp1
  | group hbs1 hk1 =>
    cases h2 with | group hbs2 hk2 =>
    cases h3 with | group hbs3 hk3 =>
    intro Js₃ hCl₃
    rcases hgd2 with ⟨Js₂, hHoare₂, hkGd₂⟩
    let Js₁ := wgWrapJs Js₂ Js₃
    let JsK := wgZipKey Js₁ Js₂ Js₃
    have hD1' := wgD1_zip hD1 Js₁ Js₂ Js₃
    have hD2' := wgD2_zip hD2 Js₁ Js₂ Js₃
    have hD3' := wgD3_zip hD3 Js₂ Js₃
    have hCl₁ : Closed Γ₁ Q X _ Js₁ :=
      wg_closed_wrap_aux hNe hAt hConj (hbs1 JsK Js₁) (hbs2 JsK Js₂) (hbs3 JsK Js₃)
        hG hD1' hD2' hD3' hHoare₂ hCl₃
    exact wp_and_wpGuard_aux hNe hAt hConj (hk1 JsK Js₁) (hk2 JsK Js₂) (hk3 JsK Js₃)
      hG hD1' hD2' hD3' (hwp1 Js₁ hCl₁) hkGd₂

private theorem wg_closed_wrap_aux {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ₁ Γ_info Γ₂ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost}
    (hNe : ∀ g a b xs m P E, g ≠ target → Γ₁ g a b xs m P E → Γ₂ g a b xs m P E)
    (hAt : ∀ a b xs m P E, Γ₁ target a b xs m P E →
      (∀ ha : a = as_t, G_call (ha ▸ xs) m) → Γ₂ target a b xs m P E)
    (hConj : ∀ g a b xs m P₁ P₂ E,
      (∀ _ : g = target, ∀ ha : a = as_t, G_call (ha ▸ xs) m) →
      Γ₁ g a b xs m P₁ E → Γ_info g a b xs m P₂ (fun _ _ _ _ => False) →
      Γ₂ g a b xs m (fun r m' => P₁ r m' ∧ P₂ r m') E) :
    ∀ {G : Ctx Val Val} {D₁ D₂ D₃ : Ctx WgCont3 Cont} {sig : List (List Ty)}
      {bsK : Blocks Val WgCont3 rs sig} {bs₁ bs₂ bs₃ : Blocks Val Cont rs sig}
      {Js₂ Js₃ : Tup Cont sig},
      WfB G D₁ bsK bs₁ → WfB G D₂ bsK bs₂ → WfB G D₃ bsK bs₃ →
      wgDiagV G → WgD1 D₁ → WgD2 D₂ → WgD3 D₃ →
      HoareGuard target as_t G_call Γ_info bs₂ Js₂ →
      Closed Γ₂ Q X bs₃ Js₃ → Closed Γ₁ Q X bs₁ (wgWrapJs Js₂ Js₃) := by
  intro G D₁ D₂ D₃ sig bsK bs₁ bs₂ bs₃ Js₂ Js₃ hb1 hb2 hb3 hG hD1 hD2 hD3 hHoare hCl3
  cases hb1 with
  | nil => trivial
  | cons h1' hbs1' =>
    cases hb2 with | cons h2' hbs2' =>
    cases hb3 with | cons h3' hbs3' =>
    exact ⟨fun xs m hwp hj2 => hCl3.1 xs m (wp_and_wpGuard_aux hNe hAt hConj
      (h1' xs xs) (h2' xs xs) (h3' xs xs) (wgDiagV_zip_append hG) hD1 hD2 hD3
      hwp (hHoare.1 xs m hj2)),
     wg_closed_wrap_aux hNe hAt hConj hbs1' hbs2' hbs3' hG hD1 hD2 hD3 hHoare.2 hCl3.2⟩
end

public section

/-- **Master Call-Guard Transfer (`wp_and_wpGuard_transfer`):**
transfers `Func.wp Γ₁ f xs m Q X` to `Func.wp Γ₂ f xs m Q X` whenever `wpGuard target as_t G Γ_info`
certifies that every reached call to `target` satisfies `G`. -/
theorem wp_and_wpGuard_transfer {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ₁ Γ_info Γ₂ : Env} {as rs : List Ty}
    {f : Func as rs} (hwf : f.Wf)
    (hNe : ∀ g a b xs m P E, g ≠ target → Γ₁ g a b xs m P E → Γ₂ g a b xs m P E)
    (hAt : ∀ a b xs m P E, Γ₁ target a b xs m P E →
      (∀ ha : a = as_t, G_call (ha ▸ xs) m) → Γ₂ target a b xs m P E)
    (hConj : ∀ g a b xs m P₁ P₂ E,
      (∀ _ : g = target, ∀ ha : a = as_t, G_call (ha ▸ xs) m) →
      Γ₁ g a b xs m P₁ E → Γ_info g a b xs m P₂ (fun _ _ _ _ => False) →
      Γ₂ g a b xs m (fun r m' => P₁ r m' ∧ P₂ r m') E)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hwp : Func.wp Γ₁ f xs m Q X)
    (hgd : wpGuard target as_t G_call Γ_info (f Val Cont xs) m) :
    Func.wp Γ₂ f xs m Q X :=
  wp_and_wpGuard_aux hNe hAt hConj
    (hwf Val Val WgCont3 Cont xs xs) (hwf Val Val WgCont3 Cont xs xs)
    (hwf Val Val WgCont3 Cont xs xs) (wgDiagV_zip_self xs)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hwp hgd

/-- Total-opcode predicate (`false` only on division/remainder/floating-point ops). -/
@[expose] def wgOpIsTotal {sig rs : List Ty} : OpCode sig rs → Bool
  | .udiv _ | .sdiv _ | .urem _ | .srem _
  | .fadd _ | .fsub _ | .fmul _ | .fdiv _ | .ffma _ | .fsqrt _
  | .fptoui _ _ | .fptosi _ _ | .fcvt _ _ | .vfcvt _ _ => false
  | _ => true

private theorem wg_opCode_wp_total {sig rs : List Ty} (code : OpCode sig rs)
    (htot : wgOpIsTotal code = true) (xs : Tup Val sig) (post : Tup Val rs → Prop)
    (h : ∀ r, post r) : code.wp xs post := by
  cases code <;> try subst_vars
  all_goals dsimp only [wgOpIsTotal, OpCode.wp] at htot ⊢
  all_goals first | exact Bool.noConfusion htot | exact h _

mutual
/-- Syntactic decidable check on `Expr (fun _ => Unit) (fun _ => Unit)` that `target` is never
called and every `OpCode` is total (zero `callInd`, zero `stackalloc`). -/
@[expose] def exprNoCallTotal (target : Sym) {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ op k => wgOpIsTotal op.code && exprNoCallTotal target (k (Tup.units _))
  | .roAddr _ _ | .fnAddr _ _ | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .load _ _ k => exprNoCallTotal target (k ())
  | .store _ _ k => exprNoCallTotal target k
  | .call f _ k _ => (f != target) && exprNoCallTotal target (k (Tup.units _))
  | .callTable tbl _ _ k =>
      tbl.targets.all (· != target) && exprNoCallTotal target (k (Tup.units _))
  | .callInd _ _ _ | .stackalloc _ _ _ _ => false
  | .jnz _ t e => exprNoCallTotal target t && exprNoCallTotal target e
  | .group bodies k =>
      blocksNoCallTotal target (bodies (Tup.units _)) &&
        exprNoCallTotal target (k (Tup.units _))

@[expose] def blocksNoCallTotal (target : Sym) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | [], .nil => true
  | _ :: _, .cons b bs => exprNoCallTotal target (b (Tup.units _)) && blocksNoCallTotal target bs
end

end

private def wgTrueJs : (sig : List (List Ty)) → Tup Cont sig
  | [] => ()
  | _ :: sig => (fun _ _ => True, wgTrueJs sig)

private theorem wgTrueJs_zip_D {D : Ctx (fun _ => Unit) Cont}
    (hD : ∀ p ∈ D, p.2.2 = fun _ _ => True) :
    ∀ s : List (List Ty), ∀ p ∈ Tup.zip (Tup.units s) (wgTrueJs s) ++ D,
      p.2.2 = fun _ _ => True
  | [] => hD
  | _ :: s => fun p hp =>
    (List.mem_cons.mp hp).elim (fun h => by subst h; rfl) (wgTrueJs_zip_D hD s p)

mutual
private theorem wpGuard_of_noCall_aux {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ D, p.2.2 = fun _ _ => True) → exprNoCallTotal target e₁ = true →
    ∀ m, wpGuard target as_t G_call Γ_info e₂ m := by
  intro hD hno m
  cases hwf with
  | let_ hop hk =>
    simp only [exprNoCallTotal, Bool.and_eq_true] at hno
    cases hop with
    | mk code _ =>
      dsimp only [wpGuard, Op.wp]
      exact wg_opCode_wp_total code hno.1 _ _ fun r =>
        wpGuard_of_noCall_aux (hk (Tup.units _) r) hD hno.2 m
  | roAddr _ _ | fnAddr _ _ | ret _ | exit _ _ | hlt => trivial
  | load _ _ hk =>
    simp only [exprNoCallTotal] at hno
    intro v _; exact wpGuard_of_noCall_aux (hk () v) hD hno m
  | store _ _ hk =>
    simp only [exprNoCallTotal] at hno
    exact wpGuard_of_noCall_aux hk hD hno _
  | call f _ hk =>
    simp only [exprNoCallTotal, Bool.and_eq_true, bne_iff_ne] at hno
    exact ⟨fun hf => absurd hf hno.1, Or.inl fun r m' =>
      wpGuard_of_noCall_aux (hk (Tup.units _) r) hD hno.2 m'⟩
  | callTable tbl _ _ hk =>
    simp only [exprNoCallTotal, Bool.and_eq_true] at hno
    exact ⟨fun f hf => bne_iff_ne.mp (List.all_eq_true.mp hno.1 f hf),
      fun r m' => wpGuard_of_noCall_aux (hk (Tup.units _) r) hD hno.2 m'⟩
  | callInd _ _ _ | stackalloc _ _ _ => simp [exprNoCallTotal] at hno
  | jnz _ ht he =>
    simp only [exprNoCallTotal, Bool.and_eq_true] at hno
    exact ⟨fun _ => wpGuard_of_noCall_aux ht hD hno.1 m,
      fun _ => wpGuard_of_noCall_aux he hD hno.2 m⟩
  | jump hj _ =>
    have hEq := hD _ hj; dsimp only at hEq; dsimp only [wpGuard]; rw [hEq]; trivial
  | group hbs hk =>
    rename_i sig _ _ _ _
    simp only [exprNoCallTotal, Bool.and_eq_true] at hno
    have hD' := wgTrueJs_zip_D hD sig
    exact ⟨wgTrueJs sig,
      hoareGuard_of_noCall_aux (hbs (Tup.units sig) (wgTrueJs sig)) hD' hno.1,
      wpGuard_of_noCall_aux (hk (Tup.units sig) (wgTrueJs sig)) hD' hno.2 m⟩

private theorem hoareGuard_of_noCall_aux {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {sig : List (List Ty)}
    {bs₁ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} {bs₂ : Blocks Val Cont rs sig}
    (hwf : WfB G D bs₁ bs₂) :
    (∀ p ∈ D, p.2.2 = fun _ _ => True) → blocksNoCallTotal target bs₁ = true →
    HoareGuard target as_t G_call Γ_info bs₂ (wgTrueJs sig) := by
  intro hD hno
  cases hwf with
  | nil => trivial
  | cons hb hbs =>
    simp only [blocksNoCallTotal, Bool.and_eq_true] at hno
    exact ⟨fun xs m _ => wpGuard_of_noCall_aux (hb (Tup.units _) xs) hD hno.1 m,
      hoareGuard_of_noCall_aux hbs hD hno.2⟩
end

public section

/-- Close ANY branch `e` (even with loops or calls) that never syntactically calls `target` in
1 line (`exprNoCallTotal target e₁ = true`)! -/
theorem wpGuard_of_noCall {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) (hD : ∀ p ∈ D, p.2.2 = fun _ _ => True)
    (hno : exprNoCallTotal target e₁ = true) (m : Mem 64) :
    wpGuard target as_t G_call Γ_info e₂ m :=
  wpGuard_of_noCall_aux hwf hD hno m

/-- Direct `wpGuard_of_noCall` corollary when `D = []` (no enclosing labels). -/
theorem wpGuard_of_noCall_nil {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val}
    {e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G [] e₁ e₂) (hno : exprNoCallTotal target e₁ = true) (m : Mem 64) :
    wpGuard target as_t G_call Γ_info e₂ m :=
  wpGuard_of_noCall hwf (fun _ h => nomatch h) hno m

end

#assert_std3 lk_dec_obj_v2NoMd_wp
#assert_std3 lkDecObjNoMd_1_wp
#assert_std3 lkDecObjNoMd_2_wp
#assert_std3 lkDecObjNoMd_3_wp
#assert_std3 lkDecObjNoMd_4_wp
#assert_std3 lkDecObjNoMd_5_wp
#assert_std3 wpGuard
#assert_std3 HoareGuard
#assert_std3 wp_and_wpGuard_transfer
#assert_std3 wgOpIsTotal
#assert_std3 exprNoCallTotal
#assert_std3 blocksNoCallTotal
#assert_std3 wpGuard_of_noCall
#assert_std3 wpGuard_of_noCall_nil

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpDec
