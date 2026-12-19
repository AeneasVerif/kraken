/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Reachability-Preserving `lk_dec` & `lk_cinfo_mk_defn` (`SingleFile/UnivDeclStepTotalSafeDec`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` reachability-preservation helpers over `lkDecodeModel.inv`:
1. `LkDecodePreservesReach`: `LkDecodePreservesOn` +
   `LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q))`,
   preserving ALL borrowed C0 child pointers of `declPtr` across every step!
2. `lkDecReachSpec` + `lk_dec_reach_wp` + `sfCanonΓL1_has_dec_reach` (discharging real compiled
   `lk_dec.body` directly via `lk_dec_disj_wp` with `LkHeapLeOn` on all root-reachable objects!).
3. `lkCinfoMkDefnReachSpec` + `sfCanonΓL1_has_cinfo_mk_defn_reach` (discharging real compiled
   `lk_cinfo_mk_defn.body` with `LkHeapLeOn` on both OOM rollback and fresh allocation!). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsLeanObjDecOom
open Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec
open Kernel FullWpCanon FullWpEmbed FullWpDecode FullWpBadHdr FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpDec UnivDecodeBridgeWpDec2 UnivDecodeBridgeWpSpecs UnivDecodeBridgeWpEnv
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeDec leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq_dec {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem lkDecodeBridgeExtraFns_len_dec : lkDecodeBridgeExtraFns.length = 141 := by
  t_kernel_rfl

private theorem lkDecodeBridgeExtraSpecs_len_dec : lkDecodeBridgeExtraSpecs.length = 141 := by
  t_kernel_rfl

private theorem sfCanonΓL1_has_db_extra_dec (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(lkDecodeBridgeExtraFns_len_dec.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(lkDecodeBridgeExtraSpecs_len_dec.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (lkDecodeBridgeExtraFns_len_dec.symm ▸ hk0)))
    hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _
        (hspec ▸ List.getElem_mem (lkDecodeBridgeExtraSpecs_len_dec.symm ▸ hk0)))
      rfl xs m Q X hs)

private theorem lkCoreDecl_sub_rtCoreEnv_dec {fs1 fs2 : List Fn}
    (h1 : List.Sublist fs1 lkCoreFullMod.fns) (h2 : List.Sublist fs2 lkDecl_fns) :
    List.Sublist (fs1 ++ fs2) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (h1.append h2).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))))

private theorem not_reach_of_no_root_no_inEdge_dec {rest : Bag} {H0 Hc : LkHeapMap}
    {addrsC : List (BitVec 64)} {c : BitVec 64}
    (hdom : ∀ q, (∃ o, Hc q = some o) ↔ q ∈ addrsC)
    (hle : LkHeapLeOn (HeapReach H0 (fun r => 0 < rest r)) H0 Hc)
    (hrest0 : rest c = 0) (hir0 : internalRefsAux Hc c addrsC = 0) :
    ¬ HeapReach H0 (fun r => 0 < rest r) c := by
  intro hreach
  cases hreach with
  | root hr => omega
  | @step u v hu hstep =>
    rcases hstep with ⟨tag, objs, sc, ⟨_, _, ⟨ou, hou, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨elems, ⟨_, _, ⟨ou, _, hou, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · obtain ⟨ou', hou', hp', _, _, _⟩ := hle u ou hu hou
      have hpos := internalRefsAux_pos_of_child ((hdom u).mp ⟨ou', hou'⟩) hou'
        (by rw [hp', hpay]; exact hmem)
      omega
    · cases hp
    · obtain ⟨ou', hou', hp', _, _, _⟩ := hle u ou hu hou
      have hpos := internalRefsAux_pos_of_child ((hdom u).mp ⟨ou', hou'⟩) hou'
        (by rw [hp', hpay]; exact hmem)
      omega
    · cases hp

private theorem lkDecode_decChildOom_preserves_dec {rest : Bag} {H0 Hc Hqc : LkHeapMap}
    {Qc remCh : List (BitVec 64)} {c : BitVec 64} {budget : Nat}
    (hinv : LkDecodeDropInv rest H0 Hc Qc Hqc (c :: remCh) budget) :
    LkDecChildOomPost Hc Hqc LkPersistMap.empty Qc c
      (fun H1 Q1 Hq1 => LkDecodeDropInv rest H0 H1 Q1 Hq1 remCh budget) := by
  rcases hinv with ⟨addrsC, hnd, hqnd, hbud, hdom, hdomQ, hdisj, hwf, hle, hrl, hnoD,
    hremL, hqL, hrc⟩
  unfold LkDecChildOomPost
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip]
    refine ⟨addrsC, hnd, hqnd, hbud, hdom, hdomQ, hdisj, hwf, hle, hrl, hnoD,
      fun x hx => hremL x (List.mem_cons_of_mem c hx), hqL, fun q o ho => ?_⟩
    have hqc : c ≠ q := fun heq => by
      subst heq; have := hwf c o ho
      rcases hskip with rfl | hsc
      · exact this.1 rfl
      · rw [hsc] at this; cases this.2
    have hcnt : countPtr q (c :: remCh) = countPtr q remCh := by simp [countPtr, hqc]
    rw [← hcnt]; exact hrc q o ho
  · rw [ite_eq_right hskip]; simp only [LkPersistMap.empty]
    have hcL := hremL c List.mem_cons_self
    rcases hcL with rfl | hsc | ⟨ec, hHc⟩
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
        not_reach_of_no_root_no_inEdge_dec hdom hle hrest_c hir_c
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
        refine ⟨addrsC.erase c, List.Nodup.erase c hnd, hqnd', by simp; omega,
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
          fun q o hq => ?_⟩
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
        have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by simp [countPtr, Ne.symm hqc]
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
        refine ⟨addrsC, hnd, hqnd, hbud,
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
          fun q o hq => ?_⟩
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
      refine ⟨addrsC, hnd, hqnd, hbud,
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
        fun q o hq => ?_⟩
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

private theorem lkDecode_decChildrenOom_preserves_dec {rest : Bag} {H0 : LkHeapMap} {budget : Nat} :
    ∀ {cs : List (BitVec 64)} {Hc Hqc : LkHeapMap} {Qc : List (BitVec 64)},
      LkDecodeDropInv rest H0 Hc Qc Hqc cs budget →
      LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc cs
        (fun H1 Q1 Hq1 => LkDecodeDropInv rest H0 H1 Q1 Hq1 [] budget)
  | [], _, _, _, hinv => hinv
  | _ :: _, _, _, _, hinv =>
    lkDecChildOomPost_mono (lkDecode_decChildOom_preserves_dec hinv)
      fun _ _ _ h1 => lkDecode_decChildrenOom_preserves_dec h1

private theorem lkDecode_worklistDrop_ok_dec {rest : Bag} {H0 : LkHeapMap} :
    ∀ (k : Nat) (cur : BitVec 64) (o_cur : LkHeapObj) (Hc Hqc : LkHeapMap) (Qc : List (BitVec 64)),
      LkDecodeDropInv rest H0 Hc Qc Hqc o_cur.pay.children k →
      LkWorklistDropOomSafe LkPersistMap.empty (LkDecodeDropPost rest H0) k cur o_cur Hc Qc Hqc
  | 0, _, o_cur, Hc, Hqc, Qc, hinv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (lkDecode_decChildrenOom_preserves_dec hinv)
      fun H1 Q1 Hq1 h1 => ?_
    rcases h1 with ⟨addrs1, hnd1, hqnd1, hbud1, hdom1, hdomQ1, _, _, hle1, hrl1, hnoD1, _, _, hrc1⟩
    have hqNil : Q1 = [] := List.length_eq_zero_iff.mp (by omega); subst hqNil
    have hqEmp : Hq1 = LkHeapMap.empty := by
      funext q; cases hq : Hq1 q with
      | none => rfl
      | some o => exact False.elim (by simpa using (hdomQ1 q).mp ⟨o, hq⟩)
    subst hqEmp
    refine ⟨rfl, rfl, hle1, hrl1, hnoD1, fun addrs' hnd' hdom' q o ho => ?_⟩
    have hperm := internalRefsAux_perm (H := H1) (p := q) hnd' hnd1
      (fun x => (hdom' x).symm.trans (hdom1 x))
    rw [hperm]; simpa [countPtr, internalRefsAux] using hrc1 q o ho
  | k + 1, _, o_cur, Hc, Hqc, Qc, hinv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (lkDecode_decChildrenOom_preserves_dec hinv)
      fun H1 Q1 Hq1 h1 => ?_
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
      left; refine ⟨rfl, rfl, hle1, hrl1, hnoD1, fun addrs' hnd' hdom' q o ho => ?_⟩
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
      refine lkDecode_worklistDrop_ok_dec k nxt o_nxt H1 (Hq1.erase nxt) revTail.reverse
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
         hwf1, hle1, hrl1, hnoD1, fun c hc => hqL1 nxt o_nxt hHq1_nxt c hc,
         fun q o hq c hc => by
           by_cases hqn : q = nxt
           · subst hqn; simp [LkHeapMap.erase] at hq
           · rw [lkHeapMap_erase_ne _ hqn] at hq; exact hqL1 q o hq c hc,
         fun q o hq => ?_⟩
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

private theorem lkDecodeZone_unpack_dec {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ F) m) :
    ∃ w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive, (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp hm
  exact ⟨w, sep_iff.mpr ⟨m1, m2, hu, hd, hw, hF⟩⟩

public section

/-! ## 1. `LkDecodePreservesReach` & Reachability Monotonicity -/

theorem lkHeapLeOn_reach_mono {H1 H2 : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H1 R) H1 H2) :
    ∀ {q : BitVec 64}, HeapReach H1 R q → HeapReach H2 R q := by
  intro q hq
  induction hq with
  | root hr => exact TwoZoneReach.root hr
  | step hR hstep ih =>
    refine TwoZoneReach.step ih ?_
    rcases hstep with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, harr, hmem⟩
    · exact Or.inl ⟨tag, objs, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hR hc, hmem⟩
    · refine Or.inr ⟨elems, ?_, hmem⟩
      rcases harr with ⟨h1, h2, ⟨o, ac, ho, hlen, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
      · obtain ⟨o', ho', hp', ht', _, _⟩ := hle _ o hR ho
        exact ⟨h1, h2, Or.inl ⟨o', ac, ho', (congrArg BitVec.toNat ht').trans hlen, hp'.trans hpay⟩⟩
      · cases hp

theorem lkHeapLeOn_reach_trans {H1 H2 H3 : LkHeapMap} {R : BitVec 64 → Prop}
    (h12 : LkHeapLeOn (HeapReach H1 R) H1 H2) (h23 : LkHeapLeOn (HeapReach H2 R) H2 H3) :
    LkHeapLeOn (HeapReach H1 R) H1 H3 := by
  intro p o hp ho
  obtain ⟨o2, ho2, hpay12, ht12, ho12, hcs12⟩ := h12 p o hp ho
  obtain ⟨o3, ho3, hpay23, ht23, ho23, hcs23⟩ := h23 p o2 (lkHeapLeOn_reach_mono h12 hp) ho2
  exact ⟨o3, ho3, hpay23.trans hpay12, ht23.trans ht12, ho23.trans ho12, hcs23.trans hcs12⟩

theorem heapReach_mono_roots {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ q, R1 q → R2 q) {p : BitVec 64} (hp : HeapReach H R1 p) :
    HeapReach H R2 p := by
  induction hp with
  | root hr => exact TwoZoneReach.root (hsub _ hr)
  | step _ hstep ih => exact TwoZoneReach.step ih hstep

@[expose] def LkDecodePreservesReach (st st' : DecodeSt) (roots : Bag)
    (KeepRaw : BitVec 64 → Prop) : Prop :=
  LkDecodePreservesOn st st' roots KeepRaw ∧
  LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1

theorem LkDecodePreservesReach.refl (st : DecodeSt) (roots : Bag)
    (KeepRaw : BitVec 64 → Prop) : LkDecodePreservesReach st st roots KeepRaw :=
  ⟨LkDecodePreservesOn.refl st roots KeepRaw, LkHeapLeOn.refl _ st.1⟩

theorem LkDecodePreservesReach.trans {st1 st2 st3 : DecodeSt} {roots : Bag}
    {KeepRaw : BitVec 64 → Prop}
    (h12 : LkDecodePreservesReach st1 st2 roots KeepRaw)
    (h23 : LkDecodePreservesReach st2 st3 roots KeepRaw) :
    LkDecodePreservesReach st1 st3 roots KeepRaw :=
  ⟨h12.1.trans h23.1, lkHeapLeOn_reach_trans h12.2 h23.2⟩

theorem LkDecodePreservesReach.mono {st st' : DecodeSt} {r1 r2 : Bag} {K1 K2 : BitVec 64 → Prop}
    (h : LkDecodePreservesReach st st' r2 K2)
    (hr : ∀ q, 0 < r1 q → 0 < r2 q) (hK : ∀ q, K1 q → K2 q) :
    LkDecodePreservesReach st st' r1 K1 :=
  ⟨h.1.mono hr hK, fun p o hp ho => h.2 p o (heapReach_mono_roots hr hp) ho⟩

/-! ## 2. Reachability-Preserving `lk_dec` (`lkDecReachSpec`) -/

@[expose] def lkDecReachSpec : Spec [i64, i64] [i32] :=
  fun (rt, o, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
      (lkDecodeModel.inv rt st (bagAdd (bagSingle o) rest) ⋆ R) m ∧
      ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' →
        Q (rc, ()) m'

theorem lkDecReachSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkDecReachSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkDecReachSpec xs m Q2 X2 := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, R, hm, hk⟩ hi
  exact ⟨st, rest, R, hm, fun rc st' ex m' hp hle hm' => hi _ _ (hk rc st' ex m' hp hle hm')⟩

theorem lk_dec_reach_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenDisjSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecReachSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  rintro ⟨rt, o, ⟨⟩⟩ m Qpost X ⟨⟨H, raw⟩, rest, R, hm, hk⟩
  dsimp only [lkDecodeModel] at hm
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  have hmCore : (LkDecodeZoneCoreInv rt H LkHeapMap.empty [] raw 0 AllocMap.empty ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, hwmem⟩, hR⟩
  apply lk_dec_disj_wp Γ hDropChildren hFree (rt, o, ()) m Qpost X
  refine ⟨H, raw, R, hmCore, ?_⟩
  have hoL := hrl o (bagAdd_pos_left (bagSingle_pos o))
  rcases hoL with rfl | hsc | ⟨eo, hHo⟩
  · left
    refine ⟨Or.inl rfl, fun m' hm' => ?_⟩
    have hEq : H.decSharedAt 0#64 = H := by
      unfold LkHeapMap.decSharedAt
      cases h0 : H 0#64 with
      | none => rfl
      | some o0 => exact absurd rfl (w.objWf 0#64 o0 (Or.inl h0)).1
    rw [hEq] at hm'
    obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack_dec hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _)
      (LkHeapLeOn.refl _ H) ?_
    rw [bagAdd_empty_left]
    refine sep_mono (fun _ hx => ⟨w', fun q hq => hrl q (bagAdd_pos_right hq), hnd,
      fun q obj hq => ?_, hx⟩) hmW'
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
    obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack_dec hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _)
      (LkHeapLeOn.refl _ H) ?_
    rw [bagAdd_empty_left]
    refine sep_mono (fun _ hx => ⟨w', fun q hq => hrl q (bagAdd_pos_right hq), hnd,
      fun q obj hq => ?_, hx⟩) hmW'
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
        not_reach_of_no_root_no_inEdge_dec w.domH (LkHeapLeOn.refl _ H) hrest_o hir_o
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
      refine ⟨eo, (w.addrs.erase o).length, LkDecodeDropPost rest H, hHo, hlast,
        lkDecode_worklistDrop_ok_dec _ o eo (H.erase o) LkHeapMap.empty [] hDrop0,
        fun H' m' ⟨hle', hrl', hnoD', hrc'⟩ hm' => ?_⟩
      obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack_dec hm'
      refine hk 1#32 (H', raw) bagEmpty m'
        ⟨fun q v hq hd =>
            lkDecodeDenNz_mono_on hle' (heapClosed_reach H _) (TwoZoneReach.root hq) hd,
         fun _ _ _ h => h⟩ hle' ?_
      rw [bagAdd_empty_left]
      exact sep_mono (fun _ hx => ⟨w', hrl', hnoD', hrc' w'.addrs w'.nd w'.domH, hx⟩) hmW'
    · left
      refine ⟨Or.inr (Or.inr ⟨eo, hHo, Bool.eq_false_iff.mpr hlast⟩), fun m' hm' => ?_⟩
      let H' := H.decSharedAt o
      have hle' : H ⊆_heap H' := lkHeapLe_of_decSharedAt H o
      obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack_dec hm'
      refine hk 0#32 (H', raw) bagEmpty m'
        ⟨fun q v _ hd => lkDecodeDenNz_mono hle' hd, fun _ _ _ h => h⟩
        (fun p obj _ hp => hle' p obj trivial hp) ?_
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
      refine sep_mono (fun _ hx => ⟨w', fun r hr => hlive' r (hrl r (bagAdd_pos_right hr)),
        fun q obj hq c hc => by
          dsimp only [H'] at hq; rw [hH'Eq] at hq; by_cases hqo : q = o
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
            exact hlive' c (hnd o eo hHo c hc)
          · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hlive' c (hnd q obj hq c hc),
        fun q obj hq => ?_, hx⟩) hmW'
      dsimp only at hq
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

theorem sfCanonΓL1_has_dec_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecReachSpec := by
  have hDrop : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" lkDropChildrenDisjSpec :=
    sfCanonΓL1_has_db_extra_dec ro hnd 7 (by decide) lk_drop_children rfl (by t_kernel_rfl) rfl
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hSubM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_dec (·.name == "c0_mheap_free") rfl
  have hO : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_dec (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") rfl
  have hCore : List.Sublist [c0_mheap_free, lk_drop_children, lk_dec] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hSubM hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_drop_children]) (f := lk_dec)
    (by simpa using lkCoreDecl_sub_rtCoreEnv_dec hCore (List.nil_sublist _))
    (by t_kernel_rfl) lk_dec_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_dec_reach_wp _ hDrop hFr xs m Q _ hs)

/-! ## 3. Reachability-Preserving `lk_cinfo_mk_defn` (`lkCinfoMkDefnReachSpec`) -/

@[expose] def lkCinfoMkDefnReachSpec : Spec [i64, i64] [i64] :=
  fun (rt, v, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (dv : LkDefinitionVal) (R : Mem 64 → Prop),
      lkDecodeModel.den st v (.defnVal dv) ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle v) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest →
        (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res (.cinfo (.defnInfo dv)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lkCinfoMkDefnReachSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkCinfoMkDefnReachSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkCinfoMkDefnReachSpec xs m Q2 X2 := by
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, dv, R, hv, hm, hoom, hok⟩ hi
  exact ⟨st, rest, dv, R, hv, hm,
    fun st' ex m' hp hle hm' => hi _ _ (hoom st' ex m' hp hle hm'),
    fun res st' m' hr hp hle hd hm' => hi _ _ (hok res st' m' hr hp hle hd hm')⟩

private theorem lkCinfoMkTagDefnReachSpec_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ (rt v : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      lkCinfoMkDefnReachSpec (rt, v, ()) m Q X →
      Func.wp Γ lk_cinfo_mk_tag.body (rt, 1#32, v, ()) m Q X := by
  rintro rt v m Q X ⟨⟨H, raw⟩, rest, dv, R, hval, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  dsimp [lk_cinfo_mk_tag]; unfold Func.wp lk_cinfo_mk_tag_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
      fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
        ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
    · have hinv1 : (lkDecodeModel.inv rt (H, raw) (bagAdd (bagSingle v) rest) ⋆ R) m1 :=
        sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩)
          (by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
        exact ⟨(H, raw), rest, R, hinv1, fun _ st' ex' m' hp hle hm' => by
          have hq := hoom st' ex' m' hp hle hm'
          clear hoom hok; sym => fsteps⟩
    · let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
      change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
        region (p + 16#64) (cap - 16) ⋆ _) m1 at hm1
      simp only [array64, sep_emp] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by
            simp only [show (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = 0#64 from rfl,
              BitVec.add_zero]; framecalc using hm1, fun m2 hm2 => ?_⟩
        simp only [show (BitVec.setWidth 64 (0 : BitVec 32) <<< 3) = 0#64 from rfl,
          BitVec.add_zero] at hm2
        have hrlC : ∀ q, 0 < bagAdd (bagOfPtrList [v]) rest q → LkDecodeLiveAt H q := by
          have hb : bagOfPtrList [v] = bagSingle v := by
            funext q; simp [bagOfPtrList, bagAdd, bagSingle, bagEmpty]
          rw [hb]; exact hrl
        have hrcC : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList [v]) rest) := by
          have hb : bagOfPtrList [v] = bagSingle v := by
            funext q; simp [bagOfPtrList, bagAdd, bagSingle, bagEmpty]
          rw [hb]; exact hrc
        have hres := lkDecodeInv_alloc_ctor (consumed := [v]) (objs := [v]) (sc := [])
          (tag := 1) (cap := cap) w hrlC hnd hrcC (by unfold lkMaxCtorTag; decide)
          (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
          hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
          (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hval.2) (by
            have hm2' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
              lkRtMetaMem rt rm' ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 0) ⋆
              array64 (p + 8#64) [v] ⋆ bytes (p + 16#64) [] ⋆
              region (p + 16#64) (cap - 16) ⋆ lkHeapObjsMem H w.addrs ⋆
              lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m2 := by
              simp only [array64, sep_emp, bytes_nil]; framecalc using hm2
            exact hm2')
        let H' : LkHeapMap := LkHeapMap.insert H p
          { hdr := lkMkCtorHdr 1 1 0, cap := cap, pay := .ctor [v] [] }
        have hpr : lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest :=
          ⟨fun _ _ _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
        have hden : lkDecodeModel.den (H', raw) p (.cinfo (.defnInfo dv)) :=
          ⟨hp_ne, v, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hval).2⟩
        have hq := hok p (H', raw) m2 hp_ne hpr hres.2.1 hden hres.2.2.2
        clear hok hoom; sym => fsteps

theorem sfCanonΓL1_has_cinfo_mk_defn_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_defn" lkCinfoMkDefnReachSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns :=
    list_sublist_of_filter_eq_dec (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set") rfl
  have hCore : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  let S_tag : Spec [i64, i32, i64] [i64] :=
    fun (rt, tag, v, ()) m Q _ => tag = 1#32 ∧ lkCinfoMkDefnReachSpec (rt, v, ()) m Q
      (fun _ _ _ _ => False)
  have hDecl1 : List.Sublist [lk_cinfo_mk_tag] lkDecl_fns :=
    list_sublist_of_filter_eq_dec (·.name == "lk_cinfo_mk_tag") rfl
  have hTag : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" S_tag :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
      (f := lk_cinfo_mk_tag)
      (by simpa [List.append_assoc] using lkCoreDecl_sub_rtCoreEnv_dec hCore hDecl1)
      (by t_kernel_rfl) lk_cinfo_mk_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, h2⟩) (by
        rintro ⟨rt, tag, v, ⟨⟩⟩ m Q ⟨ht, hs⟩; subst ht
        exact lkCinfoMkTagDefnReachSpec_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
          (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_ctor_set ro hnd) rt v m Q _ hs)
  have hDecl : List.Sublist [lk_cinfo_mk_tag, lk_cinfo_mk_defn] lkDecl_fns :=
    list_sublist_of_filter_eq_dec (fun f =>
      f.name == "lk_cinfo_mk_tag" || f.name == "lk_cinfo_mk_defn") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_defn)
    (by simpa using lkCoreDecl_sub_rtCoreEnv_dec (List.nil_sublist _) hDecl)
    (by t_kernel_rfl) lk_cinfo_mk_defn_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (by
      rintro ⟨rt, v, ⟨⟩⟩ m Q hs
      dsimp [lk_cinfo_mk_defn]; unfold Func.wp lk_cinfo_mk_defn_body
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]; exact ⟨rfl, hs⟩)

/-! ## 3b. `st'.1 = st.1`-Preserving `c0_mheap_malloc` & `c0_mheap_free` on `lkDecodeModel.inv` -/

theorem lkDecodeInv_mheap_malloc_eqH {rt sz : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (_hpos : 0 < sz.toNat)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m)
    (hoom : ∀ (st' : DecodeSt) (m' : Mem 64),
      st'.1 = st.1 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' roots ⋆ R) m' → Q (0#64, ()) m')
    (hok : ∀ (p : BitVec 64) (st' : DecodeSt) (cap : Nat) (m' : Mem 64),
      p ≠ 0#64 → st'.1 = st.1 → lkDecodeModel.PreservesRoots st st' roots →
      lkDecodeModel.rawLive st' p sz.toNat cap →
      (∀ q szq tokq, lkDecodeModel.rawLive st q szq tokq → q ≠ p) →
      (lkDecodeModel.inv rt st' roots ⋆ region p sz.toNat ⋆
        lkDecodeModel.rawSlack p sz.toNat cap ⋆ R) m' → Q (p, ()) m') :
    c0MheapMallocSpec (rt, sz, ()) m Q X := by
  rcases st with ⟨H, raw⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only [c0MheapMallocSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hsz_le, _, hcap16, _, hp_fit, hp_none, hm'⟩
  · refine hoom (H, raw) m' rfl (DecodeModel.PreservesRoots.refl _ _) ?_
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hp_notA : p ∉ w.addrs := fun h => by
      have ⟨_, h1⟩ := (w.domH p).mpr h; have := (w.objWf p _ (Or.inl h1)).2.2.2.2.1
      rw [hp_none] at this; nomatch this
    have hp_H_none : H p = none := by
      cases hHp : H p with
      | none => rfl
      | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_notA
    have hp_raw_none : raw p = none := by
      cases hr : raw p with
      | none => rfl
      | some c => have := w.rawInLive p c hr; rw [hp_none] at this; nomatch this
    have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
      subst heq; have := (w.capPos hpos).2.1; rw [hp_none] at this; nomatch this
    have hp_notMpz : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
      have := ((w.objWf q o hqo).2.2.2.2.2.2.2 p lc hmb).2.2; rw [hp_none] at this; nomatch this
    let raw' : RawMap := AllocMap.insert raw p cap
    let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
      { w with
        regs := regs', live := AllocMap.insert w.live p cap,
        capPos := fun hp =>
          have ⟨a, b, c, d, e⟩ := w.capPos hp
          ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
        rawInLive := fun q c hqc => by
          dsimp only [raw'] at hqc; by_cases hqp : q = p
          · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
            exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
        popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
        rawDisj := fun q c hqc => by
          dsimp only [raw'] at hqc; by_cases hqp : q = p
          · subst hqp; exact ⟨hp_H_none, rfl, hp_neDS, hp_notMpz⟩
          · rw [AllocMap.insert_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
        rawDisjPop := fun _ _ _ => rfl,
        objWf := fun q o hqo => by
          have hwf := w.objWf q o hqo
          have hqp : q ≠ p := fun heq => by
            subst heq; rcases hqo with h1 | h2
            · exact hp_notA ((w.domH q).mp ⟨o, h1⟩)
            · simp [LkHeapMap.empty] at h2
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
            by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
          have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
          have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
          exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩,
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [raw', AllocMap.insert_self]
          · simp only [raw', AllocMap.insert_ne _ hqp, w.liveDom q] }
    have hsp : region p cap =
        (region p sz.toNat ⋆ region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat)) :=
      (region_merge_eq (by omega : sz.toNat + (cap - sz.toNat) = cap) (by omega)).symm
    rw [hsp] at hm'
    have hpack : (lkDecodeInv rt (H, raw') roots ⋆ region p sz.toNat ⋆
        lkDecodeRawSlack p sz.toNat cap ⋆ R) m' := by
      have hm1' : (w'.mem ⋆ (region p sz.toNat ⋆ lkDecodeRawSlack p sz.toNat cap ⋆ R)) m' := by
        dsimp only [LkDecodeZoneData.mem, w', lkDecodeRawSlack]; framecalc using hm'
      have hpack0 : (lkDecodeInv rt (H, raw') roots ⋆
          (region p sz.toNat ⋆ lkDecodeRawSlack p sz.toNat cap ⋆ R)) m' :=
        sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hm1'
      framecalc using hpack0
    refine hok p (H, raw') cap m' hp_ne rfl ⟨fun _ _ _ h => h, fun q szq tk hq => ?_⟩
      ⟨AllocMap.insert_self _ _ _, hp_ne, hsz_le, hcap16, hp_fit⟩
      (fun q szq tk hq heq => by
        dsimp only [lkDecodeModel, lkDecodeRawLive] at hq
        subst heq; rw [hp_raw_none] at hq; cases hq.1)
      hpack
    dsimp only [lkDecodeModel, lkDecodeRawLive] at hq ⊢
    have hqne : q ≠ p := fun heq => by subst heq; rw [hp_raw_none] at hq; cases hq.1
    exact ⟨by dsimp only [raw']; rw [AllocMap.insert_ne _ hqne]; exact hq.1, hq.2⟩

theorem lkDecodeInv_mheap_free_eqH {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {sz cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hlive : lkDecodeModel.rawLive st p sz cap)
    (hm : (lkDecodeModel.inv rt st roots ⋆ region p sz ⋆
      lkDecodeModel.rawSlack p sz cap ⋆ R) m)
    (hk : ∀ (st' : DecodeSt) (m' : Mem 64),
      st'.1 = st.1 → lkDecodeModel.PreservesRootsExcept st st' roots p →
      (lkDecodeModel.inv rt st' roots ⋆ R) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q X := by
  rcases st with ⟨H, raw⟩
  dsimp only [lkDecodeModel, lkDecodeRawLive] at hlive hm
  rcases hlive with ⟨hrawp, hp_ne, hsz_le, hcap16, hp_fit⟩
  have hm0 : (lkDecodeInv rt (H, raw) roots ⋆ (region p sz ⋆ lkDecodeRawSlack p sz cap ⋆ R)) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm0
  dsimp only at w hrl hnd hrc hwmem
  have hlive_p : w.live p = some cap := w.rawInLive p cap hrawp
  have ⟨hp_H, _, hp_neDS, hp_notMpz⟩ := w.rawDisj p cap hrawp
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨o, ho⟩ := (w.domH p).mpr h; rw [hp_H] at ho; cases ho
  have hmReg : (region p cap ⋆ R) m2 := by
    have hmrg := region_merge_eq (a := p) (n1 := sz) (n2 := cap - sz) (n := cap)
      (by omega) (by omega)
    dsimp only [lkDecodeRawSlack] at hR; rw [← hmrg]; framecalc using hR
  dsimp only [c0MheapFreeSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, ?_⟩
  rw [ite_eq_right hp_ne]
  refine ⟨cap, hlive_p, by
    have hcomb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
        (region p cap ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hmReg⟩
    framecalc using hcomb, fun regs' m' _ hm' => ?_⟩
  let raw' : RawMap := AllocMap.erase raw p
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := regs', live := AllocMap.erase w.live p,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc; by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc; by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · rw [hp_H] at h1; cases h1
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
          rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨r, o, lc, hro, hmb⟩
          · exact hp_notA h1
          · cases h2
          · exact hp_neDS hp h3
          · dsimp only [raw'] at h4; simp [AllocMap.erase] at h4
          · simp [AllocMap.empty] at h5
          · exact hp_notMpz r o lc hro hmb
        · simp only [raw', AllocMap.erase_ne _ hqp, w.liveDom q] }
  refine hk (H, raw') m' rfl ⟨fun _ _ _ h => h, fun q szq tk hne hq =>
      ⟨by dsimp only [raw']; rw [AllocMap.erase_ne _ hne]; exact hq.1, hq.2⟩⟩ ?_
  have hm1' : (w'.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem, w']; framecalc using hm'
  exact sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hm1'

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkHeapLeOn_reach_mono
#assert_std3 lkHeapLeOn_reach_trans
#assert_std3 heapReach_mono_roots
#assert_std3 LkDecodePreservesReach
#assert_std3 LkDecodePreservesReach.refl
#assert_std3 LkDecodePreservesReach.trans
#assert_std3 LkDecodePreservesReach.mono
#assert_std3 lkDecReachSpec
#assert_std3 lkDecReachSpec_mono
#assert_std3 lk_dec_reach_wp
#assert_std3 sfCanonΓL1_has_dec_reach
#assert_std3 lkCinfoMkDefnReachSpec
#assert_std3 lkCinfoMkDefnReachSpec_mono
#assert_std3 sfCanonΓL1_has_cinfo_mk_defn_reach
#assert_std3 lkDecodeInv_mheap_malloc_eqH
#assert_std3 lkDecodeInv_mheap_free_eqH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
