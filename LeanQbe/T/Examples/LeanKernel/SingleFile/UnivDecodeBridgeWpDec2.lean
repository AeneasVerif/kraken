/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# ST RC Worklist Conservation & `lk_dec_obj_wp` (`UnivDecodeBridgeWpDec2`)

Architecture-free (`0` ISA imports, `set_option framecalc.check true`, `XPost := False`,
`0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of
public declarations) continuation of `UnivDecodeBridgeWpDec`: proves that every
`LkWorklistDropOomSafe` trace from a last-ref root preserves `LkDecodeRcCons`,
`LkDecodeNoDangling`, and `LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H'`, discharging
`lkDecObjSpec lkDecodeModel` unconditionally (`lk_dec_obj_wp`) and supplying `lkDecObj_{1..5}_wp`
for multi-argument OOM rollbacks.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeBridgeWpDec2 leaked arch imports: {arch.toList}"

public section

/-! ## 4. ST RC Worklist Conservation, `lk_dec_obj_wp`, & `lkDecObjChain_wp` -/

theorem internalRefsAux_perm {H : LkHeapMap} {p : BitVec 64} :
    ∀ {l1 l2 : List (BitVec 64)}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      internalRefsAux H p l1 = internalRefsAux H p l2
  | [], l2, _, _, hiff => by
    cases l2 with
    | nil => rfl
    | cons y _ => exact absurd ((hiff y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: xs, l2, hnd1, hnd2, hiff => by
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd1
    have hx2 : x ∈ l2 := (hiff x).mp List.mem_cons_self
    have hiff' : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := fun y => by
      by_cases hyx : y = x
      · subst hyx
        exact ⟨fun h => absurd h hx_not, fun h => absurd h (List.Nodup.not_mem_erase hnd2)⟩
      · rw [List.mem_erase_of_ne hyx, ← hiff y]; simp [hyx]
    have hih := internalRefsAux_perm (H := H) (p := p) hxs_nd (List.Nodup.erase x hnd2) hiff'
    cases hxH : H x with
    | none =>
      have hsp : internalRefsAux H p l2 = internalRefsAux H p (l2.erase x) := by
        clear hih hiff' hiff hx_not hxs_nd hnd1
        induction l2 with
        | nil => cases hx2
        | cons a as ih =>
          have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd2
          by_cases hax : a = x
          · subst hax; simp [internalRefsAux, hxH]
          · have hbeq : (a == x) = false := beq_false_of_ne hax
            have hx2' : x ∈ as := by
              rcases List.mem_cons.mp hx2 with rfl | h
              · exact absurd rfl hax
              · exact h
            simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, internalRefsAux,
              ih has_nd hx2']
      simp only [internalRefsAux, hxH, Nat.zero_add, hih, hsp]
    | some ox =>
      rw [internalRefsAux_split_mem hnd2 hx2 hxH]
      simp only [internalRefsAux, hxH, hih]

/-- Exact ST RC worklist-drop invariant during `lk_dec`'s iterative `del_stack` loop. -/
@[expose] def LkDecodeDropInv (rest : Bag) (H0 Hc : LkHeapMap) (Qc : List (BitVec 64))
    (Hqc : LkHeapMap) (remCh : List (BitVec 64)) (budget : Nat) : Prop :=
  ∃ addrsC : List (BitVec 64),
    addrsC.Nodup ∧ Qc.Nodup ∧
    addrsC.length + Qc.length = budget ∧
    (∀ q, (∃ o, Hc q = some o) ↔ q ∈ addrsC) ∧
    (∀ q, (∃ o, Hqc q = some o) ↔ q ∈ Qc) ∧
    (∀ q, Hc q = none ∨ Hqc q = none) ∧
    (∀ q o, Hc q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false) ∧
    LkHeapLeOn (HeapReach H0 (fun r => 0 < rest r)) H0 Hc ∧
    (∀ r, 0 < rest r → LkDecodeLiveAt Hc r) ∧
    LkDecodeNoDangling Hc ∧
    (∀ c ∈ remCh, LkDecodeLiveAt Hc c) ∧
    (∀ q o, Hqc q = some o → ∀ c ∈ o.pay.children, LkDecodeLiveAt Hc c) ∧
    (∀ q o, Hc q = some o →
      o.hdr.rc = lkRcStuckSt ∨
      (o.hdr.rc.toNat = rest q + internalRefsAux Hc q addrsC + countPtr q remCh +
         internalRefsAux Hqc q Qc ∧
       0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31))

private theorem not_reach_of_no_root_no_inEdge {rest : Bag} {H0 Hc : LkHeapMap}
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

private theorem lkDecode_decChildOom_preserves {rest : Bag} {H0 Hc Hqc : LkHeapMap}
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
    have hcnt : countPtr q (c :: remCh) = countPtr q remCh := by
      simp [countPtr, hqc]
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
        not_reach_of_no_root_no_inEdge hdom hle hrest_c hir_c
      have hc_notQ : c ∉ Qc := fun hmemQ => by
        obtain ⟨_, hq⟩ := (hdomQ c).mpr hmemQ
        rcases hdisj c with h1 | h2
        · rw [hHc] at h1; cases h1
        · rw [hq] at h2; cases h2
      constructor
      · -- Outcome 1: push `c` onto `del_stack` (`Hc.erase c`, `Qc ++ [c]`, `Hqc.insert c ec`)
        have hlen_er : (addrsC.erase c).length + 1 = addrsC.length := by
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
          intro x hne hx
          rcases hx with rfl | hsc | ⟨ox, hox⟩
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
        have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by
          simp [countPtr, Ne.symm hqc]
        have hsum : rest q + internalRefsAux (Hc.erase c) q (addrsC.erase c) + countPtr q remCh +
            internalRefsAux (Hqc.insert c ec) q (Qc ++ [c]) =
            rest q + internalRefsAux Hc q addrsC + countPtr q (c :: remCh) +
            internalRefsAux Hqc q Qc := by
          rw [hir_er, hspH, hspQ, hcnt_c]; omega
        rw [hsum]; exact hrc q o hq
      · -- Outcome 2: `del_stack` OOM — sticky-freeze `c` to `rc := lkRcStuckSt`
        let ec' : LkHeapObj := { ec with hdr := { ec.hdr with rc := lkRcStuckSt } }
        let H1 : LkHeapMap := Hc.insert c ec'
        have hle1 : Hc ⊆_heap H1 := lkHeapLe_of_rcUpdate hHc
        have hchSame : ∀ q, internalRefsAux H1 q addrsC = internalRefsAux Hc q addrsC := fun q =>
          internalRefsAux_congr_children fun r _ => by
            dsimp only [H1]
            by_cases hrc' : r = c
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
    · -- Non-last-ref child (`ec.hdr.rc = lkRcStuckSt` or `1 < ec.hdr.rc < 2^31`): `H.decSharedAt c`
      rw [ite_eq_right hlast]
      let ec' : LkHeapObj := { ec with hdr := lkDecRc1 ec.hdr }
      have hH1Eq : Hc.decSharedAt c = Hc.insert c ec' := by
        dsimp only [ec', LkHeapMap.decSharedAt]; rw [hHc]
      have hle1 : Hc ⊆_heap Hc.decSharedAt c := lkHeapLe_of_decSharedAt Hc c
      have hchSame : ∀ q,
          internalRefsAux (Hc.decSharedAt c) q addrsC = internalRefsAux Hc q addrsC := fun q =>
        internalRefsAux_congr_children fun r _ => by
          rw [hH1Eq]
          by_cases hrc' : r = c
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
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
          rw [h1]; omega
      · rw [lkHeapMap_insert_ne _ hqc] at hq
        have hcnt_c : countPtr q (c :: remCh) = countPtr q remCh := by simp [countPtr, Ne.symm hqc]
        rw [← hcnt_c]; exact hrc q o hq

private theorem lkDecode_decChildrenOom_preserves {rest : Bag} {H0 : LkHeapMap} {budget : Nat} :
    ∀ {cs : List (BitVec 64)} {Hc Hqc : LkHeapMap} {Qc : List (BitVec 64)},
      LkDecodeDropInv rest H0 Hc Qc Hqc cs budget →
      LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc cs
        (fun H1 Q1 Hq1 => LkDecodeDropInv rest H0 H1 Q1 Hq1 [] budget)
  | [], _, _, _, hinv => hinv
  | _ :: _, _, _, _, hinv =>
    lkDecChildOomPost_mono (lkDecode_decChildOom_preserves hinv)
      fun _ _ _ h1 => lkDecode_decChildrenOom_preserves h1

/-- Final post-condition guaranteed after any `LkWorklistDropOomSafe` trace from `DropInv`. -/
@[expose] def LkDecodeDropPost (rest : Bag) (H0 H_end : LkHeapMap) : Prop :=
  LkHeapLeOn (HeapReach H0 (fun r => 0 < rest r)) H0 H_end ∧
  (∀ r, 0 < rest r → LkDecodeLiveAt H_end r) ∧
  LkDecodeNoDangling H_end ∧
  ∀ addrs', addrs'.Nodup → (∀ q, (∃ o, H_end q = some o) ↔ q ∈ addrs') →
    LkDecodeRcCons H_end addrs' rest

private theorem lkDecode_worklistDrop_ok {rest : Bag} {H0 : LkHeapMap} :
    ∀ (k : Nat) (cur : BitVec 64) (o_cur : LkHeapObj) (Hc Hqc : LkHeapMap) (Qc : List (BitVec 64)),
      LkDecodeDropInv rest H0 Hc Qc Hqc o_cur.pay.children k →
      LkWorklistDropOomSafe LkPersistMap.empty (LkDecodeDropPost rest H0) k cur o_cur Hc Qc Hqc
  | 0, _, o_cur, Hc, Hqc, Qc, hinv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (lkDecode_decChildrenOom_preserves hinv) fun H1 Q1 Hq1 h1 => ?_
    rcases h1 with ⟨addrs1, hnd1, hqnd1, hbud1, hdom1, hdomQ1, _, _, hle1, hrl1, hnoD1, _, _, hrc1⟩
    have hqNil : Q1 = [] := List.length_eq_zero_iff.mp (by omega)
    subst hqNil
    have hqEmp : Hq1 = LkHeapMap.empty := by
      funext q; cases hq : Hq1 q with
      | none => rfl
      | some o => exact False.elim (by simpa using (hdomQ1 q).mp ⟨o, hq⟩)
    subst hqEmp
    refine ⟨rfl, rfl, hle1, hrl1, hnoD1, fun addrs' hnd' hdom' q o ho => ?_⟩
    have hperm := internalRefsAux_perm (H := H1) (p := q) hnd' hnd1
      (fun x => (hdom' x).symm.trans (hdom1 x))
    rw [hperm]
    simpa [countPtr, internalRefsAux] using hrc1 q o ho
  | k + 1, _, o_cur, Hc, Hqc, Qc, hinv => by
    unfold LkWorklistDropOomSafe
    refine lkDecChildrenOomPost_mono (lkDecode_decChildrenOom_preserves hinv) fun H1 Q1 Hq1 h1 => ?_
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
      refine lkDecode_worklistDrop_ok k nxt o_nxt H1 (Hq1.erase nxt) revTail.reverse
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

private theorem lkDecodeZone_unpack {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ F) m) :
    ∃ w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive, (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp hm
  exact ⟨w, sep_iff.mpr ⟨m1, m2, hu, hd, hw, hF⟩⟩

/-- **Master `lk_dec` Discharge onto `lkDecodeModel` (`lk_dec_obj_wp`):**
unconditionally discharges `lkDecObjSpec lkDecodeModel` against compiled `lk_dec.body` with
`raw : RawMap` live in `rt->mh`, ZERO `LkHasDelCap` precondition, and ZERO `LkExtFramed` on `R`! -/
theorem lk_dec_obj_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenDisjSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecObjSpec lkDecodeModel xs m Qpost X →
      Func.wp Γ lk_dec.body xs m Qpost X := by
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
    obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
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
    obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack hm'
    refine hk 0#32 (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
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
    · -- Last-ref freeing path via `lkDecode_worklistDrop_ok`!
      right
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
        not_reach_of_no_root_no_inEdge w.domH (LkHeapLeOn.refl _ H) hrest_o hir_o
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
          fun _ => by simp [LkHeapMap.empty],
          fun _ => Or.inr rfl,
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
        lkDecode_worklistDrop_ok _ o eo (H.erase o) LkHeapMap.empty [] hDrop0,
        fun H' m' ⟨hle', hrl', hnoD', hrc'⟩ hm' => ?_⟩
      obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack hm'
      refine hk 1#32 (H', raw) bagEmpty m'
        ⟨fun q v hq hd =>
            lkDecodeDenNz_mono_on hle' (heapClosed_reach H _) (TwoZoneReach.root hq) hd,
         fun _ _ _ h => h⟩ ?_
      rw [bagAdd_empty_left]
      exact sep_mono (fun _ hx => ⟨w', hrl', hnoD', hrc' w'.addrs w'.nd w'.domH, hx⟩) hmW'
    · -- Non-freeing path on heap object `o` (`eo.hdr.rc = lkRcStuckSt` or `1 < eo.hdr.rc < 2^31`)
      left
      refine ⟨Or.inr (Or.inr ⟨eo, hHo, Bool.eq_false_iff.mpr hlast⟩), fun m' hm' => ?_⟩
      let H' := H.decSharedAt o
      have hle' : H ⊆_heap H' := lkHeapLe_of_decSharedAt H o
      obtain ⟨w', hmW'⟩ := lkDecodeZone_unpack hm'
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

/-! ## 5. Reusable Multi-Argument `lk_dec` OOM Rollback Combinators -/

theorem lkDecObj_1_wp {Γ : Env} (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    {rt a : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeInv rt st (bagAdd (bagSingle a) rest) ⋆ R) m)
    (hoom : ∀ st' extra m', lkDecodeModel.PreservesRoots st st' rest →
      (lkDecodeInv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecObjSpec]
  exact ⟨st, rest, R, hm, fun _ st' extra m' hp hm' => hoom st' extra m' hp hm'⟩

theorem lkDecObj_2_wp {Γ : Env} (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    {rt a b : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeInv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b) rest)) ⋆ R) m)
    (hoom : ∀ st' extra m', lkDecodeModel.PreservesRoots st st' rest →
      (lkDecodeInv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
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
      (DecodeModel.PreservesRoots.of_add_right hp2))
    hm2

theorem lkDecObj_3_wp {Γ : Env} (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    {rt a b c : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeInv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
      (bagAdd (bagSingle c) rest))) ⋆ R) m)
    (hoom : ∀ st' extra m', lkDecodeModel.PreservesRoots st st' rest →
      (lkDecodeInv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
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
  exact lkDecObj_2_wp hDec hm1 fun st2 ex2 m2 hp2 hm2 =>
    hoom st2 (bagAdd ex2 ex1) m2
      ((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hp1)).trans
        (DecodeModel.PreservesRoots.of_add_right hp2))
      (by rwa [← bagAdd_assoc] at hm2)

theorem lkDecObj_4_wp {Γ : Env} (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    {rt a b c d : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeInv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
      (bagAdd (bagSingle c) (bagAdd (bagSingle d) rest)))) ⋆ R) m)
    (hoom : ∀ st' extra m', lkDecodeModel.PreservesRoots st st' rest →
      (lkDecodeInv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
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
  exact lkDecObj_3_wp hDec hm1 fun st2 ex2 m2 hp2 hm2 =>
    hoom st2 (bagAdd ex2 ex1) m2
      ((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right
        (DecodeModel.PreservesRoots.of_add_right hp1))).trans
        (DecodeModel.PreservesRoots.of_add_right hp2))
      (by rwa [← bagAdd_assoc] at hm2)

theorem lkDecObj_5_wp {Γ : Env} (hDec : Γ.Has "lk_dec" (lkDecObjSpec lkDecodeModel))
    {rt a b c d e : BitVec 64} {st : DecodeSt} {rest : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (lkDecodeInv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
      (bagAdd (bagSingle c) (bagAdd (bagSingle d) (bagAdd (bagSingle e) rest))))) ⋆ R) m)
    (hoom : ∀ st' extra m', lkDecodeModel.PreservesRoots st st' rest →
      (lkDecodeInv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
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
  exact lkDecObj_4_wp hDec hm1 fun st2 ex2 m2 hp2 hm2 =>
    hoom st2 (bagAdd ex2 ex1) m2
      ((DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right
        (DecodeModel.PreservesRoots.of_add_right
          (DecodeModel.PreservesRoots.of_add_right hp1)))).trans
        (DecodeModel.PreservesRoots.of_add_right hp2))
      (by rwa [← bagAdd_assoc] at hm2)

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 internalRefsAux_perm
#assert_std3 LkDecodeDropInv
#assert_std3 LkDecodeDropPost
#assert_std3 lk_dec_obj_wp
#assert_std3 lkDecObj_1_wp
#assert_std3 lkDecObj_2_wp
#assert_std3 lkDecObj_3_wp
#assert_std3 lkDecObj_4_wp
#assert_std3 lkDecObj_5_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec2
