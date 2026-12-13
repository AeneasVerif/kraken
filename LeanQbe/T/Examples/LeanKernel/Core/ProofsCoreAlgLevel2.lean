/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: `Core/Level.lean` Part 2 (`ProofsCoreAlgLevel2.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for:
- `lk_level_is_always_zero`, `lk_level_normalizes_to_zero`
- `lk_level_eq`, `lk_level_list_eq`, `lk_level_subsumes`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open scoped LeanQbe.T.FC

public section

/-! ## 1. `lk_level_is_always_zero` & `lk_level_normalizes_to_zero` -/

@[expose] def lkLevelIsAlwaysZeroSpec : Spec [i64, i64] [i32] :=
  fun (rt, u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel)
      (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      lkLevelMemAt NatAt mR lu u ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lu.isAlwaysZero then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lk_level_is_always_zero_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelIsAlwaysZeroSpec xs m Q X →
      Func.wp Γ lk_level_is_always_zero.body xs m Q X := by
  dsimp [lk_level_is_always_zero]
  rintro ⟨rt, u0, ⟨⟩⟩ m0 Q X ⟨NatAt, lu0, regs0, live0, mR, hm0, hlu0, hQ0⟩
  unfold Func.wp lk_level_is_always_zero_body
  have hQ0_same : ∀ res, (res = (if lu0.isAlwaysZero then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m0 := fun res hres => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 hres
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkLevel)
    (fun s => (s.1, ())) (fun s => lkLevelSize s.2)
    (fun s => lkLevelMemAt NatAt mR s.2 s.1 ∧ s.2.isAlwaysZero = lu0.isAlwaysZero)
    (fun _ => Eq m0) emp
    (fun _L hL => hL (u0, lu0) m0 ⟨hlu0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur0, lc0⟩ m1 ⟨hlc0, haz0⟩ hm1 ih0 => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlc0 haz0 ⊢
  refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m' ∧ ∀ a b, lc0 ≠ .imax a b)
    (fun _J _ m' ⟨hm', hnotImax⟩ => ?_) (fun J hJ => ?_)
  · subst hm'
    dsimp only [Blocks.get]
    cases lc0 with
    | imax a b => exact absurd rfl (hnotImax a b)
    | zero =>
      subst hlc0
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [LkLevel.isAlwaysZero] at haz0
      have hQ : Q (1#32, ()) m0 := hQ0_same 1#32 (Or.inl (by rw [← haz0]; rfl))
      sym => fsteps; tactic => exact hQ
    | succ _ | param _ | mvar _ =>
      have hlc_full := hlc0
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hlc0.1
      simp only [LkLevel.isAlwaysZero] at haz0
      have hQ : Q (0#32, ()) m0 := hQ0_same 0#32 (Or.inl (by rw [← haz0]; rfl))
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym => fsteps; tactic => exact hQ
    | max a0 b0 =>
      have hlc_full : lkLevelMemAt NatAt mR (.max a0 b0) cur0 := hlc0
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hlc0.1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
              refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
              rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1, _, _, _, hfit1,
                hlive1, hm1⟩)
              · have hQ : Q (2#32, ()) m1 :=
                  hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1 (Or.inr rfl)
                sym => fsteps; tactic => exact hQ
              · have hm1_reg : (region raw ac1 ⋆
                    (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1 :=
                  sep_cast hm1 (by ac_rfl)
                obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack hm1_reg
                have hcap1_le : 128 ≤ ac1 := by
                  simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide]
                    using hac1
                have hm1' : (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆
                    bytes raw (bytes64 [] ++ bs1) ⋆ Eq mR) m1 := sep_cast hm1r (by ac_rfl)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_record (ts := [i64, i64, i64, i64])
                      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × LkLevel ×
                        List (BitVec 64 × LkLevel) × List RegionEntry × Nat × List UInt8)
                      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
                      (fun s => lkLevelSize s.2.2.2.2.1 + lkListSizeSum s.2.2.2.2.2.1)
                      (fun s =>
                        let (cur, cap, stk, top, lc, st, regs, rawCap, tail) := s
                        SameRegionsGeom regs0 regs ∧
                        stk ≠ 0#64 ∧ live0 stk = none ∧
                        st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧
                        0 < cap.toNat ∧ cap.toNat ≤ 0x02000000 ∧ 8 * cap.toNat ≤ rawCap ∧
                        8 * st.length + tail.length = rawCap ∧
                        stk.toNat + rawCap < 2 ^ 64 ∧
                        lkLevelMemAt NatAt mR lc cur ∧
                        (∀ e ∈ st, lkLevelMemAt NatAt mR e.2 e.1) ∧
                        (lc.isAlwaysZero && lkAllAlwaysZero st) = lu0.isAlwaysZero)
                      (fun s =>
                        let (_, _, stk, _, _, st, regs, rawCap, tail) := s
                        MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                          bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ Eq mR)
                      emp
                      (fun _L2 hL2 => hL2 (cur0, 16#64, raw, 0#64, .max a0 b0, [], regs1, ac1, bs1)
                        m1
                        ⟨hgeom1, hraw0, hlive1, rfl, by decide, by decide, by decide, hcap1_le,
                          by simp [hbs1Len], hfit1, hlc_full, fun _ h => by simp at h,
                          by simpa [lkAllAlwaysZero] using haz0⟩
                        (by rw [sep_emp]; exact hm1'))
                      fun _L2 ⟨cur, cap, stk, top, lc, st, regs, rawCap, tail⟩ m2
                        ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen,
                         hfit, hlc, hstMem, hinv⟩ hm2 ih => ?_
                    rw [sep_emp] at hm2
                    simp only [Blocks.get]
                    have hlenBs : (bytes64 (st.map Prod.fst) ++ tail).length = rawCap := by
                      rw [List.length_append, bytes64_length, List.length_map]; omega
                    have hm2_R : ((MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                        bytes stk (bytes64 (st.map Prod.fst) ++ tail)) ⋆ Eq mR) m2 :=
                      sep_cast hm2 (by ac_rfl)
                    t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                    cases lc with
                    | zero =>
                      subst hlc
                      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                      refine ⟨fun h => absurd h h1, fun _ => ?_⟩
                      by_cases htopZ : top = 0#64
                      · subst htopZ
                        have hstNil : st = [] := List.eq_nil_of_length_eq_zero hstlen
                        subst hstNil
                        have hluT : lu0.isAlwaysZero = true := by
                          simpa [LkLevel.isAlwaysZero, lkAllAlwaysZero] using hinv.symm
                        clear ih
                        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                        apply wp_call_of_spec; apply hFree
                        refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                          fun regs' m3 hgeom' hm3 => ?_
                        have hQ3 : Q (1#32, ()) m3 :=
                          hQ0 1#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom')
                            hm3 (Or.inl (by rw [hluT]; rfl))
                        sym => fsteps; tactic => exact hQ3
                      · obtain ⟨stInit, pLast, lLast, hstEq, htopSub, haddr, htailLen', hm2_pop,
                            hpopMem'⟩ :=
                          lkStackPopPrep htopZ hstlen (by omega) htotLen hfit hm2
                        subst hstEq
                        have hinv' : (lLast.isAlwaysZero && lkAllAlwaysZero stInit) =
                            lu0.isAlwaysZero := by
                          simp only [LkLevel.isAlwaysZero, Bool.true_and, lkAllAlwaysZero_append,
                            lkAllAlwaysZero, Bool.and_true] at hinv
                          rw [Bool.and_comm]; exact hinv
                        have hmeas : lkLevelSize lLast + lkListSizeSum stInit <
                            lkLevelSize .zero + lkListSizeSum (stInit ++ [(pLast, lLast)]) := by
                          rw [lkListSizeSum_append]; simp only [lkListSizeSum, lkLevelSize]; omega
                        have hih := ih (pLast, cap, stk, top - 1#64, lLast, stInit, regs, rawCap,
                            Int.toBytes 8 pLast.toInt ++ tail) m2 hmeas
                          ⟨hgeom, hstk0, hlive, htopSub.symm,
                            by rw [htopSub]
                               simp only [List.length_append, List.length_singleton] at hstlen
                               omega,
                            hcapPos, hcapLe, hrawCap, htailLen', hfit,
                            hstMem (pLast, lLast) (by simp),
                            fun e he => hstMem e (List.mem_append_left _ he), hinv'⟩
                          (by rw [sep_emp]; exact hpopMem')
                        clear ih hm2 hm2_R hpopMem'
                        exact ⟨fun h => absurd h htopZ, fun _ =>
                          load_cell64_step _ hm2_pop haddr hih⟩
                    | succ _ | param _ | mvar _ =>
                      have hlc_full := hlc
                      have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlc.1
                      have hluF : lu0.isAlwaysZero = false := by
                        simpa [LkLevel.isAlwaysZero] using hinv.symm
                      clear ih
                      refine ⟨fun _ => ?_, fun h => absurd hand h⟩
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                      refine lkLevelMemAt_lift hm2_R hlc_full ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hFree
                          refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                            fun regs' m3 hgeom' hm3 => ?_
                          have hQ3 : Q (0#32, ()) m3 :=
                            hQ0 0#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom')
                              hm3 (Or.inl (by rw [hluF]; rfl))
                          sym => fsteps; tactic => exact hQ3
                    | imax a b =>
                      have hlc_full : lkLevelMemAt NatAt mR (.imax a b) cur := hlc
                      rcases hlc with ⟨hns, hdr, ap, bp, R, _, _, hcell, _, hb⟩
                      have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
                      refine ⟨fun _ => ?_, fun h => absurd hand h⟩
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                      refine lkLevelMemAt_lift hm2_R hlc_full ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hGet
                          refine lkCtorGet1_bin_lift hcell hm2_R ?_
                          exact ih (bp, cap, stk, top, b, st, regs, rawCap, tail) m2
                            (by simp [lkLevelSize]; omega)
                            ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe, hrawCap,
                              htotLen, hfit, hb, hstMem, hinv⟩
                            (by rw [sep_emp]; exact hm2)
                    | max a b =>
                      have hlc_full : lkLevelMemAt NatAt mR (.max a b) cur := hlc
                      rcases hlc with ⟨hns, hdr, ap, bp, R, _, _, hcell, ha, hb⟩
                      have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
                      refine ⟨fun _ => ?_, fun h => absurd hand h⟩
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                      refine lkLevelMemAt_lift hm2_R hlc_full ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state (ts := [i64, i64])
                            (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
                            (fun s => (s.1, s.2.1, ()))
                            (fun s m3 =>
                              let (cap', stk', regs', rawCap', tail') := s
                              SameRegionsGeom regs0 regs' ∧
                              stk' ≠ 0#64 ∧ live0 stk' = none ∧
                              top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
                              cap'.toNat ≤ 0x02000000 ∧ 8 * cap'.toNat ≤ rawCap' ∧
                              8 * st.length + tail'.length = rawCap' ∧
                              stk'.toNat + rawCap' < 2 ^ 64 ∧
                              (MultiHeapInv rt regs' (AllocMap.insert live0 stk' rawCap') ⋆
                                bytes stk' (bytes64 (st.map Prod.fst) ++ tail') ⋆ Eq mR) m3)
                            ?_ ?_
                          · rintro _Jg ⟨cap', stk', regs', rawCap', tail'⟩ m3
                              ⟨hgeom', hstk0', hlive', htopLt', hcapPos', hcapLe', hrawCap',
                                htotLen', hfit', hm3⟩
                            dsimp only [Blocks.get]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hGet
                                have hm3_R : ((MultiHeapInv rt regs'
                                    (AllocMap.insert live0 stk' rawCap') ⋆
                                    bytes stk' (bytes64 (st.map Prod.fst) ++ tail')) ⋆
                                    Eq mR) m3 := sep_cast hm3 (by ac_rfl)
                                refine lkCtorGet1_bin_lift hcell hm3_R ?_
                                have htail8 : 8 ≤ tail'.length := by omega
                                obtain ⟨v0, haddr, hm3_sp⟩ :=
                                  lkStackPushPrep hstlen (by omega) htail8 htotLen' hfit' hm3
                                clear hm3 hm3_R
                                t_wp_unfold; rw [haddr]
                                refine store_cell64_step _ bp hm3_sp rfl fun m4 hm4 => ?_
                                have hm4' := lkStackPushFinish (b := b) htail8 htotLen' hfit' hm4
                                clear hm4
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    have hm4_R : ((MultiHeapInv rt regs'
                                        (AllocMap.insert live0 stk' rawCap') ⋆
                                        bytes stk' (bytes64 ((st ++ [(bp, b)]).map Prod.fst)
                                          ++ tail'.drop 8)) ⋆ Eq mR) m4 :=
                                      sep_cast hm4' (by ac_rfl)
                                    refine lkCtorGet0_bin_lift hcell hm4_R ?_
                                    have htop1 : (top + 1#64).toNat = top.toNat + 1 := by
                                      rw [BitVec.toNat_add,
                                        show (1#64 : BitVec 64).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                    have hinv' :
                                        (a.isAlwaysZero && lkAllAlwaysZero (st ++ [(bp, b)])) =
                                        lu0.isAlwaysZero := by
                                      rw [lkAllAlwaysZero_append]
                                      simp only [lkAllAlwaysZero, Bool.and_true]
                                      rw [← hinv]; simp only [LkLevel.isAlwaysZero]
                                      cases a.isAlwaysZero <;> cases b.isAlwaysZero <;>
                                        cases lkAllAlwaysZero st <;> rfl
                                    have hmeas :
                                        lkLevelSize a + lkListSizeSum (st ++ [(bp, b)]) <
                                        lkLevelSize (.max a b) + lkListSizeSum st := by
                                      rw [lkListSizeSum_append]
                                      simp only [lkListSizeSum, lkLevelSize]; omega
                                    exact ih (ap, cap', stk', top + 1#64, a,
                                        st ++ [(bp, b)], regs', rawCap', tail'.drop 8) m4 hmeas
                                      ⟨hgeom', hstk0', hlive', by simp [htop1, hstlen],
                                        by rw [htop1]; omega, hcapPos', hcapLe', hrawCap',
                                        by simp [List.length_drop]; omega, hfit', ha,
                                        fun e he => by
                                          rcases List.mem_append.mp he with h1 | h2
                                          · exact hstMem e h1
                                          · simp at h2; subst h2; exact hb,
                                        hinv'⟩
                                      (by rw [sep_emp]; exact hm4')
                          · intro Jg hJg
                            by_cases hfull : cap = top
                            · subst hfull
                              obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ :=
                                lkStackReallocArith hcapPos hcapLe
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_state0 (α := Unit) (fun _ m' => m2 = m')
                                    (fun _Jo _ m' hm' => by
                                      subst hm'
                                      apply wp_call_of_spec; apply hFree
                                      refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                                        fun regs' m3 hgeom' hm3 => ?_
                                      have hQ3 : Q (2#32, ()) m3 :=
                                        hQ0 2#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom')
                                          hm3 (Or.inr rfl)
                                      sym => fsteps; tactic => exact hQ3)
                                    (fun Jo hJo => ?_)
                                  by_cases htooBig : 0x01000000 < (cap <<< (1 : BitVec 64)).toNat
                                  · have hbig : (0x01000000#64 : BitVec 64).ult
                                        (cap <<< (1 : BitVec 64)) = true := by
                                      unfold BitVec.ult
                                      rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000
                                        from rfl, decide_eq_true_eq]
                                      exact htooBig
                                    have hJo' := hJo () m2 rfl
                                    sym => fsteps; tactic => exact hJo'
                                  · have hbig : (0x01000000#64 : BitVec 64).ult
                                        (cap <<< (1 : BitVec 64)) = false := by
                                      unfold BitVec.ult
                                      rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000
                                        from rfl, decide_eq_false_iff_not]
                                      exact htooBig
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hRealloc
                                        dsimp only [vals, Arg.val, c0MheapReallocSpec]
                                        rw [ite_eq_right hstk0]
                                        refine ⟨regs, AllocMap.insert live0 stk rawCap, Eq mR,
                                          rawCap, bytes64 (st.map Prod.fst) ++ tail,
                                          by simp [AllocMap.insert], hlenBs, hm2, ?_⟩
                                        split
                                        · rename_i hz; exact absurd hz hnewSzNe
                                        rintro np m3 (⟨rfl, _, hm3⟩ | ⟨regs', newCap, bs',
                                          hgeom', hnp0, _, hnewLe, _, _, _, hfit', hlive',
                                          hbsLen', hpre', hm3⟩)
                                        · sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_call_of_spec; apply hFree
                                              refine lkStackFreeSpec hstk0 hlive hlenBs hm3
                                                fun regs' m4 hgeom' hm4 => ?_
                                              have hQ4 : Q (2#32, ()) m4 :=
                                                hQ0 2#32 regs' m4
                                                  (SameRegionsGeom.trans hgeom hgeom')
                                                  hm4 (Or.inr rfl)
                                              sym => fsteps; tactic => exact hQ4
                                        · obtain ⟨hlive0', hnewLe', htotLen', hm3'⟩ :=
                                            lkStackReallocFinish hlive
                                              (by rw [List.length_map]; omega) hnewSz
                                              (by rw [List.length_map]; omega)
                                              hnewLe hbsLen' hlive' hpre' hm3
                                          have hJg' := hJg (cap <<< (1 : BitVec 64), np, regs',
                                              newCap, bs'.drop (8 * (st.map Prod.fst).length)) m3
                                            ⟨SameRegionsGeom.trans hgeom hgeom', hnp0, hlive0',
                                              by rw [hncap]; omega, by rw [hncap]; omega,
                                              by rw [hncap]; omega, by rw [hncap]; omega,
                                              by simpa [List.length_map] using htotLen',
                                              hfit', hm3'⟩
                                          sym => fsteps; tactic => exact hJg'
                            · have htopLt : top.toNat < cap.toNat := by
                                have : top.toNat ≠ cap.toNat :=
                                  fun h => hfull (BitVec.eq_of_toNat_eq h.symm)
                                omega
                              have hJg' := hJg (cap, stk, regs, rawCap, tail) m2
                                ⟨hgeom, hstk0, hlive, htopLt, hcapPos, hcapLe, hrawCap,
                                  htotLen, hfit, hm2⟩
                              sym => fsteps; tactic => exact hJg'
  · cases lc0 with
    | imax a b =>
      have hlc_full : lkLevelMemAt NatAt mR (.imax a b) cur0 := hlc0
      rcases hlc0 with ⟨hns, hdr, ap, bp, R, _, _, hcell, _, hb⟩
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hns
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet
              refine lkCtorGet1_bin_lift hcell hm0 ?_
              exact ih0 (bp, b) m0 (by simp [lkLevelSize]; omega) ⟨hb, haz0⟩ (by rw [sep_emp])
    | zero =>
      subst hlc0
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      have hJ' := hJ () m0 ⟨rfl, fun _ _ h => by cases h⟩
      clear ih0; sym => fsteps; tactic => exact hJ'
    | succ _ | max _ _ | param _ | mvar _ =>
      have hlc_full := hlc0
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hlc0.1
      have hJ' := hJ () m0 ⟨rfl, fun _ _ h => by cases h⟩
      clear ih0
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym => fsteps; tactic => exact hJ'

@[expose] def lkLevelNormalizesToZeroSpec : Spec [i64, i64] [i32] :=
  lkLevelIsAlwaysZeroSpec

theorem lk_level_normalizes_to_zero_wp (Γ : Env)
    (hAZ : Γ.Has "lk_level_is_always_zero" lkLevelIsAlwaysZeroSpec) :
    ∀ xs m Q X, lkLevelNormalizesToZeroSpec xs m Q X →
      Func.wp Γ lk_level_normalizes_to_zero.body xs m Q X := by
  dsimp [lk_level_normalizes_to_zero]; rintro ⟨rt, u, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_level_normalizes_to_zero_body
  apply wp_call_of_spec; apply hAZ; exact hspec

/-! ## 2. Name/Level Lifting, Pair-Stack Helpers, & `lk_level_eq` / `list_eq` / `subsumes` -/

private theorem lkStringMemAt_lift {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {p : BitVec 64} {s : List UInt8} (hs : lkStringMemAt p s mR) :
    lkStringMemAt p s m' := by
  rcases hs with ⟨hlen, R, hm⟩
  have hm1 : ((cell64 (p + 8#64) (BitVec.ofNat 64 (s.length + 1)) ⋆ bytes (p + 32#64) s) ⋆ R) mR :=
    sep_cast hm (by ac_rfl)
  exact ⟨hlen, R ⋆ F, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl)⟩

theorem lkNameMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {n : LkName} {p : BitVec 64} (hn : lkNameMemAt NatAt mR n p) :
    lkNameMemAt NatAt m' n p := by
  induction n generalizing p with
  | anonymous => exact hn
  | str pre s ih =>
    rcases hn with ⟨hns, hdr, pp, sp, R, htag, hm, hpre, hs⟩
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) sp ⋆
        cell64 (p + 24#64) (LkName.str pre s).hash) ⋆ R) mR := sep_cast hm (by ac_rfl)
    exact ⟨hns, hdr, pp, sp, R ⋆ F, htag, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl),
      ih hpre, lkStringMemAt_lift hF hs⟩
  | num pre k ih =>
    rcases hn with ⟨hns, hdr, pp, np, R, htag, hm, hpre, hnat⟩
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) np ⋆
        cell64 (p + 24#64) (LkName.num pre k).hash) ⋆ R) mR := sep_cast hm (by ac_rfl)
    exact ⟨hns, hdr, pp, np, R ⋆ F, htag, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl),
      ih hpre, hnat⟩

theorem lkNatPairCompat_lift_m {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') (hC : LkNatPairCompat NatAt mR) :
    LkNatPairCompat NatAt m' :=
  ⟨fun pa pb na nb ha hb =>
    let ⟨R, hm⟩ := hC.1 pa pb na nb ha hb
    ⟨R ⋆ F, sep_eq_lift hm hF⟩, hC.2⟩

private theorem cell64_eq_of_mem {p v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ F1) m) (h2 : (cell64 p v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem cell8_eq_of_mem {p : BitVec 64} {v1 v2 : BitVec 8} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i8) p v1 ⋆ F1) m) (h2 : (cell (t := i8) p v2 ⋆ F2) m) :
    v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem lkStringMemAt_det {p : BitVec 64} {sa sb : List UInt8} {m : Mem 64}
    (hsa : lkStringMemAt p sa m) (hsb : lkStringMemAt p sb m) : sa = sb := by
  rcases hsa with ⟨hla, F1, hm1⟩
  rcases hsb with ⟨hlb, F2, hm2⟩
  have hszEq : BitVec.ofNat 64 (sa.length + 1) = BitVec.ofNat 64 (sb.length + 1) :=
    cell64_eq_of_mem
      (sep_cast hm1 (by ac_rfl) :
        (cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ (bytes (p + 32#64) sa ⋆ F1)) m)
      (sep_cast hm2 (by ac_rfl) :
        (cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ (bytes (p + 32#64) sb ⋆ F2)) m)
  have hlen : sa.length = sb.length := by
    have ht := congrArg BitVec.toNat hszEq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at ht
    omega
  exact List.ext_getElem hlen fun k hk1 hk2 => by
    obtain ⟨R1, hc1⟩ := bytes_get_cell hk1 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ F1) (sep_cast hm1 (by ac_rfl))
    obtain ⟨R2, hc2⟩ := bytes_get_cell hk2 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ F2) (sep_cast hm2 (by ac_rfl))
    exact UInt8.eq_of_toBitVec_eq (cell8_eq_of_mem hc1 hc2)

private theorem hdr_tag_eq_of_mem {p : BitVec 64} {h1 h2 : LeanObjHdr} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64}
    (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ F1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ F2) m) : h1.tag = h2.tag := by
  have hw : h1.toWord = h2.toWord := cell64_eq_of_mem hm1 hm2
  have ht1 := leanObjHdr_toWord_tag h1
  have ht2 := leanObjHdr_toWord_tag h2
  rw [hw] at ht1
  have h64 : h1.tag.setWidth 64 = h2.tag.setWidth 64 := ht1.symm.trans ht2
  apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat h64
  have h1lt : h1.tag.toNat < 2 ^ 64 := Nat.lt_trans h1.tag.isLt (by decide)
  have h2lt : h2.tag.toNat < 2 ^ 64 := Nat.lt_trans h2.tag.isLt (by decide)
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hn
  exact hn

theorem lkNameMemDet_of_nat_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p n1 n2, NatAt p n1 → NatAt p n2 → n1 = n2) :
    LkNameMemDet NatAt m := by
  intro n1 n2 p h1 h2
  induction n1 generalizing n2 p with
  | anonymous =>
    subst h1
    cases n2 with
    | anonymous => rfl
    | str _ _ | num _ _ => exact absurd h2.1 (by decide)
  | str pre1 s1 ih =>
    rcases h1 with ⟨hns1, hdr1, pp1, sp1, R1, ht1, hm1, hpre1, hs1⟩
    cases n2 with
    | anonymous => subst h2; exact absurd hns1 (by decide)
    | num pre2 k2 =>
      rcases h2 with ⟨_, hdr2, pp2, np2, R2, ht2, hm2, _, _⟩
      have hteq := hdr_tag_eq_of_mem
        (sep_cast hm1 (by ac_rfl) : (LeanObjHdr.bytesRep.atPtr p hdr1 ⋆
          (cell64 (p + 8#64) pp1 ⋆ cell64 (p + 16#64) sp1 ⋆
            cell64 (p + 24#64) (LkName.str pre1 s1).hash ⋆ R1)) m)
        (sep_cast hm2 (by ac_rfl) : (LeanObjHdr.bytesRep.atPtr p hdr2 ⋆
          (cell64 (p + 8#64) pp2 ⋆ cell64 (p + 16#64) np2 ⋆
            cell64 (p + 24#64) (LkName.num pre2 k2).hash ⋆ R2)) m)
      rw [ht1, ht2] at hteq; exact absurd hteq (by decide)
    | str pre2 s2 =>
      rcases h2 with ⟨_, hdr2, pp2, sp2, R2, _, hm2, hpre2, hs2⟩
      have hpp : pp1 = pp2 := cell64_eq_of_mem
        (sep_cast hm1 (by ac_rfl) : (cell64 (p + 8#64) pp1 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr1 ⋆ cell64 (p + 16#64) sp1 ⋆
            cell64 (p + 24#64) (LkName.str pre1 s1).hash ⋆ R1)) m)
        (sep_cast hm2 (by ac_rfl) : (cell64 (p + 8#64) pp2 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr2 ⋆ cell64 (p + 16#64) sp2 ⋆
            cell64 (p + 24#64) (LkName.str pre2 s2).hash ⋆ R2)) m)
      have hsp : sp1 = sp2 := cell64_eq_of_mem
        (sep_cast hm1 (by ac_rfl) : (cell64 (p + 16#64) sp1 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr1 ⋆ cell64 (p + 8#64) pp1 ⋆
            cell64 (p + 24#64) (LkName.str pre1 s1).hash ⋆ R1)) m)
        (sep_cast hm2 (by ac_rfl) : (cell64 (p + 16#64) sp2 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr2 ⋆ cell64 (p + 8#64) pp2 ⋆
            cell64 (p + 24#64) (LkName.str pre2 s2).hash ⋆ R2)) m)
      subst hpp; subst hsp
      rw [ih pre2 pp1 hpre1 hpre2, lkStringMemAt_det hs1 hs2]
  | num pre1 k1 ih =>
    rcases h1 with ⟨hns1, hdr1, pp1, np1, R1, ht1, hm1, hpre1, hn1⟩
    cases n2 with
    | anonymous => subst h2; exact absurd hns1 (by decide)
    | str pre2 s2 =>
      rcases h2 with ⟨_, hdr2, pp2, sp2, R2, ht2, hm2, _, _⟩
      have hteq := hdr_tag_eq_of_mem
        (sep_cast hm1 (by ac_rfl) : (LeanObjHdr.bytesRep.atPtr p hdr1 ⋆
          (cell64 (p + 8#64) pp1 ⋆ cell64 (p + 16#64) np1 ⋆
            cell64 (p + 24#64) (LkName.num pre1 k1).hash ⋆ R1)) m)
        (sep_cast hm2 (by ac_rfl) : (LeanObjHdr.bytesRep.atPtr p hdr2 ⋆
          (cell64 (p + 8#64) pp2 ⋆ cell64 (p + 16#64) sp2 ⋆
            cell64 (p + 24#64) (LkName.str pre2 s2).hash ⋆ R2)) m)
      rw [ht1, ht2] at hteq; exact absurd hteq (by decide)
    | num pre2 k2 =>
      rcases h2 with ⟨_, hdr2, pp2, np2, R2, _, hm2, hpre2, hn2⟩
      have hpp : pp1 = pp2 := cell64_eq_of_mem
        (sep_cast hm1 (by ac_rfl) : (cell64 (p + 8#64) pp1 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr1 ⋆ cell64 (p + 16#64) np1 ⋆
            cell64 (p + 24#64) (LkName.num pre1 k1).hash ⋆ R1)) m)
        (sep_cast hm2 (by ac_rfl) : (cell64 (p + 8#64) pp2 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr2 ⋆ cell64 (p + 16#64) np2 ⋆
            cell64 (p + 24#64) (LkName.num pre2 k2).hash ⋆ R2)) m)
      have hnp : np1 = np2 := cell64_eq_of_mem
        (sep_cast hm1 (by ac_rfl) : (cell64 (p + 16#64) np1 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr1 ⋆ cell64 (p + 8#64) pp1 ⋆
            cell64 (p + 24#64) (LkName.num pre1 k1).hash ⋆ R1)) m)
        (sep_cast hm2 (by ac_rfl) : (cell64 (p + 16#64) np2 ⋆
          (LeanObjHdr.bytesRep.atPtr p hdr2 ⋆ cell64 (p + 8#64) pp2 ⋆
            cell64 (p + 24#64) (LkName.num pre2 k2).hash ⋆ R2)) m)
      subst hpp; subst hnp
      rw [ih pre2 pp1 hpre1 hpre2, hNatDet np1 k1 k2 hn1 hn2]

theorem lkLevelMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {u : LkLevel} {p : BitVec 64} (hu : lkLevelMemAt NatAt mR u p) :
    lkLevelMemAt NatAt m' u p := by
  induction u generalizing p with
  | zero => exact hu
  | succ u ih =>
    rcases hu with ⟨hns, hdr, up, R, ht, ho, hm, hu'⟩
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkLevel.succ u).data) ⋆ R) mR := sep_cast hm (by ac_rfl)
    exact ⟨hns, hdr, up, R ⋆ F, ht, ho, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl), ih hu'⟩
  | max u v ihu ihv =>
    rcases hu with ⟨hns, hdr, up, vp, R, ht, ho, hm, hu', hv'⟩
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆
        cell64 (p + 24#64) (LkLevel.max u v).data) ⋆ R) mR := sep_cast hm (by ac_rfl)
    exact ⟨hns, hdr, up, vp, R ⋆ F, ht, ho, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl),
      ihu hu', ihv hv'⟩
  | imax u v ihu ihv =>
    rcases hu with ⟨hns, hdr, up, vp, R, ht, ho, hm, hu', hv'⟩
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆
        cell64 (p + 24#64) (LkLevel.imax u v).data) ⋆ R) mR := sep_cast hm (by ac_rfl)
    exact ⟨hns, hdr, up, vp, R ⋆ F, ht, ho, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl),
      ihu hu', ihv hv'⟩
  | param n =>
    rcases hu with ⟨hns, hdr, np, R, ht, ho, hm, hn⟩
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.param n).data) ⋆ R) mR := sep_cast hm (by ac_rfl)
    exact ⟨hns, hdr, np, R ⋆ F, ht, ho, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl),
      lkNameMemAt_lift_m hF hn⟩
  | mvar n =>
    rcases hu with ⟨hns, hdr, np, R, ht, ho, hm, hn⟩
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.mvar n).data) ⋆ R) mR := sep_cast hm (by ac_rfl)
    exact ⟨hns, hdr, np, R ⋆ F, ht, ho, sep_cast (sep_eq_lift hm1 hF) (by ac_rfl),
      lkNameMemAt_lift_m hF hn⟩

theorem lkCtorGet0_un_lift {cur cp d : BitVec 64} {hdr : LeanObjHdr}
    {R F : Mem 64 → Prop} {mR m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcell : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) cp ⋆
      cell64 (cur + 16#64) d ⋆ R) mR)
    (hF : (F ⋆ Eq mR) m') (hQ : Q (cp, ()) m') :
    lkCtorGetSpec (cur, (0 : BitVec 32), ()) m' Q X := by
  dsimp only [lkCtorGetSpec]
  have h1 : (cell64 (cur + 8#64) cp ⋆ (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 16#64) d ⋆ R)) mR := sep_cast hcell (by ac_rfl)
  exact ⟨cp, _, by rw [bv64_add_off0_l]; exact sep_eq_lift h1 hF, hQ⟩

/-! ### Pair-Stack (`16` bytes/entry) Helpers for `lk_level_eq` -/

@[expose] def lkPairWords {α : Type} : List (BitVec 64 × BitVec 64 × α) → List (BitVec 64)
  | [] => []
  | (a, b, _) :: rest => a :: b :: lkPairWords rest

theorem lkPairWords_length {α : Type} (st : List (BitVec 64 × BitVec 64 × α)) :
    (lkPairWords st).length = 2 * st.length := by
  induction st with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨a, b, c⟩
    simp only [lkPairWords, List.length_cons, ih]; omega

theorem lkPairWords_append {α : Type} (s1 s2 : List (BitVec 64 × BitVec 64 × α)) :
    lkPairWords (s1 ++ s2) = lkPairWords s1 ++ lkPairWords s2 := by
  induction s1 with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨a, b, c⟩
    simp only [List.cons_append, lkPairWords, ih]

@[expose] def lkPairSizeSum : List (BitVec 64 × BitVec 64 × LkLevel × LkLevel) → Nat
  | [] => 0
  | (_, _, a, b) :: rest => lkLevelSize a + lkLevelSize b + lkPairSizeSum rest

theorem lkPairSizeSum_append (s1 s2 : List (BitVec 64 × BitVec 64 × LkLevel × LkLevel)) :
    lkPairSizeSum (s1 ++ s2) = lkPairSizeSum s1 + lkPairSizeSum s2 := by
  induction s1 with
  | nil => simp [lkPairSizeSum]
  | cons x rest ih =>
    rcases x with ⟨_, _, a, b⟩
    simp only [List.cons_append, lkPairSizeSum, ih]; omega

@[expose] def lkAllPairsEq : List (BitVec 64 × BitVec 64 × LkLevel × LkLevel) → Bool
  | [] => true
  | (_, _, a, b) :: rest => (a == b) && lkAllPairsEq rest

theorem lkAllPairsEq_append (s1 s2 : List (BitVec 64 × BitVec 64 × LkLevel × LkLevel)) :
    lkAllPairsEq (s1 ++ s2) = (lkAllPairsEq s1 && lkAllPairsEq s2) := by
  induction s1 with
  | nil => simp [lkAllPairsEq]
  | cons x rest ih =>
    rcases x with ⟨_, _, a, b⟩
    simp only [List.cons_append, lkAllPairsEq, ih, Bool.and_assoc]

theorem lkPairAddr0 (stk k : BitVec 64) (hk : k.toNat < 2 ^ 60) :
    stk + ((k <<< (1 : BitVec 64)) * (8 : BitVec 64)) = stk + BitVec.ofNat 64 (16 * k.toNat) := by
  have hsh : (k <<< (1 : BitVec 64)).toNat = 2 * k.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [bv64_mul8_eq (k <<< (1 : BitVec 64)) (by rw [hsh]; omega), hsh]
  congr 1; congr 1; omega

theorem lkPairAddr1 (stk k : BitVec 64) (hk : k.toNat < 2 ^ 60) :
    stk + (((k <<< (1 : BitVec 64)) + 1#64) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (16 * k.toNat + 8) := by
  have hsh : (k <<< (1 : BitVec 64)).toNat = 2 * k.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((k <<< (1 : BitVec 64)) + 1#64).toNat = 2 * k.toNat + 1 := by
    rw [BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [bv64_mul8_eq ((k <<< (1 : BitVec 64)) + 1#64) (by rw [hadd]; omega), hadd]
  congr 1; congr 1; omega

theorem lkPairStackPopPrep {α : Type} {rt stk top : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8}
    {mR m2 : Mem 64}
    (htopZ : top ≠ 0#64) (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60)
    (htotLen : 16 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm2 : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (lkPairWords st) ++ tail) ⋆ Eq mR) m2) :
    ∃ (stInit : List (BitVec 64 × BitVec 64 × α)) (pa pb : BitVec 64) (xLast : α),
      st = stInit ++ [(pa, pb, xLast)] ∧
      (top - 1#64).toNat = stInit.length ∧
      stk + (((top - 1#64) <<< (1 : BitVec 64)) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (16 * stInit.length) ∧
      stk + ((((top - 1#64) <<< (1 : BitVec 64)) + 1#64) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (16 * stInit.length + 8) ∧
      16 * stInit.length + (Int.toBytes 8 pa.toInt ++ Int.toBytes 8 pb.toInt ++ tail).length =
        rawCap ∧
      (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
        cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
        (bytes stk (bytes64 (lkPairWords stInit)) ⋆
         bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
         (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2 ∧
      (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
        bytes stk (bytes64 (lkPairWords stInit) ++
          (Int.toBytes 8 pa.toInt ++ Int.toBytes 8 pb.toInt ++ tail)) ⋆ Eq mR) m2 := by
  have htopPos : 0 < top.toNat := by
    cases Nat.eq_zero_or_pos top.toNat with
    | inl h0 => exact absurd (BitVec.eq_of_toNat_eq h0) htopZ
    | inr hp => exact hp
  have hstNe : st ≠ [] := fun h => by subst h; simp at hstlen; omega
  obtain ⟨stInit, ⟨pa, pb, xLast⟩, hstEq⟩ := list_exists_snoc hstNe
  subst hstEq
  have hinitLen : stInit.length = top.toNat - 1 := by
    simp only [List.length_append, List.length_singleton] at hstlen; omega
  have htopSub : (top - 1#64).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have haddr0 : stk + (((top - 1#64) <<< (1 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (16 * stInit.length) := by
    rw [lkPairAddr0 stk (top - 1#64) (by rw [htopSub]; omega), htopSub]
  have haddr1 : stk + ((((top - 1#64) <<< (1 : BitVec 64)) + 1#64) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (16 * stInit.length + 8) := by
    rw [lkPairAddr1 stk (top - 1#64) (by rw [htopSub]; omega), htopSub]
  have hpwLen : (lkPairWords stInit).length = 2 * stInit.length := lkPairWords_length stInit
  have hm2_st : (bytes stk (bytes64 ((lkPairWords stInit ++ [pa]) ++ [pb]) ++ tail) ⋆
      (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)) m2 := by
    have h1 : (bytes stk (bytes64 (lkPairWords (stInit ++ [(pa, pb, xLast)])) ++ tail) ⋆
        (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)) m2 :=
      sep_cast hm2 (by ac_rfl)
    rw [lkPairWords_append] at h1
    simpa [lkPairWords, List.append_assoc] using h1
  have hlenTot : 16 * (stInit.length + 1) + tail.length = rawCap := by
    simp only [List.length_append, List.length_singleton] at htotLen; omega
  have hp1 := bytes_u64_pop_split (stk := stk) (x := pb) (xs := lkPairWords stInit ++ [pa])
    (tail := tail) (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by rw [List.length_append, List.length_singleton, hpwLen]; omega) hm2_st
  have hm_mid := bytes_u64_pop_merge (stk := stk) (x := pb) (xs := lkPairWords stInit ++ [pa])
    (tail := tail) (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by rw [List.length_append, List.length_singleton, hpwLen]; omega) hp1
  have hp2 := bytes_u64_pop_split (stk := stk) (x := pa) (xs := lkPairWords stInit)
    (tail := Int.toBytes 8 pb.toInt ++ tail)
    (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by rw [List.length_append, Int.toBytes_length, hpwLen]; omega) hm_mid
  have hm_end := bytes_u64_pop_merge (stk := stk) (x := pa) (xs := lkPairWords stInit)
    (tail := Int.toBytes 8 pb.toInt ++ tail)
    (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by rw [List.length_append, Int.toBytes_length, hpwLen]; omega) hp2
  have hp1_idx : 8 * (lkPairWords stInit ++ [pa]).length = 16 * stInit.length + 8 := by
    rw [List.length_append, List.length_singleton, hpwLen]; omega
  have hp1_idx2 : 8 * ((lkPairWords stInit ++ [pa]).length + 1) = 16 * (stInit.length + 1) := by
    rw [List.length_append, List.length_singleton, hpwLen]; omega
  rw [hp1_idx, hp1_idx2] at hp1
  have hp1_a : (bytes stk (bytes64 (lkPairWords stInit ++ [pa])) ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2 :=
    sep_cast hp1 (by ac_rfl)
  have hp1_b : (bytes stk (bytes64 (lkPairWords stInit ++ [pa]) ++ []) ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2 := by
    simpa using hp1_a
  have hboth0 := bytes_u64_pop_split (stk := stk) (x := pa) (xs := lkPairWords stInit) (tail := [])
    (F := cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
      bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
      (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))
    (by simp [hpwLen]; omega) hp1_b
  rw [bytes_nil, show 8 * (lkPairWords stInit).length = 16 * stInit.length by rw [hpwLen]; omega]
    at hboth0
  have hboth : (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
      cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
      (bytes stk (bytes64 (lkPairWords stInit)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2 := by
    have h1 : (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
        (bytes stk (bytes64 (lkPairWords stInit)) ⋆
         (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
          bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
          (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)))) m2 := by
      have := sep_cast hboth0 (by ac_rfl :
        (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
          (bytes stk (bytes64 (lkPairWords stInit)) ⋆ emp ⋆
            (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
             bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
             (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)))) =
        ((cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
          (bytes stk (bytes64 (lkPairWords stInit)) ⋆
           (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
            bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
            (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)))) ⋆ emp))
      rwa [sep_emp] at this
    exact sep_cast h1 (by ac_rfl)
  refine ⟨stInit, pa, pb, xLast, rfl, htopSub, haddr0, haddr1, ?_, hboth, ?_⟩
  · simp only [List.length_append, Int.toBytes_length]; omega
  · have hmem : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
        bytes stk (bytes64 (lkPairWords stInit) ++
          (Int.toBytes 8 pa.toInt ++ (Int.toBytes 8 pb.toInt ++ tail))) ⋆ Eq mR) m2 :=
      sep_cast hm_end (by ac_rfl)
    simpa [List.append_assoc] using hmem

theorem lkPairStackPushPrep {α : Type} {rt stk top : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8}
    {mR m3 : Mem 64}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60)
    (htail16 : 16 ≤ tail.length) (htotLen : 16 * st.length + tail.length = rawCap)
    (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm3 : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (lkPairWords st) ++ tail) ⋆ Eq mR) m3) :
    ∃ v0 v1 : BitVec 64,
      stk + ((top <<< (1 : BitVec 64)) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (16 * st.length) ∧
      stk + (((top <<< (1 : BitVec 64)) + 1#64) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (16 * st.length + 8) ∧
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
        cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
        (bytes stk (bytes64 (lkPairWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
         (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m3 := by
  have hpwLen : (lkPairWords st).length = 2 * st.length := lkPairWords_length st
  obtain ⟨v0, hsp0⟩ := bytes_u64_push_split (stk := stk) (xs := lkPairWords st) (tail := tail)
    (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by omega) (by rw [hpwLen]; omega) (sep_cast hm3 (by ac_rfl))
  have hsp0' : (bytes (stk + BitVec.ofNat 64 (16 * st.length + 8)) (tail.drop 8) ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
       bytes stk (bytes64 (lkPairWords st)) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m3 := by
    rw [show 8 * (lkPairWords st).length = 16 * st.length by rw [hpwLen]; omega,
      show 8 * ((lkPairWords st).length + 1) = 16 * st.length + 8 by rw [hpwLen]; omega] at hsp0
    exact sep_cast hsp0 (by ac_rfl)
  have htail8' : 8 ≤ (tail.drop 8).length := by rw [List.length_drop]; omega
  rw [bytes_prefix (stk + BitVec.ofNat 64 (16 * st.length + 8)) (tail.drop 8) 8 htail8'
    (by rw [List.length_drop]; omega)] at hsp0'
  rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * st.length + 8 + 8 = 16 * (st.length + 1) by omega] at hsp0'
  have hsp1 : (bytes (stk + BitVec.ofNat 64 (16 * st.length + 8)) ((tail.drop 8).take 8) ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
       bytes stk (bytes64 (lkPairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m3 :=
    sep_cast hsp0' (by ac_rfl)
  obtain ⟨v1, hsp2⟩ := sep_ex_l.mp
    (sep_mono (fun _ h => bytes8_to_cell64 (List.length_take_of_le htail8') h) hsp1)
  have hsp2' : (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
       bytes stk (bytes64 (lkPairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m3 := hsp2
  refine ⟨v0, v1, ?_, ?_, sep_cast hsp2' (by ac_rfl)⟩
  · rw [lkPairAddr0 stk top htopLt, hstlen]
  · rw [lkPairAddr1 stk top htopLt, hstlen]

theorem lkPairStackPushFinish {α : Type} {rt stk pa pb : BitVec 64} {x : α}
    {regs : List RegionEntry} {live0 : AllocMap} {rawCap : Nat}
    {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8} {mR m4 : Mem 64}
    (htail16 : 16 ≤ tail.length) (htotLen : 16 * st.length + tail.length = rawCap)
    (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm4 : (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) pa ⋆
      cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) pb ⋆
      (bytes stk (bytes64 (lkPairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m4) :
    (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (lkPairWords (st ++ [(pa, pb, x)])) ++ tail.drop 16) ⋆ Eq mR) m4 := by
  have hpwLen : (lkPairWords st).length = 2 * st.length := lkPairWords_length st
  have h1 : (cell64 (stk + BitVec.ofNat 64 (8 * (lkPairWords st).length)) pa ⋆
      (bytes stk (bytes64 (lkPairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * ((lkPairWords st).length + 1))) [] ⋆
       (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) pb ⋆
        bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
        (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)))) m4 := by
    rw [bytes_nil, show 8 * (lkPairWords st).length = 16 * st.length by rw [hpwLen]; omega]
    have htmp : ((cell64 (stk + BitVec.ofNat 64 (16 * st.length)) pa ⋆
        cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) pb ⋆
        (bytes stk (bytes64 (lkPairWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
         (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) ⋆ emp) m4 := by
      rwa [sep_emp]
    exact sep_cast htmp (by ac_rfl)
  have hmA := bytes_u64_push_merge (stk := stk) (x := pa) (xs := lkPairWords st) (tail' := [])
    (F := cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) pb ⋆
      bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
      (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))
    (by simp [hpwLen]; omega) h1
  rw [List.append_nil] at hmA
  have h2 : (cell64 (stk + BitVec.ofNat 64 (8 * (lkPairWords st ++ [pa]).length)) pb ⋆
      (bytes stk (bytes64 (lkPairWords st ++ [pa])) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * ((lkPairWords st ++ [pa]).length + 1))) (tail.drop 16) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m4 := by
    rw [show 8 * (lkPairWords st ++ [pa]).length = 16 * st.length + 8 by
          rw [List.length_append, List.length_singleton, hpwLen]; omega,
      show 8 * ((lkPairWords st ++ [pa]).length + 1) = 16 * (st.length + 1) by
          rw [List.length_append, List.length_singleton, hpwLen]; omega]
    exact sep_cast hmA (by ac_rfl)
  have hmB := bytes_u64_push_merge (stk := stk) (x := pb) (xs := lkPairWords st ++ [pa])
    (tail' := tail.drop 16) (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by rw [List.length_append, List.length_singleton, hpwLen, List.length_drop]; omega) h2
  rw [lkPairWords_append]
  have hcast : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 ((lkPairWords st ++ [pa]) ++ [pb]) ++ tail.drop 16) ⋆ Eq mR) m4 :=
    sep_cast hmB (by ac_rfl)
  simpa [lkPairWords, List.append_assoc] using hcast

theorem lkPairStackReallocArith {cap : BitVec 64} (hcapPos : 0 < cap.toNat)
    (hcapLe : cap.toNat ≤ 0x02000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧
    (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * (16 : BitVec 64)).toNat = 16 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * (16 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hule : (cap <<< (1 : BitVec 64)).ule cap = false := by
    apply Bool.eq_false_iff.mpr; unfold BitVec.ule; rw [hncap]; simp; omega
  have hnewSz : ((cap <<< (1 : BitVec 64)) * (16 : BitVec 64)).toNat = 16 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (16 : BitVec 64).toNat = 16 from rfl,
      Nat.mul_comm _ 16, Nat.mod_eq_of_lt (by omega)]
  have hne : (cap <<< (1 : BitVec 64)) * (16 : BitVec 64) ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h; rw [hnewSz] at ht
    change 16 * (2 * cap.toNat) = 0 at ht; omega
  exact ⟨hncap, hule, hnewSz, hne⟩

theorem lkPairStackReallocFinish {α : Type} {rt stk np cap : BitVec 64} {regs' : List RegionEntry}
    {live0 : AllocMap} {rawCap newCap : Nat} {st : List (BitVec 64 × BitVec 64 × α)}
    {tail bs' : List UInt8} {mR m3 : Mem 64}
    (hlive : live0 stk = none) (hxle : 16 * st.length ≤ rawCap)
    (hnewSz : ((cap <<< (1 : BitVec 64)) * (16 : BitVec 64)).toNat = 16 * (2 * cap.toNat))
    (hxle2 : st.length ≤ cap.toNat)
    (hnewLe : ((cap <<< (OfNat.ofNat 1 : BitVec 64)) * (OfNat.ofNat 16 : BitVec 64)).toNat ≤
      newCap)
    (hbsLen' : bs'.length = newCap)
    (hlive' : (AllocMap.insert live0 stk rawCap).erase stk np = none)
    (hpre' : bs'.take (min rawCap
      ((cap <<< (OfNat.ofNat 1 : BitVec 64)) * (OfNat.ofNat 16 : BitVec 64)).toNat) =
      (bytes64 (lkPairWords st) ++ tail).take (min rawCap
      ((cap <<< (OfNat.ofNat 1 : BitVec 64)) * (OfNat.ofNat 16 : BitVec 64)).toNat))
    (hm3 : (MultiHeapInv rt regs'
      (((AllocMap.insert live0 stk rawCap).erase stk).insert np newCap) ⋆
      bytes np bs' ⋆ Eq mR) m3) :
    live0 np = none ∧ 16 * (2 * cap.toNat) ≤ newCap ∧
    16 * st.length + (bs'.drop (16 * st.length)).length = newCap ∧
    (MultiHeapInv rt regs' (AllocMap.insert live0 np newCap) ⋆
      bytes np (bytes64 (lkPairWords st) ++ bs'.drop (16 * st.length)) ⋆ Eq mR) m3 := by
  have heraseStk : (AllocMap.insert live0 stk rawCap).erase stk = live0 := by
    funext p; unfold AllocMap.erase AllocMap.insert
    by_cases hp : p = stk
    · subst hp; simp [hlive]
    · simp [hp]
  rw [heraseStk] at hlive' hm3
  have hnewLe' : 16 * (2 * cap.toNat) ≤ newCap := by
    change ((cap <<< (1 : BitVec 64)) * (16 : BitVec 64)).toNat ≤ newCap at hnewLe
    rwa [hnewSz] at hnewLe
  have hpwLen : 8 * (lkPairWords st).length = 16 * st.length := by
    rw [lkPairWords_length]; omega
  have hbsEq : bs' = bytes64 (lkPairWords st) ++ bs'.drop (16 * st.length) := by
    rw [← hpwLen]
    exact bytes_u64_realloc_eq hpre' (by omega)
      (by change _ ≤ ((cap <<< (1 : BitVec 64)) * (16 : BitVec 64)).toNat; rw [hnewSz]; omega)
  refine ⟨hlive', hnewLe', by rw [List.length_drop, hbsLen']; omega, ?_⟩
  rw [← hbsEq]; exact hm3

/-! ## 3. `lk_level_eq`, `lk_level_list_eq`, & `lk_level_subsumes` WP Proofs -/

@[expose] def lkLevelEqSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (la lb : LkLevel)
      (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      LkNatPairCompat NatAt mR ∧ LkLevelMemDet NatAt mR ∧
      lkLevelMemAt NatAt mR la a ∧ lkLevelMemAt NatAt mR lb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if la == lb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

private theorem lkLevel_beq_ne_of_data_ne {a b : LkLevel} (h : a.data ≠ b.data) :
    (a == b) = false :=
  beq_false_of_ne fun heq => h (congrArg LkLevel.data heq)

private theorem lkLevel_beq_ne_of_tag_ne {a b : LkLevel} (h : lkLevelTag a ≠ lkLevelTag b) :
    (a == b) = false :=
  beq_false_of_ne fun heq => h (congrArg lkLevelTag heq)

private theorem lkLevel_succ_beq (a b : LkLevel) :
    (LkLevel.succ a == LkLevel.succ b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne fun heq => h (by injection heq)]

private theorem lkLevel_param_beq (a b : LkName) :
    (LkLevel.param a == LkLevel.param b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne fun heq => h (by injection heq)]

private theorem lkLevel_mvar_beq (a b : LkName) :
    (LkLevel.mvar a == LkLevel.mvar b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne fun heq => h (by injection heq)]

private theorem lkLevel_max_beq (a1 a2 b1 b2 : LkLevel) :
    (LkLevel.max a1 a2 == LkLevel.max b1 b2) = ((a1 == b1) && (a2 == b2)) := by
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
  · subst h1; subst h2; simp
  · subst h1
    rw [beq_self_eq_true, beq_false_of_ne h2, Bool.true_and,
      beq_false_of_ne fun heq => by injection heq; contradiction]
  · subst h2
    rw [beq_false_of_ne h1, beq_self_eq_true, Bool.false_and,
      beq_false_of_ne fun heq => by injection heq; contradiction]
  · rw [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_and,
      beq_false_of_ne fun heq => by injection heq; contradiction]

private theorem lkLevel_imax_beq (a1 a2 b1 b2 : LkLevel) :
    (LkLevel.imax a1 a2 == LkLevel.imax b1 b2) = ((a1 == b1) && (a2 == b2)) := by
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
  · subst h1; subst h2; simp
  · subst h1
    rw [beq_self_eq_true, beq_false_of_ne h2, Bool.true_and,
      beq_false_of_ne fun heq => by injection heq; contradiction]
  · subst h2
    rw [beq_false_of_ne h1, beq_self_eq_true, Bool.false_and,
      beq_false_of_ne fun heq => by injection heq; contradiction]
  · rw [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_and,
      beq_false_of_ne fun heq => by injection heq; contradiction]

private theorem lkLevel_eq_succ_unpack {NatAt : BitVec 64 → Nat → Prop} {mR : Mem 64}
    {la lb : LkLevel} {ca cb : BitVec 64}
    (hta : lkLevelTag la = 1#32) (htb : lkLevelTag lb = 1#32)
    (ha : lkLevelMemAt NatAt mR la ca) (hb : lkLevelMemAt NatAt mR lb cb) :
    ∃ (a' b' : LkLevel) (hdrA hdrB : LeanObjHdr) (pa pb : BitVec 64) (RA RB : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ca hdrA ⋆ cell64 (ca + 8#64) pa ⋆
        cell64 (ca + 16#64) la.data ⋆ RA) mR ∧
      (LeanObjHdr.bytesRep.atPtr cb hdrB ⋆ cell64 (cb + 8#64) pb ⋆
        cell64 (cb + 16#64) lb.data ⋆ RB) mR ∧
      lkLevelMemAt NatAt mR a' pa ∧ lkLevelMemAt NatAt mR b' pb ∧
      (la == lb) = (a' == b') ∧
      lkLevelSize a' + lkLevelSize b' < lkLevelSize la + lkLevelSize lb := by
  cases la <;> simp [lkLevelTag] at hta
  cases lb <;> simp [lkLevelTag] at htb
  rcases ha with ⟨_, hdrA, pa, RA, _, _, hmA, ha'⟩
  rcases hb with ⟨_, hdrB, pb, RB, _, _, hmB, hb'⟩
  exact ⟨_, _, hdrA, hdrB, pa, pb, RA, RB, hmA, hmB, ha', hb', lkLevel_succ_beq _ _,
    by simp [lkLevelSize]; omega⟩

private theorem lkLevel_eq_name_unpack {NatAt : BitVec 64 → Nat → Prop} {mR : Mem 64}
    {la lb : LkLevel} {ca cb : BitVec 64}
    (hteq : lkLevelTag la = lkLevelTag lb)
    (hnm : lkLevelTag la = 4#32 ∨ lkLevelTag la = 5#32)
    (ha : lkLevelMemAt NatAt mR la ca) (hb : lkLevelMemAt NatAt mR lb cb) :
    ∃ (na nb : LkName) (hdrA hdrB : LeanObjHdr) (npa npb : BitVec 64) (RA RB : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ca hdrA ⋆ cell64 (ca + 8#64) npa ⋆
        cell64 (ca + 16#64) la.data ⋆ RA) mR ∧
      (LeanObjHdr.bytesRep.atPtr cb hdrB ⋆ cell64 (cb + 8#64) npb ⋆
        cell64 (cb + 16#64) lb.data ⋆ RB) mR ∧
      lkNameMemAt NatAt mR na npa ∧ lkNameMemAt NatAt mR nb npb ∧
      (la == lb) = (na == nb) := by
  cases la with
  | zero | succ _ | max _ _ | imax _ _ => simp [lkLevelTag] at hnm
  | param na =>
    cases lb <;> simp [lkLevelTag] at hteq
    rcases ha with ⟨_, hdrA, npa, RA, _, _, hmA, hna⟩
    rcases hb with ⟨_, hdrB, npb, RB, _, _, hmB, hnb⟩
    exact ⟨na, _, hdrA, hdrB, npa, npb, RA, RB, hmA, hmB, hna, hnb, lkLevel_param_beq _ _⟩
  | mvar na =>
    cases lb <;> simp [lkLevelTag] at hteq
    rcases ha with ⟨_, hdrA, npa, RA, _, _, hmA, hna⟩
    rcases hb with ⟨_, hdrB, npb, RB, _, _, hmB, hnb⟩
    exact ⟨na, _, hdrA, hdrB, npa, npb, RA, RB, hmA, hmB, hna, hnb, lkLevel_mvar_beq _ _⟩

private theorem lkLevel_eq_bin_unpack {NatAt : BitVec 64 → Nat → Prop} {mR : Mem 64}
    {la lb : LkLevel} {ca cb : BitVec 64}
    (hteq : lkLevelTag la = lkLevelTag lb)
    (hbin : lkLevelTag la = 2#32 ∨ lkLevelTag la = 3#32)
    (ha : lkLevelMemAt NatAt mR la ca) (hb : lkLevelMemAt NatAt mR lb cb) :
    ∃ (a1 a2 b1 b2 : LkLevel) (hdrA hdrB : LeanObjHdr) (ap1 ap2 bp1 bp2 : BitVec 64)
      (RA RB : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ca hdrA ⋆ cell64 (ca + 8#64) ap1 ⋆ cell64 (ca + 16#64) ap2 ⋆
        cell64 (ca + 24#64) la.data ⋆ RA) mR ∧
      (LeanObjHdr.bytesRep.atPtr cb hdrB ⋆ cell64 (cb + 8#64) bp1 ⋆ cell64 (cb + 16#64) bp2 ⋆
        cell64 (cb + 24#64) lb.data ⋆ RB) mR ∧
      lkLevelMemAt NatAt mR a1 ap1 ∧ lkLevelMemAt NatAt mR a2 ap2 ∧
      lkLevelMemAt NatAt mR b1 bp1 ∧ lkLevelMemAt NatAt mR b2 bp2 ∧
      (la == lb) = ((a1 == b1) && (a2 == b2)) ∧
      lkLevelSize a1 + lkLevelSize b1 + (lkLevelSize a2 + lkLevelSize b2) <
        lkLevelSize la + lkLevelSize lb := by
  cases la with
  | zero | succ _ | param _ | mvar _ => simp [lkLevelTag] at hbin
  | max a1 a2 =>
    cases lb <;> simp [lkLevelTag] at hteq
    rcases ha with ⟨_, hdrA, ap1, ap2, RA, _, _, hmA, ha1, ha2⟩
    rcases hb with ⟨_, hdrB, bp1, bp2, RB, _, _, hmB, hb1, hb2⟩
    exact ⟨a1, a2, _, _, hdrA, hdrB, ap1, ap2, bp1, bp2, RA, RB, hmA, hmB, ha1, ha2, hb1, hb2,
      lkLevel_max_beq _ _ _ _, by simp [lkLevelSize]; omega⟩
  | imax a1 a2 =>
    cases lb <;> simp [lkLevelTag] at hteq
    rcases ha with ⟨_, hdrA, ap1, ap2, RA, _, _, hmA, ha1, ha2⟩
    rcases hb with ⟨_, hdrB, bp1, bp2, RB, _, _, hmB, hb1, hb2⟩
    exact ⟨a1, a2, _, _, hdrA, hdrB, ap1, ap2, bp1, bp2, RA, RB, hmA, hmB, ha1, ha2, hb1, hb2,
      lkLevel_imax_beq _ _ _ _, by simp [lkLevelSize]; omega⟩

private theorem lkLevel_eq_zero_of_tag0 {NatAt : BitVec 64 → Nat → Prop} {mR : Mem 64}
    {la lb : LkLevel} {ca cb : BitVec 64}
    (hta : lkLevelTag la = 0#32) (htb : lkLevelTag lb = 0#32)
    (ha : lkLevelMemAt NatAt mR la ca) (hb : lkLevelMemAt NatAt mR lb cb) :
    la = lb ∧ ca = cb := by
  cases la <;> simp [lkLevelTag] at hta
  cases lb <;> simp [lkLevelTag] at htb
  exact ⟨rfl, ha.trans hb.symm⟩

private theorem lkLevelTag_cases (u : LkLevel) :
    lkLevelTag u = 0#32 ∨ lkLevelTag u = 1#32 ∨ lkLevelTag u = 2#32 ∨
    lkLevelTag u = 3#32 ∨ lkLevelTag u = 4#32 ∨ lkLevelTag u = 5#32 := by
  cases u <;> simp [lkLevelTag]

private theorem lkLevelEq_pop_meta {la lb la' lb' la0 lb0 : LkLevel}
    {pa pb : BitVec 64} {stInit : List (BitVec 64 × BitVec 64 × LkLevel × LkLevel)}
    (hcurEq : (la == lb) = true)
    (hinv : ((la == lb) && lkAllPairsEq (stInit ++ [(pa, pb, la', lb')])) = (la0 == lb0)) :
    ((la' == lb') && lkAllPairsEq stInit) = (la0 == lb0) ∧
    lkLevelSize la' + lkLevelSize lb' + lkPairSizeSum stInit <
      lkLevelSize la + lkLevelSize lb + lkPairSizeSum (stInit ++ [(pa, pb, la', lb')]) := by
  refine ⟨?_, ?_⟩
  · rw [hcurEq, Bool.true_and, lkAllPairsEq_append] at hinv
    simp only [lkAllPairsEq, Bool.and_true] at hinv
    rw [Bool.and_comm]; exact hinv
  · rw [lkPairSizeSum_append]; simp only [lkPairSizeSum]
    have := lkLevelSize_pos la; have := lkLevelSize_pos lb; omega

private theorem lkLevelEq_push_meta {la lb a1 a2 b1 b2 la0 lb0 : LkLevel}
    {ap2 bp2 top : BitVec 64} {st : List (BitVec 64 × BitVec 64 × LkLevel × LkLevel)}
    (htopLt : top.toNat + 1 < 2 ^ 64)
    (hinv : ((la == lb) && lkAllPairsEq st) = (la0 == lb0))
    (hbeq : (la == lb) = ((a1 == b1) && (a2 == b2)))
    (hlt : lkLevelSize a1 + lkLevelSize b1 + (lkLevelSize a2 + lkLevelSize b2) <
      lkLevelSize la + lkLevelSize lb) :
    (top + 1#64).toNat = top.toNat + 1 ∧
    ((a1 == b1) && lkAllPairsEq (st ++ [(ap2, bp2, a2, b2)])) = (la0 == lb0) ∧
    lkLevelSize a1 + lkLevelSize b1 + lkPairSizeSum (st ++ [(ap2, bp2, a2, b2)]) <
      lkLevelSize la + lkLevelSize lb + lkPairSizeSum st := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt htopLt]
  · rw [lkAllPairsEq_append]; simp only [lkAllPairsEq, Bool.and_true]
    rw [← hinv, hbeq]
    cases (a1 == b1) <;> cases (a2 == b2) <;> cases lkAllPairsEq st <;> rfl
  · rw [lkPairSizeSum_append]; simp only [lkPairSizeSum]; omega

private theorem lkLevelEq_cap_ult_iff (cap : BitVec 64) :
    ((0x01000000#64 : BitVec 64).ult (cap <<< (1 : BitVec 64)) = true ↔
      0x01000000 < (cap <<< (1 : BitVec 64)).toNat) ∧
    ((0x01000000#64 : BitVec 64).ult (cap <<< (1 : BitVec 64)) = false ↔
      ¬ 0x01000000 < (cap <<< (1 : BitVec 64)).toNat) := by
  unfold BitVec.ult
  rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
  exact ⟨decide_eq_true_iff, decide_eq_false_iff_not⟩

private theorem lkLevelEq_pop_reassoc {rt stk pa pb : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {α : Type}
    {stInit : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8} {mR m2 : Mem 64}
    (hm2_pop : (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
      cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
      (bytes stk (bytes64 (lkPairWords stInit)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2) :
    (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
       bytes stk (bytes64 (lkPairWords stInit)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2 ∧
    (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) pb ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) pa ⋆
       bytes stk (bytes64 (lkPairWords stInit)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2 :=
  ⟨sep_cast hm2_pop (by ac_rfl), sep_cast hm2_pop (by ac_rfl)⟩

private theorem lkLevelEq_push_reassoc1 {rt stk ap2 v1 : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {α : Type}
    {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8} {mR m4 : Mem 64}
    (hm4 : (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) ap2 ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
       bytes stk (bytes64 (lkPairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m4) :
    (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) ap2 ⋆
       bytes stk (bytes64 (lkPairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m4 ∧
    ((cell64 (stk + BitVec.ofNat 64 (16 * st.length)) ap2 ⋆
      cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
      bytes stk (bytes64 (lkPairWords st)) ⋆
      bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
      MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap)) ⋆ Eq mR) m4 :=
  ⟨sep_cast hm4 (by ac_rfl), sep_cast hm4 (by ac_rfl)⟩

theorem lk_level_eq_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkLevelEqSpec xs m Q X → Func.wp Γ lk_level_eq.body xs m Q X := by
  dsimp [lk_level_eq]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X ⟨NatAt, la0, lb0, regs0, live0, mR, hm0, hC, hDet,
    ha0, hb0, hQ0⟩
  unfold Func.wp lk_level_eq_body
  have hQ0_same : ∀ res, (res = (if la0 == lb0 then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m0 := fun res hres => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 hres
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkLevel × LkLevel)
    (fun s => (s.1, s.2.1, ()))
    (fun s m' =>
      let (ca0, cb0, la, lb) := s
      m0 = m' ∧ lkLevelMemAt NatAt mR la ca0 ∧ lkLevelMemAt NatAt mR lb cb0 ∧
      (la == lb) = (la0 == lb0))
    ?_ ?_
  · rintro _Jb ⟨ca0, cb0, la1, lb1⟩ m' ⟨rfl, hla1, hlb1, hinv1⟩
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
      rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1, _, _, _, hfit1,
        hlive1, hm1⟩)
      · have hQ : Q (2#32, ()) m1 :=
          hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1 (Or.inr rfl)
        sym => fsteps; tactic => exact hQ
      · obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack
          (sep_cast hm1 (by ac_rfl) : (region raw ac1 ⋆
            (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1)
        have hcap1_le : 256 ≤ ac1 := by
          simpa [show ((16 : BitVec 64) * (16 : BitVec 64)).toNat = 256 by decide] using hac1
        have hm1' : (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆
            bytes raw (bytes64 (lkPairWords ([] : List (BitVec 64 × BitVec 64 ×
              LkLevel × LkLevel))) ++ bs1) ⋆ Eq mR) m1 := sep_cast hm1r (by ac_rfl)
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64, i64, i64, i64])
            (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
              LkLevel × LkLevel × List (BitVec 64 × BitVec 64 × LkLevel × LkLevel) ×
              List RegionEntry × Nat × List UInt8)
            (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
            (fun s => lkLevelSize s.2.2.2.2.2.1 + lkLevelSize s.2.2.2.2.2.2.1 +
              lkPairSizeSum s.2.2.2.2.2.2.2.1)
            (fun s =>
              let (ca, cb, cap, stk, top, la, lb, st, regs, rawCap, tail) := s
              SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ live0 stk = none ∧
              st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧ 0 < cap.toNat ∧
              cap.toNat ≤ 0x02000000 ∧ 16 * cap.toNat ≤ rawCap ∧
              16 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64 ∧
              lkLevelMemAt NatAt mR la ca ∧ lkLevelMemAt NatAt mR lb cb ∧
              (∀ e ∈ st, lkLevelMemAt NatAt mR e.2.2.1 e.1 ∧
                lkLevelMemAt NatAt mR e.2.2.2 e.2.1) ∧
              ((la == lb) && lkAllPairsEq st) = (la0 == lb0))
            (fun s =>
              let (_, _, _, stk, _, _, _, st, regs, rawCap, tail) := s
              MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                bytes stk (bytes64 (lkPairWords st) ++ tail) ⋆ Eq mR) emp
            (fun _L2 hL2 => hL2 (ca0, cb0, 16#64, raw, 0#64, la1, lb1, [], regs1, ac1, bs1) m1
              ⟨hgeom1, hraw0, hlive1, rfl, by decide, by decide, by decide, hcap1_le,
                by simp [hbs1Len], hfit1, hla1, hlb1, fun _ h => by simp at h,
                by simpa [lkAllPairsEq] using hinv1⟩ (by rw [sep_emp]; exact hm1'))
            fun _L2 ⟨ca, cb, cap, stk, top, la, lb, st, regs, rawCap, tail⟩ m2
              ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen, hfit,
               hla, hlb, hstMem, hinv⟩ hm2 ih => ?_
          rw [sep_emp] at hm2; simp only [Blocks.get]
          have hlenBs : (bytes64 (lkPairWords st) ++ tail).length = rawCap := by
            rw [List.length_append, bytes64_length, lkPairWords_length]; omega
          have hm2_R : ((MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
              bytes stk (bytes64 (lkPairWords st) ++ tail)) ⋆ Eq mR) m2 := sep_cast hm2 (by ac_rfl)
          t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          refine wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := Unit)
            (fun _ => (ca, cb, cap, stk, top, ()))
            (fun _ m' => m2 = m' ∧ (la == lb) = true)
            (fun _Jp _ m' ⟨hm', hcurEq⟩ => ?_) (fun Jp hJp => ?_)
          · subst hm'
            by_cases htopZ : top = 0#64
            · subst htopZ
              have hstNil : st = [] := List.eq_nil_of_length_eq_zero hstlen; subst hstNil
              have h0T : (la0 == lb0) = true := by simpa [hcurEq, lkAllPairsEq] using hinv.symm
              clear ih
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hFree
                refine lkStackFreeSpec hstk0 hlive hlenBs hm2 fun regs' m3 hgeom' hm3 => ?_
                have hQ3 : Q (1#32, ()) m3 := hQ0 1#32 regs' m3
                  (SameRegionsGeom.trans hgeom hgeom') hm3 (Or.inl (by rw [h0T]; rfl))
                sym => fsteps; tactic => exact hQ3
            · obtain ⟨stInit, pa, pb, ⟨la', lb'⟩, hstEq, htopSub, haddr0, haddr1, htailLen',
                  hm2_pop, hpopMem'⟩ :=
                lkPairStackPopPrep htopZ hstlen (by omega) htotLen hfit hm2
              subst hstEq
              obtain ⟨hinv', hmeas⟩ := lkLevelEq_pop_meta hcurEq hinv
              obtain ⟨hm2_pop0, hm2_pop1⟩ := lkLevelEq_pop_reassoc hm2_pop
              have hih := ih (pa, pb, cap, stk, top - 1#64, la', lb', stInit, regs, rawCap,
                  Int.toBytes 8 pa.toInt ++ Int.toBytes 8 pb.toInt ++ tail) m2 hmeas
                ⟨hgeom, hstk0, hlive, htopSub.symm,
                  by rw [htopSub]; simp only [List.length_append, List.length_singleton]
                       at hstlen; omega,
                  hcapPos, hcapLe, hrawCap, htailLen', hfit,
                  (hstMem (pa, pb, la', lb') (by simp)).1,
                  (hstMem (pa, pb, la', lb') (by simp)).2,
                  fun e he => hstMem e (List.mem_append_left _ he), hinv'⟩
                (by rw [sep_emp]; exact hpopMem')
              clear ih hm2 hm2_R hpopMem' hm2_pop
              t_wp_unfold; refine ⟨fun h => absurd h htopZ, fun _ => ?_⟩
              refine load_cell64_step _ hm2_pop0 haddr0 ?_
              exact load_cell64_step _ hm2_pop1 haddr1 hih
          · by_cases hptr : ca = cb
            · subst hptr
              have heq : la = lb := hDet ca la lb hla hlb
              have hJp' := hJp () m2 ⟨rfl, by subst heq; simp⟩
              clear ih; sym => fsteps; tactic => exact hJp'
            · sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
                refine lkLevelMemAt_data_lift hm2_R hla ?_
                apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
                refine lkLevelMemAt_data_lift hm2_R hlb ?_
                by_cases hdeq : la.data = lb.data
                · rw [hdeq]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine lkLevelMemAt_lift hm2_R hla ?_
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine lkLevelMemAt_lift hm2_R hlb ?_
                    by_cases hteq : lkLevelTag la = lkLevelTag lb
                    · rw [← hteq]
                      by_cases ht1 : lkLevelTag la = 1#32
                      · obtain ⟨a', b', hdrA, hdrB, pa, pb, RA, RB, hmA, hmB, ha', hb',
                            hbeq, hlt⟩ :=
                          lkLevel_eq_succ_unpack ht1 (hteq.symm.trans ht1) hla hlb
                        rw [ht1]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGet
                          refine lkCtorGet0_un_lift hmA hm2_R ?_
                          apply wp_call_of_spec; apply hGet
                          refine lkCtorGet0_un_lift hmB hm2_R ?_
                          exact ih (pa, pb, cap, stk, top, a', b', st, regs, rawCap, tail)
                            m2 (by dsimp only; omega)
                            ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe,
                              hrawCap, htotLen, hfit, ha', hb', hstMem, by rwa [← hbeq]⟩
                            (by rw [sep_emp]; exact hm2)
                      · sym => fsteps_nogrp; ftactic =>
                          refine wp_join_state (ts := [i64, i64, i64, i64, i64])
                            (α := Unit) (fun _ => (ca, cb, cap, stk, top, ()))
                            (fun _ m' => m2 = m' ∧ (la == lb) = true)
                            (fun _ _ m' h => hJp () m' h) (fun Jp2 hJp2 => ?_)
                          refine wp_join_state0 (α := Unit)
                            (fun _ m' => m2 = m' ∧
                              (lkLevelTag la = 4#32 ∨ lkLevelTag la = 5#32)) ?_ ?_
                          · rintro _Jn _ _ ⟨rfl, hnm⟩
                            obtain ⟨na, nb, hdrA, hdrB, npa, npb, RA, RB, hmA, hmB,
                                hna, hnb, hbeq⟩ := lkLevel_eq_name_unpack hteq hnm hla hlb
                            apply wp_call_of_spec; apply hGet
                            refine lkCtorGet0_un_lift hmA hm2_R ?_
                            apply wp_call_of_spec; apply hGet
                            refine lkCtorGet0_un_lift hmB hm2_R ?_
                            apply wp_call_of_spec; apply hNEq
                            dsimp only [vals, Arg.val, lkNameEqSpec]
                            refine ⟨NatAt, na, nb, lkNatPairCompat_lift_m hm2_R hC,
                              lkNameMemDet_of_nat_det hC.2, lkNameMemAt_lift_m hm2_R hna,
                              lkNameMemAt_lift_m hm2_R hnb, ?_⟩
                            cases hne : (na == nb) with
                            | true =>
                              simp only [↓reduceIte]
                              have hJp2' := hJp2 () m2 ⟨rfl, by rwa [hbeq]⟩
                              clear ih; sym => fsteps; tactic => exact hJp2'
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              have h0F : (la0 == lb0) = false := by
                                rw [← hinv, hbeq, hne, Bool.false_and]
                              clear ih
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hFree
                                refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                                  fun regs' m3 hgeom' hm3 => ?_
                                have hQ3 : Q (0#32, ()) m3 := hQ0 0#32 regs' m3
                                  (SameRegionsGeom.trans hgeom hgeom') hm3
                                  (Or.inl (by rw [h0F]; rfl))
                                sym => fsteps; tactic => exact hQ3
                          · intro Jn hJn
                            by_cases hbin0 : lkLevelTag la = 2#32 ∨ lkLevelTag la = 3#32
                            · have hne4 : lkLevelTag la ≠ 4#32 := by
                                rcases hbin0 with h | h <;> rw [h] <;> decide
                              have hne5 : lkLevelTag la ≠ 5#32 := by
                                rcases hbin0 with h | h <;> rw [h] <;> decide
                              dsimp only [lkLevelTag] at hne4 hne5
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_state0 (α := Unit)
                                  (fun _ m' => m2 = m' ∧
                                    (lkLevelTag la = 2#32 ∨ lkLevelTag la = 3#32)) ?_ ?_
                                · rintro _Jb2 _ _ ⟨rfl, hbin⟩
                                  obtain ⟨a1, a2, b1, b2, hdrA, hdrB, ap1, ap2, bp1, bp2,
                                      RA, RB, hmA, hmB, ha1, ha2, hb1, hb2, hbeq, hlt⟩ :=
                                    lkLevel_eq_bin_unpack hteq hbin hla hlb
                                  refine wp_join_state (ts := [i64, i64])
                                    (α := BitVec 64 × BitVec 64 × List RegionEntry ×
                                      Nat × List UInt8)
                                    (fun s => (s.1, s.2.1, ()))
                                    (fun s m3 =>
                                      let (cap', stk', regs', rawCap', tail') := s
                                      SameRegionsGeom regs0 regs' ∧
                                      stk' ≠ 0#64 ∧ live0 stk' = none ∧
                                      top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
                                      cap'.toNat ≤ 0x02000000 ∧ 16 * cap'.toNat ≤ rawCap' ∧
                                      16 * st.length + tail'.length = rawCap' ∧
                                      stk'.toNat + rawCap' < 2 ^ 64 ∧
                                      (MultiHeapInv rt regs'
                                        (AllocMap.insert live0 stk' rawCap') ⋆
                                        bytes stk' (bytes64 (lkPairWords st) ++ tail') ⋆
                                        Eq mR) m3) ?_ ?_
                                  · rintro _Jg ⟨cap', stk', regs', rawCap', tail'⟩ m3
                                      ⟨hgeom', hstk0', hlive', htopLt', hcapPos', hcapLe',
                                        hrawCap', htotLen', hfit', hm3⟩
                                    dsimp only [Blocks.get]
                                    have hm3_R : ((MultiHeapInv rt regs'
                                        (AllocMap.insert live0 stk' rawCap') ⋆
                                        bytes stk' (bytes64 (lkPairWords st) ++ tail')) ⋆
                                        Eq mR) m3 := sep_cast hm3 (by ac_rfl)
                                    have htail16 : 16 ≤ tail'.length := by omega
                                    obtain ⟨v0, v1, haddr0, haddr1, hm3_sp⟩ :=
                                      lkPairStackPushPrep hstlen (by omega) htail16
                                        htotLen' hfit' hm3
                                    have hm3_sp0 : (cell64 (stk' + BitVec.ofNat 64
                                        (16 * st.length)) v0 ⋆
                                        (cell64 (stk' + BitVec.ofNat 64 (16 * st.length + 8))
                                          v1 ⋆ bytes stk' (bytes64 (lkPairWords st)) ⋆
                                         bytes (stk' + BitVec.ofNat 64 (16 * (st.length + 1)))
                                           (tail'.drop 16) ⋆
                                         (MultiHeapInv rt regs'
                                           (AllocMap.insert live0 stk' rawCap') ⋆ Eq mR))) m3 :=
                                      sep_cast hm3_sp (by ac_rfl)
                                    clear hm3 hm3_sp
                                    sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      refine lkCtorGet1_bin_lift hmA hm3_R ?_
                                      t_wp_unfold
                                      refine store_cell64_step _ ap2 hm3_sp0 haddr0
                                        fun m4 hm4 => ?_
                                      obtain ⟨hm4_1, hm4_R⟩ := lkLevelEq_push_reassoc1 hm4
                                      clear hm3_R hm4
                                      sym => fsteps_nogrp; ftactic =>
                                        apply wp_call_of_spec; apply hGet
                                        refine lkCtorGet1_bin_lift hmB hm4_R ?_
                                        t_wp_unfold
                                        refine store_cell64_step _ bp2 hm4_1 haddr1
                                          fun m5 hm5 => ?_
                                        have hm5' := lkPairStackPushFinish (x := (a2, b2))
                                          htail16 htotLen' hfit' (sep_cast hm5 (by ac_rfl))
                                        have hm5_R : ((MultiHeapInv rt regs'
                                            (AllocMap.insert live0 stk' rawCap') ⋆
                                            bytes stk' (bytes64 (lkPairWords (st ++
                                              [(ap2, bp2, a2, b2)])) ++ tail'.drop 16)) ⋆
                                            Eq mR) m5 := sep_cast hm5' (by ac_rfl)
                                        clear hm4_1 hm4_R hm5
                                        sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; apply hGet
                                          refine lkCtorGet0_bin_lift hmA hm5_R ?_
                                          apply wp_call_of_spec; apply hGet
                                          refine lkCtorGet0_bin_lift hmB hm5_R ?_
                                          obtain ⟨htop1, hinv', hmeas⟩ :=
                                            lkLevelEq_push_meta (top := top) (by omega)
                                              hinv hbeq hlt
                                          exact ih (ap1, bp1, cap', stk', top + 1#64, a1, b1,
                                              st ++ [(ap2, bp2, a2, b2)], regs', rawCap',
                                              tail'.drop 16) m5 (by dsimp only; omega)
                                            ⟨hgeom', hstk0', hlive', by simp [htop1, hstlen],
                                              by rw [htop1]; omega, hcapPos', hcapLe', hrawCap',
                                              by simp [List.length_drop]; omega, hfit',
                                              ha1, hb1,
                                              fun e he => by
                                                rcases List.mem_append.mp he with h1 | h2
                                                · exact hstMem e h1
                                                · simp at h2; subst h2; exact ⟨ha2, hb2⟩,
                                              hinv'⟩
                                            (by rw [sep_emp]; exact hm5')
                                  · intro Jg hJg
                                    by_cases hfull : cap = top
                                    · subst hfull
                                      obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ :=
                                        lkPairStackReallocArith hcapPos hcapLe
                                      sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_state0 (α := Unit) (fun _ m' => m2 = m')
                                          (fun _Jo _ m' hm' => by
                                            subst hm'
                                            apply wp_call_of_spec; apply hFree
                                            refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                                              fun regs' m3 hgeom' hm3 => ?_
                                            have hQ3 : Q (2#32, ()) m3 := hQ0 2#32 regs' m3
                                              (SameRegionsGeom.trans hgeom hgeom') hm3
                                              (Or.inr rfl)
                                            sym => fsteps; tactic => exact hQ3)
                                          (fun Jo hJo => ?_)
                                        by_cases htooBig :
                                            0x01000000 < (cap <<< (1 : BitVec 64)).toNat
                                        · have hbig := (lkLevelEq_cap_ult_iff cap).1.mpr htooBig
                                          have hJo' := hJo () m2 rfl
                                          sym => fsteps; tactic => exact hJo'
                                        · have hbig := (lkLevelEq_cap_ult_iff cap).2.mpr htooBig
                                          sym => fsteps_nogrp; ftactic =>
                                            apply wp_call_of_spec; apply hRealloc
                                            dsimp only [vals, Arg.val, c0MheapReallocSpec]
                                            rw [ite_eq_right hstk0]
                                            refine ⟨regs, AllocMap.insert live0 stk rawCap,
                                              Eq mR, rawCap, bytes64 (lkPairWords st) ++ tail,
                                              by simp [AllocMap.insert], hlenBs, hm2, ?_⟩
                                            split
                                            · rename_i hz; exact absurd hz hnewSzNe
                                            rintro np m3 (⟨rfl, _, hm3⟩ | ⟨regs', newCap, bs',
                                              hgeom', hnp0, _, hnewLe, _, _, _, hfit', hlive',
                                              hbsLen', hpre', hm3⟩)
                                            · sym => fsteps_nogrp; ftactic =>
                                                apply wp_call_of_spec; apply hFree
                                                refine lkStackFreeSpec hstk0 hlive hlenBs hm3
                                                  fun regs' m4 hgeom' hm4 => ?_
                                                have hQ4 : Q (2#32, ()) m4 := hQ0 2#32 regs' m4
                                                  (SameRegionsGeom.trans hgeom hgeom') hm4
                                                  (Or.inr rfl)
                                                sym => fsteps; tactic => exact hQ4
                                            · obtain ⟨hlive0', hnewLe', htotLen', hm3'⟩ :=
                                                lkPairStackReallocFinish hlive (by omega)
                                                  hnewSz (by omega) hnewLe hbsLen' hlive'
                                                  hpre' hm3
                                              have hJg' := hJg (cap <<< (1 : BitVec 64), np,
                                                  regs', newCap, bs'.drop (16 * st.length)) m3
                                                ⟨SameRegionsGeom.trans hgeom hgeom', hnp0,
                                                  hlive0', by rw [hncap]; omega,
                                                  by rw [hncap]; omega, by rw [hncap]; omega,
                                                  by rw [hncap]; omega, htotLen', hfit', hm3'⟩
                                              sym => fsteps; tactic => exact hJg'
                                    · have htopLt : top.toNat < cap.toNat := by
                                        have : top.toNat ≠ cap.toNat :=
                                          fun h => hfull (BitVec.eq_of_toNat_eq h.symm)
                                        omega
                                      have hJg' := hJg (cap, stk, regs, rawCap, tail) m2
                                        ⟨hgeom, hstk0, hlive, htopLt, hcapPos, hcapLe,
                                          hrawCap, htotLen, hfit, hm2⟩
                                      sym => fsteps; tactic => exact hJg'
                                · intro Jb2 hJb2
                                  have hJb2' := hJb2 () m2 ⟨rfl, hbin0⟩
                                  rcases hbin0 with ht2 | ht3
                                  · rw [ht2]; sym => fsteps; tactic => exact hJb2'
                                  · rw [ht3]; sym => fsteps; tactic => exact hJb2'
                            · rcases lkLevelTag_cases la with ht0 | ht1' | ht2 | ht3 | ht4 | ht5
                              · exfalso
                                exact hptr (lkLevel_eq_zero_of_tag0 ht0 (hteq.symm.trans ht0)
                                  hla hlb).2
                              · exact absurd ht1' ht1
                              · exact absurd (Or.inl ht2) hbin0
                              · exact absurd (Or.inr ht3) hbin0
                              · have h4 := ht4; dsimp only [lkLevelTag] at h4; rw [h4]
                                have hJn' := hJn () m2 ⟨rfl, Or.inl ht4⟩
                                sym => fsteps; tactic => exact hJn'
                              · have h5 := ht5; dsimp only [lkLevelTag] at h5; rw [h5]
                                have hJn' := hJn () m2 ⟨rfl, Or.inr ht5⟩
                                sym => fsteps; tactic => exact hJn'
                    · have h0F : (la0 == lb0) = false := by
                        rw [← hinv, lkLevel_beq_ne_of_tag_ne hteq, Bool.false_and]
                      clear ih
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hFree
                        refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                          fun regs' m3 hgeom' hm3 => ?_
                        have hQ3 : Q (0#32, ()) m3 := hQ0 0#32 regs' m3
                          (SameRegionsGeom.trans hgeom hgeom') hm3 (Or.inl (by rw [h0F]; rfl))
                        sym => fsteps; tactic => exact hQ3
                · have h0F : (la0 == lb0) = false := by
                    rw [← hinv, lkLevel_beq_ne_of_data_ne hdeq, Bool.false_and]
                  clear ih
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hFree
                    refine lkStackFreeSpec hstk0 hlive hlenBs hm2 fun regs' m3 hgeom' hm3 => ?_
                    have hQ3 : Q (0#32, ()) m3 := hQ0 0#32 regs' m3
                      (SameRegionsGeom.trans hgeom hgeom') hm3 (Or.inl (by rw [h0F]; rfl))
                    sym => fsteps; tactic => exact hQ3
  · intro Jb hJb
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkLevel × LkLevel)
      (fun s => (s.1, s.2.1, ())) (fun s => lkLevelSize s.2.2.1 + lkLevelSize s.2.2.2)
      (fun s => lkLevelMemAt NatAt mR s.2.2.1 s.1 ∧ lkLevelMemAt NatAt mR s.2.2.2 s.2.1 ∧
        (s.2.2.1 == s.2.2.2) = (la0 == lb0)) (fun _ => Eq m0) emp
      (fun _L hL => hL (a0, b0, la0, lb0) m0 ⟨ha0, hb0, rfl⟩ (by rw [sep_emp]))
      fun _L ⟨ca, cb, la, lb⟩ m1 ⟨hla, hlb, hinv⟩ hm1 ih0 => ?_
    rw [sep_emp] at hm1; subst hm1; simp only [Blocks.get]
    t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    by_cases hptr : ca = cb
    · subst hptr; have heq : la = lb := hDet ca la lb hla hlb
      subst heq; simp only [beq_self_eq_true] at hinv
      have hQ : Q (1#32, ()) m0 := hQ0_same 1#32 (Or.inl (by rw [← hinv]; rfl))
      clear ih0; exact ⟨fun _ => hQ, fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h hptr, fun _ => ?_⟩
      apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
      refine lkLevelMemAt_data_lift hm0 hla ?_
      apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
      refine lkLevelMemAt_data_lift hm0 hlb ?_
      by_cases hdeq : la.data = lb.data
      · rw [hdeq]; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hla ?_
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlb ?_
          by_cases hteq : lkLevelTag la = lkLevelTag lb
          · rw [← hteq]
            by_cases ht1 : lkLevelTag la = 1#32
            · obtain ⟨a', b', hdrA, hdrB, pa, pb, RA, RB, hmA, hmB, ha', hb', hbeq, hlt⟩ :=
                lkLevel_eq_succ_unpack ht1 (hteq.symm.trans ht1) hla hlb
              rw [ht1]; sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmA hm0 ?_
                apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmB hm0 ?_
                exact ih0 (pa, pb, a', b') m0 hlt ⟨ha', hb', by rwa [← hbeq]⟩ (by rw [sep_emp])
            · sym => fsteps_nogrp; ftactic =>
                refine wp_join_state0 (α := Unit)
                  (fun _ m' => m0 = m' ∧ (lkLevelTag la = 4#32 ∨ lkLevelTag la = 5#32)) ?_ ?_
                · rintro _Jn _ _ ⟨rfl, hnm⟩
                  obtain ⟨na, nb, hdrA, hdrB, npa, npb, RA, RB, hmA, hmB, hna, hnb, hbeq⟩ :=
                    lkLevel_eq_name_unpack hteq hnm hla hlb
                  apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmA hm0 ?_
                  apply wp_call_of_spec; apply hGet; refine lkCtorGet0_un_lift hmB hm0 ?_
                  apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, lkNameEqSpec]
                  refine ⟨NatAt, na, nb, lkNatPairCompat_lift_m hm0 hC,
                    lkNameMemDet_of_nat_det hC.2, lkNameMemAt_lift_m hm0 hna,
                    lkNameMemAt_lift_m hm0 hnb,
                    hQ0_same _ (Or.inl (by dsimp only at hinv; rw [← hinv, hbeq]; rfl))⟩
                · intro Jn hJn
                  rcases lkLevelTag_cases la with ht0 | ht1' | ht2 | ht3 | ht4 | ht5
                  · exact absurd (lkLevel_eq_zero_of_tag0 ht0 (hteq.symm.trans ht0) hla hlb).2 hptr
                  · exact absurd ht1' ht1
                  · have h2 := ht2; dsimp only [lkLevelTag] at h2; rw [h2]
                    have hJb' := hJb (ca, cb, la, lb) m0 ⟨rfl, hla, hlb, hinv⟩
                    clear ih0; sym => fsteps; tactic => exact hJb'
                  · have h3 := ht3; dsimp only [lkLevelTag] at h3; rw [h3]
                    have hJb' := hJb (ca, cb, la, lb) m0 ⟨rfl, hla, hlb, hinv⟩
                    clear ih0; sym => fsteps; tactic => exact hJb'
                  · have h4 := ht4; dsimp only [lkLevelTag] at h4; rw [h4]
                    have hJn' := hJn () m0 ⟨rfl, Or.inl ht4⟩
                    clear ih0; sym => fsteps; tactic => exact hJn'
                  · have h5 := ht5; dsimp only [lkLevelTag] at h5; rw [h5]
                    have hJn' := hJn () m0 ⟨rfl, Or.inr ht5⟩
                    clear ih0; sym => fsteps; tactic => exact hJn'
          · have hQ : Q (0#32, ()) m0 :=
              hQ0_same 0#32 (Or.inl (by rw [← hinv, lkLevel_beq_ne_of_tag_ne hteq]; rfl))
            clear ih0; sym => fsteps; tactic => exact hQ
      · have hQ : Q (0#32, ()) m0 :=
          hQ0_same 0#32 (Or.inl (by rw [← hinv, lkLevel_beq_ne_of_data_ne hdeq]; rfl))
        clear ih0; sym => fsteps; tactic => exact hQ

@[expose] def lkLevelListEqSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, us, vs, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lus lvs : List LkLevel)
      (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      LkNatPairCompat NatAt mR ∧ LkLevelMemDet NatAt mR ∧
      lkListMemAt (fun p u => lkLevelMemAt NatAt mR u p) mR lus us ∧
      lkListMemAt (fun p u => lkLevelMemAt NatAt mR u p) mR lvs vs ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lus == lvs then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

private theorem lkListLevelMem_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hDet : LkLevelMemDet NatAt m) :
    ∀ {p : BitVec 64} {l1 l2 : List LkLevel},
      lkListMemAt (fun q u => lkLevelMemAt NatAt m u q) m l1 p →
      lkListMemAt (fun q u => lkLevelMemAt NatAt m u q) m l2 p → l1 = l2
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, h2 => by subst h1; exact absurd h2.1 (by decide)
  | _, _ :: _, [], h1, h2 => by subst h2; exact absurd h1.1 (by decide)
  | p, u :: ru, v :: rv, h1, h2 => by
    rcases h1 with ⟨_, hdrU, hpu, tpu, RU, _, hmU, hu, hru⟩
    rcases h2 with ⟨_, hdrV, hpv, tpv, RV, _, hmV, hv, hrv⟩
    have hhp : hpu = hpv := cell64_eq_of_mem
      (sep_cast hmU (by ac_rfl) : (cell64 (p + 8#64) hpu ⋆
        (LeanObjHdr.bytesRep.atPtr p hdrU ⋆ cell64 (p + 16#64) tpu ⋆ RU)) m)
      (sep_cast hmV (by ac_rfl) : (cell64 (p + 8#64) hpv ⋆
        (LeanObjHdr.bytesRep.atPtr p hdrV ⋆ cell64 (p + 16#64) tpv ⋆ RV)) m)
    have htp : tpu = tpv := cell64_eq_of_mem
      (sep_cast hmU (by ac_rfl) : (cell64 (p + 16#64) tpu ⋆
        (LeanObjHdr.bytesRep.atPtr p hdrU ⋆ cell64 (p + 8#64) hpu ⋆ RU)) m)
      (sep_cast hmV (by ac_rfl) : (cell64 (p + 16#64) tpv ⋆
        (LeanObjHdr.bytesRep.atPtr p hdrV ⋆ cell64 (p + 8#64) hpv ⋆ RV)) m)
    subst hhp; subst htp
    rw [hDet hpu u v hu hv, lkListLevelMem_det hDet hru hrv]

theorem lk_level_list_eq_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec) :
    ∀ xs m Q X, lkLevelListEqSpec xs m Q X → Func.wp Γ lk_level_list_eq.body xs m Q X := by
  dsimp [lk_level_list_eq]
  rintro ⟨rt, pool, us0, vs0, ⟨⟩⟩ m0 Q X ⟨NatAt, lus0, lvs0, regs0, live0, mR, hm0, hC, hDet,
    hus0, hvs0, hQ0⟩
  unfold Func.wp lk_level_list_eq_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkLevel × List LkLevel × List RegionEntry)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s =>
      let (us, vs, lus, lvs, regs) := s
      SameRegionsGeom regs0 regs ∧
      lkListMemAt (fun p u => lkLevelMemAt NatAt mR u p) mR lus us ∧
      lkListMemAt (fun p u => lkLevelMemAt NatAt mR u p) mR lvs vs ∧
      (lus == lvs) = (lus0 == lvs0))
    (fun s => MultiHeapInv rt s.2.2.2.2 live0 ⋆ Eq mR) emp
    (fun _L hL => hL (us0, vs0, lus0, lvs0, regs0) m0
      ⟨SameRegionsGeom.refl regs0, hus0, hvs0, rfl⟩ (by rw [sep_emp]; exact hm0))
    fun _L ⟨us, vs, lus, lvs, regs⟩ m1 ⟨hgeom, hus, hvs, hinv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1
  simp only [Blocks.get]
  t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  by_cases hptr : us = vs
  · subst hptr
    have hlstEq : lus = lvs := lkListLevelMem_det hDet hus hvs
    subst hlstEq; simp only [beq_self_eq_true] at hinv
    have hQ : Q (1#32, ()) m1 := hQ0 1#32 regs m1 hgeom hm1 (Or.inl (by rw [← hinv]; simp))
    clear ih; exact ⟨fun _ => hQ, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h hptr, fun _ => ?_⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m' => m1 = m' ∧ v = if lus.isEmpty then 1#32 else 0#32) ?_ ?_
    · rintro _J1 su _ ⟨rfl, rfl⟩
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m' => m1 = m' ∧ v = if lvs.isEmpty then 1#32 else 0#32) ?_ ?_
      · rintro _J2 sv _ ⟨rfl, rfl⟩
        cases lus with
        | nil =>
          cases lvs with
          | nil => exact absurd (hus.trans hvs.symm) hptr
          | cons v restv =>
            have hf : (([] : List LkLevel) == v :: restv) = false :=
              beq_false_of_ne (by intro h; cases h)
            rw [hf] at hinv
            have hQ : Q (0#32, ()) m1 :=
              hQ0 0#32 regs m1 hgeom hm1 (Or.inl (by rw [← hinv]; simp))
            clear ih
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            sym => fsteps; tactic => exact hQ
        | cons u restu =>
          rcases hus with ⟨hnsu, hdrU, hpu, tpu, RU, _, hmU, hu, hru⟩
          cases lvs with
          | nil =>
            have hf : ((u :: restu) == ([] : List LkLevel)) = false :=
              beq_false_of_ne (by intro h; cases h)
            rw [hf] at hinv
            have hQ : Q (0#32, ()) m1 :=
              hQ0 0#32 regs m1 hgeom hm1 (Or.inl (by rw [← hinv]; simp))
            clear ih
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            sym => fsteps; tactic => exact hQ
          | cons v restv =>
            rcases hvs with ⟨hnsv, hdrV, hpv, tpv, RV, _, hmV, hv, hrv⟩
            have hmU0 : (cell64 (us + 8#64) hpu ⋆ (LeanObjHdr.bytesRep.atPtr us hdrU ⋆
                cell64 (us + 16#64) tpu ⋆ RU)) mR := sep_cast hmU (by ac_rfl)
            have hmV0 : (cell64 (vs + 8#64) hpv ⋆ (LeanObjHdr.bytesRep.atPtr vs hdrV ⋆
                cell64 (vs + 16#64) tpv ⋆ RV)) mR := sep_cast hmV (by ac_rfl)
            have hmU1 : (cell64 (us + 16#64) tpu ⋆ (LeanObjHdr.bytesRep.atPtr us hdrU ⋆
                cell64 (us + 8#64) hpu ⋆ RU)) mR := sep_cast hmU (by ac_rfl)
            have hmV1 : (cell64 (vs + 16#64) tpv ⋆ (LeanObjHdr.bytesRep.atPtr vs hdrV ⋆
                cell64 (vs + 8#64) hpv ⋆ RV)) mR := sep_cast hmV (by ac_rfl)
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨hpu, _, by rw [bv64_add_off0_l]; exact sep_eq_lift hmU0 hm1, ?_⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨hpv, _, by rw [bv64_add_off0_l]; exact sep_eq_lift hmV0 hm1, ?_⟩
                apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
                refine ⟨NatAt, u, v, regs, live0, mR, hm1, hC, hDet, hu, hv, ?_⟩
                rintro res regs' m2 hgeom' hm2 (rfl | rfl)
                · cases huv : (u == v) with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hf : (u :: restu == v :: restv) = false :=
                      beq_false_of_ne fun h => by
                        injection h with h1 _
                        rw [h1, beq_self_eq_true] at huv; cases huv
                    rw [hf] at hinv
                    have hQ : Q (0#32, ()) m2 :=
                      hQ0 0#32 regs' m2 (SameRegionsGeom.trans hgeom hgeom') hm2
                        (Or.inl (by rw [← hinv]; simp))
                    clear ih; sym => fsteps; tactic => exact hQ
                  | true =>
                    simp only [↓reduceIte]
                    have huvEq : u = v := eq_of_beq huv
                    subst huvEq
                    have hinv' : (restu == restv) = (lus0 == lvs0) := by
                      have h1 : (u :: restu == u :: restv) = (restu == restv) := by
                        by_cases hr : restu = restv
                        · subst hr; simp
                        · rw [beq_false_of_ne hr, beq_false_of_ne fun h => hr (by injection h)]
                      rwa [← h1]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨tpu, _, by rw [bv64_add_off1_l]; exact sep_eq_lift hmU1 hm2, ?_⟩
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨tpv, _, by rw [bv64_add_off1_l]; exact sep_eq_lift hmV1 hm2, ?_⟩
                        exact ih (tpu, tpv, restu, restv, regs') m2 (by simp)
                          ⟨SameRegionsGeom.trans hgeom hgeom', hru, hrv, hinv'⟩
                          (by rw [sep_emp]; exact hm2)
                · have hQ : Q (2#32, ()) m2 :=
                    hQ0 2#32 regs' m2 (SameRegionsGeom.trans hgeom hgeom') hm2 (Or.inr rfl)
                  clear ih; sym => fsteps; tactic => exact hQ
      · intro J2 hJ2
        cases lvs with
        | nil =>
          subst hvs
          have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
          have hJ := hJ2 1#32 m1 ⟨rfl, rfl⟩
          clear ih; sym => fsteps; tactic => exact hJ
        | cons _ _ =>
          have handv := (isTaggedScalar_false_iff_and1_eq vs).mp hvs.1
          have hJ := hJ2 0#32 m1 ⟨rfl, rfl⟩
          clear ih; sym => fsteps; tactic => exact hJ
    · intro J1 hJ1
      cases lus with
      | nil =>
        subst hus
        have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
        have hJ := hJ1 1#32 m1 ⟨rfl, rfl⟩
        clear ih; sym => fsteps; tactic => exact hJ
      | cons _ _ =>
        have handu := (isTaggedScalar_false_iff_and1_eq us).mp hus.1
        have hJ := hJ1 0#32 m1 ⟨rfl, rfl⟩
        clear ih; sym => fsteps; tactic => exact hJ

@[expose] def lkLevelSubsumesSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu lv : LkLevel)
      (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      lu.getOffset < 2 ^ 64 ∧ lv.getOffset < 2 ^ 64 ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      LkNatPairCompat NatAt mR ∧ LkLevelMemDet NatAt mR ∧
      lkLevelMemAt NatAt mR lu u ∧ lkLevelMemAt NatAt mR lv v ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lu.subsumes lv then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lk_level_subsumes_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hExp : Γ.Has "lk_level_is_explicit" lkLevelIsExplicitSpec)
    (hOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec) :
    ∀ xs m Q X, lkLevelSubsumesSpec xs m Q X → Func.wp Γ lk_level_subsumes.body xs m Q X := by
  dsimp [lk_level_subsumes]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X ⟨NatAt, lu, lv, regs0, live0, mR, hfu, hfv, hm0, hC, hDet,
    hu, hv, hQ0⟩
  unfold Func.wp lk_level_subsumes_body
  have hQ0_same : ∀ res, (res = (if lu.subsumes lv then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m0 := fun res hres => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 hres
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m0 = m' ∧ (lv.isExplicit && decide (lu.getOffset ≥ lv.getOffset)) = false)
    (fun _J _ m' ⟨hm', hcondF⟩ => ?_) (fun J hJ => ?_)
  · subst hm'
    cases lu with
    | zero =>
      subst hu
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      have hQ : Q (0#32, ()) m0 :=
        hQ0_same 0#32 (Or.inl (by unfold LkLevel.subsumes; simp [hcondF]))
      sym => fsteps; tactic => exact hQ
    | succ _ | imax _ _ | param _ | mvar _ =>
      have hu_full := hu
      have hand := (isTaggedScalar_false_iff_and1_eq u).mp hu.1
      have hQ : Q (0#32, ()) m0 :=
        hQ0_same 0#32 (Or.inl (by unfold LkLevel.subsumes; simp [hcondF]))
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hu_full ?_
          sym => fsteps; tactic => exact hQ
    | max u1 u2 =>
      have hu_full : lkLevelMemAt NatAt mR (.max u1 u2) u := hu
      rcases hu with ⟨hns, hdr, up1, up2, R, _, _, hcell, hu1, hu2⟩
      have hand := (isTaggedScalar_false_iff_and1_eq u).mp hns
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hu_full ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet
              refine lkCtorGet0_bin_lift hcell hm0 ?_
              apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
              refine ⟨NatAt, lv, u1, regs0, live0, mR, hm0, hC, hDet, hv, hu1, ?_⟩
              rintro res1 regs1 m1 hgeom1 hm1 (rfl | rfl)
              · cases heq1 : (lv == u1) with
                | true =>
                  simp only [↓reduceIte]
                  have hQ1 : Q (1#32, ()) m1 :=
                    hQ0 1#32 regs1 m1 hgeom1 hm1
                      (Or.inl (by unfold LkLevel.subsumes; simp [hcondF, heq1]))
                  sym => fsteps; tactic => exact hQ1
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hGet
                      refine lkCtorGet1_bin_lift hcell hm1 ?_
                      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
                      refine ⟨NatAt, lv, u2, regs1, live0, mR, hm1, hC, hDet, hv, hu2, ?_⟩
                      rintro res2 regs2 m2 hgeom2 hm2 (rfl | rfl)
                      · exact hQ0 _ regs2 m2 (SameRegionsGeom.trans hgeom1 hgeom2) hm2
                          (Or.inl (by unfold LkLevel.subsumes; simp [hcondF, heq1]))
                      · exact hQ0 2#32 regs2 m2 (SameRegionsGeom.trans hgeom1 hgeom2) hm2
                          (Or.inr rfl)
              · have hQ1 : Q (2#32, ()) m1 := hQ0 2#32 regs1 m1 hgeom1 hm1 (Or.inr rfl)
                sym => fsteps; tactic => exact hQ1
  · apply wp_call_of_spec; apply hExp; dsimp only [vals, Arg.val, lkLevelIsExplicitSpec]
    refine ⟨NatAt, lv, lkLevelMemAt_lift_m hm0 hv, ?_⟩
    cases hexp : lv.isExplicit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hJ' := hJ () m0 ⟨rfl, by simp [hexp]⟩
      sym => fsteps; tactic => exact hJ'
    | true =>
      simp only [↓reduceIte]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
          refine ⟨NatAt, lu, hfu, lkLevelMemAt_lift_m hm0 hu, ?_⟩
          apply wp_call_of_spec; apply hOff; dsimp only [vals, Arg.val, lkLevelGetOffsetSpec]
          refine ⟨NatAt, lv, hfv, lkLevelMemAt_lift_m hm0 hv, ?_⟩
          have htu : (BitVec.ofNat 64 lu.getOffset).toNat = lu.getOffset := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfu]
          have htv : (BitVec.ofNat 64 lv.getOffset).toNat = lv.getOffset := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfv]
          by_cases hge : lv.getOffset ≤ lu.getOffset
          · have hule :
                (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = true := by
              unfold BitVec.ule; rw [htu, htv, decide_eq_true_eq]; exact hge
            have hQ : Q (1#32, ()) m0 := hQ0_same 1#32
              (Or.inl (by unfold LkLevel.subsumes; simp [hexp, hge]))
            sym => fsteps; tactic => exact hQ
          · have hule :
                (BitVec.ofNat 64 lv.getOffset).ule (BitVec.ofNat 64 lu.getOffset) = false := by
              unfold BitVec.ule; rw [htu, htv, decide_eq_false_iff_not]; exact hge
            have hJ' := hJ () m0 ⟨rfl, by simp [hexp, hge]⟩
            sym => fsteps; tactic => exact hJ'

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
