/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import Kraken.Separation

/-!
# WP Soundness Proofs for `C0MultiHeap` Ops (`Growable/Proofs/MultiHeapOpsProofs.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
1. `c0_mheap_malloc` (`c0MheapMallocSpec`)
2. `c0_mheap_try_free` (`c0MheapTryFreeSpec`)
3. `c0_mheap_free` (`c0MheapFreeSpec`)
4. `c0_mheap_usable_size` (`c0MheapUsableSizeSpec`)
5. `c0_mheap_realloc` (`c0MheapReallocSpec`, including cross-region growth!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open scoped LeanQbe.T.FC

/-- WP soundness proof for `c0_mheap_malloc` against `c0MheapMallocSpec`. -/
public theorem c0_mheap_malloc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_malloc" c0MallocSpec) :
    ∀ (xs : Tup Val c0_mheap_malloc.as) (m : Mem 64) (Q : Post c0_mheap_malloc.rs) (X : XPost),
    c0MheapMallocSpec xs m Q X → Func.wp Γ c0_mheap_malloc.body xs m Q X := by
  dsimp [c0_mheap_malloc]
  rintro ⟨mh, sz, ⟨⟩⟩ m Q X ⟨regs, live, R, hm, hQ⟩
  obtain ⟨st, hwf, rfl, rfl, hm1⟩ := unpack_mheapInv hm
  unfold mheapMem at hm1
  have hn_le : st.regs.length ≤ 64 := hwf.1
  have hn_toNat : (BitVec.ofNat 64 st.regs.length).toNat = st.regs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp c0_mheap_malloc_body
  by_cases hn0 : st.regs.length = 0
  · have hnbv : BitVec.ofNat 64 st.regs.length = 0#64 := by rw [hn0]
    have hm_save : (MultiHeapInv mh st.regs (multiLive st.regs) ⋆ R) m :=
      pack_mheapInv hwf rfl rfl hm1
    rw [hnbv] at hm1
    sym =>
      fsteps
      tactic =>
        left
        refine ⟨rfl, fun r hr => ?_, hm_save⟩
        exact absurd (List.length_pos_of_mem hr) (by omega)
  · have hn_pos : 0 < st.regs.length := Nat.pos_of_ne_zero hn0
    have hnbv_ne : BitVec.ofNat 64 st.regs.length ≠ 0#64 := fun hz => by
      have h1 := congrArg BitVec.toNat hz; rw [hn_toNat] at h1; exact hn0 h1
    have hact_lt : st.active < st.regs.length := hwf.2.2.2.2.2.1 hn_pos
    have hact_toNat : (BitVec.ofNat 64 st.active).toNat = st.active := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hget_act := mheap_heaps_get hwf (idx := BitVec.ofNat 64 st.active) (by rwa [hact_toNat])
    simp only [hact_toNat] at hget_act
    have hSuccess : ∀ (idx : Nat) (hidx : idx < st.regs.length) (p : BitVec 64) (cap : Nat)
        (m' : Mem 64),
        p ≠ 0#64 → p.toNat % 16 = 0 → sz.toNat ≤ cap → cap = allocCap sz.toNat →
        16 ≤ cap → cap % 16 = 0 → p.toNat + cap < 2 ^ 64 →
        (st.regs[idx]'hidx).live p = none →
        (cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
         cell64 (mh + 8#64) (BitVec.ofNat 64 idx) ⋆
         array64 (mh + 16#64) st.heaps ⋆
         array64 (mh + 528#64) st.bases ⋆
         array64 (mh + 1040#64) st.ends ⋆
         AllocHeapInv (st.regs[idx]'hidx).h (st.regs[idx]'hidx).base (st.regs[idx]'hidx).cap
           (AllocMap.insert (st.regs[idx]'hidx).live p cap) ⋆
         regionsMemExcl idx 0 st.regs ⋆
         region p cap ⋆ R) m' →
        Q (p, ()) m' := by
      intro idx hidx p cap m' hp_ne hp_al hsz_le hcap_ac hcap16 hcap_al hp_fit hnone_i hm'
      have hcon_p : (st.regs[idx]'hidx).contains p := by
        have ⟨_, hA⟩ : ∃ F, (AllocHeapInv (st.regs[idx]'hidx).h (st.regs[idx]'hidx).base
            (st.regs[idx]'hidx).cap (AllocMap.insert (st.regs[idx]'hidx).live p cap) ⋆ F) m' := by
          fperm hm'
        exact allocHeapInv_live_contains_sep hA (AllocMap.insert_self _ p cap)
      have hcon' : ∀ q c, (AllocMap.insert (st.regs[idx]'hidx).live p cap) q = some c →
          (st.regs[idx]'hidx).contains q := fun q c hqc => by
        by_cases hqp : q = p
        · subst hqp; exact hcon_p
        · rw [AllocMap.insert_ne _ hqp] at hqc
          exact (hwf.2.2.2.2.2.2.2 idx hidx).1.2.2.2.2.2 q c hqc
      have hnone_all : multiLive st.regs p = none := by
        rw [multiLive_eq_of_contains hwf.2.2.2.2.2.2.1
          (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hidx hcon_p]
        exact hnone_i
      have ⟨hwf1, hgeom⟩ := mheapState_wf_set_region_live hwf hidx _ hcon'
      have hwf2 := mheapState_wf_set_active hwf1 (act' := idx) (by simp [hidx])
      have hml2 : multiLive (st.regs.set idx
          { st.regs[idx]'hidx with live := AllocMap.insert (st.regs[idx]'hidx).live p cap }) =
          AllocMap.insert (multiLive st.regs) p cap := by
        have hu := multiLive_set_update hwf.2.2.2.2.2.2.1
          (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hidx _ hcon'
          (fun q hqp => AllocMap.insert_ne _ hqp cap) hcon_p
        rwa [AllocMap.insert_self] at hu
      apply hQ; right
      refine ⟨_, cap, hgeom, hp_ne, hp_al, hsz_le, hcap_ac, hcap16, hcap_al, hp_fit,
        hnone_all, ?_⟩
      have hpack := pack_mheapInv_set_live (F := region p cap ⋆ R) hidx hwf2 hml2 (by fperm hm')
      fperm hpack
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm_foc := hm1
        rw [regionsMem_focus st.regs hact_lt] at hm_foc
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        rw [hget_act]
        refine ⟨(st.regs[st.active]'hact_lt).base, (st.regs[st.active]'hact_lt).cap,
          (st.regs[st.active]'hact_lt).live,
          cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
          cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
          array64 (mh + 16#64) st.heaps ⋆
          array64 (mh + 528#64) st.bases ⋆
          array64 (mh + 1040#64) st.ends ⋆
          regionsMemExcl st.active 0 st.regs ⋆ R,
          by fperm hm_foc, ?_⟩
        intro p1 m2 hres1
        rcases hres1 with ⟨rfl, hoom_act, hm2⟩ |
            ⟨cap, hp_ne, hp_al, hsz_le, hcap_ac, hcap16, hcap_al, hp_fit, hnone, hm2⟩
        · have hm2_rest : (cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
              cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
              array64 (mh + 16#64) st.heaps ⋆
              array64 (mh + 528#64) st.bases ⋆
              array64 (mh + 1040#64) st.ends ⋆
              regionsMem st.regs ⋆ R) m2 := by
            rw [regionsMem_focus st.regs hact_lt]; fperm hm2
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record (ts := [i64, i64]) (α := BitVec 64)
                (fun i => (0#64, i, ()))
                (fun i => st.regs.length - i.toNat)
                (fun i => i.toNat ≤ st.regs.length ∧
                  ∀ k (hk : k < st.regs.length), k < i.toNat →
                    MayOom (st.regs[k]'hk).h (st.regs[k]'hk).base
                      (st.regs[k]'hk).cap (st.regs[k]'hk).live sz.toNat)
                (fun _ =>
                  cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                  cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                  array64 (mh + 16#64) st.heaps ⋆
                  array64 (mh + 528#64) st.bases ⋆
                  array64 (mh + 1040#64) st.ends ⋆
                  regionsMem st.regs) R ?_ ?_
              · intro _L hL
                dsimp only [wp, vals, Arg.val]
                exact hL 0#64 m2 ⟨Nat.zero_le _, fun _ _ hk => by simp at hk⟩ hm2_rest
              · intro _L i m3 ⟨hi_le, hprev_oom⟩ hm3 ih
                dsimp only [Blocks.get] at hm3 ⊢
                by_cases hilt : i.toNat < st.regs.length
                · have hult : i.ult (BitVec.ofNat 64 st.regs.length) = true := by
                    simp [BitVec.ult, hn_toNat, hilt]
                  have hi1 := bv64_add1_of_lt64 i (by omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun pv => pv)
                        (fun pv m' => pv = 0#64 ∧
                          MayOom (st.regs[i.toNat]'hilt).h (st.regs[i.toNat]'hilt).base
                            (st.regs[i.toNat]'hilt).cap (st.regs[i.toNat]'hilt).live sz.toNat ∧
                          (cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                           cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                           array64 (mh + 16#64) st.heaps ⋆
                           array64 (mh + 528#64) st.bases ⋆
                           array64 (mh + 1040#64) st.ends ⋆
                           regionsMem st.regs ⋆ R) m') ?_ ?_
                      · intro _J pv m4 ⟨hpv0, hoom_i, hm4⟩
                        subst hpv0
                        dsimp only [Blocks.get, wp, vals, Arg.val]
                        refine ih (i + 1#64) m4 (by omega) ⟨by omega, fun k hk hki_lt => ?_⟩ hm4
                        rw [hi1] at hki_lt
                        by_cases hki : k = i.toNat
                        · subst hki; exact hoom_i
                        · exact hprev_oom k hk (by omega)
                      · intro J hJ
                        by_cases hiact : i.toNat = st.active
                        · have hbv : i = BitVec.ofNat 64 st.active := by
                            apply BitVec.eq_of_toNat_eq; rw [hiact, hact_toNat]
                          sym =>
                            fsteps
                            tactic =>
                              exact ⟨rfl, by simp only [hiact]; exact hoom_act, hm3⟩
                        · have hbv_ne : i ≠ BitVec.ofNat 64 st.active := fun heq => by
                            have := congrArg BitVec.toNat heq; rw [hact_toNat] at this
                            exact hiact this
                          have hget_i := mheap_heaps_get hwf hilt
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hm3_foc := hm3
                              rw [regionsMem_focus st.regs hilt] at hm3_foc
                              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
                              rw [hget_i]
                              refine ⟨(st.regs[i.toNat]'hilt).base, (st.regs[i.toNat]'hilt).cap,
                                (st.regs[i.toNat]'hilt).live,
                                cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                                cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                                array64 (mh + 16#64) st.heaps ⋆
                                array64 (mh + 528#64) st.bases ⋆
                                array64 (mh + 1040#64) st.ends ⋆
                                regionsMemExcl i.toNat 0 st.regs ⋆ R,
                                by fperm hm3_foc, ?_⟩
                              intro p2 m4 hres2
                              rcases hres2 with ⟨rfl, hoom_i, hm4⟩ |
                                  ⟨cap, hp_ne, hp_al, hsz_le, hcap_ac, hcap16, hcap_al, hp_fit,
                                    hnone, hm4⟩
                              · have hm4_rest : (cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                                    cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                                    array64 (mh + 16#64) st.heaps ⋆
                                    array64 (mh + 528#64) st.bases ⋆
                                    array64 (mh + 1040#64) st.ends ⋆
                                    regionsMem st.regs ⋆ R) m4 := by
                                  rw [regionsMem_focus st.regs hilt]; fperm hm4
                                sym =>
                                  fsteps
                                  tactic => exact ⟨rfl, hoom_i, hm4_rest⟩
                              · sym =>
                                  fsteps
                                  tactic =>
                                    rename_i hm5
                                    have hi_bv : BitVec.ofNat 64 i.toNat = i :=
                                      BitVec.eq_of_toNat_eq (by
                                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
                                    refine hSuccess i.toNat hilt p2 cap _ hp_ne hp_al hsz_le hcap_ac
                                      hcap16 hcap_al hp_fit hnone ?_
                                    rw [hi_bv]; fperm hm5
                · have hi_eq : i.toNat = st.regs.length := by omega
                  have hult : i.ult (BitVec.ofNat 64 st.regs.length) = false := by
                    simp [BitVec.ult, hn_toNat, hi_eq]
                  sym =>
                    fsteps
                    tactic =>
                      apply hQ; left
                      refine ⟨rfl, fun r hr => ?_, pack_mheapInv hwf rfl rfl hm3⟩
                      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
                      exact hprev_oom k hk (by omega)
        · sym =>
            fsteps
            tactic =>
              exact hSuccess st.active hact_lt p1 cap m2 hp_ne hp_al hsz_le hcap_ac hcap16
                hcap_al hp_fit hnone (by fperm hm2)

/-- WP soundness proof for `c0_mheap_try_free` against `c0MheapTryFreeSpec`. -/
public theorem c0_mheap_try_free_wp (Γ : Env)
    (hFind : Γ.Has "c0_mheap_find_region" c0MheapFindRegionSpec)
    (hTryFree : Γ.Has "c0_try_free" c0TryFreeSpec) :
    ∀ (xs : Tup Val c0_mheap_try_free.as) (m : Mem 64) (Q : Post c0_mheap_try_free.rs) (X : XPost),
    c0MheapTryFreeSpec xs m Q X → Func.wp Γ c0_mheap_try_free.body xs m Q X := by
  dsimp [c0_mheap_try_free]
  rintro ⟨mh, p, ⟨⟩⟩ m Q X ⟨regs, live, R, hspec⟩
  unfold Func.wp c0_mheap_try_free_body
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hspec
    rcases hspec with ⟨hm, hQ⟩
    subst hp0
    sym => fsteps; tactic => exact hm
  · rw [ite_eq_right hp0] at hspec
    cases hlp : live p with
    | none =>
        rw [hlp] at hspec
        rcases hspec with ⟨hm, hQ⟩
        obtain ⟨st, hwf, rfl, rfl, hm1⟩ := unpack_mheapInv hm
        have hn_le : st.regs.length ≤ 64 := hwf.1
        have hn_toNat : (BitVec.ofNat 64 st.regs.length).toNat = st.regs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
            refine ⟨st, R, hwf, hm1, ?_⟩
            intro idx hidx
            rcases hidx with ⟨hilt, _, hi', hcon⟩ | ⟨rfl, _⟩
            · have hult : idx.ult (BitVec.ofNat 64 st.regs.length) = true := by
                simp [BitVec.ult, hn_toNat, hilt]
              have hget_i := mheap_heaps_get hwf hi'
              have hlive_i : (st.regs[idx.toNat]'hi').live p = none := by
                rw [← multiLive_eq_of_contains hwf.2.2.2.2.2.2.1
                  (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hi' hcon]
                exact hlp
              unfold mheapMem at hm1
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [regionsMem_focus st.regs hi'] at hm1
                  apply wp_call_of_spec; apply hTryFree; dsimp only [vals, Arg.val]
                  rw [hget_i]
                  refine ⟨(st.regs[idx.toNat]'hi').base, (st.regs[idx.toNat]'hi').cap,
                    (st.regs[idx.toNat]'hi').live,
                    cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                    cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                    array64 (mh + 16#64) st.heaps ⋆
                    array64 (mh + 528#64) st.bases ⋆
                    array64 (mh + 1040#64) st.ends ⋆
                    regionsMemExcl idx.toNat 0 st.regs ⋆ R, ?_⟩
                  rw [ite_eq_right hp0, hlive_i]
                  refine ⟨by fperm hm1, fun err m2 herr hm2 => ?_⟩
                  refine hQ err m2 herr (pack_mheapInv hwf rfl rfl ?_)
                  unfold mheapMem; rw [regionsMem_focus st.regs hi']
                  fperm hm2
            · have hult : (BitVec.ofNat 64 mheapMaxRegions).ult
                  (BitVec.ofNat 64 st.regs.length) = false := by
                unfold BitVec.ult; rw [hn_toNat]; unfold mheapMaxRegions; simp; omega
              unfold mheapMem at hm1
              sym =>
                fsteps
                · tactic => decide
                · tactic => exact pack_mheapInv hwf rfl rfl hm1
    | some cap =>
        rw [hlp] at hspec
        rcases hspec with ⟨hm, hQ⟩
        obtain ⟨st, hwf, rfl, rfl, hm1⟩ := unpack_mheapInv2 hm
        have hn_le : st.regs.length ≤ 64 := hwf.1
        have hn_toNat : (BitVec.ofNat 64 st.regs.length).toNat = st.regs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
            refine ⟨st, region p cap ⋆ R, hwf, by fperm hm1, ?_⟩
            intro idx hidx
            rcases hidx with ⟨hilt, _, hi', hcon⟩ | ⟨rfl, hmiss⟩
            · have hult : idx.ult (BitVec.ofNat 64 st.regs.length) = true := by
                simp [BitVec.ult, hn_toNat, hilt]
              have hget_i := mheap_heaps_get hwf hi'
              have hlive_i : (st.regs[idx.toNat]'hi').live p = some cap := by
                rw [← multiLive_eq_of_contains hwf.2.2.2.2.2.2.1
                  (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hi' hcon]
                exact hlp
              unfold mheapMem at hm1
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [regionsMem_focus st.regs hi'] at hm1
                  apply wp_call_of_spec; apply hTryFree; dsimp only [vals, Arg.val]
                  rw [hget_i]
                  refine ⟨(st.regs[idx.toNat]'hi').base, (st.regs[idx.toNat]'hi').cap,
                    (st.regs[idx.toNat]'hi').live,
                    cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                    cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                    array64 (mh + 16#64) st.heaps ⋆
                    array64 (mh + 528#64) st.bases ⋆
                    array64 (mh + 1040#64) st.ends ⋆
                    regionsMemExcl idx.toNat 0 st.regs ⋆ R, ?_⟩
                  rw [ite_eq_right hp0, hlive_i]
                  refine ⟨by fperm hm1, fun m2 hm2 => ?_⟩
                  have ⟨hwf', hgeom, hml'⟩ := mheap_erase_region_live hwf hi' hcon
                  exact hQ _ m2 hgeom (pack_mheapInv_set_live hi' hwf' hml' (by fperm hm2))
            · exfalso
              rcases hmiss with h0 | hall
              · exact hp0 h0
              · have hnone := multiLive_none_of_not_contains
                  (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hall
                rw [hnone] at hlp; nomatch hlp

/-- WP soundness proof for `c0_mheap_free` against `c0MheapFreeSpec`. -/
public theorem c0_mheap_free_wp (Γ : Env)
    (hTryFree : Γ.Has "c0_mheap_try_free" c0MheapTryFreeSpec) :
    ∀ (xs : Tup Val c0_mheap_free.as) (m : Mem 64) (Q : Post c0_mheap_free.rs) (X : XPost),
    c0MheapFreeSpec xs m Q X → Func.wp Γ c0_mheap_free.body xs m Q X := by
  dsimp [c0_mheap_free]
  rintro ⟨mh, p, ⟨⟩⟩ m Q X ⟨regs, live, R, hspec⟩
  unfold Func.wp c0_mheap_free_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTryFree; dsimp only [vals, Arg.val]
      refine ⟨regs, live, R, ?_⟩
      by_cases hp0 : p = 0#64
      · rw [ite_eq_left hp0] at hspec ⊢
        rcases hspec with ⟨hm, hQ⟩
        refine ⟨hm, fun m1 hm1 => ?_⟩
        sym => fsteps; tactic => exact hm1
      · rw [ite_eq_right hp0] at hspec ⊢
        rcases hspec with ⟨cap, hlp, hm, hQ⟩
        rw [hlp]
        refine ⟨hm, fun regs' m1 hgeom hm1 => ?_⟩
        sym => fsteps; tactic => exact hQ regs' m1 hgeom hm1

/-- WP soundness proof for `c0_mheap_usable_size` against `c0MheapUsableSizeSpec`. -/
public theorem c0_mheap_usable_size_wp (Γ : Env)
    (hFind : Γ.Has "c0_mheap_find_region" c0MheapFindRegionSpec)
    (hUsable : Γ.Has "c0_malloc_usable_size" c0MallocUsableSizeSpec) :
    ∀ (xs : Tup Val c0_mheap_usable_size.as) (m : Mem 64) (Q : Post c0_mheap_usable_size.rs)
      (X : XPost),
    c0MheapUsableSizeSpec xs m Q X → Func.wp Γ c0_mheap_usable_size.body xs m Q X := by
  dsimp [c0_mheap_usable_size]
  rintro ⟨mh, p, ⟨⟩⟩ m Q X ⟨regs, live, R, hm, hQ⟩
  unfold Func.wp c0_mheap_usable_size_body
  by_cases hp0 : p = 0#64
  · subst hp0
    sym => fsteps; tactic => rfl
  · obtain ⟨st, hwf, rfl, rfl, hm1⟩ := unpack_mheapInv hm
    have hn_le : st.regs.length ≤ 64 := hwf.1
    have hn_toNat : (BitVec.ofNat 64 st.regs.length).toNat = st.regs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
        refine ⟨st, R, hwf, hm1, ?_⟩
        intro idx hidx
        rcases hidx with ⟨hilt, _, hi', hcon⟩ | ⟨rfl, hmiss⟩
        · have hult : idx.ult (BitVec.ofNat 64 st.regs.length) = true := by
            simp [BitVec.ult, hn_toNat, hilt]
          have hget_i := mheap_heaps_get hwf hi'
          have hlive_eq_i : (st.regs[idx.toNat]'hi').live p = multiLive st.regs p :=
            (multiLive_eq_of_contains hwf.2.2.2.2.2.2.1
              (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hi' hcon).symm
          unfold mheapMem at hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [regionsMem_focus st.regs hi'] at hm1
              apply wp_call_of_spec; apply hUsable; dsimp only [vals, Arg.val]
              rw [hget_i]
              refine ⟨(st.regs[idx.toNat]'hi').base, (st.regs[idx.toNat]'hi').cap,
                (st.regs[idx.toNat]'hi').live,
                cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                array64 (mh + 16#64) st.heaps ⋆
                array64 (mh + 528#64) st.bases ⋆
                array64 (mh + 1040#64) st.ends ⋆
                regionsMemExcl idx.toNat 0 st.regs ⋆ R,
                by fperm hm1, fun cap hcap => ?_⟩
              rw [ite_eq_right hp0, hlive_eq_i] at hcap
              exact hQ cap (by rw [ite_eq_right hp0]; exact hcap)
        · have hult : (BitVec.ofNat 64 mheapMaxRegions).ult
              (BitVec.ofNat 64 st.regs.length) = false := by
            unfold BitVec.ult; rw [hn_toNat]; unfold mheapMaxRegions; simp; omega
          have hnone : multiLive st.regs p = none := by
            rcases hmiss with h0 | hall
            · exact absurd h0 hp0
            · exact multiLive_none_of_not_contains (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hall
          unfold mheapMem at hm1
          sym =>
            fsteps
            tactic => rw [ite_eq_right hp0, hnone]; rfl

/-- WP soundness proof for `c0_mheap_realloc` against `c0MheapReallocSpec`. -/
public theorem c0_mheap_realloc_wp (Γ : Env)
    (hFind : Γ.Has "c0_mheap_find_region" c0MheapFindRegionSpec)
    (hMheapMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hMheapFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hUsable : Γ.Has "c0_malloc_usable_size" c0MallocUsableSizeSpec)
    (hRealloc : Γ.Has "c0_realloc" c0ReallocSpec)
    (hCopy : Γ.Has "c0_copy_bytes" c0CopyBytesSpec)
    (hFree : Γ.Has "c0_free" c0FreeSpec) :
    ∀ (xs : Tup Val c0_mheap_realloc.as) (m : Mem 64) (Q : Post c0_mheap_realloc.rs) (X : XPost),
    c0MheapReallocSpec xs m Q X → Func.wp Γ c0_mheap_realloc.body xs m Q X := by
  dsimp [c0_mheap_realloc]
  rintro ⟨mh, p, newSz, ⟨⟩⟩ m Q X hspec
  dsimp only [c0MheapReallocSpec] at hspec
  unfold Func.wp c0_mheap_realloc_body
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hspec
    subst hp0
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMheapMalloc; dsimp only [vals, Arg.val]
        exact hspec
  · rw [ite_eq_right hp0] at hspec
    rcases hspec with ⟨regs, live, R, oldCap, bs, hlive, hbs_len, hm, hbranch⟩
    by_cases hsz0 : newSz = 0#64
    · rw [ite_eq_left hsz0] at hbranch
      subst hsz0
      have hm_reg : (MultiHeapInv mh regs live ⋆ region p oldCap ⋆ R) m := by
        sep_frame hm; exact fun _ hx => hbs_len ▸ bytes_to_region hx
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMheapFree; dsimp only [vals, Arg.val]
          refine ⟨regs, live, R, ?_⟩
          rw [ite_eq_right hp0]
          refine ⟨oldCap, hlive, hm_reg, fun regs' m1 hgeom hm1 => ?_⟩
          sym => fsteps; tactic => exact hbranch regs' m1 hgeom hm1
    · rw [ite_eq_right hsz0] at hbranch
      obtain ⟨st, hwf, rfl, rfl, hm1⟩ := unpack_mheapInv2 hm
      have hn_le : st.regs.length ≤ 64 := hwf.1
      have hn_toNat : (BitVec.ofNat 64 st.regs.length).toNat = st.regs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
          refine ⟨st, bytes p bs ⋆ R, hwf, by fperm hm1, ?_⟩
          intro idx hidx
          rcases hidx with ⟨hilt, _, hi', hcon⟩ | ⟨rfl, hmiss⟩
          · have hult : idx.ult (BitVec.ofNat 64 st.regs.length) = true := by
              simp [BitVec.ult, hn_toNat, hilt]
            have hri := hwf.2.2.2.2.2.2.2 idx.toNat hi'
            have hget_i := mheap_heaps_get hwf hi'
            have hlive_i : (st.regs[idx.toNat]'hi').live p = some oldCap := by
              rw [← multiLive_eq_of_contains hwf.2.2.2.2.2.2.1
                (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hi' hcon]
              exact hlive
            unfold mheapMem at hm1
            rw [regionsMem_focus st.regs hi'] at hm1
            have hold_pos : 16 ≤ oldCap ∧ oldCap < 2 ^ 64 := by
              have hA : (AllocHeapInv (st.regs[idx.toNat]'hi').h (st.regs[idx.toNat]'hi').base
                  (st.regs[idx.toNat]'hi').cap (st.regs[idx.toNat]'hi').live ⋆
                  (cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                   cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                   array64 (mh + 16#64) st.heaps ⋆
                   array64 (mh + 528#64) st.bases ⋆
                   array64 (mh + 1040#64) st.ends ⋆
                   regionsMemExcl idx.toNat 0 st.regs ⋆ bytes p bs ⋆ R)) m := by fperm hm1
              rcases sep_iff.mp hA with ⟨m0, _, _, _, ⟨hst, hawf, hst_l, _⟩, _⟩
              have hbnds := liveAt_some_bounds hawf.1 (by rw [hst_l]; exact hlive_i)
              exact ⟨hbnds.2.2.1, by have := hbnds.2.2.2.2; omega⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hUsable; dsimp only [vals, Arg.val]
                rw [hget_i]
                refine ⟨(st.regs[idx.toNat]'hi').base, (st.regs[idx.toNat]'hi').cap,
                  (st.regs[idx.toNat]'hi').live,
                  cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                  cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                  array64 (mh + 16#64) st.heaps ⋆
                  array64 (mh + 528#64) st.bases ⋆
                  array64 (mh + 1040#64) st.ends ⋆
                  regionsMemExcl idx.toNat 0 st.regs ⋆ bytes p bs ⋆ R,
                  by fperm hm1, ?_⟩
                intro oldCapBv holdBv
                rw [ite_eq_right hp0, hlive_i] at holdBv
                have hold_eq : oldCapBv.toNat = oldCap := holdBv
                have hold_ne0 : oldCapBv ≠ 0#64 := fun hz => by
                  have := congrArg BitVec.toNat hz; rw [hold_eq] at this; simp at this; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                    rw [hget_i]
                    dsimp only [c0ReallocSpec]
                    rw [ite_eq_right hp0]
                    refine ⟨(st.regs[idx.toNat]'hi').base, (st.regs[idx.toNat]'hi').cap,
                      (st.regs[idx.toNat]'hi').live,
                      cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
                      cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
                      array64 (mh + 16#64) st.heaps ⋆
                      array64 (mh + 528#64) st.bases ⋆
                      array64 (mh + 1040#64) st.ends ⋆
                      regionsMemExcl idx.toNat 0 st.regs ⋆ R,
                      oldCap, bs, hlive_i, hbs_len, by fperm hm1, ?_⟩
                    rw [ite_eq_right hsz0]
                    intro p2 m2 hres2
                    rcases hres2 with ⟨rfl, _hoom_i, hm2⟩ |
                        ⟨newCap, bs', hp2_ne, hp2_al, hnew_ge, hnew_le, hnew16, hnew_al,
                          hnew_fit, hp2_none, hbs'_len, hpref, hm2⟩
                    · have hm2_inv : (MultiHeapInv mh st.regs (multiLive st.regs) ⋆
                          bytes p bs ⋆ R) m2 := by
                        refine pack_mheapInv2 hwf rfl rfl ?_
                        unfold mheapMem; rw [regionsMem_focus st.regs hi']
                        fperm hm2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hMheapMalloc; dsimp only [vals, Arg.val]
                          refine ⟨st.regs, multiLive st.regs, bytes p bs ⋆ R,
                            by fperm hm2_inv, ?_⟩
                          intro p3 m3 hres3
                          rcases hres3 with ⟨rfl, hoom_all, hm3⟩ |
                              ⟨regs3, newCap, hgeom3, hp3_ne, hp3_al, hnew_ge, hnew_ac,
                                hnew16, hnew_al, hnew_fit, hp3_none, hm3⟩
                          · sym =>
                              fsteps
                              tactic =>
                                left
                                exact ⟨rfl, hoom_all, by fperm hm3⟩
                          · have hp3_ne_p : p3 ≠ p := fun heq => by
                              rw [heq, hlive] at hp3_none; nomatch hp3_none
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun cl => cl)
                                  (fun cl m' => m' = m3 ∧ cl.toNat = min oldCap newSz.toNat)
                                  ?_ ?_
                                · intro _J copyLen m' ⟨hm'_eq, hcl⟩
                                  subst hm'_eq
                                  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val]
                                  refine ⟨bs, newCap,
                                    MultiHeapInv mh regs3
                                      (AllocMap.insert (multiLive st.regs) p3 newCap) ⋆ R,
                                    by rw [hcl, hbs_len]; exact Nat.min_le_left _ _,
                                    by rw [hcl]; exact Nat.le_trans (Nat.min_le_right _ _) hnew_ge,
                                    by rw [hbs_len]; omega, by omega,
                                    by fperm hm3, ?_⟩
                                  intro bs' m4 hbs'_len hpref hm4
                                  have hm4_u : (MultiHeapInv mh regs3
                                      (AllocMap.insert (multiLive st.regs) p3 newCap) ⋆
                                      (bytes p bs ⋆ bytes p3 bs' ⋆ R)) m4 := by fperm hm4
                                  obtain ⟨st3, hwf3, rfl, hml3_eq, hm4a⟩ := unpack_mheapInv hm4_u
                                  have hi3 : idx.toNat < st3.regs.length := by
                                    rw [hgeom3.1]; exact hi'
                                  have hgeom_i := hgeom3.2 idx.toNat hi' hi3
                                  have hget3 := mheap_heaps_get hwf3 hi3
                                  have hcon3 : (st3.regs[idx.toNat]'hi3).contains p := by
                                    unfold RegionEntry.contains at hcon ⊢
                                    rw [hgeom_i.2.1, hgeom_i.2.2]; exact hcon
                                  have hlive3_p :
                                      (st3.regs[idx.toNat]'hi3).live p = some oldCap := by
                                    rw [← multiLive_eq_of_contains hwf3.2.2.2.2.2.2.1
                                      (fun j hj => (hwf3.2.2.2.2.2.2.2 j hj).1) hi3 hcon3,
                                      hml3_eq, AllocMap.insert_ne _ (Ne.symm hp3_ne_p), hlive]
                                  unfold mheapMem at hm4a
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [regionsMem_focus st3.regs hi3] at hm4a
                                      have hm4_regp : (AllocHeapInv (st3.regs[idx.toNat]'hi3).h
                                          (st3.regs[idx.toNat]'hi3).base
                                          (st3.regs[idx.toNat]'hi3).cap
                                          (st3.regs[idx.toNat]'hi3).live ⋆
                                          region p oldCap ⋆
                                          (cell64 mh (BitVec.ofNat 64 st3.regs.length) ⋆
                                           cell64 (mh + 8#64) (BitVec.ofNat 64 st3.active) ⋆
                                           array64 (mh + 16#64) st3.heaps ⋆
                                           array64 (mh + 528#64) st3.bases ⋆
                                           array64 (mh + 1040#64) st3.ends ⋆
                                           regionsMemExcl idx.toNat 0 st3.regs ⋆
                                           bytes p3 bs' ⋆ R)) m4 := by
                                        sep_frame hm4a
                                        exact fun _ hx => hbs_len ▸ bytes_to_region hx
                                      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                                      rw [hget3]
                                      refine ⟨(st3.regs[idx.toNat]'hi3).base,
                                        (st3.regs[idx.toNat]'hi3).cap,
                                        (st3.regs[idx.toNat]'hi3).live,
                                        cell64 mh (BitVec.ofNat 64 st3.regs.length) ⋆
                                        cell64 (mh + 8#64) (BitVec.ofNat 64 st3.active) ⋆
                                        array64 (mh + 16#64) st3.heaps ⋆
                                        array64 (mh + 528#64) st3.bases ⋆
                                        array64 (mh + 1040#64) st3.ends ⋆
                                        regionsMemExcl idx.toNat 0 st3.regs ⋆
                                        bytes p3 bs' ⋆ R, ?_⟩
                                      rw [ite_eq_right hp0]
                                      refine ⟨oldCap, hlive3_p, hm4_regp, fun m5 hm5 => ?_⟩
                                      have ⟨hwf4, hgeom4, hu⟩ :=
                                        mheap_erase_region_live hwf3 hi3 hcon3
                                      have hml4 : multiLive (st3.regs.set idx.toNat
                                          { st3.regs[idx.toNat]'hi3 with
                                            live := AllocMap.erase
                                              (st3.regs[idx.toNat]'hi3).live p }) =
                                          AllocMap.insert (AllocMap.erase (multiLive st.regs) p)
                                            p3 newCap := by
                                        rw [hu, hml3_eq, allocMap_erase_insert_comm hp3_ne_p]
                                      sym =>
                                        fsteps
                                        tactic =>
                                          right
                                          refine ⟨_, newCap, bs',
                                            SameRegionsGeom.trans hgeom3 hgeom4,
                                            hp3_ne, hp3_al, hnew_ge,
                                            by rw [hnew_ac]; exact Nat.le_max_right _ _,
                                            hnew16, hnew_al, hnew_fit,
                                            by rw [AllocMap.erase_ne _ hp3_ne_p]; exact hp3_none,
                                            hbs'_len, by rwa [hcl] at hpref, ?_⟩
                                          have hpack := pack_mheapInv_set_live
                                            (F := bytes p3 bs' ⋆ R) hi3 hwf4 hml4 (by fperm hm5)
                                          fperm hpack
                                · intro J hJ
                                  sym =>
                                    fsteps
                                    · tactic => refine ⟨rfl, by omega⟩
                                    · tactic => refine ⟨rfl, by omega⟩
                    · have hcon_p2 : (st.regs[idx.toNat]'hi').contains p2 := by
                        have ⟨_, hA⟩ : ∃ F, (AllocHeapInv (st.regs[idx.toNat]'hi').h
                            (st.regs[idx.toNat]'hi').base (st.regs[idx.toNat]'hi').cap
                            (AllocMap.insert (AllocMap.erase (st.regs[idx.toNat]'hi').live p)
                              p2 newCap) ⋆ F) m2 := by fperm hm2
                        exact allocHeapInv_live_contains_sep hA
                          (AllocMap.insert_self _ p2 newCap)
                      have hcon' : ∀ q c,
                          (AllocMap.insert (AllocMap.erase (st.regs[idx.toNat]'hi').live p)
                            p2 newCap) q = some c →
                          (st.regs[idx.toNat]'hi').contains q := fun q c hqc => by
                        by_cases hq2 : q = p2
                        · subst hq2; exact hcon_p2
                        · rw [AllocMap.insert_ne _ hq2] at hqc
                          by_cases hqp : q = p
                          · subst hqp; simp at hqc
                          · rw [AllocMap.erase_ne _ hqp] at hqc
                            exact hri.1.2.2.2.2.2 q c hqc
                      let r' := { st.regs[idx.toNat]'hi' with
                        live := AllocMap.insert (AllocMap.erase (st.regs[idx.toNat]'hi').live p)
                          p2 newCap }
                      have ⟨hwf', hgeom⟩ := mheapState_wf_set_region_live hwf hi' _ hcon'
                      have hp2_none_all : (AllocMap.erase (multiLive st.regs) p) p2 = none := by
                        by_cases h2p : p2 = p
                        · rw [h2p]; exact AllocMap.erase_self _ p
                        · rw [AllocMap.erase_ne _ h2p,
                            multiLive_eq_of_contains hwf.2.2.2.2.2.2.1
                              (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hi' hcon_p2]
                          rwa [AllocMap.erase_ne _ h2p] at hp2_none
                      have hml' : multiLive (st.regs.set idx.toNat r') =
                          AllocMap.insert (AllocMap.erase (multiLive st.regs) p) p2 newCap := by
                        have ⟨hwfe, _, hmle⟩ := mheap_erase_region_live hwf hi' hcon
                        let re := { st.regs[idx.toNat]'hi' with
                          live := AllocMap.erase (st.regs[idx.toNat]'hi').live p }
                        have hi_e : idx.toNat < (st.regs.set idx.toNat re).length := by
                          rw [List.length_set]; exact hi'
                        have hu2 := multiLive_set_update hwfe.2.2.2.2.2.2.1
                          (fun j hj => (hwfe.2.2.2.2.2.2.2 j hj).1) hi_e
                          (AllocMap.insert (AllocMap.erase (st.regs[idx.toNat]'hi').live p)
                            p2 newCap)
                          (fun q c hqc => by rw [List.getElem_set_self]; exact hcon' q c hqc)
                          (fun q hq2 => by
                            rw [List.getElem_set_self]; exact AllocMap.insert_ne _ hq2 _)
                          (by rw [List.getElem_set_self]; exact hcon_p2)
                        rw [AllocMap.insert_self, hmle] at hu2
                        have hset_eq : (st.regs.set idx.toNat re).set idx.toNat
                            { (st.regs.set idx.toNat re)[idx.toNat]'hi_e with
                              live := AllocMap.insert
                                (AllocMap.erase (st.regs[idx.toNat]'hi').live p)
                                p2 newCap } = st.regs.set idx.toNat r' := by
                          simp only [re, r', List.set_set, List.getElem_set_self]
                        rwa [← hset_eq]
                      sym =>
                        fsteps
                        tactic =>
                          right
                          refine ⟨_, newCap, bs', hgeom, hp2_ne, hp2_al, hnew_ge, hnew_le,
                            hnew16, hnew_al, hnew_fit, hp2_none_all, hbs'_len, hpref, ?_⟩
                          have hpack := pack_mheapInv_set_live (F := bytes p2 bs' ⋆ R)
                            hi' hwf' hml' (by fperm hm2)
                          fperm hpack
          · exfalso
            rcases hmiss with h0 | hall
            · exact hp0 h0
            · have hnone := multiLive_none_of_not_contains
                (fun j hj => (hwf.2.2.2.2.2.2.2 j hj).1) hall
              rw [hnone] at hlive; nomatch hlive

end LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
