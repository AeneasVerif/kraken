/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Layer 3 Curve Fiber Certification Core WPs (`BRep/Proofs/VKernelAlgCertCoreWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`) WP proofs:
1. `brep_vkalg_check_fiber_side_wp` (fn 22a)
2. `brep_vkalg_cert_curve_fibers_wp` (fn 22b)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Stack-Slot, `VkAlgNum`, & `VkAlgRat` Helpers -/

private theorem vk_stack8_enter0 {p : BitVec 64} {bs : List UInt8} {P : Mem 64 → Prop}
    {m m_all : Mem 64} (hlen : bs.length = 8)
    (hm : P m) (hall : (Eq m ⋆ bytes p bs) m_all) :
    storeOk m_all i64 p ∧ (cell64 p 0#64 ⋆ P) (storeMem m_all i64 p 0#64) := by
  obtain ⟨_, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hall
  obtain ⟨xs, hxsLen, hArr⟩ := region_to_array64 1 (by decide) ⟨bs, hlen, hbs.symm⟩
  match xs, hxsLen with
  | [v0], _ =>
    rw [array64_cons, array64_nil, sep_emp] at hArr
    have h1 : (cell64 p v0 ⋆ P) m_all := fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hArr⟩)
    exact store_cell64 0#64 h1

private theorem vk_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  have hm' : (P ⋆ cell64 p v) m_out := by fperm hm
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp hm'
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp)
      (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

private theorem vk_stack8_exit2 {p1 p2 v1 v2 : BitVec 64} {P : Mem 64 → Prop} {Q : Cont [i64]}
    {done1 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hm : (cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out) (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p2 8) m_out ∧ done1 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p2 v2 ⋆ _) m_out) fun m' hm' =>
    hdone1 (rc, ()) m' (vk_stack8_exit (fperm% hm' : (cell64 p1 v1 ⋆ _) m') hQ)

private theorem vk_stack8_exit3 {p1 p2 p3 v1 v2 v3 : BitVec 64} {P : Mem 64 → Prop}
    {Q done1 done2 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hdone2 : ∀ res mo, (∃ m', (Eq m' ⋆ region p2 8) mo ∧ done1 res m') → done2 res mo)
    (hm : (cell64 p3 v3 ⋆ cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out)
    (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p3 8) m_out ∧ done2 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p3 v3 ⋆ _) m_out) fun m' hm' =>
    hdone2 (rc, ()) m' (vk_stack8_exit2 hdone1 (fperm% hm') hQ)

private theorem vk_stack8_exit4 {p1 p2 p3 p4 v1 v2 v3 v4 : BitVec 64} {P : Mem 64 → Prop}
    {Q done1 done2 done3 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hdone2 : ∀ res mo, (∃ m', (Eq m' ⋆ region p2 8) mo ∧ done1 res m') → done2 res mo)
    (hdone3 : ∀ res mo, (∃ m', (Eq m' ⋆ region p3 8) mo ∧ done2 res m') → done3 res mo)
    (hm : (cell64 p4 v4 ⋆ cell64 p3 v3 ⋆ cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out)
    (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p4 8) m_out ∧ done3 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p4 v4 ⋆ _) m_out) fun m' hm' =>
    hdone3 (rc, ()) m' (vk_stack8_exit3 hdone1 hdone2 (fperm% hm') hQ)

private theorem vk_stack8_exit5 {p1 p2 p3 p4 p5 v1 v2 v3 v4 v5 : BitVec 64} {P : Mem 64 → Prop}
    {Q done1 done2 done3 done4 : Cont [i64]} {rc : BitVec 64} {m_out : Mem 64}
    (hdone1 : ∀ res mo, (∃ m', (Eq m' ⋆ region p1 8) mo ∧ Q res m') → done1 res mo)
    (hdone2 : ∀ res mo, (∃ m', (Eq m' ⋆ region p2 8) mo ∧ done1 res m') → done2 res mo)
    (hdone3 : ∀ res mo, (∃ m', (Eq m' ⋆ region p3 8) mo ∧ done2 res m') → done3 res mo)
    (hdone4 : ∀ res mo, (∃ m', (Eq m' ⋆ region p4 8) mo ∧ done3 res m') → done4 res mo)
    (hm : (cell64 p5 v5 ⋆ cell64 p4 v4 ⋆ cell64 p3 v3 ⋆ cell64 p2 v2 ⋆ cell64 p1 v1 ⋆ P) m_out)
    (hQ : ∀ m', P m' → Q (rc, ()) m') :
    ∃ m', (Eq m' ⋆ region p5 8) m_out ∧ done4 (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 p5 v5 ⋆ _) m_out) fun m' hm' =>
    hdone4 (rc, ()) m' (vk_stack8_exit4 hdone1 hdone2 hdone3 (fperm% hm') hQ)

private theorem vk_numSlot_store_eqR {p : BitVec 64} (n : VkAlgNumModel)
    (hoff : n.off < 2 ^ 64) (hlen : n.len < 2 ^ 64)
    (hneg : n.neg < 2 ^ 64) (hpad : n.pad < 2 ^ 64)
    {F : Mem 64 → Prop} {mR m : Mem 64} (hm : (VkAlgNumSlot p ⋆ (F ⋆ Eq mR)) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 n.off)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 n.len)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 n.neg)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 n.pad)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (∃ P1, (P1 ⋆ Eq mR) m1) ∧ (∃ P2, (P2 ⋆ Eq mR) m2) ∧
    (VkAlgNumAt p n ⋆ F ⋆ Eq mR) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ (F ⋆ Eq mR)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofNat 64 n.off) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofNat 64 n.len)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofNat 64 n.neg)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofNat 64 n.pad)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ⟨_, fperm% m1⟩, ⟨_, fperm% m2⟩, ?_⟩
    have hmA : (array64 p (vkAlgNumWords n) ⋆ (F ⋆ Eq mR))
        (storeMem (storeMem (storeMem (storeMem m i64 p (BitVec.ofNat 64 n.off))
          i64 (p + 8#64) (BitVec.ofNat 64 n.len))
          i64 (p + 16#64) (BitVec.ofNat 64 n.neg))
          i64 (p + 24#64) (BitVec.ofNat 64 n.pad)) := by
      unfold vkAlgNumWords; rw [vkAlg_array64_four_eq]; exact fperm% m4
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmA
    have hRes : (VkAlgNumAt p n ⋆ (F ⋆ Eq mR)) _ :=
      sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hoff, hlen, hneg, hpad, hA'⟩, hB'⟩
    exact fperm% hRes

private theorem vk_numAt_store_neg {p : BitVec 64} {n : VkAlgNumModel} {newNeg : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hNegLt : newNeg < 2 ^ 64)
    (hm : (VkAlgNumAt p n ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (VkAlgNumAt p { n with neg := newNeg } ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 newNeg)) := by
  obtain ⟨m1, m2, hu, hdj, ⟨h0, h1, _, h3, hArr⟩, hR⟩ := sep_iff.mp hm
  have hmA : (array64 p (vkAlgNumWords n) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hR⟩
  obtain ⟨ok, hm'⟩ := store_array64 (BitVec.ofNat 64 newNeg) (i := 2) (by simp [vkAlgNumWords]) hmA
  simp only [vkAlgNumWords, List.set_cons_succ, List.set_cons_zero] at ok hm'
  obtain ⟨m1', m2', hu', hdj', hArr', hR'⟩ := sep_iff.mp hm'
  exact ⟨ok, sep_iff.mpr ⟨m1', m2', hu', hdj', ⟨h0, h1, hNegLt, h3, hArr'⟩, hR'⟩⟩

private theorem vk_numInArena_zero {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hOff : off ≤ st.len) :
    VkAlgNumInArena st ⟨off, 0, 0, 0⟩ := by
  have h1 := hWf.1; have h3 := hWf.2.2.1
  exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
    fun _ => rfl, fun k hk => by dsimp at hk; omega, fun h => by dsimp at h; omega⟩

private theorem vk_numInArena_set_neg0 {st : VkAlgArenaState} {n : VkAlgNumModel}
    (hIn : VkAlgNumInArena st n) :
    VkAlgNumInArena st { n with neg := 0 } :=
  ⟨hIn.1, hIn.2.1, hIn.2.2.1, by dsimp; omega, fun _ => rfl,
    hIn.2.2.2.2.2.1, hIn.2.2.2.2.2.2⟩

private theorem vk_numInArena_set_neg {st : VkAlgArenaState} {n : VkAlgNumModel} {neg' : Nat}
    (hIn : VkAlgNumInArena st n) (hPos : 0 < n.len) (hLe1 : neg' ≤ 1) :
    VkAlgNumInArena st { n with neg := neg' } :=
  ⟨hIn.1, hIn.2.1, hIn.2.2.1, hLe1, fun h0 => by dsimp at h0; omega,
    hIn.2.2.2.2.2.1, hIn.2.2.2.2.2.2⟩

private theorem vk_numVal_nonneg_of_neg0 {limbs : List Nat} {n : VkAlgNumModel}
    (hNeg : n.neg = 0) : 0 ≤ vkAlgNumVal limbs n := by
  unfold vkAlgNumVal; simp only [hNeg, show (0 = 1) = False by decide, ↓reduceIte]
  exact Int.natCast_nonneg _

private theorem vk_numLen_pos_of_val_pos {limbs : List Nat} {n : VkAlgNumModel}
    (hWf : VkAlgNumWf limbs n) (hPos : 0 < vkAlgNumVal limbs n) :
    0 < n.len ∧ n.neg = 0 :=
  (vkAlgNumVal_gt_zero_iff hWf).mp hPos

private theorem vk_add0_eq {a b : Int} :
    (if (0 : BitVec 64).toNat % 2 = 1 then a - b else a + b) = a + b := by
  split
  · rename_i h; exact absurd h (by decide)
  · rfl

private theorem vk_fit_of_bv_ge {st : VkAlgArenaState} {need : Nat} (hWf : st.Wf)
    (hGe : need ≤ (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat) :
    need ≤ st.cap - st.len := by
  have h1 := hWf.1; have h2 := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  rw [BitVec.toNat_sub, vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
    show 2 ^ 64 - st.len + st.cap = (st.cap - st.len) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hGe
  exact hGe

private theorem vk_prefix12_to_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm; exact fperm% hm

private theorem vk_limbs_to_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt; exact fperm% hm

/-! ## 2. Function 22a: `brep_vkalg_check_fiber_side_wp` -/

private theorem vk_cfs_store_lit_steps {arenaPtr limbsPtr tmpPtr dstPtr : BitVec 64}
    {st : VkAlgArenaState} {v : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hvPos : 0 < v) (hvLt : v < 2 ^ 32)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot dstPtr ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
    let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64))
      (BitVec.ofNat 64 v)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 dstPtr (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (dstPtr + 8#64) 1#64
    let m5 := storeMem m4 i64 (dstPtr + 16#64) 0#64
    let m6 := storeMem m5 i64 (dstPtr + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧ vkAlgNumVal st1.limbs rv = (v : Int) ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 dstPtr ∧
    storeOk m3 i64 (dstPtr + 8#64) ∧ storeOk m4 i64 (dstPtr + 16#64) ∧
    storeOk m5 i64 (dstPtr + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ VkAlgNumAt dstPtr rv ⋆ F) m6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨hWf1, hExt1, hInV, hAdd1, okL, okLen, hm2⟩ :=
    vkAlg_arena_store1_steps hWf hFit hvPos hvLt (fperm% hm)
  obtain ⟨_, _, _, hValV⟩ := vkAlg_store_u64_1_wf hWf hFit hvPos hvLt
  let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
  obtain ⟨o0, o1, o2, o3, hm6⟩ := vkAlgNumSlot_store rv (by dsimp [rv]; omega)
    (by dsimp [rv]; decide) (by dsimp [rv]; decide) (by dsimp [rv]; decide)
    (fperm% hm2 : (VkAlgNumSlot dstPtr ⋆ _) _)
  refine ⟨hWf1, hExt1, hInV, ?_, hAdd1, okL, okLen, o0, o1, o2, o3, fperm% hm6⟩
  unfold vkAlgNumVal; simp [hValV]

private theorem vk_cfs_close_err
    {arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {oldOk : BitVec 64} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 okOutPtr oldOk ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have h16 := vkAlg_prefix16_close12 (fperm% hm)
  exact fperm% [VkAlgRatSlot] (vkAlg_sep_eq_to_pred hRm (fperm% h16 : (_ ⋆ Eq mR) m'))

private theorem vk_cfs_rat_unsplit {p : BitVec 64} {a b : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p a ⋆ VkAlgNumAt (p + 32#64) b ⋆ F) m) :
    (VkAlgRatSlot p ⋆ F) m := by
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt p a ⋆ _) m)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (p + 32#64) b ⋆ _) m)
  exact vkAlgRatSlot_join (fperm% s2)

private theorem vk_cfs_sturm_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr pvPtr vcPtr okOutPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr
      sCutPtr cntPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {st st5 : VkAlgArenaState}
    {pv : VkAlgPoly1Model} {vc : VkAlgRatModel} {bndN bndD : VkAlgNumModel}
    {oldOk sCutV : BitVec 64} {mR m5 : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hPvIn : ∀ x ∈ pv.coeffs, VkAlgNumInArena st x)
    (hVcIn : VkAlgRatInArena st vc) (hWf : st.Wf) (hWf5 : st5.Wf) (hExt05 : st.Extends st5)
    (hBndNIn : VkAlgNumInArena st5 bndN) (hBndDIn : VkAlgNumInArena st5 bndD)
    (hPvRoR : VkAlgPoly1RoAt pvPtr pv mR) (hVcRoR : VkAlgRatRoAt vcPtr vc mR)
    (hScrRoR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (aPtr bPtr : BitVec 64)
    (hArgs : (aPtr = ratsPtr + 896#64 ∧ bPtr = vcPtr) ∨ (aPtr = vcPtr ∧ bPtr = ratsPtr + 896#64))
    (hm5 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
            VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
            VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
            cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆
            cell64 sCutPtr sCutV ⋆ cell64 cntPtr 0#64 ⋆ Eq mR) m5)
    (hCont : ∀ (rc : BitVec 64) (cntV : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr sCutV ⋆ cell64 cntPtr 0#64 ⋆ Eq mR) m') →
      (rc = 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr sCutV ⋆ cell64 cntPtr cntV ⋆ Eq mR) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) "brep_vkalg_poly1_sturm_count"
        (Arg.var arenaPtr, Arg.var pvPtr, Arg.var aPtr, Arg.var bPtr,
         Arg.var cntPtr, Arg.var scrPtr, ()) k) m5 := by
  apply wp_call_of_spec; apply hSturm
  dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hNull : arenaPtr = 0#64 ∨ pvPtr = 0#64 ∨ cntPtr = 0#64 ∨ scrPtr = 0#64
  · refine Or.inl ⟨hNull, hCont 3#64 0#64 st5 m5 vkAlg_statusOk_3 hWf5 hExt05 (fun _ => ?_)
      (fun h => absurd h (by decide))⟩
    exact fperm% (vk_cfs_rat_unsplit
      (fperm% hm5 : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆
        VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m5))
  · obtain ⟨hPvIn5, _⟩ := vkAlgListNumInArena_extends hWf hWf5 hExt05 hPvIn
    obtain ⟨hVcIn5, _⟩ := vkAlgRatInArena_extends hWf hWf5 hExt05 hVcIn
    refine Or.inr ⟨fun h => hNull (Or.inl h), fun h => hNull (Or.inr (Or.inl h)),
      fun h => hNull (Or.inr (Or.inr (Or.inl h))), fun h => hNull (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      st5, pv, 0#64, _, hPvIn5, fperm% hm5, fun mF hmF => ?_, ?_⟩
    · refine ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPvRoR,
        vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrRoR, fun _ _ => ?_⟩
      have hBndRo : VkAlgRatRoAt (ratsPtr + 896#64) ⟨bndN, bndD⟩ mF :=
        ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) mF),
         vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) mF)⟩
      have hVcRoF := vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hVcRoR
      rcases hArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨bndN, bndD⟩, vc, hBndNIn, hBndDIn, hVcIn5.1, hVcIn5.2.1, hBndRo, hVcRoF⟩
      · exact ⟨vc, ⟨bndN, bndD⟩, hVcIn5.1, hVcIn5.2.1, hBndNIn, hBndDIn, hVcRoF, hBndRo⟩
    · intro rc cnt st6 m6 hRc6 hWf6 hExt6 h6Ok h6Err
      by_cases hOk : rc = 1#64
      · obtain ⟨_, hm6⟩ := h6Ok hOk
        have hmU := vk_cfs_rat_unsplit (fperm% hm6 :
          (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m6)
        exact hCont rc (BitVec.ofNat 64 cnt) st6 m6 hRc6 hWf6
          (vkAlgArenaExtends_trans hExt05 hExt6) (fun h => absurd hOk h) (fun _ => fperm% hmU)
      · have hm6 := h6Err hOk
        have hmU := vk_cfs_rat_unsplit (fperm% hm6 :
          (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m6)
        exact hCont rc 0#64 st6 m6 hRc6 hWf6
          (vkAlgArenaExtends_trans hExt05 hExt6) (fun _ => fperm% hmU) (fun h => absurd h hOk)

private theorem vk_cfs_eval_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr pvPtr vcPtr okOutPtr limbsPtr tmpPtr numsPtr polysPtr ratsPtr sCutPtr : BitVec 64}
    {st st4 : VkAlgArenaState} {pv : VkAlgPoly1Model} {vc : VkAlgRatModel}
    {bndN bndD : VkAlgNumModel} {oldOk : BitVec 64} {mR mS : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hPvIn : ∀ x ∈ pv.coeffs, VkAlgNumInArena st x)
    (hVcIn : VkAlgRatInArena st vc) (hWf : st.Wf) (hWf4 : st4.Wf) (hExt04 : st.Extends st4)
    (hPvRoR : VkAlgPoly1RoAt pvPtr pv mR) (hVcRoR : VkAlgRatRoAt vcPtr vc mR)
    (hmS : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st4 12 ⋆
            VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
            VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
            cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆
            cell64 sCutPtr 0#64 ⋆ Eq mR) mS)
    (hCont : ∀ (rc : BitVec 64) (sCutV : BitVec 64) (st5 : VkAlgArenaState) (m5 : Mem 64),
      vkAlgStatusOk rc → st5.Wf → st4.Extends st5 →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr 0#64 ⋆ Eq mR) m5) →
      (rc = 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆
         cell64 sCutPtr sCutV ⋆ Eq mR) m5) →
      wp Γ Q X (k (rc, ())) m5) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) "brep_vkalg_poly1_eval_rat_sgn"
        (Arg.var arenaPtr, Arg.var pvPtr, Arg.var vcPtr, Arg.var sCutPtr, ()) k) mS := by
  apply wp_call_of_spec; apply hEval
  dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hNull : arenaPtr = 0#64 ∨ pvPtr = 0#64 ∨ vcPtr = 0#64 ∨ sCutPtr = 0#64
  · refine Or.inl ⟨hNull, hCont 3#64 0#64 st4 mS vkAlg_statusOk_3 hWf4
      (vkAlgArenaExtends_refl st4) (fun _ => ?_) (fun h => absurd h (by decide))⟩
    exact fperm% (vk_cfs_rat_unsplit (fperm% hmS :
      (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) mS))
  · obtain ⟨hPvIn4, _⟩ := vkAlgListNumInArena_extends hWf hWf4 hExt04 hPvIn
    obtain ⟨hVcIn4, _⟩ := vkAlgRatInArena_extends hWf hWf4 hExt04 hVcIn
    refine Or.inr ⟨fun h => hNull (Or.inl h), fun h => hNull (Or.inr (Or.inl h)),
      fun h => hNull (Or.inr (Or.inr (Or.inl h))), fun h => hNull (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, st4, pv, vc, 0#64, _, hPvIn4, hVcIn4.1, hVcIn4.2.1, fperm% hmS,
      fun mF hmF => ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPvRoR,
        vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hVcRoR⟩, ?_⟩
    intro rc5 st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
    by_cases hOk : rc5 = 1#64
    · obtain ⟨_, _, hm5⟩ := h5Ok hOk
      exact hCont rc5 _ st5 m5 (vkAlg_statusOk_of_1356 hRc5) hWf5 hExt5
        (fun h => absurd hOk h) (fun _ => fperm% hm5)
    · have hm5 := h5Err hOk
      exact hCont rc5 0#64 st5 m5 (vkAlg_statusOk_of_1356 hRc5) hWf5 hExt5
        (fun _ => fperm% (vk_cfs_rat_unsplit (fperm% hm5 :
          (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆
           VkAlgNumAt (ratsPtr + 896#64 + 32#64) bndD ⋆ _) m5)))
        (fun h => absurd h hOk)

private theorem vk_cfs_err_exit2 {arenaPtr limbsPtr tmpPtr okOutPtr numsPtr polysPtr ratsPtr
    sCutPtr cntPtr : BitVec 64} {st st' : VkAlgArenaState}
    {rc oldOk sCutV cntV : BitVec 64} {mR m6 : Mem 64} {R : Mem 64 → Prop} {Q : Cont [i64]}
    {doneS : Cont [i64]} (hRm : R mR) (hRc : vkAlgStatusOk rc) (hNe : rc ≠ 1#64)
    (hWf' : st'.Wf) (hExt : st.Extends st')
    (hdoneS : ∀ res m_out, (∃ m', (Eq m' ⋆ region sCutPtr 8) m_out ∧ Q res m') → doneS res m_out)
    (hQ : ∀ (rc : BitVec 64) (okV : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → okV ≤ 1 ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         cell64 okOutPtr (BitVec.ofNat 64 okV) ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 okOutPtr oldOk ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m') →
      Q (rc, ()) m')
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
           cell64 sCutPtr sCutV ⋆ cell64 cntPtr cntV ⋆ Eq mR) m6) :
    ∃ m', (Eq m' ⋆ region cntPtr 8) m6 ∧ doneS (rc, ()) m' :=
  vk_stack8_exit (fperm% hm : (cell64 cntPtr cntV ⋆ _) m6) fun m' hm' =>
    hdoneS (rc, ()) m' (vk_stack8_exit (fperm% hm' : (cell64 sCutPtr sCutV ⋆ _) m') fun m'' hm'' =>
      hQ rc 0 st' m'' hRc hWf' hExt (fun h => absurd h hNe)
        (fun _ => vk_cfs_close_err hRm (fperm% hm'')))

public theorem brep_vkalg_check_fiber_side_wp (Γ : Env)
    (hCmpMag : Γ.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec) :
    ∀ xs m Q X, brepVkAlgCheckFiberSideSpec xs m Q X →
      Func.wp Γ brep_vkalg_check_fiber_side.body xs m Q X := by
  dsimp [brep_vkalg_check_fiber_side]
  rintro ⟨arenaPtr, pvPtr, vcPtr, modeBv, okOutPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      st, pv, vc, oldOk, R, hPvIn, hVcIn, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 okOutPtr oldOk ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 okOutPtr oldOk ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ Eq mR) m :=
    fperm% [VkAlgRatSlot] (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hPvRoR, hVcRoR, hScrRoR⟩ := hRoR mR hRm
  have hPvRo := vkAlgPoly1RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPvRoR
  rcases hPvRo with ⟨pvCPtr, hPvLenLe, hPvCapLe, _, hLdPvC, hLdPvLen, _, _, _, _⟩
  have hP12 := vkAlg_prefix16_open12 (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  have hLimbs0 := vk_prefix12_to_limbs (fperm% hP12 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp0⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hPvLen64 := vkAlg_bv64_ofNat_toNat (n := pv.coeffs.length) (by omega)
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hR14 := vkAlg_bv64_idx64_k (k := 14#64) (c := 896#64)
  have hmEqHide : VkAlgHide _ := ⟨hmEq0⟩; have hP12Hide : VkAlgHide _ := ⟨hP12⟩
  clear hm0 hmEq0 hP12 hLimbs0 hmAr0
  unfold Func.wp brep_vkalg_check_fiber_side_body
  fsteps_straight; apply vkAlg_wp_load64 hLdPvLen; fguard => _ _
  · obtain ⟨okSt, hmSt⟩ := store_cell64 1#64 (fperm% hmEqHide.val : (cell64 okOutPtr oldOk ⋆ _) m)
    fsteps_straight; apply vkAlg_wp_store64_imm okSt; fsteps_straight
    exact hQ 1#64 1 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨Nat.le_refl 1,
        fperm% [VkAlgRatSlot] (vkAlg_sep_eq_to_pred hRm (fperm% hmSt : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)
  fsteps_straight; apply vkAlg_wp_load64 hLdTmp0; fsteps_straight
  obtain ⟨ot0, ot1, ot2, ot3, hmT12⟩ := vkAlgNumSlot_store ⟨0, 0, 0, 0⟩
    (by decide) (by decide) (by decide) (by decide)
    (fperm% hP12Hide.val : (VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) m)
  have hmT12Hide : VkAlgHide _ := ⟨hmT12⟩; clear hmT12
  rw [hI12]; apply vkAlg_wp_store64_imm ot0; fsteps_straight
  rw [hI12]; apply vkAlg_wp_store64_imm ot1; fsteps_straight
  rw [hI12]; apply vkAlg_wp_store64_imm ot2; fsteps_straight
  rw [hI12]; apply vkAlg_wp_store64_imm ot3; fsteps_straight
  floop_inv
    (inv := fun (k, ()) ml =>
      k.toNat ≤ pv.coeffs.length ∧ ∃ t12 : VkAlgNumModel, VkAlgNumInArena st t12 ∧ t12.neg = 0 ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
         VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ Eq mR) ml)
    (μ := fun (k, ()) => pv.coeffs.length - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, ⟨0, 0, 0, 0⟩, vk_numInArena_zero hWf (Nat.zero_le _), rfl,
      fperm% hmT12Hide.val⟩
  rename_i ml ih hKLe t12 hT12In hT12Neg hmL
  have hPvRoL := vkAlgPoly1RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hPvRoR
  rcases hPvRoL with ⟨pvCPtrL, _, _, _, hLdPvCL, hLdPvLenL, _, _, _, _⟩
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_straight; apply vkAlg_wp_load64 hLdPvLenL; fguard => hKLtBv _
  · have hKLt : k.toNat < pv.coeffs.length := by omega
    have hLimbsL := vk_prefix12_to_limbs
      (fperm% hmLHide.val : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) ml)
    obtain ⟨_, hmArL⟩ := vkAlgArenaLimbsAt_open
      (fperm% hLimbsL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) ml)
    obtain ⟨hLdLPL, _, _, _⟩ := vkAlg_arena_hdr_loads (fperm% hmArL : (array64 arenaPtr _ ⋆ _) ml)
    have hCapSt := hWf.2.1; have hLLenSt := hWf.2.2.1
    have hArrRoL := vkAlgU64ArrayAt_to_ro (by omega)
      (fperm% hmArL : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) ml)
    have hT12Ro := vkAlgNumAt_to_ro (fperm% hmLHide.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) ml)
    let ck := pv.coeffs[k.toNat]'hKLt
    have hCkRo :=
      vkAlg_poly1Ro_elem_at hKLt hPvRoR (fperm% hmLHide.val) hLdPvCL (fperm% hmLHide.val)
    have hCkIn := hPvIn ck (List.getElem_mem hKLt)
    have hCkOff : loadVal ml i64 (pvCPtrL + k * (32 : BitVec 64)) =
        some (BitVec.ofNat 64 ck.off) := by rw [vkAlg_bv64_mul32]; exact hCkRo.2.2.2.2.1
    have hCkLen : loadVal ml i64 (pvCPtrL + k * (32 : BitVec 64) + 8#64) =
        some (BitVec.ofNat 64 ck.len) := by rw [vkAlg_bv64_mul32]; exact hCkRo.2.2.2.2.2.1
    clear hLimbsL hmArL
    fsteps_straight; apply vkAlg_wp_load64 hLdLPL
    fsteps_straight; apply vkAlg_wp_load64 hLdPvCL
    fsteps_straight; apply vkAlg_wp_load64 hCkOff
    fsteps_straight; apply vkAlg_wp_load64 hLdPvCL
    fsteps_straight; apply vkAlg_wp_load64 hCkLen
    fsteps_straight; rw [hI12]; apply vkAlg_wp_load64 hT12Ro.2.2.2.2.1
    fsteps_straight; rw [hI12]; apply vkAlg_wp_load64 hT12Ro.2.2.2.2.2.1
    fsteps_straight; apply wp_call_of_spec; apply hCmpMag
    dsimp only [vals, Arg.val, brepVkAlgBiCmpMagSpec]
    have hCkOff64 := vkAlg_bv64_ofNat_toNat hCkRo.1
    have hCkLen64 := vkAlg_bv64_ofNat_toNat hCkRo.2.1
    have hT12Off64 := vkAlg_bv64_ofNat_toNat hT12Ro.1
    have hT12Len64 := vkAlg_bv64_ofNat_toNat hT12Ro.2.1
    refine ⟨st.limbs, hArrRoL, ?_, ?_, ?_⟩
    · rw [hCkOff64, hCkLen64]
      exact ⟨hCkIn.2.1, hCkIn.2.2.1, Nat.zero_le _, fun _ => rfl,
        hCkIn.2.2.2.2.2.1, hCkIn.2.2.2.2.2.2⟩
    · rw [hT12Off64, hT12Len64]
      exact ⟨hT12In.2.1, hT12In.2.2.1, Nat.zero_le _, fun _ => rfl,
        hT12In.2.2.2.2.2.1, hT12In.2.2.2.2.2.2⟩
    have hK1 : (k + 1#64).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
    apply wp_join_group (ts := []) (P := fun () mJ =>
      ∃ t12' : VkAlgNumModel, VkAlgNumInArena st t12' ∧ t12'.neg = 0 ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
         VkAlgNumAt (tmpPtr + 384#64) t12' ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ Eq mR) mJ)
    · rintro _J ⟨⟩ mJ ⟨t12', hT12'In, hT12'Neg, hmJ⟩
      fsteps_straight
      exact ih (k + 1#64, ()) mJ (by change pv.coeffs.length - (k + 1#64).toNat < _; omega)
        ⟨by change (k + 1#64).toNat ≤ _; omega, t12', hT12'In, hT12'Neg, hmJ⟩
    intro J hJ
    fguard => _ _
    · have hmSl := vkAlgNumAt_to_slot_sep
        (fperm% hmLHide.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) ml)
      let ck0 : VkAlgNumModel := ⟨ck.off, ck.len, 0, 0⟩
      obtain ⟨oc0, oc1, oc2, oc3, ⟨_, hEq1⟩, _, hmCk⟩ := vk_numSlot_store_eqR
        (p := tmpPtr + 384#64) ck0 hCkRo.1 hCkRo.2.1 (by dsimp [ck0]; decide)
        (by dsimp [ck0]; decide) (fperm% hmSl : (VkAlgNumSlot (tmpPtr + 384#64) ⋆ (_ ⋆ Eq mR)) ml)
      have hPvRo1 := vkAlgPoly1RoAt_lift hEq1 hPvRoR
      rcases hPvRo1 with ⟨pvCPtr1, _, _, _, hLdPvC1, _, _, _, _, _⟩
      have hCkRo1 := vkAlg_poly1Ro_elem_at hKLt hPvRoR (fperm% hmLHide.val) hLdPvCL hEq1
      have hEqC1 : pvCPtr1 = pvCPtrL := by
        rcases hPvRoR with ⟨c0, _, _, _, l0, _⟩
        have ha := loadVal_frame (fperm% hmLHide.val : (Eq mR ⋆ _) ml) l0
        have hb := loadVal_frame (fperm% hEq1 : (Eq mR ⋆ _) _) l0
        rw [hLdPvCL] at ha; cases ha; rw [hLdPvC1] at hb; cases hb; rfl
      have hCkLen1 := hCkRo1.2.2.2.2.2.1; rw [← vkAlg_bv64_mul32, ← hEqC1] at hCkLen1
      have hmCkHide : VkAlgHide _ := ⟨hmCk⟩; clear hmSl hmCk hEq1
      fsteps_straight; apply vkAlg_wp_load64 hLdPvCL
      fsteps_straight; apply vkAlg_wp_load64 hCkOff
      fsteps_straight; rw [hI12]; apply vkAlg_wp_store64 oc0
      fsteps_straight; apply vkAlg_wp_load64 hLdPvC1
      fsteps_straight; apply vkAlg_wp_load64 hCkLen1
      fsteps_straight; rw [hI12]; apply vkAlg_wp_store64 oc1
      fsteps_straight; rw [hI12]; apply vkAlg_wp_store64_imm oc2
      fsteps_straight; rw [hI12]; apply vkAlg_wp_store64_imm oc3; fsteps_straight
      apply hJ
      exact ⟨ck0, vk_numInArena_set_neg0 (vkAlgNumInArena_zeroPad hCkIn), rfl, fperm% hmCkHide.val⟩
    · fsteps_straight; apply hJ; exact ⟨t12, hT12In, hT12Neg, hmLHide.val⟩
  have hVcRoL := vkAlgRatRoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hVcRoR
  let vc0 : VkAlgNumModel := ⟨vc.num.off, vc.num.len, 0, 0⟩
  have hVc0In : VkAlgNumInArena st vc0 := vk_numInArena_set_neg0 (vkAlgNumInArena_zeroPad hVcIn.1)
  obtain ⟨ov0, ov1, ov2, ov3, ⟨_, hEqV1⟩, _, hmV⟩ := vk_numSlot_store_eqR
    (p := tmpPtr + 416#64) vc0 hVcRoL.1.1 hVcRoL.1.2.1 (by dsimp [vc0]; decide)
    (by dsimp [vc0]; decide)
    (fperm% hmLHide.val : (VkAlgNumSlot (tmpPtr + 416#64) ⋆ (_ ⋆ Eq mR)) ml)
  have hVcRo1 := vkAlgRatRoAt_lift hEqV1 hVcRoR
  have hmVHide : VkAlgHide _ := ⟨hmV⟩; clear hmV hEqV1 hmLHide
  fsteps_straight; apply vkAlg_wp_load64 hVcRoL.1.2.2.2.2.1
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64 ov0
  fsteps_straight; apply vkAlg_wp_load64 hVcRo1.1.2.2.2.2.2.1
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64 ov1
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm ov2
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm ov3
  fsteps_straight; rw [hI12, hI13, hI14]
  have hLimbsV := vk_prefix12_to_limbs (fperm% hmVHide.val : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) _)
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, t12, vc0, _, hT12In, hVc0In, fperm% hLimbsV,
    fun mF hmF => ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) vc0 ⋆ _) mF)⟩, ?_⟩
  intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
  fguard => hNe1 hEq1
  · fsteps_straight
    have hm1 := vk_limbs_to_prefix12 (fperm% (h1Err (vkAlg_bv64_rc5_of_15 hRc1 hNe1)))
    have s1 := vkAlgNumAt_to_slot_sep (fperm% hm1 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m1)
    have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) vc0 ⋆ _) m1)
    exact hQ rc1 0 st1 m1 (vkAlg_statusOk_of_15 hRc1) hWf1 hExt1 (fun h => absurd h hNe1)
      (fun _ => vk_cfs_close_err hRm (fperm% s2))
  obtain ⟨t14, hInT14, hValT14, hm1⟩ := h1Ok hEq1
  have hT14NN : 0 ≤ vkAlgNumVal st1.limbs t14 := by
    rw [hValT14, vk_add0_eq]
    exact Int.add_nonneg (vk_numVal_nonneg_of_neg0 (limbs := st.limbs) hT12Neg)
      (vk_numVal_nonneg_of_neg0 (limbs := st.limbs) (n := vc0) rfl)
  have hm1' := vkAlgNumAt_to_slot_sep (fperm% hm1 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m1)
  have hm1'' := vkAlgNumAt_to_slot_sep (fperm% hm1' : (VkAlgNumAt (tmpPtr + 416#64) vc0 ⋆ _) m1)
  obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
    (fperm% hm1'' : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ _) m1)
  obtain ⟨hLdLP1, hLdLen1, hLdCap1, _⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) m1)
  have hm1Hide : VkAlgHide _ := ⟨hm1''⟩; clear hm1 hm1' hm1'' hmAr1
  fsteps_straight; apply vkAlg_wp_load64 hLdLen1
  fsteps_straight; apply vkAlg_wp_load64 hLdCap1
  fguard => _ hNotUlt1
  · fsteps_straight
    have hmE := vk_limbs_to_prefix12 (fperm% hm1Hide.val)
    have s3 := vkAlgNumAt_to_slot_sep (fperm% hmE : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m1)
    exact hQ 5#64 0 st1 m1 vkAlg_statusOk_5 hWf1 hExt1 (fun h => absurd h (by decide))
      (fun _ => vk_cfs_close_err hRm (fperm% s3))
  have hFit1 := vk_fit_of_bv_ge hWf1 hNotUlt1
  obtain ⟨hWf2, hExt2, hInTwo, hValTwo, hAdd2, okL2, okLen2, o20, o21, o22, o23, hm2⟩ :=
    vk_cfs_store_lit_steps (v := 2) hWf1 hFit1 (by decide) (by decide)
      (fperm% hm1Hide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
        VkAlgNumSlot (tmpPtr + 416#64) ⋆ _) m1)
  have hScrRo2 := vkAlgScratchHdrRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hScrRoR
  have hSpR2 := vkAlgRatSlot_split
    (fperm% hm2 : (VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆ _) _)
  have hm2Hide : VkAlgHide _ := ⟨hSpR2⟩; clear hm2 hSpR2 hm1Hide
  fsteps_straight; apply vkAlg_wp_load64 hLdLP1
  fsteps_straight; apply vkAlg_wp_store64_imm okL2
  fsteps_straight; rw [hAdd2]; apply vkAlg_wp_store64 okLen2
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64 o20
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm o21
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm o22
  fsteps_straight; rw [hI13]; apply vkAlg_wp_store64_imm o23
  fsteps_straight; apply vkAlg_wp_load64 hScrRo2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hI14, hI13, hR14]
  obtain ⟨hInT14_2, hVT14_2⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInT14
  have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, _, t14, ⟨st1.len, 1, 0, 0⟩, _, hInT14_2, hInTwo, fperm% hm2Hide.val,
    fun mF hmF => ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) mF)⟩, ?_⟩
  intro rc3 st3 m3 hRc3 hWf3 hExt3 h3Ok h3Err
  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
  fguard => hNe3 hEq3
  · fsteps_straight
    have hm3 := vk_limbs_to_prefix12 (fperm% (h3Err (vkAlg_bv64_rc5_of_15 hRc3 hNe3)))
    have s1 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m3)
    have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m3)
    have jR := vkAlgRatSlot_join (fperm% s2 :
      (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m3)
    exact hQ rc3 0 st3 m3 (vkAlg_statusOk_of_15 hRc3) hWf3 hExt03 (fun h => absurd h hNe3)
      (fun _ => vk_cfs_close_err hRm (fperm% jR))
  obtain ⟨bndN, hInBndN, hValBndN, hm3⟩ := h3Ok hEq3
  have hBndNPos : 0 < bndN.len ∧ bndN.neg = 0 := by
    apply vk_numLen_pos_of_val_pos hInBndN.2
    rw [hValBndN, vk_add0_eq, hVT14_2, hValTwo]
    exact Int.add_pos_of_nonneg_of_pos hT14NN (by decide)
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m3)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m3)
  obtain ⟨_, hmAr3⟩ := vkAlgArenaLimbsAt_open
    (fperm% s2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st3 ⋆ _) m3)
  obtain ⟨hLdLP3, hLdLen3, hLdCap3, _⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr3 : (array64 arenaPtr _ ⋆ _) m3)
  have hm3Hide : VkAlgHide _ := ⟨s2⟩; clear hm3 s1 s2 hmAr3
  fsteps_straight; apply vkAlg_wp_load64 hLdLen3
  fsteps_straight; apply vkAlg_wp_load64 hLdCap3
  fguard => _ hNotUlt3
  · fsteps_straight
    have hmE := vk_limbs_to_prefix12 (fperm% hm3Hide.val)
    have sB := vkAlgNumAt_to_slot_sep (fperm% hmE : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) m3)
    have jR := vkAlgRatSlot_join (fperm% sB :
      (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m3)
    exact hQ 5#64 0 st3 m3 vkAlg_statusOk_5 hWf3 hExt03 (fun h => absurd h (by decide))
      (fun _ => vk_cfs_close_err hRm (fperm% jR))
  have hFit3 := vk_fit_of_bv_ge hWf3 hNotUlt3
  obtain ⟨hWf4, hExt4, hInOne, _, hAdd4, okL4, okLen4, o40, o41, o42, o43, hm4⟩ :=
    vk_cfs_store_lit_steps (v := 1) hWf3 hFit3 (by decide) (by decide)
      (fperm% hm3Hide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st3 ⋆
        VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m3)
  have hm4P12 := vk_limbs_to_prefix12 (fperm% hm4)
  have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
  obtain ⟨hInBndN4, _⟩ := vkAlgNumInArena_extends hWf3 hWf4 hExt4 hInBndN
  have hm4Hide : VkAlgHide _ := ⟨hm4P12⟩; clear hm4 hm4P12 hm3Hide
  fsteps_straight; apply vkAlg_wp_load64 hLdLP3
  fsteps_straight; apply vkAlg_wp_store64_imm okL4
  fsteps_straight; rw [hAdd4]; apply vkAlg_wp_store64 okLen4
  fsteps_straight; apply vkAlg_wp_store64 o40
  fsteps_straight; apply vkAlg_wp_store64_imm_add o41
  fsteps_straight; apply vkAlg_wp_store64_imm_add o42
  fsteps_straight; apply vkAlg_wp_store64_imm_add o43
  fsteps_straight
  rename_i sCutPtr bsS _ hLenS mS0 hmS0 doneS hdoneS
  obtain ⟨okSC0, hmSC⟩ := vk_stack8_enter0 hLenS hm4Hide.val hmS0
  have hmSCHide : VkAlgHide _ := ⟨hmSC⟩; clear hmSC hmS0 hm4Hide
  apply vkAlg_wp_store64_imm okSC0; fsteps_straight
  apply vk_cfs_eval_call (okOutPtr := okOutPtr) (oldOk := oldOk)
    hEval hPvIn hVcIn hWf hWf4 hExt04 hPvRoR hVcRoR (fperm% hmSCHide.val)
  intro rc5 sCutV st5 m5 hRc5 hWf5 hExt5 h5Err h5Ok
  have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
  fguard => hNe5 hEq5
  · fsteps_straight
    exact vk_stack8_exit (fperm% (h5Err hNe5) : (cell64 sCutPtr 0#64 ⋆ _) m5) fun m' hm' =>
      hQ rc5 0 st5 m' hRc5 hWf5 hExt05 (fun h => absurd h hNe5)
        (fun _ => vk_cfs_close_err hRm (fperm% hm'))
  fsteps_straight
  rename_i cntPtr bsC _ hLenC mC0 hmC0 doneC hdoneC
  have hm5 := h5Ok hEq5
  obtain ⟨hInBndN5, _⟩ := vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInBndN4
  obtain ⟨hInOne5, _⟩ := vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInOne
  obtain ⟨okC0, hmC'⟩ := vk_stack8_enter0 hLenC hm5 hmC0
  have hmCHide : VkAlgHide _ := ⟨hmC'⟩; clear hmC' hmC0 hm5
  apply vkAlg_wp_store64_imm okC0; fsteps_straight
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
    ∃ (stJ : VkAlgArenaState) (cntV : BitVec 64), stJ.Wf ∧ st.Extends stJ ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 12 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
       VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
       cell64 sCutPtr sCutV ⋆ cell64 cntPtr cntV ⋆ Eq mR) mJ)
  · rintro _J ⟨_, ⟨⟩⟩ mJ ⟨stJ, cntV, hWfJ, hExtJ, hmJ⟩
    have hLdCnt := loadVal_cell64 (fperm% hmJ : (cell64 cntPtr cntV ⋆ _) mJ)
    have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
    apply wp_join_group (ts := [i64]) (P := fun (okBv, ()) mT =>
      mT = mJ ∧ ∃ okV : Nat, okV ≤ 1 ∧ okBv = BitVec.ofNat 64 okV)
    · rintro _Jt ⟨okBv, ⟨⟩⟩ mT ⟨rfl, okV, hOkLe, rfl⟩
      obtain ⟨okO, hmO⟩ := store_cell64 (BitVec.ofNat 64 okV)
        (fperm% hmJHide.val : (cell64 okOutPtr oldOk ⋆ _) _)
      fsteps_straight; apply vkAlg_wp_store64 okO; fsteps_straight
      exact vk_stack8_exit (fperm% hmO : (cell64 cntPtr cntV ⋆ _) _) fun m' hm' =>
        hdoneS (1#64, ()) m' (vk_stack8_exit (fperm% hm' : (cell64 sCutPtr sCutV ⋆ _) m')
          fun m'' hm'' => hQ 1#64 okV stJ m'' vkAlg_statusOk_1 hWfJ hExtJ
            (fun _ => ⟨hOkLe, vk_cfs_close_err hRm (fperm% hm'')⟩) (fun h => absurd rfl h))
    intro Jt hJt
    fsteps_straight; apply vkAlg_wp_load64 hLdCnt; fguard => _ _
    · fsteps_straight; apply hJt; exact ⟨rfl, 1, Nat.le_refl 1, rfl⟩
    · fsteps_straight; apply hJt; exact ⟨rfl, 0, Nat.zero_le 1, rfl⟩
  intro J hJ
  fguard => _ _
  · obtain ⟨okN, hmN⟩ := vk_numAt_store_neg (newNeg := 1) (by decide)
      (fperm% hmCHide.val : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) _)
    have hmNHide : VkAlgHide _ := ⟨hmN⟩; clear hmN
    fsteps_straight; apply vkAlg_wp_store64_imm okN; fsteps_straight
    apply vk_cfs_sturm_call (okOutPtr := okOutPtr) (sCutPtr := sCutPtr) (oldOk := oldOk)
      (sCutV := sCutV) hSturm hPvIn hVcIn hWf hWf5 hExt05
      (vk_numInArena_set_neg hInBndN5 hBndNPos.1 (Nat.le_refl 1)) hInOne5 hPvRoR hVcRoR hScrRoR
      (ratsPtr + 896#64) vcPtr (Or.inl ⟨rfl, rfl⟩) (fperm% hmNHide.val)
    intro rc6 cntV st6 m6 hRc6 hWf6 hExt06 h6Err h6Ok
    fguard => hNe6 hEq6
    · fsteps_straight
      exact vk_cfs_err_exit2 hRm hRc6 hNe6 hWf6 hExt06 hdoneS hQ (h6Err hNe6)
    have hm6 := h6Ok hEq6
    have hLdS := loadVal_cell64 (fperm% hm6 : (cell64 sCutPtr sCutV ⋆ _) m6)
    have hLdC := loadVal_cell64 (fperm% hm6 : (cell64 cntPtr cntV ⋆ _) m6)
    have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6
    fsteps_straight
    apply wp_join_group (ts := []) (P := fun () mI =>
      ∃ cntI : BitVec 64,
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st6 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr sCutV ⋆ cell64 cntPtr cntI ⋆ Eq mR) mI)
    · rintro _Ji ⟨⟩ mI ⟨cntI, hmI⟩; exact hJ (rc6, ()) mI ⟨st6, cntI, hWf6, hExt06, hmI⟩
    intro Ji hJi
    fguard => _ _
    · fsteps_straight; apply vkAlg_wp_load64 hLdS; fguard => _ _
      · fsteps_straight; apply vkAlg_wp_load64 hLdC; fguard => _ _
        · fsteps_straight; apply vkAlg_wp_load64 hLdC; fsteps_straight
          obtain ⟨okCm, hmCm⟩ := store_cell64 (cntV - 1#64)
            (fperm% hm6Hide.val : (cell64 cntPtr cntV ⋆ _) m6)
          apply vkAlg_wp_store64 okCm; fsteps_straight; apply hJi; exact ⟨cntV - 1#64, fperm% hmCm⟩
        · fsteps_straight; apply hJi; exact ⟨cntV, hm6Hide.val⟩
      · fsteps_straight; apply hJi; exact ⟨cntV, hm6Hide.val⟩
    · fsteps_straight; apply hJi; exact ⟨cntV, hm6Hide.val⟩
  · obtain ⟨okN, hmN⟩ := vk_numAt_store_neg (newNeg := 0) (by decide)
      (fperm% hmCHide.val : (VkAlgNumAt (ratsPtr + 896#64) bndN ⋆ _) _)
    have hmNHide : VkAlgHide _ := ⟨hmN⟩; clear hmN
    fsteps_straight; apply vkAlg_wp_store64_imm okN; fsteps_straight
    apply vk_cfs_sturm_call (okOutPtr := okOutPtr) (sCutPtr := sCutPtr) (oldOk := oldOk)
      (sCutV := sCutV) hSturm hPvIn hVcIn hWf hWf5 hExt05
      (vk_numInArena_set_neg0 hInBndN5) hInOne5 hPvRoR hVcRoR hScrRoR
      vcPtr (ratsPtr + 896#64) (Or.inr ⟨rfl, rfl⟩) (fperm% hmNHide.val)
    intro rc6 cntV st6 m6 hRc6 hWf6 hExt06 h6Err h6Ok
    fguard => hNe6 hEq6
    · fsteps_straight
      exact vk_cfs_err_exit2 hRm hRc6 hNe6 hWf6 hExt06 hdoneS hQ (h6Err hNe6)
    have hm6 := h6Ok hEq6
    have hLdS := loadVal_cell64 (fperm% hm6 : (cell64 sCutPtr sCutV ⋆ _) m6)
    have hLdC := loadVal_cell64 (fperm% hm6 : (cell64 cntPtr cntV ⋆ _) m6)
    have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6
    fsteps_straight
    apply wp_join_group (ts := []) (P := fun () mI =>
      ∃ cntI : BitVec 64,
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st6 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 okOutPtr oldOk ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatSlot (ratsPtr + BitVec.ofNat 64 (64 * 14)) ⋆
         cell64 sCutPtr sCutV ⋆ cell64 cntPtr cntI ⋆ Eq mR) mI)
    · rintro _Ji ⟨⟩ mI ⟨cntI, hmI⟩; exact hJ (rc6, ()) mI ⟨st6, cntI, hWf6, hExt06, hmI⟩
    intro Ji hJi
    fguard => _ _
    · fsteps_straight; apply vkAlg_wp_load64 hLdS; fguard => _ _
      · fsteps_straight; apply vkAlg_wp_load64 hLdC; fsteps_straight
        obtain ⟨okCp, hmCp⟩ := store_cell64 (cntV + 1#64)
          (fperm% hm6Hide.val : (cell64 cntPtr cntV ⋆ _) m6)
        apply vkAlg_wp_store64 okCp; fsteps_straight; apply hJi; exact ⟨cntV + 1#64, fperm% hmCp⟩
      · fsteps_straight; apply hJi; exact ⟨cntV, hm6Hide.val⟩
    · fsteps_straight; apply hJi; exact ⟨cntV, hm6Hide.val⟩

#assert_std3 brep_vkalg_check_fiber_side_wp

/-! ## 3. Function 22b: `brep_vkalg_cert_curve_fibers_wp` -/

private theorem vk_fib_pos_mul_pos {limbs : List Nat} {a b c : VkAlgNumModel}
    (haWf : VkAlgNumWf limbs a) (hbWf : VkAlgNumWf limbs b) (hcWf : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len ∧ c.neg = 0 := by
  have ha := (vkAlgNumVal_gt_zero_iff haWf).mpr ⟨haP, haN⟩
  have hb := (vkAlgNumVal_gt_zero_iff hbWf).mpr ⟨hbP, hbN⟩
  exact (vkAlgNumVal_gt_zero_iff hcWf).mp (by rw [hVal]; exact Int.mul_pos ha hb)

private theorem vk_fib_neg_mul_pos {limbs : List Nat} {a b c : VkAlgNumModel}
    (haWf : VkAlgNumWf limbs a) (hbWf : VkAlgNumWf limbs b) (hcWf : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 1) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len := by
  have ha := (vkAlgNumVal_lt_zero_iff haWf).mpr ⟨haP, haN⟩
  have hb := (vkAlgNumVal_gt_zero_iff hbWf).mpr ⟨hbP, hbN⟩
  have hlt : vkAlgNumVal limbs c < 0 := by
    rw [hVal]
    have h1 : 0 < (-vkAlgNumVal limbs a) * vkAlgNumVal limbs b := Int.mul_pos (by omega) hb
    rw [Int.neg_mul] at h1; omega
  exact ((vkAlgNumVal_lt_zero_iff hcWf).mp hlt).1

private theorem vk_fib_double_pos {st st' : VkAlgArenaState} {a b : VkAlgNumModel}
    (haWf : VkAlgNumWf st.limbs a) (hbWf : VkAlgNumWf st'.limbs b)
    (haP : 0 < a.len) (haN : a.neg = 0)
    (hVal : vkAlgNumVal st'.limbs b =
      if (0 : BitVec 64).toNat % 2 = 1 then vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs a
      else vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs a) :
    0 < b.len ∧ b.neg = 0 := by
  rw [vk_add0_eq] at hVal
  have ha := (vkAlgNumVal_gt_zero_iff haWf).mpr ⟨haP, haN⟩
  exact (vkAlgNumVal_gt_zero_iff hbWf).mp (by omega)

private theorem vk_fib_xor1_eq {n : Nat} (hle : n ≤ 1) :
    BitVec.ofNat 64 n ^^^ (1 : BitVec 64) = BitVec.ofNat 64 (1 - n) ∧ 1 - n ≤ 1 := by
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem vk_ratAt_join {p : BitVec 64} {n d : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ VkAlgNumAt (p + 32#64) d ⋆ F) m) :
    (VkAlgRatAt p ⟨n, d⟩ ⋆ F) m := by
  unfold VkAlgRatAt; exact fperm% hm

private theorem vk_poly1BufAt_open {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ R) m) :
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧ (∀ n ∈ cs, VkAlgNumInArena st n) ∧
    (∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    ∃ pad : BitVec 64,
      (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
       VkAlgNumArrayAt cPtr cs ⋆
       VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨h1, h2, h3, h4, pad, hB⟩, hR⟩ := sep_iff.mp hm
  exact ⟨h1, h2, h3, h4, pad, fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hB, hR⟩)⟩

private theorem vk_poly1Buf_parts_to_ro {p cPtr pad : BitVec 64} {cap : Nat}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
           VkAlgNumArrayAt cPtr cs ⋆ R) m) :
    VkAlgPoly1RoAt p ⟨cs, cap, pad.toNat⟩ m := by
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hHdr : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
      (VkAlgNumArrayAt cPtr cs ⋆ R)) m := by fperm hm
  refine ⟨cPtr, hLen, hCap, pad.isLt,
    by simpa using loadVal_array64 (i := 0) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 1) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 2) (by simp) hHdr,
    by have h3 := loadVal_array64 (i := 3) (by simp) hHdr; simpa [BitVec.ofNat_toNat] using h3,
    vkAlgNumArrayAt_to_ro (by dsimp; omega) (fperm% hm : (VkAlgNumArrayAt cPtr cs ⋆ _) m)⟩

private theorem vk_poly1Buf_parts_to_slot {p cPtr pad : BitVec 64} {cap : Nat}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
           VkAlgNumArrayAt cPtr cs ⋆
           VkAlgWordSlots (cPtr + BitVec.ofNat 64 (32 * cs.length))
             (4 * (cap - cs.length)) ⋆ R) m) :
    (VkAlgPoly1BufSlot p cPtr cap ⋆ R) m := by
  have h1 := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt cPtr cs ⋆ _) m)
  have h2 : (VkAlgWordSlots cPtr (4 * cs.length) ⋆
      VkAlgWordSlots (cPtr + BitVec.ofNat 64 (8 * (4 * cs.length))) (4 * cap - 4 * cs.length) ⋆
      (array64 p [cPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆ R)) m := by
    rw [show 8 * (4 * cs.length) = 32 * cs.length by omega,
      show 4 * cap - 4 * cs.length = 4 * (cap - cs.length) by omega]
    exact fperm% h1
  have h3 := vkAlgWordSlots_join_sep (n := 4 * cap) (4 * cs.length) (by omega) h2
  obtain ⟨mL, mR, hu, hdj, hB, hR⟩ := sep_iff.mp
    (fperm% h3 : ((array64 p _ ⋆ VkAlgWordSlots cPtr (4 * cap)) ⋆ R) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hdj, ⟨hCap, BitVec.ofNat 64 cs.length, pad, hB⟩, hR⟩

private theorem vk_fib_close_all
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {certV : BitVec 64} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
           VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have hJ := vkAlgWordSlots_join_sep (base := ratsPtr + 640#64) (n := 16) 8 (by decide)
    (by rw [show ratsPtr + 640#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 704#64 by
          rw [BitVec.add_assoc]; rfl, show 16 - 8 = 8 by decide]
        exact fperm% [VkAlgRatSlot] hm)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hJ : (_ ⋆ Eq mR) m'))

private theorem vk_fib_close_loop
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {certV : BitVec 64} {umid : VkAlgRatModel} {mR m' : Mem 64}
    {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr certV ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have hP := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆ _) m')
  have hU := vkAlgRatAt_to_slot_sep (fperm% hP : (VkAlgRatAt (ratsPtr + 640#64) umid ⋆ _) m')
  exact vk_fib_close_all hRm (fperm% hU)

private theorem vk_fib_evalU_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr fsfPtr segPtr certOutPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr ratsPtr
      uqPtr : BitVec 64}
    {lu lv su : Nat} {st stL : VkAlgArenaState} {gridF : List VkAlgNumModel}
    {u0 u1 umid uq : VkAlgRatModel} {oldCert : BitVec 64} {mR ml : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hFsfIn : VkAlgPoly2GridInArena st lu lv su gridF)
    (hWf : st.Wf) (hWfL : stL.Wf) (hExtL : st.Extends stL) (hUqIn : VkAlgRatInArena stL uq)
    (hFsfRoR : VkAlgPoly2RoAt fsfPtr lu lv su gridF mR)
    (hU0RoR : VkAlgRatRoAt (segPtr + 32#64) u0 mR)
    (hU1RoR : VkAlgRatRoAt (segPtr + 96#64) u1 mR)
    (hUqCase : (uq = umid ∧ uqPtr = ratsPtr + 640#64) ∨
               (uq = u0 ∧ uqPtr = segPtr + 32#64) ∨
               (uq = u1 ∧ uqPtr = segPtr + 96#64))
    (hmL : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 16 ⋆ cell64 certOutPtr oldCert ⋆
            VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
            VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) ml)
    (hCont : ∀ (rc : BitVec 64) (st1 : VkAlgArenaState) (m1 : Mem 64),
      vkAlgStatusOk rc → st1.Wf → stL.Extends st1 →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 16 ⋆ cell64 certOutPtr oldCert ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m1) →
      (rc = 1#64 → ∃ pfCs : List VkAlgNumModel,
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         cell64 certOutPtr oldCert ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 st1 pfCs ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m1) →
      wp Γ Q X (k (rc, ())) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) "brep_vkalg_poly2_eval_u_rat"
        (Arg.var arenaPtr, Arg.var fsfPtr, Arg.var uqPtr,
         Arg.var (polysPtr + 736#64), Arg.var scrPtr, ()) k) ml := by
  apply wp_call_of_spec; apply hEvalU
  dsimp only [vals, Arg.val, brepVkAlgPoly2EvalURatSpec]
  by_cases hNull : arenaPtr = 0#64 ∨ fsfPtr = 0#64 ∨ uqPtr = 0#64 ∨
      polysPtr + 736#64 = 0#64 ∨ scrPtr = 0#64
  · exact Or.inl ⟨hNull, hCont 3#64 stL ml vkAlg_statusOk_3 hWfL (vkAlgArenaExtends_refl stL)
      (fun _ => hmL) (fun h => absurd h (by decide))⟩
  · have hmP12 := vkAlg_prefix16_open12 (fperm% hmL : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) ml)
    have hFsfInL := vkAlgPoly2GridInArena_extends hWf hWfL hExtL hFsfIn
    refine Or.inr ⟨fun h => hNull (Or.inl h), fun h => hNull (Or.inr (Or.inl h)),
      fun h => hNull (Or.inr (Or.inr (Or.inl h))),
      fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h)))),
      limbsPtr, tmpPtr, numsPtr + 87040#64, stL, lu, lv, su, 33, gridF, uq, _,
      hFsfInL, hUqIn.1, hUqIn.2.1, fperm% hmP12, fun mF hmF => ⟨
        vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFsfRoR, ?_⟩, ?_⟩
    · rcases hUqCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) uq ⋆ _) mF)
      · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU0RoR
      · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU1RoR
    · intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
      by_cases hOk : rc1 = 1#64
      · obtain ⟨pfCs, hm1⟩ := h1Ok hOk
        exact hCont rc1 st1 m1 hRc1 hWf1 hExt1 (fun h => absurd hOk h) (fun _ => ⟨pfCs, fperm% hm1⟩)
      · have h16 := vkAlg_prefix16_close12 (fperm% (h1Err hOk))
        exact hCont rc1 st1 m1 hRc1 hWf1 hExt1 (fun _ => fperm% h16) (fun h => absurd h hOk)

private theorem vk_fib_uq_ro {segPtr ratsPtr : BitVec 64} {u0 u1 umid uq : VkAlgRatModel}
    {uqPtr : BitVec 64} {mR mF : Mem 64} {P : Mem 64 → Prop}
    (hU0RoR : VkAlgRatRoAt (segPtr + 32#64) u0 mR)
    (hU1RoR : VkAlgRatRoAt (segPtr + 96#64) u1 mR)
    (hUqCase : (uq = umid ∧ uqPtr = ratsPtr + 640#64) ∨
               (uq = u0 ∧ uqPtr = segPtr + 32#64) ∨
               (uq = u1 ∧ uqPtr = segPtr + 96#64))
    (hmF : (VkAlgRatAt (ratsPtr + 640#64) umid ⋆ Eq mR ⋆ P) mF) :
    VkAlgRatRoAt uqPtr uq mF := by
  rcases hUqCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) uq ⋆ _) mF)
  · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU0RoR
  · exact vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hU1RoR

private theorem vk_fib_rat_ro_err
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {st' : VkAlgArenaState} {oldCert : BitVec 64} {mR m' : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 48 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           cell64 certOutPtr oldCert ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
           VkAlgNumSlot (ratsPtr + 640#64) ⋆ VkAlgNumSlot (ratsPtr + 640#64 + 32#64) ⋆
           VkAlgRatSlot (ratsPtr + 704#64) ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 certOutPtr oldCert ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) m' := by
  have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm)))
  have hU := vkAlgRatSlot_join (fperm% h16 :
    (VkAlgNumSlot (ratsPtr + 640#64) ⋆ VkAlgNumSlot (ratsPtr + 640#64 + 32#64) ⋆ _) _)
  exact vk_fib_close_all hRm (fperm% hU)

private theorem vk_fib_mid_err
    {arenaPtr limbsPtr tmpPtr certOutPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {stE stM : VkAlgArenaState} {oldCert : BitVec 64} {pfCs : List VkAlgNumModel}
    {umid : VkAlgRatModel} {mR mM : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hmM : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stM ⋆ VkAlgWordSlots tmpPtr 48 ⋆
            VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
            VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
            cell64 certOutPtr oldCert ⋆ VkAlgWordSlots numsPtr (4 * 396) ⋆
            VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stE pfCs ⋆
            VkAlgWordSlots polysPtr (4 * 12) ⋆
            VkAlgRatAt (ratsPtr + 640#64) umid ⋆
            VkAlgNumSlot (ratsPtr + 704#64) ⋆ VkAlgNumSlot (ratsPtr + 704#64 + 32#64) ⋆
            VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mM) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stM 16 ⋆ cell64 certOutPtr oldCert ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ R) mM := by
  have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hmM)))
  have hS := vkAlgPoly1BufAt_to_slot_sep
    (fperm% h16 : (VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stE pfCs ⋆ _) _)
  have hV := vkAlgRatSlot_join (fperm% hS :
    (VkAlgNumSlot (ratsPtr + 704#64) ⋆ VkAlgNumSlot (ratsPtr + 704#64 + 32#64) ⋆ _) _)
  exact vk_fib_close_loop hRm (fperm% hV)

public theorem brep_vkalg_cert_curve_fibers_wp (Γ : Env)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hSide : Γ.Has "brep_vkalg_check_fiber_side" brepVkAlgCheckFiberSideSpec) :
    ∀ xs m Q X, brepVkAlgCertCurveFibersSpec xs m Q X →
      Func.wp Γ brep_vkalg_cert_curve_fibers.body xs m Q X := by
  dsimp [brep_vkalg_cert_curve_fibers]
  rintro ⟨arenaPtr, fsfPtr, segPtr, linPtr, certOutPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      lu, lv, su, luS, lvS, suS, st, gridF, gridS, u0, u1, lin, oldCert, R,
      hFsfIn, hU0In, hU1In, hLinAIn, hLinBIn, hLinCIn, hLinBPos, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 certOutPtr oldCert ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2720)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 23)) 4 ⋆
      VkAlgWordSlots (ratsPtr + 640#64) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hFsfRoR, hSegRoR, hLinRoR, hScrRoR⟩ := hRoR mR hRm
  have hSpR := vkAlgWordSlots_split_sep (base := ratsPtr + 640#64) (n := 16) 8 (by decide)
    (fperm% hmEq0 : (VkAlgWordSlots (ratsPtr + 640#64) 16 ⋆ _) m)
  rw [show ratsPtr + 640#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 704#64 by
    rw [BitVec.add_assoc]; rfl, show 16 - 8 = 8 by decide] at hSpR
  have hSpUmid :=
    vkAlgRatSlot_split (fperm% [VkAlgRatSlot] hSpR : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ _) m)
  have hP12 := vkAlg_prefix16_open12 (fperm% hSpUmid : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  have hLimbs0 := vk_prefix12_to_limbs (fperm% hP12 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp0⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hScrRo0 := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrRoR
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hR10 := vkAlg_bv64_idx64_k (k := 10#64) (c := 640#64)
  have hR11 := vkAlg_bv64_idx64_k (k := 11#64) (c := 704#64)
  have hP23 := vkAlg_bv64_idx32_k (k := 23#64) (c := 736#64)
  have hN2720 := vkAlg_bv64_idx32_k (k := 2720#64) (c := 87040#64)
  have hSeg64 : segPtr + (64 : BitVec 64) = segPtr + 32#64 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hSeg128 : segPtr + (128 : BitVec 64) = segPtr + 96#64 + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have hLimbsHide : VkAlgHide _ := ⟨hLimbs0⟩
  clear hm0 hmEq0 hSpR hSpUmid hP12 hLimbs0 hmAr0
  unfold Func.wp brep_vkalg_cert_curve_fibers_body
  fsteps_straight; apply vkAlg_wp_load64 hLdTmp0
  fsteps_straight; apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hI12, hSeg128]
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, u0.num, u1.den, _, hU0In.1, hU1In.2.1, fperm% hLimbsHide.val,
    fun mF hmF => ⟨(vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1).1,
      (vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2).2⟩, ?_⟩
  intro rc1 st1 m1 hRc1 hWf1 hExt1 h1Ok h1Err
  fguard => hNe1 hEq1
  · fsteps_straight
    exact hQ rc1 oldCert st1 m1 (vkAlg_statusOk_of_15 hRc1) hWf1 hExt1 (Or.inl rfl)
      (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] (h1Err (vkAlg_bv64_rc5_of_15 hRc1 hNe1))))
  obtain ⟨t12, hInT12, _, hm1⟩ := h1Ok hEq1
  obtain ⟨hU0In1, _⟩ := vkAlgRatInArena_extends hWf hWf1 hExt1 hU0In
  obtain ⟨hU1In1, _⟩ := vkAlgRatInArena_extends hWf hWf1 hExt1 hU1In
  fsteps_straight; rw [hI13, hSeg64]
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st1, u1.num, u0.den, _, hU1In1.1, hU0In1.2.1, fperm% hm1,
    fun mF hmF => ⟨(vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2).1,
      (vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1).2⟩, ?_⟩
  intro rc2 st2 m2 hRc2 hWf2 hExt2 h2Ok h2Err
  have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
  fguard => hNe2 hEq2
  · fsteps_straight
    have s1 := vkAlgNumAt_to_slot_sep
      (fperm% (h2Err (vkAlg_bv64_rc5_of_15 hRc2 hNe2)) : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m2)
    exact hQ rc2 oldCert st2 m2 (vkAlg_statusOk_of_15 hRc2) hWf2 hExt02 (Or.inl rfl)
      (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] s1))
  obtain ⟨t13, hInT13, _, hm2⟩ := h2Ok hEq2
  obtain ⟨hInT12_2, _⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInT12
  fsteps_straight; rw [hI12, hI13, hR10]
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st2, t12, t13, _, hInT12_2, hInT13, fperm% hm2,
    fun mF hmF => ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF)⟩, ?_⟩
  intro rc3 st3 m3 hRc3 hWf3 hExt3 h3Ok h3Err
  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
  fguard => hNe3 hEq3
  · fsteps_straight
    have s1 := vkAlgNumAt_to_slot_sep
      (fperm% (h3Err (vkAlg_bv64_rc5_of_15 hRc3 hNe3)) : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m3)
    have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m3)
    exact hQ rc3 oldCert st3 m3 (vkAlg_statusOk_of_15 hRc3) hWf3 hExt03 (Or.inl rfl)
      (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] s2))
  obtain ⟨umidN, hInUmidN, _, hm3⟩ := h3Ok hEq3
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m3)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m3)
  obtain ⟨hU0In3, _⟩ := vkAlgRatInArena_extends hWf hWf3 hExt03 hU0In
  obtain ⟨hU1In3, _⟩ := vkAlgRatInArena_extends hWf hWf3 hExt03 hU1In
  fsteps_straight; rw [hSeg64, hSeg128, hI14]
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st3, u0.den, u1.den, _, hU0In3.2.1, hU1In3.2.1, fperm% s2,
    fun mF hmF => ⟨(vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.1).2,
      (vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSegRoR.2.2).2⟩, ?_⟩
  intro rc4 st4 m4 hRc4 hWf4 hExt4 h4Ok h4Err
  have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
  fguard => hNe4 hEq4
  · fsteps_straight
    have sU := vkAlgNumAt_to_slot_sep
      (fperm% (h4Err (vkAlg_bv64_rc5_of_15 hRc4 hNe4)) :
        (VkAlgNumAt (ratsPtr + 640#64) umidN ⋆ _) m4)
    exact hQ rc4 oldCert st4 m4 (vkAlg_statusOk_of_15 hRc4) hWf4 hExt04 (Or.inl rfl)
      (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] sU))
  obtain ⟨t14, hInT14, hValT14, hm4⟩ := h4Ok hEq4
  obtain ⟨hU0In4, hVU0_4⟩ := vkAlgRatInArena_extends hWf3 hWf4 hExt4 hU0In3
  obtain ⟨hU1In4, hVU1_4⟩ := vkAlgRatInArena_extends hWf3 hWf4 hExt4 hU1In3
  have hT14Pos : 0 < t14.len ∧ t14.neg = 0 := by
    have hEqV : vkAlgNumVal st4.limbs t14 =
        vkAlgNumVal st4.limbs u0.den * vkAlgNumVal st4.limbs u1.den := by
      have h1 := (vkAlgNumInArena_extends hWf3 hWf4 hExt4 hU0In3.2.1).2
      have h2 := (vkAlgNumInArena_extends hWf3 hWf4 hExt4 hU1In3.2.1).2
      rw [hValT14, h1, h2]
    exact vk_fib_pos_mul_pos hU0In4.2.1.2 hU1In4.2.1.2 hInT14.2 hU0In4.2.2.1 hU0In4.2.2.2
      hU1In4.2.2.1 hU1In4.2.2.2 hEqV
  fsteps_straight; rw [hI14]
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st4, t14, t14, _, hInT14, hInT14, fperm% hm4,
    fun mF hmF => ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF),
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF)⟩, ?_⟩
  intro rc5 st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
  have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
  fguard => hNe5 hEq5
  · fsteps_straight
    have s1 := vkAlgNumAt_to_slot_sep
      (fperm% (h5Err (vkAlg_bv64_rc5_of_15 hRc5 hNe5)) : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m5)
    have sU := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (ratsPtr + 640#64) umidN ⋆ _) m5)
    exact hQ rc5 oldCert st5 m5 (vkAlg_statusOk_of_15 hRc5) hWf5 hExt05 (Or.inl rfl)
      (vk_fib_rat_ro_err hRm (fperm% [VkAlgRatSlot] sU))
  obtain ⟨umidD, hInUmidD, hValUmidD, hm5⟩ := h5Ok hEq5
  obtain ⟨hUmidDPos, hUmidDNeg⟩ :=
    vk_fib_double_pos hInT14.2 hInUmidD.2 hT14Pos.1 hT14Pos.2 hValUmidD
  obtain ⟨hInUmidN5, _⟩ :=
    vkAlgNumInArena_extends hWf3 hWf5 (vkAlgArenaExtends_trans hExt4 hExt5) hInUmidN
  let umid : VkAlgRatModel := ⟨umidN, umidD⟩
  have hUmidIn5 : VkAlgRatInArena st5 umid := ⟨hInUmidN5, hInUmidD, hUmidDPos, hUmidDNeg⟩
  have sT14 := vkAlgNumAt_to_slot_sep (fperm% hm5 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m5)
  have hm5P16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% sT14)))
  have hm5Umid := vk_ratAt_join (fperm% hm5P16 :
    (VkAlgNumAt (ratsPtr + 640#64) umidN ⋆ VkAlgNumAt (ratsPtr + 640#64 + 32#64) umidD ⋆ _) m5)
  obtain ⟨op0, op2, op1, hmPfib⟩ := vkAlgPoly1BufSlot_init3_steps (hdrPtr := polysPtr + 736#64)
    (bufPtr := numsPtr + 87040#64) (cap := 33) (by decide)
    (fperm% hm5Umid : (VkAlgWordSlots (polysPtr + 736#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 87040#64) (4 * 33) ⋆ _) m5)
  have hScrRo5 := vkAlgScratchHdrRoAt_lift (fperm% hm5Umid : (_ ⋆ Eq mR) m5) hScrRoR
  have hScrRoP := vkAlgScratchHdrRoAt_lift (fperm% hmPfib : (_ ⋆ Eq mR) _) hScrRoR
  have hLinRoP := vkAlgLinHalfRoAt_lift (fperm% hmPfib : (_ ⋆ Eq mR) _) hLinRoR
  have hmPfibHide : VkAlgHide _ := ⟨hmPfib⟩; clear hm5 sT14 hm5P16 hm5Umid hmPfib
  fsteps_straight; apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64 hScrRo5.2.2.2.2.2.2.2.2.1
  fsteps_straight; rw [hP23, hN2720]; apply vkAlg_wp_store64 op0
  fsteps_straight; apply vkAlg_wp_store64_imm op2
  fsteps_straight; apply vkAlg_wp_store64_imm op1
  fsteps_straight; apply vkAlg_wp_load64 hScrRoP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight; apply vkAlg_wp_load64_add hLinRoP.2.1.2.2.2.2.2.2.1
  fsteps_straight; rw [hR11]
  floop_inv
    (inv := fun (_, fi, ()) ml =>
      fi.toNat ≤ 3 ∧ ∃ stL : VkAlgArenaState, stL.Wf ∧ st.Extends stL ∧
        VkAlgRatInArena stL umid ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 16 ⋆ cell64 certOutPtr oldCert ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆
         VkAlgPoly1BufSlot (polysPtr + 736#64) (numsPtr + 87040#64) 33 ⋆
         VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) ml)
    (μ := fun (_, fi, ()) => 3 - fi.toNat)
  · fjump
    exact ⟨Nat.zero_le _, st5, hWf5, hExt05, hUmidIn5, fperm% [VkAlgRatSlot] hmPfibHide.val⟩
  rename_i ml ih hFiLe stL hWfL hExtL hUmidInL hmL
  have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fguard => hFiLtBv _
  · have hFiLt : fi.toNat < 3 := by omega
    apply wp_join_group (ts := [i64]) (P := fun (uqPtr, ()) mU =>
      mU = ml ∧ ∃ uq : VkAlgRatModel, VkAlgRatInArena stL uq ∧
        ((uq = umid ∧ uqPtr = ratsPtr + 640#64) ∨
         (uq = u0 ∧ uqPtr = segPtr + 32#64) ∨
         (uq = u1 ∧ uqPtr = segPtr + 96#64)))
    · rintro _Ju ⟨uqPtr, ⟨⟩⟩ mU ⟨rfl, uq, hUqInL, hUqCase⟩
      fsteps_straight
      apply vk_fib_evalU_call (certOutPtr := certOutPtr) (oldCert := oldCert)
        hEvalU hFsfIn hWf hWfL hExtL hUqInL hFsfRoR hSegRoR.2.1 hSegRoR.2.2 hUqCase hmLHide.val
      intro rcE stE mE hRcE hWfE hExtLE hEErr hEOk
      have hExt0E := vkAlgArenaExtends_trans hExtL hExtLE
      fguard => hNeE hEqE
      · fsteps_straight
        exact hQ rcE oldCert stE mE hRcE hWfE hExt0E (Or.inl rfl)
          (vk_fib_close_loop hRm (hEErr hNeE))
      obtain ⟨pfCs, hmE⟩ := hEOk hEqE
      obtain ⟨hLinAInE, _⟩ := vkAlgNumInArena_extends hWf hWfE hExt0E hLinAIn
      obtain ⟨hLinBInE, _⟩ := vkAlgNumInArena_extends hWf hWfE hExt0E hLinBIn
      obtain ⟨hLinCInE, _⟩ := vkAlgNumInArena_extends hWf hWfE hExt0E hLinCIn
      obtain ⟨hUqInE, _⟩ := vkAlgRatInArena_extends hWfL hWfE hExtLE hUqInL
      obtain ⟨hUmidInE, _⟩ := vkAlgRatInArena_extends hWfL hWfE hExtLE hUmidInL
      have hmE_L := vk_prefix12_to_limbs (fperm% hmE : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) mE)
      have hmE_V := vkAlgRatSlot_split (fperm% hmE_L : (VkAlgRatSlot (ratsPtr + 704#64) ⋆ _) mE)
      fsteps_straight; rw [hI12]
      apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
      refine ⟨limbsPtr, tmpPtr, stE, lin.a, uq.num, _, hLinAInE, hUqInE.1, fperm% hmE_V,
        fun mF hmF => ⟨(vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).1,
          (vk_fib_uq_ro hSegRoR.2.1 hSegRoR.2.2 hUqCase (fperm% hmF)).1⟩, ?_⟩
      intro rcA stA mA hRcA hWfA hExtEA hAOk hAErr
      have hExt0A := vkAlgArenaExtends_trans hExt0E hExtEA
      fguard => hNeA hEqA
      · fsteps_straight
        exact hQ rcA oldCert stA mA (vkAlg_statusOk_of_15 hRcA) hWfA hExt0A (Or.inl rfl)
          (vk_fib_mid_err hRm (fperm% (hAErr (vkAlg_bv64_rc5_of_15 hRcA hNeA))))
      obtain ⟨ta, hInTa, _, hmA⟩ := hAOk hEqA
      obtain ⟨hLinCInA, _⟩ := vkAlgNumInArena_extends hWfE hWfA hExtEA hLinCInE
      obtain ⟨hUqInA, _⟩ := vkAlgRatInArena_extends hWfE hWfA hExtEA hUqInE
      fsteps_straight; rw [hI13]
      apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
      refine ⟨limbsPtr, tmpPtr, stA, lin.c, uq.den, _, hLinCInA, hUqInA.2.1, fperm% hmA,
        fun mF hmF => ⟨(vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.2,
          (vk_fib_uq_ro hSegRoR.2.1 hSegRoR.2.2 hUqCase (fperm% hmF)).2⟩, ?_⟩
      intro rcB stB mB hRcB hWfB hExtAB hBOk hBErr
      have hExt0B := vkAlgArenaExtends_trans hExt0A hExtAB
      fguard => hNeB hEqB
      · fsteps_straight
        have sA := vkAlgNumAt_to_slot_sep
          (fperm% (hBErr (vkAlg_bv64_rc5_of_15 hRcB hNeB)) :
            (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mB)
        exact hQ rcB oldCert stB mB (vkAlg_statusOk_of_15 hRcB) hWfB hExt0B (Or.inl rfl)
          (vk_fib_mid_err hRm (fperm% sA))
      obtain ⟨tb, hInTb, _, hmB⟩ := hBOk hEqB
      obtain ⟨hInTaB, _⟩ := vkAlgNumInArena_extends hWfA hWfB hExtAB hInTa
      fsteps_straight; rw [hI12, hI13]
      apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
      refine ⟨limbsPtr, tmpPtr, stB, ta, tb, _, hInTaB, hInTb, fperm% hmB,
        fun mF hmF => ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mF),
          vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mF)⟩, ?_⟩
      intro rcC stC mC hRcC hWfC hExtBC hCOk hCErr
      have hExt0C := vkAlgArenaExtends_trans hExt0B hExtBC
      fguard => hNeC hEqC
      · fsteps_straight
        have sA := vkAlgNumAt_to_slot_sep
          (fperm% (hCErr (vkAlg_bv64_rc5_of_15 hRcC hNeC)) :
            (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mC)
        have sB := vkAlgNumAt_to_slot_sep (fperm% sA : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mC)
        exact hQ rcC oldCert stC mC (vkAlg_statusOk_of_15 hRcC) hWfC hExt0C (Or.inl rfl)
          (vk_fib_mid_err hRm (fperm% sB))
      obtain ⟨vcN, hInVcN, _, hmC⟩ := hCOk hEqC
      have sA := vkAlgNumAt_to_slot_sep (fperm% hmC : (VkAlgNumAt (tmpPtr + 384#64) ta ⋆ _) mC)
      have sB := vkAlgNumAt_to_slot_sep (fperm% sA : (VkAlgNumAt (tmpPtr + 416#64) tb ⋆ _) mC)
      obtain ⟨hLinBInC, _⟩ := vkAlgNumInArena_extends hWf hWfC hExt0C hLinBIn
      have hExtEC := vkAlgArenaExtends_trans hExtEA (vkAlgArenaExtends_trans hExtAB hExtBC)
      obtain ⟨hUqInC, _⟩ := vkAlgRatInArena_extends hWfE hWfC hExtEC hUqInE
      fsteps_straight
      apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
      refine ⟨limbsPtr, tmpPtr, stC, lin.b, uq.den, _, hLinBInC, hUqInC.2.1, fperm% sB,
        fun mF hmF => ⟨(vkAlgLinHalfRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLinRoR).2.1,
          (vk_fib_uq_ro hSegRoR.2.1 hSegRoR.2.2 hUqCase (fperm% hmF)).2⟩, ?_⟩
      intro rcD stD mD hRcD hWfD hExtCD hDOk hDErr
      have hExt0D := vkAlgArenaExtends_trans hExt0C hExtCD
      fguard => hNeD hEqD
      · fsteps_straight
        have sN := vkAlgNumAt_to_slot_sep
          (fperm% (hDErr (vkAlg_bv64_rc5_of_15 hRcD hNeD)) :
            (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆ _) mD)
        exact hQ rcD oldCert stD mD (vkAlg_statusOk_of_15 hRcD) hWfD hExt0D (Or.inl rfl)
          (vk_fib_mid_err hRm (fperm% sN))
      obtain ⟨vcD, hInVcD, hValVcD, hmD⟩ := hDOk hEqD
      have hExtED := vkAlgArenaExtends_trans hExtEC hExtCD
      obtain ⟨hInVcND, _⟩ := vkAlgNumInArena_extends hWfC hWfD hExtCD hInVcN
      obtain ⟨hLinBInD, hVLinBD⟩ := vkAlgNumInArena_extends hWfC hWfD hExtCD hLinBInC
      obtain ⟨hUqInD, _⟩ := vkAlgRatInArena_extends hWfC hWfD hExtCD hUqInC
      have hValVcD' : vkAlgNumVal stD.limbs vcD =
          vkAlgNumVal stD.limbs lin.b * vkAlgNumVal stD.limbs uq.den := by
        have h1 := (vkAlgNumInArena_extends hWfC hWfD hExtCD hUqInC.2.1).2
        rw [hValVcD, hVLinBD, h1]
      have hmD16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hmD)))
      have hmDPf := vkAlgPoly1BufAt_extends hWfE hWfD hExtED
        (fperm% hmD16 :
          (VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stE pfCs ⋆ _) mD)
      have hmDHide : VkAlgHide _ := ⟨hmDPf⟩; clear hmD hmD16 hmDPf
      fsteps_straight
      apply wp_join_group (ts := []) (P := fun () mV =>
        ∃ vcut : VkAlgRatModel, VkAlgRatInArena stD vcut ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stD 16 ⋆ cell64 certOutPtr oldCert ⋆
           VkAlgWordSlots numsPtr (4 * 396) ⋆
           VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stD pfCs ⋆
           VkAlgWordSlots polysPtr (4 * 12) ⋆
           VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatAt (ratsPtr + 704#64) vcut ⋆
           VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mV)
      · rintro _Jv ⟨⟩ mV ⟨vcut, hVcInD, hmV⟩
        have hmVHide : VkAlgHide _ := ⟨hmV⟩; clear hmV
        fsteps_straight
        apply wp_join_group (ts := [i64]) (P := fun (_, ()) mM => mM = mV)
        · rintro _Jm ⟨modeBv, ⟨⟩⟩ mM rfl
          fsteps_straight
          rename_i sidePtr bsS _ hLenS mS0 hmS0 doneS hdoneS
          obtain ⟨okS0, hmS⟩ := vk_stack8_enter0 hLenS hmVHide.val hmS0
          obtain ⟨hPfLenLe, hPfCapLe, hPfIn, _, pfPad, hmSOpen⟩ := vk_poly1BufAt_open
            (fperm% hmS :
              (VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stD pfCs ⋆ _) _)
          have hmSHide : VkAlgHide _ := ⟨hmSOpen⟩; clear hmS hmS0 hmSOpen
          apply vkAlg_wp_store64_imm okS0; fsteps_straight
          apply wp_call_of_spec; apply hSide
          dsimp only [vals, Arg.val, brepVkAlgCheckFiberSideSpec]
          refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
            stD, ⟨pfCs, 33, pfPad.toNat⟩, vcut, 0#64, _, hPfIn, hVcInD, fperm% hmSHide.val,
            fun mF hmF => ⟨vk_poly1Buf_parts_to_ro hPfLenLe hPfCapLe (fperm% hmF),
              vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) vcut ⋆ _) mF),
              vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrRoR⟩, ?_⟩
          intro rcS okV stS mS hRcS hWfS hExtDS hSOk hSErr
          have hExt0S := vkAlgArenaExtends_trans hExt0D hExtDS
          fguard => hNeS hEqS
          · fsteps_straight
            exact vk_stack8_exit
              (fperm% (hSErr hNeS) : (cell64 sidePtr 0#64 ⋆ _) mS) fun m' hm' => by
              have hS1 := vk_poly1Buf_parts_to_slot hPfLenLe hPfCapLe (fperm% hm')
              have hV1 := vkAlgRatAt_to_slot_sep
                (fperm% hS1 : (VkAlgRatAt (ratsPtr + 704#64) vcut ⋆ _) m')
              exact hQ rcS oldCert stS m' hRcS hWfS hExt0S (Or.inl rfl)
                (vk_fib_close_loop hRm (fperm% hV1))
          obtain ⟨_, hmS⟩ := hSOk hEqS
          have hLdSide := loadVal_cell64
            (fperm% hmS : (cell64 sidePtr (BitVec.ofNat 64 okV) ⋆ _) mS)
          fsteps_straight; apply vkAlg_wp_load64 hLdSide; fguard => _ _
          · fsteps_straight
            exact vk_stack8_exit
              (fperm% hmS : (cell64 sidePtr (BitVec.ofNat 64 okV) ⋆ _) mS) fun m' hm' => by
              have hS1 := vk_poly1Buf_parts_to_slot hPfLenLe hPfCapLe (fperm% hm')
              have hV1 := vkAlgRatAt_to_slot_sep
                (fperm% hS1 : (VkAlgRatAt (ratsPtr + 704#64) vcut ⋆ _) m')
              exact hQ 1#64 oldCert stS m' vkAlg_statusOk_1 hWfS hExt0S (Or.inl rfl)
                (vk_fib_close_loop hRm (fperm% hV1))
          · fsteps_straight
            exact vk_stack8_exit
              (fperm% hmS : (cell64 sidePtr (BitVec.ofNat 64 okV) ⋆ _) mS) fun m' hm' => by
              have hS1 := vk_poly1Buf_parts_to_slot hPfLenLe hPfCapLe (fperm% hm')
              have hV1 := vkAlgRatAt_to_slot_sep
                (fperm% hS1 : (VkAlgRatAt (ratsPtr + 704#64) vcut ⋆ _) m')
              obtain ⟨hUmidInS, _⟩ := vkAlgRatInArena_extends hWfE hWfS
                (vkAlgArenaExtends_trans hExtED hExtDS) hUmidInE
              have hFi1 : (fi + 1#64).toNat = fi.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
              fsteps_straight
              exact ih (rcS, fi + 1#64, ()) m' (by change 3 - (fi + 1#64).toNat < _; omega)
                ⟨by change (fi + 1#64).toNat ≤ 3; omega, stS, hWfS, hExt0S, hUmidInS, fperm% hV1⟩
        intro Jm hJm
        fguard => _ _
        · apply wp_join_group (ts := [i64]) (P := fun (_, ()) m1 => m1 = mV)
          · rintro _J1 ⟨v1, ⟨⟩⟩ m1 rfl; fsteps_straight; exact hJm (v1, ()) m1 rfl
          intro J1 hJ1; fguard => _ _
          · fsteps_straight; exact hJ1 (0#64, ()) mV rfl
          · fsteps_straight; exact hJ1 (1#64, ()) mV rfl
        · apply wp_join_group (ts := [i64]) (P := fun (_, ()) m1 => m1 = mV)
          · rintro _J2 ⟨v2, ⟨⟩⟩ m1 rfl; fsteps_straight; exact hJm (v2, ()) m1 rfl
          intro J2 hJ2; fguard => _ _
          · fsteps_straight; exact hJ2 (2#64, ()) mV rfl
          · fsteps_straight; exact hJ2 (3#64, ()) mV rfl
      intro Jv hJv
      fguard => hBNeg1 hBNegNe1
      · have hB1 := vkAlg_bv64_eq1_nat hLinRoP.2.1.2.2.1 hBNeg1
        have hVcDPos := vk_fib_neg_mul_pos hLinBInD.2 hUqInD.2.1.2 hInVcD.2
          hLinBPos hB1 hUqInD.2.2.1 hUqInD.2.2.2 hValVcD'
        obtain ⟨okD, hmD'⟩ := vk_numAt_store_neg (newNeg := 0) (by decide)
          (fperm% hmDHide.val : (VkAlgNumAt (ratsPtr + 704#64 + 32#64) vcD ⋆ _) mD)
        fsteps_straight; apply vkAlg_wp_store64_imm_add okD; fsteps_straight
        apply hJv
        exact ⟨⟨vcN, { vcD with neg := 0 }⟩,
          ⟨hInVcND, vk_numInArena_set_neg0 hInVcD, hVcDPos, rfl⟩,
          fperm% (vk_ratAt_join (fperm% hmD' :
            (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆
             VkAlgNumAt (ratsPtr + 704#64 + 32#64) { vcD with neg := 0 } ⋆ _) _))⟩
      · have hB0 := vkAlg_bv64_ne1_zero_of_le1 hLinBInD.2.2.2.1 hBNegNe1
        obtain ⟨hVcDPos, hVcDNeg⟩ := vk_fib_pos_mul_pos hLinBInD.2 hUqInD.2.1.2 hInVcD.2
          hLinBPos hB0 hUqInD.2.2.1 hUqInD.2.2.2 hValVcD'
        have hVcNRo := vkAlgNumAt_to_ro
          (fperm% hmDHide.val : (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆ _) mD)
        apply wp_join_group (ts := []) (P := fun () mV =>
          ∃ vcut : VkAlgRatModel, VkAlgRatInArena stD vcut ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stD 16 ⋆ cell64 certOutPtr oldCert ⋆
             VkAlgWordSlots numsPtr (4 * 396) ⋆
             VkAlgPoly1BufAt (polysPtr + 736#64) (numsPtr + 87040#64) 33 stD pfCs ⋆
             VkAlgWordSlots polysPtr (4 * 12) ⋆
             VkAlgRatAt (ratsPtr + 640#64) umid ⋆ VkAlgRatAt (ratsPtr + 704#64) vcut ⋆
             VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 14)) 8 ⋆ Eq mR) mV)
        · rintro _Ji ⟨⟩ mI hI; exact hJv () mI hI
        intro Ji hJi
        fsteps_straight; apply vkAlg_wp_load64 hVcNRo.2.2.2.2.2.1; fguard => hPosN _
        · have hVcNPos : 0 < vcN.len := by
            have := vkAlg_bv64_ofNat_toNat hVcNRo.2.1; omega
          obtain ⟨hXor, hNegLe⟩ := vk_fib_xor1_eq hInVcND.2.2.2.1
          obtain ⟨okN, hmN'⟩ := vk_numAt_store_neg (newNeg := 1 - vcN.neg) (by omega)
            (fperm% hmDHide.val : (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆ _) mD)
          fsteps_straight; apply vkAlg_wp_load64 hVcNRo.2.2.2.2.2.2.1; fsteps_straight
          rw [hXor]; apply vkAlg_wp_store64 okN; fsteps_straight
          apply hJi
          exact ⟨⟨{ vcN with neg := 1 - vcN.neg }, vcD⟩,
            ⟨vk_numInArena_set_neg hInVcND hVcNPos hNegLe, hInVcD, hVcDPos, hVcDNeg⟩,
            fperm% (vk_ratAt_join (fperm% hmN' :
              (VkAlgNumAt (ratsPtr + 704#64) { vcN with neg := 1 - vcN.neg } ⋆
               VkAlgNumAt (ratsPtr + 704#64 + 32#64) vcD ⋆ _) _))⟩
        · fsteps_straight; apply hJi
          exact ⟨⟨vcN, vcD⟩, ⟨hInVcND, hInVcD, hVcDPos, hVcDNeg⟩,
            fperm% (vk_ratAt_join (fperm% hmDHide.val :
              (VkAlgNumAt (ratsPtr + 704#64) vcN ⋆
               VkAlgNumAt (ratsPtr + 704#64 + 32#64) vcD ⋆ _) mD))⟩
    intro Ju hJu
    fguard => _ _
    · fsteps_straight; apply hJu; exact ⟨rfl, umid, hUmidInL, Or.inl ⟨rfl, rfl⟩⟩
    · apply wp_join_group (ts := [i64]) (P := fun (uqPtr, ()) mU =>
        mU = ml ∧ ∃ uq : VkAlgRatModel, VkAlgRatInArena stL uq ∧
          ((uq = u0 ∧ uqPtr = segPtr + 32#64) ∨ (uq = u1 ∧ uqPtr = segPtr + 96#64)))
      · rintro _J1 ⟨uqPtr, ⟨⟩⟩ mU ⟨rfl, uq, hIn, hC⟩
        fsteps_straight; exact hJu (uqPtr, ()) mU ⟨rfl, uq, hIn, Or.inr hC⟩
      intro J1 hJ1; fguard => _ _
      · obtain ⟨hU0L, _⟩ := vkAlgRatInArena_extends hWf hWfL hExtL hU0In
        fsteps_straight; exact hJ1 (segPtr + 32#64, ()) ml ⟨rfl, u0, hU0L, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨hU1L, _⟩ := vkAlgRatInArena_extends hWf hWfL hExtL hU1In
        fsteps_straight; exact hJ1 (segPtr + 96#64, ()) ml ⟨rfl, u1, hU1L, Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨okC, hmC⟩ := store_cell64 1#64 (fperm% hmLHide.val : (cell64 certOutPtr oldCert ⋆ _) ml)
    fsteps_straight; apply vkAlg_wp_store64_imm okC; fsteps_straight
    exact hQ 1#64 1#64 stL _ vkAlg_statusOk_1 hWfL hExtL (Or.inr rfl)
      (vk_fib_close_loop hRm (fperm% hmC))

#assert_std3 brep_vkalg_cert_curve_fibers_wp


#assert_std3 brep_vkalg_check_fiber_side_wp
#assert_std3 brep_vkalg_cert_curve_fibers_wp

end LeanQbe.T.Examples.BRep.Proofs
