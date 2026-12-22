/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRatPolyWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Cyclotomic Bracket Isolation & Top-Level `Q(cos 2pi/n)` Minpoly WPs
  (`BRep/Proofs/VKernelAlgCycloTopWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_cyclo_bracket_frame_wp` (Sturm + sqrt isolating brackets for `cos(2pi/n)` & `sin`).
2. `brep_vkalg_cyclotomic_cos_minpoly_wp` (exact `Psi_n(x)` minimal polynomial & isolating frame).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Src.VKernelAlg

/-! ## 1. Shared Stack, Arena-Push, Positive-Denom, & Call Combinators -/

private theorem vk_ct_stack8_of_eq_bytes0 {p : BitVec 64} {P : Mem 64 → Prop} {m m' : Mem 64}
    (hm : P m) (hEq : (Eq m ⋆ bytes p (Int.toBytes 8 (0#64).toInt)) m') :
    (cell64 p 0#64 ⋆ P) m' := by
  obtain ⟨m1, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hEq
  have hc : cell64 p 0#64 m2 := by rw [cell64_eq_cell]; exact hbs
  exact fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hc⟩)

private theorem vk_ct_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp (fperm% hm : (P ⋆ cell64 p v) m_out)
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

private theorem vk_ct_wf_of_prefix16 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) : st.Wf := by
  unfold VkAlgArenaPrefixAt at hm
  exact (vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)).1

private theorem vk_ct_pos_dbl {limbs : List Nat} {a c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hc : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a + vkAlgNumVal limbs a) :
    0 < c.len ∧ c.neg = 0 := by
  have hva := (vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩
  exact (vkAlgNumVal_gt_zero_iff hc).mp (by rw [hVal]; omega)

private theorem vk_ct_pos_mul {limbs : List Nat} {a b c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hb : VkAlgNumWf limbs b) (hc : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len ∧ c.neg = 0 := by
  have hva := (vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩
  have hvb := (vkAlgNumVal_gt_zero_iff hb).mpr ⟨hbP, hbN⟩
  exact (vkAlgNumVal_gt_zero_iff hc).mp (by rw [hVal]; exact Int.mul_pos hva hvb)

private theorem vk_ct_ratAt_open {p : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgRatAt p q ⋆ R) m) : (VkAlgNumAt p q.num ⋆ VkAlgNumAt (p + 32#64) q.den ⋆ R) m := by
  unfold VkAlgRatAt at hm; exact fperm% hm

private theorem vk_ct_ratAt_close {p : BitVec 64} {n d : VkAlgNumModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ VkAlgNumAt (p + 32#64) d ⋆ R) m) :
    (VkAlgRatAt p ⟨n, d⟩ ⋆ R) m := by
  unfold VkAlgRatAt; exact fperm% hm

private theorem vk_ct_ratSlot_open {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot p ⋆ R) m) : (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m := by
  unfold VkAlgRatSlot at hm
  have hSp := vkAlgWordSlots_split_sep (n := 8) 4 (by decide) hm
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 8 - 4 = 4 by decide] at hSp
  unfold VkAlgNumSlot; exact fperm% hSp

private theorem vk_ct_ratSlot_close {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m) : (VkAlgRatSlot p ⋆ R) m := by
  unfold VkAlgNumSlot at hm; unfold VkAlgRatSlot
  exact vkAlgWordSlots_join_sep (base := p) (n := 8) 4 (by decide)
    (by
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 8 - 4 = 4 by decide]
      exact fperm% hm)

private theorem vk_ct_words8_to_ratSlot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots p 8 ⋆ R) m) : (VkAlgRatSlot p ⋆ R) m := by
  unfold VkAlgRatSlot; exact hm

private theorem vk_ct_ratSlot_to_words8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot p ⋆ R) m) : (VkAlgWordSlots p 8 ⋆ R) m := by
  unfold VkAlgRatSlot at hm; exact hm

private theorem vk_ct_ratAt_to_words8 {p : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgRatAt p q ⋆ R) m) : (VkAlgWordSlots p 8 ⋆ R) m :=
  vk_ct_ratSlot_to_words8 (vkAlgRatAt_to_slot_sep hm)

private theorem vk_ct_poly1BufAt_ro {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R) m) :
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧ (∀ n ∈ cs, VkAlgNumInArena st n) ∧
    (∀ hp : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    loadVal m i64 hdrPtr = some bufPtr ∧
    loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 cs.length) ∧
    (∀ i (hi : i < cs.length), VkAlgNumRoAt (bufPtr + BitVec.ofNat 64 (32 * i)) (cs[i]'hi) m) ∧
    ∃ pad : Nat, pad < 2 ^ 64 ∧ VkAlgPoly1RoAt hdrPtr ⟨cs, cap, pad⟩ m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hLenLe, hCapLe, hIn, hNorm, padBv, hB⟩, hR⟩ := sep_iff.mp hm
  have hmB : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, padBv] ⋆
      VkAlgNumArrayAt bufPtr cs ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆
      R) m := fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hLdC : loadVal m i64 hdrPtr = some bufPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdLen : loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 cs.length) := by
    simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdCap : loadVal m i64 (hdrPtr + 16#64) = some (BitVec.ofNat 64 cap) := by
    simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdPad : loadVal m i64 (hdrPtr + 24#64) = some (BitVec.ofNat 64 padBv.toNat) := by
    rw [BitVec.ofNat_toNat]
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hArr := (vkAlgNumArrayAt_to_ro (by omega)
    (fperm% hmB : (VkAlgNumArrayAt bufPtr cs ⋆ _) m)).2
  exact ⟨hLenLe, hCapLe, hIn, hNorm, hLdC, hLdLen, hArr, padBv.toNat, padBv.isLt,
    bufPtr, hLenLe, hCapLe, padBv.isLt, hLdC, hLdLen, hLdCap, hLdPad, by dsimp; omega, hArr⟩

private theorem vk_ct_push_1_2 {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hFit : 2 ≤ st.cap - st.len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    let limbs1 := (st.limbs.set st.len 1).set (st.len + 1) 2
    let st1 : VkAlgArenaState := ⟨limbs1, st.len + 2, st.cap⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * 8#64) 1#64
    let m2 := storeMem m1 i64 (limbsPtr + (BitVec.ofNat 64 st.len + 1#64) * 8#64) 2#64
    let m3 := storeMem m2 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 st.len + 2#64)
    st1.Wf ∧ st.Extends st1 ∧
    VkAlgRatInArena st1 ⟨⟨st.len + 1, 1, 1, 0⟩, ⟨st.len, 1, 0, 0⟩⟩ ∧
    VkAlgRatInArena st1 ⟨⟨st.len + 1, 1, 0, 0⟩, ⟨st.len, 1, 0, 0⟩⟩ ∧
    loadVal m i64 arenaPtr = some limbsPtr ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * 8#64) ∧
    loadVal m1 i64 arenaPtr = some limbsPtr ∧
    storeOk m1 i64 (limbsPtr + (BitVec.ofNat 64 st.len + 1#64) * 8#64) ∧
    storeOk m2 i64 (arenaPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 16 ⋆ R) m3 := by
  have hMaxC : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hBase : vkAlgLimbBase = 2 ^ 32 := rfl
  unfold VkAlgArenaPrefixAt at hm
  obtain ⟨hWf, hmAr⟩ := vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hLe, hCapLe, hLLen, hLimbs⟩ := hWf
  have hA0 : limbsPtr + BitVec.ofNat 64 st.len * 8#64 =
      limbsPtr + BitVec.ofNat 64 (8 * st.len) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, vkAlg_bv64_ofNat_toNat (by omega),
      vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hA1 : limbsPtr + (BitVec.ofNat 64 st.len + 1#64) * 8#64 =
      limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) := by
    have hL1 : (BitVec.ofNat 64 st.len + 1#64).toNat = st.len + 1 := by
      rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
        vkAlg_bv64_ofNat_toNat (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hL1, vkAlg_bv64_ofNat_toNat (by omega),
      vkAlg_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨ok0, hm1⟩ := vkAlgU64ArrayAt_store 1 (by decide) (by omega : st.len < st.limbs.length)
    (fperm% hmAr : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  obtain ⟨ok1, hm2⟩ := vkAlgU64ArrayAt_store 2 (by decide)
    (by rw [List.length_set]; omega : st.len + 1 < (st.limbs.set st.len 1).length) hm1
  have hAdd2 : BitVec.ofNat 64 st.len + 2#64 = BitVec.ofNat 64 (st.len + 2) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, vkAlg_bv64_ofNat_toNat (by omega),
        vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega)])
  obtain ⟨okLen, hm3⟩ := store_array64 (BitVec.ofNat 64 (st.len + 2)) (i := 1) (by simp)
    (fperm% hm2 : (array64 arenaPtr _ ⋆ _) _)
  simp only [List.set_cons_succ, List.set_cons_zero] at okLen hm3
  let limbs1 := (st.limbs.set st.len 1).set (st.len + 1) 2
  let st1 : VkAlgArenaState := ⟨limbs1, st.len + 2, st.cap⟩
  have hL1Len : limbs1.length = st.cap := by simp [limbs1, hLLen]
  have hGet0 : limbs1.getD st.len 0 = 1 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (by omega : st.len + 1 ≠ st.len),
      List.getElem?_set_self (by omega)]
    rfl
  have hGet1 : limbs1.getD (st.len + 1) 0 = 2 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by rw [List.length_set]; omega)]
    rfl
  have hGetOld : ∀ i, i < st.len → limbs1.getD i 0 = st.limbs.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (by omega : st.len + 1 ≠ i),
      List.getElem?_set_ne (by omega : st.len ≠ i)]
  have hWfS1 : st1.Wf := ⟨by dsimp [st1]; omega, hCapLe, hL1Len, fun i hi => by
    dsimp [st1] at hi ⊢
    by_cases h0 : i < st.len
    · rw [hGetOld i h0]; exact hLimbs i h0
    · by_cases h1 : i = st.len
      · subst h1; rw [hGet0]; omega
      · have h2 : i = st.len + 1 := by omega
        subst h2; rw [hGet1]; omega⟩
  have hExtS1 : st.Extends st1 := ⟨rfl, by dsimp [st1]; omega, hGetOld⟩
  have hN1In : VkAlgNumInArena st1 ⟨st.len, 1, 0, 0⟩ :=
    ⟨by dsimp [st1]; omega, vkAlgNumWf_mk (by dsimp [st1]; omega) (by dsimp [st1]; omega)
      (by decide) (fun h => by simp at h)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; dsimp [st1]; rw [hGet0]; omega)
      (fun _ => by dsimp [st1]; rw [hGet0]; omega)⟩
  have hN2P : VkAlgNumInArena st1 ⟨st.len + 1, 1, 0, 0⟩ :=
    ⟨by dsimp [st1]; omega, vkAlgNumWf_mk (by dsimp [st1]; omega) (by dsimp [st1]; omega)
      (by decide) (fun h => by simp at h)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; dsimp [st1]; rw [hGet1]; omega)
      (fun _ => by dsimp [st1]; rw [hGet1]; omega)⟩
  have hN2N : VkAlgNumInArena st1 ⟨st.len + 1, 1, 1, 0⟩ :=
    ⟨by dsimp [st1]; omega, vkAlgNumWf_mk (by dsimp [st1]; omega) (by dsimp [st1]; omega)
      (by decide) (fun h => by simp at h)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; dsimp [st1]; rw [hGet1]; omega)
      (fun _ => by dsimp [st1]; rw [hGet1]; omega)⟩
  have hLimbs3 := vkAlgArenaLimbsAt_close hWfS1 (fperm% hm3)
  rw [← hA0] at ok0 hm1 ok1 hm2 okLen hLimbs3
  rw [← hA1] at ok1 hm2 okLen hLimbs3
  refine ⟨hWfS1, hExtS1, ⟨hN2N, hN1In, by dsimp; omega, rfl⟩, ⟨hN2P, hN1In, by dsimp; omega, rfl⟩,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    ok0,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm1 : (array64 arenaPtr _ ⋆ _) _),
    ok1, okLen, ?_⟩
  rw [hAdd2]; unfold VkAlgArenaPrefixAt; exact fperm% hLimbs3

private theorem vk_ct_call_add_ret {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64} {flipBv : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res =
        (if flipBv.toNat % 2 = 1 then vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b
         else vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b) →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm flipBv, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hVal hm'

private theorem vk_ct_call_mul_ret {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hVal hm'

private theorem vk_ct_call_sturm_buf_ret {Γ : Env}
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    {arenaPtr pPtr pCPtr aPtr bPtr cntPtr scrPtr limbsPtr tmpPtr
      numsPtr polysPtr bivsPtr ratsPtr oldCnt : BitVec 64}
    {pCap nCap pCapS bCapS rCapS : Nat} {st : VkAlgArenaState} {pCs : List VkAlgNumModel}
    {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCapS bCapS rCapS mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntPtr oldCnt ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (cnt : Nat) (m' : Mem 64),
      st'.Wf → st.Extends st' → cnt < 2 ^ 64 →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntPtr (BitVec.ofNat 64 cnt) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_sturm_count"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var aPtr, Arg.var bPtr, Arg.var cntPtr,
       Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf : st.Wf := by
    unfold VkAlgArenaPrefixAt at hm
    exact (vkAlgArenaLimbsAt_open (fperm% hm : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1
  apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ cntPtr = 0#64 ∨ scrPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hCP : cntPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hSP : scrPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntPtr oldCnt ⋆
        VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12)) ⋆
        (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, padP, _, hPRo⟩ := vk_ct_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) mRest)
    have hARo := vkAlgRatAt_to_ro (fperm% hRest : (VkAlgRatAt aPtr qa ⋆ _) mRest)
    have hBRo := vkAlgRatAt_to_ro (fperm% hRest : (VkAlgRatAt bPtr qb ⋆ _) mRest)
    obtain ⟨mPAB, mR, huR, hdjR, hPAB, hRm⟩ := sep_iff.mp
      (fperm% hRest : ((VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆
        VkAlgRatAt aPtr qa ⋆ VkAlgRatAt bPtr qb) ⋆ R) mRest)
    have hSRoRest := vkAlgScratchHdrRoAt_lift
      (sep_iff.mpr ⟨mPAB, mR, huR, hdjR, hPAB, rfl⟩) (hSRo mR hRm)
    refine ⟨hAP, hPP, hCP, hSP, limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCapS, bCapS, rCapS, st, ⟨pCs, pCap, padP⟩, oldCnt, Eq mRest, hPIn,
      fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by
        subst hmF
        exact ⟨hPRo, hSRoRest, fun _ _ => ⟨qa, qb, hInA.1, hInA.2.1, hInB.1, hInB.2.1, hARo, hBRo⟩⟩,
      ?_⟩
    intro rc cnt st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' hRc hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨hCntLt, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' cnt m' hWf' hExt' hCntLt
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))

private theorem vk_ct_call_eval_buf_ret {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr pPtr pCPtr xPtr sgnPtr limbsPtr tmpPtr oldSgn : BitVec 64} {pCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {qx : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInX : VkAlgRatInArena st qx)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnPtr oldSgn ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt xPtr qx ⋆ R) m)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr oldSgn ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt xPtr qx ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (s : BitVec 64) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr s ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ VkAlgRatAt xPtr qx ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_eval_rat_sgn"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var xPtr, Arg.var sgnPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf : st.Wf := by
    unfold VkAlgArenaPrefixAt at hm
    exact (vkAlgArenaLimbsAt_open (fperm% hm : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ xPtr = 0#64 ∨ sgnPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hXP : xPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hSP : sgnPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnPtr oldSgn) ⋆
        (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ VkAlgRatAt xPtr qx ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, padP, _, hPRo⟩ := vk_ct_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) mRest)
    have hXRo := vkAlgRatAt_to_ro (fperm% hRest : (VkAlgRatAt xPtr qx ⋆ _) mRest)
    refine ⟨hAP, hPP, hXP, hSP, limbsPtr, tmpPtr, st, ⟨pCs, pCap, padP⟩, qx, oldSgn, Eq mRest,
      hPIn, hInX.1, hInX.2.1, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hPRo, hXRo⟩, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨_, _, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' _ m' hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt'
            (fperm% hm1 : (VkAlgPoly1BufAt pPtr _ _ _ _ ⋆ _) m')))

/-! ## 2. Function 24c: `brep_vkalg_cyclo_bracket_frame_wp` -/

private theorem vk_cb_split_slots {outPtr ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m) :
    (VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
     VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
     VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
     VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
     VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ R) m := by
  have f1 := vkAlgWordSlots_split_sep (n := 32) 8 (by decide)
    (fperm% hm : (VkAlgWordSlots (outPtr + 32#64) 32 ⋆ _) m)
  rw [BitVec.add_assoc, show 32#64 + BitVec.ofNat 64 (8 * 8) = 96#64 from rfl,
    show 32 - 8 = 24 by decide] at f1
  have f2 := vkAlgWordSlots_split_sep (n := 24) 8 (by decide)
    (fperm% f1 : (VkAlgWordSlots (outPtr + 96#64) 24 ⋆ _) m)
  rw [BitVec.add_assoc, show 96#64 + BitVec.ofNat 64 (8 * 8) = 160#64 from rfl,
    show 24 - 8 = 16 by decide] at f2
  have f3 := vkAlgWordSlots_split_sep (n := 16) 8 (by decide)
    (fperm% f2 : (VkAlgWordSlots (outPtr + 160#64) 16 ⋆ _) m)
  rw [BitVec.add_assoc, show 160#64 + BitVec.ofNat 64 (8 * 8) = 224#64 from rfl,
    show 16 - 8 = 8 by decide, show BitVec.ofNat 64 (64 * 10) = 640#64 from rfl] at f3
  have r1 := vkAlgWordSlots_split_sep (n := 48) 8 (by decide)
    (fperm% f3 : (VkAlgWordSlots (ratsPtr + 640#64) 48 ⋆ _) m)
  rw [BitVec.add_assoc, show 640#64 + BitVec.ofNat 64 (8 * 8) = 704#64 from rfl,
    show 48 - 8 = 40 by decide] at r1
  have r2 := vkAlgWordSlots_split_sep (n := 40) 8 (by decide)
    (fperm% r1 : (VkAlgWordSlots (ratsPtr + 704#64) 40 ⋆ _) m)
  rw [BitVec.add_assoc, show 704#64 + BitVec.ofNat 64 (8 * 8) = 768#64 from rfl,
    show 40 - 8 = 32 by decide] at r2
  have r3 := vkAlgWordSlots_split_sep (n := 32) 8 (by decide)
    (fperm% r2 : (VkAlgWordSlots (ratsPtr + 768#64) 32 ⋆ _) m)
  rw [BitVec.add_assoc, show 768#64 + BitVec.ofNat 64 (8 * 8) = 832#64 from rfl,
    show 32 - 8 = 24 by decide] at r3
  have r4 := vkAlgWordSlots_split_sep (n := 24) 8 (by decide)
    (fperm% r3 : (VkAlgWordSlots (ratsPtr + 832#64) 24 ⋆ _) m)
  rw [BitVec.add_assoc, show 832#64 + BitVec.ofNat 64 (8 * 8) = 896#64 from rfl,
    show 24 - 8 = 16 by decide] at r4
  have r5 := vkAlgWordSlots_split_sep (n := 16) 8 (by decide)
    (fperm% r4 : (VkAlgWordSlots (ratsPtr + 896#64) 16 ⋆ _) m)
  rw [BitVec.add_assoc, show 896#64 + BitVec.ofNat 64 (8 * 8) = 960#64 from rfl,
    show 16 - 8 = 8 by decide] at r5
  have a1 := vk_ct_words8_to_ratSlot (fperm% r5 : (VkAlgWordSlots (outPtr + 32#64) 8 ⋆ _) m)
  have a2 := vk_ct_words8_to_ratSlot (fperm% a1 : (VkAlgWordSlots (outPtr + 96#64) 8 ⋆ _) m)
  have a3 := vk_ct_words8_to_ratSlot (fperm% a2 : (VkAlgWordSlots (outPtr + 160#64) 8 ⋆ _) m)
  have a4 := vk_ct_words8_to_ratSlot (fperm% a3 : (VkAlgWordSlots (outPtr + 224#64) 8 ⋆ _) m)
  have b1 := vk_ct_words8_to_ratSlot (fperm% a4 : (VkAlgWordSlots (ratsPtr + 640#64) 8 ⋆ _) m)
  have b2 := vk_ct_words8_to_ratSlot (fperm% b1 : (VkAlgWordSlots (ratsPtr + 704#64) 8 ⋆ _) m)
  have b3 := vk_ct_words8_to_ratSlot (fperm% b2 : (VkAlgWordSlots (ratsPtr + 768#64) 8 ⋆ _) m)
  have b4 := vk_ct_words8_to_ratSlot (fperm% b3 : (VkAlgWordSlots (ratsPtr + 832#64) 8 ⋆ _) m)
  have b5 := vk_ct_words8_to_ratSlot (fperm% b4 : (VkAlgWordSlots (ratsPtr + 896#64) 8 ⋆ _) m)
  exact fperm% b5

private theorem vk_cb_join_rats48 {ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
     VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
     VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ R) m) :
    (VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m := by
  have b1 := vk_ct_ratSlot_to_words8 (fperm% hm : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ _) m)
  have b2 := vk_ct_ratSlot_to_words8 (fperm% b1 : (VkAlgRatSlot (ratsPtr + 704#64) ⋆ _) m)
  have b3 := vk_ct_ratSlot_to_words8 (fperm% b2 : (VkAlgRatSlot (ratsPtr + 768#64) ⋆ _) m)
  have b4 := vk_ct_ratSlot_to_words8 (fperm% b3 : (VkAlgRatSlot (ratsPtr + 832#64) ⋆ _) m)
  have b5 := vk_ct_ratSlot_to_words8 (fperm% b4 : (VkAlgRatSlot (ratsPtr + 896#64) ⋆ _) m)
  have j5 := vkAlgWordSlots_join_sep (base := ratsPtr + 896#64) (n := 16) 8 (by decide)
    (by rw [show ratsPtr + 896#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 960#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% b5)
  have j4 := vkAlgWordSlots_join_sep (base := ratsPtr + 832#64) (n := 24) 8 (by decide)
    (by rw [show ratsPtr + 832#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 896#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j5)
  have j3 := vkAlgWordSlots_join_sep (base := ratsPtr + 768#64) (n := 32) 8 (by decide)
    (by rw [show ratsPtr + 768#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 832#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j4)
  have j2 := vkAlgWordSlots_join_sep (base := ratsPtr + 704#64) (n := 40) 8 (by decide)
    (by rw [show ratsPtr + 704#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 768#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j3)
  have j1 := vkAlgWordSlots_join_sep (base := ratsPtr + 640#64) (n := 48) 8 (by decide)
    (by rw [show ratsPtr + 640#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 704#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j2)
  rw [show (640#64 : BitVec 64) = BitVec.ofNat 64 (64 * 10) from rfl] at j1
  exact fperm% j1

private theorem vk_cb_join_frame_slot {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
     VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
     VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆ R) m) :
    (VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ R) m := by
  have a1 := vk_ct_ratSlot_to_words8 (fperm% hm : (VkAlgRatSlot (outPtr + 32#64) ⋆ _) m)
  have a2 := vk_ct_ratSlot_to_words8 (fperm% a1 : (VkAlgRatSlot (outPtr + 96#64) ⋆ _) m)
  have a3 := vk_ct_ratSlot_to_words8 (fperm% a2 : (VkAlgRatSlot (outPtr + 160#64) ⋆ _) m)
  have a4 := vk_ct_ratSlot_to_words8 (fperm% a3 : (VkAlgRatSlot (outPtr + 224#64) ⋆ _) m)
  have j3 := vkAlgWordSlots_join_sep (base := outPtr + 160#64) (n := 16) 8 (by decide)
    (by rw [show outPtr + 160#64 + BitVec.ofNat 64 (8 * 8) = outPtr + 224#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% a4)
  have j2 := vkAlgWordSlots_join_sep (base := outPtr + 96#64) (n := 24) 8 (by decide)
    (by rw [show outPtr + 96#64 + BitVec.ofNat 64 (8 * 8) = outPtr + 160#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j3)
  have j1 := vkAlgWordSlots_join_sep (base := outPtr + 32#64) (n := 32) 8 (by decide)
    (by rw [show outPtr + 32#64 + BitVec.ofNat 64 (8 * 8) = outPtr + 96#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% j2)
  unfold VkAlgCycloFrameSlot; exact fperm% j1

private theorem vk_cb_frame_at_close {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {psi : List VkAlgNumModel} {cLo cHi sLo sHi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : VkAlgRatInArena st cLo) (h2 : VkAlgRatInArena st cHi)
    (h3 : VkAlgRatInArena st sLo) (h4 : VkAlgRatInArena st sHi)
    (hm : (VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatAt (outPtr + 160#64) sLo ⋆ VkAlgRatAt (outPtr + 224#64) sHi ⋆ R) m) :
    (VkAlgCycloFrameAt outPtr outCPtr outCap st psi cLo cHi sLo sHi ⋆ R) m := by
  obtain ⟨mFr, mRest, huF, hdjF, hFr, hRest⟩ := sep_iff.mp
    (fperm% hm : ((VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatAt (outPtr + 160#64) sLo ⋆ VkAlgRatAt (outPtr + 224#64) sHi) ⋆ R) m)
  exact sep_iff.mpr ⟨mFr, mRest, huF, hdjF, ⟨h1, h2, h3, h4, hFr⟩, hRest⟩

private theorem vk_cb_with_mem {Γ : Env} {Q : Post [i64]} {X : XPost} {e : Expr Val Cont [i64]}
    {m : Mem 64} {P : Mem 64 → Prop} (hP : P m)
    (hk : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  hk m hP

private def VkCbLoopHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr :
    BitVec 64) (outCap : Nat) (st : VkAlgArenaState) (psi : List VkAlgNumModel)
    (rlo rhi : VkAlgRatModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
  VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆
  VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
  VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
  VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
  VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ VkAlgRatAt (ratsPtr + 704#64) rhi ⋆
  VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
  VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR

private theorem vk_cb_loop_heap_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
    ratsPtr : BitVec 64} {outCap : Nat} {st : VkAlgArenaState} {psi : List VkAlgNumModel}
    {rlo rhi : VkAlgRatModel} {mR m : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
      outCap st psi rlo rhi mR m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
     VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m := by
  unfold VkCbLoopHeap at hm
  have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hm : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m)
  have sLo := vkAlgRatAt_to_slot_sep (fperm% sP : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) m)
  have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (ratsPtr + 704#64) rhi ⋆ _) m)
  have hF := vk_cb_join_frame_slot (fperm% sHi)
  have hR := vk_cb_join_rats48 (fperm% hF)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hR : (_ ⋆ Eq mR) m))

private theorem vk_ct_scr_rats_ld {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 48#64) = some ratsPtr :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem vk_ct_arena_hdr_lds {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    loadVal m i64 arenaPtr = some limbsPtr ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 st.len) ∧
    loadVal m i64 (arenaPtr + 16#64) = some (BitVec.ofNat 64 st.cap) ∧
    loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
  unfold VkAlgArenaPrefixAt at hm
  obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  exact ⟨by
      simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m)⟩

private theorem vk_ct_prefix16_to_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆
     VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
     VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m := by
  have h12 := vkAlg_prefix16_open12 hm
  unfold VkAlgArenaPrefixAt at h12; exact fperm% h12

private theorem vk_ct_limbs_to_prefix16 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆
     VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
     VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m := by
  have h12 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m := by
    unfold VkAlgArenaPrefixAt; exact fperm% hm
  exact vkAlg_prefix16_close12 h12

private theorem vk_ct_call_sqrt_ret {Γ : Env}
    (hSqrt : Γ.Has "brep_vkalg_bisect_sqrt_bound" brepVkAlgBisectSqrtBoundSpec)
    {arenaPtr tgtPtr outPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {upBv : BitVec 64} {nCap pCap bCap rCap : Nat}
    {st : VkAlgArenaState} {tgt : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInT : VkAlgRatInArena st tgt)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatSlot outPtr ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ VkAlgRatAt tgtPtr tgt ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatSlot outPtr ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ VkAlgRatAt tgtPtr tgt ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' res →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatAt outPtr res ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ VkAlgRatAt tgtPtr tgt ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_bisect_sqrt_bound"
      (Arg.var arenaPtr, Arg.var tgtPtr, Arg.imm upBv, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hm' : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatSlot outPtr ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆
      (VkAlgRatAt tgtPtr tgt ⋆ R)) m := by
    rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl]; exact fperm% hm
  apply wp_call_of_spec; apply hSqrt; dsimp only [vals, Arg.val, brepVkAlgBisectSqrtBoundSpec]
  refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    st, tgt, VkAlgRatAt tgtPtr tgt ⋆ R, hInT, hm', fun mF hmF => ?_, ?_⟩
  · obtain ⟨mT, mR, hu, hdj, hT, hR⟩ := sep_iff.mp hmF
    exact ⟨vkAlgRatAt_to_ro hmF,
      vkAlgScratchHdrRoAt_lift (sep_iff.mpr ⟨mT, mR, hu, hdj, hT, rfl⟩) (hSRo mR hR)⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      have hE := h1Err hNe
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hE
      exact hErr rc st' m' hRc hNe hWf' hExt' (fperm% hE)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hO⟩ := h1Ok h1
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hO
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes (fperm% hO)

private theorem vk_cb_tail_sin_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hSqrt : Γ.Has "brep_vkalg_bisect_sqrt_bound" brepVkAlgBisectSqrtBoundSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap outCap : Nat}
    {st stP st4 st7 st8 stS : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi s2Lo : VkAlgRatModel}
    {t12 t13 t14 s2HiN : VkAlgNumModel} {mR mS : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {hc : _}
    (hRm : R mR)
    (hSRoR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hWfP : stP.Wf) (hWf4 : st4.Wf) (hWf7 : st7.Wf) (hWf8 : st8.Wf) (hWfS : stS.Wf)
    (hExt07 : st.Extends st7) (hExtP4 : stP.Extends st4) (hExt47 : st4.Extends st7)
    (hExt8 : st7.Extends st8) (hExtS : st8.Extends stS)
    (hInCLo4 : VkAlgRatInArena st4 cLo) (hInCHi4 : VkAlgRatInArena st4 cHi)
    (hInT12_7 : VkAlgNumInArena st7 t12) (hT12Len : 0 < t12.len) (hT12Neg : t12.neg = 0)
    (hInS2Lo8 : VkAlgRatInArena st8 s2Lo) (hInS2HiN : VkAlgNumInArena stS s2HiN)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hmS : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stS ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
      VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
      VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
      VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mS) :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 896#64)) (Arg.imm 32#64)) fun p =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p1 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p1.fst) (Arg.imm 32#64)) fun p2 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p2.fst)) fun p3 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
         (Arg.var p.fst, Arg.var p3.fst, ()) fun _ =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 160)) fun p4 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bisect_sqrt_bound"
         (Arg.var arenaPtr, Arg.var (ratsPtr + 832#64), Arg.imm 0, Arg.var p4.fst,
          Arg.var scrPtr, ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 224)) fun p5 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bisect_sqrt_bound"
            (Arg.var arenaPtr, Arg.var (ratsPtr + 896#64), Arg.imm 1, Arg.var p5.fst,
             Arg.var scrPtr, ()) fun rc2 => Expr.ret (Arg.var rc2.fst, ()))) mS := by
  have hmSHide : VkAlgHide _ := ⟨hmS⟩; clear hmS
  sym =>
  fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨t12, _, fperm% hmSHide.val, fun mF hmF =>
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
    intro m10 hm10; clear hmSHide
    let s2Hi : VkAlgRatModel := ⟨s2HiN, { t12 with pad := 0 }⟩
    have hExt7S := vkAlgArenaExtends_trans hExt8 hExtS
    have hExt0S := vkAlgArenaExtends_trans hExt07 hExt7S
    have hInS2HiS : VkAlgRatInArena stS s2Hi :=
      ⟨hInS2HiN, vkAlgNumInArena_zeroPad
        (vkAlgNumInArena_extends hWf7 hWfS hExt7S hInT12_7).1, hT12Len, hT12Neg⟩
    obtain ⟨hInS2LoS, _⟩ := vkAlgRatInArena_extends hWf8 hWfS hExtS hInS2Lo8
    have hCHiS2 := vk_ct_ratAt_close (fperm% hm10 :
      (VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆
       VkAlgNumAt (ratsPtr + 896#64 + 32#64) { t12 with pad := 0 } ⋆ _) m10)
    have s12 := vkAlgNumAt_to_slot_sep (fperm% hCHiS2 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m10)
    have s13 := vkAlgNumAt_to_slot_sep (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m10)
    have s14 := vkAlgNumAt_to_slot_sep (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m10)
    have hP16 := vk_ct_limbs_to_prefix16 (fperm% s14)
    have hm10Hide : VkAlgHide _ := ⟨hP16⟩; clear hm10 hCHiS2 s12 s13 s14 hP16
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show (160 : BitVec 64) = 160#64 from rfl]
    apply vk_ct_call_sqrt_ret (hSqrt := hSqrt) (hInT := hInS2LoS)
    · exact fperm% hm10Hide.val
    · exact fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
    · intro rc9 st9 m9E hRc9 hNe9 hWf9 hExt9 hmE
      have sLo := vkAlgRatAt_to_slot_sep (fperm% hmE : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m9E)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m9E)
      have s2L := vkAlgRatAt_to_slot_sep (fperm% sHi : (VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆ _) m9E)
      have s2H := vkAlgRatAt_to_slot_sep (fperm% s2L : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) m9E)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% s2H : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m9E)
      exact hQ rc9 st9 m9E hRc9 hWf9 (vkAlgArenaExtends_trans hExt0S hExt9)
        (fun h => absurd h hNe9) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st9 sLo m9Ok hWf9 hExt9 hInSLo hm9Ok; clear hm10Hide
    obtain ⟨hInS2Hi9, _⟩ := vkAlgRatInArena_extends hWfS hWf9 hExt9 hInS2HiS
    have s2L := vkAlgRatAt_to_slot_sep
      (fperm% hm9Ok : (VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆ _) m9Ok)
    have hm9Hide : VkAlgHide _ := ⟨s2L⟩; clear hm9Ok s2L
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show (224 : BitVec 64) = 224#64 from rfl]
    have hmTail : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st9 16 ⋆
        VkAlgRatSlot (outPtr + 224#64) ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 15)) 8 ⋆
        (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
         VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
         VkAlgRatAt (outPtr + 160#64) sLo ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆ Eq mR)) m9Ok := by
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl]; exact fperm% hm9Hide.val
    apply wp_call_of_spec; apply hSqrt; dsimp only [vals, Arg.val, brepVkAlgBisectSqrtBoundSpec]
    refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, st9, s2Hi, _, hInS2Hi9, hmTail, fun mF hmF =>
        ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) mF),
         vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR⟩, ?_⟩
    intro rc10 st10 m10 hRc10 hWf10 hExt10 h10Ok h10Err
    have hExt010 := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt0S hExt9) hExt10
    have hExt410 := vkAlgArenaExtends_trans
      (vkAlgArenaExtends_trans hExt47 (vkAlgArenaExtends_trans hExt7S hExt9)) hExt10
    have hExtP10 := vkAlgArenaExtends_trans hExtP4 hExt410
    exact hQ rc10 st10 m10 hRc10 hWf10 hExt010 (fun h1 => by
      obtain ⟨sHi, hInSHi, hm10Ok⟩ := h10Ok h1
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hm10Ok
      have s2H := vkAlgRatAt_to_slot_sep
        (fperm% hm10Ok : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) m10)
      have hPsi10 := vkAlgPoly1BufAt_extends hWfP hWf10 hExtP10
        (fperm% s2H : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m10)
      have hR48 := vk_cb_join_rats48 (fperm% hPsi10)
      have hFin := vkAlg_sep_eq_to_pred hRm (fperm% hR48 : (_ ⋆ Eq mR) m10)
      obtain ⟨hInCLo10, _⟩ := vkAlgRatInArena_extends hWf4 hWf10 hExt410 hInCLo4
      obtain ⟨hInCHi10, _⟩ := vkAlgRatInArena_extends hWf4 hWf10 hExt410 hInCHi4
      obtain ⟨hInSLo10, _⟩ := vkAlgRatInArena_extends hWf9 hWf10 hExt10 hInSLo
      refine ⟨cLo, cHi, sLo, sHi, ?_⟩
      exact fperm% (vk_cb_frame_at_close hInCLo10 hInCHi10 hInSLo10 hInSHi (fperm% hFin)))
      (fun hne => by
      have hm10E := h10Err hne
      rw [show BitVec.ofNat 64 (64 * 15) = 960#64 from rfl] at hm10E
      have sCLo := vkAlgRatAt_to_slot_sep
        (fperm% hm10E : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m10)
      have sCHi := vkAlgRatAt_to_slot_sep
        (fperm% sCLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m10)
      have sSL := vkAlgRatAt_to_slot_sep
        (fperm% sCHi : (VkAlgRatAt (outPtr + 160#64) sLo ⋆ _) m10)
      have s2H := vkAlgRatAt_to_slot_sep
        (fperm% sSL : (VkAlgRatAt (ratsPtr + 896#64) s2Hi ⋆ _) m10)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% s2H : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m10)
      exact fperm% (vkAlg_sep_eq_to_pred hRm
        (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))

private theorem vk_cb_s2_if_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr minPtr : BitVec 64}
    {outCap : Nat} {st stP st7 st8 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi s2Lo : VkAlgRatModel}
    {t12 t13 t14 : VkAlgNumModel} {mR m9 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {Js : Cont [i64]} {hc1 hc2 hc3 : _}
    (hRm : R mR) (hWf7 : st7.Wf) (hWf8 : st8.Wf)
    (hExt07 : st.Extends st7) (hExt8 : st7.Extends st8)
    (hInT12_7 : VkAlgNumInArena st7 t12) (hInT13_7 : VkAlgNumInArena st7 t13)
    (hInT14 : VkAlgNumInArena st7 t14)
    (hMinP : minPtr = tmpPtr + 416#64 ∨ minPtr = tmpPtr + 448#64)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hJs : ∀ (x : BitVec 64) (mS : Mem 64),
      (∃ (stS : VkAlgArenaState) (s2HiN : VkAlgNumModel),
        stS.Wf ∧ st8.Extends stS ∧ VkAlgNumInArena stS s2HiN ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stS ⋆ VkAlgWordSlots tmpPtr 48 ⋆
         VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
         VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
         VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
         VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
         VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
         VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
         VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
         VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mS) →
      wp Γ Q X (Expr.jump Js (Arg.var x, ())) mS)
    (hm9 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st8 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
      VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
      VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
      VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m9) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ =>
        Blocks.cons (fun _ =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p1 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p1.fst) (Arg.imm 32#64)) fun p2 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p2.fst)) fun p3 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
            (Arg.var arenaPtr, Arg.var p3.fst, Arg.var minPtr, Arg.imm 1,
             Arg.var (ratsPtr + 896#64), ()) fun rc =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1))
            fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
              (Expr.jump Js (Arg.var rc.fst, ()))) Blocks.nil)
        fun Jelse =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 48)) fun p1 =>
        Expr.load i64 (Arg.var p1.fst) fun ld1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var ld1) (Arg.imm 1)) fun c1 =>
        Expr.jnz (Arg.var c1.fst)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 112)) fun p2 =>
           Expr.load i64 (Arg.var p2.fst) fun ld2 =>
           Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc3) (Arg.var ld2) (Arg.imm 0)) fun c2 =>
           Expr.jnz (Arg.var c2.fst)
             (Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p3 =>
              Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32#64)) fun p4 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p4.fst)) fun p5 =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                (Arg.var (ratsPtr + 896#64), Arg.var p5.fst, ())
                fun _ => Expr.jump Js (Arg.var 1#64, ()))
             (Expr.jump Jelse.fst ()))
          (Expr.jump Jelse.fst ())) m9 := by
  have hLdCLoNeg : loadVal m9 i64 (outPtr + 48#64) = some (BitVec.ofNat 64 cLo.num.neg) := by
    have h := (vkAlgRatAt_to_ro
      (fperm% hm9 : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m9)).1.2.2.2.2.2.2.1
    rw [BitVec.add_assoc] at h; exact h
  have hLdCHiNeg : loadVal m9 i64 (outPtr + 112#64) = some (BitVec.ofNat 64 cHi.num.neg) := by
    have h := (vkAlgRatAt_to_ro
      (fperm% hm9 : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m9)).1.2.2.2.2.2.2.1
    rw [BitVec.add_assoc] at h; exact h
  let minM : VkAlgNumModel := if minPtr = tmpPtr + 416#64 then t13 else t14
  have hInMin : VkAlgNumInArena st7 minM := by
    dsimp [minM]; split
    · exact hInT13_7
    · exact hInT14
  have hm9Hide : VkAlgHide _ := ⟨hm9⟩; clear hm9
  sym =>
  ftactic =>
    apply wp_join_group (ts := []) (P := fun () mE => mE = m9)
    · rintro _Jelse ⟨⟩ mE hME; subst mE
      sym =>
      fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl]
        have hInT12_8 := (vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInT12_7).1
        have hInMin8 := (vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInMin).1
        apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInT12_8) (hInB := hInMin8)
        · exact fperm% hm9Hide.val
        · intro mF hmF
          refine ⟨vkAlgNumAt_to_ro
            (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
          rcases hMinP with rfl | rfl
          · simp only [minM, ↓reduceIte]
            exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF)
          · have hNe : tmpPtr + 448#64 ≠ tmpPtr + 416#64 := fun h => by
              have : (448#64 : BitVec 64) = 416#64 := by
                have := congrArg (fun x => x - tmpPtr) h; simp at this
              exact absurd this (by decide)
            simp only [minM, hNe, ↓reduceIte]
            exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF)
        · intro stS mS hWfS hExtS hmE
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mS)
          have s13 := vkAlgNumAt_to_slot_sep
            (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mS)
          have s14 := vkAlgNumAt_to_slot_sep
            (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mS)
          have s2L := vkAlgRatAt_to_slot_sep
            (fperm% s14 : (VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆ _) mS)
          have cH := vk_ct_ratSlot_close (fperm% s2L :
            (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) mS)
          have sLo := vkAlgRatAt_to_slot_sep
            (fperm% cH : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) mS)
          have sHi := vkAlgRatAt_to_slot_sep
            (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) mS)
          have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
          have sPsi := vkAlgPoly1BufAt_to_slot_sep
            (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) mS)
          exact hQ 5#64 stS mS vkAlg_statusOk_5 hWfS
            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt07 hExt8) hExtS)
            (fun h => absurd h (by decide)) (fun _ =>
              fperm% (vkAlg_sep_eq_to_pred hRm
                (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
        intro stS s2HiN mS hWfS hExtS hInS2HiN _ hmS
        exact hJs _ _ ⟨stS, s2HiN, hWfS, hExtS, hInS2HiN, fperm% hmS⟩
    intro Jelse hJelse
    (try dsimp only)
  fsteps_nogrp; ftactic =>
    try rw [show (48 : BitVec 64) = 48#64 from rfl]
    apply vkAlg_wp_load64 hLdCLoNeg
  fsteps_nogrp
  · ftactic =>
      (try dsimp only); try rw [show (112 : BitVec 64) = 112#64 from rfl]
      apply vkAlg_wp_load64 hLdCHiNeg
    fsteps_nogrp
    · ftactic =>
        (try dsimp only); try rw [show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl]
        apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
        refine ⟨t12, _, fperm% hm9Hide.val, fun mF hmF =>
          vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
        intro mS hmS
        exact hJs _ _ ⟨st8, { t12 with pad := 0 }, hWf8, vkAlgArenaExtends_refl st8,
          vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInT12_7).1,
          fperm% hmS⟩
    · ftactic => exact rfl
  · ftactic => exact rfl

private theorem vk_cb_loop_upd_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {dstCopyPtr dstDblPtr smPtr upPtr : BitVec 64} {vSm vUp : BitVec 64}
    {outCap : Nat} {st st5 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {rCopy rDbl rmid : VkAlgRatModel}
    {mR m5 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {Jif : Cont [i64]} {hc : _}
    (hWf5 : st5.Wf) (hExt05 : st.Extends st5)
    (hInDbl5 : VkAlgRatInArena st5 rDbl) (hInMid5 : VkAlgRatInArena st5 rmid)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hHeapErr : ∀ (stE : VkAlgArenaState) (mE : Mem 64),
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stE psi ⋆
       VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatAt dstCopyPtr
         (⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ : VkAlgRatModel) ⋆
       VkAlgRatAt dstDblPtr rDbl ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) mE)
    (hJif : ∀ (st7 : VkAlgArenaState) (rDblNew : VkAlgRatModel) (m9 : Mem 64),
      st7.Wf → st.Extends st7 →
      VkAlgRatInArena st7 ⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ →
      VkAlgRatInArena st7 rDblNew →
      (cell64 smPtr vSm ⋆ cell64 upPtr vUp ⋆
       VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st7 16 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st7 psi ⋆
       VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatAt dstCopyPtr
         (⟨{ rmid.num with pad := 0 }, { rmid.den with pad := 0 }⟩ : VkAlgRatModel) ⋆
       VkAlgRatAt dstDblPtr rDblNew ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m9 →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region smPtr 8) m_out ∧
          (fun r m_out => ∃ m', (Eq m' ⋆ region upPtr 8) m_out ∧ Q r m') r m')
        (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region upPtr 8) f cs xs ⋆ region smPtr 8)
        (Expr.jump Jif (Arg.var 1#64, ())) m9)
    (hm5 : (cell64 smPtr vSm ⋆ cell64 upPtr vUp ⋆
      VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 12 ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap st5 psi ⋆
      VkAlgRatSlot (outPtr + 32#64) ⋆ VkAlgRatSlot (outPtr + 96#64) ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatAt dstCopyPtr rCopy ⋆ VkAlgRatAt dstDblPtr rDbl ⋆
      VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
      VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m5) :
    wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region smPtr 8) m_out ∧
        (fun r m_out => ∃ m', (Eq m' ⋆ region upPtr 8) m_out ∧ Q r m') r m')
      (fun f cs xs => (fun f cs xs => X f cs xs ⋆ region upPtr 8) f cs xs ⋆ region smPtr 8)
      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
         (Arg.var dstCopyPtr, Arg.var (ratsPtr + 768#64), ()) fun _ =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 24)) fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld1 =>
       Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p2 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.var p2.fst) (Arg.imm 32)) fun p3 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var ld1) (Arg.var p3.fst)) fun p4 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
         (Arg.var arenaPtr, Arg.var dstDblPtr, Arg.var dstDblPtr, Arg.imm 0, Arg.var p4.fst, ())
         fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var arenaPtr) (Arg.imm 24)) fun p5 =>
          Expr.load i64 (Arg.var p5.fst) fun ld2 =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p6 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p6.fst) (Arg.imm 32)) fun p7 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ld2) (Arg.var p7.fst)) fun p8 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var dstDblPtr, Arg.var p8.fst, ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var dstDblPtr) (Arg.imm 32)) fun p9 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 768#64)) (Arg.imm 32)) fun p10 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var p9.fst, Arg.var p10.fst, ()) fun _ =>
          Expr.jump Jif (Arg.var rc.fst, ()))) m5 := by
  have hm5Hide : VkAlgHide _ := ⟨hm5⟩; clear hm5
  sym =>
  ftactic =>
    have sCp := vkAlgRatAt_to_slot_sep (fperm% hm5Hide.val : (VkAlgRatAt dstCopyPtr rCopy ⋆ _) m5)
    apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
    refine ⟨rmid, _, fperm% sCp, fun mF hmF =>
      vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF), ?_⟩
    intro m6 hm6; clear hm5Hide
    have hP16 := vkAlg_prefix16_close12 (fperm% hm6)
    have hLdTmp6 := (vk_ct_arena_hdr_lds (fperm% hP16)).2.2.2
    have hLim6 := vk_ct_prefix16_to_limbs (fperm% hP16)
    have hm6Hide : VkAlgHide _ := ⟨hLim6⟩; clear hm6 hP16 hLim6
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdTmp6
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [show tmpPtr + 12#64 * 32 = tmpPtr + 384#64 by rfl]
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInDbl5.1) (hInB := hInDbl5.1)
    · exact fperm% hm6Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt dstDblPtr rDbl ⋆ _) mF)).1
      exact ⟨hR, hR⟩
    · intro st7 m7 hWf7 hExt7 hmE
      exact vk_ct_stack8_exit (fperm% hmE : (cell64 smPtr _ ⋆ _) m7) fun m7' hm7' =>
        vk_ct_stack8_exit (fperm% hm7' : (cell64 upPtr _ ⋆ _) m7') fun m7'' hm7'' => by
          have sM := vkAlgRatAt_to_slot_sep
            (fperm% hm7'' : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m7'')
          have hP16 := vk_ct_limbs_to_prefix16 (fperm% sM)
          have hPsi7 := vkAlgPoly1BufAt_extends hWf5 hWf7 hExt7
            (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m7'')
          exact hQ 5#64 st7 m7'' vkAlg_statusOk_5 hWf7 (vkAlgArenaExtends_trans hExt05 hExt7)
            (fun h => absurd h (by decide)) (fun _ => hHeapErr st7 m7'' (fperm% hPsi7))
    intro st7 dblN2 m7 hWf7 hExt7 hInDblN2 _ hm7; clear hm6Hide
    have hLdTmp7 : loadVal m7 i64 (arenaPtr + 24#64) = some tmpPtr := by
      obtain ⟨_, hmAr7⟩ := vkAlgArenaLimbsAt_open
        (fperm% hm7 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ _) m7)
      simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr7 : (array64 arenaPtr _ ⋆ _) m7)
    have hDbO := vk_ct_ratAt_open (fperm% hm7 : (VkAlgRatAt dstDblPtr rDbl ⋆ _) m7)
    have sDbN := vkAlgNumAt_to_slot_sep (fperm% hDbO : (VkAlgNumAt dstDblPtr rDbl.num ⋆ _) m7)
    have hm7Hide : VkAlgHide _ := ⟨sDbN⟩; clear hm7 hDbO sDbN
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdTmp7
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [show tmpPtr + 12#64 * 32 = tmpPtr + 384#64 by rfl]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨dblN2, _, fperm% hm7Hide.val, fun mF hmF =>
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) dblN2 ⋆ _) mF), ?_⟩
    intro m8 hm8; clear hm7Hide
    have s12 := vkAlgNumAt_to_slot_sep (fperm% hm8 : (VkAlgNumAt (tmpPtr + 384#64) dblN2 ⋆ _) m8)
    have sDbD := vkAlgNumAt_to_slot_sep
      (fperm% s12 : (VkAlgNumAt (dstDblPtr + 32#64) rDbl.den ⋆ _) m8)
    have hm8Hide : VkAlgHide _ := ⟨sDbD⟩; clear hm8 s12 sDbD
  fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨rmid.den, _, fperm% hm8Hide.val, fun mF hmF =>
      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF)).2, ?_⟩
    intro m9 hm9; clear hm8Hide
    have hDbC := vk_ct_ratAt_close (fperm% hm9 :
      (VkAlgNumAt dstDblPtr _ ⋆ VkAlgNumAt (dstDblPtr + 32#64) _ ⋆ _) m9)
    have sM := vkAlgRatAt_to_slot_sep (fperm% hDbC : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m9)
    have hP16 := vk_ct_limbs_to_prefix16 (fperm% sM)
    have hPsi7 := vkAlgPoly1BufAt_extends hWf5 hWf7 hExt7
      (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m9)
    obtain ⟨hInMid7, _⟩ := vkAlgRatInArena_extends hWf5 hWf7 hExt7 hInMid5
    have hInDbl7 : VkAlgRatInArena st7 ⟨{ dblN2 with pad := 0 }, { rmid.den with pad := 0 }⟩ :=
      ⟨vkAlgNumInArena_zeroPad hInDblN2, vkAlgNumInArena_zeroPad hInMid7.2.1,
       hInMid7.2.2.1, hInMid7.2.2.2⟩
    exact hJif st7 _ m9 hWf7 (vkAlgArenaExtends_trans hExt05 hExt7)
      (vkAlgRatInArena_zeroPad hInMid7) hInDbl7 (fperm% hPsi7)

private theorem vk_cb_cos_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {outCap : Nat} {st stP : VkAlgArenaState}
    {psi : List VkAlgNumModel} {rloP rhiP : VkAlgRatModel}
    {mR mPost : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {kNext : Expr Val Cont [i64]} {hc1 hc2 : _}
    (hRm : R mR) (hWfP : stP.Wf) (hExtP : st.Extends stP)
    (hInLoP : VkAlgRatInArena stP rloP) (hInHiP : VkAlgRatInArena stP rhiP)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hmP : VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
      outCap stP psi rloP rhiP mR mPost)
    (hCont : ∀ (st4 : VkAlgArenaState) (cLo cHi : VkAlgRatModel) (m4 : Mem 64),
      st4.Wf → stP.Extends st4 → VkAlgRatInArena st4 cLo → VkAlgRatInArena st4 cHi →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st4 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
       VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m4 →
      wp Γ Q X kNext m4) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
         (Arg.var (outPtr + 32#64), Arg.var (ratsPtr + 640#64), ()) fun _ =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 640#64)) (Arg.imm 32#64)) fun p1 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 640#64)) (Arg.imm 32#64)) fun p2 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 64)) fun p3 =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
         (Arg.var arenaPtr, Arg.var p1.fst, Arg.var p2.fst, Arg.imm 0, Arg.var p3.fst, ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 96)) fun p4 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var p4.fst, Arg.var (ratsPtr + 704#64), ()) fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 704#64)) (Arg.imm 32#64)) fun p5 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 704#64)) (Arg.imm 32#64)) fun p6 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 128)) fun p7 =>
          Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
            (Arg.var arenaPtr, Arg.var p5.fst, Arg.var p6.fst, Arg.imm 0, Arg.var p7.fst, ())
            fun rc2 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc2.fst) (Arg.imm 1))
            fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc2.fst, ())) kNext))
      mPost := by
  have hmPU := hmP; unfold VkCbLoopHeap at hmPU
  have hCO1 := vk_ct_ratSlot_open (fperm% hmPU : (VkAlgRatSlot (outPtr + 32#64) ⋆ _) mPost)
  have hCO2 := vk_ct_ratSlot_open (fperm% hCO1 : (VkAlgRatSlot (outPtr + 96#64) ⋆ _) mPost)
  have hCO2Hide : VkAlgHide _ := ⟨hCO2⟩; clear hmP hmPU hCO1 hCO2
  sym =>
  ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨rloP.num, _, fperm% hCO2Hide.val, fun mF hmF =>
      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rloP ⋆ _) mF)).1, ?_⟩
    intro m1 hm1; clear hCO2Hide
    have hLim1 := vk_ct_prefix16_to_limbs (fperm% hm1)
    have hLim1Hide : VkAlgHide _ := ⟨hLim1⟩; clear hm1 hLim1
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    have hO64 : outPtr + 32#64 + 32#64 = outPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
    rw [show (64 : BitVec 64) = 64#64 from rfl]
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInLoP.2.1) (hInB := hInLoP.2.1)
    · have hL := hLim1Hide.val; rw [hO64] at hL; exact fperm% hL
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rloP ⋆ _) mF)).2
      exact ⟨hR, hR⟩
    · intro st2 m2 hWf2 hExt2 hmE
      rw [← hO64] at hmE
      have sN := vkAlgNumAt_to_slot_sep (fperm% hmE : (VkAlgNumAt (outPtr + 32#64) _ ⋆ _) m2)
      have hC1 := vk_ct_ratSlot_close (fperm% sN :
        (VkAlgNumSlot (outPtr + 32#64) ⋆ VkAlgNumSlot (outPtr + 32#64 + 32#64) ⋆ _) m2)
      have hC2 := vk_ct_ratSlot_close (fperm% hC1 :
        (VkAlgNumSlot (outPtr + 96#64) ⋆ VkAlgNumSlot (outPtr + 96#64 + 32#64) ⋆ _) m2)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% hC2)
      have hPsi2 := vkAlgPoly1BufAt_extends hWfP hWf2 hExt2
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m2)
      exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExtP hExt2)
        (fun h => absurd h (by decide))
        (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi2))
    intro st2 cLoDen m2 hWf2 hExt2 hInCLoD hValCLoD hm2; clear hLim1Hide
    rw [← hO64] at hm2
    have hCLoDPos := vk_ct_pos_dbl (vkAlgNumInArena_extends hWfP hWf2 hExt2 hInLoP.2.1).1.2
      hInCLoD.2 hInLoP.2.2.1 hInLoP.2.2.2
      (by rw [(vkAlgNumInArena_extends hWfP hWf2 hExt2 hInLoP.2.1).2]; exact hValCLoD)
    let cLo : VkAlgRatModel := ⟨{ rloP.num with pad := 0 }, cLoDen⟩
    have hInCLo2 : VkAlgRatInArena st2 cLo :=
      ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWfP hWf2 hExt2 hInLoP.1).1,
       hInCLoD, hCLoDPos.1, hCLoDPos.2⟩
    have hC1 := vk_ct_ratAt_close (fperm% hm2 :
      (VkAlgNumAt (outPtr + 32#64) _ ⋆ VkAlgNumAt (outPtr + 32#64 + 32#64) cLoDen ⋆ _) m2)
    have hm2Hide : VkAlgHide _ := ⟨hC1⟩; clear hm2 hC1
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [show (96 : BitVec 64) = 96#64 from rfl]
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨rhiP.num, _, fperm% hm2Hide.val, fun mF hmF =>
      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) rhiP ⋆ _) mF)).1, ?_⟩
    intro m3 hm3; clear hm2Hide
    obtain ⟨hInHi2, _⟩ := vkAlgRatInArena_extends hWfP hWf2 hExt2 hInHiP
    have hm3Hide : VkAlgHide _ := ⟨hm3⟩; clear hm3
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    have hO128 : outPtr + 96#64 + 32#64 = outPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
    rw [show (128 : BitVec 64) = 128#64 from rfl]
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInHi2.2.1) (hInB := hInHi2.2.1)
    · have hL := hm3Hide.val; rw [hO128] at hL; exact fperm% hL
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) rhiP ⋆ _) mF)).2
      exact ⟨hR, hR⟩
    · intro st4 m4 hWf4 hExt4 hmE
      rw [← hO128] at hmE
      have sLo := vkAlgRatAt_to_slot_sep (fperm% hmE : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m4)
      have sHN := vkAlgNumAt_to_slot_sep (fperm% sLo : (VkAlgNumAt (outPtr + 96#64) _ ⋆ _) m4)
      have hC2 := vk_ct_ratSlot_close (fperm% sHN :
        (VkAlgNumSlot (outPtr + 96#64) ⋆ VkAlgNumSlot (outPtr + 96#64 + 32#64) ⋆ _) m4)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% hC2)
      have hPsi4 := vkAlgPoly1BufAt_extends hWfP hWf4 (vkAlgArenaExtends_trans hExt2 hExt4)
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m4)
      exact hQ 5#64 st4 m4 vkAlg_statusOk_5 hWf4
        (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtP hExt2) hExt4)
        (fun h => absurd h (by decide))
        (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi4))
    intro st4 cHiDen m4 hWf4 hExt4 hInCHiD hValCHiD hm4; clear hm3Hide
    rw [← hO128] at hm4
    have hCHiDPos := vk_ct_pos_dbl (vkAlgNumInArena_extends hWf2 hWf4 hExt4 hInHi2.2.1).1.2
      hInCHiD.2 hInHi2.2.2.1 hInHi2.2.2.2
      (by rw [(vkAlgNumInArena_extends hWf2 hWf4 hExt4 hInHi2.2.1).2]; exact hValCHiD)
    let cHi : VkAlgRatModel := ⟨{ rhiP.num with pad := 0 }, cHiDen⟩
    have hInCHi4 : VkAlgRatInArena st4 cHi :=
      ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf2 hWf4 hExt4 hInHi2.1).1,
       hInCHiD, hCHiDPos.1, hCHiDPos.2⟩
    obtain ⟨hInCLo4, _⟩ := vkAlgRatInArena_extends hWf2 hWf4 hExt4 hInCLo2
    have hC2 := vk_ct_ratAt_close (fperm% hm4 :
      (VkAlgNumAt (outPtr + 96#64) _ ⋆ VkAlgNumAt (outPtr + 96#64 + 32#64) cHiDen ⋆ _) m4)
    have hRloS := vkAlgRatAt_to_slot_sep
      (fperm% hC2 : (VkAlgRatAt (ratsPtr + 640#64) rloP ⋆ _) m4)
    have hRhiS := vkAlgRatAt_to_slot_sep
      (fperm% hRloS : (VkAlgRatAt (ratsPtr + 704#64) rhiP ⋆ _) m4)
    exact hCont st4 cLo cHi m4 hWf4 (vkAlgArenaExtends_trans hExt2 hExt4) hInCLo4 hInCHi4
      (fperm% hRhiS)

private theorem vk_cb_mul3_wp {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr : BitVec 64}
    {outCap : Nat} {st stP st4 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi : VkAlgRatModel}
    {mR m4 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {kNext : Expr Val Cont [i64]} {hc1 hc2 hc3 : _}
    (hRm : R mR) (hWfP : stP.Wf) (hWf4 : st4.Wf)
    (hExt04 : st.Extends st4) (hExtP4 : stP.Extends st4)
    (hInCLo4 : VkAlgRatInArena st4 cLo) (hInCHi4 : VkAlgRatInArena st4 cHi)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hm4 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st4 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
      VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
      VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m4)
    (hCont : ∀ (st7 : VkAlgArenaState) (t12 t13 t14 : VkAlgNumModel) (m7 : Mem 64),
      st7.Wf → st4.Extends st7 → VkAlgNumInArena st7 t12 → 0 < t12.len → t12.neg = 0 →
      VkAlgNumInArena st7 t13 → VkAlgNumInArena st7 t14 →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
       VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
       VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
       VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m7 →
      wp Γ Q X kNext m7) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
         (Arg.var arenaPtr, Arg.var (outPtr + 64#64), Arg.var (outPtr + 64#64),
          Arg.var (tmpPtr + 384#64), ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 32#64)) fun p1 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 32#64)) fun p2 =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 13)) fun p3 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p3.fst) (Arg.imm 32#64)) fun p4 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p4.fst)) fun p5 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
            (Arg.var arenaPtr, Arg.var p1.fst, Arg.var p2.fst, Arg.var p5.fst, ()) fun rc2 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc2.fst) (Arg.imm 1))
            fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc2.fst, ()))
              (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 96#64)) fun p6 =>
               Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 96#64)) fun p7 =>
               Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 14)) fun p8 =>
               Expr.let_ (op2 (OpCode.mul i64) (Arg.var p8.fst) (Arg.imm 32#64)) fun p9 =>
               Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p9.fst)) fun p10 =>
               Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
                 (Arg.var arenaPtr, Arg.var p6.fst, Arg.var p7.fst, Arg.var p10.fst, ()) fun rc3 =>
               Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var rc3.fst) (Arg.imm 1))
                 fun c3 => Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.var rc3.fst, ())) kNext)))
      m4 := by
  have hO64 : outPtr + 32#64 + 32#64 = outPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
  sym =>
  ftactic =>
    apply vk_ct_call_mul_ret (hMul := hMul) (hInA := hInCLo4.2.1) (hInB := hInCLo4.2.1)
    · exact fperm% hm4Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) mF)).2
      rw [hO64] at hR; exact ⟨hR, hR⟩
    · intro st5 m5 hWf5 hExt5 hmE
      have sLo := vkAlgRatAt_to_slot_sep (fperm% hmE : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m5)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m5)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have hPsi5 := vkAlgPoly1BufAt_extends hWfP hWf5 (vkAlgArenaExtends_trans hExtP4 hExt5)
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m5)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hPsi5 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m5)
      exact hQ 5#64 st5 m5 vkAlg_statusOk_5 hWf5 (vkAlgArenaExtends_trans hExt04 hExt5)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st5 t12 m5 hWf5 hExt5 hInT12 hValT12 hm5; clear hm4Hide
    obtain ⟨hInCLo5, _⟩ := vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInCLo4
    have hm5Hide : VkAlgHide _ := ⟨hm5⟩; clear hm5
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show tmpPtr + 13#64 * 32#64 = tmpPtr + 416#64 by rfl]
    apply vk_ct_call_mul_ret (hMul := hMul) (hInA := hInCLo5.1) (hInB := hInCLo5.1)
    · exact fperm% hm5Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) mF)).1
      exact ⟨hR, hR⟩
    · intro st6 m6 hWf6 hExt6 hmE
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m6)
      have sLo := vkAlgRatAt_to_slot_sep (fperm% s12 : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m6)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m6)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m6)
      exact hQ 5#64 st6 m6 vkAlg_statusOk_5 hWf6
        (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt04 hExt5) hExt6)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st6 t13 m6 hWf6 hExt6 hInT13 _ hm6; clear hm5Hide
    obtain ⟨hInCHi6, _⟩ := vkAlgRatInArena_extends hWf4 hWf6
      (vkAlgArenaExtends_trans hExt5 hExt6) hInCHi4
    have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6
  fsteps_nogrp; ftactic =>
    (try dsimp only); try rw [show tmpPtr + 14#64 * 32#64 = tmpPtr + 448#64 by rfl]
    apply vk_ct_call_mul_ret (hMul := hMul) (hInA := hInCHi6.1) (hInB := hInCHi6.1)
    · exact fperm% hm6Hide.val
    · intro mF hmF
      have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) mF)).1
      exact ⟨hR, hR⟩
    · intro st7 m7 hWf7 hExt7 hmE
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m7)
      have s13 := vkAlgNumAt_to_slot_sep
        (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m7)
      have sLo := vkAlgRatAt_to_slot_sep (fperm% s13 : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m7)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m7)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m7)
      exact hQ 5#64 st7 m7 vkAlg_statusOk_5 hWf7
        (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans
          (vkAlgArenaExtends_trans hExt04 hExt5) hExt6) hExt7)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st7 t14 m7 hWf7 hExt7 hInT14 _ hm7; clear hm6Hide
    have hExt57 := vkAlgArenaExtends_trans hExt6 hExt7
    have hT12Pos := vk_ct_pos_mul (vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInCLo4.2.1).1.2
      (vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInCLo4.2.1).1.2 hInT12.2
      hInCLo4.2.2.1 hInCLo4.2.2.2 hInCLo4.2.2.1 hInCLo4.2.2.2
      (by rw [(vkAlgNumInArena_extends hWf4 hWf5 hExt5 hInCLo4.2.1).2]; exact hValT12)
    exact hCont st7 t12 t13 t14 m7 hWf7 (vkAlgArenaExtends_trans hExt5 hExt57)
      (vkAlgNumInArena_extends hWf5 hWf7 hExt57 hInT12).1 hT12Pos.1 hT12Pos.2
      (vkAlgNumInArena_extends hWf6 hWf7 hExt7 hInT13).1 hInT14 (fperm% hm7)

private theorem vk_cb_s2_lo_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr maxPtr : BitVec 64}
    {outCap : Nat} {st stP st7 : VkAlgArenaState}
    {psi : List VkAlgNumModel} {cLo cHi : VkAlgRatModel}
    {t12 t13 t14 : VkAlgNumModel} {mR m7 : Mem 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {kNext : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hRm : R mR) (hWf7 : st7.Wf) (hExt07 : st.Extends st7)
    (hInT12_7 : VkAlgNumInArena st7 t12) (hT12Len : 0 < t12.len) (hT12Neg : t12.neg = 0)
    (hInT13_7 : VkAlgNumInArena st7 t13) (hInT14 : VkAlgNumInArena st7 t14)
    (hMaxP : maxPtr = tmpPtr + 416#64 ∨ maxPtr = tmpPtr + 448#64)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ cLo' cHi' sLo' sHi',
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo' cHi' sLo' sHi' ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ R) m') →
      Q (rc, ()) m')
    (hm7 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
      VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
      VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
      VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
      VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatSlot (ratsPtr + 832#64) ⋆
      VkAlgRatSlot (ratsPtr + 896#64) ⋆ VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m7)
    (hCont : ∀ (st8 : VkAlgArenaState) (s2Lo : VkAlgRatModel) (m9 : Mem 64),
      st8.Wf → st7.Extends st8 → VkAlgRatInArena st8 s2Lo →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st8 ⋆ VkAlgWordSlots tmpPtr 48 ⋆
       VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
       VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
       VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
       VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
       VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
       VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
       VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
       VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
       VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) m9 →
      wp Γ Q X (kNext (1#64, ())) m9) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
         (Arg.var arenaPtr, Arg.var (tmpPtr + 384#64), Arg.var maxPtr, Arg.imm 1,
          Arg.var (ratsPtr + 832#64), ()) fun rc =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
         (Expr.let_ (op2 (OpCode.add i64) (Arg.var (ratsPtr + 832#64)) (Arg.imm 32#64)) fun p1 =>
          Expr.let_ (op1 (OpCode.sext 32 64) (Arg.imm 12)) fun p2 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p2.fst) (Arg.imm 32#64)) fun p3 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var tmpPtr) (Arg.var p3.fst)) fun p4 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
            (Arg.var p1.fst, Arg.var p4.fst, ()) fun _ => kNext rc)) m7 := by
  have hS2LoOp := vk_ct_ratSlot_open (fperm% hm7 : (VkAlgRatSlot (ratsPtr + 832#64) ⋆ _) m7)
  have hS2HiOp := vk_ct_ratSlot_open (fperm% hS2LoOp : (VkAlgRatSlot (ratsPtr + 896#64) ⋆ _) m7)
  let maxM : VkAlgNumModel := if maxPtr = tmpPtr + 416#64 then t13 else t14
  have hInMax : VkAlgNumInArena st7 maxM := by
    dsimp [maxM]; split
    · exact hInT13_7
    · exact hInT14
  have hS2OpHide : VkAlgHide _ := ⟨hS2HiOp⟩; clear hm7 hS2LoOp hS2HiOp
  sym =>
  ftactic =>
    apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInT12_7) (hInB := hInMax)
    · exact fperm% hS2OpHide.val
    · intro mF hmF
      refine ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
      rcases hMaxP with rfl | rfl
      · simp only [maxM, ↓reduceIte]
        exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF)
      · have hNe : tmpPtr + 448#64 ≠ tmpPtr + 416#64 := fun h => by
          have : (448#64 : BitVec 64) = 416#64 := by
            have := congrArg (fun x => x - tmpPtr) h; simp at this
          exact absurd this (by decide)
        simp only [maxM, hNe, ↓reduceIte]
        exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF)
    · intro st8 m8 hWf8 hExt8 hmE
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmE : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m8)
      have s13 := vkAlgNumAt_to_slot_sep
        (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m8)
      have s14 := vkAlgNumAt_to_slot_sep
        (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m8)
      have cL := vk_ct_ratSlot_close (fperm% s14 :
        (VkAlgNumSlot (ratsPtr + 832#64) ⋆ VkAlgNumSlot (ratsPtr + 832#64 + 32#64) ⋆ _) m8)
      have cH := vk_ct_ratSlot_close (fperm% cL :
        (VkAlgNumSlot (ratsPtr + 896#64) ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆ _) m8)
      have sLo := vkAlgRatAt_to_slot_sep (fperm% cH : (VkAlgRatAt (outPtr + 32#64) cLo ⋆ _) m8)
      have sHi := vkAlgRatAt_to_slot_sep (fperm% sLo : (VkAlgRatAt (outPtr + 96#64) cHi ⋆ _) m8)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% sHi)
      have sPsi := vkAlgPoly1BufAt_to_slot_sep
        (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m8)
      exact hQ 5#64 st8 m8 vkAlg_statusOk_5 hWf8 (vkAlgArenaExtends_trans hExt07 hExt8)
        (fun h => absurd h (by decide)) (fun _ =>
          fperm% (vkAlg_sep_eq_to_pred hRm
            (fperm% (vk_cb_join_rats48 (fperm% (vk_cb_join_frame_slot (fperm% sPsi)))))))
    intro st8 s2LoN m8 hWf8 hExt8 hInS2LoN _ hm8; clear hS2OpHide
    have hm8Hide : VkAlgHide _ := ⟨hm8⟩; clear hm8
  fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
    refine ⟨t12, _, fperm% hm8Hide.val, fun mF hmF =>
      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF), ?_⟩
    intro m9 hm9; clear hm8Hide
    let s2Lo : VkAlgRatModel := ⟨s2LoN, { t12 with pad := 0 }⟩
    have hInS2Lo8 : VkAlgRatInArena st8 s2Lo :=
      ⟨hInS2LoN, vkAlgNumInArena_zeroPad
        (vkAlgNumInArena_extends hWf7 hWf8 hExt8 hInT12_7).1, hT12Len, hT12Neg⟩
    have hCLoS2 := vk_ct_ratAt_close (fperm% hm9 :
      (VkAlgNumAt (ratsPtr + 832#64) s2LoN ⋆
       VkAlgNumAt (ratsPtr + 832#64 + 32#64) { t12 with pad := 0 } ⋆ _) m9)
    exact hCont st8 s2Lo m9 hWf8 hExt8 hInS2Lo8 (fperm% hCLoS2)

public theorem brep_vkalg_cyclo_bracket_frame_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hCmp : Γ.Has "brep_vkalg_bi_cmp" brepVkAlgBiCmpSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hSqrt : Γ.Has "brep_vkalg_bisect_sqrt_bound" brepVkAlgBisectSqrtBoundSpec) :
    ∀ xs m Q X, brepVkAlgCycloBracketFrameSpec xs m Q X →
      Func.wp Γ brep_vkalg_cyclo_bracket_frame.body xs m Q X := by
  dsimp [brep_vkalg_cyclo_bracket_frame]
  rintro ⟨arenaPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, outCap, st, psi, R, hm0, hRoR, hQ⟩
  unfold Func.wp brep_vkalg_cyclo_bracket_frame_body
  have hWf := vk_ct_wf_of_prefix16 (fperm% hm0)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufAt outPtr outCPtr outCap st psi ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hSRoR := hRoR mR hRm
  obtain ⟨_, hLdALen0, hLdACap0, _⟩ := vk_ct_arena_hdr_lds (fperm% hmEq0)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => by
      have sP := vkAlgPoly1BufAt_to_slot_sep (fperm% hm0 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m)
      unfold VkAlgCycloFrameSlot; exact fperm% sP)
  have hmHide0 : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0
  sym =>
  ftactic => apply vkAlg_wp_load64 hLdALen0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdACap0
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic =>
    have hFit : 2 ≤ st.cap - st.len :=
      vkAlg_bv64_fit_of_not_ult hWf (need := 2) (by decide) (by assumption)
    obtain ⟨hWf1, hExt1, hInLo0, hInHi0, hLdLP0, okL0, hLdLP1, okL1, okALen, hmSt1⟩ :=
      vk_ct_push_1_2 hFit (fperm% hmHide0.val)
    have hmSt1P := vkAlgPoly1BufAt_extends hWf hWf1 hExt1
      (fperm% hmSt1 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) _)
    have hSp1 := vk_cb_split_slots (fperm% hmSt1P)
    clear hmSt1 hmSt1P hmHide0
    apply vkAlg_wp_load64 hLdLP0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm okL0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdLP1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm okL1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64 okALen
  fsteps_nogrp; ftactic =>
    apply vk_cb_with_mem hSp1; intro m3 hm3; clear hSp1 okL0 okL1 okALen hLdLP0 hLdLP1
    have hLdRats := vk_ct_scr_rats_ld
      (vkAlgScratchHdrRoAt_lift (fperm% hm3 : (_ ⋆ Eq mR) m3) hSRoR)
    have hO1 := vk_ct_ratSlot_open (fperm% hm3 : (VkAlgRatSlot (ratsPtr + 640#64) ⋆ _) m3)
    have hO2 := vk_ct_ratSlot_open (fperm% hO1 : (VkAlgRatSlot (ratsPtr + 704#64) ⋆ _) m3)
    have hB0Lt : st.len + 1 < 2 ^ 64 := by
      have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
    have hB01 : BitVec.ofNat 64 st.len + 1#64 = BitVec.ofNat 64 (st.len + 1) :=
      BitVec.eq_of_toNat_eq (by
        rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
          vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat hB0Lt])
    obtain ⟨o0, o1, o2, o3, _, _, _, hM4⟩ := vkAlgNumSlot_store_steps ⟨st.len + 1, 1, 1, 0⟩
      hB0Lt (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (fperm% hO2 : (VkAlgNumSlot (ratsPtr + 640#64) ⋆ _) m3)
    rw [← hB01] at o1 o2 o3 hM4
    clear hm3 hO1 hO2
    apply vkAlg_wp_load64 hLdRats
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdRats
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdRats
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    rw [show ratsPtr + 10#64 * 64 = ratsPtr + 640#64 by rfl,
      show ratsPtr + 11#64 * 64 = ratsPtr + 704#64 by rfl,
      show ratsPtr + 12#64 * 64 = ratsPtr + 768#64 by rfl]
    apply vkAlg_wp_store64 o0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o1
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o3
  fsteps_nogrp; ftactic =>
    apply vk_cb_with_mem hM4; intro m4 hm4; clear hM4 o0 o1 o2 o3
    obtain ⟨o4, o5, o6, o7, _, _, _, hM8⟩ := vkAlgNumSlot_store_steps ⟨st.len, 1, 0, 0⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (fperm% hm4 : (VkAlgNumSlot (ratsPtr + 640#64 + 32#64) ⋆ _) m4)
    have hA40 : ratsPtr + 640#64 + 32#64 + 8#64 = ratsPtr + 640#64 + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    have hA48 : ratsPtr + 640#64 + 32#64 + 16#64 = ratsPtr + 640#64 + 48#64 := by
      rw [BitVec.add_assoc]; rfl
    have hA56 : ratsPtr + 640#64 + 32#64 + 24#64 = ratsPtr + 640#64 + 56#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hA40] at o5 o6 o7 hM8; rw [hA48] at o6 o7 hM8; rw [hA56] at o7 hM8
    clear hm4; apply vkAlg_wp_store64 o4
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o5
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o6
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o7
  fsteps_nogrp; ftactic =>
    apply vk_cb_with_mem hM8; intro m8 hm8; clear hM8 o4 o5 o6 o7 hA40 hA48 hA56
    obtain ⟨o8, o9, o10, o11, _, _, _, hM12⟩ := vkAlgNumSlot_store_steps ⟨st.len + 1, 1, 0, 0⟩
      hB0Lt (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (fperm% hm8 : (VkAlgNumSlot (ratsPtr + 704#64) ⋆ _) m8)
    rw [← hB01] at o9 o10 o11 hM12
    clear hm8; apply vkAlg_wp_store64 o8
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o9
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o10
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o11
  fsteps_nogrp; ftactic =>
    apply vk_cb_with_mem hM12; intro m12 hm12; clear hM12 o8 o9 o10 o11
    obtain ⟨o12, o13, o14, o15, _, _, _, hM16⟩ := vkAlgNumSlot_store_steps ⟨st.len, 1, 0, 0⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (fperm% hm12 : (VkAlgNumSlot (ratsPtr + 704#64 + 32#64) ⋆ _) m12)
    have hB40 : ratsPtr + 704#64 + 32#64 + 8#64 = ratsPtr + 704#64 + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    have hB48 : ratsPtr + 704#64 + 32#64 + 16#64 = ratsPtr + 704#64 + 48#64 := by
      rw [BitVec.add_assoc]; rfl
    have hB56 : ratsPtr + 704#64 + 32#64 + 24#64 = ratsPtr + 704#64 + 56#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hB40] at o13 o14 o15 hM16; rw [hB48] at o14 o15 hM16; rw [hB56] at o15 hM16
    clear hm12; apply vkAlg_wp_store64 o12
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o13
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o14
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o15
  fsteps_nogrp; ftactic =>
    apply vk_cb_with_mem hM16; intro m16 hm16; clear hM16 o12 o13 o14 o15
    have hC1 := vk_ct_ratAt_close (fperm% hm16 :
      (VkAlgNumAt (ratsPtr + 640#64) _ ⋆ VkAlgNumAt (ratsPtr + 640#64 + 32#64) _ ⋆ _) m16)
    have hC2 := vk_ct_ratAt_close (fperm% hC1 :
      (VkAlgNumAt (ratsPtr + 704#64) _ ⋆ VkAlgNumAt (ratsPtr + 704#64 + 32#64) _ ⋆ _) m16)
    let st1 : VkAlgArenaState := ⟨(st.limbs.set st.len 1).set (st.len + 1) 2, st.len + 2, st.cap⟩
    have hmInitH : VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
        outCap st1 psi ⟨⟨st.len + 1, 1, 1, 0⟩, ⟨st.len, 1, 0, 0⟩⟩
        ⟨⟨st.len + 1, 1, 0, 0⟩, ⟨st.len, 1, 0, 0⟩⟩ mR m16 := by
      unfold VkCbLoopHeap; exact fperm% hC2
    have hmInitHide : VkAlgHide _ := ⟨hmInitH⟩
    clear hm16 hC1 hC2 hmInitH
    apply wp_join_group (ts := [i64]) (P := fun (_step, ()) mPost =>
      ∃ (stP : VkAlgArenaState) (rloP rhiP : VkAlgRatModel),
        stP.Wf ∧ st.Extends stP ∧ VkAlgRatInArena stP rloP ∧ VkAlgRatInArena stP rhiP ∧
        VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
          outCap stP psi rloP rhiP mR mPost)
    · rintro _Jp ⟨_step, ⟨⟩⟩ mPost ⟨stP, rloP, rhiP, hWfP, hExtP, hInLoP, hInHiP, hmP⟩
      sym =>
      fsteps_nogrp; ftactic =>
        (try dsimp only); rw [show (32 : BitVec 64) = 32#64 from rfl]
        apply vk_cb_cos_wp hCopy hAdd hRm hWfP hExtP hInLoP hInHiP hQ hmP
        intro st4 cLo cHi m4 hWf4 hExtP4 hInCLo4 hInCHi4 hm4
        have hLdTmp4 : loadVal m4 i64 (arenaPtr + 24#64) = some tmpPtr := by
          obtain ⟨_, hmAr4⟩ := vkAlgArenaLimbsAt_open
            (fperm% hm4 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st4 ⋆ _) m4)
          simpa using loadVal_array64 (i := 3) (by simp)
            (fperm% hmAr4 : (array64 arenaPtr _ ⋆ _) m4)
        have hLdRats4 := vk_ct_scr_rats_ld
          (vkAlgScratchHdrRoAt_lift (fperm% hm4 : (_ ⋆ Eq mR) m4) hSRoR)
        have hExt04 := vkAlgArenaExtends_trans hExtP hExtP4
        have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdTmp4
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdRats4
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdRats4
      fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [show (64 : BitVec 64) = 64#64 from rfl,
          show (96 : BitVec 64) = 96#64 from rfl,
          show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl,
          show ratsPtr + 13#64 * 64#64 = ratsPtr + 832#64 by rfl,
          show ratsPtr + 14#64 * 64#64 = ratsPtr + 896#64 by rfl]
        apply vk_cb_mul3_wp hMul hRm hWfP hWf4 hExt04 hExtP4 hInCLo4 hInCHi4 hQ hm4Hide.val
        intro st7 t12 t13 t14 m7 hWf7 hExt47 hInT12_7 hT12Len hT12Neg hInT13_7 hInT14 hm7
        have hExt07 := vkAlgArenaExtends_trans hExt04 hExt47
        have hLdLP7 : loadVal m7 i64 arenaPtr = some limbsPtr := by
          obtain ⟨_, hmAr7⟩ := vkAlgArenaLimbsAt_open
            (fperm% hm7 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ _) m7)
          simpa using loadVal_array64 (i := 0) (by simp)
            (fperm% hmAr7 : (array64 arenaPtr _ ⋆ _) m7)
        have hm7Hide : VkAlgHide _ := ⟨hm7⟩; clear hm7
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdLP7
      fsteps_nogrp; ftactic =>
        (try dsimp only)
        try rw [show tmpPtr + 13#64 * 32#64 = tmpPtr + 416#64 by rfl]
        try rw [show tmpPtr + 14#64 * 32#64 = tmpPtr + 448#64 by rfl]
        apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, brepVkAlgBiCmpSpec]
        obtain ⟨_, hmAr7⟩ := vkAlgArenaLimbsAt_open
          (fperm% hm7Hide.val : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st7 ⋆ _) m7)
        have hLim7Lt : st7.limbs.length < 2 ^ 60 := by
          have := hWf7.2.2.1; have := hWf7.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
        refine ⟨st7.limbs, t13, t14,
          vkAlgU64ArrayAt_to_ro hLim7Lt
            (fperm% hmAr7 : (VkAlgU64ArrayAt limbsPtr st7.limbs ⋆ _) m7),
          vkAlgNumAt_to_ro (fperm% hm7Hide.val : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m7),
          vkAlgNumAt_to_ro (fperm% hm7Hide.val : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m7),
          hInT13_7.2, hInT14.2, ?_⟩
        clear hmAr7
        apply wp_join_group (ts := [i64]) (P := fun (maxPtr, ()) mA =>
          mA = m7 ∧ (maxPtr = tmpPtr + 416#64 ∨ maxPtr = tmpPtr + 448#64))
        · rintro _Jmx ⟨maxPtr, ⟨⟩⟩ mA ⟨hMA, hMaxP⟩; subst mA
          sym =>
          ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (minPtr, ()) mB =>
              mB = m7 ∧ (minPtr = tmpPtr + 416#64 ∨ minPtr = tmpPtr + 448#64))
            · rintro _Jmn ⟨minPtr, ⟨⟩⟩ mB ⟨hMB, hMinP⟩; subst mB
              sym =>
              fsteps_nogrp; ftactic =>
                (try dsimp only)
                try rw [show tmpPtr + 12#64 * 32#64 = tmpPtr + 384#64 by rfl]
                apply vk_cb_s2_lo_wp hCopy hAdd hRm hWf7 hExt07 hInT12_7 hT12Len hT12Neg
                  hInT13_7 hInT14 hMaxP hQ hm7Hide.val
                intro st8 s2Lo m9 hWf8 hExt8 hInS2Lo8 hm9
                apply wp_join_group (ts := [i64]) (P := fun (_rcS, ()) mS =>
                  ∃ (stS : VkAlgArenaState) (s2HiN : VkAlgNumModel),
                    stS.Wf ∧ st8.Extends stS ∧ VkAlgNumInArena stS s2HiN ∧
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stS ⋆ VkAlgWordSlots tmpPtr 48 ⋆
                     VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumAt (tmpPtr + 416#64) t13 ⋆
                     VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
                     VkAlgPoly1BufAt outPtr outCPtr outCap stP psi ⋆
                     VkAlgRatAt (outPtr + 32#64) cLo ⋆ VkAlgRatAt (outPtr + 96#64) cHi ⋆
                     VkAlgRatSlot (outPtr + 160#64) ⋆ VkAlgRatSlot (outPtr + 224#64) ⋆
                     VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
                     VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
                     VkAlgRatSlot (ratsPtr + 640#64) ⋆ VkAlgRatSlot (ratsPtr + 704#64) ⋆
                     VkAlgRatSlot (ratsPtr + 768#64) ⋆ VkAlgRatAt (ratsPtr + 832#64) s2Lo ⋆
                     VkAlgNumAt (ratsPtr + 896#64) s2HiN ⋆ VkAlgNumSlot (ratsPtr + 896#64 + 32#64) ⋆
                     VkAlgWordSlots (ratsPtr + 960#64) 8 ⋆ Eq mR) mS)
                · rintro _Js ⟨_rcS, ⟨⟩⟩ mS ⟨stS, s2HiN, hWfS, hExtS, hInS2HiN, hmS⟩
                  exact vk_cb_tail_sin_wp hCopy hSqrt hRm hSRoR hWfP hWf4 hWf7 hWf8 hWfS hExt07
                    hExtP4 hExt47 hExt8 hExtS hInCLo4 hInCHi4 hInT12_7 hT12Len hT12Neg hInS2Lo8
                    hInS2HiN hQ hmS
                intro Js hJs
                exact vk_cb_s2_if_wp hCopy hAdd hRm hWf7 hWf8 hExt07 hExt8 hInT12_7 hInT13_7
                  hInT14 hMinP hQ (fun x mS h => by rw [wp_jump]; exact hJs (x, ()) mS h) hm9
            intro Jmn hJmn
          fsteps_nogrp
          · ftactic => exact ⟨rfl, Or.inl rfl⟩
          · ftactic => exact ⟨rfl, Or.inr rfl⟩
        intro Jmx hJmx
        sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, Or.inl rfl⟩
        · ftactic => exact ⟨rfl, Or.inr rfl⟩
    intro Jp hJp
    floop_inv
      (inv := fun (step, ()) ml => step.toNat ≤ 20 ∧
        ∃ (stL : VkAlgArenaState) (rlo rhi : VkAlgRatModel),
          stL.Wf ∧ st.Extends stL ∧ VkAlgRatInArena stL rlo ∧ VkAlgRatInArena stL rhi ∧
          VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
            outCap stL psi rlo rhi mR ml)
      (μ := fun (step, ()) => 20 - step.toNat)
    · fjump; exact ⟨Nat.zero_le _, st1, _, _, hWf1, hExt1, hInLo0, hInHi0, hmInitHide.val⟩
    rename_i ml ihL hStLe stL rlo rhi hWfL hExtL hInLoL hInHiL hmL
    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_nogrp
  · ftactic =>
      have hStLt : step.toNat < 20 := by have : BitVec.toNat (20 : BitVec 64) = 20 := rfl; omega
      have hSt1 : (step + 1).toNat = step.toNat + 1 := by
        change (step + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := step) (by omega)
      have hmLU := hmLHide.val; unfold VkCbLoopHeap at hmLU
      have hMidOp := vk_ct_ratSlot_open (fperm% hmLU : (VkAlgRatSlot (ratsPtr + 768#64) ⋆ _) ml)
      have hLimL := vk_ct_prefix16_to_limbs (fperm% hMidOp)
      clear hmLU hMidOp hmLHide
      apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInLoL.1) (hInB := hInHiL.1)
      · exact fperm% hLimL
      · intro mF hmF
        exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) mF)).1,
          (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 704#64) rhi ⋆ _) mF)).1⟩
      · intro st2 m2 hWf2 hExt2 hmE
        have cM := vk_ct_ratSlot_close (fperm% hmE :
          (VkAlgNumSlot (ratsPtr + 768#64) ⋆ VkAlgNumSlot (ratsPtr + 768#64 + 32#64) ⋆ _) m2)
        have hP16 := vk_ct_limbs_to_prefix16 (fperm% cM)
        have hPsi2 := vkAlgPoly1BufAt_extends hWfL hWf2 hExt2
          (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m2)
        exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExtL hExt2)
          (fun h => absurd h (by decide))
          (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi2))
      intro st2 midN m2 hWf2 hExt2 hInMidN _ hm2; clear hLimL
      have hInLoD2 := (vkAlgNumInArena_extends hWfL hWf2 hExt2 hInLoL.2.1).1
      have hm2Hide : VkAlgHide _ := ⟨hm2⟩; clear hm2
    fsteps_nogrp; ftactic =>
      apply vk_ct_call_add_ret (hAdd := hAdd) (hInA := hInLoD2) (hInB := hInLoD2)
      · exact fperm% hm2Hide.val
      · intro mF hmF
        have hR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) mF)).2
        exact ⟨hR, hR⟩
      · intro st3 m3 hWf3 hExt3 hmE
        have sMN := vkAlgNumAt_to_slot_sep
          (fperm% hmE : (VkAlgNumAt (ratsPtr + 768#64) midN ⋆ _) m3)
        have cM := vk_ct_ratSlot_close (fperm% sMN :
          (VkAlgNumSlot (ratsPtr + 768#64) ⋆ VkAlgNumSlot (ratsPtr + 768#64 + 32#64) ⋆ _) m3)
        have hP16 := vk_ct_limbs_to_prefix16 (fperm% cM)
        have hPsi3 := vkAlgPoly1BufAt_extends hWfL hWf3 (vkAlgArenaExtends_trans hExt2 hExt3)
          (fperm% hP16 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m3)
        exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3
          (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtL hExt2) hExt3)
          (fun h => absurd h (by decide))
          (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hPsi3))
      intro st3 midD m3 hWf3 hExt3 hInMidD hValMidD hm3; clear hm2Hide
      have hMidDPos := vk_ct_pos_dbl (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInLoD2).1.2
        hInMidD.2 hInLoL.2.2.1 hInLoL.2.2.2
        (by rw [(vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInLoD2).2]; exact hValMidD)
      let rmid : VkAlgRatModel := ⟨midN, midD⟩
      have hExtL3 := vkAlgArenaExtends_trans hExt2 hExt3
      have hExt03 := vkAlgArenaExtends_trans hExtL hExtL3
      have hInMid3 : VkAlgRatInArena st3 rmid :=
        ⟨(vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInMidN).1, hInMidD, hMidDPos.1, hMidDPos.2⟩
      obtain ⟨hInLo3, _⟩ := vkAlgRatInArena_extends hWfL hWf3 hExtL3 hInLoL
      obtain ⟨hInHi3, _⟩ := vkAlgRatInArena_extends hWfL hWf3 hExtL3 hInHiL
      have hMidC := vk_ct_ratAt_close (fperm% hm3 :
        (VkAlgNumAt (ratsPtr + 768#64) midN ⋆ VkAlgNumAt (ratsPtr + 768#64 + 32#64) midD ⋆ _) m3)
      have hP16 := vk_ct_limbs_to_prefix16 (fperm% hMidC)
      have hP12 := vkAlg_prefix16_open12 (fperm% hP16)
      have hPsi3 := vkAlgPoly1BufAt_extends hWfL hWf3 hExtL3
        (fperm% hP12 : (VkAlgPoly1BufAt outPtr _ _ _ _ ⋆ _) m3)
      have hm3Hide : VkAlgHide _ := ⟨hPsi3⟩; clear hm3 hMidC hP16 hP12 hPsi3
    fsteps_nogrp; ftactic =>
      rename_i upPtr _bsU _hAlU _hBsU _mAllU _hAllU doneU hDoneU mU hEqU
      have hmU := vk_ct_stack8_of_eq_bytes0 hm3Hide.val hEqU; clear hEqU _hAllU hm3Hide
      apply vk_ct_call_sturm_buf_ret (hSturm := hSturm) (hInA := hInMid3) (hInB := hInHi3)
      · exact fperm% hmU
      · exact fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
      · intro rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hmE
        exact vk_ct_stack8_exit (fperm% hmE : (cell64 upPtr _ ⋆ _) m4) fun m4' hm4' => by
          have sM := vkAlgRatAt_to_slot_sep
            (fperm% hm4' : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m4')
          have hP16 := vkAlg_prefix16_close12 (fperm% sM)
          exact hQ rc4 st4 m4' hRc4 hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
            (fun h => absurd h hNe4)
            (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hP16))
      intro st4 upCnt m4 hWf4 hExt4 _ hm4; clear hmU
      obtain ⟨hInMid4, _⟩ := vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInMid3
      have hm4Hide : VkAlgHide _ := ⟨hm4⟩; clear hm4
    fsteps_nogrp; ftactic =>
      rename_i smPtr _bsS _hAlS _hBsS _mAllS _hAllS doneS hDoneS mS hEqS
      have hmS := vk_ct_stack8_of_eq_bytes0 hm4Hide.val hEqS; clear hEqS _hAllS hm4Hide
      apply vk_ct_call_eval_buf_ret (hEval := hEval) (hInX := hInMid4)
      · exact fperm% hmS
      · intro rc5 st5 m5 hRc5 hNe5 hWf5 hExt5 hmE
        exact vk_ct_stack8_exit (fperm% hmE : (cell64 smPtr _ ⋆ _) m5) fun m5' hm5' =>
          vk_ct_stack8_exit (fperm% hm5' : (cell64 upPtr _ ⋆ _) m5') fun m5'' hm5'' => by
            have sM := vkAlgRatAt_to_slot_sep
              (fperm% hm5'' : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m5'')
            have hP16 := vkAlg_prefix16_close12 (fperm% sM)
            exact hQ rc5 st5 m5'' hRc5 hWf5
              (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt03 hExt4) hExt5)
              (fun h => absurd h hNe5)
              (fun _ => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hP16))
      intro st5 smV m5 hWf5 hExt5 hm5; clear hmS
      have hExt35 := vkAlgArenaExtends_trans hExt4 hExt5
      have hExt05 := vkAlgArenaExtends_trans hExt03 hExt35
      obtain ⟨hInLo5, _⟩ := vkAlgRatInArena_extends hWf3 hWf5 hExt35 hInLo3
      obtain ⟨hInHi5, _⟩ := vkAlgRatInArena_extends hWf3 hWf5 hExt35 hInHi3
      obtain ⟨hInMid5, _⟩ := vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInMid4
      have hLdUp5 : loadVal m5 i64 upPtr = some (BitVec.ofNat 64 upCnt) :=
        loadVal_cell64 (fperm% hm5 : (cell64 upPtr _ ⋆ _) m5)
      have hLdSm5 : loadVal m5 i64 smPtr = some smV :=
        loadVal_cell64 (fperm% hm5 : (cell64 smPtr _ ⋆ _) m5)
      have hm5Hide : VkAlgHide _ := ⟨hm5⟩; clear hm5
    fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64]) (P := fun (_rcJ, ()) mJ =>
        ∃ (stJ : VkAlgArenaState) (rloJ rhiJ : VkAlgRatModel) (vSm vUp : BitVec 64),
          stJ.Wf ∧ st.Extends stJ ∧ VkAlgRatInArena stJ rloJ ∧ VkAlgRatInArena stJ rhiJ ∧
          (cell64 smPtr vSm ⋆ cell64 upPtr vUp ⋆
           VkCbLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
             outCap stJ psi rloJ rhiJ mR) mJ)
      · rintro _Jif ⟨_rcJ, ⟨⟩⟩ mJ ⟨stJ, rloJ, rhiJ, vSm, vUp, hWfJ, hExtJ, hInLoJ, hInHiJ, hmJ⟩
        sym =>
        fsteps_nogrp; ftactic =>
        exact vk_ct_stack8_exit (fperm% hmJ : (cell64 smPtr _ ⋆ _) mJ) fun mJ' hmJ' => by
          sym => fsteps_nogrp; ftactic =>
          exact vk_ct_stack8_exit (fperm% hmJ' : (cell64 upPtr _ ⋆ _) mJ') fun mJ'' hmJ'' => by
            sym =>
            fsteps_nogrp
            · ftactic => rw [hSt1]; omega
            · ftactic =>
              exact ⟨by rw [hSt1]; omega, stJ, rloJ, rhiJ, hWfJ, hExtJ, hInLoJ, hInHiJ,
                by exact fperm% hmJ''⟩
      intro _Jif2 hJif2
      apply vkAlg_wp_load64 hLdUp5
    fsteps_nogrp
    · ftactic =>
        exact vk_cb_loop_upd_wp hCopy hCopyRat hAdd hWf5 hExt05 hInHi5 hInMid5 hQ
          (fun stE mE hmE => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hmE))
          (fun st7 rhi7 m9 hWf7 hExt7 hInMid7 hInRhi7 hm9 => by
            rw [wp_jump]
            exact hJif2 _ _ ⟨st7, _, rhi7, smV, BitVec.ofNat 64 upCnt, hWf7, hExt7, hInMid7,
              hInRhi7, by unfold VkCbLoopHeap; exact fperm% hm9⟩)
          (fperm% hm5Hide.val)
    · ftactic => apply vkAlg_wp_load64 hLdSm5
      fsteps_nogrp
      · ftactic =>
          have sLo := vkAlgRatAt_to_slot_sep
            (fperm% hm5Hide.val : (VkAlgRatAt (ratsPtr + 640#64) rlo ⋆ _) m5)
          apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
          refine ⟨rmid, _, fperm% sLo, fun mF hmF =>
            vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF), ?_⟩
          intro m6 hm6; clear hm5Hide
          have sHi := vkAlgRatAt_to_slot_sep
            (fperm% hm6 : (VkAlgRatAt (ratsPtr + 704#64) rhi ⋆ _) m6)
          have hm6Hide : VkAlgHide _ := ⟨sHi⟩; clear hm6 sHi
        fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hCopyRat; dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]
          refine ⟨rmid, _, fperm% hm6Hide.val, fun mF hmF =>
            vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) mF), ?_⟩
          intro m7 hm7; clear hm6Hide
          have sM := vkAlgRatAt_to_slot_sep
            (fperm% hm7 : (VkAlgRatAt (ratsPtr + 768#64) rmid ⋆ _) m7)
          have hP16 := vkAlg_prefix16_close12 (fperm% sM)
          have hm7Hide : VkAlgHide _ := ⟨hP16⟩; clear hm7 sM hP16
        fsteps_nogrp; ftactic =>
          exact vk_ct_stack8_exit (fperm% hm7Hide.val : (cell64 smPtr _ ⋆ _) _) fun m7' hm7' => by
            sym => fsteps_nogrp; ftactic =>
            exact vk_ct_stack8_exit (fperm% hm7' : (cell64 upPtr _ ⋆ _) _) fun m7'' hm7'' => by
              sym => fsteps_nogrp; ftactic =>
              exact ⟨st5, _, _, hWf5, hExt05, vkAlgRatInArena_zeroPad hInMid5,
                vkAlgRatInArena_zeroPad hInMid5, by unfold VkCbLoopHeap; exact fperm% hm7''⟩
      · ftactic =>
          exact vk_cb_loop_upd_wp hCopy hCopyRat hAdd hWf5 hExt05 hInLo5 hInMid5 hQ
            (fun stE mE hmE => vk_cb_loop_heap_err hRm (by unfold VkCbLoopHeap; exact fperm% hmE))
            (fun st7 rlo7 m9 hWf7 hExt7 hInMid7 hInRlo7 hm9 => by
              rw [wp_jump]
              exact hJif2 _ _ ⟨st7, rlo7, _, smV, BitVec.ofNat 64 upCnt, hWf7, hExt7, hInRlo7,
                hInMid7, by unfold VkCbLoopHeap; exact fperm% hm9⟩)
            (fperm% hm5Hide.val)
  ftactic => exact ⟨stL, rlo, rhi, hWfL, hExtL, hInLoL, hInHiL, hmLHide.val⟩

#assert_std3 brep_vkalg_cyclo_bracket_frame_wp

end LeanQbe.T.Examples.BRep.Proofs
