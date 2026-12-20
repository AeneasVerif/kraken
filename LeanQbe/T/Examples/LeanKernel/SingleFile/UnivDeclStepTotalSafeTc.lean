/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety Transitions for `LkTcState` Cache Clearing & `LkTypeChecker` Lifecycle
(`SingleFile/UnivDeclStepTotalSafeTc`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` TC cache-clearing, env-version sync, `LkTypeChecker` alloc/free lifecycle, and the clean
`SfTcCoreTotalSafe` deep-engine boundary over `lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv`:

1. **Cache Clearing & Env-Version Sync:**
   - `sfSafeExprMap_clear_step`, `sfSafeExprPset_clear_step`, `sfSafeTc_clearCaches_step`,
   - `sfSafeTc_syncCtxEnv_step` (handles BOTH matching and mismatched `env_ver`!).
2. **`LkTypeChecker` Alloc / Free Lifecycle & Disjointness Lifting:**
   - `bagOfOptPtr`, `bagOfTcTmp`,
   - `sfSafeTc_allocTc_step` (handles BOTH OOM `0#64` AND 120 B `LkTypeChecker` init),
   - `sfSafeTc_freeTc_step` (frees ANY `(lh, de1, de2, dnm)` via `lkTcDestroyExtSpec` + 120 B free),
   - `lkDecode_td_env_ne_of_disj`, `lkDecode_td_env_mono_of_raw`, `sfSafeTc_freeTc_envTc`.
3. **Clean `SfTcCoreTotalSafe` Boundary & Helpers:**
   - `SfIndCbAddrs`, `SfTcCoreTotalSafe` (factoring ONLY the 4 cyclic Layer-2 TC entrypoints
     `lk_tc_{check,ensure_sort,is_prop,is_def_eq}` + `lk_env_add_inductive`),
   - `lkSfTcErrToAdErr_eq_zero_of_eq`, `sf_region56_to_indOps`, `sf_indOps_to_region56`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTc

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec.Slab LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.ExprMap Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpCanon FullWpBadHdr FullWpL1Check FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeTc leaked arch imports: {arch.toList}"

private theorem bagOfExprMapSlots_cleared :
    ∀ ss : List LkExprMapSlot,
      bagOfExprMapSlots (ss.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) =
        bagEmpty
  | [] => rfl
  | s :: ss => by
    by_cases h1 : s.st = 1#32
    · simp only [List.map_cons, bagOfExprMapSlots, h1, ↓reduceIte, LkExprMapSlot.empty,
        show (0#32 : BitVec 32) ≠ 1#32 by decide]
      exact bagOfExprMapSlots_cleared ss
    · simp only [List.map_cons, bagOfExprMapSlots, h1, ↓reduceIte]
      exact bagOfExprMapSlots_cleared ss

private theorem bagOfExprPsetSlots_cleared :
    ∀ ss : List LkExprPsetSlot,
      bagOfExprPsetSlots (ss.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) =
        bagEmpty
  | [] => rfl
  | s :: ss => by
    by_cases h1 : s.st = 1#64
    · simp only [List.map_cons, bagOfExprPsetSlots, h1, ↓reduceIte, LkExprPsetSlot.empty,
        show (0#64 : BitVec 64) ≠ 1#64 by decide]
      exact bagOfExprPsetSlots_cleared ss
    · simp only [List.map_cons, bagOfExprPsetSlots, h1, ↓reduceIte]
      exact bagOfExprPsetSlots_cleared ss

private theorem exprMapMem_mono_tc {st st' : DecodeSt} {d : LkDecodeExprMapData} {a : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st a m) : d.mem st' a m := by
  unfold LkDecodeExprMapData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some sz => rw [htk] at hm; exact ⟨hm.1, hm.2.1, hRaw _ _ _ hm.2.2.1, hm.2.2.2⟩

private theorem exprPsetMem_mono_tc {st st' : DecodeSt} {d : LkDecodeExprPsetData} {a : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st a m) : d.mem st' a m := by
  unfold LkDecodeExprPsetData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some sz => rw [htk] at hm; exact ⟨hm.1, hm.2.1, hRaw _ _ _ hm.2.2.1, hm.2.2.2⟩

private theorem envMem_mono_tc {st st' : DecodeSt} {d : LkDecodeEnvData} {envRaw : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st envRaw m) : d.mem st' envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some sz => rw [htk] at hm; exact ⟨hm.1, hRaw _ _ _ hm.2.1, hm.2.2⟩

private theorem tcMem_mono_tc {st st' : DecodeSt} {d : LkDecodeTcStateData}
    {stRaw rt pool envRaw : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st stRaw rt pool envRaw m) : d.mem st' stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := d.c0) (a := stRaw + 40#64) hRaw)
    (by fperm hm)
  have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := d.c1) (a := stRaw + 64#64) hRaw)
    (by fperm h1)
  have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := d.c2) (a := stRaw + 88#64) hRaw)
    (by fperm h2)
  have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := d.c3) (a := stRaw + 112#64) hRaw)
    (by fperm h3)
  have h5 := sep_mono (fun _ => exprMapMem_mono_tc (d := d.c4) (a := stRaw + 136#64) hRaw)
    (by fperm h4)
  have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := d.s0) (a := stRaw + 160#64) hRaw)
    (by fperm h5)
  have h7 := sep_mono (fun _ => exprPsetMem_mono_tc (d := d.s1) (a := stRaw + 184#64) hRaw)
    (by fperm h6)
  fperm h7

private theorem lkExprMapSlot_to_region24_tc {p : BitVec 64} {s : LkExprMapSlot} {m : Mem 64}
    (hm : s.atPtr p m) : region p 24 m := by
  unfold LkExprMapSlot.atPtr at hm
  have hm0 : (array64 p [s.key, s.val] ⋆ (cell (t := i32) (p + 16#64) s.kh ⋆
      cell (t := i32) (p + 20#64) s.st)) m := by
    simp only [array64]; fperm hm
  have r0 := sf_array64_to_region (m := m) (by simp) hm0
  have r1 := two_cell32_to_region8 (p := p + 16#64) (e0 := s.kh) (e1 := s.st) (m := m)
    (by rw [show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl]; fperm r0)
  have r2 := sf_region_merge (a := p) (n₁ := 16) (n₂ := 8) (by decide) (by fperm r1 :
    (region p 16 ⋆ region (p + 16#64) 8 ⋆ emp) m)
  rwa [sep_emp] at r2

private theorem lkExprPsetSlot_to_region32_tc {p : BitVec 64} {s : LkExprPsetSlot} {m : Mem 64}
    (hm : s.atPtr p m) : region p 32 m := by
  unfold LkExprPsetSlot.atPtr at hm
  have hm0 : (array64 p [s.a, s.b] ⋆ (cell (t := i32) (p + 16#64) s.ha ⋆
      cell (t := i32) (p + 20#64) s.hb ⋆ array64 (p + 24#64) [s.st])) m := by
    simp only [array64]; fperm hm
  have r0 := sf_array64_to_region (m := m) (by simp) hm0
  have r1 := two_cell32_to_region8 (p := p + 16#64) (e0 := s.ha) (e1 := s.hb) (m := m)
    (by rw [show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl]; fperm r0)
  have r2 := sf_array64_to_region (m := m) (by simp) (by fperm r1 :
    (array64 (p + 24#64) [s.st] ⋆ (region p 16 ⋆ region (p + 16#64) 8)) m)
  have r3 := sf_region_merge (a := p) (n₁ := 16) (n₂ := 8) (by decide) (by fperm r2 :
    (region p 16 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8) m)
  have r4 := sf_region_merge (a := p) (n₁ := 24) (n₂ := 8) (by decide) (by fperm r3 :
    (region p 24 ⋆ region (p + 24#64) 8 ⋆ emp) m)
  rwa [sep_emp] at r4

private theorem lkExprMapSlotsMem_append_tc {es : BitVec 64} {xs ys : List LkExprMapSlot}
    (hfit : (xs.length + ys.length) * 24 < 2 ^ 64) :
    lkExprMapSlotsMem es (xs ++ ys) =
      (lkExprMapSlotsMem es xs ⋆
       lkExprMapSlotsMem (es + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing es with
  | nil => simp [lkExprMapSlotsMem, emp_sep]
  | cons s xs ih =>
    simp only [List.cons_append, lkExprMapSlotsMem, List.length_cons] at hfit ⊢
    have hstep : es + 24#64 + BitVec.ofNat 64 (xs.length * 24) =
        es + BitVec.ofNat 64 ((xs.length + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (24#64 : BitVec 64).toNat = 24 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : xs.length * 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 24 + xs.length * 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (xs.length + 1) * 24 < 2 ^ 64)]
      omega
    rw [ih (by omega), hstep]; ac_rfl

private theorem lkExprPsetSlotsMem_append_tc {es : BitVec 64} {xs ys : List LkExprPsetSlot}
    (hfit : (xs.length + ys.length) * 32 < 2 ^ 64) :
    lkExprPsetSlotsMem es (xs ++ ys) =
      (lkExprPsetSlotsMem es xs ⋆
       lkExprPsetSlotsMem (es + BitVec.ofNat 64 (xs.length * 32)) ys) := by
  induction xs generalizing es with
  | nil => simp [lkExprPsetSlotsMem, emp_sep]
  | cons s xs ih =>
    simp only [List.cons_append, lkExprPsetSlotsMem, List.length_cons] at hfit ⊢
    have hstep : es + 32#64 + BitVec.ofNat 64 (xs.length * 32) =
        es + BitVec.ofNat 64 ((xs.length + 1) * 32) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (32#64 : BitVec 64).toNat = 32 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : xs.length * 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 32 + xs.length * 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (xs.length + 1) * 32 < 2 ^ 64)]
      omega
    rw [ih (by omega), hstep]; ac_rfl

private theorem lkExprMapClearReachLoop_preserve_slots {rt es : BitVec 64} {F : Mem 64 → Prop} :
    ∀ (pre rem : List LkExprMapSlot) (st : DecodeSt) (rest : Bag) (m : Mem 64)
      (K : Mem 64 → Prop),
      (pre.length + rem.length) * 24 < 2 ^ 64 →
      (lkDecodeModel.inv rt st (bagAdd (bagOfExprMapSlots rem) rest) ⋆
       lkExprMapSlotsMem es pre ⋆
       lkExprMapSlotsMem (es + BitVec.ofNat 64 (pre.length * 24)) rem ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆
         lkExprMapSlotsMem es
           (pre ++ rem.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) ⋆
         F) m' → K m') →
      lkExprMapClearReachLoop rt es pre.length rem K m
  | pre, [], st, rest, m, K, _, hm, hK => by
    dsimp only [lkExprMapClearReachLoop, bagOfExprMapSlots, lkExprMapSlotsMem] at hm ⊢
    rw [bagAdd_empty_left] at hm
    simp only [List.map_nil, List.append_nil] at hK
    exact hK st bagEmpty m (DecodeModel.PreservesRoots.refl (M := lkDecodeModel) st rest)
      (LkHeapLeOn.refl _ st.1) (by rw [bagAdd_empty_left]; fperm hm)
  | pre, s :: rem, st, rest, m, K, hfit, hm, hK => by
    dsimp only [lkExprMapSlotsMem] at hm
    have h24 : (pre.length + 1) * 24 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (pre.length * 24) + 24#64 =
        es + BitVec.ofNat 64 ((pre.length + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (24#64 : BitVec 64).toNat = 24 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : pre.length * 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pre.length * 24 + 24 < 2 ^ 64),
        Nat.mod_eq_of_lt h24]
      omega
    rw [haStep] at hm
    have hsnoc : ∀ (sX : LkExprMapSlot),
        lkExprMapSlotsMem es (pre ++ [sX]) =
          (lkExprMapSlotsMem es pre ⋆
            sX.atPtr (es + BitVec.ofNat 64 (pre.length * 24))) := fun sX => by
      rw [lkExprMapSlotsMem_append_tc (by simp; omega)]
      simp only [lkExprMapSlotsMem, sep_emp]
    have hlenSnoc : ∀ (sX : LkExprMapSlot), (pre ++ [sX]).length = pre.length + 1 :=
      fun _ => by simp
    have hfit' : ∀ (sX : LkExprMapSlot), ((pre ++ [sX]).length + rem.length) * 24 < 2 ^ 64 := by
      intro _; simp at hfit ⊢; omega
    dsimp only [lkExprMapClearReachLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprMapSlots] at hm; rw [ite_eq_left h1, bagAdd_assoc, bagAdd_assoc] at hm
      refine ⟨st, bagAdd (bagSingle s.val) (bagAdd (bagOfExprMapSlots rem) rest), _,
        by fperm hm, fun _ st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
      have hbag1 : bagAdd ex1 (bagAdd (bagSingle s.val) (bagAdd (bagOfExprMapSlots rem) rest)) =
          bagAdd (bagSingle s.val) (bagAdd (bagOfExprMapSlots rem) (bagAdd ex1 rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag1] at hm1
      refine ⟨⟨_, by fperm hm1⟩, ⟨st1, bagAdd (bagOfExprMapSlots rem) (bagAdd ex1 rest),
        _, hm1, fun _ st2 ex2 m2 hp2 hle2 hm2 => ?_⟩⟩
      have hbag2 : bagAdd ex2 (bagAdd (bagOfExprMapSlots rem) (bagAdd ex1 rest)) =
          bagAdd (bagOfExprMapSlots rem) (bagAdd (bagAdd ex2 ex1) rest) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag2] at hm2
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hpre' := lkExprMapClearReachLoop_preserve_slots (pre ++ [LkExprMapSlot.empty]) rem st2
        (bagAdd (bagAdd ex2 ex1) rest) m3 K (hfit' _)
        (by rw [hlenSnoc, hsnoc]; fperm hm3)
        fun st3 ex3 m4 hp3 hle3 hm4 => by
          have hp12 : lkDecodeModel.PreservesRoots st st2 rest :=
            (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
          have hp13 : lkDecodeModel.PreservesRoots st st3 rest :=
            hp12.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
          have hle01 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st1.1 :=
            fun p o hp ho => hle1 p o
              (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
          have hle12 : LkHeapLeOn (HeapReach st1.1 (fun q => 0 < rest q)) st1.1 st2.1 :=
            fun p o hp ho => hle2 p o
              (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
          have hle23 : LkHeapLeOn (HeapReach st2.1 (fun q => 0 < rest q)) st2.1 st3.1 :=
            fun p o hp ho => hle3 p o
              (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho
          have hbag3 : bagAdd ex3 (bagAdd (bagAdd ex2 ex1) rest) =
              bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbag3, List.append_assoc, List.singleton_append] at hm4
          exact hK st3 (bagAdd ex3 (bagAdd ex2 ex1)) m4 hp13
            (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle01 hle12) hle23)
            (by simpa only [List.map_cons, ite_eq_left h1] using hm4)
      rwa [hlenSnoc] at hpre'
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprMapSlots] at hm; rw [ite_eq_right h1] at hm
      have hpre' := lkExprMapClearReachLoop_preserve_slots (pre ++ [s]) rem st rest m K (hfit' _)
        (by rw [hlenSnoc, hsnoc]; fperm hm)
        fun st3 ex3 m4 hp3 hle3 hm4 => by
          rw [List.append_assoc, List.singleton_append] at hm4
          exact hK st3 ex3 m4 hp3 hle3 (by simpa only [List.map_cons, ite_eq_right h1] using hm4)
      rwa [hlenSnoc] at hpre'

private theorem lkExprPsetClearReachLoop_preserve_slots {rt es : BitVec 64} {F : Mem 64 → Prop} :
    ∀ (pre rem : List LkExprPsetSlot) (st : DecodeSt) (rest : Bag) (m : Mem 64)
      (K : Mem 64 → Prop),
      (pre.length + rem.length) * 32 < 2 ^ 64 →
      (lkDecodeModel.inv rt st (bagAdd (bagOfExprPsetSlots rem) rest) ⋆
       lkExprPsetSlotsMem es pre ⋆
       lkExprPsetSlotsMem (es + BitVec.ofNat 64 (pre.length * 32)) rem ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆
         lkExprPsetSlotsMem es
           (pre ++ rem.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) ⋆
         F) m' → K m') →
      lkExprPsetClearReachLoop rt es pre.length rem K m
  | pre, [], st, rest, m, K, _, hm, hK => by
    dsimp only [lkExprPsetClearReachLoop, bagOfExprPsetSlots, lkExprPsetSlotsMem] at hm ⊢
    rw [bagAdd_empty_left] at hm
    simp only [List.map_nil, List.append_nil] at hK
    exact hK st bagEmpty m (DecodeModel.PreservesRoots.refl (M := lkDecodeModel) st rest)
      (LkHeapLeOn.refl _ st.1) (by rw [bagAdd_empty_left]; fperm hm)
  | pre, s :: rem, st, rest, m, K, hfit, hm, hK => by
    dsimp only [lkExprPsetSlotsMem] at hm
    have h32 : (pre.length + 1) * 32 < 2 ^ 64 := by simp at hfit; omega
    have haStep : es + BitVec.ofNat 64 (pre.length * 32) + 32#64 =
        es + BitVec.ofNat 64 ((pre.length + 1) * 32) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (32#64 : BitVec 64).toNat = 32 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : pre.length * 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pre.length * 32 + 32 < 2 ^ 64),
        Nat.mod_eq_of_lt h32]
      omega
    rw [haStep] at hm
    have hsnoc : ∀ (sX : LkExprPsetSlot),
        lkExprPsetSlotsMem es (pre ++ [sX]) =
          (lkExprPsetSlotsMem es pre ⋆
            sX.atPtr (es + BitVec.ofNat 64 (pre.length * 32))) := fun sX => by
      rw [lkExprPsetSlotsMem_append_tc (by simp; omega)]
      simp only [lkExprPsetSlotsMem, sep_emp]
    have hlenSnoc : ∀ (sX : LkExprPsetSlot), (pre ++ [sX]).length = pre.length + 1 :=
      fun _ => by simp
    have hfit' : ∀ (sX : LkExprPsetSlot), ((pre ++ [sX]).length + rem.length) * 32 < 2 ^ 64 := by
      intro _; simp at hfit ⊢; omega
    dsimp only [lkExprPsetClearReachLoop]
    refine ⟨⟨_, by fperm hm⟩, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1]
      dsimp only [bagOfExprPsetSlots] at hm; rw [ite_eq_left h1, bagAdd_assoc, bagAdd_assoc] at hm
      refine ⟨st, bagAdd (bagSingle s.b) (bagAdd (bagOfExprPsetSlots rem) rest), _,
        by fperm hm, fun _ st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
      have hbag1 : bagAdd ex1 (bagAdd (bagSingle s.b) (bagAdd (bagOfExprPsetSlots rem) rest)) =
          bagAdd (bagSingle s.b) (bagAdd (bagOfExprPsetSlots rem) (bagAdd ex1 rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag1] at hm1
      refine ⟨⟨_, by fperm hm1⟩, ⟨st1, bagAdd (bagOfExprPsetSlots rem) (bagAdd ex1 rest),
        _, hm1, fun _ st2 ex2 m2 hp2 hle2 hm2 => ?_⟩⟩
      have hbag2 : bagAdd ex2 (bagAdd (bagOfExprPsetSlots rem) (bagAdd ex1 rest)) =
          bagAdd (bagOfExprPsetSlots rem) (bagAdd (bagAdd ex2 ex1) rest) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag2] at hm2
      refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
      have hpre' := lkExprPsetClearReachLoop_preserve_slots (pre ++ [LkExprPsetSlot.empty]) rem st2
        (bagAdd (bagAdd ex2 ex1) rest) m3 K (hfit' _)
        (by rw [hlenSnoc, hsnoc]; fperm hm3)
        fun st3 ex3 m4 hp3 hle3 hm4 => by
          have hp12 : lkDecodeModel.PreservesRoots st st2 rest :=
            (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
              (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
          have hp13 : lkDecodeModel.PreservesRoots st st3 rest :=
            hp12.trans (hp3.mono fun _ hq => bagAdd_pos_right hq)
          have hle01 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st1.1 :=
            fun p o hp ho => hle1 p o
              (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
          have hle12 : LkHeapLeOn (HeapReach st1.1 (fun q => 0 < rest q)) st1.1 st2.1 :=
            fun p o hp ho => hle2 p o
              (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
          have hle23 : LkHeapLeOn (HeapReach st2.1 (fun q => 0 < rest q)) st2.1 st3.1 :=
            fun p o hp ho => hle3 p o
              (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho
          have hbag3 : bagAdd ex3 (bagAdd (bagAdd ex2 ex1) rest) =
              bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbag3, List.append_assoc, List.singleton_append] at hm4
          exact hK st3 (bagAdd ex3 (bagAdd ex2 ex1)) m4 hp13
            (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans hle01 hle12) hle23)
            (by simpa only [List.map_cons, ite_eq_left h1] using hm4)
      rwa [hlenSnoc] at hpre'
    · rw [ite_eq_right h1]
      dsimp only [bagOfExprPsetSlots] at hm; rw [ite_eq_right h1] at hm
      have hpre' := lkExprPsetClearReachLoop_preserve_slots (pre ++ [s]) rem st rest m K (hfit' _)
        (by rw [hlenSnoc, hsnoc]; fperm hm)
        fun st3 ex3 m4 hp3 hle3 hm4 => by
          rw [List.append_assoc, List.singleton_append] at hm4
          exact hK st3 ex3 m4 hp3 hle3 (by simpa only [List.map_cons, ite_eq_right h1] using hm4)
      rwa [hlenSnoc] at hpre'

private theorem lkDecodeInv_add_zero {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {m : Mem 64} (hm : lkDecodeModel.inv rt st roots m) :
    lkDecodeModel.inv rt st (bagAdd (bagSingle 0#64) roots) m := by
  rcases hm with ⟨w, hrl, hnd, hrc, hwmem⟩
  refine ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩
  · dsimp only [bagAdd, bagSingle] at hq
    by_cases hq0 : q = 0#64
    · exact Or.inl hq0
    · rw [ite_eq_right hq0, Nat.zero_add] at hq; exact hrl q hq
  · have hqNe0 : q ≠ 0#64 := (w.objWf q eo (Or.inl heo)).1
    have hb : bagAdd (bagSingle 0#64) roots q = roots q := by
      simp only [bagAdd, bagSingle, ite_eq_right hqNe0, Nat.zero_add]
    rw [hb]; exact hrc q eo heo

public section

/-! ## 1. Cache Clearing & Env-Version Sync Total-Safety Steps -/

/-- Discharges `lkExprMapClearExtSpec` on ANY `sfSafeExprMapInv` table over `lkDecodeModel.inv`
without freeing its backing array (so ALL outer roots AND ALL raw blocks are preserved)! -/
theorem sfSafeExprMap_clear_step {rt mp : BitVec 64} {d : LkDecodeExprMapData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hMap : sfSafeExprMapInv st d)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag rest) ⋆ d.mem st mp ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeExprMapData) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      d'.bag = bagEmpty →
      sfSafeExprMapInv st' d' →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ d'.mem st' mp ⋆ F) m' →
      Q () m') :
    lkExprMapClearReachSpec (rt, mp, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, hInv0, hmMF⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag rest) ⋆ (d.mem st mp ⋆ F)) m)
  obtain ⟨mM, mF, hu2, hd2, hMm, hFm⟩ := sep_iff.mp hmMF
  unfold LkDecodeExprMapData.mem at hMm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hMm
    rcases hMm with ⟨hsl, htk, hMapM⟩
    have h0 := hMap.1 hes
    have hbag0 : d.bag = bagEmpty := by unfold LkDecodeExprMapData.bag; rw [hsl]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv0
    have hm0 : (lkExprMapMem mp 0#64 d.cap d.len ⋆ (lkDecodeModel.inv rt st rest ⋆ F)) m := by
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0, sep_iff.mpr ⟨mM, mF, hu2, hd2, hMapM, hFm⟩⟩
      fperm t
    refine ⟨0#64, d.cap, d.len, lkDecodeModel.inv rt st rest ⋆ F, hm0, ?_⟩
    rw [ite_eq_left rfl]; intro m' hm'
    let d' : LkDecodeExprMapData :=
      { d with es := 0#64, cap := 0#64, len := 0#64, slots := [], tokEs := none }
    have hd'm : ∀ mx, lkExprMapMem mp 0#64 d.cap 0#64 mx → d'.mem st mp mx := fun _ hx => by
      unfold LkDecodeExprMapData.mem; dsimp only [d']; rw [ite_eq_left rfl]
      rw [h0.1] at hx; exact ⟨rfl, rfl, hx⟩
    exact hQ st bagEmpty d' m' (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1) rfl
      ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
      (by rw [bagAdd_empty_left]; have t := sep_mono hd'm hm'; fperm t)
  · rw [ite_eq_right hes] at hMm
    obtain ⟨hcp, hpow, hclt, hleAc, hfitAc, htok, hslen, hlenLe, _, hst, _⟩ := hMap.2 hes
    rw [htok] at hMm
    rcases hMm with ⟨_, hfit24, hliveEs, hMapSlots⟩
    have hmAll : (lkDecodeModel.inv rt st (bagAdd (bagOfExprMapSlots d.slots) rest) ⋆
        lkExprMapSlotsMem d.es [] ⋆
        lkExprMapSlotsMem (d.es + BitVec.ofNat 64 (([] : List LkExprMapSlot).length * 24))
          d.slots ⋆
        (lkExprMapMem mp d.es d.cap d.len ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24)) ⋆ F)) m := by
      simp only [lkExprMapSlotsMem, List.length_nil, Nat.zero_mul, BitVec.add_zero]
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0,
        sep_iff.mpr ⟨mM, mF, hu2, hd2, hMapSlots, hFm⟩⟩
      unfold LkDecodeExprMapData.bag at t; fperm t
    refine ⟨d.es, d.cap, d.len, _, by fperm hmAll, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨d.slots, hslen, hfit24, ?_⟩
    refine lkExprMapClearReachLoop_preserve_slots [] d.slots st rest m _ (by simp; omega) hmAll
      fun st1 ex1 m1 hp1 hle1 hm1 => ?_
    rw [List.nil_append] at hm1
    refine ⟨d.len, _, by unfold lkExprMapMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    let clSlots := d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s
    let d' : LkDecodeExprMapData := { d with len := 0#64, slots := clSlots }
    have hSafe' : sfSafeExprMapInv st1 d' := by
      have hCnt0 : ∀ l : List LkExprMapSlot,
          sfExprMapCountUsed
            (l.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [List.map, sfExprMapCountUsed]; rw [ih, Nat.add_zero]
          by_cases hx : x.st = 1#32
          · rw [ite_eq_left hx]; rfl
          · rw [ite_eq_right hx, ite_eq_right hx]
      refine ⟨fun h => absurd h hes, fun _ => ⟨hcp, hpow, hclt, hleAc, hfitAc, htok,
        by simp [d', clSlots, hslen], by simp [d'], by simp [d', clSlots, hCnt0], ?_, ?_⟩⟩
      · intro s hs; obtain ⟨s0, hs0m, rfl⟩ := List.mem_map.mp hs
        by_cases hs0 : s0.st = 1#32
        · rw [ite_eq_left hs0]; exact Or.inl rfl
        · rw [ite_eq_right hs0]; exact hst s0 hs0m
      · intro s hs h1; obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs
        by_cases hs0 : s0.st = 1#32
        · rw [ite_eq_left hs0] at h1; exact absurd h1 (by decide)
        · rw [ite_eq_right hs0] at h1; exact absurd h1 hs0
    have hd'm : ∀ mx, (lkExprMapMem mp d.es d.cap 0#64 ⋆ lkExprMapSlotsMem d.es clSlots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24))) mx →
        d'.mem st1 mp mx := fun _ hx => by
      unfold LkDecodeExprMapData.mem; dsimp only [d']; rw [ite_eq_right hes, htok]
      exact ⟨by simp [clSlots, hslen], hfit24, hp1.2 d.es _ _ hliveEs, hx⟩
    have hm2' : (lkDecodeModel.inv rt st1 (bagAdd ex1 rest) ⋆ d'.mem st1 mp ⋆ F) m2 := by
      have h0 := sep_mono hd'm (by unfold lkExprMapMem; fperm hm2 :
        ((lkExprMapMem mp d.es d.cap 0#64 ⋆ lkExprMapSlotsMem d.es clSlots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) (allocCap (d.cap.toNat * 24))) ⋆
         (lkDecodeModel.inv rt st1 (bagAdd ex1 rest) ⋆ F)) m2)
      fperm h0
    exact hQ st1 ex1 d' m2 hp1 hle1 (bagOfExprMapSlots_cleared d.slots) hSafe' hm2'

/-- Discharges `lkExprPsetClearReachSpec` on ANY `sfSafeExprPsetInv` table over `lkDecodeModel.inv`
without freeing its backing array! -/
theorem sfSafeExprPset_clear_step {rt sp : BitVec 64} {d : LkDecodeExprPsetData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hPset : sfSafeExprPsetInv st d)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag rest) ⋆ d.mem st sp ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeExprPsetData) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      d'.bag = bagEmpty →
      sfSafeExprPsetInv st' d' →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ d'.mem st' sp ⋆ F) m' →
      Q () m') :
    lkExprPsetClearReachSpec (rt, sp, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, hInv0, hmMF⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag rest) ⋆ (d.mem st sp ⋆ F)) m)
  obtain ⟨mM, mF, hu2, hd2, hMm, hFm⟩ := sep_iff.mp hmMF
  unfold LkDecodeExprPsetData.mem at hMm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hMm
    rcases hMm with ⟨hsl, htk, hSetM⟩
    have h0 := hPset.1 hes
    have hbag0 : d.bag = bagEmpty := by unfold LkDecodeExprPsetData.bag; rw [hsl]; rfl
    rw [hbag0, bagAdd_empty_left] at hInv0
    have hm0 : (lkExprPsetMem sp 0#64 d.cap d.len ⋆ (lkDecodeModel.inv rt st rest ⋆ F)) m := by
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0, sep_iff.mpr ⟨mM, mF, hu2, hd2, hSetM, hFm⟩⟩
      fperm t
    refine ⟨0#64, d.cap, d.len, lkDecodeModel.inv rt st rest ⋆ F, hm0, ?_⟩
    rw [ite_eq_left rfl]; intro m' hm'
    let d' : LkDecodeExprPsetData :=
      { d with es := 0#64, cap := 0#64, len := 0#64, slots := [], tokEs := none }
    have hd'm : ∀ mx, lkExprPsetMem sp 0#64 d.cap 0#64 mx → d'.mem st sp mx := fun _ hx => by
      unfold LkDecodeExprPsetData.mem; dsimp only [d']; rw [ite_eq_left rfl]
      rw [h0.1] at hx; exact ⟨rfl, rfl, hx⟩
    exact hQ st bagEmpty d' m' (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1) rfl
      ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
      (by rw [bagAdd_empty_left]; have t := sep_mono hd'm hm'; fperm t)
  · rw [ite_eq_right hes] at hMm
    obtain ⟨hcp, hpow, hclt, hleAc, hfitAc, htok, hslen, hlenLe, _, hst, _⟩ := hPset.2 hes
    rw [htok] at hMm
    rcases hMm with ⟨_, hfit32, hliveEs, hSetSlots⟩
    have hmAll : (lkDecodeModel.inv rt st (bagAdd (bagOfExprPsetSlots d.slots) rest) ⋆
        lkExprPsetSlotsMem d.es [] ⋆
        lkExprPsetSlotsMem (d.es + BitVec.ofNat 64 (([] : List LkExprPsetSlot).length * 32))
          d.slots ⋆
        (lkExprPsetMem sp d.es d.cap d.len ⋆
         lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆ F)) m := by
      simp only [lkExprPsetSlotsMem, List.length_nil, Nat.zero_mul, BitVec.add_zero]
      have t := sep_iff.mpr ⟨m1, m2, hu, hd, hInv0,
        sep_iff.mpr ⟨mM, mF, hu2, hd2, hSetSlots, hFm⟩⟩
      unfold LkDecodeExprPsetData.bag at t; fperm t
    refine ⟨d.es, d.cap, d.len, _, by fperm hmAll, ?_⟩
    rw [ite_eq_right hes]
    refine ⟨d.slots, hslen, hfit32, ?_⟩
    refine lkExprPsetClearReachLoop_preserve_slots [] d.slots st rest m _ (by simp; omega) hmAll
      fun st1 ex1 m1 hp1 hle1 hm1 => ?_
    rw [List.nil_append] at hm1
    refine ⟨d.len, _, by unfold lkExprPsetMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    let clSlots := d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s
    let d' : LkDecodeExprPsetData := { d with len := 0#64, slots := clSlots }
    have hSafe' : sfSafeExprPsetInv st1 d' := by
      have hCnt0 : ∀ l : List LkExprPsetSlot,
          sfExprPsetCountUsed
            (l.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [List.map, sfExprPsetCountUsed]; rw [ih, Nat.add_zero]
          by_cases hx : x.st = 1#64
          · rw [ite_eq_left hx]; rfl
          · rw [ite_eq_right hx, ite_eq_right hx]
      refine ⟨fun h => absurd h hes, fun _ => ⟨hcp, hpow, hclt, hleAc, hfitAc, htok,
        by simp [d', clSlots, hslen], by simp [d'], by simp [d', clSlots, hCnt0], ?_, ?_⟩⟩
      · intro s hs; obtain ⟨s0, hs0m, rfl⟩ := List.mem_map.mp hs
        by_cases hs0 : s0.st = 1#64
        · rw [ite_eq_left hs0]; exact Or.inl rfl
        · rw [ite_eq_right hs0]; exact hst s0 hs0m
      · intro s hs h1; obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs
        by_cases hs0 : s0.st = 1#64
        · rw [ite_eq_left hs0] at h1; exact absurd h1 (by decide)
        · rw [ite_eq_right hs0] at h1; exact absurd h1 hs0
    have hd'm : ∀ mx, (lkExprPsetMem sp d.es d.cap 0#64 ⋆ lkExprPsetSlotsMem d.es clSlots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) mx →
        d'.mem st1 sp mx := fun _ hx => by
      unfold LkDecodeExprPsetData.mem; dsimp only [d']; rw [ite_eq_right hes, htok]
      exact ⟨by simp [clSlots, hslen], hfit32, hp1.2 d.es _ _ hliveEs, hx⟩
    have hm2' : (lkDecodeModel.inv rt st1 (bagAdd ex1 rest) ⋆ d'.mem st1 sp ⋆ F) m2 := by
      have h0 := sep_mono hd'm (by unfold lkExprPsetMem; fperm hm2 :
        ((lkExprPsetMem sp d.es d.cap 0#64 ⋆ lkExprPsetSlotsMem d.es clSlots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32))) ⋆
         (lkDecodeModel.inv rt st1 (bagAdd ex1 rest) ⋆ F)) m2)
      fperm h0
    exact hQ st1 ex1 d' m2 hp1 hle1 (bagOfExprPsetSlots_cleared d.slots) hSafe' hm2'

/-- Discharges `lkTcStateClearCachesExtSpec` on ANY `sfSafeTcInv` state over `lkDecodeModel.inv`,
preserving `sfSafeTcInv`, `envVer`, `ngen`, and ALL outer roots & raw blocks! -/
theorem sfSafeTc_clearCaches_step {rt pool envRaw stRaw : BitVec 64} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hTc : sfSafeTcInv st stRaw envRaw td)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag rest) ⋆ td.mem st stRaw rt pool envRaw ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      td'.envVer = td.envVer →
      sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td'.bag rest)) ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ F) m' →
      Q () m') :
    lkTcStateClearCachesExtSpec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  let Hdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer
  have hm0 : (lkDecodeModel.inv rt st (bagAdd td.c0.bag
      (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
        (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagSingle td.ngPfx) rest)))))))) ⋆
      td.c0.mem st (stRaw + 40#64) ⋆
      (td.c1.mem st (stRaw + 64#64) ⋆ td.c2.mem st (stRaw + 88#64) ⋆
       td.c3.mem st (stRaw + 112#64) ⋆ td.c4.mem st (stRaw + 136#64) ⋆
       td.s0.mem st (stRaw + 160#64) ⋆ td.s1.mem st (stRaw + 184#64) ⋆ Hdr ⋆ F)) m := by
    have hb : bagAdd td.bag rest = bagAdd td.c0.bag
        (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
          (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
            (bagAdd (bagSingle td.ngPfx) rest))))))) := by
      unfold LkDecodeTcStateData.bag; funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm; unfold LkDecodeTcStateData.mem at hm; dsimp only [Hdr]; fperm hm
  obtain ⟨hstNe, henvNe, hNg0, hc0s, hc1s, hc2s, hc3s, hc4s, hs0s, hs1s⟩ := hTc
  refine ⟨rt, _, by dsimp only [Hdr] at hm0; fperm hm0, ?_⟩
  refine sfSafeExprMap_clear_step hc0s hm0 fun st1 ex1 m1' m1 hp1 hle1 hb1 hs1 hm1 => ?_
  have hc1_1 : sfSafeExprMapInv st1 td.c1 :=
    sfSafeExprMapInv_preserve hc1s
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
      (hp1.mono fun _ hq => bagAdd_pos_left hq))
  have hm1' : (lkDecodeModel.inv rt st1 (bagAdd td.c1.bag
      (bagAdd td.c2.bag (bagAdd td.c3.bag (bagAdd td.c4.bag
        (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd ex1 (bagAdd (bagSingle td.ngPfx) rest)))))))) ⋆
      td.c1.mem st1 (stRaw + 64#64) ⋆
      (m1'.mem st1 (stRaw + 40#64) ⋆ td.c2.mem st1 (stRaw + 88#64) ⋆
       td.c3.mem st1 (stRaw + 112#64) ⋆ td.c4.mem st1 (stRaw + 136#64) ⋆
       td.s0.mem st1 (stRaw + 160#64) ⋆ td.s1.mem st1 (stRaw + 184#64) ⋆ Hdr ⋆ F)) m1 := by
    have hb : bagAdd ex1 (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
        (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagSingle td.ngPfx) rest))))))) =
        bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag (bagAdd td.c4.bag
          (bagAdd td.s0.bag (bagAdd td.s1.bag
            (bagAdd ex1 (bagAdd (bagSingle td.ngPfx) rest))))))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1
    have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c1) (a := stRaw + 64#64) hp1.2)
      (by fperm hm1)
    have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c2) (a := stRaw + 88#64) hp1.2)
      (by fperm h1)
    have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c3) (a := stRaw + 112#64) hp1.2)
      (by fperm h2)
    have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c4) (a := stRaw + 136#64) hp1.2)
      (by fperm h3)
    have h5 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s0) (a := stRaw + 160#64) hp1.2)
      (by fperm h4)
    have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s1) (a := stRaw + 184#64) hp1.2)
      (by fperm h5)
    fperm h6
  refine sfSafeExprMap_clear_step hc1_1 hm1' fun st2 ex2 m2' m2 hp2 hle2 hb2 hs2 hm2 => ?_
  have hp02_c2 : lkDecodeModel.PreservesRoots st st2 td.c2.bag :=
    (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)).trans
      (hp2.mono fun _ hq => bagAdd_pos_left hq)
  have hc2_2 : sfSafeExprMapInv st2 td.c2 :=
    sfSafeExprMapInv_preserve hc2s
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False) hp02_c2)
  have hm2' : (lkDecodeModel.inv rt st2 (bagAdd td.c2.bag
      (bagAdd td.c3.bag (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
        (bagAdd (bagAdd ex2 ex1) (bagAdd (bagSingle td.ngPfx) rest))))))) ⋆
      td.c2.mem st2 (stRaw + 88#64) ⋆
      (m1'.mem st2 (stRaw + 40#64) ⋆ m2'.mem st2 (stRaw + 64#64) ⋆
       td.c3.mem st2 (stRaw + 112#64) ⋆ td.c4.mem st2 (stRaw + 136#64) ⋆
       td.s0.mem st2 (stRaw + 160#64) ⋆ td.s1.mem st2 (stRaw + 184#64) ⋆ Hdr ⋆ F)) m2 := by
    have hb : bagAdd ex2 (bagAdd td.c2.bag (bagAdd td.c3.bag (bagAdd td.c4.bag
        (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd ex1 (bagAdd (bagSingle td.ngPfx) rest))))))) =
        bagAdd td.c2.bag (bagAdd td.c3.bag (bagAdd td.c4.bag (bagAdd td.s0.bag
          (bagAdd td.s1.bag (bagAdd (bagAdd ex2 ex1) (bagAdd (bagSingle td.ngPfx) rest)))))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm2
    have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := m1') (a := stRaw + 40#64) hp2.2)
      (by fperm hm2)
    have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c2) (a := stRaw + 88#64) hp2.2)
      (by fperm h1)
    have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c3) (a := stRaw + 112#64) hp2.2)
      (by fperm h2)
    have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c4) (a := stRaw + 136#64) hp2.2)
      (by fperm h3)
    have h5 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s0) (a := stRaw + 160#64) hp2.2)
      (by fperm h4)
    have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s1) (a := stRaw + 184#64) hp2.2)
      (by fperm h5)
    fperm h6
  refine sfSafeExprMap_clear_step hc2_2 hm2' fun st3 ex3 m3' m3 hp3 hle3 hb3 hs3 hm3 => ?_
  have hp03_c3 : lkDecodeModel.PreservesRoots st st3 td.c3.bag :=
    (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))).trans
      ((hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)).trans
        (hp3.mono fun _ hq => bagAdd_pos_left hq))
  have hc3_3 : sfSafeExprMapInv st3 td.c3 :=
    sfSafeExprMapInv_preserve hc3s
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False) hp03_c3)
  have hm3' : (lkDecodeModel.inv rt st3 (bagAdd td.c3.bag
      (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
        (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd (bagSingle td.ngPfx) rest)))))) ⋆
      td.c3.mem st3 (stRaw + 112#64) ⋆
      (m1'.mem st3 (stRaw + 40#64) ⋆ m2'.mem st3 (stRaw + 64#64) ⋆
       m3'.mem st3 (stRaw + 88#64) ⋆ td.c4.mem st3 (stRaw + 136#64) ⋆
       td.s0.mem st3 (stRaw + 160#64) ⋆ td.s1.mem st3 (stRaw + 184#64) ⋆ Hdr ⋆ F)) m3 := by
    have hb : bagAdd ex3 (bagAdd td.c3.bag (bagAdd td.c4.bag (bagAdd td.s0.bag
        (bagAdd td.s1.bag (bagAdd (bagAdd ex2 ex1) (bagAdd (bagSingle td.ngPfx) rest)))))) =
        bagAdd td.c3.bag (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd (bagSingle td.ngPfx) rest))))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm3
    have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := m1') (a := stRaw + 40#64) hp3.2)
      (by fperm hm3)
    have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := m2') (a := stRaw + 64#64) hp3.2)
      (by fperm h1)
    have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c3) (a := stRaw + 112#64) hp3.2)
      (by fperm h2)
    have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c4) (a := stRaw + 136#64) hp3.2)
      (by fperm h3)
    have h5 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s0) (a := stRaw + 160#64) hp3.2)
      (by fperm h4)
    have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s1) (a := stRaw + 184#64) hp3.2)
      (by fperm h5)
    fperm h6
  refine sfSafeExprMap_clear_step hc3_3 hm3' fun st4 ex4 m4' m4 hp4 hle4 hb4 hs4 hm4 => ?_
  have hp04_c4 : lkDecodeModel.PreservesRoots st st4 td.c4.bag :=
    (hp1.mono fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))).trans
      ((hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))).trans
        ((hp3.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)).trans
          (hp4.mono fun _ hq => bagAdd_pos_left hq)))
  have hc4_4 : sfSafeExprMapInv st4 td.c4 :=
    sfSafeExprMapInv_preserve hc4s
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False) hp04_c4)
  have hm4' : (lkDecodeModel.inv rt st4 (bagAdd td.c4.bag
      (bagAdd td.s0.bag (bagAdd td.s1.bag
        (bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) (bagAdd (bagSingle td.ngPfx) rest))))) ⋆
      td.c4.mem st4 (stRaw + 136#64) ⋆
      (m1'.mem st4 (stRaw + 40#64) ⋆ m2'.mem st4 (stRaw + 64#64) ⋆
       m3'.mem st4 (stRaw + 88#64) ⋆ m4'.mem st4 (stRaw + 112#64) ⋆
       td.s0.mem st4 (stRaw + 160#64) ⋆ td.s1.mem st4 (stRaw + 184#64) ⋆ Hdr ⋆ F)) m4 := by
    have hb : bagAdd ex4 (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
        (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd (bagSingle td.ngPfx) rest))))) =
        bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
            (bagAdd (bagSingle td.ngPfx) rest)))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm4
    have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := m1') (a := stRaw + 40#64) hp4.2)
      (by fperm hm4)
    have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := m2') (a := stRaw + 64#64) hp4.2)
      (by fperm h1)
    have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := m3') (a := stRaw + 88#64) hp4.2)
      (by fperm h2)
    have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := td.c4) (a := stRaw + 136#64) hp4.2)
      (by fperm h3)
    have h5 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s0) (a := stRaw + 160#64) hp4.2)
      (by fperm h4)
    have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s1) (a := stRaw + 184#64) hp4.2)
      (by fperm h5)
    fperm h6
  refine sfSafeExprMap_clear_step hc4_4 hm4' fun st5 ex5 m5' m5 hp5 hle5 hb5 hs5 hm5 => ?_
  have hp05_s0 : lkDecodeModel.PreservesRoots st st5 td.s0.bag :=
    (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_left hq))))).trans
      ((hp2.mono fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))).trans
        ((hp3.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))).trans
          ((hp4.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)).trans
            (hp5.mono fun _ hq => bagAdd_pos_left hq))))
  have hs0_5 : sfSafeExprPsetInv st5 td.s0 :=
    sfSafeExprPsetInv_preserve hs0s
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False) hp05_s0)
  let ex15 := bagAdd ex5 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
  have hm5' : (lkDecodeModel.inv rt st5 (bagAdd td.s0.bag
      (bagAdd td.s1.bag (bagAdd ex15 (bagAdd (bagSingle td.ngPfx) rest)))) ⋆
      td.s0.mem st5 (stRaw + 160#64) ⋆
      (m1'.mem st5 (stRaw + 40#64) ⋆ m2'.mem st5 (stRaw + 64#64) ⋆
       m3'.mem st5 (stRaw + 88#64) ⋆ m4'.mem st5 (stRaw + 112#64) ⋆
       m5'.mem st5 (stRaw + 136#64) ⋆ td.s1.mem st5 (stRaw + 184#64) ⋆ Hdr ⋆ F)) m5 := by
    have hb : bagAdd ex5 (bagAdd td.s0.bag (bagAdd td.s1.bag
        (bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) (bagAdd (bagSingle td.ngPfx) rest)))) =
        bagAdd td.s0.bag (bagAdd td.s1.bag (bagAdd ex15 (bagAdd (bagSingle td.ngPfx) rest))) := by
      dsimp only [ex15]; funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm5
    have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := m1') (a := stRaw + 40#64) hp5.2)
      (by fperm hm5)
    have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := m2') (a := stRaw + 64#64) hp5.2)
      (by fperm h1)
    have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := m3') (a := stRaw + 88#64) hp5.2)
      (by fperm h2)
    have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := m4') (a := stRaw + 112#64) hp5.2)
      (by fperm h3)
    have h5 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s0) (a := stRaw + 160#64) hp5.2)
      (by fperm h4)
    have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s1) (a := stRaw + 184#64) hp5.2)
      (by fperm h5)
    fperm h6
  refine sfSafeExprPset_clear_step hs0_5 hm5' fun st6 ex6 p6' m6 hp6 hle6 hb6 hs6 hm6 => ?_
  have hp06_s1 : lkDecodeModel.PreservesRoots st st6 td.s1.bag :=
    (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))))).trans
      ((hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_left hq))))).trans
        ((hp3.mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))).trans
          ((hp4.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))).trans
            ((hp5.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)).trans
              (hp6.mono fun _ hq => bagAdd_pos_left hq)))))
  have hs1_6 : sfSafeExprPsetInv st6 td.s1 :=
    sfSafeExprPsetInv_preserve hs1s
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False) hp06_s1)
  have hm6' : (lkDecodeModel.inv rt st6 (bagAdd td.s1.bag
      (bagAdd (bagAdd ex6 ex15) (bagAdd (bagSingle td.ngPfx) rest))) ⋆
      td.s1.mem st6 (stRaw + 184#64) ⋆
      (m1'.mem st6 (stRaw + 40#64) ⋆ m2'.mem st6 (stRaw + 64#64) ⋆
       m3'.mem st6 (stRaw + 88#64) ⋆ m4'.mem st6 (stRaw + 112#64) ⋆
       m5'.mem st6 (stRaw + 136#64) ⋆ p6'.mem st6 (stRaw + 160#64) ⋆ Hdr ⋆ F)) m6 := by
    have hb : bagAdd ex6 (bagAdd td.s1.bag (bagAdd ex15 (bagAdd (bagSingle td.ngPfx) rest))) =
        bagAdd td.s1.bag (bagAdd (bagAdd ex6 ex15) (bagAdd (bagSingle td.ngPfx) rest)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm6
    have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := m1') (a := stRaw + 40#64) hp6.2)
      (by fperm hm6)
    have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := m2') (a := stRaw + 64#64) hp6.2)
      (by fperm h1)
    have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := m3') (a := stRaw + 88#64) hp6.2)
      (by fperm h2)
    have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := m4') (a := stRaw + 112#64) hp6.2)
      (by fperm h3)
    have h5 := sep_mono (fun _ => exprMapMem_mono_tc (d := m5') (a := stRaw + 136#64) hp6.2)
      (by fperm h4)
    have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := td.s1) (a := stRaw + 184#64) hp6.2)
      (by fperm h5)
    fperm h6
  refine sfSafeExprPset_clear_step hs1_6 hm6' fun st7 ex7 p7' m7 hp7 hle7 hb7 hs7 hm7 => ?_
  let td' : LkDecodeTcStateData :=
    { td with c0 := m1', c1 := m2', c2 := m3', c3 := m4', c4 := m5', s0 := p6', s1 := p7' }
  let exAll := bagAdd ex7 (bagAdd ex6 ex15)
  have hBagAll : bagAdd ex7 (bagAdd (bagAdd ex6 ex15) (bagAdd (bagSingle td.ngPfx) rest)) =
      bagAdd exAll (bagAdd td'.bag rest) := by
    unfold LkDecodeTcStateData.bag; dsimp only [td', exAll]; rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    funext q; dsimp only [bagAdd, bagEmpty]; omega
  rw [hBagAll] at hm7
  have hpAllNg : lkDecodeModel.PreservesRoots st st7 (bagAdd (bagSingle td.ngPfx) rest) := by
    have h1 := hp1.mono fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right hq)))))
    have h2 := hp2.mono fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right hq)))))
    have h3 := hp3.mono fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right hq))))
    have h4 := hp4.mono fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
    have h5 := hp5.mono fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))
    have h6 := hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)
    have h7 := hp7.mono fun _ hq => bagAdd_pos_right hq
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  have hNg' : ∃ nm, lkDecodeModel.denName st7 td.ngPfx nm := by
    obtain ⟨nm, hnm⟩ := hNg0
    have hpos : 0 < bagAdd (bagSingle td.ngPfx) rest td.ngPfx := by simp [bagAdd, bagSingle]; omega
    exact ⟨nm, hpAllNg.1 td.ngPfx (.name nm) hpos hnm⟩
  have hMempty : ∀ {stA : DecodeSt} {d0 : LkDecodeExprMapData},
      sfSafeExprMapInv stA d0 → d0.bag = bagEmpty → sfSafeExprMapInv st7 d0 := by
    intro stA d0 hs0 hb0
    refine ⟨hs0.1, fun hne => ?_⟩
    obtain ⟨a, b, c, e, f, g, h, i, j, k, _⟩ := hs0.2 hne
    refine ⟨a, b, c, e, f, g, h, i, j, k, fun s hs h1 => False.elim ?_⟩
    have hbg : 0 < d0.bag s.key := by
      have go : ∀ l : List LkExprMapSlot, s ∈ l → s.st = 1#32 → 0 < bagOfExprMapSlots l s.key := by
        intro l; induction l with
        | nil => intro hm; cases hm
        | cons x xs ih =>
          intro hm hst; rcases List.mem_cons.mp hm with rfl | htl
          · simp [bagOfExprMapSlots, hst, bagAdd, bagSingle]; omega
          · simp only [bagOfExprMapSlots]
            by_cases hx : x.st = 1#32
            · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl hst))
            · rw [ite_eq_right hx]; exact ih htl hst
      exact go d0.slots hs h1
    rw [hb0] at hbg; simp [bagEmpty] at hbg
  have hPempty : ∀ {stA : DecodeSt} {d0 : LkDecodeExprPsetData},
      sfSafeExprPsetInv stA d0 → d0.bag = bagEmpty → sfSafeExprPsetInv st7 d0 := by
    intro stA d0 hs0 hb0
    refine ⟨hs0.1, fun hne => ?_⟩
    obtain ⟨a, b, c, e, f, g, h, i, j, k, _⟩ := hs0.2 hne
    refine ⟨a, b, c, e, f, g, h, i, j, k, fun s hs h1 => False.elim ?_⟩
    have hbg : 0 < d0.bag s.a := by
      have go : ∀ l : List LkExprPsetSlot, s ∈ l → s.st = 1#64 → 0 < bagOfExprPsetSlots l s.a := by
        intro l; induction l with
        | nil => intro hm; cases hm
        | cons x xs ih =>
          intro hm hst; rcases List.mem_cons.mp hm with rfl | htl
          · simp [bagOfExprPsetSlots, hst, bagAdd, bagSingle]; omega
          · simp only [bagOfExprPsetSlots]
            by_cases hx : x.st = 1#64
            · rw [ite_eq_left hx]; exact bagAdd_pos_right (bagAdd_pos_right (ih htl hst))
            · rw [ite_eq_right hx]; exact ih htl hst
      exact go d0.slots hs h1
    rw [hb0] at hbg; simp [bagEmpty] at hbg
  have hTc' : sfSafeTcInv st7 stRaw envRaw td' :=
    ⟨hstNe, henvNe, hNg', hMempty hs1 hb1, hMempty hs2 hb2, hMempty hs3 hb3, hMempty hs4 hb4,
     hMempty hs5 hb5, hPempty hs6 hb6, hPempty hs7 hb7⟩
  have hm7' : (lkDecodeModel.inv rt st7 (bagAdd exAll (bagAdd td'.bag rest)) ⋆
      td'.mem st7 stRaw rt pool envRaw ⋆ F) m7 := by
    have h1 := sep_mono (fun _ => exprMapMem_mono_tc (d := m1') (a := stRaw + 40#64) hp7.2)
      (by fperm hm7)
    have h2 := sep_mono (fun _ => exprMapMem_mono_tc (d := m2') (a := stRaw + 64#64) hp7.2)
      (by fperm h1)
    have h3 := sep_mono (fun _ => exprMapMem_mono_tc (d := m3') (a := stRaw + 88#64) hp7.2)
      (by fperm h2)
    have h4 := sep_mono (fun _ => exprMapMem_mono_tc (d := m4') (a := stRaw + 112#64) hp7.2)
      (by fperm h3)
    have h5 := sep_mono (fun _ => exprMapMem_mono_tc (d := m5') (a := stRaw + 136#64) hp7.2)
      (by fperm h4)
    have h6 := sep_mono (fun _ => exprPsetMem_mono_tc (d := p6') (a := stRaw + 160#64) hp7.2)
      (by fperm h5)
    unfold LkDecodeTcStateData.mem; dsimp only [td', Hdr] at h6 ⊢; fperm h6
  have hleAll : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st7.1 := by
    have l1 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st1.1 :=
      fun p o hp ho => hle1 p o (heapReach_mono_roots (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))))) hp) ho
    have l2 : LkHeapLeOn (HeapReach st1.1 (fun q => 0 < rest q)) st1.1 st2.1 :=
      fun p o hp ho => hle2 p o (heapReach_mono_roots (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))))) hp) ho
    have l3 : LkHeapLeOn (HeapReach st2.1 (fun q => 0 < rest q)) st2.1 st3.1 :=
      fun p o hp ho => hle3 p o (heapReach_mono_roots (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right hq)))))) hp) ho
    have l4 : LkHeapLeOn (HeapReach st3.1 (fun q => 0 < rest q)) st3.1 st4.1 :=
      fun p o hp ho => hle4 p o (heapReach_mono_roots (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right hq))))) hp) ho
    have l5 : LkHeapLeOn (HeapReach st4.1 (fun q => 0 < rest q)) st4.1 st5.1 :=
      fun p o hp ho => hle5 p o (heapReach_mono_roots (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) hp) ho
    have l6 : LkHeapLeOn (HeapReach st5.1 (fun q => 0 < rest q)) st5.1 st6.1 :=
      fun p o hp ho => hle6 p o (heapReach_mono_roots (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho
    have l7 : LkHeapLeOn (HeapReach st6.1 (fun q => 0 < rest q)) st6.1 st7.1 :=
      fun p o hp ho => hle7 p o (heapReach_mono_roots (fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
    exact lkHeapLeOn_reach_trans l1 (lkHeapLeOn_reach_trans l2 (lkHeapLeOn_reach_trans l3
      (lkHeapLeOn_reach_trans l4 (lkHeapLeOn_reach_trans l5 (lkHeapLeOn_reach_trans l6 l7)))))
  exact hQ st7 exAll td' m7 (hpAllNg.mono fun _ hq => bagAdd_pos_right hq) hleAll rfl hTc' hm7'

/-- Discharges `lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec` on ANY `sfSafeEnvInv` +
`sfSafeTcInv` state, handling BOTH matching and mismatched `env_ver`! -/
theorem sfSafeTc_syncCtxEnv_step {rt pool envRaw stRaw : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag rest) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      td'.envVer = lkTcEnvVerTag envRaw envData.ver →
      sfSafeEnvInv st' envRaw envData →
      sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      Q () m') :
    lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec (stRaw, envRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) envData.ver ⋆ Re) m := by
    obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by fperm hm :
      (td.mem st stRaw rt pool envRaw ⋆ (envData.mem st envRaw ⋆ _)) m)
    obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : envData.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Re, hRe⟩ := hEnvSep
  have hMixEq : lkSfMixEnvVer envRaw envData.ver = lkTcEnvVerTag envRaw envData.ver := rfl
  refine ⟨envRaw, td.envVer, envData.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  dsimp only; rw [hMixEq, ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
  by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw envData.ver
  · rw [ite_eq_left hv]
    refine sfSafeTc_clearCaches_step hTc (by fperm hm) fun st1 ex1 td1 m1 hp1 hle1 _ hTc1 hm1 => ?_
    have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
    have hEnv1 : sfSafeEnvInv st1 envRaw envData :=
      sfSafeEnvInv_preserve hEnv
        (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
          (hp1.mono fun _ hq => bagAdd_pos_left hq)) hwf1
    have hEnvM1 : (lkDecodeModel.inv rt st1
        (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest))) ⋆
        td1.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ F) m1 := by
      have h0 := sep_mono (fun _ => envMem_mono_tc (d := envData) (envRaw := envRaw) hp1.2)
        (by fperm hm1)
      fperm h0
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
      fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw envData.ver }
    have hTc2 : sfSafeTcInv st1 stRaw envRaw td2 := hTc1
    have hm2' : (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd td2.bag (bagAdd envData.bag rest))) ⋆
        td2.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ F) m2 := by
      have hbag : td2.bag = td1.bag := rfl
      rw [hbag]; unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2
    exact hQ st1 ex1 td2 m2 hp1 hle1 rfl hEnv1 hTc2 hm2'
  · rw [ite_eq_right hv]
    exact hQ st bagEmpty td m (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1)
      (Classical.not_not.mp hv) hEnv hTc (by rw [bagAdd_empty_left]; exact hm)

/-! ## 2. `LkTypeChecker` Allocation, Destruction, & Disjointness Lifting -/

/-- Singleton bag for a nullable pointer (`0#64` contributes `bagEmpty`). -/
@[expose] def bagOfOptPtr (p : BitVec 64) : Bag :=
  if p = 0#64 then bagEmpty else bagSingle p

/-- Root bag for the 4 temporary object fields inside an `LkTypeChecker` (`lctx.head`,
`diag.expr1`, `diag.expr2`, `diag.name`). -/
@[expose] def bagOfTcTmp (lh de1 de2 dnm : BitVec 64) : Bag :=
  bagAdd (bagOfOptPtr lh) (bagAdd (bagOfOptPtr de1) (bagAdd (bagOfOptPtr de2) (bagOfOptPtr dnm)))

/-- Discharges `lkSfAllocTcExtSpec` (`lctx = 0#64`) on `lkDecodeModel.inv` + `sfSafeEnvInv` +
`sfSafeTcInv`, covering BOTH OOM (`0#64`) AND 120 B `LkTypeChecker` initialization! -/
theorem sfSafeTc_allocTc_step {rt pool envRaw stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {safety le pad : BitVec 32} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCtxNe : ctxRaw ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hTc : sfSafeTcInv st stRaw envRaw td)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ F) m)
    (hOom : ∀ (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag rest) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      sfSafeEnvInv st' envRaw envData →
      sfSafeTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (st' : DecodeSt) (ex' : Bag)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      tcRaw ≠ 0#64 → 120 ≤ tcCap →
      lkDecodeModel.rawLive st' tcRaw 120 tcCap →
      lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag rest) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      td'.envVer = lkTcEnvVerTag envRaw envData.ver →
      sfSafeEnvInv st' envRaw envData →
      sfSafeTcInv st' stRaw envRaw td' →
      let mrd' := if mrd = 0#64 then 4096#64 else mrd
      let fuel' := if fuel = 0#64 then 100000000#64 else fuel
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64 mrd' fuel'
         0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      Q (tcRaw, ()) m') :
    lkSfAllocTcExtSpec (ctxRaw, envRaw, 0#64, safety, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfAllocTcExtSpec, lkSfAllocTcSpec]
  rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold sfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hTc.1]
  refine sfSafeTc_syncCtxEnv_step hEnv hTc (by fperm hm)
    fun st1 ex1 td1 m1 hp1 hle1 hVer1 hEnv1 hTc1 hm1 => ?_
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
  refine lkDecodeInv_mheap_malloc_eqH (sz := 120#64) (by decide) (by fperm hm1)
    (fun stO m2 hHO hpO hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hwfO : LkHeapWf stO.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
      have hEnvO : sfSafeEnvInv stO envRaw envData :=
        sfSafeEnvInv_preserve hEnv1
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))) hwfO
      have hTcO : sfSafeTcInv stO stRaw envRaw td1 :=
        sfSafeTcInv_preserve hTc1
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)))
      have h1 := sep_mono (fun _ => tcMem_mono_tc (d := td1) (stRaw := stRaw) (rt := rt)
        (pool := pool) (envRaw := envRaw) hpO.2) (by fperm hm2)
      have h2 := sep_mono (fun _ => envMem_mono_tc (d := envData) (envRaw := envRaw) hpO.2)
        (by fperm h1)
      exact hOom stO ex1 td1 m2
        (hp1.trans (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)))
        (hHO ▸ hle1) hEnvO hTcO (by fperm h2))
    fun tcRaw st2 tcCap m2 htcNe hH2 hp2 hliveTc _ hm2 => ?_
  dsimp only; rw [ite_eq_right htcNe]
  have hp02 : lkDecodeModel.PreservesRoots st st2 (bagAdd envData.bag rest) :=
    hp1.trans (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
  have hEnv2 : sfSafeEnvInv st2 envRaw envData :=
    sfSafeEnvInv_preserve hEnv1
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
        (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))) hwf2
  have hTc2 : sfSafeTcInv st2 stRaw envRaw td1 :=
    sfSafeTcInv_preserve hTc1
      (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
        (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)))
  have hm2Up : (lkDecodeModel.inv rt st2 (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest))) ⋆
      region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      td1.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ F) m2 := by
    have hm2' : (lkDecodeModel.inv rt st2 (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest))) ⋆
        region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
        (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ td1.mem st1 stRaw rt pool envRaw ⋆
         envData.mem st1 envRaw ⋆ F)) m2 := by
      change (lkDecodeModel.inv rt st2 (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest))) ⋆
        region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
        (td1.mem st1 stRaw rt pool envRaw ⋆
         (envData.mem st1 envRaw ⋆ (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ F)))) m2 at hm2
      fperm hm2
    have h1 := sep_mono (fun _ => tcMem_mono_tc (d := td1) (stRaw := stRaw) (rt := rt)
      (pool := pool) (envRaw := envRaw) hp2.2) (by fperm hm2')
    have h2 := sep_mono (fun _ => envMem_mono_tc (d := envData) (envRaw := envRaw) hp2.2)
      (by fperm h1)
    fperm h2
  obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0, de10, de20, dnm0,
    hooks0, nms0, hm2Tc⟩ := sf_region120_to_tc (tc := tcRaw) (m := m2) (by fperm hm2Up)
  refine ⟨hooks, mrd, fuel, _, by unfold sfCtxMem at hm2Tc; fperm hm2Tc, ?_⟩
  refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0, de10, de20, dnm0,
    hooks0, nms0, pool, _, by unfold LkDecodeTcStateData.mem at hm2Tc; fperm hm2Tc,
    fun m3 hm3 => ?_⟩
  dsimp only; rw [ite_eq_left rfl]
  exact hOk tcRaw tcCap st2 ex1 td1 m3 htcNe hliveTc.2.2.1 hliveTc hp02 (hH2 ▸ hle1)
    hVer1 hEnv2 hTc2
    (by unfold LkDecodeTcStateData.mem; fperm hm3)

/-- Discharges `lkSfFreeTcExtSpec` on ANY `tcRaw ≠ 0#64` (`120` B block) with arbitrary
`lctx.head` and diagnostic payloads `(de1, de2, dnm)`, preserving ALL raw blocks `q ≠ tcRaw`! -/
theorem sfSafeTc_freeTc_step {rt tcRaw stRaw lh ln lp : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fuel : BitVec 64} {err pad : BitVec 32} {de1 de2 dnm hooks nms : BitVec 64}
    {tcCap : Nat} {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (htcNe : tcRaw ≠ 0#64) (_hge120 : 120 ≤ tcCap)
    (hliveTc : lkDecodeModel.rawLive st tcRaw 120 tcCap)
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagOfTcTmp lh de1 de2 dnm) rest) ⋆
           sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
           lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q ≠ tcRaw) →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ cell64 stRaw rt ⋆ F) m' →
      Q () m') :
    lkSfFreeTcExtSpec (tcRaw, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfFreeTcExtSpec, lkSfFreeTcSpec]
  rw [ite_eq_right htcNe]
  refine ⟨stRaw, rt, _, by unfold sfTcMem at hm; fperm hm, ?_⟩
  dsimp only [lkCps, lkTcDestroyExtSpec, lkTcClearErrExtSpec]
  refine ⟨stRaw, rt, err, pad, de1, de2, dnm, _, by unfold sfTcMem at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  have optDec : ∀ {p : BitVec 64} {stX : DecodeSt} {rX : Bag} {FX : Mem 64 → Prop} {mX : Mem 64}
      {K : Post [i32]},
      (lkDecodeModel.inv rt stX (bagAdd (bagOfOptPtr p) rX) ⋆ FX) mX →
      (∀ stY exY mY, lkDecodeModel.PreservesRoots stX stY rX →
        LkHeapLeOn (HeapReach stX.1 (fun q => 0 < rX q)) stX.1 stY.1 →
        (lkDecodeModel.inv rt stY (bagAdd exY rX) ⋆ FX) mY → K (0#32, ()) mY) →
      (∀ rc stY exY mY, p ≠ 0#64 → lkDecodeModel.PreservesRoots stX stY rX →
        LkHeapLeOn (HeapReach stX.1 (fun q => 0 < rX q)) stX.1 stY.1 →
        (lkDecodeModel.inv rt stY (bagAdd exY rX) ⋆ FX) mY → K (rc, ()) mY) →
      (if p ≠ 0#64 then lkCps lkDecReachSpec (rt, p, ()) else fun K0 my => K0 (0#32, ()) my)
        K mX := fun {p stX rX FX mX K} hmX h0 hne => by
    by_cases hp : p ≠ 0#64
    · rw [ite_eq_left hp]
      have hb : bagOfOptPtr p = bagSingle p := by unfold bagOfOptPtr; rw [ite_eq_right hp]
      rw [hb] at hmX
      exact ⟨stX, rX, FX, hmX, fun rc stY exY mY hpY hleY hmY => hne rc stY exY mY hp hpY hleY hmY⟩
    · rw [ite_eq_right hp]
      have hp0 : p = 0#64 := Classical.not_not.mp hp
      have hb : bagOfOptPtr p = bagEmpty := by unfold bagOfOptPtr; rw [ite_eq_left hp0]
      rw [hb, bagAdd_empty_left] at hmX
      exact h0 stX bagEmpty mX (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ stX.1)
        (by rw [bagAdd_empty_left]; exact hmX)
  have hm1a : (lkDecodeModel.inv rt st
        (bagAdd (bagOfOptPtr de1) (bagAdd (bagOfOptPtr de2) (bagAdd (bagOfOptPtr dnm)
          (bagAdd (bagOfOptPtr lh) rest)))) ⋆
      (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F)) m1 := by
    have hb : bagAdd (bagOfTcTmp lh de1 de2 dnm) rest =
        bagAdd (bagOfOptPtr de1) (bagAdd (bagOfOptPtr de2) (bagAdd (bagOfOptPtr dnm)
          (bagAdd (bagOfOptPtr lh) rest))) := by
      unfold bagOfTcTmp; funext q; dsimp only [bagAdd]; omega
    rw [hb] at hm1; unfold sfTcMem; fperm hm1
  have step1 : ∀ st1 ex1 m2,
      lkDecodeModel.PreservesRoots st st1
        (bagAdd (bagOfOptPtr de2) (bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) rest))) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st1.1 →
      (lkDecodeModel.inv rt st1 (bagAdd ex1
          (bagAdd (bagOfOptPtr de2) (bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) rest)))) ⋆
        (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
         lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F)) m2 →
      (if de2 ≠ 0#64 then lkCps lkDecReachSpec (rt, de2, ()) else fun K0 my => K0 (0#32, ()) my)
        (fun _ m3 =>
          (if dnm ≠ 0#64 then lkCps lkDecReachSpec (rt, dnm, ()) else fun K0 my => K0 (0#32, ()) my)
            (fun _ m4 =>
              ∃ st1' rt1' R1, (cell64 tcRaw st1' ⋆ cell64 st1' rt1' ⋆ R1) m4 ∧
                lkCps lkLctxDestroyExtSpec (rt1', tcRaw + 8#64, ()) (fun () m5 =>
                  ∃ ol oh R2, (cell64 (tcRaw + 40#64) ol ⋆ cell64 (tcRaw + 104#64) oh ⋆ R2) m5 ∧
                    ∀ m6, (cell64 (tcRaw + 40#64) 0#64 ⋆ cell64 (tcRaw + 104#64) 0#64 ⋆ R2) m6 →
                      lkCps c0MheapFreeSpec (rt, tcRaw, ()) Q m6) m4) m3) m2 := by
    intro st1 ex1 m2 hp1 hle1 hm2
    have hb2 : bagAdd ex1
          (bagAdd (bagOfOptPtr de2) (bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) rest))) =
        bagAdd (bagOfOptPtr de2)
          (bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) (bagAdd ex1 rest))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb2] at hm2
    have step2 : ∀ st2 ex2 m3,
        lkDecodeModel.PreservesRoots st1 st2
          (bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) (bagAdd ex1 rest))) →
        LkHeapLeOn (HeapReach st1.1 (fun q => 0 < rest q)) st1.1 st2.1 →
        (lkDecodeModel.inv rt st2 (bagAdd ex2
            (bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) (bagAdd ex1 rest)))) ⋆
          (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
           lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F)) m3 →
        (if dnm ≠ 0#64 then lkCps lkDecReachSpec (rt, dnm, ()) else fun K0 my => K0 (0#32, ()) my)
          (fun _ m4 =>
            ∃ st1' rt1' R1, (cell64 tcRaw st1' ⋆ cell64 st1' rt1' ⋆ R1) m4 ∧
              lkCps lkLctxDestroyExtSpec (rt1', tcRaw + 8#64, ()) (fun () m5 =>
                ∃ ol oh R2, (cell64 (tcRaw + 40#64) ol ⋆ cell64 (tcRaw + 104#64) oh ⋆ R2) m5 ∧
                  ∀ m6, (cell64 (tcRaw + 40#64) 0#64 ⋆ cell64 (tcRaw + 104#64) 0#64 ⋆ R2) m6 →
                    lkCps c0MheapFreeSpec (rt, tcRaw, ()) Q m6) m4) m3 := by
      intro st2 ex2 m3 hp2 hle2 hm3
      have hb3 : bagAdd ex2 (bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) (bagAdd ex1 rest))) =
          bagAdd (bagOfOptPtr dnm) (bagAdd (bagOfOptPtr lh) (bagAdd (bagAdd ex2 ex1) rest)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb3] at hm3
      have step3 : ∀ st3 ex3 m4,
          lkDecodeModel.PreservesRoots st2 st3
            (bagAdd (bagOfOptPtr lh) (bagAdd (bagAdd ex2 ex1) rest)) →
          LkHeapLeOn (HeapReach st2.1 (fun q => 0 < rest q)) st2.1 st3.1 →
          (lkDecodeModel.inv rt st3 (bagAdd ex3
              (bagAdd (bagOfOptPtr lh) (bagAdd (bagAdd ex2 ex1) rest))) ⋆
            (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks nms ⋆
             lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F)) m4 →
          ∃ st1' rt1' R1, (cell64 tcRaw st1' ⋆ cell64 st1' rt1' ⋆ R1) m4 ∧
            lkCps lkLctxDestroyExtSpec (rt1', tcRaw + 8#64, ()) (fun () m5 =>
              ∃ ol oh R2, (cell64 (tcRaw + 40#64) ol ⋆ cell64 (tcRaw + 104#64) oh ⋆ R2) m5 ∧
                ∀ m6, (cell64 (tcRaw + 40#64) 0#64 ⋆ cell64 (tcRaw + 104#64) 0#64 ⋆ R2) m6 →
                  lkCps c0MheapFreeSpec (rt, tcRaw, ()) Q m6) m4 := by
        intro st3 ex3 m4 hp3 hle3 hm4
        have hb4 : bagAdd ex3 (bagAdd (bagOfOptPtr lh) (bagAdd (bagAdd ex2 ex1) rest)) =
            bagAdd (bagOfOptPtr lh) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hb4] at hm4
        refine ⟨stRaw, rt, _, by unfold sfTcMem at hm4; fperm hm4, ?_⟩
        refine ⟨lh, ln, lp, _,
          (by unfold sfTcMem FullWpL1Env2.sfLocalCtxMem at hm4; unfold lkLocalCtxMem; fperm hm4),
          fun m5 hm5 => ?_⟩
        have hm5a : (lkDecodeModel.inv rt st3
              (bagAdd (bagOfOptPtr lh) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest)) ⋆
            (sfTcMem tcRaw stRaw 1#64 0#64 lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64 hooks
              nms ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F)) m5 := by
          unfold lkLocalCtxMem at hm5; unfold sfTcMem FullWpL1Env2.sfLocalCtxMem; fperm hm5
        have afterLh : ∀ st4 ex4 m6,
            lkDecodeModel.PreservesRoots st3 st4 (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest) →
            LkHeapLeOn (HeapReach st3.1 (fun q => 0 < rest q)) st3.1 st4.1 →
            (lkDecodeModel.inv rt st4 (bagAdd ex4 (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest)) ⋆
              (sfTcMem tcRaw stRaw 1#64 0#64 lp ds er lps rd mrd fuel 0#32 pad 0#64 0#64 0#64
                hooks nms ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F)) m6 →
            ∃ ol oh R2, (cell64 (tcRaw + 40#64) ol ⋆ cell64 (tcRaw + 104#64) oh ⋆ R2) m6 ∧
              ∀ m7, (cell64 (tcRaw + 40#64) 0#64 ⋆ cell64 (tcRaw + 104#64) 0#64 ⋆ R2) m7 →
                lkCps c0MheapFreeSpec (rt, tcRaw, ()) Q m7 := by
          intro st4 ex4 m6 hp4 hle4 hm6
          refine ⟨lps, hooks, _, by unfold sfTcMem at hm6; fperm hm6, fun m7 hm7 => ?_⟩
          have hp04 : lkDecodeModel.PreservesRoots st st4 rest :=
            (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))).trans
              ((hp2.mono fun _ hq =>
                bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))).trans
                ((hp3.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
                  (hp4.mono fun _ hq => bagAdd_pos_right hq)))
          have hle04 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st4.1 :=
            lkHeapLeOn_reach_trans hle1 (lkHeapLeOn_reach_trans hle2
              (lkHeapLeOn_reach_trans hle3 hle4))
          have hm7Reg : (lkDecodeModel.inv rt st4
                (bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) rest) ⋆
              region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
              (cell64 stRaw rt ⋆ F)) m7 := by
            have hb5 : bagAdd ex4 (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest) =
                bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) rest := by
              funext q; dsimp only [bagAdd]; omega
            rw [hb5] at hm7
            have h0 := sf_tc_to_region120 (by unfold sfTcMem; fperm hm7 :
                (sfTcMem tcRaw stRaw 1#64 0#64 lp ds er 0#64 rd mrd fuel 0#32 pad 0#64 0#64 0#64
                  0#64 nms ⋆ _) m7)
            fperm h0
          have hlive4 : lkDecodeModel.rawLive st4 tcRaw 120 tcCap := hp04.2 tcRaw 120 tcCap hliveTc
          refine lkDecodeInv_mheap_free_eqH hlive4 hm7Reg fun st5 m8 hH5 hp5 hm8 => ?_
          have hpAll : LkDecodePreservesOn st st5 rest (fun q => q ≠ tcRaw) :=
            (LkDecodePreservesOn.of_preservesRoots hp04).trans
              (LkDecodePreservesOn.of_preservesRootsExcept
                (hp5.mono fun _ hq => bagAdd_pos_right hq) fun h => h rfl)
          exact hQ st5 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) m8 ⟨hpAll, hH5 ▸ hle04⟩
            (by fperm hm8)
        by_cases hlh : lh = 0#64
        · subst hlh
          have hb0 : bagOfOptPtr 0#64 = bagEmpty := by unfold bagOfOptPtr; simp
          rw [hb0, bagAdd_empty_left] at hm5a
          have hm5z : (lkDecodeModel.inv rt st3
              (bagAdd (bagSingle 0#64) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest)) ⋆ _) m5 :=
            sep_mono (fun _ h => lkDecodeInv_add_zero h) hm5a
          exact ⟨st3, bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest, _, hm5z,
            fun _ st4 ex4 m6 hp4 hle4 hm6 => afterLh st4 ex4 m6 hp4
              (fun p o hp ho => hle4 p o
                (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
              hm6⟩
        · have hbs : bagOfOptPtr lh = bagSingle lh := by unfold bagOfOptPtr; rw [ite_eq_right hlh]
          rw [hbs] at hm5a
          exact ⟨st3, bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) rest, _, hm5a,
            fun _ st4 ex4 m6 hp4 hle4 hm6 => afterLh st4 ex4 m6 hp4
              (fun p o hp ho => hle4 p o
                (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
              hm6⟩
      exact optDec hm3
        (fun st3 ex3 m4 hp3 hle3 hm4 => step3 st3 ex3 m4 hp3
          (fun p o hp ho => hle3 p o
            (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho) hm4)
        (fun _ st3 ex3 m4 _ hp3 hle3 hm4 => step3 st3 ex3 m4 hp3
          (fun p o hp ho => hle3 p o
            (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho) hm4)
    exact optDec hm2
      (fun st2 ex2 m3 hp2 hle2 hm3 => step2 st2 ex2 m3 hp2
        (fun p o hp ho => hle2 p o
          (heapReach_mono_roots
            (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho) hm3)
      (fun _ st2 ex2 m3 _ hp2 hle2 hm3 => step2 st2 ex2 m3 hp2
        (fun p o hp ho => hle2 p o
          (heapReach_mono_roots
            (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho) hm3)
  exact optDec hm1a
    (fun st1 ex1 m2 hp1 hle1 hm2 => step1 st1 ex1 m2 hp1
      (fun p o hp ho => hle1 p o
        (heapReach_mono_roots
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho) hm2)
    (fun _ st1 ex1 m2 _ hp1 hle1 hm2 => step1 st1 ex1 m2 hp1
      (fun p o hp ho => hle1 p o
        (heapReach_mono_roots
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho) hm2)

/-- Convert `lkExprMapSlotsMem` to a contiguous byte region `region es (slots.length * 24)`. -/
theorem lkExprMapSlotsMem_to_region_tc {es : BitVec 64} :
    ∀ (ss : List LkExprMapSlot) {m : Mem 64},
      ss.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem es ss m → region es (ss.length * 24) m
  | [], _, _, hm => by simpa [lkExprMapSlotsMem, region_zero] using hm
  | s :: ss, m, hfit, hm => by
    simp only [lkExprMapSlotsMem, List.length_cons] at hfit hm ⊢
    have h1 := sep_mono (fun _ => lkExprMapSlot_to_region24_tc) hm
    have h2 := sep_mono_r (fun _ hr => lkExprMapSlotsMem_to_region_tc ss (by omega) hr) h1
    have hmg := sf_region_merge (a := es) (n₁ := 24) (n₂ := ss.length * 24) (by omega)
      (by fperm h2 : (region es 24 ⋆ region (es + 24#64) (ss.length * 24) ⋆ emp) m)
    rw [sep_emp, show 24 + ss.length * 24 = (ss.length + 1) * 24 by omega] at hmg; exact hmg

/-- Convert `lkExprPsetSlotsMem` to a contiguous byte region `region es (slots.length * 32)`. -/
theorem lkExprPsetSlotsMem_to_region_tc {es : BitVec 64} :
    ∀ (ss : List LkExprPsetSlot) {m : Mem 64},
      ss.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem es ss m → region es (ss.length * 32) m
  | [], _, _, hm => by simpa [lkExprPsetSlotsMem, region_zero] using hm
  | s :: ss, m, hfit, hm => by
    simp only [lkExprPsetSlotsMem, List.length_cons] at hfit hm ⊢
    have h1 := sep_mono (fun _ => lkExprPsetSlot_to_region32_tc) hm
    have h2 := sep_mono_r (fun _ hr => lkExprPsetSlotsMem_to_region_tc ss (by omega) hr) h1
    have hmg := sf_region_merge (a := es) (n₁ := 32) (n₂ := ss.length * 32) (by omega)
      (by fperm h2 : (region es 32 ⋆ region (es + 32#64) (ss.length * 32) ⋆ emp) m)
    rw [sep_emp, show 32 + ss.length * 32 = (ss.length + 1) * 32 by omega] at hmg; exact hmg

/-- Disjointness of all backing-array raw pointers inside `td.mem` and `envData.mem` from any
spatially separated block `R_blk` covering `blk`. -/
theorem lkDecode_td_env_ne_of_disj {st : DecodeSt} {rt pool envRaw stRaw blk : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {R_blk R_rest : Mem 64 → Prop}
    {m : Mem 64} (hEnv : sfSafeEnvInv st envRaw envData)
    (hBlk : ∀ mB, R_blk mB → blk ∈ mB)
    (hm : (R_blk ⋆ td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ R_rest) m) :
    (td.c0.es ≠ 0#64 → td.c0.es ≠ blk) ∧
    (td.c1.es ≠ 0#64 → td.c1.es ≠ blk) ∧
    (td.c2.es ≠ 0#64 → td.c2.es ≠ blk) ∧
    (td.c3.es ≠ 0#64 → td.c3.es ≠ blk) ∧
    (td.c4.es ≠ 0#64 → td.c4.es ≠ blk) ∧
    (td.s0.es ≠ 0#64 → td.s0.es ≠ blk) ∧
    (td.s1.es ≠ 0#64 → td.s1.es ≠ blk) ∧
    (envData.es ≠ 0#64 → envData.es ≠ blk) := by
  have hMapNe : ∀ {d0 : LkDecodeExprMapData} {a : BitVec 64} {R0 : Mem 64 → Prop},
      (R_blk ⋆ d0.mem st a ⋆ R0) m → d0.es ≠ 0#64 → d0.es ≠ blk := fun {d0 a R0} hsep hne => by
    symm
    refine sep_disjoint_mem_ne (by fperm hsep : (R_blk ⋆ (d0.mem st a ⋆ R0)) m)
      hBlk fun _ hQ0 => sep_mem_of_left hQ0 fun _ hm0 => by
        unfold LkDecodeExprMapData.mem at hm0; rw [ite_eq_right hne] at hm0
        cases htk : d0.tokEs with
        | none => rw [htk] at hm0; exact False.elim hm0
        | some sz =>
          rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
          refine sep_mem_of_left (by fperm hms :
            ((lkExprMapSlotsMem d0.es d0.slots ⋆
              lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 24) sz) ⋆ _) _) fun _ hS => ?_
          exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
            have hr := lkExprMapSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hPsetNe : ∀ {d0 : LkDecodeExprPsetData} {a : BitVec 64} {R0 : Mem 64 → Prop},
      (R_blk ⋆ d0.mem st a ⋆ R0) m → d0.es ≠ 0#64 → d0.es ≠ blk := fun {d0 a R0} hsep hne => by
    symm
    refine sep_disjoint_mem_ne (by fperm hsep : (R_blk ⋆ (d0.mem st a ⋆ R0)) m)
      hBlk fun _ hQ0 => sep_mem_of_left hQ0 fun _ hm0 => by
        unfold LkDecodeExprPsetData.mem at hm0; rw [ite_eq_right hne] at hm0
        cases htk : d0.tokEs with
        | none => rw [htk] at hm0; exact False.elim hm0
        | some sz =>
          rw [htk] at hm0; rcases hm0 with ⟨hsl, hfit, hlv, hms⟩
          refine sep_mem_of_left (by fperm hms :
            ((lkExprPsetSlotsMem d0.es d0.slots ⋆
              lkDecodeModel.rawSlack d0.es (d0.cap.toNat * 32) sz) ⋆ _) _) fun _ hS => ?_
          exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
            have hr := lkExprPsetSlotsMem_to_region_tc d0.slots (by omega) hs; rwa [hsl] at hr) hS)
  have hEnvNe : envData.es ≠ 0#64 → envData.es ≠ blk := fun hne => by
    symm
    refine sep_disjoint_mem_ne (by fperm hm : (R_blk ⋆ (envData.mem st envRaw ⋆ _)) m)
      hBlk fun _ hQ0 => sep_mem_of_left hQ0 fun _ hm0 => by
        unfold LkDecodeEnvData.mem at hm0
        obtain ⟨_, _, hclt, _, _, htok, hsl, _, _, _, _, _, _⟩ := hEnv.2.2 hne
        rw [ite_eq_right hne, htok] at hm0; rcases hm0 with ⟨_, hlv, hms⟩
        refine sep_mem_of_left (by fperm hms :
          ((lkEnvSlots envData.es envData.slots ⋆
            lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32)
              (allocCap (envData.cap.toNat * 32))) ⋆ _) _) fun _ hS => ?_
        exact lkDecodeRawLive_region_mem_base hlv (sep_mono (fun _ hs => by
          have hr := lkEnvSlots_to_region envData.es envData.slots (by omega) hs
          rwa [hsl] at hr) hS)
  have hmU := hm; unfold LkDecodeTcStateData.mem at hmU
  exact ⟨hMapNe (d0 := td.c0) (a := stRaw + 40#64) (by fperm hmU),
         hMapNe (d0 := td.c1) (a := stRaw + 64#64) (by fperm hmU),
         hMapNe (d0 := td.c2) (a := stRaw + 88#64) (by fperm hmU),
         hMapNe (d0 := td.c3) (a := stRaw + 112#64) (by fperm hmU),
         hMapNe (d0 := td.c4) (a := stRaw + 136#64) (by fperm hmU),
         hPsetNe (d0 := td.s0) (a := stRaw + 160#64) (by fperm hmU),
         hPsetNe (d0 := td.s1) (a := stRaw + 184#64) (by fperm hmU),
         hEnvNe⟩

/-- Lift `td.mem` and `envData.mem` from `st` to `st'` whenever each of their backing-array
pointers satisfies a raw-liveness-preserving predicate `Keep`. -/
theorem lkDecode_td_env_mono_of_raw {st st' : DecodeSt} {rt pool envRaw stRaw : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {Keep : BitVec 64 → Prop}
    (hRaw : ∀ p sz tk, Keep p →
      lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    (hK : (td.c0.es ≠ 0#64 → Keep td.c0.es) ∧
          (td.c1.es ≠ 0#64 → Keep td.c1.es) ∧
          (td.c2.es ≠ 0#64 → Keep td.c2.es) ∧
          (td.c3.es ≠ 0#64 → Keep td.c3.es) ∧
          (td.c4.es ≠ 0#64 → Keep td.c4.es) ∧
          (td.s0.es ≠ 0#64 → Keep td.s0.es) ∧
          (td.s1.es ≠ 0#64 → Keep td.s1.es) ∧
          (envData.es ≠ 0#64 → Keep envData.es)) :
    (∀ mx, td.mem st stRaw rt pool envRaw mx → td.mem st' stRaw rt pool envRaw mx) ∧
    (∀ mx, envData.mem st envRaw mx → envData.mem st' envRaw mx) := by
  have hMapM : ∀ {d0 : LkDecodeExprMapData} {a : BitVec 64} {mx : Mem 64},
      (d0.es ≠ 0#64 → Keep d0.es) → d0.mem st a mx → d0.mem st' a mx := fun {d0 a mx} hk h0 => by
    unfold LkDecodeExprMapData.mem at h0 ⊢
    by_cases hne : d0.es = 0#64
    · rw [ite_eq_left hne] at h0 ⊢; exact h0
    · rw [ite_eq_right hne] at h0 ⊢
      cases htk : d0.tokEs with
      | none => rw [htk] at h0; exact False.elim h0
      | some sz =>
        rw [htk] at h0; exact ⟨h0.1, h0.2.1, hRaw _ _ _ (hk hne) h0.2.2.1, h0.2.2.2⟩
  have hPsetM : ∀ {d0 : LkDecodeExprPsetData} {a : BitVec 64} {mx : Mem 64},
      (d0.es ≠ 0#64 → Keep d0.es) → d0.mem st a mx → d0.mem st' a mx := fun {d0 a mx} hk h0 => by
    unfold LkDecodeExprPsetData.mem at h0 ⊢
    by_cases hne : d0.es = 0#64
    · rw [ite_eq_left hne] at h0 ⊢; exact h0
    · rw [ite_eq_right hne] at h0 ⊢
      cases htk : d0.tokEs with
      | none => rw [htk] at h0; exact False.elim h0
      | some sz =>
        rw [htk] at h0; exact ⟨h0.1, h0.2.1, hRaw _ _ _ (hk hne) h0.2.2.1, h0.2.2.2⟩
  refine ⟨fun mx hT => ?_, fun mx hE => ?_⟩
  · unfold LkDecodeTcStateData.mem at hT ⊢
    have h1 := sep_mono (fun _ => hMapM hK.1) (by fperm hT)
    have h2 := sep_mono (fun _ => hMapM hK.2.1) (by fperm h1)
    have h3 := sep_mono (fun _ => hMapM hK.2.2.1) (by fperm h2)
    have h4 := sep_mono (fun _ => hMapM hK.2.2.2.1) (by fperm h3)
    have h5 := sep_mono (fun _ => hMapM hK.2.2.2.2.1) (by fperm h4)
    have h6 := sep_mono (fun _ => hPsetM hK.2.2.2.2.2.1) (by fperm h5)
    have h7 := sep_mono (fun _ => hPsetM hK.2.2.2.2.2.2.1) (by fperm h6)
    fperm h7
  · unfold LkDecodeEnvData.mem at hE ⊢
    by_cases hne : envData.es = 0#64
    · rw [ite_eq_left hne] at hE ⊢; exact hE
    · rw [ite_eq_right hne] at hE ⊢
      cases htk : envData.tokEs with
      | none => rw [htk] at hE; exact False.elim hE
      | some sz =>
        rw [htk] at hE; exact ⟨hE.1, hRaw _ _ _ (hK.2.2.2.2.2.2.2 hne) hE.2.1, hE.2.2⟩

/-- Convenience wrapper around `sfSafeTc_freeTc_step` that automatically lifts `td.mem` and
`envData.mem` across freeing `tcRaw` and preserves `sfSafeEnvInv` & `sfSafeTcInv`! -/
theorem sfSafeTc_freeTc_envTc {rt pool envRaw stRaw tcRaw lh ln lp : BitVec 64}
    {ds er : BitVec 32} {lps rd mrd fuel : BitVec 64} {err pad : BitVec 32}
    {de1 de2 dnm hooks nms : BitVec 64} {tcCap : Nat}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (htcNe : tcRaw ≠ 0#64) (_hge120 : 120 ≤ tcCap)
    (hliveTc : lkDecodeModel.rawLive st tcRaw 120 tcCap)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagOfTcTmp lh de1 de2 dnm)
             (bagAdd td.bag (bagAdd envData.bag rest))) ⋆
           sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
           lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd td.bag (bagAdd envData.bag rest))
        (fun q => q ≠ tcRaw) →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td.bag (bagAdd envData.bag rest))) ⋆
       td.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      Q () m') :
    lkSfFreeTcExtSpec (tcRaw, ()) m Q (fun _ _ _ _ => False) := by
  have hNe := lkDecode_td_env_ne_of_disj hEnv
    (R_blk := sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap)
    (fun _ hT => lkDecodeRawLive_region_mem_base hliveTc (sf_tc_to_region120 hT))
    (by fperm hm)
  have hmU := hm; unfold LkDecodeTcStateData.mem at hmU
  refine sfSafeTc_freeTc_step htcNe _hge120 hliveTc (by fperm hmU) fun st' ex' m' hp' hm' => ?_
  have hwf' : LkHeapWf st'.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm')).2.2.1
  have hEnv' : sfSafeEnvInv st' envRaw envData :=
    sfSafeEnvInv_preserve hEnv
      (hp'.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))
        (fun _ h => False.elim h)) hwf'
  have hTc' : sfSafeTcInv st' stRaw envRaw td :=
    sfSafeTcInv_preserve hTc
      (hp'.1.mono (fun _ hq => bagAdd_pos_left hq) (fun _ h => False.elim h))
  have ⟨hTdM, hEnvM⟩ := lkDecode_td_env_mono_of_raw
    (st := st) (st' := st') (rt := rt) (pool := pool)
    (envRaw := envRaw) (stRaw := stRaw) (envData := envData) (td := td) (Keep := fun q => q ≠ tcRaw)
    hp'.1.2 hNe
  have hm1 : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td.bag (bagAdd envData.bag rest))) ⋆
      td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ F) m' := by
    unfold LkDecodeTcStateData.mem; fperm hm'
  have hm2 := sep_mono hTdM (by fperm hm1)
  have hm3 := sep_mono hEnvM (by fperm hm2)
  exact hQ st' ex' m' hp' hEnv' hTc' (by fperm hm3)

/-! ## 3. Clean `SfTcCoreTotalSafe` Boundary & Helpers -/

theorem lkSfTcErrToAdErr_eq_zero_of_eq {e : BitVec 32} (h : lkSfTcErrToAdErr e = 0#32) :
    e = 0#32 := by
  unfold lkSfTcErrToAdErr at h
  by_cases h13 : e.ule 13#32 = true
  · rwa [ite_eq_left h13] at h
  · rw [ite_eq_right h13] at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h <;> cases h

theorem sf_region56_to_indOps {ops : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region ops 56 ⋆ R) m) :
    ∃ f0 f1 f2 f3 f4 f5 f6, (lkSfIndTcOpsMem ops f0 f1 f2 f3 f4 f5 f6 ⋆ R) m := by
  obtain ⟨vs, hl, hvs⟩ := sf_region_split_u64s (base := ops) (n := 7) (m := m) (by decide) hm
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hl)
  refine ⟨v0, v1, v2, v3, v4, v5, v6, ?_⟩
  unfold lkSfIndTcOpsMem; simp only [array64, BitVec.add_assoc] at hvs ⊢; fperm hvs

theorem sf_indOps_to_region56 {ops f0 f1 f2 f3 f4 f5 f6 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkSfIndTcOpsMem ops f0 f1 f2 f3 f4 f5 f6 ⋆ R) m) :
    (region ops 56 ⋆ R) m := by
  unfold lkSfIndTcOpsMem at hm
  have h1 : (array64 ops [f0, f1, f2, f3, f4, f5, f6] ⋆ R) m := by
    simp only [array64, BitVec.add_assoc]; fperm hm
  exact sf_array64_to_region (m := m) (by simp) h1

/-- Exact read-only code-address witness for the 6 `lk_sf_ind_*` callbacks needed by
`lk_sf_ad_add_inductive_run` (discharged unconditionally by any `RoConformsAt lkSfFullMod ro`). -/
structure SfIndCbAddrs (ro : RoState) where
  pWhnf : BitVec 64
  pInf : BitVec 64
  pChk : BitVec 64
  pEs : BitVec 64
  pEt : BitVec 64
  pDeq : BitVec 64
  hWhnf : ro.codeAddr "lk_sf_ind_whnf" = some pWhnf
  hInf : ro.codeAddr "lk_sf_ind_infer" = some pInf
  hChk : ro.codeAddr "lk_sf_ind_check" = some pChk
  hEs : ro.codeAddr "lk_sf_ind_ensure_sort" = some pEs
  hEt : ro.codeAddr "lk_sf_ind_ensure_type" = some pEt
  hDeq : ro.codeAddr "lk_sf_ind_is_def_eq" = some pDeq

/-- **Minimal Deep-TC & Inductive Engine Total Memory-Safety Boundary (`SfTcCoreTotalSafe`):**
factors ONLY the 4 mutually recursive Layer-2 type-checker entrypoints (`lk_tc_check`,
`lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq` in `sfCanonΓ2`) and
`lk_env_add_inductive` (in `sfCanonΓ3aIndPre`) for arbitrary (possibly ill-typed, OOM, fuel-, or
rec-depth-exhausted!) decoded ASTs. Everything surrounding them (`lk_sf_check_decl_hooks`,
`lk_env_add_decl`, all 7 declaration handlers, all `LkEnv` mutations, all `LkTcState` /
`LkTypeChecker` / `lk_sf_ad_*` wrappers, and all OOM rollbacks) is proved 100% unconditionally from
real compiled C0! -/
structure SfTcCoreTotalSafe
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env)
    (modeV : Bool) (ro : RoState) (rt : BitVec 64) where
  S_tcCheck : Spec [i64, i64, i64] [i64]
  S_tcEnsureSort : Spec [i64, i64, i64] [i64]
  S_tcIsProp : Spec [i64, i64] [i32]
  S_tcIsDefEq : Spec [i64, i64, i64] [i32]
  S_envAddInd : Spec [i64, i64, i64, i64, i64] [i32]
  hChkM : SpecMono S_tcCheck
  hEsM : SpecMono S_tcEnsureSort
  hIpM : SpecMono S_tcIsProp
  hDeqM : SpecMono S_tcIsDefEq
  hAddIndM : SpecMono S_envAddInd
  hChkHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has "lk_tc_check" S_tcCheck
  hEsHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_ensure_sort" S_tcEnsureSort
  hIpHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_is_prop" S_tcIsProp
  hDeqHas : (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_tc_is_def_eq" S_tcIsDefEq
  hAddIndHas : (sfCanonΓ3aIndPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro).Has
    "lk_env_add_inductive" S_envAddInd
  hChkSafe : ∀ {envRaw stRaw tcRaw mrd fuel e lps : BitVec 64} {safety : BitVec 32}
      {eV : LkExpr} {lpsV : List LkName} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 e eV → LiveLpsIn st.1 lps lpsV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) e →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) lps →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 64) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (err' = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest))))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcCheck (tcRaw, e, lps, ()) m Q (fun _ _ _ _ => False)
  hEsSafe : ∀ {envRaw stRaw tcRaw mrd fuel se oe : BitVec 64} {safety : BitVec 32}
      {seV oeV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 se seV → LiveExprIn st.1 oe oeV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) se →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) oe →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 64) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (err' = 0#32 ∧ r ≠ 0#64 → ∃ eOut, LiveExprIn st'.1 r eOut) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfOptPtr r) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest))))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcEnsureSort (tcRaw, se, oe, ()) m Q (fun _ _ _ _ => False)
  hIpSafe : ∀ {envRaw stRaw tcRaw mrd fuel ty : BitVec 64} {safety : BitVec 32}
      {tyV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 ty tyV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) ty →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 32) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcIsProp (tcRaw, ty, ()) m Q (fun _ _ _ _ => False)
  hDeqSafe : ∀ {envRaw stRaw tcRaw mrd fuel t s : BitVec 64} {safety : BitVec 32}
      {tV sV : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      rt ≠ 0#64 → tcRaw ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw envData.ver →
      LiveExprIn st.1 t tV → LiveExprIn st.1 s sV →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) t →
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q) s →
      (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m →
      (∀ (r : BitVec 32) (lh ln lp : BitVec 64) (ds er : BitVec 32)
          (lps' rd' mrd' fuel' : BitVec 64) (err' pad' : BitVec 32)
          (de1 de2 dnm hooks' nms' : BitVec 64)
          (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesReach st st' (bagAdd envData.bag rest)
          (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td' →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagOfTcTmp lh de1 de2 dnm)
              (bagAdd td'.bag (bagAdd envData.bag rest)))) ⋆
         sfTcMem tcRaw stRaw lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
         td'.mem st' stRaw rt 0#64 envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
        Q (r, ()) m') →
      S_tcIsDefEq (tcRaw, t, s, ()) m Q (fun _ _ _ _ => False)
  hAddIndSafe : ∀ {envRaw indSt indCtx indOps decl pM pF : BitVec 64}
      {iAddrs : SfIndCbAddrs ro} {lps : List LkName} {nP : Nat} {tys : List LkInductiveType}
      {isU : Bool} {envData : LkDecodeEnvData} {indTd : LkDecodeTcStateData}
      {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
      rt ≠ 0#64 → indCtx ≠ 0#64 → indOps ≠ 0#64 →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st indSt envRaw indTd →
      LiveDeclIn st.1 decl (.inductDecl lps nP tys isU) →
      HeapReach st.1 (fun q => 0 < rest q) decl →
      (lkDecodeModel.inv rt st (bagAdd indTd.bag (bagAdd envData.bag rest)) ⋆
       indTd.mem st indSt rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆
       lkSfCtxMem indCtx indSt 0#64 pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
         iAddrs.pDeq indCtx ⋆ F) m →
      (∀ (irc innerErr : BitVec 32) (st' : DecodeSt) (ex' : Bag)
          (envData' : LkDecodeEnvData) (indTd' : LkDecodeTcStateData) (m' : Mem 64),
        LkDecodePreservesOn st st' rest
          (fun q => q = indSt ∨ q = indCtx ∨ q = indOps ∨ q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd indTd'.bag (bagAdd envData'.bag rest))) ⋆
         indTd'.mem st' indSt rt 0#64 envRaw ⋆ envData'.mem st' envRaw ⋆
         lkSfCtxMem indCtx indSt 0#64 pM pF innerErr 0#32 ⋆
         lkSfIndTcOpsMem indOps iAddrs.pWhnf iAddrs.pInf iAddrs.pChk iAddrs.pEs iAddrs.pEt
           iAddrs.pDeq indCtx ⋆ F) m' →
        Q (irc, ()) m') →
      S_envAddInd (rt, 0#64, envRaw, decl, indOps, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfSafeExprMap_clear_step
#assert_std3 sfSafeExprPset_clear_step
#assert_std3 sfSafeTc_clearCaches_step
#assert_std3 sfSafeTc_syncCtxEnv_step
#assert_std3 bagOfOptPtr
#assert_std3 bagOfTcTmp
#assert_std3 sfSafeTc_allocTc_step
#assert_std3 sfSafeTc_freeTc_step
#assert_std3 lkExprMapSlotsMem_to_region_tc
#assert_std3 lkExprPsetSlotsMem_to_region_tc
#assert_std3 lkDecode_td_env_ne_of_disj
#assert_std3 lkDecode_td_env_mono_of_raw
#assert_std3 sfSafeTc_freeTc_envTc
#assert_std3 lkSfTcErrToAdErr_eq_zero_of_eq
#assert_std3 sf_region56_to_indOps
#assert_std3 sf_indOps_to_region56
#assert_std3 SfIndCbAddrs
#assert_std3 SfTcCoreTotalSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTc
