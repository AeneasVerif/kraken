/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Tests & 14-Array C0 Benchmark for `FrameCalcExt.StateLens`

Exercises:
1. `Ws.Schema` / `Ws.Store`, `Ws.focus{1,2,3,Rest1}` / `unfocus*`, `SetLens.withSlice*` /
   `updateSlice*` over a 14-slice workspace (`8` `u64` + `5` `u32` + `1` `bytes`).
2. `c0_state_lens!`, `focus_slice` / `focus_field`, `unfocus_slice` / `unfocus_field`
   (`by` & `sym`).
3. `fbox_ctx` / `funbox_ctx` (auto + explicit) and `@[frameproc]` auto-carve on `Ws.At`.
4. 14-array C0 `while` loop + LE `u32` byte-store (`fc_budget`, `0` `maxHeartbeats` bumps).
5. `#assert_std3` purity checks (`<= std3`, `0` sorry, `0` unsafe).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.FrameCalcStateLensTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. `Ws.Schema` / `Ws.Store` & `SetLens` Kernel Laws (14-Slice Workspace) -/

private inductive Tag14
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12 | s13
  deriving DecidableEq, Repr

private def Tag14.all : List Tag14 :=
  [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11, .s12, .s13]

private theorem Tag14.all_nodup : Tag14.all.Nodup := by decide
private theorem Tag14.mem_all (t : Tag14) : t ∈ Tag14.all := by cases t <;> decide

@[reducible] private def Tag14.val : Tag14 → Type
  | .s13 => List UInt8
  | .s8 | .s9 | .s10 | .s11 | .s12 => List (BitVec 32)
  | _ => List (BitVec 64)

@[reducible] private def schema14 (p : Tag14 → BitVec 64) : Ws.Schema Tag14 where
  tags := Tag14.all
  nodup := Tag14.all_nodup
  Val := Tag14.val
  atom := fun
    | .s0, v => array64 (p .s0) v
    | .s1, v => array64 (p .s1) v
    | .s2, v => array64 (p .s2) v
    | .s3, v => array64 (p .s3) v
    | .s4, v => array64 (p .s4) v
    | .s5, v => array64 (p .s5) v
    | .s6, v => array64 (p .s6) v
    | .s7, v => array64 (p .s7) v
    | .s8, v => array (t := i32) (p .s8) v
    | .s9, v => array (t := i32) (p .s9) v
    | .s10, v => array (t := i32) (p .s10) v
    | .s11, v => array (t := i32) (p .s11) v
    | .s12, v => array (t := i32) (p .s12) v
    | .s13, v => bytes (p .s13) v

private theorem schema_store_laws_test (p : Tag14 → BitVec 64) (st : Ws.Store (schema14 p))
    (v0 : List (BitVec 64)) (v13 : List UInt8) :
    ((st.set .s0 v0).set .s13 v13).get .s0 = v0 ∧
    ((st.set .s0 v0).set .s13 v13).get .s13 = v13 ∧
    ((st.set .s0 v0).set .s13 v13).get .s5 = st.get .s5 := by
  simp

private theorem schema_rest_carve_roundtrip_test (p : Tag14 → BitVec 64)
    (st : Ws.Store (schema14 p)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((schema14 p).At st ⋆ R) m) :
    ((schema14 p).At st ⋆ R) m := by
  let L := (schema14 p).toSetLens.toStateLens
  have h1 := Ws.focus1_mem (L := L) (i := .s0) (Tag14.mem_all .s0) hm
  rw [Ws.focusRest1 L st [.s0] (Tag14.mem_all .s8) (by decide)] at h1
  rw [← Ws.focusRest1 L st [.s0] (Tag14.mem_all .s8) (by decide)] at h1
  exact Ws.unfocus1_mem (L := L) (i := .s0) (Tag14.mem_all .s0)
    (Ws.AgreeOutside.refl L [.s0] st) h1

private theorem setlens_withSlice_readWrite_test (p : Tag14 → BitVec 64)
    (st : Ws.Store (schema14 p)) (v0 : List (BitVec 64)) (v1 : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64) (hm : ((schema14 p).At st ⋆ R) m)
    (hv0 : array64 (p .s0) v0 = array64 (p .s0) (st.get .s0))
    (hv1 : array64 (p .s1) v1 = array64 (p .s1) (st.get .s1)) :
    ∃ a b, (a = v0 ∧ b = v1) ∧ ((schema14 p).At ((st.set .s0 a).set .s1 b) ⋆ R) m := by
  refine SetLens.withSlice2 (L := (schema14 p).toSetLens) (i := .s0) (j := .s1)
    (P := fun a b => a = v0 ∧ b = v1) (Tag14.mem_all .s0) (Tag14.mem_all .s1) (by decide) hm ?_
  intro F hF
  refine ⟨v0, v1, ⟨rfl, rfl⟩, ?_⟩
  change (array64 (p .s0) v0 ⋆ (array64 (p .s1) v1 ⋆ F)) m
  change (array64 (p .s0) (st.get .s0) ⋆ (array64 (p .s1) (st.get .s1) ⋆ F)) m at hF
  rwa [hv0, hv1]

/-! ## 2. `c0_state_lens!`, Tactics (`focus_slice`, `unfocus_slice`, `fbox_ctx`), `@[frameproc]` -/

private c0_state_lens! Ws14
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : BitVec 64) where
  [a0 : u64 at p0, a1 : u64 at p1, a2 : u64 at p2, a3 : u64 at p3,
   a4 : u64 at p4, a5 : u64 at p5, a6 : u64 at p6, a7 : u64 at p7,
   b0 : u32 at p8, b1 : u32 at p9, b2 : u32 at p10, b3 : u32 at p11,
   b4 : u32 at p12, pk : bytes at p13]

private theorem ws14_focus_unfocus1_by_test
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : BitVec 64)
    (s : Ws14) (a0' : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hswap : array64 p0 s.a0 = array64 p0 a0')
    (hm : (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m) :
    (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 (s.set .a0 a0') ⋆ R) m := by
  focus_slice .a0 at hm
  rw [hswap] at hm
  unfocus_slice at hm
  exact hm

private theorem ws14_focus_unfocus2_sym_test
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : BitVec 64)
    (s : Ws14) (b0' : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hswap : array (t := i32) p8 s.b0 = array (t := i32) p8 b0')
    (hm : (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m) :
    (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 (s.set .b0 b0') ⋆ R) m := by
  sym =>
    focus_field [.a0, .b0] at hm
    ftactic => rw [hswap] at hm
    unfocus_field at hm
    tactic => exact hm

private theorem ws14_focus_unfocus3_test
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : BitVec 64)
    (s : Ws14) (a1' : List (BitVec 64)) (pk' : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h1 : array64 p1 s.a1 = array64 p1 a1') (h2 : bytes p13 s.pk = bytes p13 pk')
    (hm : (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m) :
    (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
      ((s.set .a1 a1').set .pk pk') ⋆ R) m := by
  focus_slice [.a1, .b0, .pk] at hm
  rw [h1, h2] at hm
  unfocus_slice at hm
  exact hm

private theorem ws14_focus_rest_and_explicit_unfocus_test
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : BitVec 64)
    (s : Ws14) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m) :
    (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m := by
  focus_slice .a0 at hm
  focus_slice .a4 at hm
  unfocus_slice (s' := s) at hm
  exact hm

private theorem fbox_funbox_ctx_test
    (s : Ws14) (_h1 : ∀ k < 1000, (s.a1.getD k 0#64).toNat ≤ 2 ^ 60)
    (_h2 : ∀ k < 1000, (s.a2.getD k 0#64).toNat ≤ 2 ^ 60)
    (_h3 : ∀ k < 1000, (s.b1.getD k 0#32).toNat < 100)
    (hk : s.a0.length = 8) : s.a0.length = 8 ∧ s.b1.getD 5 0#32 = s.b1.getD 5 0#32 := by
  fbox_ctx hbox (keep := [hk])
  have hlen : s.a0.length = 8 := hk
  funbox_ctx hbox => [_hq1, _hq2, _hq3]
  exact ⟨hlen, rfl⟩

/-! ## 3. C0 Programs: Single-Slice Auto-Carve & 14-Array `while` Loop + `u32` Byte-Store -/

c0_decl! stateLensBenchMod "
u64 ws14_touch_one(
    u64 *a0, u64 *a1, u64 *a2, u64 *a3, u64 *a4, u64 *a5, u64 *a6, u64 *a7,
    u32 *b0, u32 *b1, u32 *b2, u32 *b3, u32 *b4, u8 *pk) {
  u64 v = a3[0];
  b2[0] = (u32)v;
  return v;
}

void ws14_pack_loop(
    u64 *a0, u64 *a1, u64 *a2, u64 *a3, u64 *a4, u64 *a5, u64 *a6, u64 *a7,
    u32 *b0, u32 *b1, u32 *b2, u32 *b3, u32 *b4, u8 *pk, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    u64 x = a0[i];
    u32 w = b0[i] + (u32)x;
    a0[i] = x + 1ULL;
    u64 off = i * 4ULL;
    pk[off] = (u8)(w & (u32)255);
    pk[off + 1ULL] = (u8)((w >> (u32)8) & (u32)255);
    pk[off + 2ULL] = (u8)((w >> (u32)16) & (u32)255);
    pk[off + 3ULL] = (u8)((w >> (u32)24) & (u32)255);
    i = i + 1ULL;
  }
}
"

private theorem frameproc_autocarve_c0_test (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : BitVec 64)
    (s : Ws14) (R : Mem 64 → Prop) (m : Mem 64)
    (ha3 : 0 < s.a3.length) (hb2 : 0 < s.b2.length)
    (hm : (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m) :
    Func.wp Γ ws14_touch_one_body
      (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, ()) m
      (fun r m' => ∃ s' : Ws14, r.1 = s.a3[0] ∧
        (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s' ⋆ R) m') X := by
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i _m' _pk hpk_eq _hpk_len hm'
      rw [hpk_eq] at hm'
      exact ⟨s.set .b2 (s.b2.set 0 (BitVec.setWidth 32 s.a3[0])), rfl, hm'⟩

fc_budget 40000 in
theorem ws14_pack_loop_safe (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 n : BitVec 64)
    (s : Ws14) (R : Mem 64 → Prop) (m : Mem 64)
    (ha0 : s.a0.length = n.toNat) (hb0 : s.b0.length = n.toNat) (hpk : s.pk.length = 4 * n.toNat)
    (hn : 4 * n.toNat < 2 ^ 61)
    (hinv1 : ∀ k < 1000, (s.a1.getD k 0#64).toNat < 2 ^ 60)
    (hinv2 : ∀ k < 1000, (s.a2.getD k 0#64).toNat < 2 ^ 60)
    (hinv3 : ∀ k < 1000, (s.a4.getD k 0#64).toNat < 2 ^ 60)
    (hinv4 : ∀ k < 1000, (s.b1.getD k 0#32).toNat < 2 ^ 30)
    (hinv5 : ∀ k < 1000, (s.b3.getD k 0#32).toNat < 2 ^ 30)
    (hm : (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m) :
    Func.wp Γ ws14_pack_loop_body
      (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, n, ()) m
      (fun _ m' => ∃ (a0' : List (BitVec 64)) (pk' : List UInt8),
        a0'.length = n.toNat ∧ pk'.length = 4 * n.toNat ∧
        (∀ k < 1000, (s.a1.getD k 0#64).toNat < 2 ^ 60) ∧
        (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
          ((s.set .a0 a0').set .pk pk') ⋆ R) m') X := by
  fbox_ctx hbox := [hinv1, hinv2, hinv3, hinv4, hinv5]
  focus_slice [.a0, .b0, .pk] at hm
  sym =>
    fsteps_nogrp
    fwhile
      (proj := fun st : BitVec 64 × List (BitVec 64) × List UInt8 => (st.1, ()))
      (μ := fun st => n.toNat - st.1.toNat)
      (inv := fun st => st.2.1.length = n.toNat ∧ st.2.2.length = 4 * n.toNat ∧
        st.1.toNat ≤ n.toNat)
      (mem := fun st => array64 p0 st.2.1 ⋆ (array (t := i32) p8 s.b0 ⋆ bytes p13 st.2.2))
      (R := Ws.Rest (Ws14.lens p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13).toStateLens s
        [.a0, .b0, .pk] ⋆ R)
    · fsteps_nogrp
      ftactic =>
        rename_i _J hJ
        refine hJ (0#64, s.a0, s.pk) m ?_ ?_
      · tactic => exact ⟨ha0, hpk, Nat.zero_le _⟩
      · framecalc
    · ftactic => rename_i _J st ml hmem ih ha0' hpk' hle
      fsteps_nogrp
      · tactic =>
          rename_i hm'
          rw [← sep_assoc (array (t := i32) p8 s.b0), ← sep_assoc (array64 p0 _)] at hm'
          exact ih (st.1 + 1#64, _, _) _ (by bv_omega)
            ⟨by dsimp only; omega, by dsimp only; omega, by bv_omega⟩ hm'
      · funbox_ctx hbox => [h1, _h2, _h3, _h4, _h5]
        ftactic => refine ⟨st.2.1, st.2.2, ha0', hpk', h1, ?_⟩
        framecalc

fc_budget 40000 in
theorem ws14_pack_loop_zero_ceremony (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 n : BitVec 64)
    (s : Ws14) (R : Mem 64 → Prop) (m : Mem 64)
    (ha0 : s.a0.length = n.toNat) (hb0 : s.b0.length = n.toNat) (hpk : s.pk.length = 4 * n.toNat)
    (hn : 4 * n.toNat < 2 ^ 61)
    (hinv1 : ∀ k < 1000, (s.a1.getD k 0#64).toNat < 2 ^ 60)
    (hinv2 : ∀ k < 1000, (s.a2.getD k 0#64).toNat < 2 ^ 60)
    (hinv3 : ∀ k < 1000, (s.a4.getD k 0#64).toNat < 2 ^ 60)
    (hinv4 : ∀ k < 1000, (s.b1.getD k 0#32).toNat < 2 ^ 30)
    (hinv5 : ∀ k < 1000, (s.b3.getD k 0#32).toNat < 2 ^ 30)
    (hm : (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 s ⋆ R) m) :
    Func.wp Γ ws14_pack_loop_body
      (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, n, ()) m
      (fun _ m' => ∃ (a0' : List (BitVec 64)) (pk' : List UInt8),
        a0'.length = n.toNat ∧ pk'.length = 4 * n.toNat ∧
        (∀ k < 1000, (s.a1.getD k 0#64).toNat < 2 ^ 60) ∧
        (Ws14.At p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
          ((s.set .a0 a0').set .pk pk') ⋆ R) m') X := by
  fbox_ctx hbox := [hinv1, hinv2, hinv3, hinv4, hinv5]
  sym =>
    fsteps_nogrp
    -- Zero `focus_slice`, zero `unfocus_slice`, zero explicit `(R := Ws.Rest ...)`:
    -- `floop_inv` auto-focuses `[.a0, .pk]` and frames `Ws.Rest ... [.a0, .pk] ⋆ R`,
    -- while `b0[i]` is read directly from `Ws.Rest` inside the loop!
    floop_inv
      (inv := fun (i, ()) ml => ∃ (a0' : List (BitVec 64)) (pk' : List UInt8),
        a0'.length = n.toNat ∧ pk'.length = 4 * n.toNat ∧ i.toNat ≤ n.toNat ∧
        (array64 p0 a0' ⋆ bytes p13 pk') ml)
      (μ := fun (i, ()) => n.toNat - i.toNat)
    · fsteps_nogrp
      ftactic => refine ⟨s.a0, s.pk, ha0, hpk, Nat.zero_le _, by framecalc⟩
    · fsteps_nogrp
      · tactic => bv_omega
      · framecalc
      · funbox_ctx hbox => [h1, _h2, _h3, _h4, _h5]
        framecalc

/-! ## 4. `#assert_std3` Kernel Purity Gates -/

#assert_std3 LeanQbe.T.FC.Ext.CtxBox.intro
#assert_std3 LeanQbe.T.FC.Ext.Ws.focus1
#assert_std3 LeanQbe.T.FC.Ext.Ws.focus2
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FC.Ext.Ws.focus3, ``LeanQbe.T.FC.Ext.Ws.unfocus1, ``LeanQbe.T.FC.Ext.Ws.unfocus2,
  ``LeanQbe.T.FC.Ext.Ws.unfocus3, ``LeanQbe.T.FC.Ext.Ws.focusRest1,
  ``LeanQbe.T.FC.Ext.Ws.unfocusRest1, ``LeanQbe.T.FC.Ext.Ws.withSlice1,
  ``LeanQbe.T.FC.Ext.Ws.withSlice2, ``LeanQbe.T.FC.Ext.Ws.withSlice3,
  ``LeanQbe.T.FC.Ext.Ws.updateSlice1, ``LeanQbe.T.FC.Ext.Ws.updateSlice2,
  ``LeanQbe.T.FC.Ext.Ws.updateSlice3, ``LeanQbe.T.FC.Ext.SetLens.At_set_get,
  ``LeanQbe.T.FC.Ext.SetLens.focus1, ``LeanQbe.T.FC.Ext.SetLens.focus2,
  ``LeanQbe.T.FC.Ext.SetLens.focus3, ``LeanQbe.T.FC.Ext.SetLens.unfocus1_set,
  ``LeanQbe.T.FC.Ext.SetLens.unfocus2_set, ``LeanQbe.T.FC.Ext.SetLens.unfocus3_set,
  ``LeanQbe.T.FC.Ext.SetLens.withSlice1, ``LeanQbe.T.FC.Ext.SetLens.withSlice2,
  ``LeanQbe.T.FC.Ext.SetLens.readWriteSlice2, ``LeanQbe.T.FC.Ext.SetLens.updateSlice1,
  ``LeanQbe.T.FC.Ext.SetLens.updateSlice2, ``LeanQbe.T.FC.Ext.SetLens.readWriteUpdate2,
  ``LeanQbe.T.FC.Ext.SetLens.updateSlice3, ``LeanQbe.T.FC.Ext.SetLens.read2Write1Update3,
  ``LeanQbe.T.FC.Ext.Ws.Store.get_set_self, ``LeanQbe.T.FC.Ext.Ws.Store.get_set_ne,
  ``schema_store_laws_test, ``schema_rest_carve_roundtrip_test,
  ``setlens_withSlice_readWrite_test, ``ws14_focus_unfocus1_by_test,
  ``ws14_focus_unfocus2_sym_test, ``ws14_focus_unfocus3_test,
  ``ws14_focus_rest_and_explicit_unfocus_test, ``fbox_funbox_ctx_test,
  ``frameproc_autocarve_c0_test, ``ws14_pack_loop_safe, ``ws14_pack_loop_zero_ceremony]

end LeanQbeTest.T.FrameCalcStateLensTest
