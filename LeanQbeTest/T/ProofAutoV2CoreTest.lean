/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.ByteArrayDecimal
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.ListSimp
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.FastInterp.ByteArrayLE
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.NvKit.WTree
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Core Proof Automation Wave 1 (`PA-V2-1`) Regression & Feature Test Suite

Exercises every `PA-V2-1` refinement in unit-test format (`<= std3`, `0` sorry, `0` warnings):
1. `LeanQbe.T.BvHom` & `C0Grind`: `usize_toBitVec_size_bounds` (`@[scoped grind hom_pred]`),
   `BitVec.toNat_not`, `extractLsb'_zero_eq_setWidth`, `setWidth_sub_of_le`, `UInt*.toBitVec_*`,
   and `List.getD` / `List.getElem?_set_{self,ne}` `[scoped grind =]` pack.
2. `FrameCalc/Std/Addr`: `[scoped grind hom fallback] BitVec.toInt_eq_toNat_bmod` unblocking
   `BitVec.toInt_add` / `BitVec.toInt_sub` inside `open scoped LeanQbe.T.FC`.
3. `FrameCalc/Std/{List,BytesBase,C0,Index64,BytesU32,SliceCarve}` + `FrameCalcExt/ListSimp`:
   `Int.ofBytes_{ge_zero,lt}` & `u32{OfBytesLE,AtBytes}_lt` (`@[scoped grind hom_pred]`),
   `toBytes_ofInt_eq`, `ofInt_ofBytes_toBytes_{1,2,4,8}`, `ofInt32_ofBytes_take4_eq`,
   `bv64_and_not{3,7,15,31,63}_toNat`, `exists_words{32,64}`, `flist` out-of-bounds `getD`, and
   variable-stride `SliceCarve.regionSeq` (`region_split_many` / `region_merge_many`).
4. `FrameCalc/FastProp`: `O(1)` `HMul`-by-const, `HShiftLeft`-by-const `< w`, identity
   `setWidth`/`zeroExtend`/`truncate`, and `Nat.toBytes_length` in `evalNatViaEGraph?`.
5. `FrameCalc/C0Stepper`: `needsBvIdxNorm` + `normIdx_multi_wrap_elim` closing C unsigned
   subtraction-wrap guards `(2^64 - b + a) % 2^64` and `(2^64 - 16 + (2^64 - b + a)) % 2^64`.
6. `FrameCalcExt/StateLens`: N-slice (`≥ 4` tags) `focus_slice`, `unfocus_slice`, & `wsAtTProc`.
7. `FrameCalcExt/SubExpr`: `c0_ast_rfl` & `c0_ast_eq` closing depth-85+ AST equalities under tight
   `maxRecDepth` without blowing recursion depth.
8. `ByteArrayDecimal`, `FastInterp.ByteArrayLE`, `ConstTableElab`, `RecordBytesElab`
   (`@[grind inj]`), and `NvKit.WTree` (`@[grind hom]` / `@[grind hom_pred]`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.ProofAutoV2CoreTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.SliceCarve
open LeanQbe.T.Frontend.C0
open LeanQbe.T.NvKit
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC

/-! ## 1. `BvHom` & `C0Grind` (`usize_toBitVec_size_bounds`, `BitVec.toNat_not`, `List.getD`) -/

section BvHomAndC0Grind
open scoped LeanQbe.T.BvHom LeanQbe.T.C0Grind

theorem test_usize_hom_pred_bounds (x : USize) (hx : x.toNat < 2 ^ 30) :
    x.toNat < USize.size ∧ 2 ^ 32 ≤ USize.size ∧ x.toNat + 4 < USize.size ∧
      x.toNat ≤ 2 ^ 64 := by
  grind (ematch := 0)

theorem test_bvhom_not_extract_uint_roundtrip (x : BitVec 64) (u : UInt32) (a b : BitVec 64) :
    (~~~x).toNat + x.toNat = 2 ^ 64 - 1 ∧
    x.extractLsb' 0 32 = x.setWidth 32 ∧
    UInt32.ofBitVec u.toBitVec = u ∧
    (a - b).setWidth 32 = a.setWidth 32 - b.setWidth 32 := by
  c0_grind

theorem test_c0grind_list_getD_in_and_out_of_bounds
    (xs : List (BitVec 32)) (i j : Nat) (v1 v2 d : BitVec 32)
    (hi : i < xs.length) (hij : i ≠ j) (hj_oob : xs.length ≤ j) :
    ((xs.set i v1).set j v2).getD i d = v1 ∧
    (xs.set i v1).getD j d = d := by
  c0_grind

end BvHomAndC0Grind

/-! ## 2. `Addr`: `[scoped grind hom fallback]` Unshadowing `BitVec.toInt_add` -/

theorem test_fc_addr_toInt_add_unshadowed (a b : BitVec 64)
    (ha : -1000 ≤ a.toInt ∧ a.toInt ≤ 1000)
    (hb : -1000 ≤ b.toInt ∧ b.toInt ≤ 1000) :
    (a + b).toInt = a.toInt + b.toInt ∧ (a - b).toInt = a.toInt - b.toInt := by
  grind (ematch := 0)

theorem test_fc_addr_toInt_fallback_still_bridges_unsigned (k : Nat) (hk : k < 2 ^ 30) :
    (BitVec.ofNat 64 k).toInt = (k : Int) := by
  grind (ematch := 0)

/-! ## 3. `Std/List`, `BytesBase`, `Std/C0`, `BytesU32`, `ListSimp`, & `SliceCarve` -/

theorem test_fc_std_list_getD_pack (xs ys : List UInt32) (i k : Nat) (v d : UInt32)
    (hi : i < xs.length) (hk : xs.length ≤ k) :
    ((xs.set i v) ++ ys).getD i d = v ∧
    (xs.take xs.length).getD k d = d := by
  grind

theorem test_flist_out_of_bounds_and_drop (xs : List (BitVec 64)) (i k : Nat) (v d : BitVec 64)
    (hi : i < xs.length) (hk : xs.length ≤ k) :
    ((xs.set i v).getD i d, (xs.set i v).getD k d) = (v, d) := by
  flist

theorem test_bytesbase_hom_and_hom_pred (bs : List UInt8) (hbs : bs.length = 4)
    (x32 : BitVec 32) (x64 : BitVec 64) (z : Int) (n : Nat) :
    0 ≤ Int.ofBytes bs ∧ Int.ofBytes bs < 256 ^ 4 ∧
    Int.toBytes 8 (BitVec.ofInt 64 z).toInt = Int.toBytes 8 z ∧
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x32.toInt)) = x32 ∧
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x64.toInt)) = x64 ∧
    (Nat.toBytes 8 n).length = 8 := by
  grind (ematch := 0)

theorem test_c0_high_mask_alignment_hom (x : BitVec 64) (y : BitVec 32) :
    (x &&& ~~~3#64).toNat % 4 = 0 ∧
    (x &&& ~~~7#64).toNat % 8 = 0 ∧
    (x &&& ~~~15#64).toNat % 16 = 0 ∧
    (x &&& ~~~31#64).toNat % 32 = 0 ∧
    (x &&& ~~~63#64).toNat % 64 = 0 ∧
    (BitVec.zeroExtend 64 y).toNat = y.toNat := by
  grind (ematch := 0)

theorem test_exists_words32_and_64 (bs32 bs64 : List UInt8)
    (h32 : bs32.length = 12) (h64 : bs64.length = 16) :
    (∃ ws : List (BitVec 32), ws.length = 3 ∧ bytesOf (t := i32) ws = bs32) ∧
    (∃ ws : List (BitVec 64), ws.length = 2 ∧ bytes64 ws = bs64) :=
  ⟨LeanQbe.T.FC.exists_words32 3 bs32 h32, LeanQbe.T.FC.exists_words64 2 bs64 h64⟩

theorem test_bytes_u32_hom_and_hom_pred (bs : List UInt8) (idx : Nat) (v : BitVec 32)
    (hb : 4 * idx + 4 ≤ bs.length) :
    u32AtBytes bs idx < 2 ^ 32 ∧
    (writeU32Bytes bs idx v).length = bs.length ∧
    BitVec.ofInt 32 (Int.ofBytes ((bs.drop (4 * idx)).take 4)) =
      BitVec.ofNat 32 (u32AtBytes bs idx) ∧
    u32AtBytes (writeU32Bytes bs idx v) idx = v.toNat := by
  refine ⟨by grind (ematch := 0), by grind (ematch := 0), by grind (ematch := 0), ?_⟩
  grind

theorem test_slice_carve_region_seq_roundtrip (p : BitVec 64) (wasmCap avail : Nat)
    (hwc : wasmCap ≤ avail) (hfit : 32 + avail ≤ 2 ^ 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (region p (32 + avail) ⋆ R) m) :
    (region p (32 + avail) ⋆ R) m := by
  let rs : List (BitVec 64 × Nat) :=
    [(p, 8), (p + 8#64, 24), (p + 32#64, wasmCap),
     (p + 32#64 + BitVec.ofNat 64 wasmCap, avail - wasmCap)]
  have hcon : Contig p rs :=
    ⟨rfl, rfl, by rw [BitVec.add_assoc]; rfl, rfl, trivial⟩
  have hsum : (rs.map Prod.snd).sum = 32 + avail := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← Nat.add_assoc, show 8 + 24 = 32 from rfl, Nat.add_sub_of_le hwc]
  have hSplit := region_split_many hcon hsum hfit hm
  exact region_merge_many hcon hsum hfit hSplit

/-! ## 4. `FastProp`: Scaled/Shifted Offsets, Identity Width Casts, & `Nat.toBytes_length` -/

section FastPropDirect
set_option framecalc.canonAddr false

theorem test_fastprop_const_mul_and_shift (workPtr k : BitVec 64) (v1 v2 v3 : BitVec 64)
    (n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 (workPtr + (1 : BitVec 64) * 8) v1 ⋆
           cell64 (workPtr + ((k + 2#64) <<< 3)) v2 ⋆
           cell64 ((workPtr.setWidth 64).zeroExtend 64 + (24#64).truncate 64) v3 ⋆
           bytes (workPtr + 32#64) (Nat.toBytes 8 n) ⋆ R) m) :
    (cell64 (workPtr + 8#64) v1 ⋆
     cell64 ((workPtr + 16#64) + 8#64 * k) v2 ⋆
     cell64 (workPtr + 24#64) v3 ⋆
     region (workPtr + 32#64) 8 ⋆ R) m := by
  framecalc

end FastPropDirect

/-! ## 5. `C0Stepper`: Subtraction-Wrap `needsBvIdxNorm` + `normIdx_multi_wrap_elim` -/

c0_decl! subWrapTestMod "
static const u8 k_lane_tbl[8] = { 3, 5, 7, 11, 13, 17, 19, 23 };

u64 check_sub_wrap_bounds(u64 mem_bytes, u64 out_off, u64 cur_vars, u64 idx) {
  if (mem_bytes < out_off) {
    return 1ULL;
  }
  if (mem_bytes - out_off < 16ULL) {
    return 1ULL;
  }
  if (mem_bytes - out_off - 16ULL < cur_vars) {
    return 1ULL;
  }
  if (idx < 8ULL) {
    u8 lane = k_lane_tbl[idx];
    return (u64)lane;
  }
  return 0ULL;
}
"

section SubWrapNormIdx
set_option framecalc.normIdx true

theorem test_c0stepper_sub_wrap_normIdx (Γ : Env) (X : XPost)
    (memBytes outOff curVars idx : BitVec 64) (m : Mem 64) :
    Func.wp Γ check_sub_wrap_bounds_body (memBytes, outOff, curVars, idx, ()) m
      (fun r m' => m' = m ∧
        (r.1 = 1#64 ∨
          (outOff.toNat + 16 + curVars.toNat ≤ memBytes.toNat ∧
            (idx.toNat < 8 ∨ r.1 = 0#64)))) X := by
  sym =>
    fsteps
    · tactic => exact ⟨rfl, Or.inl rfl⟩
    · tactic => exact ⟨rfl, Or.inl rfl⟩
    · tactic => exact ⟨rfl, Or.inl rfl⟩
    · tactic => refine ⟨rfl, Or.inr ⟨by c0_grind, Or.inl (by c0_grind)⟩⟩
    · tactic => refine ⟨rfl, Or.inr ⟨by c0_grind, Or.inr rfl⟩⟩

end SubWrapNormIdx

theorem test_const_table_hom_and_packed_get (i : BitVec 64) (hi : i.toNat < 8) :
    k_lane_tbl_vals.length = 8 ∧
    (k_lane_tbl_packed >>> ((i <<< 3).toNat % 64)).setWidth 8 =
      k_lane_tbl_vals[i.toNat]'(by grind (ematch := 0)) := by
  refine ⟨by grind (ematch := 0), ?_⟩
  grind

/-! ## 6. `StateLens`: 4-Slice & 5-Slice `focus_slice` / `unfocus_slice` / `wsAtTProc` -/

private c0_state_lens! Ws8 (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) where
  [s0 : u64 at p0, s1 : u64 at p1, s2 : u64 at p2, s3 : u64 at p3,
   s4 : u32 at p4, s5 : u32 at p5, s6 : u32 at p6, s7 : bytes at p7]

c0_decl! ws8FourSliceMod "
u64 ws8_update_four(u64 *s0, u64 *s2, u32 *s4, u8 *s7) {
  u64 v = s0[0] + 1ULL;
  s2[0] = v;
  s4[0] = (u32)v;
  s7[0] = (u8)1;
  return v;
}
"

fc_budget 25000 in
theorem test_statelens_4slice_focus_unfocus_c0 (Γ : Env) (X : XPost)
    (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) (st : Ws8) (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : 0 < st.s0.length) (h2 : 0 < st.s2.length)
    (h4 : 0 < st.s4.length) (h7 : 0 < st.s7.length) (h7_fit : st.s7.length ≤ 2 ^ 64)
    (hm : (Ws8.At p0 p1 p2 p3 p4 p5 p6 p7 st ⋆ R) m) :
    Func.wp Γ ws8_update_four_body (p0, p2, p4, p7, ()) m
      (fun r m' => ∃ st' : Ws8,
        r.1 = st.s0[0] + 1#64 ∧
        st'.s1 = st.s1 ∧ st'.s3 = st.s3 ∧ st'.s5 = st.s5 ∧ st'.s6 = st.s6 ∧
        (Ws8.At p0 p1 p2 p3 p4 p5 p6 p7 st' ⋆ R) m') X := by
  sym =>
    focus_slice [.s0, .s2, .s4, .s7] at hm
    fsteps_nogrp
    unfocus_slice
    tactic =>
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, by assumption⟩ <;> rfl

theorem test_statelens_5slice_and_tproc (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64)
    (st : Ws8) (v0 : List (BitVec 64)) (v5 : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (h0 : array64 p0 st.s0 = array64 p0 v0)
    (h5 : array (t := i32) p5 st.s5 = array (t := i32) p5 v5)
    (hm : (Ws8.At p0 p1 p2 p3 p4 p5 p6 p7 st ⋆ R) m) :
    (Ws.At (Ws8.lens p0 p1 p2 p3 p4 p5 p6 p7).toStateLens
      ((st.set .s0 v0).set .s5 v5) ⋆ R) m := by
  focus_slice [.s0, .s1, .s3, .s4, .s5] at hm
  rw [h0, h5] at hm
  framecalc

/-! ## 7. `SubExpr`: `c0_ast_rfl` & `c0_ast_eq` on Depth-85+ AST at Tight `maxRecDepth` -/

c0_decl! deepAstMod "
u64 deep85_tail(u64 x) {
  return x + 99ULL;
}

u64 deep85_fn(u64 x) {
  u64 a = x + 1ULL;
  a = a + 2ULL; a = a + 3ULL; a = a + 4ULL; a = a + 5ULL;
  a = a + 6ULL; a = a + 7ULL; a = a + 8ULL; a = a + 9ULL;
  a = a + 10ULL; a = a + 11ULL; a = a + 12ULL; a = a + 13ULL;
  a = a + 14ULL; a = a + 15ULL; a = a + 16ULL; a = a + 17ULL;
  a = a + 18ULL; a = a + 19ULL; a = a + 20ULL; a = a + 21ULL;
  a = a + 22ULL; a = a + 23ULL; a = a + 24ULL; a = a + 25ULL;
  a = a + 26ULL; a = a + 27ULL; a = a + 28ULL; a = a + 29ULL;
  a = a + 30ULL; a = a + 31ULL; a = a + 32ULL; a = a + 33ULL;
  a = a + 34ULL; a = a + 35ULL; a = a + 36ULL; a = a + 37ULL;
  a = a + 38ULL; a = a + 39ULL; a = a + 40ULL; a = a + 41ULL;
  if (a == 0ULL) {
    return 0ULL;
  }
  a = a + 42ULL; a = a + 43ULL; a = a + 44ULL; a = a + 45ULL;
  a = a + 46ULL; a = a + 47ULL; a = a + 48ULL; a = a + 49ULL;
  a = a + 50ULL; a = a + 51ULL; a = a + 52ULL; a = a + 53ULL;
  a = a + 54ULL; a = a + 55ULL; a = a + 56ULL; a = a + 57ULL;
  a = a + 58ULL; a = a + 59ULL; a = a + 60ULL; a = a + 61ULL;
  a = a + 62ULL; a = a + 63ULL; a = a + 64ULL; a = a + 65ULL;
  a = a + 66ULL; a = a + 67ULL; a = a + 68ULL; a = a + 69ULL;
  a = a + 70ULL; a = a + 71ULL; a = a + 72ULL; a = a + 73ULL;
  a = a + 74ULL; a = a + 75ULL; a = a + 76ULL; a = a + 77ULL;
  a = a + 78ULL; a = a + 79ULL; a = a + 80ULL; a = a + 81ULL;
  u64 r = deep85_tail(a);
  return r + 1ULL;
}
"

private c0_subexpr! deep85Mid from deep85_fn.body at [to_jnz, jnzF]
private c0_subexpr_slice! deep85TopSlice from deep85_fn.body at [] cut [kMid at [to_jnz, jnzF]]

noncomputable def deep85OpaqueMid : Val i64 → Expr Val Cont [i64] := deep85Mid

theorem deep85OpaqueMid_eq (a : Val i64) : deep85OpaqueMid a = deep85Mid a := rfl

set_option maxRecDepth 350 in
theorem test_c0_ast_rfl_depth85 (x : Val i64) :
    @deep85_fn.body Val Cont (x, ()) = deep85TopSlice x (fun a => deep85Mid a) := by
  c0_ast_rfl

set_option maxRecDepth 350 in
theorem test_c0_ast_eq_with_sub_lemma (x : Val i64) :
    @deep85_fn.body Val Cont (x, ()) = deep85TopSlice x (fun a => deep85OpaqueMid a) := by
  c0_ast_eq [deep85OpaqueMid_eq]

/-! ## 8. `ByteArrayDecimal`, `ByteArrayLE`, `RecordBytesElab` (`@[grind inj]`), & `NvKit.WTree` -/

section ByteArrayAndWTree
open scoped LeanQbe.T.ByteArrayDecimal

theorem test_bytearray_decimal_grind_pack (a b : ByteArray) (u : UInt8) (xs : List UInt8) :
    (a.push u).size = a.size + 1 ∧
    a.extract 0 a.size = a ∧
    xs.toByteArray.size = xs.length ∧
    (a ++ b).extract 0 a.size = a := by
  grind

end ByteArrayAndWTree

theorem test_bytearray_le_hom_and_eq (a : ByteArray) (i j : USize) (v32 : UInt32) (v64 : UInt64)
    (hi : i.toNat + 4 ≤ a.size) (hj : j.toNat + 8 ≤ a.size) :
    ((a.usetUInt32LE i v32 hi).usetUInt64LE j v64 (by simp [hj])).size = a.size ∧
    (a.usetUInt64LE j v64 hj).ugetUInt64LE j (by simp [hj]) = v64 := by
  refine ⟨by grind (ematch := 0), ?_⟩
  grind

c0_record_bytes! "
struct InjHdrPair {
  u64 lo;
  u32 hi;
  u32 tag;
};
"

private theorem test_record_bytes_grind_inj (s1 s2 : InjHdrPair)
    (h : s1.toBytes = s2.toBytes) : s1 = s2 := by
  grind

theorem test_wtree_hom_and_hom_pred (d : Nat) (t : WTree) (hwf : WTree.Wf d t)
    (off idx v w bp : Nat) :
    (WTree.getBytesAux d t off 8).length = 8 ∧
    0 ≤ Int.ofBytes (WTree.getBytesAux d t off 8) ∧
    (WTree.getByte d t off).toNat < 256 ∧
    getWordByteNat w bp < 256 ∧
    WTree.get d (WTree.set d t idx v) idx = v ∧
    WTree.get d t idx < M64 := by
  refine ⟨by grind (ematch := 0), by grind (ematch := 0), by grind (ematch := 0),
          by grind (ematch := 0), ?_, ?_⟩ <;> grind

/-! ## 9. Strict `<= std3` Axiom Audit on All New Theorems -/

#assert_std3 LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth
#assert_std3 LeanQbe.T.BvHom.setWidth_sub_of_le
#assert_std3 LeanQbe.T.BvHom.usize_toBitVec_size_bounds
#assert_std3 LeanQbe.T.FC.extractLsb'_zero_eq_setWidth
#assert_std3 LeanQbe.T.FC.StdList.list_getD_eq_getElem
#assert_std3 LeanQbe.T.FC.StdList.list_getD_of_length_le
#assert_std3 LeanQbe.T.FC.StdList.list_getD_set_self
#assert_std3 LeanQbe.T.FC.StdList.list_getD_set_ne
#assert_std3 LeanQbe.T.FC.StdList.list_getD_take_eq
#assert_std3 LeanQbe.T.FC.StdList.list_getD_drop_eq
#assert_std3 LeanQbe.T.FC.StdList.list_getD_append_left
#assert_std3 LeanQbe.T.FC.StdList.list_getD_append_right
#assert_std3 LeanQbe.T.FC.toBytes_ofInt_eq
#assert_std3 LeanQbe.T.FC.ofInt_ofBytes_toBytes_1
#assert_std3 LeanQbe.T.FC.ofInt_ofBytes_toBytes_2
#assert_std3 LeanQbe.T.FC.ofInt_ofBytes_toBytes_4
#assert_std3 LeanQbe.T.FC.ofInt_ofBytes_toBytes_8
#assert_std3 LeanQbe.T.FC.exists_words32
#assert_std3 LeanQbe.T.FC.exists_words64
#assert_std3 LeanQbe.T.FC.bv32_zeroExtend64_toNat
#assert_std3 LeanQbe.T.FC.bv64_and_not3_toNat
#assert_std3 LeanQbe.T.FC.bv64_and_not7_toNat
#assert_std3 LeanQbe.T.FC.bv64_and_not15_toNat
#assert_std3 LeanQbe.T.FC.bv64_and_not31_toNat
#assert_std3 LeanQbe.T.FC.bv64_and_not63_toNat
#assert_std3 LeanQbe.T.FC.Index64.list_getD_of_length_le
#assert_std3 LeanQbe.T.FC.BytesU32.ofInt32_ofBytes_take4_zero_eq
#assert_std3 LeanQbe.T.FC.BytesU32.ofInt32_ofBytes_take4_eq
#assert_std3 LeanQbe.T.FC.SliceCarve.regionSeq_eq_region
#assert_std3 LeanQbe.T.FC.SliceCarve.region_split_many
#assert_std3 LeanQbe.T.FC.SliceCarve.region_merge_many
#assert_std3 LeanQbe.T.FC.SliceCarve.regionSeq_to_region
#assert_std3 FC.C0Stepper.normIdx_multi_wrap_elim
#assert_std3 FC.BV.ofNat_mul
#assert_std3 FC.BV.shl_nat_eq_mul_pow2
#assert_std3 FC.BV.shl_bv_eq_shl_nat
#assert_std3 LeanQbe.T.FC.Ext.Ws.focusSubRight
#assert_std3 LeanQbe.T.FC.Ext.Ws.unfocusSubRight
#assert_std3 LeanQbe.T.FC.Ext.SetLens.focusSubRight
#assert_std3 LeanQbe.T.NvKit.WTree.getByteNat_lt
#assert_std3 test_usize_hom_pred_bounds
#assert_std3 test_bvhom_not_extract_uint_roundtrip
#assert_std3 test_c0grind_list_getD_in_and_out_of_bounds
#assert_std3 test_fc_addr_toInt_add_unshadowed
#assert_std3 test_fc_addr_toInt_fallback_still_bridges_unsigned
#assert_std3 test_fc_std_list_getD_pack
#assert_std3 test_flist_out_of_bounds_and_drop
#assert_std3 test_bytesbase_hom_and_hom_pred
#assert_std3 test_c0_high_mask_alignment_hom
#assert_std3 test_exists_words32_and_64
#assert_std3 test_bytes_u32_hom_and_hom_pred
#assert_std3 test_slice_carve_region_seq_roundtrip
#assert_std3 test_fastprop_const_mul_and_shift
#assert_std3 test_c0stepper_sub_wrap_normIdx
#assert_std3 test_const_table_hom_and_packed_get
#assert_std3 test_statelens_4slice_focus_unfocus_c0
#assert_std3 test_statelens_5slice_and_tproc
#assert_std3 test_c0_ast_rfl_depth85
#assert_std3 test_c0_ast_eq_with_sub_lemma
#assert_std3 test_bytearray_decimal_grind_pack
#assert_std3 test_record_bytes_grind_inj
#assert_std3 test_wtree_hom_and_hom_pred

end LeanQbeTest.T.ProofAutoV2CoreTest
