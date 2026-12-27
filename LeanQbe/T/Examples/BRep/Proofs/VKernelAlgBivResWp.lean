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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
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
# Bivariate Sylvester Resultant WP
  (`BRep/Proofs/VKernelAlgBivResWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_poly2_resultant_v_wp` (exact bivariate Sylvester resultant `Res_v(F, G)`)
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
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Arithmetic, Array, & Call-Check WP Combinators -/

private abbrev eAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

private abbrev eIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eAdd base (Arg.var p1.fst) k


private abbrev eChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

private theorem vk_bivres_zero_in_arena {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hLe : off ≤ st.len) : VkAlgNumInArena st ⟨off, 0, 0, 0⟩ :=
  ⟨by omega, vkAlgNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega)
    (by omega) (Nat.zero_le _) (fun _ => rfl) (fun _ h => by omega) (fun h => by omega)⟩


private theorem vk_bivres_mat_idx {a n b : BitVec 64}
    (hLt : a.toNat * n.toNat + b.toNat < 2 ^ 64) :
    (a * n + b).toNat = a.toNat * n.toNat + b.toNat := by
  have hMul : (a * n).toNat = a.toNat * n.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hMul, Nat.mod_eq_of_lt hLt]

private theorem vk_bivres_idx_lt {a b n : Nat} (ha : a < n) (hb : b < n) :
    a * n + b < n * n := by
  have h1 : a * n + b < (a + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  omega

private theorem vk_bivres_list_set_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {i : Nat} {v : VkAlgNumModel}
    (hAll : ∀ x ∈ xs, VkAlgNumInArena st x) (hV : VkAlgNumInArena st v) :
    ∀ x ∈ xs.set i v, VkAlgNumInArena st x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self]; exact hV
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact hAll _ (List.getElem_mem (by rw [List.length_set] at hk; exact hk))

private theorem vk_bivres_list_snoc_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {x : VkAlgNumModel} (hAll : ∀ n ∈ xs, VkAlgNumInArena st n) (hX : VkAlgNumInArena st x) :
    ∀ n ∈ xs ++ [x], VkAlgNumInArena st n := by
  intro n hn
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with hn | rfl
  · exact hAll n hn
  · exact hX

private theorem vk_bivres_store_u1_slot {arenaPtr limbsPtr tmpPtr dstPtr : BitVec 64}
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
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧
    vkAlgNumVal st1.limbs rv = (v : Int) ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 dstPtr ∧
    storeOk m3 i64 (dstPtr + 8#64) ∧ storeOk m4 i64 (dstPtr + 16#64) ∧
    storeOk m5 i64 (dstPtr + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ VkAlgNumAt dstPtr rv ⋆ F) m6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨hWf1, hExt1, hIn1, hAdd1, okL, okLen, hmSt1⟩ :=
    vkAlg_arena_store1_steps hWf hFit hvPos hvLt (fperm% hm)
  obtain ⟨od0, od1, od2, od3, hmOut⟩ := vkAlgNumSlot_store ⟨st.len, 1, 0, 0⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hmSt1 : (VkAlgNumSlot dstPtr ⋆ _) _)
  exact ⟨hWf1, hExt1, hIn1, vkAlg_arena_store1_val hWf hFit hvPos hvLt, hAdd1, okL, okLen,
    od0, od1, od2, od3, fperm% hmOut⟩

private theorem vk_bivres_store_zero_slot {dstPtr : BitVec 64} {off : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hOff : off < 2 ^ 64)
    (hm : (VkAlgNumSlot dstPtr ⋆ F) m) :
    let m1 := storeMem m i64 dstPtr (BitVec.ofNat 64 off)
    let m2 := storeMem m1 i64 (dstPtr + 8#64) 0#64
    let m3 := storeMem m2 i64 (dstPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (dstPtr + 24#64) 0#64
    storeOk m i64 dstPtr ∧ storeOk m1 i64 (dstPtr + 8#64) ∧
    storeOk m2 i64 (dstPtr + 16#64) ∧ storeOk m3 i64 (dstPtr + 24#64) ∧
    (VkAlgNumAt dstPtr ⟨off, 0, 0, 0⟩ ⋆ F) m4 :=
  vkAlgNumSlot_store ⟨off, 0, 0, 0⟩ (by dsimp; exact hOff) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) hm

private theorem vk_bivres_words_to_nil_arr {p : BitVec 64} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots p (4 * cap) ⋆ F) m) :
    (VkAlgNumArrayAt p [] ⋆
     VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 0)) (4 * (cap - 0)) ⋆ F) m := by
  rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
  exact hm

private theorem vk_bivres_arr_tail_to_words {p : BitVec 64} {xs : List VkAlgNumModel} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hLe : xs.length ≤ cap)
    (hm : (VkAlgNumArrayAt p xs ⋆
           VkAlgWordSlots (p + BitVec.ofNat 64 (32 * xs.length)) (4 * (cap - xs.length)) ⋆ F) m) :
    (VkAlgWordSlots p (4 * cap) ⋆ F) m := by
  have hW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt p xs ⋆ _) m)
  apply vkAlgWordSlots_join_sep (n := 4 * cap) (4 * xs.length) (by omega)
  rw [show 8 * (4 * xs.length) = 32 * xs.length by omega,
    show 4 * cap - 4 * xs.length = 4 * (cap - xs.length) by omega]
  exact fperm% hW

private theorem vk_bivres_store_zero_snoc {arrPtr : BitVec 64} {xs : List VkAlgNumModel}
    {cap off : Nat} {F : Mem 64 → Prop} {m : Mem 64} (hLt : xs.length < cap) (hOff : off < 2 ^ 64)
    (hm : (VkAlgNumArrayAt arrPtr xs ⋆
           VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * xs.length))
             (4 * (cap - xs.length)) ⋆ F) m) :
    let p := arrPtr + BitVec.ofNat 64 (32 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofNat 64 off)
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    (VkAlgNumArrayAt arrPtr (xs ++ [⟨off, 0, 0, 0⟩]) ⋆
     VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * (xs.length + 1)))
       (4 * (cap - (xs.length + 1))) ⋆ F) m4 := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (cap - xs.length)) 4 (by omega)
    (fperm% hm : (VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * xs.length)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * xs.length + 8 * 4 = 32 * (xs.length + 1) by omega,
    show 4 * (cap - xs.length) - 4 = 4 * (cap - (xs.length + 1)) by omega] at hSp
  obtain ⟨o0, o1, o2, o3, hmS⟩ :=
    vk_bivres_store_zero_slot hOff (fperm% [VkAlgNumSlot] hSp)
  exact ⟨o0, o1, o2, o3, fperm% (vkAlgNumArrayAt_snoc (xs := xs) (x := ⟨off, 0, 0, 0⟩)
    (fperm% hmS))⟩

private theorem vk_wp_copy_into_arr {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arrPtr srcPtr : BitVec 64} {xs : List VkAlgNumModel} {i : Nat} {src : VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (VkAlgNumArrayAt arrPtr xs ⋆ F) m)
    (hSrcRo : ∀ mF, (VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ F) mF →
      VkAlgNumRoAt srcPtr src mF)
    (hk : ∀ m', (VkAlgNumArrayAt arrPtr (xs.set i { src with pad := 0 }) ⋆ F) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var (arrPtr + BitVec.ofNat 64 (32 * i)), Arg.var srcPtr, PUnit.unit) k) m := by
  have hSp := vkAlgNumArrayAt_split_elem hi hm
  have hSl := vkAlgNumAt_to_slot_sep
    (fperm% hSp : (VkAlgNumAt (arrPtr + BitVec.ofNat 64 (32 * i)) _ ⋆ _) m)
  apply wp_call_of_spec; apply hCopy
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨src, _, fperm% hSl, fun mF hmF => hSrcRo mF (fperm% hmF), fun m' hm' =>
    hk m' (vkAlgNumArrayAt_join_elem hi { src with pad := 0 } (fperm% hm'))⟩

private abbrev VkNewtonArrTail (base : BitVec 64) (xs : List VkAlgNumModel) (cap : Nat) :
    Mem 64 → Prop :=
  VkAlgNumArrayAt base xs ⋆
  VkAlgWordSlots (base + BitVec.ofNat 64 (32 * xs.length)) (4 * (cap - xs.length))

/-! ## 2. Function 20: `brep_vkalg_poly2_resultant_v_wp` -/

private theorem vk_bivres_arr_tail_full {p : BitVec 64} {xs : List VkAlgNumModel} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hFull : xs.length = cap)
    (hm : (VkNewtonArrTail p xs cap ⋆ F) m) : (VkAlgNumArrayAt p xs ⋆ F) m := by
  unfold VkNewtonArrTail at hm
  rw [hFull, Nat.sub_self, Nat.mul_zero, vkAlgWordSlots_zero] at hm
  have h1 : ((VkAlgNumArrayAt p xs ⋆ emp) ⋆ F) m := hm
  rw [sep_emp] at h1; exact h1

private theorem vk_bivres_wp_init4_poly1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m)
    (hk : ∀ m4, (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ F) m4 → wp Γ Q X k m4) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
       Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 cap)) (Arg.var p16)
         (eAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p8)
            (eAdd (Arg.var hdrPtr) (Arg.imm 24) fun p24 =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var p24) k)))) m := by
  obtain ⟨o0, o1, o2, o3, hm4⟩ := vkAlgPoly1BufSlot_init4_steps hCapLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o3; exact hk _ hm4

private theorem vk_wp_cmp_ult_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hGe : lim ≤ v) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var (BitVec.ofNat 64 v))
      (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_wp_load_ult_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLd : loadVal m i64 (p + off) = some (BitVec.ofNat 64 v))
    (hGe : lim ≤ v) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eAdd (Arg.var p) (Arg.imm off) fun pa => Expr.load i64 (Arg.var pa) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var ld)
        (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd; sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_wp_load_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLd : loadVal m i64 (p + off) = some (BitVec.ofNat 64 v))
    (hLe : v ≤ lim) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eAdd (Arg.var p) (Arg.imm off) fun pa => Expr.load i64 (Arg.var pa) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc) (Arg.var ld)
        (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd; sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_wp_load2_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off1 off2 : BitVec 64} {v1 v2 : Nat} {eTrue eFalse : Expr Val Cont [i64]}
    {hc : Ty.bool = Ty.bool}
    (hLd1 : loadVal m i64 (p + off1) = some (BitVec.ofNat 64 v1))
    (hLd2 : loadVal m i64 (p + off2) = some (BitVec.ofNat 64 v2))
    (hLe : v1 ≤ v2) (hv1 : v1 < 2 ^ 64) (hv2 : v2 < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eAdd (Arg.var p) (Arg.imm off1) fun p1 => Expr.load i64 (Arg.var p1) fun ld1 =>
      eAdd (Arg.var p) (Arg.imm off2) fun p2 => Expr.load i64 (Arg.var p2) fun ld2 =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc) (Arg.var ld1) (Arg.var ld2)) fun c =>
      Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv1; have h2 := vkAlg_bv64_ofNat_toNat hv2
  sym => fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLd1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd2; sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_bivres_wp_store_u1_den {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {arenaPtr limbsPtr tmpPtr ratsPtr : BitVec 64} {st : VkAlgArenaState}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len)
    (hLdLP : loadVal m i64 arenaPtr = some limbsPtr)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ F) m)
    (hk : ∀ (st1 : VkAlgArenaState) (m6 : Mem 64),
      st1.Wf → st.Extends st1 → st.len < st1.len → VkAlgNumInArena st1 ⟨st.len, 1, 0, 0⟩ →
      vkAlgNumVal st1.limbs ⟨st.len, 1, 0, 0⟩ = 1 →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
       VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ F) m6 → wp Γ Q X k m6) :
    wp Γ Q X (Expr.load i64 (Arg.var arenaPtr) fun lp =>
      Expr.let_ (op2 (OpCode.mul i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.imm 8)) fun off =>
      eAdd (Arg.var lp) (Arg.var off.fst) fun lp2 =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var lp2)
        (eAdd (Arg.var (BitVec.ofNat 64 st.len)) (Arg.imm 1) fun len1 =>
         eAdd (Arg.var arenaPtr) (Arg.imm 8) fun pa8 =>
         Expr.store (t := i64) (Arg.var len1) (Arg.var pa8)
           (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 32) fun pd0 =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var pd0)
              (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 40) fun pd1 =>
               Expr.store (t := i64) (Arg.imm 1) (Arg.var pd1)
                 (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 48) fun pd2 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var pd2)
                    (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 56) fun pd3 =>
                     Expr.store (t := i64) (Arg.imm 0) (Arg.var pd3) k)))))) m := by
  obtain ⟨hWf1, hExt1, hIn1, hVal1, hAdd1, okL1, okLen1, od0, od1, od2, od3, hmDen⟩ :=
    vk_bivres_store_u1_slot hWf hFit (v := 1) (by decide) (by decide) hm
  have hmDenH : VkAlgHide _ := ⟨hmDen⟩; clear hmDen
  apply vkAlg_wp_load64 hLdLP; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm okL1; sym => fsteps_nogrp; ftactic =>
  rw [hAdd1]; apply vkAlg_wp_store64 okLen1; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 32 = ratsPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64 od0; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 40 = ratsPtr + 96#64 + 8#64 by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64_imm od1; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 48 = ratsPtr + 96#64 + 16#64 by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64_imm od2; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 56 = ratsPtr + 96#64 + 24#64 by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64_imm od3
  exact hk _ _ hWf1 hExt1 (by dsimp; omega) hIn1 hVal1 hmDenH.val

private theorem vk_bivres_res_carve {numsPtr polysPtr ratsPtr : BitVec 64} {n2 degB : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hN2Le : n2 ≤ 576) (hDegLe : degB ≤ 32)
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ F) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * n2) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (462 + n2))) (4 * (576 - n2)) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1038)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1071)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * (degB + 1)) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (1170 + (degB + 1))))
       (4 * (33 - (degB + 1))) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) 4 ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 15)) 4 ⋆
     VkAlgNumSlot (ratsPtr + 64#64) ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ F) m := by
  have s1 := vkAlgWordSlots_split_sep (n := 4 * 741) (4 * 576) (by decide) (fperm% hm)
  rw [vkAlg_bv64_add_ofNat, show 32 * 462 + 8 * (4 * 576) = 32 * 1038 by decide,
    show 4 * 741 - 4 * 576 = 4 * 165 by decide] at s1
  have sMat := vkAlgWordSlots_split_sep (n := 4 * 576) (4 * n2) (by omega) (fperm% s1)
  rw [vkAlg_bv64_add_ofNat, show 32 * 462 + 8 * (4 * n2) = 32 * (462 + n2) by omega,
    show 4 * 576 - 4 * n2 = 4 * (576 - n2) by omega] at sMat
  have s2 := vkAlgWordSlots_split_sep (n := 4 * 165) (4 * 33) (by decide)
    (fperm% sMat : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1038)) (4 * 165) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1038 + 8 * (4 * 33) = 32 * 1071 by decide,
    show 4 * 165 - 4 * 33 = 4 * 132 by decide] at s2
  have s3 := vkAlgWordSlots_split_sep (n := 4 * 132) (4 * 33) (by decide)
    (fperm% s2 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1071)) (4 * 132) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1071 + 8 * (4 * 33) = 32 * 1104 by decide,
    show 4 * 132 - 4 * 33 = 4 * 99 by decide] at s3
  have s4 := vkAlgWordSlots_split_sep (n := 4 * 99) (4 * 66) (by decide)
    (fperm% s3 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 66) = 32 * 1170 by decide,
    show 4 * 99 - 4 * 66 = 4 * 33 by decide] at s4
  have sY := vkAlgWordSlots_split_sep (n := 4 * 33) (4 * (degB + 1)) (by omega)
    (fperm% s4 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * 33) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1170 + 8 * (4 * (degB + 1)) = 32 * (1170 + (degB + 1)) by
    omega, show 4 * 33 - 4 * (degB + 1) = 4 * (33 - (degB + 1)) by omega] at sY
  have sP := vkAlgWordSlots_split_sep (n := 4 * 2) 4 (by decide)
    (fperm% sY : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 14 + 8 * 4 = 32 * 15 by decide, show 4 * 2 - 4 = 4 by decide]
    at sP
  have sR := vkAlgRatSlot_split (fperm% [VkAlgRatSlot] sP : (VkAlgRatSlot (ratsPtr + 64#64) ⋆ _) m)
  rw [show ratsPtr + 64#64 + 32#64 = ratsPtr + 96#64 by rw [BitVec.add_assoc]; rfl] at sR
  exact fperm% sR

private theorem vk_bivres_res_uncarve {numsPtr polysPtr ratsPtr : BitVec 64} {n2 degB : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hN2Le : n2 ≤ 576) (hDegLe : degB ≤ 32)
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * n2) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (462 + n2))) (4 * (576 - n2)) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1038)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1071)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * (degB + 1)) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (1170 + (degB + 1))))
             (4 * (33 - (degB + 1))) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 15)) 4 ⋆
           VkAlgNumSlot (ratsPtr + 64#64) ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ F) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
     VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ F) m := by
  have jR : (VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ _) m :=
    vkAlgRatSlot_join (by rw [show ratsPtr + 64#64 + 32#64 = ratsPtr + 96#64 by
      rw [BitVec.add_assoc]; rfl]; exact fperm% hm)
  have jP := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 14)) (n := 4 * 2)
    4 (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 14 + 8 * 4 = 32 * 15 by decide,
      show 4 * 2 - 4 = 4 by decide]; exact fperm% jR)
  have jY := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1170)) (n := 4 * 33)
    (4 * (degB + 1)) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 1170 + 8 * (4 * (degB + 1)) = 32 * (1170 + (degB + 1))
          by omega, show 4 * 33 - 4 * (degB + 1) = 4 * (33 - (degB + 1)) by omega]; exact fperm% jP)
  have j4 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1104)) (n := 4 * 99)
    (4 * 66) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 66) = 32 * 1170 by
      decide, show 4 * 99 - 4 * 66 = 4 * 33 by decide]; exact fperm% jY)
  have j3 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1071)) (n := 4 * 132)
    (4 * 33) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 1071 + 8 * (4 * 33) = 32 * 1104 by
      decide, show 4 * 132 - 4 * 33 = 4 * 99 by decide]; exact fperm% j4)
  have j2 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1038)) (n := 4 * 165)
    (4 * 33) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 1038 + 8 * (4 * 33) = 32 * 1071 by
      decide, show 4 * 165 - 4 * 33 = 4 * 132 by decide]; exact fperm% j3)
  have jMat := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 462)) (n := 4 * 576)
    (4 * n2) (by omega) (by rw [vkAlg_bv64_add_ofNat, show 32 * 462 + 8 * (4 * n2) = 32 * (462 + n2)
      by omega, show 4 * 576 - 4 * n2 = 4 * (576 - n2) by omega]; exact fperm% j2)
  have j1 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 462)) (n := 4 * 741)
    (4 * 576) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 462 + 8 * (4 * 576) = 32 * 1038
      by decide, show 4 * 741 - 4 * 576 = 4 * 165 by decide]; exact fperm% jMat)
  exact fperm% j1

private theorem vk_bivres_call_eval_u_chk {Γ : Env}
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    {arenaPtr fPtr uPtr outPtr scrPtr limbsPtr tmpPtr outCPtr : BitVec 64}
    {lu lv su outCap : Nat} {st : VkAlgArenaState} {grid : List VkAlgNumModel}
    {uq : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : _}
    (hWf : st.Wf) (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hNumIn : VkAlgNumInArena st uq.num) (hDenIn : VkAlgNumInArena st uq.den)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lu lv su grid mR ∧ VkAlgRatRoAt uPtr uq mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (cs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      cs.map (vkAlgNumVal st'.limbs) =
        (if lu = 0 ∨ lv = 0 then [] else vkAlgPoly1Norm (vkAlgPoly2EvalURat
          (vkAlgGridToPoly2 st.limbs lu lv su grid) (lu - 1)
          (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den))) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' cs ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly2_eval_u_rat"
      (Arg.var arenaPtr, Arg.var fPtr, Arg.var uPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      eChkRc (hc := hc) rc.fst kOk) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ uPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · apply wp_call_of_spec; apply hEvalU
    dsimp only [vals, Arg.val, brepVkAlgPoly2EvalURatSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hFP : fPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hUP : uPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
    apply wp_call_of_spec; apply hEvalU
    dsimp only [vals, Arg.val, brepVkAlgPoly2EvalURatSpec]
    right; refine ⟨hAP, hFP, hUP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, st, lu, lv, su, outCap,
      grid, uq, R, hGridIn, hNumIn, hDenIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        obtain ⟨cs, _, _, hValEq, hm'⟩ := h1Ok (by assumption)
        exact hOk st' cs m' hWf' hExt' hValEq hm'

private theorem vk_res_getD_set (limbs : List Nat) (xs : List VkAlgNumModel) (idx p : Nat)
    (v : VkAlgNumModel) (hIdx : idx < xs.length) :
    vkAlgNumVal limbs ((xs.set idx v).getD p default) =
      if p = idx then vkAlgNumVal limbs v else vkAlgNumVal limbs (xs.getD p default) := by
  by_cases hp : p < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hp]), Option.getD_some]
    by_cases he : p = idx
    · subst he; simp [List.getElem_set_self]
    · simp only [he, ↓reduceIte, List.getElem_set_ne (Ne.symm he)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  · have hne : p ≠ idx := by omega
    simp only [hne, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem vk_res_idx_inj {n r1 c1 r2 c2 : Nat} (h1 : c1 < n) (h2 : c2 < n)
    (heq : r1 * n + c1 = r2 * n + c2) : r1 = r2 ∧ c1 = c2 := by
  by_cases hlt : r1 < r2
  · have := Nat.mul_le_mul_right n (show r1 + 1 ≤ r2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · by_cases hgt : r2 < r1
    · have := Nat.mul_le_mul_right n (show r2 + 1 ≤ r1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have hr : r1 = r2 := by omega
      subst hr; exact ⟨rfl, by omega⟩

private theorem vk_res_sylv_det_eq {n lu1 lv1 su1 lu2 lv2 su2 m : Nat}
    {st st2 : VkAlgArenaState} {g1 g2 fmCs gmCs mat2 : List VkAlgNumModel}
    (_hLu1 : 0 < lu1) (_hLv1 : 0 < lv1) (_hLu2 : 0 < lu2) (_hLv2 : 0 < lv2)
    (hN : n = (lv1 - 1) + (lv2 - 1))
    (hFmEq : fmCs.map (vkAlgNumVal st2.limbs) =
      vkAlgPoly1Norm (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
        (lu1 - 1) (m : Int) 1))
    (hGmEq : gmCs.map (vkAlgNumVal st2.limbs) =
      vkAlgPoly1Norm (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2)
        (lu2 - 1) (m : Int) 1))
    (hMat2 : ∀ r c, r < n → c < n →
      vkAlgNumVal st2.limbs (mat2.getD (r * n + c) default) =
        if r < lv2 - 1 then
          if r ≤ c ∧ c ≤ r + (lv1 - 1) then
            (fmCs.map (vkAlgNumVal st2.limbs)).getD (r + (lv1 - 1) - c) 0
          else 0
        else
          if r - (lv2 - 1) ≤ c ∧ c ≤ r - (lv2 - 1) + (lv2 - 1) then
            (gmCs.map (vkAlgNumVal st2.limbs)).getD (r - (lv2 - 1) + (lv2 - 1) - c) 0
          else 0) :
    vkAlgDetReal n (fun r c => CReal.ofRat (vkAlgNumVal st2.limbs (mat2.getD (r * n + c) default) :
        Rat)) =
      vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
        (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1)
        (CReal.ofRat ((m : Int) : Rat)) := by
  have hRowLen : ∀ (limbs : List Nat) (lu lv su : Nat) (g : List VkAlgNumModel)
      (row : List Int), row ∈ vkAlgGridToPoly2 limbs lu lv su g → row.length ≤ lu - 1 + 1 := by
    intro limbs lu lv su g row hr
    unfold vkAlgGridToPoly2 at hr
    rw [List.mem_map] at hr; obtain ⟨j, _, rfl⟩ := hr; simp; omega
  unfold vkAlgResultantReal; subst hN
  apply vkAlg_detReal_congr; intro r c hr hc
  rw [hMat2 r c hr hc]; unfold vkAlgSylvesterEntry
  by_cases hlt : r < lv2 - 1
  · simp only [hlt, ↓reduceIte]
    by_cases hrc : r ≤ c ∧ c ≤ r + (lv1 - 1)
    · simp only [hrc, and_self, ↓reduceIte, hFmEq, vkAlgPoly1Norm_getD]
      rw [vkAlgPoly2EvalURat_den_one _ _ _ (fun row hrw => by
        have := hRowLen st.limbs lu1 lv1 su1 g1 row hrw; omega), vkAlgEvalPoly1Real_ofInt]
    · simp only [hrc, ↓reduceIte]; rfl
  · simp only [hlt, ↓reduceIte]
    by_cases hrc : r - (lv2 - 1) ≤ c ∧ c ≤ r - (lv2 - 1) + (lv2 - 1)
    · simp only [hrc, and_self, ↓reduceIte, hGmEq, vkAlgPoly1Norm_getD]
      rw [vkAlgPoly2EvalURat_den_one _ _ _ (fun row hrw => by
        have := hRowLen st.limbs lu2 lv2 su2 g2 row hrw; omega), vkAlgEvalPoly1Real_ofInt]
    · simp only [hrc, ↓reduceIte]; rfl

private theorem vk_res_ite_true {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem vk_res_ite_false {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem vk_res_ite_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] {a b : α}
    (h : p ↔ q) : (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · rw [vk_res_ite_true hp, vk_res_ite_true (h.mp hp)]
  · rw [vk_res_ite_false hp, vk_res_ite_false (fun hq => hp (h.mpr hq))]

private theorem vk_res_numVal_len0 (limbs : List Nat) (off : Nat) :
    vkAlgNumVal limbs ⟨off, 0, 0, 0⟩ = 0 := by
  unfold vkAlgNumVal vkAlgNumSlice; simp [vkAlgLimbsVal]

private theorem vk_res_grid_row_len (limbs : List Nat) (lu lv su : Nat) (g : List VkAlgNumModel)
    (hLu : 0 < lu) :
    ∀ row ∈ vkAlgGridToPoly2 limbs lu lv su g, row.length ≤ (lu - 1) + 1 := by
  intro row hr; unfold vkAlgGridToPoly2 at hr
  rw [List.mem_map] at hr; obtain ⟨j, _, rfl⟩ := hr; simp; omega

private theorem vk_res_poly1_map_extends {hdrPtr cPtr : BitVec 64} {cap : Nat}
    {s1 s2 : VkAlgArenaState} {cs : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf1 : s1.Wf) (hWf2 : s2.Wf) (hExt : s1.Extends s2)
    (hm : (VkAlgPoly1BufAt hdrPtr cPtr cap s1 cs ⋆ F) m) :
    cs.map (vkAlgNumVal s2.limbs) = cs.map (vkAlgNumVal s1.limbs) := by
  obtain ⟨_, _, _, _, ⟨_, _, hIn, _, _, _⟩, _⟩ := sep_iff.mp hm
  exact (vkAlgListNumInArena_extends hWf1 hWf2 hExt hIn).2

private theorem vk_res_sylv_combine {n dv1 dv2 : Nat} {st : VkAlgArenaState}
    {fmCs gmCs matZ matR mat2 : List VkAlgNumModel}
    (hN : n = dv1 + dv2)
    (hZVal : ∀ r c, r < n → c < n → vkAlgNumVal st.limbs (matZ.getD (r * n + c) default) = 0)
    (hRVal : ∀ r c, r < n → c < n →
      vkAlgNumVal st.limbs (matR.getD (r * n + c) default) =
        if r < dv2 ∧ r ≤ c ∧ c ≤ r + dv1 then
          (fmCs.map (vkAlgNumVal st.limbs)).getD (r + dv1 - c) 0
        else vkAlgNumVal st.limbs (matZ.getD (r * n + c) default))
    (hM2Val : ∀ r c, r < n → c < n →
      vkAlgNumVal st.limbs (mat2.getD (r * n + c) default) =
        if dv2 ≤ r ∧ r < dv2 + dv1 ∧ r - dv2 ≤ c ∧ c ≤ r - dv2 + dv2 then
          (gmCs.map (vkAlgNumVal st.limbs)).getD (r - dv2 + dv2 - c) 0
        else vkAlgNumVal st.limbs (matR.getD (r * n + c) default)) :
    ∀ r c, r < n → c < n →
      vkAlgNumVal st.limbs (mat2.getD (r * n + c) default) =
        if r < dv2 then
          if r ≤ c ∧ c ≤ r + dv1 then
            (fmCs.map (vkAlgNumVal st.limbs)).getD (r + dv1 - c) 0
          else 0
        else
          if r - dv2 ≤ c ∧ c ≤ r - dv2 + dv2 then
            (gmCs.map (vkAlgNumVal st.limbs)).getD (r - dv2 + dv2 - c) 0
          else 0 := by
  intro r c hr hc
  rw [hM2Val r c hr hc]
  by_cases hlt : r < dv2
  · rw [vk_res_ite_false (by omega), vk_res_ite_true hlt, hRVal r c hr hc, hZVal r c hr hc]
    exact vk_res_ite_iff (by omega)
  · rw [vk_res_ite_false hlt]
    have hR0 : vkAlgNumVal st.limbs (matR.getD (r * n + c) default) = 0 := by
      rw [hRVal r c hr hc, vk_res_ite_false (by omega), hZVal r c hr hc]
    rw [hR0]; exact vk_res_ite_iff (by omega)

private theorem vk_res_step_sample {lu1 lv1 su1 lu2 lv2 su2 m : Nat}
    {st stM stD : VkAlgArenaState} {g1 g2 yCs : List VkAlgNumModel} {det : VkAlgNumModel}
    (hWfM : stM.Wf) (hWfD : stD.Wf) (hExtMD : stM.Extends stD)
    (hYLen : yCs.length = m) (hYIn : ∀ x ∈ yCs, VkAlgNumInArena stM x)
    (hYPrev : ∀ k, k < m →
      CReal.ofRat (vkAlgNumVal stM.limbs (yCs.getD k default) : Rat) =
        vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
          (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1)
          (CReal.ofRat ((k : Int) : Rat)))
    (hDetEq : CReal.ofRat (vkAlgNumVal stD.limbs det : Rat) =
      vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
        (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1)
        (CReal.ofRat ((m : Int) : Rat))) :
    ∀ k, k < m + 1 →
      CReal.ofRat (vkAlgNumVal stD.limbs ((yCs ++ [det]).getD k default) : Rat) =
        vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
          (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1)
          (CReal.ofRat ((k : Int) : Rat)) := by
  intro k hk
  by_cases hlt : k < m
  · have hkl : k < yCs.length := by omega
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hYLen]; omega), Option.getD_some,
      List.getElem_append_left hkl]
    have hExtV := (vkAlgNumInArena_extends hWfM hWfD hExtMD (hYIn _ (List.getElem_mem hkl))).2
    rw [hExtV]
    have hgd := hYPrev k hlt
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some] at hgd
  · have heq : k = m := by omega
    subst heq
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hYLen, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    exact hDetEq

private theorem vk_res_finish_eq {lu1 lv1 su1 lu2 lv2 su2 deg : Nat}
    {st stM stN : VkAlgArenaState} {g1 g2 yCs cs : List VkAlgNumModel}
    (hLu1 : 0 < lu1) (hLu2 : 0 < lu2)
    (hDeg : deg = (lu1 - 1) * (lv2 - 1) + (lu2 - 1) * (lv1 - 1))
    (hCsLen : cs.length ≤ deg + 1)
    (hCsEval : ∀ k, k ≤ deg →
      vkAlgEvalPoly1Int (cs.map (vkAlgNumVal stN.limbs)) ((0 + k : Nat) : Int) =
        vkAlgNumVal stM.limbs (yCs.getD k default))
    (hYSamp : ∀ k, k < deg + 1 →
      CReal.ofRat (vkAlgNumVal stM.limbs (yCs.getD k default) : Rat) =
        vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
          (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1)
          (CReal.ofRat ((k : Int) : Rat))) :
    ∀ u : CReal, vkAlgEvalPoly1Real (cs.map (vkAlgNumVal stN.limbs)) u =
      vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
        (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1) u := by
  apply vkAlg_resultant_of_samples (du1 := lu1 - 1) (du2 := lu2 - 1)
    (vk_res_grid_row_len st.limbs lu1 lv1 su1 g1 hLu1)
    (vk_res_grid_row_len st.limbs lu2 lv2 su2 g2 hLu2)
  · have h1 := vkAlgPoly1Norm_length_le (cs.map (vkAlgNumVal stN.limbs))
    rw [List.length_map] at h1; omega
  · intro k hk
    have hEv := hCsEval k (by omega)
    rw [Nat.zero_add] at hEv; rw [hEv]; exact hYSamp k (by omega)

private theorem vk_bivres_sylv_fill_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {matPtr pHdrPtr pCPtr nBv nRowsBv maxJBv rowOffBv : BitVec 64}
    {pCap : Nat} {st : VkAlgArenaState} {mat0 pCs : List VkAlgNumModel}
    {F : Mem 64 → Prop} {ml0 : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc1 hc2 hc3 : _}
    (hNLe : nBv.toNat ≤ 24) (hRowB : rowOffBv.toNat + nRowsBv.toNat ≤ nBv.toNat)
    (hColB : nRowsBv.toNat + maxJBv.toNat ≤ nBv.toNat)
    (hMatLen : mat0.length = nBv.toNat * nBv.toNat)
    (hMatIn : ∀ x ∈ mat0, VkAlgNumInArena st x)
    (hMat0Z : ∀ r c, rowOffBv.toNat ≤ r → r < rowOffBv.toNat + nRowsBv.toNat → c < nBv.toNat →
      vkAlgNumVal st.limbs (mat0.getD (r * nBv.toNat + c) default) = 0)
    (hm0 : (VkAlgNumArrayAt matPtr mat0 ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) ml0)
    (hCont : ∀ (mat1 : List VkAlgNumModel) (ml1 : Mem 64),
      mat1.length = nBv.toNat * nBv.toNat → (∀ x ∈ mat1, VkAlgNumInArena st x) →
      (∀ r c, r < nBv.toNat → c < nBv.toNat →
        vkAlgNumVal st.limbs (mat1.getD (r * nBv.toNat + c) default) =
          if rowOffBv.toNat ≤ r ∧ r < rowOffBv.toNat + nRowsBv.toNat ∧
             r - rowOffBv.toNat ≤ c ∧ c ≤ r - rowOffBv.toNat + maxJBv.toNat then
            (pCs.map (vkAlgNumVal st.limbs)).getD (r - rowOffBv.toNat + maxJBv.toNat - c) 0
          else vkAlgNumVal st.limbs (mat0.getD (r * nBv.toNat + c) default)) →
      (VkAlgNumArrayAt matPtr mat1 ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) ml1 →
      wp Γ Q X kExit ml1) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun JsR => Blocks.cons (fun pr =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pr.fst) (Arg.var nRowsBv))
            fun c1 => Expr.jnz (Arg.var c1.fst)
            (Expr.group (sig := [[i64]])
              (fun JsJ => Blocks.cons (fun pj =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc2) (Arg.var pj.fst)
                  (Arg.var maxJBv)) fun c2 => Expr.jnz (Arg.var c2.fst)
                  (eAdd (Arg.var pr.fst) (Arg.var maxJBv) fun s1 =>
                   Expr.let_ (op2 (OpCode.sub i64) (Arg.var s1) (Arg.var pj.fst)) fun col =>
                   Expr.group (sig := [[]])
                     (fun _ => Blocks.cons (fun _ =>
                       eAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                       Expr.jump JsJ.fst (Arg.var j1, ())) Blocks.nil)
                     (fun JsIf =>
                       eAdd (Arg.var pHdrPtr) (Arg.imm 8) fun p8 =>
                       Expr.load i64 (Arg.var p8) fun pLen =>
                       Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc3) (Arg.var pj.fst)
                         (Arg.var pLen)) fun c3 => Expr.jnz (Arg.var c3.fst)
                         (eAdd (Arg.var rowOffBv) (Arg.var pr.fst) fun rr =>
                          Expr.let_ (op2 (OpCode.mul i64) (Arg.var rr) (Arg.var nBv)) fun rn =>
                          eAdd (Arg.var rn.fst) (Arg.var col.fst) fun midx =>
                          eIdx32 (Arg.var matPtr) (Arg.var midx) fun pDst =>
                          Expr.load i64 (Arg.var pHdrPtr) fun ldC =>
                          eIdx32 (Arg.var ldC) (Arg.var pj.fst) fun pSrc =>
                          Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                            (Arg.var pDst, Arg.var pSrc, ()) fun _ => Expr.jump JsIf.fst ())
                         (Expr.jump JsIf.fst ())))
                  (eAdd (Arg.var pr.fst) (Arg.imm 1) fun r1 => Expr.jump JsR.fst (Arg.var r1, ())))
                Blocks.nil)
              (fun JsJ => Expr.jump JsJ.fst (Arg.imm 0, ())))
            kExit) Blocks.nil)
        (fun JsR => Expr.jump JsR.fst (Arg.imm 0, ()))) ml0 := by
  have hN2Le : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe hNLe
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (r, ()) mlR =>
      r.toNat ≤ nRowsBv.toNat ∧ ∃ matR : List VkAlgNumModel,
        matR.length = nBv.toNat * nBv.toNat ∧ (∀ x ∈ matR, VkAlgNumInArena st x) ∧
        VkAlgHide (∀ rr cc, rr < nBv.toNat → cc < nBv.toNat →
          vkAlgNumVal st.limbs (matR.getD (rr * nBv.toNat + cc) default) =
            if rowOffBv.toNat ≤ rr ∧ rr < rowOffBv.toNat + r.toNat ∧
               rr - rowOffBv.toNat ≤ cc ∧ cc ≤ rr - rowOffBv.toNat + maxJBv.toNat then
              (pCs.map (vkAlgNumVal st.limbs)).getD (rr - rowOffBv.toNat + maxJBv.toNat - cc) 0
            else vkAlgNumVal st.limbs (mat0.getD (rr * nBv.toNat + cc) default)) ∧
        (VkAlgNumArrayAt matPtr matR ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) mlR)
    (μ := fun (r, ()) => nRowsBv.toNat - r.toNat)
  · fjump
    refine ⟨Nat.zero_le _, mat0, hMatLen, hMatIn, ⟨fun rr cc _ _ => ?_⟩, hm0H.val⟩
    exact (vk_res_ite_false (by have : (0 : BitVec 64).toNat = 0 := rfl; omega)).symm
  rename_i mlR ihR hRLe matR hRLen hRIn hRVal hmR
  have hmRH : VkAlgHide _ := ⟨hmR⟩; clear hmR
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hRLt : r.toNat < nRowsBv.toNat := by omega
      have hR1 : (r + 1).toNat = r.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      floop_inv
        (inv := fun (j, ()) mlJ =>
          j.toNat ≤ maxJBv.toNat + 1 ∧ ∃ matJ : List VkAlgNumModel,
            matJ.length = nBv.toNat * nBv.toNat ∧ (∀ x ∈ matJ, VkAlgNumInArena st x) ∧
            VkAlgHide (∀ rr cc, rr < nBv.toNat → cc < nBv.toNat →
              vkAlgNumVal st.limbs (matJ.getD (rr * nBv.toNat + cc) default) =
                if (rowOffBv.toNat ≤ rr ∧ rr < rowOffBv.toNat + r.toNat ∧
                    rr - rowOffBv.toNat ≤ cc ∧ cc ≤ rr - rowOffBv.toNat + maxJBv.toNat) ∨
                   (rr = rowOffBv.toNat + r.toNat ∧ r.toNat ≤ cc ∧ cc ≤ r.toNat + maxJBv.toNat ∧
                    r.toNat + maxJBv.toNat - cc < j.toNat) then
                  (pCs.map (vkAlgNumVal st.limbs)).getD (rr - rowOffBv.toNat + maxJBv.toNat - cc) 0
                else vkAlgNumVal st.limbs (mat0.getD (rr * nBv.toNat + cc) default)) ∧
            (VkAlgNumArrayAt matPtr matJ ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) mlJ)
        (μ := fun (j, ()) => maxJBv.toNat + 1 - j.toNat)
      · fjump
        refine ⟨Nat.zero_le _, matR, hRLen, hRIn, ⟨fun rr cc hrr hcc => ?_⟩, hmRH.val⟩
        rw [hRVal.val rr cc hrr hcc]
        exact vk_res_ite_iff (by have : (0 : BitVec 64).toNat = 0 := rfl; omega)
      rename_i mlJ ihJ hJLe matJ hJLen hJIn hJVal hmJ
      have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hJLeM : j.toNat ≤ maxJBv.toNat := by omega
          have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
          apply wp_join_group (ts := []) (P := fun () mlIf =>
            ∃ matIf : List VkAlgNumModel, matIf.length = nBv.toNat * nBv.toNat ∧
              (∀ x ∈ matIf, VkAlgNumInArena st x) ∧
              VkAlgHide (∀ rr cc, rr < nBv.toNat → cc < nBv.toNat →
                vkAlgNumVal st.limbs (matIf.getD (rr * nBv.toNat + cc) default) =
                  if (rowOffBv.toNat ≤ rr ∧ rr < rowOffBv.toNat + r.toNat ∧
                      rr - rowOffBv.toNat ≤ cc ∧ cc ≤ rr - rowOffBv.toNat + maxJBv.toNat) ∨
                     (rr = rowOffBv.toNat + r.toNat ∧ r.toNat ≤ cc ∧ cc ≤ r.toNat + maxJBv.toNat ∧
                      r.toNat + maxJBv.toNat - cc < j.toNat + 1) then
                    (pCs.map (vkAlgNumVal st.limbs)).getD
                      (rr - rowOffBv.toNat + maxJBv.toNat - cc) 0
                  else vkAlgNumVal st.limbs (mat0.getD (rr * nBv.toNat + cc) default)) ∧
              (VkAlgNumArrayAt matPtr matIf ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) mlIf)
          · rintro _Jif ⟨⟩ mlIf ⟨matIf, hIfLen, hIfIn, hIfVal, hmIf⟩
            sym =>
              fsteps_nogrp
              · ftactic => rw [hJ1]; omega
              · ftactic =>
                exact ⟨by rw [hJ1]; omega, matIf, hIfLen, hIfIn, ⟨by rw [hJ1]; exact hIfVal.val⟩,
                  hmIf⟩
          intro Jif hJif
          obtain ⟨pPad, hPRo⟩ := vkAlgPoly1BufAt_to_ro
            (fperm% hmJH.val : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mlJ)
          rcases hPRo with ⟨cP, hCsLe, hCapLe, _, hLdPC, hLdPLen, _, _, _, hPArr⟩
          dsimp only at hCsLe hCapLe hLdPLen
          have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
          have hCsLen64 := vkAlg_bv64_ofNat_toNat (n := pCs.length) (by omega)
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdPLen; sym =>
            fsteps_nogrp
            · ftactic =>
              have hJLtP : j.toNat < pCs.length := by omega
              have hSumBv : (r + maxJBv).toNat = r.toNat + maxJBv.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have hColBv : (r + maxJBv - j).toNat = r.toNat + maxJBv.toNat - j.toNat := by
                rw [BitVec.toNat_sub, hSumBv]
                have : 2 ^ 64 - j.toNat + (r.toNat + maxJBv.toNat) =
                    (r.toNat + maxJBv.toNat - j.toNat) + 2 ^ 64 := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hRowBv : (rowOffBv + r).toNat = rowOffBv.toNat + r.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have hMIdxBv : ((rowOffBv + r) * nBv + (r + maxJBv - j)).toNat =
                  (rowOffBv.toNat + r.toNat) * nBv.toNat + (r.toNat + maxJBv.toNat - j.toNat) := by
                have h := vk_bivres_mat_idx (a := rowOffBv + r) (n := nBv) (b := r + maxJBv - j)
                  (by rw [hRowBv, hColBv]
                      have := vk_bivres_idx_lt (a := rowOffBv.toNat + r.toNat)
                        (b := r.toNat + maxJBv.toNat - j.toNat) (n := nBv.toNat) (by omega)
                        (by omega); omega)
                rw [hRowBv, hColBv] at h; exact h
              have hMIdxLt : (rowOffBv.toNat + r.toNat) * nBv.toNat +
                  (r.toNat + maxJBv.toNat - j.toNat) < matJ.length :=
                hJLen ▸ vk_bivres_idx_lt (by omega) (by omega)
              have hPIn : ∀ x ∈ pCs, VkAlgNumInArena st x := by
                obtain ⟨_, _, _, _, ⟨_, _, hIn, _, _, _⟩, _⟩ := sep_iff.mp
                  (fperm% hmJH.val : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mlJ)
                exact hIn
              apply vkAlg_wp_load64 hLdPC; sym => fsteps_nogrp; ftactic =>
              (try dsimp only)
              rw [vkAlg_bv64_mul32 (i := (rowOffBv + r) * nBv + (r + maxJBv - j)), hMIdxBv]
              apply vk_wp_copy_into_arr hCopy (src := pCs[j.toNat]'hJLtP) hMIdxLt
                (fperm% hmJH.val) (fun mG hmG => by
                obtain ⟨_, hPRoG⟩ := vkAlgPoly1BufAt_to_ro
                  (fperm% hmG : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mG)
                rcases hPRoG with ⟨cPG, _, _, _, hLdG, _, _, _, _, hArrG⟩
                have hCEq : cPG = cP := by
                  have h1 : loadVal mlJ i64 pHdrPtr = some pCPtr := by
                    obtain ⟨_, _, _, _, ⟨_, _, _, _, pad, hSep⟩, _⟩ := sep_iff.mp
                      (fperm% hmJH.val : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mlJ)
                    simpa using loadVal_array64 (i := 0) (by simp)
                      (fperm% (sep_iff.mpr ⟨_, _, ‹_›, ‹_›, hSep, ‹_›⟩) :
                        (array64 pHdrPtr _ ⋆ _) mlJ)
                  have h2 : loadVal mG i64 pHdrPtr = some pCPtr := by
                    obtain ⟨_, _, _, _, ⟨_, _, _, _, pad, hSep⟩, _⟩ := sep_iff.mp
                      (fperm% hmG : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mG)
                    simpa using loadVal_array64 (i := 0) (by simp)
                      (fperm% (sep_iff.mpr ⟨_, _, ‹_›, ‹_›, hSep, ‹_›⟩) :
                        (array64 pHdrPtr _ ⋆ _) mG)
                  rw [hLdPC] at h1; rw [hLdG] at h2; cases h1; cases h2; rfl
                rw [← hCEq, vkAlg_bv64_mul32]; exact hArrG j.toNat hJLtP)
              intro m1 hm1
              sym => fsteps_nogrp; ftactic =>
              refine ⟨matJ.set _ { pCs[j.toNat]'hJLtP with pad := 0 }, by simp [hJLen],
                vk_bivres_list_set_in_arena hJIn
                  (vkAlgNumInArena_zeroPad (hPIn _ (List.getElem_mem hJLtP))),
                ⟨fun rr cc hrr hcc => ?_⟩, fperm% hm1⟩
              rw [vk_res_getD_set _ _ _ _ _ hMIdxLt]
              by_cases hE : rr * nBv.toNat + cc =
                  (rowOffBv.toNat + r.toNat) * nBv.toNat + (r.toNat + maxJBv.toNat - j.toNat)
              · obtain ⟨rfl, rfl⟩ := vk_res_idx_inj hcc (by omega) hE
                rw [vk_res_ite_true rfl, vkAlgNumVal_zeroPad, vk_res_ite_true
                  (Or.inr ⟨rfl, by omega, by omega, by omega⟩), Nat.add_sub_cancel_left,
                  show r.toNat + maxJBv.toNat - (r.toNat + maxJBv.toNat - j.toNat) = j.toNat
                    by omega,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hJLtP]),
                  Option.getD_some, List.getElem_map]
              · rw [vk_res_ite_false hE, hJVal.val rr cc hrr hcc]
                have hNotNew : ¬ (rr = rowOffBv.toNat + r.toNat ∧ r.toNat ≤ cc ∧
                    cc ≤ r.toNat + maxJBv.toNat ∧ r.toNat + maxJBv.toNat - cc = j.toNat) := by
                  rintro ⟨rfl, _, hle, hsub⟩
                  exact hE (by congr 1; omega)
                exact vk_res_ite_iff (by
                  constructor
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, h2, h3, by omega⟩
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · refine Or.inr ⟨h1, h2, h3, ?_⟩
                      by_cases he : r.toNat + maxJBv.toNat - cc = j.toNat
                      · exact absurd ⟨h1, h2, h3, he⟩ hNotNew
                      · omega)
            · ftactic =>
              have hJGeP : pCs.length ≤ j.toNat := by omega
              refine ⟨matJ, hJLen, hJIn, ⟨fun rr cc hrr hcc => ?_⟩, hmJH.val⟩
              rw [hJVal.val rr cc hrr hcc]
              by_cases hNew : rr = rowOffBv.toNat + r.toNat ∧ r.toNat ≤ cc ∧
                  cc ≤ r.toNat + maxJBv.toNat ∧ r.toNat + maxJBv.toNat - cc = j.toNat
              · obtain ⟨rfl, h2, h3, hsub⟩ := hNew
                rw [vk_res_ite_false (by omega),
                  vk_res_ite_true (Or.inr ⟨rfl, h2, h3, by omega⟩),
                  Nat.add_sub_cancel_left, hsub, hMat0Z _ cc (by omega) (by omega) hcc,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
                  Option.getD_none]
              · exact vk_res_ite_iff (by
                  constructor
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, h2, h3, by omega⟩
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · refine Or.inr ⟨h1, h2, h3, ?_⟩
                      by_cases he : r.toNat + maxJBv.toNat - cc = j.toNat
                      · exact absurd ⟨h1, h2, h3, he⟩ hNew
                      · omega)
        · ftactic => rw [hR1]; omega
        · ftactic =>
          have hJEq : j.toNat = maxJBv.toNat + 1 := by omega
          refine ⟨by rw [hR1]; omega, matJ, hJLen, hJIn, ⟨fun rr cc hrr hcc => ?_⟩, hmJH.val⟩
          rw [hJVal.val rr cc hrr hcc, hR1, hJEq]
          exact vk_res_ite_iff (by omega)
    · ftactic =>
      have hREq : r.toNat = nRowsBv.toNat := by omega
      exact hCont matR mlR hRLen hRIn (hREq ▸ hRVal.val) hmRH.val

private theorem vk_bivres_res_zero_ok {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ F) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ F) (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hCap, ol, op, hSep⟩, h2⟩ := sep_iff.mp hm
  have hmOpen : (array64 outPtr [outCPtr, ol, BitVec.ofNat 64 outCap, op] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  obtain ⟨ok0, hm0⟩ := store_array64 0#64 (i := 1) (by simp) (fperm% hmOpen)
  simp only [List.set_cons_succ, List.set_cons_zero] at hm0
  have hNil := vk_bivres_words_to_nil_arr (cap := outCap)
    (fperm% hm0 : (VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) _)
  have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0) hCap (Nat.le_refl _)
    (Nat.zero_le _) (fun _ h => by simp at h) (fun h => by omega) (fperm% hNil)
  exact ⟨ok0, fperm% hPk⟩

private theorem vk_bivres_res_one_ok {arenaPtr limbsPtr tmpPtr outPtr outCPtr : BitVec 64}
    {outCap : Nat} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hCapPos : 1 ≤ outCap)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
    let c0 : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) 1#64
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 outCPtr (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (outCPtr + 8#64) 1#64
    let m5 := storeMem m4 i64 (outCPtr + 16#64) 0#64
    let m6 := storeMem m5 i64 (outCPtr + 24#64) 0#64
    let m7 := storeMem m6 i64 (outPtr + 8#64) 1#64
    st1.Wf ∧ st.Extends st1 ∧ vkAlgNumVal st1.limbs c0 = 1 ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧
    loadVal m2 i64 outPtr = some outCPtr ∧ storeOk m2 i64 outCPtr ∧
    loadVal m3 i64 outPtr = some outCPtr ∧ storeOk m3 i64 (outCPtr + 8#64) ∧
    loadVal m4 i64 outPtr = some outCPtr ∧ storeOk m4 i64 (outCPtr + 16#64) ∧
    loadVal m5 i64 outPtr = some outCPtr ∧ storeOk m5 i64 (outCPtr + 24#64) ∧
    storeOk m6 i64 (outPtr + 8#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st1 [c0] ⋆ F) m7 := by
  obtain ⟨m1, m2, hu, hdj, ⟨hCapLe, ol, op, hSep⟩, h2⟩ := sep_iff.mp
    (fperm% hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hmOpen : (array64 outPtr [outCPtr, ol, BitVec.ofNat 64 outCap, op] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  have hSp := vkAlgWordSlots_split_sep (n := 4 * outCap) 4 (by omega)
    (fperm% hmOpen : (VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) m)
  rw [show 8 * 4 = 32 * 1 by decide, show 4 * outCap - 4 = 4 * (outCap - 1) by omega] at hSp
  obtain ⟨hWf1, hExt1, hIn1, hAdd1, okL, okLen, hm2⟩ :=
    vkAlg_arena_store1_steps hWf hFit (v := 1) (by decide) (by decide) (fperm% hSp)
  let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) 1#64
  let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
  let m3 := storeMem m2 i64 outCPtr (BitVec.ofNat 64 st.len)
  let m4 := storeMem m3 i64 (outCPtr + 8#64) 1#64
  let m5 := storeMem m4 i64 (outCPtr + 16#64) 0#64
  have hLd2 : loadVal m2 i64 outPtr = some outCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm2 : (array64 outPtr _ ⋆ _) m2)
  have hLen := hWf.1; have hCap := hWf.2.1; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨od0, od1, od2, od3, ⟨Q3, hm3⟩, ⟨Q4, hm4⟩, ⟨Q5, hm5⟩, hm6⟩ :=
    vkAlgNumSlot_store_steps ⟨st.len, 1, 0, 0⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (fperm% [VkAlgNumSlot] hm2 : (VkAlgNumSlot outCPtr ⋆ _) m2)
  have hLd3 : loadVal m3 i64 outPtr = some outCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm3 : (array64 outPtr _ ⋆ _) m3)
  have hLd4 : loadVal m4 i64 outPtr = some outCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm4 : (array64 outPtr _ ⋆ _) m4)
  have hLd5 : loadVal m5 i64 outPtr = some outCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hm5 : (array64 outPtr _ ⋆ _) m5)
  obtain ⟨okOL, hm7⟩ := store_array64 1#64 (i := 1) (by simp)
    (fperm% hm6 : (array64 outPtr _ ⋆ _) _)
  simp only [List.set_cons_succ, List.set_cons_zero] at hm7
  have hArr1 : (VkAlgNumArrayAt outCPtr [⟨st.len, 1, 0, 0⟩] ⋆ _) _ :=
    vkAlgNumArrayAt_snoc (xs := []) (x := ⟨st.len, 1, 0, 0⟩) (by
      rw [vkAlgNumArrayAt_nil, List.length_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, emp_sep]
      exact fperm% hm7)
  have hPk := vkAlgPoly1BufSlot_pack (st := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩)
    (xs := [⟨st.len, 1, 0, 0⟩]) (dlen := 1) hCapLe (by simp) (by simp; omega)
    (by intro n hn; simp at hn; subst hn; exact hIn1) (by intro _; simp) (fperm% hArr1)
  rw [show ([⟨st.len, 1, 0, 0⟩] : List VkAlgNumModel).take 1 = [⟨st.len, 1, 0, 0⟩] from rfl] at hPk
  exact ⟨hWf1, hExt1, vkAlg_arena_store1_val hWf hFit (v := 1) (by decide) (by decide),
    hAdd1, okL, okLen, hLd2, od0, hLd3, od1, hLd4, od2, hLd5, od3, okOL, fperm% hPk⟩

private abbrev VkResState (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr ratsPtr :
    BitVec 64) (outCap n2 degB : Nat) (st : VkAlgArenaState) (base1 : Nat)
    (matP fmP gmP umNumP : Mem 64 → Prop) (yCs : List VkAlgNumModel) (mR : Mem 64) :
    Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
  VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
  matP ⋆ VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (462 + n2))) (4 * (576 - n2)) ⋆
  fmP ⋆ gmP ⋆ VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
  VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1170)) yCs (degB + 1) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (1170 + (degB + 1)))) (4 * (33 - (degB + 1))) ⋆
  umNumP ⋆ VkAlgNumAt (ratsPtr + 96#64) ⟨base1, 1, 0, 0⟩ ⋆ Eq mR

private abbrev eSylvZero {hc : Ty.bool = Ty.bool} (matPtr nBv zOffBv : BitVec 64)
    (kExit : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun JsZ => Blocks.cons (fun pidx =>
    Expr.let_ (op2 (OpCode.mul i64) (Arg.var nBv) (Arg.var nBv)) fun nn =>
    Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var pidx.fst) (Arg.var nn.fst))
      fun cz => Expr.jnz (Arg.var cz.fst)
      (eIdx32 (Arg.var matPtr) (Arg.var pidx.fst) fun p0 =>
       Expr.store (t := i64) (Arg.var zOffBv) (Arg.var p0)
         (eIdx32 (Arg.var matPtr) (Arg.var pidx.fst) fun p1 =>
          eAdd (Arg.var p1) (Arg.imm 8) fun p18 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p18)
            (eIdx32 (Arg.var matPtr) (Arg.var pidx.fst) fun p2 =>
             eAdd (Arg.var p2) (Arg.imm 16) fun p216 =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var p216)
               (eIdx32 (Arg.var matPtr) (Arg.var pidx.fst) fun p3 =>
                eAdd (Arg.var p3) (Arg.imm 24) fun p324 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p324)
                  (eAdd (Arg.var pidx.fst) (Arg.imm 1) fun idx1 =>
                   Expr.jump JsZ.fst (Arg.var idx1, ()))))))
      kExit) Blocks.nil) (fun JsZ => Expr.jump JsZ.fst (Arg.imm 0, ()))

private abbrev eSylvB1 {hc1 hc2 hc3 : Ty.bool = Ty.bool}
    (matPtr pHdrPtr nBv nRowsBv maxJBv : BitVec 64)
    (kExit : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun JsR => Blocks.cons (fun pr =>
    Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pr.fst) (Arg.var nRowsBv))
      fun c1 => Expr.jnz (Arg.var c1.fst)
      (Expr.group (sig := [[i64]]) (fun JsJ => Blocks.cons (fun pj =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc2) (Arg.var pj.fst) (Arg.var maxJBv))
          fun c2 => Expr.jnz (Arg.var c2.fst)
          (eAdd (Arg.var pr.fst) (Arg.var maxJBv) fun s1 =>
           Expr.let_ (op2 (OpCode.sub i64) (Arg.var s1) (Arg.var pj.fst)) fun col =>
           Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             eAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
             Expr.jump JsJ.fst (Arg.var j1, ())) Blocks.nil)
             (fun JsIf =>
               eAdd (Arg.var pHdrPtr) (Arg.imm 8) fun p8 =>
               Expr.load i64 (Arg.var p8) fun pLen =>
               Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc3) (Arg.var pj.fst)
                 (Arg.var pLen)) fun c3 => Expr.jnz (Arg.var c3.fst)
                 (Expr.let_ (op2 (OpCode.mul i64) (Arg.var pr.fst) (Arg.var nBv)) fun rn =>
                  eAdd (Arg.var rn.fst) (Arg.var col.fst) fun midx =>
                  eIdx32 (Arg.var matPtr) (Arg.var midx) fun pDst =>
                  Expr.load i64 (Arg.var pHdrPtr) fun ldC =>
                  eIdx32 (Arg.var ldC) (Arg.var pj.fst) fun pSrc =>
                  Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                    (Arg.var pDst, Arg.var pSrc, ()) fun _ => Expr.jump JsIf.fst ())
                 (Expr.jump JsIf.fst ())))
          (eAdd (Arg.var pr.fst) (Arg.imm 1) fun r1 => Expr.jump JsR.fst (Arg.var r1, ())))
        Blocks.nil) (fun JsJ => Expr.jump JsJ.fst (Arg.imm 0, ())))
      kExit) Blocks.nil) (fun JsR => Expr.jump JsR.fst (Arg.imm 0, ()))

private abbrev eSylvB2 {hc1 hc2 hc3 : Ty.bool = Ty.bool}
    (matPtr pHdrPtr nBv nRowsBv maxJBv rowOffBv : BitVec 64)
    (kExit : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun JsR => Blocks.cons (fun pr =>
    Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pr.fst) (Arg.var nRowsBv))
      fun c1 => Expr.jnz (Arg.var c1.fst)
      (Expr.group (sig := [[i64]]) (fun JsJ => Blocks.cons (fun pj =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc2) (Arg.var pj.fst) (Arg.var maxJBv))
          fun c2 => Expr.jnz (Arg.var c2.fst)
          (eAdd (Arg.var pr.fst) (Arg.var maxJBv) fun s1 =>
           Expr.let_ (op2 (OpCode.sub i64) (Arg.var s1) (Arg.var pj.fst)) fun col =>
           Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             eAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
             Expr.jump JsJ.fst (Arg.var j1, ())) Blocks.nil)
             (fun JsIf =>
               eAdd (Arg.var pHdrPtr) (Arg.imm 8) fun p8 =>
               Expr.load i64 (Arg.var p8) fun pLen =>
               Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc3) (Arg.var pj.fst)
                 (Arg.var pLen)) fun c3 => Expr.jnz (Arg.var c3.fst)
                 (eAdd (Arg.var rowOffBv) (Arg.var pr.fst) fun rr =>
                  Expr.let_ (op2 (OpCode.mul i64) (Arg.var rr) (Arg.var nBv)) fun rn =>
                  eAdd (Arg.var rn.fst) (Arg.var col.fst) fun midx =>
                  eIdx32 (Arg.var matPtr) (Arg.var midx) fun pDst =>
                  Expr.load i64 (Arg.var pHdrPtr) fun ldC =>
                  eIdx32 (Arg.var ldC) (Arg.var pj.fst) fun pSrc =>
                  Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                    (Arg.var pDst, Arg.var pSrc, ()) fun _ => Expr.jump JsIf.fst ())
                 (Expr.jump JsIf.fst ())))
          (eAdd (Arg.var pr.fst) (Arg.imm 1) fun r1 => Expr.jump JsR.fst (Arg.var r1, ())))
        Blocks.nil) (fun JsJ => Expr.jump JsJ.fst (Arg.imm 0, ())))
      kExit) Blocks.nil) (fun JsR => Expr.jump JsR.fst (Arg.imm 0, ()))

private theorem vk_bivres_sylv_zero_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {matPtr nBv : BitVec 64} {zOff : Nat} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m0 : Mem 64}
    {kExit : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hNLe : nBv.toNat ≤ 24) (hZLe : zOff ≤ st.len)
    (hm0 : (VkAlgWordSlots matPtr (4 * (nBv.toNat * nBv.toNat)) ⋆ F) m0)
    (hCont : ∀ (matZ : List VkAlgNumModel) (mlZ : Mem 64),
      matZ.length = nBv.toNat * nBv.toNat → (∀ x ∈ matZ, VkAlgNumInArena st x) →
      (∀ r c, r < nBv.toNat → c < nBv.toNat →
        vkAlgNumVal st.limbs (matZ.getD (r * nBv.toNat + c) default) = 0) →
      (VkAlgNumArrayAt matPtr matZ ⋆ F) mlZ → wp Γ Q X kExit mlZ) :
    wp Γ Q X (eSylvZero (hc := hc) matPtr nBv (BitVec.ofNat 64 zOff) kExit) m0 := by
  have hN2Le : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe hNLe
  have hN2Bv : (nBv * nBv).toNat = nBv.toNat * nBv.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hZ64 : zOff < 2 ^ 64 := by
    have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (idx, ()) mlZ =>
      idx.toNat ≤ nBv.toNat * nBv.toNat ∧
      ∃ matZ : List VkAlgNumModel, matZ.length = idx.toNat ∧ (∀ x ∈ matZ, VkAlgNumInArena st x) ∧
        VkAlgHide (∀ p, p < idx.toNat → vkAlgNumVal st.limbs (matZ.getD p default) = 0) ∧
        (VkNewtonArrTail matPtr matZ (nBv.toNat * nBv.toNat) ⋆ F) mlZ)
    (μ := fun (idx, ()) => nBv.toNat * nBv.toNat - idx.toNat)
  · fjump
    have hM0 := vk_bivres_words_to_nil_arr (cap := nBv.toNat * nBv.toNat) hm0H.val
    exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h,
      ⟨fun _ h => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩, fperm% hM0⟩
  rename_i mlZ ihZ hZLe' matZ hZLen hZIn hZVal hmZ
  have hmZH : VkAlgHide _ := ⟨hmZ⟩; clear hmZ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hZLt : idx.toNat < nBv.toNat * nBv.toNat := by rw [hN2Bv] at *; omega
      have hI1 : (idx + 1).toNat = idx.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      obtain ⟨o0, o1, o2, o3, hmZ1⟩ := vk_bivres_store_zero_snoc (arrPtr := matPtr) (xs := matZ)
        (cap := nBv.toNat * nBv.toNat) (off := zOff) (by omega) hZ64 (fperm% hmZH.val)
      have hmZ1H : VkAlgHide _ := ⟨hmZ1⟩; clear hmZ1
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := idx), ← hZLen]
      apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := idx), ← hZLen]
      apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := idx), ← hZLen]
      apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := idx), ← hZLen]
      apply vkAlg_wp_store64_imm o3
      sym =>
        fsteps_nogrp
        · ftactic => rw [hI1]; omega
        · ftactic =>
          refine ⟨by rw [hI1]; omega, matZ ++ [⟨zOff, 0, 0, 0⟩],
            by rw [List.length_append, List.length_singleton, hZLen, hI1],
            vk_bivres_list_snoc_in_arena hZIn (vk_bivres_zero_in_arena hWf hZLe), ⟨fun p hp => ?_⟩,
            by rw [List.length_append, List.length_singleton]; exact fperm% hmZ1H.val⟩
          rw [hI1] at hp
          by_cases hlt : p < idx.toNat
          · have hpl : p < matZ.length := by omega
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
              List.getElem_append_left hpl]
            have h0 := hZVal.val p hlt
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl, Option.getD_some] at h0
          · have heq : p = matZ.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact vk_res_numVal_len0 st.limbs zOff
    ftactic =>
    have hZFull : matZ.length = nBv.toNat * nBv.toNat := by rw [hN2Bv] at *; omega
    exact hCont matZ mlZ hZFull hZIn (fun r c hr hc => hZVal.val _ (by
      rw [← hZLen, hZFull]; exact vk_bivres_idx_lt hr hc))
      (vk_bivres_arr_tail_full hZFull hmZH.val)

private theorem vk_bivres_sylv_b1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {matPtr pHdrPtr pCPtr nBv nRowsBv maxJBv : BitVec 64}
    {pCap : Nat} {st : VkAlgArenaState} {mat0 pCs : List VkAlgNumModel}
    {F : Mem 64 → Prop} {ml0 : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc1 hc2 hc3 : Ty.bool = Ty.bool}
    (hNLe : nBv.toNat ≤ 24) (hRowB : nRowsBv.toNat ≤ nBv.toNat)
    (hColB : nRowsBv.toNat + maxJBv.toNat ≤ nBv.toNat)
    (hMatLen : mat0.length = nBv.toNat * nBv.toNat)
    (hMatIn : ∀ x ∈ mat0, VkAlgNumInArena st x)
    (hMat0Z : ∀ r c, r < nRowsBv.toNat → c < nBv.toNat →
      vkAlgNumVal st.limbs (mat0.getD (r * nBv.toNat + c) default) = 0)
    (hm0 : (VkAlgNumArrayAt matPtr mat0 ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) ml0)
    (hCont : ∀ (mat1 : List VkAlgNumModel) (ml1 : Mem 64),
      mat1.length = nBv.toNat * nBv.toNat → (∀ x ∈ mat1, VkAlgNumInArena st x) →
      (∀ r c, r < nBv.toNat → c < nBv.toNat →
        vkAlgNumVal st.limbs (mat1.getD (r * nBv.toNat + c) default) =
          if r < nRowsBv.toNat ∧ r ≤ c ∧ c ≤ r + maxJBv.toNat then
            (pCs.map (vkAlgNumVal st.limbs)).getD (r + maxJBv.toNat - c) 0
          else vkAlgNumVal st.limbs (mat0.getD (r * nBv.toNat + c) default)) →
      (VkAlgNumArrayAt matPtr mat1 ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) ml1 →
      wp Γ Q X kExit ml1) :
    wp Γ Q X (eSylvB1 (hc1 := hc1) (hc2 := hc2) (hc3 := hc3) matPtr pHdrPtr nBv nRowsBv maxJBv
      kExit) ml0 := by
  have hN2Le : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe hNLe
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (r, ()) mlR =>
      r.toNat ≤ nRowsBv.toNat ∧ ∃ matR : List VkAlgNumModel,
        matR.length = nBv.toNat * nBv.toNat ∧ (∀ x ∈ matR, VkAlgNumInArena st x) ∧
        VkAlgHide (∀ rr cc, rr < nBv.toNat → cc < nBv.toNat →
          vkAlgNumVal st.limbs (matR.getD (rr * nBv.toNat + cc) default) =
            if rr < r.toNat ∧ rr ≤ cc ∧ cc ≤ rr + maxJBv.toNat then
              (pCs.map (vkAlgNumVal st.limbs)).getD (rr + maxJBv.toNat - cc) 0
            else vkAlgNumVal st.limbs (mat0.getD (rr * nBv.toNat + cc) default)) ∧
        (VkAlgNumArrayAt matPtr matR ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) mlR)
    (μ := fun (r, ()) => nRowsBv.toNat - r.toNat)
  · fjump
    refine ⟨Nat.zero_le _, mat0, hMatLen, hMatIn, ⟨fun rr cc _ _ => ?_⟩, hm0H.val⟩
    exact (vk_res_ite_false (by have : (0 : BitVec 64).toNat = 0 := rfl; omega)).symm
  rename_i mlR ihR hRLe matR hRLen hRIn hRVal hmR
  have hmRH : VkAlgHide _ := ⟨hmR⟩; clear hmR
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hRLt : r.toNat < nRowsBv.toNat := by omega
      have hR1 : (r + 1).toNat = r.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      floop_inv
        (inv := fun (j, ()) mlJ =>
          j.toNat ≤ maxJBv.toNat + 1 ∧ ∃ matJ : List VkAlgNumModel,
            matJ.length = nBv.toNat * nBv.toNat ∧ (∀ x ∈ matJ, VkAlgNumInArena st x) ∧
            VkAlgHide (∀ rr cc, rr < nBv.toNat → cc < nBv.toNat →
              vkAlgNumVal st.limbs (matJ.getD (rr * nBv.toNat + cc) default) =
                if (rr < r.toNat ∧ rr ≤ cc ∧ cc ≤ rr + maxJBv.toNat) ∨
                   (rr = r.toNat ∧ r.toNat ≤ cc ∧ cc ≤ r.toNat + maxJBv.toNat ∧
                    r.toNat + maxJBv.toNat - cc < j.toNat) then
                  (pCs.map (vkAlgNumVal st.limbs)).getD (rr + maxJBv.toNat - cc) 0
                else vkAlgNumVal st.limbs (mat0.getD (rr * nBv.toNat + cc) default)) ∧
            (VkAlgNumArrayAt matPtr matJ ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) mlJ)
        (μ := fun (j, ()) => maxJBv.toNat + 1 - j.toNat)
      · fjump
        refine ⟨Nat.zero_le _, matR, hRLen, hRIn, ⟨fun rr cc hrr hcc => ?_⟩, hmRH.val⟩
        rw [hRVal.val rr cc hrr hcc]
        exact vk_res_ite_iff (by have : (0 : BitVec 64).toNat = 0 := rfl; omega)
      rename_i mlJ ihJ hJLe matJ hJLen hJIn hJVal hmJ
      have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hJLeM : j.toNat ≤ maxJBv.toNat := by omega
          have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
          apply wp_join_group (ts := []) (P := fun () mlIf =>
            ∃ matIf : List VkAlgNumModel, matIf.length = nBv.toNat * nBv.toNat ∧
              (∀ x ∈ matIf, VkAlgNumInArena st x) ∧
              VkAlgHide (∀ rr cc, rr < nBv.toNat → cc < nBv.toNat →
                vkAlgNumVal st.limbs (matIf.getD (rr * nBv.toNat + cc) default) =
                  if (rr < r.toNat ∧ rr ≤ cc ∧ cc ≤ rr + maxJBv.toNat) ∨
                     (rr = r.toNat ∧ r.toNat ≤ cc ∧ cc ≤ r.toNat + maxJBv.toNat ∧
                      r.toNat + maxJBv.toNat - cc < j.toNat + 1) then
                    (pCs.map (vkAlgNumVal st.limbs)).getD (rr + maxJBv.toNat - cc) 0
                  else vkAlgNumVal st.limbs (mat0.getD (rr * nBv.toNat + cc) default)) ∧
              (VkAlgNumArrayAt matPtr matIf ⋆ VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ F) mlIf)
          · rintro _Jif ⟨⟩ mlIf ⟨matIf, hIfLen, hIfIn, hIfVal, hmIf⟩
            sym =>
              fsteps_nogrp
              · ftactic => rw [hJ1]; omega
              · ftactic =>
                exact ⟨by rw [hJ1]; omega, matIf, hIfLen, hIfIn, ⟨by rw [hJ1]; exact hIfVal.val⟩,
                  hmIf⟩
          intro Jif hJif
          obtain ⟨_, hPRo⟩ := vkAlgPoly1BufAt_to_ro
            (fperm% hmJH.val : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mlJ)
          rcases hPRo with ⟨cP, hCsLe, hCapLe, _, hLdPC, hLdPLen, _, _, _, _⟩
          dsimp only at hCsLe hCapLe hLdPLen
          have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
          have hCsLen64 := vkAlg_bv64_ofNat_toNat (n := pCs.length) (by omega)
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdPLen; sym =>
            fsteps_nogrp
            · ftactic =>
              have hJLtP : j.toNat < pCs.length := by omega
              have hSumBv : (r + maxJBv).toNat = r.toNat + maxJBv.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have hColBv : (r + maxJBv - j).toNat = r.toNat + maxJBv.toNat - j.toNat := by
                rw [BitVec.toNat_sub, hSumBv]
                have : 2 ^ 64 - j.toNat + (r.toNat + maxJBv.toNat) =
                    (r.toNat + maxJBv.toNat - j.toNat) + 2 ^ 64 := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hMIdxBv : (r * nBv + (r + maxJBv - j)).toNat =
                  r.toNat * nBv.toNat + (r.toNat + maxJBv.toNat - j.toNat) := by
                have h := vk_bivres_mat_idx (a := r) (n := nBv) (b := r + maxJBv - j)
                  (by rw [hColBv]
                      have := vk_bivres_idx_lt (a := r.toNat)
                        (b := r.toNat + maxJBv.toNat - j.toNat) (n := nBv.toNat) (by omega)
                        (by omega); omega)
                rw [hColBv] at h; exact h
              have hMIdxLt : r.toNat * nBv.toNat + (r.toNat + maxJBv.toNat - j.toNat) <
                  matJ.length := hJLen ▸ vk_bivres_idx_lt (by omega) (by omega)
              have hPIn : ∀ x ∈ pCs, VkAlgNumInArena st x := by
                obtain ⟨_, _, _, _, ⟨_, _, hIn, _, _, _⟩, _⟩ :=
                  sep_iff.mp (fperm% hmJH.val : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mlJ)
                exact hIn
              apply vkAlg_wp_load64 hLdPC; sym => fsteps_nogrp; ftactic =>
              (try dsimp only); rw [vkAlg_bv64_mul32 (i := r * nBv + (r + maxJBv - j)), hMIdxBv]
              apply vk_wp_copy_into_arr hCopy (src := pCs[j.toNat]'hJLtP) hMIdxLt
                (fperm% hmJH.val) (fun mG hmG => by
                obtain ⟨_, hPRoG⟩ := vkAlgPoly1BufAt_to_ro
                  (fperm% hmG : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mG)
                rcases hPRoG with ⟨cPG, _, _, _, hLdG, _, _, _, _, hArrG⟩
                have hCEq : cPG = cP := by
                  have h1 : loadVal mlJ i64 pHdrPtr = some pCPtr := by
                    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hSep⟩, _⟩ := sep_iff.mp
                      (fperm% hmJH.val : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mlJ)
                    simpa using loadVal_array64 (i := 0) (by simp)
                      (fperm% (sep_iff.mpr ⟨_, _, ‹_›, ‹_›, hSep, ‹_›⟩) :
                        (array64 pHdrPtr _ ⋆ _) mlJ)
                  have h2 : loadVal mG i64 pHdrPtr = some pCPtr := by
                    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hSep⟩, _⟩ := sep_iff.mp
                      (fperm% hmG : (VkAlgPoly1BufAt pHdrPtr pCPtr pCap st pCs ⋆ _) mG)
                    simpa using loadVal_array64 (i := 0) (by simp)
                      (fperm% (sep_iff.mpr ⟨_, _, ‹_›, ‹_›, hSep, ‹_›⟩) :
                        (array64 pHdrPtr _ ⋆ _) mG)
                  exact (Option.some.inj (hLdG.symm.trans h2)).trans
                    (Option.some.inj (hLdPC.symm.trans h1)).symm
                rw [← hCEq, vkAlg_bv64_mul32]; exact hArrG j.toNat hJLtP)
              intro m1 hm1
              sym => fsteps_nogrp; ftactic =>
              refine ⟨matJ.set _ { pCs[j.toNat]'hJLtP with pad := 0 }, by simp [hJLen],
                vk_bivres_list_set_in_arena hJIn
                  (vkAlgNumInArena_zeroPad (hPIn _ (List.getElem_mem hJLtP))),
                ⟨fun rr cc hrr hcc => ?_⟩, fperm% hm1⟩
              rw [vk_res_getD_set _ _ _ _ _ hMIdxLt]
              by_cases hE : rr * nBv.toNat + cc =
                  r.toNat * nBv.toNat + (r.toNat + maxJBv.toNat - j.toNat)
              · obtain ⟨rfl, rfl⟩ := vk_res_idx_inj hcc (by omega) hE
                rw [vk_res_ite_true rfl, vkAlgNumVal_zeroPad, vk_res_ite_true
                  (Or.inr ⟨rfl, by omega, by omega, by omega⟩),
                  show r.toNat + maxJBv.toNat - (r.toNat + maxJBv.toNat - j.toNat) = j.toNat
                    by omega,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hJLtP]),
                  Option.getD_some, List.getElem_map]
              · rw [vk_res_ite_false hE, hJVal.val rr cc hrr hcc]
                have hNotNew : ¬ (rr = r.toNat ∧ r.toNat ≤ cc ∧
                    cc ≤ r.toNat + maxJBv.toNat ∧ r.toNat + maxJBv.toNat - cc = j.toNat) := by
                  rintro ⟨rfl, _, hle, hsub⟩
                  exact hE (by congr 1; omega)
                exact vk_res_ite_iff (by
                  constructor
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, h2, h3, by omega⟩
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · refine Or.inr ⟨h1, h2, h3, ?_⟩
                      by_cases he : r.toNat + maxJBv.toNat - cc = j.toNat
                      · exact absurd ⟨h1, h2, h3, he⟩ hNotNew
                      · omega)
            · ftactic =>
              have hJGeP : pCs.length ≤ j.toNat := by omega
              refine ⟨matJ, hJLen, hJIn, ⟨fun rr cc hrr hcc => ?_⟩, hmJH.val⟩
              rw [hJVal.val rr cc hrr hcc]
              by_cases hNew : rr = r.toNat ∧ r.toNat ≤ cc ∧
                  cc ≤ r.toNat + maxJBv.toNat ∧ r.toNat + maxJBv.toNat - cc = j.toNat
              · obtain ⟨rfl, h2, h3, hsub⟩ := hNew
                rw [vk_res_ite_false (by omega),
                  vk_res_ite_true (Or.inr ⟨rfl, h2, h3, by omega⟩),
                  hsub, hMat0Z _ cc (by omega) hcc, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by simp; omega), Option.getD_none]
              · exact vk_res_ite_iff (by
                  constructor
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨h1, h2, h3, by omega⟩
                  · rintro (h | ⟨h1, h2, h3, h4⟩)
                    · exact Or.inl h
                    · refine Or.inr ⟨h1, h2, h3, ?_⟩
                      by_cases he : r.toNat + maxJBv.toNat - cc = j.toNat
                      · exact absurd ⟨h1, h2, h3, he⟩ hNew
                      · omega)
        · ftactic => rw [hR1]; omega
        · ftactic =>
          have hJEq : j.toNat = maxJBv.toNat + 1 := by omega
          refine ⟨by rw [hR1]; omega, matJ, hJLen, hJIn, ⟨fun rr cc hrr hcc => ?_⟩, hmJH.val⟩
          rw [hJVal.val rr cc hrr hcc, hR1, hJEq]
          exact vk_res_ite_iff (by omega)
    · ftactic =>
      have hREq : r.toNat = nRowsBv.toNat := by omega
      exact hCont matR mlR hRLen hRIn (hREq ▸ hRVal.val) hmRH.val

private theorem vk_bivres_res_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hDet : Γ.Has "brep_vkalg_mat_det_bareiss" brepVkAlgMatDetBareissSpec)
    (hNewton : Γ.Has "brep_vkalg_newton_interp" brepVkAlgNewtonInterpSpec)
    {arenaPtr fPtr gPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr :
      BitVec 64} {nCap pCap bCap rCap outCap lu1 lv1 su1 lu2 lv2 su2 : Nat}
    {dv1Bv dv2Bv nBv degBv : BitVec 64} {st st1 : VkAlgArenaState}
    {g1 g2 : List VkAlgNumModel} {mR ml0 : Mem 64} {R : Mem 64 → Prop}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 : _}
    (hRm : R mR) (hWf : st.Wf) (hWf1 : st1.Wf) (hExt1 : st.Extends st1) (hBaseLt : st.len < st1.len)
    (hIn1 : VkAlgNumInArena st1 ⟨st.len, 1, 0, 0⟩)
    (hDenVal1 : vkAlgNumVal st1.limbs ⟨st.len, 1, 0, 0⟩ = 1)
    (hLu1Pos : 0 < lu1) (hLv1Pos : 0 < lv1) (hLu2Pos : 0 < lu2) (hLv2Pos : 0 < lv2)
    (hLu1Su1 : lu1 ≤ su1) (hLu2Su2 : lu2 ≤ su2)
    (hG1Len : g1.length = lv1 * su1) (hG2Len : g2.length = lv2 * su2)
    (hG1In : VkAlgPoly2GridInArena st lu1 lv1 su1 g1)
    (hG2In : VkAlgPoly2GridInArena st lu2 lv2 su2 g2)
    (hFRoR : VkAlgPoly2RoAt fPtr lu1 lv1 su1 g1 mR)
    (hGRoR : VkAlgPoly2RoAt gPtr lu2 lv2 su2 g2 mR)
    (hScrR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hDv1 : dv1Bv.toNat = lv1 - 1) (hDv2 : dv2Bv.toNat = lv2 - 1)
    (hNBv : nBv.toNat = (lv1 - 1) + (lv2 - 1)) (hNLe24 : nBv.toNat ≤ 24)
    (hDegVal : degBv.toNat = (lu1 - 1) * (lv2 - 1) + (lu2 - 1) * (lv1 - 1))
    (hDegLe32 : degBv.toNat ≤ 32)
    (hm0 : VkResState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr ratsPtr outCap
      (nBv.toNat * nBv.toNat) degBv.toNat st1 st.len
      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * (nBv.toNat * nBv.toNat)))
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14))
        (numsPtr + BitVec.ofNat 64 (32 * 1038)) 33)
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15))
        (numsPtr + BitVec.ofNat 64 (32 * 1071)) 33)
      (VkAlgNumSlot (ratsPtr + 64#64)) [] mR ml0)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
        ((lu1 = 0 ∨ lv1 = 0 ∨ lu2 = 0 ∨ lv2 = 0) → outCs = []) ∧
        (0 < lu1 → 0 < lv1 → 0 < lu2 → 0 < lv2 →
          ∀ u : CReal, vkAlgEvalPoly1Real (outCs.map (vkAlgNumVal st'.limbs)) u =
            vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
              (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1) u) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun JsM => Blocks.cons (fun pm =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc1) (Arg.var pm.fst) (Arg.var degBv))
            fun c1 => Expr.jnz (Arg.var c1.fst)
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ =>
                Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                  "brep_vkalg_poly2_eval_u_rat"
                  (Arg.var arenaPtr, Arg.var fPtr, Arg.var (ratsPtr + 64#64),
                   Arg.var (polysPtr + BitVec.ofNat 64 (32 * 14)), Arg.var scrPtr, ()) fun rc1 =>
                eChkRc (hc := hc4) rc1.fst
                  (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                     "brep_vkalg_poly2_eval_u_rat"
                     (Arg.var arenaPtr, Arg.var gPtr, Arg.var (ratsPtr + 64#64),
                      Arg.var (polysPtr + BitVec.ofNat 64 (32 * 15)), Arg.var scrPtr, ()) fun rc2 =>
                   eChkRc (hc := hc5) rc2.fst
                     (eSylvZero (hc := hc6) (numsPtr + BitVec.ofNat 64 (32 * 462)) nBv
                        (BitVec.ofNat 64 st.len)
                        (eSylvB1 (hc1 := hc7) (hc2 := hc8) (hc3 := hc9)
                          (numsPtr + BitVec.ofNat 64 (32 * 462))
                          (polysPtr + BitVec.ofNat 64 (32 * 14)) nBv dv2Bv dv1Bv
                          (eSylvB2 (hc1 := hc10) (hc2 := hc11) (hc3 := hc12)
                            (numsPtr + BitVec.ofNat 64 (32 * 462))
                            (polysPtr + BitVec.ofNat 64 (32 * 15)) nBv dv1Bv dv2Bv dv2Bv
                            (eIdx32 (Arg.var (numsPtr + BitVec.ofNat 64 (32 * 1170)))
                               (Arg.var pm.fst) fun pYm =>
                             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                               "brep_vkalg_mat_det_bareiss"
                               (Arg.var arenaPtr,
                                Arg.var (numsPtr + BitVec.ofNat 64 (32 * 462)),
                                Arg.var nBv, Arg.var pYm, ()) fun rcD =>
                             eChkRc (hc := hc13) rcD.fst
                               (eAdd (Arg.var pm.fst) (Arg.imm 1) fun m1 =>
                                Expr.jump JsM.fst (Arg.var m1, ())))))))) Blocks.nil)
              (fun JsU =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var pm.fst) (Arg.imm 0))
                  fun c2 => Expr.jnz (Arg.var c2.fst)
                  (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len))
                     (Arg.var (ratsPtr + 64#64))
                     (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 8) fun p8 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var p8)
                        (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 16) fun p16 =>
                         Expr.store (t := i64) (Arg.imm 0) (Arg.var p16)
                           (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 24) fun p24 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var p24)
                              (Expr.jump JsU.fst ())))))
                  (eAdd (Arg.var arenaPtr) (Arg.imm 8) fun pa8 =>
                   Expr.load i64 (Arg.var pa8) fun bm =>
                   eAdd (Arg.var arenaPtr) (Arg.imm 16) fun pa16 =>
                   Expr.load i64 (Arg.var pa16) fun cap =>
                   Expr.let_ (op2 (OpCode.sub i64) (Arg.var cap) (Arg.var bm)) fun rem =>
                   Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc3) (Arg.imm 1)
                     (Arg.var rem.fst)) fun c3 => Expr.jnz (Arg.var c3.fst)
                     (Expr.ret (Arg.imm 5, ()))
                     (Expr.load i64 (Arg.var arenaPtr) fun lp =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var bm) (Arg.imm 8)) fun off =>
                      eAdd (Arg.var lp) (Arg.var off.fst) fun lp2 =>
                      Expr.store (t := i64) (Arg.var pm.fst) (Arg.var lp2)
                        (eAdd (Arg.var bm) (Arg.imm 1) fun bmp =>
                         eAdd (Arg.var arenaPtr) (Arg.imm 8) fun pa8b =>
                         Expr.store (t := i64) (Arg.var bmp) (Arg.var pa8b)
                           (Expr.store (t := i64) (Arg.var bm) (Arg.var (ratsPtr + 64#64))
                              (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 8) fun p8 =>
                               Expr.store (t := i64) (Arg.imm 1) (Arg.var p8)
                                 (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 16) fun p16 =>
                                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p16)
                                    (eAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 24) fun p24 =>
                                     Expr.store (t := i64) (Arg.imm 0) (Arg.var p24)
                                       (Expr.jump JsU.fst ()))))))))))
            (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
               "brep_vkalg_newton_interp"
               (Arg.var arenaPtr, Arg.var (numsPtr + BitVec.ofNat 64 (32 * 1170)),
                Arg.var degBv, Arg.imm 0, Arg.var outPtr, Arg.var scrPtr, ()) fun rcN =>
             Expr.ret (Arg.var rcN.fst, ()))) Blocks.nil)
        (fun JsM => Expr.jump JsM.fst (Arg.imm 0, ()))) ml0 := by
  have hN2Le576 : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe24 hNLe24
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hCloseErr : ∀ {stE : VkAlgArenaState} {yCs : List VkAlgNumModel} {mE : Mem 64},
      yCs.length ≤ degBv.toNat + 1 →
      VkResState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr ratsPtr outCap
        (nBv.toNat * nBv.toNat) degBv.toNat stE st.len
        (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * (nBv.toNat * nBv.toNat)))
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14))
          (numsPtr + BitVec.ofNat 64 (32 * 1038)) 33)
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15))
          (numsPtr + BitVec.ofNat 64 (32 * 1071)) 33)
        (VkAlgNumSlot (ratsPtr + 64#64)) yCs mR mE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) mE := fun hYLe hmE => by
    have hYW := vk_bivres_arr_tail_to_words (p := numsPtr + BitVec.ofNat 64 (32 * 1170))
      (xs := _) (cap := degBv.toNat + 1) hYLe (fperm% hmE)
    have hD := vkAlgNumAt_to_slot_sep (fperm% hYW : (VkAlgNumAt (ratsPtr + 96#64) _ ⋆ _) _)
    have hW1 := vkAlgPoly1BufSlot_to_words (fperm% hD :
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 ⋆ _) _)
    have hW2 := vkAlgPoly1BufSlot_to_words (fperm% hW1 :
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15)) _ 33 ⋆ _) _)
    have h16 := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
      (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
          exact fperm% hW2)
    have hUnc := vk_bivres_res_uncarve hN2Le576 hDegLe32 (fperm% h16)
    exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) _))
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (mBv, ()) mlM =>
      mBv.toNat ≤ degBv.toNat + 1 ∧
      ∃ (stM : VkAlgArenaState) (yCs : List VkAlgNumModel),
        stM.Wf ∧ st.Extends stM ∧ st.len < stM.len ∧ VkAlgNumInArena stM ⟨st.len, 1, 0, 0⟩ ∧
        vkAlgNumVal stM.limbs ⟨st.len, 1, 0, 0⟩ = 1 ∧
        yCs.length = mBv.toNat ∧ (∀ x ∈ yCs, VkAlgNumInArena stM x) ∧
        VkAlgHide (∀ k, k < mBv.toNat →
          CReal.ofRat (vkAlgNumVal stM.limbs (yCs.getD k default) : Rat) =
            vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
              (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1)
              (CReal.ofRat ((k : Int) : Rat))) ∧
        VkResState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr ratsPtr outCap
          (nBv.toNat * nBv.toNat) degBv.toNat stM st.len
          (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * (nBv.toNat * nBv.toNat)))
          (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14))
            (numsPtr + BitVec.ofNat 64 (32 * 1038)) 33)
          (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15))
            (numsPtr + BitVec.ofNat 64 (32 * 1071)) 33)
          (VkAlgNumSlot (ratsPtr + 64#64)) yCs mR mlM)
    (μ := fun (mBv, ()) => degBv.toNat + 1 - mBv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, st1, [], hWf1, hExt1, hBaseLt, hIn1, hDenVal1, rfl,
      fun _ h => by simp at h, ⟨fun _ h => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩,
      hm0H.val⟩
  rename_i mlM ihM hMLe stM yCs hWfM hExtM hBaseLtM hDenInM hDenValM hYLenM hYInM hYSampM hmM
  have hmMH : VkAlgHide _ := ⟨hmM⟩; clear hmM
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hMLeD : mBv.toNat ≤ degBv.toNat := by omega
      have hM1 : (mBv + 1).toNat = mBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      apply wp_join_group (ts := []) (P := fun () mlU =>
        ∃ (stU : VkAlgArenaState) (uNum : VkAlgNumModel),
          stU.Wf ∧ stM.Extends stU ∧ VkAlgNumInArena stU uNum ∧
          vkAlgNumVal stU.limbs uNum = (mBv.toNat : Int) ∧
          VkResState arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr ratsPtr outCap
            (nBv.toNat * nBv.toNat) degBv.toNat stU st.len
            (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * (nBv.toNat * nBv.toNat)))
            (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14))
              (numsPtr + BitVec.ofNat 64 (32 * 1038)) 33)
            (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15))
              (numsPtr + BitVec.ofNat 64 (32 * 1071)) 33)
            (VkAlgNumAt (ratsPtr + 64#64) uNum) yCs mR mlU)
      · rintro _Ju ⟨⟩ mlU ⟨stU, uNum, hWfU, hExtU, hUNumIn, hUNumVal, hmU⟩
        have hExt0U := vkAlgArenaExtends_trans hExtM hExtU
        have hG1U := vkAlgPoly2GridInArena_extends hWf hWfU hExt0U hG1In
        obtain ⟨hDenInU, hDenValU⟩ := vkAlgNumInArena_extends hWfM hWfU hExtU hDenInM
        sym => fsteps_nogrp; ftactic =>
        apply vk_bivres_call_eval_u_chk hEvalU (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1038)) (outCap := 33)
          (uq := ⟨uNum, ⟨st.len, 1, 0, 0⟩⟩) hWfU hG1U hUNumIn hDenInU (fperm% hmU) (fun mF hmF =>
            ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
             ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 64#64) _ ⋆ _) mF),
              by rw [show ratsPtr + 64#64 + 32#64 = ratsPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
                 exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 96#64) _ ⋆ _) mF)⟩⟩)
          (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
            have sU := vkAlgNumAt_to_slot_sep (fperm% hmE : (VkAlgNumAt (ratsPtr + 64#64) _ ⋆ _) mE)
            exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt0U hExtE)
              (fun h => absurd h hNeE) (fun _ => hCloseErr (by omega) (fperm% sU)))
        intro st1' fmCs m1 hWf1' hExt1' hFmVal1 hm1
        have hExt01 := vkAlgArenaExtends_trans hExt0U hExt1'
        have hG21 := vkAlgPoly2GridInArena_extends hWf hWf1' hExt01 hG2In
        obtain ⟨hUNum1, hUVal1⟩ := vkAlgNumInArena_extends hWfU hWf1' hExt1' hUNumIn
        obtain ⟨hDenIn1, hDenVal1'⟩ := vkAlgNumInArena_extends hWfU hWf1' hExt1' hDenInU
        sym => fsteps_nogrp; ftactic =>
        apply vk_bivres_call_eval_u_chk hEvalU (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1071)) (outCap := 33)
          (uq := ⟨uNum, ⟨st.len, 1, 0, 0⟩⟩) hWf1' hG21 hUNum1 hDenIn1 (fperm% hm1) (fun mF hmF =>
            ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hGRoR,
             ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 64#64) _ ⋆ _) mF),
              by rw [show ratsPtr + 64#64 + 32#64 = ratsPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
                 exact vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (ratsPtr + 96#64) _ ⋆ _) mF)⟩⟩)
          (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
            have sU := vkAlgNumAt_to_slot_sep (fperm% hmE : (VkAlgNumAt (ratsPtr + 64#64) _ ⋆ _) mE)
            have sFm := vkAlgPoly1BufAt_to_slot_sep (fperm% sU :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 _ _ ⋆ _) mE)
            exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt01 hExtE)
              (fun h => absurd h hNeE) (fun _ => hCloseErr (by omega) (fperm% sFm)))
        intro st2 gmCs m2 hWf2 hExt2 hGmVal2 hm2
        have hExt02 := vkAlgArenaExtends_trans hExt01 hExt2
        have hFmExt := vk_res_poly1_map_extends hWf1' hWf2 hExt2 (fperm% hm2 :
          (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 _ _ ⋆ _) m2)
        have hm2S := vkAlgNumAt_to_slot_sep (fperm% hm2 : (VkAlgNumAt (ratsPtr + 64#64) _ ⋆ _) m2)
        have hm2Fm := vkAlgPoly1BufAt_extends hWf1' hWf2 hExt2 (fperm% hm2S :
          (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 _ _ ⋆ _) m2)
        have hm2H : VkAlgHide _ := ⟨hm2Fm⟩; clear hm2 hm2S hm2Fm
        sym => fsteps_nogrp; ftactic =>
        apply vk_bivres_sylv_zero_wp (matPtr := numsPtr + BitVec.ofNat 64 (32 * 462)) (nBv := nBv)
          (zOff := st.len) hWf2 hNLe24 (by have := hExt02.2.1; omega) (fperm% hm2H.val)
        intro matZ mlZ hZFull hZIn hZVal hmZ
        apply vk_bivres_sylv_b1_wp hCopy (pHdrPtr := polysPtr + BitVec.ofNat 64 (32 * 14))
          (pCPtr := numsPtr + BitVec.ofNat 64 (32 * 1038)) (pCap := 33) (pCs := fmCs) hNLe24
          (by rw [hDv2, hNBv]; omega) (by rw [hDv1, hDv2, hNBv]; omega) hZFull hZIn
          (fun r c hr hc => hZVal r c (by omega) hc) (fperm% hmZ)
        intro matR mlR hRLen hRIn hRVal hmR
        apply vk_bivres_sylv_fill_wp hCopy (pHdrPtr := polysPtr + BitVec.ofNat 64 (32 * 15))
          (pCPtr := numsPtr + BitVec.ofNat 64 (32 * 1071)) (pCap := 33) (pCs := gmCs)
          (rowOffBv := dv2Bv) hNLe24
          (by rw [hDv1, hDv2, hNBv]; omega) (by rw [hDv1, hDv2, hNBv]; omega) hRLen hRIn
          (fun r c hr1 hr2 hc => by
            rw [hRVal r c (by omega) hc, vk_res_ite_false (by omega), hZVal r c (by omega) hc])
          (fperm% hmR)
        intro mat2 ml2 hM2Len hM2In hM2Val hm2
        have hSpY := vkAlgWordSlots_split_sep (n := 4 * (degBv.toNat + 1 - yCs.length)) 4
          (by omega) (fperm% hm2 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170) +
            BitVec.ofNat 64 (32 * yCs.length)) _ ⋆ _) ml2)
        rw [vkAlg_bv64_add_ofNat (p := numsPtr + BitVec.ofNat 64 (32 * 1170)),
          show 32 * yCs.length + 8 * 4 = 32 * (yCs.length + 1) by omega,
          show 4 * (degBv.toNat + 1 - yCs.length) - 4 =
            4 * (degBv.toNat + 1 - (yCs.length + 1)) by omega] at hSpY
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_mul32 (i := mBv), ← hYLenM]
        apply wp_call_of_spec; apply hDet
        dsimp only [vals, Arg.val, brepVkAlgMatDetBareissSpec]
        refine ⟨limbsPtr, tmpPtr, st2, mat2, _, hM2Len, hNLe24, hM2In,
          fperm% [VkAlgNumSlot] hSpY, ?_⟩
        intro rcD stD mD hRcD hWfD hExtD hDOk hDErr
        have hExt0D := vkAlgArenaExtends_trans hExt02 hExtD
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hNeD : rcD ≠ 1#64 := by assumption
            have hmDE := hDErr hNeD
            have hJYT := vkAlgWordSlots_join_sep
              (base := numsPtr + BitVec.ofNat 64 (32 * 1170) +
                BitVec.ofNat 64 (32 * yCs.length))
              (n := 4 * (degBv.toNat + 1 - yCs.length)) 4 (by omega)
              (by rw [vkAlg_bv64_add_ofNat (p := numsPtr + BitVec.ofNat 64 (32 * 1170)),
                    show 32 * yCs.length + 8 * 4 = 32 * (yCs.length + 1) by omega,
                    show 4 * (degBv.toNat + 1 - yCs.length) - 4 =
                      4 * (degBv.toNat + 1 - (yCs.length + 1)) by omega]
                  exact fperm% [VkAlgNumSlot] hmDE)
            have sFm := vkAlgPoly1BufAt_to_slot_sep (fperm% hJYT :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 _ _ ⋆ _) mD)
            have sGm := vkAlgPoly1BufAt_to_slot_sep (fperm% sFm :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 15)) _ 33 _ _ ⋆ _) mD)
            exact hQ rcD stD mD hRcD hWfD hExt0D (fun h => absurd h hNeD)
              (fun _ => hCloseErr (by omega) (fperm% [VkAlgNumSlot] sGm))
          · ftactic => rw [hM1]; omega
          · ftactic =>
            obtain ⟨det, hInDet, hDetVal, hmD⟩ := hDOk (by assumption)
            have hSnocY := vkAlgNumArrayAt_snoc (xs := yCs) (x := det) (fperm% hmD)
            have sFm := vkAlgPoly1BufAt_to_slot_sep (fperm% hSnocY :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 _ _ ⋆ _) mD)
            have sGm := vkAlgPoly1BufAt_to_slot_sep (fperm% sFm :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 15)) _ 33 _ _ ⋆ _) mD)
            have hExtMD := vkAlgArenaExtends_trans hExtU
              (vkAlgArenaExtends_trans hExt1' (vkAlgArenaExtends_trans hExt2 hExtD))
            obtain ⟨hDenInD, hDenValD⟩ := vkAlgNumInArena_extends hWfM hWfD hExtMD hDenInM
            obtain ⟨hYInD, _⟩ := vkAlgListNumInArena_extends hWfM hWfD hExtMD hYInM
            have hFm2 : fmCs.map (vkAlgNumVal st2.limbs) = vkAlgPoly1Norm (vkAlgPoly2EvalURat
                (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1) (lu1 - 1) (mBv.toNat : Int) 1) := by
              rw [hFmExt, hFmVal1, vk_res_ite_false (by omega), hUNumVal, hDenValU, hDenValM,
                vkAlgGridToPoly2_extends hWf hWfU hExt0U hLu1Su1 hG1Len hG1In]
            have hGm2 : gmCs.map (vkAlgNumVal st2.limbs) = vkAlgPoly1Norm (vkAlgPoly2EvalURat
                (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lu2 - 1) (mBv.toNat : Int) 1) := by
              rw [hGmVal2, vk_res_ite_false (by omega), hUVal1, hUNumVal, hDenVal1', hDenValU,
                hDenValM, vkAlgGridToPoly2_extends hWf hWf1' hExt01 hLu2Su2 hG2Len hG2In]
            have hDetRes := hDetVal.trans (vk_res_sylv_det_eq hLu1Pos hLv1Pos hLu2Pos hLv2Pos hNBv
              hFm2 hGm2 (vk_res_sylv_combine hNBv hZVal (by rw [hDv1, hDv2] at hRVal; exact hRVal)
                (by rw [hDv1, hDv2] at hM2Val; exact hM2Val)))
            exact ⟨by rw [hM1]; omega, stD, yCs ++ [det], hWfD, hExt0D,
              by have := hExtMD.2.1; omega, hDenInD, hDenValD.trans hDenValM,
              by rw [List.length_append, List.length_singleton, hYLenM, hM1],
              vk_bivres_list_snoc_in_arena hYInD hInDet,
              ⟨by rw [hM1]
                  exact vk_res_step_sample hWfM hWfD hExtMD hYLenM hYInM hYSampM.val hDetRes⟩,
              by rw [List.length_append, List.length_singleton]
                 exact fperm% [VkAlgNumSlot] sGm⟩
      intro Ju hJu
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hM0 : mBv.toNat = 0 := by
            have h : mBv = 0 := by assumption
            rw [h]; rfl
          obtain ⟨o0, o1, o2, o3, hmU0⟩ := vk_bivres_store_zero_slot (off := st.len)
            (by have := hWf.1; have := hWf.2.1; omega)
            (fperm% hmMH.val : (VkAlgNumSlot (ratsPtr + 64#64) ⋆ _) mlM)
          have hmU0H : VkAlgHide _ := ⟨hmU0⟩; clear hmU0
          apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_store64_imm o3; apply hJu
          exact ⟨stM, ⟨st.len, 0, 0, 0⟩, hWfM, vkAlgArenaExtends_refl stM,
            vk_bivres_zero_in_arena hWfM (by omega),
            by rw [hM0, vk_res_numVal_len0]; rfl, fperm% hmU0H.val⟩
        · ftactic =>
          have hMPos : 0 < mBv.toNat := Nat.pos_of_ne_zero fun h0 =>
            (by assumption : mBv ≠ 0) (BitVec.eq_of_toNat_eq h0)
          obtain ⟨_, hmArM⟩ := vkAlgArenaLimbsAt_open
            (fperm% [VkAlgArenaPrefixAt] hmMH.val :
              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stM ⋆ _) mlM)
          obtain ⟨hLdLPM, hLdLenM, hLdCapM, _⟩ :=
            vkAlg_arena_hdr_loads (fperm% hmArM : (array64 arenaPtr _ ⋆ _) mlM)
          clear hmArM
          apply vkAlg_wp_load64 hLdLenM; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdCapM; sym =>
            fsteps_nogrp
            · ftactic =>
              exact hQ 5#64 stM mlM vkAlg_statusOk_5 hWfM hExtM (fun h => absurd h (by decide))
                (fun _ => hCloseErr (by omega) hmMH.val)
            ftactic =>
            have hFitM := vkAlg_bv64_fit_of_not_ult hWfM (need := 1) (by decide) (by assumption)
            obtain ⟨hWfU, hExtU, hInU, hValU, hAddU, okLU, okLenU, o0, o1, o2, o3, hmU⟩ :=
              vk_bivres_store_u1_slot hWfM hFitM (v := mBv.toNat) hMPos (by omega)
                (fperm% [VkAlgArenaPrefixAt] hmMH.val :
                  (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stM ⋆
                   VkAlgNumSlot (ratsPtr + 64#64) ⋆ _) mlM)
            have hMEq : mBv = BitVec.ofNat 64 mBv.toNat :=
              BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
            have hmUH : VkAlgHide _ := ⟨hmU⟩; clear hmU
            apply vkAlg_wp_load64 hLdLPM; sym => fsteps_nogrp; ftactic =>
            rw [hMEq]; apply vkAlg_wp_store64 okLU; sym => fsteps_nogrp; ftactic =>
            rw [hAddU]; apply vkAlg_wp_store64 okLenU; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm o3; apply hJu
            exact ⟨_, ⟨stM.len, 1, 0, 0⟩, hWfU, hExtU, hInU, hValU,
              by unfold VkAlgArenaPrefixAt; exact fperm% hmUH.val⟩
    ftactic =>
    have hYFull : yCs.length = degBv.toNat + 1 := by omega
    have hMEqFull : mBv.toNat = degBv.toNat + 1 := by omega
    have hYArr := vk_bivres_arr_tail_full hYFull
      (fperm% hmMH.val : (VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1170)) yCs
        (degBv.toNat + 1) ⋆ _) mlM)
    have hPreN := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
      (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
          exact fperm% hYArr)
    apply wp_call_of_spec; apply hNewton
    dsimp only [vals, Arg.val, brepVkAlgNewtonInterpSpec]
    refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, outCap, stM, yCs, _, hDegLe32, by decide, hYFull,
      hYInM, fperm% hPreN, fun mF hmF =>
        vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR, ?_⟩
    intro rcN stN mN hRcN hWfN hExtN hNOk hNErr
    have hFinish : ∀ {P : Mem 64 → Prop},
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 16 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * (degBv.toNat + 1)) ⋆ P ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * (nBv.toNat * nBv.toNat)) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (462 + nBv.toNat * nBv.toNat)))
           (4 * (576 - nBv.toNat * nBv.toNat)) ⋆
         VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14))
           (numsPtr + BitVec.ofNat 64 (32 * 1038)) 33 ⋆
         VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15))
           (numsPtr + BitVec.ofNat 64 (32 * 1071)) 33 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (1170 + (degBv.toNat + 1))))
           (4 * (33 - (degBv.toNat + 1))) ⋆
         VkAlgNumSlot (ratsPtr + 64#64) ⋆
         VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ Eq mR) mN →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 16 ⋆ P ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) mN := fun hmN => by
      have hD := vkAlgNumAt_to_slot_sep (fperm% hmN : (VkAlgNumAt (ratsPtr + 96#64) _ ⋆ _) mN)
      have hW1 := vkAlgPoly1BufSlot_to_words (fperm% hD :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 ⋆ _) mN)
      have hW2 := vkAlgPoly1BufSlot_to_words (fperm% hW1 :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15)) _ 33 ⋆ _) mN)
      have hUnc := vk_bivres_res_uncarve hN2Le576 hDegLe32 (fperm% hW2)
      exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mN))
    exact hQ rcN stN mN hRcN hWfN (vkAlgArenaExtends_trans hExtM hExtN)
      (fun h1 => let ⟨cs, hCsLen, hCsEval, hmN⟩ := hNOk h1
        ⟨cs, fun h => by omega, fun _ _ _ _ =>
          vk_res_finish_eq hLu1Pos hLu2Pos hDegVal hCsLen hCsEval (hMEqFull ▸ hYSampM.val),
          hFinish (fperm% hmN)⟩)
      (fun hNe => hFinish (fperm% (hNErr hNe)))

public theorem brep_vkalg_poly2_resultant_v_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hDet : Γ.Has "brep_vkalg_mat_det_bareiss" brepVkAlgMatDetBareissSpec)
    (hNewton : Γ.Has "brep_vkalg_newton_interp" brepVkAlgNewtonInterpSpec) :
    ∀ xs m Q X, brepVkAlgPoly2ResultantVSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_resultant_v.body xs m Q X := by
  dsimp [brep_vkalg_poly2_resultant_v]
  rintro ⟨arenaPtr, fPtr, gPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_resultant_v_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hGP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr,
      polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, lu1, lv1, su1, lu2, lv2, su2,
      st, g1, g2, R, hG1In, hG2In, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
      (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8) ⋆ R) m)
    have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
    obtain ⟨hFRoR, hGRoR, hScrR⟩ := hRoR mR hRm
    have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
    have hGRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hGRoR
    have hScr := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrR
    rcases hFRo with ⟨_, hLu1Su1, hSu1Le, hLv1Le, hG1Len, _, hLdLu1, hLdLv1, hLdSu1, _⟩
    rcases hGRo with ⟨_, hLu2Su2, hSu2Le, hLv2Le, hG2Len, _, hLdLu2, hLdLv2, hLdSu2, _⟩
    rcases hScr with ⟨hNCapLo, hNCapHi, hPCapLo, hPCapHi, _, _, hRCapLo, hRCapHi,
      hLdNums, hLdNCap, hLdPolys, hLdPCap, _, _, hLdRats, hLdRCap⟩
    obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
      (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    obtain ⟨hLdLP0, hLdLen0, hLdCap0, _⟩ :=
      vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
    obtain ⟨mB0, mRest0, huB0, hdjB0, ⟨hOutCapLe, ol0, op0, hOutSep0⟩, hRest0⟩ := sep_iff.mp
      (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
    have hOutArr0 : (array64 outPtr [outCPtr, ol0, BitVec.ofNat 64 outCap, op0] ⋆ _) m :=
      fperm% (sep_iff.mpr ⟨mB0, mRest0, huB0, hdjB0, hOutSep0, hRest0⟩)
    have hLdOC0 : loadVal m i64 outPtr = some outCPtr := by
      simpa using loadVal_array64 (i := 0) (by simp) hOutArr0
    have hLdOCap0 : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
      simpa using loadVal_array64 (i := 2) (by simp) hOutArr0
    have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hMaxB : vkAlgMaxBivLen = 13 := rfl
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hRet5_0 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
    have hDoZero : storeOk m i64 (outPtr + 8#64) ∧
        ((lu1 = 0 ∨ lv1 = 0 ∨ lu2 = 0 ∨ lv2 = 0) →
          Q (1#64, ()) (storeMem m i64 (outPtr + 8#64) 0#64)) := by
      obtain ⟨okZ, hmZ⟩ := vk_bivres_res_zero_ok (st := st) (fperm% hm0)
      exact ⟨okZ, fun hZ => hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
        (fun _ => ⟨[], fun _ => rfl, fun _ _ _ _ => by omega, fperm% hmZ⟩)
        (fun h => absurd rfl h)⟩
    have hmEq0H : VkAlgHide _ := ⟨hmEq0⟩; have hm0H : VkAlgHide _ := ⟨hm0⟩
    clear hmAr0 hOutArr0 hOutSep0 hRest0 hmEq0 hm0
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdNCap
    apply vk_wp_cmp_ult_false (lim := 3584) hNCapLo (by omega) (by decide)
    apply vk_wp_load_ult_false (lim := 32) hLdPCap hPCapLo (by omega) (by decide)
    apply vk_wp_load_ult_false (lim := 16) hLdRCap hRCapLo (by omega) (by decide)
    apply vk_wp_load_ugt_false (lim := 13) hLdLu1 (by omega) (by omega) (by decide)
    apply vk_wp_load_ugt_false (lim := 13) hLdLv1 (by omega) (by omega) (by decide)
    apply vk_wp_load_ugt_false (lim := 13) hLdLu2 (by omega) (by omega) (by decide)
    apply vk_wp_load_ugt_false (lim := 13) hLdLv2 (by omega) (by omega) (by decide)
    apply vk_wp_load2_ugt_false hLdLu1 hLdSu1 hLu1Su1 (by omega) (by omega)
    apply vk_wp_load2_ugt_false hLdLu2 hLdSu2 hLu2Su2 (by omega) (by omega)
    apply wp_join_group (ts := []) (P := fun () mZ => mZ = m ∧
      (lu1 = 0 ∨ lv1 = 0 ∨ lu2 = 0 ∨ lv2 = 0))
    · rintro _Jz ⟨⟩ _ ⟨rfl, hZ⟩
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm hDoZero.1; exact hDoZero.2 hZ
    intro Jz hJz
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLv1; sym =>
      fsteps_nogrp
      · ftactic =>
        have h0 : lv1 = 0 := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 lv1 = 0)
          rw [vkAlg_bv64_ofNat_toNat (by omega)] at h; exact h
        exact ⟨rfl, Or.inr (Or.inl h0)⟩
      ftactic =>
      have hLv1Pos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lv1 ≠ 0)
      apply vkAlg_wp_load64 hLdLu1; sym =>
        fsteps_nogrp
        · ftactic =>
          have h0 : lu1 = 0 := by
            have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 lu1 = 0)
            rw [vkAlg_bv64_ofNat_toNat (by omega)] at h; exact h
          exact ⟨rfl, Or.inl h0⟩
        ftactic =>
        have hLu1Pos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lu1 ≠ 0)
        apply vkAlg_wp_load64 hLdLv2; sym =>
          fsteps_nogrp
          · ftactic =>
            have h0 : lv2 = 0 := by
              have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 lv2 = 0)
              rw [vkAlg_bv64_ofNat_toNat (by omega)] at h; exact h
            exact ⟨rfl, Or.inr (Or.inr (Or.inr h0))⟩
          ftactic =>
          have hLv2Pos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lv2 ≠ 0)
          apply vkAlg_wp_load64 hLdLu2; sym =>
            fsteps_nogrp
            · ftactic =>
              have h0 : lu2 = 0 := by
                have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 lu2 = 0)
                rw [vkAlg_bv64_ofNat_toNat (by omega)] at h; exact h
              exact ⟨rfl, Or.inr (Or.inr (Or.inl h0))⟩
            ftactic =>
            have hLu2Pos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lu2 ≠ 0)
            apply vkAlg_wp_load64 hLdLv1; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLv2; sym =>
              fsteps_nogrp
              · ftactic =>
                have hN0 : (lv1 - 1) + (lv2 - 1) = 0 := by
                  have h1 : (BitVec.ofNat 64 lv1 - 1).toNat = lv1 - 1 := by
                    change (BitVec.ofNat 64 lv1 - 1#64).toNat = _
                    rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
                      vkAlg_bv64_ofNat_toNat (by omega)]
                  have h2 : (BitVec.ofNat 64 lv2 - 1).toNat = lv2 - 1 := by
                    change (BitVec.ofNat 64 lv2 - 1#64).toNat = _
                    rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
                      vkAlg_bv64_ofNat_toNat (by omega)]
                  have h0 := congrArg BitVec.toNat (by assumption :
                    (BitVec.ofNat 64 lv1 - 1) + (BitVec.ofNat 64 lv2 - 1) = 0)
                  rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega)] at h0; exact h0
                apply vkAlg_wp_load64 hLdOCap0; sym =>
                  fsteps_nogrp
                  · ftactic => exact hRet5_0
                  ftactic =>
                  have hCapPos : 1 ≤ outCap := by
                    have h1 : (1 : BitVec 64).toNat = 1 := rfl
                    have hOC := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega); omega
                  apply vkAlg_wp_load64 hLdLen0; sym => fsteps_nogrp; ftactic =>
                  apply vkAlg_wp_load64 hLdCap0; sym =>
                    fsteps_nogrp
                    · ftactic => exact hRet5_0
                    ftactic =>
                    have hFit := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide)
                      (by assumption)
                    obtain ⟨hWf1, hExt1, hVal1, hAdd1, okL, okLen, hLd2, od0, hLd3, od1, hLd4, od2,
                      hLd5, od3, okOL, hm1⟩ := vk_bivres_res_one_ok hWf hFit hCapPos
                        (fperm% [VkAlgArenaPrefixAt] hm0H.val)
                    have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1
                    apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
                    rw [hAdd1]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLd2; sym => fsteps_nogrp; ftactic =>
                    rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64 od0
                    sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLd3; sym => fsteps_nogrp; ftactic =>
                    rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm od1
                    sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLd4; sym => fsteps_nogrp; ftactic =>
                    rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm od2
                    sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLd5; sym => fsteps_nogrp; ftactic =>
                    rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_store64_imm od3
                    sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_store64_imm okOL
                    exact hQ 1#64 _ _ vkAlg_statusOk_1 hWf1 hExt1
                      (fun _ => ⟨[⟨st.len, 1, 0, 0⟩], fun _ => by omega, fun _ _ _ _ u => by
                        simp only [List.map_cons, List.map_nil, hVal1, vkAlgEvalPoly1Real,
                          CReal.mul_zero, CReal.add_zero, vkAlgResultantReal, hN0, vkAlgDetReal]
                        rfl,
                        fperm% [VkAlgArenaPrefixAt] hm1H.val⟩)
                      (fun h => absurd rfl h)
              ftactic =>
              have hDv1 : (BitVec.ofNat 64 lv1 - 1).toNat = lv1 - 1 := by
                change (BitVec.ofNat 64 lv1 - 1#64).toNat = _
                rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
                  vkAlg_bv64_ofNat_toNat (by omega)]
              have hDv2 : (BitVec.ofNat 64 lv2 - 1).toNat = lv2 - 1 := by
                change (BitVec.ofNat 64 lv2 - 1#64).toNat = _
                rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
                  vkAlg_bv64_ofNat_toNat (by omega)]
              let dv1Bv := BitVec.ofNat 64 lv1 - 1
              let dv2Bv := BitVec.ofNat 64 lv2 - 1
              let nBv := dv1Bv + dv2Bv
              have hNBv : nBv.toNat = (lv1 - 1) + (lv2 - 1) := by
                change (dv1Bv + dv2Bv).toNat = _
                rw [BitVec.toNat_add]; dsimp only [dv1Bv, dv2Bv]
                rw [hDv1, hDv2, Nat.mod_eq_of_lt (by omega)]
              have hNLe24 : nBv.toNat ≤ 24 := by omega
              have hN2Le576 : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe24 hNLe24
              apply vkAlg_wp_load64 hLdLu1; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdLu2; sym =>
                fsteps_nogrp
                · ftactic => exact hRet5_0
                ftactic =>
                have hDu1 : (BitVec.ofNat 64 lu1 - 1).toNat = lu1 - 1 := by
                  change (BitVec.ofNat 64 lu1 - 1#64).toNat = _
                  rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
                    vkAlg_bv64_ofNat_toNat (by omega)]
                have hDu2 : (BitVec.ofNat 64 lu2 - 1).toNat = lu2 - 1 := by
                  change (BitVec.ofNat 64 lu2 - 1#64).toNat = _
                  rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
                    vkAlg_bv64_ofNat_toNat (by omega)]
                let degBv := (BitVec.ofNat 64 lu1 - 1) * dv2Bv + (BitVec.ofNat 64 lu2 - 1) * dv1Bv
                have hDegVal : degBv.toNat = (lu1 - 1) * (lv2 - 1) + (lu2 - 1) * (lv1 - 1) := by
                  change ((BitVec.ofNat 64 lu1 - 1) * dv2Bv +
                    (BitVec.ofNat 64 lu2 - 1) * dv1Bv).toNat = _
                  have h1 : (lu1 - 1) * (lv2 - 1) ≤ 144 :=
                    Nat.mul_le_mul (show lu1 - 1 ≤ 12 by omega) (show lv2 - 1 ≤ 12 by omega)
                  have h2 : (lu2 - 1) * (lv1 - 1) ≤ 144 :=
                    Nat.mul_le_mul (show lu2 - 1 ≤ 12 by omega) (show lv1 - 1 ≤ 12 by omega)
                  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
                  dsimp only [dv1Bv, dv2Bv]
                  rw [hDu1, hDv2, hDu2, hDv1, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                have hDegLe32 : degBv.toNat ≤ 32 := by
                  have hSub : ∀ a : Nat, 0 < a → a ≤ 13 →
                      (2 ^ 64 - (1 : BitVec 64).toNat + a) % 2 ^ 64 = a - 1 := fun a h1 h2 => by
                    rw [show (1 : BitVec 64).toNat = 1 from rfl,
                      show 2 ^ 64 - 1 + a = (a - 1) + 2 ^ 64 by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  have hNotGt : ¬ (32 : BitVec 64).toNat <
                      ((2 ^ 64 - (1 : BitVec 64).toNat + lu1) % 2 ^ 64 *
                        ((2 ^ 64 - (1 : BitVec 64).toNat + lv2) % 2 ^ 64) +
                       (2 ^ 64 - (1 : BitVec 64).toNat + lu2) % 2 ^ 64 *
                        ((2 ^ 64 - (1 : BitVec 64).toNat + lv1) % 2 ^ 64)) % 2 ^ 64 := by assumption
                  rw [hSub lu1 hLu1Pos (by omega), hSub lv2 hLv2Pos (by omega),
                    hSub lu2 hLu2Pos (by omega), hSub lv1 hLv1Pos (by omega)] at hNotGt
                  have h1 : (lu1 - 1) * (lv2 - 1) ≤ 144 :=
                    Nat.mul_le_mul (show lu1 - 1 ≤ 12 by omega) (show lv2 - 1 ≤ 12 by omega)
                  have h2 : (lu2 - 1) * (lv1 - 1) ≤ 144 :=
                    Nat.mul_le_mul (show lu2 - 1 ≤ 12 by omega) (show lv1 - 1 ≤ 12 by omega)
                  rw [Nat.mod_eq_of_lt (by omega), show (32 : BitVec 64).toNat = 32 from rfl]
                    at hNotGt
                  omega
                clear hLdNCap hLdPCap hLdRCap hLdLu1 hLdLv1 hLdSu1 hLdLu2 hLdLv2 hLdSu2
                  hLdLP0 hLdLen0 hLdCap0 hLdOC0 hLdOCap0 hDoZero hRet5_0 hm0H hJz Jz
                have hCarve := vk_bivres_res_carve (n2 := nBv.toNat * nBv.toNat)
                  (degB := degBv.toNat) hN2Le576 hDegLe32 (fperm% hmEq0H.val)
                have hSp16 := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4)
                  (fperm% hCarve : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m)
                rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
                  at hSp16
                have hSp16H : VkAlgHide _ := ⟨hSp16⟩; clear hCarve hSp16
                have hI462 := vkAlg_bv64_idx32_k (k := 462#64) (c := BitVec.ofNat 64 (32 * 462))
                have hI1038 := vkAlg_bv64_idx32_k (k := 1038#64) (c := BitVec.ofNat 64 (32 * 1038))
                have hI1071 := vkAlg_bv64_idx32_k (k := 1071#64) (c := BitVec.ofNat 64 (32 * 1071))
                have hI1170 := vkAlg_bv64_idx32_k (k := 1170#64) (c := BitVec.ofNat 64 (32 * 1170))
                have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := BitVec.ofNat 64 (32 * 14))
                have hI15 := vkAlg_bv64_idx32_k (k := 15#64) (c := BitVec.ofNat 64 (32 * 15))
                have hIR1 := vkAlg_bv64_idx64_k (k := 1#64) (c := 64#64)
                apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdPolys; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdPolys; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
                (try dsimp only); rw [hI14, hI1038]
                apply vk_bivres_wp_init4_poly1
                  (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 14))
                  (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1038)) (cap := 33) (Nat.le_refl _)
                  (fperm% hSp16H.val)
                intro mFm hmFm
                have hScrFm := vkAlgScratchHdrRoAt_lift (fperm% hmFm : (_ ⋆ Eq mR) mFm) hScrR
                have hmFmH : VkAlgHide _ := ⟨hmFm⟩; clear hmFm hSp16H
                apply vkAlg_wp_load64 hScrFm.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                (try dsimp only); rw [hI15, hI1071]
                apply vk_bivres_wp_init4_poly1
                  (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 15))
                  (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1071)) (cap := 33) (Nat.le_refl _)
                  (fperm% hmFmH.val)
                intro mGm hmGm
                have hScrGm := vkAlgScratchHdrRoAt_lift (fperm% hmGm : (_ ⋆ Eq mR) mGm) hScrR
                obtain ⟨_, hmArGm⟩ := vkAlgArenaLimbsAt_open
                  (fperm% [VkAlgArenaPrefixAt] hmGm :
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) mGm)
                obtain ⟨hLdLPGm, hLdLenGm, hLdCapGm, _⟩ :=
                  vkAlg_arena_hdr_loads (fperm% hmArGm : (array64 arenaPtr _ ⋆ _) mGm)
                have hmGmH : VkAlgHide _ := ⟨hmGm⟩; clear hmGm hmArGm hmFmH hScrFm
                apply vkAlg_wp_load64 hScrGm.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hScrGm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdLenGm; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdCapGm; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hW1 := vkAlgPoly1BufSlot_to_words (fperm% hmGmH.val :
                      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 14)) _ 33 ⋆ _) mGm)
                    have hW2 := vkAlgPoly1BufSlot_to_words (fperm% hW1 :
                      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 15)) _ 33 ⋆ _) mGm)
                    have h16 := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
                      (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl,
                            show 4 * 4 = 16 by decide]; exact fperm% hW2)
                    have hUnc := vk_bivres_res_uncarve hN2Le576 hDegLe32 (fperm% h16)
                    exact hQ 5#64 st mGm vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
                      (fun h => absurd h (by decide))
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mGm)))
                  ftactic =>
                  have hFit1 := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide)
                    (by assumption)
                  (try dsimp only); rw [hI462, hI1170, hIR1]
                  apply vk_bivres_wp_store_u1_den hWf hFit1 hLdLPGm
                    (fperm% [VkAlgArenaPrefixAt] hmGmH.val :
                      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
                       VkAlgNumSlot (ratsPtr + 96#64) ⋆ _) mGm)
                  intro st1 mDen hWf1 hExt1 hBaseLt hIn1 hDenVal1 hmDen
                  have hY0 := vk_bivres_words_to_nil_arr (cap := degBv.toNat + 1)
                    (fperm% hmDen :
                      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) _ ⋆ _) mDen)
                  exact vk_bivres_res_loop_wp hCopy hEvalU hDet hNewton hRm hWf hWf1 hExt1
                    hBaseLt hIn1 hDenVal1 hLu1Pos hLv1Pos hLu2Pos hLv2Pos hLu1Su1 hLu2Su2
                    hG1Len hG2Len hG1In hG2In hFRoR hGRoR hScrR hDv1 hDv2 hNBv hNLe24
                    hDegVal hDegLe32 (by unfold VkResState VkAlgArenaPrefixAt; exact fperm% hY0) hQ


#assert_std3 brep_vkalg_poly2_resultant_v_wp

end LeanQbe.T.Examples.BRep.Proofs
