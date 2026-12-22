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
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Bareiss Determinant & Newton Interpolation WPs
  (`BRep/Proofs/VKernelAlgBivResCoreWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_mat_det_bareiss_wp` (exact fraction-free Bareiss integer determinant)
2. `brep_vkalg_newton_interp_wp` (exact Newton forward-difference integer interpolation)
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

/-! ## 1. Shared Arithmetic, Array, & Call-Check WP Combinators -/

private abbrev eAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

private abbrev eIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eAdd base (Arg.var p1.fst) k

private abbrev eTmpIdx {rs : List Ty} (tmpPtr : BitVec 64) (n : BitVec 32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm n, ()) } fun p1 =>
  eIdx32 (Arg.var tmpPtr) (Arg.var p1.fst) k

private abbrev eChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

private theorem vk_bivres_zero_in_arena {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hLe : off ≤ st.len) : VkAlgNumInArena st ⟨off, 0, 0, 0⟩ :=
  ⟨by omega, vkAlgNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega)
    (by omega) (Nat.zero_le _) (fun _ => rfl) (fun _ h => by omega) (fun h => by omega)⟩

private theorem vk_bivres_set_neg_in_arena {st : VkAlgArenaState} {x : VkAlgNumModel} {ng : Nat}
    (hIn : VkAlgNumInArena st x) (hNgLe : ng ≤ 1) (hNg0 : x.len = 0 → ng = 0) :
    VkAlgNumInArena st ⟨x.off, x.len, ng, 0⟩ :=
  ⟨hIn.1, vkAlgNumWf_mk hIn.2.1 hIn.2.2.1 hNgLe hNg0 hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2⟩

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

private theorem vk_bivres_numArray_split_to_words {p : BitVec 64} {xs : List VkAlgNumModel}
    {i : Nat} (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumSlot (p + BitVec.ofNat 64 (32 * i)) ⋆
           VkAlgNumArrayAt p (xs.take i) ⋆
           VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ R) m) :
    (VkAlgWordSlots p (4 * xs.length) ⋆ R) m := by
  have hTk := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% hm : (VkAlgNumArrayAt p (xs.take i) ⋆ _) m)
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at hTk
  have hDr := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% hTk : (VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ _) m)
  rw [List.length_drop] at hDr
  have hEl : (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * i)) 4 ⋆
      VkAlgWordSlots (p + BitVec.ofNat 64 (32 * (i + 1))) (4 * (xs.length - (i + 1))) ⋆
      (VkAlgWordSlots p (4 * i) ⋆ R)) m := fperm% [VkAlgNumSlot] hDr
  have hJ1 : (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * i)) (4 * (xs.length - i)) ⋆
      (VkAlgWordSlots p (4 * i) ⋆ R)) m := by
    apply vkAlgWordSlots_join_sep (n := 4 * (xs.length - i)) 4 (by omega)
    rw [vkAlg_bv64_add_ofNat, show 32 * i + 8 * 4 = 32 * (i + 1) by omega,
      show 4 * (xs.length - i) - 4 = 4 * (xs.length - (i + 1)) by omega]
    exact fperm% hEl
  apply vkAlgWordSlots_join_sep (n := 4 * xs.length) (4 * i) (by omega)
  rw [show 8 * (4 * i) = 32 * i by omega,
    show 4 * xs.length - 4 * i = 4 * (xs.length - i) by omega]
  exact fperm% hJ1

private theorem vk_bivres_drop_ro_elem {p : BitVec 64} {xs : List VkAlgNumModel}
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hlt : i < j)
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 58)
    (hm : (VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ R) m) :
    VkAlgNumRoAt (p + BitVec.ofNat 64 (32 * j)) (xs[j]'hj) m := by
  have hRo := vkAlgNumArrayAt_to_ro (by simp; omega) hm
  have hdIdx : j - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
  have hEl := hRo.2 (j - (i + 1)) hdIdx
  rw [vkAlg_bv64_add_ofNat, show 32 * (i + 1) + 32 * (j - (i + 1)) = 32 * j by omega] at hEl
  simpa [List.getElem_drop, show i + 1 + (j - (i + 1)) = j by omega] using hEl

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
  exact ⟨hWf1, hExt1, hIn1, hAdd1, okL, okLen, od0, od1, od2, od3, fperm% hmOut⟩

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

private theorem vk_wp_copy_snoc {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arrPtr srcPtr : BitVec 64} {xs : List VkAlgNumModel} {cap : Nat} {src : VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hLt : xs.length < cap)
    (hm : (VkAlgNumArrayAt arrPtr xs ⋆
           VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * xs.length))
             (4 * (cap - xs.length)) ⋆ F) m)
    (hSrcRo : ∀ mF, (VkAlgNumArrayAt arrPtr xs ⋆
      VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * (xs.length + 1)))
        (4 * (cap - (xs.length + 1))) ⋆ F) mF →
      VkAlgNumRoAt srcPtr src mF)
    (hk : ∀ m', (VkAlgNumArrayAt arrPtr (xs ++ [{ src with pad := 0 }]) ⋆
      VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * (xs.length + 1)))
        (4 * (cap - (xs.length + 1))) ⋆ F) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var (arrPtr + BitVec.ofNat 64 (32 * xs.length)), Arg.var srcPtr, PUnit.unit) k) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (cap - xs.length)) 4 (by omega)
    (fperm% hm : (VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * xs.length)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * xs.length + 8 * 4 = 32 * (xs.length + 1) by omega,
    show 4 * (cap - xs.length) - 4 = 4 * (cap - (xs.length + 1)) by omega] at hSp
  apply wp_call_of_spec; apply hCopy
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨src, _, fperm% [VkAlgNumSlot] hSp, fun mF hmF => hSrcRo mF (fperm% hmF),
    fun m' hm' => hk m' (fperm% (vkAlgNumArrayAt_snoc (xs := xs) (x := { src with pad := 0 })
      (fperm% hm')))⟩

private theorem vk_wp_copy_snoc0 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arrPtr srcPtr : BitVec 64} {cap : Nat} {src : VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hPos : 0 < cap) (hm : (VkAlgWordSlots arrPtr (4 * cap) ⋆ F) m)
    (hSrcRo : ∀ mF, (VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * 1)) (4 * (cap - 1)) ⋆ F) mF →
      VkAlgNumRoAt srcPtr src mF)
    (hk : ∀ m', (VkAlgNumArrayAt arrPtr [{ src with pad := 0 }] ⋆
      VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * 1)) (4 * (cap - 1)) ⋆ F) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var arrPtr, Arg.var srcPtr, PUnit.unit) k) m := by
  have h0 := vk_bivres_words_to_nil_arr (cap := cap) hm
  rw [show arrPtr = arrPtr + BitVec.ofNat 64 (32 * ([] : List VkAlgNumModel).length) by simp]
  apply vk_wp_copy_snoc hCopy (arrPtr := arrPtr) (xs := []) (cap := cap) hPos (fperm% h0)
    (fun mF hmF => by
      rw [vkAlgNumArrayAt_nil, emp_sep] at hmF; exact hSrcRo mF (fperm% hmF))
  intro m' hm'; simp only [List.nil_append, List.length_nil] at hm'; exact hk m' (fperm% hm')

private theorem vk_bivres_call_mul_chk {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) kOk) m := by
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      obtain ⟨res, hInRes, _, hm'⟩ := h1Ok (by assumption)
      exact hOk st' res m' hWf' hExt' hInRes hm'

private theorem vk_bivres_call_add_chk {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr flipBv : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm flipBv, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) kOk) m := by
  apply wp_call_of_spec; apply hAdd
  dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      obtain ⟨res, hInRes, _, hm'⟩ := h1Ok (by assumption)
      exact hOk st' res m' hWf' hExt' hInRes hm'

private theorem vk_bivres_call_div_chk {Γ : Env}
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_div_exact"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) kOk) m := by
  apply wp_call_of_spec; apply hDiv
  dsimp only [vals, Arg.val, brepVkAlgBiDivExactSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨res, hInRes, _, hm'⟩ := h1Ok (by assumption)
      exact hOk st' res m' hWf' hExt' hInRes hm'

/-! ## 2. Function 20a: `brep_vkalg_mat_det_bareiss_wp` -/

private theorem vk_bivres_bareiss_close_ok {arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64}
    {st : VkAlgArenaState} {t4 det : VkAlgNumModel} {mat : List VkAlgNumModel}
    {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hLen : mat.length = n * n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
           VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
           VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
           VkAlgNumArrayAt matPtr mat ⋆ VkAlgNumAt outPtr det ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgWordSlots matPtr (4 * (n * n)) ⋆ VkAlgNumAt outPtr det ⋆ R) m := by
  have s4 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) m)
  have h12 := vkAlg_prefix12_close4 (fperm% s4)
  have hW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% h12 : (VkAlgNumArrayAt matPtr mat ⋆ _) m)
  rw [hLen] at hW; exact fperm% hW

private theorem vk_bivres_bareiss_close_err {arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64}
    {st : VkAlgArenaState} {t4 : VkAlgNumModel} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
           VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
           VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
           VkAlgWordSlots matPtr (4 * (n * n)) ⋆ VkAlgNumSlot outPtr ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgWordSlots matPtr (4 * (n * n)) ⋆ VkAlgNumSlot outPtr ⋆ R) m := by
  have s4 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) m)
  exact fperm% (vkAlg_prefix12_close4 (fperm% s4))

private theorem vk_bivres_bareiss_close_err_arr {arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64}
    {st : VkAlgArenaState} {t4 : VkAlgNumModel} {mat : List VkAlgNumModel}
    {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hLen : mat.length = n * n)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
           VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
           VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
           VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
           VkAlgNumArrayAt matPtr mat ⋆ VkAlgNumSlot outPtr ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgWordSlots matPtr (4 * (n * n)) ⋆ VkAlgNumSlot outPtr ⋆ R) m := by
  have hW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt matPtr mat ⋆ _) m)
  rw [hLen] at hW
  exact vk_bivres_bareiss_close_err (by unfold VkAlgArenaPrefixAt; exact fperm% hW)

private theorem vk_bivres_bareiss_last_prep {matPtr outPtr : BitVec 64} {nBv : BitVec 64}
    {matK : List VkAlgNumModel} {F : Mem 64 → Prop} {ml : Mem 64}
    (hNPos : 0 < nBv.toNat) (hNLe : nBv.toNat ≤ 24) (hMLenK : matK.length = nBv.toNat * nBv.toNat)
    (hm : (VkAlgNumArrayAt matPtr matK ⋆ VkAlgNumSlot outPtr ⋆ F) ml) :
    let lastIdx := (nBv.toNat - 1) * nBv.toNat + (nBv.toNat - 1)
    ∃ (hLastLt : lastIdx < matK.length) (w2 w3 : BitVec 64),
      let elL := matK[lastIdx]'hLastLt
      let m1 := storeMem ml i64 outPtr (BitVec.ofNat 64 elL.off)
      let m2 := storeMem m1 i64 (outPtr + 8#64) (BitVec.ofNat 64 elL.len)
      elL.off < 2 ^ 64 ∧ elL.len < 2 ^ 64 ∧ elL.neg < 2 ^ 64 ∧
      loadVal ml i64 (matPtr + ((nBv - 1) * nBv + (nBv - 1)) * (32 : BitVec 64)) =
        some (BitVec.ofNat 64 elL.off) ∧
      storeOk ml i64 outPtr ∧
      loadVal m1 i64 (matPtr + ((nBv - 1) * nBv + (nBv - 1)) * (32 : BitVec 64) + 8#64) =
        some (BitVec.ofNat 64 elL.len) ∧
      storeOk m1 i64 (outPtr + 8#64) ∧
      loadVal m2 i64 (outPtr + 8#64) = some (BitVec.ofNat 64 elL.len) ∧
      loadVal m2 i64 (matPtr + ((nBv - 1) * nBv + (nBv - 1)) * (32 : BitVec 64) + 16#64) =
        some (BitVec.ofNat 64 elL.neg) ∧
      (cell64 outPtr (BitVec.ofNat 64 elL.off) ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 elL.len) ⋆
       cell64 (outPtr + 16#64) w2 ⋆ cell64 (outPtr + 24#64) w3 ⋆
       VkAlgNumArrayAt matPtr matK ⋆ F) m2 := by
  let lastIdx := (nBv.toNat - 1) * nBv.toNat + (nBv.toNat - 1)
  have hLastLt : lastIdx < matK.length :=
    hMLenK ▸ vk_bivres_idx_lt (by omega : nBv.toNat - 1 < nBv.toNat) (by omega)
  have hNm1 : (nBv - 1).toNat = nBv.toNat - 1 := vkAlg_bv64_sub1_toNat hNPos
  have hLastBv : ((nBv - 1) * nBv + (nBv - 1)).toNat = lastIdx := by
    have hMulLe : (nBv.toNat - 1) * nBv.toNat ≤ 24 * 24 := Nat.mul_le_mul (by omega) hNLe
    have h := vk_bivres_mat_idx (a := nBv - 1) (n := nBv) (b := nBv - 1) (by rw [hNm1]; omega)
    rw [hNm1] at h; exact h
  have hLenLt : matK.length < 2 ^ 58 := by have := Nat.mul_le_mul hNLe hNLe; omega
  have hRoL := (vkAlgNumArrayAt_to_ro hLenLt (fperm% hm)).2 lastIdx hLastLt
  let elL := matK[lastIdx]'hLastLt
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp
    (fperm% hm : (VkAlgNumSlot outPtr ⋆ _) ml)
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have hOut0 : ((cell64 outPtr w0 ⋆ cell64 (outPtr + 8#64) w1 ⋆
        cell64 (outPtr + 16#64) w2 ⋆ cell64 (outPtr + 24#64) w3) ⋆ _) ml :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨oo0, hmO1⟩ := store_cell64 (BitVec.ofNat 64 elL.off)
      (fperm% hOut0 : (cell64 outPtr w0 ⋆ _) ml)
    obtain ⟨oo1, hmO2⟩ := store_cell64 (BitVec.ofNat 64 elL.len)
      (fperm% hmO1 : (cell64 (outPtr + 8#64) w1 ⋆ _) _)
    refine ⟨hLastLt, w2, w3, hRoL.1, hRoL.2.1, hRoL.2.2.1, ?_, oo0, ?_, oo1,
      loadVal_cell64 (fperm% hmO2 : (cell64 (outPtr + 8#64) _ ⋆ _) _), ?_, fperm% hmO2⟩
    · rw [vkAlg_bv64_mul32, hLastBv]; exact hRoL.2.2.2.2.1
    · rw [vkAlg_bv64_mul32, hLastBv]
      exact ((vkAlgNumArrayAt_to_ro hLenLt
        (fperm% hmO1 : (VkAlgNumArrayAt matPtr matK ⋆ _) _)).2 lastIdx hLastLt).2.2.2.2.2.1
    · rw [vkAlg_bv64_mul32, hLastBv]
      exact ((vkAlgNumArrayAt_to_ro hLenLt
        (fperm% hmO2 : (VkAlgNumArrayAt matPtr matK ⋆ _) _)).2 lastIdx hLastLt).2.2.2.2.2.2.1

private theorem vk_bivres_bareiss_last_pack {outPtr : BitVec 64} {elL : VkAlgNumModel}
    {ng : Nat} {w3 : BitVec 64} {F : Mem 64 → Prop} {mlF : Mem 64}
    (hO : elL.off < 2 ^ 64) (hL : elL.len < 2 ^ 64) (hNgLe : ng ≤ 1)
    (hmF : (cell64 outPtr (BitVec.ofNat 64 elL.off) ⋆
            cell64 (outPtr + 8#64) (BitVec.ofNat 64 elL.len) ⋆
            cell64 (outPtr + 16#64) (BitVec.ofNat 64 ng) ⋆
            cell64 (outPtr + 24#64) w3 ⋆ F) mlF) :
    storeOk mlF i64 (outPtr + 24#64) ∧
    (VkAlgNumAt outPtr ⟨elL.off, elL.len, ng, 0⟩ ⋆ F) (storeMem mlF i64 (outPtr + 24#64) 0#64) := by
  obtain ⟨oo3, hmF3⟩ := store_cell64 0#64 (fperm% hmF : (cell64 (outPtr + 24#64) w3 ⋆ _) mlF)
  refine ⟨oo3, ?_⟩
  have hArr : (array64 outPtr (vkAlgNumWords ⟨elL.off, elL.len, ng, 0⟩) ⋆ F)
      (storeMem mlF i64 (outPtr + 24#64) 0#64) := by
    unfold vkAlgNumWords; rw [vkAlg_array64_four_eq]; exact fperm% hmF3
  obtain ⟨m1, m2, hu', hdj', hA', hB'⟩ := sep_iff.mp hArr
  exact sep_iff.mpr ⟨m1, m2, hu', hdj', ⟨hO, hL, by dsimp; omega, by dsimp; omega, hA'⟩, hB'⟩

private theorem vk_bivres_bareiss_last_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr matPtr outPtr nBv signNeg : BitVec 64}
    {stK : VkAlgArenaState} {t4 elL : VkAlgNumModel} {matK : List VkAlgNumModel}
    {w2 w3 : BitVec 64} {R : Mem 64 → Prop} {m2 : Mem 64} {hc : _}
    (hMLenK : matK.length = nBv.toNat * nBv.toNat)
    (hSgnLe : signNeg.toNat ≤ 1) (hElIn : VkAlgNumInArena stK elL)
    (hLO : elL.off < 2 ^ 64) (hLL : elL.len < 2 ^ 64)
    (hLdOutL2 : loadVal m2 i64 (outPtr + 8#64) = some (BitVec.ofNat 64 elL.len))
    (hLdLN2 : loadVal m2 i64 (matPtr + ((nBv - 1) * nBv + (nBv - 1)) * (32 : BitVec 64) + 16#64) =
      some (BitVec.ofNat 64 elL.neg))
    (hmO2 : (cell64 outPtr (BitVec.ofNat 64 elL.off) ⋆
             cell64 (outPtr + 8#64) (BitVec.ofNat 64 elL.len) ⋆
             cell64 (outPtr + 16#64) w2 ⋆ cell64 (outPtr + 24#64) w3 ⋆
             VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 4 ⋆
             VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
             VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
             VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ VkAlgNumArrayAt matPtr matK ⋆ R) m2)
    (hQOk : ∀ (det : VkAlgNumModel) (m' : Mem 64), VkAlgNumInArena stK det →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 12 ⋆
       VkAlgWordSlots matPtr (4 * (nBv.toNat * nBv.toNat)) ⋆ VkAlgNumAt outPtr det ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          eAdd (Arg.var outPtr) (Arg.imm 24) fun p =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p) (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
        (fun Js =>
          eAdd (Arg.var outPtr) (Arg.imm 8) fun p => Expr.load i64 (Arg.var p) fun ld =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc) (Arg.var ld) (Arg.imm 0)) fun c =>
          Expr.jnz (Arg.var c.fst)
            (eAdd (Arg.var outPtr) (Arg.imm 16) fun p =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var p) (Expr.jump Js.fst ()))
            (eIdx32 (Arg.var matPtr) (Arg.var ((nBv - 1) * nBv + (nBv - 1))) fun p2 =>
             eAdd (Arg.var p2) (Arg.imm 16) fun p3 => Expr.load i64 (Arg.var p3) fun ldN =>
             Expr.let_ (op2 (OpCode.xor i64) (Arg.var ldN) (Arg.var signNeg)) fun p4 =>
             eAdd (Arg.var outPtr) (Arg.imm 16) fun p5 =>
             Expr.store (t := i64) (Arg.var p4.fst) (Arg.var p5) (Expr.jump Js.fst ())))) m2 := by
  have hmO2H : VkAlgHide _ := ⟨hmO2⟩; clear hmO2
  apply wp_join_group (ts := []) (P := fun () mlF =>
    ∃ (ng : Nat), ng ≤ 1 ∧ (elL.len = 0 → ng = 0) ∧
    (cell64 outPtr (BitVec.ofNat 64 elL.off) ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 elL.len) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 ng) ⋆ cell64 (outPtr + 24#64) w3 ⋆
     VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 4 ⋆
     VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ VkAlgNumArrayAt matPtr matK ⋆ R) mlF)
  · rintro _Jfin ⟨⟩ mlF ⟨ng, hNgLe, hNg0, hmF⟩
    have hmFH : VkAlgHide _ := ⟨hmF⟩; clear hmF
    sym => fsteps_nogrp; ftactic =>
    obtain ⟨oo3, hDetAt⟩ := vk_bivres_bareiss_last_pack hLO hLL hNgLe (fperm% hmFH.val)
    apply vkAlg_wp_store64_imm oo3
    exact hQOk ⟨elL.off, elL.len, ng, 0⟩ _ (vk_bivres_set_neg_in_arena hElIn hNgLe hNg0)
      (vk_bivres_bareiss_close_ok hMLenK (fperm% hDetAt))
  intro Jfin hJfin
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOutL2; sym =>
    fsteps_nogrp
    · ftactic =>
      have hL0 := vkAlg_bv64_eq0_nat hLL (by assumption)
      obtain ⟨oo2, hmO3⟩ := store_cell64 0#64
        (fperm% hmO2H.val : (cell64 (outPtr + 16#64) w2 ⋆ _) _)
      apply vkAlg_wp_store64_imm oo2; apply hJfin
      exact ⟨0, Nat.zero_le _, fun _ => rfl, fperm% hmO3⟩
    · ftactic =>
      have hLPos := vkAlg_bv64_ne0_pos (by assumption)
      let ng := if elL.neg = signNeg.toNat then 0 else 1
      have hNgLe : ng ≤ 1 := by dsimp [ng]; split <;> omega
      have hXorBv := vkAlg_bv64_xor01_toNat hElIn.2.2.2.1 hSgnLe
      have hSgnEq : signNeg = BitVec.ofNat 64 signNeg.toNat :=
        BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
      have hXorEq : BitVec.ofNat 64 elL.neg ^^^ signNeg = BitVec.ofNat 64 ng := by
        apply BitVec.eq_of_toNat_eq
        rw [hSgnEq, hXorBv, vkAlg_bv64_ofNat_toNat (by omega)]
      obtain ⟨oo2, hmO3⟩ := store_cell64 (BitVec.ofNat 64 ng)
        (fperm% hmO2H.val : (cell64 (outPtr + 16#64) w2 ⋆ _) _)
      apply vkAlg_wp_load64 hLdLN2; sym => fsteps_nogrp; ftactic =>
      rw [hXorEq]; apply vkAlg_wp_store64 oo2; apply hJfin
      exact ⟨ng, hNgLe, fun h0 => absurd h0 (Nat.ne_of_gt hLPos), fperm% hmO3⟩

private abbrev VkBareissState (arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64)
    (st : VkAlgArenaState) (t4 : VkAlgNumModel) (mat : List VkAlgNumModel)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
  VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
  VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  VkAlgNumArrayAt matPtr mat ⋆ VkAlgNumSlot outPtr ⋆ R

public theorem brep_vkalg_mat_det_bareiss_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec) :
    ∀ xs m Q X, brepVkAlgMatDetBareissSpec xs m Q X →
      Func.wp Γ brep_vkalg_mat_det_bareiss.body xs m Q X := by
  dsimp [brep_vkalg_mat_det_bareiss]
  rintro ⟨arenaPtr, matPtr, nBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, mat, R, hMatLen, hNLe, hMatIn, hm0, hQ⟩
  have hP40 := vkAlg_prefix12_open4 (fperm% hm0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hLdLP0, hLdLen0, hLdCap0, hLdTmp0⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hRet5_0 : Q (5#64, ()) m :=
    hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st) (fun h => absurd h (by decide))
      (fun _ => by
        have hW := vkAlgNumArrayAt_to_wordSlots_sep
          (fperm% hm0 : (VkAlgNumArrayAt matPtr mat ⋆ _) m)
        rw [hMatLen] at hW; exact fperm% hW)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hN2Le : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe hNLe
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hI6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hI7 := vkAlg_bv64_idx32_k (k := 7#64) (c := 224#64)
  have hP40H : VkAlgHide _ := ⟨hP40⟩; have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hmAr0 hP40 hm0
  unfold Func.wp brep_vkalg_mat_det_bareiss_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      apply vkAlg_wp_load64 hLdLen0; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdCap0; sym =>
        fsteps_nogrp
        · ftactic => exact hRet5_0
        ftactic =>
        have hFit := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide) (by assumption)
        obtain ⟨hWf1, hExt1, hIn1, hAdd1, okL, okLen, od0, od1, od2, od3, hmOut⟩ :=
          vk_bivres_store_u1_slot hWf hFit (v := 1) (by decide) (by decide)
            (fperm% [VkAlgArenaPrefixAt] hm0H.val :
              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ _) m)
        have hmOutH : VkAlgHide _ := ⟨hmOut⟩; clear hmOut
        apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
        rw [hAdd1]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 od0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm od1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm od2; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm od3
        have hW := vkAlgNumArrayAt_to_wordSlots_sep
          (fperm% hmOutH.val : (VkAlgNumArrayAt matPtr mat ⋆ _) _)
        rw [hMatLen] at hW
        exact hQ 1#64 _ _ vkAlg_statusOk_1 hWf1 hExt1
          (fun _ => ⟨⟨st.len, 1, 0, 0⟩, hIn1, fperm% [VkAlgArenaPrefixAt] hW⟩)
          (fun h => absurd rfl h)
    ftactic =>
    have hNPos : 0 < nBv.toNat := Nat.pos_of_ne_zero fun h0 =>
      (by assumption : nBv ≠ 0) (BitVec.eq_of_toNat_eq h0)
    apply vkAlg_wp_load64 hLdTmp0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLen0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdCap0; sym =>
      fsteps_nogrp
      · ftactic => exact hRet5_0
      ftactic =>
      have hFit := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide) (by assumption)
      obtain ⟨hWf1, hExt1, hIn1, hAdd1, okL, okLen, ot0, ot1, ot2, ot3, hmT4⟩ :=
        vk_bivres_store_u1_slot hWf hFit (v := 1) (by decide) (by decide)
          (fperm% [VkAlgArenaPrefixAt] hP40H.val :
            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆ _) m)
      have hmT4H : VkAlgHide _ := ⟨hmT4⟩; clear hmT4
      apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
      rw [hAdd1]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot0; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot1; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot2; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot3
      obtain ⟨hMatIn1, _⟩ := vkAlgListNumInArena_extends hWf hWf1 hExt1 hMatIn
      floop_inv
        (inv := fun (signNeg, k, ()) ml =>
          k.toNat ≤ nBv.toNat ∧ signNeg.toNat ≤ 1 ∧
          ∃ (stK : VkAlgArenaState) (t4 : VkAlgNumModel) (matK : List VkAlgNumModel),
            stK.Wf ∧ st.Extends stK ∧ matK.length = nBv.toNat * nBv.toNat ∧
            (∀ x ∈ matK, VkAlgNumInArena stK x) ∧ VkAlgNumInArena stK t4 ∧
            VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matK R ml)
        (μ := fun (_, k, ()) => nBv.toNat - k.toNat)
      · fjump
        refine ⟨Nat.zero_le _, by decide, _, ⟨st.len, 1, 0, 0⟩, mat, hWf1, hExt1, hMatLen,
          hMatIn1, hIn1, by unfold VkBareissState VkAlgArenaPrefixAt; exact fperm% hmT4H.val⟩
      rename_i ml ihK hKLe hSgnLe stK t4 matK hWfK hExtK hMLenK hMInK hT4InK hmK
      have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLt : k.toNat < nBv.toNat := by omega
          floop_inv
            (inv := fun (piv, ()) mlP => ml = mlP ∧ k.toNat ≤ piv.toNat ∧ piv.toNat ≤ nBv.toNat)
            (μ := fun (piv, ()) => nBv.toNat - piv.toNat)
          · fjump; exact ⟨rfl, Nat.le_refl _, hKLe⟩
          rename_i ihP hPGe hPLe
          apply wp_join_group (ts := []) (P := fun () mlP =>
            ml = mlP ∧ k.toNat ≤ piv.toNat ∧ piv.toNat ≤ nBv.toNat)
          · rintro _Jp ⟨⟩ _ ⟨rfl, hPGe2, hPLe2⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                obtain ⟨_, hmArK⟩ := vkAlgArenaLimbsAt_open
                  (fperm% [VkAlgArenaPrefixAt] hmKH.val :
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stK ⋆ _) ml)
                obtain ⟨_, hLdLenK, _, _⟩ := vkAlg_arena_hdr_loads
                  (fperm% hmArK : (array64 arenaPtr _ ⋆ _) ml)
                obtain ⟨od0, od1, od2, od3, hmOut⟩ := vk_bivres_store_zero_slot (off := stK.len)
                  (by have := hWfK.1; have := hWfK.2.1; omega)
                  (fperm% hmKH.val : (VkAlgNumSlot outPtr ⋆ _) ml)
                have hmOutH : VkAlgHide _ := ⟨hmOut⟩; clear hmArK hmOut
                apply vkAlg_wp_load64 hLdLenK; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64 od0; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64_imm od1; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64_imm od2; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64_imm od3
                exact hQ 1#64 stK _ vkAlg_statusOk_1 hWfK hExtK
                  (fun _ => ⟨⟨stK.len, 0, 0, 0⟩, vk_bivres_zero_in_arena hWfK (Nat.le_refl _),
                    vk_bivres_bareiss_close_ok hMLenK (fperm% hmOutH.val)⟩)
                  (fun h => absurd rfl h)
              ftactic =>
              have hPLt2 : piv.toNat < nBv.toNat := by
                have hne : piv ≠ nBv := by assumption
                by_cases hEq : piv.toNat = nBv.toNat
                · exact absurd (BitVec.eq_of_toNat_eq hEq) hne
                · omega
              apply wp_join_group (ts := [i64])
                (P := fun (sN, ()) mlS =>
                  sN.toNat ≤ 1 ∧ ∃ matS : List VkAlgNumModel,
                    matS.length = nBv.toNat * nBv.toNat ∧ (∀ x ∈ matS, VkAlgNumInArena stK x) ∧
                    VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matS R mlS)
              · rintro _Js ⟨sN, ⟨⟩⟩ mlS ⟨hSNLe, matS, hMLenS, hMInS, hmS⟩
                have hK1Nat : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
                have hmSH : VkAlgHide _ := ⟨hmS⟩; clear hmS
                sym => fsteps_nogrp; ftactic =>
                floop_inv
                  (inv := fun (i, ()) mlI =>
                    k.toNat + 1 ≤ i.toNat ∧ i.toNat ≤ nBv.toNat ∧
                    ∃ (stI : VkAlgArenaState) (matI : List VkAlgNumModel),
                      stI.Wf ∧ stK.Extends stI ∧ matI.length = nBv.toNat * nBv.toNat ∧
                      (∀ x ∈ matI, VkAlgNumInArena stI x) ∧ VkAlgNumInArena stI t4 ∧
                      VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stI t4 matI R mlI)
                  (μ := fun (i, ()) => nBv.toNat - i.toNat)
                · fjump
                  exact ⟨by rw [hK1Nat]; omega, by rw [hK1Nat]; omega, stK, matS, hWfK,
                    vkAlgArenaExtends_refl stK, hMLenS, hMInS, hT4InK, hmSH.val⟩
                rename_i mlI ihI hIGe hILe stI matI hWfI hExtI hMLenI hMInI hT4InI hmI
                have hmIH : VkAlgHide _ := ⟨hmI⟩; clear hmI
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hILt : i.toNat < nBv.toNat := by omega
                    have hI1Nat : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
                    floop_inv
                      (inv := fun (j, ()) mlJ =>
                        k.toNat + 1 ≤ j.toNat ∧ j.toNat ≤ nBv.toNat ∧
                        ∃ (stJ : VkAlgArenaState) (matJ : List VkAlgNumModel),
                          stJ.Wf ∧ stI.Extends stJ ∧ matJ.length = nBv.toNat * nBv.toNat ∧
                          (∀ x ∈ matJ, VkAlgNumInArena stJ x) ∧ VkAlgNumInArena stJ t4 ∧
                          VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stJ t4 matJ R mlJ)
                      (μ := fun (j, ()) => nBv.toNat - j.toNat)
                    · fjump
                      exact ⟨by rw [hK1Nat]; omega, by rw [hK1Nat]; omega, stI, matI, hWfI,
                        vkAlgArenaExtends_refl stI, hMLenI, hMInI, hT4InI, hmIH.val⟩
                    rename_i mlJ ihJ hJGe hJLe stJ matJ hWfJ hExtJ hMLenJ hMInJ hT4InJ hmJ
                    have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hJLt : j.toNat < nBv.toNat := by omega
                        have hJ1Nat : (j + 1).toNat = j.toNat + 1 :=
                          vkAlg_bv64_add1_toNat (by omega)
                        let iKK := k.toNat * nBv.toNat + k.toNat
                        let iIJ := i.toNat * nBv.toNat + j.toNat
                        let iIK := i.toNat * nBv.toNat + k.toNat
                        let iKJ := k.toNat * nBv.toNat + j.toNat
                        have hKKLt : iKK < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hKLt hKLt
                        have hIJLt : iIJ < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hILt hJLt
                        have hIKLt : iIK < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hILt hKLt
                        have hKJLt : iKJ < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hKLt hJLt
                        have hKKB := vk_bivres_mat_idx (a := k) (n := nBv) (b := k) (by omega)
                        have hIJB := vk_bivres_mat_idx (a := i) (n := nBv) (b := j) (by omega)
                        have hIKB := vk_bivres_mat_idx (a := i) (n := nBv) (b := k) (by omega)
                        have hKJB := vk_bivres_mat_idx (a := k) (n := nBv) (b := j) (by omega)
                        have hExt0J := vkAlgArenaExtends_trans hExtK
                          (vkAlgArenaExtends_trans hExtI hExtJ)
                        (try dsimp only); rw [hI5]
                        apply vk_bivres_call_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := tmpPtr + 160#64) (hMInJ _ (List.getElem_mem hKKLt))
                          (hMInJ _ (List.getElem_mem hIJLt))
                          (fperm% [VkAlgArenaPrefixAt] hmJH.val) (fun mF hmF => ⟨by
                            rw [vkAlg_bv64_mul32, hKKB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iKK hKKLt, by
                            rw [vkAlg_bv64_mul32, hIJB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iIJ hIJLt⟩)
                          (fun st1 m1 hWf1 hExt1 hm1 => hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1
                            (vkAlgArenaExtends_trans hExt0J hExt1) (fun h => absurd h (by decide))
                            (fun _ => vk_bivres_bareiss_close_err_arr hMLenJ (fperm% hm1)))
                        intro st1 p1 m1 hWf1 hExt1 hInP1 hm1
                        obtain ⟨hMIn1, _⟩ := vkAlgListNumInArena_extends hWfJ hWf1 hExt1 hMInJ
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI6]
                        apply vk_bivres_call_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := tmpPtr + 192#64) (hMIn1 _ (List.getElem_mem hIKLt))
                          (hMIn1 _ (List.getElem_mem hKJLt)) (fperm% hm1) (fun mF hmF => ⟨by
                            rw [vkAlg_bv64_mul32, hIKB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iIK hIKLt, by
                            rw [vkAlg_bv64_mul32, hKJB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iKJ hKJLt⟩)
                          (fun st2 m2 hWf2 hExt2 hm2 => by
                            have s5 := vkAlgNumAt_to_slot_sep
                              (fperm% hm2 : (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m2)
                            exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2
                              (vkAlgArenaExtends_trans hExt0J (vkAlgArenaExtends_trans hExt1 hExt2))
                              (fun h => absurd h (by decide))
                              (fun _ => vk_bivres_bareiss_close_err_arr hMLenJ (fperm% s5)))
                        intro st2 p2 m2 hWf2 hExt2 hInP2 hm2
                        have hExt12 := vkAlgArenaExtends_trans hExt1 hExt2
                        obtain ⟨hInP12, _⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInP1
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI5, hI6, hI7]
                        apply vk_bivres_call_add_chk hAdd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := tmpPtr + 224#64) hInP12 hInP2 (fperm% hm2)
                          (fun mF hmF =>
                            ⟨vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) mF),
                             vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) mF)⟩)
                          (fun st3 m3 hWf3 hExt3 hm3 => by
                            have s5 := vkAlgNumAt_to_slot_sep (fperm% hm3 :
                              (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m3)
                            have s6 := vkAlgNumAt_to_slot_sep (fperm% s5 :
                              (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) m3)
                            exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3
                              (vkAlgArenaExtends_trans hExt0J
                                (vkAlgArenaExtends_trans hExt12 hExt3))
                              (fun h => absurd h (by decide))
                              (fun _ => vk_bivres_bareiss_close_err_arr hMLenJ (fperm% s6)))
                        intro st3 p3 m3 hWf3 hExt3 hInP3 hm3
                        have hExt13 := vkAlgArenaExtends_trans hExt12 hExt3
                        obtain ⟨hT4In3, _⟩ := vkAlgNumInArena_extends hWfJ hWf3 hExt13 hT4InJ
                        have hSpIJ := vkAlgNumArrayAt_split_elem hIJLt
                          (fperm% [VkAlgArenaPrefixAt] hm3 : (VkAlgNumArrayAt matPtr matJ ⋆ _) m3)
                        have hSlIJ := vkAlgNumAt_to_slot_sep (fperm% hSpIJ :
                          (VkAlgNumAt (matPtr + BitVec.ofNat 64 (32 * iIJ)) _ ⋆ _) m3)
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI7, hI4, vkAlg_bv64_mul32 (i := i * nBv + j), hIJB]
                        apply vk_bivres_call_div_chk hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := matPtr + BitVec.ofNat 64 (32 * iIJ)) hInP3 hT4In3
                          (fperm% [VkAlgArenaPrefixAt] hSlIJ) (fun mF hmF =>
                            ⟨vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 224#64) p3 ⋆ _) mF),
                             vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) mF)⟩)
                          (fun rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hm4 => by
                            have hW := vk_bivres_numArray_split_to_words hIJLt (fperm% hm4)
                            rw [hMLenJ] at hW
                            have s5 := vkAlgNumAt_to_slot_sep (fperm% hW :
                              (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m4)
                            have s6 := vkAlgNumAt_to_slot_sep (fperm% s5 :
                              (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) m4)
                            have s7 := vkAlgNumAt_to_slot_sep (fperm% s6 :
                              (VkAlgNumAt (tmpPtr + 224#64) p3 ⋆ _) m4)
                            exact hQ rc4 st4 m4 hRc4 hWf4
                              (vkAlgArenaExtends_trans hExt0J
                                (vkAlgArenaExtends_trans hExt13 hExt4))
                              (fun h => absurd h hNe4)
                              (fun _ => vk_bivres_bareiss_close_err (fperm% s7)))
                        intro st4 q4 m4 hWf4 hExt4 hInQ4 hm4
                        have hExt14 := vkAlgArenaExtends_trans hExt13 hExt4
                        have hJoin := vkAlgNumArrayAt_join_elem hIJLt q4 (fperm% hm4)
                        have s5 := vkAlgNumAt_to_slot_sep
                          (fperm% hJoin : (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m4)
                        have s6 := vkAlgNumAt_to_slot_sep
                          (fperm% s5 : (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) m4)
                        have s7 := vkAlgNumAt_to_slot_sep
                          (fperm% s6 : (VkAlgNumAt (tmpPtr + 224#64) p3 ⋆ _) m4)
                        obtain ⟨hMIn4, _⟩ := vkAlgListNumInArena_extends hWfJ hWf4 hExt14 hMInJ
                        obtain ⟨hT4In4, _⟩ := vkAlgNumInArena_extends hWfJ hWf4 hExt14 hT4InJ
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hJ1Nat]; omega
                          · ftactic =>
                            exact ⟨by rw [hJ1Nat]; omega, by rw [hJ1Nat]; omega, st4,
                              matJ.set iIJ q4, hWf4, vkAlgArenaExtends_trans hExtJ hExt14,
                              by simp [hMLenJ], vk_bivres_list_set_in_arena hMIn4 hInQ4,
                              hT4In4, fperm% s7⟩
                      · ftactic => rw [hI1Nat]; omega
                      · ftactic =>
                        exact ⟨by rw [hI1Nat]; omega, by rw [hI1Nat]; omega, stJ, matJ, hWfJ,
                          vkAlgArenaExtends_trans hExtI hExtJ, hMLenJ, hMInJ, hT4InJ, hmJH.val⟩
                  ftactic =>
                  have hKKLt : k.toNat * nBv.toNat + k.toNat < matI.length :=
                    hMLenI ▸ vk_bivres_idx_lt hKLt hKLt
                  have hKKIdx := vk_bivres_mat_idx (a := k) (n := nBv) (b := k) (by omega)
                  have hmIS4 := vkAlgNumAt_to_slot_sep
                    (fperm% hmIH.val : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) mlI)
                  (try dsimp only); rw [hI4]
                  apply wp_call_of_spec; apply hCopy
                  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                  refine ⟨matI[k.toNat * nBv.toNat + k.toNat]'hKKLt, _, fperm% hmIS4,
                    fun mF hmF => by
                      rw [vkAlg_bv64_mul32, hKKIdx]
                      exact (vkAlgNumArrayAt_to_ro (by omega)
                        (fperm% hmF : (VkAlgNumArrayAt matPtr matI ⋆ _) mF)).2
                        (k.toNat * nBv.toNat + k.toNat) hKKLt, ?_⟩
                  intro m1 hm1
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hK1Nat]; omega
                    · ftactic =>
                      exact ⟨by rw [hK1Nat]; omega, hSNLe, stI,
                        { matI[k.toNat * nBv.toNat + k.toNat]'hKKLt with pad := 0 }, matI, hWfI,
                        vkAlgArenaExtends_trans hExtK hExtI, hMLenI, hMInI,
                        vkAlgNumInArena_zeroPad (hMInI _ (List.getElem_mem hKKLt)), fperm% hm1⟩
              intro Js hJs
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hXor : (signNeg ^^^ 1).toNat ≤ 1 := by
                    have hS := BitVec.eq_of_toNat_eq
                      (vkAlg_bv64_ofNat_toNat (n := signNeg.toNat) (by omega))
                    rw [← hS]; change (BitVec.ofNat 64 signNeg.toNat ^^^ 1#64).toNat ≤ 1
                    rw [vkAlg_bv64_xor01_toNat hSgnLe (Nat.le_refl 1)]; split <;> omega
                  have hPN : k.toNat < piv.toNat := by
                    have hne : piv ≠ k := by assumption
                    by_cases hEq : piv.toNat = k.toNat
                    · exact absurd (BitVec.eq_of_toNat_eq hEq) hne
                    · omega
                  floop_inv
                    (inv := fun (c, ()) mlC =>
                      k.toNat ≤ c.toNat ∧ c.toNat ≤ nBv.toNat ∧
                      ∃ matC : List VkAlgNumModel, matC.length = nBv.toNat * nBv.toNat ∧
                        (∀ x ∈ matC, VkAlgNumInArena stK x) ∧
                        VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matC R mlC)
                    (μ := fun (c, ()) => nBv.toNat - c.toNat)
                  · fjump; exact ⟨Nat.le_refl _, hKLe, matK, hMLenK, hMInK, hmKH.val⟩
                  rename_i mlC ihC hCGe hCLe matC hMLenC hMInC hmC
                  have hmCH : VkAlgHide _ := ⟨hmC⟩; clear hmC
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hCLt : c.toNat < nBv.toNat := by omega
                      have hC1Nat : (c + 1).toNat = c.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
                      let idx1 := k.toNat * nBv.toNat + c.toNat
                      let idx2 := piv.toNat * nBv.toNat + c.toNat
                      have hI1Lt : idx1 < matC.length := hMLenC ▸ vk_bivres_idx_lt hKLt hCLt
                      have hI2Lt : idx2 < matC.length := hMLenC ▸ vk_bivres_idx_lt hPLt2 hCLt
                      have hI12 : idx1 < idx2 := by
                        have hM := Nat.mul_le_mul_right nBv.toNat
                          (show k.toNat + 1 ≤ piv.toNat by omega)
                        dsimp [idx1, idx2]; rw [Nat.add_mul, Nat.one_mul] at hM; omega
                      have hIdx1Bv := vk_bivres_mat_idx (a := k) (n := nBv) (b := c) (by omega)
                      have hIdx2Bv := vk_bivres_mat_idx (a := piv) (n := nBv) (b := c) (by omega)
                      have hRoC := (vkAlgNumArrayAt_to_ro (by omega)
                        (fperm% hmCH.val : (VkAlgNumArrayAt matPtr matC ⋆ _) mlC)).2 idx1 hI1Lt
                      let el1 := matC[idx1]'hI1Lt; let el2 := matC[idx2]'hI2Lt
                      have hRoC' : VkAlgNumRoAt (matPtr + (k * nBv + c) * 32) el1 mlC := by
                        rw [vkAlg_bv64_mul32, hIdx1Bv]; exact hRoC
                      apply vkAlg_wp_load64 hRoC'.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                      apply vkAlg_wp_load64 hRoC'.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                      apply vkAlg_wp_load64 hRoC'.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [vkAlg_bv64_mul32 (i := k * nBv + c), hIdx1Bv]
                      apply vk_wp_copy_into_arr hCopy hI1Lt (fperm% hmCH.val) (fun mF hmF => by
                        rw [vkAlg_bv64_mul32, hIdx2Bv]
                        exact vk_bivres_drop_ro_elem hI1Lt hI2Lt hI12 (by omega) (fperm% hmF))
                      intro m1 hm1
                      let mat1 := matC.set idx1 { el2 with pad := 0 }
                      have hI2Lt1 : idx2 < mat1.length := by simp [mat1, hI2Lt]
                      have hSp2 := vkAlgNumArrayAt_split_elem hI2Lt1
                        (fperm% hm1 : (VkAlgNumArrayAt matPtr mat1 ⋆ _) m1)
                      have hSl2 := vkAlgNumAt_to_slot_sep
                        (fperm% hSp2 : (VkAlgNumAt (matPtr + BitVec.ofNat 64 (32 * idx2)) _ ⋆ _) m1)
                      obtain ⟨os0, os1, os2, os3, hmSt2⟩ := vkAlgNumSlot_store { el1 with pad := 0 }
                        hRoC.1 hRoC.2.1 hRoC.2.2.1 (by dsimp; omega)
                        (fperm% hSl2 : (VkAlgNumSlot (matPtr + BitVec.ofNat 64 (32 * idx2)) ⋆ _) m1)
                      have hJ2 := vkAlgNumArrayAt_join_elem hI2Lt1 { el1 with pad := 0 }
                        (fperm% hmSt2)
                      dsimp only at hJ2
                      have hJ2H : VkAlgHide _ := ⟨hJ2⟩; clear hm1 hSp2 hSl2 hmSt2 hJ2
                      sym => fsteps_nogrp; ftactic =>
                      rw [vkAlg_bv64_mul32, hIdx2Bv]; apply vkAlg_wp_store64 os0
                      sym => fsteps_nogrp; ftactic =>
                      rw [vkAlg_bv64_mul32, hIdx2Bv]; apply vkAlg_wp_store64 os1
                      sym => fsteps_nogrp; ftactic =>
                      rw [vkAlg_bv64_mul32, hIdx2Bv]; apply vkAlg_wp_store64 os2
                      sym => fsteps_nogrp; ftactic =>
                      rw [vkAlg_bv64_mul32, hIdx2Bv]; apply vkAlg_wp_store64_imm os3
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hC1Nat]; omega
                        · ftactic =>
                          have hIn1 := vk_bivres_list_set_in_arena (i := idx1) hMInC
                            (vkAlgNumInArena_zeroPad (hMInC _ (List.getElem_mem hI2Lt)))
                          have hIn2 := vk_bivres_list_set_in_arena (i := idx2) hIn1
                            (vkAlgNumInArena_zeroPad (hMInC _ (List.getElem_mem hI1Lt)))
                          exact ⟨by rw [hC1Nat]; omega, by rw [hC1Nat]; omega,
                            mat1.set idx2 { el1 with pad := 0 }, by simp [mat1, hMLenC],
                            hIn2, fperm% hJ2H.val⟩
                    · ftactic => exact ⟨hXor, matC, hMLenC, hMInC, hmCH.val⟩
                · ftactic => exact ⟨hSgnLe, matK, hMLenK, hMInK, hmKH.val⟩
          intro Jp hJp
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hPLt : piv.toNat < nBv.toNat := by omega
              have hP1Nat : (piv + 1).toNat = piv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
              have hPKLt : piv.toNat * nBv.toNat + k.toNat < matK.length :=
                hMLenK ▸ vk_bivres_idx_lt hPLt hKLt
              have hPKIdx := vk_bivres_mat_idx (a := piv) (n := nBv) (b := k) (by omega)
              have hRoPK := (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmKH.val : (VkAlgNumArrayAt matPtr matK ⋆ _) ml)).2
                (piv.toNat * nBv.toNat + k.toNat) hPKLt
              have hLdPK : loadVal ml i64 (matPtr + (piv * nBv + k) * (32 : BitVec 64) + 8#64) =
                  some (BitVec.ofNat 64 (matK[piv.toNat * nBv.toNat + k.toNat]'hPKLt).len) := by
                rw [vkAlg_bv64_mul32, hPKIdx]; exact hRoPK.2.2.2.2.2.1
              apply vkAlg_wp_load64 hLdPK; sym =>
                fsteps_nogrp
                · ftactic => rw [hP1Nat]; omega
                · ftactic => exact ⟨rfl, by rw [hP1Nat]; omega, by rw [hP1Nat]; omega⟩
                · ftactic => exact ⟨rfl, hPGe, hPLe⟩
            · ftactic => exact ⟨rfl, hPGe, hPLe⟩
        ftactic =>
        obtain ⟨hLastLt, w2, w3, hLO, hLL, hLN, hLdLO, oo0, hLdLL1, oo1, hLdOutL2, hLdLN2,
          hmO2⟩ := vk_bivres_bareiss_last_prep (outPtr := outPtr) hNPos hNLe hMLenK
            (fperm% hmKH.val)
        let elL := matK[(nBv.toNat - 1) * nBv.toNat + (nBv.toNat - 1)]'hLastLt
        have hElIn := hMInK elL (List.getElem_mem hLastLt)
        have hmO2H : VkAlgHide _ := ⟨hmO2⟩; clear hmO2
        apply vkAlg_wp_load64 hLdLO; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 oo0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdLL1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 oo1; sym => fsteps_nogrp; ftactic =>
        exact vk_bivres_bareiss_last_wp hMLenK hSgnLe hElIn hLO hLL hLdOutL2 hLdLN2
          (fperm% hmO2H.val) (fun det m' hInDet hm' => hQ 1#64 stK m' vkAlg_statusOk_1 hWfK hExtK
            (fun _ => ⟨det, hInDet, hm'⟩) (fun h => absurd rfl h))

/-! ## 3. Function 20b: `brep_vkalg_newton_interp_wp` -/

private theorem vk_bivres_p16_open4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
     VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆
     VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
     VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m := by
  have h1 := vkAlg_prefix16_open12 hm
  have h2 := vkAlgArenaPrefixAt_split (k1 := 4) (k2 := 8)
    (fperm% h1 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ _) m)
  rw [show BitVec.ofNat 64 (32 * 4) = 128#64 from rfl, show 4 * 8 = 32 by decide] at h2
  exact fperm% h2

private theorem vk_bivres_p16_close4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m := by
  have h1 := vkAlgArenaPrefixAt_join (k1 := 4) (k2 := 8)
    (by rw [show BitVec.ofNat 64 (32 * 4) = 128#64 from rfl, show 4 * 8 = 32 by decide]
        exact fperm% hm)
  exact vkAlg_prefix16_close12 (fperm% h1)

private theorem vk_bivres_words66_split {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m) :
    (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 33) ⋆
     VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ R) m := by
  have h := vkAlgWordSlots_split_sep (n := 4 * 66) (4 * 33) (by decide) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 33) = 32 * 1137 by decide,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide] at h
  exact fperm% h

private theorem vk_bivres_words66_join {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 33) ⋆
           VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ R) m) :
    (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m := by
  apply vkAlgWordSlots_join_sep (n := 4 * 66) (4 * 33) (by decide)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 33) = 32 * 1137 by decide,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide]
  exact fperm% hm

private theorem vk_bivres_newton_err_base {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr :
    BitVec 64} {deg outCap : Nat} {st : VkAlgArenaState} {ys : List VkAlgNumModel}
    {mR m : Mem 64} {R : Mem 64 → Prop} (hRm : R mR) (hYLen : ys.length = deg + 1)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ Eq mR) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
     VkAlgWordSlots yPtr (4 * (deg + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m := by
  have h16 := vk_bivres_p16_close4 (fperm% hm)
  have hY := vkAlgNumArrayAt_to_wordSlots_sep (fperm% h16 : (VkAlgNumArrayAt yPtr ys ⋆ _) m)
  rw [hYLen] at hY
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hY : (_ ⋆ Eq mR) m))

private theorem vk_bivres_newton_err_horner {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr :
    BitVec 64} {deg outCap : Nat} {st : VkAlgArenaState} {ys accCs nxtCs : List VkAlgNumModel}
    {mR m : Mem 64} {R : Mem 64 → Prop} (hRm : R mR) (hYLen : ys.length = deg + 1)
    (hAccLe : accCs.length ≤ 33) (hNxtLe : nxtCs.length ≤ 33)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1104)) accCs ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104) +
             BitVec.ofNat 64 (32 * accCs.length)) (4 * (33 - accCs.length)) ⋆
           VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1137)) nxtCs ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137) +
             BitVec.ofNat 64 (32 * nxtCs.length)) (4 * (33 - nxtCs.length)) ⋆ Eq mR) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
     VkAlgWordSlots yPtr (4 * (deg + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m := by
  have hA := vk_bivres_arr_tail_to_words hAccLe (fperm% hm)
  have hN := vk_bivres_arr_tail_to_words hNxtLe (fperm% hA)
  have h66 := vk_bivres_words66_join (fperm% hN)
  exact vk_bivres_newton_err_base hRm hYLen (fperm% h66)

private theorem vk_bivres_newton_ok_pack {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr :
    BitVec 64} {deg outCap : Nat} {st : VkAlgArenaState} {ys accCs outCs : List VkAlgNumModel}
    {outPad : BitVec 64} {mR m : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hYLen : ys.length = deg + 1) (hAccLe : accCs.length ≤ 33)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hOutLe : outCs.length ≤ outCap)
    (hOutIn : ∀ n ∈ outCs, VkAlgNumInArena st n)
    (hTop : ∀ h : 0 < outCs.length, 0 < (outCs[outCs.length - 1]'(by omega)).len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
           VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
           VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
           VkAlgNumArrayAt yPtr ys ⋆
           array64 outPtr [outCPtr, BitVec.ofNat 64 outCs.length,
             BitVec.ofNat 64 outCap, outPad] ⋆
           VkAlgNumArrayAt outCPtr outCs ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * outCs.length))
             (4 * (outCap - outCs.length)) ⋆
           VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1104)) accCs ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104) +
             BitVec.ofNat 64 (32 * accCs.length)) (4 * (33 - accCs.length)) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ Eq mR) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
     VkAlgWordSlots yPtr (4 * (deg + 1)) ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st outCs ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m := by
  have hA := vk_bivres_arr_tail_to_words hAccLe (fperm% hm)
  have h66 := vk_bivres_words66_join (fperm% hA)
  have h16 := vk_bivres_p16_close4 (fperm% h66)
  have hY := vkAlgNumArrayAt_to_wordSlots_sep (fperm% h16 : (VkAlgNumArrayAt yPtr ys ⋆ _) m)
  rw [hYLen] at hY
  have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := outCs) (dlen := outCs.length)
    hOutCapLe (Nat.le_refl _) hOutLe (by simpa using hOutIn) (by simpa using hTop) (fperm% hY)
  rw [List.take_length] at hPk
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPk : (_ ⋆ Eq mR) m))

private abbrev VkNewtonArrTail (base : BitVec 64) (xs : List VkAlgNumModel) (cap : Nat) :
    Mem 64 → Prop :=
  VkAlgNumArrayAt base xs ⋆
  VkAlgWordSlots (base + BitVec.ofNat 64 (32 * xs.length)) (4 * (cap - xs.length))

private abbrev VkNewtonBase (arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (st : VkAlgArenaState) (t12P : Mem 64 → Prop) (ys : List VkAlgNumModel)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆ t12P ⋆
  VkAlgNumSlot (tmpPtr + 416#64) ⋆ VkAlgNumSlot (tmpPtr + 448#64) ⋆
  VkAlgNumSlot (tmpPtr + 480#64) ⋆
  VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ Eq mR

private abbrev VkNewtonHorner (arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (st : VkAlgArenaState) (t12P : Mem 64 → Prop) (ys accCs : List VkAlgNumModel)
    (nxtP : Mem 64 → Prop) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆ t12P ⋆
  VkAlgNumSlot (tmpPtr + 416#64) ⋆ VkAlgNumSlot (tmpPtr + 448#64) ⋆
  VkAlgNumSlot (tmpPtr + 480#64) ⋆
  VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
  VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1104)) accCs 33 ⋆ nxtP ⋆ Eq mR

private theorem vk_bivres_copy_arr_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dstPtr srcPtr limBv : BitVec 64} {dstCap : Nat} {srcCs : List VkAlgNumModel}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {ml : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc : _}
    (hLimLeCap : limBv.toNat ≤ dstCap) (hLimLeSrc : limBv.toNat ≤ srcCs.length)
    (hSrcLenLt : srcCs.length < 2 ^ 58) (hSrcIn : ∀ x ∈ srcCs, VkAlgNumInArena st x)
    (hm : (VkAlgWordSlots dstPtr (4 * dstCap) ⋆ VkAlgNumArrayAt srcPtr srcCs ⋆ F) ml)
    (hCont : ∀ (dstCs : List VkAlgNumModel) (ml' : Mem 64),
      dstCs.length = limBv.toNat → (∀ x ∈ dstCs, VkAlgNumInArena st x) →
      (VkNewtonArrTail dstPtr dstCs dstCap ⋆ VkAlgNumArrayAt srcPtr srcCs ⋆ F) ml' →
      wp Γ Q X kExit ml') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p1 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var p1.fst) (Arg.var limBv))
            fun p2 => Expr.jnz (Arg.var p2.fst)
            (eIdx32 (Arg.var dstPtr) (Arg.var p1.fst) fun p4 =>
             eIdx32 (Arg.var srcPtr) (Arg.var p1.fst) fun p6 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p4, Arg.var p6, ()) fun _ =>
             eAdd (Arg.var p1.fst) (Arg.imm 1) fun p7 => Expr.jump Js.fst (Arg.var p7, ()))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) ml := by
  have hmH : VkAlgHide _ := ⟨hm⟩; clear hm
  floop_inv
    (inv := fun (i, ()) mlC =>
      i.toNat ≤ limBv.toNat ∧
      ∃ dstCs : List VkAlgNumModel, dstCs.length = i.toNat ∧
        (∀ x ∈ dstCs, VkAlgNumInArena st x) ∧
        (VkNewtonArrTail dstPtr dstCs dstCap ⋆ VkAlgNumArrayAt srcPtr srcCs ⋆ F) mlC)
    (μ := fun (i, ()) => limBv.toNat - i.toNat)
  · fjump
    have h0 := vk_bivres_words_to_nil_arr (cap := dstCap)
      (fperm% hmH.val : (VkAlgWordSlots dstPtr (4 * dstCap) ⋆ _) ml)
    exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, fperm% h0⟩
  rename_i mlC ihC hCLe dstCs hCLen hCIn hmC
  have hmCH : VkAlgHide _ := ⟨hmC⟩; clear hmC
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hCLt : i.toNat < limBv.toNat := by omega
      have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hSrcI : i.toNat < srcCs.length := by omega
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i), ← hCLen]
      apply vk_wp_copy_snoc hCopy (arrPtr := dstPtr) (xs := dstCs) (cap := dstCap) (by omega)
        (fperm% hmCH.val) (fun mG hmG => by
          rw [vkAlg_bv64_mul32]
          exact (vkAlgNumArrayAt_to_ro hSrcLenLt
            (fperm% hmG : (VkAlgNumArrayAt srcPtr srcCs ⋆ _) mG)).2 i.toNat hSrcI)
      intro mC1 hmC1
      sym =>
        fsteps_nogrp
        · ftactic => rw [hI1]; omega
        · ftactic =>
          exact ⟨by rw [hI1]; omega, dstCs ++ [{ srcCs[i.toNat]'hSrcI with pad := 0 }],
            by rw [List.length_append, List.length_singleton, hCLen, hI1],
            vk_bivres_list_snoc_in_arena hCIn
              (vkAlgNumInArena_zeroPad (n := srcCs[i.toNat]'hSrcI)
                (hSrcIn _ (List.getElem_mem hSrcI))),
            by rw [List.length_append, List.length_singleton]; exact fperm% hmC1⟩
    · ftactic => exact hCont dstCs mlC (by omega) hCIn hmCH.val

private theorem vk_bivres_newton_zero_nxt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr nxtPtr plenBv : BitVec 64} {stN : VkAlgArenaState}
    {F : Mem 64 → Prop} {mlN : Mem 64} {kExit : Expr Val Cont [i64]} {hc : _}
    (hWfN : stN.Wf) (hPlenLe : plenBv.toNat ≤ 32)
    (hmN : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 4 ⋆
            VkAlgWordSlots nxtPtr (4 * 33) ⋆ F) mlN)
    (hCont : ∀ (nxtZ : List VkAlgNumModel) (mlZ : Mem 64),
      nxtZ.length = plenBv.toNat + 1 → (∀ x ∈ nxtZ, VkAlgNumInArena stN x) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 4 ⋆
       VkNewtonArrTail nxtPtr nxtZ 33 ⋆ F) mlZ →
      wp Γ Q X kExit mlZ) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p1 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc) (Arg.var p1.fst) (Arg.var plenBv))
            fun p2 => Expr.jnz (Arg.var p2.fst)
            (eIdx32 (Arg.var nxtPtr) (Arg.var p1.fst) fun p5 =>
             eAdd (Arg.var arenaPtr) (Arg.imm 8) fun p3 => Expr.load i64 (Arg.var p3) fun ldLen =>
             Expr.store (t := i64) (Arg.var ldLen) (Arg.var p5)
               (eIdx32 (Arg.var nxtPtr) (Arg.var p1.fst) fun p7 =>
                eAdd (Arg.var p7) (Arg.imm 8) fun p8 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p8)
                  (eIdx32 (Arg.var nxtPtr) (Arg.var p1.fst) fun p10 =>
                   eAdd (Arg.var p10) (Arg.imm 16) fun p11 =>
                   Expr.store (t := i64) (Arg.imm 0) (Arg.var p11)
                     (eIdx32 (Arg.var nxtPtr) (Arg.var p1.fst) fun p13 =>
                      eAdd (Arg.var p13) (Arg.imm 24) fun p14 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var p14)
                        (eAdd (Arg.var p1.fst) (Arg.imm 1) fun p15 =>
                         Expr.jump Js.fst (Arg.var p15, ()))))))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) mlN := by
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hmNH : VkAlgHide _ := ⟨hmN⟩; clear hmN
  floop_inv
    (inv := fun (i, ()) mlZ =>
      i.toNat ≤ plenBv.toNat + 1 ∧
      ∃ nxtZ : List VkAlgNumModel, nxtZ.length = i.toNat ∧ (∀ x ∈ nxtZ, VkAlgNumInArena stN x) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 4 ⋆
         VkNewtonArrTail nxtPtr nxtZ 33 ⋆ F) mlZ)
    (μ := fun (i, ()) => plenBv.toNat + 1 - i.toNat)
  · fjump
    have h0 := vk_bivres_words_to_nil_arr (cap := 33)
      (fperm% hmNH.val : (VkAlgWordSlots nxtPtr (4 * 33) ⋆ _) mlN)
    exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, fperm% h0⟩
  rename_i mlZ ihZ hZLe nxtZ hZLen hZIn hmZ
  have hmZH : VkAlgHide _ := ⟨hmZ⟩; clear hmZ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hZLeP : i.toNat ≤ plenBv.toNat := by omega
      have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      obtain ⟨_, hmArZ⟩ := vkAlgArenaLimbsAt_open
        (fperm% [VkAlgArenaPrefixAt] hmZH.val :
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stN ⋆ _) mlZ)
      obtain ⟨_, hLdLenZ, _, _⟩ :=
        vkAlg_arena_hdr_loads (fperm% hmArZ : (array64 arenaPtr _ ⋆ _) mlZ)
      obtain ⟨o0, o1, o2, o3, hmZ1⟩ := vk_bivres_store_zero_snoc (arrPtr := nxtPtr) (xs := nxtZ)
        (cap := 33) (off := stN.len) (by omega) (by have := hWfN.1; have := hWfN.2.1; omega)
        (fperm% hmZH.val)
      have hmZ1H : VkAlgHide _ := ⟨hmZ1⟩; clear hmArZ hmZ1
      apply vkAlg_wp_load64 hLdLenZ; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i), ← hZLen]
      apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i), ← hZLen]
      apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i), ← hZLen]
      apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i), ← hZLen]
      apply vkAlg_wp_store64_imm o3
      sym =>
        fsteps_nogrp
        · ftactic => rw [hI1]; omega
        · ftactic =>
          exact ⟨by rw [hI1]; omega, nxtZ ++ [⟨stN.len, 0, 0, 0⟩],
            by rw [List.length_append, List.length_singleton, hZLen, hI1],
            vk_bivres_list_snoc_in_arena hZIn (vk_bivres_zero_in_arena hWfN (Nat.le_refl _)),
            by rw [List.length_append, List.length_singleton]; exact fperm% hmZ1H.val⟩
    · ftactic => exact hCont nxtZ mlZ (by omega) hZIn hmZH.val

private theorem vk_bivres_newton_mulsub_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr accPtr nxtPtr plenBv : BitVec 64}
    {stN : VkAlgArenaState} {t12 : VkAlgNumModel} {accCs nxtS : List VkAlgNumModel}
    {F : Mem 64 → Prop} {mlS : Mem 64} {jExit : Cont [i64]}
    {hc1 hc2 hc3 : _}
    (hWfN : stN.Wf) (hPlenLe : plenBv.toNat ≤ 32)
    (hAccLen : accCs.length = plenBv.toNat) (hNxtLen : nxtS.length = plenBv.toNat + 1)
    (hAccIn : ∀ x ∈ accCs, VkAlgNumInArena stN x) (hNxtIn : ∀ x ∈ nxtS, VkAlgNumInArena stN x)
    (hT12In : VkAlgNumInArena stN t12)
    (hmS : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 4 ⋆
            VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
            VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumArrayAt accPtr accCs ⋆
            VkNewtonArrTail nxtPtr nxtS 33 ⋆ F) mlS)
    (hErr : ∀ (stE : VkAlgArenaState) (nxtE : List VkAlgNumModel) (mE : Mem 64),
      stE.Wf → stN.Extends stE → nxtE.length = plenBv.toNat + 1 →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 4 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumArrayAt accPtr accCs ⋆
       VkNewtonArrTail nxtPtr nxtE 33 ⋆ F) mE →
      Q (5#64, ()) mE)
    (hCont : ∀ (iE : BitVec 64) (stB : VkAlgArenaState) (nxtB : List VkAlgNumModel) (mlB : Mem 64),
      stB.Wf → stN.Extends stB → nxtB.length = plenBv.toNat + 1 →
      (∀ x ∈ nxtB, VkAlgNumInArena stB x) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stB 4 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
       VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumArrayAt accPtr accCs ⋆
       VkNewtonArrTail nxtPtr nxtB 33 ⋆ F) mlB →
      jExit (iE, ()) mlB) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var p.fst) (Arg.var plenBv))
            fun p1 => Expr.jnz (Arg.var p1.fst)
            (eIdx32 (Arg.var accPtr) (Arg.var p.fst) fun p3 =>
             eTmpIdx tmpPtr 12 fun p6 => eTmpIdx tmpPtr 13 fun p9 =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
               (Arg.var arenaPtr, Arg.var p3, Arg.var p6, Arg.var p9, ()) fun rc1 =>
             eChkRc (hc := hc2) rc1.fst
               (eIdx32 (Arg.var nxtPtr) (Arg.var p.fst) fun p13 =>
                eTmpIdx tmpPtr 13 fun p16 => eTmpIdx tmpPtr 14 fun p19 =>
                Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
                  (Arg.var arenaPtr, Arg.var p13, Arg.var p16, Arg.imm 1, Arg.var p19, ())
                  fun rc2 =>
                eChkRc (hc := hc3) rc2.fst
                  (eIdx32 (Arg.var nxtPtr) (Arg.var p.fst) fun p21 =>
                   eTmpIdx tmpPtr 14 fun p24 =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var p21, Arg.var p24, ()) fun _ =>
                   eAdd (Arg.var p.fst) (Arg.imm 1) fun p25 => Expr.jump Js.fst (Arg.var p25, ()))))
            (Expr.jump jExit (Arg.var p.fst, ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) mlS := by
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hmSH : VkAlgHide _ := ⟨hmS⟩; clear hmS
  floop_inv
    (inv := fun (i, ()) mlB =>
      i.toNat ≤ plenBv.toNat ∧
      ∃ (stB : VkAlgArenaState) (nxtB : List VkAlgNumModel),
        stB.Wf ∧ stN.Extends stB ∧ nxtB.length = plenBv.toNat + 1 ∧
        (∀ x ∈ nxtB, VkAlgNumInArena stB x) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stB 4 ⋆
         VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumArrayAt accPtr accCs ⋆
         VkNewtonArrTail nxtPtr nxtB 33 ⋆ F) mlB)
    (μ := fun (i, ()) => plenBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, stN, nxtS, hWfN, vkAlgArenaExtends_refl stN, hNxtLen, hNxtIn,
      hmSH.val⟩
  rename_i mlB ihB hBLe stB nxtB hWfB hExtB hBLen hBIn hmB
  have hmBH : VkAlgHide _ := ⟨hmB⟩; clear hmB
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hBLt : i.toNat < plenBv.toNat := by omega
      have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hAccI : i.toNat < accCs.length := by omega
      have hNxtI : i.toNat < nxtB.length := by omega
      obtain ⟨hAccInB, _⟩ := vkAlgListNumInArena_extends hWfN hWfB hExtB hAccIn
      obtain ⟨hT12InB, _⟩ := vkAlgNumInArena_extends hWfN hWfB hExtB hT12In
      (try dsimp only); rw [hI12, hI13]
      apply vk_bivres_call_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
        (outPtr := tmpPtr + 416#64) (hAccInB _ (List.getElem_mem hAccI)) hT12InB
        (fperm% [VkAlgArenaPrefixAt] hmBH.val) (fun mG hmG => ⟨by
          rw [vkAlg_bv64_mul32]
          exact (vkAlgNumArrayAt_to_ro (by omega)
            (fperm% hmG : (VkAlgNumArrayAt accPtr accCs ⋆ _) mG)).2 i.toNat hAccI,
          vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mG)⟩)
        (fun st1 m1 hWf1 hExt1 hm1 => by
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hm1 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m1)
          exact hErr st1 nxtB m1 hWf1 (vkAlgArenaExtends_trans hExtB hExt1) hBLen
            (by unfold VkAlgArenaPrefixAt; exact fperm% s12))
      intro st1 p1 m1 hWf1 hExt1 hInP1 hm1
      obtain ⟨hBIn1, _⟩ := vkAlgListNumInArena_extends hWfB hWf1 hExt1 hBIn
      sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI13, hI14]
      apply vk_bivres_call_add_chk hAdd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
        (outPtr := tmpPtr + 448#64) (hBIn1 _ (List.getElem_mem hNxtI)) hInP1 (fperm% hm1)
        (fun mG hmG => ⟨by
          rw [vkAlg_bv64_mul32]
          exact (vkAlgNumArrayAt_to_ro (by omega)
            (fperm% hmG : (VkAlgNumArrayAt nxtPtr nxtB ⋆ _) mG)).2 i.toNat hNxtI,
          vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 416#64) p1 ⋆ _) mG)⟩)
        (fun st2 m2 hWf2 hExt2 hm2 => by
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m2)
          have s13 := vkAlgNumAt_to_slot_sep
            (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) p1 ⋆ _) m2)
          exact hErr st2 nxtB m2 hWf2
            (vkAlgArenaExtends_trans hExtB (vkAlgArenaExtends_trans hExt1 hExt2)) hBLen
            (by unfold VkAlgArenaPrefixAt; exact fperm% s13))
      intro st2 p2 m2 hWf2 hExt2 hInP2 hm2
      have hExtB2 := vkAlgArenaExtends_trans hExt1 hExt2
      sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i), hI14]
      apply vk_wp_copy_into_arr hCopy hNxtI
        (fperm% [VkAlgArenaPrefixAt] hm2 : (VkAlgNumArrayAt nxtPtr nxtB ⋆ _) m2)
        (fun mG hmG => vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 448#64) p2 ⋆ _) mG))
      intro m3 hm3
      have s13 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 416#64) p1 ⋆ _) m3)
      have s14 := vkAlgNumAt_to_slot_sep (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) p2 ⋆ _) m3)
      obtain ⟨hBIn2, _⟩ := vkAlgListNumInArena_extends hWfB hWf2 hExtB2 hBIn
      sym =>
        fsteps_nogrp
        · ftactic => rw [hI1]; omega
        · ftactic =>
          exact ⟨by rw [hI1]; omega, st2, nxtB.set i.toNat { p2 with pad := 0 }, hWf2,
            vkAlgArenaExtends_trans hExtB hExtB2, by simp [hBLen],
            vk_bivres_list_set_in_arena hBIn2 (vkAlgNumInArena_zeroPad hInP2),
            by unfold VkAlgArenaPrefixAt; simp only [List.length_set]; exact fperm% s14⟩
    · ftactic =>
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmBH.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mlB)
      exact hCont i stB nxtB mlB hWfB hExtB hBLen hBIn (fperm% s12)

private theorem vk_bivres_newton_trim_copy_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr plenBv : BitVec 64}
    {deg outCap : Nat} {stH : VkAlgArenaState} {ysF accCs : List VkAlgNumModel}
    {mR mlH : Mem 64} {R : Mem 64 → Prop} {hc1 hc2 hc3 : _}
    (hRm : R mR) (hYLenF : ysF.length = deg + 1) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hPlenLeCap : plenBv.toNat ≤ outCap) (hAccLen : accCs.length = plenBv.toNat)
    (hAccIn : ∀ x ∈ accCs, VkAlgNumInArena stH x)
    (hmH : VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stH
      (VkAlgNumSlot (tmpPtr + 384#64)) ysF accCs
      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33)) mR mlH)
    (hQOk : ∀ (outCs : List VkAlgNumModel) (m' : Mem 64),
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stH 16 ⋆
       VkAlgWordSlots yPtr (4 * (deg + 1)) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap stH outCs ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pl =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.group (sig := [[i64]])
                (fun Js2 => Blocks.cons (fun i =>
                  Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc3) (Arg.var i.fst)
                    (Arg.var pl.fst)) fun c => Expr.jnz (Arg.var c.fst)
                    (Expr.load i64 (Arg.var outPtr) fun ldC =>
                     eIdx32 (Arg.var ldC) (Arg.var i.fst) fun p2 =>
                     eIdx32 (Arg.var (numsPtr + BitVec.ofNat 64 (32 * 1104))) (Arg.var i.fst)
                       fun p4 =>
                     Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                       (Arg.var p2, Arg.var p4, ()) fun _ =>
                     eAdd (Arg.var i.fst) (Arg.imm 1) fun p5 => Expr.jump Js2.fst (Arg.var p5, ()))
                    (eAdd (Arg.var outPtr) (Arg.imm 8) fun p6 =>
                     Expr.store (t := i64) (Arg.var pl.fst) (Arg.var p6)
                       (Expr.ret (Arg.imm 1, ())))) Blocks.nil)
                (fun Js2 => Expr.jump Js2.fst (Arg.imm 0, ()))) Blocks.nil)
            (fun Js1 =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var pl.fst) (Arg.imm 0))
                fun c1 => Expr.jnz (Arg.var c1.fst)
                (Expr.let_ (op2 (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1)) fun pm1 =>
                 eIdx32 (Arg.var (numsPtr + BitVec.ofNat 64 (32 * 1104))) (Arg.var pm1.fst)
                   fun p2 =>
                 eAdd (Arg.var p2) (Arg.imm 8) fun p3 => Expr.load i64 (Arg.var p3) fun ldLen =>
                 Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var ldLen) (Arg.imm 0))
                   fun c2 => Expr.jnz (Arg.var c2.fst)
                   (Expr.let_ (op2 (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1)) fun pm2 =>
                    Expr.jump Js.fst (Arg.var pm2.fst, ()))
                   (Expr.jump Js1.fst ()))
                (Expr.jump Js1.fst ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var plenBv, ()))) mlH := by
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hCap33 : outCap ≤ 33 := hMaxP ▸ hOutCapLe
  have hPlenLe33 : plenBv.toNat ≤ 33 := by omega
  have hmHH : VkAlgHide _ := ⟨hmH⟩; clear hmH
  floop_inv
    (inv := fun (pl, ()) mlT => mlH = mlT ∧ pl.toNat ≤ accCs.length)
    (μ := fun (pl, ()) => pl.toNat)
  · fjump; exact ⟨rfl, by omega⟩
  rename_i ihT hPlLe
  apply wp_join_group (ts := []) (P := fun () mF =>
    mlH = mF ∧ (∀ _hp : 0 < pl.toNat, 0 < (accCs[pl.toNat - 1]'(by omega)).len))
  · rintro _Jt ⟨⟩ _ ⟨rfl, hTopAcc⟩
    have hPlLeCap : pl.toNat ≤ outCap := by omega
    obtain ⟨mB, mRestB, huB, hdjB, ⟨_, olB, opB, hOutB⟩, hRestB⟩ := sep_iff.mp
      (fperm% hmHH.val : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) mlH)
    have hmOpen : (array64 outPtr [outCPtr, olB, BitVec.ofNat 64 outCap, opB] ⋆
        VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) mlH :=
      fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutB, hRestB⟩)
    have hmOpenH : VkAlgHide _ := ⟨hmOpen⟩; clear hmOpen hOutB hRestB
    sym => fsteps_nogrp; ftactic =>
    floop_inv
      (inv := fun (i, ()) mlO =>
        i.toNat ≤ pl.toNat ∧
        ∃ outCs : List VkAlgNumModel, outCs.length = i.toNat ∧
          (∀ x ∈ outCs, VkAlgNumInArena stH x) ∧
          (∀ j (hj : j < outCs.length) (hjA : j < accCs.length),
            (outCs[j]'hj).len = (accCs[j]'hjA).len) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stH 4 ⋆
           VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆ VkAlgNumSlot (tmpPtr + 384#64) ⋆
           VkAlgNumSlot (tmpPtr + 416#64) ⋆ VkAlgNumSlot (tmpPtr + 448#64) ⋆
           VkAlgNumSlot (tmpPtr + 480#64) ⋆ VkAlgNumArrayAt yPtr ysF ⋆
           array64 outPtr [outCPtr, olB, BitVec.ofNat 64 outCap, opB] ⋆
           VkNewtonArrTail outCPtr outCs outCap ⋆
           VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1104)) accCs 33 ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ Eq mR) mlO)
      (μ := fun (i, ()) => pl.toNat - i.toNat)
    · fjump
      have hO0 := vk_bivres_words_to_nil_arr (cap := outCap)
        (fperm% hmOpenH.val : (VkAlgWordSlots outCPtr (4 * outCap) ⋆ _) mlH)
      exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, fun _ h _ => by simp at h, fperm% hO0⟩
    rename_i mlO ihO hOLe outCs hOLen hOIn hOLenEq hmO
    have hmOH : VkAlgHide _ := ⟨hmO⟩; clear hmO
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hOLt : i.toNat < pl.toNat := by omega
        have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
        have hAccI : i.toNat < accCs.length := by omega
        have hLdOC : loadVal mlO i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp)
            (fperm% hmOH.val : (array64 outPtr _ ⋆ _) mlO)
        apply vkAlg_wp_load64 hLdOC; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_mul32 (i := i), ← hOLen]
        apply vk_wp_copy_snoc hCopy (arrPtr := outCPtr) (xs := outCs) (cap := outCap) (by omega)
          (fperm% hmOH.val) (fun mG hmG => by
            rw [vkAlg_bv64_mul32]
            exact (vkAlgNumArrayAt_to_ro (by omega)
              (fperm% hmG : (VkAlgNumArrayAt _ accCs ⋆ _) mG)).2 i.toNat hAccI)
        intro mO1 hmO1
        sym =>
          fsteps_nogrp
          · ftactic => rw [hI1]; omega
          · ftactic =>
            refine ⟨by rw [hI1]; omega, outCs ++ [{ accCs[i.toNat]'hAccI with pad := 0 }],
              by rw [List.length_append, List.length_singleton, hOLen, hI1],
              vk_bivres_list_snoc_in_arena hOIn
                (vkAlgNumInArena_zeroPad (n := accCs[i.toNat]'hAccI)
                  (hAccIn _ (List.getElem_mem hAccI))),
              fun j hj hjA => ?_,
              by rw [List.length_append, List.length_singleton]; exact fperm% hmO1⟩
            by_cases hjl : j < outCs.length
            · rw [List.getElem_append_left hjl]; exact hOLenEq j hjl hjA
            · have hjE : j = outCs.length := by simp at hj; omega
              subst hjE
              have hEqEl : (outCs ++ [{ accCs[i.toNat]'hAccI with pad := 0 }])[outCs.length]'hj =
                  { accCs[i.toNat]'hAccI with pad := 0 } := by simp
              rw [hEqEl]; dsimp only; simp only [hOLen]
      ftactic =>
      have hOFull : outCs.length = pl.toNat := by omega
      have hPlBv : pl = BitVec.ofNat 64 outCs.length :=
        BitVec.eq_of_toNat_eq (by rw [hOFull, vkAlg_bv64_ofNat_toNat (by omega)])
      obtain ⟨okLenO, hmLenO⟩ := store_array64 (BitVec.ofNat 64 outCs.length) (i := 1) (by simp)
        (fperm% hmOH.val : (array64 outPtr _ ⋆ _) mlO)
      simp only [List.set_cons_succ, List.set_cons_zero] at hmLenO
      rw [hPlBv]; apply vkAlg_wp_store64 okLenO
      exact hQOk outCs _ (vk_bivres_newton_ok_pack hRm hYLenF (by omega) hOutCapLe (by omega) hOIn
        (fun hp => by
          rw [hOLenEq (outCs.length - 1) (by omega) (by omega)]
          simpa [hOFull] using hTopAcc (by omega))
        (fperm% hmLenO))
  intro Jt hJt
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hPlPos : 0 < pl.toNat := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
      have hPm1 : (pl - 1).toNat = pl.toNat - 1 := vkAlg_bv64_sub1_toNat hPlPos
      have hRoEl := (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmHH.val : (VkAlgNumArrayAt _ accCs ⋆ _) mlH)).2 (pl.toNat - 1) (by omega)
      have hLdEl : loadVal mlH i64
          (numsPtr + BitVec.ofNat 64 (32 * 1104) + (pl - 1) * (32 : BitVec 64) + 8#64) =
          some (BitVec.ofNat 64 (accCs[pl.toNat - 1]'(by omega)).len) := by
        rw [vkAlg_bv64_mul32, hPm1]; exact hRoEl.2.2.2.2.2.1
      apply vkAlg_wp_load64 hLdEl; sym =>
        fsteps_nogrp
        · ftactic => rw [hPm1]; omega
        · ftactic => exact ⟨rfl, by rw [hPm1]; omega⟩
        · ftactic =>
          exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
    · ftactic =>
      have : (0 : BitVec 64).toNat = 0 := rfl
      exact ⟨rfl, fun hp => by omega⟩

private theorem vk_bivres_newton_diff_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr degBv : BitVec 64}
    {outCap : Nat} {st : VkAlgArenaState} {ys : List VkAlgNumModel}
    {mR m : Mem 64} {R : Mem 64 → Prop} {kExit : Expr Val Cont [i64]} {hc1 hc2 hc3 : _}
    (hRm : R mR) (hDegLe : degBv.toNat ≤ vkAlgMaxDeg) (hYLen : ys.length = degBv.toNat + 1)
    (hWf : st.Wf) (hYsIn : ∀ x ∈ ys, VkAlgNumInArena st x)
    (hm : VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap st
      (VkAlgNumSlot (tmpPtr + 384#64)) ys mR m)
    (hQErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      Q (5#64, ()) m')
    (hCont : ∀ (stK : VkAlgArenaState) (ysK : List VkAlgNumModel) (ml : Mem 64),
      stK.Wf → st.Extends stK → ysK.length = degBv.toNat + 1 →
      (∀ x ∈ ysK, VkAlgNumInArena stK x) →
      VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stK
        (VkAlgNumSlot (tmpPtr + 384#64)) ysK mR ml →
      wp Γ Q X kExit ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun JsK => Blocks.cons (fun pk =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.var degBv))
            fun c1 => Expr.jnz (Arg.var c1.fst)
            (Expr.group (sig := [[i64]])
              (fun JsJ => Blocks.cons (fun pj =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool hc2) (Arg.var pj.fst)
                  (Arg.var pk.fst)) fun c2 => Expr.jnz (Arg.var c2.fst)
                  (eIdx32 (Arg.var yPtr) (Arg.var pj.fst) fun pY1 =>
                   Expr.let_ (op2 (OpCode.sub i64) (Arg.var pj.fst) (Arg.imm 1)) fun jm1 =>
                   eIdx32 (Arg.var yPtr) (Arg.var jm1.fst) fun pY2 =>
                   eTmpIdx tmpPtr 12 fun pT12 =>
                   Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
                     (Arg.var arenaPtr, Arg.var pY1, Arg.var pY2, Arg.imm 1, Arg.var pT12, ())
                     fun rc => eChkRc (hc := hc3) rc.fst
                     (eIdx32 (Arg.var yPtr) (Arg.var pj.fst) fun pY3 =>
                      eTmpIdx tmpPtr 12 fun pT12b =>
                      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                        (Arg.var pY3, Arg.var pT12b, ()) fun _ =>
                      Expr.let_ (op2 (OpCode.sub i64) (Arg.var pj.fst) (Arg.imm 1)) fun jm2 =>
                      Expr.jump JsJ.fst (Arg.var jm2.fst, ())))
                  (eAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 => Expr.jump JsK.fst (Arg.var k1, ())))
                Blocks.nil)
              (fun JsJ => Expr.jump JsJ.fst (Arg.var degBv, ())))
            kExit) Blocks.nil)
        (fun JsK => Expr.jump JsK.fst (Arg.imm 1, ()))) m := by
  have hMaxD : vkAlgMaxDeg = 32 := rfl
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hmH : VkAlgHide _ := ⟨hm⟩; clear hm
  floop_inv
    (inv := fun (k, ()) ml =>
      1 ≤ k.toNat ∧ k.toNat ≤ degBv.toNat + 1 ∧
      ∃ (stK : VkAlgArenaState) (ysK : List VkAlgNumModel),
        stK.Wf ∧ st.Extends stK ∧ ysK.length = degBv.toNat + 1 ∧
        (∀ x ∈ ysK, VkAlgNumInArena stK x) ∧
        VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stK
          (VkAlgNumSlot (tmpPtr + 384#64)) ysK mR ml)
    (μ := fun (k, ()) => degBv.toNat + 1 - k.toNat)
  · fjump
    exact ⟨by decide, by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
      st, ys, hWf, vkAlgArenaExtends_refl st, hYLen, hYsIn, hmH.val⟩
  rename_i ml ihK hKGe hKLe stK ysK hWfK hExtK hYLenK hYInK hmK
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLeD : k.toNat ≤ degBv.toNat := by omega
      have hK1Nat : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      floop_inv
        (inv := fun (j, ()) mlJ =>
          k.toNat - 1 ≤ j.toNat ∧ j.toNat ≤ degBv.toNat ∧
          ∃ (stJ : VkAlgArenaState) (ysJ : List VkAlgNumModel),
            stJ.Wf ∧ stK.Extends stJ ∧ ysJ.length = degBv.toNat + 1 ∧
            (∀ x ∈ ysJ, VkAlgNumInArena stJ x) ∧
            VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stJ
              (VkAlgNumSlot (tmpPtr + 384#64)) ysJ mR mlJ)
        (μ := fun (j, ()) => j.toNat)
      · fjump; exact ⟨by omega, Nat.le_refl _, stK, ysK, hWfK, vkAlgArenaExtends_refl stK,
          hYLenK, hYInK, hmKH.val⟩
      rename_i mlJ ihJ hJGe hJLe stJ ysJ hWfJ hExtJ hYLenJ hYInJ hmJ
      have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hJK : k.toNat ≤ j.toNat := by omega
          have hJm1 : (j - 1).toNat = j.toNat - 1 := vkAlg_bv64_sub1_toNat (by omega)
          have hJLt : j.toNat < ysJ.length := by omega
          have hJm1Lt : j.toNat - 1 < ysJ.length := by omega
          have hExt0J := vkAlgArenaExtends_trans hExtK hExtJ
          (try dsimp only); rw [hI12]
          apply vk_bivres_call_add_chk hAdd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outPtr := tmpPtr + 384#64) (hYInJ _ (List.getElem_mem hJLt))
            (hYInJ _ (List.getElem_mem hJm1Lt)) (fperm% [VkAlgArenaPrefixAt] hmJH.val)
            (fun mF hmF => ⟨by
              rw [vkAlg_bv64_mul32]
              exact (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmF : (VkAlgNumArrayAt yPtr ysJ ⋆ _) mF)).2 j.toNat hJLt, by
              rw [vkAlg_bv64_mul32, hJm1]
              exact (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmF : (VkAlgNumArrayAt yPtr ysJ ⋆ _) mF)).2 (j.toNat - 1) hJm1Lt⟩)
            (fun st1 m1 hWf1 hExt1 hm1 => hQErr st1 m1 hWf1 (vkAlgArenaExtends_trans hExt0J hExt1)
              (vk_bivres_newton_err_base hRm hYLenJ (fperm% [VkAlgArenaPrefixAt] hm1)))
          intro st1 d1 m1 hWf1 hExt1 hInD1 hm1
          obtain ⟨hYIn1, _⟩ := vkAlgListNumInArena_extends hWfJ hWf1 hExt1 hYInJ
          sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI12, vkAlg_bv64_mul32 (i := j)]
          apply vk_wp_copy_into_arr hCopy hJLt
            (fperm% [VkAlgArenaPrefixAt] hm1 : (VkAlgNumArrayAt yPtr ysJ ⋆ _) m1)
            (fun mF hmF => vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) d1 ⋆ _) mF))
          intro m2 hm2
          have hm2S := vkAlgNumAt_to_slot_sep
            (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) d1 ⋆ _) m2)
          sym =>
            fsteps_nogrp
            · ftactic => rw [hJm1]; omega
            · ftactic =>
              exact ⟨by rw [hJm1]; omega, by rw [hJm1]; omega, st1,
                ysJ.set j.toNat { d1 with pad := 0 }, hWf1, vkAlgArenaExtends_trans hExtJ hExt1,
                by simp [hYLenJ],
                vk_bivres_list_set_in_arena hYIn1 (vkAlgNumInArena_zeroPad hInD1),
                by unfold VkAlgArenaPrefixAt; exact fperm% hm2S⟩
        · ftactic => rw [hK1Nat]; omega
        · ftactic =>
          exact ⟨by rw [hK1Nat]; omega, by rw [hK1Nat]; omega, stJ, ysJ, hWfJ,
            vkAlgArenaExtends_trans hExtK hExtJ, hYLenJ, hYInJ, hmJH.val⟩
    · ftactic => exact hCont stK ysK ml hWfK hExtK hYLenK hYInK hmKH.val

private theorem vk_bivres_newton_fact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr degBv : BitVec 64}
    {outCap : Nat} {stK : VkAlgArenaState} {fact0 : VkAlgNumModel} {ysK : List VkAlgNumModel}
    {mR ml0 : Mem 64} {R : Mem 64 → Prop} {kExit : Expr Val Cont [i64]} {hc1 hc2 hc3 hc4 : _}
    (hRm : R mR) (hDegLe : degBv.toNat ≤ vkAlgMaxDeg) (hYLenK : ysK.length = degBv.toNat + 1)
    (hWfK : stK.Wf) (hFactIn0 : VkAlgNumInArena stK fact0)
    (hYInK : ∀ x ∈ ysK, VkAlgNumInArena stK x)
    (hm0 : VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stK
      (VkAlgNumAt (tmpPtr + 384#64) fact0) ysK mR ml0)
    (hQErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → stK.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      Q (rc, ()) m')
    (hCont : ∀ (stF : VkAlgArenaState) (ysF : List VkAlgNumModel) (mlF : Mem 64),
      stF.Wf → stK.Extends stF → ysF.length = degBv.toNat + 1 →
      (∀ x ∈ ysF, VkAlgNumInArena stF x) →
      VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stF
        (VkAlgNumSlot (tmpPtr + 384#64)) ysF mR mlF →
      wp Γ Q X kExit mlF) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pk =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.var degBv))
            fun c1 => Expr.jnz (Arg.var c1.fst)
            (eAdd (Arg.var arenaPtr) (Arg.imm 8) fun p8 => Expr.load i64 (Arg.var p8) fun b2 =>
             eAdd (Arg.var arenaPtr) (Arg.imm 16) fun p16 => Expr.load i64 (Arg.var p16) fun cap =>
             Expr.let_ (op2 (OpCode.sub i64) (Arg.var cap) (Arg.var b2)) fun rem =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.imm 1) (Arg.var rem.fst))
               fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 5, ()))
               (Expr.load i64 (Arg.var arenaPtr) fun lp =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.var b2) (Arg.imm 8)) fun off =>
                eAdd (Arg.var lp) (Arg.var off.fst) fun lp2 =>
                Expr.store (t := i64) (Arg.var pk.fst) (Arg.var lp2)
                  (eAdd (Arg.var b2) (Arg.imm 1) fun b2p =>
                   eAdd (Arg.var arenaPtr) (Arg.imm 8) fun p8b =>
                   Expr.store (t := i64) (Arg.var b2p) (Arg.var p8b)
                     (eTmpIdx tmpPtr 13 fun t13a =>
                       Expr.store (t := i64) (Arg.var b2) (Arg.var t13a)
                        (eTmpIdx tmpPtr 13 fun t13b => eAdd (Arg.var t13b) (Arg.imm 8) fun t13b8 =>
                         Expr.store (t := i64) (Arg.imm 1) (Arg.var t13b8)
                           (eTmpIdx tmpPtr 13 fun t13c =>
                            eAdd (Arg.var t13c) (Arg.imm 16) fun t13c16 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var t13c16)
                              (eTmpIdx tmpPtr 13 fun t13d =>
                               eAdd (Arg.var t13d) (Arg.imm 24) fun t13d24 =>
                               Expr.store (t := i64) (Arg.imm 0) (Arg.var t13d24)
                                 (eTmpIdx tmpPtr 12 fun p12 => eTmpIdx tmpPtr 13 fun p13 =>
                                  eTmpIdx tmpPtr 14 fun p14 =>
                                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                    "brep_vkalg_bi_mul"
                                    (Arg.var arenaPtr, Arg.var p12, Arg.var p13, Arg.var p14, ())
                                    fun rc1 => eChkRc (hc := hc3) rc1.fst
                                    (eTmpIdx tmpPtr 12 fun p12b => eTmpIdx tmpPtr 14 fun p14b =>
                                     Expr.call (as := [i64, i64]) (bs := [i64])
                                       "brep_vkalg_copy_num"
                                       (Arg.var p12b, Arg.var p14b, ()) fun _ =>
                                     eIdx32 (Arg.var yPtr) (Arg.var pk.fst) fun pYk =>
                                     eTmpIdx tmpPtr 12 fun p12c => eTmpIdx tmpPtr 14 fun p14c =>
                                     Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                       "brep_vkalg_bi_div_exact"
                                       (Arg.var arenaPtr, Arg.var pYk, Arg.var p12c,
                                        Arg.var p14c, ())
                                       fun rc2 => eChkRc (hc := hc4) rc2.fst
                                       (eIdx32 (Arg.var yPtr) (Arg.var pk.fst) fun pYk2 =>
                                        eTmpIdx tmpPtr 14 fun p14d =>
                                        Expr.call (as := [i64, i64]) (bs := [i64])
                                          "brep_vkalg_copy_num"
                                          (Arg.var pYk2, Arg.var p14d, ()) fun _ =>
                                       eAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                                       Expr.jump Js.fst (Arg.var k1, ())))))))))))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 1, ()))) ml0 := by
  have hMaxD : vkAlgMaxDeg = 32 := rfl
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (k, ()) mlF =>
      1 ≤ k.toNat ∧ k.toNat ≤ degBv.toNat + 1 ∧
      ∃ (stF : VkAlgArenaState) (factF : VkAlgNumModel) (ysF : List VkAlgNumModel),
        stF.Wf ∧ stK.Extends stF ∧ ysF.length = degBv.toNat + 1 ∧
        VkAlgNumInArena stF factF ∧ (∀ x ∈ ysF, VkAlgNumInArena stF x) ∧
        VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stF
          (VkAlgNumAt (tmpPtr + 384#64) factF) ysF mR mlF)
    (μ := fun (k, ()) => degBv.toNat + 1 - k.toNat)
  · fjump
    exact ⟨by decide, by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
      stK, fact0, ysK, hWfK, vkAlgArenaExtends_refl stK, hYLenK, hFactIn0, hYInK, hm0H.val⟩
  rename_i mlF ihF hKFGe hKFLe stF factF ysF hWfF hExtF hYLenF hFactIn hYInF hmF
  have hmFH : VkAlgHide _ := ⟨hmF⟩; clear hmF
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKFLeD : k.toNat ≤ degBv.toNat := by omega
      have hKF1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hKFLt : k.toNat < ysF.length := by omega
      obtain ⟨_, hmArF⟩ := vkAlgArenaLimbsAt_open
        (fperm% [VkAlgArenaPrefixAt] hmFH.val :
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stF ⋆ _) mlF)
      obtain ⟨hLdLPF, hLdLenF, hLdCapF, _⟩ :=
        vkAlg_arena_hdr_loads (fperm% hmArF : (array64 arenaPtr _ ⋆ _) mlF)
      clear hmArF
      apply vkAlg_wp_load64 hLdLenF; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdCapF; sym =>
        fsteps_nogrp
        · ftactic =>
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hmFH.val : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) mlF)
          exact hQErr 5#64 stF mlF vkAlg_statusOk_5 (by decide) hWfF hExtF
            (vk_bivres_newton_err_base hRm hYLenF (fperm% s12))
        ftactic =>
        have hFitF := vkAlg_bv64_fit_of_not_ult hWfF (need := 1) (by decide) (by assumption)
        obtain ⟨hWf1, hExt1, hInK1, hAdd1, okL1, okLen1, ot0, ot1, ot2, ot3, hmT13⟩ :=
          vk_bivres_store_u1_slot hWfF hFitF (v := k.toNat) (by omega) (by omega)
            (fperm% [VkAlgArenaPrefixAt] hmFH.val :
              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stF ⋆
               VkAlgNumSlot (tmpPtr + 416#64) ⋆ _) mlF)
        have hKEq : k = BitVec.ofNat 64 k.toNat :=
          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
        have hmT13H : VkAlgHide _ := ⟨hmT13⟩; clear hmT13
        apply vkAlg_wp_load64 hLdLPF; sym => fsteps_nogrp; ftactic =>
        rw [hKEq]; apply vkAlg_wp_store64 okL1; sym => fsteps_nogrp; ftactic =>
        rw [hAdd1]; apply vkAlg_wp_store64 okLen1; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64 ot0; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64_imm ot1; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64_imm ot2; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64_imm ot3; sym => fsteps_nogrp; ftactic =>
        obtain ⟨hFactIn1, _⟩ := vkAlgNumInArena_extends hWfF hWf1 hExt1 hFactIn
        (try dsimp only); rw [hI12, hI13, hI14]
        apply vk_bivres_call_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outPtr := tmpPtr + 448#64) hFactIn1 hInK1 (fperm% hmT13H.val) (fun mG hmG =>
            ⟨vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) mG),
             vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) mG)⟩)
          (fun st2 m2 hWf2 hExt2 hm2 => by
            have s12 := vkAlgNumAt_to_slot_sep
              (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) m2)
            have s13 := vkAlgNumAt_to_slot_sep
              (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m2)
            exact hQErr 5#64 st2 m2 vkAlg_statusOk_5 (by decide) hWf2
              (vkAlgArenaExtends_trans hExtF (vkAlgArenaExtends_trans hExt1 hExt2))
              (vk_bivres_newton_err_base hRm hYLenF (fperm% [VkAlgArenaPrefixAt] s13)))
        intro st2 p2 m2 hWf2 hExt2 hInP2 hm2
        have hExtF2 := vkAlgArenaExtends_trans hExt1 hExt2
        have s12 := vkAlgNumAt_to_slot_sep
          (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) m2)
        have s13 := vkAlgNumAt_to_slot_sep
          (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m2)
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI12, hI14]
        apply wp_call_of_spec; apply hCopy
        dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
        refine ⟨p2, _, fperm% s13, fun mG hmG => vkAlgNumAt_to_ro
          (fperm% hmG : (VkAlgNumAt (tmpPtr + 448#64) p2 ⋆ _) mG), ?_⟩
        intro m3 hm3
        have s14 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 448#64) p2 ⋆ _) m3)
        obtain ⟨hYIn2, _⟩ := vkAlgListNumInArena_extends hWfF hWf2 hExtF2 hYInF
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI12, hI14]
        apply vk_bivres_call_div_chk hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outPtr := tmpPtr + 448#64) (hYIn2 _ (List.getElem_mem hKFLt))
          (vkAlgNumInArena_zeroPad hInP2) (fperm% [VkAlgArenaPrefixAt] s14) (fun mG hmG =>
            ⟨by rw [vkAlg_bv64_mul32, vkAlg_bv64_ofNat_toNat (by omega)]
                exact (vkAlgNumArrayAt_to_ro (by omega)
                  (fperm% hmG : (VkAlgNumArrayAt yPtr ysF ⋆ _) mG)).2 k.toNat hKFLt,
             vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 384#64) _ ⋆ _) mG)⟩)
          (fun rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hm4 => by
            have s12 := vkAlgNumAt_to_slot_sep
              (fperm% hm4 : (VkAlgNumAt (tmpPtr + 384#64) _ ⋆ _) m4)
            exact hQErr rc4 st4 m4 hRc4 hNe4 hWf4
              (vkAlgArenaExtends_trans hExtF (vkAlgArenaExtends_trans hExtF2 hExt4))
              (vk_bivres_newton_err_base hRm hYLenF (fperm% s12)))
        intro st4 q4 m4 hWf4 hExt4 hInQ4 hm4
        have hExtF4 := vkAlgArenaExtends_trans hExtF2 hExt4
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [hI14, vkAlg_bv64_mul32 (i := BitVec.ofNat 64 k.toNat),
          vkAlg_bv64_ofNat_toNat (by omega)]
        apply vk_wp_copy_into_arr hCopy hKFLt (fperm% hm4 : (VkAlgNumArrayAt yPtr ysF ⋆ _) m4)
          (fun mG hmG => vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 448#64) q4 ⋆ _) mG))
        intro m5 hm5
        have s14 := vkAlgNumAt_to_slot_sep (fperm% hm5 : (VkAlgNumAt (tmpPtr + 448#64) q4 ⋆ _) m5)
        obtain ⟨hYIn4, _⟩ := vkAlgListNumInArena_extends hWfF hWf4 hExtF4 hYInF
        obtain ⟨hP24, _⟩ := vkAlgNumInArena_extends hWf2 hWf4 hExt4 (vkAlgNumInArena_zeroPad hInP2)
        sym =>
          fsteps_nogrp
          · ftactic => rw [← hKEq, hKF1]; omega
          · ftactic =>
            rw [← hKEq]
            exact ⟨by rw [hKF1]; omega, by rw [hKF1]; omega, st4, { p2 with pad := 0 },
              ysF.set k.toNat { q4 with pad := 0 }, hWf4, vkAlgArenaExtends_trans hExtF hExtF4,
              by simp [hYLenF], hP24,
              vk_bivres_list_set_in_arena hYIn4 (vkAlgNumInArena_zeroPad hInQ4), fperm% s14⟩
    · ftactic =>
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmFH.val : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) mlF)
      exact hCont stF ysF mlF hWfF hExtF hYLenF hYInF (fperm% s12)

public theorem brep_vkalg_newton_interp_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec) :
    ∀ xs m Q X, brepVkAlgNewtonInterpSpec xs m Q X →
      Func.wp Γ brep_vkalg_newton_interp.body xs m Q X := by
  dsimp [brep_vkalg_newton_interp]
  rintro ⟨arenaPtr, yPtr, degBv, x0Bv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
     nCap, pCap, bCap, rCap, outCap, st, ys, R, hDegLe, hX0Lt, hYLen, hYsIn, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgNumArrayAt yPtr ys ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgNumArrayAt yPtr ys ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hScrR := hRoR mR hRm
  have hP40 := vk_bivres_p16_open4 (fperm% hmEq0)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp0⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  obtain ⟨mB0, mRest0, huB0, hdjB0, ⟨hOutCapLe, oldOutLen, outPad, hOutSep0⟩, hRest0⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hLdOCap : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
    have hA : (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
        (VkAlgWordSlots outCPtr (4 * outCap) ⋆ _)) m :=
      fperm% (sep_iff.mpr ⟨mB0, mRest0, huB0, hdjB0, hOutSep0, hRest0⟩)
    simpa using loadVal_array64 (i := 2) (by simp) hA
  have hMaxD : vkAlgMaxDeg = 32 := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hI1104 := vkAlg_bv64_idx32_k (k := 1104#64) (c := BitVec.ofNat 64 (32 * 1104))
  have hI1137 := vkAlg_bv64_idx32_k (k := 1137#64) (c := BitVec.ofNat 64 (32 * 1137))
  have hP40H : VkAlgHide _ := ⟨hP40⟩
  have hRet5_0 : Q (5#64, ()) m :=
    hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st) (fun h => absurd h (by decide))
      (fun _ => vk_bivres_newton_err_base hRm hYLen (fperm% hP40H.val))
  clear hmAr0 hP40 hmEq0 hm0 hOutSep0 hRest0
  unfold Func.wp brep_vkalg_newton_interp_body
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOCap; sym =>
    fsteps_nogrp
    · ftactic => exact hRet5_0
    ftactic =>
    have hDeg1LeCap : degBv.toNat + 1 ≤ outCap := by
      have hD1 : (degBv + 1).toNat = degBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hOC := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      have hNLt : ¬ (BitVec.ofNat 64 outCap).toNat < (degBv + 1).toNat := by
        have : ¬ outCap % 2 ^ 64 < (degBv.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 := by assumption
        rw [BitVec.toNat_ofNat, BitVec.toNat_add]; exact this
      rw [hOC, hD1] at hNLt; omega
    apply vkAlg_wp_load64 hLdTmp0; sym => fsteps_nogrp; ftactic =>
    apply vk_bivres_newton_diff_wp hCopy hAdd hRm hDegLe hYLen hWf hYsIn (fperm% hP40H.val)
      (fun stE mE hWfE hExtE hmE => hQ 5#64 stE mE vkAlg_statusOk_5 hWfE hExtE
        (fun h => absurd h (by decide)) (fun _ => hmE))
    intro stK ysK ml hWfK hExtK hYLenK hYInK hmK
    unfold VkNewtonBase at hmK
    have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
    obtain ⟨_, hmArK⟩ := vkAlgArenaLimbsAt_open
      (fperm% [VkAlgArenaPrefixAt] hmKH.val :
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stK ⋆ _) ml)
    obtain ⟨hLdLPK, hLdLenK, hLdCapK, _⟩ :=
      vkAlg_arena_hdr_loads (fperm% hmArK : (array64 arenaPtr _ ⋆ _) ml)
    clear hmArK
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLenK; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdCapK; sym =>
      fsteps_nogrp
      · ftactic =>
        exact hQ 5#64 stK ml vkAlg_statusOk_5 hWfK hExtK (fun h => absurd h (by decide))
          (fun _ => vk_bivres_newton_err_base hRm hYLenK hmKH.val)
      ftactic =>
      have hFit := vkAlg_bv64_fit_of_not_ult hWfK (need := 1) (by decide) (by assumption)
      obtain ⟨hWfF0, hExtF0, hInF0, hAddF0, okL, okLen, ot0, ot1, ot2, ot3, hmF0⟩ :=
        vk_bivres_store_u1_slot hWfK hFit (v := 1) (by decide) (by decide)
          (fperm% [VkAlgArenaPrefixAt] hmKH.val :
            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stK ⋆
             VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) ml)
      have hmF0H : VkAlgHide _ := ⟨hmF0⟩; clear hmF0
      apply vkAlg_wp_load64 hLdLPK; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
      rw [hAddF0]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64 ot0; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot1; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot2; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot3
      obtain ⟨hYInF0, _⟩ := vkAlgListNumInArena_extends hWfK hWfF0 hExtF0 hYInK
      have hExt0F0 := vkAlgArenaExtends_trans hExtK hExtF0
      apply vk_bivres_newton_fact_wp hCopy hMul hDiv hRm hDegLe hYLenK hWfF0 hInF0 hYInF0
        (by unfold VkNewtonBase VkAlgArenaPrefixAt; exact fperm% hmF0H.val)
        (fun rc stE mE hRc hNe hWfE hExtE hmE => hQ rc stE mE hRc hWfE
          (vkAlgArenaExtends_trans hExt0F0 hExtE) (fun h => absurd h hNe) (fun _ => hmE))
      intro stF ysF mlF hWfF hExtF0F hYLenF hYInF hmF
      have hExtF := vkAlgArenaExtends_trans hExt0F0 hExtF0F
      have hSp66 := vk_bivres_words66_split (fperm% hmF)
      have hLdNums : loadVal mlF i64 scrPtr = some numsPtr :=
        (vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mlF) hScrR).2.2.2.2.2.2.2.2.1
      have hDegLt : degBv.toNat < ysF.length := by omega
      have hSp66H : VkAlgHide _ := ⟨hSp66⟩; clear hmF hSp66
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI1104, hI1137, vkAlg_bv64_idx32_0]
          apply vk_wp_copy_snoc0 hCopy (arrPtr := numsPtr + BitVec.ofNat 64 (32 * 1104))
            (cap := 33) (by decide) (fperm% hSp66H.val) (fun mG hmG => by
              rw [vkAlg_bv64_mul32]
              exact (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmG : (VkAlgNumArrayAt yPtr ysF ⋆ _) mG)).2 degBv.toNat hDegLt)
          intro mH0 hmH0
          have hmH0H : VkAlgHide _ := ⟨hmH0⟩; clear hmH0
          sym => fsteps_nogrp; ftactic =>
          floop_inv
            (inv := fun (k, plen, ()) mlH =>
              k.toNat + plen.toNat = degBv.toNat + 1 ∧ 1 ≤ plen.toNat ∧
              ∃ (stH : VkAlgArenaState) (accCs : List VkAlgNumModel),
                stH.Wf ∧ st.Extends stH ∧ accCs.length = plen.toNat ∧
                (∀ x ∈ accCs, VkAlgNumInArena stH x) ∧ (∀ x ∈ ysF, VkAlgNumInArena stH x) ∧
                VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stH
                  (VkAlgNumSlot (tmpPtr + 384#64)) ysF accCs
                  (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33)) mR mlH)
            (μ := fun (k, _, ()) => k.toNat)
          · fjump
            exact ⟨by rw [show (1 : BitVec 64).toNat = 1 from rfl], by decide,
              stF, [{ ysF[degBv.toNat]'hDegLt with pad := 0 }], hWfF, hExtF, rfl,
              fun _ hx => by
                simp only [List.mem_singleton] at hx; subst hx
                exact vkAlgNumInArena_zeroPad (hYInF _ (List.getElem_mem hDegLt)),
              hYInF, fperm% hmH0H.val⟩
          rename_i mlH ihH hKP hPlenGe stH accCs hWfH hExtH hAccLen hAccIn hYsInH hmH
          have hmHH : VkAlgHide _ := ⟨hmH⟩; clear hmH
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hKPos : 0 < k.toNat := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
              have hKm1 : (k - 1).toNat = k.toNat - 1 := vkAlg_bv64_sub1_toNat hKPos
              have hPlenLe : plen.toNat ≤ 32 := by omega
              have hPlen1 : (plen + 1).toNat = plen.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
              have hNodeAdd : (x0Bv + (k - 1)).toNat = x0Bv.toNat + (k.toNat - 1) := by
                rw [BitVec.toNat_add, hKm1, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨_, hmArH⟩ := vkAlgArenaLimbsAt_open
                (fperm% [VkAlgArenaPrefixAt] hmHH.val :
                  (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stH ⋆ _) mlH)
              obtain ⟨hLdLPH, hLdLenH, hLdCapH, _⟩ :=
                vkAlg_arena_hdr_loads (fperm% hmArH : (array64 arenaPtr _ ⋆ _) mlH)
              clear hmArH
              apply vkAlg_wp_load64 hLdLenH; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdCapH; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hNilNxt := vk_bivres_words_to_nil_arr (cap := 33)
                    (fperm% hmHH.val :
                      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ _) mlH)
                  exact hQ 5#64 stH mlH vkAlg_statusOk_5 hWfH hExtH (fun h => absurd h (by decide))
                    (fun _ => vk_bivres_newton_err_horner hRm hYLenF (by omega) (by decide)
                      (fperm% hNilNxt))
                ftactic =>
                have hFitH := vkAlg_bv64_fit_of_not_ult hWfH (need := 1) (by decide) (by assumption)
                apply wp_join_group (ts := []) (P := fun () mlN =>
                  ∃ (stN : VkAlgArenaState) (t12 : VkAlgNumModel),
                    stN.Wf ∧ stH.Extends stN ∧ VkAlgNumInArena stN t12 ∧
                    VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stN
                      (VkAlgNumAt (tmpPtr + 384#64) t12) ysF accCs
                      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33)) mR mlN)
                · rintro _Jn ⟨⟩ mlN ⟨stN, t12, hWfN, hExtN, hT12In, hmN⟩
                  obtain ⟨hAccInN, _⟩ := vkAlgListNumInArena_extends hWfH hWfN hExtN hAccIn
                  obtain ⟨hYsInN, _⟩ := vkAlgListNumInArena_extends hWfH hWfN hExtN hYsInH
                  have hmNH : VkAlgHide _ := ⟨hmN⟩; clear hmN
                  sym => fsteps_nogrp; ftactic =>
                  (try dsimp only)
                  apply vk_bivres_newton_zero_nxt_wp hWfN hPlenLe (fperm% hmNH.val)
                  intro nxtZ mlZ hZFull hZIn hmZ
                  have hmZH : VkAlgHide _ := ⟨hmZ⟩; clear hmZ
                  floop_inv
                    (inv := fun (i, ()) mlS =>
                      i.toNat ≤ plen.toNat ∧
                      ∃ nxtS : List VkAlgNumModel, nxtS.length = plen.toNat + 1 ∧
                        (∀ x ∈ nxtS, VkAlgNumInArena stN x) ∧
                        VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap
                          stN (VkAlgNumAt (tmpPtr + 384#64) t12) ysF accCs
                          (VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1137)) nxtS 33) mR
                          mlS)
                    (μ := fun (i, ()) => plen.toNat - i.toNat)
                  · fjump; exact ⟨Nat.zero_le _, nxtZ, hZFull, hZIn, fperm% hmZH.val⟩
                  rename_i mlS ihS hSLe nxtS hSLen hSIn hmS
                  have hmSH : VkAlgHide _ := ⟨hmS⟩; clear hmS
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hSLt : i.toNat < plen.toNat := by omega
                      have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
                      have hNxtI : i.toNat + 1 < nxtS.length := by omega
                      have hAccI : i.toNat < accCs.length := by omega
                      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i + 1), hI1]
                      apply vk_wp_copy_into_arr hCopy hNxtI (fperm% hmSH.val) (fun mG hmG => by
                        rw [vkAlg_bv64_mul32]
                        exact (vkAlgNumArrayAt_to_ro (by omega)
                          (fperm% hmG : (VkAlgNumArrayAt _ accCs ⋆ _) mG)).2 i.toNat hAccI)
                      intro mS1 hmS1
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hI1]; omega
                        · ftactic =>
                          exact ⟨by rw [hI1]; omega,
                            nxtS.set (i.toNat + 1) { accCs[i.toNat]'hAccI with pad := 0 },
                            by simp [hSLen],
                            vk_bivres_list_set_in_arena hSIn
                              (vkAlgNumInArena_zeroPad (hAccInN _ (List.getElem_mem hAccI))),
                            by simp only [List.length_set]; exact fperm% hmS1⟩
                    ftactic =>
                    have hLdT12L : loadVal mlS i64 (tmpPtr + 384#64 + 8#64) =
                        some (BitVec.ofNat 64 t12.len) :=
                      (vkAlgNumAt_to_ro
                        (fperm% hmSH.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mlS)).2.2.2.2.2.1
                    apply wp_join_group (ts := [i64]) (P := fun _ mlM =>
                      ∃ (stM : VkAlgArenaState) (nxtM : List VkAlgNumModel),
                        stM.Wf ∧ stN.Extends stM ∧ nxtM.length = plen.toNat + 1 ∧
                        (∀ x ∈ nxtM, VkAlgNumInArena stM x) ∧
                        VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap
                          stM (VkAlgNumSlot (tmpPtr + 384#64)) ysF accCs
                          (VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1137)) nxtM 33) mR
                          mlM)
                    · rintro _Jm ⟨_iM, ⟨⟩⟩ mlM ⟨stM, nxtM, hWfM, hExtM, hMLen, hMIn, hmM⟩
                      have hExt0M := vkAlgArenaExtends_trans hExtH
                        (vkAlgArenaExtends_trans hExtN hExtM)
                      obtain ⟨hYsInM, _⟩ := vkAlgListNumInArena_extends hWfN hWfM hExtM hYsInN
                      have hNxt0Lt : 0 < nxtM.length := by omega
                      have hKm1Lt : k.toNat - 1 < ysF.length := by omega
                      sym => fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [vkAlg_bv64_idx32_0, hI14]
                      apply vk_bivres_call_add_chk hAdd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                        (outPtr := tmpPtr + 448#64) (hMIn _ (List.getElem_mem hNxt0Lt))
                        (hYsInM _ (List.getElem_mem hKm1Lt)) (fperm% [VkAlgArenaPrefixAt] hmM)
                        (fun mG hmG => ⟨by
                          simpa using (vkAlgNumArrayAt_to_ro (by omega)
                            (fperm% hmG : (VkAlgNumArrayAt _ nxtM ⋆ _) mG)).2 0 hNxt0Lt, by
                          rw [vkAlg_bv64_mul32, hKm1]
                          exact (vkAlgNumArrayAt_to_ro (by omega)
                            (fperm% hmG : (VkAlgNumArrayAt yPtr ysF ⋆ _) mG)).2
                            (k.toNat - 1) hKm1Lt⟩)
                        (fun stA mA hWfA hExtA hmA => hQ 5#64 stA mA vkAlg_statusOk_5 hWfA
                          (vkAlgArenaExtends_trans hExt0M hExtA) (fun h => absurd h (by decide))
                          (fun _ => vk_bivres_newton_err_horner hRm hYLenF (by omega) (by omega)
                            (fperm% [VkAlgArenaPrefixAt] hmA)))
                      intro stA sA mA hWfA hExtA hInSA hmA
                      sym => fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [vkAlg_bv64_idx32_0, hI14]
                      conv => arg 4; arg 2; arg 1; arg 1
                              rw [show numsPtr + BitVec.ofNat 64 (32 * 1137) =
                                numsPtr + BitVec.ofNat 64 (32 * 1137) + BitVec.ofNat 64 (32 * 0) by
                                  rw [show 32 * 0 = 0 by rfl, BitVec.add_zero]]
                      apply vk_wp_copy_into_arr hCopy hNxt0Lt
                        (fperm% [VkAlgArenaPrefixAt] hmA : (VkAlgNumArrayAt _ nxtM ⋆ _) mA)
                        (fun mG hmG => vkAlgNumAt_to_ro
                          (fperm% hmG : (VkAlgNumAt (tmpPtr + 448#64) sA ⋆ _) mG))
                      intro mA2 hmA2
                      have s14 := vkAlgNumAt_to_slot_sep
                        (fperm% hmA2 : (VkAlgNumAt (tmpPtr + 448#64) sA ⋆ _) mA2)
                      have hAccW := vk_bivres_arr_tail_to_words
                        (p := numsPtr + BitVec.ofNat 64 (32 * 1104)) (xs := accCs) (cap := 33)
                        (by omega) (fperm% s14)
                      let nxtA := nxtM.set 0 { sA with pad := 0 }
                      obtain ⟨hMInA, _⟩ := vkAlgListNumInArena_extends hWfM hWfA hExtA hMIn
                      obtain ⟨hYsInA, _⟩ := vkAlgListNumInArena_extends hWfM hWfA hExtA hYsInM
                      have hNxtAIn := vk_bivres_list_set_in_arena (i := 0) hMInA
                        (vkAlgNumInArena_zeroPad hInSA)
                      have hAccWH : VkAlgHide _ := ⟨hAccW⟩; clear s14 hAccW
                      sym => fsteps_nogrp; ftactic =>
                      (try dsimp only)
                      apply vk_bivres_copy_arr_loop_wp hCopy (dstCap := 33)
                        (by rw [hPlen1]; omega)
                        (by rw [hPlen1, List.length_set, hMLen]; exact Nat.le_refl _)
                        (by rw [List.length_set, hMLen]; omega) hNxtAIn (fperm% hAccWH.val)
                      intro accC mlC hCLen hCIn hmC
                      have hNxtW := vk_bivres_arr_tail_to_words
                        (p := numsPtr + BitVec.ofNat 64 (32 * 1137)) (xs := nxtA) (cap := 33)
                        (by rw [List.length_set, hMLen]; omega)
                        (by rw [show nxtA.length = nxtM.length by simp [nxtA]]
                            exact fperm% hmC)
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hKm1]; omega
                        · ftactic =>
                          exact ⟨by rw [hKm1, hPlen1]; omega, by rw [hPlen1]; omega, stA, accC,
                            hWfA, vkAlgArenaExtends_trans hExt0M hExtA, hCLen, hCIn, hYsInA,
                            by unfold VkAlgArenaPrefixAt; exact fperm% hNxtW⟩
                    intro Jm hJm
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_load64 hLdT12L; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        (try dsimp only)
                        apply vk_bivres_newton_mulsub_loop_wp hCopy hMul hAdd (jExit := Jm)
                          hWfN hPlenLe hAccLen hSLen hAccInN hSIn hT12In (fperm% hmSH.val)
                          (fun stE nxtE mE hWfE hExtE hELen hmE => hQ 5#64 stE mE vkAlg_statusOk_5
                            hWfE (vkAlgArenaExtends_trans hExtH
                              (vkAlgArenaExtends_trans hExtN hExtE))
                            (fun h => absurd h (by decide))
                            (fun _ => vk_bivres_newton_err_horner hRm hYLenF (by omega) (by omega)
                              (fperm% hmE)))
                        intro iE stB nxtB mlB hWfB hExtB hBLen hBIn hmB
                        apply hJm; exact ⟨stB, nxtB, hWfB, hExtB, hBLen, hBIn, fperm% hmB⟩
                      · ftactic =>
                        have s12 := vkAlgNumAt_to_slot_sep
                          (fperm% hmSH.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mlS)
                        exact ⟨stN, nxtS, hWfN, vkAlgArenaExtends_refl stN, hSLen, hSIn, fperm% s12⟩
                intro Jn hJn
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    obtain ⟨ot0, ot1, ot2, ot3, hmT0⟩ := vk_bivres_store_zero_slot (off := stH.len)
                      (by have := hWfH.1; have := hWfH.2.1; omega)
                      (fperm% hmHH.val : (VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) _)
                    have hmT0H : VkAlgHide _ := ⟨hmT0⟩; clear hmT0
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64 ot0
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot1
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot2
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot3
                    apply hJn
                    exact ⟨stH, ⟨stH.len, 0, 0, 0⟩, hWfH, vkAlgArenaExtends_refl stH,
                      vk_bivres_zero_in_arena hWfH (Nat.le_refl _), fperm% hmT0H.val⟩
                  · ftactic =>
                    have hNodePos : 0 < x0Bv.toNat + (k.toNat - 1) := by
                      apply Nat.pos_of_ne_zero; intro h0
                      exact (by assumption : x0Bv + (k - 1) ≠ 0)
                        (BitVec.eq_of_toNat_eq (by rw [hNodeAdd]; exact h0))
                    obtain ⟨hWfN, hExtN, hInN, hAddN, okLN, okLenN, ot0, ot1, ot2, ot3, hmTN⟩ :=
                      vk_bivres_store_u1_slot hWfH hFitH (v := x0Bv.toNat + (k.toNat - 1)) hNodePos
                        (by omega) (fperm% [VkAlgArenaPrefixAt] hmHH.val :
                          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stH ⋆
                           VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) mlH)
                    have hNodeEq : x0Bv + (k - 1) =
                        BitVec.ofNat 64 (x0Bv.toNat + (k.toNat - 1)) :=
                      BitVec.eq_of_toNat_eq (by rw [hNodeAdd, vkAlg_bv64_ofNat_toNat (by omega)])
                    have hmTNH : VkAlgHide _ := ⟨hmTN⟩; clear hmTN
                    apply vkAlg_wp_load64 hLdLPH; sym => fsteps_nogrp; ftactic =>
                    rw [hNodeEq]; apply vkAlg_wp_store64 okLN; sym => fsteps_nogrp; ftactic =>
                    rw [hAddN]; apply vkAlg_wp_store64 okLenN; sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64 ot0
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot1
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot2
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot3
                    apply hJn
                    exact ⟨_, ⟨stH.len, 1, 0, 0⟩, hWfN, hExtN, hInN,
                      by unfold VkAlgArenaPrefixAt; exact fperm% hmTNH.val⟩
            ftactic =>
            (try dsimp only)
            exact vk_bivres_newton_trim_copy_wp hCopy hRm hYLenF hOutCapLe (by omega) hAccLen hAccIn
              hmHH.val (fun outCs m' hm' => hQ 1#64 stH m' vkAlg_statusOk_1 hWfH hExtH
                (fun _ => ⟨outCs, hm'⟩) (fun h => absurd rfl h))


#assert_std3 brep_vkalg_mat_det_bareiss_wp
#assert_std3 brep_vkalg_newton_interp_wp

end LeanQbe.T.Examples.BRep.Proofs
