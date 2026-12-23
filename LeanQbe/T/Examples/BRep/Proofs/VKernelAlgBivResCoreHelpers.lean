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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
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
# Helper Combinators & Sub-Loop WPs for Bareiss & Newton Interpolation
  (`BRep/Proofs/VKernelAlgBivResCoreHelpers.lean`)

Split from `VKernelAlgBivResCoreWp.lean` to keep every module well below the 2,500 LOC ceiling.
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

public abbrev eAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

public abbrev eIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eAdd base (Arg.var p1.fst) k

public abbrev eTmpIdx {rs : List Ty} (tmpPtr : BitVec 64) (n : BitVec 32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm n, ()) } fun p1 =>
  eIdx32 (Arg.var tmpPtr) (Arg.var p1.fst) k

public abbrev eChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

public theorem vk_bivres_zero_in_arena {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hLe : off ≤ st.len) : VkAlgNumInArena st ⟨off, 0, 0, 0⟩ :=
  ⟨by omega, vkAlgNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega)
    (by omega) (Nat.zero_le _) (fun _ => rfl) (fun _ h => by omega) (fun h => by omega)⟩

public theorem vk_bivres_set_neg_in_arena {st : VkAlgArenaState} {x : VkAlgNumModel} {ng : Nat}
    (hIn : VkAlgNumInArena st x) (hNgLe : ng ≤ 1) (hNg0 : x.len = 0 → ng = 0) :
    VkAlgNumInArena st ⟨x.off, x.len, ng, 0⟩ :=
  ⟨hIn.1, vkAlgNumWf_mk hIn.2.1 hIn.2.2.1 hNgLe hNg0 hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2⟩

public theorem vk_bivres_mat_idx {a n b : BitVec 64}
    (hLt : a.toNat * n.toNat + b.toNat < 2 ^ 64) :
    (a * n + b).toNat = a.toNat * n.toNat + b.toNat := by
  have hMul : (a * n).toNat = a.toNat * n.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hMul, Nat.mod_eq_of_lt hLt]

public theorem vk_bivres_idx_lt {a b n : Nat} (ha : a < n) (hb : b < n) :
    a * n + b < n * n := by
  have h1 : a * n + b < (a + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  omega

public theorem vk_bivres_list_set_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {i : Nat} {v : VkAlgNumModel}
    (hAll : ∀ x ∈ xs, VkAlgNumInArena st x) (hV : VkAlgNumInArena st v) :
    ∀ x ∈ xs.set i v, VkAlgNumInArena st x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases hki : k = i
  · subst hki; rw [List.getElem_set_self]; exact hV
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact hAll _ (List.getElem_mem (by rw [List.length_set] at hk; exact hk))

public theorem vk_bivres_list_snoc_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {x : VkAlgNumModel} (hAll : ∀ n ∈ xs, VkAlgNumInArena st n) (hX : VkAlgNumInArena st x) :
    ∀ n ∈ xs ++ [x], VkAlgNumInArena st n := by
  intro n hn
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with hn | rfl
  · exact hAll n hn
  · exact hX

public theorem vk_bivres_numArray_split_to_words {p : BitVec 64} {xs : List VkAlgNumModel}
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

public theorem vk_bivres_drop_ro_elem {p : BitVec 64} {xs : List VkAlgNumModel}
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hlt : i < j)
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 58)
    (hm : (VkAlgNumArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ R) m) :
    VkAlgNumRoAt (p + BitVec.ofNat 64 (32 * j)) (xs[j]'hj) m := by
  have hRo := vkAlgNumArrayAt_to_ro (by simp; omega) hm
  have hdIdx : j - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
  have hEl := hRo.2 (j - (i + 1)) hdIdx
  rw [vkAlg_bv64_add_ofNat, show 32 * (i + 1) + 32 * (j - (i + 1)) = 32 * j by omega] at hEl
  simpa [List.getElem_drop, show i + 1 + (j - (i + 1)) = j by omega] using hEl

public theorem vk_bivres_store_u1_slot {arenaPtr limbsPtr tmpPtr dstPtr : BitVec 64}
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

public theorem vk_bivres_store_zero_slot {dstPtr : BitVec 64} {off : Nat}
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

public theorem vk_bivres_words_to_nil_arr {p : BitVec 64} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots p (4 * cap) ⋆ F) m) :
    (VkAlgNumArrayAt p [] ⋆
     VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 0)) (4 * (cap - 0)) ⋆ F) m := by
  rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
  exact hm

public theorem vk_bivres_arr_tail_to_words {p : BitVec 64} {xs : List VkAlgNumModel} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hLe : xs.length ≤ cap)
    (hm : (VkAlgNumArrayAt p xs ⋆
           VkAlgWordSlots (p + BitVec.ofNat 64 (32 * xs.length)) (4 * (cap - xs.length)) ⋆ F) m) :
    (VkAlgWordSlots p (4 * cap) ⋆ F) m := by
  have hW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt p xs ⋆ _) m)
  apply vkAlgWordSlots_join_sep (n := 4 * cap) (4 * xs.length) (by omega)
  rw [show 8 * (4 * xs.length) = 32 * xs.length by omega,
    show 4 * cap - 4 * xs.length = 4 * (cap - xs.length) by omega]
  exact fperm% hW

public theorem vk_bivres_store_zero_snoc {arrPtr : BitVec 64} {xs : List VkAlgNumModel}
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

public theorem vk_wp_copy_into_arr {Γ : Env} {rs : List Ty} {Q : Cont rs}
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

public theorem vk_wp_copy_snoc {Γ : Env} {rs : List Ty} {Q : Cont rs}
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

public theorem vk_wp_copy_snoc0 {Γ : Env} {rs : List Ty} {Q : Cont rs}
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

public theorem vk_bivres_call_mul_chk {Γ : Env}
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
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b →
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
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok (by assumption)
      exact hOk st' res m' hWf' hExt' hInRes hVal hm'

public theorem vk_bivres_call_add_chk {Γ : Env}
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
      vkAlgNumVal st'.limbs res =
        (if flipBv.toNat % 2 = 1 then vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b
         else vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b) →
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
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok (by assumption)
      exact hOk st' res m' hWf' hExt' hInRes hVal hm'

public theorem vk_bivres_call_div_chk {Γ : Env}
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
      vkAlgNumVal st'.limbs res * vkAlgNumVal st.limbs b = vkAlgNumVal st.limbs a →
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
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok (by assumption)
      exact hOk st' res m' hWf' hExt' hInRes hVal hm'

/-! ## 2. Function 20a: `brep_vkalg_mat_det_bareiss_wp` -/

public theorem vk_bivres_bareiss_close_ok {arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64}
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

public theorem vk_bivres_bareiss_close_err {arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64}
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

public theorem vk_bivres_bareiss_close_err_arr {arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64}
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

public theorem vk_bivres_bareiss_last_prep {matPtr outPtr : BitVec 64} {nBv : BitVec 64}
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

public theorem vk_bivres_bareiss_last_pack {outPtr : BitVec 64} {elL : VkAlgNumModel}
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

public theorem vk_bivres_bareiss_last_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
      vkAlgNumVal stK.limbs det =
        (if signNeg.toNat = 1 then -(vkAlgNumVal stK.limbs elL) else vkAlgNumVal stK.limbs elL) →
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
    vkAlgNumVal stK.limbs ⟨elL.off, elL.len, ng, 0⟩ =
      (if signNeg.toNat = 1 then -(vkAlgNumVal stK.limbs elL) else vkAlgNumVal stK.limbs elL) ∧
    (cell64 outPtr (BitVec.ofNat 64 elL.off) ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 elL.len) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 ng) ⋆ cell64 (outPtr + 24#64) w3 ⋆
     VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 4 ⋆
     VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆ VkAlgNumArrayAt matPtr matK ⋆ R) mlF)
  · rintro _Jfin ⟨⟩ mlF ⟨ng, hNgLe, hNg0, hDetVal, hmF⟩
    have hmFH : VkAlgHide _ := ⟨hmF⟩; clear hmF
    sym => fsteps_nogrp; ftactic =>
    obtain ⟨oo3, hDetAt⟩ := vk_bivres_bareiss_last_pack hLO hLL hNgLe (fperm% hmFH.val)
    apply vkAlg_wp_store64_imm oo3
    exact hQOk ⟨elL.off, elL.len, ng, 0⟩ _ (vk_bivres_set_neg_in_arena hElIn hNgLe hNg0) hDetVal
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
      have hEl0 : vkAlgNumVal stK.limbs elL = 0 := (vkAlgNumVal_eq_zero_iff hElIn.2).mpr hL0
      refine ⟨0, Nat.zero_le _, fun _ => rfl, ?_, fperm% hmO3⟩
      rw [hEl0]; unfold vkAlgNumVal vkAlgNumSlice; simp [hL0]; rfl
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
      refine ⟨ng, hNgLe, fun h0 => absurd h0 (Nat.ne_of_gt hLPos), ?_, fperm% hmO3⟩
      have hElNegLe := hElIn.2.2.2.1
      unfold vkAlgNumVal vkAlgNumSlice; dsimp only [ng]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hElNegLe with hE | hE <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSgnLe with hS | hS <;>
        simp [hE, hS]

public abbrev VkBareissState (arenaPtr limbsPtr tmpPtr matPtr outPtr : BitVec 64)
    (st : VkAlgArenaState) (t4 : VkAlgNumModel) (mat : List VkAlgNumModel)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
  VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
  VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  VkAlgNumArrayAt matPtr mat ⋆ VkAlgNumSlot outPtr ⋆ R

public theorem vk_br_map_getD (limbs : List Nat) (xs : List VkAlgNumModel) (p : Nat) :
    (xs.map (vkAlgNumVal limbs)).getD p 0 = vkAlgNumVal limbs (xs.getD p default) := by
  by_cases hp : p < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hp]), Option.getD_some,
      List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; rfl

public theorem vk_br_getD_set (limbs : List Nat) (xs : List VkAlgNumModel) (idx p : Nat)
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

@[expose] public def VkBrElimInv (n k i j : Nat) (prevPiv : Int) (matS matCur : List Int) : Prop :=
  ∀ r c, r < n → c < n →
    let idx := r * n + c
    if k < r ∧ k < c ∧ (r < i ∨ (r = i ∧ c < j)) then
      matCur.getD idx 0 * prevPiv =
        matS.getD (k * n + k) 0 * matS.getD idx 0 -
        matS.getD (r * n + k) 0 * matS.getD (k * n + c) 0
    else
      matCur.getD idx 0 = matS.getD idx 0

@[expose] public def VkBrSwapInv (n k piv cLim : Nat) (matK matC : List Int) : Prop :=
  ∀ r c, k ≤ r → r < n → k ≤ c → c < n →
    matC.getD (r * n + c) 0 =
      if c < cLim then
        (if r = k then matK.getD (piv * n + c) 0
         else if r = piv then matK.getD (k * n + c) 0
         else matK.getD (r * n + c) 0)
      else matK.getD (r * n + c) 0

public theorem vk_br_swap_step {n k piv c : Nat} {stK : VkAlgArenaState}
    {matK matC : List VkAlgNumModel} (hk : k < n) (hpiv1 : k < piv) (hpiv2 : piv < n)
    (hc1 : k ≤ c) (hc2 : c < n) (_hLenC : matC.length = n * n)
    (hInv : VkBrSwapInv n k piv c (matK.map (vkAlgNumVal stK.limbs))
      (matC.map (vkAlgNumVal stK.limbs)))
    (hI1Lt : k * n + c < matC.length) (hI2Lt : piv * n + c < matC.length) :
    let el1 := matC[k * n + c]'hI1Lt
    let el2 := matC[piv * n + c]'hI2Lt
    let mat2 := (matC.set (k * n + c) { el2 with pad := 0 }).set (piv * n + c)
      { el1 with pad := 0 }
    VkBrSwapInv n k piv (c + 1) (matK.map (vkAlgNumVal stK.limbs))
      (mat2.map (vkAlgNumVal stK.limbs)) := by
  intro el1 el2 mat2 r c' hr1 hr2 hc1' hc2'
  have h12 : k * n + c < piv * n + c := by
    have hM := Nat.mul_le_mul_right n (show k + 1 ≤ piv by omega)
    rw [Nat.add_mul, Nat.one_mul] at hM; omega
  have hI2Lt1 : piv * n + c < (matC.set (k * n + c) { el2 with pad := 0 }).length := by
    simp [hI2Lt]
  rw [vk_br_map_getD, vk_br_getD_set _ _ _ _ _ hI2Lt1]
  have hInj : ∀ r1 c1 r2 c2, r1 < n → c1 < n → r2 < n → c2 < n →
      r1 * n + c1 = r2 * n + c2 → r1 = r2 ∧ c1 = c2 := fun r1 c1 r2 c2 _ h1 _ h2 heq => by
    by_cases hlt : r1 < r2
    · have := Nat.mul_le_mul_right n (show r1 + 1 ≤ r2 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · by_cases hgt : r2 < r1
      · have := Nat.mul_le_mul_right n (show r2 + 1 ≤ r1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have hr : r1 = r2 := by omega
        subst hr; exact ⟨rfl, by omega⟩
  by_cases hE2 : r * n + c' = piv * n + c
  · obtain ⟨hrE, hcE⟩ := hInj _ _ _ _ hr2 hc2' hpiv2 hc2 hE2
    rw [hrE, hcE]
    simp only [↓reduceIte, vkAlgNumVal_zeroPad, show piv ≠ k by omega, show c < c + 1 by omega]
    have hCur := hInv k c (Nat.le_refl _) hk hc1 hc2
    simp only [show ¬ (c < c) by omega, ↓reduceIte] at hCur
    rw [← hCur, vk_br_map_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hI1Lt, Option.getD_some]
  · simp only [hE2, ↓reduceIte]
    rw [vk_br_getD_set _ _ _ _ _ hI1Lt]
    by_cases hE1 : r * n + c' = k * n + c
    · obtain ⟨hrE, hcE⟩ := hInj _ _ _ _ hr2 hc2' hk hc2 hE1
      rw [hrE, hcE]
      simp only [↓reduceIte, vkAlgNumVal_zeroPad, show c < c + 1 by omega]
      have hCur := hInv piv c (by omega) hpiv2 hc1 hc2
      simp only [show ¬ (c < c) by omega, ↓reduceIte] at hCur
      rw [← hCur, vk_br_map_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hI2Lt, Option.getD_some]
    · simp only [hE1, ↓reduceIte, ← vk_br_map_getD]
      have hCur := hInv r c' hr1 hr2 hc1' hc2'
      rw [hCur]
      by_cases hlt : c' < c
      · simp [hlt, show c' < c + 1 by omega]
      · by_cases heq : c' = c
        · rw [heq] at hE1 hE2 ⊢
          have hrNeK : r ≠ k := fun h => hE1 (by rw [h])
          have hrNeP : r ≠ piv := fun h => hE2 (by rw [h])
          simp [show ¬ (c < c) by omega, show c < c + 1 by omega, hrNeK, hrNeP]
        · simp [show ¬ (c' < c) by omega, show ¬ (c' < c + 1) by omega]

public theorem vk_br_elim_step {n k i j : Nat} {prevPiv : Int}
    {stJ st4 : VkAlgArenaState} {matS : List Int} {matJ : List VkAlgNumModel}
    {q4 : VkAlgNumModel} (hWfJ : stJ.Wf) (hWf4 : st4.Wf) (hExt14 : stJ.Extends st4)
    (hMInJ : ∀ x ∈ matJ, VkAlgNumInArena stJ x) (_hMLenJ : matJ.length = n * n)
    (hk : k < n) (hi1 : k < i) (hi2 : i < n) (hj1 : k < j) (hj2 : j < n)
    (hInv : VkBrElimInv n k i j prevPiv matS (matJ.map (vkAlgNumVal stJ.limbs)))
    (hIJLt : i * n + j < matJ.length)
    (hQ4Val : vkAlgNumVal st4.limbs q4 * prevPiv =
      vkAlgNumVal stJ.limbs (matJ.getD (k * n + k) default) *
        vkAlgNumVal stJ.limbs (matJ.getD (i * n + j) default) -
      vkAlgNumVal stJ.limbs (matJ.getD (i * n + k) default) *
        vkAlgNumVal stJ.limbs (matJ.getD (k * n + j) default)) :
    VkBrElimInv n k i (j + 1) prevPiv matS
      ((matJ.set (i * n + j) q4).map (vkAlgNumVal st4.limbs)) := by
  have hMapExt : matJ.map (vkAlgNumVal st4.limbs) = matJ.map (vkAlgNumVal stJ.limbs) :=
    vkAlgNumVal_map_extends hWfJ hWf4 hExt14 hMInJ
  have hInj : ∀ r1 c1 r2 c2, r1 < n → c1 < n → r2 < n → c2 < n →
      r1 * n + c1 = r2 * n + c2 → r1 = r2 ∧ c1 = c2 := fun r1 c1 r2 c2 _ h1 _ h2 heq => by
    by_cases hlt : r1 < r2
    · have := Nat.mul_le_mul_right n (show r1 + 1 ≤ r2 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · by_cases hgt : r2 < r1
      · have := Nat.mul_le_mul_right n (show r2 + 1 ≤ r1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have hr : r1 = r2 := by omega
        subst hr; exact ⟨rfl, by omega⟩
  intro r c hr hc; dsimp only
  rw [vk_br_map_getD, vk_br_getD_set _ _ _ _ _ hIJLt]
  by_cases hE : r * n + c = i * n + j
  · obtain ⟨hrE, hcE⟩ := hInj _ _ _ _ hr hc hi2 hj2 hE
    rw [hrE, hcE]
    simp only [↓reduceIte, hi1, hj1, show j < j + 1 by omega, and_self, or_true]
    have hKK := hInv k k hk hk; simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at hKK
    have hIJ := hInv i j hi2 hj2
    simp only [hi1, hj1, Nat.lt_irrefl, true_and, false_or, ↓reduceIte] at hIJ
    have hIK := hInv i k hi2 hk; simp only [Nat.lt_irrefl, false_and, and_false, ↓reduceIte] at hIK
    have hKJ := hInv k j hk hj2; simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at hKJ
    rw [hQ4Val, ← vk_br_map_getD, ← vk_br_map_getD, ← vk_br_map_getD, ← vk_br_map_getD,
      hKK, hIJ, hIK, hKJ]
  · simp only [hE, ↓reduceIte, ← vk_br_map_getD, hMapExt]
    have hOld := hInv r c hr hc
    have hIff : (k < r ∧ k < c ∧ (r < i ∨ (r = i ∧ c < j + 1))) ↔
        (k < r ∧ k < c ∧ (r < i ∨ (r = i ∧ c < j))) := by
      constructor
      · rintro ⟨h1, h2, h3 | ⟨rfl, h4⟩⟩
        · exact ⟨h1, h2, Or.inl h3⟩
        · exact ⟨h1, h2, Or.inr ⟨rfl, by
            by_cases hcj : c = j
            · subst hcj; exact absurd rfl hE
            · omega⟩⟩
      · rintro ⟨h1, h2, h3 | ⟨rfl, h4⟩⟩
        · exact ⟨h1, h2, Or.inl h3⟩
        · exact ⟨h1, h2, Or.inr ⟨rfl, by omega⟩⟩
    by_cases hC : k < r ∧ k < c ∧ (r < i ∨ (r = i ∧ c < j))
    · simp only [hIff.mpr hC]; simp only [hC] at hOld; exact hOld
    · simp only [show ¬ (k < r ∧ k < c ∧ (r < i ∨ (r = i ∧ c < j + 1))) from
        fun h => hC (hIff.mp h), ↓reduceIte]
      simp only [hC, ↓reduceIte] at hOld; exact hOld

public theorem vk_br_k_finish {n k sN : Nat} {A : Nat → Nat → CReal} {prevPiv : Int}
    {stI : VkAlgArenaState} {matS : List Int} {matI : List VkAlgNumModel}
    (hk : k < n) (hMLenI : matI.length = n * n) (hInvS : VkAlgBareissInv n k A matS prevPiv sN)
    (hpivNe : matS.getD (k * n + k) 0 ≠ 0)
    (hElim : VkBrElimInv n k n (k + 1) prevPiv matS (matI.map (vkAlgNumVal stI.limbs))) :
    (k + 1 < n → VkAlgBareissInv n (k + 1) A (matI.map (vkAlgNumVal stI.limbs))
      (vkAlgNumVal stI.limbs (matI.getD (k * n + k) default)) sN) ∧
    (k + 1 = n → CReal.ofRat ((if sN = 1 then
        -(vkAlgNumVal stI.limbs (matI.getD ((n - 1) * n + (n - 1)) default))
      else vkAlgNumVal stI.limbs (matI.getD ((n - 1) * n + (n - 1)) default)) : Rat) =
      vkAlgDetReal n A) := by
  have hKK := hElim k k hk hk
  simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at hKK
  rw [vk_br_map_getD] at hKK
  refine ⟨fun hk1 => ?_, fun hEq => ?_⟩
  · rw [hKK]
    exact vkAlgBareissInv_step hInvS hk hpivNe (by simp [hMLenI]) fun r c hr1 hr2 hc1 hc2 => by
      have h := hElim r c hr2 hc2
      simp only [hr1, hc1, hr2, true_or, and_self, ↓reduceIte] at h; exact h
  · have hkeq : k = n - 1 := by omega
    subst hkeq
    rw [hKK]
    exact vkAlgBareissInv_finish (by omega) hInvS

public theorem vk_br_elim_next_row {n k i : Nat} {prevPiv : Int} {matS matCur : List Int}
    (h : VkBrElimInv n k i n prevPiv matS matCur) :
    VkBrElimInv n k (i + 1) (k + 1) prevPiv matS matCur := by
  intro r c hr hc
  have ho := h r c hr hc
  have hIff : (k < r ∧ k < c ∧ (r < i + 1 ∨ (r = i + 1 ∧ c < k + 1))) ↔
      (k < r ∧ k < c ∧ (r < i ∨ (r = i ∧ c < n))) := by omega
  by_cases hC : k < r ∧ k < c ∧ (r < i ∨ (r = i ∧ c < n))
  · simp only [hIff.mpr hC]; simp only [hC] at ho; exact ho
  · simp only [show ¬ (k < r ∧ k < c ∧ (r < i + 1 ∨ (r = i + 1 ∧ c < k + 1))) from
      fun hh => hC (hIff.mp hh), ↓reduceIte]
    simp only [hC, ↓reduceIte] at ho; exact ho

public theorem vk_br_swap_finish {n k piv sN : Nat} {A : Nat → Nat → CReal} {prevPiv : Int}
    {stK : VkAlgArenaState} {matK matC : List VkAlgNumModel}
    (hk : k < n) (hp1 : k < piv) (hp2 : piv < n) (hMLenC : matC.length = n * n)
    (hInvK : VkAlgBareissInv n k A (matK.map (vkAlgNumVal stK.limbs)) prevPiv sN)
    (hPivNe : (matK.map (vkAlgNumVal stK.limbs)).getD (piv * n + k) 0 ≠ 0)
    (hSw : VkBrSwapInv n k piv n (matK.map (vkAlgNumVal stK.limbs))
      (matC.map (vkAlgNumVal stK.limbs))) :
    VkAlgBareissInv n k A (matC.map (vkAlgNumVal stK.limbs)) prevPiv (if sN = 0 then 1 else 0) ∧
    (matC.map (vkAlgNumVal stK.limbs)).getD (k * n + k) 0 ≠ 0 := by
  have hSwAll : ∀ r c', k ≤ r → r < n → k ≤ c' → c' < n →
      (matC.map (vkAlgNumVal stK.limbs)).getD (r * n + c') 0 =
        if r = k then (matK.map (vkAlgNumVal stK.limbs)).getD (piv * n + c') 0
        else if r = piv then (matK.map (vkAlgNumVal stK.limbs)).getD (k * n + c') 0
        else (matK.map (vkAlgNumVal stK.limbs)).getD (r * n + c') 0 := fun r c' h1 h2 h3 h4 => by
    have h := hSw r c' h1 h2 h3 h4; simpa [h4] using h
  refine ⟨vkAlgBareissInv_swap hInvK hk hp1 hp2 (by simp [hMLenC]) hSwAll, ?_⟩
  rw [hSwAll k k (Nat.le_refl _) hk (Nat.le_refl _) hk]; simp only [↓reduceIte]; exact hPivNe

public theorem vk_bivres_bareiss_swap_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arenaPtr limbsPtr tmpPtr matPtr outPtr nBv k piv signNeg : BitVec 64}
    {stK : VkAlgArenaState} {t4 : VkAlgNumModel} {matK : List VkAlgNumModel}
    {R : Mem 64 → Prop} {ml : Mem 64} {Js : Cont [i64]} {hc : _}
    (hNLe : nBv.toNat ≤ 24) (hKLt : k.toNat < nBv.toNat) (hPN : k.toNat < piv.toNat)
    (hPLt2 : piv.toNat < nBv.toNat) (_hSgnLe : signNeg.toNat ≤ 1)
    (hMLenK : matK.length = nBv.toNat * nBv.toNat) (hMInK : ∀ x ∈ matK, VkAlgNumInArena stK x)
    (hmK : VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matK R ml)
    (hJs : ∀ (matC : List VkAlgNumModel) (mlC : Mem 64),
      matC.length = nBv.toNat * nBv.toNat → (∀ x ∈ matC, VkAlgNumInArena stK x) →
      VkBrSwapInv nBv.toNat k.toNat piv.toNat nBv.toNat
        (matK.map (vkAlgNumVal stK.limbs)) (matC.map (vkAlgNumVal stK.limbs)) →
      VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matC R mlC →
      Js (signNeg ^^^ 1, ()) mlC) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun JsC => Blocks.cons (fun pc =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var pc.fst) (Arg.var nBv))
            fun cc => Expr.jnz (Arg.var cc.fst)
            (Expr.let_ (op2 (OpCode.mul i64) (Arg.var k) (Arg.var nBv)) fun kn =>
             eAdd (Arg.var kn.fst) (Arg.var pc.fst) fun idx1 =>
             eIdx32 (Arg.var matPtr) (Arg.var idx1) fun p1 =>
             Expr.load i64 (Arg.var p1) fun o =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var k) (Arg.var nBv)) fun kn2 =>
             eAdd (Arg.var kn2.fst) (Arg.var pc.fst) fun idx2 =>
             eIdx32 (Arg.var matPtr) (Arg.var idx2) fun p2 =>
             eAdd (Arg.var p2) (Arg.imm 8) fun p28 => Expr.load i64 (Arg.var p28) fun l =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var k) (Arg.var nBv)) fun kn3 =>
             eAdd (Arg.var kn3.fst) (Arg.var pc.fst) fun idx3 =>
             eIdx32 (Arg.var matPtr) (Arg.var idx3) fun p3 =>
             eAdd (Arg.var p3) (Arg.imm 16) fun p316 => Expr.load i64 (Arg.var p316) fun ng =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var k) (Arg.var nBv)) fun kn4 =>
             eAdd (Arg.var kn4.fst) (Arg.var pc.fst) fun idx4 =>
             eIdx32 (Arg.var matPtr) (Arg.var idx4) fun p4 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var piv) (Arg.var nBv)) fun pn =>
             eAdd (Arg.var pn.fst) (Arg.var pc.fst) fun idx5 =>
             eIdx32 (Arg.var matPtr) (Arg.var idx5) fun p5 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p4, Arg.var p5, ()) fun _ =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var piv) (Arg.var nBv)) fun pn2 =>
             eAdd (Arg.var pn2.fst) (Arg.var pc.fst) fun idx6 =>
             eIdx32 (Arg.var matPtr) (Arg.var idx6) fun p6 =>
             Expr.store (t := i64) (Arg.var o) (Arg.var p6)
               (Expr.let_ (op2 (OpCode.mul i64) (Arg.var piv) (Arg.var nBv)) fun pn3 =>
                eAdd (Arg.var pn3.fst) (Arg.var pc.fst) fun idx7 =>
                eIdx32 (Arg.var matPtr) (Arg.var idx7) fun p7 =>
                eAdd (Arg.var p7) (Arg.imm 8) fun p78 =>
                Expr.store (t := i64) (Arg.var l) (Arg.var p78)
                  (Expr.let_ (op2 (OpCode.mul i64) (Arg.var piv) (Arg.var nBv)) fun pn4 =>
                   eAdd (Arg.var pn4.fst) (Arg.var pc.fst) fun idx8 =>
                   eIdx32 (Arg.var matPtr) (Arg.var idx8) fun p8 =>
                   eAdd (Arg.var p8) (Arg.imm 16) fun p816 =>
                   Expr.store (t := i64) (Arg.var ng) (Arg.var p816)
                     (Expr.let_ (op2 (OpCode.mul i64) (Arg.var piv) (Arg.var nBv)) fun pn5 =>
                      eAdd (Arg.var pn5.fst) (Arg.var pc.fst) fun idx9 =>
                      eIdx32 (Arg.var matPtr) (Arg.var idx9) fun p9 =>
                      eAdd (Arg.var p9) (Arg.imm 24) fun p924 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var p924)
                        (eAdd (Arg.var pc.fst) (Arg.imm 1) fun c1 =>
                         Expr.jump JsC.fst (Arg.var c1, ()))))))
            (Expr.jump Js (Arg.var (signNeg ^^^ 1), ()))) Blocks.nil)
        (fun JsC => Expr.jump JsC.fst (Arg.var k, ()))) ml := by
  have hN2Le : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe hNLe
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  floop_inv
    (inv := fun (c, ()) mlC =>
      k.toNat ≤ c.toNat ∧ c.toNat ≤ nBv.toNat ∧
      ∃ matC : List VkAlgNumModel, matC.length = nBv.toNat * nBv.toNat ∧
        (∀ x ∈ matC, VkAlgNumInArena stK x) ∧
        VkAlgHide (VkBrSwapInv nBv.toNat k.toNat piv.toNat c.toNat
          (matK.map (vkAlgNumVal stK.limbs)) (matC.map (vkAlgNumVal stK.limbs))) ∧
        VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matC R mlC)
    (μ := fun (c, ()) => nBv.toNat - c.toNat)
  · fjump
    exact ⟨Nat.le_refl _, by omega, matK, hMLenK, hMInK,
      ⟨fun r c _ _ hc1 _ => by simp [show ¬ (c < k.toNat) by omega]⟩, hmKH.val⟩
  rename_i mlC ihC hCGe hCLe matC hMLenC hMInC hSwC hmC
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
        have hM := Nat.mul_le_mul_right nBv.toNat (show k.toNat + 1 ≤ piv.toNat by omega)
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
      have hJ2 := vkAlgNumArrayAt_join_elem hI2Lt1 { el1 with pad := 0 } (fperm% hmSt2)
      dsimp only at hJ2
      have hJ2H : VkAlgHide _ := ⟨hJ2⟩; clear hm1 hSp2 hSl2 hmSt2 hJ2
      sym => fsteps_nogrp; ftactic =>
      rw [vkAlg_bv64_mul32, hIdx2Bv]; apply vkAlg_wp_store64 os0; sym => fsteps_nogrp; ftactic =>
      rw [vkAlg_bv64_mul32, hIdx2Bv]; apply vkAlg_wp_store64 os1; sym => fsteps_nogrp; ftactic =>
      rw [vkAlg_bv64_mul32, hIdx2Bv]; apply vkAlg_wp_store64 os2; sym => fsteps_nogrp; ftactic =>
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
            mat1.set idx2 { el1 with pad := 0 }, by simp [mat1, hMLenC], hIn2,
            ⟨by rw [hC1Nat]
                exact vk_br_swap_step hKLt hPN hPLt2 hCGe hCLt hMLenC hSwC.val hI1Lt hI2Lt⟩,
            fperm% hJ2H.val⟩
    · ftactic =>
      have hCEqN : c.toNat = nBv.toNat := by omega
      exact hJs matC mlC hMLenC hMInC (hCEqN ▸ hSwC.val) hmCH.val


/-! ## 3. Function 20b: `brep_vkalg_newton_interp_wp` -/

public theorem vk_bivres_p16_open4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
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

public theorem vk_bivres_p16_close4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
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

public theorem vk_bivres_words66_split {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m) :
    (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 33) ⋆
     VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ R) m := by
  have h := vkAlgWordSlots_split_sep (n := 4 * 66) (4 * 33) (by decide) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 33) = 32 * 1137 by decide,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide] at h
  exact fperm% h

public theorem vk_bivres_words66_join {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 33) ⋆
           VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ R) m) :
    (VkAlgWordSlots (p + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m := by
  apply vkAlgWordSlots_join_sep (n := 4 * 66) (4 * 33) (by decide)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 33) = 32 * 1137 by decide,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide]
  exact fperm% hm

public theorem vk_bivres_newton_err_base {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr :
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

public theorem vk_bivres_newton_err_horner {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr :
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

public theorem vk_bivres_newton_ok_pack {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr :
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

public abbrev VkNewtonArrTail (base : BitVec 64) (xs : List VkAlgNumModel) (cap : Nat) :
    Mem 64 → Prop :=
  VkAlgNumArrayAt base xs ⋆
  VkAlgWordSlots (base + BitVec.ofNat 64 (32 * xs.length)) (4 * (cap - xs.length))

public abbrev VkNewtonBase (arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (st : VkAlgArenaState) (t12P : Mem 64 → Prop) (ys : List VkAlgNumModel)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆ t12P ⋆
  VkAlgNumSlot (tmpPtr + 416#64) ⋆ VkAlgNumSlot (tmpPtr + 448#64) ⋆
  VkAlgNumSlot (tmpPtr + 480#64) ⋆
  VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ Eq mR

public abbrev VkNewtonHorner (arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (st : VkAlgArenaState) (t12P : Mem 64 → Prop) (ys accCs : List VkAlgNumModel)
    (nxtP : Mem 64 → Prop) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
  VkAlgWordSlots (tmpPtr + 128#64) 32 ⋆ t12P ⋆
  VkAlgNumSlot (tmpPtr + 416#64) ⋆ VkAlgNumSlot (tmpPtr + 448#64) ⋆
  VkAlgNumSlot (tmpPtr + 480#64) ⋆
  VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
  VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1104)) accCs 33 ⋆ nxtP ⋆ Eq mR

public theorem vk_br_newton_horner_congr (c : Nat → Int) (x0 : Nat) :
    ∀ (k : Nat) (a b : List Int), vkAlgPoly1Eq a b →
      vkAlgPoly1Eq (vkAlgNewtonHorner c x0 k a) (vkAlgNewtonHorner c x0 k b)
  | 0, _, _, hab => hab
  | k + 1, a, b, hab => by
    simp only [vkAlgNewtonHorner]
    apply vk_br_newton_horner_congr c x0 k
    rw [vkAlgPoly1Eq_iff_getD] at hab ⊢; intro r
    rw [vkAlgPoly1Add_getD, vkAlgPoly1Add_getD, vkAlgPoly1Sub_getD, vkAlgPoly1Sub_getD,
      vkAlgPoly1Scale_getD, vkAlgPoly1Scale_getD, hab r]
    cases r with
    | zero => simp
    | succ r' => simp only [List.getD_cons_succ, hab r']

public theorem vk_br_evalInt_of_poly1Eq {a b : List Int} (h : vkAlgPoly1Eq a b) (z : Int) :
    vkAlgEvalPoly1Int a z = vkAlgEvalPoly1Int b z := by
  have hr := vkAlgPoly1Eq_evalReal h (CReal.ofRat (z : Rat))
  rw [vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt] at hr
  exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp hr)

public theorem vk_br_newton_step_poly1Eq {plen : Nat} {node ck : Int}
    {acc nxt : List Int} (hALen : acc.length = plen) (hNLen : nxt.length = plen + 1)
    (hElem : ∀ r, r < plen + 1 →
      nxt.getD r 0 =
        (if r = 0 then (0 : Int) else acc.getD (r - 1) 0) -
        (if r < plen then acc.getD r 0 * node else 0) +
        (if r = 0 then ck else 0)) :
    vkAlgPoly1Eq nxt
      (vkAlgPoly1Add (vkAlgPoly1Sub (0 :: acc) (vkAlgPoly1Scale node acc)) [ck]) := by
  rw [vkAlgPoly1Eq_iff_getD]; intro r
  rw [vkAlgPoly1Add_getD, vkAlgPoly1Sub_getD, vkAlgPoly1Scale_getD]
  by_cases hr : r < plen + 1
  · rw [hElem r hr]
    have hCons : (0 :: acc).getD r 0 = if r = 0 then 0 else acc.getD (r - 1) 0 := by
      cases r with | zero => simp | succ r' => simp
    have hCk : ([ck] : List Int).getD r 0 = if r = 0 then ck else 0 := by
      cases r with | zero => simp | succ r' => simp
    have hAccHi : ¬ (r < plen) → acc.getD r 0 = 0 := fun hge => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hCons, hCk]
    by_cases hlt : r < plen
    · simp only [hlt, ↓reduceIte]; rw [Int.mul_comm]
    · simp only [hlt, ↓reduceIte, hAccHi hlt]; omega
  · have h1 : nxt.getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have h2 : (0 :: acc).getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    have h3 : acc.getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have h4 : ([ck] : List Int).getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [h1, h2, h3, h4]; omega

public theorem vk_bivres_copy_arr_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dstPtr srcPtr limBv : BitVec 64} {dstCap : Nat} {srcCs : List VkAlgNumModel}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {ml : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc : _}
    (hLimLeCap : limBv.toNat ≤ dstCap) (hLimLeSrc : limBv.toNat ≤ srcCs.length)
    (hSrcLenLt : srcCs.length < 2 ^ 58) (hSrcIn : ∀ x ∈ srcCs, VkAlgNumInArena st x)
    (hm : (VkAlgWordSlots dstPtr (4 * dstCap) ⋆ VkAlgNumArrayAt srcPtr srcCs ⋆ F) ml)
    (hCont : ∀ (dstCs : List VkAlgNumModel) (ml' : Mem 64),
      dstCs.length = limBv.toNat → (∀ x ∈ dstCs, VkAlgNumInArena st x) →
      dstCs.map (vkAlgNumVal st.limbs) = (srcCs.take limBv.toNat).map (vkAlgNumVal st.limbs) →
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
        dstCs.map (vkAlgNumVal st.limbs) = (srcCs.take i.toNat).map (vkAlgNumVal st.limbs) ∧
        (VkNewtonArrTail dstPtr dstCs dstCap ⋆ VkAlgNumArrayAt srcPtr srcCs ⋆ F) mlC)
    (μ := fun (i, ()) => limBv.toNat - i.toNat)
  · fjump
    have h0 := vk_bivres_words_to_nil_arr (cap := dstCap)
      (fperm% hmH.val : (VkAlgWordSlots dstPtr (4 * dstCap) ⋆ _) ml)
    exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, rfl, fperm% h0⟩
  rename_i mlC ihC hCLe dstCs hCLen hCIn hCMap hmC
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
            by rw [hI1, List.map_append, List.map_singleton, hCMap, vkAlgNumVal_zeroPad,
                List.take_add_one, List.getElem?_eq_getElem hSrcI, Option.toList_some,
                List.map_append, List.map_singleton],
            by rw [List.length_append, List.length_singleton]; exact fperm% hmC1⟩
    · ftactic =>
      have hIEq : i.toNat = limBv.toNat := by omega
      exact hCont dstCs mlC (by omega) hCIn (hIEq ▸ hCMap) hmCH.val

public theorem vk_bivres_newton_zero_nxt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr nxtPtr plenBv : BitVec 64} {stN : VkAlgArenaState}
    {F : Mem 64 → Prop} {mlN : Mem 64} {kExit : Expr Val Cont [i64]} {hc : _}
    (hWfN : stN.Wf) (hPlenLe : plenBv.toNat ≤ 32)
    (hmN : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 4 ⋆
            VkAlgWordSlots nxtPtr (4 * 33) ⋆ F) mlN)
    (hCont : ∀ (nxtZ : List VkAlgNumModel) (mlZ : Mem 64),
      nxtZ.length = plenBv.toNat + 1 → (∀ x ∈ nxtZ, VkAlgNumInArena stN x) →
      (∀ r, r < plenBv.toNat + 1 → vkAlgNumVal stN.limbs (nxtZ.getD r default) = 0) →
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
        (∀ r, r < i.toNat → vkAlgNumVal stN.limbs (nxtZ.getD r default) = 0) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stN 4 ⋆
         VkNewtonArrTail nxtPtr nxtZ 33 ⋆ F) mlZ)
    (μ := fun (i, ()) => plenBv.toNat + 1 - i.toNat)
  · fjump
    have h0 := vk_bivres_words_to_nil_arr (cap := 33)
      (fperm% hmNH.val : (VkAlgWordSlots nxtPtr (4 * 33) ⋆ _) mlN)
    exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h,
      fun _ h => by have : (0 : BitVec 64).toNat = 0 := rfl; omega, fperm% h0⟩
  rename_i mlZ ihZ hZLe nxtZ hZLen hZIn hZVal hmZ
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
          refine ⟨by rw [hI1]; omega, nxtZ ++ [⟨stN.len, 0, 0, 0⟩],
            by rw [List.length_append, List.length_singleton, hZLen, hI1],
            vk_bivres_list_snoc_in_arena hZIn (vk_bivres_zero_in_arena hWfN (Nat.le_refl _)),
            fun r hr => ?_,
            by rw [List.length_append, List.length_singleton]; exact fperm% hmZ1H.val⟩
          rw [hI1] at hr
          by_cases hrl : r < i.toNat
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : r < nxtZ.length),
              ← List.getD_eq_getElem?_getD]
            exact hZVal r hrl
          · have hre : r = nxtZ.length := by omega
            subst hre
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]; rfl
    · ftactic =>
      have hIEq : i.toNat = plenBv.toNat + 1 := by omega
      exact hCont nxtZ mlZ (by omega) hZIn (hIEq ▸ hZVal) hmZH.val

public theorem vk_bivres_newton_mulsub_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
      (∀ r, r < plenBv.toNat + 1 → vkAlgNumVal stB.limbs (nxtB.getD r default) =
        vkAlgNumVal stN.limbs (nxtS.getD r default) -
        (if r < plenBv.toNat then
          vkAlgNumVal stN.limbs (accCs.getD r default) * vkAlgNumVal stN.limbs t12
         else 0)) →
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
        VkAlgHide (∀ r, r < plenBv.toNat + 1 → vkAlgNumVal stB.limbs (nxtB.getD r default) =
          vkAlgNumVal stN.limbs (nxtS.getD r default) -
          (if r < i.toNat then
            vkAlgNumVal stN.limbs (accCs.getD r default) * vkAlgNumVal stN.limbs t12
           else 0)) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stB 4 ⋆
         VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
         VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumArrayAt accPtr accCs ⋆
         VkNewtonArrTail nxtPtr nxtB 33 ⋆ F) mlB)
    (μ := fun (i, ()) => plenBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, stN, nxtS, hWfN, vkAlgArenaExtends_refl stN, hNxtLen, hNxtIn,
      ⟨fun r _ => by simp⟩, hmSH.val⟩
  rename_i mlB ihB hBLe stB nxtB hWfB hExtB hBLen hBIn hBVal hmB
  have hmBH : VkAlgHide _ := ⟨hmB⟩; clear hmB
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hBLt : i.toNat < plenBv.toNat := by omega
      have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hAccI : i.toNat < accCs.length := by omega
      have hNxtI : i.toNat < nxtB.length := by omega
      obtain ⟨hAccInB, _⟩ := vkAlgListNumInArena_extends hWfN hWfB hExtB hAccIn
      obtain ⟨hT12InB, hT12ValB⟩ := vkAlgNumInArena_extends hWfN hWfB hExtB hT12In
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
      intro st1 p1 m1 hWf1 hExt1 hInP1 hValP1 hm1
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
      intro st2 p2 m2 hWf2 hExt2 hInP2 hValP2 hm2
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
          refine ⟨by rw [hI1]; omega, st2, nxtB.set i.toNat { p2 with pad := 0 }, hWf2,
            vkAlgArenaExtends_trans hExtB hExtB2, by simp [hBLen],
            vk_bivres_list_set_in_arena hBIn2 (vkAlgNumInArena_zeroPad hInP2), ⟨fun r hr => ?_⟩,
            by unfold VkAlgArenaPrefixAt; simp only [List.length_set]; exact fperm% s14⟩
          rw [vk_br_getD_set _ _ _ _ _ hNxtI, hI1]
          by_cases hre : r = i.toNat
          · subst hre
            simp only [↓reduceIte, vkAlgNumVal_zeroPad, Nat.lt_succ_self, hValP2,
              show ((1 : BitVec 64).toNat % 2 = 1) = True by decide, hValP1, hT12ValB]
            have hAccB := (vkAlgNumInArena_extends hWfN hWfB hExtB
              (hAccIn _ (List.getElem_mem hAccI))).2
            have hNxtB1 := (vkAlgNumInArena_extends hWfB hWf1 hExt1
              (hBIn _ (List.getElem_mem hNxtI))).2
            have hOld := hBVal.val i.toNat (by omega)
            simp only [Nat.lt_irrefl, ↓reduceIte, Int.sub_zero,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNxtI, Option.getD_some] at hOld
            simp only [hNxtB1, hOld, hAccB, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hAccI, Option.getD_some]
          · simp only [hre, ↓reduceIte]
            have hRLt : r < nxtB.length := by omega
            have hRExt := (vkAlgNumInArena_extends hWfB hWf2 hExtB2
              (hBIn _ (List.getElem_mem hRLt))).2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRLt, Option.getD_some,
              hRExt, ← Option.getD_some (a := nxtB[r]'hRLt) (b := default),
              ← List.getElem?_eq_getElem hRLt, ← List.getD_eq_getElem?_getD, hBVal.val r hr]
            by_cases hlt : r < i.toNat
            · simp [hlt, show r < i.toNat + 1 by omega]
            · simp [hlt, show ¬ (r < i.toNat + 1) by omega]
    · ftactic =>
      have hIEq : i.toNat = plenBv.toNat := by omega
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmBH.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mlB)
      exact hCont i stB nxtB mlB hWfB hExtB hBLen hBIn (hIEq ▸ hBVal.val) (fperm% s12)

public theorem vk_bivres_newton_trim_copy_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
      outCs.length ≤ plenBv.toNat →
      vkAlgPoly1Eq (outCs.map (vkAlgNumVal stH.limbs)) (accCs.map (vkAlgNumVal stH.limbs)) →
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
    (inv := fun (pl, ()) mlT => mlH = mlT ∧ pl.toNat ≤ accCs.length ∧
      VkAlgHide (∀ r, pl.toNat ≤ r → (hr : r < accCs.length) → (accCs[r]'hr).len = 0))
    (μ := fun (pl, ()) => pl.toNat)
  · fjump; exact ⟨rfl, by omega, ⟨fun _ h1 h2 => by omega⟩⟩
  rename_i ihT hPlLe hTail0
  apply wp_join_group (ts := []) (P := fun () mF =>
    mlH = mF ∧ (∀ _hp : 0 < pl.toNat, 0 < (accCs[pl.toNat - 1]'(by omega)).len) ∧
    VkAlgHide (∀ r, pl.toNat ≤ r → (hr : r < accCs.length) → (accCs[r]'hr).len = 0))
  · rintro _Jt ⟨⟩ _ ⟨rfl, hTopAcc, hTailFin⟩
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
          outCs.map (vkAlgNumVal stH.limbs) = (accCs.take i.toNat).map (vkAlgNumVal stH.limbs) ∧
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
      exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, fun _ h _ => by simp at h,
        rfl, fperm% hO0⟩
    rename_i mlO ihO hOLe outCs hOLen hOIn hOLenEq hOMap hmO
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
              by rw [hI1, List.map_append, List.map_singleton, hOMap, vkAlgNumVal_zeroPad,
                  List.take_add_one, List.getElem?_eq_getElem hAccI, Option.toList_some,
                  List.map_append, List.map_singleton],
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
      have hOutEq : vkAlgPoly1Eq (outCs.map (vkAlgNumVal stH.limbs))
          (accCs.map (vkAlgNumVal stH.limbs)) := by
        rw [vkAlgPoly1Eq_iff_getD]; intro r
        rw [hOMap, show i.toNat = pl.toNat by omega]
        by_cases hr : r < pl.toNat
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map,
            List.getElem_take]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
          by_cases hra : r < accCs.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hra]),
              Option.getD_some, List.getElem_map]
            exact ((vkAlgNumVal_eq_zero_iff (hAccIn _ (List.getElem_mem hra)).2).mpr
              (hTailFin.val r (by omega) hra)).symm
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
              Option.getD_none]
      rw [hPlBv]; apply vkAlg_wp_store64 okLenO
      exact hQOk outCs _ (by omega) hOutEq
        (vk_bivres_newton_ok_pack hRm hYLenF (by omega) hOutCapLe (by omega) hOIn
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
        · ftactic =>
          have hLen0 := vkAlg_bv64_eq0_nat hRoEl.2.1 (by assumption)
          refine ⟨rfl, by rw [hPm1]; omega, ⟨fun r hr1 hr2 => ?_⟩⟩
          rw [hPm1] at hr1
          by_cases hre : r = pl.toNat - 1
          · subst hre; exact hLen0
          · exact hTail0.val r (by omega) hr2
        · ftactic =>
          exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0), hTail0⟩
    · ftactic =>
      have : (0 : BitVec 64).toNat = 0 := rfl
      exact ⟨rfl, fun hp => by omega, hTail0⟩


#assert_std3 eAdd
#assert_std3 eIdx32
#assert_std3 eTmpIdx
#assert_std3 eChkRc
#assert_std3 vk_bivres_zero_in_arena
#assert_std3 vk_bivres_set_neg_in_arena
#assert_std3 vk_bivres_mat_idx
#assert_std3 vk_bivres_idx_lt
#assert_std3 vk_bivres_list_set_in_arena
#assert_std3 vk_bivres_list_snoc_in_arena
#assert_std3 vk_bivres_numArray_split_to_words
#assert_std3 vk_bivres_drop_ro_elem
#assert_std3 vk_bivres_store_u1_slot
#assert_std3 vk_bivres_store_zero_slot
#assert_std3 vk_bivres_words_to_nil_arr
#assert_std3 vk_bivres_arr_tail_to_words
#assert_std3 vk_bivres_store_zero_snoc
#assert_std3 vk_wp_copy_into_arr
#assert_std3 vk_wp_copy_snoc
#assert_std3 vk_wp_copy_snoc0
#assert_std3 vk_bivres_call_mul_chk
#assert_std3 vk_bivres_call_add_chk
#assert_std3 vk_bivres_call_div_chk
#assert_std3 vk_bivres_bareiss_close_ok
#assert_std3 vk_bivres_bareiss_close_err
#assert_std3 vk_bivres_bareiss_close_err_arr
#assert_std3 vk_bivres_bareiss_last_prep
#assert_std3 vk_bivres_bareiss_last_pack
#assert_std3 vk_bivres_bareiss_last_wp
#assert_std3 VkBareissState
#assert_std3 vk_br_map_getD
#assert_std3 vk_br_getD_set
#assert_std3 VkBrElimInv
#assert_std3 VkBrSwapInv
#assert_std3 vk_br_swap_step
#assert_std3 vk_br_elim_step
#assert_std3 vk_br_k_finish
#assert_std3 vk_br_elim_next_row
#assert_std3 vk_br_swap_finish
#assert_std3 vk_bivres_bareiss_swap_wp
#assert_std3 vk_bivres_p16_open4
#assert_std3 vk_bivres_p16_close4
#assert_std3 vk_bivres_words66_split
#assert_std3 vk_bivres_words66_join
#assert_std3 vk_bivres_newton_err_base
#assert_std3 vk_bivres_newton_err_horner
#assert_std3 vk_bivres_newton_ok_pack
#assert_std3 VkNewtonArrTail
#assert_std3 VkNewtonBase
#assert_std3 VkNewtonHorner
#assert_std3 vk_br_newton_horner_congr
#assert_std3 vk_br_evalInt_of_poly1Eq
#assert_std3 vk_br_newton_step_poly1Eq
#assert_std3 vk_bivres_copy_arr_loop_wp
#assert_std3 vk_bivres_newton_zero_nxt_wp
#assert_std3 vk_bivres_newton_mulsub_loop_wp
#assert_std3 vk_bivres_newton_trim_copy_wp

end LeanQbe.T.Examples.BRep.Proofs
