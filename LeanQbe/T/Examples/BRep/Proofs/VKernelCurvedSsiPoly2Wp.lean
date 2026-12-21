/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Exact Bivariate Polynomial (`VkPoly2`) Heap Algebra & WP Proofs (`VKernelCurvedSsiPoly2Wp`)

Provides:
1. Reusable `VkSsiPoly2BufAt` / `VkSsiPoly2BufSlot` / `VkSsiPoly2RoAt` / `VkSsiArenaAt`
   monotonic-extension, cell-carve/uncarve, & tmp-slot split helpers.
2. FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`)
   Tier-2 WP proofs for the `4` `VkPoly2` micro-kernel functions (fns 5–8):
   - `brep_vkssi_poly2_zero_wp`
   - `brep_vkssi_poly2_trim_wp`
   - `brep_vkssi_poly2_add_scale_wp`
   - `brep_vkssi_poly2_mul_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 0. O(1) Head-Only WP Steppers (Zero Continuation-AST Traversal!) -/

public theorem vkSsi_wp_add64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_sub64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_mul64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_neg64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (-a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64], code := OpCode.neg i64, args := (a, ()) } k) m := hk

public theorem vkSsi_wp_or64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.or i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_lshr64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_shl64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.shl i64, args := (a, b, ()) } k) m := hk

public theorem vkSsi_wp_zext32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.setWidth 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } k) m := hk

public theorem vkSsi_wp_sext32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.signExtend 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (a, ()) } k) m := hk

public theorem vkSsi_wp_trunc64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.setWidth 32 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } k) m := hk

public theorem vkSsi_wp_cmp64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {h : Ty.bool = i64.mask} {a b : Arg Val i64}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (op.evalBits a.val b.val, ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool h, args := (a, b, ()) } k)
      m := hk

public theorem vkSsi_wp_cmp32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {h : Ty.bool = i32.mask} {a b : Arg Val i32}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (op.evalBits a.val b.val, ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i32, i32], code := OpCode.cmp op i32 Ty.bool h, args := (a, b, ()) } k)
      m := hk

public theorem vkSsi_wp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {b : Bool} {t e : Expr Val Cont rs}
    (ht : b = true → wp Γ Q X t m) (he : b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.jnz (Arg.var b) t e) m := ⟨ht, he⟩

public theorem vkSsi_wp_ret1 {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} (h : Q (a.val, ()) m) :
    wp Γ Q X (Expr.ret (a, ())) m := h

public theorem vkSsi_wp_jump {Γ : Env} {rs as : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {J : Cont as} {xs : Tup (Arg Val) as} (h : J (vals xs) m) :
    wp Γ Q X (Expr.jump J xs) m := h

public theorem vkSsi_wp_blk {Γ : Env} {rs as : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {b : Tup Val as → Expr Val Cont rs} {xs : Tup Val as} (h : wp Γ Q X (b xs) m) :
    wp Γ Q X ((Blocks.cons b Blocks.nil).get Member.here xs) m := h

/-! ## 1. `VkSsiPoly2` & `VkSsiArenaAt` Heap Algebra -/

public theorem vkSsi_flatMap_numWords_length (grid : List VkAlgNumModel) :
    (grid.flatMap vkSsiNumWords).length = 4 * grid.length := by
  induction grid with
  | nil => rfl
  | cons n ns ih => simp [List.flatMap_cons, vkSsiNumWords, ih]; omega

/-- Normalize `pad` modulo `2^64` without changing `vkSsiNumWords` or `VkSsiNumInArena`. -/
@[expose] public def vkSsiNumNormPad (n : VkAlgNumModel) : VkAlgNumModel :=
  ⟨n.off, n.len, n.neg, n.pad % 2 ^ 64⟩

public theorem vkSsiNumNormPad_words (n : VkAlgNumModel) :
    vkSsiNumWords (vkSsiNumNormPad n) = vkSsiNumWords n := by
  have h : BitVec.ofNat 64 (n.pad % 2 ^ 64) = BitVec.ofNat 64 n.pad :=
    BitVec.eq_of_toNat_eq (by simp)
  simp only [vkSsiNumWords, vkSsiNumNormPad, h]

public theorem vkSsiNumNormPad_inArena {st : VkAlgArenaState} {n : VkAlgNumModel}
    (h : VkSsiNumInArena st n) : VkSsiNumInArena st (vkSsiNumNormPad n) := h

public theorem vkSsiNumNormPad_u64 {st : VkAlgArenaState} {n : VkAlgNumModel}
    (hwf : st.Wf) (hn : VkSsiNumInArena st n) :
    (vkSsiNumNormPad n).off < 2 ^ 64 ∧ (vkSsiNumNormPad n).len < 2 ^ 64 ∧
    (vkSsiNumNormPad n).neg < 2 ^ 64 ∧ (vkSsiNumNormPad n).pad < 2 ^ 64 := by
  have h1 := hn.1; have h2 := hwf.1; have h3 := hwf.2.1; have h4 := hn.2.2.2.1
  unfold vkAlgMaxCount at h3
  exact ⟨by dsimp [vkSsiNumNormPad]; omega, by dsimp [vkSsiNumNormPad]; omega,
    by dsimp [vkSsiNumNormPad]; omega, Nat.mod_lt _ (by decide)⟩

public theorem vkSsiNumGrid_carve {cPtr : BitVec 64} {grid : List VkAlgNumModel} {idx : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hi : idx < grid.length) (hin : ∀ n ∈ grid, VkSsiNumInArena st n)
    (hm : (array64 cPtr (grid.flatMap vkSsiNumWords) ⋆ F) m) :
    (VkSsiNumAt (cPtr + BitVec.ofNat 64 (32 * idx)) (vkSsiNumNormPad (grid[idx]'hi)) ⋆
      (array64 cPtr ((grid.take idx).flatMap vkSsiNumWords) ⋆
       array64 (cPtr + BitVec.ofNat 64 (32 * (idx + 1)))
         ((grid.drop (idx + 1)).flatMap vkSsiNumWords) ⋆ F)) m := by
  have hsp : grid = grid.take idx ++ [grid[idx]'hi] ++ grid.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx grid).symm
    have h2 : grid.drop idx = (grid[idx]'hi) :: grid.drop (idx + 1) :=
      List.drop_eq_getElem_cons hi
    rw [h2] at h1; exact h1.trans (by simp)
  have hflat : grid.flatMap vkSsiNumWords =
      (grid.take idx).flatMap vkSsiNumWords ++
      (vkSsiNumWords (grid[idx]'hi) ++ (grid.drop (idx + 1)).flatMap vkSsiNumWords) := by
    conv => lhs; rw [hsp]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  rw [hflat, array64_append, vkSsi_flatMap_numWords_length, List.length_take,
    Nat.min_eq_left (by omega), show 8 * (4 * idx) = 32 * idx by omega] at hm
  have h1 : (array64 (cPtr + BitVec.ofNat 64 (32 * idx))
      (vkSsiNumWords (grid[idx]'hi) ++ (grid.drop (idx + 1)).flatMap vkSsiNumWords) ⋆
      (array64 cPtr ((grid.take idx).flatMap vkSsiNumWords) ⋆ F)) m := fperm% hm
  rw [array64_append] at h1
  simp only [vkSsiNumWords, List.length_cons, List.length_nil, vkSsi_bv64_add_ofNat] at h1
  rw [show 32 * idx + 8 * (0 + 1 + 1 + 1 + 1) = 32 * (idx + 1) by omega] at h1
  have h2 : (array64 (cPtr + BitVec.ofNat 64 (32 * idx))
      (vkSsiNumWords (vkSsiNumNormPad (grid[idx]'hi))) ⋆
      (array64 cPtr ((grid.take idx).flatMap vkSsiNumWords) ⋆
       array64 (cPtr + BitVec.ofNat 64 (32 * (idx + 1)))
         ((grid.drop (idx + 1)).flatMap vkSsiNumWords) ⋆ F)) m := by
    rw [vkSsiNumNormPad_words]; exact fperm% h1
  obtain ⟨m1, m2, hu, hdj, ha, hR⟩ := sep_iff.mp h2
  obtain ⟨ho, hl, hn, hp⟩ := vkSsiNumNormPad_u64 hwf (hin _ (List.getElem_mem hi))
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨ho, hl, hn, hp, ha⟩, hR⟩

public theorem vkSsiNumGrid_uncarve {cPtr : BitVec 64} {grid : List VkAlgNumModel} {idx : Nat}
    {res : VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64} (hi : idx < grid.length)
    (hm : (VkSsiNumAt (cPtr + BitVec.ofNat 64 (32 * idx)) res ⋆
      (array64 cPtr ((grid.take idx).flatMap vkSsiNumWords) ⋆
       array64 (cPtr + BitVec.ofNat 64 (32 * (idx + 1)))
         ((grid.drop (idx + 1)).flatMap vkSsiNumWords) ⋆ F)) m) :
    (array64 cPtr ((grid.set idx res).flatMap vkSsiNumWords) ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, ha⟩, hR⟩ := sep_iff.mp hm
  have h2 : (array64 (cPtr + BitVec.ofNat 64 (32 * idx)) (vkSsiNumWords res) ⋆
      (array64 cPtr ((grid.take idx).flatMap vkSsiNumWords) ⋆
       array64 (cPtr + BitVec.ofNat 64 (32 * (idx + 1)))
         ((grid.drop (idx + 1)).flatMap vkSsiNumWords) ⋆ F)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hR⟩
  have hset : grid.set idx res = grid.take idx ++ [res] ++ grid.drop (idx + 1) := by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    have htl : (grid.take idx).length = idx := by simp; omega
    by_cases hlt : k < idx
    · simp only [List.getElem_set_ne (by omega : idx ≠ k), List.append_assoc,
        List.getElem_append_left (by omega : k < (grid.take idx).length), List.getElem_take]
    · by_cases heq : k = idx
      · subst heq
        simp only [List.getElem_set_self, List.append_assoc,
          List.getElem_append_right (by omega : (grid.take k).length ≤ k), htl, Nat.sub_self,
          List.cons_append, List.getElem_cons_zero]
      · have hkG : k < grid.length := by simpa using hk1
        have h1 : (grid.set idx res)[k]'hk1 = grid[k]'hkG := List.getElem_set_ne (by omega) hk1
        have htl2 : (grid.take idx ++ [res]).length = idx + 1 := by simp [htl]
        have h2 : ((grid.take idx ++ [res]) ++ grid.drop (idx + 1))[k]'hk2 =
            (grid.drop (idx + 1))[k - (idx + 1)]'(by simp; omega) := by
          rw [List.getElem_append_right (by omega)]; simp [htl2]
        rw [h1, h2, List.getElem_drop]; congr 1; omega
  rw [hset, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
    array64_append, vkSsi_flatMap_numWords_length, List.length_take, Nat.min_eq_left (by omega),
    show 8 * (4 * idx) = 32 * idx by omega, array64_append]
  simp only [vkSsiNumWords, List.length_cons, List.length_nil, vkSsi_bv64_add_ofNat]
  rw [show 32 * idx + 8 * (0 + 1 + 1 + 1 + 1) = 32 * (idx + 1) by omega]
  exact fperm% h2

public theorem vkSsiNumGrid_load_len {cPtr : BitVec 64} {grid : List VkAlgNumModel} {idx : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hi : idx < grid.length) (hin : ∀ n ∈ grid, VkSsiNumInArena st n)
    (hm : (array64 cPtr (grid.flatMap vkSsiNumWords) ⋆ F) m) :
    loadVal m i64 (cPtr + BitVec.ofNat 64 (32 * idx) + (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (grid[idx]'hi).len) := by
  have hCarve := vkSsiNumGrid_carve hwf hi hin hm
  exact (vkSsiNumAt_to_ro hCarve).2.2.2.2.2.1

public theorem vkSsiPoly2BufAt_extends {p cPtr : BitVec 64} {su : Nat}
    {s1 s2 : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hm : (VkSsiPoly2BufAt p cPtr su s1 ⋆ F) m) :
    (VkSsiPoly2BufAt p cPtr su s2 ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨lu, lv, grid, hlu, hsu, hlv, hgl, hin, ha⟩, hF⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    ⟨lu, lv, grid, hlu, hsu, hlv, hgl, fun n hn => vkSsiNumInArena_extends h1 h2 hext (hin n hn),
     ha⟩, hF⟩

public theorem vkSsiPoly2RoAt_extends {p : BitVec 64} {s1 s2 : VkAlgArenaState} {m : Mem 64}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hm : VkSsiPoly2RoAt p s1 m) : VkSsiPoly2RoAt p s2 m := by
  obtain ⟨cPtr, lu, lv, su, grid, hlu, hsu, hlv, hgl, l0, l1, l2, l3, hcells⟩ := hm
  exact ⟨cPtr, lu, lv, su, grid, hlu, hsu, hlv, hgl, l0, l1, l2, l3,
    fun idx hi => ⟨vkSsiNumInArena_extends h1 h2 hext (hcells idx hi).1, (hcells idx hi).2⟩⟩

public theorem vkSsiPoly2RoAt_lift {p : BitVec 64} {st : VkAlgArenaState} {P : Mem 64 → Prop}
    {mR m : Mem 64} (hm : (P ⋆ Eq mR) m) (hR : VkSsiPoly2RoAt p st mR) :
    VkSsiPoly2RoAt p st m := by
  have hEq : (Eq mR ⋆ P) m := fperm% hm
  obtain ⟨cPtr, lu, lv, su, grid, hlu, hsu, hlv, hgl, l0, l1, l2, l3, hcells⟩ := hR
  exact ⟨cPtr, lu, lv, su, grid, hlu, hsu, hlv, hgl,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    fun idx hi => ⟨(hcells idx hi).1, vkSsiNumRoAt_lift hm (hcells idx hi).2⟩⟩

public theorem vkSsiPoly2BufAt_to_slot {p cPtr : BitVec 64} {su : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiPoly2BufAt p cPtr su st ⋆ F) m) :
    (VkSsiPoly2BufSlot p cPtr su ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨lu, lv, grid, _, hsu, _, hgl, _, ha⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨mH, mC, hu1, hdj1, hH, hC⟩ := sep_iff.mp ha
  refine sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, hsu,
    sep_iff.mpr ⟨mH, mC, hu1, hdj1, hH,
      ⟨grid.flatMap vkSsiNumWords, by rw [vkSsi_flatMap_numWords_length, hgl], hC⟩⟩⟩, hF⟩

public theorem vkSsiPoly2BufAt_to_ro {p cPtr : BitVec 64} {su : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hwf : st.Wf)
    (hm : (VkSsiPoly2BufAt p cPtr su st ⋆ F) m) :
    VkSsiPoly2RoAt p st m := by
  obtain ⟨m1, m2, hu, hdj, ⟨lu, lv, grid, hlu, hsu, hlv, hgl, hin, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
      (array64 cPtr (grid.flatMap vkSsiNumWords) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : ((_ ⋆ _) ⋆ F) m)
  have l0 := loadVal_array64 (i := 0) (by simp) h1
  have l1 := loadVal_array64 (i := 1) (by simp) h1
  have l2 := loadVal_array64 (i := 2) (by simp) h1
  have l3 := loadVal_array64 (i := 3) (by simp) h1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero,
    BitVec.add_zero] at l0 l1 l2 l3
  refine ⟨cPtr, lu, lv, su, grid.map vkSsiNumNormPad, hlu, hsu, hlv, by simp [hgl],
    l0, l1, l2, l3, fun idx hi => ?_⟩
  have hi' : idx < grid.length := by simpa using hi
  rw [List.getElem_map]
  refine ⟨vkSsiNumNormPad_inArena (hin _ (List.getElem_mem hi')), ?_⟩
  exact vkSsiNumAt_to_ro (vkSsiNumGrid_carve hwf hi' hin (fperm% h1))

public theorem vkSsiArenaAt_split_tmp2 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ F) m) :
    (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiNumSlot tmpPtr ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
      VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ F) m := by
  have h1 : (VkSsiWordSlots tmpPtr (4 + (4 + 56)) ⋆
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F)) m := fperm% [VkSsiArenaAt] hm
  have h2 := vkSsiWordSlots_split_sep h1
  have h3 : (VkSsiWordSlots (tmpPtr + (32 : BitVec 64)) (4 + 56) ⋆
      (VkSsiNumSlot tmpPtr ⋆ (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F))) m :=
    fperm% [VkSsiNumSlot] h2
  have h4 := vkSsiWordSlots_split_sep h3
  rw [show tmpPtr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * 4) = tmpPtr + (64 : BitVec 64) by
    rw [BitVec.add_assoc]; congr 1] at h4
  exact fperm% [VkSsiNumSlot] h4

public theorem vkSsiArenaAt_join_tmp2 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiNumSlot tmpPtr ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
      VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ F) m) :
    (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ F) m := by
  have h1 : (VkSsiWordSlots (tmpPtr + (32 : BitVec 64)) 4 ⋆
      VkSsiWordSlots (tmpPtr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * 4)) 56 ⋆
      (VkSsiNumSlot tmpPtr ⋆ (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F))) m := by
    rw [show tmpPtr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * 4) = tmpPtr + (64 : BitVec 64) by
      rw [BitVec.add_assoc]; congr 1]
    exact fperm% [VkSsiNumSlot] hm
  have h2 := vkSsiWordSlots_join_sep h1
  have h3 : (VkSsiWordSlots tmpPtr 4 ⋆
      VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (8 * 4)) 60 ⋆
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F)) m := fperm% [VkSsiNumSlot] h2
  have h4 := vkSsiWordSlots_join_sep h3
  exact fperm% [VkSsiArenaAt] h4

public theorem vkSsiArenaAt_load_tmp {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ F) m) :
    loadVal m i64 (arenaPtr + (24 : BitVec 64)) = some tmpPtr := by
  obtain ⟨_, hOpen⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hm : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  exact (vkSsiArenaHdr_loads (fperm% hOpen : (array64 arenaPtr _ ⋆ _) m)).2.2.2

public theorem vkSsi_poly2_hdr_loads {p cPtr : BitVec 64} {lu lv su : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆ F) m) :
    loadVal m i64 p = some cPtr ∧
    loadVal m i64 (p + (8 : BitVec 64)) = some (BitVec.ofNat 64 lu) ∧
    loadVal m i64 (p + (16 : BitVec 64)) = some (BitVec.ofNat 64 lv) ∧
    loadVal m i64 (p + (24 : BitVec 64)) = some (BitVec.ofNat 64 su) := by
  have l0 := loadVal_array64 (i := 0) (by simp) hm
  have l1 := loadVal_array64 (i := 1) (by simp) hm
  have l2 := loadVal_array64 (i := 2) (by simp) hm
  have l3 := loadVal_array64 (i := 3) (by simp) hm
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero,
    BitVec.add_zero] at l0 l1 l2 l3
  exact ⟨l0, l1, l2, l3⟩

private theorem vkSsi_wp_store_poly2_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p : BitVec 64} {ws : List (BitVec 64)} {i : Nat} {off v : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hi : i < ws.length) (hoff : off = BitVec.ofNat 64 (8 * i) := by decide)
    (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set i v) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (p + off)) k) m := by
  rw [hoff]
  obtain ⟨ok, hm'⟩ := store_array64 v hi hm
  dsimp only [wp, Arg.val]; exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_wp_store_poly2_hdr_imm {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p : BitVec 64} {ws : List (BitVec 64)} {i : Nat} {off v : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hi : i < ws.length) (hoff : off = BitVec.ofNat 64 (8 * i) := by decide)
    (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set i v) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var (p + off)) k) m := by
  rw [hoff]
  obtain ⟨ok, hm'⟩ := store_array64 v hi hm
  dsimp only [wp, Arg.val]; exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_addr_cell32 (base idx : BitVec 64) :
    base + idx * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * idx.toNat) := by
  have h1 : (32 : BitVec 64) = BitVec.ofNat 64 (8 * 4) := by decide
  rw [h1, vkSsi_addr_stride, show 8 * (4 * idx.toNat) = 32 * idx.toNat by omega]

private theorem vkSsi_addr_cell32_off (base idx : BitVec 64) (k : Nat) :
    base + idx * (32 : BitVec 64) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (32 * idx.toNat) + BitVec.ofNat 64 (8 * k) := by
  rw [vkSsi_addr_cell32]

private theorem vkSsi_poly2_idx_bv {su : Nat} {jBv iBv : BitVec 64}
    (hsu : su ≤ vkAlgMaxBivLen) (hj : jBv.toNat < vkAlgMaxBivLen) (hi : iBv.toNat < su) :
    (jBv * BitVec.ofNat 64 su + iBv).toNat = jBv.toNat * su + iBv.toNat ∧
    jBv.toNat * su + iBv.toNat < vkAlgMaxBivLen * su := by
  have hsuEq : (BitVec.ofNat 64 su).toNat = su :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hProd : jBv.toNat * su ≤ vkAlgMaxBivLen * vkAlgMaxBivLen :=
    Nat.mul_le_mul (by omega) (by omega)
  have hMul : (jBv * BitVec.ofNat 64 su).toNat = jBv.toNat * su := by
    rw [BitVec.toNat_mul, hsuEq, Nat.mod_eq_of_lt (by unfold vkAlgMaxBivLen at *; omega)]
  have hAdd : (jBv * BitVec.ofNat 64 su + iBv).toNat = jBv.toNat * su + iBv.toNat := by
    rw [vkSsi_bv64_add_toNat (by unfold vkAlgMaxBivLen at *; omega), hMul]
  have hBnd : jBv.toNat * su + iBv.toNat < vkAlgMaxBivLen * su := by
    have h1 : (jBv.toNat + 1) * su ≤ vkAlgMaxBivLen * su := Nat.mul_le_mul_right su (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  exact ⟨hAdd, hBnd⟩

private theorem vkSsi_sext0_mul32 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (32 : BitVec 64) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) * (32 : BitVec 64) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem vkSsi_sext1_mul32 (p : BitVec 64) :
    p + BitVec.signExtend 64 (1 : BitVec 32) * (32 : BitVec 64) = p + (32 : BitVec 64) := by
  rw [show BitVec.signExtend 64 (1 : BitVec 32) * (32 : BitVec 64) = 32 by decide]

private theorem vkSsi_sext3_mul32 (p : BitVec 64) :
    p + BitVec.signExtend 64 (3 : BitVec 32) * (32 : BitVec 64) = p + (96 : BitVec 64) := by
  rw [show BitVec.signExtend 64 (3 : BitVec 32) * (32 : BitVec 64) = 96 by decide]

/-! ## 2. `brep_vkssi_poly2_zero` & `brep_vkssi_poly2_trim` WP Proofs (fns 5–6) -/

/-- 5. [Tier 2] `brep_vkssi_poly2_zero` zero-initialization WP. -/
public theorem brep_vkssi_poly2_zero_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiPoly2ZeroSpec xs m Q X →
      Func.wp Γ brep_vkssi_poly2_zero.body xs m Q X := by
  dsimp [brep_vkssi_poly2_zero]
  rintro ⟨pPtr, suBv, ⟨⟩⟩ m Q X ⟨cPtr, st, R, hsuLe, hwf, hm0, hQ⟩
  obtain ⟨m1, m2, hu, hdj, ⟨oldLu, oldLv, _, ha⟩, hR⟩ := sep_iff.mp hm0
  have hmOpen : (array64 pPtr [cPtr, oldLu, oldLv, BitVec.ofNat 64 suBv.toNat] ⋆
      VkSsiWordSlots cPtr (4 * (vkAlgMaxBivLen * suBv.toNat)) ⋆ R) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hR⟩ : ((_ ⋆ _) ⋆ R) m)
  have hSuEq : BitVec.ofNat 64 suBv.toNat = suBv := by simp
  have hTotEq : ((13 : BitVec 64) * suBv).toNat = vkAlgMaxBivLen * suBv.toNat := by
    rw [BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
      Nat.mod_eq_of_lt (by unfold vkAlgMaxBivLen at *; omega)]
    rfl
  unfold Func.wp brep_vkssi_poly2_zero_body
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_poly2_hdr_imm (i := 1) (off := 8#64) (by simp) (by decide)
    (fperm% hmOpen : (array64 pPtr _ ⋆ _) m); intro m1 hm1
  simp only [List.set_cons_succ, List.set_cons_zero] at hm1
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_poly2_hdr_imm (i := 2) (off := 16#64) (by simp) (by decide) hm1
  intro m2 hm2
  simp only [List.set_cons_succ, List.set_cons_zero] at hm2
  dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  apply vkSsi_wp_store_poly2_hdr (i := 3) (off := 24#64) (by simp) (by decide) hm2
  intro m3 hm3
  simp only [List.set_cons_succ, List.set_cons_zero] at hm3
  rw [← hSuEq] at hm3
  have hSuTo : (BitVec.ofNat 64 suBv.toNat).toNat = suBv.toNat := by simp
  rw [hSuTo] at hm3
  apply vkSsi_wp_mul64
  floop_inv
    (inv := fun (kBv, ()) ml =>
      kBv.toNat ≤ vkAlgMaxBivLen * suBv.toNat ∧
      (array64 pPtr [cPtr, (0 : BitVec 64), (0 : BitVec 64), BitVec.ofNat 64 suBv.toNat] ⋆
       array64 cPtr ((List.replicate kBv.toNat ⟨0, 0, 0, 0⟩).flatMap vkSsiNumWords) ⋆
       VkSsiWordSlots (cPtr + BitVec.ofNat 64 (32 * kBv.toNat))
         (4 * (vkAlgMaxBivLen * suBv.toNat - kBv.toNat)) ⋆ R) ml)
    (μ := fun (kBv, ()) => vkAlgMaxBivLen * suBv.toNat - kBv.toNat)
  · fjump
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.replicate_zero, List.flatMap_nil,
      array64_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    exact fperm% hm3
  rename_i ml ihK hkLe hmK
  constructor
  · intro hKLt
    have hkLt : kBv.toNat < vkAlgMaxBivLen * suBv.toNat := by
      have h := vkSsi_ult_true hKLt
      dsimp only [Arg.val] at h
      rwa [hTotEq] at h
    have hldC := (vkSsi_poly2_hdr_loads (fperm% hmK : (array64 pPtr _ ⋆ _) ml)).1
    have hSp : (VkSsiWordSlots (cPtr + BitVec.ofNat 64 (32 * kBv.toNat))
        (4 + 4 * (vkAlgMaxBivLen * suBv.toNat - (kBv.toNat + 1))) ⋆
        (array64 pPtr [cPtr, (0 : BitVec 64), (0 : BitVec 64), BitVec.ofNat 64 suBv.toNat] ⋆
         array64 cPtr ((List.replicate kBv.toNat ⟨0, 0, 0, 0⟩).flatMap vkSsiNumWords) ⋆ R)) ml := by
      rw [show 4 + 4 * (vkAlgMaxBivLen * suBv.toNat - (kBv.toNat + 1)) =
        4 * (vkAlgMaxBivLen * suBv.toNat - kBv.toNat) by omega]
      exact fperm% hmK
    have hSp2 := vkSsiWordSlots_split_sep hSp
    rw [vkSsi_bv64_add_ofNat, show 32 * kBv.toNat + 8 * 4 = 32 * (kBv.toNat + 1) by omega] at hSp2
    obtain ⟨ok0, ok1, ok2, ok3, hmCell⟩ :=
      vkSsiNumSlot_store ⟨0, 0, 0, 0⟩ (by decide)
        (fperm% [VkSsiNumSlot] hSp2 :
          (VkSsiNumSlot (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) ⋆ _) ml)
    have hAddr := vkSsi_addr_cell32 cPtr kBv
    have hk1 := vkSsi_bv64_add1_toNat (x := kBv) (by unfold vkAlgMaxBivLen at *; omega)
    have hCellArr : ∀ mC,
        (VkSsiNumAt (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) ⟨0, 0, 0, 0⟩ ⋆
          (VkSsiWordSlots (cPtr + BitVec.ofNat 64 (32 * (kBv.toNat + 1)))
            (4 * (vkAlgMaxBivLen * suBv.toNat - (kBv.toNat + 1))) ⋆
           (array64 pPtr [cPtr, (0 : BitVec 64), (0 : BitVec 64), BitVec.ofNat 64 suBv.toNat] ⋆
            array64 cPtr ((List.replicate kBv.toNat ⟨0, 0, 0, 0⟩).flatMap vkSsiNumWords) ⋆ R)))
          mC →
        (array64 cPtr ((List.replicate (kBv.toNat + 1) ⟨0, 0, 0, 0⟩).flatMap vkSsiNumWords) ⋆
          (array64 pPtr [cPtr, (0 : BitVec 64), (0 : BitVec 64), BitVec.ofNat 64 suBv.toNat] ⋆
           VkSsiWordSlots (cPtr + BitVec.ofNat 64 (32 * (kBv.toNat + 1)))
             (4 * (vkAlgMaxBivLen * suBv.toNat - (kBv.toNat + 1))) ⋆ R)) mC := by
      intro mC hmC
      obtain ⟨mA, mB, huA, hdjA, ⟨_, _, _, _, hArr⟩, hB⟩ := sep_iff.mp hmC
      have hRep : List.replicate (kBv.toNat + 1) (⟨0, 0, 0, 0⟩ : VkAlgNumModel) =
          List.replicate kBv.toNat ⟨0, 0, 0, 0⟩ ++ [⟨0, 0, 0, 0⟩] := List.replicate_succ'
      rw [hRep, List.flatMap_append, List.flatMap_singleton, array64_append,
        vkSsi_flatMap_numWords_length, List.length_replicate,
        show 8 * (4 * kBv.toNat) = 32 * kBv.toNat by omega]
      exact fperm% (sep_iff.mpr ⟨mA, mB, huA, hdjA, hArr, hB⟩ : (array64 _ _ ⋆ _) mC)
    have hCellArr' := hCellArr _ (fperm% hmCell)
    have hldC1 : loadVal (storeMem ml i64 (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 0#64)
        i64 pPtr = some cPtr := by
      obtain ⟨_, hm1'⟩ := vkSsiWordSlots_store 0#64 (i := 0) (by decide)
        (fperm% hSp2 : (VkSsiWordSlots (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 4 ⋆ _) ml)
      simp only [Nat.mul_zero, BitVec.add_zero] at hm1'
      exact (vkSsi_poly2_hdr_loads (fperm% hm1' : (array64 pPtr _ ⋆ _) _)).1
    have hldC2 : loadVal (storeMem
        (storeMem ml i64 (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 0#64)
        i64 (cPtr + BitVec.ofNat 64 (32 * kBv.toNat) + 8#64) 0#64) i64 pPtr = some cPtr := by
      obtain ⟨_, hm1'⟩ := vkSsiWordSlots_store 0#64 (i := 0) (by decide)
        (fperm% hSp2 : (VkSsiWordSlots (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 4 ⋆ _) ml)
      simp only [Nat.mul_zero, BitVec.add_zero] at hm1'
      obtain ⟨_, hm2'⟩ := vkSsiWordSlots_store 0#64 (i := 1) (by decide) hm1'
      exact (vkSsi_poly2_hdr_loads (fperm% hm2' : (array64 pPtr _ ⋆ _) _)).1
    have hldC3 : loadVal (storeMem (storeMem
        (storeMem ml i64 (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 0#64)
        i64 (cPtr + BitVec.ofNat 64 (32 * kBv.toNat) + 8#64) 0#64)
        i64 (cPtr + BitVec.ofNat 64 (32 * kBv.toNat) + 16#64) 0#64) i64 pPtr = some cPtr := by
      obtain ⟨_, hm1'⟩ := vkSsiWordSlots_store 0#64 (i := 0) (by decide)
        (fperm% hSp2 : (VkSsiWordSlots (cPtr + BitVec.ofNat 64 (32 * kBv.toNat)) 4 ⋆ _) ml)
      simp only [Nat.mul_zero, BitVec.add_zero] at hm1'
      obtain ⟨_, hm2'⟩ := vkSsiWordSlots_store 0#64 (i := 1) (by decide) hm1'
      obtain ⟨_, hm3'⟩ := vkSsiWordSlots_store 0#64 (i := 2) (by decide) hm2'
      exact (vkSsi_poly2_hdr_loads (fperm% hm3' : (array64 pPtr _ ⋆ _) _)).1
    dsimp only [wp_let, wp_load, wp_store, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
    refine ⟨cPtr, hldC, ?_⟩; rw [hAddr]
    refine ⟨ok0, cPtr, hldC1, ?_⟩; rw [hAddr]
    refine ⟨ok1, cPtr, hldC2, ?_⟩; rw [hAddr]
    refine ⟨ok2, cPtr, hldC3, ?_⟩; rw [hAddr]
    exact ⟨ok3, ihK (kBv + 1#64, ()) _ (by dsimp only; omega) ⟨by dsimp only; omega, by
      dsimp only; rw [hk1]; exact fperm% hCellArr'⟩⟩
  · intro hKGe
    have hkEq : kBv.toNat = vkAlgMaxBivLen * suBv.toNat := by
      dsimp only [Arg.val] at hKGe; have := vkSsi_ult_false hKGe; rw [hTotEq] at this; omega
    simp only [wp_ret, vals, Arg.val]
    rw [hkEq, Nat.sub_self, Nat.mul_zero, vkSsiWordSlots_zero] at hmK
    have hmFin : ((array64 pPtr
        [cPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 suBv.toNat] ⋆
        array64 cPtr ((List.replicate (vkAlgMaxBivLen * suBv.toNat) ⟨0, 0, 0, 0⟩).flatMap
          vkSsiNumWords)) ⋆ R) ml := fperm% hmK
    obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp hmFin
    exact hQ ml (sep_iff.mpr ⟨mA, mB, huA, hdjA,
      ⟨0, 0, List.replicate (vkAlgMaxBivLen * suBv.toNat) ⟨0, 0, 0, 0⟩,
       Nat.zero_le _, hsuLe, Nat.zero_le _, List.length_replicate,
       fun n hn => by rw [List.mem_replicate.mp hn |>.2]; exact vkSsiNumInArena_zero st,
       hA⟩, hB⟩)

/-- 6. [Tier 2] `brep_vkssi_poly2_trim` canonical degree-trimming WP. -/
public theorem brep_vkssi_poly2_trim_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiPoly2TrimSpec xs m Q X →
      Func.wp Γ brep_vkssi_poly2_trim.body xs m Q X := by
  dsimp [brep_vkssi_poly2_trim]
  rintro ⟨pPtr, ⟨⟩⟩ m Q X ⟨cPtr, su, st, R, hm0, hQ⟩
  obtain ⟨m1, m2, hu, hdj, ⟨lu, lv, grid, hluLe, hsuLe, hlvLe, hgl, hin, ha⟩, hR⟩ := sep_iff.mp hm0
  have hmOpen : (array64 pPtr [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
      array64 cPtr (grid.flatMap vkSsiNumWords) ⋆ R) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hR⟩ : ((_ ⋆ _) ⋆ R) m)
  obtain ⟨hldC, hldLu, hldLv, hldSu⟩ :=
    vkSsi_poly2_hdr_loads (fperm% hmOpen : (array64 pPtr _ ⋆ _) m)
  have hluEq : (BitVec.ofNat 64 lu).toNat = lu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hlvEq : (BitVec.ofNat 64 lv).toNat = lv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  unfold Func.wp brep_vkssi_poly2_trim_body
  dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  refine ⟨_, hldSu, ?_⟩
  floop_inv
    (inv := fun (muBv, mvBv, jBv, ()) ml =>
      ml = m ∧ muBv.toNat ≤ lu ∧ mvBv.toNat ≤ lv ∧ jBv.toNat ≤ lv)
    (μ := fun (_, _, jBv, ()) => lv - jBv.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  rename_i ihJ hmuLe hmvLe hjLe
  dsimp only [wp_let, wp_load, wp_jnz, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals,
    Arg.val]
  refine ⟨_, hldLv, ?_, ?_⟩
  · intro hJLt
    have hjLt : jBv.toNat < lv := by simpa [hlvEq] using vkSsi_ult_true hJLt
    have hj1 := vkSsi_bv64_add1_toNat (x := jBv) (by unfold vkAlgMaxBivLen at *; omega)
    floop_inv
      (inv := fun (mu2Bv, mv2Bv, iBv, ()) mlI =>
        mlI = m ∧ mu2Bv.toNat ≤ lu ∧ mv2Bv.toNat ≤ lv ∧ iBv.toNat ≤ lu)
      (μ := fun (_, _, iBv, ()) => lu - iBv.toNat)
    · fjump; exact ⟨rfl, hmuLe, hmvLe, Nat.zero_le _⟩
    rename_i ihI hmu2Le hmv2Le hiLe
    dsimp only [wp_let, wp_load, wp_jnz, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals,
      Arg.val]
    refine ⟨_, hldLu, ?_, ?_⟩
    · intro hILt
      have hiLt : iBv.toNat < lu := by simpa [hluEq] using vkSsi_ult_true hILt
      have hi1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkAlgMaxBivLen at *; omega)
      obtain ⟨hIdxEq, hIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jBv) (iBv := iBv) hsuLe
        (by omega) (by omega)
      have hldLen : loadVal m i64
          (cPtr + (jBv * BitVec.ofNat 64 su + iBv) * (32 : BitVec 64) + (8 : BitVec 64)) =
          some (BitVec.ofNat 64 (grid[jBv.toNat * su + iBv.toNat]'(by omega)).len) := by
        rw [vkSsi_addr_cell32, hIdxEq]
        have hcarve : (array64 cPtr (grid.flatMap vkSsiNumWords) ⋆ _) m := fperm% hmOpen
        have hidx4 :
            4 * (jBv.toNat * su + iBv.toNat) + 1 < (grid.flatMap vkSsiNumWords).length := by
          rw [vkSsi_flatMap_numWords_length, hgl]; omega
        have hl := loadVal_array64 (i := 4 * (jBv.toNat * su + iBv.toNat) + 1) hidx4 hcarve
        have hA : cPtr + BitVec.ofNat 64 (8 * (4 * (jBv.toNat * su + iBv.toNat) + 1)) =
            cPtr + BitVec.ofNat 64 (32 * (jBv.toNat * su + iBv.toNat)) + (8 : BitVec 64) := by
          rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, vkSsi_bv64_add_ofNat]
          congr 1; congr 1; omega
        rw [hA] at hl
        have hGet : (grid.flatMap vkSsiNumWords)[4 * (jBv.toNat * su + iBv.toNat) + 1]'hidx4 =
            BitVec.ofNat 64 (grid[jBv.toNat * su + iBv.toNat]'(by omega)).len := by
          let idx := jBv.toNat * su + iBv.toNat
          have hsp : grid = grid.take idx ++ [grid[idx]'(by omega)] ++ grid.drop (idx + 1) := by
            have h1 := (List.take_append_drop idx grid).symm
            have h2 : grid.drop idx = (grid[idx]'(by omega)) :: grid.drop (idx + 1) :=
              List.drop_eq_getElem_cons (by omega)
            rw [h2] at h1; exact h1.trans (by simp)
          have htl : ((grid.take idx).flatMap vkSsiNumWords).length = 4 * idx := by
            rw [vkSsi_flatMap_numWords_length, List.length_take, Nat.min_eq_left (by omega)]
          have hflat : grid.flatMap vkSsiNumWords =
              (grid.take idx).flatMap vkSsiNumWords ++
              (vkSsiNumWords (grid[idx]'(by omega)) ++
                (grid.drop (idx + 1)).flatMap vkSsiNumWords) := by
            conv => lhs; rw [hsp]
            rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          simp only [hflat]
          rw [List.getElem_append_right (by omega),
            List.getElem_append_left (by simp [vkSsiNumWords, htl]; omega)]
          simp [vkSsiNumWords, htl, idx]
        rwa [hGet] at hl
      apply wp_join_group (ts := [i64, i64]) (P := fun (mu'Bv, mv'Bv, ()) ml' =>
        ml' = m ∧ mu'Bv.toNat ≤ lu ∧ mv'Bv.toNat ≤ lv)
      · rintro _J ⟨mu'Bv, mv'Bv, ⟨⟩⟩ ml' ⟨rfl, hmu', hmv'⟩
        simp only [Blocks.get]
        dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
        exact ihI (mu'Bv, mv'Bv, iBv + 1#64, ()) ml' (by dsimp only; omega)
          ⟨rfl, by dsimp only; exact hmu', by dsimp only; exact hmv', by dsimp only; omega⟩
      · intro J hJ
        dsimp only [wp_let, wp_load, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp,
          CmpOp.evalBits, vals, Arg.val]
        refine ⟨cPtr, hldC, _, hldLen, ?_, fun _ => hJ (mu2Bv, mv2Bv, ()) m ⟨rfl, hmu2Le, hmv2Le⟩⟩
        intro _
        apply wp_join_group (ts := [i64]) (P := fun (mu'Bv, ()) ml1 =>
          ml1 = m ∧ mu'Bv.toNat ≤ lu)
        · rintro _Ju ⟨mu'Bv, ⟨⟩⟩ ml1 ⟨rfl, hmu'⟩
          apply wp_join_group (ts := [i64]) (P := fun (mv'Bv, ()) ml2 =>
            ml2 = ml1 ∧ mv'Bv.toNat ≤ lv)
          · rintro _Jv ⟨mv'Bv, ⟨⟩⟩ ml2 ⟨rfl, hmv'⟩
            simp only [Blocks.get, wp_jump, vals, Arg.val]
            exact hJ (mu'Bv, mv'Bv, ()) ml2 ⟨rfl, hmu', hmv'⟩
          · intro Jv hJv
            dsimp only [wp_let, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp,
              CmpOp.evalBits, vals, Arg.val]
            have hj1' : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1 := hj1
            exact ⟨fun _ => hJv _ ml1 ⟨rfl, by omega⟩, fun _ => hJv _ ml1 ⟨rfl, hmv2Le⟩⟩
        · intro Ju hJu
          dsimp only [wp_let, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits,
            vals, Arg.val]
          have hi1' : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 := hi1
          exact ⟨fun _ => hJu _ m ⟨rfl, by omega⟩, fun _ => hJu _ m ⟨rfl, hmu2Le⟩⟩
    · intro _
      simp only [wp_jump, vals, Arg.val]
      exact ihJ (mu2Bv, mv2Bv, jBv + 1#64, ()) m (by dsimp only; omega)
        ⟨rfl, by dsimp only; exact hmu2Le, by dsimp only; exact hmv2Le, by dsimp only; omega⟩
  · intro _
    apply vkSsi_wp_store_poly2_hdr (i := 1) (off := 8#64) (by simp) (by decide)
      (fperm% hmOpen : (array64 pPtr _ ⋆ _) m); intro m1 hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at hm1
    dsimp only [wp_let, Op.wp, OpCode.wp, lift2, vals, Arg.val]
    apply vkSsi_wp_store_poly2_hdr (i := 2) (off := 16#64) (by simp) (by decide) hm1
    intro m2 hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at hm2
    simp only [wp_ret, vals, Arg.val]
    have hmuEq : muBv = BitVec.ofNat 64 muBv.toNat := by simp
    have hmvEq : mvBv = BitVec.ofNat 64 mvBv.toNat := by simp
    rw [hmuEq, hmvEq] at hm2
    have hmFin : ((array64 pPtr
        [cPtr, BitVec.ofNat 64 muBv.toNat, BitVec.ofNat 64 mvBv.toNat, BitVec.ofNat 64 su] ⋆
        array64 cPtr (grid.flatMap vkSsiNumWords)) ⋆ R) m2 := fperm% hm2
    obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp hmFin
    exact hQ m2 (sep_iff.mpr ⟨mA, mB, huA, hdjA,
      ⟨muBv.toNat, mvBv.toNat, grid, by omega, hsuLe, by omega, hgl, hin, hA⟩, hB⟩)

/-! ## 3. `brep_vkssi_poly2_add_scale` & `brep_vkssi_poly2_mul` WP Proofs (fns 7–8) -/

/-- 7. [Tier 2] `brep_vkssi_poly2_add_scale` bivariate linear-combination WP. -/
public theorem brep_vkssi_poly2_add_scale_wp (Γ : Env)
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec) :
    ∀ xs m Q X, brepVkSsiPoly2AddScaleSpec xs m Q X →
      Func.wp Γ brep_vkssi_poly2_add_scale.body xs m Q X := by
  dsimp [brep_vkssi_poly2_add_scale]
  rintro ⟨arenaPtr, dstPtr, srcPtr, scaleBv, flipBv, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, dstCPtr, dstSu, st, R, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufAt dstPtr dstCPtr dstSu st ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨sCPtr, sLu, sLv, sSu, sGrid, hsLuLe, hsSuLe, hsLvLe, hsGl,
    hsLdC, hsLdLu, hsLdLv, hsLdSu, hsCells⟩ := hRoR mR hRm
  have hRoSrc : VkSsiPoly2RoAt srcPtr st mR :=
    ⟨sCPtr, sLu, sLv, sSu, sGrid, hsLuLe, hsSuLe, hsLvLe, hsGl,
      hsLdC, hsLdLu, hsLdLv, hsLdSu, hsCells⟩
  have hSLuEq : (BitVec.ofNat 64 sLu).toNat = sLu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hSLvEq : (BitVec.ofNat 64 sLv).toNat = sLv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hRet1 : Q (1#64, ()) m :=
    hQ 1#64 st m (Or.inl rfl) hwf0 (vkSsiArenaExtends_refl st) (vkSsi_sep_eq_to_pred hRm hmEq)
  have hRet5 : Q (5#64, ()) m :=
    hQ 5#64 st m (Or.inr rfl) hwf0 (vkSsiArenaExtends_refl st) (vkSsi_sep_eq_to_pred hRm hmEq)
  have hEqM : (Eq mR ⋆ _) m := fperm% hmEq
  have hLdSLu := loadVal_frame hEqM hsLdLu
  have hLdSLv := loadVal_frame hEqM hsLdLv
  have hLdSSu := loadVal_frame hEqM hsLdSu
  have hLdSC := loadVal_frame hEqM hsLdC
  obtain ⟨_, _, _, _, ⟨dLu0, dLv0, dGrid0, hdLu0, hdSuLe, hdLv0, hdGl0, hdIn0, hdArr0⟩, _⟩ :=
    sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st ⋆ _) m)
  have hDSuEq : (BitVec.ofNat 64 dstSu).toNat = dstSu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hLdDSu : loadVal m i64 (dstPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 dstSu) := by
    obtain ⟨m1, m2, hu1, hdj1, ⟨_, _, _, _, _, _, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st ⋆ _) m)
    have h1 : (array64 dstPtr _ ⋆ _) m :=
      fperm% (sep_iff.mpr ⟨m1, m2, hu1, hdj1, ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m)
    exact (vkSsi_poly2_hdr_loads h1).2.2.2
  have hLdTmp := vkSsiArenaAt_load_tmp (fperm% hmEq : (VkSsiArenaAt _ _ _ _ ⋆ _) m)
  unfold Func.wp brep_vkssi_poly2_add_scale_body
  dsimp only [wp_let, wp_jnz, wp_ret, wp_load, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits,
    vals, Arg.val]
  refine ⟨fun _ => hRet1, fun _ =>
    ⟨_, hLdSLu, fun _ => hRet1, fun _ =>
      ⟨_, hLdSLv, fun _ => hRet1, fun _ =>
        ⟨_, hLdSLu, _, hLdDSu, fun _ => hRet5, fun hLuOk =>
          ⟨_, hLdSLv, fun _ => hRet5, fun _ => ⟨_, hLdTmp, ?_⟩⟩⟩⟩⟩⟩
  have hsLuLeDst : sLu ≤ dstSu := by
    have h := vkSsi_ugt_false hLuOk; rwa [hSLuEq, hDSuEq] at h
  have hSp := vkSsiArenaAt_split_tmp2 (fperm% hmEq : (VkSsiArenaAt _ _ _ _ ⋆ _) m)
  apply wp_call_of_spec; apply hFromI64
  dsimp only [vals, Arg.val, brepVkSsiBiFromI64Spec]
  rw [vkSsi_sext0_mul32]
  refine ⟨limbsPtr, tmpPtr, st,
    VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆ VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆
      VkSsiPoly2BufAt dstPtr dstCPtr dstSu st ⋆ Eq mR,
    fperm% hSp, fun rc1 st1 m1 hrc1 hwf1 hext1 hOk1 hCap1 => ?_⟩
  dsimp only [wp_let, wp_jnz, wp_ret, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals,
    Arg.val]
  constructor
  · intro hrcNe
    rcases hrc1 with rfl | rfl
    · simp at hrcNe
    · obtain ⟨rfl, rfl⟩ := hCap1 rfl
      exact hRet5
  · intro hrcEq
    have hrc1Ok : rc1 = 1#64 := vkSsi_ne_false hrcEq
    obtain ⟨t0, ht0In, _, hm1⟩ := hOk1 hrc1Ok
    have hm1P := vkSsiPoly2BufAt_extends hwf0 hwf1 hext1
      (fperm% hm1 : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st ⋆ _) m1)
    obtain ⟨mD, mF, huD, hdjD, ⟨dLu1, dLv1, dGrid1, hdLu1, _, hdLv1, hdGl1, hdIn1, hdArr1⟩,
      hF1⟩ := sep_iff.mp hm1P
    have hm1Open : (array64 dstPtr
        [dstCPtr, BitVec.ofNat 64 dLu1, BitVec.ofNat 64 dLv1, BitVec.ofNat 64 dstSu] ⋆
        array64 dstCPtr (dGrid1.flatMap vkSsiNumWords) ⋆
        VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
        VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
        VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) m1 :=
      fperm% (sep_iff.mpr ⟨mD, mF, huD, hdjD, hdArr1, hF1⟩ : ((_ ⋆ _) ⋆ _) m1)
    have hEq1 : (Eq mR ⋆ _) m1 := fperm% hm1Open
    have hldSSu1 := loadVal_frame hEq1 hsLdSu
    have hldDSu1 := (vkSsi_poly2_hdr_loads (fperm% hm1Open : (array64 dstPtr _ ⋆ _) m1)).2.2.2
    simp only [wp_load]
    refine ⟨_, hldSSu1, _, hldDSu1, ?_⟩
    -- Outer loop j = 0 .. sLv - 1 (mutates rc, j)
    floop_inv
      (inv := fun (_rcJ, jBv, ()) mlJ =>
        ∃ (stJ : VkAlgArenaState) (dGridJ : List VkAlgNumModel),
          jBv.toNat ≤ sLv ∧ stJ.Wf ∧ st1.Extends stJ ∧
          dGridJ.length = vkAlgMaxBivLen * dstSu ∧
          (∀ n ∈ dGridJ, VkSsiNumInArena stJ n) ∧
          (array64 dstPtr
            [dstCPtr, BitVec.ofNat 64 dLu1, BitVec.ofNat 64 dLv1, BitVec.ofNat 64 dstSu] ⋆
           array64 dstCPtr (dGridJ.flatMap vkSsiNumWords) ⋆
           VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stJ ⋆
           VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
           VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) mlJ)
      (μ := fun (_, jBv, ()) => sLv - jBv.toNat)
    · fjump
      exact ⟨st1, dGrid1, Nat.zero_le _, hwf1, vkSsiArenaExtends_refl st1, hdGl1, hdIn1, hm1Open⟩
    rename_i mlJ ihJ stJ dGridJ hjLe hwfJ hextJ hdGlJ hdInJ hmJ
    have hEqJ : (Eq mR ⋆ _) mlJ := fperm% hmJ
    dsimp only [wp_let, wp_load, wp_jnz, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits,
      vals, Arg.val]
    refine ⟨_, loadVal_frame hEqJ hsLdLv, ?_, ?_⟩
    · intro hJLt
      have hjLt : jBv.toNat < sLv := by simpa [hSLvEq] using vkSsi_ult_true hJLt
      have hj1 := vkSsi_bv64_add1_toNat (x := jBv) (by unfold vkAlgMaxBivLen at *; omega)
      -- Inner loop i = 0 .. sLu - 1 (mutates rc, i)
      floop_inv
        (inv := fun (_rcI, iBv, ()) mlI =>
          ∃ (stI : VkAlgArenaState) (dGridI : List VkAlgNumModel),
            iBv.toNat ≤ sLu ∧ stI.Wf ∧ stJ.Extends stI ∧
            dGridI.length = vkAlgMaxBivLen * dstSu ∧
            (∀ n ∈ dGridI, VkSsiNumInArena stI n) ∧
            (array64 dstPtr
              [dstCPtr, BitVec.ofNat 64 dLu1, BitVec.ofNat 64 dLv1, BitVec.ofNat 64 dstSu] ⋆
             array64 dstCPtr (dGridI.flatMap vkSsiNumWords) ⋆
             VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆
             VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
             VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) mlI)
        (μ := fun (_, iBv, ()) => sLu - iBv.toNat)
      · fjump
        exact ⟨stJ, dGridJ, Nat.zero_le _, hwfJ, vkSsiArenaExtends_refl stJ, hdGlJ, hdInJ, hmJ⟩
      rename_i mlI ihI stI dGridI hiLe hwfI hextI hdGlI hdInI hmI
      have hEqI : (Eq mR ⋆ _) mlI := fperm% hmI
      dsimp only [wp_let, wp_load, wp_jnz, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits,
        vals, Arg.val]
      refine ⟨_, loadVal_frame hEqI hsLdLu, ?_, ?_⟩
      · intro hILt
        have hiLt : iBv.toNat < sLu := by simpa [hSLuEq] using vkSsi_ult_true hILt
        have hi1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkAlgMaxBivLen at *; omega)
        obtain ⟨hsIdxEq, hsIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jBv) (iBv := iBv) hsSuLe
          (by omega) (by omega)
        obtain ⟨hdIdxEq, hdIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jBv) (iBv := iBv) hdSuLe
          (by omega) (by omega)
        have hsCell := hsCells (jBv.toNat * sSu + iBv.toNat) (by omega)
        have hsRoI := vkSsiNumRoAt_lift (fperm% hmI : (_ ⋆ Eq mR) mlI) hsCell.2
        have hsAddr : sCPtr + (jBv * BitVec.ofNat 64 sSu + iBv) * (32 : BitVec 64) =
            sCPtr + BitVec.ofNat 64 (32 * (jBv.toNat * sSu + iBv.toNat)) := by
          rw [vkSsi_addr_cell32, hsIdxEq]
        have hldSLen : loadVal mlI i64
            (sCPtr + (jBv * BitVec.ofNat 64 sSu + iBv) * (32 : BitVec 64) +
              (8 : BitVec 64)) =
            some (BitVec.ofNat 64 (sGrid[jBv.toNat * sSu + iBv.toNat]'(by omega)).len) := by
          rw [hsAddr]; exact hsRoI.2.2.2.2.2.1
        apply wp_join_group (ts := [i64]) (P := fun (_rcN, ()) mlN =>
          ∃ (stN : VkAlgArenaState) (dGridN : List VkAlgNumModel),
            stN.Wf ∧ stI.Extends stN ∧ dGridN.length = vkAlgMaxBivLen * dstSu ∧
            (∀ n ∈ dGridN, VkSsiNumInArena stN n) ∧
            (array64 dstPtr
              [dstCPtr, BitVec.ofNat 64 dLu1, BitVec.ofNat 64 dLv1, BitVec.ofNat 64 dstSu] ⋆
             array64 dstCPtr (dGridN.flatMap vkSsiNumWords) ⋆
             VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stN ⋆
             VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
             VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) mlN)
        · rintro _Jn ⟨rcN, ⟨⟩⟩ mlN ⟨stN, dGridN, hwfN, hextN, hdGlN, hdInN, hmN⟩
          simp only [Blocks.get]
          dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
          exact ihI (rcN, iBv + 1#64, ()) mlN (by dsimp only; omega)
            ⟨stN, dGridN, by dsimp only; omega, hwfN, vkSsiArenaExtends_trans hextI hextN,
             hdGlN, hdInN, hmN⟩
        · intro Jn hJn
          dsimp only [wp_let, wp_jnz, wp_jump, wp_load, Op.wp, OpCode.wp, lift2, liftCmp,
            CmpOp.evalBits, vals, Arg.val]
          refine ⟨sCPtr, loadVal_frame hEqI hsLdC, _, hldSLen, ?_,
            fun _ => hJn (_, ()) mlI ⟨stI, dGridI, hwfI, vkSsiArenaExtends_refl stI, hdGlI, hdInI,
              hmI⟩⟩
          intro _
          refine ⟨sCPtr, loadVal_frame hEqI hsLdC, ?_⟩
          rw [hsAddr]
          have hext0I : st.Extends stI :=
            vkSsiArenaExtends_trans hext1 (vkSsiArenaExtends_trans hextJ hextI)
          have hext1I : st1.Extends stI := vkSsiArenaExtends_trans hextJ hextI
          apply wp_call_of_spec; apply hMul
          dsimp only [vals, Arg.val, brepVkSsiBiMulSpec]
          rw [vkSsi_sext0_mul32, vkSsi_sext1_mul32]
          refine ⟨limbsPtr, tmpPtr, stI, sGrid[jBv.toNat * sSu + iBv.toNat]'(by omega),
            t0, _, vkSsiNumInArena_extends hwf0 hwfI hext0I hsCell.1,
            vkSsiNumInArena_extends hwf1 hwfI hext1I ht0In,
            hsRoI, vkSsiNumAt_to_ro (fperm% hmI : (VkSsiNumAt tmpPtr t0 ⋆ _) mlI),
            fperm% hmI, fun rcM stM mM hrcM hwfM hextM hOkM hCapM => ?_⟩
          dsimp only [wp_let, wp_jnz, wp_ret, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits,
            vals, Arg.val]
          constructor
          · intro hrcMNe
            rcases hrcM with rfl | rfl
            · simp at hrcMNe
            · obtain ⟨rfl, rfl⟩ := hCapM rfl
              have hSlot0 := vkSsiNumAt_to_slot_sep (fperm% hmI : (VkSsiNumAt tmpPtr t0 ⋆ _) mM)
              have hAr := vkSsiArenaAt_join_tmp2 (fperm% hSlot0)
              have hmP : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu stM ⋆
                  (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stM ⋆ Eq mR)) mM := by
                have h1 : ((array64 dstPtr _ ⋆ array64 dstCPtr _) ⋆
                    (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stM ⋆ Eq mR)) mM := fperm% hAr
                obtain ⟨m1', m2', hu1', hdj1', h1', h2'⟩ := sep_iff.mp h1
                exact sep_iff.mpr ⟨m1', m2', hu1', hdj1',
                  ⟨dLu1, dLv1, dGridI, hdLu1, hdSuLe, hdLv1, hdGlI, hdInI, h1'⟩, h2'⟩
              exact hQ 5#64 stM mM (Or.inr rfl) hwfM hext0I
                (vkSsi_sep_eq_to_pred hRm (fperm% hmP))
          · intro hrcMEq
            obtain ⟨t1, ht1In, hmM⟩ := hOkM (vkSsi_ne_false hrcMEq)
            have hdInM : ∀ n ∈ dGridI, VkSsiNumInArena stM n :=
              fun n hn => vkSsiNumInArena_extends hwfI hwfM hextM (hdInI n hn)
            have hldDC1 := (vkSsi_poly2_hdr_loads (fperm% hmM : (array64 dstPtr _ ⋆ _) mM)).1
            have hCarve := vkSsiNumGrid_carve (idx := jBv.toNat * dstSu + iBv.toNat)
              hwfM (by omega) hdInM (fperm% hmM : (array64 dstCPtr _ ⋆ _) mM)
            have hdAddr : dstCPtr + (jBv * BitVec.ofNat 64 dstSu + iBv) * (32 : BitVec 64) =
                dstCPtr + BitVec.ofNat 64 (32 * (jBv.toNat * dstSu + iBv.toNat)) := by
              rw [vkSsi_addr_cell32, hdIdxEq]
            dsimp only [wp_let, wp_load, Op.wp, OpCode.wp, lift2, vals, Arg.val]
            refine ⟨dstCPtr, hldDC1, dstCPtr, hldDC1, ?_⟩
            rw [hdAddr]
            apply wp_call_of_spec; apply hAddSub
            dsimp only [vals, Arg.val, brepVkSsiBiAddSubSpec]
            rw [vkSsi_sext1_mul32]
            refine ⟨limbsPtr, tmpPtr, stM,
              vkSsiNumNormPad (dGridI[jBv.toNat * dstSu + iBv.toNat]'(by omega)), t1, _,
              vkSsiNumNormPad_inArena (hdInM _ (List.getElem_mem (by omega))), ht1In,
              vkSsiNumAt_to_ro hCarve,
              vkSsiNumAt_to_ro (fperm% hCarve : (VkSsiNumAt (tmpPtr + 32) t1 ⋆ _) mM),
              fperm% (vkSsiNumAt_to_slot_sep hCarve),
              fun rcA stA mA' hrcA hwfA hextA hOkA hCapA => ?_⟩
            dsimp only [wp_let, wp_jnz, wp_ret, wp_jump, Op.wp, OpCode.wp, liftCmp,
              CmpOp.evalBits, vals, Arg.val]
            constructor
            · intro hrcANe
              rcases hrcA with rfl | rfl
              · simp at hrcANe
              · obtain ⟨rfl, rfl⟩ := hCapA rfl
                have hS0 := vkSsiNumAt_to_slot_sep
                  (fperm% hmM : (VkSsiNumAt tmpPtr t0 ⋆ _) mA')
                have hS1 := vkSsiNumAt_to_slot_sep
                  (fperm% hS0 : (VkSsiNumAt (tmpPtr + (32 : BitVec 64)) t1 ⋆ _) mA')
                have hAr := vkSsiArenaAt_join_tmp2 (fperm% hS1)
                have hmP : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu stA ⋆
                    (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stA ⋆ Eq mR)) mA' := by
                  have h1 : ((array64 dstPtr _ ⋆ array64 dstCPtr _) ⋆
                      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stA ⋆ Eq mR)) mA' := fperm% hAr
                  obtain ⟨m1', m2', hu1', hdj1', h1', h2'⟩ := sep_iff.mp h1
                  exact sep_iff.mpr ⟨m1', m2', hu1', hdj1',
                    ⟨dLu1, dLv1, dGridI, hdLu1, hdSuLe, hdLv1, hdGlI, hdInM, h1'⟩, h2'⟩
                exact hQ 5#64 stA mA' (Or.inr rfl) hwfA
                  (vkSsiArenaExtends_trans hext0I hextM)
                  (vkSsi_sep_eq_to_pred hRm (fperm% hmP))
            · intro hrcAEq
              obtain ⟨resA, hResIn, hmA⟩ := hOkA (vkSsi_ne_false hrcAEq)
              have hUnc := vkSsiNumGrid_uncarve (idx := jBv.toNat * dstSu + iBv.toNat)
                (by omega) (fperm% hmA)
              have hS1 := vkSsiNumAt_to_slot_sep
                (fperm% hUnc : (VkSsiNumAt (tmpPtr + 32) t1 ⋆ _) mA')
              refine hJn (rcA, ()) mA' ⟨stA, dGridI.set (jBv.toNat * dstSu + iBv.toNat) resA,
                hwfA, vkSsiArenaExtends_trans hextM hextA, by simp [hdGlI],
                fun n hn => ?_, fperm% hS1⟩
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
              by_cases hki : k = jBv.toNat * dstSu + iBv.toNat
              · subst hki; rw [List.getElem_set_self]; exact hResIn
              · rw [List.getElem_set_ne (Ne.symm hki)]
                exact vkSsiNumInArena_extends hwfM hwfA hextA
                  (hdInM _ (List.getElem_mem (by simp at hk; omega)))
      · intro _
        apply vkSsi_wp_jump
        exact ihJ (_, jBv + 1#64, ()) mlI (by dsimp only; omega)
          ⟨stI, dGridI, by dsimp only; omega, hwfI, vkSsiArenaExtends_trans hextJ hextI,
           hdGlI, hdInI, hmI⟩
    · -- Exit j loop: update dst->len_u, dst->len_v & return 1
      intro _
      have hS0 := vkSsiNumAt_to_slot_sep (fperm% hmJ : (VkSsiNumAt tmpPtr t0 ⋆ _) mlJ)
      have hAr := vkSsiArenaAt_join_tmp2 (fperm% hS0)
      apply wp_join_group (ts := []) (P := fun () mlU =>
        ∃ dLu2 : Nat, dLu2 ≤ dstSu ∧
          (array64 dstPtr
            [dstCPtr, BitVec.ofNat 64 dLu2, BitVec.ofNat 64 dLv1, BitVec.ofNat 64 dstSu] ⋆
           array64 dstCPtr (dGridJ.flatMap vkSsiNumWords) ⋆
           VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆ Eq mR) mlU)
      · rintro _Ju ⟨⟩ mlU ⟨dLu2, hdLu2, hmU⟩
        apply wp_join_group (ts := []) (P := fun () mlV =>
          ∃ dLv2 : Nat, dLv2 ≤ vkAlgMaxBivLen ∧
            (array64 dstPtr
              [dstCPtr, BitVec.ofNat 64 dLu2, BitVec.ofNat 64 dLv2, BitVec.ofNat 64 dstSu] ⋆
             array64 dstCPtr (dGridJ.flatMap vkSsiNumWords) ⋆
             VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆ Eq mR) mlV)
        · rintro _Jv ⟨⟩ mlV ⟨dLv2, hdLv2, hmV⟩
          simp only [Blocks.get, wp_ret, vals, Arg.val]
          have hmFin : ((array64 dstPtr
              [dstCPtr, BitVec.ofNat 64 dLu2, BitVec.ofNat 64 dLv2, BitVec.ofNat 64 dstSu] ⋆
              array64 dstCPtr (dGridJ.flatMap vkSsiNumWords)) ⋆
              (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆ Eq mR)) mlV := fperm% hmV
          obtain ⟨mD', mF', huD', hdjD', hD', hF'⟩ := sep_iff.mp hmFin
          have hmP' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆
              VkSsiPoly2BufAt dstPtr dstCPtr dstSu stJ ⋆ Eq mR) mlV :=
            fperm% (sep_iff.mpr ⟨mD', mF', huD', hdjD',
              ⟨dLu2, dLv2, dGridJ, hdLu2, hdSuLe, hdLv2, hdGlJ, hdInJ, hD'⟩, hF'⟩ :
                (VkSsiPoly2BufAt _ _ _ _ ⋆ _) mlV)
          exact hQ 1#64 stJ mlV (Or.inl rfl) hwfJ (vkSsiArenaExtends_trans hext1 hextJ)
            (vkSsi_sep_eq_to_pred hRm hmP')
        · intro Jv hJv
          have hEqU : (Eq mR ⋆ _) mlU := fperm% hmU
          have hldDLv := (vkSsi_poly2_hdr_loads (fperm% hmU : (array64 dstPtr _ ⋆ _) mlU)).2.2.1
          dsimp only [wp_let, wp_load, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2,
            liftCmp, CmpOp.evalBits, vals, Arg.val]
          refine ⟨_, loadVal_frame hEqU hsLdLv, _, hldDLv, ?_,
            fun _ => hJv () mlU ⟨dLv1, hdLv1, hmU⟩⟩
          intro _
          refine ⟨_, loadVal_frame hEqU hsLdLv, ?_⟩
          apply vkSsi_wp_store_poly2_hdr (i := 2) (off := 16#64) (by simp) (by decide)
            (fperm% hmU : (array64 dstPtr _ ⋆ _) mlU); intro mV hmV
          simp only [List.set_cons_succ, List.set_cons_zero] at hmV
          apply vkSsi_wp_jump
          exact hJv () mV ⟨sLv, hsLvLe, fperm% hmV⟩
      · intro Ju hJu
        have hEqJ' : (Eq mR ⋆ _) mlJ := fperm% hAr
        have hldDLu := (vkSsi_poly2_hdr_loads (fperm% hAr : (array64 dstPtr _ ⋆ _) mlJ)).2.1
        dsimp only [wp_let, wp_load, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp,
          CmpOp.evalBits, vals, Arg.val]
        refine ⟨_, loadVal_frame hEqJ' hsLdLu, _, hldDLu, ?_,
          fun _ => hJu () mlJ ⟨dLu1, hdLu1, fperm% hAr⟩⟩
        intro _
        refine ⟨_, loadVal_frame hEqJ' hsLdLu, ?_⟩
        apply vkSsi_wp_store_poly2_hdr (i := 1) (off := 8#64) (by simp) (by decide)
          (fperm% hAr : (array64 dstPtr _ ⋆ _) mlJ); intro mU hmU
        simp only [List.set_cons_succ, List.set_cons_zero] at hmU
        apply vkSsi_wp_jump
        exact hJu () mU ⟨sLu, hsLuLeDst, fperm% hmU⟩

#assert_std3 vkSsi_wp_add64
#assert_std3 vkSsi_wp_sub64
#assert_std3 vkSsi_wp_mul64
#assert_std3 vkSsi_wp_neg64
#assert_std3 vkSsi_wp_or64
#assert_std3 vkSsi_wp_lshr64
#assert_std3 vkSsi_wp_shl64
#assert_std3 vkSsi_wp_zext32
#assert_std3 vkSsi_wp_sext32
#assert_std3 vkSsi_wp_trunc64
#assert_std3 vkSsi_wp_cmp64
#assert_std3 vkSsi_wp_cmp32
#assert_std3 vkSsi_wp_jnz
#assert_std3 vkSsi_wp_ret1
#assert_std3 vkSsi_wp_jump
#assert_std3 vkSsi_wp_blk
#assert_std3 vkSsi_flatMap_numWords_length
#assert_std3 vkSsiNumNormPad
#assert_std3 vkSsiNumNormPad_words
#assert_std3 vkSsiNumNormPad_inArena
#assert_std3 vkSsiNumNormPad_u64
#assert_std3 vkSsiNumGrid_carve
#assert_std3 vkSsiNumGrid_uncarve
#assert_std3 vkSsiNumGrid_load_len
#assert_std3 vkSsiPoly2BufAt_extends
#assert_std3 vkSsiPoly2RoAt_extends
#assert_std3 vkSsiPoly2RoAt_lift
#assert_std3 vkSsiPoly2BufAt_to_slot
#assert_std3 vkSsiPoly2BufAt_to_ro
#assert_std3 vkSsiArenaAt_split_tmp2
#assert_std3 vkSsiArenaAt_join_tmp2
#assert_std3 vkSsiArenaAt_load_tmp
#assert_std3 vkSsi_poly2_hdr_loads
#assert_std3 brep_vkssi_poly2_zero_wp
#assert_std3 brep_vkssi_poly2_trim_wp
#assert_std3 brep_vkssi_poly2_add_scale_wp

/-- 8. [Tier 2] `brep_vkssi_poly2_mul` exact bivariate polynomial multiplication WP. -/
public theorem brep_vkssi_poly2_mul_wp (Γ : Env)
    (hZero : Γ.Has "brep_vkssi_poly2_zero" brepVkSsiPoly2ZeroSpec)
    (hTrim : Γ.Has "brep_vkssi_poly2_trim" brepVkSsiPoly2TrimSpec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec) :
    ∀ xs m Q X, brepVkSsiPoly2MulSpec xs m Q X →
      Func.wp Γ brep_vkssi_poly2_mul.body xs m Q X := by
  dsimp [brep_vkssi_poly2_mul]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, outSu, st, R, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨hRoA, hRoB⟩ := hRoR mR hRm
  obtain ⟨aCPtr, aLu, aLv, aSu, aGrid, haLuLe, haSuLe, haLvLe, haGl,
    haLdC, haLdLu, haLdLv, haLdSu, haCells⟩ := hRoA
  obtain ⟨bCPtr, bLu, bLv, bSu, bGrid, hbLuLe, hbSuLe, hbLvLe, hbGl,
    hbLdC, hbLdLu, hbLdLv, hbLdSu, hbCells⟩ := hRoB
  obtain ⟨_, _, _, _, ⟨oldLu, oldLv, houtSuLe, hSlotA⟩, _⟩ :=
    sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
  have hOutSuEq : (BitVec.ofNat 64 outSu).toNat = outSu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hLdOutSu0 : loadVal m i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 outSu) := by
    obtain ⟨m1, m2, hu1, hdj1, ⟨_, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
    have h1 : (array64 outPtr _ ⋆ _) m :=
      fperm% (sep_iff.mpr ⟨m1, m2, hu1, hdj1, ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m)
    exact loadVal_array64 (i := 3) (by simp) h1
  unfold Func.wp brep_vkssi_poly2_mul_body
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu0
  apply wp_call_of_spec; apply hZero
  dsimp only [vals, Arg.val, brepVkSsiPoly2ZeroSpec]
  refine ⟨outCPtr, st, _, by rw [hOutSuEq]; exact houtSuLe, hwf0,
    by rw [hOutSuEq]; exact fperm% hmEq, fun m0 hmZ => ?_⟩
  rw [hOutSuEq] at hmZ
  have hmZ' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufAt outPtr outCPtr outSu st ⋆ Eq mR) m0 := fperm% hmZ
  have hEq0 : (Eq mR ⋆ _) m0 := fperm% hmZ'
  have hALuEq : (BitVec.ofNat 64 aLu).toNat = aLu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hALvEq : (BitVec.ofNat 64 aLv).toNat = aLv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hBLuEq : (BitVec.ofNat 64 bLu).toNat = bLu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hBLvEq : (BitVec.ofNat 64 bLv).toNat = bLv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hRet1_0 : Q (1#64, ()) m0 :=
    hQ 1#64 st m0 (Or.inl rfl) hwf0 (vkSsiArenaExtends_refl st)
      (fun _ => vkSsi_sep_eq_to_pred hRm hmZ') (fun hc => by cases hc)
  have hRet5_0 : Q (5#64, ()) m0 :=
    hQ 5#64 st m0 (Or.inr rfl) hwf0 (vkSsiArenaExtends_refl st) (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm
        (fperm% (vkSsiPoly2BufAt_to_slot (fperm% hmZ' : (VkSsiPoly2BufAt _ _ _ _ ⋆ _) m0))))
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro h; simp [CmpOp.evalBits] at h
  intro _
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLu)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet1_0
  intro hALuNe
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet1_0
  intro hALvNe
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLu)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet1_0
  intro hBLuNe
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet1_0
  intro hBLvNe
  have haLuPos : 0 < aLu := by
    simp only [CmpOp.evalBits, Arg.val] at hALuNe
    have h : BitVec.ofNat 64 aLu ≠ 0#64 := of_decide_eq_false hALuNe
    cases aLu with | zero => exact absurd rfl h | succ _ => omega
  have haLvPos : 0 < aLv := by
    simp only [CmpOp.evalBits, Arg.val] at hALvNe
    have h : BitVec.ofNat 64 aLv ≠ 0#64 := of_decide_eq_false hALvNe
    cases aLv with | zero => exact absurd rfl h | succ _ => omega
  have hbLuPos : 0 < bLu := by
    simp only [CmpOp.evalBits, Arg.val] at hBLuNe
    have h : BitVec.ofNat 64 bLu ≠ 0#64 := of_decide_eq_false hBLuNe
    cases bLu with | zero => exact absurd rfl h | succ _ => omega
  have hbLvPos : 0 < bLv := by
    simp only [CmpOp.evalBits, Arg.val] at hBLvNe
    have h : BitVec.ofNat 64 bLv ≠ 0#64 := of_decide_eq_false hBLvNe
    cases bLv with | zero => exact absurd rfl h | succ _ => omega
  have hNuEq : (BitVec.ofNat 64 aLu + BitVec.ofNat 64 bLu - 1#64).toNat = aLu + bLu - 1 := by
    have h1 : (BitVec.ofNat 64 aLu + BitVec.ofNat 64 bLu).toNat = aLu + bLu := by
      rw [vkSsi_bv64_add_toNat (by rw [hALuEq, hBLuEq]; unfold vkAlgMaxBivLen at *; omega),
        hALuEq, hBLuEq]
    rw [vkSsi_bv64_sub1_toNat (by omega), h1]
  have hNvEq : (BitVec.ofNat 64 aLv + BitVec.ofNat 64 bLv - 1#64).toNat = aLv + bLv - 1 := by
    have h1 : (BitVec.ofNat 64 aLv + BitVec.ofNat 64 bLv).toNat = aLv + bLv := by
      rw [vkSsi_bv64_add_toNat (by rw [hALvEq, hBLvEq]; unfold vkAlgMaxBivLen at *; omega),
        hALvEq, hBLvEq]
    rw [vkSsi_bv64_sub1_toNat (by omega), h1]
  have hLdOutSu : loadVal m0 i64 (outPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 outSu) := by
    obtain ⟨m1, m2, hu1, hdj1, ⟨_, _, _, _, _, _, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hmZ' : (VkSsiPoly2BufAt outPtr outCPtr outSu st ⋆ _) m0)
    have h1 : (array64 outPtr _ ⋆ _) m0 :=
      fperm% (sep_iff.mpr ⟨m1, m2, hu1, hdj1, ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m0)
    exact (vkSsi_poly2_hdr_loads h1).2.2.2
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLu)
  apply vkSsi_wp_add64; apply vkSsi_wp_sub64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdLv)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdLv)
  apply vkSsi_wp_add64; apply vkSsi_wp_sub64
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet5_0
  intro hNuSu
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet5_0
  intro hNu13
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hRet5_0
  intro hNv13
  have hNuLeSu : aLu + bLu - 1 ≤ outSu := by
    have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hNuSu)
    rwa [hNuEq, hOutSuEq] at h
  have hNvLe13 : aLv + bLv - 1 ≤ vkAlgMaxBivLen := by
    have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hNv13)
    rw [hNvEq] at h; exact h
  have hLdTmp := vkSsiArenaAt_load_tmp (fperm% hmZ' : (VkSsiArenaAt _ _ _ _ ⋆ _) m0)
  obtain ⟨mO, mF, huO, hdjO, ⟨oLu0, oLv0, oGrid0, _, _, _, hoGl0, hoIn0, hoArr0⟩, hFO⟩ :=
    sep_iff.mp (fperm% hmZ' : (VkSsiPoly2BufAt outPtr outCPtr outSu st ⋆ _) m0)
  have hmOOpen : (array64 outPtr
      [outCPtr, BitVec.ofNat 64 oLu0, BitVec.ofNat 64 oLv0, BitVec.ofNat 64 outSu] ⋆
      array64 outCPtr (oGrid0.flatMap vkSsiNumWords) ⋆
      VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ Eq mR) m0 :=
    fperm% (sep_iff.mpr ⟨mO, mF, huO, hdjO, hoArr0, hFO⟩ : ((_ ⋆ _) ⋆ _) m0)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 haLdSu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq0 hbLdSu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdOutSu
  -- Carve t[3] = tmpPtr + 96#64 (words 12..15)
  let t3Carve := fun (stX : VkAlgArenaState) (oGridX : List VkAlgNumModel) (mlX : Mem 64) =>
    stX.Wf ∧ st.Extends stX ∧ oGridX.length = vkAlgMaxBivLen * outSu ∧
    (∀ n ∈ oGridX, VkSsiNumInArena stX n) ∧
    (array64 outPtr
      [outCPtr, BitVec.ofNat 64 oLu0, BitVec.ofNat 64 oLv0, BitVec.ofNat 64 outSu] ⋆
     array64 outCPtr (oGridX.flatMap vkSsiNumWords) ⋆
     VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆ Eq mR) mlX
  have hClose5 : ∀ (stX : VkAlgArenaState) (oGridX : List VkAlgNumModel) (mlX : Mem 64),
      t3Carve stX oGridX mlX → Q (5#64, ()) mlX := by
    intro stX oGridX mlX ⟨hwfX, hextX, hglX, hinX, hmX⟩
    have hmP : (VkSsiPoly2BufAt outPtr outCPtr outSu stX ⋆
        (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆ Eq mR)) mlX := by
      have h1 : ((array64 outPtr _ ⋆ array64 outCPtr _) ⋆
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stX ⋆ Eq mR)) mlX := fperm% hmX
      obtain ⟨m1', m2', hu1', hdj1', h1', h2'⟩ := sep_iff.mp h1
      exact sep_iff.mpr ⟨m1', m2', hu1', hdj1',
        ⟨oLu0, oLv0, oGridX, by omega, houtSuLe, by omega, hglX, hinX, h1'⟩, h2'⟩
    exact hQ 5#64 stX mlX (Or.inr rfl) hwfX hextX (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% (vkSsiPoly2BufAt_to_slot hmP)))
  -- Loop 1: ja = 0 .. aLv - 1 (mutates rc, ja)
  floop_inv
    (inv := fun (_rcJa, jaBv, ()) mlJa =>
      ∃ stJa oGridJa, jaBv.toNat ≤ aLv ∧ t3Carve stJa oGridJa mlJa)
    (μ := fun (_, jaBv, ()) => aLv - jaBv.toNat)
  · fjump
    exact ⟨st, oGrid0, Nat.zero_le _, hwf0, vkSsiArenaExtends_refl st, hoGl0, hoIn0, hmOOpen⟩
  rename_i mlJa ihJa stJa oGridJa hjaLe hwfJa hextJa hoGlJa hoInJa hmJa
  have hInvJa : t3Carve stJa oGridJa mlJa := ⟨hwfJa, hextJa, hoGlJa, hoInJa, hmJa⟩
  have hEqJa : (Eq mR ⋆ _) mlJa := fperm% hmJa
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqJa haLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hJaLt
    have hjaLt : jaBv.toNat < aLv := by
      have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hJaLt); rwa [hALvEq] at h
    have hja1 := vkSsi_bv64_add1_toNat (x := jaBv) (by unfold vkAlgMaxBivLen at *; omega)
    -- Loop 2: ia = 0 .. aLu - 1 (mutates rc, ia)
    floop_inv
      (inv := fun (_rcIa, iaBv, ()) mlIa =>
        ∃ stIa oGridIa, iaBv.toNat ≤ aLu ∧ t3Carve stIa oGridIa mlIa)
      (μ := fun (_, iaBv, ()) => aLu - iaBv.toNat)
    · fjump; exact ⟨stJa, oGridJa, Nat.zero_le _, hInvJa⟩
    rename_i mlIa ihIa stIa oGridIa hiaLe hwfIa hextIa hoGlIa hoInIa hmIa
    have hInvIa : t3Carve stIa oGridIa mlIa := ⟨hwfIa, hextIa, hoGlIa, hoInIa, hmIa⟩
    have hEqIa : (Eq mR ⋆ _) mlIa := fperm% hmIa
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqIa haLdLu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hIaLt
      have hiaLt : iaBv.toNat < aLu := by
        have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hIaLt); rwa [hALuEq] at h
      have hia1 := vkSsi_bv64_add1_toNat (x := iaBv) (by unfold vkAlgMaxBivLen at *; omega)
      obtain ⟨haIdxEq, haIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jaBv) (iBv := iaBv) haSuLe
        (by omega) (by omega)
      have haCell := haCells (jaBv.toNat * aSu + iaBv.toNat) (by omega)
      have haAddr : aCPtr + (jaBv * BitVec.ofNat 64 aSu + iaBv) * (32 : BitVec 64) =
          aCPtr + BitVec.ofNat 64 (32 * (jaBv.toNat * aSu + iaBv.toNat)) := by
        rw [vkSsi_addr_cell32, haIdxEq]
      have hldALen : loadVal mlIa i64
          (aCPtr + (jaBv * BitVec.ofNat 64 aSu + iaBv) * (32 : BitVec 64) +
            (8 : BitVec 64)) =
          some (BitVec.ofNat 64 (aGrid[jaBv.toNat * aSu + iaBv.toNat]'(by omega)).len) := by
        rw [haAddr]; exact (vkSsiNumRoAt_lift (fperm% hEqIa) haCell.2).2.2.2.2.2.1
      apply wp_join_group (ts := [i64]) (P := fun (_rcN, ()) mlN =>
        ∃ stN oGridN, t3Carve stN oGridN mlN)
      · rintro _Jn ⟨rcN, ⟨⟩⟩ mlN ⟨stN, oGridN, hInvN⟩
        apply vkSsi_wp_blk; apply vkSsi_wp_add64; apply vkSsi_wp_jump
        exact ihIa (rcN, iaBv + 1#64, ()) mlN (by dsimp only; omega)
          ⟨stN, oGridN, by dsimp only; omega, hInvN⟩
      · intro Jn hJn
        apply vkSsi_wp_load64 (loadVal_frame hEqIa haLdC)
        apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
        apply vkSsi_wp_add64; apply vkSsi_wp_add64
        apply vkSsi_wp_load64 hldALen
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _
          -- Loop 3: jb = 0 .. bLv - 1 (mutates rc, jb)
          floop_inv
            (inv := fun (_rcJb, jbBv, ()) mlJb =>
              ∃ stJb oGridJb, jbBv.toNat ≤ bLv ∧ t3Carve stJb oGridJb mlJb)
            (μ := fun (_, jbBv, ()) => bLv - jbBv.toNat)
          · fjump; exact ⟨stIa, oGridIa, Nat.zero_le _, hInvIa⟩
          rename_i mlJb ihJb stJb oGridJb hjbLe hwfJb hextJb hoGlJb hoInJb hmJb
          have hInvJb : t3Carve stJb oGridJb mlJb := ⟨hwfJb, hextJb, hoGlJb, hoInJb, hmJb⟩
          have hEqJb : (Eq mR ⋆ _) mlJb := fperm% hmJb
          apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqJb hbLdLv)
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hJbLt
            have hjbLt : jbBv.toNat < bLv := by
              have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hJbLt); rwa [hBLvEq] at h
            have hjb1 := vkSsi_bv64_add1_toNat (x := jbBv) (by unfold vkAlgMaxBivLen at *; omega)
            -- Loop 4: ib = 0 .. bLu - 1 (mutates rc, ib)
            floop_inv
              (inv := fun (_rcIb, ibBv, ()) mlIb =>
                ∃ stIb oGridIb, ibBv.toNat ≤ bLu ∧ t3Carve stIb oGridIb mlIb)
              (μ := fun (_, ibBv, ()) => bLu - ibBv.toNat)
            · fjump; exact ⟨stJb, oGridJb, Nat.zero_le _, hInvJb⟩
            rename_i mlIb ihIb stIb oGridIb hibLe hwfIb hextIb hoGlIb hoInIb hmIb
            have hInvIb : t3Carve stIb oGridIb mlIb := ⟨hwfIb, hextIb, hoGlIb, hoInIb, hmIb⟩
            have hEqIb : (Eq mR ⋆ _) mlIb := fperm% hmIb
            apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqIb hbLdLu)
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hIbLt
              have hibLt : ibBv.toNat < bLu := by
                have h := vkSsi_ult_true (by simpa [CmpOp.evalBits] using hIbLt); rwa [hBLuEq] at h
              have hib1 := vkSsi_bv64_add1_toNat (x := ibBv) (by unfold vkAlgMaxBivLen at *; omega)
              obtain ⟨hbIdxEq, hbIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jbBv) (iBv := ibBv) hbSuLe
                (by omega) (by omega)
              have hbCell := hbCells (jbBv.toNat * bSu + ibBv.toNat) (by omega)
              have hbAddr : bCPtr + (jbBv * BitVec.ofNat 64 bSu + ibBv) * (32 : BitVec 64) =
                  bCPtr + BitVec.ofNat 64 (32 * (jbBv.toNat * bSu + ibBv.toNat)) := by
                rw [vkSsi_addr_cell32, hbIdxEq]
              have hldBLen : loadVal mlIb i64
                  (bCPtr + (jbBv * BitVec.ofNat 64 bSu + ibBv) * (32 : BitVec 64) +
                    (8 : BitVec 64)) =
                  some (BitVec.ofNat 64 (bGrid[jbBv.toNat * bSu + ibBv.toNat]'(by omega)).len) := by
                rw [hbAddr]; exact (vkSsiNumRoAt_lift (fperm% hEqIb) hbCell.2).2.2.2.2.2.1
              apply wp_join_group (ts := [i64]) (P := fun (_rcN2, ()) mlN2 =>
                ∃ stN2 oGridN2, t3Carve stN2 oGridN2 mlN2)
              · rintro _Jn2 ⟨rcN2, ⟨⟩⟩ mlN2 ⟨stN2, oGridN2, hInvN2⟩
                apply vkSsi_wp_blk; apply vkSsi_wp_add64; apply vkSsi_wp_jump
                exact ihIb (rcN2, ibBv + 1#64, ()) mlN2 (by dsimp only; omega)
                  ⟨stN2, oGridN2, by dsimp only; omega, hInvN2⟩
              · intro Jn2 hJn2
                apply vkSsi_wp_load64 (loadVal_frame hEqIb hbLdC)
                apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
                apply vkSsi_wp_add64; apply vkSsi_wp_add64
                apply vkSsi_wp_load64 hldBLen
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _
                  apply vkSsi_wp_load64 (loadVal_frame hEqIb haLdC)
                  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
                  apply vkSsi_wp_add64
                  apply vkSsi_wp_load64 (loadVal_frame hEqIb hbLdC)
                  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64
                  apply vkSsi_wp_add64
                  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                  have hCarveT3 := vkSsiWordSlots_carve (off := 12) (k := 4) (by decide)
                    (fperm% [VkSsiArenaAt] hmIb : (VkSsiWordSlots tmpPtr 64 ⋆ _) mlIb)
                  apply wp_call_of_spec; apply hMul
                  dsimp only [vals, Arg.val, brepVkSsiBiMulSpec]
                  rw [haAddr, hbAddr, vkSsi_sext3_mul32]
                  refine ⟨limbsPtr, tmpPtr, stIb,
                    aGrid[jaBv.toNat * aSu + iaBv.toNat]'(by omega),
                    bGrid[jbBv.toNat * bSu + ibBv.toNat]'(by omega), _,
                    vkSsiNumInArena_extends hwf0 hwfIb hextIb haCell.1,
                    vkSsiNumInArena_extends hwf0 hwfIb hextIb hbCell.1,
                    vkSsiNumRoAt_lift (fperm% hmIb) haCell.2,
                    vkSsiNumRoAt_lift (fperm% hmIb) hbCell.2,
                    fperm% [VkSsiNumSlot] hCarveT3, fun rcM stM mM hrcM hwfM hextM hOkM hCapM => ?_⟩
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro hrcMNe
                    rcases hrcM with rfl | rfl
                    · simp [CmpOp.evalBits] at hrcMNe
                    · obtain ⟨rfl, rfl⟩ := hCapM rfl
                      exact hClose5 stM oGridIb mM ⟨hwfM, hextIb, hoGlIb, hoInIb, hmIb⟩
                  · intro hrcMEq
                    simp only [CmpOp.evalBits, Arg.val] at hrcMEq
                    have hrc1M : rcM = 1#64 := Classical.byContradiction (of_decide_eq_false hrcMEq)
                    obtain ⟨t3, ht3In, hmM⟩ := hOkM hrc1M
                    have hoInM : ∀ n ∈ oGridIb, VkSsiNumInArena stM n :=
                      fun n hn => vkSsiNumInArena_extends hwfIb hwfM hextM (hoInIb n hn)
                    have hldOC :=
                      (vkSsi_poly2_hdr_loads (fperm% hmM : (array64 outPtr _ ⋆ _) mM)).1
                    have hJaJb : (jaBv + jbBv).toNat = jaBv.toNat + jbBv.toNat :=
                      vkSsi_bv64_add_toNat (by unfold vkAlgMaxBivLen at *; omega)
                    have hIaIb : (iaBv + ibBv).toNat = iaBv.toNat + ibBv.toNat :=
                      vkSsi_bv64_add_toNat (by unfold vkAlgMaxBivLen at *; omega)
                    obtain ⟨hoIdxEq, hoIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jaBv + jbBv)
                      (iBv := iaBv + ibBv) houtSuLe (by omega) (by omega)
                    rw [hJaJb, hIaIb] at hoIdxEq hoIdxLt
                    let oidx := (jaBv.toNat + jbBv.toNat) * outSu + (iaBv.toNat + ibBv.toNat)
                    have hCarveO := vkSsiNumGrid_carve (idx := oidx) hwfM (by omega) hoInM
                      (fperm% hmM : (array64 outCPtr _ ⋆ _) mM)
                    have hoAddr : outCPtr + ((jaBv + jbBv) * BitVec.ofNat 64 outSu +
                        (iaBv + ibBv)) * (32 : BitVec 64) =
                        outCPtr + BitVec.ofNat 64 (32 * oidx) := by
                      rw [vkSsi_addr_cell32, hoIdxEq]
                    apply vkSsi_wp_add64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply vkSsi_wp_add64
                    apply vkSsi_wp_load64 hldOC
                    apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply vkSsi_wp_load64 hldOC
                    apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                    apply wp_call_of_spec; apply hAddSub
                    dsimp only [vals, Arg.val, brepVkSsiBiAddSubSpec]
                    rw [hoAddr, vkSsi_sext3_mul32]
                    refine ⟨limbsPtr, tmpPtr, stM,
                      vkSsiNumNormPad (oGridIb[oidx]'(by omega)), t3, _,
                      vkSsiNumNormPad_inArena (hoInM _ (List.getElem_mem (by omega))), ht3In,
                      vkSsiNumAt_to_ro hCarveO,
                      vkSsiNumAt_to_ro
                        (fperm% hCarveO : (VkSsiNumAt (tmpPtr + (96 : BitVec 64)) t3 ⋆ _) mM),
                      fperm% (vkSsiNumAt_to_slot_sep hCarveO),
                      fun rcA stA mA' hrcA hwfA hextA hOkA hCapA => ?_⟩
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro hrcANe
                      rcases hrcA with rfl | rfl
                      · simp [CmpOp.evalBits] at hrcANe
                      · obtain ⟨rfl, rfl⟩ := hCapA rfl
                        have hT3Sl := vkSsiNumAt_to_slot_sep
                          (fperm% hmM : (VkSsiNumAt (tmpPtr + (96 : BitVec 64)) t3 ⋆ _) mA')
                        have hUncT3 := vkSsiWordSlots_uncarve (off := 12) (k := 4) (by decide)
                          (fperm% [VkSsiNumSlot] hT3Sl)
                        exact hClose5 stA oGridIb mA'
                          ⟨hwfA, vkSsiArenaExtends_trans hextIb hextM, hoGlIb, hoInM,
                           fperm% [VkSsiArenaAt] hUncT3⟩
                    · intro hrcAEq
                      simp only [CmpOp.evalBits, Arg.val] at hrcAEq
                      have hrc1A : rcA = 1#64 :=
                        Classical.byContradiction (of_decide_eq_false hrcAEq)
                      obtain ⟨resA, hResIn, hmA⟩ := hOkA hrc1A
                      have hUncO := vkSsiNumGrid_uncarve (idx := oidx) (by omega) (fperm% hmA)
                      have hT3Sl := vkSsiNumAt_to_slot_sep
                        (fperm% hUncO : (VkSsiNumAt (tmpPtr + (96 : BitVec 64)) t3 ⋆ _) mA')
                      have hUncT3 := vkSsiWordSlots_uncarve (off := 12) (k := 4) (by decide)
                        (fperm% [VkSsiNumSlot] hT3Sl)
                      apply vkSsi_wp_jump
                      refine hJn2 (rcA, ()) mA' ⟨stA, oGridIb.set oidx resA, hwfA,
                        vkSsiArenaExtends_trans hextIb (vkSsiArenaExtends_trans hextM hextA),
                        by simp [hoGlIb], fun n hn => ?_, fperm% [VkSsiArenaAt] hUncT3⟩
                      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
                      by_cases hki : k = oidx
                      · subst hki; rw [List.getElem_set_self]; exact hResIn
                      · rw [List.getElem_set_ne (Ne.symm hki)]
                        exact vkSsiNumInArena_extends hwfM hwfA hextA
                          (hoInM _ (List.getElem_mem (by simp at hk; omega)))
                · intro _
                  apply vkSsi_wp_jump
                  exact hJn2 (_, ()) mlIb ⟨stIb, oGridIb, hInvIb⟩
            · intro _
              apply vkSsi_wp_add64; apply vkSsi_wp_jump
              exact ihJb (_, jbBv + 1#64, ()) mlIb (by dsimp only; omega)
                ⟨stIb, oGridIb, by dsimp only; omega, hInvIb⟩
          · intro _
            apply vkSsi_wp_jump
            exact hJn (_, ()) mlJb ⟨stJb, oGridJb, hInvJb⟩
        · intro _
          apply vkSsi_wp_jump
          exact hJn (_, ()) mlIa ⟨stIa, oGridIa, hInvIa⟩
    · intro _
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ihJa (_, jaBv + 1#64, ()) mlIa (by dsimp only; omega)
        ⟨stIa, oGridIa, by dsimp only; omega, hInvIa⟩
  · -- Exit ja loop: store out->len_u = nu, out->len_v = nv, return poly2_trim(out)
    intro _
    apply vkSsi_wp_add64
    apply vkSsi_wp_store_poly2_hdr (i := 1) (off := 8#64) (by simp) (by decide)
      (fperm% hmJa : (array64 outPtr _ ⋆ _) mlJa); intro m1 hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at hm1
    apply vkSsi_wp_add64
    apply vkSsi_wp_store_poly2_hdr (i := 2) (off := 16#64) (by simp) (by decide) hm1
    intro m2 hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at hm2
    have hNuBv : BitVec.ofNat 64 aLu + BitVec.ofNat 64 bLu - (1 : BitVec 64) =
        BitVec.ofNat 64 (aLu + bLu - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofNat 64 aLu + BitVec.ofNat 64 bLu - (1 : BitVec 64)).toNat =
          aLu + bLu - 1 := hNuEq
      rw [h1, vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)]
    have hNvBv : BitVec.ofNat 64 aLv + BitVec.ofNat 64 bLv - (1 : BitVec 64) =
        BitVec.ofNat 64 (aLv + bLv - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofNat 64 aLv + BitVec.ofNat 64 bLv - (1 : BitVec 64)).toNat =
          aLv + bLv - 1 := hNvEq
      rw [h1, vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)]
    dsimp only [Arg.val] at hm2
    rw [hNuBv, hNvBv] at hm2
    have hmBuf : (VkSsiPoly2BufAt outPtr outCPtr outSu stJa ⋆
        (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJa ⋆ Eq mR)) m2 := by
      have h1 : ((array64 outPtr _ ⋆ array64 outCPtr _) ⋆
          (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJa ⋆ Eq mR)) m2 := fperm% hm2
      obtain ⟨m1', m2', hu1', hdj1', h1', h2'⟩ := sep_iff.mp h1
      exact sep_iff.mpr ⟨m1', m2', hu1', hdj1',
        ⟨aLu + bLu - 1, aLv + bLv - 1, oGridJa, hNuLeSu, houtSuLe, hNvLe13,
         hoGlJa, hoInJa, h1'⟩, h2'⟩
    apply wp_call_of_spec; apply hTrim
    dsimp only [vals, Arg.val, brepVkSsiPoly2TrimSpec]
    refine ⟨outCPtr, outSu, stJa, _, hmBuf, fun m3 hm3 => ?_⟩
    apply vkSsi_wp_ret1
    exact hQ 1#64 stJa m3 (Or.inl rfl) hwfJa hextJa
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hm3)) (fun hc => by cases hc)

#assert_std3 brep_vkssi_poly2_mul_wp

end LeanQbe.T.Examples.BRep.Proofs
