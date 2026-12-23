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
   Tier-1 full functional WP proofs for `3` `VkPoly2` micro-kernel functions (fns 5–7):
   - `brep_vkssi_poly2_zero_wp` (exact `lenU = 0, lenV = 0, poly = []`, `eval = 0`)
   - `brep_vkssi_poly2_trim_wp` (canonical `VkSsiPoly2Trimmed`, exact coeff & `eval` preservation)
   - `brep_vkssi_poly2_add_scale_wp` (exact bivariate linear combination `dst ± scale * src`)
   (`brep_vkssi_poly2_mul_wp` lives in `VKernelCurvedSsiPoly2MulWp.lean`.) -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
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

public theorem vkSsiNumNormPad_val (limbs : List Nat) (n : VkAlgNumModel) :
    vkAlgNumVal limbs (vkSsiNumNormPad n) = vkAlgNumVal limbs n := rfl

public theorem vkSsiNumVal_extends {s1 s2 : VkAlgArenaState} {n : VkAlgNumModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2) (hn : VkSsiNumInArena s1 n) :
    vkAlgNumVal s2.limbs n = vkAlgNumVal s1.limbs n := by
  have hn2 := vkSsiNumInArena_extends h1 h2 hext hn
  have hlen1 := vkAlgNumSlice_length hn.2.1 hn.2.2.1
  have hlen2 := vkAlgNumSlice_length hn2.2.1 hn2.2.2.1
  have hEq : vkAlgNumSlice s2.limbs n = vkAlgNumSlice s1.limbs n := by
    apply List.ext_getElem (by omega)
    intro k hk2 hk1
    have hkn : k < n.len := by omega
    have hgd1 := vkAlgNumSlice_getD hn.2.1 hn.2.2.1 hkn
    have hgd2 := vkAlgNumSlice_getD hn2.2.1 hn2.2.2.1 hkn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some] at hgd1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at hgd2
    rw [hgd2, hgd1]
    exact hext.2.2 (n.off + k) (by have := hn.1; omega)
  unfold vkAlgNumVal; rw [hEq]

public theorem vkSsiNumVal_zero_of_len_zero (limbs : List Nat) (n : VkAlgNumModel)
    (hl : n.len = 0) : vkAlgNumVal limbs n = 0 := by
  unfold vkAlgNumVal vkAlgNumSlice
  rw [hl, List.take_zero, vkAlgLimbsVal]
  split <;> rfl

public theorem vkSsiNumVal_ne_zero_iff {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) : vkAlgNumVal limbs n ≠ 0 ↔ n.len ≠ 0 := by
  constructor
  · intro hne hl; exact hne (vkSsiNumVal_zero_of_len_zero limbs n hl)
  · intro hl
    have hpos : 0 < n.len := Nat.pos_of_ne_zero hl
    have hTop := hwf.2.2.2.2.2 hpos
    have hSliceLen := vkAlgNumSlice_length hwf.1 hwf.2.1
    have hTopSlice : 0 < (vkAlgNumSlice limbs n).getD ((vkAlgNumSlice limbs n).length - 1) 0 := by
      rw [hSliceLen, vkAlgNumSlice_getD hwf.1 hwf.2.1 (by omega)]
      have hOff : n.off + (n.len - 1) = n.off + n.len - 1 := by omega
      rw [hOff]; exact hTop
    have hLt := vkSsiLimbsVal_lt_of_len_lt (xs := []) (ys := vkAlgNumSlice limbs n)
      (fun _ h => by cases h) hTopSlice (by rw [hSliceLen]; exact hpos)
    change 0 < vkAlgLimbsVal (vkAlgNumSlice limbs n) at hLt
    unfold vkAlgNumVal; dsimp only; split <;> omega

public theorem vkSsiGridToPoly2_length (limbs : List Nat) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) :
    (vkSsiGridToPoly2 limbs lenU lenV strideU grid).length = lenV := by
  simp [vkSsiGridToPoly2]

public theorem vkSsiGridToPoly2_row_length (limbs : List Nat) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) :
    ∀ r ∈ vkSsiGridToPoly2 limbs lenU lenV strideU grid, r.length = lenU := by
  intro r hr
  simp only [vkSsiGridToPoly2, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

public theorem vkSsiGridToPoly2_coeff (limbs : List Nat) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) (j i : Nat) :
    vkSsiPoly2Coeff (vkSsiGridToPoly2 limbs lenU lenV strideU grid) j i =
      if j < lenV ∧ i < lenU then vkAlgNumVal limbs (grid.getD (j * strideU + i) default)
      else 0 := by
  unfold vkSsiPoly2Coeff vkSsiGridToPoly2
  by_cases hj : j < lenV
  · have hRow : ((List.range lenV).map (fun j =>
        (List.range lenU).map (fun i =>
          vkAlgNumVal limbs (grid.getD (j * strideU + i) default)))).getD j [] =
        (List.range lenU).map (fun i =>
          vkAlgNumVal limbs (grid.getD (j * strideU + i) default)) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hRow]
    by_cases hi : i < lenU
    · simp only [hj, hi, and_self, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
        List.getElem_map, List.getElem_range]
    · simp only [hj, hi, and_false, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  · simp only [hj, false_and, ↓reduceIte]
    have hnone : ((List.range lenV).map (fun j =>
        (List.range lenU).map (fun i =>
          vkAlgNumVal limbs (grid.getD (j * strideU + i) default)))).getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [hnone]; rfl

public theorem vkSsiGridToPoly2_coeff_all {limbs : List Nat} {lenU lenV strideU : Nat}
    {grid : List VkAlgNumModel}
    (hzero : ∀ j, j < vkAlgMaxBivLen → ∀ i, i < strideU →
      (lenV ≤ j ∨ lenU ≤ i) → (grid.getD (j * strideU + i) default).len = 0)
    {j i : Nat} (hj : j < vkAlgMaxBivLen) (hi : i < strideU) :
    vkSsiPoly2Coeff (vkSsiGridToPoly2 limbs lenU lenV strideU grid) j i =
      vkAlgNumVal limbs (grid.getD (j * strideU + i) default) := by
  rw [vkSsiGridToPoly2_coeff]
  split
  · rfl
  · rename_i hnot
    have hor : lenV ≤ j ∨ lenU ≤ i := by omega
    exact (vkSsiNumVal_zero_of_len_zero limbs _ (hzero j hj i hi hor)).symm

public theorem vkSsiGridToPoly2_extends {s1 s2 : VkAlgArenaState}
    {lenU lenV strideU : Nat} {grid : List VkAlgNumModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hlu : lenU ≤ strideU) (_hsu : strideU ≤ vkAlgMaxBivLen) (hlv : lenV ≤ vkAlgMaxBivLen)
    (hgl : grid.length = vkAlgMaxBivLen * strideU)
    (hin : ∀ n ∈ grid, VkSsiNumInArena s1 n) :
    vkSsiGridToPoly2 s2.limbs lenU lenV strideU grid =
      vkSsiGridToPoly2 s1.limbs lenU lenV strideU grid := by
  unfold vkSsiGridToPoly2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hIdxLt : j * strideU + i < grid.length := by
    have h1' : (j + 1) * strideU ≤ vkAlgMaxBivLen * strideU :=
      Nat.mul_le_mul_right strideU (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1'; omega
  have hGd : grid.getD (j * strideU + i) default = grid[j * strideU + i]'hIdxLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some]
  rw [hGd]
  exact vkSsiNumVal_extends h1 h2 hext (hin _ (List.getElem_mem hIdxLt))

public theorem vkSsiGridToPoly2_map_normPad (limbs : List Nat) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) :
    vkSsiGridToPoly2 limbs lenU lenV strideU (grid.map vkSsiNumNormPad) =
      vkSsiGridToPoly2 limbs lenU lenV strideU grid := by
  unfold vkSsiGridToPoly2
  apply List.map_congr_left; intro j _
  apply List.map_congr_left; intro i _
  by_cases hlt : j * strideU + i < grid.length
  · have h1 : (grid.map vkSsiNumNormPad).getD (j * strideU + i) default =
        vkSsiNumNormPad (grid[j * strideU + i]'hlt) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
        List.getElem_map]
    have h2 : grid.getD (j * strideU + i) default = grid[j * strideU + i]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [h1, h2]; rfl
  · have h1 : (grid.map vkSsiNumNormPad).getD (j * strideU + i) default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    have h2 : grid.getD (j * strideU + i) default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]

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

public theorem vkSsiPoly2BufAt_extends {p cPtr : BitVec 64} {su lu lv : Nat} {poly : VkAlgPoly2}
    {s1 s2 : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hm : (VkSsiPoly2BufAt p cPtr su s1 lu lv poly ⋆ F) m) :
    (VkSsiPoly2BufAt p cPtr su s2 lu lv poly ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨grid, hlu, hsu, hlv, hgl, hin, hzero, hpoly, ha⟩, hF⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj,
    ⟨grid, hlu, hsu, hlv, hgl, fun n hn => vkSsiNumInArena_extends h1 h2 hext (hin n hn),
     hzero, hpoly.trans (vkSsiGridToPoly2_extends h1 h2 hext hlu hsu hlv hgl hin).symm, ha⟩, hF⟩

public theorem vkSsiPoly2RoAt_extends {p : BitVec 64} {lu lv : Nat} {poly : VkAlgPoly2}
    {s1 s2 : VkAlgArenaState} {m : Mem 64}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hm : VkSsiPoly2RoAt p s1 lu lv poly m) : VkSsiPoly2RoAt p s2 lu lv poly m := by
  obtain ⟨cPtr, su, grid, hlu, hsu, hlv, hgl, hzero, hpoly, l0, l1, l2, l3, hcells⟩ := hm
  have hin : ∀ n ∈ grid, VkSsiNumInArena s1 n := by
    intro n hn; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn; exact (hcells k hk).1
  exact ⟨cPtr, su, grid, hlu, hsu, hlv, hgl, hzero,
    hpoly.trans (vkSsiGridToPoly2_extends h1 h2 hext hlu hsu hlv hgl hin).symm, l0, l1, l2, l3,
    fun idx hi => ⟨vkSsiNumInArena_extends h1 h2 hext (hcells idx hi).1, (hcells idx hi).2⟩⟩

public theorem vkSsiPoly2RoAt_lift {p : BitVec 64} {st : VkAlgArenaState}
    {lu lv : Nat} {poly : VkAlgPoly2} {P : Mem 64 → Prop}
    {mR m : Mem 64} (hm : (P ⋆ Eq mR) m) (hR : VkSsiPoly2RoAt p st lu lv poly mR) :
    VkSsiPoly2RoAt p st lu lv poly m := by
  have hEq : (Eq mR ⋆ P) m := fperm% hm
  obtain ⟨cPtr, su, grid, hlu, hsu, hlv, hgl, hzero, hpoly, l0, l1, l2, l3, hcells⟩ := hR
  exact ⟨cPtr, su, grid, hlu, hsu, hlv, hgl, hzero, hpoly,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    fun idx hi => ⟨(hcells idx hi).1, vkSsiNumRoAt_lift hm (hcells idx hi).2⟩⟩

public theorem vkSsiPoly2BufAt_to_slot {p cPtr : BitVec 64} {su lu lv : Nat} {poly : VkAlgPoly2}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiPoly2BufAt p cPtr su st lu lv poly ⋆ F) m) :
    (VkSsiPoly2BufSlot p cPtr su ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨grid, _, hsu, _, hgl, _, _, _, ha⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨mH, mC, hu1, hdj1, hH, hC⟩ := sep_iff.mp ha
  refine sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, hsu,
    sep_iff.mpr ⟨mH, mC, hu1, hdj1, hH,
      ⟨grid.flatMap vkSsiNumWords, by rw [vkSsi_flatMap_numWords_length, hgl], hC⟩⟩⟩, hF⟩

public theorem vkSsiPoly2BufAt_to_ro {p cPtr : BitVec 64} {su lu lv : Nat} {poly : VkAlgPoly2}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hwf : st.Wf)
    (hm : (VkSsiPoly2BufAt p cPtr su st lu lv poly ⋆ F) m) :
    VkSsiPoly2RoAt p st lu lv poly m := by
  obtain ⟨m1, m2, hu, hdj, ⟨grid, hlu, hsu, hlv, hgl, hin, hzero, hpoly, ha⟩, hF⟩ := sep_iff.mp hm
  have h1 : (array64 p [cPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 su] ⋆
      (array64 cPtr (grid.flatMap vkSsiNumWords) ⋆ F)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩ : ((_ ⋆ _) ⋆ F) m)
  have l0 := loadVal_array64 (i := 0) (by simp) h1
  have l1 := loadVal_array64 (i := 1) (by simp) h1
  have l2 := loadVal_array64 (i := 2) (by simp) h1
  have l3 := loadVal_array64 (i := 3) (by simp) h1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero,
    BitVec.add_zero] at l0 l1 l2 l3
  refine ⟨cPtr, su, grid.map vkSsiNumNormPad, hlu, hsu, hlv, by simp [hgl],
    fun j hj i hi hor => ?_,
    hpoly.trans (vkSsiGridToPoly2_map_normPad st.limbs lu lv su grid).symm,
    l0, l1, l2, l3, fun idx hi => ?_⟩
  · have hlt : j * su + i < grid.length := by
      have h' : (j + 1) * su ≤ vkAlgMaxBivLen * su := Nat.mul_le_mul_right su (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'; omega
    have hEq1 : (grid.map vkSsiNumNormPad).getD (j * su + i) default =
        vkSsiNumNormPad (grid[j * su + i]'hlt) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
        List.getElem_map]
    have hEq2 : grid.getD (j * su + i) default = grid[j * su + i]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hEq1]; change (grid[j * su + i]'hlt).len = 0
    rw [← hEq2]; exact hzero j hj i hi hor
  · have hi' : idx < grid.length := by simpa using hi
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

public theorem vkSsi_wp_store_poly2_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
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

public theorem vkSsi_addr_cell32 (base idx : BitVec 64) :
    base + idx * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * idx.toNat) := by
  have h1 : (32 : BitVec 64) = BitVec.ofNat 64 (8 * 4) := by decide
  rw [h1, vkSsi_addr_stride, show 8 * (4 * idx.toNat) = 32 * idx.toNat by omega]

private theorem vkSsi_addr_cell32_off (base idx : BitVec 64) (k : Nat) :
    base + idx * (32 : BitVec 64) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (32 * idx.toNat) + BitVec.ofNat 64 (8 * k) := by
  rw [vkSsi_addr_cell32]

public theorem vkSsi_poly2_idx_bv {su : Nat} {jBv iBv : BitVec 64}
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

public theorem vkSsi_sext3_mul32 (p : BitVec 64) :
    p + BitVec.signExtend 64 (3 : BitVec 32) * (32 : BitVec 64) = p + (96 : BitVec 64) := by
  rw [show BitVec.signExtend 64 (3 : BitVec 32) * (32 : BitVec 64) = 96 by decide]

public theorem vkSsi_poly2_grid_to_slot {pPtr cPtr : BitVec 64} {luBv lvBv : BitVec 64} {su : Nat}
    {grid : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hsuLe : su ≤ vkAlgMaxBivLen) (hgl : grid.length = vkAlgMaxBivLen * su)
    (hm : ((array64 pPtr [cPtr, luBv, lvBv, BitVec.ofNat 64 su] ⋆
            array64 cPtr (grid.flatMap vkSsiNumWords)) ⋆ F) m) :
    (VkSsiPoly2BufSlot pPtr cPtr su ⋆ F) m := by
  obtain ⟨m1, m2, hu1, hdj1, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨mH, mC, huH, hdjH, hH, hC⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu1, hdj1,
    ⟨luBv, lvBv, hsuLe, sep_iff.mpr ⟨mH, mC, huH, hdjH, hH,
      ⟨grid.flatMap vkSsiNumWords, by rw [vkSsi_flatMap_numWords_length, hgl], hC⟩⟩⟩, h2⟩

/-! ## 2. `brep_vkssi_poly2_zero` & `brep_vkssi_poly2_trim` WP Proofs (fns 5–6) -/

/-- 5. [Tier 1] `brep_vkssi_poly2_zero` exact zero-initialization WP (`lenU = 0, lenV = 0, []`). -/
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
    refine hQ ml (sep_iff.mpr ⟨mA, mB, huA, hdjA,
      ⟨List.replicate (vkAlgMaxBivLen * suBv.toNat) ⟨0, 0, 0, 0⟩,
       Nat.zero_le _, hsuLe, Nat.zero_le _, List.length_replicate,
       fun n hn => by rw [List.mem_replicate.mp hn |>.2]; exact vkSsiNumInArena_zero st,
       fun j _ i _ _ => by
         by_cases hlt : j * suBv.toNat + i < vkAlgMaxBivLen * suBv.toNat
         · rw [List.getD_eq_getElem?_getD,
             List.getElem?_eq_getElem (by simpa [List.length_replicate] using hlt),
             Option.getD_some, List.getElem_replicate]
         · rw [List.getD_eq_getElem?_getD,
             List.getElem?_eq_none (by simpa [List.length_replicate] using Nat.le_of_not_lt hlt)]
           rfl,
       rfl, hA⟩, hB⟩) (fun _ _ => rfl)

private def vkSsiTrimInv (grid : List VkAlgNumModel) (lu lv su jCur iCur mu mv : Nat) : Prop :=
  mu ≤ lu ∧ mv ≤ lv ∧
  (∀ j i, (j < jCur ∧ i < lu ∨ j = jCur ∧ i < iCur) →
    (grid.getD (j * su + i) default).len ≠ 0 → i < mu ∧ j < mv) ∧
  (mu = 0 ↔ mv = 0) ∧
  (0 < mu → ∃ j, j < mv ∧ (grid.getD (j * su + (mu - 1)) default).len ≠ 0) ∧
  (0 < mv → ∃ i, i < mu ∧ (grid.getD ((mv - 1) * su + i) default).len ≠ 0)

private theorem vkSsi_ugt_true {a b : BitVec 64}
    (h : CmpOp.evalBits CmpOp.ugt a b = true) : b.toNat < a.toNat := by
  simp only [CmpOp.evalBits] at h; exact BitVec.lt_def.mp (of_decide_eq_true h)

private theorem vkSsiTrimInv_init (grid : List VkAlgNumModel) (lu lv su : Nat) :
    vkSsiTrimInv grid lu lv su 0 0 0 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ h => by omega, Iff.rfl,
    (fun h => by cases h), (fun h => by cases h)⟩

private theorem vkSsiTrimInv_step_zero {grid : List VkAlgNumModel} {lu lv su jCur iCur mu mv : Nat}
    (hinv : vkSsiTrimInv grid lu lv su jCur iCur mu mv)
    (hz : (grid.getD (jCur * su + iCur) default).len = 0) :
    vkSsiTrimInv grid lu lv su jCur (iCur + 1) mu mv := by
  obtain ⟨hmu, hmv, hcov, hiff, hwu, hwv⟩ := hinv
  refine ⟨hmu, hmv, fun j i hdom hne => ?_, hiff, hwu, hwv⟩
  by_cases heq : j = jCur ∧ i = iCur
  · rcases heq with ⟨rfl, rfl⟩; exact absurd hz hne
  · exact hcov j i (by omega) hne

private theorem vkSsiTrimInv_step_nz {grid : List VkAlgNumModel} {lu lv su jCur iCur mu mv : Nat}
    (hinv : vkSsiTrimInv grid lu lv su jCur iCur mu mv) (hj : jCur < lv) (hi : iCur < lu)
    (hne : (grid.getD (jCur * su + iCur) default).len ≠ 0) :
    vkSsiTrimInv grid lu lv su jCur (iCur + 1) (max mu (iCur + 1)) (max mv (jCur + 1)) := by
  obtain ⟨hmu, hmv, hcov, _, hwu, hwv⟩ := hinv
  refine ⟨by omega, by omega, fun j i hdom hnz => ?_, by omega, fun _ => ?_, fun _ => ?_⟩
  · by_cases heq : j = jCur ∧ i = iCur
    · rcases heq with ⟨rfl, rfl⟩; omega
    · have ⟨h1, h2⟩ := hcov j i (by omega) hnz; omega
  · by_cases hgt : mu < iCur + 1
    · refine ⟨jCur, by omega, ?_⟩
      have heq : max mu (iCur + 1) - 1 = iCur := by omega
      rwa [heq]
    · have hmax : max mu (iCur + 1) = mu := by omega
      rw [hmax]
      obtain ⟨j, hjv, hnz'⟩ := hwu (by omega)
      exact ⟨j, by omega, hnz'⟩
  · by_cases hgt : mv < jCur + 1
    · refine ⟨iCur, by omega, ?_⟩
      have heq : max mv (jCur + 1) - 1 = jCur := by omega
      rwa [heq]
    · have hmax : max mv (jCur + 1) = mv := by omega
      rw [hmax]
      obtain ⟨i, hiu, hnz'⟩ := hwv (by omega)
      exact ⟨i, by omega, hnz'⟩

private theorem vkSsiTrimInv_next_row {grid : List VkAlgNumModel} {lu lv su jCur mu mv : Nat}
    (hinv : vkSsiTrimInv grid lu lv su jCur lu mu mv) :
    vkSsiTrimInv grid lu lv su (jCur + 1) 0 mu mv := by
  obtain ⟨hmu, hmv, hcov, hiff, hwu, hwv⟩ := hinv
  exact ⟨hmu, hmv, fun j i hdom hne => hcov j i (by omega) hne, hiff, hwu, hwv⟩

private theorem vkSsiTrimInv_finish {st : VkAlgArenaState} {grid : List VkAlgNumModel}
    {lu lv su mu mv : Nat} (hlu : lu ≤ su) (_hsu : su ≤ vkAlgMaxBivLen) (hlv : lv ≤ vkAlgMaxBivLen)
    (hgl : grid.length = vkAlgMaxBivLen * su) (hin : ∀ n ∈ grid, VkSsiNumInArena st n)
    (hzero : ∀ j, j < vkAlgMaxBivLen → ∀ i, i < su →
      (lv ≤ j ∨ lu ≤ i) → (grid.getD (j * su + i) default).len = 0)
    (hinv : vkSsiTrimInv grid lu lv su lv 0 mu mv) :
    let poly := vkSsiGridToPoly2 st.limbs lu lv su grid
    let poly' := vkSsiGridToPoly2 st.limbs mu mv su grid
    (∀ j, j < vkAlgMaxBivLen → ∀ i, i < su →
      (mv ≤ j ∨ mu ≤ i) → (grid.getD (j * su + i) default).len = 0) ∧
    VkSsiPoly2Trimmed mu mv poly' ∧
    (∀ j i, vkSsiPoly2Coeff poly' j i = vkSsiPoly2Coeff poly j i) ∧
    (∀ u v : CReal, vkAlgEvalPoly2Real poly' u v = vkAlgEvalPoly2Real poly u v) := by
  obtain ⟨hmu, hmv, hcov, hiff, hwu, hwv⟩ := hinv
  have hzero' : ∀ j, j < vkAlgMaxBivLen → ∀ i, i < su →
      (mv ≤ j ∨ mu ≤ i) → (grid.getD (j * su + i) default).len = 0 := by
    intro j hj i hi hor
    exact Classical.byContradiction fun hne => by
      have hinB : j < lv ∧ i < lu := by
        constructor <;> exact Classical.byContradiction fun hge =>
          hne (hzero j hj i hi (by omega))
      have ⟨h1, h2⟩ := hcov j i (Or.inl hinB) hne
      omega
  have hcoeff : ∀ j i, vkSsiPoly2Coeff (vkSsiGridToPoly2 st.limbs mu mv su grid) j i =
      vkSsiPoly2Coeff (vkSsiGridToPoly2 st.limbs lu lv su grid) j i := by
    intro j i
    by_cases hdom : j < vkAlgMaxBivLen ∧ i < su
    · rw [vkSsiGridToPoly2_coeff_all hzero' hdom.1 hdom.2,
        vkSsiGridToPoly2_coeff_all hzero hdom.1 hdom.2]
    · rw [vkSsiGridToPoly2_coeff, vkSsiGridToPoly2_coeff]
      have h1 : ¬ (j < mv ∧ i < mu) := by omega
      have h2 : ¬ (j < lv ∧ i < lu) := by omega
      simp only [h1, h2, ↓reduceIte]
  have hidxIn : ∀ j i, j < vkAlgMaxBivLen → i < su →
      VkAlgNumWf st.limbs (grid.getD (j * su + i) default) := by
    intro j i hj hi
    have hlt : j * su + i < grid.length := by
      have h' : (j + 1) * su ≤ vkAlgMaxBivLen * su := Nat.mul_le_mul_right su (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact (hin _ (List.getElem_mem hlt)).2
  have htrim : VkSsiPoly2Trimmed mu mv (vkSsiGridToPoly2 st.limbs mu mv su grid) := by
    refine ⟨vkSsiGridToPoly2_length .., vkSsiGridToPoly2_row_length st.limbs mu mv su grid,
      hiff, ?_, ?_⟩
    · intro hpos
      obtain ⟨j, hj, hne⟩ := hwu hpos
      refine ⟨j, hj, ?_⟩
      rw [vkSsiGridToPoly2_coeff]
      simp only [hj, show mu - 1 < mu by omega, and_self, ↓reduceIte]
      exact (vkSsiNumVal_ne_zero_iff (hidxIn j (mu - 1) (by omega) (by omega))).mpr hne
    · intro hpos
      obtain ⟨i, hi, hne⟩ := hwv hpos
      refine ⟨i, hi, ?_⟩
      rw [vkSsiGridToPoly2_coeff]
      simp only [show mv - 1 < mv by omega, hi, and_self, ↓reduceIte]
      exact (vkSsiNumVal_ne_zero_iff (hidxIn (mv - 1) i (by omega) (by omega))).mpr hne
  exact ⟨hzero', htrim, hcoeff, fun u v => vkSsi_evalPoly2Real_ext hcoeff u v⟩

/-- 6. [Tier 1] `brep_vkssi_poly2_trim` canonical degree-trimming WP. -/
public theorem brep_vkssi_poly2_trim_wp (Γ : Env) :
    ∀ xs m Q X, brepVkSsiPoly2TrimSpec xs m Q X →
      Func.wp Γ brep_vkssi_poly2_trim.body xs m Q X := by
  dsimp [brep_vkssi_poly2_trim]
  rintro ⟨pPtr, ⟨⟩⟩ m Q X ⟨cPtr, su, lu, lv, poly, st, R, hwf, hm0, hQ⟩
  obtain ⟨m1, m2, hu, hdj, ⟨grid, hluLe, hsuLe, hlvLe, hgl, hin, hzero, hpoly, ha⟩, hR⟩ :=
    sep_iff.mp hm0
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
      ml = m ∧ jBv.toNat ≤ lv ∧ vkSsiTrimInv grid lu lv su jBv.toNat 0 muBv.toNat mvBv.toNat)
    (μ := fun (_, _, jBv, ()) => lv - jBv.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, vkSsiTrimInv_init grid lu lv su⟩
  rename_i ihJ hjLe hInvJ
  dsimp only [wp_let, wp_load, wp_jnz, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals,
    Arg.val]
  refine ⟨_, hldLv, ?_, ?_⟩
  · intro hJLt
    have hjLt : jBv.toNat < lv := by simpa [hlvEq] using vkSsi_ult_true hJLt
    have hj1 := vkSsi_bv64_add1_toNat (x := jBv) (by unfold vkAlgMaxBivLen at *; omega)
    floop_inv
      (inv := fun (mu2Bv, mv2Bv, iBv, ()) mlI =>
        mlI = m ∧ iBv.toNat ≤ lu ∧
        vkSsiTrimInv grid lu lv su jBv.toNat iBv.toNat mu2Bv.toNat mv2Bv.toNat)
      (μ := fun (_, _, iBv, ()) => lu - iBv.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, hInvJ⟩
    rename_i ihI hiLe hInvI
    dsimp only [wp_let, wp_load, wp_jnz, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals,
      Arg.val]
    refine ⟨_, hldLu, ?_, ?_⟩
    · intro hILt
      have hiLt : iBv.toNat < lu := by simpa [hluEq] using vkSsi_ult_true hILt
      have hi1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkAlgMaxBivLen at *; omega)
      obtain ⟨hIdxEq, hIdxLt⟩ := vkSsi_poly2_idx_bv (jBv := jBv) (iBv := iBv) hsuLe
        (by omega) (by omega)
      have hGdCell : grid.getD (jBv.toNat * su + iBv.toNat) default =
          grid[jBv.toNat * su + iBv.toNat]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hldLen : loadVal m i64
          (cPtr + (jBv * BitVec.ofNat 64 su + iBv) * (32 : BitVec 64) + (8 : BitVec 64)) =
          some (BitVec.ofNat 64 (grid[jBv.toNat * su + iBv.toNat]'(by omega)).len) := by
        rw [vkSsi_addr_cell32, hIdxEq]
        exact vkSsiNumGrid_load_len hwf (by omega) hin (fperm% hmOpen)
      have hCellIdx : jBv.toNat * su + iBv.toNat < grid.length := by rw [hgl]; exact hIdxLt
      have hCellLenLt : (grid[jBv.toNat * su + iBv.toNat]'hCellIdx).len < 2 ^ 64 := by
        have h1 := (hin _ (List.getElem_mem hCellIdx)).1
        have h2 := hwf.1; have h3 := hwf.2.1; unfold vkAlgMaxCount at h3; omega
      have hCellLenBv : (BitVec.ofNat 64 (grid[jBv.toNat * su + iBv.toNat]'(by omega)).len).toNat =
          (grid[jBv.toNat * su + iBv.toNat]'(by omega)).len := vkSsi_bv64_ofNat_toNat hCellLenLt
      apply wp_join_group (ts := [i64, i64]) (P := fun (mu'Bv, mv'Bv, ()) ml' =>
        ml' = m ∧ vkSsiTrimInv grid lu lv su jBv.toNat (iBv.toNat + 1) mu'Bv.toNat mv'Bv.toNat)
      · rintro _J ⟨mu'Bv, mv'Bv, ⟨⟩⟩ ml' ⟨rfl, hInv'⟩
        simp only [Blocks.get]
        dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
        exact ihI (mu'Bv, mv'Bv, iBv + 1#64, ()) ml' (by dsimp only; rw [hi1]; omega)
          ⟨rfl, by dsimp only; rw [hi1]; omega, by dsimp only; rwa [hi1]⟩
      · intro J hJ
        dsimp only [wp_let, wp_load, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp,
          CmpOp.evalBits, vals, Arg.val]
        refine ⟨cPtr, hldC, _, hldLen, ?_, fun hLenZ => ?_⟩
        · intro hLenPos
          have hnz : (grid.getD (jBv.toNat * su + iBv.toNat) default).len ≠ 0 := by
            rw [hGdCell]
            have h := vkSsi_ugt_true (by simpa [CmpOp.evalBits] using hLenPos)
            rw [hCellLenBv] at h; omega
          apply wp_join_group (ts := [i64]) (P := fun (mu'Bv, ()) ml1 =>
            ml1 = m ∧ mu'Bv.toNat = max mu2Bv.toNat (iBv.toNat + 1))
          · rintro _Ju ⟨mu'Bv, ⟨⟩⟩ ml1 ⟨rfl, hmu'⟩
            apply wp_join_group (ts := [i64]) (P := fun (mv'Bv, ()) ml2 =>
              ml2 = ml1 ∧ mv'Bv.toNat = max mv2Bv.toNat (jBv.toNat + 1))
            · rintro _Jv ⟨mv'Bv, ⟨⟩⟩ ml2 ⟨rfl, hmv'⟩
              simp only [Blocks.get, wp_jump, vals, Arg.val]
              refine hJ (mu'Bv, mv'Bv, ()) ml2 ⟨rfl, ?_⟩
              rw [hmu', hmv']
              exact vkSsiTrimInv_step_nz hInvI hjLt hiLt hnz
            · intro Jv hJv
              dsimp only [wp_let, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp,
                CmpOp.evalBits, vals, Arg.val]
              have hj1' : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1 := hj1
              refine ⟨fun hgt => hJv _ ml1 ⟨rfl, ?_⟩, fun hle => hJv _ ml1 ⟨rfl, ?_⟩⟩
              · have h := vkSsi_ugt_true (by simpa [CmpOp.evalBits] using hgt); omega
              · have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hle); omega
          · intro Ju hJu
            dsimp only [wp_let, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits,
              vals, Arg.val]
            have hi1' : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 := hi1
            refine ⟨fun hgt => hJu _ m ⟨rfl, ?_⟩, fun hle => hJu _ m ⟨rfl, ?_⟩⟩
            · have h := vkSsi_ugt_true (by simpa [CmpOp.evalBits] using hgt); omega
            · have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hle); omega
        · have hz : (grid.getD (jBv.toNat * su + iBv.toNat) default).len = 0 := by
            rw [hGdCell]
            have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hLenZ)
            rw [hCellLenBv, show (0#64 : BitVec 64).toNat = 0 from rfl] at h; omega
          exact hJ (mu2Bv, mv2Bv, ()) m ⟨rfl, vkSsiTrimInv_step_zero hInvI hz⟩
    · intro hIGe
      have hiEq : iBv.toNat = lu := by
        have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hIGe)
        rw [hluEq] at h; omega
      simp only [wp_jump, vals, Arg.val]
      rw [hiEq] at hInvI
      exact ihJ (mu2Bv, mv2Bv, jBv + 1#64, ()) m (by dsimp only; rw [hj1]; omega)
        ⟨rfl, by dsimp only; rw [hj1]; omega,
          by dsimp only; rw [hj1]; exact vkSsiTrimInv_next_row hInvI⟩
  · intro hJGe
    have hjEq : jBv.toNat = lv := by
      have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hJGe)
      rw [hlvEq] at h; omega
    rw [hjEq] at hInvJ
    obtain ⟨hzero', htrim', hcoeff', heval'⟩ :=
      vkSsiTrimInv_finish hluLe hsuLe hlvLe hgl hin hzero hInvJ
    have hmuLe : muBv.toNat ≤ lu := hInvJ.1
    have hmvLe : mvBv.toNat ≤ lv := hInvJ.2.1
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
    subst hpoly
    exact hQ muBv.toNat mvBv.toNat (vkSsiGridToPoly2 st.limbs muBv.toNat mvBv.toNat su grid) m2
      htrim' hcoeff' heval'
      (sep_iff.mpr ⟨mA, mB, huA, hdjA,
        ⟨grid, by omega, hsuLe, by omega, hgl, hin, hzero', rfl, hA⟩, hB⟩)

/-! ## 3. `brep_vkssi_poly2_add_scale` & `brep_vkssi_poly2_mul` WP Proofs (fns 7–8) -/

private theorem vkSsiAddScale_early_ok {polyDst polySrc : VkAlgPoly2} {sLu sLv : Nat}
    {scaleBv flipBv : BitVec 64}
    (hsV : polySrc.length = sLv) (hsU : ∀ r ∈ polySrc, r.length = sLu)
    (hor : scaleBv = 0#64 ∨ sLu = 0 ∨ sLv = 0) :
    let sInt : Int := if flipBv = 0#64 then scaleBv.toInt else -scaleBv.toInt
    (∀ j i, vkSsiPoly2Coeff polyDst j i =
      vkSsiPoly2Coeff polyDst j i + sInt * vkSsiPoly2Coeff polySrc j i) ∧
    (∀ u v : CReal, vkAlgEvalPoly2Real polyDst u v =
      vkAlgEvalPoly2Real polyDst u v +
        CReal.ofRat (sInt : Rat) * vkAlgEvalPoly2Real polySrc u v) := by
  dsimp only
  have hc : ∀ j i, vkSsiPoly2Coeff polyDst j i =
      vkSsiPoly2Coeff polyDst j i +
        (if flipBv = 0#64 then scaleBv.toInt else -scaleBv.toInt) *
          vkSsiPoly2Coeff polySrc j i := by
    intro j i
    rcases hor with rfl | hlu | hlv
    · have h0 : (0#64 : BitVec 64).toInt = 0 := by decide
      rw [h0]; split <;> omega
    · have h0 : vkSsiPoly2Coeff polySrc j i = 0 := by
        unfold vkSsiPoly2Coeff
        by_cases hj : j < polySrc.length
        · have hr : polySrc.getD j [] = polySrc[j]'hj := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          rw [hr, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [hsU _ (List.getElem_mem hj)]; omega)]; rfl
        · have hnil : polySrc.getD j [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hnil]; rfl
      rw [h0]; omega
    · have h0 : vkSsiPoly2Coeff polySrc j i = 0 := by
        unfold vkSsiPoly2Coeff
        have hnil : polySrc.getD j [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hnil]; rfl
      rw [h0]; omega
  exact ⟨hc, fun u v => vkSsi_evalPoly2Real_add_scale hc u v⟩

private def vkSsiAddScaleInv (limbs : List Nat) (dstSu : Nat)
    (dGrid : List VkAlgNumModel) (polyDst polySrc : VkAlgPoly2) (sInt : Int)
    (dLu dLv sLu sLv jCur iCur : Nat) : Prop :=
  (∀ j, j < vkAlgMaxBivLen → ∀ i, i < dstSu →
    let visited := (j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur)
    vkAlgNumVal limbs (dGrid.getD (j * dstSu + i) default) =
      if visited then vkSsiPoly2Coeff polyDst j i + sInt * vkSsiPoly2Coeff polySrc j i
      else vkSsiPoly2Coeff polyDst j i) ∧
  (∀ j, j < vkAlgMaxBivLen → ∀ i, i < dstSu →
    (max dLv sLv ≤ j ∨ max dLu sLu ≤ i) →
    (dGrid.getD (j * dstSu + i) default).len = 0)

private theorem vkSsiAddScaleInv_extends {s1 s2 : VkAlgArenaState} {dstSu : Nat}
    {dGrid : List VkAlgNumModel} {polyDst polySrc : VkAlgPoly2} {sInt : Int}
    {dLu dLv sLu sLv jCur iCur : Nat}
    (h1 : s1.Wf) (h2 : s2.Wf) (hext : s1.Extends s2)
    (hgl : dGrid.length = vkAlgMaxBivLen * dstSu) (hin : ∀ n ∈ dGrid, VkSsiNumInArena s1 n)
    (hinv : vkSsiAddScaleInv s1.limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv jCur iCur) :
    vkSsiAddScaleInv s2.limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv jCur iCur := by
  refine ⟨fun j hj i hi => ?_, hinv.2⟩
  have hlt : j * dstSu + i < dGrid.length := by
    have h' : (j + 1) * dstSu ≤ vkAlgMaxBivLen * dstSu := Nat.mul_le_mul_right dstSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'; omega
  have hgd : dGrid.getD (j * dstSu + i) default = dGrid[j * dstSu + i]'hlt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hgd, vkSsiNumVal_extends h1 h2 hext (hin _ (List.getElem_mem hlt)), ← hgd]
  exact hinv.1 j hj i hi

private theorem vkSsiAddScaleInv_step_zero {limbs : List Nat} {dstSu : Nat}
    {dGrid : List VkAlgNumModel} {polyDst polySrc : VkAlgPoly2} {sInt : Int}
    {dLu dLv sLu sLv jCur iCur : Nat}
    (hinv : vkSsiAddScaleInv limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv jCur iCur)
    (hz : vkSsiPoly2Coeff polySrc jCur iCur = 0) :
    vkSsiAddScaleInv limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv jCur (iCur + 1) := by
  refine ⟨fun j hj i hi => ?_, hinv.2⟩
  have hprev := hinv.1 j hj i hi
  by_cases heq : j = jCur ∧ i = iCur
  · rcases heq with ⟨rfl, rfl⟩
    dsimp only at hprev ⊢
    simp only [Nat.lt_irrefl, false_and, true_and, false_or, ↓reduceIte] at hprev
    simp only [Nat.lt_irrefl, false_and, true_and, false_or, Nat.lt_succ_self, ↓reduceIte,
      hz, Int.mul_zero, Int.add_zero]
    exact hprev
  · have hiff : ((j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur + 1)) ↔
        ((j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur)) := by omega
    dsimp only at hprev ⊢
    by_cases hv : (j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur)
    · have hv' : (j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur + 1) := hiff.mpr hv
      simp only [hv, ↓reduceIte] at hprev; simp only [hv', ↓reduceIte]; exact hprev
    · have hv' : ¬ ((j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur + 1)) := fun h => hv (hiff.mp h)
      simp only [hv, ↓reduceIte] at hprev; simp only [hv', ↓reduceIte]; exact hprev

private theorem vkSsiAddScaleInv_step_set {stI stA : VkAlgArenaState} {dstSu : Nat}
    {dGrid : List VkAlgNumModel} {resA : VkAlgNumModel} {polyDst polySrc : VkAlgPoly2}
    {sInt : Int} {dLu dLv sLu sLv jCur iCur : Nat}
    (hwfI : stI.Wf) (hwfA : stA.Wf) (hext : stI.Extends stA)
    (hgl : dGrid.length = vkAlgMaxBivLen * dstSu) (hin : ∀ n ∈ dGrid, VkSsiNumInArena stI n)
    (hjLt : jCur < sLv) (hiLt : iCur < sLu) (hsLu : sLu ≤ dstSu) (hsLv : sLv ≤ vkAlgMaxBivLen)
    (hinv : vkSsiAddScaleInv stI.limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv jCur iCur)
    (hval : vkAlgNumVal stA.limbs resA =
      vkSsiPoly2Coeff polyDst jCur iCur + sInt * vkSsiPoly2Coeff polySrc jCur iCur) :
    vkSsiAddScaleInv stA.limbs dstSu (dGrid.set (jCur * dstSu + iCur) resA)
      polyDst polySrc sInt dLu dLv sLu sLv jCur (iCur + 1) := by
  have hinvA := vkSsiAddScaleInv_extends hwfI hwfA hext hgl hin hinv
  have hidxLt : jCur * dstSu + iCur < dGrid.length := by
    have h' : (jCur + 1) * dstSu ≤ vkAlgMaxBivLen * dstSu := Nat.mul_le_mul_right dstSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'; omega
  have hidxInj : ∀ j i, i < dstSu → j * dstSu + i = jCur * dstSu + iCur →
      j = jCur ∧ i = iCur := by
    intro j i hi heq
    have hd : (j * dstSu + i) / dstSu = (jCur * dstSu + iCur) / dstSu := congrArg (· / dstSu) heq
    have hm : (j * dstSu + i) % dstSu = (jCur * dstSu + iCur) % dstSu := congrArg (· % dstSu) heq
    have hpos : 0 < dstSu := by omega
    rw [Nat.mul_comm j dstSu, Nat.mul_comm jCur dstSu, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hi, Nat.div_eq_of_lt (by omega : iCur < dstSu)] at hd
    rw [Nat.mul_comm j dstSu, Nat.mul_comm jCur dstSu, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega : iCur < dstSu)] at hm
    omega
  refine ⟨fun j hj i hi => ?_, fun j hj i hi hor => ?_⟩
  · have hlt : j * dstSu + i < dGrid.length := by
      have h' : (j + 1) * dstSu ≤ vkAlgMaxBivLen * dstSu := Nat.mul_le_mul_right dstSu (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'; omega
    by_cases heq : j = jCur ∧ i = iCur
    · rcases heq with ⟨rfl, rfl⟩
      have hgd : (dGrid.set (j * dstSu + i) resA).getD (j * dstSu + i) default = resA := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidxLt]),
          Option.getD_some, List.getElem_set_self]
      dsimp only
      simp only [Nat.lt_irrefl, false_and, true_and, false_or, Nat.lt_succ_self, ↓reduceIte, hgd]
      exact hval
    · have hne : j * dstSu + i ≠ jCur * dstSu + iCur := fun h => heq (hidxInj j i hi h)
      have hgd : (dGrid.set (jCur * dstSu + iCur) resA).getD (j * dstSu + i) default =
          dGrid.getD (j * dstSu + i) default := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
          List.getElem_set_ne (Ne.symm hne), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [hgd]
      have hprev := hinvA.1 j hj i hi
      have hiff : ((j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur + 1)) ↔
          ((j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur)) := by omega
      dsimp only at hprev ⊢
      by_cases hv : (j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur)
      · have hv' : (j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur + 1) := hiff.mpr hv
        simp only [hv, ↓reduceIte] at hprev; simp only [hv', ↓reduceIte]; exact hprev
      · have hv' : ¬ ((j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < iCur + 1)) := fun h => hv (hiff.mp h)
        simp only [hv, ↓reduceIte] at hprev; simp only [hv', ↓reduceIte]; exact hprev
  · have hlt : j * dstSu + i < dGrid.length := by
      have h' : (j + 1) * dstSu ≤ vkAlgMaxBivLen * dstSu := Nat.mul_le_mul_right dstSu (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h'; omega
    have hne : j * dstSu + i ≠ jCur * dstSu + iCur := fun h => by
      have ⟨h1, h2⟩ := hidxInj j i hi h; omega
    have hgd : (dGrid.set (jCur * dstSu + iCur) resA).getD (j * dstSu + i) default =
        dGrid.getD (j * dstSu + i) default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
        List.getElem_set_ne (Ne.symm hne), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hgd]; exact hinvA.2 j hj i hi hor

private theorem vkSsiAddScaleInv_next_row {limbs : List Nat} {dstSu : Nat}
    {dGrid : List VkAlgNumModel} {polyDst polySrc : VkAlgPoly2} {sInt : Int}
    {dLu dLv sLu sLv jCur : Nat}
    (hinv : vkSsiAddScaleInv limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv jCur sLu) :
    vkSsiAddScaleInv limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv (jCur + 1) 0 := by
  refine ⟨fun j hj i hi => ?_, hinv.2⟩
  have hprev := hinv.1 j hj i hi
  have hiff : ((j < jCur + 1 ∧ i < sLu) ∨ (j = jCur + 1 ∧ i < 0)) ↔
      ((j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < sLu)) := by omega
  dsimp only at hprev ⊢
  by_cases hv : (j < jCur ∧ i < sLu) ∨ (j = jCur ∧ i < sLu)
  · have hv' : (j < jCur + 1 ∧ i < sLu) ∨ (j = jCur + 1 ∧ i < 0) := hiff.mpr hv
    simp only [hv, ↓reduceIte] at hprev; simp only [hv', ↓reduceIte]; exact hprev
  · have hv' : ¬ ((j < jCur + 1 ∧ i < sLu) ∨ (j = jCur + 1 ∧ i < 0)) := fun h => hv (hiff.mp h)
    simp only [hv, ↓reduceIte] at hprev; simp only [hv', ↓reduceIte]; exact hprev

private theorem vkSsiAddScaleInv_finish {limbs : List Nat} {dstSu dLu dLv sLu sLv : Nat}
    {dGrid : List VkAlgNumModel} {polyDst polySrc : VkAlgPoly2} {sInt : Int}
    (hdLu : dLu ≤ dstSu) (hdLv : dLv ≤ vkAlgMaxBivLen)
    (hsLu : sLu ≤ dstSu) (hsLv : sLv ≤ vkAlgMaxBivLen)
    (hdV : polyDst.length = dLv) (hdU : ∀ r ∈ polyDst, r.length = dLu)
    (hsV : polySrc.length = sLv) (hsU : ∀ r ∈ polySrc, r.length = sLu)
    (hinv : vkSsiAddScaleInv limbs dstSu dGrid polyDst polySrc sInt dLu dLv sLu sLv sLv 0) :
    let dLu2 := max dLu sLu
    let dLv2 := max dLv sLv
    let polyDst' := vkSsiGridToPoly2 limbs dLu2 dLv2 dstSu dGrid
    (∀ j i, vkSsiPoly2Coeff polyDst' j i =
      vkSsiPoly2Coeff polyDst j i + sInt * vkSsiPoly2Coeff polySrc j i) ∧
    (∀ u v : CReal, vkAlgEvalPoly2Real polyDst' u v =
      vkAlgEvalPoly2Real polyDst u v +
        CReal.ofRat (sInt : Rat) * vkAlgEvalPoly2Real polySrc u v) := by
  dsimp only
  have hc : ∀ j i, vkSsiPoly2Coeff (vkSsiGridToPoly2 limbs (max dLu sLu) (max dLv sLv) dstSu dGrid)
      j i = vkSsiPoly2Coeff polyDst j i + sInt * vkSsiPoly2Coeff polySrc j i := by
    intro j i
    by_cases hdom : j < vkAlgMaxBivLen ∧ i < dstSu
    · rw [vkSsiGridToPoly2_coeff_all hinv.2 hdom.1 hdom.2]
      have h1 := hinv.1 j hdom.1 i hdom.2
      dsimp only at h1
      by_cases hsrc : j < sLv ∧ i < sLu
      · have hv : (j < sLv ∧ i < sLu) ∨ (j = sLv ∧ i < 0) := Or.inl hsrc
        simp only [hv, ↓reduceIte] at h1; exact h1
      · have hv : ¬ ((j < sLv ∧ i < sLu) ∨ (j = sLv ∧ i < 0)) := by omega
        simp only [hv, ↓reduceIte] at h1
        have hs0 : vkSsiPoly2Coeff polySrc j i = 0 := by
          unfold vkSsiPoly2Coeff
          by_cases hj : j < polySrc.length
          · have hr : polySrc.getD j [] = polySrc[j]'hj := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            rw [hr, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by rw [hsU _ (List.getElem_mem hj)]; omega)]; rfl
          · have hnil : polySrc.getD j [] = [] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [hnil]; rfl
        rw [hs0, Int.mul_zero, Int.add_zero]; exact h1
    · have hOut : ∀ (p : VkAlgPoly2) (lu lv : Nat),
          p.length = lv → (∀ r ∈ p, r.length = lu) → lu ≤ dstSu → lv ≤ vkAlgMaxBivLen →
          vkSsiPoly2Coeff p j i = 0 := by
        intro p lu lv hV hU hlu hlv
        unfold vkSsiPoly2Coeff
        by_cases hj : j < p.length
        · have hr : p.getD j [] = p[j]'hj := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          rw [hr, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [hU _ (List.getElem_mem hj)]; omega)]; rfl
        · have hnil : p.getD j [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hnil]; rfl
      rw [hOut _ (max dLu sLu) (max dLv sLv) (vkSsiGridToPoly2_length ..)
            (vkSsiGridToPoly2_row_length limbs (max dLu sLu) (max dLv sLv) dstSu dGrid)
            (by omega) (by omega),
          hOut polyDst dLu dLv hdV hdU hdLu hdLv,
          hOut polySrc sLu sLv hsV hsU hsLu hsLv]
      omega
  exact ⟨hc, fun u v => vkSsi_evalPoly2Real_add_scale hc u v⟩

private theorem vkSsi_poly2_addScale_step_ok
    {st st1 stI stM stA : VkAlgArenaState} {polyDst polySrc : VkAlgPoly2}
    {sGrid dGridI : List VkAlgNumModel} {t0 t1 resA : VkAlgNumModel}
    {sSu dstSu dLu dLv sLu sLv j i : Nat} {scaleBv flipBv : BitVec 64}
    (hwf0 : st.Wf) (hwf1 : st1.Wf) (hwfI : stI.Wf) (hwfM : stM.Wf) (hwfA : stA.Wf)
    (hext0I : st.Extends stI) (hext1I : st1.Extends stI)
    (hextM : stI.Extends stM) (hextA : stM.Extends stA)
    (hdGlI : dGridI.length = vkAlgMaxBivLen * dstSu)
    (hdInI : ∀ n ∈ dGridI, VkSsiNumInArena stI n)
    (hdInM : ∀ n ∈ dGridI, VkSsiNumInArena stM n)
    (hjLt : j < sLv) (hiLt : i < sLu) (hsLuLeDst : sLu ≤ dstSu) (hsLvLe : sLv ≤ vkAlgMaxBivLen)
    (hsIdxLt : j * sSu + i < sGrid.length) (hdIdxLt : j * dstSu + i < dGridI.length)
    (hsIn : VkSsiNumInArena st (sGrid[j * sSu + i]'hsIdxLt)) (ht0In : VkSsiNumInArena st1 t0)
    (ht0Val : vkAlgNumVal st1.limbs t0 = scaleBv.toInt)
    (hsCoeffEq : vkSsiPoly2Coeff polySrc j i = vkAlgNumVal st.limbs (sGrid[j * sSu + i]'hsIdxLt))
    (ht1Val : vkAlgNumVal stM.limbs t1 =
      vkAlgNumVal stI.limbs (sGrid[j * sSu + i]'hsIdxLt) * vkAlgNumVal stI.limbs t0)
    (hResIn : VkSsiNumInArena stA resA)
    (hResVal : vkAlgNumVal stA.limbs resA =
      if flipBv = 0#64 then
        vkAlgNumVal stM.limbs (vkSsiNumNormPad (dGridI[j * dstSu + i]'hdIdxLt)) +
          vkAlgNumVal stM.limbs t1
      else
        vkAlgNumVal stM.limbs (vkSsiNumNormPad (dGridI[j * dstSu + i]'hdIdxLt)) -
          vkAlgNumVal stM.limbs t1)
    (hInvI : vkSsiAddScaleInv stI.limbs dstSu dGridI polyDst polySrc
      (if flipBv = 0#64 then scaleBv.toInt else -scaleBv.toInt) dLu dLv sLu sLv j i) :
    (∀ n ∈ dGridI.set (j * dstSu + i) resA, VkSsiNumInArena stA n) ∧
    vkSsiAddScaleInv stA.limbs dstSu (dGridI.set (j * dstSu + i) resA) polyDst polySrc
      (if flipBv = 0#64 then scaleBv.toInt else -scaleBv.toInt) dLu dLv sLu sLv j (i + 1) := by
  have hResValExact : vkAlgNumVal stA.limbs resA =
      vkSsiPoly2Coeff polyDst j i +
        (if flipBv = 0#64 then scaleBv.toInt else -scaleBv.toInt) *
          vkSsiPoly2Coeff polySrc j i := by
    have hOld := hInvI.1 j (by omega) i (by omega)
    dsimp only at hOld
    simp only [Nat.lt_irrefl, false_and, true_and, false_or, ↓reduceIte] at hOld
    have hGdD : dGridI.getD (j * dstSu + i) default = dGridI[j * dstSu + i]'hdIdxLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdIdxLt, Option.getD_some]
    rw [hGdD] at hOld
    have hOldM : vkAlgNumVal stM.limbs (vkSsiNumNormPad (dGridI[j * dstSu + i]'hdIdxLt)) =
        vkSsiPoly2Coeff polyDst j i := by
      rw [vkSsiNumNormPad_val,
        vkSsiNumVal_extends hwfI hwfM hextM (hdInI _ (List.getElem_mem hdIdxLt)), hOld]
    have ht1Exact : vkAlgNumVal stM.limbs t1 = vkSsiPoly2Coeff polySrc j i * scaleBv.toInt := by
      rw [ht1Val, vkSsiNumVal_extends hwf0 hwfI hext0I hsIn,
        vkSsiNumVal_extends hwf1 hwfI hext1I ht0In, ht0Val, hsCoeffEq]
    rw [hResVal, hOldM, ht1Exact]
    by_cases hfl : flipBv = 0#64
    · simp only [hfl, ↓reduceIte, Int.mul_comm]
    · simp only [hfl, ↓reduceIte, Int.neg_mul, Int.mul_comm]; omega
  refine ⟨fun n hn => ?_, vkSsiAddScaleInv_step_set hwfI hwfA
    (vkSsiArenaExtends_trans hextM hextA) hdGlI hdInI hjLt hiLt hsLuLeDst hsLvLe hInvI
    hResValExact⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
  by_cases hki : k = j * dstSu + i
  · subst hki; rw [List.getElem_set_self]; exact hResIn
  · rw [List.getElem_set_ne (Ne.symm hki)]
    exact vkSsiNumInArena_extends hwfM hwfA hextA
      (hdInM _ (List.getElem_mem (by simp at hk; omega)))

/-- 7. [Tier 1] `brep_vkssi_poly2_add_scale` exact bivariate linear-combination WP. -/
public theorem brep_vkssi_poly2_add_scale_wp (Γ : Env)
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec) :
    ∀ xs m Q X, brepVkSsiPoly2AddScaleSpec xs m Q X →
      Func.wp Γ brep_vkssi_poly2_add_scale.body xs m Q X := by
  dsimp [brep_vkssi_poly2_add_scale]
  rintro ⟨arenaPtr, dstPtr, srcPtr, scaleBv, flipBv, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, dstCPtr, dstSu, dLu, dLv, sLu, sLv, polyDst, polySrc, st, R, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆
      VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m)
  obtain ⟨sCPtr, sSu, sGrid, hsLuLe, hsSuLe, hsLvLe, hsGl, hsZero, hsPoly,
    hsLdC, hsLdLu, hsLdLv, hsLdSu, hsCells⟩ := hRoR mR hRm
  have hsV : polySrc.length = sLv := by rw [hsPoly]; exact vkSsiGridToPoly2_length ..
  have hsU : ∀ r ∈ polySrc, r.length = sLu := by
    rw [hsPoly]; exact vkSsiGridToPoly2_row_length st.limbs sLu sLv sSu sGrid
  have hSLuEq : (BitVec.ofNat 64 sLu).toNat = sLu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hSLvEq : (BitVec.ofNat 64 sLv).toNat = sLv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hDLuEq : (BitVec.ofNat 64 dLu).toNat = dLu := by
    obtain ⟨_, _, _, _, ⟨_, hdLu0, hdSuLe, _, _, _, _, _, _⟩, _⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ _) m)
    exact vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hDLvEq : (BitVec.ofNat 64 dLv).toNat = dLv := by
    obtain ⟨_, _, _, _, ⟨_, _, _, hdLv0, _, _, _, _, _⟩, _⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ _) m)
    exact vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hRet1Early : (scaleBv = 0#64 ∨ sLu = 0 ∨ sLv = 0) → Q (1#64, ()) m := fun hor =>
    hQ 1#64 st m (Or.inl rfl) hwf0 (vkSsiArenaExtends_refl st)
      (fun _ =>
        let h := vkSsiAddScale_early_ok hsV hsU hor
        ⟨dLu, dLv, polyDst, h.1, h.2, vkSsi_sep_eq_to_pred hRm hmEq⟩)
      (fun hc => by cases hc)
  have hRet5 : Q (5#64, ()) m :=
    hQ 5#64 st m (Or.inr rfl) hwf0 (vkSsiArenaExtends_refl st) (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm
        (fperm% (vkSsiPoly2BufAt_to_slot (fperm% hmEq : (VkSsiPoly2BufAt _ _ _ _ _ _ _ ⋆ _) m))))
  have hEqM : (Eq mR ⋆ _) m := fperm% hmEq
  have hLdSLu := loadVal_frame hEqM hsLdLu
  have hLdSLv := loadVal_frame hEqM hsLdLv
  obtain ⟨_, _, _, _, ⟨dGrid0, hdLu0, hdSuLe, hdLv0, hdGl0, hdIn0, hdZero0, hdPoly0, _⟩, _⟩ :=
    sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ _) m)
  have hdV : polyDst.length = dLv := by rw [hdPoly0]; exact vkSsiGridToPoly2_length ..
  have hdU : ∀ r ∈ polyDst, r.length = dLu := by
    rw [hdPoly0]; exact vkSsiGridToPoly2_row_length st.limbs dLu dLv dstSu dGrid0
  have hDSuEq : (BitVec.ofNat 64 dstSu).toNat = dstSu :=
    vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)
  have hLdDSu : loadVal m i64 (dstPtr + (24 : BitVec 64)) = some (BitVec.ofNat 64 dstSu) := by
    obtain ⟨m1, m2, hu1, hdj1, ⟨_, _, _, _, _, _, _, _, ha1⟩, hF1⟩ :=
      sep_iff.mp (fperm% hmEq : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ _) m)
    have h1 : (array64 dstPtr _ ⋆ _) m :=
      fperm% (sep_iff.mpr ⟨m1, m2, hu1, hdj1, ha1, hF1⟩ : ((_ ⋆ _) ⋆ _) m)
    exact (vkSsi_poly2_hdr_loads h1).2.2.2
  have hLdTmp := vkSsiArenaAt_load_tmp (fperm% hmEq : (VkSsiArenaAt _ _ _ _ ⋆ _) m)
  let sInt : Int := if flipBv = 0#64 then scaleBv.toInt else -scaleBv.toInt
  unfold Func.wp brep_vkssi_poly2_add_scale_body
  dsimp only [wp_let, wp_jnz, wp_ret, wp_load, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits,
    vals, Arg.val]
  refine ⟨fun hSc0 => hRet1Early (Or.inl (of_decide_eq_true hSc0)), fun _ =>
    ⟨_, hLdSLu, fun hLu0 => hRet1Early (Or.inr (Or.inl (by
      have h : BitVec.ofNat 64 sLu = 0#64 := of_decide_eq_true hLu0
      have h' := congrArg BitVec.toNat h; rw [hSLuEq] at h'; exact h'))), fun _ =>
      ⟨_, hLdSLv, fun hLv0 => hRet1Early (Or.inr (Or.inr (by
        have h : BitVec.ofNat 64 sLv = 0#64 := of_decide_eq_true hLv0
        have h' := congrArg BitVec.toNat h; rw [hSLvEq] at h'; exact h'))), fun _ =>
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
      VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ Eq mR,
    fperm% hSp, fun rc1 st1 m1 hrc1 hwf1 hext1 hOk1 hCap1 => ?_⟩
  dsimp only [wp_let, wp_jnz, wp_ret, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits, vals,
    Arg.val]
  constructor
  · intro hrcNe
    rcases hrc1 with rfl | rfl
    · simp at hrcNe
    · obtain ⟨rfl, rfl⟩ := hCap1 rfl; exact hRet5
  · intro hrcEq
    have hrc1Ok : rc1 = 1#64 := vkSsi_ne_false hrcEq
    obtain ⟨t0, ht0In, ht0Val, hm1⟩ := hOk1 hrc1Ok
    have hm1P := vkSsiPoly2BufAt_extends hwf0 hwf1 hext1
      (fperm% hm1 : (VkSsiPoly2BufAt dstPtr dstCPtr dstSu st dLu dLv polyDst ⋆ _) m1)
    obtain ⟨mD, mF, huD, hdjD,
      ⟨dGrid1, _, _, _, hdGl1, hdIn1, hdZero1, hdPoly1, hdArr1⟩, hF1⟩ := sep_iff.mp hm1P
    have hm1Open : (array64 dstPtr
        [dstCPtr, BitVec.ofNat 64 dLu, BitVec.ofNat 64 dLv, BitVec.ofNat 64 dstSu] ⋆
        array64 dstCPtr (dGrid1.flatMap vkSsiNumWords) ⋆
        VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
        VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
        VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) m1 :=
      fperm% (sep_iff.mpr ⟨mD, mF, huD, hdjD, hdArr1, hF1⟩ : ((_ ⋆ _) ⋆ _) m1)
    have hInvInit : vkSsiAddScaleInv st1.limbs dstSu dGrid1 polyDst polySrc sInt
        dLu dLv sLu sLv 0 0 := by
      refine ⟨fun j hj i hi => ?_, fun j hj i hi hor => hdZero1 j hj i hi (by omega)⟩
      dsimp only
      rw [ite_eq_right (fun h => by omega), hdPoly1,
        vkSsiGridToPoly2_coeff_all hdZero1 hj hi]
    have hEq1 : (Eq mR ⋆ _) m1 := fperm% hm1Open
    have hldSSu1 := loadVal_frame hEq1 hsLdSu
    have hldDSu1 := (vkSsi_poly2_hdr_loads (fperm% hm1Open : (array64 dstPtr _ ⋆ _) m1)).2.2.2
    simp only [wp_load]
    refine ⟨_, hldSSu1, _, hldDSu1, ?_⟩
    floop_inv
      (inv := fun (_rcJ, jBv, ()) mlJ =>
        ∃ (stJ : VkAlgArenaState) (dGridJ : List VkAlgNumModel),
          jBv.toNat ≤ sLv ∧ stJ.Wf ∧ st1.Extends stJ ∧
          dGridJ.length = vkAlgMaxBivLen * dstSu ∧
          (∀ n ∈ dGridJ, VkSsiNumInArena stJ n) ∧
          vkSsiAddScaleInv stJ.limbs dstSu dGridJ polyDst polySrc sInt dLu dLv sLu sLv jBv.toNat 0 ∧
          (array64 dstPtr
            [dstCPtr, BitVec.ofNat 64 dLu, BitVec.ofNat 64 dLv, BitVec.ofNat 64 dstSu] ⋆
           array64 dstCPtr (dGridJ.flatMap vkSsiNumWords) ⋆
           VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stJ ⋆
           VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
           VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) mlJ)
      (μ := fun (_, jBv, ()) => sLv - jBv.toNat)
    · fjump
      exact ⟨st1, dGrid1, Nat.zero_le _, hwf1, vkSsiArenaExtends_refl st1, hdGl1, hdIn1,
        hInvInit, hm1Open⟩
    rename_i mlJ ihJ stJ dGridJ hjLe hwfJ hextJ hdGlJ hdInJ hInvJ hmJ
    have hEqJ : (Eq mR ⋆ _) mlJ := fperm% hmJ
    dsimp only [wp_let, wp_load, wp_jnz, Op.wp, OpCode.wp, lift2, liftCmp, CmpOp.evalBits,
      vals, Arg.val]
    refine ⟨_, loadVal_frame hEqJ hsLdLv, ?_, ?_⟩
    · intro hJLt
      have hjLt : jBv.toNat < sLv := by simpa [hSLvEq] using vkSsi_ult_true hJLt
      have hj1 := vkSsi_bv64_add1_toNat (x := jBv) (by unfold vkAlgMaxBivLen at *; omega)
      floop_inv
        (inv := fun (_rcI, iBv, ()) mlI =>
          ∃ (stI : VkAlgArenaState) (dGridI : List VkAlgNumModel),
            iBv.toNat ≤ sLu ∧ stI.Wf ∧ stJ.Extends stI ∧
            dGridI.length = vkAlgMaxBivLen * dstSu ∧
            (∀ n ∈ dGridI, VkSsiNumInArena stI n) ∧
            vkSsiAddScaleInv stI.limbs dstSu dGridI polyDst polySrc sInt
              dLu dLv sLu sLv jBv.toNat iBv.toNat ∧
            (array64 dstPtr
              [dstCPtr, BitVec.ofNat 64 dLu, BitVec.ofNat 64 dLv, BitVec.ofNat 64 dstSu] ⋆
             array64 dstCPtr (dGridI.flatMap vkSsiNumWords) ⋆
             VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆
             VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
             VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) mlI)
        (μ := fun (_, iBv, ()) => sLu - iBv.toNat)
      · fjump
        exact ⟨stJ, dGridJ, Nat.zero_le _, hwfJ, vkSsiArenaExtends_refl stJ, hdGlJ, hdInJ,
          hInvJ, hmJ⟩
      rename_i mlI ihI stI dGridI hiLe hwfI hextI hdGlI hdInI hInvI hmI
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
        have hsCoeffEq : vkSsiPoly2Coeff polySrc jBv.toNat iBv.toNat =
            vkAlgNumVal st.limbs (sGrid[jBv.toNat * sSu + iBv.toNat]'(by omega)) := by
          rw [hsPoly, vkSsiGridToPoly2_coeff]
          simp only [hjLt, hiLt, and_self, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        apply wp_join_group (ts := [i64]) (P := fun (_rcN, ()) mlN =>
          ∃ (stN : VkAlgArenaState) (dGridN : List VkAlgNumModel),
            stN.Wf ∧ stI.Extends stN ∧ dGridN.length = vkAlgMaxBivLen * dstSu ∧
            (∀ n ∈ dGridN, VkSsiNumInArena stN n) ∧
            vkSsiAddScaleInv stN.limbs dstSu dGridN polyDst polySrc sInt
              dLu dLv sLu sLv jBv.toNat (iBv.toNat + 1) ∧
            (array64 dstPtr
              [dstCPtr, BitVec.ofNat 64 dLu, BitVec.ofNat 64 dLv, BitVec.ofNat 64 dstSu] ⋆
             array64 dstCPtr (dGridN.flatMap vkSsiNumWords) ⋆
             VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stN ⋆
             VkSsiNumAt tmpPtr t0 ⋆ VkSsiNumSlot (tmpPtr + (32 : BitVec 64)) ⋆
             VkSsiWordSlots (tmpPtr + (64 : BitVec 64)) 56 ⋆ Eq mR) mlN)
        · rintro _Jn ⟨rcN, ⟨⟩⟩ mlN ⟨stN, dGridN, hwfN, hextN, hdGlN, hdInN, hInvN, hmN⟩
          simp only [Blocks.get]
          dsimp only [wp_let, wp_jump, Op.wp, OpCode.wp, lift2, vals, Arg.val]
          exact ihI (rcN, iBv + 1#64, ()) mlN (by dsimp only; omega)
            ⟨stN, dGridN, by dsimp only; omega, hwfN, vkSsiArenaExtends_trans hextI hextN,
             hdGlN, hdInN, by dsimp only; rwa [hi1], hmN⟩
        · intro Jn hJn
          dsimp only [wp_let, wp_jnz, wp_jump, wp_load, Op.wp, OpCode.wp, lift2, liftCmp,
            CmpOp.evalBits, vals, Arg.val]
          refine ⟨sCPtr, loadVal_frame hEqI hsLdC, _, hldSLen, ?_, fun hSLenZ => ?_⟩
          · intro _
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
                have hmSlot := vkSsi_poly2_grid_to_slot hdSuLe hdGlI
                  (fperm% hAr : ((array64 dstPtr _ ⋆ array64 dstCPtr _) ⋆
                    (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stM ⋆ Eq mR)) mM)
                exact hQ 5#64 stM mM (Or.inr rfl) hwfM hext0I (fun hc => by cases hc)
                  (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hmSlot))
            · intro hrcMEq
              obtain ⟨t1, ht1In, ht1Val, hmM⟩ := hOkM (vkSsi_ne_false hrcMEq)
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
                  have hmSlot := vkSsi_poly2_grid_to_slot hdSuLe hdGlI
                    (fperm% hAr : ((array64 dstPtr _ ⋆ array64 dstCPtr _) ⋆
                      (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stA ⋆ Eq mR)) mA')
                  exact hQ 5#64 stA mA' (Or.inr rfl) hwfA
                    (vkSsiArenaExtends_trans hext0I hextM) (fun hc => by cases hc)
                    (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hmSlot))
              · intro hrcAEq
                obtain ⟨resA, hResIn, hResVal, hmA⟩ := hOkA (vkSsi_ne_false hrcAEq)
                have hUnc := vkSsiNumGrid_uncarve (idx := jBv.toNat * dstSu + iBv.toNat)
                  (by omega) (fperm% hmA)
                have hS1 := vkSsiNumAt_to_slot_sep
                  (fperm% hUnc : (VkSsiNumAt (tmpPtr + 32) t1 ⋆ _) mA')
                obtain ⟨hdInN, hInvN⟩ := vkSsi_poly2_addScale_step_ok hwf0 hwf1 hwfI hwfM hwfA
                  hext0I hext1I hextM hextA hdGlI hdInI hdInM hjLt hiLt hsLuLeDst hsLvLe
                  (by omega) (by omega) hsCell.1 ht0In ht0Val hsCoeffEq ht1Val hResIn hResVal hInvI
                exact hJn (rcA, ()) mA' ⟨stA, dGridI.set (jBv.toNat * dstSu + iBv.toNat) resA,
                  hwfA, vkSsiArenaExtends_trans hextM hextA, by simp [hdGlI], hdInN, hInvN,
                  fperm% hS1⟩
          · have hsLenZ' : (sGrid[jBv.toNat * sSu + iBv.toNat]'(by omega)).len = 0 := by
              have h := vkSsi_ugt_false hSLenZ
              have hlt : (sGrid[jBv.toNat * sSu + iBv.toNat]'(by omega)).len < 2 ^ 64 := hsRoI.2.1
              rw [vkSsi_bv64_ofNat_toNat hlt, show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
            have hsCoeff0 : vkSsiPoly2Coeff polySrc jBv.toNat iBv.toNat = 0 := by
              rw [hsCoeffEq]; exact vkSsiNumVal_zero_of_len_zero _ _ hsLenZ'
            exact hJn (_, ()) mlI ⟨stI, dGridI, hwfI, vkSsiArenaExtends_refl stI, hdGlI, hdInI,
              vkSsiAddScaleInv_step_zero hInvI hsCoeff0, hmI⟩
      · intro hIGe
        have hiEq : iBv.toNat = sLu := by
          have h := vkSsi_ult_false hIGe; rw [hSLuEq] at h; omega
        rw [hiEq] at hInvI
        apply vkSsi_wp_jump
        exact ihJ (_, jBv + 1#64, ()) mlI (by dsimp only; rw [hj1]; omega)
          ⟨stI, dGridI, by dsimp only; rw [hj1]; omega, hwfI, vkSsiArenaExtends_trans hextJ hextI,
           hdGlI, hdInI, by dsimp only; rw [hj1]; exact vkSsiAddScaleInv_next_row hInvI, hmI⟩
    · intro hJGe
      have hjEq : jBv.toNat = sLv := by
        have h := vkSsi_ult_false hJGe; rw [hSLvEq] at h; omega
      rw [hjEq] at hInvJ
      have hS0 := vkSsiNumAt_to_slot_sep (fperm% hmJ : (VkSsiNumAt tmpPtr t0 ⋆ _) mlJ)
      have hAr := vkSsiArenaAt_join_tmp2 (fperm% hS0)
      apply wp_join_group (ts := []) (P := fun () mlU =>
        (array64 dstPtr
          [dstCPtr, BitVec.ofNat 64 (max dLu sLu), BitVec.ofNat 64 dLv, BitVec.ofNat 64 dstSu] ⋆
         array64 dstCPtr (dGridJ.flatMap vkSsiNumWords) ⋆
         VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆ Eq mR) mlU)
      · rintro _Ju ⟨⟩ mlU hmU
        apply wp_join_group (ts := []) (P := fun () mlV =>
          (array64 dstPtr
            [dstCPtr, BitVec.ofNat 64 (max dLu sLu), BitVec.ofNat 64 (max dLv sLv),
             BitVec.ofNat 64 dstSu] ⋆
           array64 dstCPtr (dGridJ.flatMap vkSsiNumWords) ⋆
           VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆ Eq mR) mlV)
        · rintro _Jv ⟨⟩ mlV hmV
          simp only [Blocks.get, wp_ret, vals, Arg.val]
          have hmFin : ((array64 dstPtr
              [dstCPtr, BitVec.ofNat 64 (max dLu sLu), BitVec.ofNat 64 (max dLv sLv),
               BitVec.ofNat 64 dstSu] ⋆
              array64 dstCPtr (dGridJ.flatMap vkSsiNumWords)) ⋆
              (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆ Eq mR)) mlV := fperm% hmV
          obtain ⟨mD', mF', huD', hdjD', hD', hF'⟩ := sep_iff.mp hmFin
          have hmP' : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr stJ ⋆
              VkSsiPoly2BufAt dstPtr dstCPtr dstSu stJ (max dLu sLu) (max dLv sLv)
                (vkSsiGridToPoly2 stJ.limbs (max dLu sLu) (max dLv sLv) dstSu dGridJ) ⋆
              Eq mR) mlV :=
            fperm% (sep_iff.mpr ⟨mD', mF', huD', hdjD',
              ⟨dGridJ, by omega, hdSuLe, by omega, hdGlJ, hdInJ, hInvJ.2, rfl, hD'⟩, hF'⟩ :
                (VkSsiPoly2BufAt _ _ _ _ _ _ _ ⋆ _) mlV)
          exact hQ 1#64 stJ mlV (Or.inl rfl) hwfJ (vkSsiArenaExtends_trans hext1 hextJ)
            (fun _ =>
              let hFin := vkSsiAddScaleInv_finish hdLu0 hdLv0 hsLuLeDst hsLvLe hdV hdU hsV hsU hInvJ
              ⟨max dLu sLu, max dLv sLv,
               vkSsiGridToPoly2 stJ.limbs (max dLu sLu) (max dLv sLv) dstSu dGridJ,
               hFin.1, hFin.2, vkSsi_sep_eq_to_pred hRm hmP'⟩)
            (fun hc => by cases hc)
        · intro Jv hJv
          have hEqU : (Eq mR ⋆ _) mlU := fperm% hmU
          have hldDLv := (vkSsi_poly2_hdr_loads (fperm% hmU : (array64 dstPtr _ ⋆ _) mlU)).2.2.1
          dsimp only [wp_let, wp_load, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2,
            liftCmp, CmpOp.evalBits, vals, Arg.val]
          refine ⟨_, loadVal_frame hEqU hsLdLv, _, hldDLv, ?_, fun hLe => ?_⟩
          · intro hGt
            have hGt' : dLv < sLv := by
              have h := vkSsi_ugt_true hGt; rwa [hSLvEq, hDLvEq] at h
            refine ⟨_, loadVal_frame hEqU hsLdLv, ?_⟩
            apply vkSsi_wp_store_poly2_hdr (i := 2) (off := 16#64) (by simp) (by decide)
              (fperm% hmU : (array64 dstPtr _ ⋆ _) mlU); intro mV hmV
            simp only [List.set_cons_succ, List.set_cons_zero] at hmV
            rw [show sLv = max dLv sLv by omega] at hmV
            apply vkSsi_wp_jump; exact hJv () mV (fperm% hmV)
          · have hLe' : sLv ≤ dLv := by
              have h := vkSsi_ugt_false hLe; rwa [hSLvEq, hDLvEq] at h
            have hmax : max dLv sLv = dLv := by omega
            rw [← hmax] at hmU; exact hJv () mlU hmU
      · intro Ju hJu
        have hEqJ' : (Eq mR ⋆ _) mlJ := fperm% hAr
        have hldDLu := (vkSsi_poly2_hdr_loads (fperm% hAr : (array64 dstPtr _ ⋆ _) mlJ)).2.1
        dsimp only [wp_let, wp_load, wp_jnz, wp_jump, Op.wp, OpCode.wp, lift2, liftCmp,
          CmpOp.evalBits, vals, Arg.val]
        refine ⟨_, loadVal_frame hEqJ' hsLdLu, _, hldDLu, ?_, fun hLe => ?_⟩
        · intro hGt
          have hGt' : dLu < sLu := by
            have h := vkSsi_ugt_true hGt; rwa [hSLuEq, hDLuEq] at h
          refine ⟨_, loadVal_frame hEqJ' hsLdLu, ?_⟩
          apply vkSsi_wp_store_poly2_hdr (i := 1) (off := 8#64) (by simp) (by decide)
            (fperm% hAr : (array64 dstPtr _ ⋆ _) mlJ); intro mU hmU
          simp only [List.set_cons_succ, List.set_cons_zero] at hmU
          rw [show sLu = max dLu sLu by omega] at hmU
          apply vkSsi_wp_jump; exact hJu () mU (fperm% hmU)
        · have hLe' : sLu ≤ dLu := by
            have h := vkSsi_ugt_false hLe; rwa [hSLuEq, hDLuEq] at h
          have hmax : max dLu sLu = dLu := by omega
          rw [← hmax] at hAr; exact hJu () mlJ (fperm% hAr)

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
#assert_std3 vkSsiNumNormPad_val
#assert_std3 vkSsiNumVal_extends
#assert_std3 vkSsiNumVal_zero_of_len_zero
#assert_std3 vkSsiNumVal_ne_zero_iff
#assert_std3 vkSsiGridToPoly2_length
#assert_std3 vkSsiGridToPoly2_row_length
#assert_std3 vkSsiGridToPoly2_coeff
#assert_std3 vkSsiGridToPoly2_coeff_all
#assert_std3 vkSsiGridToPoly2_extends
#assert_std3 vkSsiGridToPoly2_map_normPad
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
#assert_std3 vkSsi_wp_store_poly2_hdr
#assert_std3 vkSsi_addr_cell32
#assert_std3 vkSsi_poly2_idx_bv
#assert_std3 vkSsi_sext3_mul32
#assert_std3 vkSsi_poly2_grid_to_slot
#assert_std3 brep_vkssi_poly2_zero_wp
#assert_std3 brep_vkssi_poly2_trim_wp
#assert_std3 brep_vkssi_poly2_add_scale_wp

end LeanQbe.T.Examples.BRep.Proofs
