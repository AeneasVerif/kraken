/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unit Tests for FrameCalc V2.10b Lean `HypFrameTactics`

Exercises all lean zero-ceremony in-place spatial algebra primitives under
`set_option framecalc.check true` and `<= std3`:
1. `fperm!` / `sep_perm!` / term-mode `fperm%` / `fperm!%` (with `FastPropBv` affine pointer
   congruence, `lctx` pointer eqs, `[unfold]` lists, `?F` frame mvars, and `bytes`↔`Eq (_.At _)`).
2. `fsep_apply` / `fsep_apply!` (framed implications, unframed explicit & implicit-`{m}`
   implications via `sep_imp_l`, forward/reverse predicate equalities, and `*` / `!` repetition).
3. `ffocus` / `funfocus` (zero-declaration opaque frame focusing & restoration in `by`/`sym =>`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.HypFrameTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. `fperm!` / `sep_perm!` / Term-Mode `fperm%` & `fperm!%` -/

private theorem test_fperm_term_and_affine
    (p : BitVec 64) (v0 v1 v2 : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 (p + 168#64 + 32#64) v0 ⋆ cell64 (p + 0#64) v1 ⋆
      bytes (p + 8#64 + 8#64) bs ⋆ cell64 (p + 24#64) v2 ⋆ R) m) :
    (cell64 p v1 ⋆ Eq (bs.At (p + 16#64)) ⋆ cell64 (p + 200#64) v0 ⋆
      cell64 (p + 24#64) v2 ⋆ R) m ∧
    (∃ F, (cell64 (p + 200#64) v0 ⋆ Eq (bs.At (p + 16#64)) ⋆ F) m) :=
  ⟨fperm!% hm, fperm!% hm⟩

private theorem test_sep_perm_bang_and_lctx_ptr
    (base a b : BitVec 64) (ha : a = base + 16#64) (hb : b = a + 32#64)
    (v0 v1 : BitVec 64) (R : Mem 64 → Prop) :
    (cell64 (base + 48#64) v0 ⋆ cell64 (base + 16#64) v1 ⋆ R) =
      (R ⋆ cell64 b v0 ⋆ cell64 a v1) := by
  sep_perm!

private theorem test_fperm_term_direct_frame_mvar
    (A B C D R : Mem 64 → Prop) (m : Mem 64)
    (hUse : ∀ {F : Mem 64 → Prop}, (B ⋆ D ⋆ F) m → True)
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : True :=
  hUse (fperm% hm)

private theorem test_fperm_bang_sym_mode
    (p : BitVec 64) (v0 v1 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 (p + 8#64 + 8#64) v0 ⋆ cell64 p v1 ⋆ R) m) :
    (cell64 (p + 16#64) v0 ⋆ R ⋆ cell64 (p + 0#64) v1) m := by
  sym =>
    fperm! hm

private theorem test_fperm_nat_mul_comm_ptr
    (p : BitVec 64) (k : Nat) (v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 (p + BitVec.ofNat 64 (8 * k)) v ⋆ R) m) :
    (R ⋆ cell64 (p + BitVec.ofNat 64 (k * 8)) v) m :=
  fperm!% hm

/-! ## 2. `fsep_apply` & `fsep_apply!` (Framed, Unframed Explicit, Implicit `{m}`, & Pred Eq) -/

private def TagA (p : BitVec 64) (n : Nat) : Mem 64 → Prop := cell64 p (BitVec.ofNat 64 n)
private def TagB (p : BitVec 64) (n : Nat) : Mem 64 → Prop := cell64 p (BitVec.ofNat 64 n)
private def PairAB (p q : BitVec 64) (n : Nat) : Mem 64 → Prop := TagB p n ⋆ TagB q n

private theorem tagA_to_tagB_framed {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (TagA p n ⋆ R) m) : (TagB p n ⋆ R) m := hm

private theorem tagA_to_tagB_unframed {p : BitVec 64} {n : Nat} :
    ∀ m, TagA p n m → TagB p n m := fun _ h => h

private theorem tagA_to_tagB_implicit_m {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hm : TagA p n m) : TagB p n m := hm

private theorem pairAB_eq (p q : BitVec 64) (n : Nat) :
    PairAB p q n = (TagB p n ⋆ TagB q n) := rfl

private theorem test_fsep_apply_all_shapes
    (p : BitVec 64) (n : Nat) (A B : Mem 64 → Prop) (m : Mem 64)
    (hm : (A ⋆ TagA p n ⋆ B ⋆ TagA (p + 8#64 + 8#64) n) m) :
    (PairAB p (p + 16#64) n ⋆ B ⋆ A) m := by
  fsep_apply! [tagA_to_tagB_framed] at hm
  fsep_apply [← pairAB_eq p (p + 16#64) n] at hm
  exact fperm% hm

private theorem test_fsep_apply_unframed_and_eq
    (p q : BitVec 64) (n : Nat) (A B : Mem 64 → Prop) (m : Mem 64)
    (hm : (A ⋆ TagA p n ⋆ B ⋆ TagA q n) m) :
    (PairAB p q n ⋆ A ⋆ B) m := by
  fsep_apply [tagA_to_tagB_unframed, tagA_to_tagB_unframed, ← pairAB_eq p q n] at hm
  exact fperm% hm

private theorem test_fsep_apply_implicit_m_exhaustive
    (p q : BitVec 64) (n : Nat) (A B : Mem 64 → Prop) (m : Mem 64)
    (hm : (A ⋆ TagA p n ⋆ B ⋆ TagA q n) m) :
    (PairAB p q n ⋆ B ⋆ A) m := by
  fsep_apply! [tagA_to_tagB_implicit_m] at hm
  fsep_apply [← pairAB_eq p q n] at hm
  exact fperm% hm

private theorem test_fperm_unfold_list
    (p q : BitVec 64) (n : Nat) (A : Mem 64 → Prop) (m : Mem 64)
    (hm : (A ⋆ PairAB p q n) m) :
    (TagB q n ⋆ A ⋆ TagB p n) m :=
  fperm% [PairAB] hm

/-! ## 3. `ffocus` & `funfocus` -/

private theorem test_ffocus_funfocus
    (p : BitVec 64) (v0 v1 v2 v3 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64 + 8#64) v2 ⋆
      cell64 (p + 32#64) v3 ⋆ R) m) :
    (cell64 (p + 24#64) v2 ⋆ cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆
      cell64 (p + 32#64) v3 ⋆ R) m := by
  ffocus [cell64 (p + 24#64) _, cell64 p _] at hm as Rf
  have hFocused : (cell64 (p + 24#64) v2 ⋆ cell64 p v0 ⋆ Rf) m := hm
  funfocus Rf at hFocused
  exact fperm% hFocused

private theorem test_ffocus_pair_and_sym
    (p : BitVec 64) (v0 v1 v2 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ R) m) :
    (cell64 (p + 16#64) v2 ⋆ cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ R) m := by
  sym =>
    ffocus [cell64 (p + 16#64) _] at hm as (Frame, hFrameEq)
    funfocus Frame at hm
    fperm! hm

#assert_std3 test_fperm_term_and_affine
#assert_std3 test_sep_perm_bang_and_lctx_ptr
#assert_std3 test_fperm_term_direct_frame_mvar
#assert_std3 test_fperm_bang_sym_mode
#assert_std3 test_fperm_nat_mul_comm_ptr
#assert_std3 test_fsep_apply_all_shapes
#assert_std3 test_fsep_apply_unframed_and_eq
#assert_std3 test_fsep_apply_implicit_m_exhaustive
#assert_std3 test_fperm_unfold_list
#assert_std3 test_ffocus_funfocus
#assert_std3 test_ffocus_pair_and_sym

end LeanQbeTest.T.HypFrameTest
