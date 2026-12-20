/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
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

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 2 Jet WP Proofs (`VKernelCurvedSsiJetWp`, `2` Fns)

Proves WP specifications for the Layer 2 exact homogeneous derivative and 2nd-order
curvature-jet evaluators:
- `brep_vkssi_eval_deriv_hom_wp` (fn 13, internal)
- `brep_vkssi_eval_poly2_jet_wp` (fn 14, EXPORT)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Temporary Slot Algebra & O(1) Call Helpers -/

private theorem vkSsi_jet_sext_mul32 (k : Nat) (hk : k < 16) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) * (32 : BitVec 64) = BitVec.ofNat 64 (32 * k) := by
  have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem vkSsi_jet_split_step {tmpPtr : BitVec 64} {k n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) (4 + n) ⋆ F) m) :
    (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * k)) ⋆
     VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * (k + 1))) n ⋆ F) m := by
  have h1 := vkSsiWordSlots_split_sep (a := 4) (b := n) hm
  rw [vkSsi_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega] at h1
  exact fperm% [VkSsiNumSlot] h1

private theorem vkSsi_jet_join_step {tmpPtr : BitVec 64} {k n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) 4 ⋆
           VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * (k + 1))) n ⋆ F) m) :
    (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) (4 + n) ⋆ F) m := by
  have h0 : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) 4 ⋆
      VkSsiWordSlots ((tmpPtr + BitVec.ofNat 64 (32 * k)) + BitVec.ofNat 64 (8 * 4)) n ⋆ F) m := by
    rw [vkSsi_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega]; exact hm
  exact vkSsiWordSlots_join_sep h0

private theorem vkSsi_jet_split10 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m) :
    (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 6)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 7)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 8)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 9)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 10)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 11)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 12)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 13)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 14)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 15)) ⋆ F) m := by
  have h1 := vkSsi_jet_split_step (k := 6) (n := 36) hm
  have h2 := vkSsi_jet_split_step (k := 7) (n := 32) (fperm% h1)
  have h3 := vkSsi_jet_split_step (k := 8) (n := 28) (fperm% h2)
  have h4 := vkSsi_jet_split_step (k := 9) (n := 24) (fperm% h3)
  have h5 := vkSsi_jet_split_step (k := 10) (n := 20) (fperm% h4)
  have h6 := vkSsi_jet_split_step (k := 11) (n := 16) (fperm% h5)
  have h7 := vkSsi_jet_split_step (k := 12) (n := 12) (fperm% h6)
  have h8 := vkSsi_jet_split_step (k := 13) (n := 8) (fperm% h7)
  have h9 := vkSsi_jet_split_step (k := 14) (n := 4) (fperm% h8)
  exact fperm% [VkSsiNumSlot] h9

private theorem vkSsi_jet_join10 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 6)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 7)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 8)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 9)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 10)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 11)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 12)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 13)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 14)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 15)) ⋆ F) m) :
    (VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m := by
  have h9 := vkSsi_jet_join_step (k := 14) (n := 4) (fperm% [VkSsiNumSlot] hm)
  have h8 := vkSsi_jet_join_step (k := 13) (n := 8) (fperm% h9)
  have h7 := vkSsi_jet_join_step (k := 12) (n := 12) (fperm% h8)
  have h6 := vkSsi_jet_join_step (k := 11) (n := 16) (fperm% h7)
  have h5 := vkSsi_jet_join_step (k := 10) (n := 20) (fperm% h6)
  have h4 := vkSsi_jet_join_step (k := 9) (n := 24) (fperm% h5)
  have h3 := vkSsi_jet_join_step (k := 8) (n := 28) (fperm% h4)
  have h2 := vkSsi_jet_join_step (k := 7) (n := 32) (fperm% h3)
  have h1 := vkSsi_jet_join_step (k := 6) (n := 36) (fperm% h2)
  exact fperm% h1

private theorem vkSsi_jet_split6 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiWordSlots tmpPtr 64 ⋆ F) m) :
    (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 0)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 1)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 2)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 3)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 4)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 5)) ⋆
     VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m := by
  have hm0 : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * 0)) (4 + 60) ⋆ F) m := by
    simpa using hm
  have h1 := vkSsi_jet_split_step (k := 0) (n := 60) hm0
  have h2 := vkSsi_jet_split_step (k := 1) (n := 56) (fperm% h1)
  have h3 := vkSsi_jet_split_step (k := 2) (n := 52) (fperm% h2)
  have h4 := vkSsi_jet_split_step (k := 3) (n := 48) (fperm% h3)
  have h5 := vkSsi_jet_split_step (k := 4) (n := 44) (fperm% h4)
  have h6 := vkSsi_jet_split_step (k := 5) (n := 40) (fperm% h5)
  exact fperm% h6

private theorem vkSsi_jet_join6 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 0)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 1)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 2)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 3)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 4)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 5)) ⋆
     VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m) :
    (VkSsiWordSlots tmpPtr 64 ⋆ F) m := by
  have h6 := vkSsi_jet_join_step (k := 5) (n := 40) (fperm% [VkSsiNumSlot] hm)
  have h5 := vkSsi_jet_join_step (k := 4) (n := 44) (fperm% h6)
  have h4 := vkSsi_jet_join_step (k := 3) (n := 48) (fperm% h5)
  have h3 := vkSsi_jet_join_step (k := 2) (n := 52) (fperm% h4)
  have h2 := vkSsi_jet_join_step (k := 1) (n := 56) (fperm% h3)
  have h1 := vkSsi_jet_join_step (k := 0) (n := 60) (fperm% h2)
  simpa using h1

private theorem vkSsi_jet_split_t678 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m) :
    (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 6)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 7)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 8)) ⋆
     VkSsiWordSlots (tmpPtr + 288#64) 28 ⋆ F) m := by
  have h1 := vkSsi_jet_split_step (k := 6) (n := 36) hm
  have h2 := vkSsi_jet_split_step (k := 7) (n := 32) (fperm% h1)
  have h3 := vkSsi_jet_split_step (k := 8) (n := 28) (fperm% h2)
  exact fperm% h3

private theorem vkSsi_jet_join_t678 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 6)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 7)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 8)) ⋆
     VkSsiWordSlots (tmpPtr + 288#64) 28 ⋆ F) m) :
    (VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m := by
  have h3 := vkSsi_jet_join_step (k := 8) (n := 28) (fperm% [VkSsiNumSlot] hm)
  have h2 := vkSsi_jet_join_step (k := 7) (n := 32) (fperm% h3)
  have h1 := vkSsi_jet_join_step (k := 6) (n := 36) (fperm% h2)
  exact fperm% h1

private theorem vkSsi_jet_slot (p : BitVec 64) (n : VkAlgNumModel) {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkSsiNumAt p n ⋆ F) m) : (VkSsiNumSlot p ⋆ F) m :=
  vkSsiNumAt_to_slot_sep hm

private theorem vkSsi_jet_wp_store_arr0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {vArg : Arg Val i64} {ws : List (BitVec 64)}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h0 : 0 < ws.length) (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set 0 vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var p) k) m := by
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val (i := 0) h0 hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok hm'
  exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_jet_wp_store_arr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p off : BitVec 64} {vArg : Arg Val i64} {ws : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < ws.length) (hoff : off = BitVec.ofNat 64 (8 * i))
    (hm : (array64 p ws ⋆ F) m)
    (hk : ∀ m', (array64 p (ws.set i vArg.val) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store vArg (Arg.var (p + off)) k) m := by
  subst hoff
  obtain ⟨ok, hm'⟩ := store_array64 vArg.val hi hm
  exact ⟨ok, hk _ hm'⟩

private theorem vkSsi_jet_num_zero_inArena {st : VkAlgArenaState} :
    VkSsiNumInArena st ⟨0, 0, 0, 0⟩ :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   fun _ => rfl, fun _ h => by dsimp only at h; omega, fun h => by dsimp only at h; omega⟩

private theorem vkSsi_wp_zero_num4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (VkSsiNumSlot p ⋆ F) m)
    (hk : ∀ m', (VkSsiNumAt p ⟨0, 0, 0, 0⟩ ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm 0) (Arg.var p)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p, Arg.imm 8, ()) } fun p1 =>
         Expr.store (t := i64) (Arg.imm 0) (Arg.var p1.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.imm 16, ()) } fun p2 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p, Arg.imm 24, ()) } fun p3 =>
               Expr.store (t := i64) (Arg.imm 0) (Arg.var p3.fst) k)))) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 p ws ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  obtain ⟨ok0, mS1⟩ := store_array64 (0 : BitVec 64) (i := 0) (by omega) hA
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 mS1
  refine ⟨ok0, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok1, mS2⟩ := store_array64 (0 : BitVec 64) (i := 1) (by simp [hlen]) mS1
  refine ⟨ok1, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok2, mS3⟩ := store_array64 (0 : BitVec 64) (i := 2) (by simp [hlen]) mS2
  refine ⟨ok2, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok3, mS4⟩ := store_array64 (0 : BitVec 64) (i := 3) (by simp [hlen]) mS3
  refine ⟨ok3, hk _ ?_⟩
  have hEq : (((ws.set 0 0).set 1 0).set 2 0).set 3 0 = vkSsiNumWords ⟨0, 0, 0, 0⟩ := by
    match ws, hlen with | [_, _, _, _], _ => rfl
  rw [hEq] at mS4
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp mS4
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by decide, by decide, by decide, by decide, haa⟩, hba⟩

private theorem vkSsi_wp_zero_tmp_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {tmpPtr : BitVec 64} {idx : Nat} {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hidx : idx < 16)
    (hm : (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * idx)) ⋆ F) m)
    (hk : ∀ m', (VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * idx)) ⟨0, 0, 0, 0⟩ ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                   args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var a0.fst, Arg.imm 32, ()) } fun b0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var tmpPtr, Arg.var b0.fst, ()) } fun c0 =>
       Expr.store (t := i64) (Arg.imm 0) (Arg.var c0.fst)
         (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a1.fst, Arg.imm 32, ()) } fun b1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var tmpPtr, Arg.var b1.fst, ()) } fun c1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var c1.fst, Arg.imm 8, ()) } fun d1 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var d1.fst)
            (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a2.fst, Arg.imm 32, ()) } fun b2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var tmpPtr, Arg.var b2.fst, ()) } fun c2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c2.fst, Arg.imm 16, ()) } fun d2 =>
             Expr.store (t := i64) (Arg.imm 0) (Arg.var d2.fst)
               (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                            args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var a3.fst, Arg.imm 32, ()) } fun b3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var tmpPtr, Arg.var b3.fst, ()) } fun c3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var c3.fst, Arg.imm 24, ()) } fun d3 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var d3.fst) k)))) m := by
  let p := tmpPtr + BitVec.ofNat 64 (32 * idx)
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hm
  have hA : (array64 p ws ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_jet_sext_mul32 idx hidx]
  obtain ⟨ok0, mS1⟩ := store_array64 (0 : BitVec 64) (i := 0) (by omega) hA
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 mS1
  refine ⟨ok0, ?_⟩
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_jet_sext_mul32 idx hidx]
  obtain ⟨ok1, mS2⟩ := store_array64 (0 : BitVec 64) (i := 1) (by simp [hlen]) mS1
  refine ⟨ok1, ?_⟩
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_jet_sext_mul32 idx hidx]
  obtain ⟨ok2, mS3⟩ := store_array64 (0 : BitVec 64) (i := 2) (by simp [hlen]) mS2
  refine ⟨ok2, ?_⟩
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_jet_sext_mul32 idx hidx]
  obtain ⟨ok3, mS4⟩ := store_array64 (0 : BitVec 64) (i := 3) (by simp [hlen]) mS3
  refine ⟨ok3, hk _ ?_⟩
  have hEq : (((ws.set 0 0).set 1 0).set 2 0).set 3 0 = vkSsiNumWords ⟨0, 0, 0, 0⟩ := by
    match ws, hlen with | [_, _, _, _], _ => rfl
  rw [hEq] at mS4
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp mS4
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨by decide, by decide, by decide, by decide, haa⟩, hba⟩

private theorem vkSsi_wp_tmp_addr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {tmpPtr : BitVec 64} {idx : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hidx : idx < 16)
    (hk : wp Γ Q X (k (tmpPtr + BitVec.ofNat 64 (32 * idx), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                   args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p1.fst, Arg.imm 32, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var tmpPtr, Arg.var p2.fst, ()) } k) m := by
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_jet_sext_mul32 idx hidx]; exact hk

private theorem vkSsi_wp_copy_t12_out {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {tmpPtr outPtr : BitVec 64} {n : VkAlgNumModel} {F : Mem 64 → Prop}
    (hm : (VkSsiNumSlot outPtr ⋆ (VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n ⋆ F)) m)
    (hDone : ∀ m',
      (VkSsiNumAt outPtr ⟨n.off, n.len, n.neg, 0⟩ ⋆
       VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n ⋆ F) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 12, ()) } fun a0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var a0.fst, Arg.imm 32, ()) } fun b0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var tmpPtr, Arg.var b0.fst, ()) } fun c0 =>
       Expr.load i64 (Arg.var c0.fst) fun v0 =>
       Expr.store (Arg.var v0) (Arg.var outPtr)
         (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 12, ()) } fun a1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a1.fst, Arg.imm 32, ()) } fun b1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var tmpPtr, Arg.var b1.fst, ()) } fun c1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var c1.fst, Arg.imm 8, ()) } fun d1 =>
          Expr.load i64 (Arg.var d1.fst) fun v1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outPtr, Arg.imm 8, ()) } fun o1 =>
          Expr.store (Arg.var v1) (Arg.var o1.fst)
            (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm 12, ()) } fun a2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var a2.fst, Arg.imm 32, ()) } fun b2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var tmpPtr, Arg.var b2.fst, ()) } fun c2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var c2.fst, Arg.imm 16, ()) } fun d2 =>
             Expr.load i64 (Arg.var d2.fst) fun v2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outPtr, Arg.imm 16, ()) } fun o2 =>
             Expr.store (Arg.var v2) (Arg.var o2.fst)
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var outPtr, Arg.imm 24, ()) } fun o3 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var o3.fst)
                  (Expr.ret (Arg.imm 1, ())))))) m := by
  have hRo0 := vkSsiNumAt_to_ro (fperm% hm)
  obtain ⟨mO, mFO, huO, hdjO, ⟨wsO, hlenO, haO⟩, hFO⟩ := sep_iff.mp hm
  have hAO : (array64 outPtr wsO ⋆ (VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n ⋆ F)) m :=
    sep_iff.mpr ⟨mO, mFO, huO, hdjO, haO, hFO⟩
  apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
  apply vkSsi_wp_load64 hRo0.2.2.2.2.1
  apply vkSsi_jet_wp_store_arr0 (by omega) hAO; intro m1 hm1
  have hRo1 := vkSsiNumAt_to_ro (fperm% hm1)
  apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hRo1.2.2.2.2.2.1
  apply vkSsi_wp_add64; dsimp only [Arg.val]
  apply vkSsi_jet_wp_store_arr (i := 1) (off := 8#64) (by simp [hlenO]) (by decide) hm1
  intro m2 hm2
  have hRo2 := vkSsiNumAt_to_ro (fperm% hm2)
  apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hRo2.2.2.2.2.2.2.1
  apply vkSsi_wp_add64; dsimp only [Arg.val]
  apply vkSsi_jet_wp_store_arr (i := 2) (off := 16#64) (by simp [hlenO]) (by decide) hm2
  intro m3 hm3
  apply vkSsi_wp_add64; dsimp only [Arg.val]
  apply vkSsi_jet_wp_store_arr (i := 3) (off := 24#64) (by simp [hlenO]) (by decide) hm3
  intro m4 hm4
  dsimp only [Arg.val] at hm4
  have hEqO : (((wsO.set 0 (BitVec.ofNat 64 n.off)).set 1 (BitVec.ofNat 64 n.len)).set 2
      (BitVec.ofNat 64 n.neg)).set 3 0 = vkSsiNumWords ⟨n.off, n.len, n.neg, 0⟩ := by
    match wsO, hlenO with | [_, _, _, _], _ => rfl
  rw [hEqO] at hm4
  obtain ⟨ma, mb, hua, hdja, haa, hba⟩ := sep_iff.mp hm4
  have hOut : (VkSsiNumAt outPtr ⟨n.off, n.len, n.neg, 0⟩ ⋆
      (VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n ⋆ F)) m4 :=
    sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hRo0.1, hRo0.2.1, hRo0.2.2.1, by simp, haa⟩, hba⟩
  apply vkSsi_wp_ret1
  exact hDone m4 (fperm% hOut)

private theorem vkSsi_wp_bi_from_slot {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr outPtr : BitVec 64} {vArg : Arg Val i64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hFrom : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆ F) m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_from_i64"
        (Arg.var arenaPtr, vArg, Arg.var outPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  apply wp_call_of_spec; apply hFrom
  dsimp only [vals, Arg.val, brepVkSsiBiFromI64Spec]
  refine ⟨limbsPtr, tmpPtr, st, F, hm, fun rc st' m' hrc hwf' hext' hOk hC => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · obtain ⟨_, rfl⟩ := hC rfl; apply vkSsi_wp_ret1; exact hCap
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hIn, _, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hm'

private theorem vkSsi_wp_bi_mul_to {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr : BitVec 64}
    {na nb : VkAlgNumModel} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆ F) m)
    (hInA : VkSsiNumInArena st na) (hRoA : VkSsiNumRoAt aPtr na m)
    (hInB : VkSsiNumInArena st nb) (hRoB : VkSsiNumRoAt bPtr nb m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_mul"
        (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkSsiBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, na, nb, F, hInA, hInB, hRoA, hRoB, hm,
    fun rc st' m' hrc hwf' hext' hOk hC => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · obtain ⟨_, rfl⟩ := hC rfl; apply vkSsi_wp_ret1; exact hCap
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hIn, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hm'

private theorem vkSsi_wp_bi_mul_inplace {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr : BitVec 64}
    {na nb : VkAlgNumModel} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumAt aPtr na ⋆ F) m)
    (hInA : VkSsiNumInArena st na) (hInB : VkSsiNumInArena st nb) (hRoB : VkSsiNumRoAt bPtr nb m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt aPtr res ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_mul"
        (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var aPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m :=
  vkSsi_wp_bi_mul_to hMul (fperm% (vkSsiNumAt_to_slot_sep (fperm% hm)))
    hInA (vkSsiNumAt_to_ro (fperm% hm)) hInB hRoB hCap hNext

private theorem vkSsi_wp_bi_add_inplace {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr : BitVec 64} {subArg : Arg Val i64}
    {na nb : VkAlgNumModel} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hAdd : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumAt aPtr na ⋆ F) m)
    (hInA : VkSsiNumInArena st na) (hInB : VkSsiNumInArena st nb) (hRoB : VkSsiNumRoAt bPtr nb m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt aPtr res ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_add_sub"
        (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, subArg, Arg.var aPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hRoA := vkSsiNumAt_to_ro (fperm% hm)
  have hSl : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot aPtr ⋆ F) m :=
    fperm% (vkSsiNumAt_to_slot_sep (fperm% hm))
  apply wp_call_of_spec; apply hAdd
  dsimp only [vals, Arg.val, brepVkSsiBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, na, nb, F, hInA, hInB, hRoA, hRoB, hSl,
    fun rc st' m' hrc hwf' hext' hOk hC => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · obtain ⟨_, rfl⟩ := hC rfl; apply vkSsi_wp_ret1; exact hCap
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hIn, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hm'

private theorem vkSsi_jet_pt2Ro_lift {p : BitVec 64} {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (Eq mR ⋆ F) m) (hRo : VkSsiPt2RatRoAt p mR) : VkSsiPt2RatRoAt p m := by
  obtain ⟨un, vn, ud, vd, l0, l1, l2, l3⟩ := hRo
  exact ⟨un, vn, ud, vd, loadVal_frame hm l0, loadVal_frame hm l1,
    loadVal_frame hm l2, loadVal_frame hm l3⟩

private theorem vkSsi_wp_eval_deriv_call {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr fPtr ptPtr limbsPtr tmpPtr outPtr : BitVec 64}
    {ouArg ovArg : Arg Val i64} {st : VkAlgArenaState} {mR m : Mem 64} {F : Mem 64 → Prop}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hEval : Γ.Has "brep_vkssi_eval_deriv_hom" brepVkSsiEvalDerivHomSpec)
    (hou : ouArg.val.toNat ≤ 2) (hov : ovArg.val.toNat ≤ 2)
    (hPolyR : VkSsiPoly2RoAt fPtr st mR) (hPtR : VkSsiPt2RatRoAt ptPtr mR)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆
      VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR ⋆ F) m' → Q (5#64, ()) m')
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆
       VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "brep_vkssi_eval_deriv_hom"
        (Arg.var arenaPtr, Arg.var fPtr, Arg.var ptPtr, ouArg, ovArg, Arg.var outPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  apply wp_call_of_spec; apply hEval
  dsimp only [vals, Arg.val, brepVkSsiEvalDerivHomSpec]
  refine ⟨limbsPtr, tmpPtr, st, Eq mR ⋆ F, hou, hov, fperm% hm,
    fun _ hmR => ⟨vkSsiPoly2RoAt_lift (fperm% hmR) hPolyR,
      vkSsi_jet_pt2Ro_lift (fperm% hmR) hPtR⟩,
    fun rc st' m' hrc hwf' hext' hOk hC => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1; exact hCap st' m' hwf' hext' (fperm% (hC rfl))
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hIn, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn (fperm% hm')

/-! ## 2. `brep_vkssi_eval_deriv_hom` Helpers & WP Proof (fn 13) -/

private def VkSsiJetPt69 (tmpPtr : BitVec 64) (n6 n7 n8 n9 : VkAlgNumModel)
    (mR : Mem 64) : Mem 64 → Prop :=
  VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 6)) n6 ⋆
  VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 7)) n7 ⋆
  VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 8)) n8 ⋆
  VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 9)) n9 ⋆ Eq mR

private theorem vkSsiJetPt69_ro6 {tmpPtr : BitVec 64} {n6 n7 n8 n9 : VkAlgNumModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m) :
    VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * 6)) n6 m :=
  vkSsiNumAt_to_ro (fperm% [VkSsiJetPt69] hm)

private theorem vkSsiJetPt69_ro7 {tmpPtr : BitVec 64} {n6 n7 n8 n9 : VkAlgNumModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m) :
    VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * 7)) n7 m :=
  vkSsiNumAt_to_ro (fperm% [VkSsiJetPt69] hm)

private theorem vkSsiJetPt69_ro8 {tmpPtr : BitVec 64} {n6 n7 n8 n9 : VkAlgNumModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m) :
    VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * 8)) n8 m :=
  vkSsiNumAt_to_ro (fperm% [VkSsiJetPt69] hm)

private theorem vkSsiJetPt69_ro9 {tmpPtr : BitVec 64} {n6 n7 n8 n9 : VkAlgNumModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m) :
    VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * 9)) n9 m :=
  vkSsiNumAt_to_ro (fperm% [VkSsiJetPt69] hm)

private theorem vkSsiJetPt69_load {tmpPtr : BitVec 64} {n6 n7 n8 n9 : VkAlgNumModel}
    {mR m : Mem 64} {F : Mem 64 → Prop} {t : Ty} {addr : BitVec 64} {v : Val t}
    (hm : (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m) (hLd : loadVal mR t addr = some v) :
    loadVal m t addr = some v :=
  loadVal_frame (fperm% [VkSsiJetPt69] hm) hLd

private theorem vkSsiJetPt69_cell_lift {tmpPtr cPtr : BitVec 64} {n6 n7 n8 n9 nc : VkAlgNumModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m) (hRo : VkSsiNumRoAt cPtr nc mR) :
    VkSsiNumRoAt cPtr nc m :=
  vkSsiNumRoAt_lift (fperm% [VkSsiJetPt69] hm) hRo

private theorem vkSsiJetPt69_close10 {tmpPtr : BitVec 64}
    {n6 n7 n8 n9 n12 n13 : VkAlgNumModel} {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 10)) ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 11)) ⋆
      VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n12 ⋆
      VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 13)) n13 ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 14)) ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 15)) ⋆ F) m) :
    (VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR ⋆ F) m := by
  have h1 := vkSsi_jet_slot (tmpPtr + BitVec.ofNat 64 (32 * 6)) n6 (fperm% [VkSsiJetPt69] hm)
  have h2 := vkSsi_jet_slot (tmpPtr + BitVec.ofNat 64 (32 * 7)) n7 (fperm% h1)
  have h3 := vkSsi_jet_slot (tmpPtr + BitVec.ofNat 64 (32 * 8)) n8 (fperm% h2)
  have h4 := vkSsi_jet_slot (tmpPtr + BitVec.ofNat 64 (32 * 9)) n9 (fperm% h3)
  have h5 := vkSsi_jet_slot (tmpPtr + BitVec.ofNat 64 (32 * 12)) n12 (fperm% h4)
  have h6 := vkSsi_jet_slot (tmpPtr + BitVec.ofNat 64 (32 * 13)) n13 (fperm% h5)
  exact fperm% (vkSsi_jet_join10 (fperm% h6))

private theorem vkSsiJet_slot2 (p1 p2 : BitVec 64) (n1 n2 : VkAlgNumModel)
    {m : Mem 64} {F : Mem 64 → Prop}
    (hm : (VkSsiNumAt p1 n1 ⋆ VkSsiNumAt p2 n2 ⋆ F) m) :
    (VkSsiNumSlot p1 ⋆ VkSsiNumSlot p2 ⋆ F) m :=
  fperm% (vkSsi_jet_slot p2 n2 (fperm% (vkSsi_jet_slot p1 n1 (fperm% hm))))

private theorem vkSsi_wp_deriv_factor {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {ordBv idxBv : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ f : BitVec 64, wp Γ Q X (k (f, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p1 =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons k Blocks.nil)
            (fun Js2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var ordBv, Arg.imm 2, ()) } fun b2 =>
                Expr.jnz (Arg.var b2.fst)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                               args := (Arg.var idxBv, Arg.imm 1, ()) } fun d =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var idxBv, Arg.var d.fst, ()) } fun pr =>
                      Expr.jump Js2.1 (Arg.var pr.fst, ()))
                  (Expr.jump Js2.1 (Arg.var p1.fst, ())))) Blocks.nil)
        (fun Js1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var ordBv, Arg.imm 1, ()) } fun b1 =>
            Expr.jnz (Arg.var b1.fst)
              (Expr.jump Js1.1 (Arg.var idxBv, ()))
              (Expr.jump Js1.1 (Arg.imm 1, ())))) m := by
  apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m)
  · rintro _ ⟨f1, ⟨⟩⟩ ml1 rfl; apply vkSsi_wp_blk
    apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = ml1)
    · rintro _ ⟨f2, ⟨⟩⟩ ml2 rfl; apply vkSsi_wp_blk; exact hk f2
    · intro J2 hJ2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_sub64; apply vkSsi_wp_mul64
        apply vkSsi_wp_jump; exact hJ2 _ ml1 rfl
      · intro _; apply vkSsi_wp_jump; exact hJ2 _ ml1 rfl
  · intro J1 hJ1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_jump; exact hJ1 _ m rfl
    · intro _; apply vkSsi_wp_jump; exact hJ1 _ m rfl

private theorem vkSsi_wp_deriv_k_loop {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr outPtr rc0 : BitVec 64} {denIdx : Nat}
    {s5 s0 : VkAlgArenaState} {n6 n7 n8 n9 n12_0 n13 nDen : VkAlgNumModel}
    {limBv : BitVec 64} {mR m0 : Mem 64}
    {kCont : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hDenIdx : denIdx < 16) (hLimLt : limBv.toNat < 2 ^ 64)
    (hRoDen : ∀ m' F, (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m' →
      VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * denIdx)) nDen m')
    (hInDen5 : VkSsiNumInArena s5 nDen) (hw5 : s5.Wf)
    (hw0 : s0.Wf) (he0 : s5.Extends s0) (hIn12_0 : VkSsiNumInArena s0 n12_0)
    (hm0 : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr s0 ⋆ VkSsiNumSlot outPtr ⋆
      VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 10)) ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 11)) ⋆
      VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n12_0 ⋆
      VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 13)) n13 ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 14)) ⋆
      VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 15))) m0)
    (hCap : ∀ sX mX n12X, sX.Wf → s5.Extends sX →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sX ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 10)) ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 11)) ⋆
       VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n12X ⋆
       VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 13)) n13 ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 14)) ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 15))) mX → Q (5#64, ()) mX)
    (hDone : ∀ sK mK n12K rcK kBv, sK.Wf → s5.Extends sK → VkSsiNumInArena sK n12K →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sK ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 10)) ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 11)) ⋆
       VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n12K ⋆
       VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 13)) n13 ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 14)) ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 15))) mK →
      wp Γ Q X (kCont (rcK, kBv, ())) mK) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var p.2.1, Arg.var limBv, ()) } fun b =>
            Expr.jnz (Arg.var b.fst)
              (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm (12#32), ()) } fun s1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var s1.fst, Arg.imm 32, ()) } fun o1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var tmpPtr, Arg.var o1.fst, ()) } fun a1 =>
                    Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                args := (Arg.imm (BitVec.ofNat 32 denIdx), ()) } fun s2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var s2.fst, Arg.imm 32, ()) } fun o2 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var tmpPtr, Arg.var o2.fst, ()) } fun a2 =>
                          Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                      args := (Arg.imm (12#32), ()) } fun s3 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var s3.fst, Arg.imm 32, ()) } fun o3 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var tmpPtr, Arg.var o3.fst, ()) } fun a3 =>
                                Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                  "brep_vkssi_bi_mul"
                                  (Arg.var arenaPtr, Arg.var a1.fst, Arg.var a2.fst,
                                   Arg.var a3.fst, ()) fun rc =>
                                  Expr.let_ { sig := [i64, i64],
                                              code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                              args := (Arg.var rc.fst, Arg.imm 1, ()) } fun b2 =>
                                    Expr.jnz (Arg.var b2.fst) (Expr.ret (Arg.var rc.fst, ()))
                                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                   args := (Arg.var p.2.1, Arg.imm 1, ()) }
                                         fun k1 =>
                                        Expr.jump Js.1 (Arg.var rc.fst, Arg.var k1.fst, ())))
              (kCont p)) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.var rc0, Arg.imm 0, ()))) m0 := by
  let KInv (kBv : BitVec 64) (mlK : Mem 64) : Prop :=
    kBv.toNat ≤ limBv.toNat ∧
    ∃ (sK : VkAlgArenaState) (n12K : VkAlgNumModel),
      sK.Wf ∧ s5.Extends sK ∧ VkSsiNumInArena sK n12K ∧
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sK ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 10)) ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 11)) ⋆
       VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 12)) n12K ⋆
       VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 13)) n13 ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 14)) ⋆
       VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 15))) mlK
  floop_inv (inv := fun (rcK, kBv, ()) mlK => KInv kBv mlK)
    (μ := fun (_, kBv, ()) => limBv.toNat - kBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, s0, n12_0, hw0, he0, hIn12_0, hm0⟩
  rename_i mlK ihK hkLe sK n12K hwK heK hIn12K hmK
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hKLt
    have hkLt : kBv.toNat < limBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hKLt; exact vkSsi_ult_true hKLt
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply vkSsi_wp_tmp_addr (idx := denIdx) hDenIdx
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply vkSsi_wp_bi_mul_inplace (arenaPtr := arenaPtr) (limbsPtr := limbsPtr)
      (tmpPtr := tmpPtr) (aPtr := tmpPtr + BitVec.ofNat 64 (32 * 12))
      (bPtr := tmpPtr + BitVec.ofNat 64 (32 * denIdx)) (st := sK) hMul (fperm% hmK) hIn12K
      (vkSsiNumInArena_extends hw5 hwK heK hInDen5) (hRoDen _ _ (fperm% hmK))
      (hCap sK mlK n12K hwK heK hmK)
    intro sK' mK' n12K' hwK' heK' hIn12K' hmK'
    have hk1 := vkSsi_bv64_add1_toNat (x := kBv) (by omega)
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    exact ihK (1#64, kBv + 1#64, ()) mK' (by dsimp only; omega)
      ⟨by dsimp only; omega, sK', n12K', hwK', vkSsiArenaExtends_trans heK heK',
       hIn12K', fperm% hmK'⟩
  · intro _; exact hDone sK mlK n12K rcK kBv hwK heK hIn12K hmK

/-- 13. [Tier 2] `brep_vkssi_eval_deriv_hom` exact homogeneous derivative evaluator WP. -/
public theorem brep_vkssi_eval_deriv_hom_wp (Γ : Env)
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec) :
    ∀ xs m Q X, brepVkSsiEvalDerivHomSpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_deriv_hom.body xs m Q X := by
  dsimp [brep_vkssi_eval_deriv_hom]
  rintro ⟨arenaPtr, fPtr, ptPtr, ordUBv, ordVBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, R, houLe, hovLe, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆
      VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% hmEq : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hPolyR, hPtR⟩ := hRoR mR hRm
  obtain ⟨cPtr, lenU, lenV, strideU, grid, hLuLe, hSuLe, hLvLe, hGLen,
    hLdC, hLdLu, hLdLv, hLdSu, hGrid⟩ := hPolyR
  obtain ⟨unBv, vnBv, udBv, vdBv, hLdUn, hLdUd, hLdVn, hLdVd⟩ := hPtR
  let t6 := tmpPtr + BitVec.ofNat 64 (32 * 6)
  let t7 := tmpPtr + BitVec.ofNat 64 (32 * 7)
  let t8 := tmpPtr + BitVec.ofNat 64 (32 * 8)
  let t9 := tmpPtr + BitVec.ofNat 64 (32 * 9)
  let t10 := tmpPtr + BitVec.ofNat 64 (32 * 10)
  let t11 := tmpPtr + BitVec.ofNat 64 (32 * 11)
  let t12 := tmpPtr + BitVec.ofNat 64 (32 * 12)
  let t13 := tmpPtr + BitVec.ofNat 64 (32 * 13)
  let t14 := tmpPtr + BitVec.ofNat 64 (32 * 14)
  let t15 := tmpPtr + BitVec.ofNat 64 (32 * 15)
  have hCapSlots : ∀ (stX : VkAlgArenaState) (mX : Mem 64), stX.Wf → st.Extends stX →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stX ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiNumSlot t6 ⋆ VkSsiNumSlot t7 ⋆ VkSsiNumSlot t8 ⋆ VkSsiNumSlot t9 ⋆
       VkSsiNumSlot t10 ⋆ VkSsiNumSlot t11 ⋆ VkSsiNumSlot t12 ⋆ VkSsiNumSlot t13 ⋆
       VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15 ⋆ Eq mR) mX → Q (5#64, ()) mX := by
    intro stX mX hwfX hextX hmX
    have hJ := vkSsi_jet_join10 (fperm% hmX)
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX hextX (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hJ))
  have hTr := @vkSsiArenaExtends_trans
  have hExtN := @vkSsiNumInArena_extends
  let bFrom := @vkSsi_wp_bi_from_slot Γ Q X arenaPtr limbsPtr tmpPtr
  let bMul := @vkSsi_wp_bi_mul_to Γ Q X arenaPtr limbsPtr tmpPtr
  let bMulI := @vkSsi_wp_bi_mul_inplace Γ Q X arenaPtr limbsPtr tmpPtr
  let bAddI := @vkSsi_wp_bi_add_inplace Γ Q X arenaPtr limbsPtr tmpPtr
  unfold Func.wp brep_vkssi_eval_deriv_hom_body
  apply vkSsi_wp_zero_num4 (fperm% hmEq); intro m1 hm1
  have hEq1 : (Eq mR ⋆ _) m1 := fperm% hm1
  have hEarlyOk : Q (1#64, ()) m1 :=
    hQ 1#64 st m1 (Or.inl rfl) hwf0 (vkSsiArenaExtends_refl st)
      (fun _ => ⟨⟨0, 0, 0, 0⟩, vkSsi_jet_num_zero_inArena,
        vkSsi_sep_eq_to_pred hRm (fperm% hm1)⟩) (fun hc => by cases hc)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq1 hLdLu)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hEarlyOk
  intro _
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq1 hLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hEarlyOk
  intro _
  have hSp10 := vkSsi_jet_split10 (fperm% hm1)
  have hOutSl : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆
      VkSsiNumSlot t6 ⋆ VkSsiNumSlot t7 ⋆ VkSsiNumSlot t8 ⋆ VkSsiNumSlot t9 ⋆
      VkSsiNumSlot t10 ⋆ VkSsiNumSlot t11 ⋆ VkSsiNumSlot t12 ⋆ VkSsiNumSlot t13 ⋆
      VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15 ⋆ Eq mR) m1 :=
    fperm% (vkSsiNumAt_to_slot_sep (fperm% hSp10))
  have hLdTmp1 : loadVal m1 i64 (arenaPtr + (24 : BitVec 64)) = some tmpPtr := by
    obtain ⟨_, hAr1⟩ := vkSsiArenaLimbsAt_open (fperm% hOutSl : (VkSsiArenaLimbsAt _ _ _ _ ⋆ _) m1)
    exact (vkSsiArenaHdr_loads (fperm% hAr1 : (array64 arenaPtr _ ⋆ _) m1)).2.2.2
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp1
  apply vkSsi_wp_load64 (loadVal_frame hEq1 hLdUn)
  apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
  apply bFrom (outPtr := t6) (st := st) hFromI64 (fperm% hOutSl)
    (hCapSlots st m1 hwf0 (vkSsiArenaExtends_refl st) hOutSl)
  intro s1 m2 n6 hw1 he1 hIn6 h2
  have hCap1 : Q (5#64, ()) m2 :=
    hCapSlots s1 m2 hw1 he1 (fperm% (vkSsi_jet_slot t6 n6 (fperm% h2)))
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h2) hLdUd)
  apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
  apply bFrom (outPtr := t7) (st := s1) hFromI64 (fperm% h2) hCap1
  intro s2 m3 n7 hw2 he2 hIn7 h3; have he02 := hTr he1 he2
  have hIn6_2 := hExtN hw1 hw2 he2 hIn6
  have hCap2 : Q (5#64, ()) m3 := hCapSlots s2 m3 hw2 he02
    (fperm% (vkSsiJet_slot2 t6 t7 n6 n7 (fperm% h3)))
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3) hLdVn)
  apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
  apply bFrom (outPtr := t8) (st := s2) hFromI64 (fperm% h3) hCap2
  intro s3 m4 n8 hw3 he3 hIn8 h4; have he03 := hTr he02 he3
  have hIn6_3 := hExtN hw2 hw3 he3 hIn6_2; have hIn7_3 := hExtN hw2 hw3 he3 hIn7
  have hCap3 : Q (5#64, ()) m4 := hCapSlots s3 m4 hw3 he03
    (fperm% (vkSsi_jet_slot t8 n8 (fperm% (vkSsiJet_slot2 t6 t7 n6 n7 (fperm% h4)))))
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h4) hLdVd)
  apply vkSsi_wp_tmp_addr (idx := 9) (by decide)
  apply bFrom (outPtr := t9) (st := s3) hFromI64 (fperm% h4) hCap3
  intro s4 m5 n9 hw4 he4 hIn9 h5; have he04 := hTr he03 he4
  have hIn6_4 := hExtN hw3 hw4 he4 hIn6_3; have hIn7_4 := hExtN hw3 hw4 he4 hIn7_3
  have hIn8_4 := hExtN hw3 hw4 he4 hIn8
  apply vkSsi_wp_zero_tmp_idx (idx := 12) (by decide) (fperm% h5); intro m6 h6
  have h6Pt : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr s4 ⋆ VkSsiNumSlot outPtr ⋆
      VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ VkSsiNumSlot t10 ⋆ VkSsiNumSlot t11 ⋆
      VkSsiNumAt t12 ⟨0, 0, 0, 0⟩ ⋆ VkSsiNumSlot t13 ⋆ VkSsiNumSlot t14 ⋆
      VkSsiNumSlot t15) m6 := fperm% [VkSsiJetPt69] h6
  have hCap4 : Q (5#64, ()) m6 := by
    have h6' := vkSsi_jet_slot t12 ⟨0, 0, 0, 0⟩ (fperm% h6)
    have h6'' := vkSsiJet_slot2 t6 t7 n6 n7 (fperm% h6')
    have h6''' := vkSsiJet_slot2 t8 t9 n8 n9 (fperm% h6'')
    exact hCapSlots s4 m6 hw4 he04 (fperm% h6''')
  apply vkSsi_wp_tmp_addr (idx := 13) (by decide)
  apply bFrom (outPtr := t13) (st := s4) hFromI64 (fperm% h6Pt) hCap4
  intro s5 m7 n13_0 hw5 he5 hIn13 h7; have he05 := hTr he04 he5
  have hIn6_5 := hExtN hw4 hw5 he5 hIn6_4; have hIn7_5 := hExtN hw4 hw5 he5 hIn7_4
  have hIn8_5 := hExtN hw4 hw5 he5 hIn8_4; have hIn9_5 := hExtN hw4 hw5 he5 hIn9
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% h7) hLdSu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% h7) hLdLv)
  let JInv (jBv : BitVec 64) (ml : Mem 64) : Prop :=
    jBv.toNat ≤ lenV ∧
    ∃ (sJ : VkAlgArenaState) (n12 n13 : VkAlgNumModel),
      sJ.Wf ∧ s5.Extends sJ ∧
      VkSsiNumInArena sJ n12 ∧ VkSsiNumInArena sJ n13 ∧
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sJ ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
       VkSsiNumSlot t10 ⋆ VkSsiNumSlot t11 ⋆ VkSsiNumAt t12 n12 ⋆ VkSsiNumAt t13 n13 ⋆
       VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15) ml
  have hCapJ : ∀ (sX : VkAlgArenaState) (mX : Mem 64) (n12X n13X : VkAlgNumModel),
      sX.Wf → s5.Extends sX →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sX ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
       VkSsiNumSlot t10 ⋆ VkSsiNumSlot t11 ⋆ VkSsiNumAt t12 n12X ⋆ VkSsiNumAt t13 n13X ⋆
       VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15) mX → Q (5#64, ()) mX := by
    intro sX mX n12X n13X hwX heX hmX
    have hCl := vkSsiJetPt69_close10 (fperm% hmX)
    exact hQ 5#64 sX mX (Or.inr rfl) hwX (hTr he05 heX) (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hCl))
  floop_inv (inv := fun (_rcBv, jBv, ()) ml => JInv jBv ml) (μ := fun (_, jBv, ()) => jBv.toNat)
  · fjump
    refine ⟨by rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)]
               exact Nat.le_refl _,
      s5, ⟨0, 0, 0, 0⟩, n13_0, hw5, vkSsiArenaExtends_refl s5, vkSsi_jet_num_zero_inArena,
      hIn13, fperm% h7⟩
  rename_i _rcJ jBv ml ihJ hjLe sJ n12J n13J hwJ heJ hIn12J hIn13J hmJ
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hJGt
    have hjGt : ordVBv.toNat < jBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hJGt; exact vkSsi_ult_true hJGt
    have hjSub : (jBv - (1 : BitVec 64)).toNat = jBv.toNat - 1 := by
      rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; omega
    apply vkSsi_wp_sub64
    apply vkSsi_wp_deriv_factor; intro fj
    apply vkSsi_wp_zero_tmp_idx (idx := 10) (by decide) (fperm% hmJ); intro mJ1 hmJ1
    have hCapJ1 : Q (5#64, ()) mJ1 := hCapJ sJ mJ1 n12J n13J hwJ heJ
      (fperm% (vkSsi_jet_slot t10 ⟨0, 0, 0, 0⟩ (fperm% hmJ1)))
    apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
    apply bFrom (outPtr := t11) (st := sJ) hFromI64 (fperm% hmJ1) hCapJ1
    intro sJ1 mJ2 n11_1 hwJ1 heJ1 hIn11_1 hmJ2
    have he5J1 := hTr heJ heJ1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% hmJ2) hLdLu)
    let IInv (iBv : BitVec 64) (mlI : Mem 64) : Prop :=
      iBv.toNat ≤ lenU ∧
      ∃ (sI : VkAlgArenaState) (n10 n11 : VkAlgNumModel),
        sI.Wf ∧ sJ1.Extends sI ∧
        VkSsiNumInArena sI n10 ∧ VkSsiNumInArena sI n11 ∧
        (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sI ⋆ VkSsiNumSlot outPtr ⋆
         VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
         VkSsiNumAt t10 n10 ⋆ VkSsiNumAt t11 n11 ⋆ VkSsiNumAt t12 n12J ⋆ VkSsiNumAt t13 n13J ⋆
         VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15) mlI
    have hCapI : ∀ (sX : VkAlgArenaState) (mX : Mem 64) (n10X n11X : VkAlgNumModel),
        sX.Wf → sJ1.Extends sX →
        (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sX ⋆ VkSsiNumSlot outPtr ⋆
         VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
         VkSsiNumAt t10 n10X ⋆ VkSsiNumAt t11 n11X ⋆ VkSsiNumAt t12 n12J ⋆
         VkSsiNumAt t13 n13J ⋆ VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15) mX →
        Q (5#64, ()) mX := by
      intro sX mX n10X n11X hwX heX hmX
      exact hCapJ sX mX n12J n13J hwX (hTr he5J1 heX)
        (fperm% (vkSsiJet_slot2 t10 t11 n10X n11X (fperm% hmX)))
    floop_inv (inv := fun (_rcI, iBv, ()) mlI => IInv iBv mlI)
      (μ := fun (_, iBv, ()) => iBv.toNat)
    · fjump
      refine ⟨by rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxBivLen at *; omega)]
                 exact Nat.le_refl _,
        sJ1, ⟨0, 0, 0, 0⟩, n11_1, hwJ1, vkSsiArenaExtends_refl sJ1,
        vkSsi_jet_num_zero_inArena, hIn11_1, fperm% hmJ2⟩
    rename_i _rcI iBv mlI ihI hiLe sI n10I n11I hwI heI hIn10I hIn11I hmI
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hIGt
      have hiGt : ordUBv.toNat < iBv.toNat := by
        simp only [CmpOp.evalBits, Arg.val] at hIGt; exact vkSsi_ult_true hIGt
      have hiSub : (iBv - (1 : BitVec 64)).toNat = iBv.toNat - 1 := by
        rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; omega
      have he5I := hTr he5J1 heI
      apply vkSsi_wp_sub64
      apply vkSsi_wp_tmp_addr (idx := 10) (by decide)
      apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
      apply vkSsi_wp_tmp_addr (idx := 10) (by decide)
      apply bMulI (aPtr := t10) (bPtr := t6) (st := sI) hMul (fperm% hmI) hIn10I
        (hExtN hw5 hwI he5I hIn6_5) (vkSsiJetPt69_ro6 (fperm% hmI))
        (hCapI sI mlI n10I n11I hwI heI hmI)
      intro sI1 mI1 n10_2 hwI1 heI1 hIn10_2 hmI1; have heJI1 := hTr heI heI1
      have hIdxLt : (jBv.toNat - 1) * strideU + (iBv.toNat - 1) < grid.length := by
        rw [hGLen]; unfold vkAlgMaxBivLen at *
        have h1 : (jBv.toNat - 1) * strideU + strideU = jBv.toNat * strideU := by
          rw [← Nat.succ_mul, show (jBv.toNat - 1).succ = jBv.toNat by omega]
        have h2 : jBv.toNat * strideU ≤ 13 * strideU := Nat.mul_le_mul_right strideU (by omega)
        omega
      obtain ⟨hCellIn0, hCellRo0⟩ := hGrid _ hIdxLt
      have hCellIn := hExtN hwf0 hwI1 (hTr he05 (hTr he5J1 heJI1)) hCellIn0
      have hCellAddr : cPtr + ((jBv - (1 : BitVec 64)) * BitVec.ofNat 64 strideU +
          (iBv - (1 : BitVec 64))) * (32 : BitVec 64) =
          cPtr + BitVec.ofNat 64 (32 * ((jBv.toNat - 1) * strideU + (iBv.toNat - 1))) := by
        congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxBivLen at *
        rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, hjSub, hiSub, show (32 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : strideU < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (jBv.toNat - 1) * strideU < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (jBv.toNat - 1) * strideU + (iBv.toNat - 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : ((jBv.toNat - 1) * strideU + (iBv.toNat - 1)) * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 32 * ((jBv.toNat - 1) * strideU + (iBv.toNat - 1)) < 2 ^ 64)]
        omega
      have hCellRo : VkSsiNumRoAt
          (cPtr + ((jBv - (1 : BitVec 64)) * BitVec.ofNat 64 strideU +
            (iBv - (1 : BitVec 64))) * (32 : BitVec 64))
          grid[(jBv.toNat - 1) * strideU + (iBv.toNat - 1)] mR :=
        hCellAddr.symm ▸ hCellRo0
      apply wp_join_group (ts := [i64]) (P := fun _ mAfterIf =>
        ∃ (sA : VkAlgArenaState) (n10A : VkAlgNumModel),
          sA.Wf ∧ sI1.Extends sA ∧ VkSsiNumInArena sA n10A ∧
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sA ⋆ VkSsiNumSlot outPtr ⋆
           VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
           VkSsiNumAt t10 n10A ⋆ VkSsiNumAt t11 n11I ⋆ VkSsiNumAt t12 n12J ⋆
           VkSsiNumAt t13 n13J ⋆ VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15) mAfterIf)
      · rintro _ ⟨_rcA, ⟨⟩⟩ mA ⟨sA, n10A, hwA, heA, hIn10A, hmA⟩
        apply vkSsi_wp_blk; have heJIA := hTr heJI1 heA
        apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
        apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
        apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
        apply bMulI (aPtr := t11) (bPtr := t7) (st := sA) hMul (fperm% hmA)
          (hExtN hwI hwA (hTr heI1 heA) hIn11I)
          (hExtN hw5 hwA (hTr he5J1 heJIA) hIn7_5)
          (vkSsiJetPt69_ro7 (fperm% hmA)) (hCapI sA mA n10A n11I hwA heJIA hmA)
        intro sI2 mI2 n11_2 hwI2 heI2 hIn11_2 hmI2; apply vkSsi_wp_jump
        exact ihI (1#64, iBv - (1 : BitVec 64), ()) mI2 (by dsimp only; omega)
          ⟨by dsimp only; omega, sI2, n10A, n11_2, hwI2, hTr heJIA heI2,
           hExtN hwA hwI2 heI2 hIn10A, hIn11_2, fperm% hmI2⟩
      · intro Jif hJif
        apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% hmI1) hLdC)
        apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
        apply vkSsi_wp_add64
        apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% hmI1) hCellRo.2.2.2.2.2.1)
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _
          apply vkSsi_wp_deriv_factor; intro fi
          apply vkSsi_wp_mul64; apply vkSsi_wp_tmp_addr (idx := 15) (by decide)
          apply bFrom (outPtr := t15) (st := sI1) hFromI64 (fperm% hmI1)
            (hCapI sI1 mI1 n10_2 n11I hwI1 heJI1 (fperm% hmI1))
          intro sB1 mB1 n15 hwB1 heB1 hIn15 hmB1
          have hCapB1 : Q (5#64, ()) mB1 := hCapI sB1 mB1 n10_2 n11I hwB1
            (hTr heJI1 heB1) (fperm% (vkSsi_jet_slot t15 n15 (fperm% hmB1)))
          apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% hmB1) hLdC)
          apply vkSsi_wp_mul64; apply vkSsi_wp_add64
          apply vkSsi_wp_mul64; apply vkSsi_wp_add64
          apply vkSsi_wp_tmp_addr (idx := 15) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
          apply bMul (outPtr := t14) (st := sB1) hMul (fperm% hmB1)
            (hExtN hwI1 hwB1 heB1 hCellIn) (vkSsiJetPt69_cell_lift (fperm% hmB1) hCellRo)
            hIn15 (vkSsiNumAt_to_ro (fperm% hmB1)) hCapB1
          intro sB2 mB2 n14_1 hwB2 heB2 hIn14_1 hmB2; have heB12 := hTr heB1 heB2
          have hCapB2 : Q (5#64, ()) mB2 := hCapI sB2 mB2 n10_2 n11I hwB2 (hTr heJI1 heB12)
            (fperm% (vkSsiJet_slot2 t14 t15 n14_1 n15 (fperm% hmB2)))
          apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
          apply bMulI (aPtr := t14) (bPtr := t11) (st := sB2) hMul (fperm% hmB2) hIn14_1
            (hExtN hwI hwB2 (hTr heI1 heB12) hIn11I) (vkSsiNumAt_to_ro (fperm% hmB2)) hCapB2
          intro sB3 mB3 n14_2 hwB3 heB3 hIn14_2 hmB3; have heB13 := hTr heB12 heB3
          have hCapB3 : Q (5#64, ()) mB3 := hCapI sB3 mB3 n10_2 n11I hwB3 (hTr heJI1 heB13)
            (fperm% (vkSsiJet_slot2 t14 t15 n14_2 n15 (fperm% hmB3)))
          apply vkSsi_wp_tmp_addr (idx := 10) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 10) (by decide)
          apply bAddI (aPtr := t10) (bPtr := t14) (st := sB3) hAddSub (fperm% hmB3)
            (hExtN hwI1 hwB3 heB13 hIn10_2) hIn14_2 (vkSsiNumAt_to_ro (fperm% hmB3)) hCapB3
          intro sB4 mB4 n10_3 hwB4 heB4 hIn10_3 hmB4; apply vkSsi_wp_jump
          exact hJif (1#64, ()) mB4 ⟨sB4, n10_3, hwB4, hTr heB13 heB4, hIn10_3,
            fperm% (vkSsiJet_slot2 t14 t15 n14_2 n15 (fperm% hmB4))⟩
        · intro _; apply vkSsi_wp_jump
          exact hJif _ mI1 ⟨sI1, n10_2, hwI1, vkSsiArenaExtends_refl sI1, hIn10_2, fperm% hmI1⟩
    intro _
    have he5I := hTr he5J1 heI
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply bMulI (aPtr := t12) (bPtr := t8) (st := sI) hMul (fperm% hmI)
      (hExtN hwJ hwI (hTr heJ1 heI) hIn12J)
      (hExtN hw5 hwI he5I hIn8_5) (vkSsiJetPt69_ro8 (fperm% hmI))
      (hCapI sI mlI n10I n11I hwI heI hmI)
    intro sO1 mO1 n12_O1 hwO1 heO1 hIn12_O1 hmO1; have heIO1 := hTr heI heO1
    apply vkSsi_wp_tmp_addr (idx := 10) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 13) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
    apply bMul (outPtr := t14) (st := sO1) hMul (fperm% hmO1)
      (hExtN hwI hwO1 heO1 hIn10I) (vkSsiNumAt_to_ro (fperm% hmO1))
      (hExtN hwJ hwO1 (hTr heJ1 heIO1) hIn13J) (vkSsiNumAt_to_ro (fperm% hmO1))
      (hCapJ sO1 mO1 n12_O1 n13J hwO1 (hTr he5J1 heIO1)
        (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO1))))
    intro sO2 mO2 n14_O2 hwO2 heO2 hIn14_O2 hmO2; have heIO2 := hTr heIO1 heO2
    have hCapO2 : Q (5#64, ()) mO2 := hCapJ sO2 mO2 n12_O1 n13J hwO2 (hTr he5J1 heIO2)
      (fperm% (vkSsi_jet_slot t14 n14_O2 (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO2)))))
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply bAddI (aPtr := t12) (bPtr := t14) (st := sO2) hAddSub (fperm% hmO2)
      (hExtN hwO1 hwO2 heO2 hIn12_O1) hIn14_O2 (vkSsiNumAt_to_ro (fperm% hmO2)) hCapO2
    intro sO3 mO3 n12_O3 hwO3 heO3 hIn12_O3 hmO3; have heIO3 := hTr heIO2 heO3
    have hCapO3 : Q (5#64, ()) mO3 := hCapJ sO3 mO3 n12_O3 n13J hwO3 (hTr he5J1 heIO3)
      (fperm% (vkSsi_jet_slot t14 n14_O2 (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO3)))))
    apply vkSsi_wp_tmp_addr (idx := 13) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 9) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 13) (by decide)
    apply bMulI (aPtr := t13) (bPtr := t9) (st := sO3) hMul (fperm% hmO3)
      (hExtN hwJ hwO3 (hTr heJ1 heIO3) hIn13J)
      (hExtN hw5 hwO3 (hTr he5J1 heIO3) hIn9_5) (vkSsiJetPt69_ro9 (fperm% hmO3)) hCapO3
    intro sO4 mO4 n13_O4 hwO4 heO4 hIn13_O4 hmO4; apply vkSsi_wp_jump
    exact ihJ (1#64, jBv - (1 : BitVec 64), ()) mO4 (by dsimp only; omega)
      ⟨by dsimp only; omega, sO4, n12_O3, n13_O4, hwO4, hTr he5J1 (hTr heIO3 heO4),
       hExtN hwO3 hwO4 heO4 hIn12_O3, hIn13_O4,
       fperm% (vkSsi_jet_slot t14 n14_O2 (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO4))))⟩
  intro _; dsimp only
  apply vkSsi_wp_deriv_k_loop (denIdx := 7) (nDen := n7) (limBv := ordUBv) hMul (by decide)
    (by omega) (fun _ _ hm => vkSsiJetPt69_ro7 hm) hIn7_5 hw5 hwJ heJ hIn12J hmJ
    (fun sX mX n12X => hCapJ sX mX n12X n13J)
  intro sKu mKu n12Ku _rcKu _kuBv hwKu heKu hIn12Ku hmKu; dsimp only
  apply vkSsi_wp_deriv_k_loop (denIdx := 9) (nDen := n9) (limBv := ordVBv) hMul (by decide)
    (by omega) (fun _ _ hm => vkSsiJetPt69_ro9 hm) hIn9_5 hw5 hwKu heKu hIn12Ku hmKu
    (fun sX mX n12X => hCapJ sX mX n12X n13J)
  intro sKv mKv n12Kv _rcKv _kvBv hwKv heKv hIn12Kv hmKv
  apply vkSsi_wp_copy_t12_out (tmpPtr := tmpPtr) (outPtr := outPtr) (n := n12Kv) (fperm% hmKv)
  intro mFin hmFin
  have hCl := vkSsiJetPt69_close10 (fperm% hmFin)
  exact hQ 1#64 sKv mFin (Or.inl rfl) hwKv (hTr he05 heKv)
    (fun _ => ⟨⟨n12Kv.off, n12Kv.len, n12Kv.neg, 0⟩, hIn12Kv,
      vkSsi_sep_eq_to_pred hRm (fperm% hCl)⟩) (fun hc => by cases hc)

/-! ## 3. `brep_vkssi_eval_poly2_jet` Helpers & WP Proof (fn 14, EXPORT) -/

private theorem vkSsi_wp_num_sgn {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {tmpPtr : BitVec 64} {idx : Nat} {n : VkAlgNumModel}
    {F : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hidx : idx < 16)
    (hm : (VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * idx)) n ⋆ F) m)
    (hk : ∀ v : BitVec 64, (v = 0#64 ↔ n.len = 0) → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var a.fst, Arg.imm 32, ()) } fun b =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmpPtr, Arg.var b.fst, ()) } fun c =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var c.fst, Arg.imm 8, ()) } fun d =>
        Expr.load i64 (Arg.var d.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun cmp =>
        Expr.jnz (Arg.var cmp.fst) (Expr.jump Js.fst (Arg.imm (0 : BitVec 64), ()))
          (Expr.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ()))
                Blocks.nil) fun Js2 =>
            Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var a2.fst, Arg.imm 32, ()) } fun b2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var tmpPtr, Arg.var b2.fst, ()) } fun c2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c2.fst, Arg.imm 16, ()) } fun d2 =>
            Expr.load i64 (Arg.var d2.fst) fun ld2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var ld2, Arg.imm 1, ()) } fun cmp2 =>
            Expr.jnz (Arg.var cmp2.fst)
              (Expr.jump Js2.fst (Arg.imm (-1 : BitVec 64), ()))
              (Expr.jump Js2.fst (Arg.imm (1 : BitVec 64), ())))) m := by
  have hRo := vkSsiNumAt_to_ro hm
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => ml = m ∧ (v = 0#64 ↔ n.len = 0))
  · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, hiff⟩; apply vkSsi_wp_blk; exact hk v hiff
  · intro Js hJs
    apply vkSsi_wp_tmp_addr hidx; apply vkSsi_wp_add64
    apply vkSsi_wp_load64 hRo.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro heq
      simp only [CmpOp.evalBits, Arg.val] at heq
      have h0 : n.len = 0 := by
        have h := congrArg BitVec.toNat (of_decide_eq_true heq)
        rwa [vkSsi_bv64_ofNat_toNat hRo.2.1] at h
      apply vkSsi_wp_jump; exact hJs (0#64, ()) m ⟨rfl, ⟨fun _ => h0, fun _ => rfl⟩⟩
    intro hne
    simp only [CmpOp.evalBits, Arg.val] at hne
    have hpos : n.len ≠ 0 := fun h0 => by rw [h0] at hne; exact of_decide_eq_false hne rfl
    apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => ml = m ∧ (v = 0#64 ↔ n.len = 0))
    · rintro _ ⟨v, ⟨⟩⟩ ml ⟨rfl, hiff⟩
      apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJs (v, ()) ml ⟨rfl, hiff⟩
    · intro Js2 hJs2
      apply vkSsi_wp_tmp_addr hidx; apply vkSsi_wp_add64
      apply vkSsi_wp_load64 hRo.2.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_jump
        exact hJs2 (-1#64, ()) m ⟨rfl, ⟨fun hc => absurd hc (by decide), fun hc => absurd hc hpos⟩⟩
      · intro _; apply vkSsi_wp_jump
        exact hJs2 (1#64, ()) m ⟨rfl, ⟨fun hc => absurd hc (by decide), fun hc => absurd hc hpos⟩⟩

private theorem vkSsi_jet_load_limb {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {idx : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hidx : idx < st.len)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m) :
    ∃ v : BitVec 64, loadVal m i64 (limbsPtr + BitVec.ofNat 64 (8 * idx)) = some v := by
  obtain ⟨hwf, hAr⟩ := vkSsiArenaLimbsAt_open hm
  obtain ⟨mL, mR, hu, hdj, ⟨_, hArr⟩, hF⟩ :=
    sep_iff.mp (fperm% hAr : (VkSsiU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  have h1 : (array64 limbsPtr (st.limbs.map (BitVec.ofNat 64)) ⋆ _) m :=
    sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hF⟩
  have hlt : idx < (st.limbs.map (BitVec.ofNat 64)).length := by
    rw [List.length_map, hwf.2.2.1]; have := hwf.1; omega
  exact ⟨_, loadVal_array64 hlt h1⟩

private theorem vkSsi_wp_jet_store8 {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {jetPtr : BitVec 64} {v0 v1 v2 v3 v4 v5 v6 v7 : Arg Val i64}
    {F : Mem 64 → Prop} (hm : (VkSsiWordSlots jetPtr 8 ⋆ F) m)
    (hDone : ∀ m', (VkSsiWordSlots jetPtr 8 ⋆ F) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.store v0 (Arg.var jetPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var jetPtr, Arg.imm 8, ()) } fun p1 =>
         Expr.store v1 (Arg.var p1.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var jetPtr, Arg.imm 16, ()) } fun p2 =>
            Expr.store v2 (Arg.var p2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var jetPtr, Arg.imm 24, ()) } fun p3 =>
               Expr.store v3 (Arg.var p3.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var jetPtr, Arg.imm 32, ()) } fun p4 =>
                  Expr.store v4 (Arg.var p4.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var jetPtr, Arg.imm 40, ()) } fun p5 =>
                     Expr.store v5 (Arg.var p5.fst)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var jetPtr, Arg.imm 48, ()) } fun p6 =>
                        Expr.store v6 (Arg.var p6.fst)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var jetPtr, Arg.imm 56, ()) } fun p7 =>
                           Expr.store v7 (Arg.var p7.fst) (Expr.ret (Arg.imm 1, ())))))))))) m := by
  obtain ⟨ok0, m1⟩ := vkSsiWordSlots_store v0.val (i := 0) (by decide) hm
  simp only [Nat.mul_zero, BitVec.add_zero] at ok0 m1; refine ⟨ok0, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok1, m2⟩ := vkSsiWordSlots_store v1.val (i := 1) (by decide) m1; refine ⟨ok1, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok2, m3⟩ := vkSsiWordSlots_store v2.val (i := 2) (by decide) m2; refine ⟨ok2, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok3, m4⟩ := vkSsiWordSlots_store v3.val (i := 3) (by decide) m3; refine ⟨ok3, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok4, m5⟩ := vkSsiWordSlots_store v4.val (i := 4) (by decide) m4; refine ⟨ok4, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok5, m6⟩ := vkSsiWordSlots_store v5.val (i := 5) (by decide) m5; refine ⟨ok5, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok6, m7⟩ := vkSsiWordSlots_store v6.val (i := 6) (by decide) m6; refine ⟨ok6, ?_⟩
  apply vkSsi_wp_add64
  obtain ⟨ok7, m8⟩ := vkSsiWordSlots_store v7.val (i := 7) (by decide) m7; refine ⟨ok7, ?_⟩
  apply vkSsi_wp_ret1; exact hDone _ m8

private theorem vkSsi_jet_limb_addr_add {off top : Nat} (htop : top < 2 ^ 64)
    (hoff : off < 2 ^ 64) (hsum : 8 * (off + top) < 2 ^ 64) :
    (BitVec.ofNat 64 off + BitVec.ofNat 64 top) * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (off + top)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega : off + top < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (off + top) * 8 < 2 ^ 64), Nat.mod_eq_of_lt hsum]
  omega

private theorem vkSsi_jet_limb_addr_sub {off top : Nat} (htop : 1 ≤ top) (htop64 : top < 2 ^ 64)
    (hoff : off < 2 ^ 64) (hsum : 8 * (off + top) < 2 ^ 64) :
    (BitVec.ofNat 64 off + BitVec.ofNat 64 top - (1 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (off + top - 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt htop64,
    Nat.mod_eq_of_lt (by omega : off + top < 2 ^ 64)]
  have h1 : (2 ^ 64 - 1 + (off + top)) % 2 ^ 64 = off + top - 1 := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega : (off + top - 1) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * (off + top - 1) < 2 ^ 64)]; omega

private theorem vkSsi_jet_limb_addr_mul8 {off : Nat} (hsum : 8 * off < 2 ^ 64) :
    BitVec.ofNat 64 off * (8 : BitVec 64) = BitVec.ofNat 64 (8 * off) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off * 8 < 2 ^ 64), Nat.mod_eq_of_lt hsum]; omega

private theorem vkSsi_wp_jet_limb_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {arenaPtr limbsPtr tmpPtr mlenBv : BitVec 64} {st : VkAlgArenaState}
    {n : VkAlgNumModel} {idx : Nat} {J : Cont [i64]} {F : Mem 64 → Prop}
    (hidx : idx < 16) (hmlPos : 1 ≤ mlenBv.toNat) (hwf : st.Wf) (hIn : VkSsiNumInArena st n)
    (hRo : VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * idx)) n m)
    (hLdLim : loadVal m i64 arenaPtr = some limbsPtr)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m)
    (hJ : ∀ xs, J xs m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 n.len), Arg.var mlenBv, ()) } fun cmp =>
       Expr.jnz (Arg.var cmp.fst)
         (Expr.load i64 (Arg.var arenaPtr) fun lim =>
          Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a.fst, Arg.imm 32, ()) } fun b =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var tmpPtr, Arg.var b.fst, ()) } fun c =>
          Expr.load i64 (Arg.var c.fst) fun off =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var off, Arg.var (mlenBv - (1 : BitVec 64)), ()) } fun s =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var s.fst, Arg.imm 8, ()) } fun byOff =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var lim, Arg.var byOff.fst, ()) } fun addr =>
          Expr.load i64 (Arg.var addr.fst) fun ld => Expr.jump J (Arg.var ld, ()))
         (Expr.jump J (Arg.imm (0 : BitVec 64), ()))) m := by
  have hTopEq : mlenBv - (1 : BitVec 64) = BitVec.ofNat 64 (mlenBv.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : mlenBv.toNat - 1 < 2 ^ 64)]; omega
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hEq
    simp only [CmpOp.evalBits, Arg.val] at hEq
    have heq : n.len = mlenBv.toNat := by
      have h := congrArg BitVec.toNat (of_decide_eq_true hEq)
      rwa [vkSsi_bv64_ofNat_toNat hRo.2.1] at h
    have hCapB : st.len ≤ vkAlgMaxCount := by have := hwf.1; have := hwf.2.1; omega
    obtain ⟨_, hLd⟩ := vkSsi_jet_load_limb (idx := n.off + (mlenBv.toNat - 1))
      (by have := hIn.1; omega) hm
    apply vkSsi_wp_load64 hLdLim; apply vkSsi_wp_tmp_addr hidx
    apply vkSsi_wp_load64 hRo.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    dsimp only [Arg.val]
    rw [hTopEq, vkSsi_jet_limb_addr_add (by omega) hRo.1
      (by have := hIn.1; unfold vkAlgMaxCount at *; omega)]
    apply vkSsi_wp_load64 hLd; apply vkSsi_wp_jump; exact hJ _
  · intro _; apply vkSsi_wp_jump; exact hJ _

private theorem vkSsi_wp_jet_limb_ge {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {arenaPtr limbsPtr tmpPtr mlenBv : BitVec 64} {st : VkAlgArenaState}
    {n : VkAlgNumModel} {idx : Nat} {J : Cont [i64]} {F : Mem 64 → Prop}
    (hidx : idx < 16) (hmlGe2 : 2 ≤ mlenBv.toNat) (hwf : st.Wf) (hIn : VkSsiNumInArena st n)
    (hRo : VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * idx)) n m)
    (hLdLim : loadVal m i64 arenaPtr = some limbsPtr)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m)
    (hJ : ∀ xs, J xs m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 n.len),
                            Arg.var (mlenBv - (1 : BitVec 64)), ()) } fun cmp =>
       Expr.jnz (Arg.var cmp.fst)
         (Expr.load i64 (Arg.var arenaPtr) fun lim =>
          Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var a.fst, Arg.imm 32, ()) } fun b =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var tmpPtr, Arg.var b.fst, ()) } fun c =>
          Expr.load i64 (Arg.var c.fst) fun off =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var off, Arg.var (mlenBv - (1 : BitVec 64)), ()) } fun s =>
          Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.var s.fst, Arg.imm 1, ()) } fun sm =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var sm.fst, Arg.imm 8, ()) } fun byOff =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var lim, Arg.var byOff.fst, ()) } fun addr =>
          Expr.load i64 (Arg.var addr.fst) fun ld => Expr.jump J (Arg.var ld, ()))
         (Expr.jump J (Arg.imm (0 : BitVec 64), ()))) m := by
  have hTopEq : mlenBv - (1 : BitVec 64) = BitVec.ofNat 64 (mlenBv.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : mlenBv.toNat - 1 < 2 ^ 64)]; omega
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hGe
    simp only [CmpOp.evalBits, Arg.val] at hGe
    have hge : mlenBv.toNat - 1 ≤ n.len := by
      have h := BitVec.ule_iff_toNat_le.mp (of_decide_eq_true hGe)
      rw [hTopEq, vkSsi_bv64_ofNat_toNat (by omega), vkSsi_bv64_ofNat_toNat hRo.2.1] at h; exact h
    have hCapB : st.len ≤ vkAlgMaxCount := by have := hwf.1; have := hwf.2.1; omega
    obtain ⟨_, hLd⟩ := vkSsi_jet_load_limb (idx := n.off + (mlenBv.toNat - 1) - 1)
      (by have := hIn.1; omega) hm
    apply vkSsi_wp_load64 hLdLim; apply vkSsi_wp_tmp_addr hidx
    apply vkSsi_wp_load64 hRo.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_sub64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
    dsimp only [Arg.val]
    rw [hTopEq, vkSsi_jet_limb_addr_sub (by omega) (by omega) hRo.1
      (by have := hIn.1; unfold vkAlgMaxCount at *; omega)]
    apply vkSsi_wp_load64 hLd; apply vkSsi_wp_jump; exact hJ _
  · intro _; apply vkSsi_wp_jump; exact hJ _

/-- 14. [Tier 2, EXPORT] `brep_vkssi_eval_poly2_jet` exact 2nd-order curvature-jet eval WP. -/
public theorem brep_vkssi_eval_poly2_jet_wp (Γ : Env)
    (hEval : Γ.Has "brep_vkssi_eval_deriv_hom" brepVkSsiEvalDerivHomSpec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec) :
    ∀ xs m Q X, brepVkSsiEvalPoly2JetSpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_poly2_jet.body xs m Q X := by
  dsimp [brep_vkssi_eval_poly2_jet]
  rintro ⟨arenaPtr, fPtr, ptPtr, jetPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨_, _, _, _, limbsPtr, tmpPtr, st, R, _, _, hm0, hRoR, hQ⟩)
  · unfold Func.wp brep_vkssi_eval_poly2_jet_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h2
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h3
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h4
    exfalso; simp only [CmpOp.evalBits, Arg.val] at h1 h2 h3 h4
    rcases hNull with rfl | rfl | rfl | rfl <;>
      first | exact of_decide_eq_false h1 rfl | exact of_decide_eq_false h2 rfl
            | exact of_decide_eq_false h3 rfl | exact of_decide_eq_false h4 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiWordSlots jetPtr 8 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
    obtain ⟨hwf0, hArOpen⟩ := vkSsiArenaLimbsAt_open
      (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    obtain ⟨hLdLim, _, _, hLdTmp⟩ :=
      vkSsiArenaHdr_loads (fperm% hArOpen : (array64 arenaPtr _ ⋆ _) m)
    obtain ⟨hPolyR, hPtR⟩ := hRoR mR hRm
    have ⟨cPtr, lenU, lenV, strideU, grid, _, _, _, _, hLdC, hLdLu, hLdLv, hLdSu, _⟩ := hPolyR
    have ⟨unBv, vnBv, udBv, vdBv, hLdUn, hLdUd, hLdVn, hLdVd⟩ := hPtR
    have hFail3 : Q (3#64, ()) m :=
      hQ 3#64 st m (Or.inr (Or.inl rfl)) hwf0 (vkSsiArenaExtends_refl st) hm0
    have hFail6 : Q (6#64, ()) m :=
      hQ 6#64 st m (Or.inr (Or.inr (Or.inr rfl))) hwf0 (vkSsiArenaExtends_refl st) hm0
    have hEqM : (Eq mR ⋆ _) m := fperm% hmEq
    unfold Func.wp brep_vkssi_eval_poly2_jet_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_load64 hLdLim
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdC)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdLu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail6
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdLv)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail6
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdSu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail6
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdLu)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdSu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail6
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdUd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdVd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdUd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdVd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdUn); apply vkSsi_wp_add64
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdVn)
    apply vkSsi_wp_add64
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _
    have hSp6 := vkSsi_jet_split6 (fperm% [VkSsiArenaAt] hmEq)
    let t0 := tmpPtr + BitVec.ofNat 64 (32 * 0)
    let t1 := tmpPtr + BitVec.ofNat 64 (32 * 1)
    let t2 := tmpPtr + BitVec.ofNat 64 (32 * 2)
    let t3 := tmpPtr + BitVec.ofNat 64 (32 * 3)
    let t4 := tmpPtr + BitVec.ofNat 64 (32 * 4)
    let t5 := tmpPtr + BitVec.ofNat 64 (32 * 5)
    let t6 := tmpPtr + BitVec.ofNat 64 (32 * 6)
    let t7 := tmpPtr + BitVec.ofNat 64 (32 * 7)
    let t8 := tmpPtr + BitVec.ofNat 64 (32 * 8)
    have hToSlot := @vkSsiNumAt_to_slot_sep
    have hTr := @vkSsiArenaExtends_trans
    have hExtN := @vkSsiNumInArena_extends
    have hExtP := @vkSsiPoly2RoAt_extends
    let eDeriv := @vkSsi_wp_eval_deriv_call Γ Q X arenaPtr fPtr ptPtr limbsPtr tmpPtr
    let bMul := @vkSsi_wp_bi_mul_to Γ Q X arenaPtr limbsPtr tmpPtr
    let bAddI := @vkSsi_wp_bi_add_inplace Γ Q X arenaPtr limbsPtr tmpPtr
    have hCap6 : ∀ (stX : VkAlgArenaState) (mX : Mem 64), stX.Wf → st.Extends stX →
        (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stX ⋆ VkSsiWordSlots jetPtr 8 ⋆
         VkSsiNumSlot t0 ⋆ VkSsiNumSlot t1 ⋆ VkSsiNumSlot t2 ⋆
         VkSsiNumSlot t3 ⋆ VkSsiNumSlot t4 ⋆ VkSsiNumSlot t5 ⋆
         VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR) mX → Q (5#64, ()) mX := by
      intro stX mX hwfX hextX hmX
      have hJ := vkSsi_jet_join6 (fperm% hmX)
      exact hQ 5#64 stX mX (Or.inr (Or.inr (Or.inl rfl))) hwfX hextX
        (vkSsi_sep_eq_to_pred hRm (fperm% [VkSsiArenaAt] hJ))
    -- 6 eval_deriv_hom calls
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp
    apply vkSsi_wp_tmp_addr (idx := 0) (by decide)
    apply eDeriv (outPtr := t0) (st := st) (mR := mR) hEval (by decide) (by decide) hPolyR hPtR
      (fperm% hSp6) (fun s' m' hw' he' h' => hCap6 s' m' hw' he' (fperm% h'))
    intro s1 m1 n0 hw1 he1 hIn0 h1
    apply vkSsi_wp_tmp_addr (idx := 1) (by decide)
    apply eDeriv (outPtr := t1) (st := s1) (mR := mR) hEval (by decide) (by decide)
      (hExtP hwf0 hw1 he1 hPolyR) hPtR (fperm% h1)
      (fun s' m' hw' he' h' =>
        hCap6 s' m' hw' (hTr he1 he') (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))
    intro s2 m2 n1 hw2 he2 hIn1 h2; have he02 := hTr he1 he2
    apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
    apply eDeriv (outPtr := t2) (st := s2) (mR := mR) hEval (by decide) (by decide)
      (hExtP hwf0 hw2 he02 hPolyR) hPtR (fperm% h2)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he02 he')
        (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))
    intro s3 m3 n2 hw3 he3 hIn2 h3; have he03 := hTr he02 he3
    apply vkSsi_wp_tmp_addr (idx := 3) (by decide)
    apply eDeriv (outPtr := t3) (st := s3) (mR := mR) hEval (by decide) (by decide)
      (hExtP hwf0 hw3 he03 hPolyR) hPtR (fperm% h3)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he03 he')
        (fperm% (vkSsi_jet_slot t2 n2 (fperm% (vkSsi_jet_slot t1 n1
          (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))))
    intro s4 m4 n3 hw4 he4 hIn3 h4; have he04 := hTr he03 he4
    apply vkSsi_wp_tmp_addr (idx := 4) (by decide)
    apply eDeriv (outPtr := t4) (st := s4) (mR := mR) hEval (by decide) (by decide)
      (hExtP hwf0 hw4 he04 hPolyR) hPtR (fperm% h4)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he04 he')
        (fperm% (vkSsi_jet_slot t3 n3 (fperm% (vkSsi_jet_slot t2 n2
          (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))))))
    intro s5 m5 n4 hw5 he5 hIn4 h5; have he05 := hTr he04 he5
    apply vkSsi_wp_tmp_addr (idx := 5) (by decide)
    apply eDeriv (outPtr := t5) (st := s5) (mR := mR) hEval (by decide) (by decide)
      (hExtP hwf0 hw5 he05 hPolyR) hPtR (fperm% h5)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he05 he')
        (fperm% (vkSsi_jet_slot t4 n4 (fperm% (vkSsi_jet_slot t3 n3 (fperm% (vkSsi_jet_slot t2 n2
          (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))))))))
    intro s6 m6 n5 hw6 he6 hIn5 h6; have he06 := hTr he05 he6
    have hIn1_6 := hExtN hw2 hw6 (hTr he3 (hTr he4 (hTr he5 he6))) hIn1
    have hIn2_6 := hExtN hw3 hw6 (hTr he4 (hTr he5 he6)) hIn2
    have hIn3_6 := hExtN hw4 hw6 (hTr he5 he6) hIn3
    have hIn4_6 := hExtN hw5 hw6 he6 hIn4
    -- fs, fus, fvs, mono
    apply vkSsi_wp_num_sgn (idx := 0) (by decide) (fperm% h6); intro fsBv _
    apply vkSsi_wp_num_sgn (idx := 1) (by decide) (fperm% h6); intro fusBv _
    apply vkSsi_wp_num_sgn (idx := 2) (by decide) (fperm% h6); intro fvsBv hfvsIff
    apply vkSsi_wp_mul64; apply vkSsi_wp_neg64
    -- 9 bi_mul/bi_add_sub calls on t[6..8]
    have hSp7 := vkSsi_jet_split_t678 (fperm% h6)
    have hCap9 : ∀ (sX : VkAlgArenaState) (mX : Mem 64), sX.Wf → s6.Extends sX →
        (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sX ⋆ VkSsiWordSlots jetPtr 8 ⋆
         VkSsiNumAt t0 n0 ⋆ VkSsiNumAt t1 n1 ⋆ VkSsiNumAt t2 n2 ⋆
         VkSsiNumAt t3 n3 ⋆ VkSsiNumAt t4 n4 ⋆ VkSsiNumAt t5 n5 ⋆
         VkSsiNumSlot t6 ⋆ VkSsiNumSlot t7 ⋆ VkSsiNumSlot t8 ⋆
         VkSsiWordSlots (tmpPtr + 288#64) 28 ⋆ Eq mR) mX → Q (5#64, ()) mX := by
      intro sX mX hwX heX hmX
      have hJ7 := vkSsi_jet_join_t678 (fperm% hmX)
      exact hCap6 sX mX hwX (hTr he06 heX)
        (fperm% (vkSsi_jet_slot t5 n5 (fperm% (vkSsi_jet_slot t4 n4 (fperm% (vkSsi_jet_slot t3 n3
          (fperm% (vkSsi_jet_slot t2 n2 (fperm% (vkSsi_jet_slot t1 n1
            (fperm% (vkSsi_jet_slot t0 n0 (fperm% hJ7)))))))))))))
    apply vkSsi_wp_tmp_addr (idx := 2) (by decide); apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply bMul (outPtr := t6) (st := s6) hMul (fperm% hSp7) hIn2_6 (vkSsiNumAt_to_ro (fperm% hSp7))
      hIn2_6 (vkSsiNumAt_to_ro (fperm% hSp7))
      (hCap9 s6 m6 hw6 (vkSsiArenaExtends_refl s6) (fperm% hSp7))
    intro s7 m7 n6_7 hw7 he7 hIn6_7 h7
    apply vkSsi_wp_tmp_addr (idx := 3) (by decide); apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
    apply bMul (outPtr := t7) (st := s7) hMul (fperm% h7) (hExtN hw6 hw7 he7 hIn3_6)
      (vkSsiNumAt_to_ro (fperm% h7)) hIn6_7 (vkSsiNumAt_to_ro (fperm% h7))
      (hCap9 s7 m7 hw7 he7 (fperm% (vkSsi_jet_slot t6 n6_7 (fperm% h7))))
    intro s8 m8 n7_8 hw8 he8 hIn7_8 h8; have he68 := hTr he7 he8
    have h8s := vkSsi_jet_slot t6 n6_7 (fperm% h8)
    apply vkSsi_wp_tmp_addr (idx := 1) (by decide); apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply bMul (outPtr := t6) (st := s8) hMul (fperm% h8s) (hExtN hw6 hw8 he68 hIn1_6)
      (vkSsiNumAt_to_ro (fperm% h8s)) (hExtN hw6 hw8 he68 hIn2_6)
      (vkSsiNumAt_to_ro (fperm% h8s))
      (hCap9 s8 m8 hw8 he68 (fperm% (vkSsi_jet_slot t7 n7_8 (fperm% h8s))))
    intro s9 m9 n6_9 hw9 he9 hIn6_9 h9; have he69 := hTr he68 he9
    apply vkSsi_wp_tmp_addr (idx := 4) (by decide); apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply bMul (outPtr := t8) (st := s9) hMul (fperm% h9) (hExtN hw6 hw9 he69 hIn4_6)
      (vkSsiNumAt_to_ro (fperm% h9)) hIn6_9 (vkSsiNumAt_to_ro (fperm% h9))
      (hCap9 s9 m9 hw9 he69
        (fperm% (vkSsi_jet_slot t7 n7_8 (fperm% (vkSsi_jet_slot t6 n6_9 (fperm% h9))))))
    intro s10 m10 n8_10 hw10 he10 hIn8_10 h10; have he610 := hTr he69 he10
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide); apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply bAddI (aPtr := t8) (bPtr := t8) (st := s10) hAddSub (fperm% h10) hIn8_10 hIn8_10
      (vkSsiNumAt_to_ro (fperm% h10))
      (hCap9 s10 m10 hw10 he610 (fperm% (vkSsi_jet_slot t8 n8_10 (fperm%
        (vkSsi_jet_slot t7 n7_8 (fperm% (vkSsi_jet_slot t6 n6_9 (fperm% h10))))))))
    intro s11 m11 n8_11 hw11 he11 hIn8_11 h11; have he611 := hTr he610 he11
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
    apply bAddI (aPtr := t7) (bPtr := t8) (st := s11) hAddSub (fperm% h11)
      (hExtN hw8 hw11 (hTr he9 (hTr he10 he11)) hIn7_8) hIn8_11
      (vkSsiNumAt_to_ro (fperm% h11))
      (hCap9 s11 m11 hw11 he611 (fperm% (vkSsi_jet_slot t8 n8_11 (fperm%
        (vkSsi_jet_slot t7 n7_8 (fperm% (vkSsi_jet_slot t6 n6_9 (fperm% h11))))))))
    intro s12 m12 n7_12 hw12 he12 hIn7_12 h12; have he612 := hTr he611 he12
    have h12s := vkSsi_jet_slot t6 n6_9 (fperm% h12)
    apply vkSsi_wp_tmp_addr (idx := 1) (by decide); apply vkSsi_wp_tmp_addr (idx := 1) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply bMul (outPtr := t6) (st := s12) hMul (fperm% h12s) (hExtN hw6 hw12 he612 hIn1_6)
      (vkSsiNumAt_to_ro (fperm% h12s)) (hExtN hw6 hw12 he612 hIn1_6)
      (vkSsiNumAt_to_ro (fperm% h12s))
      (hCap9 s12 m12 hw12 he612
        (fperm% (vkSsi_jet_slot t8 n8_11 (fperm% (vkSsi_jet_slot t7 n7_12 (fperm% h12s))))))
    intro s13 m13 n6_13 hw13 he13 hIn6_13 h13; have he613 := hTr he612 he13
    have h13s := vkSsi_jet_slot t8 n8_11 (fperm% h13)
    apply vkSsi_wp_tmp_addr (idx := 5) (by decide); apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply bMul (outPtr := t8) (st := s13) hMul (fperm% h13s) (hExtN hw6 hw13 he613 hIn5)
      (vkSsiNumAt_to_ro (fperm% h13s)) hIn6_13 (vkSsiNumAt_to_ro (fperm% h13s))
      (hCap9 s13 m13 hw13 he613
        (fperm% (vkSsi_jet_slot t7 n7_12 (fperm% (vkSsi_jet_slot t6 n6_13 (fperm% h13s))))))
    intro s14 m14 n8_14 hw14 he14 hIn8_14 h14; have he614 := hTr he613 he14
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
    apply bAddI (aPtr := t7) (bPtr := t8) (st := s14) hAddSub (fperm% h14)
      (hExtN hw12 hw14 (hTr he13 he14) hIn7_12) hIn8_14
      (vkSsiNumAt_to_ro (fperm% h14))
      (hCap9 s14 m14 hw14 he614 (fperm% (vkSsi_jet_slot t8 n8_14 (fperm%
        (vkSsi_jet_slot t7 n7_12 (fperm% (vkSsi_jet_slot t6 n6_13 (fperm% h14))))))))
    intro s15 m15 n7_15 hw15 he15 hIn7_15 h15; have he615 := hTr he614 he15
    have hIn1_15 := hExtN hw6 hw15 he615 hIn1_6
    have hIn2_15 := hExtN hw6 hw15 he615 hIn2_6
    have hRo1 := vkSsiNumAt_to_ro (fperm% h15 : (VkSsiNumAt t1 n1 ⋆ _) m15)
    have hRo2 := vkSsiNumAt_to_ro (fperm% h15 : (VkSsiNumAt t2 n2 ⋆ _) m15)
    have hRo7 := vkSsiNumAt_to_ro (fperm% h15 : (VkSsiNumAt t7 n7_15 ⋆ _) m15)
    apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
    · rintro _ ⟨nksBv, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
      apply vkSsi_wp_mul64
      apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
      · rintro _ ⟨fl0Bv, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
        have hDoneM15 : (VkSsiWordSlots jetPtr 8 ⋆ (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s15 ⋆
            Eq mR)) m15 := by
          have hJ7 := vkSsi_jet_join_t678 (fperm% (vkSsi_jet_slot t8 n8_14 (fperm%
            (vkSsi_jet_slot t7 n7_15 (fperm% (vkSsi_jet_slot t6 n6_13 (fperm% h15)))))))
          have hJ6 := vkSsi_jet_join6 (fperm% (vkSsi_jet_slot t5 n5 (fperm% (vkSsi_jet_slot t4 n4
            (fperm% (vkSsi_jet_slot t3 n3 (fperm% (vkSsi_jet_slot t2 n2
              (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% hJ7)))))))))))))
          exact fperm% [VkSsiArenaAt] hJ6
        apply wp_join_group (ts := [i64, i64, i64]) (P := fun _ ml => ml = m15)
        · rintro _ ⟨_, _, _, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
          apply vkSsi_wp_jet_store8 hDoneM15
          intro mFin hmFin
          exact hQ 1#64 s15 mFin (Or.inl rfl) hw15 (hTr he06 he615)
            (vkSsi_sep_eq_to_pred hRm (fperm% hmFin))
        · intro Jreg hJreg
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hFvsNe
            have hL2Pos : 1 ≤ n2.len := by
              simp only [CmpOp.evalBits, Arg.val] at hFvsNe
              have hne0 : fvsBv ≠ 0#64 := of_decide_eq_true hFvsNe
              have : n2.len ≠ 0 := fun h0 => hne0 (hfvsIff.mpr h0)
              omega
            apply vkSsi_wp_or64
            apply vkSsi_wp_tmp_addr (idx := 2) (by decide); apply vkSsi_wp_add64
            apply vkSsi_wp_load64 hRo2.2.2.2.2.2.1
            apply vkSsi_wp_tmp_addr (idx := 1) (by decide); apply vkSsi_wp_add64
            apply vkSsi_wp_load64 hRo1.2.2.2.2.2.1
            apply wp_join_group (ts := [i64]) (P := fun (mlenBv, ()) ml =>
              ml = m15 ∧ 1 ≤ mlenBv.toNat ∧ mlenBv.toNat = max n2.len n1.len)
            · rintro _ ⟨mlenBv, ⟨⟩⟩ m15 ⟨rfl, hmlPos, hmlEq'⟩; apply vkSsi_wp_blk
              apply wp_join_group (ts := [i64, i64]) (P := fun _ ml => ml = m15)
              · rintro _ ⟨vx0, vy0, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                floop_inv (inv := fun _ mlW => mlW = m15)
                  (μ := fun (vx, vy, ()) => vx.toNat + vy.toNat)
                · fjump; rfl
                rename_i vxBv vyBv ihW
                apply wp_join_group (ts := []) (P := fun () mlB =>
                    mlB = m15 ∧ (1048576 < vxBv.toNat ∨ 1048576 < vyBv.toNat))
                · rintro _ ⟨⟩ m15 ⟨rfl, hBig⟩; apply vkSsi_wp_blk
                  apply vkSsi_wp_lshr64; apply vkSsi_wp_lshr64; apply vkSsi_wp_jump
                  have hSh1 : (vxBv >>> ((1 : BitVec 64).toNat % 64)).toNat = vxBv.toNat / 2 := by
                    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                  have hSh2 : (vyBv >>> ((1 : BitVec 64).toNat % 64)).toNat = vyBv.toNat / 2 := by
                    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                  exact ihW _ m15 (by dsimp only [vals, Arg.val]; rw [hSh1, hSh2]; omega) rfl
                · intro Jbody hJbody
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro hGtX
                    simp only [CmpOp.evalBits, Arg.val] at hGtX
                    have hx := vkSsi_ult_true hGtX
                    rw [show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hx
                    apply vkSsi_wp_jump; exact hJbody () m15 ⟨rfl, Or.inl hx⟩
                  intro _
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro hGtY
                    simp only [CmpOp.evalBits, Arg.val] at hGtY
                    have hy := vkSsi_ult_true hGtY
                    rw [show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hy
                    apply vkSsi_wp_jump; exact hJbody () m15 ⟨rfl, Or.inr hy⟩
                  intro _
                  apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                  · rintro _ ⟨vx1, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                    apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                    · rintro _ ⟨vy1, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                      apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                      · rintro _ ⟨ty1, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                        apply vkSsi_wp_jump; exact hJreg _ m15 rfl
                      · intro Jty hJty
                        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                        · intro _; apply vkSsi_wp_neg64; apply vkSsi_wp_jump; exact hJty _ m15 rfl
                        intro _
                        apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                        · rintro _ ⟨ty2, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                          apply vkSsi_wp_jump; exact hJty _ m15 rfl
                        · intro Jty2 hJty2
                          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                          · intro _; apply vkSsi_wp_jump; exact hJty2 _ m15 rfl
                          · intro _; apply vkSsi_wp_jump; exact hJty2 _ m15 rfl
                    · intro Jvy hJvy
                      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                      · intro _
                        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                        · intro _; apply vkSsi_wp_jump; exact hJvy _ m15 rfl
                        · intro _; apply vkSsi_wp_jump; exact hJvy _ m15 rfl
                      · intro _; apply vkSsi_wp_jump; exact hJvy _ m15 rfl
                  · intro Jvx hJvx
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro _; apply vkSsi_wp_jump; exact hJvx _ m15 rfl
                    · intro _; apply vkSsi_wp_jump; exact hJvx _ m15 rfl
              · intro Jvx0 hJvx0
                obtain ⟨_, hAr15⟩ := vkSsiArenaLimbsAt_open
                  (fperm% h15 : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr s15 ⋆ _) m15)
                obtain ⟨hLdLim15, _, _, _⟩ :=
                  vkSsiArenaHdr_loads (fperm% hAr15 : (array64 arenaPtr _ ⋆ _) m15)
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro hMl1
                  simp only [CmpOp.evalBits, Arg.val] at hMl1
                  have hml1 : mlenBv.toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hMl1)
                  obtain ⟨_, hLdLx0⟩ := vkSsi_jet_load_limb (idx := n2.off)
                    (by have := hIn2_15.1; omega) (fperm% h15)
                  apply vkSsi_wp_load64 hLdLim15
                  apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
                  apply vkSsi_wp_load64 hRo2.2.2.2.2.1
                  apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                  dsimp only [Arg.val]
                  rw [vkSsi_jet_limb_addr_mul8
                    (by have := hIn2_15.1; have := hw15.1; have := hw15.2.1
                        unfold vkAlgMaxCount at *; omega)]
                  apply vkSsi_wp_load64 hLdLx0
                  apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                  · rintro _ ⟨vyI, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                    apply vkSsi_wp_jump; exact hJvx0 _ m15 rfl
                  · intro JvyI hJvyI
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro hLy1
                      simp only [CmpOp.evalBits, Arg.val] at hLy1
                      have hly1 : n1.len = 1 := by
                        have h := congrArg BitVec.toNat (of_decide_eq_true hLy1)
                        rwa [vkSsi_bv64_ofNat_toNat hRo1.2.1] at h
                      obtain ⟨_, hLdLy0⟩ := vkSsi_jet_load_limb (idx := n1.off)
                        (by have := hIn1_15.1; omega) (fperm% h15)
                      apply vkSsi_wp_load64 hLdLim15
                      apply vkSsi_wp_tmp_addr (idx := 1) (by decide)
                      apply vkSsi_wp_load64 hRo1.2.2.2.2.1
                      apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                      dsimp only [Arg.val]
                      rw [vkSsi_jet_limb_addr_mul8
                        (by have := hIn1_15.1; have := hw15.1; have := hw15.2.1
                            unfold vkAlgMaxCount at *; omega)]
                      apply vkSsi_wp_load64 hLdLy0
                      apply vkSsi_wp_jump; exact hJvyI _ m15 rfl
                    · intro _; apply vkSsi_wp_jump; exact hJvyI _ m15 rfl
                -- mlen >= 2 branch
                intro hMlNe1
                simp only [CmpOp.evalBits, Arg.val] at hMlNe1
                have hmlGe2 : 2 ≤ mlenBv.toNat := by
                  have hne := of_decide_eq_false hMlNe1
                  have : mlenBv.toNat ≠ 1 := fun h1 => hne (BitVec.eq_of_toNat_eq h1)
                  omega
                apply vkSsi_wp_sub64
                apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                · rintro _ ⟨hxBv, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                  apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                  · rintro _ ⟨lx0Bv, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                    apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                    · rintro _ ⟨hyBv, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                      apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
                      · rintro _ ⟨ly0Bv, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk
                        apply vkSsi_wp_shl64; apply vkSsi_wp_or64
                        apply vkSsi_wp_shl64; apply vkSsi_wp_or64
                        apply vkSsi_wp_jump; exact hJvx0 _ m15 rfl
                      · intro Jly0 hJly0
                        exact vkSsi_wp_jet_limb_ge (idx := 1) (by decide) hmlGe2 hw15 hIn1_15 hRo1
                          hLdLim15 (fperm% h15) (fun xs => hJly0 xs m15 rfl)
                    · intro Jhy hJhy
                      exact vkSsi_wp_jet_limb_eq (idx := 1) (by decide) hmlPos hw15 hIn1_15 hRo1
                        hLdLim15 (fperm% h15) (fun xs => hJhy xs m15 rfl)
                  · intro Jlx0 hJlx0
                    exact vkSsi_wp_jet_limb_ge (idx := 2) (by decide) hmlGe2 hw15 hIn2_15 hRo2
                      hLdLim15 (fperm% h15) (fun xs => hJlx0 xs m15 rfl)
                · intro Jhx hJhx
                  exact vkSsi_wp_jet_limb_eq (idx := 2) (by decide) hmlPos hw15 hIn2_15 hRo2
                    hLdLim15 (fperm% h15) (fun xs => hJhx xs m15 rfl)
            · intro Jml hJml
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro hGe
                simp only [CmpOp.evalBits, Arg.val] at hGe
                have h := BitVec.ule_iff_toNat_le.mp (of_decide_eq_true hGe)
                rw [vkSsi_bv64_ofNat_toNat hRo2.2.1, vkSsi_bv64_ofNat_toNat hRo1.2.1] at h
                apply vkSsi_wp_jump
                exact hJml _ m15 ⟨rfl,
                  by dsimp only [vals, Arg.val]; rw [vkSsi_bv64_ofNat_toNat hRo2.2.1]; omega,
                  by dsimp only [vals, Arg.val]; rw [vkSsi_bv64_ofNat_toNat hRo2.2.1]; omega⟩
              · intro hLt
                simp only [CmpOp.evalBits, Arg.val] at hLt
                have h := of_decide_eq_false hLt
                rw [vkSsi_bv64_ofNat_toNat hRo2.2.1, vkSsi_bv64_ofNat_toNat hRo1.2.1] at h
                apply vkSsi_wp_jump
                exact hJml _ m15 ⟨rfl,
                  by dsimp only [vals, Arg.val]; rw [vkSsi_bv64_ofNat_toNat hRo1.2.1]; omega,
                  by dsimp only [vals, Arg.val]; rw [vkSsi_bv64_ofNat_toNat hRo1.2.1]; omega⟩
          · intro _; apply vkSsi_wp_jump; exact hJreg _ m15 rfl
      · intro Jfl0 hJfl0
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_jump; exact hJfl0 _ m15 rfl
        · intro _; apply vkSsi_wp_jump; exact hJfl0 _ m15 rfl
    · intro Jnks hJnks
      apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_add64
      apply vkSsi_wp_load64 hRo7.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _; apply vkSsi_wp_jump; exact hJnks _ m15 rfl
      intro _
      apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = m15)
      · rintro _ ⟨v, ⟨⟩⟩ m15 rfl; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJnks _ m15 rfl
      · intro Jnks2 hJnks2
        apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_add64
        apply vkSsi_wp_load64 hRo7.2.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_jump; exact hJnks2 _ m15 rfl
        · intro _; apply vkSsi_wp_neg64; apply vkSsi_wp_jump; exact hJnks2 _ m15 rfl

#assert_std3 brep_vkssi_eval_deriv_hom_wp
#assert_std3 brep_vkssi_eval_poly2_jet_wp

end LeanQbe.T.Examples.BRep.Proofs
