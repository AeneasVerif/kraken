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
# Stage V3 Layer 2 Homogeneous Derivative WP Proof (`VKernelCurvedSsiJetDerivWp`, `1` Fn)

Proves the Tier-1 full functional WP specification for the Layer 2 exact homogeneous partial
derivative evaluator:
- `brep_vkssi_eval_deriv_hom_wp` (fn 13, internal: exact `vkSsiEvalDerivHomInt` & `CReal` identity)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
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

private theorem vkSsi_jet_ofInt_toInt {z : Int} (h : vkSsiInI64 z) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold vkSsiInI64 at h
  rw [BitVec.toInt_ofInt]
  have h1 : (2 ^ (64 - 1) : Int) = 2 ^ 63 := by decide
  have h2 : (2 ^ 64 : Int) = 2 * 2 ^ 63 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vkSsi_jet_ofNat_toInt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  have hEq : BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hEq, vkSsi_jet_ofInt_toInt ⟨by omega, by omega⟩]

private theorem vkSsi_wp_bi_from_slot {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr outPtr : BitVec 64} {vArg : Arg Val i64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hFrom : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆ F) m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      vkAlgNumVal st'.limbs res = vArg.val.toInt →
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
  obtain ⟨res, hIn, hVal, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hVal hm'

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
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs na * vkAlgNumVal st.limbs nb →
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
  obtain ⟨res, hIn, hVal, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hVal hm'

private theorem vkSsi_wp_bi_mul_inplace {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr : BitVec 64}
    {na nb : VkAlgNumModel} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumAt aPtr na ⋆ F) m)
    (hInA : VkSsiNumInArena st na) (hInB : VkSsiNumInArena st nb) (hRoB : VkSsiNumRoAt bPtr nb m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs na * vkAlgNumVal st.limbs nb →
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
      vkAlgNumVal st'.limbs res =
        (if subArg.val = 0#64 then vkAlgNumVal st.limbs na + vkAlgNumVal st.limbs nb
         else vkAlgNumVal st.limbs na - vkAlgNumVal st.limbs nb) →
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
  obtain ⟨res, hIn, hVal, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hVal hm'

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
    (_hOrd : ordBv.toNat ≤ 2) (hIdx : idxBv.toNat ≤ 13)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (vkSsiFallFact idxBv.toNat ordBv.toNat), ())) m) :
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
  apply wp_join_group (ts := [i64]) (P := fun (f1, ()) ml =>
    ml = m ∧ f1 = (if ordBv.toNat = 1 then idxBv else (1 : BitVec 64)))
  · rintro _ ⟨f1, ⟨⟩⟩ ml1 ⟨rfl, hf1⟩; apply vkSsi_wp_blk
    apply wp_join_group (ts := [i64]) (P := fun (f2, ()) ml =>
      ml = ml1 ∧ f2 = BitVec.ofNat 64 (vkSsiFallFact idxBv.toNat ordBv.toNat))
    · rintro _ ⟨f2, ⟨⟩⟩ ml2 ⟨rfl, rfl⟩; apply vkSsi_wp_blk; exact hk
    · intro J2 hJ2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hEq2
        have ho2 : ordBv.toNat = 2 := by
          simp only [CmpOp.evalBits, Arg.val] at hEq2
          have h := congrArg BitVec.toNat (of_decide_eq_true hEq2)
          rwa [show (2 : BitVec 64).toNat = 2 from rfl] at h
        apply vkSsi_wp_sub64; apply vkSsi_wp_mul64; apply vkSsi_wp_jump
        refine hJ2 _ ml1 ⟨rfl, ?_⟩
        dsimp only [Arg.val]; unfold vkSsiFallFact
        simp only [ho2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        cases hi : idxBv.toNat with
        | zero =>
          have h0 : idxBv = 0#64 := BitVec.eq_of_toNat_eq hi
          rw [h0]; decide
        | succ n =>
          have hsub : (idxBv - (1 : BitVec 64)).toNat = n := by
            rw [show (1 : BitVec 64) = 1#64 from rfl, vkSsi_bv64_sub1_toNat (by omega), hi]; omega
          have hP : (n + 1) * n ≤ 13 * 13 := Nat.mul_le_mul (by omega) (by omega)
          rw [BitVec.toNat_mul, hsub, hi, BitVec.toNat_ofNat,
            show n + 1 - 1 = n by omega, Nat.mod_eq_of_lt (by omega)]
      · intro hNe2
        have hoNe2 : ordBv.toNat ≠ 2 := fun ho2 => by
          simp only [CmpOp.evalBits, Arg.val] at hNe2
          exact of_decide_eq_false hNe2 (BitVec.eq_of_toNat_eq
            (by rw [ho2, show (2 : BitVec 64).toNat = 2 from rfl]))
        apply vkSsi_wp_jump; refine hJ2 _ ml1 ⟨rfl, ?_⟩
        rw [hf1]; unfold vkSsiFallFact
        by_cases ho1 : ordBv.toNat = 1
        · simp only [ho1, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
        · simp only [ho1, hoNe2, ↓reduceIte]; rfl
  · intro J1 hJ1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hEq1
      have ho1 : ordBv.toNat = 1 := by
        simp only [CmpOp.evalBits, Arg.val] at hEq1
        have h := congrArg BitVec.toNat (of_decide_eq_true hEq1)
        rwa [show (1 : BitVec 64).toNat = 1 from rfl] at h
      apply vkSsi_wp_jump; exact hJ1 _ m ⟨rfl, by simp [ho1]⟩
    · intro hNe1
      have hoNe1 : ordBv.toNat ≠ 1 := fun ho1 => by
        simp only [CmpOp.evalBits, Arg.val] at hNe1
        exact of_decide_eq_false hNe1 (BitVec.eq_of_toNat_eq
          (by rw [ho1, show (1 : BitVec 64).toNat = 1 from rfl]))
      apply vkSsi_wp_jump; exact hJ1 _ m ⟨rfl, by simp [hoNe1]⟩

private theorem vkSsi_wp_deriv_k_loop {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr outPtr rc0 : BitVec 64} {denIdx : Nat}
    {s5 s0 : VkAlgArenaState} {n6 n7 n8 n9 n12_0 n13 nDen : VkAlgNumModel}
    {v0 vDen : Int} {limBv : BitVec 64} {mR m0 : Mem 64}
    {kCont : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hDenIdx : denIdx < 16) (hLimLt : limBv.toNat < 2 ^ 64)
    (hRoDen : ∀ m' F, (VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆ F) m' →
      VkSsiNumRoAt (tmpPtr + BitVec.ofNat 64 (32 * denIdx)) nDen m')
    (hInDen5 : VkSsiNumInArena s5 nDen) (hValDen5 : vkAlgNumVal s5.limbs nDen = vDen)
    (hw5 : s5.Wf) (hw0 : s0.Wf) (he0 : s5.Extends s0)
    (hIn12_0 : VkSsiNumInArena s0 n12_0) (hVal12_0 : vkAlgNumVal s0.limbs n12_0 = v0)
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
      vkAlgNumVal sK.limbs n12K = v0 * vDen ^ limBv.toNat →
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
      vkAlgNumVal sK.limbs n12K = v0 * vDen ^ kBv.toNat ∧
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
  · fjump
    exact ⟨Nat.zero_le _, s0, n12_0, hw0, he0, hIn12_0,
      by rw [show (0 : BitVec 64).toNat = 0 from rfl, Int.pow_zero, Int.mul_one]; exact hVal12_0,
      hm0⟩
  rename_i mlK ihK hkLe sK n12K hwK heK hIn12K hVal12K hmK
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
    intro sK' mK' n12K' hwK' heK' hIn12K' hVal12K' hmK'
    have hk1 := vkSsi_bv64_add1_toNat (x := kBv) (by omega)
    have hValNext : vkAlgNumVal sK'.limbs n12K' = v0 * vDen ^ (kBv.toNat + 1) := by
      rw [hVal12K', hVal12K, vkSsiNumVal_extends hw5 hwK heK hInDen5, hValDen5,
        Int.pow_succ, Int.mul_assoc]
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    exact ihK (1#64, kBv + 1#64, ()) mK' (by dsimp only; omega)
      ⟨by dsimp only; omega, sK', n12K', hwK', vkSsiArenaExtends_trans heK heK',
       hIn12K', by dsimp only; rw [hk1]; exact hValNext, fperm% hmK'⟩
  · intro hKGe
    have hkEq : kBv.toNat = limBv.toNat := by
      have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hKGe); omega
    rw [hkEq] at hVal12K
    exact hDone sK mlK n12K rcK kBv hwK heK hIn12K hVal12K hmK

/-- 13. [Tier 1] `brep_vkssi_eval_deriv_hom` exact homogeneous derivative evaluator WP. -/

private theorem vkSsi_deriv_cell_meta {poly : VkAlgPoly2} {st sI1 : VkAlgArenaState}
    {cPtr : BitVec 64} {lenU lenV strideU : Nat} {grid : List VkAlgNumModel}
    {jBv iBv : BitVec 64} {mR : Mem 64}
    (hLuLe : lenU ≤ strideU) (hSuLe : strideU ≤ vkAlgMaxBivLen) (hLvLe : lenV ≤ vkAlgMaxBivLen)
    (hGLen : grid.length = vkAlgMaxBivLen * strideU)
    (hPolyEq : poly = vkSsiGridToPoly2 st.limbs lenU lenV strideU grid)
    (hGrid : ∀ (idx : Nat) (hidx : idx < grid.length),
      VkSsiNumInArena st (grid[idx]'hidx) ∧
      VkSsiNumRoAt (cPtr + BitVec.ofNat 64 (32 * idx)) (grid[idx]'hidx) mR)
    (hwf0 : st.Wf) (hwI1 : sI1.Wf) (hext : st.Extends sI1)
    (hj1 : 1 ≤ jBv.toNat) (hjLe : jBv.toNat ≤ lenV)
    (hjSub : (jBv - (1 : BitVec 64)).toNat = jBv.toNat - 1)
    (hi1 : 1 ≤ iBv.toNat) (hiLe : iBv.toNat ≤ lenU)
    (hiSub : (iBv - (1 : BitVec 64)).toNat = iBv.toNat - 1) :
    ∃ hIdxLt : (jBv.toNat - 1) * strideU + (iBv.toNat - 1) < grid.length,
      VkSsiNumInArena st (grid[(jBv.toNat - 1) * strideU + (iBv.toNat - 1)]'hIdxLt) ∧
      VkSsiNumInArena sI1 (grid[(jBv.toNat - 1) * strideU + (iBv.toNat - 1)]'hIdxLt) ∧
      vkSsiPoly2Coeff poly (jBv.toNat - 1) (iBv.toNat - 1) =
        vkAlgNumVal st.limbs (grid[(jBv.toNat - 1) * strideU + (iBv.toNat - 1)]'hIdxLt) ∧
      VkSsiNumRoAt
        (cPtr + ((jBv - (1 : BitVec 64)) * BitVec.ofNat 64 strideU +
          (iBv - (1 : BitVec 64))) * (32 : BitVec 64))
        (grid[(jBv.toNat - 1) * strideU + (iBv.toNat - 1)]'hIdxLt) mR := by
  have hIdxLt : (jBv.toNat - 1) * strideU + (iBv.toNat - 1) < grid.length := by
    rw [hGLen]; unfold vkAlgMaxBivLen at *
    have h1 : (jBv.toNat - 1) * strideU + strideU = jBv.toNat * strideU := by
      rw [← Nat.succ_mul, show (jBv.toNat - 1).succ = jBv.toNat by omega]
    have h2 : jBv.toNat * strideU ≤ 13 * strideU := Nat.mul_le_mul_right strideU (by omega)
    omega
  obtain ⟨hCellIn0, hCellRo0⟩ := hGrid _ hIdxLt
  have hCellCoeff : vkSsiPoly2Coeff poly (jBv.toNat - 1) (iBv.toNat - 1) =
      vkAlgNumVal st.limbs (grid[(jBv.toNat - 1) * strideU + (iBv.toNat - 1)]'hIdxLt) := by
    rw [hPolyEq, vkSsiGridToPoly2_coeff]
    simp only [show jBv.toNat - 1 < lenV by omega, show iBv.toNat - 1 < lenU by omega,
      and_self, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some]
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
  exact ⟨hIdxLt, hCellIn0, vkSsiNumInArena_extends hwf0 hwI1 hext hCellIn0,
    hCellCoeff, hCellAddr.symm ▸ hCellRo0⟩

private theorem vkSsi_deriv_fallfact_prod {i j ou ov : Nat}
    (hi : i ≤ 13) (hj : j ≤ 13) (hou : ou ≤ 2) (hov : ov ≤ 2) :
    (BitVec.ofNat 64 (vkSsiFallFact i ou) * BitVec.ofNat 64 (vkSsiFallFact j ov)).toInt =
      ((vkSsiFallFact i ou * vkSsiFallFact j ov : Nat) : Int) := by
  have hFFLt : ∀ k ord, k ≤ 13 → ord ≤ 2 → vkSsiFallFact k ord ≤ 156 := by
    intro k ord hk ho; unfold vkSsiFallFact
    by_cases h1 : ord = 1
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : ord = 2
      · simp only [h2, ↓reduceIte]; exact Nat.mul_le_mul hk (by omega : k - 1 ≤ 12)
      · simp only [h1, h2, ↓reduceIte]; omega
  have h1 := hFFLt i ou hi hou
  have h2 := hFFLt j ov hj hov
  have hProd : vkSsiFallFact i ou * vkSsiFallFact j ov ≤ 156 * 156 := Nat.mul_le_mul h1 h2
  have h1Lt : vkSsiFallFact i ou < 2 ^ 64 := by omega
  have h2Lt : vkSsiFallFact j ov < 2 ^ 64 := by omega
  have hProdLt : vkSsiFallFact i ou * vkSsiFallFact j ov < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hProd (by decide)
  have hMulBv : BitVec.ofNat 64 (vkSsiFallFact i ou) * BitVec.ofNat 64 (vkSsiFallFact j ov) =
      BitVec.ofNat 64 (vkSsiFallFact i ou * vkSsiFallFact j ov) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1Lt, Nat.mod_eq_of_lt h2Lt, Nat.mod_eq_of_lt hProdLt]
  rw [hMulBv, vkSsi_jet_ofNat_toInt (Nat.lt_of_le_of_lt hProd (by decide))]

private theorem vkSsi_deriv_real_bridge {poly : VkAlgPoly2} {lenU lenV ou ov : Nat}
    {pt : VkSsiPt2RatModel} (hPolyV : poly.length = lenV)
    (hPolyU : ∀ r ∈ poly, r.length = lenU)
    (hudPos : 0 < pt.uDen) (hvdPos : 0 < pt.vDen) (houLe : ou ≤ 2) (hovLe : ov ≤ 2)
    {z : Int}
    (hz : z = vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
      ou ov) :
    CReal.ofRat (z : Rat) =
      vkAlgRealPow (CReal.ofRat ((pt.uDen : Int) : Rat)) (lenU - 1) *
      vkAlgRealPow (CReal.ofRat ((pt.vDen : Int) : Rat)) (lenV - 1) *
      vkAlgEvalPoly2Real (vkSsiPoly2Partial poly ou ov)
        (CReal.ofRat (pt.uNum : Rat) / CReal.ofRat ((pt.uDen : Int) : Rat))
        (CReal.ofRat (pt.vNum : Rat) / CReal.ofRat ((pt.vDen : Int) : Rat)) := by
  rw [hz]
  exact vkSsi_evalDerivHomInt_eq_real poly lenU lenV hPolyV hPolyU
    pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int) (by omega) (by omega) ou ov houLe hovLe

private theorem vkSsi_deriv_outer_step {poly : VkAlgPoly2} {lenU lenV ou ov j : Nat}
    {un ud vn vd : Int} (hj1 : 1 ≤ j) (hjLe : j ≤ lenV)
    {v12J v13J v10I v12_O1 v14_O2 v12_O3 v13_O4 : Int}
    (hJ : (v12J, v13J) = vkSsiEvalDerivHomOuter poly lenU lenV un ud vn vd ou ov (lenV - j))
    (hI : v10I = (vkSsiEvalDerivHomRow poly lenU un ud ou ov (j - 1) (lenU - ou)).1)
    (hO1 : v12_O1 = v12J * vn) (hO2 : v14_O2 = v10I * v13J)
    (hO3 : v12_O3 = v12_O1 + v14_O2) (hO4 : v13_O4 = v13J * vd) :
    (v12_O3, v13_O4) =
      vkSsiEvalDerivHomOuter poly lenU lenV un ud vn vd ou ov (lenV - (j - 1)) := by
  have hStep : lenV - (j - 1) = (lenV - j) + 1 := by omega
  have hJIdx : lenV - 1 - (lenV - j) = j - 1 := by omega
  rw [hStep]; simp only [vkSsiEvalDerivHomOuter, hJIdx]
  have h12 : v12J = (vkSsiEvalDerivHomOuter poly lenU lenV un ud vn vd ou ov (lenV - j)).1 :=
    congrArg Prod.fst hJ
  have h13 : v13J = (vkSsiEvalDerivHomOuter poly lenU lenV un ud vn vd ou ov (lenV - j)).2 :=
    congrArg Prod.snd hJ
  apply Prod.ext
  · rw [hO3, hO1, hO2, h12, h13, hI]
  · rw [hO4, h13]

public theorem brep_vkssi_eval_deriv_hom_wp (Γ : Env)
    (hFromI64 : Γ.Has "brep_vkssi_bi_from_i64" brepVkSsiBiFromI64Spec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec) :
    ∀ xs m Q X, brepVkSsiEvalDerivHomSpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_deriv_hom.body xs m Q X := by
  dsimp [brep_vkssi_eval_deriv_hom]
  rintro ⟨arenaPtr, fPtr, ptPtr, ordUBv, ordVBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, lenU, lenV, poly, pt, st, R,
     houLe, hovLe, hudPos, hudB, hvdPos, hvdB, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆
      VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hwf0, _⟩ := vkSsiArenaLimbsAt_open
    (fperm% hmEq : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hPolyR, hPtR⟩ := hRoR mR hRm
  obtain ⟨cPtr, strideU, grid, hLuLe, hSuLe, hLvLe, hGLen, _, hPolyEq,
    hLdC, hLdLu, hLdLv, hLdSu, hGrid⟩ := hPolyR
  obtain ⟨hunI, _, hvnI, _, hLdUn, hLdUd, hLdVn, hLdVd⟩ := hPtR
  have hPolyV : poly.length = lenV := by rw [hPolyEq, vkSsiGridToPoly2_length]
  have hPolyU : ∀ r ∈ poly, r.length = lenU := fun r hr => by
    rw [hPolyEq] at hr; exact vkSsiGridToPoly2_row_length _ _ _ _ _ r hr
  have hRealEq := fun z hz => vkSsi_deriv_real_bridge hPolyV hPolyU hudPos hvdPos houLe hovLe
    (z := z) hz
  let t6 := tmpPtr + BitVec.ofNat 64 (32 * 6); let t7 := tmpPtr + BitVec.ofNat 64 (32 * 7)
  let t8 := tmpPtr + BitVec.ofNat 64 (32 * 8); let t9 := tmpPtr + BitVec.ofNat 64 (32 * 9)
  let t10 := tmpPtr + BitVec.ofNat 64 (32 * 10); let t11 := tmpPtr + BitVec.ofNat 64 (32 * 11)
  let t12 := tmpPtr + BitVec.ofNat 64 (32 * 12); let t13 := tmpPtr + BitVec.ofNat 64 (32 * 13)
  let t14 := tmpPtr + BitVec.ofNat 64 (32 * 14); let t15 := tmpPtr + BitVec.ofNat 64 (32 * 15)
  have hCapSlots : ∀ (stX : VkAlgArenaState) (mX : Mem 64), stX.Wf → st.Extends stX →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stX ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiNumSlot t6 ⋆ VkSsiNumSlot t7 ⋆ VkSsiNumSlot t8 ⋆ VkSsiNumSlot t9 ⋆
       VkSsiNumSlot t10 ⋆ VkSsiNumSlot t11 ⋆ VkSsiNumSlot t12 ⋆ VkSsiNumSlot t13 ⋆
       VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15 ⋆ Eq mR) mX → Q (5#64, ()) mX := by
    intro stX mX hwfX hextX hmX
    have hJ := vkSsi_jet_join10 (fperm% hmX)
    exact hQ 5#64 stX mX (Or.inr rfl) hwfX hextX (fun hc => by cases hc)
      (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hJ))
  have hTr := @vkSsiArenaExtends_trans; have hExtN := @vkSsiNumInArena_extends
  let bFrom := @vkSsi_wp_bi_from_slot Γ Q X arenaPtr limbsPtr tmpPtr
  let bMul := @vkSsi_wp_bi_mul_to Γ Q X arenaPtr limbsPtr tmpPtr
  let bMulI := @vkSsi_wp_bi_mul_inplace Γ Q X arenaPtr limbsPtr tmpPtr
  let bAddI := @vkSsi_wp_bi_add_inplace Γ Q X arenaPtr limbsPtr tmpPtr
  unfold Func.wp brep_vkssi_eval_deriv_hom_body
  apply vkSsi_wp_zero_num4 (fperm% hmEq); intro m1 hm1
  have hEq1 : (Eq mR ⋆ _) m1 := fperm% hm1
  have hLuTo := vkSsi_bv64_ofNat_toNat (n := lenU) (by unfold vkAlgMaxBivLen at *; omega)
  have hLvTo := vkSsi_bv64_ofNat_toNat (n := lenV) (by unfold vkAlgMaxBivLen at *; omega)
  have hEarlyOk : (lenU ≤ ordUBv.toNat ∨ lenV ≤ ordVBv.toNat) → Q (1#64, ()) m1 := fun hor =>
    hQ 1#64 st m1 (Or.inl rfl) hwf0 (vkSsiArenaExtends_refl st)
      (fun _ =>
        have h0 : vkAlgNumVal st.limbs ⟨0, 0, 0, 0⟩ =
            vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
              ordUBv.toNat ordVBv.toNat := by
          unfold vkSsiEvalDerivHomInt
          simp only [hor, ↓reduceIte, vkSsiNumVal_zero_of_len_zero st.limbs ⟨0, 0, 0, 0⟩ rfl]
        ⟨⟨0, 0, 0, 0⟩, vkSsi_jet_num_zero_inArena, h0, hRealEq _ h0,
          vkSsi_sep_eq_to_pred hRm (fperm% hm1)⟩) (fun hc => by cases hc)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq1 hLdLu)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hUle; apply vkSsi_wp_ret1; refine hEarlyOk (Or.inl ?_)
    have h := BitVec.le_def.mp (BitVec.ule_iff_le.mp (by simpa [CmpOp.evalBits] using hUle))
    rwa [hLuTo] at h
  intro hUgt
  have hOuLtU : ordUBv.toNat < lenU := by
    simp only [CmpOp.evalBits, Arg.val] at hUgt
    have h : ¬ (lenU ≤ ordUBv.toNat) := fun hle =>
      of_decide_eq_false hUgt (BitVec.le_def.mpr (by rwa [hLuTo]))
    omega
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEq1 hLdLv)
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hVle; apply vkSsi_wp_ret1; refine hEarlyOk (Or.inr ?_)
    have h := BitVec.le_def.mp (BitVec.ule_iff_le.mp (by simpa [CmpOp.evalBits] using hVle))
    rwa [hLvTo] at h
  intro hVgt
  have hOvLtV : ordVBv.toNat < lenV := by
    simp only [CmpOp.evalBits, Arg.val] at hVgt
    have h : ¬ (lenV ≤ ordVBv.toNat) := fun hle =>
      of_decide_eq_false hVgt (BitVec.le_def.mpr (by rwa [hLvTo]))
    omega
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
  intro s1 m2 n6 hw1 he1 hIn6 hVal6_1 h2
  have hVal6 : vkAlgNumVal s1.limbs n6 = pt.uNum := by
    simpa [Arg.val, vkSsi_jet_ofInt_toInt hunI] using hVal6_1
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h2) hLdUd)
  apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
  apply bFrom (outPtr := t7) (st := s1) hFromI64 (fperm% h2)
    (hCapSlots s1 m2 hw1 he1 (fperm% (vkSsi_jet_slot t6 n6 (fperm% h2))))
  intro s2 m3 n7 hw2 he2 hIn7 hVal7_2 h3; have he02 := hTr he1 he2
  have hVal7 : vkAlgNumVal s2.limbs n7 = (pt.uDen : Int) := by
    simpa [Arg.val, vkSsi_jet_ofNat_toInt hudB] using hVal7_2
  have hIn6_2 := hExtN hw1 hw2 he2 hIn6
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h3) hLdVn)
  apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
  apply bFrom (outPtr := t8) (st := s2) hFromI64 (fperm% h3)
    (hCapSlots s2 m3 hw2 he02 (fperm% (vkSsiJet_slot2 t6 t7 n6 n7 (fperm% h3))))
  intro s3 m4 n8 hw3 he3 hIn8 hVal8_3 h4; have he03 := hTr he02 he3
  have hVal8 : vkAlgNumVal s3.limbs n8 = pt.vNum := by
    simpa [Arg.val, vkSsi_jet_ofInt_toInt hvnI] using hVal8_3
  have hIn6_3 := hExtN hw2 hw3 he3 hIn6_2; have hIn7_3 := hExtN hw2 hw3 he3 hIn7
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame (fperm% h4) hLdVd)
  apply vkSsi_wp_tmp_addr (idx := 9) (by decide)
  apply bFrom (outPtr := t9) (st := s3) hFromI64 (fperm% h4) (hCapSlots s3 m4 hw3 he03
    (fperm% (vkSsi_jet_slot t8 n8 (fperm% (vkSsiJet_slot2 t6 t7 n6 n7 (fperm% h4))))))
  intro s4 m5 n9 hw4 he4 hIn9 hVal9_4 h5; have he04 := hTr he03 he4
  have hVal9 : vkAlgNumVal s4.limbs n9 = (pt.vDen : Int) := by
    simpa [Arg.val, vkSsi_jet_ofNat_toInt hvdB] using hVal9_4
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
  intro s5 m7 n13_0 hw5 he5 hIn13 hVal13_0 h7; have he05 := hTr he04 he5
  have hVal13_1 : vkAlgNumVal s5.limbs n13_0 = 1 := by
    simpa [Arg.val, show ((1 : BitVec 64)).toInt = 1 by decide] using hVal13_0
  have hIn6_5 := hExtN hw4 hw5 he5 hIn6_4; have hIn7_5 := hExtN hw4 hw5 he5 hIn7_4
  have hIn8_5 := hExtN hw4 hw5 he5 hIn8_4; have hIn9_5 := hExtN hw4 hw5 he5 hIn9
  have hV6_5 : vkAlgNumVal s5.limbs n6 = pt.uNum :=
    (vkSsiNumVal_extends hw1 hw5 (hTr he2 (hTr he3 (hTr he4 he5))) hIn6).trans hVal6
  have hV7_5 : vkAlgNumVal s5.limbs n7 = (pt.uDen : Int) :=
    (vkSsiNumVal_extends hw2 hw5 (hTr he3 (hTr he4 he5)) hIn7).trans hVal7
  have hV8_5 : vkAlgNumVal s5.limbs n8 = pt.vNum :=
    (vkSsiNumVal_extends hw3 hw5 (hTr he4 he5) hIn8).trans hVal8
  have hV9_5 : vkAlgNumVal s5.limbs n9 = (pt.vDen : Int) :=
    (vkSsiNumVal_extends hw4 hw5 he5 hIn9).trans hVal9
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% h7) hLdSu)
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% h7) hLdLv)
  let JInv (jBv : BitVec 64) (ml : Mem 64) : Prop :=
    ordVBv.toNat ≤ jBv.toNat ∧ jBv.toNat ≤ lenV ∧
    ∃ (sJ : VkAlgArenaState) (n12 n13 : VkAlgNumModel),
      sJ.Wf ∧ s5.Extends sJ ∧
      VkSsiNumInArena sJ n12 ∧ VkSsiNumInArena sJ n13 ∧
      (vkAlgNumVal sJ.limbs n12, vkAlgNumVal sJ.limbs n13) =
        vkSsiEvalDerivHomOuter poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
          ordUBv.toNat ordVBv.toNat (lenV - jBv.toNat) ∧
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
    refine ⟨by rw [hLvTo]; omega, by rw [hLvTo]; exact Nat.le_refl _,
      s5, ⟨0, 0, 0, 0⟩, n13_0, hw5, vkSsiArenaExtends_refl s5, vkSsi_jet_num_zero_inArena,
      hIn13, by rw [hLvTo, Nat.sub_self, vkSsiNumVal_zero_of_len_zero _ _ rfl, hVal13_1]; rfl,
      fperm% h7⟩
  rename_i _rcJ jBv ml ihJ hjGe hjLe sJ n12J n13J hwJ heJ hIn12J hIn13J hValJ hmJ
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hJGt
    have hjGt : ordVBv.toNat < jBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hJGt; exact vkSsi_ult_true hJGt
    have hjSub : (jBv - (1 : BitVec 64)).toNat = jBv.toNat - 1 := by
      rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; omega
    apply vkSsi_wp_sub64
    apply vkSsi_wp_deriv_factor hovLe
      (by dsimp only [Arg.val]; rw [hjSub]; unfold vkAlgMaxBivLen at *; omega)
    apply vkSsi_wp_zero_tmp_idx (idx := 10) (by decide) (fperm% hmJ); intro mJ1 hmJ1
    have hCapJ1 : Q (5#64, ()) mJ1 := hCapJ sJ mJ1 n12J n13J hwJ heJ
      (fperm% (vkSsi_jet_slot t10 ⟨0, 0, 0, 0⟩ (fperm% hmJ1)))
    apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
    apply bFrom (outPtr := t11) (st := sJ) hFromI64 (fperm% hmJ1) hCapJ1
    intro sJ1 mJ2 n11_1 hwJ1 heJ1 hIn11_1 hVal11_1 hmJ2
    have hV11_1 : vkAlgNumVal sJ1.limbs n11_1 = 1 := by
      simpa [Arg.val, show ((1 : BitVec 64)).toInt = 1 by decide] using hVal11_1
    have he5J1 := hTr heJ heJ1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% hmJ2) hLdLu)
    let IInv (iBv : BitVec 64) (mlI : Mem 64) : Prop :=
      ordUBv.toNat ≤ iBv.toNat ∧ iBv.toNat ≤ lenU ∧
      ∃ (sI : VkAlgArenaState) (n10 n11 : VkAlgNumModel),
        sI.Wf ∧ sJ1.Extends sI ∧
        VkSsiNumInArena sI n10 ∧ VkSsiNumInArena sI n11 ∧
        (vkAlgNumVal sI.limbs n10, vkAlgNumVal sI.limbs n11) =
          vkSsiEvalDerivHomRow poly lenU pt.uNum (pt.uDen : Int) ordUBv.toNat ordVBv.toNat
            (jBv.toNat - 1) (lenU - iBv.toNat) ∧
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
      refine ⟨by rw [hLuTo]; omega, by rw [hLuTo]; exact Nat.le_refl _,
        sJ1, ⟨0, 0, 0, 0⟩, n11_1, hwJ1, vkSsiArenaExtends_refl sJ1,
        vkSsi_jet_num_zero_inArena, hIn11_1,
        by rw [hLuTo, Nat.sub_self, vkSsiNumVal_zero_of_len_zero _ _ rfl, hV11_1]; rfl,
        fperm% hmJ2⟩
    rename_i _rcI iBv mlI ihI hiGe hiLe sI n10I n11I hwI heI hIn10I hIn11I hValI hmI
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
      intro sI1 mI1 n10_2 hwI1 heI1 hIn10_2 hVal10_2 hmI1; have heJI1 := hTr heI heI1
      obtain ⟨hIdxLt, hCellIn0, hCellIn, hCellCoeff, hCellRo⟩ := vkSsi_deriv_cell_meta
        hLuLe hSuLe hLvLe hGLen hPolyEq hGrid hwf0 hwI1 (hTr he05 (hTr he5J1 heJI1))
        (by omega) hjLe hjSub (by omega) hiLe hiSub
      have hRowStepEq : lenU - (iBv.toNat - 1) = (lenU - iBv.toNat) + 1 := by omega
      have hRowIdxEq : lenU - 1 - (lenU - iBv.toNat) = iBv.toNat - 1 := by omega
      have hV10_I := congrArg Prod.fst hValI; have hV11_I := congrArg Prod.snd hValI
      dsimp only at hV10_I hV11_I
      have hV10_2 : vkAlgNumVal sI1.limbs n10_2 =
          (vkSsiEvalDerivHomRow poly lenU pt.uNum (pt.uDen : Int) ordUBv.toNat ordVBv.toNat
            (jBv.toNat - 1) (lenU - iBv.toNat)).1 * pt.uNum := by
        rw [hVal10_2, hV10_I, vkSsiNumVal_extends hw5 hwI he5I hIn6_5, hV6_5]
      apply wp_join_group (ts := [i64]) (P := fun _ mAfterIf =>
        ∃ (sA : VkAlgArenaState) (n10A : VkAlgNumModel),
          sA.Wf ∧ sI1.Extends sA ∧ VkSsiNumInArena sA n10A ∧
          vkAlgNumVal sA.limbs n10A =
            (vkSsiEvalDerivHomRow poly lenU pt.uNum (pt.uDen : Int) ordUBv.toNat ordVBv.toNat
              (jBv.toNat - 1) (lenU - (iBv.toNat - 1))).1 ∧
          (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sA ⋆ VkSsiNumSlot outPtr ⋆
           VkSsiJetPt69 tmpPtr n6 n7 n8 n9 mR ⋆
           VkSsiNumAt t10 n10A ⋆ VkSsiNumAt t11 n11I ⋆ VkSsiNumAt t12 n12J ⋆
           VkSsiNumAt t13 n13J ⋆ VkSsiNumSlot t14 ⋆ VkSsiNumSlot t15) mAfterIf)
      · rintro _ ⟨_rcA, ⟨⟩⟩ mA ⟨sA, n10A, hwA, heA, hIn10A, hVal10A, hmA⟩
        apply vkSsi_wp_blk; have heJIA := hTr heJI1 heA
        apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
        apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
        apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
        apply bMulI (aPtr := t11) (bPtr := t7) (st := sA) hMul (fperm% hmA)
          (hExtN hwI hwA (hTr heI1 heA) hIn11I)
          (hExtN hw5 hwA (hTr he5J1 heJIA) hIn7_5)
          (vkSsiJetPt69_ro7 (fperm% hmA)) (hCapI sA mA n10A n11I hwA heJIA hmA)
        intro sI2 mI2 n11_2 hwI2 heI2 hIn11_2 hVal11_2 hmI2; apply vkSsi_wp_jump
        have hPairNext : (vkAlgNumVal sI2.limbs n10A, vkAlgNumVal sI2.limbs n11_2) =
            vkSsiEvalDerivHomRow poly lenU pt.uNum (pt.uDen : Int) ordUBv.toNat ordVBv.toNat
              (jBv.toNat - 1) (lenU - (iBv.toNat - 1)) := by
          apply Prod.ext
          · rw [vkSsiNumVal_extends hwA hwI2 heI2 hIn10A, hVal10A]
          · rw [hVal11_2, vkSsiNumVal_extends hwI hwA (hTr heI1 heA) hIn11I, hV11_I,
              vkSsiNumVal_extends hw5 hwA (hTr he5J1 heJIA) hIn7_5, hV7_5, hRowStepEq]
            rfl
        exact ihI (1#64, iBv - (1 : BitVec 64), ()) mI2 (by dsimp only; omega)
          ⟨by dsimp only; omega, by dsimp only; omega, sI2, n10A, n11_2, hwI2, hTr heJIA heI2,
           hExtN hwA hwI2 heI2 hIn10A, hIn11_2, by dsimp only; rw [hiSub]; exact hPairNext,
           fperm% hmI2⟩
      · intro Jif hJif
        apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% hmI1) hLdC)
        apply vkSsi_wp_mul64; apply vkSsi_wp_add64; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
        apply vkSsi_wp_add64
        apply vkSsi_wp_load64 (vkSsiJetPt69_load (fperm% hmI1) hCellRo.2.2.2.2.2.1)
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _
          apply vkSsi_wp_deriv_factor houLe
            (by dsimp only [Arg.val]; rw [hiSub]; unfold vkAlgMaxBivLen at *; omega)
          apply vkSsi_wp_mul64; apply vkSsi_wp_tmp_addr (idx := 15) (by decide)
          apply bFrom (outPtr := t15) (st := sI1) hFromI64 (fperm% hmI1)
            (hCapI sI1 mI1 n10_2 n11I hwI1 heJI1 (fperm% hmI1))
          intro sB1 mB1 n15 hwB1 heB1 hIn15 hVal15 hmB1
          have hV15 : vkAlgNumVal sB1.limbs n15 =
              ((vkSsiFallFact (iBv.toNat - 1) ordUBv.toNat *
                vkSsiFallFact (jBv.toNat - 1) ordVBv.toNat : Nat) : Int) := by
            dsimp only [Arg.val] at hVal15; rw [hVal15, hiSub, hjSub]
            exact vkSsi_deriv_fallfact_prod (by unfold vkAlgMaxBivLen at *; omega)
              (by unfold vkAlgMaxBivLen at *; omega) houLe hovLe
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
          intro sB2 mB2 n14_1 hwB2 heB2 hIn14_1 hVal14_1 hmB2; have heB12 := hTr heB1 heB2
          have hCapB2 : Q (5#64, ()) mB2 := hCapI sB2 mB2 n10_2 n11I hwB2 (hTr heJI1 heB12)
            (fperm% (vkSsiJet_slot2 t14 t15 n14_1 n15 (fperm% hmB2)))
          apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 11) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
          apply bMulI (aPtr := t14) (bPtr := t11) (st := sB2) hMul (fperm% hmB2) hIn14_1
            (hExtN hwI hwB2 (hTr heI1 heB12) hIn11I) (vkSsiNumAt_to_ro (fperm% hmB2)) hCapB2
          intro sB3 mB3 n14_2 hwB3 heB3 hIn14_2 hVal14_2 hmB3; have heB13 := hTr heB12 heB3
          have hCapB3 : Q (5#64, ()) mB3 := hCapI sB3 mB3 n10_2 n11I hwB3 (hTr heJI1 heB13)
            (fperm% (vkSsiJet_slot2 t14 t15 n14_2 n15 (fperm% hmB3)))
          apply vkSsi_wp_tmp_addr (idx := 10) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
          apply vkSsi_wp_tmp_addr (idx := 10) (by decide)
          apply bAddI (aPtr := t10) (bPtr := t14) (st := sB3) hAddSub (fperm% hmB3)
            (hExtN hwI1 hwB3 heB13 hIn10_2) hIn14_2 (vkSsiNumAt_to_ro (fperm% hmB3)) hCapB3
          intro sB4 mB4 n10_3 hwB4 heB4 hIn10_3 hVal10_3 hmB4; apply vkSsi_wp_jump
          have hValRow1 : vkAlgNumVal sB4.limbs n10_3 =
              (vkSsiEvalDerivHomRow poly lenU pt.uNum (pt.uDen : Int) ordUBv.toNat ordVBv.toNat
                (jBv.toNat - 1) (lenU - (iBv.toNat - 1))).1 := by
            rw [hRowStepEq]; simp only [vkSsiEvalDerivHomRow, hRowIdxEq]
            dsimp only [Arg.val] at hVal10_3
            simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hVal10_3
            rw [hVal10_3, vkSsiNumVal_extends hwI1 hwB3 heB13 hIn10_2, hV10_2,
              hVal14_2, hVal14_1,
              vkSsiNumVal_extends hwf0 hwB1 (hTr he05 (hTr he5J1 (hTr heJI1 heB1))) hCellIn0,
              ← hCellCoeff, hV15,
              vkSsiNumVal_extends hwI hwB2 (hTr heI1 heB12) hIn11I, hV11_I]
          exact hJif (1#64, ()) mB4 ⟨sB4, n10_3, hwB4, hTr heB13 heB4, hIn10_3, hValRow1,
            fperm% (vkSsiJet_slot2 t14 t15 n14_2 n15 (fperm% hmB4))⟩
        · intro hLenZ
          have hc0 : vkSsiPoly2Coeff poly (jBv.toNat - 1) (iBv.toNat - 1) = 0 := by
            have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hLenZ)
            rw [vkSsi_bv64_ofNat_toNat hCellRo.2.1,
              show (0#64 : BitVec 64).toNat = 0 from rfl] at h
            rw [hCellCoeff]; exact vkSsiNumVal_zero_of_len_zero _ _ (by omega)
          have hValRow0 : vkAlgNumVal sI1.limbs n10_2 =
              (vkSsiEvalDerivHomRow poly lenU pt.uNum (pt.uDen : Int) ordUBv.toNat ordVBv.toNat
                (jBv.toNat - 1) (lenU - (iBv.toNat - 1))).1 := by
            rw [hRowStepEq]; simp only [vkSsiEvalDerivHomRow, hRowIdxEq, hc0, Int.zero_mul,
              Int.add_zero]
            exact hV10_2
          apply vkSsi_wp_jump
          exact hJif _ mI1 ⟨sI1, n10_2, hwI1, vkSsiArenaExtends_refl sI1, hIn10_2, hValRow0,
            fperm% hmI1⟩
    intro hIGe
    have hiEq : iBv.toNat = ordUBv.toNat := by
      have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hIGe); omega
    rw [hiEq] at hValI
    have he5I := hTr he5J1 heI
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide); apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply bMulI (aPtr := t12) (bPtr := t8) (st := sI) hMul (fperm% hmI)
      (hExtN hwJ hwI (hTr heJ1 heI) hIn12J)
      (hExtN hw5 hwI he5I hIn8_5) (vkSsiJetPt69_ro8 (fperm% hmI))
      (hCapI sI mlI n10I n11I hwI heI hmI)
    intro sO1 mO1 n12_O1 hwO1 heO1 hIn12_O1 hVal12_O1 hmO1; have heIO1 := hTr heI heO1
    apply vkSsi_wp_tmp_addr (idx := 10) (by decide); apply vkSsi_wp_tmp_addr (idx := 13) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
    apply bMul (outPtr := t14) (st := sO1) hMul (fperm% hmO1)
      (hExtN hwI hwO1 heO1 hIn10I) (vkSsiNumAt_to_ro (fperm% hmO1))
      (hExtN hwJ hwO1 (hTr heJ1 heIO1) hIn13J) (vkSsiNumAt_to_ro (fperm% hmO1))
      (hCapJ sO1 mO1 n12_O1 n13J hwO1 (hTr he5J1 heIO1)
        (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO1))))
    intro sO2 mO2 n14_O2 hwO2 heO2 hIn14_O2 hVal14_O2 hmO2; have heIO2 := hTr heIO1 heO2
    have hCapO2 : Q (5#64, ()) mO2 := hCapJ sO2 mO2 n12_O1 n13J hwO2 (hTr he5J1 heIO2)
      (fperm% (vkSsi_jet_slot t14 n14_O2 (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO2)))))
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide); apply vkSsi_wp_tmp_addr (idx := 14) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 12) (by decide)
    apply bAddI (aPtr := t12) (bPtr := t14) (st := sO2) hAddSub (fperm% hmO2)
      (hExtN hwO1 hwO2 heO2 hIn12_O1) hIn14_O2 (vkSsiNumAt_to_ro (fperm% hmO2)) hCapO2
    intro sO3 mO3 n12_O3 hwO3 heO3 hIn12_O3 hVal12_O3 hmO3; have heIO3 := hTr heIO2 heO3
    have hCapO3 : Q (5#64, ()) mO3 := hCapJ sO3 mO3 n12_O3 n13J hwO3 (hTr he5J1 heIO3)
      (fperm% (vkSsi_jet_slot t14 n14_O2 (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO3)))))
    apply vkSsi_wp_tmp_addr (idx := 13) (by decide); apply vkSsi_wp_tmp_addr (idx := 9) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 13) (by decide)
    apply bMulI (aPtr := t13) (bPtr := t9) (st := sO3) hMul (fperm% hmO3)
      (hExtN hwJ hwO3 (hTr heJ1 heIO3) hIn13J)
      (hExtN hw5 hwO3 (hTr he5J1 heIO3) hIn9_5) (vkSsiJetPt69_ro9 (fperm% hmO3)) hCapO3
    intro sO4 mO4 n13_O4 hwO4 heO4 hIn13_O4 hVal13_O4 hmO4; apply vkSsi_wp_jump
    have hOuterNext : (vkAlgNumVal sO4.limbs n12_O3, vkAlgNumVal sO4.limbs n13_O4) =
        vkSsiEvalDerivHomOuter poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
          ordUBv.toNat ordVBv.toNat (lenV - (jBv.toNat - 1)) := by
      dsimp only [Arg.val] at hVal12_O3
      simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hVal12_O3
      rw [vkSsiNumVal_extends hwO3 hwO4 heO4 hIn12_O3]
      exact vkSsi_deriv_outer_step (v12_O1 := vkAlgNumVal sO1.limbs n12_O1)
        (v14_O2 := vkAlgNumVal sO2.limbs n14_O2) (by omega) hjLe hValJ (congrArg Prod.fst hValI)
        (by rw [hVal12_O1, vkSsiNumVal_extends hwJ hwI (hTr heJ1 heI) hIn12J,
              vkSsiNumVal_extends hw5 hwI he5I hIn8_5, hV8_5])
        (by rw [hVal14_O2, vkSsiNumVal_extends hwI hwO1 heO1 hIn10I,
              vkSsiNumVal_extends hwJ hwO1 (hTr heJ1 heIO1) hIn13J])
        (by rw [hVal12_O3, vkSsiNumVal_extends hwO1 hwO2 heO2 hIn12_O1])
        (by rw [hVal13_O4, vkSsiNumVal_extends hwJ hwO3 (hTr heJ1 heIO3) hIn13J,
              vkSsiNumVal_extends hw5 hwO3 (hTr he5J1 heIO3) hIn9_5, hV9_5])
    exact ihJ (1#64, jBv - (1 : BitVec 64), ()) mO4 (by dsimp only; omega)
      ⟨by dsimp only; omega, by dsimp only; omega, sO4, n12_O3, n13_O4, hwO4,
       hTr he5J1 (hTr heIO3 heO4), hExtN hwO3 hwO4 heO4 hIn12_O3, hIn13_O4,
       by dsimp only; rw [hjSub]; exact hOuterNext,
       fperm% (vkSsi_jet_slot t14 n14_O2 (fperm% (vkSsiJet_slot2 t10 t11 n10I n11I (fperm% hmO4))))⟩
  intro hJGe; dsimp only
  have hjEq : jBv.toNat = ordVBv.toNat := by
    have h := vkSsi_ult_false (by simpa [CmpOp.evalBits] using hJGe); omega
  rw [hjEq] at hValJ
  apply vkSsi_wp_deriv_k_loop (denIdx := 7) (nDen := n7) (vDen := (pt.uDen : Int))
    (limBv := ordUBv) hMul (by decide) (by omega)
    (fun _ _ hm => vkSsiJetPt69_ro7 hm) hIn7_5 hV7_5 hw5 hwJ heJ hIn12J (congrArg Prod.fst hValJ)
    hmJ (fun sX mX n12X => hCapJ sX mX n12X n13J)
  intro sKu mKu n12Ku _rcKu _kuBv hwKu heKu hIn12Ku hValKu hmKu; dsimp only
  apply vkSsi_wp_deriv_k_loop (denIdx := 9) (nDen := n9) (vDen := (pt.vDen : Int))
    (limBv := ordVBv) hMul (by decide) (by omega)
    (fun _ _ hm => vkSsiJetPt69_ro9 hm) hIn9_5 hV9_5 hw5 hwKu heKu hIn12Ku hValKu
    hmKu (fun sX mX n12X => hCapJ sX mX n12X n13J)
  intro sKv mKv n12Kv _rcKv _kvBv hwKv heKv hIn12Kv hValKv hmKv
  apply vkSsi_wp_copy_t12_out (tmpPtr := tmpPtr) (outPtr := outPtr) (n := n12Kv) (fperm% hmKv)
  intro mFin hmFin
  have hCl := vkSsiJetPt69_close10 (fperm% hmFin)
  have hFinalVal : vkAlgNumVal sKv.limbs ⟨n12Kv.off, n12Kv.len, n12Kv.neg, 0⟩ =
      vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
        ordUBv.toNat ordVBv.toNat := by
    unfold vkSsiEvalDerivHomInt
    simp only [show ¬ (lenU ≤ ordUBv.toNat ∨ lenV ≤ ordVBv.toNat) by omega, ↓reduceIte]
    exact hValKv
  exact hQ 1#64 sKv mFin (Or.inl rfl) hwKv (hTr he05 heKv)
    (fun _ => ⟨⟨n12Kv.off, n12Kv.len, n12Kv.neg, 0⟩, hIn12Kv, hFinalVal, hRealEq _ hFinalVal,
      vkSsi_sep_eq_to_pred hRm (fperm% hCl)⟩) (fun hc => by cases hc)


#assert_std3 brep_vkssi_eval_deriv_hom_wp

end LeanQbe.T.Examples.BRep.Proofs
