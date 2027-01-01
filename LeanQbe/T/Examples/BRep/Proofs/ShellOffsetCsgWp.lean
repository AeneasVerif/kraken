/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellOffset
public import LeanQbe.T.Examples.BRep.Spec.ShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetMath
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetSurfCsgWp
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 CSG Solid Offset WP Proofs (`10`–`11`) for `NativeBRepShellOffset`
  (`BRep/Proofs/ShellOffsetCsgWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 350` lines):
10. `shoff_offset_csg_nodes_wp`
11. `shoff_offset_csg_solid_wp` (**[EXPORT 2]**)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.ShellOffset
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Helper Lemmas for CSG Node & Array Loops -/

private theorem shoff_csgNode_restore {nPtr : BitVec 64} {outNodes : List VkabCsgNodeModel}
    {j nCap : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    (hjLe : j ≤ outNodes.length) (hCap : outNodes.length ≤ nCap)
    (hMem : ((ShoffArrayAt 64 ShoffCsgNodeAt nPtr (outNodes.take j) ⋆
              ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * j)) (nCap - j)) ⋆ R) ml) :
    (ShoffArraySlots 8 nPtr nCap ⋆ R) ml := by
  have hLen : (outNodes.take j).length = j := by rw [List.length_take]; omega
  have h1 : ((ShoffArraySlots 8 nPtr j ⋆
              ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * j)) (nCap - j)) ⋆ R) ml :=
    shoff_sep_weaken_l hMem fun _ h0 =>
      shoff_sep_weaken_l h0 fun _ hA => by rw [← hLen]; exact shoff_arrayAt_to_csgNodeSlots hA
  have hSp := shoff_arraySlots_split 8 nPtr j (nCap - j)
  have hEq : j + (nCap - j) = nCap := by omega
  rw [hEq, show 8 * 8 = 64 from rfl] at hSp
  exact shoff_sep_weaken_l h1 fun _ h0 => by rwa [hSp]

private theorem shoff_surfs_restore {sPtr : BitVec 64} {outSurfs : List VkabSurfModel}
    {i sCap : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    (hiLe : i ≤ outSurfs.length) (hCap : outSurfs.length ≤ sCap)
    (hMem : ((ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
              ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i)) (sCap - i)) ⋆ R) ml) :
    (ShoffSurfSlots sPtr sCap ⋆ R) ml := by
  have hLen : (outSurfs.take i).length = i := by rw [List.length_take]; omega
  have h1 : ((ShoffSurfSlots sPtr i ⋆
              ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i)) (sCap - i)) ⋆ R) ml :=
    shoff_sep_weaken_l hMem fun _ h0 =>
      shoff_sep_weaken_l h0 fun _ hA => by rw [← hLen]; exact shoff_arrayAt_to_surfSlots hA
  have hSp := shoff_surfSlots_split sPtr i (sCap - i)
  have hEq : i + (sCap - i) = sCap := by omega
  rw [hEq] at hSp
  exact shoff_sep_weaken_l h1 fun _ h0 => by rwa [hSp]

private theorem shoff_list_take_succ {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
          congr 1; exact ih i (by omega)

private theorem shoff_store_csgNode_step
    {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {p : BitVec 64} {nd : VkabCsgNodeModel} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hMem : (ShoffWord64Slots p 8 ⋆ R) ml)
    (hRng : nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧
            nd.hasSlab < 2 ^ 64 ∧ vkabInI64 nd.zLo ∧ vkabInI64 nd.zHi)
    (hk : ∀ m', (ShoffCsgNodeAt p nd ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nd.op)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 8#64, ()) } fun ⟨a, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nd.leftIdx)) (Arg.var a) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 16#64, ()) } fun ⟨a, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nd.rightIdx)) (Arg.var a) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 24#64, ()) } fun ⟨a, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nd.hasSlab)) (Arg.var a) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 32#64, ()) } fun ⟨a, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 nd.zLo)) (Arg.var a) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 40#64, ()) } fun ⟨a, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 nd.zHi)) (Arg.var a) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 48#64, ()) } fun ⟨a, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var a) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 56#64, ()) } fun ⟨a, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var a) k) ml := by
  rw [shoff_word64Slots_8_eq] at hMem
  have hm0 : ((fun mx => ∃ w : BitVec 64, cell64 p w mx) ⋆
      ((fun mx => ∃ w : BitVec 64, cell64 (p + 8#64) w mx) ⋆
       ((fun mx => ∃ w : BitVec 64, cell64 (p + 16#64) w mx) ⋆
        ((fun mx => ∃ w : BitVec 64, cell64 (p + 24#64) w mx) ⋆
         ((fun mx => ∃ w : BitVec 64, cell64 (p + 32#64) w mx) ⋆
          ((fun mx => ∃ w : BitVec 64, cell64 (p + 40#64) w mx) ⋆
           ((fun mx => ∃ w : BitVec 64, cell64 (p + 48#64) w mx) ⋆
            ((fun mx => ∃ w : BitVec 64, cell64 (p + 56#64) w mx) ⋆ R)))))))) ml := by fperm hMem
  have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (a + b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
  apply shoff_wp_store64_slot hm0; intro m1 hm1; apply hAdd
  apply shoff_wp_store64_step hm1; intro m2 hm2; apply hAdd
  apply shoff_wp_store64_step hm2; intro m3 hm3; apply hAdd
  apply shoff_wp_store64_step hm3; intro m4 hm4; apply hAdd
  apply shoff_wp_store64_step hm4; intro m5 hm5; apply hAdd
  apply shoff_wp_store64_step hm5; intro m6 hm6; apply hAdd
  obtain ⟨w6, hw6⟩ := shoff_sep_ex_l (shoff_sep_peel hm6)
  obtain ⟨st6, hm7'⟩ := store_cell64 0#64 hw6
  refine ⟨st6, ?_⟩
  have hm7 : ((((((((cell64 p (BitVec.ofNat 64 nd.op) ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 nd.leftIdx)) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 nd.rightIdx)) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 nd.hasSlab)) ⋆
      cell64 (p + 32#64) (BitVec.ofInt 64 nd.zLo)) ⋆
      cell64 (p + 40#64) (BitVec.ofInt 64 nd.zHi)) ⋆
      cell64 (p + 48#64) 0#64) ⋆
      ((fun mx => ∃ w : BitVec 64, cell64 (p + 56#64) w mx) ⋆ R)))
      (storeMem m6 i64 (p + 48#64) 0#64) := by
    fperm hm7'
  apply hAdd
  obtain ⟨w7, hw7⟩ := shoff_sep_ex_l (shoff_sep_peel hm7)
  obtain ⟨st7, hm8'⟩ := store_cell64 0#64 hw7
  refine ⟨st7, hk _ ?_⟩
  have hFin : (ShoffCsgNodeAt p nd ⋆ R)
      (storeMem (storeMem m6 i64 (p + 48#64) 0#64) i64 (p + 56#64) 0#64) :=
    shoff_sep_weaken_l (by fperm hm8') fun _ hC =>
      ⟨hRng.1, hRng.2.1, hRng.2.2.1, hRng.2.2.2.1, hRng.2.2.2.2.1, hRng.2.2.2.2.2, hC⟩
  exact hFin

private theorem shoff_mod_mid_add (a b c n : Nat) :
    (a + b % n + c) % n = (a + b + c) % n := by
  rw [Nat.add_mod (a + b % n), Nat.add_mod a (b % n), Nat.mod_mod,
      ← Nat.add_mod a b, ← Nat.add_mod]

private theorem shoff_mod3 (a b c n : Nat) :
    ((a % n + b % n) % n + c % n) % n = (a + b + c) % n := by
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod (a % n + b % n), Nat.add_mod (a % n),
      Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod a b, ← Nat.add_mod]

private theorem shoff_slab_sub_toNat (z e cxO cxI wx cyO cyI wy czO czI wz : BitVec 64) :
    (z - e - ((cxO - cxI) * wx + (cyO - cyI) * wy + (czO - czI) * wz) +
      281474976710656#64).toNat =
    (2 ^ 64 - ((2 ^ 64 - cxI.toNat + cxO.toNat) % 2 ^ 64 * wx.toNat +
       (2 ^ 64 - cyI.toNat + cyO.toNat) % 2 ^ 64 * wy.toNat +
       (2 ^ 64 - czI.toNat + czO.toNat) % 2 ^ 64 * wz.toNat) % 2 ^ 64 +
     (2 ^ 64 - e.toNat + z.toNat) + 281474976710656) % 2 ^ 64 := by
  have hB : (281474976710656#64 : BitVec 64).toNat = 281474976710656 := rfl
  have hS : ((cxO - cxI) * wx + (cyO - cyI) * wy + (czO - czI) * wz).toNat =
      ((2 ^ 64 - cxI.toNat + cxO.toNat) % 2 ^ 64 * wx.toNat +
       (2 ^ 64 - cyI.toNat + cyO.toNat) % 2 ^ 64 * wy.toNat +
       (2 ^ 64 - czI.toNat + czO.toNat) % 2 ^ 64 * wz.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
        BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, shoff_mod3]
  rw [BitVec.toNat_add, hB, BitVec.toNat_sub, Nat.mod_add_mod, BitVec.toNat_sub,
      shoff_mod_mid_add, hS]

private theorem shoff_slab_add_toNat (z e cxO cxI wx cyO cyI wy czO czI wz : BitVec 64) :
    (z + e - ((cxO - cxI) * wx + (cyO - cyI) * wy + (czO - czI) * wz) +
      281474976710656#64).toNat =
    (2 ^ 64 - ((2 ^ 64 - cxI.toNat + cxO.toNat) % 2 ^ 64 * wx.toNat +
       (2 ^ 64 - cyI.toNat + cyO.toNat) % 2 ^ 64 * wy.toNat +
       (2 ^ 64 - czI.toNat + czO.toNat) % 2 ^ 64 * wz.toNat) % 2 ^ 64 +
     (z.toNat + e.toNat) + 281474976710656) % 2 ^ 64 := by
  have hB : (281474976710656#64 : BitVec 64).toNat = 281474976710656 := rfl
  have hS : ((cxO - cxI) * wx + (cyO - cyI) * wy + (czO - czI) * wz).toNat =
      ((2 ^ 64 - cxI.toNat + cxO.toNat) % 2 ^ 64 * wx.toNat +
       (2 ^ 64 - cyI.toNat + cyO.toNat) % 2 ^ 64 * wy.toNat +
       (2 ^ 64 - czI.toNat + czO.toNat) % 2 ^ 64 * wz.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
        BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, shoff_mod3]
  rw [BitVec.toNat_add, hB, BitVec.toNat_sub, Nat.mod_add_mod, hS, BitVec.toNat_add,
      shoff_mod_mid_add]

private theorem shoff_jnz_eq_imm_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                   args := (Arg.var a, Arg.imm b, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) eT eF) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact hT hc
    · ftactic => exact hF hc

private theorem shoff_jnz_uge_var_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat ≤ a.toNat → wp Γ Q X eT m) (hF : a.toNat < b.toNat → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 .bool rfl,
                   args := (Arg.var a, Arg.var b, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) eT eF) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact hT (by omega)
    · ftactic => exact hF (by omega)

private theorem shoff_jnz_ugt_imm_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m) (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                   args := (Arg.var a, Arg.imm b, ()) } fun p =>
       Expr.jnz (Arg.var p.fst) eT eF) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact hT (by omega)
    · ftactic => exact hF (by omega)

/-! ## 2. CSG Node Loop WP Proof (`10`) -/

private theorem shoff_csg_slab_branch
    {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {inPtr tNum tDen outPtr sPtrIn sPtr : BitVec 64}
    {sol : VkabSolidDescModel} {j : Nat} {nd : VkabCsgNodeModel}
    {J : Cont [i64, i64]}
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec)
    (htNB : vkabInCoord tNum.toInt) (htD1 : 1 ≤ tDen.toNat) (htD2 : tDen.toNat ≤ 1024)
    (hSurfsOk : ∀ (i : Nat) (hi : i < sol.surfs.length),
      ShoffOffsetSurfOk (sol.surfs[i]'hi) tNum.toInt tDen.toNat)
    (hOp : nd.op = vkabCsgLeaf) (hNsLt : sol.surfs.length < 2 ^ 56)
    (hLiLt : nd.leftIdx < sol.surfs.length)
    (hRiLe : nd.rightIdx ≤ 1) (hHs1 : nd.hasSlab = 1)
    (hZloIn : vkabInI64 nd.zLo) (hZhiIn : vkabInI64 nd.zHi)
    (lInSurfs : loadVal ml i64 inPtr = some sPtrIn)
    (lOutSurfs : loadVal ml i64 outPtr = some sPtr)
    (hSInRo : ShoffSurfRoAt (sPtrIn + BitVec.ofNat 64 (128 * nd.leftIdx))
      (sol.surfs[nd.leftIdx]'hLiLt) ml)
    (hSOutRo : ShoffSurfRoAt (sPtr + BitVec.ofNat 64 (128 * nd.leftIdx))
      (shoffOffsetSurf (sol.surfs[nd.leftIdx]'hLiLt) tNum.toInt tDen.toNat) ml)
    (hF3 : ShoffHoldPost (¬ ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j nd →
      Q (3#64, ()) ml))
    (hJ : ∀ xs m2,
      let outNd := shoffOffsetCsgNode sol.surfs tNum.toInt tDen.toNat nd
      (ml = m2 ∧ ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j nd ∧
        xs.1 = BitVec.ofInt 64 outNd.zLo ∧ xs.2.1 = BitVec.ofInt 64 outNd.zHi) → J xs m2) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofInt 64 nd.zLo), Arg.imm 281474976710656#64, ()) }
        fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p, Arg.imm 562949953421312#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 nd.zHi), Arg.imm 281474976710656#64, ()) }
        fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p, Arg.imm 562949953421312#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sge i64 .bool rfl,
                  args := (Arg.var (BitVec.ofInt 64 nd.zLo), Arg.var (BitVec.ofInt 64 nd.zHi), ()) }
        fun ⟨p, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.load i64 (Arg.var inPtr) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.ofNat 64 nd.leftIdx), Arg.imm 128#64, ()) }
        fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var outPtr) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.ofNat 64 nd.leftIdx), Arg.imm 128#64, ()) }
        fun ⟨p_1, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p_1, ()) } fun ⟨p_1, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 8#64, ()) } fun ⟨p_2, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p_2) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var tNum, Arg.var ld, ()) } fun ⟨p_2, ⟨⟩⟩ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_2, Arg.var tDen, ()) fun ⟨p_3, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_3, Arg.var tDen, ()) } fun ⟨p_4, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p_4, Arg.var p_2, ()) } fun ⟨p_2, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_2) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.group (sig := [[i64]])
        (fun _Js =>
          Blocks.cons
            (fun ⟨p_2, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_1, Arg.imm 16#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_3) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p, Arg.imm 16#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_3) fun ld_1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var ld, Arg.var ld_1, ()) } fun ⟨p_3, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p, Arg.imm 88#64, ()) } fun ⟨p_4, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_4) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_3, Arg.var ld, ()) } fun ⟨p_3, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_1, Arg.imm 24#64, ()) } fun ⟨p_4, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_4) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p, Arg.imm 24#64, ()) } fun ⟨p_4, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_4) fun ld_1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var ld, Arg.var ld_1, ()) } fun ⟨p_4, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p, Arg.imm 96#64, ()) } fun ⟨p_5, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_5) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_4, Arg.var ld, ()) } fun ⟨p_4, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_3, Arg.var p_4, ()) } fun ⟨p_3, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_1, Arg.imm 32#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_1) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p, Arg.imm 32#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p_1) fun ld_1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var ld, Arg.var ld_1, ()) } fun ⟨p_1, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p, Arg.imm 104#64, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.load i64 (Arg.var p) fun ld =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_1, Arg.var ld, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_3, Arg.var p, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var (BitVec.ofInt 64 nd.zLo), Arg.var p_2, ()) }
                fun ⟨p_1, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var p_1, Arg.var p, ()) } fun ⟨p_1, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (BitVec.ofInt 64 nd.zHi), Arg.var p_2, ()) }
                fun ⟨p_2, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var p_2, Arg.var p, ()) } fun ⟨p, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_1, Arg.imm 281474976710656#64, ()) } fun ⟨p_2, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                          args := (Arg.var p_2, Arg.imm 562949953421312#64, ()) } fun ⟨p_2, ⟨⟩⟩ =>
              Expr.jnz (Arg.var p_2) (Expr.ret (Arg.imm 3#64, ())) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p, Arg.imm 281474976710656#64, ()) } fun ⟨p_2, ⟨⟩⟩ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                          args := (Arg.var p_2, Arg.imm 562949953421312#64, ()) } fun ⟨p_2, ⟨⟩⟩ =>
              Expr.jnz (Arg.var p_2) (Expr.ret (Arg.imm 3#64, ())) <|
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sge i64 .bool rfl,
                          args := (Arg.var p_1, Arg.var p, ()) } fun ⟨p_2, ⟨⟩⟩ =>
              Expr.jnz (Arg.var p_2) (Expr.ret (Arg.imm 3#64, ())) <|
              Expr.jump J (Arg.var p_1, Arg.var p, ()))
            Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 nd.rightIdx), Arg.imm 0#64, ()) }
            fun ⟨p, ⟨⟩⟩ =>
          Expr.jnz (Arg.var p) (Expr.jump Js.1 (Arg.var p_3, ())) <|
          Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.imm 0#64, Arg.var p_3, ()) } fun ⟨p, ⟨⟩⟩ =>
          Expr.jump Js.1 (Arg.var p, ()))) ml := by
  let sIn := sol.surfs[nd.leftIdx]'hLiLt
  let sOut := shoffOffsetSurf sIn tNum.toInt tDen.toNat
  have hGetD : sol.surfs.getD nd.leftIdx default = sIn := by
    simp only [List.getD, List.getElem?_eq_getElem hLiLt, Option.getD_some, sIn]
  have hSInOk := hSurfsOk nd.leftIdx hLiLt
  have hSInV := hSInOk.1
  have hSOutV := shoff_offset_surf_valid hSInOk
  have hScLe : sIn.frameScale ≤ 1024 := hSInV.2.2.2.1
  have hScPos : 1 ≤ sIn.frameScale := hSInV.2.2.1
  have hLi128 : BitVec.ofNat 64 nd.leftIdx * 128#64 = BitVec.ofNat 64 (128 * nd.leftIdx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
        show (128#64 : BitVec 64).toNat = 128 from rfl, Nat.mul_comm, BitVec.toNat_ofNat]
  have htNEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
  have htDEq : BitVec.ofNat 64 tDen.toNat = tDen := BitVec.eq_of_toNat_eq (by simp)
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hF3.val fun h =>
          shoff_bv64_shift_fail hZloIn (B := 281474976710656) (by decide) hc
            (by have h0 := (h.2 hOp hHs1).1; unfold shoffInSlab shoffSlabBound at h0; exact h0)
    · ftactic =>
        exact hF3.val fun h =>
          shoff_bv64_shift_fail hZhiIn (B := 281474976710656) (by decide) hc
            (by have h0 := (h.2 hOp hHs1).2.1; unfold shoffInSlab shoffSlabBound at h0; exact h0)
    · ftactic =>
        rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hZloIn,
            shoff_bv64_ofInt_toInt hZhiIn] at hc
        have hGe : nd.zHi ≤ nd.zLo := by simpa using hc
        exact hF3.val fun h => by
          have hV := h.1; unfold VkabCsgNodeValid at hV; rw [ite_eq_left hOp] at hV
          have := (hV.2.2.2 hHs1).2.2; omega
    ftactic =>
      rename_i bzLo bzHi
      have hZloOk : shoffInSlab nd.zLo :=
        shoff_bv64_shift_ok hZloIn (B := 281474976710656) (by decide) bzLo
      have hZhiOk : shoffInSlab nd.zHi :=
        shoff_bv64_shift_ok hZhiIn (B := 281474976710656) (by decide) bzHi
      rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hZloIn,
          shoff_bv64_ofInt_toInt hZhiIn] at hc
      have hZlt : nd.zLo < nd.zHi := by simp at hc; omega
      clear bzLo bzHi hc
      sym =>
        fsteps_nogrp; ftactic => apply shoff_wp_load64 lInSurfs
        fsteps_nogrp; ftactic => apply shoff_wp_load64 lOutSurfs
        fsteps_nogrp
        ftactic =>
          rw [hLi128]
          apply shoff_wp_load64 hSInRo.2.2.2.1
          sym =>
            fsteps_nogrp
            ftactic =>
              have hNumB : -(16384 * 1024 : Int) ≤ tNum.toInt * (sIn.frameScale : Int) ∧
                  tNum.toInt * (sIn.frameScale : Int) ≤ 16384 * 1024 :=
                shoff_in_range_prod (A := 16384) (B := 1024)
                  (by unfold vkabInCoord vkabCoordBound at htNB; exact htNB) (by omega)
              have hNumIn : vkabInI64 (tNum.toInt * (sIn.frameScale : Int)) :=
                shoff_in64_of_bound hNumB (by decide)
              have hNumBv : tNum * BitVec.ofNat 64 sIn.frameScale =
                  BitVec.ofInt 64 (tNum.toInt * (sIn.frameScale : Int)) := by
                rw [← shoff_bv64_ofInt_mul, htNEq, shoff_bv64_ofInt_ofNat]
              have hNumToInt : (tNum * BitVec.ofNat 64 sIn.frameScale).toInt =
                  tNum.toInt * (sIn.frameScale : Int) := by
                rw [hNumBv, shoff_bv64_ofInt_toInt hNumIn]
              let dtSc := shoffSDivPos (tNum.toInt * (sIn.frameScale : Int)) tDen.toNat
              have hDtB : -(16384 * 1024 : Int) ≤ dtSc ∧ dtSc ≤ 16384 * 1024 := by
                have := shoff_sdiv_pos_bound (v := tNum.toInt * (sIn.frameScale : Int))
                  (d := tDen.toNat) htD1
                omega
              have hDtMulIn : vkabInI64 (dtSc * (tDen.toNat : Int)) :=
                shoff_in64_of_bound (shoff_in_range_prod hDtB (B := 1024) (by omega)) (by decide)
              have hDtEqIff : BitVec.ofInt 64 dtSc * tDen =
                  tNum * BitVec.ofNat 64 sIn.frameScale ↔
                  dtSc * (tDen.toNat : Int) = tNum.toInt * (sIn.frameScale : Int) := by
                have hL : BitVec.ofInt 64 dtSc * tDen =
                    BitVec.ofInt 64 (dtSc * (tDen.toNat : Int)) := by
                  rw [← shoff_bv64_ofInt_mul, shoff_bv64_ofInt_ofNat, htDEq]
                rw [hL, hNumBv]
                exact shoff_bv64_ofInt_eq_iff hDtMulIn hNumIn
              apply wp_call_of_spec; apply hSdiv
              dsimp only [vals, Arg.val, shoffSDivPosSpec]
              refine ⟨by rw [hNumToInt]; omega, by rw [hNumToInt]; omega, htD1, ?_⟩
              rw [hNumToInt]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hNe := mt hDtEqIff.mpr hc
                    exact hF3.val fun h => by
                      have hS := h.2 hOp hHs1; rw [hGetD] at hS; exact hNe hS.2.2.1
                ftactic =>
                  have hDtEq := hDtEqIff.mp hc; clear hc
                  let effDt := if nd.rightIdx = 0 then dtSc else -dtSc
                  apply wp_join_group (ts := [i64])
                    (P := fun (v, ()) m2 => m2 = ml ∧ v = BitVec.ofInt 64 effDt)
                  · rintro _J1 ⟨v, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                    have hShiftB : -(3 * 32768 * 1024 : Int) ≤
                        ((sOut.cx - sIn.cx) * sIn.wx + (sOut.cy - sIn.cy) * sIn.wy +
                         (sOut.cz - sIn.cz) * sIn.wz) ∧
                        ((sOut.cx - sIn.cx) * sIn.wx + (sOut.cy - sIn.cy) * sIn.wy +
                         (sOut.cz - sIn.cz) * sIn.wz) ≤ 3 * 32768 * 1024 := by
                      have hInV' := hSInV; unfold VkabSurfValid at hInV'
                      have hOutV' := hSOutV; unfold VkabSurfValid at hOutV'
                      rcases hInV' with ⟨_, _, _, _, hcxI, hcyI, hczI, _, _, _, _, _, _,
                        hwxI, hwyI, hwzI, _⟩
                      rcases hOutV' with ⟨_, _, _, _, hcxO, hcyO, hczO, _⟩
                      dsimp only [vkabInCoord, vkabCoordBound, vkabInFrame,
                        vkabFrameScaleMaxI] at hcxI hcyI hczI hcxO hcyO hczO hwxI hwyI hwzI
                      have h1 := shoff_in_range_prod (a := sOut.cx - sIn.cx) (b := sIn.wx)
                        (A := 32768) (B := 1024) (by dsimp only [sIn, sOut]; omega) hwxI
                      have h2 := shoff_in_range_prod (a := sOut.cy - sIn.cy) (b := sIn.wy)
                        (A := 32768) (B := 1024) (by dsimp only [sIn, sOut]; omega) hwyI
                      have h3 := shoff_in_range_prod (a := sOut.cz - sIn.cz) (b := sIn.wz)
                        (A := 32768) (B := 1024) (by dsimp only [sIn, sOut]; omega) hwzI
                      dsimp only [sIn, sOut] at h1 h2 h3 ⊢; omega
                    let shiftLz := (sOut.cx - sIn.cx) * sIn.wx +
                      (sOut.cy - sIn.cy) * sIn.wy + (sOut.cz - sIn.cz) * sIn.wz
                    let newLo := nd.zLo - effDt - shiftLz
                    let newHi := nd.zHi + effDt - shiftLz
                    have hEffB : -(16384 * 1024 : Int) ≤ effDt ∧ effDt ≤ 16384 * 1024 := by
                      dsimp only [effDt]; split <;> omega
                    have hLoIn : vkabInI64 newLo := by
                      unfold shoffInSlab shoffSlabBound at hZloOk
                      unfold vkabInI64; dsimp only [newLo, shiftLz]; omega
                    have hHiIn : vkabInI64 newHi := by
                      unfold shoffInSlab shoffSlabBound at hZhiOk
                      unfold vkabInI64; dsimp only [newHi, shiftLz]; omega
                    have hShiftBv :
                        (BitVec.ofInt 64 sOut.cx - BitVec.ofInt 64 sIn.cx) *
                          BitVec.ofInt 64 sIn.wx +
                        (BitVec.ofInt 64 sOut.cy - BitVec.ofInt 64 sIn.cy) *
                          BitVec.ofInt 64 sIn.wy +
                        (BitVec.ofInt 64 sOut.cz - BitVec.ofInt 64 sIn.cz) *
                          BitVec.ofInt 64 sIn.wz =
                        BitVec.ofInt 64 shiftLz := by
                      simp only [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_mul,
                        shoff_bv64_ofInt_add, shiftLz]
                    have hLoBv : BitVec.ofInt 64 nd.zLo - BitVec.ofInt 64 effDt -
                        BitVec.ofInt 64 shiftLz = BitVec.ofInt 64 newLo := by
                      simp only [shoff_bv64_ofInt_sub, newLo]
                    have hHiBv : BitVec.ofInt 64 nd.zHi + BitVec.ofInt 64 effDt -
                        BitVec.ofInt 64 shiftLz = BitVec.ofInt 64 newHi := by
                      simp only [shoff_bv64_ofInt_add, shoff_bv64_ofInt_sub, newHi]
                    have hOutLoEq :
                        (shoffOffsetCsgNode sol.surfs tNum.toInt tDen.toNat nd).zLo =
                          newLo := by
                      unfold shoffOffsetCsgNode
                      rw [ite_eq_left ⟨hOp, hHs1⟩, hGetD]
                    have hOutHiEq :
                        (shoffOffsetCsgNode sol.surfs tNum.toInt tDen.toNat nd).zHi =
                          newHi := by
                      unfold shoffOffsetCsgNode
                      rw [ite_eq_left ⟨hOp, hHs1⟩, hGetD]
                    have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]}
                        {mx : Mem 64},
                        wp Γ Q X (k' (a + b, ())) mx →
                        wp Γ Q X (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
                    have hSubV : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]}
                        {mx : Mem 64},
                        wp Γ Q X (k' (a - b, ())) mx →
                        wp Γ Q X (Expr.let_
                          { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.var a, Arg.var b, ()) } k') mx := fun h => h
                    have hAddV : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]}
                        {mx : Mem 64},
                        wp Γ Q X (k' (a + b, ())) mx →
                        wp Γ Q X (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.var b, ()) } k') mx := fun h => h
                    have hMulV : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]}
                        {mx : Mem 64},
                        wp Γ Q X (k' (a * b, ())) mx →
                        wp Γ Q X (Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var a, Arg.var b, ()) } k') mx := fun h => h
                    apply hAdd; apply shoff_wp_load64 hSOutRo.2.2.2.2.1
                    apply hAdd; apply shoff_wp_load64 hSInRo.2.2.2.2.1
                    apply hSubV; apply hAdd
                    apply shoff_wp_load64 hSInRo.2.2.2.2.2.2.2.2.2.2.2.2.2.1; apply hMulV
                    apply hAdd; apply shoff_wp_load64 hSOutRo.2.2.2.2.2.1
                    apply hAdd; apply shoff_wp_load64 hSInRo.2.2.2.2.2.1
                    apply hSubV; apply hAdd
                    apply shoff_wp_load64 hSInRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; apply hMulV
                    apply hAddV
                    apply hAdd; apply shoff_wp_load64 hSOutRo.2.2.2.2.2.2.1
                    apply hAdd; apply shoff_wp_load64 hSInRo.2.2.2.2.2.2.1
                    apply hSubV; apply hAdd
                    apply shoff_wp_load64 hSInRo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; apply hMulV
                    apply hAddV; apply hSubV; apply hSubV; apply hAddV; apply hSubV
                    rw [hShiftBv, hLoBv, hHiBv]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hF3.val fun h => by
                            have hS := h.2 hOp hHs1; dsimp only at hS; rw [hOutLoEq] at hS
                            have h0 := hS.2.2.2.1; unfold shoffInSlab shoffSlabBound at h0
                            exact shoff_bv64_shift_fail hLoIn
                              (B := 281474976710656) (by decide) hc h0
                      · ftactic =>
                          exact hF3.val fun h => by
                            have hS := h.2 hOp hHs1; dsimp only at hS; rw [hOutHiEq] at hS
                            have h0 := hS.2.2.2.2.1; unfold shoffInSlab shoffSlabBound at h0
                            exact shoff_bv64_shift_fail hHiIn
                              (B := 281474976710656) (by decide) hc h0
                      · ftactic =>
                          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hLoIn,
                              shoff_bv64_ofInt_toInt hHiIn] at hc
                          have hGe : newHi ≤ newLo := by simpa using hc
                          exact hF3.val fun h => by
                            have hS := h.2 hOp hHs1; dsimp only at hS
                            rw [hOutLoEq, hOutHiEq] at hS; omega
                      ftactic =>
                        rename_i bnLo bnHi
                        have hNLoOk : shoffInSlab newLo :=
                          shoff_bv64_shift_ok hLoIn (B := 281474976710656) (by decide) bnLo
                        have hNHiOk : shoffInSlab newHi :=
                          shoff_bv64_shift_ok hHiIn (B := 281474976710656) (by decide) bnHi
                        rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hLoIn,
                            shoff_bv64_ofInt_toInt hHiIn] at hc
                        have hNLt : newLo < newHi := by simp at hc; omega
                        have hNdOk :
                            ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j nd := by
                          refine ⟨?_, fun _ _ => ?_⟩
                          · unfold VkabCsgNodeValid; rw [ite_eq_left hOp]
                            exact ⟨hLiLt, hRiLe, by omega, fun _ => ⟨hZloIn, hZhiIn, hZlt⟩⟩
                          · dsimp only; rw [hGetD, hOutLoEq, hOutHiEq]
                            exact ⟨hZloOk, hZhiOk, hDtEq, hNLoOk, hNHiOk, hNLt⟩
                        exact ⟨rfl, hNdOk, by rw [hOutLoEq], by rw [hOutHiEq]⟩
                  · intro _J1 _hJ1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have h0 : nd.rightIdx = 0 := by
                            have := congrArg BitVec.toNat hc
                            rw [shoff_bv64_ofNat_toNat (by omega)] at this; exact this
                          refine ⟨rfl, ?_⟩; dsimp only [effDt]; rw [ite_eq_left h0]
                      ftactic =>
                        have hNe : nd.rightIdx ≠ 0 := fun h0 => hc (by
                          apply BitVec.eq_of_toNat_eq
                          rw [shoff_bv64_ofNat_toNat (by omega)]; exact h0)
                        refine ⟨rfl, ?_⟩; dsimp only [effDt]; rw [ite_eq_right hNe]
                        rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                            shoff_bv64_ofInt_sub, Int.zero_sub]

private theorem shoff_solidDesc_frame {P R : Mem 64 → Prop} {inPtr : BitVec 64}
    {sol : VkabSolidDescModel} {ml : Mem 64} (hm : (P ⋆ R) ml)
    (hRo : ∀ mR, R mR → ShoffSolidDescRoAt inPtr sol mR) : ShoffSolidDescRoAt inPtr sol ml := by
  obtain ⟨m1, m2, hu, hdj, hP, hR2⟩ := sep_iff.mp hm
  have h1 : (P ⋆ Eq m2) ml := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩
  have hEq : (Eq m2 ⋆ P) ml := by fperm h1
  obtain ⟨sI, nI, h1', h2', h3', h4', l1, l2, l3, l4, hS, hN⟩ := hRo m2 hR2
  refine ⟨sI, nI, h1', h2', h3', h4', loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, fun i hi => ?_, fun i hi => ?_⟩
  · have hSi := hS i hi
    refine ⟨hSi.1, ?_⟩
    exact shoff_frame_surf (R := Eq m2) h1 (fun _ hE => hE ▸ hSi.2)
  · rcases hN i hi with ⟨a, b, c, d, e, f, lA, lB, lC, lD, lE, lF⟩
    exact ⟨a, b, c, d, e, f, loadVal_frame hEq lA, loadVal_frame hEq lB, loadVal_frame hEq lC,
      loadVal_frame hEq lD, loadVal_frame hEq lE, loadVal_frame hEq lF⟩

private theorem shoff_csgOutHdr_frame {P R : Mem 64 → Prop} {outPtr sPtr nPtr solPtr : BitVec 64}
    {sCap nCap : Nat} {ml : Mem 64} (hm : (P ⋆ R) ml)
    (hRo : ∀ mR, R mR → ShoffCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR) :
    ShoffCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap ml := by
  obtain ⟨m1, m2, hu, hdj, hP, hR2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) ml := by
    have h1 : (P ⋆ Eq m2) ml := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hRo m2 hR2 with ⟨h1, h2, h3, h4, h5, h6, l1, l2, l3, l4, l5⟩
  exact ⟨h1, h2, h3, h4, h5, h6, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5⟩

/-- 10. `brep_shoff_offset_csg_nodes`: exact CSG node loop WP proof (including finite slabs). -/
public theorem shoff_offset_csg_nodes_wp (Γ : Env)
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec) :
    ∀ xs m Q X, shoffOffsetCsgNodesSpec xs m Q X →
      Func.wp Γ brep_shoff_offset_csg_nodes.body xs m Q X := by
  dsimp only [brep_shoff_offset_csg_nodes, shoffOffsetCsgNodesSpec]
  rintro ⟨inPtr, tNum, tDen, outPtr, ⟨⟩⟩ m Q X
    ⟨sol, sPtr, nPtr, solPtr, sCap, nCap, R, htNB, htD1, htD2, hNsPos, hNsCap,
     hNnMax, hNnCap, hSurfsOk, hMem, hRo, hQ⟩
  let outSurfs := sol.surfs.map (fun s => shoffOffsetSurf s tNum.toInt tDen.toNat)
  let outNodes := sol.nodes.map (shoffOffsetCsgNode sol.surfs tNum.toInt tDen.toNat)
  let nodesOk := ∀ (j : Nat) (hj : j < sol.nodes.length),
    ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j (sol.nodes[j]'hj)
  have hHold : ShoffHoldPost (∀ rc m',
      (rc = 1#64 ↔ nodesOk) →
      (rc = 1#64 →
        ((ShoffArrayAt 64 ShoffCsgNodeAt nPtr outNodes ⋆
          ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * sol.nodes.length))
            (nCap - sol.nodes.length)) ⋆ R) m') →
      (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffArraySlots 8 nPtr nCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hOutNodesLen : outNodes.length = sol.nodes.length := List.length_map _
  have hSolM := shoff_solidDesc_frame hMem fun mR hR => (hRo mR hR).1
  rcases hSolM with ⟨_, _, _, _, hNsLt, hNnLt, _, lNs0, _, lNn0, _, _⟩
  dsimp only [Func.wp, brep_shoff_offset_csg_nodes_body]
  sym =>
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lNs0
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lNn0
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (jBv, ()) ml =>
          ∃ (j : Nat) (hjLe : j ≤ sol.nodes.length), jBv = BitVec.ofNat 64 j ∧
          (∀ (k : Nat) (hk : k < j),
            ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat k
              (sol.nodes[k]'(Nat.lt_of_lt_of_le hk hjLe))) ∧
          ((ShoffArrayAt 64 ShoffCsgNodeAt nPtr (outNodes.take j) ⋆
            ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * j)) (nCap - j)) ⋆ R) ml)
        (μ := fun (jBv, ()) => sol.nodes.length - jBv.toNat)
      · fjump
        refine ⟨0, Nat.zero_le _, rfl, fun _ hk => by omega, ?_⟩
        simp only [List.take_zero, ShoffArrayAt, Nat.mul_zero, Nat.sub_zero]
        have h0 : nPtr + BitVec.ofNat 64 0 = nPtr := by simp
        rw [h0]; exact shoff_sep_weaken_l hMem fun _ h => by fperm h
      rename_i ml hIH j hjLe hEqJ hPrev hMemL
      subst hEqJ
      sym =>
        fsteps_nogrp
        · -- Body: `j < sol.nodes.length`
          ftactic =>
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
            have hjLt : j < sol.nodes.length := hc
            clear hc
            have hFail : ShoffHoldPost (¬ ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j
                (sol.nodes[j]'hjLt) → Q (3#64, ()) ml) :=
              ⟨fun hN => hHold.val 3#64 ml (shoff_fail3_iff fun hA => hN (hA j hjLt))
                (fun h => absurd h (by decide))
                (fun _ => ⟨rfl, shoff_csgNode_restore (by rw [hOutNodesLen]; exact hjLe)
                  (by rw [hOutNodesLen]; exact hNnCap) hMemL⟩)⟩
            have hSolL := shoff_solidDesc_frame hMemL fun mR hR => (hRo mR hR).1
            have hHdrL := shoff_csgOutHdr_frame hMemL fun mR hR => (hRo mR hR).2.1
            rcases hSolL with ⟨sPtrIn, nPtrIn, _, _, _, _, lInS, _, lInN, _, hSInAll, hNInAll⟩
            rcases hHdrL with ⟨_, _, _, _, _, _, lOutS, _, lOutN, _, _⟩
            let nd := sol.nodes[j]'hjLt
            have hNdRo := hNInAll j hjLt
            rcases hNdRo with ⟨hOpLt, hLiLt64, hRiLt64, hHsLt64, hZloIn, hZhiIn,
              lOp, lLi, lRi, lHs, lZlo, lZhi⟩
            have hj64 : BitVec.ofNat 64 j * (64 : BitVec 64) = BitVec.ofNat 64 (64 * j) :=
              shoff_bv64_mul_stride_eq (by omega) (by decide)
            sym =>
              fsteps_nogrp; ftactic => apply shoff_wp_load64 lInN
              fsteps_nogrp
              ftactic =>
                rw [hj64]; dsimp only
                apply shoff_wp_load64 lOp
                sym =>
                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lLi
                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lRi
                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lHs
                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lZlo
                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lZhi
                  fsteps_nogrp
                  ftactic =>
                    let outNd := shoffOffsetCsgNode sol.surfs tNum.toInt tDen.toNat nd
                    let Pjoin : Tup Val [i64, i64] → Mem 64 → Prop :=
                      fun (ozlo, ozhi, ()) m2 =>
                        ml = m2 ∧ ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j nd ∧
                        ozlo = BitVec.ofInt 64 outNd.zLo ∧ ozhi = BitVec.ofInt 64 outNd.zHi
                    apply wp_join_group (ts := [i64, i64]) (P := Pjoin)
                    · -- Write-back & jump to next iteration
                      rintro _J ⟨ozlo, ozhi, ⟨⟩⟩ _ ⟨rfl, hNdOk, rfl, rfl⟩
                      sym =>
                        fsteps_nogrp; ftactic => apply shoff_wp_load64 lOutN
                        fsteps_nogrp
                        ftactic =>
                          rw [hj64]; dsimp only
                          have hSplit : nCap - j = 1 + (nCap - (j + 1)) := by omega
                          have hRem : ShoffArraySlots 8
                              (nPtr + BitVec.ofNat 64 (64 * j)) (nCap - j) =
                              (ShoffWord64Slots (nPtr + BitVec.ofNat 64 (64 * j)) 8 ⋆
                               ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (j + 1)))
                                 (nCap - (j + 1))) := by
                            rw [hSplit, shoff_arraySlots_split 8 _ 1]
                            simp only [ShoffArraySlots, show 8 * 8 = 64 from rfl]
                            rw [shoff_bv64_stride_add]
                            funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
                          rw [hRem] at hMemL
                          have hOutOp : outNd.op = nd.op := by
                            dsimp only [outNd]; unfold shoffOffsetCsgNode; split <;> rfl
                          have hOutLi : outNd.leftIdx = nd.leftIdx := by
                            dsimp only [outNd]; unfold shoffOffsetCsgNode; split <;> rfl
                          have hOutRi : outNd.rightIdx = nd.rightIdx := by
                            dsimp only [outNd]; unfold shoffOffsetCsgNode; split <;> rfl
                          have hOutHs : outNd.hasSlab = nd.hasSlab := by
                            dsimp only [outNd]; unfold shoffOffsetCsgNode; split <;> rfl
                          have hOutRng : outNd.op < 2 ^ 64 ∧ outNd.leftIdx < 2 ^ 64 ∧
                              outNd.rightIdx < 2 ^ 64 ∧ outNd.hasSlab < 2 ^ 64 ∧
                              vkabInI64 outNd.zLo ∧ vkabInI64 outNd.zHi := by
                            refine ⟨by rw [hOutOp]; exact hOpLt, by rw [hOutLi]; exact hLiLt64,
                              by rw [hOutRi]; exact hRiLt64, by rw [hOutHs]; exact hHsLt64, ?_, ?_⟩
                            · dsimp only [outNd]; unfold shoffOffsetCsgNode
                              split
                              · rename_i hLH
                                have hS := hNdOk.2 hLH.1 hLH.2
                                unfold shoffOffsetCsgNode at hS
                                rw [ite_eq_left hLH] at hS
                                have hB := hS.2.2.2.1; unfold shoffInSlab shoffSlabBound at hB
                                unfold vkabInI64; omega
                              · exact hZloIn
                            · dsimp only [outNd]; unfold shoffOffsetCsgNode
                              split
                              · rename_i hLH
                                have hS := hNdOk.2 hLH.1 hLH.2
                                unfold shoffOffsetCsgNode at hS
                                rw [ite_eq_left hLH] at hS
                                have hB := hS.2.2.2.2.1; unfold shoffInSlab shoffSlabBound at hB
                                unfold vkabInI64; omega
                              · exact hZhiIn
                          rw [← hOutOp, ← hOutLi, ← hOutRi, ← hOutHs]
                          apply shoff_store_csgNode_step
                            (by fperm hMemL :
                              (ShoffWord64Slots (nPtr + BitVec.ofNat 64 (64 * j)) 8 ⋆
                              (ShoffArrayAt 64 ShoffCsgNodeAt nPtr (outNodes.take j) ⋆
                               ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * (j + 1)))
                                 (nCap - (j + 1)) ⋆ R)) ml) hOutRng
                          intro m3 hm3
                          have hNextBv : BitVec.ofNat 64 j + (1 : BitVec 64) =
                              BitVec.ofNat 64 (j + 1) := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by omega),
                                shoff_bv64_ofNat_toNat (by omega),
                                show (1 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rw [hNextBv, shoff_bv64_ofNat_toNat (by omega),
                                    shoff_bv64_ofNat_toNat (by omega)]; omega
                            ftactic =>
                              rw [hNextBv]
                              refine ⟨j + 1, by omega, rfl, fun k hk => ?_, ?_⟩
                              · by_cases hkj : k < j
                                · exact hPrev k hkj
                                · have hke : k = j := by omega
                                  subst hke; exact hNdOk
                              · have hTk : outNodes.take (j + 1) = outNodes.take j ++ [outNd] := by
                                  rw [shoff_list_take_succ outNodes j
                                    (by rw [hOutNodesLen]; exact hjLt)]
                                  simp only [outNodes, List.getElem_map, outNd, nd]
                                have hTLen : (outNodes.take j).length = j := by
                                  rw [List.length_take, hOutNodesLen]; omega
                                rw [hTk, shoff_arrayAt_append, hTLen]
                                fperm hm3
                    · -- Branch on `nd.op`
                      intro _J _hJ
                      have hOpEq : ∀ k : Nat, k < 2 ^ 64 →
                          (BitVec.ofNat 64 nd.op = BitVec.ofNat 64 k ↔ nd.op = k) := fun k hk => by
                        constructor
                        · intro h; have := congrArg BitVec.toNat h
                          rwa [shoff_bv64_ofNat_toNat hOpLt, shoff_bv64_ofNat_toNat hk] at this
                        · intro h; rw [h]
                      dsimp only
                      apply shoff_jnz_eq_imm_step
                      · -- `op == LEAF (0)`
                        intro hOpBv
                        have hOp : nd.op = vkabCsgLeaf := (hOpEq 0 (by decide)).mp hOpBv
                        apply shoff_jnz_uge_var_step
                        · intro hGe
                          rw [shoff_bv64_ofNat_toNat hLiLt64,
                              shoff_bv64_ofNat_toNat (by omega)] at hGe
                          exact hFail.val fun h => by
                            have hV := h.1; unfold VkabCsgNodeValid at hV
                            rw [ite_eq_left hOp] at hV; omega
                        · intro hLiC
                          rw [shoff_bv64_ofNat_toNat hLiLt64,
                              shoff_bv64_ofNat_toNat (by omega)] at hLiC
                          apply shoff_jnz_ugt_imm_step
                          · intro hGt
                            rw [shoff_bv64_ofNat_toNat hRiLt64,
                                show (1 : BitVec 64).toNat = 1 from rfl] at hGt
                            exact hFail.val fun h => by
                              have hV := h.1; unfold VkabCsgNodeValid at hV
                              rw [ite_eq_left hOp] at hV; omega
                          · intro hRiC
                            rw [shoff_bv64_ofNat_toNat hRiLt64,
                                show (1 : BitVec 64).toNat = 1 from rfl] at hRiC
                            apply shoff_jnz_ugt_imm_step
                            · intro hGt
                              rw [shoff_bv64_ofNat_toNat hHsLt64,
                                  show (1 : BitVec 64).toNat = 1 from rfl] at hGt
                              exact hFail.val fun h => by
                                have hV := h.1; unfold VkabCsgNodeValid at hV
                                rw [ite_eq_left hOp] at hV; omega
                            · intro hHsC
                              rw [shoff_bv64_ofNat_toNat hHsLt64,
                                  show (1 : BitVec 64).toNat = 1 from rfl] at hHsC
                              have hLiLt : nd.leftIdx < sol.surfs.length := hLiC
                              have hRiLe : nd.rightIdx ≤ 1 := hRiC
                              have hHsLe : nd.hasSlab ≤ 1 := hHsC
                              apply wp_join_group (ts := [i64, i64]) (P := Pjoin)
                              · rintro _Jhs ⟨ozlo, ozhi, ⟨⟩⟩ _ hP; exact _hJ _ _ hP
                              · intro _Jhs _hJhs
                                apply shoff_jnz_eq_imm_step
                                · -- `hs == 1`
                                  intro hHs1Bv
                                  have hHs1 : nd.hasSlab = 1 := by
                                    have := congrArg BitVec.toNat hHs1Bv
                                    rw [shoff_bv64_ofNat_toNat hHsLt64,
                                        show (1 : BitVec 64).toNat = 1 from rfl] at this
                                    exact this
                                  have hOutSRoL : ShoffSurfRoAt
                                      (sPtr + BitVec.ofNat 64 (128 * nd.leftIdx))
                                      (shoffOffsetSurf (sol.surfs[nd.leftIdx]'hLiLt)
                                        tNum.toInt tDen.toNat) ml := by
                                    have hG : outSurfs.getD nd.leftIdx default =
                                        shoffOffsetSurf (sol.surfs[nd.leftIdx]'hLiLt)
                                          tNum.toInt tDen.toNat := by
                                      simp only [outSurfs, List.getD, List.getElem?_map,
                                        List.getElem?_eq_getElem hLiLt, Option.map_some,
                                        Option.getD_some]
                                    rw [← hG]
                                    exact shoff_frame_surf hMemL fun mR hR =>
                                      (hRo mR hR).2.2 nd.leftIdx hLiLt
                                  exact shoff_csg_slab_branch hSdiv htNB htD1 htD2 hSurfsOk
                                    hOp hNsLt hLiLt hRiLe hHs1 hZloIn hZhiIn lInS lOutS
                                    (hSInAll nd.leftIdx hLiLt).2 hOutSRoL hFail _hJhs
                                · -- `hs == 0`
                                  intro hHsNeBv
                                  have hHsNe1 : nd.hasSlab ≠ 1 := fun h1 => hHsNeBv (by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [shoff_bv64_ofNat_toNat hHsLt64,
                                        show (1 : BitVec 64).toNat = 1 from rfl]; exact h1)
                                  have hNdOk :
                                      ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat
                                        j nd := by
                                    refine ⟨?_, fun _ h1 => absurd h1 hHsNe1⟩
                                    unfold VkabCsgNodeValid; rw [ite_eq_left hOp]
                                    exact ⟨hLiLt, hRiLe, hHsLe, fun h1 => absurd h1 hHsNe1⟩
                                  have hOutEq : outNd = nd := by
                                    dsimp only [outNd]; unfold shoffOffsetCsgNode
                                    rw [ite_eq_right (fun h => hHsNe1 h.2)]
                                  exact _hJhs (BitVec.ofInt 64 nd.zLo,
                                    BitVec.ofInt 64 nd.zHi, ()) ml
                                    ⟨rfl, hNdOk, by rw [hOutEq], by rw [hOutEq]⟩
                      · -- `op != LEAF`
                        intro hOpNeBv
                        have hNotLeaf : nd.op ≠ vkabCsgLeaf := mt (hOpEq 0 (by decide)).mpr hOpNeBv
                        apply wp_join_group (ts := [])
                          (P := fun () m2 => ml = m2 ∧
                            ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat j nd)
                        · rintro _Jelse ⟨⟩ _ ⟨rfl, hNdOk⟩
                          have hOutEq : outNd = nd := by
                            dsimp only [outNd]; unfold shoffOffsetCsgNode
                            rw [ite_eq_right (fun h => hNotLeaf h.1)]
                          exact _hJ (BitVec.ofInt 64 nd.zLo, BitVec.ofInt 64 nd.zHi, ()) ml
                            ⟨rfl, hNdOk, by rw [hOutEq], by rw [hOutEq]⟩
                        · intro _Jelse _hJelse
                          apply wp_join_group (ts := [])
                            (P := fun () m2 => ml = m2 ∧
                              (nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff))
                          · rintro _Jbin ⟨⟩ _ ⟨rfl, hBin⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                                      Nat.mod_eq_of_lt hLiLt64] at hc
                                  exact hFail.val fun h => by
                                    have hV := h.1; unfold VkabCsgNodeValid at hV
                                    rw [ite_eq_right hNotLeaf, ite_eq_left hBin] at hV; omega
                              · ftactic =>
                                  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                                      Nat.mod_eq_of_lt hRiLt64] at hc
                                  exact hFail.val fun h => by
                                    have hV := h.1; unfold VkabCsgNodeValid at hV
                                    rw [ite_eq_right hNotLeaf, ite_eq_left hBin] at hV; omega
                              ftactic =>
                                rename_i hLiC
                                rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                                    Nat.mod_eq_of_lt hLiLt64] at hLiC
                                rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                                    Nat.mod_eq_of_lt hRiLt64] at hc
                                have hNdOk :
                                    ShoffOffsetCsgNodeOk sol.surfs tNum.toInt tDen.toNat
                                      j nd := by
                                  refine ⟨?_, fun hL => absurd hL hNotLeaf⟩
                                  unfold VkabCsgNodeValid
                                  rw [ite_eq_right hNotLeaf, ite_eq_left hBin]
                                  dsimp only [nd]; omega
                                exact ⟨rfl, hNdOk⟩
                          · intro _Jbin _hJbin
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, Or.inl ((hOpEq 1 (by decide)).mp hc)⟩
                              · ftactic =>
                                  exact ⟨rfl, Or.inr (Or.inl ((hOpEq 2 (by decide)).mp hc))⟩
                              · ftactic =>
                                  exact ⟨rfl, Or.inr (Or.inr ((hOpEq 3 (by decide)).mp hc))⟩
                              · ftactic =>
                                  rename_i hN1 hN2 hN3 hCompC
                                  have hNotBin : ¬(nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨
                                      nd.op = vkabCsgDiff) := by
                                    rintro (h | h | h)
                                    · exact (mt (hOpEq 1 (by decide)).mpr hN1) h
                                    · exact (mt (hOpEq 2 (by decide)).mpr hN2) h
                                    · exact (mt (hOpEq 3 (by decide)).mpr hN3) h
                                  have hComp : nd.op = vkabCsgComp :=
                                    (hOpEq 4 (by decide)).mp hCompC
                                  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                                      Nat.mod_eq_of_lt hLiLt64] at hc
                                  exact hFail.val fun h => by
                                    have hV := h.1; unfold VkabCsgNodeValid at hV
                                    rw [ite_eq_right hNotLeaf, ite_eq_right hNotBin,
                                        ite_eq_left hComp] at hV; omega
                              · ftactic =>
                                  rename_i hN1 hN2 hN3 hCompC
                                  have hNotBin : ¬(nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨
                                      nd.op = vkabCsgDiff) := by
                                    rintro (h | h | h)
                                    · exact (mt (hOpEq 1 (by decide)).mpr hN1) h
                                    · exact (mt (hOpEq 2 (by decide)).mpr hN2) h
                                    · exact (mt (hOpEq 3 (by decide)).mpr hN3) h
                                  have hComp : nd.op = vkabCsgComp :=
                                    (hOpEq 4 (by decide)).mp hCompC
                                  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                                      Nat.mod_eq_of_lt hLiLt64] at hc
                                  have hNdOk :
                                      ShoffOffsetCsgNodeOk sol.surfs tNum.toInt
                                        tDen.toNat j nd := by
                                    refine ⟨?_, fun hL => absurd hL hNotLeaf⟩
                                    unfold VkabCsgNodeValid
                                    rw [ite_eq_right hNotLeaf, ite_eq_right hNotBin,
                                        ite_eq_left hComp]; dsimp only [nd]; omega
                                  exact ⟨rfl, hNdOk⟩
                              ftactic =>
                                rename_i hN1 hN2 hN3
                                have hNotBin : ¬(nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨
                                    nd.op = vkabCsgDiff) := by
                                  rintro (h | h | h)
                                  · exact (mt (hOpEq 1 (by decide)).mpr hN1) h
                                  · exact (mt (hOpEq 2 (by decide)).mpr hN2) h
                                  · exact (mt (hOpEq 3 (by decide)).mpr hN3) h
                                have hNotComp : nd.op ≠ vkabCsgComp :=
                                  mt (hOpEq 4 (by decide)).mpr hc
                                exact hFail.val fun h => by
                                  have hV := h.1; unfold VkabCsgNodeValid at hV
                                  rw [ite_eq_right hNotLeaf, ite_eq_right hNotBin,
                                      ite_eq_right hNotComp] at hV; exact hV

        · -- Exit loop: `j = sol.nodes.length`
          ftactic =>
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
            have hjEq : j = sol.nodes.length := by omega
            subst hjEq
            have hAllOk : nodesOk := fun k hk => hPrev k hk
            have hTake : outNodes.take sol.nodes.length = outNodes :=
              List.take_of_length_le (by rw [hOutNodesLen]; exact Nat.le_refl _)
            rw [hTake] at hMemL
            exact hHold.val 1#64 ml ⟨fun _ => hAllOk, fun _ => rfl⟩
              (fun _ => hMemL) (fun h => absurd rfl h)
/-! ## 3. Export 2 WP Proof: `brep_shoff_offset_csg_solid` (`11`) -/

/-- 11. **[EXPORT 2]** `brep_shoff_offset_csg_solid`: complete two-way total-correctness CSG
solid DAG offset WP proof. -/
public theorem shoff_offset_csg_solid_wp (Γ : Env)
    (hSurf : Γ.Has "brep_shoff_offset_analytic_surf" shoffOffsetSurfSpec)
    (hNodes : Γ.Has "brep_shoff_offset_csg_nodes" shoffOffsetCsgNodesSpec) :
    ∀ xs m Q X, shoffOffsetCsgSpec xs m Q X →
      Func.wp Γ brep_shoff_offset_csg_solid.body xs m Q X := by
  dsimp only [brep_shoff_offset_csg_solid, shoffOffsetCsgSpec]
  rintro ⟨inPtr, tNum, tDen, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨sol, sPtr, nPtr, solPtr, sCap, nCap, R, hInNe, hOutNe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_offset_csg_solid_body]
    sym => fsteps_nogrp
  · dsimp only at hInNe hOutNe hMem hRo hQ
    have hHold : ShoffHoldPost (∀ rc m',
        (rc = 1#64 ↔ ShoffOffsetCsgOk sol tNum.toInt tDen.toNat sCap nCap) →
        (rc = 1#64 →
          (ShoffCsgOutWritten sPtr nPtr solPtr
            (shoffOffsetCsg sol tNum.toInt tDen.toNat) sCap nCap ⋆ R) m') →
        (rc ≠ 1#64 → (ShoffCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : ShoffHoldPost (¬ ShoffOffsetCsgOk sol tNum.toInt tDen.toNat sCap nCap →
        Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (shoff_fail3_iff hN) (fun h => absurd h (by decide))
        (fun _ => hMem)⟩
    have hF5 : ShoffHoldPost (¬ ShoffOffsetCsgOk sol tNum.toInt tDen.toNat sCap nCap →
        Q (5#64, ()) m) :=
      ⟨fun hN => hHold.val 5#64 m (shoff_fail5_iff hN) (fun h => absurd h (by decide))
        (fun _ => hMem)⟩
    have hSolM := shoff_solidDesc_frame hMem fun mR hR => (hRo mR hR).1
    have hHdrM := shoff_csgOutHdr_frame hMem fun mR hR => (hRo mR hR).2
    rcases hSolM with ⟨sPtrIn, nPtrIn, hsInNe, hnInNe, hNsLt, hNnLt, lInS, lNs, lInN, lNn, _, _⟩
    rcases hHdrM with ⟨hsOutNe, hnOutNe, hSolOutNe, hsCapLt, hnCapLt, hsOutNz,
      lOutS, lSCap, lOutN, lNCap, lOutSol⟩
    have htNIn : vkabInI64 tNum.toInt := ⟨tNum.le_toInt, tNum.toInt_lt⟩
    dsimp only [Func.wp, brep_shoff_offset_csg_solid_body]
    sym =>
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lInS
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lInN
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lOutS
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lOutN
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lOutSol
      fsteps_nogrp
      · ftactic =>
          have hEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
          rw [← hEq] at hc
          exact hF3.val fun h => shoff_bv64_shift_fail htNIn (B := 16384) (by decide) hc h.1
      · ftactic =>
          have h0 : tDen.toNat = 0 := congrArg BitVec.toNat hc
          exact hF3.val fun h => by have := h.2.1; omega
      · ftactic =>
          rw [show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc
          exact hF3.val fun h => by have := h.2.2.1; unfold vkabFrameScaleMax at this; omega
      ftactic =>
        rename_i htNC htDNe0
        have htNB : vkabInCoord tNum.toInt := by
          have hEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
          rw [← hEq] at htNC
          exact shoff_bv64_shift_ok htNIn (B := 16384) (by decide) htNC
        have htD1 : 1 ≤ tDen.toNat := by
          have h0 : tDen.toNat ≠ 0 := fun h0 => htDNe0 (BitVec.eq_of_toNat_eq h0); omega
        have htD2 : tDen.toNat ≤ 1024 := by
          rw [show BitVec.toNat (1024 : BitVec 64) = 1024 from rfl] at hc; omega
        clear htNC htDNe0 hc
        sym =>
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lNs
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lNn
          fsteps_nogrp
          · ftactic =>
              have h0 : sol.surfs.length = 0 := by
                have := congrArg BitVec.toNat hc
                rw [shoff_bv64_ofNat_toNat (by omega)] at this; exact this
              exact hF3.val fun h => by have := h.2.2.2.1; omega
          · ftactic =>
              rw [Nat.mod_eq_of_lt (by omega),
                  show BitVec.toNat (16384 : BitVec 64) = 16384 from rfl] at hc
              exact hF3.val fun h => by have := h.2.2.2.2.1; unfold vkabMaxCount at this; omega
          · ftactic =>
              have h0 : sol.nodes.length = 0 := by
                have := congrArg BitVec.toNat hc
                rw [shoff_bv64_ofNat_toNat (by omega)] at this; exact this
              exact hF3.val fun h => by have := h.2.2.2.2.2.1; omega
          · ftactic =>
              rw [Nat.mod_eq_of_lt (by omega),
                  show BitVec.toNat (256 : BitVec 64) = 256 from rfl] at hc
              exact hF3.val fun h => by have := h.2.2.2.2.2.2.1; unfold vkabMaxNodes at this; omega
          ftactic =>
            rename_i hNsNe0 hNsLeC hNnNe0
            have hNsPos : 0 < sol.surfs.length := by
              have h0 : sol.surfs.length ≠ 0 := fun h0 => hNsNe0 (by
                apply BitVec.eq_of_toNat_eq; rw [shoff_bv64_ofNat_toNat (by omega)]; exact h0)
              omega
            have hNsMax : sol.surfs.length ≤ vkabMaxCount := by
              rw [Nat.mod_eq_of_lt (by omega),
                  show BitVec.toNat (16384 : BitVec 64) = 16384 from rfl] at hNsLeC
              unfold vkabMaxCount; omega
            have hNnPos : 0 < sol.nodes.length := by
              have h0 : sol.nodes.length ≠ 0 := fun h0 => hNnNe0 (by
                apply BitVec.eq_of_toNat_eq; rw [shoff_bv64_ofNat_toNat (by omega)]; exact h0)
              omega
            have hNnMax : sol.nodes.length ≤ vkabMaxNodes := by
              rw [Nat.mod_eq_of_lt (by omega),
                  show BitVec.toNat (256 : BitVec 64) = 256 from rfl] at hc
              unfold vkabMaxNodes; omega
            clear hNsNe0 hNsLeC hNnNe0 hc
            sym =>
              fsteps_nogrp; ftactic => apply shoff_wp_load64 lSCap
              fsteps_nogrp
              · ftactic =>
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
                  exact hF5.val fun h => by have := h.2.2.2.2.2.2.2.1; omega
              ftactic =>
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
                have hNsCap : sol.surfs.length ≤ sCap := by omega
                clear hc
                sym =>
                  fsteps_nogrp; ftactic => apply shoff_wp_load64 lNCap
                  fsteps_nogrp
                  · ftactic =>
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
                      exact hF5.val fun h => by have := h.2.2.2.2.2.2.2.2.1; omega
                  ftactic =>
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
                    have hNnCap : sol.nodes.length ≤ nCap := by omega
                    clear hc
                    let outSurfs := sol.surfs.map (fun s =>
                      shoffOffsetSurf s tNum.toInt tDen.toNat)
                    have hOutSLen : outSurfs.length = sol.surfs.length := List.length_map _
                    let Rtail : Mem 64 → Prop :=
                      (ShoffArraySlots 8 nPtr nCap ⋆ ShoffWord64Slots solPtr 4) ⋆ R
                    floop_inv
                      (inv := fun (iBv, ()) ml =>
                        ∃ (i : Nat) (hiLe : i ≤ sol.surfs.length), iBv = BitVec.ofNat 64 i ∧
                        (∀ (k : Nat) (hk : k < i),
                          ShoffOffsetSurfOk (sol.surfs[k]'(Nat.lt_of_lt_of_le hk hiLe))
                            tNum.toInt tDen.toNat) ∧
                        ((ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
                          ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i)) (sCap - i)) ⋆
                         Rtail) ml)
                      (μ := fun (iBv, ()) => sol.surfs.length - iBv.toNat)
                    · fjump
                      refine ⟨0, Nat.zero_le _, rfl, fun _ hk => by omega, ?_⟩
                      simp only [List.take_zero, ShoffArrayAt, Nat.mul_zero, Nat.sub_zero]
                      have h0 : sPtr + BitVec.ofNat 64 0 = sPtr := by simp
                      rw [h0]
                      unfold ShoffCsgOutSlots at hMem
                      dsimp only [Rtail]; fperm hMem
                    rename_i ml hIH i hiLe hEqI hPrevS hMemL
                    subst hEqI
                    sym =>
                      fsteps_nogrp
                      · -- Body: offset surface `i < sol.surfs.length`
                        ftactic =>
                          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
                          have hiLt : i < sol.surfs.length := hc; clear hc
                          obtain ⟨mA, mR0, hu0, hdj0, hA0, hR0⟩ := sep_iff.mp
                            (by dsimp only [Rtail] at hMemL; fperm hMemL :
                              ((ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
                                ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i)) (sCap - i) ⋆
                                ShoffArraySlots 8 nPtr nCap ⋆ ShoffWord64Slots solPtr 4) ⋆ R) ml)
                          have hMemPin : ((ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
                              ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i)) (sCap - i) ⋆
                              ShoffArraySlots 8 nPtr nCap ⋆ ShoffWord64Slots solPtr 4) ⋆
                              Eq mR0) ml := sep_iff.mpr ⟨mA, mR0, hu0, hdj0, hA0, rfl⟩
                          obtain ⟨sPtrInL, _, _, _, _, _, lInSL0, _, _, _, hSInL0, _⟩ :=
                            (hRo mR0 hR0).1
                          have hEqR0 : (Eq mR0 ⋆
                              (ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
                               ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i)) (sCap - i) ⋆
                               ShoffArraySlots 8 nPtr nCap ⋆ ShoffWord64Slots solPtr 4)) ml := by
                            fperm hMemPin
                          have lInSL := loadVal_frame hEqR0 lInSL0
                          have lOutSL := loadVal_frame hEqR0 (hRo mR0 hR0).2.2.2.2.2.2.2.1
                          have hi128 : BitVec.ofNat 64 i * (128 : BitVec 64) =
                              BitVec.ofNat 64 (128 * i) :=
                            shoff_bv64_mul_stride_eq (by omega) (by decide)
                          sym =>
                            fsteps_nogrp; ftactic => apply shoff_wp_load64 lInSL
                            fsteps_nogrp; ftactic => apply shoff_wp_load64 lOutSL
                            fsteps_nogrp
                            ftactic =>
                              rw [hi128]; dsimp only
                              have hSplit : sCap - i = 1 + (sCap - (i + 1)) := by omega
                              have hRem : ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i))
                                  (sCap - i) =
                                  (ShoffSurfSlot (sPtr + BitVec.ofNat 64 (128 * i)) ⋆
                                   ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * (i + 1)))
                                     (sCap - (i + 1))) := by
                                rw [hSplit, shoff_surfSlots_split _ 1]
                                simp only [ShoffSurfSlots, Nat.mul_one]
                                rw [shoff_bv64_stride_add]
                                funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
                              rw [hRem] at hMemPin
                              let Rstep : Mem 64 → Prop :=
                                (ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
                                 ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * (i + 1)))
                                   (sCap - (i + 1)) ⋆
                                 ShoffArraySlots 8 nPtr nCap ⋆
                                 ShoffWord64Slots solPtr 4) ⋆ Eq mR0
                              apply wp_call_of_spec; apply hSurf
                              dsimp only [vals, Arg.val, shoffOffsetSurfSpec]
                              right
                              refine ⟨sol.surfs[i]'hiLt, Rstep, (hSInL0 i hiLt).1,
                                hsOutNz i (by omega),
                                by dsimp only [Rstep]; fperm hMemPin,
                                fun mR hRs => shoff_frame_surf hRs
                                  (fun _ hE => hE ▸ (hSInL0 i hiLt).2),
                                fun rc m2 hRcIff hRcOk hRcFail => ?_⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have ⟨hEq3, hSlot2⟩ := hRcFail hc
                                    subst hEq3
                                    have hSlotR : ((ShoffArrayAt 128 ShoffSurfAt sPtr
                                        (outSurfs.take i) ⋆
                                        ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * i))
                                          (sCap - i)) ⋆ Rtail) m2 := by
                                      have hW := shoff_sep_weaken_r
                                        (by dsimp only [Rstep] at hSlot2; fperm hSlot2 :
                                          ((ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
                                            ShoffSurfSlot (sPtr + BitVec.ofNat 64 (128 * i)) ⋆
                                            ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * (i + 1)))
                                              (sCap - (i + 1)) ⋆
                                            ShoffArraySlots 8 nPtr nCap ⋆
                                            ShoffWord64Slots solPtr 4) ⋆ Eq mR0) m2)
                                        (fun _ hE => hE ▸ hR0)
                                      rw [hRem]; dsimp only [Rtail]; fperm hW
                                    have hRes := shoff_surfs_restore
                                      (by rw [hOutSLen]; exact hiLe)
                                      (by rw [hOutSLen]; exact hNsCap) hSlotR
                                    have hAll :
                                        (ShoffCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) m2 := by
                                      unfold ShoffCsgOutSlots; dsimp only [Rtail] at hRes
                                      fperm hRes
                                    exact hHold.val 3#64 m2
                                      (shoff_fail3_iff fun hOk =>
                                        (mt hRcIff.mpr hc) (hOk.2.2.2.2.2.2.2.2.2.1 i hiLt))
                                      (fun h => absurd h (by decide)) (fun _ => hAll)
                                · ftactic =>
                                    have hNextBv :
                                        BitVec.ofNat 64 i + (1 : BitVec 64) =
                                        BitVec.ofNat 64 (i + 1) := by
                                      apply BitVec.eq_of_toNat_eq
                                      rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by omega),
                                          shoff_bv64_ofNat_toNat (by omega),
                                          show (1 : BitVec 64).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]
                                    rw [hNextBv, shoff_bv64_ofNat_toNat (by omega),
                                        shoff_bv64_ofNat_toNat (by omega)]; omega
                                ftactic =>
                                  have hSOk := hRcIff.mp hc
                                  have hm2 := hRcOk hc
                                  have hNextBv :
                                      BitVec.ofNat 64 i + (1 : BitVec 64) =
                                      BitVec.ofNat 64 (i + 1) := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by omega),
                                        shoff_bv64_ofNat_toNat (by omega),
                                        show (1 : BitVec 64).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                  rw [hNextBv]
                                  refine ⟨i + 1, by omega, rfl, fun k hk => ?_, ?_⟩
                                  · by_cases hki : k < i
                                    · exact hPrevS k hki
                                    · have hke : k = i := by omega
                                      subst hke; exact hSOk
                                  · have hTk : outSurfs.take (i + 1) =
                                        outSurfs.take i ++ [shoffOffsetSurf (sol.surfs[i]'hiLt)
                                          tNum.toInt tDen.toNat] := by
                                      rw [shoff_list_take_succ outSurfs i
                                        (by rw [hOutSLen]; exact hiLt)]
                                      simp only [outSurfs, List.getElem_map]
                                    have hTLen : (outSurfs.take i).length = i := by
                                      rw [List.length_take, hOutSLen]; omega
                                    have hm2R := shoff_sep_weaken_r
                                      (by dsimp only [Rstep] at hm2; fperm hm2 :
                                        ((ShoffSurfAt (sPtr + BitVec.ofNat 64 (128 * i))
                                           (shoffOffsetSurf (sol.surfs[i]'hiLt)
                                             tNum.toInt tDen.toNat) ⋆
                                          ShoffArrayAt 128 ShoffSurfAt sPtr (outSurfs.take i) ⋆
                                          ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * (i + 1)))
                                            (sCap - (i + 1)) ⋆
                                          ShoffArraySlots 8 nPtr nCap ⋆
                                          ShoffWord64Slots solPtr 4) ⋆ Eq mR0) m2)
                                      (fun _ hE => hE ▸ hR0)
                                    rw [hTk, shoff_arrayAt_append, hTLen]
                                    dsimp only [Rtail]; fperm hm2R

                      · -- All surfaces offset! Call `offset_csg_nodes` and write `out_sol`.
                        ftactic =>
                          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
                          have hiEq : i = sol.surfs.length := by omega
                          subst hiEq
                          have hSurfsOk : ∀ (k : Nat) (hk : k < sol.surfs.length),
                              ShoffOffsetSurfOk (sol.surfs[k]'hk) tNum.toInt tDen.toNat :=
                            fun k hk => hPrevS k hk
                          have hTakeS : outSurfs.take sol.surfs.length = outSurfs :=
                            List.take_of_length_le (by rw [hOutSLen]; exact Nat.le_refl _)
                          rw [hTakeS] at hMemL
                          let Rnodes : Mem 64 → Prop :=
                            ((ShoffArrayAt 128 ShoffSurfAt sPtr outSurfs ⋆
                              ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length))
                                (sCap - sol.surfs.length)) ⋆
                             ShoffWord64Slots solPtr 4) ⋆ R
                          apply wp_call_of_spec; apply hNodes
                          dsimp only [vals, Arg.val, shoffOffsetCsgNodesSpec]
                          refine ⟨sol, sPtr, nPtr, solPtr, sCap, nCap, Rnodes,
                            htNB, htD1, htD2, hNsPos, hNsCap, hNnMax, hNnCap, hSurfsOk,
                            by dsimp only [Rnodes, Rtail] at hMemL ⊢; fperm hMemL,
                            fun mR hRn => ?_, fun nrc m2 hNrcIff hNrcOk hNrcFail => ?_⟩
                          · have hR1 : ((ShoffArrayAt 128 ShoffSurfAt sPtr outSurfs ⋆
                                ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length))
                                  (sCap - sol.surfs.length) ⋆
                                ShoffWord64Slots solPtr 4) ⋆ R) mR := by
                              dsimp only [Rnodes] at hRn; fperm hRn
                            refine ⟨shoff_solidDesc_frame hR1 fun mx hx => (hRo mx hx).1,
                              shoff_csgOutHdr_frame hR1 fun mx hx => (hRo mx hx).2,
                              fun k hk => shoff_arrayAt_surf_roAt
                                (R := ShoffSurfSlots
                                  (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length))
                                  (sCap - sol.surfs.length) ⋆ ShoffWord64Slots solPtr 4 ⋆ R)
                                (by dsimp only [Rnodes] at hRn; fperm hRn) k
                                (by rw [hOutSLen]; exact hk)⟩
                          · sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have ⟨hEq3, hSlotsN⟩ := hNrcFail hc
                                  subst hEq3
                                  have hSlotsAll :
                                      (ShoffCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) m2 := by
                                    have hS1 : ((ShoffArrayAt 128 ShoffSurfAt sPtr
                                        (outSurfs.take sol.surfs.length) ⋆
                                        ShoffSurfSlots
                                          (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length))
                                          (sCap - sol.surfs.length)) ⋆
                                        ((ShoffArraySlots 8 nPtr nCap ⋆
                                          ShoffWord64Slots solPtr 4) ⋆ R)) m2 := by
                                      rw [hTakeS]; dsimp only [Rnodes] at hSlotsN
                                      fperm hSlotsN
                                    have hS2 := shoff_surfs_restore
                                      (by rw [hOutSLen]; exact Nat.le_refl _)
                                      (by rw [hOutSLen]; exact hNsCap) hS1
                                    unfold ShoffCsgOutSlots; fperm hS2
                                  exact hHold.val 3#64 m2
                                    (shoff_fail3_iff fun hOk =>
                                      (mt hNrcIff.mpr hc) hOk.2.2.2.2.2.2.2.2.2.2)
                                    (fun h => absurd h (by decide)) (fun _ => hSlotsAll)
                              ftactic =>
                                have hNodesOk := hNrcIff.mp hc
                                have hm2 := hNrcOk hc
                                have hHdr2 := shoff_csgOutHdr_frame
                                  (by dsimp only [Rnodes] at hm2; fperm hm2 : (_ ⋆ R) m2)
                                  fun mx hx => (hRo mx hx).2
                                rcases hHdr2 with ⟨_, _, _, _, _, _, lOutS2, _, lOutN2, _, lOutSol2⟩
                                have hW4 := shoff_word64Slots_4_eq solPtr
                                let Rest := (ShoffArrayAt 128 ShoffSurfAt sPtr outSurfs ⋆
                                  ShoffSurfSlots (sPtr + BitVec.ofNat 64 (128 * sol.surfs.length))
                                    (sCap - sol.surfs.length) ⋆
                                  ShoffArrayAt 64 ShoffCsgNodeAt nPtr
                                    (sol.nodes.map (shoffOffsetCsgNode sol.surfs
                                      tNum.toInt tDen.toNat)) ⋆
                                  ShoffArraySlots 8 (nPtr + BitVec.ofNat 64 (64 * sol.nodes.length))
                                    (nCap - sol.nodes.length)) ⋆ R
                                have hmW : ((fun mx => ∃ w, cell64 solPtr w mx) ⋆
                                    ((fun mx => ∃ w, cell64 (solPtr + 8#64) w mx) ⋆
                                     ((fun mx => ∃ w, cell64 (solPtr + 16#64) w mx) ⋆
                                      ((fun mx => ∃ w, cell64 (solPtr + 24#64) w mx) ⋆
                                       Rest)))) m2 := by
                                  have h0 : (ShoffWord64Slots solPtr 4 ⋆ Rest) m2 := by
                                    dsimp only [Rnodes, Rest] at hm2 ⊢; fperm hm2
                                  rw [hW4] at h0; fperm h0
                                have hAdd : ∀ {a b : BitVec 64}
                                    {k' : Tup Val [i64] → Expr Val Cont [i64]}
                                    {mx : Mem 64}, wp Γ Q X (k' (a + b, ())) mx →
                                    wp Γ Q X (Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
                                dsimp only
                                apply shoff_wp_load64 lOutSol2
                                apply shoff_wp_load64 lOutS2
                                apply shoff_wp_store64_slot hmW; intro m3 hm3
                                apply hAdd; apply shoff_wp_load64 (shoff_load64_frame
                                  (by dsimp only [Rest] at hm3; fperm hm3 : (_ ⋆ R) m3)
                                  fun mx hx => (hRo mx hx).2.2.2.2.2.2.2.2.2.2.2)
                                apply hAdd; apply shoff_wp_store64_step hm3; intro m4 hm4
                                apply hAdd; apply shoff_wp_load64 (shoff_load64_frame
                                  (by dsimp only [Rest] at hm4; fperm hm4 : (_ ⋆ R) m4)
                                  fun mx hx => (hRo mx hx).2.2.2.2.2.2.2.2.2.2.2)
                                apply hAdd; apply shoff_wp_load64 (shoff_load64_frame
                                  (by dsimp only [Rest] at hm4; fperm hm4 : (_ ⋆ R) m4)
                                  fun mx hx => (hRo mx hx).2.2.2.2.2.2.2.2.2.1)
                                apply hAdd; apply shoff_wp_store64_step hm4; intro m5 hm5
                                apply hAdd; apply shoff_wp_load64 (shoff_load64_frame
                                  (by dsimp only [Rest] at hm5; fperm hm5 : (_ ⋆ R) m5)
                                  fun mx hx => (hRo mx hx).2.2.2.2.2.2.2.2.2.2.2)
                                apply hAdd; apply shoff_wp_store64_step hm5; intro m6 hm6
                                have hCsgOk :
                                    ShoffOffsetCsgOk sol tNum.toInt
                                      tDen.toNat sCap nCap :=
                                  ⟨htNB, htD1, htD2, hNsPos, hNsMax,
                                    hNnPos, hNnMax, hNsCap, hNnCap,
                                    hSurfsOk, hNodesOk⟩
                                have hWrt :
                                    (ShoffCsgOutWritten sPtr nPtr solPtr
                                      (shoffOffsetCsg sol tNum.toInt
                                        tDen.toNat) sCap nCap ⋆ R) m6 := by
                                  unfold ShoffCsgOutWritten shoffOffsetCsg
                                  simp only [List.length_map]
                                  dsimp only [Rest, outSurfs] at hm6
                                  fperm hm6
                                exact hHold.val 1#64 m6
                                  ⟨fun _ => hCsgOk, fun _ => rfl⟩
                                  (fun _ => hWrt) (fun h => absurd rfl h)
#assert_std3 shoff_offset_csg_nodes_wp
#assert_std3 shoff_offset_csg_solid_wp

end LeanQbe.T.Examples.BRep.Proofs
