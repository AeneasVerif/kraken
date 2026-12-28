/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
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
# FrameCalc V2.10 Layer 3 Multi-Shell Volume/Area/AABB Merger WP Proof (`17`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalMergeWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for Fn `17`:
17. `vkce_merge_shell_vol_bounds_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem vkce_shell_frame {P : Mem 64 → Prop} {m mR : Mem 64}
    {base : BitVec 64} {shells : List VkceShellDescModel}
    (hm : (P ⋆ Eq mR) m) (hA : VkceShellDescRoArrayAt base shells mR) :
    VkceShellDescRoArrayAt base shells m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  intro k hk
  rcases hA k hk with ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    ⟨vlo, vhi, lv0, lv1⟩, ⟨elo, ehi, le0, le1⟩, ⟨alo, ahi, la0, la1⟩, ⟨blo, bhi, lb0, lb1⟩,
    lx0, ly0, lz0, lx1, ly1, lz1, lcav, lpad⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    ⟨vlo, vhi, loadVal_frame hEq lv0, loadVal_frame hEq lv1⟩,
    ⟨elo, ehi, loadVal_frame hEq le0, loadVal_frame hEq le1⟩,
    ⟨alo, ahi, loadVal_frame hEq la0, loadVal_frame hEq la1⟩,
    ⟨blo, bhi, loadVal_frame hEq lb0, loadVal_frame hEq lb1⟩,
    loadVal_frame hEq lx0, loadVal_frame hEq ly0, loadVal_frame hEq lz0,
    loadVal_frame hEq lx1, loadVal_frame hEq ly1, loadVal_frame hEq lz1,
    loadVal_frame hEq lcav, loadVal_frame hEq lpad⟩

private theorem vkce_i128_carry_add_exact (acc : Int) (s : VkabI128Model)
    (hAcc : vkceInI128 acc) (hsLo : s.lo < 2 ^ 64) (hsHi : vkceInI64 s.hi)
    (hSum : vkceInI128 (acc + vkabI128Val s)) :
    let cur := vkabI128OfInt acc
    let nLo := BitVec.ofNat 64 cur.lo + BitVec.ofNat 64 s.lo
    let c : BitVec 64 := if nLo.ult (BitVec.ofNat 64 s.lo) then 1 else 0
    let nHi := BitVec.ofInt 64 cur.hi + BitVec.ofInt 64 s.hi + c
    nLo = BitVec.ofNat 64 (vkabI128OfInt (acc + vkabI128Val s)).lo ∧
    nHi = BitVec.ofInt 64 (vkabI128OfInt (acc + vkabI128Val s)).hi := by
  dsimp only
  have hRg := vkce_i128_ofInt_range hAcc
  have hVal := vkce_i128_val_ofInt hAcc
  have hEx := vkce_add_i128_exact (vkabI128OfInt acc) (BitVec.ofNat 64 s.lo) (BitVec.ofInt 64 s.hi)
    hRg.1 hRg.2 (by
      rw [hVal, vkce_bv64_ofInt_toInt hsHi, vkce_bv64_ofNat_toNat hsLo]
      exact hSum)
  dsimp only at hEx
  rw [hVal, vkce_bv64_ofInt_toInt hsHi, vkce_bv64_ofNat_toNat hsLo] at hEx
  refine ⟨hEx.1, ?_⟩
  have hUlt : (BitVec.ofNat 64 (vkabI128OfInt acc).lo + BitVec.ofNat 64 s.lo).ult
      (BitVec.ofNat 64 s.lo) =
      decide ((BitVec.ofNat 64 (vkabI128OfInt acc).lo + BitVec.ofNat 64 s.lo).toNat < s.lo) := by
    rw [BitVec.ult, vkce_bv64_ofNat_toNat hsLo]
  rw [hUlt]
  by_cases hC : (BitVec.ofNat 64 (vkabI128OfInt acc).lo + BitVec.ofNat 64 s.lo).toNat < s.lo
  · simp only [hC, decide_true, ↓reduceIte] at hEx ⊢; exact hEx.2
  · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte] at hEx ⊢; exact hEx.2

private theorem vkce_i128_le_iff_words {a b : VkabI128Model}
    (haLo : a.lo < 2 ^ 64) (hbLo : b.lo < 2 ^ 64) :
    vkabI128Val a ≤ vkabI128Val b ↔ (a.hi < b.hi ∨ (a.hi = b.hi ∧ a.lo ≤ b.lo)) := by
  unfold vkabI128Val; omega

private theorem vkce_i128_le_zero_iff {a : VkabI128Model} (haLo : a.lo < 2 ^ 64) :
    vkabI128Val a ≤ 0 ↔ (a.hi < 0 ∨ (a.hi = 0 ∧ a.lo = 0)) := by
  unfold vkabI128Val; omega

private theorem vkce_i128_nonneg_iff {a : VkabI128Model} (haLo : a.lo < 2 ^ 64) :
    0 ≤ vkabI128Val a ↔ 0 ≤ a.hi := by
  unfold vkabI128Val; omega

private theorem vkce_shell_val_bound (x : VkabI128Model) (hLo : x.lo < 2 ^ 64)
    (h1 : -vkceShellHiMax ≤ x.hi) (h2 : x.hi ≤ vkceShellHiMax) :
    -(2 ^ 115 : Int) ≤ vkabI128Val x ∧ vkabI128Val x ≤ (2 ^ 115 : Int) := by
  unfold vkabI128Val vkceShellHiMax at *; omega

private theorem vkce_shell_nonneg_bound (x : VkabI128Model) (hLo : x.lo < 2 ^ 64)
    (h1 : 0 ≤ x.hi) (h2 : x.hi ≤ vkceShellHiMax) :
    0 ≤ vkabI128Val x ∧ vkabI128Val x ≤ (2 ^ 115 : Int) := by
  unfold vkabI128Val vkceShellHiMax at *; omega

private theorem vkce_inUv_i64 {x : Int} (h : vkceInUv x) : vkceInI64 x := by
  unfold vkceInUv vkceUvBound at h; constructor <;> omega

private theorem vkce_i128_pack_m {q : BitVec 64} {v : VkabI128Model} {P : Mem 64 → Prop}
    {mx : Mem 64} (hl : v.lo < 2 ^ 64) (hh : vkceInI64 v.hi)
    (hq : (cell64 q (BitVec.ofNat 64 v.lo) ⋆ cell64 (q + 8#64) (BitVec.ofInt 64 v.hi) ⋆ P) mx) :
    (VkceI128At q v ⋆ P) mx := by
  have h0 : ((cell64 q (BitVec.ofNat 64 v.lo) ⋆
      cell64 (q + 8#64) (BitVec.ofInt 64 v.hi)) ⋆ P) mx := by fperm hq
  obtain ⟨ma, mb, hua, hdja, hc, hP⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hl, hh, hc⟩, hP⟩

private theorem vkce_merge_slt0 {v : Int} (hv : vkceInI64 v) :
    ((BitVec.ofInt 64 v).slt (0 : BitVec 64) = true ↔ v < 0) :=
  vkce_bv64_slt_iff hv (⟨by decide, by decide⟩ : vkceInI64 0)

private theorem vkce_merge_gtMax {v : Int} (hv : vkceInI64 v) (h0 : 0 ≤ v) :
    (BitVec.toNat (1125899906842624 : BitVec 64) < (BitVec.ofInt 64 v).toNat ↔
      vkceShellHiMax < v) := by
  have hToN : (BitVec.ofInt 64 v).toNat = v.toNat := by
    have : v = (v.toNat : Int) := by omega
    rw [this]; exact vkce_bv64_ofNat_toNat (by omega)
  have hM : BitVec.toNat (1125899906842624 : BitVec 64) = 1125899906842624 := rfl
  rw [hToN, hM]; unfold vkceShellHiMax; omega

private theorem vkce_merge_ge0 {v : Int} (hv : vkceInI64 v)
    (hf : (BitVec.ofInt 64 v).slt (0 : BitVec 64) = false) : 0 ≤ v := by
  by_cases h : 0 ≤ v; · exact h
  · have hT := (vkce_merge_slt0 hv).mpr (by omega); rw [hT] at hf; cases hf

private theorem vkce_merge_leMax {v : Int} (hv : vkceInI64 v) (h0 : 0 ≤ v)
    (hf : ¬ BitVec.toNat (1125899906842624 : BitVec 64) < (BitVec.ofInt 64 v).toNat) :
    v ≤ vkceShellHiMax := by
  by_cases h : v ≤ vkceShellHiMax; · exact h
  · exact absurd ((vkce_merge_gtMax hv h0).mpr (by omega)) hf

private theorem vkce_shellRangeValid_bool_iff (sh : VkceShellDescModel) :
    (decide (sh.isCavity ≤ 1) &&
     decide (-vkceShellHiMax ≤ sh.vol6.hi) && decide (sh.vol6.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.vol6Err.hi) && decide (sh.vol6Err.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.area2Lo.hi) && decide (sh.area2Lo.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.area2Hi.hi) && decide (sh.area2Hi.hi ≤ vkceShellHiMax) &&
     decide (vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi) &&
     decide (vkceInUv sh.minX) && decide (vkceInUv sh.minY) &&
     decide (vkceInUv sh.minZ) && decide (vkceInUv sh.maxX) &&
     decide (vkceInUv sh.maxY) && decide (vkceInUv sh.maxZ) &&
     decide (sh.minX ≤ sh.maxX) && decide (sh.minY ≤ sh.maxY) &&
     decide (sh.minZ ≤ sh.maxZ)) = true ↔ VkceShellRangeValid sh := by
  unfold VkceShellRangeValid
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩,
      a11⟩, a12⟩, a13⟩, a14⟩, a15⟩, a16⟩, a17⟩, a18⟩, a19⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩,
      a11⟩, a12⟩, a13⟩, a14⟩, a15⟩, a16⟩, a17⟩, a18⟩, a19⟩

private theorem vkce_shellRangeValid_bool_false {sh : VkceShellDescModel}
    (h : ¬ VkceShellRangeValid sh) :
    (decide (sh.isCavity ≤ 1) &&
     decide (-vkceShellHiMax ≤ sh.vol6.hi) && decide (sh.vol6.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.vol6Err.hi) && decide (sh.vol6Err.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.area2Lo.hi) && decide (sh.area2Lo.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.area2Hi.hi) && decide (sh.area2Hi.hi ≤ vkceShellHiMax) &&
     decide (vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi) &&
     decide (vkceInUv sh.minX) && decide (vkceInUv sh.minY) &&
     decide (vkceInUv sh.minZ) && decide (vkceInUv sh.maxX) &&
     decide (vkceInUv sh.maxY) && decide (vkceInUv sh.maxZ) &&
     decide (sh.minX ≤ sh.maxX) && decide (sh.minY ≤ sh.maxY) &&
     decide (sh.minZ ≤ sh.maxZ)) = false := by
  cases hB : (decide (sh.isCavity ≤ 1) &&
     decide (-vkceShellHiMax ≤ sh.vol6.hi) && decide (sh.vol6.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.vol6Err.hi) && decide (sh.vol6Err.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.area2Lo.hi) && decide (sh.area2Lo.hi ≤ vkceShellHiMax) &&
     decide (0 ≤ sh.area2Hi.hi) && decide (sh.area2Hi.hi ≤ vkceShellHiMax) &&
     decide (vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi) &&
     decide (vkceInUv sh.minX) && decide (vkceInUv sh.minY) &&
     decide (vkceInUv sh.minZ) && decide (vkceInUv sh.maxX) &&
     decide (vkceInUv sh.maxY) && decide (vkceInUv sh.maxZ) &&
     decide (sh.minX ≤ sh.maxX) && decide (sh.minY ≤ sh.maxY) &&
     decide (sh.minZ ≤ sh.maxZ))
  · rfl
  · exact absurd ((vkce_shellRangeValid_bool_iff sh).mp hB) h

/-- Helper 17a: single 128-bit `(lo, hi) += (slo, shi)` carry join step (used 4x per shell). -/
private theorem vkce_merge_carry_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {acc : Int} {s : VkabI128Model} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAcc : vkceInI128 acc) (hsLo : s.lo < 2 ^ 64)
    (hk :
      let nLo := BitVec.ofNat 64 (vkabI128OfInt acc).lo + BitVec.ofNat 64 s.lo
      let c : BitVec 64 := if nLo.ult (BitVec.ofNat 64 s.lo) then 1 else 0
      wp Γ Q X (k (c, ())) m) :
    let nLo := BitVec.ofNat 64 (vkabI128OfInt acc).lo + BitVec.ofNat 64 s.lo
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons k Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                      args := (Arg.var nLo, Arg.var (BitVec.ofNat 64 s.lo), ()) } fun cmp =>
          Expr.jnz (Arg.var cmp.1)
            (Expr.jump Js.1 (Arg.imm 1, ()))
            (Expr.jump Js.1 (Arg.imm 0, ())))) m := by
  dsimp only
  let nLo := BitVec.ofNat 64 (vkabI128OfInt acc).lo + BitVec.ofNat 64 s.lo
  let c : BitVec 64 := if nLo.ult (BitVec.ofNat 64 s.lo) then 1 else 0
  have hLo64 := (vkce_i128_ofInt_range hAcc).1
  have hnLoNat : nLo.toNat = ((vkabI128OfInt acc).lo + s.lo) % 2 ^ 64 := by
    dsimp only [nLo]; rw [BitVec.toNat_add, vkce_bv64_ofNat_toNat hLo64, vkce_bv64_ofNat_toNat hsLo]
  apply wp_join_group (ts := [i64]) (P := fun (cv, ()) ml => m = ml ∧ cv = c)
  · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk
  · intro _ _; sym =>
      fsteps_nogrp
      · ftactic =>
          refine ⟨rfl, ?_⟩
          have hUlt : nLo.ult (BitVec.ofNat 64 s.lo) = true := by
            rw [BitVec.ult_iff_toNat_lt, hnLoNat, BitVec.toNat_ofNat]; exact hc
          dsimp only [c]; rw [hUlt]; rfl
      · ftactic =>
          refine ⟨rfl, ?_⟩
          have hUlt : nLo.ult (BitVec.ofNat 64 s.lo) = false := by
            cases hU : nLo.ult (BitVec.ofNat 64 s.lo)
            · rfl
            · have := BitVec.ult_iff_toNat_lt.mp hU
              rw [hnLoNat, BitVec.toNat_ofNat] at this; exact absurd this hc
          dsimp only [c]; rw [hUlt]; rfl

/-- Helper 17b: unpack `VkceWord64Slots p 18` and write all 18 words of `VkceMergedSolidAt`. -/
private theorem vkce_merge_write_out_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {pOut : BitVec 64} {v6 err al ah mnX mnY mnZ mxX mxY mxZ : Int} {nOut nCav : Nat}
    (hAdd : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hSub : Γ.Has "brep_vkce_sub_i128" vkceSubI128Spec)
    (hV6 : -(2 ^ 125 : Int) ≤ v6 ∧ v6 ≤ 2 ^ 125)
    (hErr : 0 ≤ err ∧ err ≤ 2 ^ 125)
    (hAl : 0 ≤ al ∧ al ≤ 2 ^ 125) (hAh : 0 ≤ ah ∧ ah ≤ 2 ^ 125)
    (hMnX : vkceInI64 mnX) (hMnY : vkceInI64 mnY) (hMnZ : vkceInI64 mnZ)
    (hMxX : vkceInI64 mxX) (hMxY : vkceInI64 mxY) (hMxZ : vkceInI64 mxZ)
    (hOut64 : nOut < 2 ^ 64) (hCav64 : nCav < 2 ^ 64)
    (hSlots : (VkceWord64Slots pOut 18 ⋆ Eq mR) m)
    (hOk : ∀ m',
      (VkceMergedSolidAt pOut
        { totalVol6 := vkabI128OfInt v6
          totalVol6Lo := vkabI128OfInt (v6 - err)
          totalVol6Hi := vkabI128OfInt (v6 + err)
          totalArea2Lo := vkabI128OfInt al
          totalArea2Hi := vkabI128OfInt ah
          minX := mnX, minY := mnY, minZ := mnZ
          maxX := mxX, maxY := mxY, maxZ := mxZ
          nOuter := nOut, nCavity := nCav } ⋆ Eq mR) m' →
      Q (1#64, ()) m') :
    let vLo := BitVec.ofNat 64 (vkabI128OfInt v6).lo
    let vHi := BitVec.ofInt 64 (vkabI128OfInt v6).hi
    let eLo := BitVec.ofNat 64 (vkabI128OfInt err).lo
    let eHi := BitVec.ofInt 64 (vkabI128OfInt err).hi
    let alLo := BitVec.ofNat 64 (vkabI128OfInt al).lo
    let alHi := BitVec.ofInt 64 (vkabI128OfInt al).hi
    let ahLo := BitVec.ofNat 64 (vkabI128OfInt ah).lo
    let ahHi := BitVec.ofInt 64 (vkabI128OfInt ah).hi
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var vLo) (Arg.var pOut) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 8,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var vHi) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 16,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var vLo) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 24,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var vHi) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 16,
         ()) } fun p =>
       Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_sub_i128"
         (Arg.var p.1, Arg.var eLo, Arg.var eHi, ()) fun _ =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 32,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var vLo) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 40,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var vHi) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 32,
         ()) } fun p =>
       Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_add_i128"
         (Arg.var p.1, Arg.var eLo, Arg.var eHi, ()) fun _ =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 48,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var alLo) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 56,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var alHi) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 64,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var ahLo) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 72,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var ahHi) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 80,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnX)) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 88,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnY)) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 96,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnZ)) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 104,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxX)) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 112,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxY)) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 120,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxZ)) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 128,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nOut)) (Arg.var p.1) <|
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut, Arg.imm 136,
         ()) } fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nCav)) (Arg.var p.1) <|
       Expr.ret (Arg.imm 1, ())) m := by
  dsimp only
  have hV6R := vkce_i128_ofInt_range (v := v6) ⟨by omega, by omega⟩
  have hErrR := vkce_i128_ofInt_range (v := err) ⟨by omega, by omega⟩
  have hAlR := vkce_i128_ofInt_range (v := al) ⟨by omega, by omega⟩
  have hAhR := vkce_i128_ofInt_range (v := ah) ⟨by omega, by omega⟩
  have hV6Val := vkce_i128_val_ofInt (v := v6) ⟨by omega, by omega⟩
  have hErrVal := vkce_i128_val_ofInt (v := err) ⟨by omega, by omega⟩
  have hErrRe : (BitVec.ofInt 64 (vkabI128OfInt err).hi).toInt * 2 ^ 64 +
      ((BitVec.ofNat 64 (vkabI128OfInt err).lo).toNat : Int) = err := by
    rw [vkce_bv64_ofInt_toInt hErrR.2, vkce_bv64_ofNat_toNat hErrR.1]; exact hErrVal
  have hUnpSlot : ∀ {q : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {mx : Mem 64},
      (VkceWord64Slots q (n + 1) ⋆ P) mx →
      ∃ w, (cell64 q w ⋆ VkceWord64Slots (q + 8#64) n ⋆ P) mx := by
    intro q n P mx hq
    obtain ⟨ma, mb, hua, hdja, hS, hP⟩ := sep_iff.mp hq
    obtain ⟨m1, m2, hu1, hdj1, ⟨w, hw⟩, hRest⟩ := sep_iff.mp hS
    have h0 : ((cell64 q w ⋆ VkceWord64Slots (q + 8#64) n) ⋆ P) mx :=
      sep_iff.mpr ⟨ma, mb, hua, hdja, sep_iff.mpr ⟨m1, m2, hu1, hdj1, hw, hRest⟩, hP⟩
    exact ⟨w, by fperm h0⟩
  have hAddC : ∀ (a b : BitVec 64), pOut + a + b = pOut + (a + b) := fun a b => BitVec.add_assoc ..
  obtain ⟨w0, h0⟩ := hUnpSlot hSlots
  obtain ⟨w1, h1⟩ := hUnpSlot (fperm% h0 : (VkceWord64Slots (pOut + 8#64) 17 ⋆ _) m)
  rw [hAddC] at h1
  obtain ⟨w2, h2⟩ := hUnpSlot (fperm% h1 : (VkceWord64Slots (pOut + 16#64) 16 ⋆ _) m)
  rw [hAddC] at h2
  obtain ⟨w3, h3⟩ := hUnpSlot (fperm% h2 : (VkceWord64Slots (pOut + 24#64) 15 ⋆ _) m)
  rw [hAddC] at h3
  obtain ⟨w4, h4⟩ := hUnpSlot (fperm% h3 : (VkceWord64Slots (pOut + 32#64) 14 ⋆ _) m)
  rw [hAddC] at h4
  obtain ⟨w5, h5⟩ := hUnpSlot (fperm% h4 : (VkceWord64Slots (pOut + 40#64) 13 ⋆ _) m)
  rw [hAddC] at h5
  obtain ⟨w6, h6⟩ := hUnpSlot (fperm% h5 : (VkceWord64Slots (pOut + 48#64) 12 ⋆ _) m)
  rw [hAddC] at h6
  obtain ⟨w7, h7⟩ := hUnpSlot (fperm% h6 : (VkceWord64Slots (pOut + 56#64) 11 ⋆ _) m)
  rw [hAddC] at h7
  obtain ⟨w8, h8⟩ := hUnpSlot (fperm% h7 : (VkceWord64Slots (pOut + 64#64) 10 ⋆ _) m)
  rw [hAddC] at h8
  obtain ⟨w9, h9⟩ := hUnpSlot (fperm% h8 : (VkceWord64Slots (pOut + 72#64) 9 ⋆ _) m)
  rw [hAddC] at h9
  obtain ⟨w10, h10⟩ := hUnpSlot (fperm% h9 : (VkceWord64Slots (pOut + 80#64) 8 ⋆ _) m)
  rw [hAddC] at h10
  obtain ⟨w11, h11⟩ := hUnpSlot (fperm% h10 : (VkceWord64Slots (pOut + 88#64) 7 ⋆ _) m)
  rw [hAddC] at h11
  obtain ⟨w12, h12⟩ := hUnpSlot (fperm% h11 : (VkceWord64Slots (pOut + 96#64) 6 ⋆ _) m)
  rw [hAddC] at h12
  obtain ⟨w13, h13⟩ := hUnpSlot (fperm% h12 : (VkceWord64Slots (pOut + 104#64) 5 ⋆ _) m)
  rw [hAddC] at h13
  obtain ⟨w14, h14⟩ := hUnpSlot (fperm% h13 : (VkceWord64Slots (pOut + 112#64) 4 ⋆ _) m)
  rw [hAddC] at h14
  obtain ⟨w15, h15⟩ := hUnpSlot (fperm% h14 : (VkceWord64Slots (pOut + 120#64) 3 ⋆ _) m)
  rw [hAddC] at h15
  obtain ⟨w16, h16⟩ := hUnpSlot (fperm% h15 : (VkceWord64Slots (pOut + 128#64) 2 ⋆ _) m)
  rw [hAddC] at h16
  obtain ⟨w17, h17⟩ := hUnpSlot (fperm% h16 : (VkceWord64Slots (pOut + 136#64) 1 ⋆ _) m)
  have h17' : (cell64 pOut w0 ⋆ cell64 (pOut + 8#64) w1 ⋆ cell64 (pOut + 16#64) w2 ⋆
      cell64 (pOut + 24#64) w3 ⋆ cell64 (pOut + 32#64) w4 ⋆ cell64 (pOut + 40#64) w5 ⋆
      cell64 (pOut + 48#64) w6 ⋆ cell64 (pOut + 56#64) w7 ⋆ cell64 (pOut + 64#64) w8 ⋆
      cell64 (pOut + 72#64) w9 ⋆ cell64 (pOut + 80#64) w10 ⋆ cell64 (pOut + 88#64) w11 ⋆
      cell64 (pOut + 96#64) w12 ⋆ cell64 (pOut + 104#64) w13 ⋆ cell64 (pOut + 112#64) w14 ⋆
      cell64 (pOut + 120#64) w15 ⋆ cell64 (pOut + 128#64) w16 ⋆ cell64 (pOut + 136#64) w17 ⋆
      Eq mR) m := by
    have hEmp : ∀ {P : Mem 64 → Prop} {mx : Mem 64},
        (VkceWord64Slots (pOut + 136#64 + 8#64) 0 ⋆ P) mx → P mx := by
      intro P mx h; unfold VkceWord64Slots at h; fperm h
    exact hEmp (fperm% h17)
  clear hSlots h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have hOkH : VkceHold _ := ⟨hOk⟩; clear hOk
  obtain ⟨o0, s0⟩ :=
    store_cell64 (BitVec.ofNat 64 (vkabI128OfInt v6).lo) (fperm% h17' : (cell64 pOut _ ⋆ _) m)
  obtain ⟨o1, s1⟩ :=
    store_cell64 (BitVec.ofInt 64 (vkabI128OfInt v6).hi) (fperm% s0 : (cell64 (pOut + 8#64) _ ⋆
      _) _)
  obtain ⟨o2, s2⟩ :=
    store_cell64 (BitVec.ofNat 64 (vkabI128OfInt v6).lo) (fperm% s1 : (cell64 (pOut + 16#64) _ ⋆
      _) _)
  obtain ⟨o3, s3⟩ :=
    store_cell64 (BitVec.ofInt 64 (vkabI128OfInt v6).hi) (fperm% s2 : (cell64 (pOut + 24#64) _ ⋆
      _) _)
  have hP0 := vkce_i128_pack_m (q := pOut) hV6R.1 hV6R.2 (fperm% s3)
  have hP1 := vkce_i128_pack_m (q := pOut + 16#64) hV6R.1 hV6R.2 (by rw [hAddC]; fperm hP0)
  have hP1H : VkceHold _ := ⟨hP1⟩
  clear h17' s0 s1 s2 s3 hP0 hP1
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o0
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o1
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o2
    fsteps_nogrp; ftactic => apply vkce_wp_store64 o3
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val, vkceSubI128Spec]
      refine ⟨vkabI128OfInt v6, _, by rw [hV6Val, hErrRe]; constructor <;> omega, hP1H.val,
        fun m1 hM1 => ?_⟩
      rw [hV6Val, hErrRe] at hM1; clear hP1H
      obtain ⟨o4, s4⟩ :=
        store_cell64 (BitVec.ofNat 64 (vkabI128OfInt v6).lo) (fperm% hM1 : (cell64 (pOut +
          32#64) _ ⋆ _) m1)
      obtain ⟨o5, s5⟩ :=
        store_cell64 (BitVec.ofInt 64 (vkabI128OfInt v6).hi) (fperm% s4 : (cell64 (pOut + 40#64) _ ⋆
          _) _)
      have hP2 := vkce_i128_pack_m (q := pOut + 32#64) hV6R.1 hV6R.2 (by rw [hAddC]; fperm s5)
      have hP2H : VkceHold _ := ⟨hP2⟩
      clear hM1 s4 s5 hP2
      sym =>
        fsteps_nogrp; ftactic => apply vkce_wp_store64 o4
        fsteps_nogrp; ftactic => apply vkce_wp_store64 o5
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, vkceAddI128Spec]
          refine ⟨vkabI128OfInt v6, _, by rw [hV6Val, hErrRe]; constructor <;> omega, hP2H.val,
            fun m2 hM2 => ?_⟩
          rw [hV6Val, hErrRe] at hM2; clear hP2H
          obtain ⟨o6, s6⟩ :=
            store_cell64 (BitVec.ofNat 64 (vkabI128OfInt al).lo) (fperm% hM2 : (cell64 (pOut +
              48#64) _ ⋆ _) m2)
          obtain ⟨o7, s7⟩ :=
            store_cell64 (BitVec.ofInt 64 (vkabI128OfInt al).hi) (fperm% s6 : (cell64 (pOut +
              56#64) _ ⋆ _) _)
          obtain ⟨o8, s8⟩ :=
            store_cell64 (BitVec.ofNat 64 (vkabI128OfInt ah).lo) (fperm% s7 : (cell64 (pOut +
              64#64) _ ⋆ _) _)
          obtain ⟨o9, s9⟩ :=
            store_cell64 (BitVec.ofInt 64 (vkabI128OfInt ah).hi) (fperm% s8 : (cell64 (pOut +
              72#64) _ ⋆ _) _)
          obtain ⟨o10, s10⟩ :=
            store_cell64 (BitVec.ofInt 64 mnX) (fperm% s9 : (cell64 (pOut + 80#64) _ ⋆ _) _)
          obtain ⟨o11, s11⟩ :=
            store_cell64 (BitVec.ofInt 64 mnY) (fperm% s10 : (cell64 (pOut + 88#64) _ ⋆ _) _)
          obtain ⟨o12, s12⟩ :=
            store_cell64 (BitVec.ofInt 64 mnZ) (fperm% s11 : (cell64 (pOut + 96#64) _ ⋆ _) _)
          obtain ⟨o13, s13⟩ :=
            store_cell64 (BitVec.ofInt 64 mxX) (fperm% s12 : (cell64 (pOut + 104#64) _ ⋆ _) _)
          obtain ⟨o14, s14⟩ :=
            store_cell64 (BitVec.ofInt 64 mxY) (fperm% s13 : (cell64 (pOut + 112#64) _ ⋆ _) _)
          obtain ⟨o15, s15⟩ :=
            store_cell64 (BitVec.ofInt 64 mxZ) (fperm% s14 : (cell64 (pOut + 120#64) _ ⋆ _) _)
          obtain ⟨o16, s16⟩ :=
            store_cell64 (BitVec.ofNat 64 nOut) (fperm% s15 : (cell64 (pOut + 128#64) _ ⋆ _) _)
          obtain ⟨o17, s17⟩ :=
            store_cell64 (BitVec.ofNat 64 nCav) (fperm% s16 : (cell64 (pOut + 136#64) _ ⋆ _) _)
          have hP3 := vkce_i128_pack_m (q := pOut + 48#64) hAlR.1 hAlR.2 (by rw [hAddC]; fperm s17)
          have hP4 := vkce_i128_pack_m (q := pOut + 64#64) hAhR.1 hAhR.2 (by rw [hAddC]; fperm hP3)
          have hAll := (fperm% hP4 : ((VkceI128At pOut (vkabI128OfInt v6) ⋆
              VkceI128At (pOut + 16#64) (vkabI128OfInt (v6 - err)) ⋆
              VkceI128At (pOut + 32#64) (vkabI128OfInt (v6 + err)) ⋆
              VkceI128At (pOut + 48#64) (vkabI128OfInt al) ⋆
              VkceI128At (pOut + 64#64) (vkabI128OfInt ah) ⋆
              cell64 (pOut + 80#64) (BitVec.ofInt 64 mnX) ⋆
                cell64 (pOut + 88#64) (BitVec.ofInt 64 mnY) ⋆
              cell64 (pOut + 96#64) (BitVec.ofInt 64 mnZ) ⋆
                cell64 (pOut + 104#64) (BitVec.ofInt 64 mxX) ⋆
              cell64 (pOut + 112#64) (BitVec.ofInt 64 mxY) ⋆
                cell64 (pOut + 120#64) (BitVec.ofInt 64 mxZ) ⋆
              cell64 (pOut + 128#64) (BitVec.ofNat 64 nOut) ⋆
                cell64 (pOut + 136#64) (BitVec.ofNat 64 nCav)) ⋆
              Eq mR) _)
          obtain ⟨ma, mb, hu, hdj, hS, hR⟩ := sep_iff.mp hAll
          have hFin : (VkceMergedSolidAt pOut
              { totalVol6 := vkabI128OfInt v6, totalVol6Lo := vkabI128OfInt (v6 - err),
                totalVol6Hi := vkabI128OfInt (v6 + err), totalArea2Lo := vkabI128OfInt al,
                totalArea2Hi := vkabI128OfInt ah, minX := mnX, minY := mnY, minZ := mnZ,
                maxX := mxX, maxY := mxY, maxZ := mxZ, nOuter := nOut, nCavity := nCav } ⋆ Eq mR)
              (ma.union mb) :=
            sep_iff.mpr ⟨ma, mb, rfl, hdj, ⟨hMnX, hMnY, hMnZ, hMxX, hMxY, hMxZ, hOut64, hCav64, hS⟩,
              hR⟩
          rw [hu] at hFin
          clear hM2 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 hP3 hP4 hAll hS hR
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o6
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o7
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o8
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o9
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o10
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o11
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o12
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o13
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o14
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o15
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o16
            fsteps_nogrp; ftactic => apply vkce_wp_store64 o17
            fsteps_nogrp
            ftactic => exact hOkH.val _ hFin

/-- Helper 17c: `if (n_outer == 0)` outer AABB update block (6-var join in forward order). -/
private theorem vkce_merge_outer_aabb_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mnX mnY mnZ mxX mxY mxZ sx0 sy0 sz0 sx1 sy1 sz1 : Int} {nOut : Nat}
    {k : Tup Val [i64, i64, i64, i64, i64, i64] → Expr Val Cont [i64]}
    (hMnX : vkceInI64 mnX) (hMnY : vkceInI64 mnY) (hMnZ : vkceInI64 mnZ)
    (hMxX : vkceInI64 mxX) (hMxY : vkceInI64 mxY) (hMxZ : vkceInI64 mxZ)
    (hsx0 : vkceInI64 sx0) (hsy0 : vkceInI64 sy0) (hsz0 : vkceInI64 sz0)
    (hsx1 : vkceInI64 sx1) (hsy1 : vkceInI64 sy1) (hsz1 : vkceInI64 sz1)
    (hnOut64 : nOut < 2 ^ 64)
    (hk :
      let mnX' := if nOut = 0 then sx0 else if sx0 < mnX then sx0 else mnX
      let mnY' := if nOut = 0 then sy0 else if sy0 < mnY then sy0 else mnY
      let mnZ' := if nOut = 0 then sz0 else if sz0 < mnZ then sz0 else mnZ
      let mxX' := if nOut = 0 then sx1 else if mxX < sx1 then sx1 else mxX
      let mxY' := if nOut = 0 then sy1 else if mxY < sy1 then sy1 else mxY
      let mxZ' := if nOut = 0 then sz1 else if mxZ < sz1 then sz1 else mxZ
      wp Γ Q X (k (BitVec.ofInt 64 mnX', BitVec.ofInt 64 mnY', BitVec.ofInt 64 mnZ',
        BitVec.ofInt 64 mxX', BitVec.ofInt 64 mxY', BitVec.ofInt 64 mxZ', ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
        (fun _ => Blocks.cons k Blocks.nil)
        (fun Jo =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 nOut), Arg.imm 0, ()) } fun c0 =>
          Expr.jnz (Arg.var c0.1)
            (Expr.jump Jo.1 (Arg.var (BitVec.ofInt 64 sx0), Arg.var (BitVec.ofInt 64 sy0),
              Arg.var (BitVec.ofInt 64 sz0), Arg.var (BitVec.ofInt 64 sx1),
              Arg.var (BitVec.ofInt 64 sy1), Arg.var (BitVec.ofInt 64 sz1), ()))
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun bx0 =>
                Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun by0 =>
                    Expr.group (sig := [[i64]])
                      (fun _ => Blocks.cons (fun bz0 =>
                        Expr.group (sig := [[i64]])
                          (fun _ => Blocks.cons (fun bx1 =>
                            Expr.group (sig := [[i64]])
                              (fun _ => Blocks.cons (fun by1 =>
                                Expr.group (sig := [[i64]])
                                  (fun _ => Blocks.cons (fun bz1 =>
                                    Expr.jump Jo.1 (Arg.var bx0.1, Arg.var by0.1, Arg.var bz0.1,
                                      Arg.var bx1.1, Arg.var by1.1, Arg.var bz1.1, ())) Blocks.nil)
                                  (fun J => Expr.let_
                                    { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                      args := (Arg.var (BitVec.ofInt 64 sz1),
                                        Arg.var (BitVec.ofInt 64 mxZ), ()) } fun c =>
                                    Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64
                                      sz1), ()))
                                      (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxZ),
                                        ())))) Blocks.nil)
                              (fun J => Expr.let_
                                { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                  args := (Arg.var (BitVec.ofInt 64 sy1),
                                    Arg.var (BitVec.ofInt 64 mxY), ()) } fun c =>
                                Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64
                                  sy1), ()))
                                  (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxY), ())))) Blocks.nil)
                          (fun J => Expr.let_
                            { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                              args := (Arg.var (BitVec.ofInt 64 sx1), Arg.var (BitVec.ofInt 64 mxX),
                                ()) } fun c =>
                            Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 sx1),
                              ()))
                              (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxX), ())))) Blocks.nil)
                      (fun J => Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 sz0), Arg.var (BitVec.ofInt 64 mnZ),
                            ()) } fun c =>
                        Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 sz0), ()))
                          (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnZ), ())))) Blocks.nil)
                  (fun J => Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                      args := (Arg.var (BitVec.ofInt 64 sy0), Arg.var (BitVec.ofInt 64 mnY),
                        ()) } fun c =>
                    Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 sy0), ()))
                      (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnY), ())))) Blocks.nil)
              (fun J => Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                  args := (Arg.var (BitVec.ofInt 64 sx0), Arg.var (BitVec.ofInt 64 mnX),
                    ()) } fun c =>
                Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 sx0), ()))
                  (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnX), ())))))) m := by
  let mnX' := if nOut = 0 then sx0 else if sx0 < mnX then sx0 else mnX
  let mnY' := if nOut = 0 then sy0 else if sy0 < mnY then sy0 else mnY
  let mnZ' := if nOut = 0 then sz0 else if sz0 < mnZ then sz0 else mnZ
  let mxX' := if nOut = 0 then sx1 else if mxX < sx1 then sx1 else mxX
  let mxY' := if nOut = 0 then sy1 else if mxY < sy1 then sy1 else mxY
  let mxZ' := if nOut = 0 then sz1 else if mxZ < sz1 then sz1 else mxZ
  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
    (P := fun (bx0, by0, bz0, bx1, by1, bz1, ()) ml => m = ml ∧
      bx0 = BitVec.ofInt 64 mnX' ∧ by0 = BitVec.ofInt 64 mnY' ∧ bz0 = BitVec.ofInt 64 mnZ' ∧
      bx1 = BitVec.ofInt 64 mxX' ∧ by1 = BitVec.ofInt 64 mxY' ∧ bz1 = BitVec.ofInt 64 mxZ')
  · rintro _ ⟨_, _, _, _, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact hk
  · intro _ _; sym =>
      fsteps_nogrp
      · ftactic =>
          have h0 : nOut = 0 := by
            have := congrArg BitVec.toNat hc; rw [vkce_bv64_ofNat_toNat hnOut64] at this; exact this
          exact ⟨rfl, by simp [mnX', h0], by simp [mnY', h0], by simp [mnZ', h0],
            by simp [mxX', h0], by simp [mxY', h0], by simp [mxZ', h0]⟩
      · ftactic =>
          have hNe : nOut ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
          have hMin : ∀ (a b : Int) (ha : vkceInI64 a) (hb : vkceInI64 b)
              (k1 : Tup Val [i64] → Expr Val Cont [i64]),
              wp Γ Q X (k1 (BitVec.ofInt 64 (if a < b then a else b), ())) m →
              wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k1 Blocks.nil)
                (fun J => Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b),
                      ()) } fun c =>
                  Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 a), ()))
                    (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 b), ())))) m := by
            intro a b ha hb k1 hk1
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧
              v = BitVec.ofInt 64 (if a < b then a else b))
            · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk1
            · intro _ _; sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, by rw [ite_eq_left ((vkce_bv64_slt_iff ha hb).mp hc)]⟩
                · ftactic =>
                    have hGe : ¬ a < b := fun h => by
                      have := (vkce_bv64_slt_iff ha hb).mpr h; rw [this] at hc; cases hc
                    exact ⟨rfl, by rw [ite_eq_right hGe]⟩
          have hMax : ∀ (a b : Int) (ha : vkceInI64 a) (hb : vkceInI64 b)
              (k1 : Tup Val [i64] → Expr Val Cont [i64]),
              wp Γ Q X (k1 (BitVec.ofInt 64 (if b < a then a else b), ())) m →
              wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k1 Blocks.nil)
                (fun J => Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b),
                      ()) } fun c =>
                  Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 a), ()))
                    (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 b), ())))) m := by
            intro a b ha hb k1 hk1
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧
              v = BitVec.ofInt 64 (if b < a then a else b))
            · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk1
            · intro _ _; sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, by rw [ite_eq_left ((vkce_bv64_slt_iff hb ha).mp hc)]⟩
                · ftactic =>
                    have hLe : ¬ b < a := fun h => by
                      have := (vkce_bv64_slt_iff hb ha).mpr h;
                      rw [this] at hc; cases hc
                    exact ⟨rfl, by rw [ite_eq_right hLe]⟩
          apply hMin sx0 mnX hsx0 hMnX
          apply hMin sy0 mnY hsy0 hMnY
          apply hMin sz0 mnZ hsz0 hMnZ
          apply hMax sx1 mxX hsx1 hMxX
          apply hMax sy1 mxY hsy1 hMxY
          apply hMax sz1 mxZ hsz1 hMxZ
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, by simp [mnX', hNe], by simp [mnY', hNe], by simp [mnZ', hNe],
              by simp [mxX', hNe], by simp [mxY', hNe], by simp [mxZ', hNe]⟩

/-- Helper 17d: Pass 1 single-shell validation + outer/cavity check + 4x 128-bit carry updates. -/
private theorem vkce_merge_pass1_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {kBv : BitVec 64} {sh : VkceShellDescModel}
    {v6 err al ah mnX mnY mnZ mxX mxY mxZ : Int} {nOut nCav : Nat}
    {J1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64,
                i64, i64, i64, i64, i64, i64, i64, i64]}
    (hkLt : kBv.toNat < 1024)
    (hvLo : -(kBv.toNat : Int) * 2 ^ 115 ≤ v6) (hvHi : v6 ≤ (kBv.toNat : Int) * 2 ^ 115)
    (heLo : 0 ≤ err) (heHi : err ≤ (kBv.toNat : Int) * 2 ^ 115)
    (halLo : 0 ≤ al) (halHi : al ≤ (kBv.toNat : Int) * 2 ^ 115)
    (hahLo : 0 ≤ ah) (hahHi : ah ≤ (kBv.toNat : Int) * 2 ^ 115)
    (hVsh : VkceShellRangeValid sh)
    (hsvLo : sh.vol6.lo < 2 ^ 64) (hseLo : sh.vol6Err.lo < 2 ^ 64)
    (hsalLo : sh.area2Lo.lo < 2 ^ 64) (hsahLo : sh.area2Hi.lo < 2 ^ 64)
    (hNext :
      J1 (BitVec.ofNat 64 (vkabI128OfInt (v6 + vkabI128Val sh.vol6)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (v6 + vkabI128Val sh.vol6)).hi,
          BitVec.ofNat 64 (vkabI128OfInt (err + vkabI128Val sh.vol6Err)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (err + vkabI128Val sh.vol6Err)).hi,
          BitVec.ofNat 64 (vkabI128OfInt (al + vkabI128Val sh.area2Lo)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (al + vkabI128Val sh.area2Lo)).hi,
          BitVec.ofNat 64 (vkabI128OfInt (ah + vkabI128Val sh.area2Hi)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (ah + vkabI128Val sh.area2Hi)).hi,
          BitVec.ofInt 64 mnX, BitVec.ofInt 64 mnY, BitVec.ofInt 64 mnZ,
          BitVec.ofInt 64 mxX, BitVec.ofInt 64 mxY, BitVec.ofInt 64 mxZ,
          BitVec.ofNat 64 nOut, BitVec.ofNat 64 nCav, kBv + (1 : BitVec 64), ()) m) :
    let vLo := BitVec.ofNat 64 (vkabI128OfInt v6).lo
    let vHi := BitVec.ofInt 64 (vkabI128OfInt v6).hi
    let eLo := BitVec.ofNat 64 (vkabI128OfInt err).lo
    let eHi := BitVec.ofInt 64 (vkabI128OfInt err).hi
    let alLo := BitVec.ofNat 64 (vkabI128OfInt al).lo
    let alHi := BitVec.ofInt 64 (vkabI128OfInt al).hi
    let ahLo := BitVec.ofNat 64 (vkabI128OfInt ah).lo
    let ahHi := BitVec.ofInt 64 (vkabI128OfInt ah).hi
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vLo,
        Arg.var (BitVec.ofNat 64 sh.vol6.lo), ()) } fun nvLo =>
       Expr.group (sig := [[i64]])
         (fun _ => Blocks.cons (fun vc =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vHi,
             Arg.var (BitVec.ofInt 64 sh.vol6.hi), ()) } fun vh1 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vh1.1,
             Arg.var vc.1, ()) } fun vh2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var eLo,
             Arg.var (BitVec.ofNat 64 sh.vol6Err.lo), ()) } fun neLo =>
           Expr.group (sig := [[i64]])
             (fun _ => Blocks.cons (fun ec =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var eHi,
                 Arg.var (BitVec.ofInt 64 sh.vol6Err.hi), ()) } fun eh1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var eh1.1,
                 Arg.var ec.1, ()) } fun eh2 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var alLo,
                 Arg.var (BitVec.ofNat 64 sh.area2Lo.lo), ()) } fun nalLo =>
               Expr.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun alc =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var alHi,
                     Arg.var (BitVec.ofInt 64 sh.area2Lo.hi), ()) } fun alh1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var alh1.1,
                     Arg.var alc.1, ()) } fun alh2 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ahLo,
                     Arg.var (BitVec.ofNat 64 sh.area2Hi.lo), ()) } fun nahLo =>
                   Expr.group (sig := [[i64]])
                     (fun _ => Blocks.cons (fun ahc =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ahHi,
                         Arg.var (BitVec.ofInt 64 sh.area2Hi.hi), ()) } fun ahh1 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                         (Arg.var ahh1.1, Arg.var ahc.1, ()) } fun ahh2 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kBv,
                         Arg.imm 1, ()) } fun kn =>
                       Expr.jump J1 (Arg.var nvLo.1, Arg.var vh2.1, Arg.var neLo.1, Arg.var eh2.1,
                         Arg.var nalLo.1, Arg.var alh2.1, Arg.var nahLo.1, Arg.var ahh2.1,
                         Arg.var (BitVec.ofInt 64 mnX), Arg.var (BitVec.ofInt 64 mnY),
                           Arg.var (BitVec.ofInt 64 mnZ),
                         Arg.var (BitVec.ofInt 64 mxX), Arg.var (BitVec.ofInt 64 mxY),
                           Arg.var (BitVec.ofInt 64 mxZ),
                         Arg.var (BitVec.ofNat 64 nOut), Arg.var (BitVec.ofNat 64 nCav),
                           Arg.var kn.1, ())) Blocks.nil)
                     (fun J => Expr.let_
                       { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                         args := (Arg.var nahLo.1, Arg.var (BitVec.ofNat 64 sh.area2Hi.lo),
                           ()) } fun c =>
                       Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1,
                         ())) (Expr.jump J.1 (Arg.imm 0, ())))) Blocks.nil)
                 (fun J => Expr.let_
                   { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                     args := (Arg.var nalLo.1, Arg.var (BitVec.ofNat 64 sh.area2Lo.lo),
                       ()) } fun c =>
                   Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1, ())) (Expr.jump J.1 (Arg.imm 0,
                     ())))) Blocks.nil)
             (fun J => Expr.let_
               { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                 args := (Arg.var neLo.1, Arg.var (BitVec.ofNat 64 sh.vol6Err.lo), ()) } fun c =>
               Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1, ())) (Expr.jump J.1 (Arg.imm 0,
                 ())))) Blocks.nil)
         (fun J => Expr.let_
           { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
             args := (Arg.var nvLo.1, Arg.var (BitVec.ofNat 64 sh.vol6.lo), ()) } fun c =>
           Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1, ())) (Expr.jump J.1 (Arg.imm 0,
             ())))) m := by
  dsimp only
  have hK : (kBv.toNat : Int) ≤ 1023 := by
    have h1 : (kBv.toNat : Int) ≤ (1023 : Nat) := Int.ofNat_le.mpr (by omega)
    exact h1
  have hV6In : vkceInI128 v6 := ⟨by omega, by omega⟩
  have hErrIn : vkceInI128 err := ⟨by omega, by omega⟩
  have hAlIn : vkceInI128 al := ⟨by omega, by omega⟩
  have hAhIn : vkceInI128 ah := ⟨by omega, by omega⟩
  have hsvB := vkce_shell_val_bound sh.vol6 hsvLo hVsh.2.1 hVsh.2.2.1
  have hseB := vkce_shell_nonneg_bound sh.vol6Err hseLo hVsh.2.2.2.1 hVsh.2.2.2.2.1
  have hsalB := vkce_shell_nonneg_bound sh.area2Lo hsalLo hVsh.2.2.2.2.2.1 hVsh.2.2.2.2.2.2.1
  have hsahB :=
    vkce_shell_nonneg_bound sh.area2Hi hsahLo hVsh.2.2.2.2.2.2.2.1 hVsh.2.2.2.2.2.2.2.2.1
  have hsvHiI : vkceInI64 sh.vol6.hi := by
    have := hVsh.2.1; have := hVsh.2.2.1; unfold vkceShellHiMax at *; constructor <;> omega
  have hseHiI : vkceInI64 sh.vol6Err.hi := by
    have := hVsh.2.2.2.1; have := hVsh.2.2.2.2.1; unfold vkceShellHiMax at *; constructor <;> omega
  have hsalHiI : vkceInI64 sh.area2Lo.hi := by
    have := hVsh.2.2.2.2.2.1; have := hVsh.2.2.2.2.2.2.1;
    unfold vkceShellHiMax at *; constructor <;> omega
  have hsahHiI : vkceInI64 sh.area2Hi.hi := by
    have := hVsh.2.2.2.2.2.2.2.1;
    have := hVsh.2.2.2.2.2.2.2.2.1; unfold vkceShellHiMax at *; constructor <;> omega
  have hC1 := vkce_i128_carry_add_exact v6 sh.vol6 hV6In hsvLo hsvHiI ⟨by omega, by omega⟩
  have hC2 := vkce_i128_carry_add_exact err sh.vol6Err hErrIn hseLo hseHiI ⟨by omega, by omega⟩
  have hC3 := vkce_i128_carry_add_exact al sh.area2Lo hAlIn hsalLo hsalHiI ⟨by omega, by omega⟩
  have hC4 := vkce_i128_carry_add_exact ah sh.area2Hi hAhIn hsahLo hsahHiI ⟨by omega, by omega⟩
  have hNextH : VkceHold _ := ⟨hNext⟩; clear hNext
  sym =>
    fsteps_nogrp
    ftactic =>
      apply vkce_merge_carry_step_wp hV6In hsvLo; dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          apply vkce_merge_carry_step_wp hErrIn hseLo; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              apply vkce_merge_carry_step_wp hAlIn hsalLo; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply vkce_merge_carry_step_wp hAhIn hsahLo; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      dsimp only at hC1 hC2 hC3 hC4
                      rw [hC1.2, hC1.1, hC2.2, hC2.1, hC3.2, hC3.1, hC4.2, hC4.1]
                      exact hNextH.val

/-- Helper 17d2: `if (cav == 0) { ... } else { ... }` 8-var join + 4x 128-bit carry updates. -/
private theorem vkce_merge_cav_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {kBv : BitVec 64} {sh : VkceShellDescModel}
    {v6 err al ah mnX mnY mnZ mxX mxY mxZ : Int} {nOut nCav : Nat}
    {J1 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64,
                i64, i64, i64, i64, i64, i64, i64, i64]}
    (hkLt : kBv.toNat < 1024)
    (hvLo : -(kBv.toNat : Int) * 2 ^ 115 ≤ v6) (hvHi : v6 ≤ (kBv.toNat : Int) * 2 ^ 115)
    (heLo : 0 ≤ err) (heHi : err ≤ (kBv.toNat : Int) * 2 ^ 115)
    (halLo : 0 ≤ al) (halHi : al ≤ (kBv.toNat : Int) * 2 ^ 115)
    (hahLo : 0 ≤ ah) (hahHi : ah ≤ (kBv.toNat : Int) * 2 ^ 115)
    (hMnX : vkceInUv mnX) (hMnY : vkceInUv mnY) (hMnZ : vkceInUv mnZ)
    (hMxX : vkceInUv mxX) (hMxY : vkceInUv mxY) (hMxZ : vkceInUv mxZ)
    (hnOut64 : nOut < 2 ^ 64)
    (hVsh : VkceShellRangeValid sh)
    (hsvLo : sh.vol6.lo < 2 ^ 64) (hseLo : sh.vol6Err.lo < 2 ^ 64)
    (hsalLo : sh.area2Lo.lo < 2 ^ 64) (hsahLo : sh.area2Hi.lo < 2 ^ 64)
    (hFailCav : ((sh.isCavity = 0 ∧ vkabI128Val sh.vol6 ≤ 0) ∨
      (sh.isCavity ≠ 0 ∧ 0 ≤ vkabI128Val sh.vol6)) → Q (6#64, ()) m)
    (hNext :
      let mnX' :=
        if sh.isCavity = 0 then (if nOut = 0 then sh.minX else if sh.minX <
          mnX then sh.minX else mnX) else mnX
      let mnY' :=
        if sh.isCavity = 0 then (if nOut = 0 then sh.minY else if sh.minY <
          mnY then sh.minY else mnY) else mnY
      let mnZ' :=
        if sh.isCavity = 0 then (if nOut = 0 then sh.minZ else if sh.minZ <
          mnZ then sh.minZ else mnZ) else mnZ
      let mxX' :=
        if sh.isCavity = 0 then (if nOut = 0 then sh.maxX else if mxX <
          sh.maxX then sh.maxX else mxX) else mxX
      let mxY' :=
        if sh.isCavity = 0 then (if nOut = 0 then sh.maxY else if mxY <
          sh.maxY then sh.maxY else mxY) else mxY
      let mxZ' :=
        if sh.isCavity = 0 then (if nOut = 0 then sh.maxZ else if mxZ <
          sh.maxZ then sh.maxZ else mxZ) else mxZ
      let nOut' := if sh.isCavity = 0 then nOut + 1 else nOut
      let nCav' := if sh.isCavity = 0 then nCav else nCav + 1
      ((sh.isCavity = 0 ∧ ¬ vkabI128Val sh.vol6 ≤ 0) ∨ (sh.isCavity ≠ 0 ∧
        ¬ 0 ≤ vkabI128Val sh.vol6)) →
      J1 (BitVec.ofNat 64 (vkabI128OfInt (v6 + vkabI128Val sh.vol6)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (v6 + vkabI128Val sh.vol6)).hi,
          BitVec.ofNat 64 (vkabI128OfInt (err + vkabI128Val sh.vol6Err)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (err + vkabI128Val sh.vol6Err)).hi,
          BitVec.ofNat 64 (vkabI128OfInt (al + vkabI128Val sh.area2Lo)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (al + vkabI128Val sh.area2Lo)).hi,
          BitVec.ofNat 64 (vkabI128OfInt (ah + vkabI128Val sh.area2Hi)).lo,
          BitVec.ofInt 64 (vkabI128OfInt (ah + vkabI128Val sh.area2Hi)).hi,
          BitVec.ofInt 64 mnX', BitVec.ofInt 64 mnY', BitVec.ofInt 64 mnZ',
          BitVec.ofInt 64 mxX', BitVec.ofInt 64 mxY', BitVec.ofInt 64 mxZ',
          BitVec.ofNat 64 nOut', BitVec.ofNat 64 nCav', kBv + (1 : BitVec 64), ()) m) :
    let vLo := BitVec.ofNat 64 (vkabI128OfInt v6).lo
    let vHi := BitVec.ofInt 64 (vkabI128OfInt v6).hi
    let eLo := BitVec.ofNat 64 (vkabI128OfInt err).lo
    let eHi := BitVec.ofInt 64 (vkabI128OfInt err).hi
    let alLo := BitVec.ofNat 64 (vkabI128OfInt al).lo
    let alHi := BitVec.ofInt 64 (vkabI128OfInt al).hi
    let ahLo := BitVec.ofNat 64 (vkabI128OfInt ah).lo
    let ahHi := BitVec.ofInt 64 (vkabI128OfInt ah).hi
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64]])
        (fun _ => Blocks.cons (fun (b0, b1, b2, b3, b4, b5, bo, bc, ()) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vLo,
            Arg.var (BitVec.ofNat 64 sh.vol6.lo), ()) } fun nvLo =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun vc =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vHi,
                Arg.var (BitVec.ofInt 64 sh.vol6.hi), ()) } fun vh1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vh1.1,
                Arg.var vc.1, ()) } fun vh2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var eLo,
                Arg.var (BitVec.ofNat 64 sh.vol6Err.lo), ()) } fun neLo =>
              Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun ec =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var eHi,
                    Arg.var (BitVec.ofInt 64 sh.vol6Err.hi), ()) } fun eh1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var eh1.1,
                    Arg.var ec.1, ()) } fun eh2 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var alLo,
                    Arg.var (BitVec.ofNat 64 sh.area2Lo.lo), ()) } fun nalLo =>
                  Expr.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun alc =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var alHi,
                        Arg.var (BitVec.ofInt 64 sh.area2Lo.hi), ()) } fun alh1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var alh1.1, Arg.var alc.1, ()) } fun alh2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ahLo,
                        Arg.var (BitVec.ofNat 64 sh.area2Hi.lo), ()) } fun nahLo =>
                      Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun ahc =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                            (Arg.var ahHi, Arg.var (BitVec.ofInt 64 sh.area2Hi.hi),
                              ()) } fun ahh1 =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                            (Arg.var ahh1.1, Arg.var ahc.1, ()) } fun ahh2 =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                            (Arg.var kBv, Arg.imm 1, ()) } fun kn =>
                          Expr.jump J1 (Arg.var nvLo.1, Arg.var vh2.1, Arg.var neLo.1,
                            Arg.var eh2.1,
                            Arg.var nalLo.1, Arg.var alh2.1, Arg.var nahLo.1, Arg.var ahh2.1,
                            Arg.var b0, Arg.var b1, Arg.var b2, Arg.var b3, Arg.var b4, Arg.var b5,
                            Arg.var bo, Arg.var bc, Arg.var kn.1, ())) Blocks.nil)
                        (fun J => Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                            args := (Arg.var nahLo.1, Arg.var (BitVec.ofNat 64 sh.area2Hi.lo),
                              ()) } fun c =>
                          Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1,
                            ())) (Expr.jump J.1 (Arg.imm 0, ())))) Blocks.nil)
                    (fun J => Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                        args := (Arg.var nalLo.1, Arg.var (BitVec.ofNat 64 sh.area2Lo.lo),
                          ()) } fun c =>
                      Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1,
                        ())) (Expr.jump J.1 (Arg.imm 0, ())))) Blocks.nil)
                (fun J => Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                    args := (Arg.var neLo.1, Arg.var (BitVec.ofNat 64 sh.vol6Err.lo), ()) } fun c =>
                  Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1, ())) (Expr.jump J.1 (Arg.imm 0,
                    ())))) Blocks.nil)
            (fun J => Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                args := (Arg.var nvLo.1, Arg.var (BitVec.ofNat 64 sh.vol6.lo), ()) } fun c =>
              Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.imm 1, ())) (Expr.jump J.1 (Arg.imm 0,
                ())))) Blocks.nil)
        (fun Jc =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 sh.isCavity), Arg.imm 0, ()) } fun cc =>
          Expr.jnz (Arg.var cc.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                         args := (Arg.var (BitVec.ofInt 64 sh.vol6.hi), Arg.imm 0, ()) } fun cv1 =>
             Expr.jnz (Arg.var cv1.1) (Expr.ret (Arg.imm 6, ()))
               (Expr.group (sig := [[]])
                 (fun _ => Blocks.cons (fun _ =>
                   Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
                     (fun _ => Blocks.cons (fun (x0, y0, z0, x1, y1, z1, ()) =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var (BitVec.ofNat 64 nOut), Arg.imm 1,
                                     ()) } fun no1 =>
                       Expr.jump Jc.1 (Arg.var x0, Arg.var y0, Arg.var z0, Arg.var x1, Arg.var y1,
                         Arg.var z1,
                         Arg.var no1.1, Arg.var (BitVec.ofNat 64 nCav), ())) Blocks.nil)
                     (fun Jo =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                   args := (Arg.var (BitVec.ofNat 64 nOut), Arg.imm 0,
                                     ()) } fun c0 =>
                       Expr.jnz (Arg.var c0.1)
                         (Expr.jump Jo.1 (Arg.var (BitVec.ofInt 64 sh.minX),
                           Arg.var (BitVec.ofInt 64 sh.minY),
                           Arg.var (BitVec.ofInt 64 sh.minZ), Arg.var (BitVec.ofInt 64 sh.maxX),
                           Arg.var (BitVec.ofInt 64 sh.maxY), Arg.var (BitVec.ofInt 64 sh.maxZ),
                             ()))
                         (Expr.group (sig := [[i64]])
                           (fun _ => Blocks.cons (fun bx0 =>
                             Expr.group (sig := [[i64]])
                               (fun _ => Blocks.cons (fun by0 =>
                                 Expr.group (sig := [[i64]])
                                   (fun _ => Blocks.cons (fun bz0 =>
                                     Expr.group (sig := [[i64]])
                                       (fun _ => Blocks.cons (fun bx1 =>
                                         Expr.group (sig := [[i64]])
                                           (fun _ => Blocks.cons (fun by1 =>
                                             Expr.group (sig := [[i64]])
                                               (fun _ => Blocks.cons (fun bz1 =>
                                                 Expr.jump Jo.1 (Arg.var bx0.1, Arg.var by0.1,
                                                   Arg.var bz0.1,
                                                   Arg.var bx1.1, Arg.var by1.1, Arg.var bz1.1,
                                                     ())) Blocks.nil)
                                               (fun J => Expr.let_
                                                 { sig := [i64, i64], code :=
                                                   OpCode.cmp .sgt i64 .bool rfl,
                                                   args := (Arg.var (BitVec.ofInt 64 sh.maxZ),
                                                     Arg.var (BitVec.ofInt 64 mxZ), ()) } fun c =>
                                                 Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var
                                                   (BitVec.ofInt 64 sh.maxZ), ()))
                                                   (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxZ),
                                                     ())))) Blocks.nil)
                                           (fun J => Expr.let_
                                             { sig := [i64, i64], code :=
                                               OpCode.cmp .sgt i64 .bool rfl,
                                               args := (Arg.var (BitVec.ofInt 64 sh.maxY),
                                                 Arg.var (BitVec.ofInt 64 mxY), ()) } fun c =>
                                             Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var
                                               (BitVec.ofInt 64 sh.maxY), ()))
                                               (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxY),
                                                 ())))) Blocks.nil)
                                       (fun J => Expr.let_
                                         { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                           args := (Arg.var (BitVec.ofInt 64 sh.maxX),
                                             Arg.var (BitVec.ofInt 64 mxX), ()) } fun c =>
                                         Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var
                                           (BitVec.ofInt 64 sh.maxX), ()))
                                           (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxX),
                                             ())))) Blocks.nil)
                                   (fun J => Expr.let_
                                     { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                       args := (Arg.var (BitVec.ofInt 64 sh.minZ),
                                         Arg.var (BitVec.ofInt 64 mnZ), ()) } fun c =>
                                     Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64
                                       sh.minZ), ()))
                                       (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnZ),
                                         ())))) Blocks.nil)
                               (fun J => Expr.let_
                                 { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                   args := (Arg.var (BitVec.ofInt 64 sh.minY),
                                     Arg.var (BitVec.ofInt 64 mnY), ()) } fun c =>
                                 Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64
                                   sh.minY), ()))
                                   (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnY), ())))) Blocks.nil)
                           (fun J => Expr.let_
                             { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                               args := (Arg.var (BitVec.ofInt 64 sh.minX),
                                 Arg.var (BitVec.ofInt 64 mnX), ()) } fun c =>
                             Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var (BitVec.ofInt 64
                               sh.minX), ()))
                               (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnX), ())))))) Blocks.nil)
                 (fun Jv =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                               args := (Arg.var (BitVec.ofInt 64 sh.vol6.hi), Arg.imm 0,
                                 ()) } fun cv2 =>
                   Expr.jnz (Arg.var cv2.1)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                  args := (Arg.var (BitVec.ofNat 64 sh.vol6.lo), Arg.imm 0,
                                    ()) } fun cv3 =>
                      Expr.jnz (Arg.var cv3.1) (Expr.ret (Arg.imm 6, ())) (Expr.jump Jv.1 ()))
                     (Expr.jump Jv.1 ()))))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sge i64 .bool rfl,
                         args := (Arg.var (BitVec.ofInt 64 sh.vol6.hi), Arg.imm 0, ()) } fun cvc =>
             Expr.jnz (Arg.var cvc.1) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (BitVec.ofNat 64 nCav), Arg.imm 1, ()) } fun nc1 =>
                Expr.jump Jc.1 (Arg.var (BitVec.ofInt 64 mnX), Arg.var (BitVec.ofInt 64 mnY),
                  Arg.var (BitVec.ofInt 64 mnZ), Arg.var (BitVec.ofInt 64 mxX),
                  Arg.var (BitVec.ofInt 64 mxY), Arg.var (BitVec.ofInt 64 mxZ),
                  Arg.var (BitVec.ofNat 64 nOut), Arg.var nc1.1, ()))))) m := by
  dsimp only
  have hcav64 : sh.isCavity < 2 ^ 64 := by have := hVsh.1; omega
  have hsvHiR : vkceInI64 sh.vol6.hi := by
    have := hVsh.2.1; have := hVsh.2.2.1; unfold vkceShellHiMax at *; constructor <;> omega
  have hsx0R := vkce_inUv_i64 hVsh.2.2.2.2.2.2.2.2.2.2.1
  have hsy0R := vkce_inUv_i64 hVsh.2.2.2.2.2.2.2.2.2.2.2.1
  have hsz0R := vkce_inUv_i64 hVsh.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsx1R := vkce_inUv_i64 hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsy1R := vkce_inUv_i64 hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsz1R := vkce_inUv_i64 hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFailH : VkceHold _ := ⟨hFailCav⟩; clear hFailCav
  have hNextH : VkceHold _ := ⟨hNext⟩; clear hNext
  let mnX' :=
    if sh.isCavity = 0 then (if nOut = 0 then sh.minX else if sh.minX <
      mnX then sh.minX else mnX) else mnX
  let mnY' :=
    if sh.isCavity = 0 then (if nOut = 0 then sh.minY else if sh.minY <
      mnY then sh.minY else mnY) else mnY
  let mnZ' :=
    if sh.isCavity = 0 then (if nOut = 0 then sh.minZ else if sh.minZ <
      mnZ then sh.minZ else mnZ) else mnZ
  let mxX' :=
    if sh.isCavity = 0 then (if nOut = 0 then sh.maxX else if mxX <
      sh.maxX then sh.maxX else mxX) else mxX
  let mxY' :=
    if sh.isCavity = 0 then (if nOut = 0 then sh.maxY else if mxY <
      sh.maxY then sh.maxY else mxY) else mxY
  let mxZ' :=
    if sh.isCavity = 0 then (if nOut = 0 then sh.maxZ else if mxZ <
      sh.maxZ then sh.maxZ else mxZ) else mxZ
  let nOut' := if sh.isCavity = 0 then nOut + 1 else nOut
  let nCav' := if sh.isCavity = 0 then nCav else nCav + 1
  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64])
    (P := fun (a0, a1, a2, a3, a4, a5, oB, cB, ()) ml => m = ml ∧
      a0 = BitVec.ofInt 64 mnX' ∧ a1 = BitVec.ofInt 64 mnY' ∧ a2 = BitVec.ofInt 64 mnZ' ∧
      a3 = BitVec.ofInt 64 mxX' ∧ a4 = BitVec.ofInt 64 mxY' ∧ a5 = BitVec.ofInt 64 mxZ' ∧
      oB = BitVec.ofNat 64 nOut' ∧ cB = BitVec.ofNat 64 nCav' ∧
      ((sh.isCavity = 0 ∧ ¬ vkabI128Val sh.vol6 ≤ 0) ∨ (sh.isCavity ≠ 0 ∧
        ¬ 0 ≤ vkabI128Val sh.vol6)))
  · rintro _ ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hOkSign⟩
    exact vkce_merge_pass1_tail_wp hkLt hvLo hvHi heLo heHi halLo halHi hahLo hahHi
      hVsh hsvLo hseLo hsalLo hsahLo (hNextH.val hOkSign)
  · intro _Jc _hJc
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i hCav0B
          have hCav0 : sh.isCavity = 0 := by
            have := congrArg BitVec.toNat hCav0B; rw [vkce_bv64_ofNat_toNat hcav64] at this;
              exact this
          have hLt := (vkce_merge_slt0 hsvHiR).mp hc
          exact hFailH.val (Or.inl ⟨hCav0, (vkce_i128_le_zero_iff hsvLo).mpr (Or.inl hLt)⟩)
      · ftactic =>
          rename_i hCav0B
          have hCav0 : sh.isCavity = 0 := by
            have := congrArg BitVec.toNat hCav0B; rw [vkce_bv64_ofNat_toNat hcav64] at this;
              exact this
          have hGe := vkce_merge_ge0 hsvHiR hc
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ vkabI128Val sh.vol6 ≤ 0)
          · rintro _ ⟨⟩ _ ⟨rfl, hNotLe0⟩
            apply vkce_merge_outer_aabb_wp (vkce_inUv_i64 hMnX) (vkce_inUv_i64 hMnY) (vkce_inUv_i64
              hMnZ)
              (vkce_inUv_i64 hMxX) (vkce_inUv_i64 hMxY) (vkce_inUv_i64 hMxZ)
              hsx0R hsy0R hsz0R hsx1R hsy1R hsz1R hnOut64
            sym =>
              fsteps_nogrp
              ftactic =>
                apply _hJc; dsimp only [vals, Arg.val]
                exact ⟨rfl, by simp [mnX', hCav0], by simp [mnY', hCav0], by simp [mnZ', hCav0],
                  by simp [mxX', hCav0], by simp [mxY', hCav0], by simp [mxZ', hCav0],
                  by
                    dsimp only [nOut']; rw [ite_eq_left hCav0]
                    change BitVec.ofNat 64 nOut + BitVec.ofNat 64 1 = _
                    exact (BitVec.ofNat_add (n := 64) ..).symm,
                  by simp [nCav', hCav0], Or.inl ⟨hCav0, hNotLe0⟩⟩
          · intro _ _; sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hHi0
                  have hH0 := (vkce_bv64_ofInt_eq_iff hsvHiR (⟨by decide,
                    by decide⟩ : vkceInI64 0)).mp hHi0
                  have hL0 : sh.vol6.lo = 0 := by
                    have := congrArg BitVec.toNat hc; rw [vkce_bv64_ofNat_toNat hsvLo] at this;
                      exact this
                  exact hFailH.val (Or.inl ⟨hCav0, (vkce_i128_le_zero_iff hsvLo).mpr (Or.inr ⟨hH0,
                    hL0⟩)⟩)
              · ftactic =>
                  refine ⟨rfl, ?_⟩; rw [vkce_i128_le_zero_iff hsvLo]
                  rintro (hLt | ⟨_, hl0⟩)
                  · omega
                  · exact hc (by rw [hl0]; rfl)
              · ftactic =>
                  refine ⟨rfl, ?_⟩; rw [vkce_i128_le_zero_iff hsvLo]
                  rintro (hLt | ⟨h0, _⟩)
                  · omega
                  · exact hc (by rw [h0]; rfl)
      · ftactic =>
          rename_i hCavNeB
          have hCavNe0 : sh.isCavity ≠ 0 := fun h0 => hCavNeB (by rw [h0]; rfl)
          have hGe0 : 0 ≤ sh.vol6.hi := by
            simpa [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hsvHiR] using hc
          exact hFailH.val (Or.inr ⟨hCavNe0, (vkce_i128_nonneg_iff hsvLo).mpr hGe0⟩)
      · ftactic =>
          rename_i hCavNeB
          have hCavNe0 : sh.isCavity ≠ 0 := fun h0 => hCavNeB (by rw [h0]; rfl)
          have hLt0 : ¬ 0 ≤ vkabI128Val sh.vol6 := by
            rw [vkce_i128_nonneg_iff hsvLo]; intro hGe0
            have hT : (0 : BitVec 64).sle (BitVec.ofInt 64 sh.vol6.hi) = true := by
              rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hsvHiR]; exact hGe0
            rw [hT] at hc; cases hc
          exact ⟨rfl, by simp [mnX', hCavNe0], by simp [mnY', hCavNe0], by simp [mnZ', hCavNe0],
            by simp [mxX', hCavNe0], by simp [mxY', hCavNe0], by simp [mxZ', hCavNe0],
            by simp [nOut', hCavNe0],
            by
              dsimp only [nCav']; rw [ite_eq_right hCavNe0]
              change BitVec.ofNat 64 nCav + BitVec.ofNat 64 1 = _
              exact (BitVec.ofNat_add (n := 64) ..).symm,
            Or.inr ⟨hCavNe0, hLt0⟩⟩

/-- Helper 17e: Pass 2 cavity AABB containment loop + `vkce_merge_write_out_wp`. -/
private theorem vkce_merge_pass2_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {pShells nShells pOut : BitVec 64} {shells : List VkceShellDescModel}
    {v6 err al ah mnX mnY mnZ mxX mxY mxZ : Int} {nOut nCav : Nat}
    (hAdd : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hSub : Γ.Has "brep_vkce_sub_i128" vkceSubI128Spec)
    (hLen : shells.length = nShells.toNat) (hNLe : nShells.toNat ≤ 1024)
    (hShRoM : VkceShellDescRoArrayAt pShells shells m)
    (hV6B : -(2 ^ 125 : Int) ≤ v6 ∧ v6 ≤ 2 ^ 125)
    (hErrB : 0 ≤ err ∧ err ≤ 2 ^ 125)
    (hAlB : 0 ≤ al ∧ al ≤ 2 ^ 125) (hAhB : 0 ≤ ah ∧ ah ≤ 2 ^ 125)
    (hMnX : vkceInUv mnX) (hMnY : vkceInUv mnY) (hMnZ : vkceInUv mnZ)
    (hMxX : vkceInUv mxX) (hMxY : vkceInUv mxY) (hMxZ : vkceInUv mxZ)
    (hOut64 : nOut < 2 ^ 64) (hCav64 : nCav < 2 ^ 64)
    (hSlots : (VkceWord64Slots pOut 18 ⋆ Eq mR) m)
    (hCavFail : (shells.all fun sh => if sh.isCavity = 1 then
      decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
      decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
      decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ) else true) = false → Q (6#64, ()) m)
    (hOk : (shells.all fun sh => if sh.isCavity = 1 then
      decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
      decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
      decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ) else true) = true →
      ∀ m', (VkceMergedSolidAt pOut
        { totalVol6 := vkabI128OfInt v6, totalVol6Lo := vkabI128OfInt (v6 - err),
          totalVol6Hi := vkabI128OfInt (v6 + err), totalArea2Lo := vkabI128OfInt al,
          totalArea2Hi := vkabI128OfInt ah, minX := mnX, minY := mnY, minZ := mnZ,
          maxX := mxX, maxY := mxY, maxZ := mxZ, nOuter := nOut, nCavity := nCav } ⋆ Eq mR) m' →
        Q (1#64, ()) m') :
    let vLo := BitVec.ofNat 64 (vkabI128OfInt v6).lo
    let vHi := BitVec.ofInt 64 (vkabI128OfInt v6).hi
    let eLo := BitVec.ofNat 64 (vkabI128OfInt err).lo
    let eHi := BitVec.ofInt 64 (vkabI128OfInt err).hi
    let alLo := BitVec.ofNat 64 (vkabI128OfInt al).lo
    let alHi := BitVec.ofInt 64 (vkabI128OfInt al).hi
    let ahLo := BitVec.ofNat 64 (vkabI128OfInt ah).lo
    let ahHi := BitVec.ofInt 64 (vkabI128OfInt ah).hi
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun J2 => Blocks.cons (fun (jBv, ()) =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                      args := (Arg.var jBv, Arg.var nShells, ()) } fun clt =>
          Expr.jnz (Arg.var clt.1)
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var jBv,
                  Arg.imm 1, ()) } fun jn =>
                Expr.jump J2.1 (Arg.var jn.1, ())) Blocks.nil)
              (fun Jc =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var jBv,
                  Arg.imm 128, ()) } fun off =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
                  Arg.var off.1, ()) } fun base =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var base.1,
                  Arg.imm 112, ()) } fun pcav =>
                Expr.load i64 (Arg.var pcav.1) fun cav =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                  (Arg.var cav, Arg.imm 1, ()) } fun cc =>
                Expr.jnz (Arg.var cc.1)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var jBv,
                    Arg.imm 128, ()) } fun o1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
                     Arg.var o1.1, ()) } fun b1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b1.1,
                     Arg.imm 64, ()) } fun p1 =>
                   Expr.load i64 (Arg.var p1.1) fun x0 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
                     (Arg.var x0, Arg.var (BitVec.ofInt 64 mnX), ()) } fun c1 =>
                   Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var jBv,
                       Arg.imm 128, ()) } fun o2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                        (Arg.var pShells, Arg.var o2.1, ()) } fun b2 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b2.1,
                        Arg.imm 88, ()) } fun p2 =>
                      Expr.load i64 (Arg.var p2.1) fun x1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
                        (Arg.var x1, Arg.var (BitVec.ofInt 64 mxX), ()) } fun c2 =>
                      Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
                        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                          (Arg.var jBv, Arg.imm 128, ()) } fun o3 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var pShells, Arg.var o3.1, ()) } fun b3 =>
                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                           (Arg.var b3.1, Arg.imm 72, ()) } fun p3 =>
                         Expr.load i64 (Arg.var p3.1) fun y0 =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp .slt i64 .bool rfl,
                                     args := (Arg.var y0, Arg.var (BitVec.ofInt 64 mnY),
                                       ()) } fun c3 =>
                         Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 6, ()))
                           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                             (Arg.var jBv, Arg.imm 128, ()) } fun o4 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                              (Arg.var pShells, Arg.var o4.1, ()) } fun b4 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                              (Arg.var b4.1, Arg.imm 96, ()) } fun p4 =>
                            Expr.load i64 (Arg.var p4.1) fun y1 =>
                            Expr.let_ (Op.mk
                              (OpCode.cmp .sgt i64 .bool rfl)
                              (Arg.var y1, Arg.var (BitVec.ofInt 64 mxY), ())) fun c4 =>
                            Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ()))
                              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                (Arg.var jBv, Arg.imm 128, ()) } fun o5 =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                 (Arg.var pShells, Arg.var o5.1, ()) } fun b5 =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                 (Arg.var b5.1, Arg.imm 80, ()) } fun p5 =>
                               Expr.load i64 (Arg.var p5.1) fun z0 =>
                               Expr.let_ (Op.mk
                                 (OpCode.cmp .slt i64 .bool rfl)
                                 (Arg.var z0, Arg.var (BitVec.ofInt 64 mnZ), ())) fun c5 =>
                               Expr.jnz (Arg.var c5.1) (Expr.ret (Arg.imm 6, ()))
                                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                                   (Arg.var jBv, Arg.imm 128, ()) } fun o6 =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                    (Arg.var pShells, Arg.var o6.1, ()) } fun b6 =>
                                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                                    (Arg.var b6.1, Arg.imm 104, ()) } fun p6 =>
                                  Expr.load i64 (Arg.var p6.1) fun z1 =>
                                  Expr.let_ { sig := [i64, i64], code :=
                                              OpCode.cmp .sgt i64 .bool rfl, args := (Arg.var z1,
                                      Arg.var (BitVec.ofInt 64 mxZ), ()) } fun c6 =>
                                  Expr.jnz (Arg.var c6.1) (Expr.ret (Arg.imm 6,
                                    ())) (Expr.jump Jc.1 ())))))))
                  (Expr.jump Jc.1 ())))
            (Expr.store (t := i64) (Arg.var vLo) (Arg.var pOut) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 8, ()) } fun p =>
             Expr.store (t := i64) (Arg.var vHi) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 16, ()) } fun p =>
             Expr.store (t := i64) (Arg.var vLo) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 24, ()) } fun p =>
             Expr.store (t := i64) (Arg.var vHi) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 16, ()) } fun p =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_sub_i128" (Arg.var p.1,
               Arg.var eLo, Arg.var eHi, ()) fun _ =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 32, ()) } fun p =>
             Expr.store (t := i64) (Arg.var vLo) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 40, ()) } fun p =>
             Expr.store (t := i64) (Arg.var vHi) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 32, ()) } fun p =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkce_add_i128" (Arg.var p.1,
               Arg.var eLo, Arg.var eHi, ()) fun _ =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 48, ()) } fun p =>
             Expr.store (t := i64) (Arg.var alLo) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 56, ()) } fun p =>
             Expr.store (t := i64) (Arg.var alHi) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 64, ()) } fun p =>
             Expr.store (t := i64) (Arg.var ahLo) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 72, ()) } fun p =>
             Expr.store (t := i64) (Arg.var ahHi) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 80, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnX)) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 88, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnY)) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 96, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mnZ)) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 104, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxX)) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 112, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxY)) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 120, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 mxZ)) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 128, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nOut)) (Arg.var p.1) <|
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pOut,
               Arg.imm 136, ()) } fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nCav)) (Arg.var p.1) <|
             Expr.ret (Arg.imm 1, ()))) Blocks.nil)
        (fun J2 => Expr.jump J2.1 (Arg.imm 0, ()))) m := by
  dsimp only
  have hSlotsH : VkceHold _ := ⟨hSlots⟩; clear hSlots
  have hCavFailH : VkceHold _ := ⟨hCavFail⟩; clear hCavFail
  have hOkH : VkceHold _ := ⟨hOk⟩; clear hOk
  apply vkce_wp_while_nat (ts := [i64])
    (I := fun (jBv, ()) ml => m = ml ∧ jBv.toNat ≤ shells.length ∧
      ∀ i, (hi : i < jBv.toNat) → (hiL : i < shells.length) →
        let s := shells[i]'hiL
        s.isCavity = 1 → mnX ≤ s.minX ∧ s.maxX ≤ mxX ∧ mnY ≤ s.minY ∧
          s.maxY ≤ mxY ∧ mnZ ≤ s.minZ ∧ s.maxZ ≤ mxZ)
    (V := fun (jBv, ()) _ => shells.length - jBv.toNat)
  · exact ⟨rfl, by simp [Arg.val], fun _ hi _ => by simp [Arg.val] at hi⟩
  · rintro _J2 ⟨jBv, ⟨⟩⟩ _ ⟨rfl, hjLe, hPreC⟩ _ih2
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hjLt : jBv.toNat < shells.length := by omega
          have hAddr := vkce_bv64_mul_off pShells jBv 128
          have hSj := hShRoM jBv.toNat hjLt
          rw [← hAddr] at hSj
          rcases hSj with ⟨sx0R, sy0R, sz0R, sx1R, sy1R, sz1R, scav64, _, _, _, _, _,
            lx0, ly0, lz0, lx1, ly1, lz1, lcav, _⟩
          have hAllF : VkceHold ((shells[jBv.toNat].isCavity = 1) →
              ¬(mnX ≤ shells[jBv.toNat].minX ∧ shells[jBv.toNat].maxX ≤ mxX ∧
                mnY ≤ shells[jBv.toNat].minY ∧ shells[jBv.toNat].maxY ≤ mxY ∧
                mnZ ≤ shells[jBv.toNat].minZ ∧ shells[jBv.toNat].maxZ ≤ mxZ) →
              Q (6#64, ()) m) := ⟨fun hc1 hBad => by
            apply hCavFailH.val
            cases hA : shells.all (fun sh => if sh.isCavity = 1 then
                decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
                decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
                decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ) else true)
            · rfl
            · have hMem := List.all_eq_true.mp hA shells[jBv.toNat] (List.getElem_mem hjLt)
              simp only [hc1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hMem
              exact absurd ⟨hMem.1.1.1.1.1, hMem.1.1.1.1.2, hMem.1.1.1.2,
                hMem.1.1.2, hMem.1.2, hMem.2⟩ hBad⟩
          dsimp only
          apply wp_join_group (ts := [])
            (P := fun () ml => m = ml ∧
              (shells[jBv.toNat].isCavity = 1 →
                mnX ≤ shells[jBv.toNat].minX ∧ shells[jBv.toNat].maxX ≤ mxX ∧
                mnY ≤ shells[jBv.toNat].minY ∧ shells[jBv.toNat].maxY ≤ mxY ∧
                mnZ ≤ shells[jBv.toNat].minZ ∧ shells[jBv.toNat].maxZ ≤ mxZ))
          · rintro _ ⟨⟩ _ ⟨rfl, hOkJ⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                have hj1 := vkce_bv64_add1_toNat (x := jBv) (by omega)
                refine ⟨⟨rfl, by omega, fun i hi hiL => ?_⟩, by omega⟩
                by_cases hieq : i = jBv.toNat
                · subst hieq; exact hOkJ
                · exact hPreC i (by omega) hiL
          · intro _ _; sym =>
              fsteps_nogrp; ftactic => apply vkce_wp_load64 lcav
              fsteps_nogrp
              · ftactic =>
                  have hc1 : shells[jBv.toNat].isCavity = 1 := by
                    have := congrArg BitVec.toNat hc; rw [vkce_bv64_ofNat_toNat scav64] at this;
                      exact this
                  sym =>
                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lx0
                    fsteps_nogrp
                    · ftactic => exact hAllF.val hc1 fun h => by have :=
                        (vkce_bv64_slt_iff sx0R (vkce_inUv_i64 hMnX)).mp hc; omega
                    · ftactic =>
                        have o1 := hc; sym =>
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lx1
                          fsteps_nogrp
                          · ftactic => exact hAllF.val hc1 fun h => by have :=
                              (vkce_bv64_slt_iff (vkce_inUv_i64 hMxX) sx1R).mp hc; omega
                          · ftactic =>
                              have o2 := hc; sym =>
                                fsteps_nogrp; ftactic => apply vkce_wp_load64 ly0
                                fsteps_nogrp
                                · ftactic => exact hAllF.val hc1 fun h => by have :=
                                    (vkce_bv64_slt_iff sy0R (vkce_inUv_i64 hMnY)).mp hc; omega
                                · ftactic =>
                                    have o3 := hc; sym =>
                                      fsteps_nogrp; ftactic => apply vkce_wp_load64 ly1
                                      fsteps_nogrp
                                      · ftactic => exact hAllF.val hc1 fun h => by have :=
                                          (vkce_bv64_slt_iff (vkce_inUv_i64 hMxY) sy1R).mp hc; omega
                                      · ftactic =>
                                          have o4 := hc; sym =>
                                            fsteps_nogrp; ftactic => apply vkce_wp_load64 lz0
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact hAllF.val hc1 fun h => by
                                                  have := (vkce_bv64_slt_iff sz0R
                                                    (vkce_inUv_i64 hMnZ)).mp hc; omega
                                            · ftactic =>
                                                have o5 := hc; sym =>
                                                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lz1
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hAllF.val hc1 fun h => by
                                                        have := (vkce_bv64_slt_iff
                                                          (vkce_inUv_i64 hMxZ) sz1R).mp hc; omega
                                                  · ftactic =>
                                                      refine ⟨rfl, fun _ => ⟨?_, ?_, ?_, ?_, ?_,
                                                        ?_⟩⟩
                                                      · by_cases h : mnX ≤ shells[jBv.toNat].minX
                                                        · exact h
                                                        · have := (vkce_bv64_slt_iff sx0R
                                                            (vkce_inUv_i64 hMnX)).mpr (by omega)
                                                          rw [this] at o1; cases o1
                                                      · by_cases h : shells[jBv.toNat].maxX ≤ mxX
                                                        · exact h
                                                        · have := (vkce_bv64_slt_iff
                                                            (vkce_inUv_i64 hMxX) sx1R).mpr
                                                            (by omega)
                                                          rw [this] at o2; cases o2
                                                      · by_cases h : mnY ≤ shells[jBv.toNat].minY
                                                        · exact h
                                                        · have := (vkce_bv64_slt_iff sy0R
                                                            (vkce_inUv_i64 hMnY)).mpr (by omega)
                                                          rw [this] at o3; cases o3
                                                      · by_cases h : shells[jBv.toNat].maxY ≤ mxY
                                                        · exact h
                                                        · have := (vkce_bv64_slt_iff
                                                            (vkce_inUv_i64 hMxY) sy1R).mpr
                                                            (by omega)
                                                          rw [this] at o4; cases o4
                                                      · by_cases h : mnZ ≤ shells[jBv.toNat].minZ
                                                        · exact h
                                                        · have := (vkce_bv64_slt_iff sz0R
                                                            (vkce_inUv_i64 hMnZ)).mpr (by omega)
                                                          rw [this] at o5; cases o5
                                                      · by_cases h : shells[jBv.toNat].maxZ ≤ mxZ
                                                        · exact h
                                                        · have := (vkce_bv64_slt_iff
                                                            (vkce_inUv_i64 hMxZ) sz1R).mpr
                                                            (by omega)
                                                          rw [this] at hc; cases hc
              · ftactic => exact ⟨rfl, fun hc1 => absurd (by rw [hc1]; rfl) hc⟩
      · ftactic =>
          have hjEq : jBv.toNat = shells.length := by omega
          have hCavAll : shells.all (fun sh => if sh.isCavity = 1 then
              decide (mnX ≤ sh.minX) && decide (sh.maxX ≤ mxX) &&
              decide (mnY ≤ sh.minY) && decide (sh.maxY ≤ mxY) &&
              decide (mnZ ≤ sh.minZ) && decide (sh.maxZ ≤ mxZ) else true) = true := by
            rw [List.all_eq_true]; intro s hs
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
            by_cases hc1 : shells[i].isCavity = 1
            · have h := hPreC i (by omega) hi hc1
              simp [hc1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
            · simp [hc1]
          exact vkce_merge_write_out_wp hAdd hSub hV6B hErrB hAlB hAhB
            (vkce_inUv_i64 hMnX) (vkce_inUv_i64 hMnY) (vkce_inUv_i64 hMnZ)
            (vkce_inUv_i64 hMxX) (vkce_inUv_i64 hMxY) (vkce_inUv_i64 hMxZ)
            hOut64 hCav64 hSlotsH.val (hOkH.val hCavAll)

/-- Helper 17f: Pass 1 AABB loads (`min_x..max_z`) + 6 UV-bound & 3 ordering checks. -/
private theorem vkce_merge_pass1_aabb_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pShells kBv : BitVec 64} {sh : VkceShellDescModel}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]}
    (hsx0R : vkceInI64 sh.minX) (hsy0R : vkceInI64 sh.minY) (hsz0R : vkceInI64 sh.minZ)
    (hsx1R : vkceInI64 sh.maxX) (hsy1R : vkceInI64 sh.maxY) (hsz1R : vkceInI64 sh.maxZ)
    (lsx0 : loadVal m i64 (pShells + kBv * 128#64 + 64#64) = some (BitVec.ofInt 64 sh.minX))
    (lsy0 : loadVal m i64 (pShells + kBv * 128#64 + 72#64) = some (BitVec.ofInt 64 sh.minY))
    (lsz0 : loadVal m i64 (pShells + kBv * 128#64 + 80#64) = some (BitVec.ofInt 64 sh.minZ))
    (lsx1 : loadVal m i64 (pShells + kBv * 128#64 + 88#64) = some (BitVec.ofInt 64 sh.maxX))
    (lsy1 : loadVal m i64 (pShells + kBv * 128#64 + 96#64) = some (BitVec.ofInt 64 sh.maxY))
    (lsz1 : loadVal m i64 (pShells + kBv * 128#64 + 104#64) = some (BitVec.ofInt 64 sh.maxZ))
    (hFail3 : ¬ (vkceInUv sh.minX ∧ vkceInUv sh.minY ∧ vkceInUv sh.minZ ∧
      vkceInUv sh.maxX ∧ vkceInUv sh.maxY ∧ vkceInUv sh.maxZ ∧
      sh.minX ≤ sh.maxX ∧ sh.minY ≤ sh.maxY ∧ sh.minZ ≤ sh.maxZ) → Q (3#64, ()) m)
    (hCont : (vkceInUv sh.minX ∧ vkceInUv sh.minY ∧ vkceInUv sh.minZ ∧
      vkceInUv sh.maxX ∧ vkceInUv sh.maxY ∧ vkceInUv sh.maxZ ∧
      sh.minX ≤ sh.maxX ∧ sh.minY ≤ sh.maxY ∧ sh.minZ ≤ sh.maxZ) →
      wp Γ Q X (cont (BitVec.ofInt 64 sh.minX) (BitVec.ofInt 64 sh.minY)
        (BitVec.ofInt 64 sh.minZ) (BitVec.ofInt 64 sh.maxX)
        (BitVec.ofInt 64 sh.maxY) (BitVec.ofInt 64 sh.maxZ)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
        ()) } fun xa =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
         Arg.var xa.1, ()) } fun pa =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pa.1, Arg.imm 64,
         ()) } fun pa0 =>
       Expr.load i64 (Arg.var pa0.1) fun sx0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
         ()) } fun xb =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
         Arg.var xb.1, ()) } fun pb =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pb.1, Arg.imm 72,
         ()) } fun pb0 =>
       Expr.load i64 (Arg.var pb0.1) fun sy0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
         ()) } fun xc =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
         Arg.var xc.1, ()) } fun pc =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pc.1, Arg.imm 80,
         ()) } fun pc0 =>
       Expr.load i64 (Arg.var pc0.1) fun sz0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
         ()) } fun xd =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
         Arg.var xd.1, ()) } fun pd =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pd.1, Arg.imm 88,
         ()) } fun pd0 =>
       Expr.load i64 (Arg.var pd0.1) fun sx1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
         ()) } fun xe =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
         Arg.var xe.1, ()) } fun pe =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pe.1, Arg.imm 96,
         ()) } fun pe0 =>
       Expr.load i64 (Arg.var pe0.1) fun sy1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
         ()) } fun xf =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
         Arg.var xf.1, ()) } fun pf =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pf.1, Arg.imm 104,
         ()) } fun pf0 =>
       Expr.load i64 (Arg.var pf0.1) fun sz1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sx0,
         Arg.imm 268435456, ()) } fun u0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var u0.1,
         Arg.imm 536870912, ()) } fun b0 =>
       Expr.jnz (Arg.var b0.1) (Expr.ret (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sy0,
         Arg.imm 268435456, ()) } fun u1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var u1.1,
          Arg.imm 536870912, ()) } fun b1 =>
        Expr.jnz (Arg.var b1.1) (Expr.ret (Arg.imm 3, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sz0,
          Arg.imm 268435456, ()) } fun u2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
           (Arg.var u2.1, Arg.imm 536870912, ()) } fun b2 =>
         Expr.jnz (Arg.var b2.1) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sx1,
           Arg.imm 268435456, ()) } fun u3 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
            (Arg.var u3.1, Arg.imm 536870912, ()) } fun b3 =>
          Expr.jnz (Arg.var b3.1) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sy1,
            Arg.imm 268435456, ()) } fun u4 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
             (Arg.var u4.1, Arg.imm 536870912, ()) } fun b4 =>
           Expr.jnz (Arg.var b4.1) (Expr.ret (Arg.imm 3, ()))
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sz1,
             Arg.imm 268435456, ()) } fun u5 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
              (Arg.var u5.1, Arg.imm 536870912, ()) } fun b5 =>
            Expr.jnz (Arg.var b5.1) (Expr.ret (Arg.imm 3, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
              (Arg.var sx0, Arg.var sx1, ()) } fun o0 =>
             Expr.jnz (Arg.var o0.1) (Expr.ret (Arg.imm 3, ()))
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
               (Arg.var sy0, Arg.var sy1, ()) } fun o1 =>
              Expr.jnz (Arg.var o1.1) (Expr.ret (Arg.imm 3, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl, args :=
                (Arg.var sz0, Arg.var sz1, ()) } fun o2 =>
               Expr.jnz (Arg.var o2.1) (Expr.ret (Arg.imm 3, ()))
               (cont sx0 sy0 sz0 sx1 sy1 sz1)))))))))) m := by
  have hFail3H : VkceHold _ := ⟨hFail3⟩
  have hContH : VkceHold _ := ⟨hCont⟩
  clear hFail3 hCont
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lsx0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lsy0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lsz0
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lsx1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lsy1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lsz1
    fsteps_nogrp
    · ftactic => exact hFail3H.val fun h => vkce_bv64_shift_fail hsx0R (B :=
        268435456) (by decide) hc h.1
    · ftactic => exact hFail3H.val fun h => vkce_bv64_shift_fail hsy0R (B :=
        268435456) (by decide) hc h.2.1
    · ftactic => exact hFail3H.val fun h => vkce_bv64_shift_fail hsz0R (B :=
        268435456) (by decide) hc h.2.2.1
    · ftactic => exact hFail3H.val fun h => vkce_bv64_shift_fail hsx1R (B :=
        268435456) (by decide) hc h.2.2.2.1
    · ftactic => exact hFail3H.val fun h => vkce_bv64_shift_fail hsy1R (B :=
        268435456) (by decide) hc h.2.2.2.2.1
    · ftactic => exact hFail3H.val fun h => vkce_bv64_shift_fail hsz1R (B :=
        268435456) (by decide) hc h.2.2.2.2.2.1
    · ftactic => exact hFail3H.val fun h => by have := (vkce_bv64_slt_iff hsx1R hsx0R).mp hc; omega
    · ftactic => exact hFail3H.val fun h => by have := (vkce_bv64_slt_iff hsy1R hsy0R).mp hc; omega
    · ftactic => exact hFail3H.val fun h => by have := (vkce_bv64_slt_iff hsz1R hsz0R).mp hc; omega
    · ftactic =>
        rename_i bx0 by0 bz0 bx1 by1 bz1 ox oy
        exact hContH.val ⟨
          vkce_bv64_shift_ok hsx0R (B := 268435456) (by decide) bx0,
          vkce_bv64_shift_ok hsy0R (B := 268435456) (by decide) by0,
          vkce_bv64_shift_ok hsz0R (B := 268435456) (by decide) bz0,
          vkce_bv64_shift_ok hsx1R (B := 268435456) (by decide) bx1,
          vkce_bv64_shift_ok hsy1R (B := 268435456) (by decide) by1,
          vkce_bv64_shift_ok hsz1R (B := 268435456) (by decide) bz1,
          (by by_cases h : sh.minX ≤ sh.maxX; · exact h
              · have := (vkce_bv64_slt_iff hsx1R hsx0R).mpr (by omega); rw [this] at ox; cases ox),
          (by by_cases h : sh.minY ≤ sh.maxY; · exact h
              · have := (vkce_bv64_slt_iff hsy1R hsy0R).mpr (by omega); rw [this] at oy; cases oy),
          (by by_cases h : sh.minZ ≤ sh.maxZ; · exact h
              · have := (vkce_bv64_slt_iff hsz1R hsz0R).mpr (by omega); rw [this] at hc; cases hc)⟩

/-- Helper 17g: Pass 1 first half (`cav, vol6, err, area2` loads & range checks + `area2Lo ≤
area2Hi`). -/
private theorem vkce_merge_pass1_i128_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pShells kBv : BitVec 64} {sh : VkceShellDescModel}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hShAt : VkceShellDescRoAt (pShells + kBv * 128#64) sh m)
    (hFail3 : ¬ (sh.isCavity ≤ 1 ∧ -vkceShellHiMax ≤ sh.vol6.hi ∧ sh.vol6.hi ≤ vkceShellHiMax ∧
      0 ≤ sh.vol6Err.hi ∧ sh.vol6Err.hi ≤ vkceShellHiMax ∧
      0 ≤ sh.area2Lo.hi ∧ sh.area2Lo.hi ≤ vkceShellHiMax ∧
      0 ≤ sh.area2Hi.hi ∧ sh.area2Hi.hi ≤ vkceShellHiMax ∧
      vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi) → Q (3#64, ()) m)
    (hCont : (sh.isCavity ≤ 1 ∧ -vkceShellHiMax ≤ sh.vol6.hi ∧ sh.vol6.hi ≤ vkceShellHiMax ∧
      0 ≤ sh.vol6Err.hi ∧ sh.vol6Err.hi ≤ vkceShellHiMax ∧
      0 ≤ sh.area2Lo.hi ∧ sh.area2Lo.hi ≤ vkceShellHiMax ∧
      0 ≤ sh.area2Hi.hi ∧ sh.area2Hi.hi ≤ vkceShellHiMax ∧
      vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi) →
      wp Γ Q X (cont (BitVec.ofNat 64 sh.isCavity)
        (BitVec.ofNat 64 sh.vol6.lo) (BitVec.ofInt 64 sh.vol6.hi)
        (BitVec.ofNat 64 sh.vol6Err.lo) (BitVec.ofInt 64 sh.vol6Err.hi)
        (BitVec.ofNat 64 sh.area2Lo.lo) (BitVec.ofInt 64 sh.area2Lo.hi)
        (BitVec.ofNat 64 sh.area2Hi.lo) (BitVec.ofInt 64 sh.area2Hi.hi)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
        ()) } fun x0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
         Arg.var x0.1, ()) } fun p0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p0.1, Arg.imm 112,
         ()) } fun pc =>
       Expr.load i64 (Arg.var pc.1) fun cav =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var cav,
         Arg.imm 1, ()) } fun cb =>
       Expr.jnz (Arg.var cb.1) (Expr.ret (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
         ()) } fun x1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x1.1, ()) } fun p1 =>
        Expr.load i64 (Arg.var p1.1) fun sv0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
          ()) } fun x2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x2.1, ()) } fun p2 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p2.1, Arg.imm 8,
          ()) } fun p2a =>
        Expr.load i64 (Arg.var p2a.1) fun sv1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
          ()) } fun x3 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x3.1, ()) } fun p3 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p3.1, Arg.imm 16,
          ()) } fun p3a =>
        Expr.load i64 (Arg.var p3a.1) fun se0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
          ()) } fun x4 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x4.1, ()) } fun p4 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p4.1, Arg.imm 24,
          ()) } fun p4a =>
        Expr.load i64 (Arg.var p4a.1) fun se1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
          ()) } fun x5 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x5.1, ()) } fun p5 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p5.1, Arg.imm 32,
          ()) } fun p5a =>
        Expr.load i64 (Arg.var p5a.1) fun sal0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
          ()) } fun x6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x6.1, ()) } fun p6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p6.1, Arg.imm 40,
          ()) } fun p6a =>
        Expr.load i64 (Arg.var p6a.1) fun sal1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
          ()) } fun x7 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x7.1, ()) } fun p7 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p7.1, Arg.imm 48,
          ()) } fun p7a =>
        Expr.load i64 (Arg.var p7a.1) fun sah0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kBv, Arg.imm 128,
          ()) } fun x8 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pShells,
          Arg.var x8.1, ()) } fun p8 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p8.1, Arg.imm 56,
          ()) } fun p8a =>
        Expr.load i64 (Arg.var p8a.1) fun sah1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sv1,
          Arg.imm 1125899906842624, ()) } fun vsh =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
          (Arg.var vsh.1, Arg.imm 2251799813685248, ()) } fun vb =>
        Expr.jnz (Arg.var vb.1) (Expr.ret (Arg.imm 3, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args := (Arg.var se1,
          Arg.imm 0, ()) } fun c1 =>
         Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
           (Arg.var se1, Arg.imm 1125899906842624, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
            (Arg.var sal1, Arg.imm 0, ()) } fun c3 =>
           Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 3, ()))
           (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
             (Arg.var sal1, Arg.imm 1125899906842624, ()) } fun c4 =>
            Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 3, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
              (Arg.var sah1, Arg.imm 0, ()) } fun c5 =>
             Expr.jnz (Arg.var c5.1) (Expr.ret (Arg.imm 3, ()))
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
               (Arg.var sah1, Arg.imm 1125899906842624, ()) } fun c6 =>
              Expr.jnz (Arg.var c6.1) (Expr.ret (Arg.imm 3, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl, args :=
                (Arg.var sah1, Arg.var sal1, ()) } fun c7 =>
               Expr.jnz (Arg.var c7.1) (Expr.ret (Arg.imm 3, ()))
               (Expr.group (sig := [[]])
                 (fun _ => Blocks.cons (fun _ =>
                   cont cav sv0 sv1 se0 se1 sal0 sal1 sah0 sah1) Blocks.nil)
                 (fun J =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                     (Arg.var sah1, Arg.var sal1, ()) } fun eh =>
                   Expr.jnz (Arg.var eh.1)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl, args :=
                       (Arg.var sah0, Arg.var sal0, ()) } fun el =>
                      Expr.jnz (Arg.var el.1) (Expr.ret (Arg.imm 3, ())) (Expr.jump J.1 ()))
                     (Expr.jump J.1 ())))))))))))) m := by
  have hFail3H : VkceHold _ := ⟨hFail3⟩
  have hContH : VkceHold _ := ⟨hCont⟩
  clear hFail3 hCont
  rcases hShAt with ⟨_, _, _, _, _, _, hcav64, _,
    ⟨hsvLo64, hsvHiR, lsv0, lsv1⟩, ⟨hseLo64, hseHiR, lse0, lse1⟩,
    ⟨hsalLo64, hsalHiR, lsal0, lsal1⟩, ⟨hsahLo64, hsahHiR, lsah0, lsah1⟩,
    _, _, _, _, _, _, lcav, _⟩
  have hP24 : pShells + kBv * 128#64 + 16#64 + 8#64 = pShells + kBv * 128#64 + 24#64 := by
    rw [BitVec.add_assoc]; congr 1
  have hP40 : pShells + kBv * 128#64 + 32#64 + 8#64 = pShells + kBv * 128#64 + 40#64 := by
    rw [BitVec.add_assoc]; congr 1
  have hP56 : pShells + kBv * 128#64 + 48#64 + 8#64 = pShells + kBv * 128#64 + 56#64 := by
    rw [BitVec.add_assoc]; congr 1
  rw [hP24] at lse1; rw [hP40] at lsal1; rw [hP56] at lsah1
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 lcav
    fsteps_nogrp
    · ftactic =>
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt hcav64] at hc
        exact hFail3H.val fun h => by omega
    · ftactic =>
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt hcav64] at hc
        have hCavLe1 : sh.isCavity ≤ 1 := by omega
        sym =>
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsv0
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsv1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lse0
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lse1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsal0
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsal1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsah0
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lsah1
          fsteps_nogrp
          · ftactic => exact hFail3H.val fun h => vkce_bv64_shift_fail hsvHiR (B :=
              1125899906842624) (by decide) hc ⟨h.2.1, h.2.2.1⟩
          · ftactic => exact hFail3H.val fun h => by have := (vkce_merge_slt0 hseHiR).mp hc; omega
          · ftactic =>
              rename_i _ hSe0
              have := (vkce_merge_gtMax hseHiR (vkce_merge_ge0 hseHiR hSe0)).mp hc
              exact hFail3H.val fun h => by unfold vkceShellHiMax at this; omega
          · ftactic => exact hFail3H.val fun h => by have := (vkce_merge_slt0 hsalHiR).mp hc; omega
          · ftactic =>
              rename_i _ _ _ hSal0
              have := (vkce_merge_gtMax hsalHiR (vkce_merge_ge0 hsalHiR hSal0)).mp hc
              exact hFail3H.val fun h => by unfold vkceShellHiMax at this; omega
          · ftactic => exact hFail3H.val fun h => by have := (vkce_merge_slt0 hsahHiR).mp hc; omega
          · ftactic =>
              rename_i _ _ _ _ _ hSah0
              have := (vkce_merge_gtMax hsahHiR (vkce_merge_ge0 hsahHiR hSah0)).mp hc
              exact hFail3H.val fun h => by unfold vkceShellHiMax at this; omega
          · ftactic =>
              have := (vkce_bv64_slt_iff hsahHiR hsalHiR).mp hc
              exact hFail3H.val fun h => by have :=
                (vkce_i128_le_iff_words hsalLo64 hsahLo64).mp h.2.2.2.2.2.2.2.2.2; omega
          · ftactic =>
              rename_i hVOk hSe0 hSe1 hSal0 hSal1 hSah0 hSah1
              have hGeHi := hc
              have hV6B := vkce_bv64_shift_ok hsvHiR (B := 1125899906842624) (by decide) hVOk
              have hSeB0 := vkce_merge_ge0 hseHiR hSe0
              have hSeB1 := vkce_merge_leMax hseHiR hSeB0 hSe1
              have hSalB0 := vkce_merge_ge0 hsalHiR hSal0
              have hSalB1 := vkce_merge_leMax hsalHiR hSalB0 hSal1
              have hSahB0 := vkce_merge_ge0 hsahHiR hSah0
              have hSahB1 := vkce_merge_leMax hsahHiR hSahB0 hSah1
              have hGeHiI : sh.area2Lo.hi ≤ sh.area2Hi.hi := by
                by_cases hL : sh.area2Hi.hi < sh.area2Lo.hi
                · have := (vkce_bv64_slt_iff hsahHiR hsalHiR).mpr hL; rw [this] at hGeHi;
                    cases hGeHi
                · omega
              apply wp_join_group (ts := [])
                (P := fun () ml => m = ml ∧ vkabI128Val sh.area2Lo ≤ vkabI128Val sh.area2Hi)
              · rintro _ ⟨⟩ _ ⟨rfl, hAreaLe⟩
                exact hContH.val ⟨hCavLe1, hV6B.1, hV6B.2, hSeB0, hSeB1, hSalB0, hSalB1, hSahB0,
                  hSahB1, hAreaLe⟩
              · intro _ _; sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rename_i hEqHi
                      have hEqI := (vkce_bv64_ofInt_eq_iff hsahHiR hsalHiR).mp hEqHi
                      rw [Nat.mod_eq_of_lt hsahLo64, Nat.mod_eq_of_lt hsalLo64] at hc
                      exact hFail3H.val fun h => by have :=
                        (vkce_i128_le_iff_words hsalLo64 hsahLo64).mp h.2.2.2.2.2.2.2.2.2; omega
                  · ftactic =>
                      rename_i hEqHi
                      have hEqI := (vkce_bv64_ofInt_eq_iff hsahHiR hsalHiR).mp hEqHi
                      rw [Nat.mod_eq_of_lt hsahLo64, Nat.mod_eq_of_lt hsalLo64] at hc
                      exact ⟨rfl, (vkce_i128_le_iff_words hsalLo64 hsahLo64).mpr (Or.inr ⟨hEqI.symm,
                        by omega⟩)⟩
                  · ftactic =>
                      have hNe : sh.area2Hi.hi ≠ sh.area2Lo.hi := fun h => hc (by rw [h])
                      exact ⟨rfl,
                        (vkce_i128_le_iff_words hsalLo64 hsahLo64).mpr (Or.inl (by omega))⟩

/-- 17. `brep_vkce_merge_shell_vol_bounds`: multi-shell outer/cavity volume, area, & AABB merger WP.
-/
public theorem vkce_merge_shell_vol_bounds_wp (Γ : Env)
    (hAdd : Γ.Has "brep_vkce_add_i128" vkceAddI128Spec)
    (hSub : Γ.Has "brep_vkce_sub_i128" vkceSubI128Spec) :
    ∀ xs m Q X, vkceMergeShellVolBoundsSpec xs m Q X →
      Func.wp Γ brep_vkce_merge_shell_vol_bounds.body xs m Q X := by
  dsimp [brep_vkce_merge_shell_vol_bounds, vkceMergeShellVolBoundsSpec]
  rintro ⟨pShells, nShells, pOut, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pShells = 0#64 ∨ pOut = 0#64
  · simp only [hNull, ↓reduceIte] at hPre
    unfold Func.wp brep_vkce_merge_shell_vol_bounds_body
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  · simp only [hNull, ↓reduceIte] at hPre
    have hShNe : pShells ≠ 0#64 := fun h => hNull (Or.inl h)
    have hOutNe : pOut ≠ 0#64 := fun h => hNull (Or.inr h)
    by_cases hBadN : nShells.toNat = 0 ∨ vkceMaxShells < nShells.toNat
    · simp only [hBadN, ↓reduceIte] at hPre
      unfold Func.wp brep_vkce_merge_shell_vol_bounds_body
      sym => fsteps_nogrp
    · simp only [hBadN, ↓reduceIte] at hPre
      obtain ⟨shells, R, mR, hRmR, hLen, hShRo, hSlots, hPost⟩ := hPre
      have hN1 : 1 ≤ nShells.toNat := by omega
      have hNLe : nShells.toNat ≤ 1024 := by unfold vkceMaxShells at hBadN; omega
      have hShRoM := vkce_shell_frame hSlots hShRo
      have hSlotsH : VkceHold ((VkceWord64Slots pOut 18 ⋆ Eq mR) m) := ⟨hSlots⟩
      clear hSlots
      have hNotEmpty : ¬ (shells.isEmpty ∨ vkceMaxShells < shells.length) := by
        cases shells with
        | nil => simp at hLen; omega
        | cons _ _ =>
          unfold vkceMaxShells
          simp only [List.isEmpty_cons, Bool.false_eq_true, false_or]; omega
      generalize hP1 : vkceMergeShellsEval.pass1 0 0 0 0 0 0 0 0 0 0 0 0 shells = p1Res
      have hPost' : VkceHold (let (rc, res) := vkceMergeShellsEval shells
          if rc = vkceOk then
            ∀ m', (VkceMergedSolidAt pOut res ⋆ Eq mR) m' → Q (1#64, ()) m'
          else Q (BitVec.ofNat 64 rc, ()) m) := ⟨by
        dsimp only at hPost ⊢
        by_cases hOk : (vkceMergeShellsEval shells).1 = vkceOk
        · rw [ite_eq_left hOk] at hPost ⊢
          intro m' hm'
          obtain ⟨ma, mb, hu, hdj, hS, rfl⟩ := sep_iff.mp hm'
          exact hPost m' (sep_iff.mpr ⟨ma, mR, hu, hdj, hS, hRmR⟩)
        · rw [ite_eq_right hOk] at hPost ⊢; exact hPost⟩
      clear hPost
      have hRetFail : VkceHold (∀ rc : Nat,
          (vkceMergeShellsEval shells).1 = rc → rc ≠ vkceOk → Q (BitVec.ofNat 64 rc, ()) m) :=
        ⟨fun rc hEq hNe => by
          have h := hPost'.val; dsimp only at h; rw [hEq, ite_eq_right hNe] at h; exact h⟩
      unfold Func.wp brep_vkce_merge_shell_vol_bounds_body
      dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          apply vkce_wp_while_nat (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64,
              i64, i64, i64, i64, i64, i64, i64, i64])
            (I := fun (vLoBv, vHiBv, eLoBv, eHiBv, alLoBv, alHiBv, ahLoBv, ahHiBv,
                mnXBv, mnYBv, mnZBv, mxXBv, mxYBv, mxZBv, nOutBv, nCavBv, kBv, ()) ml =>
              m = ml ∧ kBv.toNat ≤ shells.length ∧
              ∃ (v6 err al ah mnX mnY mnZ mxX mxY mxZ : Int) (nOut nCav : Nat),
                -(kBv.toNat : Int) * 2 ^ 115 ≤ v6 ∧ v6 ≤ (kBv.toNat : Int) * 2 ^ 115 ∧
                0 ≤ err ∧ err ≤ (kBv.toNat : Int) * 2 ^ 115 ∧
                0 ≤ al ∧ al ≤ (kBv.toNat : Int) * 2 ^ 115 ∧
                0 ≤ ah ∧ ah ≤ (kBv.toNat : Int) * 2 ^ 115 ∧
                nOut + nCav = kBv.toNat ∧
                vkceInUv mnX ∧ vkceInUv mnY ∧ vkceInUv mnZ ∧
                vkceInUv mxX ∧ vkceInUv mxY ∧ vkceInUv mxZ ∧
                vLoBv = BitVec.ofNat 64 (vkabI128OfInt v6).lo ∧
                vHiBv = BitVec.ofInt 64 (vkabI128OfInt v6).hi ∧
                eLoBv = BitVec.ofNat 64 (vkabI128OfInt err).lo ∧
                eHiBv = BitVec.ofInt 64 (vkabI128OfInt err).hi ∧
                alLoBv = BitVec.ofNat 64 (vkabI128OfInt al).lo ∧
                alHiBv = BitVec.ofInt 64 (vkabI128OfInt al).hi ∧
                ahLoBv = BitVec.ofNat 64 (vkabI128OfInt ah).lo ∧
                ahHiBv = BitVec.ofInt 64 (vkabI128OfInt ah).hi ∧
                mnXBv = BitVec.ofInt 64 mnX ∧ mnYBv = BitVec.ofInt 64 mnY ∧
                mnZBv = BitVec.ofInt 64 mnZ ∧ mxXBv = BitVec.ofInt 64 mxX ∧
                mxYBv = BitVec.ofInt 64 mxY ∧ mxZBv = BitVec.ofInt 64 mxZ ∧
                nOutBv = BitVec.ofNat 64 nOut ∧ nCavBv = BitVec.ofNat 64 nCav ∧
                vkceMergeShellsEval.pass1 v6 err al ah mnX mnY mnZ mxX mxY mxZ nOut nCav
                  (shells.drop kBv.toNat) = p1Res)
            (V := fun (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kBv, ()) _ =>
              shells.length - kBv.toNat)
          · refine ⟨rfl, by simp [Arg.val], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
              ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
              ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa [Arg.val] using hP1⟩
          · rintro _J1 ⟨vLoBv, vHiBv, eLoBv, eHiBv, alLoBv, alHiBv, ahLoBv, ahHiBv,
              mnXBv, mnYBv, mnZBv, mxXBv, mxYBv, mxZBv, nOutBv, nCavBv, kBv, ⟨⟩⟩ _
              ⟨rfl, hkLe, v6, err, al, ah, mnX, mnY, mnZ, mxX, mxY, mxZ, nOut, nCav,
               hvLo, hvHi, heLo, heHi, halLo, halHi, hahLo, hahHi, hCntEq,
               hMnX, hMnY, hMnZ, hMxX, hMxY, hMxZ,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 hPassEq⟩ ih1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hkLt : kBv.toNat < shells.length := by omega
                  let sh := shells[kBv.toNat]'hkLt
                  have hDrop : shells.drop kBv.toNat = sh :: shells.drop (kBv.toNat + 1) :=
                    List.drop_eq_getElem_cons hkLt
                  rw [hDrop] at hPassEq
                  have hShk := hShRoM kBv.toNat hkLt
                  rw [← vkce_bv64_mul_off pShells kBv 128] at hShk
                  have hFail3Sh : ¬ VkceShellRangeValid sh → Q (3#64, ()) m := fun hBad => by
                    apply hRetFail.val 3 _ (by decide)
                    unfold vkceMergeShellsEval; rw [ite_eq_right hNotEmpty]; dsimp only
                    rw [hP1, ← hPassEq]; unfold vkceMergeShellsEval.pass1
                    rw [vkce_shellRangeValid_bool_false hBad]; rfl
                  apply vkce_merge_pass1_i128_wp hShk (fun hBad => hFail3Sh fun h => hBad ⟨h.1,
                    h.2.1, h.2.2.1,
                    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
                    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
                  intro hP1A
                  apply vkce_merge_pass1_aabb_wp hShk.1 hShk.2.1 hShk.2.2.1 hShk.2.2.2.1
                    hShk.2.2.2.2.1 hShk.2.2.2.2.2.1
                    hShk.2.2.2.2.2.2.2.2.2.2.2.2.1 hShk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    hShk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hShk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    hShk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hShk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    (fun hBad => hFail3Sh fun h => hBad h.2.2.2.2.2.2.2.2.2.2)
                  intro hP1B
                  have hVsh : VkceShellRangeValid sh :=
                    ⟨hP1A.1, hP1A.2.1, hP1A.2.2.1, hP1A.2.2.2.1, hP1A.2.2.2.2.1, hP1A.2.2.2.2.2.1,
                     hP1A.2.2.2.2.2.2.1, hP1A.2.2.2.2.2.2.2.1, hP1A.2.2.2.2.2.2.2.2.1,
                       hP1A.2.2.2.2.2.2.2.2.2,
                     hP1B⟩
                  dsimp only
                  refine vkce_merge_cav_tail_wp (nOut :=
                    nOut) (by omega) hvLo hvHi heLo heHi halLo halHi hahLo hahHi
                    hMnX hMnY hMnZ hMxX hMxY hMxZ (by omega) hVsh
                    hShk.2.2.2.2.2.2.2.2.1.1 hShk.2.2.2.2.2.2.2.2.2.1.1
                    hShk.2.2.2.2.2.2.2.2.2.2.1.1 hShk.2.2.2.2.2.2.2.2.2.2.2.1.1
                    (fun hBad => by
                      apply hRetFail.val 6 _ (by decide)
                      unfold vkceMergeShellsEval; rw [ite_eq_right hNotEmpty]; dsimp only
                      rw [hP1, ← hPassEq]; unfold vkceMergeShellsEval.pass1
                      rw [(vkce_shellRangeValid_bool_iff sh).mpr hVsh]
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rcases hBad with ⟨hc0, hle⟩ | ⟨hcn, hnn⟩
                      · rw [ite_eq_left hc0, ite_eq_left hle]; rfl
                      · rw [ite_eq_right hcn, ite_eq_left hnn]; rfl)
                    (fun hOkSign => by
                      have hk1 : (kBv + (1 : BitVec 64)).toNat = kBv.toNat + 1 :=
                        vkce_bv64_add1_toNat (x := kBv) (by omega)
                      have hsvB :=
                        vkce_shell_val_bound sh.vol6 hShk.2.2.2.2.2.2.2.2.1.1 hVsh.2.1 hVsh.2.2.1
                      have hseB :=
                        vkce_shell_nonneg_bound sh.vol6Err hShk.2.2.2.2.2.2.2.2.2.1.1 hVsh.2.2.2.1
                          hVsh.2.2.2.2.1
                      have hsalB :=
                        vkce_shell_nonneg_bound sh.area2Lo hShk.2.2.2.2.2.2.2.2.2.2.1.1
                          hVsh.2.2.2.2.2.1 hVsh.2.2.2.2.2.2.1
                      have hsahB :=
                        vkce_shell_nonneg_bound sh.area2Hi hShk.2.2.2.2.2.2.2.2.2.2.2.1.1
                          hVsh.2.2.2.2.2.2.2.1 hVsh.2.2.2.2.2.2.2.2.1
                      have hSel : ∀ (c : Prop) [Decidable c] (a b : Int),
                          vkceInUv a → vkceInUv b → vkceInUv (if c then a else b) := by
                        intro c _ a b ha hb; by_cases h : c
                        · rw [ite_eq_left h]; exact ha
                        · rw [ite_eq_right h]; exact hb
                      apply ih1
                      refine ⟨⟨rfl, by rw [hk1]; exact Nat.succ_le_of_lt hkLt,
                        v6 + vkabI128Val sh.vol6, err + vkabI128Val sh.vol6Err,
                        al + vkabI128Val sh.area2Lo, ah + vkabI128Val sh.area2Hi,
                        _, _, _, _, _, _,
                        (if sh.isCavity = 0 then nOut + 1 else nOut),
                        (if sh.isCavity = 0 then nCav else nCav + 1),
                        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                        hSel _ _ _ (hSel _ _ _ hVsh.2.2.2.2.2.2.2.2.2.2.1 (hSel _ _ _
                          hVsh.2.2.2.2.2.2.2.2.2.2.1 hMnX)) hMnX,
                        hSel _ _ _ (hSel _ _ _ hVsh.2.2.2.2.2.2.2.2.2.2.2.1 (hSel _ _ _
                          hVsh.2.2.2.2.2.2.2.2.2.2.2.1 hMnY)) hMnY,
                        hSel _ _ _ (hSel _ _ _ hVsh.2.2.2.2.2.2.2.2.2.2.2.2.1 (hSel _ _ _
                          hVsh.2.2.2.2.2.2.2.2.2.2.2.2.1 hMnZ)) hMnZ,
                        hSel _ _ _ (hSel _ _ _ hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hSel _ _ _
                          hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMxX)) hMxX,
                        hSel _ _ _ (hSel _ _ _ hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hSel _ _ _
                          hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMxY)) hMxY,
                        hSel _ _ _ (hSel _ _ _ hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hSel _ _ _
                          hVsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMxZ)) hMxZ,
                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                          rfl, ?_⟩,
                        by
                          dsimp only; rw [hk1]
                          exact Nat.sub_succ_lt_self shells.length kBv.toNat hkLt⟩
                      · rw [hk1];
                          exact Int.le_trans (show -(((kBv.toNat + 1 : Nat) : Int) * 2 ^ 115) ≤
                          -(kBv.toNat : Int) * 2 ^ 115 + -(2 ^ 115) by rw [Int.natCast_add]; omega)
                          (Int.add_le_add hvLo hsvB.1)
                      · rw [hk1]; exact Int.le_trans (Int.add_le_add hvHi hsvB.2)
                          (show (kBv.toNat : Int) * 2 ^ 115 + 2 ^ 115 ≤
                            ((kBv.toNat + 1 : Nat) : Int) * 2 ^ 115 by rw [Int.natCast_add]; omega)
                      · omega
                      · rw [hk1]; exact Int.le_trans (Int.add_le_add heHi hseB.2)
                          (show (kBv.toNat : Int) * 2 ^ 115 + 2 ^ 115 ≤
                            ((kBv.toNat + 1 : Nat) : Int) * 2 ^ 115 by rw [Int.natCast_add]; omega)
                      · omega
                      · rw [hk1]; exact Int.le_trans (Int.add_le_add halHi hsalB.2)
                          (show (kBv.toNat : Int) * 2 ^ 115 + 2 ^ 115 ≤
                            ((kBv.toNat + 1 : Nat) : Int) * 2 ^ 115 by rw [Int.natCast_add]; omega)
                      · omega
                      · rw [hk1]; exact Int.le_trans (Int.add_le_add hahHi hsahB.2)
                          (show (kBv.toNat : Int) * 2 ^ 115 + 2 ^ 115 ≤
                            ((kBv.toNat + 1 : Nat) : Int) * 2 ^ 115 by rw [Int.natCast_add]; omega)
                      · rw [hk1]; split <;> omega
                      · rw [hk1]
                        unfold vkceMergeShellsEval.pass1 at hPassEq
                        rw [(vkce_shellRangeValid_bool_iff sh).mpr hVsh] at hPassEq
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPassEq
                        rcases hOkSign with ⟨hc0, hpos⟩ | ⟨hcn, hneg⟩
                        · rw [ite_eq_left hc0, ite_eq_right hpos] at hPassEq
                          simpa [sh, hc0] using hPassEq
                        · rw [ite_eq_right hcn, ite_eq_right hneg] at hPassEq
                          simpa [sh, hcn] using hPassEq)
              · ftactic =>
                  rename_i hNotLt
                  have hkEq : kBv.toNat = shells.length := by omega
                  rw [hkEq, List.drop_length] at hPassEq
                  unfold vkceMergeShellsEval.pass1 at hPassEq
                  have h0 : nOut = 0 := by
                    have := congrArg BitVec.toNat hc; rw [vkce_bv64_ofNat_toNat (by
                      omega)] at this;
                      exact this
                  apply hRetFail.val 6 _ (by decide)
                  unfold vkceMergeShellsEval; rw [ite_eq_right hNotEmpty]; dsimp only
                  rw [hP1, ← hPassEq]; simp [vkceOk, h0]
              · ftactic =>
                  rename_i hNotLt _
                  have hkEq : kBv.toNat = shells.length := by omega
                  rw [hkEq, List.drop_length] at hPassEq
                  unfold vkceMergeShellsEval.pass1 at hPassEq
                  have hKLe : (kBv.toNat : Int) ≤ 1024 := by omega
                  have hKMul : (kBv.toNat : Int) * 2 ^ 115 ≤ 2 ^ 125 :=
                    Int.le_trans (Int.mul_le_mul_of_nonneg_right hKLe (by decide)) (by decide)
                  have hKMulNeg : -(2 ^ 125 : Int) ≤ -(kBv.toNat : Int) * 2 ^ 115 := by
                    rw [Int.neg_mul]; omega
                  have hV6B : -(2 ^ 125 : Int) ≤ v6 ∧ v6 ≤ 2 ^ 125 :=
                    ⟨Int.le_trans hKMulNeg hvLo, Int.le_trans hvHi hKMul⟩
                  have hV6R := vkce_i128_ofInt_range (v := v6) ⟨by omega, by omega⟩
                  have hV6Val := vkce_i128_val_ofInt (v := v6) ⟨by omega, by omega⟩
                  have hLt := (vkce_merge_slt0 hV6R.2).mp hc
                  have hvLe0 : v6 ≤ 0 := by
                    rw [← hV6Val, vkce_i128_le_zero_iff hV6R.1]; exact Or.inl hLt
                  apply hRetFail.val 6 _ (by decide)
                  unfold vkceMergeShellsEval; rw [ite_eq_right hNotEmpty]; dsimp only
                  rw [hP1, ← hPassEq]; simp [vkceOk, hvLe0]
              · ftactic =>
                  rename_i hNotLt hnOutNeB
                  have hkEq : kBv.toNat = shells.length := by omega
                  rw [hkEq, List.drop_length] at hPassEq
                  unfold vkceMergeShellsEval.pass1 at hPassEq
                  have hnOutPos : nOut ≠ 0 := fun h0 => hnOutNeB (by rw [h0]; rfl)
                  have hKLe : (kBv.toNat : Int) ≤ 1024 := by omega
                  have hKMul : (kBv.toNat : Int) * 2 ^ 115 ≤ 2 ^ 125 :=
                    Int.le_trans (Int.mul_le_mul_of_nonneg_right hKLe (by decide)) (by decide)
                  have hKMulNeg : -(2 ^ 125 : Int) ≤ -(kBv.toNat : Int) * 2 ^ 115 := by
                    rw [Int.neg_mul]; omega
                  have hV6B : -(2 ^ 125 : Int) ≤ v6 ∧ v6 ≤ 2 ^ 125 :=
                    ⟨Int.le_trans hKMulNeg hvLo, Int.le_trans hvHi hKMul⟩
                  have hErrB : 0 ≤ err ∧ err ≤ 2 ^ 125 := ⟨heLo, Int.le_trans heHi hKMul⟩
                  have hAlB : 0 ≤ al ∧ al ≤ 2 ^ 125 := ⟨halLo, Int.le_trans halHi hKMul⟩
                  have hAhB : 0 ≤ ah ∧ ah ≤ 2 ^ 125 := ⟨hahLo, Int.le_trans hahHi hKMul⟩
                  have hV6R := vkce_i128_ofInt_range (v := v6) ⟨by omega, by omega⟩
                  have hV6Val := vkce_i128_val_ofInt (v := v6) ⟨by omega, by omega⟩
                  have hGe0 := vkce_merge_ge0 hV6R.2 hc
                  have hFail6 : VkceHold (v6 ≤ 0 → Q (6#64, ()) m) := ⟨fun hBad => by
                    apply hRetFail.val 6 _ (by decide)
                    unfold vkceMergeShellsEval; rw [ite_eq_right hNotEmpty]; dsimp only
                    rw [hP1, ← hPassEq]; simp [vkceOk, hBad]⟩
                  apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ ¬ v6 ≤ 0)
                  · rintro _ ⟨⟩ _ ⟨rfl, hv6Pos⟩
                    exact vkce_merge_pass2_wp hAdd hSub hLen hNLe hShRoM hV6B hErrB hAlB hAhB
                      hMnX hMnY hMnZ hMxX hMxY hMxZ (by omega) (by omega) hSlotsH.val
                      (fun hF => by
                        apply hRetFail.val 6 _ (by decide)
                        unfold vkceMergeShellsEval; rw [ite_eq_right hNotEmpty]; dsimp only
                        rw [hP1, ← hPassEq]; dsimp only
                        rw [ite_eq_right (show ¬ vkceOk ≠ vkceOk from fun h => h rfl),
                          ite_eq_right (show ¬ (nOut = 0 ∨ v6 ≤ 0) from fun h =>
                            by rcases h with h0 | hle; exact hnOutPos h0; exact hv6Pos hle)]
                        rw [hF]; rfl)
                      (fun hCavAll => by
                        have h := hPost'.val; dsimp only at h
                        have hEv : vkceMergeShellsEval shells = (vkceOk,
                            { totalVol6 := vkabI128OfInt v6, totalVol6Lo :=
                              vkabI128OfInt (v6 - err),
                              totalVol6Hi := vkabI128OfInt (v6 + err), totalArea2Lo :=
                                vkabI128OfInt al,
                              totalArea2Hi := vkabI128OfInt ah, minX := mnX, minY := mnY, minZ :=
                                mnZ,
                              maxX := mxX, maxY := mxY, maxZ := mxZ, nOuter := nOut, nCavity :=
                                nCav }) := by
                          unfold vkceMergeShellsEval; rw [ite_eq_right hNotEmpty]; dsimp only
                          rw [hP1, ← hPassEq]; dsimp only
                          rw [ite_eq_right (show ¬ vkceOk ≠ vkceOk from fun h => h rfl),
                            ite_eq_right (show ¬ (nOut = 0 ∨ v6 ≤ 0) from fun h =>
                              by rcases h with h0 | hle; exact hnOutPos h0; exact hv6Pos hle)]
                          rw [hCavAll]; rfl
                        rw [hEv] at h; simpa [vkceOk] using h)
                  · intro _ _; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i hHi0
                          have hH0 := (vkce_bv64_ofInt_eq_iff hV6R.2 (⟨by decide,
                            by decide⟩ : vkceInI64 0)).mp hHi0
                          have hL0 : (vkabI128OfInt v6).lo = 0 := by
                            have := congrArg BitVec.toNat hc;
                              rw [vkce_bv64_ofNat_toNat hV6R.1] at this; exact this
                          exact hFail6.val (by
                            rw [← hV6Val, vkce_i128_le_zero_iff hV6R.1];
                            exact Or.inr ⟨hH0, hL0⟩)
                      · ftactic =>
                          refine ⟨rfl, ?_⟩
                          rw [← hV6Val, vkce_i128_le_zero_iff hV6R.1]
                          rintro (hLt | ⟨_, hl0⟩)
                          · omega
                          · exact hc (by rw [hl0]; rfl)
                      · ftactic =>
                          refine ⟨rfl, ?_⟩
                          rw [← hV6Val, vkce_i128_le_zero_iff hV6R.1]
                          rintro (hLt | ⟨h0, _⟩)
                          · omega
                          · exact hc (by rw [h0]; rfl)

#assert_std3 vkce_merge_shell_vol_bounds_wp

end LeanQbe.T.Examples.BRep.Proofs
