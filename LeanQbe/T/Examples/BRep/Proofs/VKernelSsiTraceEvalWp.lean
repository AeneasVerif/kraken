/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Layer 1 Surface Value/Gradient & SSI Tangent WP Proofs (`11`–`12`, 100% Tier-1)
  (`BRep/Proofs/VKernelSsiTraceEvalWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for Fns `11`–`12`:
11. `vkst_eval_surf_grad_q_wp` (`brep_vkst_eval_surf_grad_q`)
12. `vkst_ssi_tangent_q_wp` (`brep_vkst_ssi_tangent_q`)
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
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Helper Lemmas for `VkstSurfGradOut` & Zero-Heartbeat Combinators -/

/-- Exact extraction of an `i128` into `i64` iff `hi = (lo_s < 0 ? -1 : 0)`. -/
public theorem vkst_i128_hi_sext_iff {v : VkabI128Model} (hLo : v.lo < 2 ^ 64) (hHi : vkstInI64
  v.hi) :
    let loBv := BitVec.ofNat 64 v.lo
    let hiBv := BitVec.ofInt 64 v.hi
    let expHi : BitVec 64 := if loBv.slt 0#64 then (0 : BitVec 64) - 1#64 else 0#64
    (hiBv = expHi ↔ vkstInI64 (vkabI128Val v)) ∧
    (hiBv = expHi → loBv = BitVec.ofInt 64 (vkabI128Val v)) := by
  dsimp only
  have hLoN : (BitVec.ofNat 64 v.lo).toNat = v.lo := vkst_bv64_ofNat_toNat hLo
  have hLoSlt : (BitVec.ofNat 64 v.lo).slt 0#64 = true ↔ 2 ^ 63 ≤ v.lo := by
    rw [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, hLoN]
    change (if 2 * v.lo < 2 ^ 64 then (v.lo : Int) else (v.lo : Int) - (2 ^ 64 : Int)) < 0 ↔ _
    split <;> omega
  have hExp : (if (BitVec.ofNat 64 v.lo).slt 0#64 then (0 : BitVec 64) - 1#64 else 0#64) =
      BitVec.ofInt 64 (if 2 ^ 63 ≤ v.lo then -1 else 0) := by
    by_cases h : 2 ^ 63 ≤ v.lo
    · rw [ite_eq_left (hLoSlt.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right (mt hLoSlt.mp h), ite_eq_right h]; rfl
  rw [hExp, vkst_bv64_ofInt_eq_iff hHi (by split <;> decide)]
  constructor
  · unfold vkabI128Val vkstInI64
    by_cases h : 2 ^ 63 ≤ v.lo
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  · intro hHiEq
    apply BitVec.eq_of_toNat_eq
    rw [hLoN, BitVec.toNat_ofInt]
    unfold vkabI128Val
    by_cases h : 2 ^ 63 ≤ v.lo
    · rw [ite_eq_left h] at hHiEq; rw [hHiEq]
      have hMod : ((-1 : Int) * (2 ^ 64 : Int) + (v.lo : Int)) % ((2 ^ 64 : Nat) : Int) =
          (v.lo : Int) := by
        change ((-1 : Int) * (2 ^ 64 : Int) + (v.lo : Int)) % (2 ^ 64 : Int) = (v.lo : Int)
        rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hMod]; omega
    · rw [ite_eq_right h] at hHiEq; rw [hHiEq]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Lift read-only `VkstSurfRoAt` across separation frame `Eq mR ⋆ F`. -/
public theorem vkst_surfRoAt_frame {p : BitVec 64} {s : VkabSurfModel} {mR M : Mem 64}
    {F : Mem 64 → Prop} (hM : (Eq mR ⋆ F) M) (h : VkstSurfRoAt p s mR) :
    VkstSurfRoAt p s M :=
  ⟨h.1, loadVal_frame hM h.2.1, loadVal_frame hM h.2.2.1, loadVal_frame hM h.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.1, loadVal_frame hM h.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.1, loadVal_frame hM h.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.1, loadVal_frame hM h.2.2.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.1, loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Lift read-only `VkstRatPt3RoAt` across separation frame `Eq mR ⋆ F`. -/
public theorem vkst_ratPt3RoAt_frame {p : BitVec 64} {pt : VkstRatPt3Model} {mR M : Mem 64}
    {F : Mem 64 → Prop} (hM : (Eq mR ⋆ F) M) (h : VkstRatPt3RoAt p pt mR) :
    VkstRatPt3RoAt p pt M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.1, loadVal_frame hM h.2.2.2.2.2.1,
    loadVal_frame hM h.2.2.2.2.2.2.1, loadVal_frame hM h.2.2.2.2.2.2.2⟩

/-- Convert `VkstSurfGradOutAt p o` back into 12 writable word slots. -/
public theorem vkst_word64Slots_of_surfGradOutAt {p : BitVec 64} {o : VkstSurfGradOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstSurfGradOutAt p o ⋆ R) m) :
    (VkstWord64Slots p 12 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have h0 : (VkstI128At p o.val ⋆ (VkstI128At (p + 16#64) o.gx ⋆
      (VkstI128At (p + 32#64) o.gy ⋆ (VkstI128At (p + 48#64) o.gz ⋆
      (cell64 (p + 64#64) (BitVec.ofInt 64 o.valSgn) ⋆
      (cell64 (p + 72#64) (BitVec.ofNat 64 o.qScale) ⋆
      (cell64 (p + 80#64) (BitVec.ofNat 64 o.gScale) ⋆
      (cell64 (p + 88#64) (BitVec.ofNat 64 o.gradNz) ⋆ R)))))))) m := by
    have := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩; fperm this
  have h1 := vkst_word64Slots_of_i128At h0
  have h2 := vkst_word64Slots_of_i128At (fperm% h1 : (VkstI128At (p + 16#64) _ ⋆ _) m)
  have h3 := vkst_word64Slots_of_i128At (fperm% h2 : (VkstI128At (p + 32#64) _ ⋆ _) m)
  have h4 := vkst_word64Slots_of_i128At (fperm% h3 : (VkstI128At (p + 48#64) _ ⋆ _) m)
  have h5 := vkst_word64Slots_of_cell64 (fperm% h4 : (cell64 (p + 64#64) _ ⋆ _) m)
  have h6 := vkst_word64Slots_of_cell64 (fperm% h5 : (cell64 (p + 72#64) _ ⋆ _) m)
  have h7 := vkst_word64Slots_of_cell64 (fperm% h6 : (cell64 (p + 80#64) _ ⋆ _) m)
  have h8 := vkst_word64Slots_of_cell64 (fperm% h7 : (cell64 (p + 88#64) _ ⋆ _) m)
  have hc1 := vkst_word64Slots_append p 2 2
  have hc2 := vkst_word64Slots_append p 4 2
  have hc3 := vkst_word64Slots_append p 6 2
  have hc4 := vkst_word64Slots_append p 8 1
  have hc5 := vkst_word64Slots_append p 9 1
  have hc6 := vkst_word64Slots_append p 10 1
  have hc7 := vkst_word64Slots_append p 11 1
  rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1]; fperm h8

/-- Exact range check for `((u64)x + 16384 * q) > 2 * (16384 * q)` after `fsteps_nogrp`. -/
public theorem vkst_scaled_shift_iff {x : Int} {q : Nat} (hx : vkstInI64 x) (hq : q ≤ 256) :
    (BitVec.toNat (16384 : BitVec 64) * (q % 2 ^ 64) % 2 ^ 64 *
      BitVec.toNat (2 : BitVec 64) % 2 ^ 64 <
      ((BitVec.ofInt 64 x).toNat +
        BitVec.toNat (16384 : BitVec 64) * (q % 2 ^ 64)) % 2 ^ 64) ↔
      ¬ vkstInScaledQ q x := by
  have h16 : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  rw [h16, h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  have hEq : (((BitVec.ofInt 64 x).toNat + 16384 * q) % 2 ^ 64) =
      (BitVec.ofInt 64 x + BitVec.ofNat 64 (16384 * q)).toNat := by
    rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat (by omega)]
  have hSpn : 16384 * q * 2 = (BitVec.ofNat 64 (2 * (16384 * q))).toNat := by
    rw [vkst_bv64_ofNat_toNat (by omega)]; omega
  rw [hEq, hSpn]
  constructor
  · intro hgt hv
    unfold vkstInScaledQ vkstCoordBound at hv
    exact vkst_bv64_shift_fail hx (B := 16384 * q) (by omega) hgt ⟨by omega, by omega⟩
  · intro hnot
    exact Classical.byContradiction fun hle => by
      have hok := vkst_bv64_shift_ok hx (B := 16384 * q) (by omega) hle
      exact hnot ⟨by unfold vkstCoordBound; omega, by unfold vkstCoordBound; omega⟩

/-- Zero-heartbeat combinator for `load64 (base + off)`. -/
public theorem vkst_wp_ld64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.add i64) (.var base, .imm off, ())) fun p =>
       .load i64 (.var p.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, h, hk⟩

/-- Zero-heartbeat combinator for `if (hi != (lo < 0 ? -1 : 0)) return err; else cont`. -/
public theorem vkst_wp_sext_ne_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base off lo hi err : BitVec 64} {k : Expr Val Cont [i64]}
    (hLd : loadVal m i64 (base + off) = some hi)
    (hFail : hi ≠ (if lo.slt 0#64 then (0 : BitVec 64) - 1#64 else 0#64) → Q (err, ()) m)
    (hOk : hi = (if lo.slt 0#64 then (0 : BitVec 64) - 1#64 else 0#64) → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.add i64) (.var base, .imm off, ())) fun pa =>
       .load i64 (.var pa.1) fun lhi =>
       .group (sig := [[i64]])
         (fun _ => Blocks.cons (fun pe =>
           .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var lhi, .var pe.1, ())) fun c =>
           .jnz (.var c.1) (.ret (.imm err, ())) k) Blocks.nil)
         (fun J =>
           .let_ (Op.mk (OpCode.cmp .slt i64 .bool rfl) (.var lo, .imm 0#64, ())) fun s =>
           .jnz (.var s.1)
             (.let_ (Op.mk (OpCode.sub i64) (.imm 0#64, .imm 1#64, ())) fun m1 =>
              .jump J.1 (.var m1.1, ()))
             (.jump J.1 (.imm 0#64, ())))) m := by
  apply vkst_wp_ld64_off hLd
  apply wp_join_group (ts := [i64])
    (P := fun (e, ()) ml => m = ml ∧ e = if lo.slt 0#64 then (0 : BitVec 64) - 1#64 else 0#64)
  · rintro _ ⟨e, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    exact ⟨fun h => hFail (of_decide_eq_true h),
           fun h => hOk (Classical.not_not.mp (of_decide_eq_false h))⟩
  · intro _ hJ
    dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, lift2, Arg.val]
    refine ⟨fun h => hJ _ m ⟨rfl, by rw [ite_eq_left h]; rfl⟩,
            fun h => hJ _ m ⟨rfl, by rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]⟩⟩

/-- Zero-heartbeat combinator for `if (1 != 1) return 1; else cont` after a successful call. -/
public theorem vkst_wp_rc_eq1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {k : Expr Val Cont [i64]} (hk : wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var 1#64, .imm 1#64, ())) fun c =>
       .jnz (.var c.1) (.ret (.var 1#64, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => absurd (of_decide_eq_true h) (by decide), fun _ => hk⟩

/-- Zero-heartbeat combinator for `if ((u64)x + B > 2*B) return err; else cont`. -/
public theorem vkst_wp_shift_gt_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {x bnd spn err : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : spn.toNat < (x + bnd).toNat → Q (err, ()) m)
    (hOk : ¬ spn.toNat < (x + bnd).toNat → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.add i64) (.var x, .imm bnd, ())) fun pa =>
       .let_ (Op.mk (OpCode.cmp .ugt i64 .bool rfl) (.var pa.1, .imm spn, ())) fun pc =>
       .jnz (.var pc.1) (.ret (.imm err, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, liftCmp, CmpOp.evalBits, Arg.val, BitVec.ult]
  exact ⟨fun h => hFail (of_decide_eq_true h), fun h => hOk (of_decide_eq_false h)⟩

#assert_std3 vkst_i128_hi_sext_iff
#assert_std3 vkst_surfRoAt_frame
#assert_std3 vkst_ratPt3RoAt_frame
#assert_std3 vkst_word64Slots_of_surfGradOutAt
#assert_std3 vkst_scaled_shift_iff
#assert_std3 vkst_wp_ld64_off
#assert_std3 vkst_wp_sext_ne_ret
#assert_std3 vkst_wp_rc_eq1
#assert_std3 vkst_wp_shift_gt_ret

/-! ## 2. Function `11`: `brep_vkst_eval_surf_grad_q` WP Proof -/

private theorem vkst_bv64_toInt_in64 (x : BitVec 64) : vkstInI64 x.toInt :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

private theorem vkst_i128_mul_id (x y : BitVec 64) :
    vkstMul128Hi x.toInt y.toInt * (2 ^ 64 : Int) + ((x * y).toNat : Int) = x.toInt * y.toInt := by
  have h1 : x * y = BitVec.ofInt 64 (x.toInt * y.toInt) := by
    conv => lhs; rw [← BitVec.ofInt_toInt (x := x), ← BitVec.ofInt_toInt (x := y)]
    exact vkst_bv64_ofInt_mul x.toInt y.toInt
  have hnn : 0 ≤ x.toInt * y.toInt % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
  have hMod : ((x * y).toNat : Int) = x.toInt * y.toInt % (2 ^ 64 : Int) := by
    rw [h1, BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg hnn
  have hdm := Int.mul_ediv_add_emod (x.toInt * y.toInt) (2 ^ 64 : Int)
  unfold vkstMul128Hi; rw [hMod]
  change (x.toInt * y.toInt / (2 ^ 64 : Int)) * (2 ^ 64 : Int) +
    x.toInt * y.toInt % (2 ^ 64 : Int) = x.toInt * y.toInt
  omega

private theorem vkst_eval_surf_grad_store_i128 {p : BitVec 64} {a b : Int}
    (ha : vkstInI64 a) (hb : vkstInI64 b) {R : Mem 64 → Prop} {m : Mem 64}
    (hSlots : (VkstWord64Slots p 2 ⋆ R) m) :
    let vLo := BitVec.ofInt 64 a * BitVec.ofInt 64 b
    let vHi := BitVec.ofInt 64 (vkstMul128Hi a b)
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p vLo) i64 (p + 8#64) ∧
    (VkstI128At p (vkabI128OfInt (a * b)) ⋆ R)
      (storeMem (storeMem m i64 p vLo) i64 (p + 8#64) vHi) := by
  dsimp only
  have hS1 : (VkstWord64Slots p 1 ⋆ (VkstWord64Slots (p + 8#64) 1 ⋆ R)) m := by
    have happ := vkst_word64Slots_append p 1 1
    rw [show p + BitVec.ofNat 64 (8 * 1) = p + 8#64 from rfl] at happ
    rw [happ] at hSlots; fperm hSlots
  obtain ⟨hok1, hm1⟩ := vkst_word64Slots_one_store
    (BitVec.ofInt 64 a * BitVec.ofInt 64 b) hS1
  have hS2 : (VkstWord64Slots (p + 8#64) 1 ⋆
      (cell64 p (BitVec.ofInt 64 a * BitVec.ofInt 64 b) ⋆ R))
      (storeMem m i64 p (BitVec.ofInt 64 a * BitVec.ofInt 64 b)) := by fperm hm1
  obtain ⟨hok2, hm2⟩ := vkst_word64Slots_one_store
    (BitVec.ofInt 64 (vkstMul128Hi a b)) hS2
  have hProd : vkstInI128 (a * b) := by
    unfold vkstInI64 at ha hb; unfold vkstInI128
    have := vkst_int_mul_bound (a := a) (b := b) (A := 2 ^ 63) (B := 2 ^ 63)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    constructor <;> omega
  have hRng := vkst_i128_ofInt_range hProd
  have hLoEq : BitVec.ofInt 64 a * BitVec.ofInt 64 b =
      BitVec.ofNat 64 (vkabI128OfInt (a * b)).lo := by
    rw [vkst_bv64_ofInt_mul]; apply BitVec.eq_of_toNat_eq
    unfold vkabI128OfInt; dsimp only
    rw [BitVec.toNat_ofInt]; exact (vkst_bv64_ofNat_toNat hRng.1).symm
  have hHiEq : BitVec.ofInt 64 (vkstMul128Hi a b) =
      BitVec.ofInt 64 (vkabI128OfInt (a * b)).hi := by
    congr 1; unfold vkstMul128Hi vkabI128OfInt; dsimp only
    have hModGe : 0 ≤ (a * b) % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    have hToN : (((a * b) % (2 ^ 64 : Int)).toNat : Int) = (a * b) % (2 ^ 64 : Int) :=
      Int.toNat_of_nonneg hModGe
    have hdm := Int.mul_ediv_add_emod (a * b) (2 ^ 64 : Int)
    have hDiff : a * b - (((a * b) % (2 ^ 64 : Int)).toNat : Int) =
        ((a * b) / (2 ^ 64 : Int)) * (2 ^ 64 : Int) := by rw [hToN]; omega
    rw [hDiff, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]; rfl
  refine ⟨hok1, hok2, ?_⟩
  rw [hLoEq, hHiEq] at hm2 ⊢
  have hP : ((cell64 p (BitVec.ofNat 64 (vkabI128OfInt (a * b)).lo) ⋆
      cell64 (p + 8#64) (BitVec.ofInt 64 (vkabI128OfInt (a * b)).hi)) ⋆ R)
      (storeMem (storeMem m i64 p (BitVec.ofNat 64 (vkabI128OfInt (a * b)).lo)) i64 (p + 8#64)
        (BitVec.ofInt 64 (vkabI128OfInt (a * b)).hi)) := by fperm hm2
  obtain ⟨ma, mb, hua, hdja, hC, hR'⟩ := sep_iff.mp hP
  exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hRng.1, hRng.2, hC⟩, hR'⟩

private theorem vkst_wp_passthru14 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64]}
    {body : Tup Cont [[i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64]] →
      Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64],
      (∀ xs ml, P xs ml → J2 xs ml) → wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64,
      i64]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
          Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.1,
          Arg.var p.2.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.2.2.1,
          Arg.var p.2.2.2.2.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.2.2.2.2.1,
          Arg.var p.2.2.2.2.2.2.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ()))
        Blocks.nil)
      body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkst_curve_jnz_eq_zext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {x : BitVec 64} {imm : BitVec 32} {t e : Expr Val Cont rs}
    (hT : x = BitVec.setWidth 64 imm → wp Γ Q X t m)
    (hF : x ≠ BitVec.setWidth 64 imm → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.zext 32 64) (.imm imm, ())) fun z =>
       .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var x, .var z.1, ())) fun p =>
       .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem vkst_eval_surf_i64_bounds {s : VkabSurfModel} {pt : VkstRatPt3Model}
    (hV : VkstSurfEvalQValid s pt) :
    let loc := vkcbSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q
    let lx := loc.1; let ly := loc.2.1; let lz := loc.2.2
    let qsc : Int := (pt.q : Int) * (s.frameScale : Int)
    let uvlx := lx * s.ux + ly * s.vx; let uvly := lx * s.uy + ly * s.vy
    let uvlz := lx * s.uz + ly * s.vz
    let wlzx := lz * s.wx; let wlzy := lz * s.wy; let wlzz := lz * s.wz
    let rho2 := lx * lx + ly * ly; let lz2 := lz * lz
    let qsr1 := qsc * s.r1; let qsr2 := qsc * s.r2
    let qsr1_2 := qsr1 * qsr1; let qsr2_2 := qsr2 * qsr2
    let d2 := rho2 + lz2
    let qv := d2 + qsr1_2 - qsr2_2; let qxy := d2 - qsr1_2 - qsr2_2
    vkstInI64 lz ∧ vkstInI64 rho2 ∧ vkstInI64 lz2 ∧ vkstInI64 d2 ∧
    vkstInI64 qsr1 ∧ vkstInI64 (4 * qsr1_2) ∧ vkstInI64 qv ∧ vkstInI64 qxy ∧
    vkstInI64 (s.r1 * s.r1) ∧ vkstInI64 (s.r2 * s.r2) ∧
    vkstInI64 (2 * (s.r2 * s.r2)) ∧ vkstInI64 (-(2 * (s.r1 * s.r1))) ∧
    vkstInI64 uvlx ∧ vkstInI64 uvly ∧ vkstInI64 uvlz ∧
    vkstInI64 wlzx ∧ vkstInI64 wlzy ∧ vkstInI64 wlzz ∧
    vkstInI64 (uvlx + wlzx) ∧ vkstInI64 (uvly + wlzy) ∧ vkstInI64 (uvlz + wlzz) ∧
    vkstInI64 (4 * uvlx) ∧ vkstInI64 (4 * uvly) ∧ vkstInI64 (4 * uvlz) ∧
    vkstInI64 (4 * wlzx) ∧ vkstInI64 (4 * wlzy) ∧ vkstInI64 (4 * wlzz) ∧
    vkstInI64 s.wx ∧ vkstInI64 s.wy ∧ vkstInI64 s.wz := by
  rcases hV with ⟨hS, hq1, hq2, hqs, hx, hy, hz⟩
  have hcbV : VkcbSurfEvalQValid s pt.xQ pt.yQ pt.zQ pt.q :=
    ⟨hS, hq1, by dsimp only [vkcbMaxQ, vkstMaxQ] at *; omega,
      by dsimp only [vkcbMaxQS, vkstMaxQS] at *; omega, hx, hy, hz⟩
  have hLoc := vkcb_surf_local_q_bounds hcbV
  dsimp only [vkcbSurfLocalQ] at hLoc ⊢
  generalize (pt.xQ - (pt.q : Int) * s.cx) * s.ux + (pt.yQ - (pt.q : Int) * s.cy) * s.uy +
    (pt.zQ - (pt.q : Int) * s.cz) * s.uz = lx at hLoc ⊢
  generalize (pt.xQ - (pt.q : Int) * s.cx) * s.vx + (pt.yQ - (pt.q : Int) * s.cy) * s.vy +
    (pt.zQ - (pt.q : Int) * s.cz) * s.vz = ly at hLoc ⊢
  generalize (pt.xQ - (pt.q : Int) * s.cx) * s.wx + (pt.yQ - (pt.q : Int) * s.cy) * s.wy +
    (pt.zQ - (pt.q : Int) * s.cz) * s.wz = lz at hLoc ⊢
  rcases hLoc with ⟨_, _, _, hlx, hly, hlz, _, hqr1, hqr2, hrho2, hlz2, hd2, hqv, _⟩
  have hqr12 := vkst_int_mul_bound hqr1 hqr1
  have hqr22 := vkst_int_mul_bound hqr2 hqr2
  have hux := hS.2.2.2.2.2.2.2.1; have huy := hS.2.2.2.2.2.2.2.2.1
  have huz := hS.2.2.2.2.2.2.2.2.2.1; have hvx := hS.2.2.2.2.2.2.2.2.2.2.1
  have hvy := hS.2.2.2.2.2.2.2.2.2.2.2.1; have hvz := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwx := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hwy := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwz := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr1 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr2 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold vkabInFrame vkabFrameScaleMaxI at hux huy huz hvx hvy hvz hwx hwy hwz
  unfold vkabInCoord vkabCoordBound at hr1 hr2
  have hr12 := vkst_int_mul_bound hr1 hr1; have hr22 := vkst_int_mul_bound hr2 hr2
  have huv : ∀ {u v : Int}, -1024 ≤ u ∧ u ≤ 1024 → -1024 ≤ v ∧ v ≤ 1024 →
      -(2 ^ 41 : Int) ≤ lx * u + ly * v ∧ lx * u + ly * v ≤ 2 ^ 41 := fun {u v} hu hv => by
    have := vkst_int_mul_bound (a := lx) (b := u) (A := 2 ^ 30) (B := 2 ^ 10) ⟨by omega,
      by omega⟩ ⟨by omega, by omega⟩
    have := vkst_int_mul_bound (a := ly) (b := v) (A := 2 ^ 30) (B := 2 ^ 10) ⟨by omega,
      by omega⟩ ⟨by omega, by omega⟩
    omega
  have hwl : ∀ {w : Int}, -1024 ≤ w ∧ w ≤ 1024 →
      -(2 ^ 40 : Int) ≤ lz * w ∧ lz * w ≤ 2 ^ 40 := fun {w} hw =>
    vkst_int_mul_bound (a := lz) (b := w) (A := 2 ^ 30) (B := 2 ^ 10) ⟨by omega,
      by omega⟩ ⟨by omega, by omega⟩
  have h1 := huv hux hvx; have h2 := huv huy hvy; have h3 := huv huz hvz
  have h4 := hwl hwx; have h5 := hwl hwy; have h6 := hwl hwz
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem vkst_eval_cyl_grad_eq (lx ly u v : Int) :
    (lx * u + ly * v) * 2 + 0 * 0 = 2 * (lx * u + ly * v) := by omega

private theorem vkst_eval_cone_grad_eq (lx ly lz u v w r1 r2 : Int) :
    (lx * u + ly * v) * (2 * (r2 * r2)) + lz * w * -(2 * (r1 * r1)) =
      2 * (r2 * r2) * (lx * u + ly * v) - 2 * (r1 * r1) * (lz * w) := by grind

private theorem vkst_eval_sphere_grad_eq (lx ly lz u v w : Int) :
    (lx * u + ly * v + lz * w) * 2 + 0 * 0 = 2 * (lx * u + ly * v + lz * w) := by omega

private theorem vkst_call_mul128_hi {Γ : Env} {X : XPost} {m : Mem 64}
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    {a b : BitVec 64} {k : Tup Val [i64] → Mem 64 → Prop}
    (hk : k (BitVec.ofInt 64 (vkstMul128Hi a.toInt b.toInt), ()) m) :
    ∃ P E, Γ "brep_vkst_mul128_hi" [i64, i64] [i64] (a, b, ()) m P E ∧
      (∀ r m', P r m' → k r m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m') :=
  ⟨fun r m' => r = (BitVec.ofInt 64 (vkstMul128Hi a.toInt b.toInt), ()) ∧ m' = m,
   fun _ _ _ _ => False, hMulHi _ _ _ _ ⟨rfl, rfl⟩,
   by rintro _ _ ⟨rfl, rfl⟩; exact hk, fun _ _ _ _ h => h.elim⟩

private theorem vkst_call_add_i128 {Γ : Env} {X : XPost} {m : Mem 64}
    (hAdd128 : Γ.Has "brep_vkst_add_i128" vkstAddI128Spec)
    {p lo hi : BitVec 64} {cur : VkabI128Model} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Mem 64 → Prop}
    (hRng : vkstInI128 (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))))
    (hMem : (VkstI128At p cur ⋆ R) m)
    (hk : ∀ m', (VkstI128At p (vkabI128OfInt
      (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) ⋆ R) m' →
      k (1#64, ()) m') :
    ∃ P E, Γ "brep_vkst_add_i128" [i64, i64, i64] [i64] (p, lo, hi, ()) m P E ∧
      (∀ r m', P r m' → k r m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m') :=
  ⟨fun r m' => r = (1#64, ()) ∧ (VkstI128At p (vkabI128OfInt
      (vkabI128Val cur + (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) ⋆ R) m',
   fun _ _ _ _ => False,
   hAdd128 _ _ _ _ ⟨cur, R, hRng, hMem, fun m' hm' => ⟨rfl, hm'⟩⟩,
   by rintro _ m' ⟨rfl, hm'⟩; exact hk m' hm', fun _ _ _ _ h => h.elim⟩

private theorem vkst_call_sub_i128 {Γ : Env} {X : XPost} {m : Mem 64}
    (hSub128 : Γ.Has "brep_vkst_sub_i128" vkstSubI128Spec)
    {p lo hi : BitVec 64} {cur : VkabI128Model} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Mem 64 → Prop}
    (hRng : vkstInI128 (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int))))
    (hMem : (VkstI128At p cur ⋆ R) m)
    (hk : ∀ m', (VkstI128At p (vkabI128OfInt
      (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) ⋆ R) m' →
      k (1#64, ()) m') :
    ∃ P E, Γ "brep_vkst_sub_i128" [i64, i64, i64] [i64] (p, lo, hi, ()) m P E ∧
      (∀ r m', P r m' → k r m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m') :=
  ⟨fun r m' => r = (1#64, ()) ∧ (VkstI128At p (vkabI128OfInt
      (vkabI128Val cur - (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)))) ⋆ R) m',
   fun _ _ _ _ => False,
   hSub128 _ _ _ _ ⟨cur, R, hRng, hMem, fun m' hm' => ⟨rfl, hm'⟩⟩,
   by rintro _ m' ⟨rfl, hm'⟩; exact hk m' hm', fun _ _ _ _ h => h.elim⟩

private theorem vkst_eval_surf_grad_store_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {R : Mem 64 → Prop} {pOut va vb vc vd b1 b2 axX axY axZ bxX bxY bxZ : BitVec 64}
    {s : VkabSurfModel} {pt : VkstRatPt3Model}
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    (hAdd128 : Γ.Has "brep_vkst_add_i128" vkstAddI128Spec)
    (hSub128 : Γ.Has "brep_vkst_sub_i128" vkstSubI128Spec)
    (hV : VkstSurfEvalQValid s pt)
    (hSlotsR : (VkstWord64Slots pOut 12 ⋆ R) m)
    (hValE : va.toInt * vb.toInt - vc.toInt * vd.toInt = vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q)
    (hGxE : axX.toInt * b1.toInt + bxX.toInt * b2.toInt = (vkstSurfGradRawQ s pt).1)
    (hGyE : axY.toInt * b1.toInt + bxY.toInt * b2.toInt = (vkstSurfGradRawQ s pt).2.1)
    (hGzE : axZ.toInt * b1.toInt + bxZ.toInt * b2.toInt = (vkstSurfGradRawQ s pt).2.2)
    (hQHold : VkstHold (∀ m', (VkstSurfGradOutAt pOut (vkstEvalSurfGradOut s pt) ⋆ R) m' →
      Q (1#64, ()) m')) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var va, .var vb, ())) fun p0 =>
       .store (t := i64) (.var p0.1) (.var pOut)
       (.call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var va, .var vb,
         ()) fun p1 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 8, ())) fun p2 =>
       .store (t := i64) (.var p1.1) (.var p2.1)
       (.let_ (Op.mk (OpCode.mul i64) (.var vc, .var vd, ())) fun p3 =>
       .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var vc, .var vd, ()) fun p4 =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_sub_i128" (.var pOut, .var p3.1,
         .var p4.1, ()) fun _ =>
       .let_ (Op.mk (OpCode.mul i64) (.var axX, .var b1, ())) fun p5 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 16, ())) fun p6 =>
       .store (t := i64) (.var p5.1) (.var p6.1)
       (.call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var axX, .var b1,
         ()) fun p7 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 24, ())) fun p8 =>
       .store (t := i64) (.var p7.1) (.var p8.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 16, ())) fun p9 =>
       .let_ (Op.mk (OpCode.mul i64) (.var bxX, .var b2, ())) fun p10 =>
       .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var bxX, .var b2,
         ()) fun p11 =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_add_i128" (.var p9.1, .var p10.1,
         .var p11.1, ()) fun _ =>
       .let_ (Op.mk (OpCode.mul i64) (.var axY, .var b1, ())) fun p12 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 32, ())) fun p13 =>
       .store (t := i64) (.var p12.1) (.var p13.1)
       (.call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var axY, .var b1,
         ()) fun p14 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 40, ())) fun p15 =>
       .store (t := i64) (.var p14.1) (.var p15.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 32, ())) fun p16 =>
       .let_ (Op.mk (OpCode.mul i64) (.var bxY, .var b2, ())) fun p17 =>
       .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var bxY, .var b2,
         ()) fun p18 =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_add_i128" (.var p16.1, .var p17.1,
         .var p18.1, ()) fun _ =>
       .let_ (Op.mk (OpCode.mul i64) (.var axZ, .var b1, ())) fun p19 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 48, ())) fun p20 =>
       .store (t := i64) (.var p19.1) (.var p20.1)
       (.call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var axZ, .var b1,
         ()) fun p21 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 56, ())) fun p22 =>
       .store (t := i64) (.var p21.1) (.var p22.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 48, ())) fun p23 =>
       .let_ (Op.mk (OpCode.mul i64) (.var bxZ, .var b2, ())) fun p24 =>
       .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var bxZ, .var b2,
         ()) fun p25 =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_add_i128" (.var p23.1, .var p24.1,
         .var p25.1, ()) fun _ =>
       .group (sig := [[i64]])
         (fun _ => Blocks.cons (fun pv =>
           .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 64, ())) fun s0 =>
           .store (t := i64) (.var pv.1) (.var s0.1)
           (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 72, ())) fun s1 =>
           .store (t := i64) (.var (BitVec.ofNat 64 (vkcbQScale s.kind pt.q))) (.var s1.1)
           (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 80, ())) fun s2 =>
           .store (t := i64) (.var (BitVec.ofNat 64 (vkstSurfGScale s.kind pt.q))) (.var s2.1)
           (.group (sig := [[i64]])
             (fun _ => Blocks.cons (fun pnz =>
               .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 88, ())) fun s3 =>
               .store (t := i64) (.var pnz.1) (.var s3.1) (.ret (.imm 1, ()))) Blocks.nil)
             (fun Jnz =>
               .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 16, ())) fun a1 =>
               .load i64 (.var a1.1) fun l1 =>
               .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var l1, .imm 0, ())) fun c1 =>
               .jnz (.var c1.1) (.jump Jnz.1 (.imm 1, ()))
               (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 24, ())) fun a2 =>
               .load i64 (.var a2.1) fun l2 =>
               .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var l2, .imm 0, ())) fun c2 =>
               .jnz (.var c2.1) (.jump Jnz.1 (.imm 1, ()))
               (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 32, ())) fun a3 =>
               .load i64 (.var a3.1) fun l3 =>
               .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var l3, .imm 0, ())) fun c3 =>
               .jnz (.var c3.1) (.jump Jnz.1 (.imm 1, ()))
               (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 40, ())) fun a4 =>
               .load i64 (.var a4.1) fun l4 =>
               .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var l4, .imm 0, ())) fun c4 =>
               .jnz (.var c4.1) (.jump Jnz.1 (.imm 1, ()))
               (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 48, ())) fun a5 =>
               .load i64 (.var a5.1) fun l5 =>
               .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var l5, .imm 0, ())) fun c5 =>
               .jnz (.var c5.1) (.jump Jnz.1 (.imm 1, ()))
               (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 56, ())) fun a6 =>
               .load i64 (.var a6.1) fun l6 =>
               .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var l6, .imm 0, ())) fun c6 =>
               .jnz (.var c6.1) (.jump Jnz.1 (.imm 1, ()))
                 (.jump Jnz.1 (.imm 0, ())))))))))))) Blocks.nil)
         (fun Js =>
           .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 8, ())) fun v1 =>
           .load i64 (.var v1.1) fun vh =>
           .let_ (Op.mk (OpCode.cmp .slt i64 .bool rfl) (.var vh, .imm 0, ())) fun cv1 =>
           .jnz (.var cv1.1)
             (.let_ (Op.mk (OpCode.sub i64) (.imm 0, .imm 1, ())) fun m1 =>
              .jump Js.1 (.var m1.1, ()))
           (.group (sig := [[i64]])
             (fun _ => Blocks.cons (fun pv2 => .jump Js.1 (.var pv2.1, ())) Blocks.nil)
             (fun Js2 =>
               .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 8, ())) fun v2 =>
               .load i64 (.var v2.1) fun vh2 =>
               .let_ (Op.mk (OpCode.cmp .sgt i64 .bool rfl) (.var vh2, .imm 0, ())) fun cv2 =>
               .jnz (.var cv2.1) (.jump Js2.1 (.imm 1, ()))
               (.load i64 (.var pOut) fun vl =>
                .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var vl, .imm 0, ())) fun cv3 =>
                .jnz (.var cv3.1) (.jump Js2.1 (.imm 1, ()))
                  (.jump Js2.1 (.imm 0, ()))))))))))))))) m := by
  have hGradB := vkst_eval_surf_grad_bounds hV
  have hqLe : pt.q ≤ 256 := hV.2.2.1
  have hSplitOut :
      (VkstWord64Slots pOut 2 ⋆ (VkstWord64Slots (pOut + 16#64) 2 ⋆
       (VkstWord64Slots (pOut + 32#64) 2 ⋆ (VkstWord64Slots (pOut + 48#64) 2 ⋆
        (VkstWord64Slots (pOut + 64#64) 1 ⋆ (VkstWord64Slots (pOut + 72#64) 1 ⋆
         (VkstWord64Slots (pOut + 80#64) 1 ⋆ (VkstWord64Slots (pOut + 88#64) 1 ⋆ R)))))))) m := by
    have a1 := vkst_word64Slots_append pOut 2 10
    have a2 := vkst_word64Slots_append (pOut + 16#64) 2 8
    have a3 := vkst_word64Slots_append (pOut + 32#64) 2 6
    have a4 := vkst_word64Slots_append (pOut + 48#64) 2 4
    have a5 := vkst_word64Slots_append (pOut + 64#64) 1 3
    have a6 := vkst_word64Slots_append (pOut + 72#64) 1 2
    have a7 := vkst_word64Slots_append (pOut + 80#64) 1 1
    simp only [BitVec.add_assoc] at a2 a3 a4 a5 a6 a7
    change VkstWord64Slots pOut 12 = (VkstWord64Slots pOut 2 ⋆ VkstWord64Slots (pOut +
      16#64) 10) at a1
    change VkstWord64Slots (pOut + 16#64) 10 = (VkstWord64Slots (pOut + 16#64) 2 ⋆
      VkstWord64Slots (pOut + 32#64) 8) at a2
    change VkstWord64Slots (pOut + 32#64) 8 = (VkstWord64Slots (pOut + 32#64) 2 ⋆
      VkstWord64Slots (pOut + 48#64) 6) at a3
    change VkstWord64Slots (pOut + 48#64) 6 = (VkstWord64Slots (pOut + 48#64) 2 ⋆
      VkstWord64Slots (pOut + 64#64) 4) at a4
    change VkstWord64Slots (pOut + 64#64) 4 = (VkstWord64Slots (pOut + 64#64) 1 ⋆
      VkstWord64Slots (pOut + 72#64) 3) at a5
    change VkstWord64Slots (pOut + 72#64) 3 = (VkstWord64Slots (pOut + 72#64) 1 ⋆
      VkstWord64Slots (pOut + 80#64) 2) at a6
    change VkstWord64Slots (pOut + 80#64) 2 = (VkstWord64Slots (pOut + 80#64) 1 ⋆
      VkstWord64Slots (pOut + 88#64) 1) at a7
    rw [a1, a2, a3, a4, a5, a6, a7] at hSlotsR; fperm hSlotsR
  have hProdIn : ∀ x y : BitVec 64, vkstInI128 (x.toInt * y.toInt) := fun x y => by
    have h1 := vkst_bv64_toInt_in64 x; have h2 := vkst_bv64_toInt_in64 y
    have := vkst_int_mul_bound (a := x.toInt) (b := y.toInt) (A := 2 ^ 63) (B := 2 ^ 63)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    constructor <;> omega
  obtain ⟨hok1, hok2, hmV1⟩ := vkst_eval_surf_grad_store_i128 (a := va.toInt) (b := vb.toInt)
    (vkst_bv64_toInt_in64 va) (vkst_bv64_toInt_in64 vb) hSplitOut
  simp only [BitVec.ofInt_toInt] at hok1 hok2 hmV1
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
  refine ⟨hok1, ?_⟩; apply vkst_call_mul128_hi hMulHi
  refine ⟨hok2, ?_⟩; apply vkst_call_mul128_hi hMulHi
  have hSubEq : vkabI128Val (vkabI128OfInt (va.toInt * vb.toInt)) -
      ((BitVec.ofInt 64 (vkstMul128Hi vc.toInt vd.toInt)).toInt * (2 ^ 64 : Int) +
       ((vc * vd).toNat : Int)) = vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q := by
    rw [vkst_i128_val_ofInt (hProdIn va vb),
      vkst_bv64_ofInt_toInt (vkst_mul128_hi_exact vc vd).2, vkst_i128_mul_id vc vd, hValE]
  apply vkst_call_sub_i128 hSub128 (by rw [hSubEq]; constructor <;> omega) hmV1
  intro mV hmV; rw [hSubEq] at hmV
  obtain ⟨hok3, hok4, hmX1⟩ := vkst_eval_surf_grad_store_i128 (a := axX.toInt) (b := b1.toInt)
    (vkst_bv64_toInt_in64 axX) (vkst_bv64_toInt_in64 b1)
    (fperm% hmV : (VkstWord64Slots (pOut + 16#64) 2 ⋆ _) mV)
  simp only [BitVec.ofInt_toInt, BitVec.add_assoc] at hok3 hok4 hmX1
  refine ⟨hok3, ?_⟩; apply vkst_call_mul128_hi hMulHi
  refine ⟨hok4, ?_⟩; apply vkst_call_mul128_hi hMulHi
  have hAddX : vkabI128Val (vkabI128OfInt (axX.toInt * b1.toInt)) +
      ((BitVec.ofInt 64 (vkstMul128Hi bxX.toInt b2.toInt)).toInt * (2 ^ 64 : Int) +
       ((bxX * b2).toNat : Int)) = (vkstSurfGradRawQ s pt).1 := by
    rw [vkst_i128_val_ofInt (hProdIn axX b1),
      vkst_bv64_ofInt_toInt (vkst_mul128_hi_exact bxX b2).2, vkst_i128_mul_id bxX b2, hGxE]
  apply vkst_call_add_i128 hAdd128 (by rw [hAddX]; constructor <;> omega) hmX1
  intro mX hmX; rw [hAddX] at hmX
  obtain ⟨hok5, hok6, hmY1⟩ := vkst_eval_surf_grad_store_i128 (a := axY.toInt) (b := b1.toInt)
    (vkst_bv64_toInt_in64 axY) (vkst_bv64_toInt_in64 b1)
    (fperm% hmX : (VkstWord64Slots (pOut + 32#64) 2 ⋆ _) mX)
  simp only [BitVec.ofInt_toInt, BitVec.add_assoc] at hok5 hok6 hmY1
  refine ⟨hok5, ?_⟩; apply vkst_call_mul128_hi hMulHi
  refine ⟨hok6, ?_⟩; apply vkst_call_mul128_hi hMulHi
  have hAddY : vkabI128Val (vkabI128OfInt (axY.toInt * b1.toInt)) +
      ((BitVec.ofInt 64 (vkstMul128Hi bxY.toInt b2.toInt)).toInt * (2 ^ 64 : Int) +
       ((bxY * b2).toNat : Int)) = (vkstSurfGradRawQ s pt).2.1 := by
    rw [vkst_i128_val_ofInt (hProdIn axY b1),
      vkst_bv64_ofInt_toInt (vkst_mul128_hi_exact bxY b2).2, vkst_i128_mul_id bxY b2, hGyE]
  apply vkst_call_add_i128 hAdd128 (by rw [hAddY]; constructor <;> omega) hmY1
  intro mY hmY; rw [hAddY] at hmY
  obtain ⟨hok7, hok8, hmZ1⟩ := vkst_eval_surf_grad_store_i128 (a := axZ.toInt) (b := b1.toInt)
    (vkst_bv64_toInt_in64 axZ) (vkst_bv64_toInt_in64 b1)
    (fperm% hmY : (VkstWord64Slots (pOut + 48#64) 2 ⋆ _) mY)
  simp only [BitVec.ofInt_toInt, BitVec.add_assoc] at hok7 hok8 hmZ1
  refine ⟨hok7, ?_⟩; apply vkst_call_mul128_hi hMulHi
  refine ⟨hok8, ?_⟩; apply vkst_call_mul128_hi hMulHi
  have hAddZ : vkabI128Val (vkabI128OfInt (axZ.toInt * b1.toInt)) +
      ((BitVec.ofInt 64 (vkstMul128Hi bxZ.toInt b2.toInt)).toInt * (2 ^ 64 : Int) +
       ((bxZ * b2).toNat : Int)) = (vkstSurfGradRawQ s pt).2.2 := by
    rw [vkst_i128_val_ofInt (hProdIn axZ b1),
      vkst_bv64_ofInt_toInt (vkst_mul128_hi_exact bxZ b2).2, vkst_i128_mul_id bxZ b2, hGzE]
  apply vkst_call_add_i128 hAdd128 (by rw [hAddZ]; constructor <;> omega) hmZ1
  intro mZ hmZ; rw [hAddZ] at hmZ
  let outM := vkstEvalSurfGradOut s pt
  have hValRo := vkst_i128RoAt_of_i128At (fperm% hmZ : (VkstI128At pOut outM.val ⋆ _) mZ)
  have hVVal : vkabI128Val outM.val = vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q :=
    vkst_i128_val_ofInt (v := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q) ⟨by omega, by omega⟩
  have hGxVal : vkabI128Val outM.gx = (vkstSurfGradRawQ s pt).1 :=
    vkst_i128_val_ofInt (v := (vkstSurfGradRawQ s pt).1) ⟨by omega, by omega⟩
  have hGyVal : vkabI128Val outM.gy = (vkstSurfGradRawQ s pt).2.1 :=
    vkst_i128_val_ofInt (v := (vkstSurfGradRawQ s pt).2.1) ⟨by omega, by omega⟩
  have hGzVal : vkabI128Val outM.gz = (vkstSurfGradRawQ s pt).2.2 :=
    vkst_i128_val_ofInt (v := (vkstSurfGradRawQ s pt).2.2) ⟨by omega, by omega⟩
  intro Js hJs
  have hJs1 : ∀ vsgn : BitVec 64, vsgn = BitVec.ofInt 64 outM.valSgn → Js.1 (vsgn, ()) mZ := by
    rintro _ rfl
    apply hJs.1 (BitVec.ofInt 64 outM.valSgn, ()) mZ
    obtain ⟨hokSgn, hmSgn⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 outM.valSgn)
      (fperm% hmZ : (VkstWord64Slots (pOut + 64#64) 1 ⋆ _) mZ)
    obtain ⟨hokQs, hmQs⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 outM.qScale)
      (fperm% hmSgn : (VkstWord64Slots (pOut + 72#64) 1 ⋆ _) _)
    obtain ⟨hokGs, hmGs⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 outM.gScale)
      (fperm% hmQs : (VkstWord64Slots (pOut + 80#64) 1 ⋆ _) _)
    have hGxRo := vkst_i128RoAt_of_i128At (fperm% hmGs : (VkstI128At (pOut + 16#64) outM.gx ⋆ _) _)
    have hGyRo := vkst_i128RoAt_of_i128At (fperm% hmGs : (VkstI128At (pOut + 32#64) outM.gy ⋆ _) _)
    have hGzRo := vkst_i128RoAt_of_i128At (fperm% hmGs : (VkstI128At (pOut + 48#64) outM.gz ⋆ _) _)
    have hNzIf : ∀ (v : VkabI128Model), v.lo < 2 ^ 64 → vkstInI64 v.hi →
        (BitVec.ofNat 64 v.lo ≠ 0#64 ∨ BitVec.ofInt 64 v.hi ≠ 0#64 ↔ vkabI128Val v ≠ 0) := by
      intro v hlo hhi; constructor
      · rintro (h | h) h0
        · apply h; apply BitVec.eq_of_toNat_eq
          rw [vkst_bv64_ofNat_toNat hlo, show (0#64 : BitVec 64).toNat = 0 from rfl]
          unfold vkabI128Val at h0; omega
        · apply h; rw [show v.hi = 0 by unfold vkabI128Val at h0; omega]; rfl
      · intro hne; by_cases h0 : v.lo = 0
        · right; intro hhi0
          have : v.hi = 0 := (vkst_bv64_ofInt_eq_iff hhi ⟨by decide, by decide⟩).mp hhi0
          exact hne (by unfold vkabI128Val; omega)
        · left; intro hlo0
          have := congrArg BitVec.toNat hlo0; rw [vkst_bv64_ofNat_toNat hlo] at this; exact h0 this
    have hGxNz := hNzIf outM.gx hGxRo.1 hGxRo.2.1
    have hGyNz := hNzIf outM.gy hGyRo.1 hGyRo.2.1
    have hGzNz := hNzIf outM.gz hGzRo.1 hGzRo.2.1
    have hNz1 : ((vkstSurfGradRawQ s pt).1 ≠ 0 ∨ (vkstSurfGradRawQ s pt).2.1 ≠ 0 ∨
        (vkstSurfGradRawQ s pt).2.2 ≠ 0) → 1#64 = BitVec.ofNat 64 outM.gradNz := fun h => by
      dsimp only [outM, vkstEvalSurfGradOut]; rw [ite_eq_left h]
    have hNz0 : ¬ ((vkstSurfGradRawQ s pt).1 ≠ 0 ∨ (vkstSurfGradRawQ s pt).2.1 ≠ 0 ∨
        (vkstSurfGradRawQ s pt).2.2 ≠ 0) → 0#64 = BitVec.ofNat 64 outM.gradNz := fun h => by
      dsimp only [outM, vkstEvalSurfGradOut]; rw [ite_eq_right h]
    dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
    refine ⟨hokSgn, hokQs, hokGs, ?_⟩
    intro Jnz hJnz0
    have hJnz : ∀ gnz : BitVec 64, gnz = BitVec.ofNat 64 outM.gradNz →
        Jnz.1 (gnz, ()) (storeMem (storeMem (storeMem mZ i64 (pOut + 64#64)
          (BitVec.ofInt 64 outM.valSgn)) i64 (pOut + 72#64)
          (BitVec.ofNat 64 outM.qScale)) i64 (pOut + 80#64)
          (BitVec.ofNat 64 outM.gScale)) := by
      rintro _ rfl
      apply hJnz0.1 (BitVec.ofNat 64 outM.gradNz, ()) _
      obtain ⟨hokNz, hmNz⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 outM.gradNz)
        (fperm% hmGs : (VkstWord64Slots (pOut + 88#64) 1 ⋆ _) _)
      dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
      refine ⟨hokNz, hQHold.val _ ?_⟩
      have hAll := (fperm% hmNz : ((VkstI128At pOut outM.val ⋆ VkstI128At (pOut + 16#64) outM.gx ⋆
          VkstI128At (pOut + 32#64) outM.gy ⋆ VkstI128At (pOut + 48#64) outM.gz ⋆
          cell64 (pOut + 64#64) (BitVec.ofInt 64 outM.valSgn) ⋆
          cell64 (pOut + 72#64) (BitVec.ofNat 64 outM.qScale) ⋆
          cell64 (pOut + 80#64) (BitVec.ofNat 64 outM.gScale) ⋆
          cell64 (pOut + 88#64) (BitVec.ofNat 64 outM.gradNz)) ⋆ R) _)
      obtain ⟨ma, mb, hua, hdja, hC, hR'⟩ := sep_iff.mp hAll
      have hsgnB : vkstInI64 outM.valSgn := by
        dsimp only [outM, vkstEvalSurfGradOut, vkstIntSign]; split
        · decide
        · split <;> decide
      have hqsB : outM.qScale < 2 ^ 64 := by
        dsimp only [outM, vkstEvalSurfGradOut, vkcbQScale]
        have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqLe hqLe
        have h4 : (pt.q * pt.q) * (pt.q * pt.q) ≤ (256 * 256) * (256 * 256) := Nat.mul_le_mul h2 h2
        split
        · omega
        · split <;> omega
      have hgsB : outM.gScale < 2 ^ 64 := by
        dsimp only [outM, vkstEvalSurfGradOut, vkstSurfGScale]
        have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqLe hqLe
        have h3 : pt.q * pt.q * pt.q ≤ 256 * 256 * 256 := Nat.mul_le_mul h2 hqLe
        split
        · decide
        · split <;> omega
      have hnzB : outM.gradNz < 2 ^ 64 := by
        dsimp only [outM, vkstEvalSurfGradOut]; split <;> decide
      exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hsgnB, hqsB, hgsB, hnzB, hC⟩, hR'⟩
    refine ⟨_, hGxRo.2.2.1, ?_⟩
    dsimp only [liftCmp, CmpOp.evalBits]
    refine ⟨fun h => hJnz _ (hNz1 (Or.inl (hGxVal ▸ hGxNz.mp (Or.inl (of_decide_eq_true h))))),
      fun h1 => ?_⟩
    refine ⟨_, (by have h := hGxRo.2.2.2; rwa [BitVec.add_assoc] at h), ?_⟩
    refine ⟨fun h => hJnz _ (hNz1 (Or.inl (hGxVal ▸ hGxNz.mp (Or.inr (of_decide_eq_true h))))),
      fun h2 => ?_⟩
    refine ⟨_, hGyRo.2.2.1, ?_⟩
    refine ⟨fun h => hJnz _ (hNz1 (Or.inr (Or.inl (hGyVal ▸ hGyNz.mp (Or.inl (of_decide_eq_true
      h)))))), fun h3 => ?_⟩
    refine ⟨_, (by have h := hGyRo.2.2.2; rwa [BitVec.add_assoc] at h), ?_⟩
    refine ⟨fun h => hJnz _ (hNz1 (Or.inr (Or.inl (hGyVal ▸ hGyNz.mp (Or.inr (of_decide_eq_true
      h)))))), fun h4 => ?_⟩
    refine ⟨_, hGzRo.2.2.1, ?_⟩
    refine ⟨fun h => hJnz _ (hNz1 (Or.inr (Or.inr (hGzVal ▸ hGzNz.mp (Or.inl (of_decide_eq_true
      h)))))), fun h5 => ?_⟩
    refine ⟨_, (by have h := hGzRo.2.2.2; rwa [BitVec.add_assoc] at h), ?_⟩
    refine ⟨fun h => hJnz _ (hNz1 (Or.inr (Or.inr (hGzVal ▸ hGzNz.mp (Or.inr (of_decide_eq_true
      h)))))), fun h6 => ?_⟩
    apply hJnz _ (hNz0 ?_)
    rintro (h | h | h)
    · rcases hGxNz.mpr (hGxVal.symm ▸ h) with ha | ha
      · exact of_decide_eq_false h1 ha
      · exact of_decide_eq_false h2 ha
    · rcases hGyNz.mpr (hGyVal.symm ▸ h) with ha | ha
      · exact of_decide_eq_false h3 ha
      · exact of_decide_eq_false h4 ha
    · rcases hGzNz.mpr (hGzVal.symm ▸ h) with ha | ha
      · exact of_decide_eq_false h5 ha
      · exact of_decide_eq_false h6 ha
  refine ⟨_, hValRo.2.2.2, ?_⟩
  dsimp only [liftCmp, CmpOp.evalBits, lift2]
  refine ⟨fun h => ?_, fun hNlt => ?_⟩
  · have hLt : outM.val.hi < 0 := (vkst_bv64_slt_iff (b := 0) hValRo.2.1 ⟨by decide,
      by decide⟩).mp h
    have hVNeg : vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q < 0 := by
      have := hValRo.1; rw [← hVVal]; unfold vkabI128Val; omega
    apply hJs1 _
    dsimp only [outM, vkstEvalSurfGradOut, vkstIntSign]; rw [ite_eq_left hVNeg]; rfl
  · have hHiGe : 0 ≤ outM.val.hi := by
      have hNlt' : (BitVec.ofInt 64 outM.val.hi).slt (BitVec.ofInt 64 0) = false := hNlt
      have := mt (vkst_bv64_slt_iff (b := 0) hValRo.2.1 ⟨by decide, by decide⟩).mpr
        (by rw [hNlt']; exact Bool.false_ne_true); omega
    intro Js2 hJs20
    have hJs2 : ∀ v : BitVec 64, v = BitVec.ofInt 64 outM.valSgn → Js2.1 (v, ()) mZ := fun v hv =>
      hJs20.1 (v, ()) mZ (hJs1 v hv)
    refine ⟨_, hValRo.2.2.2, ?_⟩
    refine ⟨fun h => ?_, fun hNgt => ?_⟩
    · have hGt : 0 < outM.val.hi := (vkst_bv64_slt_iff (a := 0) ⟨by decide,
        by decide⟩ hValRo.2.1).mp h
      have hVPos : 0 < vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q := by
        have := hValRo.1; rw [← hVVal]; unfold vkabI128Val; omega
      apply hJs2 _
      dsimp only [outM, vkstEvalSurfGradOut, vkstIntSign]
      rw [ite_eq_right (by omega), ite_eq_left hVPos]; rfl
    · have hHi0 : outM.val.hi = 0 := by
        have hNgt' : (BitVec.ofInt 64 0).slt (BitVec.ofInt 64 outM.val.hi) = false := hNgt
        have := mt (vkst_bv64_slt_iff (a := 0) ⟨by decide, by decide⟩ hValRo.2.1).mpr
          (by rw [hNgt']; exact Bool.false_ne_true); omega
      refine ⟨_, hValRo.2.2.1, ?_⟩
      refine ⟨fun h => ?_, fun h0 => ?_⟩
      · have hLoPos : 0 < outM.val.lo := Classical.byContradiction fun hz =>
          (of_decide_eq_true h) (BitVec.eq_of_toNat_eq (by
            rw [vkst_bv64_ofNat_toNat hValRo.1]; simp; omega))
        have hVPos : 0 < vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q := by
          have := hValRo.1; rw [← hVVal]; unfold vkabI128Val; omega
        apply hJs2 _
        dsimp only [outM, vkstEvalSurfGradOut, vkstIntSign]
        rw [ite_eq_right (by omega), ite_eq_left hVPos]; rfl
      · have hLoEq : BitVec.ofNat 64 outM.val.lo = 0#64 :=
          Classical.byContradiction (of_decide_eq_false h0)
        have hLo0 : outM.val.lo = 0 := by
          have := congrArg BitVec.toNat hLoEq
          rw [vkst_bv64_ofNat_toNat hValRo.1, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
          exact this
        have hV0 : vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q = 0 := by
          have := hValRo.1; rw [← hVVal]; unfold vkabI128Val; omega
        apply hJs2 _
        dsimp only [outM, vkstEvalSurfGradOut, vkstIntSign]; rw [hV0]; rfl

private theorem vkst_wp_add64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var a, .var b, ()) } k) m := hk

private theorem vkst_wp_add64_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var a, .imm b, ()) } k) m := hk

private theorem vkst_wp_sub64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .sub i64, args := (.var a, .var b, ()) } k) m := hk

private theorem vkst_wp_mul64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.var a, .var b, ()) } k) m := hk

private theorem vkst_wp_mul64_iv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.imm a, .var b, ()) } k) m := hk

private theorem vkst_wp_mul64_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.var a, .imm b, ()) } k) m := hk

private theorem vkst_wp_zext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.setWidth 64 a, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := .zext 32 64, args := (.var a, ()) } k) m := hk

private theorem vkst_wp_cmp64_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (op.evalBits a b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp op i64 .bool rfl) (.var a, .imm b, ())) k) m := hk

private theorem vkst_wp_cmp64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (op.evalBits a b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp op i64 .bool rfl) (.var a, .var b, ())) k) m := hk

private theorem vkst_wp_load_head {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {a : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (hld : loadVal m t a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (.var a) k) m := ⟨v, hld, hk⟩

private theorem vkst_wp_jnz_head {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {eT eF : Expr Val Cont rs}
    (hT : c = true → wp Γ Q X eT m) (hF : c = false → wp Γ Q X eF m) :
    wp Γ Q X (.jnz (.var c) eT eF) m := ⟨hT, hF⟩

private theorem vkst_wp_eq0_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {eF : Expr Val Cont [i64]} (hQ : Q (3#64, ()) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var 0#64, .imm 0#64, ())) fun c =>
      .jnz (.var c.1) (.ret (.imm 3#64, ())) eF) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun _ => hQ, fun hc => absurd rfl (of_decide_eq_false hc)⟩

private theorem vkst_wp_ne0_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {eT eF : Expr Val Cont [i64]} (hne : p ≠ 0#64)
    (hk : wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var p, .imm 0#64, ())) fun c =>
      .jnz (.var c.1) eT eF) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun hc => absurd (of_decide_eq_true hc) hne, fun _ => hk⟩

private theorem vkst_wp_rc_ne1_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {rc : BitVec 64} {eF : Expr Val Cont [i64]} (hne : rc ≠ 1#64)
    (hQ : Q (rc, ()) m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var rc, .imm 1#64, ())) fun c =>
      .jnz (.var c.1) (.ret (.var rc, ())) eF) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun _ => hQ, fun hc => absurd hne (of_decide_eq_false hc)⟩

private theorem vkst_ugt_true_iff {a b : BitVec 64} :
    CmpOp.ugt.evalBits a b = true ↔ b.toNat < a.toNat := BitVec.ult_iff_lt

private theorem vkst_ugt_false_iff {a b : BitVec 64} :
    CmpOp.ugt.evalBits a b = false ↔ a.toNat ≤ b.toNat := by
  change BitVec.ult b a = false ↔ _
  have h := @BitVec.ult_iff_lt 64 b a
  cases hU : BitVec.ult b a
  · simp only [true_iff]; rw [hU] at h
    exact Nat.not_lt.mp (fun hlt => Bool.noConfusion (h.mpr hlt))
  · simp only [Bool.true_eq_false, false_iff]; rw [hU] at h; exact Nat.not_le.mpr (h.mp rfl)

private theorem vkst_blocks_get_here {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem
  64}
    {b : Tup Val ts → Expr Val Cont rs} {bs : Blocks Val Cont rs []} {x : Tup Val ts}
    (h : wp Γ Q X (b x) m) : wp Γ Q X (Blocks.get (.cons b bs) .here x) m := h

local macro "vkst_lets" : tactic =>
  `(tactic| repeat (first
    | with_reducible apply vkst_wp_add64_vi
    | with_reducible apply vkst_wp_add64_vv
    | with_reducible apply vkst_wp_sub64_vv
    | with_reducible apply vkst_wp_mul64_vv
    | with_reducible apply vkst_wp_mul64_iv
    | with_reducible apply vkst_wp_mul64_vi
    | with_reducible apply vkst_wp_zext32_64
    | with_reducible apply vkst_wp_cmp64_vi
    | with_reducible apply vkst_wp_cmp64_vv))

/-- 11. `brep_vkst_eval_surf_grad_q` [EXPORT]: exact 128-bit 5-surface value & gradient WP. -/
public theorem vkst_eval_surf_grad_q_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkst_check_surf" vkstCheckSurfSpec)
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    (hAdd128 : Γ.Has "brep_vkst_add_i128" vkstAddI128Spec)
    (hSub128 : Γ.Has "brep_vkst_sub_i128" vkstSubI128Spec) :
    ∀ xs m Q X, vkstEvalSurfGradQSpec xs m Q X →
      Func.wp Γ brep_vkst_eval_surf_grad_q.body xs m Q X := by
  dsimp [brep_vkst_eval_surf_grad_q, vkstEvalSurfGradQSpec]
  rintro ⟨pSurf, pPt, pOut, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pSurf = 0#64 ∨ pPt = 0#64 ∨ pOut = 0#64
  · rw [ite_eq_left hNull] at hPre
    unfold Func.wp brep_vkst_eval_surf_grad_q_body
    by_cases h1 : pSurf = 0#64
    · subst h1; exact vkst_wp_eq0_ret hPre
    · apply vkst_wp_ne0_jnz h1
      by_cases h2 : pPt = 0#64
      · subst h2; exact vkst_wp_eq0_ret hPre
      · apply vkst_wp_ne0_jnz h2
        have h3 : pOut = 0#64 := hNull.elim (absurd · h1) (fun h => h.elim (absurd · h2) id)
        subst h3; exact vkst_wp_eq0_ret hPre
  · rw [ite_eq_right hNull] at hPre
    have hSurfNe : pSurf ≠ 0#64 := fun h => hNull (Or.inl h)
    have hPtNe : pPt ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hOutNe : pOut ≠ 0#64 := fun h => hNull (Or.inr (Or.inr h))
    obtain ⟨s, pt, R, mR, hRmR, hSurfRo, hPtRo, hMem, hDisj⟩ := hPre
    dsimp only at hSurfRo hPtRo hMem hDisj
    have hHold : VkstHold (
        (VkstSurfEvalQValid s pt ∧
          ∀ m', (VkstSurfGradOutAt pOut (vkstEvalSurfGradOut s pt) ⋆ R) m' → Q (1#64, ()) m') ∨
        (¬ VkstSurfEvalQValid s pt ∧ Q (3#64, ()) m)) := ⟨hDisj⟩
    clear hDisj
    have hFail3 : VkstHold (¬ VkstSurfEvalQValid s pt → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val.elim (fun h => absurd h.1 hN) (fun h => h.2)⟩
    have hSurfM : VkstSurfRoAt pSurf s m :=
      vkst_surfRoAt_frame (fperm% hMem : (Eq mR ⋆ VkstWord64Slots pOut 12) m) hSurfRo
    have hPtM : VkstRatPt3RoAt pPt pt m :=
      vkst_ratPt3RoAt_frame (fperm% hMem : (Eq mR ⋆ VkstWord64Slots pOut 12) m) hPtRo
    have hSlotsR : (VkstWord64Slots pOut 12 ⋆ R) m := by
      obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp hMem
      exact sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩
    unfold Func.wp brep_vkst_eval_surf_grad_q_body
    apply vkst_wp_ne0_jnz hSurfNe
    apply vkst_wp_ne0_jnz hPtNe
    apply vkst_wp_ne0_jnz hOutNe
    apply wp_call_of_spec; apply hChk
    dsimp only [vals, Arg.val, vkstCheckSurfSpec]
    rw [ite_eq_right hSurfNe]; refine ⟨s, hSurfM, fun rc _ hIff => ?_⟩
    vkst_lets; apply vkst_wp_jnz_head
    · intro hc; exact hFail3.val fun hV => (of_decide_eq_true hc) (hIff.mpr hV.1)
    · intro hc
      have hSValid : VkabSurfValid s := hIff.mp (Classical.byContradiction (of_decide_eq_false hc))
      rcases hSurfM with ⟨⟨_, hk32, hsc64, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
        _, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
      rcases hPtM with ⟨hxR, hyR, hzR, hq64, lpx, lpy, lpz, lq⟩
      have hqN := vkst_bv64_ofNat_toNat hq64
      vkst_lets; apply vkst_wp_load_head lq
      vkst_lets; apply vkst_wp_jnz_head
      · intro hq0B
        have hq0 : pt.q = 0 := by
          have := congrArg BitVec.toNat (of_decide_eq_true hq0B)
          rw [hqN] at this; exact this
        exact hFail3.val fun hV => by have := hV.2.1; omega
      · intro hqNeB
        have hq1 : 1 ≤ pt.q := by
          have hne := of_decide_eq_false hqNeB
          have : pt.q ≠ 0 := fun hz => hne (by rw [hz]; rfl); omega
        vkst_lets; apply vkst_wp_jnz_head
        · intro hqGtB
          have hgt := vkst_ugt_true_iff.mp hqGtB
          rw [hqN, show (256 : BitVec 64).toNat = 256 from rfl] at hgt
          exact hFail3.val fun hV => by have := hV.2.2.1; unfold vkstMaxQ at this; omega
        · intro hqLeB
          have hqLe : pt.q ≤ 256 := by
            have hle := vkst_ugt_false_iff.mp hqLeB
            rw [hqN, show (256 : BitVec 64).toNat = 256 from rfl] at hle; omega
          have hMulLt : pt.q * s.frameScale < 2 ^ 64 := by
            have := hSValid.2.2.2.1; unfold vkabFrameScaleMax at this
            have := Nat.mul_le_mul hqLe this; omega
          vkst_lets; apply vkst_wp_load_head lsc
          vkst_lets; apply vkst_wp_jnz_head
          · intro hqsGtB
            have hgt := vkst_ugt_true_iff.mp hqsGtB
            rw [BitVec.toNat_mul, hqN, vkst_bv64_ofNat_toNat hsc64, Nat.mod_eq_of_lt hMulLt,
              show (4096 : BitVec 64).toNat = 4096 from rfl] at hgt
            exact hFail3.val fun hV => by have := hV.2.2.2.1; unfold vkstMaxQS at this; omega
          · intro hqsLeB
            have hqsLe : pt.q * s.frameScale ≤ vkstMaxQS := by
              have hle := vkst_ugt_false_iff.mp hqsLeB
              rw [BitVec.toNat_mul, hqN, vkst_bv64_ofNat_toNat hsc64, Nat.mod_eq_of_lt hMulLt,
                show (4096 : BitVec 64).toNat = 4096 from rfl] at hle
              unfold vkstMaxQS; omega
            have hBndEq : (16384 : BitVec 64) * BitVec.ofNat 64 pt.q =
              BitVec.ofNat 64 (16384 * pt.q) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, show (16384 : BitVec 64).toNat = 16384 from rfl, hqN,
                vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
            have hSpnEq : BitVec.ofNat 64 (16384 * pt.q) * (2 : BitVec 64) =
              BitVec.ofNat 64 (2 * (16384 * pt.q)) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega),
                show (2 : BitVec 64).toNat = 2 from rfl, vkst_bv64_ofNat_toNat (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
            vkst_lets; apply vkst_wp_load_head lpx
            vkst_lets; apply vkst_wp_load_head lpy
            vkst_lets; apply vkst_wp_load_head lpz
            rw [hBndEq, hSpnEq]
            vkst_lets; apply vkst_wp_jnz_head
            · intro hxGtB
              exact hFail3.val fun hV =>
                vkst_bv64_shift_fail hxR (B := 16384 * pt.q) (by omega)
                  (vkst_ugt_true_iff.mp hxGtB)
                  (by have h := hV.2.2.2.2.1; unfold vkstInScaledQ vkstCoordBound at h; exact ⟨by
                    omega, by omega⟩)
            · intro hxLeB
              have hxOk : vkstInScaledQ pt.q pt.xQ := by
                have hle := vkst_ugt_false_iff.mp hxLeB; dsimp only at hle
                rw [BitVec.toNat_add] at hle
                have h := vkst_bv64_shift_ok hxR (B := 16384 * pt.q) (by omega) (by omega)
                unfold vkstInScaledQ vkstCoordBound; omega
              vkst_lets; apply vkst_wp_jnz_head
              · intro hyGtB
                exact hFail3.val fun hV =>
                  vkst_bv64_shift_fail hyR (B := 16384 * pt.q) (by omega)
                    (vkst_ugt_true_iff.mp hyGtB)
                    (by have h := hV.2.2.2.2.2.1; unfold vkstInScaledQ vkstCoordBound at h; exact
                      ⟨by omega, by omega⟩)
              · intro hyLeB
                have hyOk : vkstInScaledQ pt.q pt.yQ := by
                  have hle := vkst_ugt_false_iff.mp hyLeB; dsimp only at hle
                  rw [BitVec.toNat_add] at hle
                  have h := vkst_bv64_shift_ok hyR (B := 16384 * pt.q) (by omega) (by omega)
                  unfold vkstInScaledQ vkstCoordBound; omega
                vkst_lets; apply vkst_wp_jnz_head
                · intro hzGtB
                  exact hFail3.val fun hV =>
                    vkst_bv64_shift_fail hzR (B := 16384 * pt.q) (by omega)
                      (vkst_ugt_true_iff.mp hzGtB)
                      (by have h := hV.2.2.2.2.2.2; unfold vkstInScaledQ vkstCoordBound at h; exact
                        ⟨by omega, by omega⟩)
                · intro hzLeB
                  have hzOk : vkstInScaledQ pt.q pt.zQ := by
                    have hle := vkst_ugt_false_iff.mp hzLeB; dsimp only at hle
                    rw [BitVec.toNat_add] at hle
                    have h := vkst_bv64_shift_ok hzR (B := 16384 * pt.q) (by omega) (by omega)
                    unfold vkstInScaledQ vkstCoordBound; omega
                  have hV : VkstSurfEvalQValid s pt := ⟨hSValid, hq1, hqLe, hqsLe, hxOk, hyOk, hzOk⟩
                  have hQHold : VkstHold (∀ m', (VkstSurfGradOutAt pOut (vkstEvalSurfGradOut s pt) ⋆
                    R) m' →
                      Q (1#64, ()) m') := ⟨hHold.val.elim (fun h => h.2) (fun h => absurd hV h.1)⟩
                  clear hHold hFail3
                  -- Zero-sym, zero-fsteps_nogrp: step past all 22 loads directly in < 5ms!
                  vkst_lets; apply vkst_wp_load_head lcx
                  vkst_lets; apply vkst_wp_load_head lcy
                  vkst_lets; apply vkst_wp_load_head lcz
                  vkst_lets; apply vkst_wp_load_head lux
                  vkst_lets; apply vkst_wp_load_head luy
                  vkst_lets; apply vkst_wp_load_head luz
                  vkst_lets; apply vkst_wp_load_head lvx
                  vkst_lets; apply vkst_wp_load_head lvy
                  vkst_lets; apply vkst_wp_load_head lvz
                  vkst_lets; apply vkst_wp_load_head lwx
                  vkst_lets; apply vkst_wp_load_head lwy
                  vkst_lets; apply vkst_wp_load_head lwz
                  vkst_lets; apply vkst_wp_load_head lux
                  vkst_lets; apply vkst_wp_load_head lvx
                  vkst_lets; apply vkst_wp_load_head luy
                  vkst_lets; apply vkst_wp_load_head lvy
                  vkst_lets; apply vkst_wp_load_head luz
                  vkst_lets; apply vkst_wp_load_head lvz
                  vkst_lets; apply vkst_wp_load_head lwx
                  vkst_lets; apply vkst_wp_load_head lwy
                  vkst_lets; apply vkst_wp_load_head lwz
                  vkst_lets; apply vkst_wp_load_head lk
                  vkst_lets
                  have hkZ := vkst_bv32_zext64_toNat s.kind hk32
                  rw [BitVec.zeroExtend_eq_setWidth] at hkZ
                  have hqI : BitVec.ofNat 64 pt.q = BitVec.ofInt 64 (pt.q : Int) := rfl
                  have hscI : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) :=
                    rfl
                  apply wp_join_group
                    (ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64])
                    (P := fun (va, vb, vc, vd, b1, b2, axX, axY, axZ, bxX, bxY, bxZ, qscO, gscO,
                      ()) ml =>
                      m = ml ∧
                      va.toInt * vb.toInt - vc.toInt * vd.toInt =
                        vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q ∧
                      axX.toInt * b1.toInt + bxX.toInt * b2.toInt = (vkstSurfGradRawQ s pt).1 ∧
                      axY.toInt * b1.toInt + bxY.toInt * b2.toInt = (vkstSurfGradRawQ s pt).2.1 ∧
                      axZ.toInt * b1.toInt + bxZ.toInt * b2.toInt = (vkstSurfGradRawQ s pt).2.2 ∧
                      qscO = BitVec.ofNat 64 (vkcbQScale s.kind pt.q) ∧
                      gscO = BitVec.ofNat 64 (vkstSurfGScale s.kind pt.q))
                  · rintro _Jk ⟨va, vb, vc, vd, b1, b2, axX, axY, axZ, bxX, bxY, bxZ, qscO, gscO,
                      ⟨⟩⟩ _
                      ⟨rfl, hValE, hGxE, hGyE, hGzE, rfl, rfl⟩
                    apply vkst_blocks_get_here
                    with_reducible exact (vkst_eval_surf_grad_store_tail_wp hMulHi hAdd128 hSub128
                      hV hSlotsR
                      hValE hGxE hGyE hGzE hQHold)
                  · intro _Jk _hJk
                    rcases vkst_eval_surf_i64_bounds hV with
                      ⟨hLzIn, hRho2In, hLz2In, hD2In, hQsr1In, h4r12In, hQvIn, hQxyIn,
                       hR12In, hR22In, h2R22In, hm2R12In, hUvxIn, hUvyIn, hUvzIn,
                       hWlxIn, hWlyIn, hWlzIn, hSpxIn, hSpyIn, hSpzIn,
                       h4UvxIn, h4UvyIn, h4UvzIn, h4WlxIn, h4WlyIn, h4WlzIn,
                       hWxIn, hWyIn, hWzIn⟩
                    have hq2Le : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqLe hqLe
                    have hq3Le : pt.q * pt.q * pt.q ≤ 256 * 256 * 256 := Nat.mul_le_mul hq2Le hqLe
                    have hq4Le : (pt.q * pt.q) * (pt.q * pt.q) ≤ (256 * 256) * (256 * 256) :=
                      Nat.mul_le_mul hq2Le hq2Le
                    have hq2Bv : BitVec.ofNat 64 pt.q * BitVec.ofNat 64 pt.q =
                      BitVec.ofNat 64 (pt.q * pt.q) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, hqN, vkst_bv64_ofNat_toNat (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                    have hq3Bv : BitVec.ofNat 64 (pt.q * pt.q) * BitVec.ofNat 64 pt.q =
                      BitVec.ofNat 64 (pt.q * pt.q * pt.q) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega), hqN,
                      vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                    have hq4Bv : BitVec.ofNat 64 (pt.q * pt.q) * BitVec.ofNat 64 (pt.q * pt.q) =
                      BitVec.ofNat 64 ((pt.q * pt.q) * (pt.q * pt.q)) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega),
                      vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                    have hSkLe : s.kind ≤ vkabSurfTorus := hSValid.2.1
                    have hKindOf : ∀ n : Nat, n < 2 ^ 64 →
                      BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 n → s.kind =
                      n := fun n hn hc => by
                      have := congrArg BitVec.toNat hc; rw [hkZ, vkst_bv64_ofNat_toNat hn] at this
                      exact this
                    clear hV hSValid hxOk hyOk hzOk hqsLe hMulLt
                    rw [hqI, hscI]
                    simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_sub_eq, vkst_bv64_ofInt_add]
                    dsimp only [vkcbSurfLocalQ] at hLzIn hRho2In hLz2In hD2In hQvIn hQxyIn hUvxIn
                    dsimp only [vkcbSurfLocalQ] at hUvyIn hUvzIn hWlxIn hWlyIn hWlzIn hSpxIn hSpyIn
                    dsimp only [vkcbSurfLocalQ] at hSpzIn h4UvxIn h4UvyIn h4UvzIn h4WlxIn h4WlyIn
                    dsimp only [vkcbSurfLocalQ] at h4WlzIn
                    generalize hlxE : (pt.xQ - (pt.q : Int) * s.cx) * s.ux +
                      (pt.yQ - (pt.q : Int) * s.cy) * s.uy +
                      (pt.zQ - (pt.q : Int) * s.cz) * s.uz = lx at *
                    generalize hlyE : (pt.xQ - (pt.q : Int) * s.cx) * s.vx +
                      (pt.yQ - (pt.q : Int) * s.cy) * s.vy +
                      (pt.zQ - (pt.q : Int) * s.cz) * s.vz = ly at *
                    generalize hlzE : (pt.xQ - (pt.q : Int) * s.cx) * s.wx +
                      (pt.yQ - (pt.q : Int) * s.cy) * s.wy +
                      (pt.zQ - (pt.q : Int) * s.cz) * s.wz = lz at *
                    apply vkst_curve_jnz_eq_zext
                    · intro hc; have hk0 := hKindOf 0 (by decide) hc
                      apply vkst_wp_ld64_off lwx; apply vkst_wp_ld64_off lwy
                      apply vkst_wp_ld64_off lwz
                      dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]; apply _hJk
                      refine ⟨rfl, ?_, ?_, ?_, ?_, by unfold vkcbQScale; rw [hk0]; rfl,
                        by unfold vkstSurfGScale; rw [hk0]; rfl⟩
                      · rw [vkst_bv64_ofInt_toInt hLzIn]; unfold vkcbSurfEvalRawQ vkcbSurfLocalQ
                        rw [hk0, ← hlzE]; simp
                      · rw [vkst_bv64_ofInt_toInt hWxIn]; unfold vkstSurfGradRawQ; rw [hk0]; simp
                      · rw [vkst_bv64_ofInt_toInt hWyIn]; unfold vkstSurfGradRawQ; rw [hk0]; simp
                      · rw [vkst_bv64_ofInt_toInt hWzIn]; unfold vkstSurfGradRawQ; rw [hk0]; simp
                    · intro hne0; apply vkst_wp_passthru14 _hJk; intro _J1 _hJ1
                      apply vkst_curve_jnz_eq_zext
                      · intro hc; have hk1 := hKindOf 1 (by decide) hc
                        apply vkst_wp_ld64_off lr1
                        dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; apply _hJ1
                        refine ⟨rfl, ?_, ?_, ?_, ?_,
                          by rw [← hqI, hq2Bv]; unfold vkcbQScale; rw [hk1]; rfl,
                          by rw [← hqI]; unfold vkstSurfGScale; rw [hk1]; rfl⟩
                        · simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add]
                          rw [vkst_bv64_ofInt_toInt hRho2In, vkst_bv64_ofInt_toInt hQsr1In]
                          unfold vkcbSurfEvalRawQ vkcbSurfLocalQ; rw [hk1]; simp [hlxE, hlyE]
                        · rw [vkst_bv64_ofInt_toInt hUvxIn]; unfold vkstSurfGradRawQ vkcbSurfLocalQ
                          rw [hk1]; dsimp only; rw [hlxE, hlyE]
                          exact vkst_eval_cyl_grad_eq lx ly s.ux s.vx
                        · rw [vkst_bv64_ofInt_toInt hUvyIn]; unfold vkstSurfGradRawQ vkcbSurfLocalQ
                          rw [hk1]; dsimp only; rw [hlxE, hlyE]
                          exact vkst_eval_cyl_grad_eq lx ly s.uy s.vy
                        · rw [vkst_bv64_ofInt_toInt hUvzIn]; unfold vkstSurfGradRawQ vkcbSurfLocalQ
                          rw [hk1]; dsimp only; rw [hlxE, hlyE]
                          exact vkst_eval_cyl_grad_eq lx ly s.uz s.vz
                      · intro hne1; apply vkst_wp_passthru14 _hJ1; intro _J2 _hJ2
                        apply vkst_curve_jnz_eq_zext
                        · intro hc; have hk2 := hKindOf 2 (by decide) hc
                          dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                          refine ⟨_, lr2, _, lr2, _, lr1, _, lr1, ?_⟩; apply _hJ2
                          have h2I : (2 : BitVec 64) = BitVec.ofInt 64 2 := rfl
                          refine ⟨rfl, ?_, ?_, ?_, ?_,
                            by rw [← hqI, hq2Bv]; unfold vkcbQScale; rw [hk2]; rfl,
                            by rw [← hqI]; unfold vkstSurfGScale; rw [hk2]; rfl⟩
                          · simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add]
                            rw [vkst_bv64_ofInt_toInt hR22In, vkst_bv64_ofInt_toInt hRho2In,
                              vkst_bv64_ofInt_toInt hR12In, vkst_bv64_ofInt_toInt hLz2In]
                            unfold vkcbSurfEvalRawQ vkcbSurfLocalQ; rw [hk2]
                            simp [hlxE, hlyE, hlzE]
                          · rw [h2I]; simp only [vkst_bv64_ofInt_mul, vkst_bv64_neg_ofInt]
                            rw [vkst_bv64_ofInt_toInt hUvxIn, vkst_bv64_ofInt_toInt h2R22In,
                              vkst_bv64_ofInt_toInt hWlxIn, vkst_bv64_ofInt_toInt hm2R12In]
                            unfold vkstSurfGradRawQ vkcbSurfLocalQ vkabSurfPlane vkabSurfCylinder
                              vkabSurfCone
                            rw [hk2]; dsimp only; rw [hlxE, hlyE, hlzE]; rfl
                          · rw [h2I]; simp only [vkst_bv64_ofInt_mul, vkst_bv64_neg_ofInt]
                            rw [vkst_bv64_ofInt_toInt hUvyIn, vkst_bv64_ofInt_toInt h2R22In,
                              vkst_bv64_ofInt_toInt hWlyIn, vkst_bv64_ofInt_toInt hm2R12In]
                            unfold vkstSurfGradRawQ vkcbSurfLocalQ vkabSurfPlane vkabSurfCylinder
                              vkabSurfCone
                            rw [hk2]; dsimp only; rw [hlxE, hlyE, hlzE]; rfl
                          · rw [h2I]; simp only [vkst_bv64_ofInt_mul, vkst_bv64_neg_ofInt]
                            rw [vkst_bv64_ofInt_toInt hUvzIn, vkst_bv64_ofInt_toInt h2R22In,
                              vkst_bv64_ofInt_toInt hWlzIn, vkst_bv64_ofInt_toInt hm2R12In]
                            unfold vkstSurfGradRawQ vkcbSurfLocalQ vkabSurfPlane vkabSurfCylinder
                              vkabSurfCone
                            rw [hk2]; dsimp only; rw [hlxE, hlyE, hlzE]; rfl
                        · intro hne2; apply vkst_wp_passthru14 _hJ2; intro _J3 _hJ3
                          apply vkst_curve_jnz_eq_zext
                          · intro hc; have hk3 := hKindOf 3 (by decide) hc
                            apply vkst_wp_ld64_off lr1
                            dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; apply _hJ3
                            refine ⟨rfl, ?_, ?_, ?_, ?_,
                              by rw [← hqI, hq2Bv]; unfold vkcbQScale; rw [hk3]; rfl,
                              by rw [← hqI]; unfold vkstSurfGScale; rw [hk3]; rfl⟩
                            · simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add]
                              rw [vkst_bv64_ofInt_toInt hD2In, vkst_bv64_ofInt_toInt hQsr1In]
                              unfold vkcbSurfEvalRawQ vkcbSurfLocalQ vkabSurfPlane vkabSurfCylinder
                                vkabSurfCone vkabSurfSphere
                              rw [hk3]; dsimp only; rw [hlxE, hlyE, hlzE]
                              rw [ite_eq_right (by decide), ite_eq_right (by decide),
                                ite_eq_right (by decide), ite_eq_left rfl]
                              simp only [show (1 : BitVec 64).toInt = 1 from rfl, Int.one_mul]
                            · rw [vkst_bv64_ofInt_add, vkst_bv64_ofInt_toInt hSpxIn]
                              unfold vkstSurfGradRawQ vkcbSurfLocalQ vkabSurfPlane vkabSurfCylinder
                                vkabSurfCone vkabSurfSphere
                              rw [hk3]; dsimp only; rw [hlxE, hlyE, hlzE]
                              exact vkst_eval_sphere_grad_eq lx ly lz s.ux s.vx s.wx
                            · rw [vkst_bv64_ofInt_add, vkst_bv64_ofInt_toInt hSpyIn]
                              unfold vkstSurfGradRawQ vkcbSurfLocalQ vkabSurfPlane vkabSurfCylinder
                                vkabSurfCone vkabSurfSphere
                              rw [hk3]; dsimp only; rw [hlxE, hlyE, hlzE]
                              exact vkst_eval_sphere_grad_eq lx ly lz s.uy s.vy s.wy
                            · rw [vkst_bv64_ofInt_add, vkst_bv64_ofInt_toInt hSpzIn]
                              unfold vkstSurfGradRawQ vkcbSurfLocalQ vkabSurfPlane vkabSurfCylinder
                                vkabSurfCone vkabSurfSphere
                              rw [hk3]; dsimp only; rw [hlxE, hlyE, hlzE]
                              exact vkst_eval_sphere_grad_eq lx ly lz s.uz s.vz s.wz
                          · intro hne3
                            have hk4 : s.kind = 4 := by
                              unfold vkabSurfTorus at hSkLe
                              have hneN : ∀ n : Nat,
                                BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) ≠ BitVec.ofNat 64 n →
                                n < 2 ^ 64 → s.kind ≠ n :=
                                fun n hn hlt heq =>
                                  hn (BitVec.eq_of_toNat_eq (by rw [hkZ, vkst_bv64_ofNat_toNat hlt,
                                  heq]))
                              have := hneN 0 hne0 (by decide); have := hneN 1 hne1 (by decide)
                              have := hneN 2 hne2 (by decide); have := hneN 3 hne3 (by decide)
                              omega
                            dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                            refine ⟨_, lr1, _, lr2, ?_⟩; apply _hJ3
                            have h4I : (4 : BitVec 64) = BitVec.ofInt 64 4 := rfl
                            refine ⟨rfl, ?_, ?_, ?_, ?_,
                              by rw [← hqI, hq2Bv, hq4Bv]; unfold vkcbQScale; rw [hk4]; rfl,
                              by rw [← hqI, hq2Bv, hq3Bv]; unfold vkstSurfGScale; rw [hk4]; rfl⟩
                            · rw [h4I]
                              simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add,
                              vkst_bv64_ofInt_sub_eq]
                              rw [vkst_bv64_ofInt_toInt hQvIn, vkst_bv64_ofInt_toInt h4r12In,
                                vkst_bv64_ofInt_toInt hRho2In]
                              unfold vkcbSurfEvalRawQ vkcbSurfLocalQ
                              rw [hk4, ← hlxE, ← hlyE, ← hlzE]; rfl
                            · rw [h4I]
                              simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add,
                              vkst_bv64_ofInt_sub_eq]
                              rw [vkst_bv64_ofInt_toInt h4UvxIn, vkst_bv64_ofInt_toInt hQxyIn,
                                vkst_bv64_ofInt_toInt h4WlxIn, vkst_bv64_ofInt_toInt hQvIn]
                              unfold vkstSurfGradRawQ vkcbSurfLocalQ
                              rw [hk4, ← hlxE, ← hlyE, ← hlzE]; rfl
                            · rw [h4I]
                              simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add,
                              vkst_bv64_ofInt_sub_eq]
                              rw [vkst_bv64_ofInt_toInt h4UvyIn, vkst_bv64_ofInt_toInt hQxyIn,
                                vkst_bv64_ofInt_toInt h4WlyIn, vkst_bv64_ofInt_toInt hQvIn]
                              unfold vkstSurfGradRawQ vkcbSurfLocalQ
                              rw [hk4, ← hlxE, ← hlyE, ← hlzE]; rfl
                            · rw [h4I]
                              simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_add,
                              vkst_bv64_ofInt_sub_eq]
                              rw [vkst_bv64_ofInt_toInt h4UvzIn, vkst_bv64_ofInt_toInt hQxyIn,
                                vkst_bv64_ofInt_toInt h4WlzIn, vkst_bv64_ofInt_toInt hQvIn]
                              unfold vkstSurfGradRawQ vkcbSurfLocalQ
                              rw [hk4, ← hlxE, ← hlyE, ← hlzE]; rfl

#assert_std3 vkst_eval_surf_grad_q_wp

/-! ## 3. Function `12`: `brep_vkst_ssi_tangent_q` WP Proof -/

private theorem vkst_ssi_tangent_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    {R : Mem 64 → Prop} {pOut : BitVec 64} {sa sb : VkabSurfModel} {pt : VkstRatPt3Model}
    {outA outB : VkstSurfGradOutModel} {gax gay gaz gbx gby gbz : Int}
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    (hAdd128 : Γ.Has "brep_vkst_add_i128" vkstAddI128Spec)
    (hVa : VkstSurfEvalQValid sa pt) (_hVb : VkstSurfEvalQValid sb pt)
    (hOutAGs : outA.gScale = vkstSurfGScale sa.kind pt.q)
    (hOutBGs : outB.gScale = vkstSurfGScale sb.kind pt.q)
    (hm2R : (VkstWord64Slots pOut 14 ⋆ VkstSurfGradOutAt (pOut + 112#64) outA ⋆
      VkstSurfGradOutAt (pOut + 208#64) outB ⋆ R) m2)
    (hGaxE : (vkstSurfGradRawQ sa pt).1 = gax) (hGayE : (vkstSurfGradRawQ sa pt).2.1 = gay)
    (hGazE : (vkstSurfGradRawQ sa pt).2.2 = gaz) (hGbxE : (vkstSurfGradRawQ sb pt).1 = gbx)
    (hGbyE : (vkstSurfGradRawQ sb pt).2.1 = gby) (hGbzE : (vkstSurfGradRawQ sb pt).2.2 = gbz)
    (hgaxB : vkstInGrad gax) (hgayB : vkstInGrad gay)
    (hgazB : vkstInGrad gaz) (hgbxB : vkstInGrad gbx)
    (hgbyB : vkstInGrad gby) (hgbzB : vkstInGrad gbz)
    (hBothHold : VkstHold (let (rc, res) := vkstSsiTangentEval sa sb pt
      if rc = vkstOk then ∀ m', (VkstTangentOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
      else ∀ m', (VkstWord64Slots pOut 38 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m')) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var (BitVec.ofInt 64 gay), .var (BitVec.ofInt 64 gbz),
        ())) fun t1 =>
       .let_ (Op.mk (OpCode.mul i64) (.var (BitVec.ofInt 64 gaz), .var (BitVec.ofInt 64 gby),
         ())) fun t2 =>
       .let_ (Op.mk (OpCode.sub i64) (.var t1.1, .var t2.1, ())) fun tx =>
       .let_ (Op.mk (OpCode.mul i64) (.var (BitVec.ofInt 64 gaz), .var (BitVec.ofInt 64 gbx),
         ())) fun t3 =>
       .let_ (Op.mk (OpCode.mul i64) (.var (BitVec.ofInt 64 gax), .var (BitVec.ofInt 64 gbz),
         ())) fun t4 =>
       .let_ (Op.mk (OpCode.sub i64) (.var t3.1, .var t4.1, ())) fun ty =>
       .let_ (Op.mk (OpCode.mul i64) (.var (BitVec.ofInt 64 gax), .var (BitVec.ofInt 64 gby),
         ())) fun t5 =>
       .let_ (Op.mk (OpCode.mul i64) (.var (BitVec.ofInt 64 gay), .var (BitVec.ofInt 64 gbx),
         ())) fun t6 =>
       .let_ (Op.mk (OpCode.sub i64) (.var t5.1, .var t6.1, ())) fun tz =>
       .store (t := i64) (.var (BitVec.ofInt 64 gax)) (.var pOut)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 8, ())) fun o1 =>
       .store (t := i64) (.var (BitVec.ofInt 64 gay)) (.var o1.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 16, ())) fun o2 =>
       .store (t := i64) (.var (BitVec.ofInt 64 gaz)) (.var o2.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 24, ())) fun o3 =>
       .store (t := i64) (.var (BitVec.ofInt 64 gbx)) (.var o3.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 32, ())) fun o4 =>
       .store (t := i64) (.var (BitVec.ofInt 64 gby)) (.var o4.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 40, ())) fun o5 =>
       .store (t := i64) (.var (BitVec.ofInt 64 gbz)) (.var o5.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 48, ())) fun o6 =>
       .store (t := i64) (.var tx.1) (.var o6.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 56, ())) fun o7 =>
       .store (t := i64) (.var ty.1) (.var o7.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 64, ())) fun o8 =>
       .store (t := i64) (.var tz.1) (.var o8.1)
       (.let_ (Op.mk (OpCode.mul i64) (.var tx.1, .var tx.1, ())) fun m1 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 72, ())) fun o9 =>
       .store (t := i64) (.var m1.1) (.var o9.1)
       (.call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var tx.1, .var tx.1,
         ()) fun h1 =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 80, ())) fun o10 =>
       .store (t := i64) (.var h1.1) (.var o10.1)
       (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 72, ())) fun o11 =>
       .let_ (Op.mk (OpCode.mul i64) (.var ty.1, .var ty.1, ())) fun m2 =>
       .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var ty.1, .var ty.1,
         ()) fun h2 =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_add_i128" (.var o11.1, .var m2.1,
         .var h2.1, ()) fun _ =>
       .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 72, ())) fun o12 =>
       .let_ (Op.mk (OpCode.mul i64) (.var tz.1, .var tz.1, ())) fun m3 =>
       .call (as := [i64, i64]) (bs := [i64]) "brep_vkst_mul128_hi" (.var tz.1, .var tz.1,
         ()) fun h3 =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_add_i128" (.var o12.1, .var m3.1,
         .var h3.1, ()) fun _ =>
       .group (sig := [[]])
         (fun _ => Blocks.cons (fun _ =>
           .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 192, ())) fun o13 =>
           .load i64 (.var o13.1) fun gaS =>
           .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 96, ())) fun o14 =>
           .store (t := i64) (.var gaS) (.var o14.1)
           (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 288, ())) fun o15 =>
           .load i64 (.var o15.1) fun gbS =>
           .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 104, ())) fun o16 =>
           .store (t := i64) (.var gbS) (.var o16.1) (.ret (.imm 1, ())))) Blocks.nil)
         (fun Js =>
           .group (sig := [[]])
             (fun _ => Blocks.cons (fun _ =>
               .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 88, ())) fun o17 =>
               .store (t := i64) (.imm 1) (.var o17.1) (.jump Js.1 ())) Blocks.nil)
             (fun Js1 =>
               .let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 80, ())) fun n1 =>
               .load i64 (.var n1.1) fun nh =>
               .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var nh, .imm 0, ())) fun cn1 =>
               .jnz (.var cn1.1)
                 (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 72, ())) fun n2 =>
                  .load i64 (.var n2.1) fun nl =>
                  .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var nl, .imm 0, ())) fun cn2 =>
                  .jnz (.var cn2.1)
                    (.let_ (Op.mk (OpCode.add i64) (.var pOut, .imm 88, ())) fun o18 =>
                     .store (t := i64) (.imm 2) (.var o18.1) (.jump Js.1 ()))
                    (.jump Js1.1 ()))
                 (.jump Js1.1 ()))))))))))))))) m2 := by
  let tx := gay * gbz - gaz * gby; let ty := gaz * gbx - gax * gbz; let tz := gax * gby - gay * gbx
  let nsq := tx * tx + ty * ty + tz * tz
  have htxB : -(2 ^ 57 : Int) ≤ tx ∧ tx ≤ 2 ^ 57 := by
    have ha : -(268435456 : Int) ≤ gay ∧ gay ≤ 268435456 := hgbyB |> fun _ =>
      by unfold vkstInGrad vkstGradBound at hgayB; exact hgayB
    have hb : -(268435456 : Int) ≤ gbz ∧ gbz ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgbzB; exact hgbzB
    have hc : -(268435456 : Int) ≤ gaz ∧ gaz ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgazB; exact hgazB
    have hd : -(268435456 : Int) ≤ gby ∧ gby ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgbyB; exact hgbyB
    have := vkst_int_mul_bound ha hb; have := vkst_int_mul_bound hc hd; dsimp only [tx]; omega
  have htyB : -(2 ^ 57 : Int) ≤ ty ∧ ty ≤ 2 ^ 57 := by
    have ha : -(268435456 : Int) ≤ gaz ∧ gaz ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgazB; exact hgazB
    have hb : -(268435456 : Int) ≤ gbx ∧ gbx ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgbxB; exact hgbxB
    have hc : -(268435456 : Int) ≤ gax ∧ gax ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgaxB; exact hgaxB
    have hd : -(268435456 : Int) ≤ gbz ∧ gbz ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgbzB; exact hgbzB
    have := vkst_int_mul_bound ha hb; have := vkst_int_mul_bound hc hd; dsimp only [ty]; omega
  have htzB : -(2 ^ 57 : Int) ≤ tz ∧ tz ≤ 2 ^ 57 := by
    have ha : -(268435456 : Int) ≤ gax ∧ gax ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgaxB; exact hgaxB
    have hb : -(268435456 : Int) ≤ gby ∧ gby ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgbyB; exact hgbyB
    have hc : -(268435456 : Int) ≤ gay ∧ gay ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgayB; exact hgayB
    have hd : -(268435456 : Int) ≤ gbx ∧ gbx ≤ 268435456 := by
      unfold vkstInGrad vkstGradBound at hgbxB; exact hgbxB
    have := vkst_int_mul_bound ha hb; have := vkst_int_mul_bound hc hd; dsimp only [tz]; omega
  have htx2B := vkst_int_mul_bound htxB htxB
  have hty2B := vkst_int_mul_bound htyB htyB
  have htz2B := vkst_int_mul_bound htzB htzB
  have htx64 : vkstInI64 tx := ⟨by omega, by omega⟩
  have hty64 : vkstInI64 ty := ⟨by omega, by omega⟩
  have htz64 : vkstInI64 tz := ⟨by omega, by omega⟩
  have hInG : ∀ {v : Int}, vkstInGrad v → vkstInI64 v := fun h => by
    unfold vkstInGrad vkstGradBound at h; constructor <;> omega
  let resM : VkstTangentOutModel :=
    { gax := gax, gay := gay, gaz := gaz, gbx := gbx, gby := gby, gbz := gbz,
      tx := tx, ty := ty, tz := tz, normSq := vkabI128OfInt nsq,
      status := if nsq = 0 then vkstTanSingular else vkstTanTransverse,
      gaScale := vkstSurfGScale sa.kind pt.q, gbScale := vkstSurfGScale sb.kind pt.q }
  have hEvOk : vkstSsiTangentEval sa sb pt = (vkstOk, resM) := by
    unfold vkstSsiTangentEval; dsimp only
    rw [hGaxE, hGayE, hGazE, hGbxE, hGbyE, hGbzE]
    rw [ite_eq_right (by simp [hgaxB, hgayB, hgazB, hgbxB, hgbyB, hgbzB])]
  have hPostOk : ∀ m', (VkstTangentOutAt pOut resM ⋆ R) m' → Q (1#64, ()) m' := by
    have hb := hBothHold.val; rw [hEvOk] at hb; dsimp only at hb; exact hb
  have hSplit14 :
      (VkstWord64Slots pOut 1 ⋆ VkstWord64Slots (pOut + 8#64) 1 ⋆
       VkstWord64Slots (pOut + 16#64) 1 ⋆ VkstWord64Slots (pOut + 24#64) 1 ⋆
       VkstWord64Slots (pOut + 32#64) 1 ⋆ VkstWord64Slots (pOut + 40#64) 1 ⋆
       VkstWord64Slots (pOut + 48#64) 1 ⋆ VkstWord64Slots (pOut + 56#64) 1 ⋆
       VkstWord64Slots (pOut + 64#64) 1 ⋆ VkstWord64Slots (pOut + 72#64) 2 ⋆
       VkstWord64Slots (pOut + 88#64) 1 ⋆ VkstWord64Slots (pOut + 96#64) 1 ⋆
       VkstWord64Slots (pOut + 104#64) 1 ⋆
       VkstSurfGradOutAt (pOut + 112#64) outA ⋆ VkstSurfGradOutAt (pOut + 208#64) outB ⋆ R) m2 := by
    have s1 := vkst_word64Slots_append pOut 1 13
    have s2 := vkst_word64Slots_append (pOut + 8#64) 1 12
    have s3 := vkst_word64Slots_append (pOut + 16#64) 1 11
    have s4 := vkst_word64Slots_append (pOut + 24#64) 1 10
    have s5 := vkst_word64Slots_append (pOut + 32#64) 1 9
    have s6 := vkst_word64Slots_append (pOut + 40#64) 1 8
    have s7 := vkst_word64Slots_append (pOut + 48#64) 1 7
    have s8 := vkst_word64Slots_append (pOut + 56#64) 1 6
    have s9 := vkst_word64Slots_append (pOut + 64#64) 1 5
    have s10 := vkst_word64Slots_append (pOut + 72#64) 2 3
    have s11 := vkst_word64Slots_append (pOut + 88#64) 1 2
    have s12 := vkst_word64Slots_append (pOut + 96#64) 1 1
    simp only [BitVec.add_assoc] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
    change VkstWord64Slots pOut 14 = (VkstWord64Slots pOut 1 ⋆ VkstWord64Slots (pOut +
      8#64) 13) at s1
    change VkstWord64Slots (pOut + 8#64) 13 = (VkstWord64Slots (pOut + 8#64) 1 ⋆
      VkstWord64Slots (pOut + 16#64) 12) at s2
    change VkstWord64Slots (pOut + 16#64) 12 = (VkstWord64Slots (pOut + 16#64) 1 ⋆
      VkstWord64Slots (pOut + 24#64) 11) at s3
    change VkstWord64Slots (pOut + 24#64) 11 = (VkstWord64Slots (pOut + 24#64) 1 ⋆
      VkstWord64Slots (pOut + 32#64) 10) at s4
    change VkstWord64Slots (pOut + 32#64) 10 = (VkstWord64Slots (pOut + 32#64) 1 ⋆
      VkstWord64Slots (pOut + 40#64) 9) at s5
    change VkstWord64Slots (pOut + 40#64) 9 = (VkstWord64Slots (pOut + 40#64) 1 ⋆
      VkstWord64Slots (pOut + 48#64) 8) at s6
    change VkstWord64Slots (pOut + 48#64) 8 = (VkstWord64Slots (pOut + 48#64) 1 ⋆
      VkstWord64Slots (pOut + 56#64) 7) at s7
    change VkstWord64Slots (pOut + 56#64) 7 = (VkstWord64Slots (pOut + 56#64) 1 ⋆
      VkstWord64Slots (pOut + 64#64) 6) at s8
    change VkstWord64Slots (pOut + 64#64) 6 = (VkstWord64Slots (pOut + 64#64) 1 ⋆
      VkstWord64Slots (pOut + 72#64) 5) at s9
    change VkstWord64Slots (pOut + 72#64) 5 = (VkstWord64Slots (pOut + 72#64) 2 ⋆
      VkstWord64Slots (pOut + 88#64) 3) at s10
    change VkstWord64Slots (pOut + 88#64) 3 = (VkstWord64Slots (pOut + 88#64) 1 ⋆
      VkstWord64Slots (pOut + 96#64) 2) at s11
    change VkstWord64Slots (pOut + 96#64) 2 = (VkstWord64Slots (pOut + 96#64) 1 ⋆
      VkstWord64Slots (pOut + 104#64) 1) at s12
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12] at hm2R; fperm hm2R
  obtain ⟨ok0, ms0⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 gax) (fperm% hSplit14 :
    (VkstWord64Slots pOut 1 ⋆ _) _)
  obtain ⟨ok1, ms1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 gay) (fperm% ms0 :
    (VkstWord64Slots (pOut + 8#64) 1 ⋆ _) _)
  obtain ⟨ok2, ms2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 gaz) (fperm% ms1 :
    (VkstWord64Slots (pOut + 16#64) 1 ⋆ _) _)
  obtain ⟨ok3, ms3⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 gbx) (fperm% ms2 :
    (VkstWord64Slots (pOut + 24#64) 1 ⋆ _) _)
  obtain ⟨ok4, ms4⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 gby) (fperm% ms3 :
    (VkstWord64Slots (pOut + 32#64) 1 ⋆ _) _)
  obtain ⟨ok5, ms5⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 gbz) (fperm% ms4 :
    (VkstWord64Slots (pOut + 40#64) 1 ⋆ _) _)
  obtain ⟨ok6, ms6⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 tx) (fperm% ms5 :
    (VkstWord64Slots (pOut + 48#64) 1 ⋆ _) _)
  obtain ⟨ok7, ms7⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 ty) (fperm% ms6 :
    (VkstWord64Slots (pOut + 56#64) 1 ⋆ _) _)
  obtain ⟨ok8, ms8⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 tz) (fperm% ms7 :
    (VkstWord64Slots (pOut + 64#64) 1 ⋆ _) _)
  obtain ⟨ok9, ok10, ms10⟩ := vkst_eval_surf_grad_store_i128 htx64 htx64
    (fperm% ms8 : (VkstWord64Slots (pOut + 72#64) 2 ⋆ _) _)
  simp only [BitVec.add_assoc] at ok10 ms10
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
  simp only [vkst_bv64_ofInt_mul, vkst_bv64_ofInt_sub_eq]
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ?_⟩
  rw [← vkst_bv64_ofInt_mul tx tx]
  refine ⟨ok9, ?_⟩
  apply vkst_call_mul128_hi hMulHi; rw [vkst_bv64_ofInt_toInt htx64]
  refine ⟨ok10, ?_⟩
  apply vkst_call_mul128_hi hMulHi; rw [vkst_bv64_ofInt_toInt hty64]
  have hSum2 : vkabI128Val (vkabI128OfInt (tx * tx)) +
      ((BitVec.ofInt 64 (vkstMul128Hi ty ty)).toInt * (2 ^ 64 : Int) +
       ((BitVec.ofInt 64 ty * BitVec.ofInt 64 ty).toNat : Int)) = tx * tx + ty * ty := by
    have hmul := vkst_i128_mul_id (BitVec.ofInt 64 ty) (BitVec.ofInt 64 ty)
    rw [vkst_bv64_ofInt_toInt hty64] at hmul
    rw [vkst_i128_val_ofInt ⟨by omega, by omega⟩,
      vkst_bv64_ofInt_toInt (by
        have := (vkst_mul128_hi_exact (BitVec.ofInt 64 ty) (BitVec.ofInt 64 ty)).2
        rwa [vkst_bv64_ofInt_toInt hty64] at this),
      hmul]
  rw [← vkst_bv64_ofInt_mul ty ty]
  apply vkst_call_add_i128 hAdd128 (by rw [hSum2]; constructor <;> omega) ms10
  intro m3 hm3; rw [hSum2] at hm3
  apply vkst_call_mul128_hi hMulHi; rw [vkst_bv64_ofInt_toInt htz64]
  have hSum3 : vkabI128Val (vkabI128OfInt (tx * tx + ty * ty)) +
      ((BitVec.ofInt 64 (vkstMul128Hi tz tz)).toInt * (2 ^ 64 : Int) +
       ((BitVec.ofInt 64 tz * BitVec.ofInt 64 tz).toNat : Int)) = nsq := by
    have hmul := vkst_i128_mul_id (BitVec.ofInt 64 tz) (BitVec.ofInt 64 tz)
    rw [vkst_bv64_ofInt_toInt htz64] at hmul
    rw [vkst_i128_val_ofInt ⟨by omega, by omega⟩,
      vkst_bv64_ofInt_toInt (by
        have := (vkst_mul128_hi_exact (BitVec.ofInt 64 tz) (BitVec.ofInt 64 tz)).2
        rwa [vkst_bv64_ofInt_toInt htz64] at this),
      hmul]
  rw [← vkst_bv64_ofInt_mul tz tz]
  apply vkst_call_add_i128 hAdd128 (by rw [hSum3]; constructor <;> omega) hm3
  intro m4 hm4; rw [hSum3] at hm4
  have hNsqRo := vkst_i128RoAt_of_i128At (fperm% hm4 : (VkstI128At (pOut +
    72#64) (vkabI128OfInt nsq) ⋆ _) m4)
  have hNsqVal : vkabI128Val (vkabI128OfInt nsq) = nsq := vkst_i128_val_ofInt ⟨by omega, by omega⟩
  obtain ⟨okSt, hmSt⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 resM.status)
    (fperm% hm4 : (VkstWord64Slots (pOut + 88#64) 1 ⋆ _) m4)
  let mSt := storeMem m4 i64 (pOut + 88#64) (BitVec.ofNat 64 resM.status)
  intro Js hJs
  have hFinish : Js.1 () mSt := by
    apply hJs.1 () mSt
    have hGsA : loadVal mSt i64 (pOut + 192#64) = some (BitVec.ofNat 64 outA.gScale) := by
      obtain ⟨m1', m2', hu', hdj', ⟨_, _, _, _, hC⟩, hRest⟩ := sep_iff.mp
        (fperm% hmSt : (VkstSurfGradOutAt (pOut + 112#64) outA ⋆ _) mSt)
      have h0 := sep_iff.mpr ⟨m1', m2', hu', hdj', hC, hRest⟩
      have := loadVal_cell64 (fperm% h0 : (cell64 (pOut + 112#64 + 80#64) _ ⋆ _) mSt)
      rwa [BitVec.add_assoc] at this
    obtain ⟨okGaS, hmGaS⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 outA.gScale)
      (fperm% hmSt : (VkstWord64Slots (pOut + 96#64) 1 ⋆ _) mSt)
    let mGaS := storeMem mSt i64 (pOut + 96#64) (BitVec.ofNat 64 outA.gScale)
    have hGsB : loadVal mGaS i64 (pOut + 288#64) = some (BitVec.ofNat 64 outB.gScale) := by
      obtain ⟨m1', m2', hu', hdj', ⟨_, _, _, _, hC⟩, hRest⟩ := sep_iff.mp
        (fperm% hmGaS : (VkstSurfGradOutAt (pOut + 208#64) outB ⋆ _) mGaS)
      have h0 := sep_iff.mpr ⟨m1', m2', hu', hdj', hC, hRest⟩
      have := loadVal_cell64 (fperm% h0 : (cell64 (pOut + 208#64 + 80#64) _ ⋆ _) mGaS)
      rwa [BitVec.add_assoc] at this
    obtain ⟨okGbS, hmGbS⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 outB.gScale)
      (fperm% hmGaS : (VkstWord64Slots (pOut + 104#64) 1 ⋆ _) mGaS)
    dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
    refine ⟨_, hGsA, okGaS, _, hGsB, okGbS, hPostOk _ ?_⟩
    have hOutA' : cell64 (pOut + 96#64) (BitVec.ofNat 64 outA.gScale) =
        cell64 (pOut + 96#64) (BitVec.ofNat 64 resM.gaScale) := by dsimp only [resM]; rw [hOutAGs]
    have hOutB' : cell64 (pOut + 104#64) (BitVec.ofNat 64 outB.gScale) =
        cell64 (pOut + 104#64) (BitVec.ofNat 64 resM.gbScale) := by dsimp only [resM]; rw [hOutBGs]
    rw [hOutA', hOutB'] at hmGbS
    have hSA := vkst_word64Slots_of_surfGradOutAt (fperm% hmGbS : (VkstSurfGradOutAt (pOut +
      112#64) outA ⋆ _) _)
    have hSB := vkst_word64Slots_of_surfGradOutAt (fperm% hSA : (VkstSurfGradOutAt (pOut +
      208#64) outB ⋆ _) _)
    have hScr24 := (fperm% hSB : ((VkstWord64Slots (pOut + 112#64) 12 ⋆ VkstWord64Slots (pOut +
      208#64) 12) ⋆
        (cell64 pOut (BitVec.ofInt 64 gax) ⋆ cell64 (pOut + 8#64) (BitVec.ofInt 64 gay) ⋆
         cell64 (pOut + 16#64) (BitVec.ofInt 64 gaz) ⋆ cell64 (pOut + 24#64) (BitVec.ofInt 64 gbx) ⋆
         cell64 (pOut + 32#64) (BitVec.ofInt 64 gby) ⋆ cell64 (pOut + 40#64) (BitVec.ofInt 64 gbz) ⋆
         cell64 (pOut + 48#64) (BitVec.ofInt 64 tx) ⋆ cell64 (pOut + 56#64) (BitVec.ofInt 64 ty) ⋆
         cell64 (pOut + 64#64) (BitVec.ofInt 64 tz) ⋆ VkstI128At (pOut +
           72#64) (vkabI128OfInt nsq) ⋆
         cell64 (pOut + 88#64) (BitVec.ofNat 64 resM.status) ⋆
         cell64 (pOut + 96#64) (BitVec.ofNat 64 resM.gaScale) ⋆
         cell64 (pOut + 104#64) (BitVec.ofNat 64 resM.gbScale) ⋆ R)) _)
    have hA24 := vkst_word64Slots_append (pOut + 112#64) 12 12
    simp only [BitVec.add_assoc] at hA24
    change VkstWord64Slots (pOut + 112#64) 24 =
      (VkstWord64Slots (pOut + 112#64) 12 ⋆ VkstWord64Slots (pOut + 208#64) 12) at hA24
    rw [← hA24] at hScr24
    have hAll := (fperm% hScr24 : ((cell64 pOut _ ⋆ cell64 (pOut + 8#64) _ ⋆ cell64 (pOut +
      16#64) _ ⋆
        cell64 (pOut + 24#64) _ ⋆ cell64 (pOut + 32#64) _ ⋆ cell64 (pOut + 40#64) _ ⋆
        cell64 (pOut + 48#64) _ ⋆ cell64 (pOut + 56#64) _ ⋆ cell64 (pOut + 64#64) _ ⋆
        VkstI128At (pOut + 72#64) _ ⋆ cell64 (pOut + 88#64) _ ⋆ cell64 (pOut + 96#64) _ ⋆
        cell64 (pOut + 104#64) _ ⋆ VkstWord64Slots (pOut + 112#64) 24) ⋆ R) _)
    obtain ⟨ma, mb, hua, hdja, hC, hR'⟩ := sep_iff.mp hAll
    have hqLe := hVa.2.2.1; unfold vkstMaxQ at hqLe
    have hq2Le : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqLe hqLe
    have hq3Le : pt.q * pt.q * pt.q ≤ 256 * 256 * 256 := Nat.mul_le_mul hq2Le hqLe
    have hgaS64 : resM.gaScale < 2 ^ 64 := by
      dsimp only [resM, vkstSurfGScale]; split
      · decide
      · split <;> omega
    have hgbS64 : resM.gbScale < 2 ^ 64 := by
      dsimp only [resM, vkstSurfGScale]; split
      · decide
      · split <;> omega
    exact sep_iff.mpr ⟨ma, mb, hua, hdja,
      ⟨hInG hgaxB, hInG hgayB, hInG hgazB, hInG hgbxB, hInG hgbyB, hInG hgbzB,
       htx64, hty64, htz64, by dsimp only [resM]; split <;> decide, hgaS64, hgbS64, hC⟩, hR'⟩
  intro Js1 hJs1
  have hElse : nsq ≠ 0 → Js1.1 () m4 := fun hNe => by
    apply hJs1.1 () m4
    dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
    have hSt1 : (1 : BitVec 64) = BitVec.ofNat 64 resM.status := by
      dsimp only [resM]; rw [ite_eq_right hNe]; rfl
    rw [hSt1]; exact ⟨okSt, hFinish⟩
  have hLdHi : loadVal m4 i64 (pOut + 80#64) = some (BitVec.ofInt 64 (vkabI128OfInt nsq).hi) := by
    have := hNsqRo.2.2.2; rwa [BitVec.add_assoc] at this
  refine ⟨_, hLdHi, ?_⟩
  dsimp only [liftCmp, CmpOp.evalBits]
  refine ⟨fun hHi0 => ?_, fun hHiNe => ?_⟩
  · have hH0 : (vkabI128OfInt nsq).hi = 0 :=
      (vkst_bv64_ofInt_eq_iff (b := 0) hNsqRo.2.1 ⟨by decide,
        by decide⟩).mp (of_decide_eq_true hHi0)
    refine ⟨_, hNsqRo.2.2.1, ?_⟩
    refine ⟨fun hLo0 => ?_, fun hLoNe => ?_⟩
    · have hL0 : (vkabI128OfInt nsq).lo = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hLo0)
        rw [vkst_bv64_ofNat_toNat hNsqRo.1, show (0 : BitVec 64).toNat = 0 from rfl] at this
        exact this
      have hNsq0 : nsq = 0 := by rw [← hNsqVal]; unfold vkabI128Val; omega
      have hSt2 : (2 : BitVec 64) = BitVec.ofNat 64 resM.status := by
        dsimp only [resM]; rw [ite_eq_left hNsq0]; rfl
      rw [hSt2]; exact ⟨okSt, hFinish⟩
    · have hLne : (vkabI128OfInt nsq).lo ≠ 0 := fun hz =>
        (of_decide_eq_false hLoNe) (by rw [hz]; rfl)
      exact hElse fun hz => hLne (by rw [← hNsqVal] at hz; unfold vkabI128Val at hz; omega)
  · have hHne : (vkabI128OfInt nsq).hi ≠ 0 := fun hz =>
      (of_decide_eq_false hHiNe) (by rw [hz]; rfl)
    exact hElse fun hz => hHne (by
      rw [← hNsqVal] at hz; unfold vkabI128Val at hz; have := hNsqRo.1; omega)

private theorem vkst_grad_shift_fail {v : Int} (hv : vkstInI64 v)
    (h : (536870912 : BitVec 64).toNat < (BitVec.ofInt 64 v + (268435456 : BitVec 64)).toNat) :
    ¬ vkstInGrad v := by
  rw [BitVec.toNat_add, show (536870912 : BitVec 64).toNat = 536870912 from rfl,
    show (268435456 : BitVec 64).toNat = 268435456 from rfl] at h
  exact fun hb => Nat.not_lt.mpr ((vkst_bv64_shift_le_iff hv (B := 268435456) (by omega)).mpr hb) h

private theorem vkst_grad_shift_ok {v : Int} (hv : vkstInI64 v)
    (h : ¬ (536870912 : BitVec 64).toNat < (BitVec.ofInt 64 v + (268435456 : BitVec 64)).toNat) :
    vkstInGrad v := by
  rw [BitVec.toNat_add, show (536870912 : BitVec 64).toNat = 536870912 from rfl,
    show (268435456 : BitVec 64).toNat = 268435456 from rfl] at h
  exact (vkst_bv64_shift_le_iff hv (B := 268435456) (by omega)).mp (Nat.le_of_not_lt h)

/-- 12. `brep_vkst_ssi_tangent_q` [EXPORT]: exact SSI tangent `gA × gB` & singularity WP. -/
public theorem vkst_ssi_tangent_q_wp (Γ : Env)
    (hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec)
    (hMulHi : Γ.Has "brep_vkst_mul128_hi" vkstMul128HiSpec)
    (hAdd128 : Γ.Has "brep_vkst_add_i128" vkstAddI128Spec) :
    ∀ xs m Q X, vkstSsiTangentQSpec xs m Q X →
      Func.wp Γ brep_vkst_ssi_tangent_q.body xs m Q X := by
  dsimp [brep_vkst_ssi_tangent_q, vkstSsiTangentQSpec]
  rintro ⟨pSa, pSb, pPt, pOut, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pSa = 0#64 ∨ pSb = 0#64 ∨ pPt = 0#64 ∨ pOut = 0#64
  · rw [ite_eq_left hNull] at hPre
    unfold Func.wp brep_vkst_ssi_tangent_q_body
    by_cases h1 : pSa = 0#64
    · subst h1; exact vkst_wp_eq0_ret hPre
    · apply vkst_wp_ne0_jnz h1
      by_cases h2 : pSb = 0#64
      · subst h2; exact vkst_wp_eq0_ret hPre
      · apply vkst_wp_ne0_jnz h2
        by_cases h3 : pPt = 0#64
        · subst h3; exact vkst_wp_eq0_ret hPre
        · apply vkst_wp_ne0_jnz h3
          have h4 : pOut = 0#64 :=
            hNull.elim (absurd · h1) (fun h => h.elim (absurd · h2) (fun h => h.elim (absurd · h3)
              id))
          subst h4; exact vkst_wp_eq0_ret hPre
  · rw [ite_eq_right hNull] at hPre
    have hSaNe : pSa ≠ 0#64 := fun h => hNull (Or.inl h)
    have hSbNe : pSb ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hPtNe : pPt ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hOutNe : pOut ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨sa, sb, pt, R, mR, hRmR, hOutNw, hSaRo, hSbRo, hPtRo, hMem, hDisj⟩ := hPre
    dsimp only at hOutNw hSaRo hSbRo hPtRo hMem hDisj
    have hHold : VkstHold (
        (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt ∧
          let (rc, res) := vkstSsiTangentEval sa sb pt
          if rc = vkstOk then ∀ m', (VkstTangentOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
          else ∀ m', (VkstWord64Slots pOut 38 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m') ∨
        (¬ (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt) ∧
          ∀ m', (VkstWord64Slots pOut 38 ⋆ R) m' → Q (3#64, ()) m')) := ⟨hDisj⟩
    clear hDisj
    have hFail3 : VkstHold (¬ (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt) →
        ∀ m', (VkstWord64Slots pOut 38 ⋆ R) m' → Q (3#64, ()) m') :=
      ⟨fun hN => hHold.val.elim (fun h => absurd ⟨h.1, h.2.1⟩ hN) (fun h => h.2)⟩
    have hGaPtrNe : pOut + 112#64 ≠ 0#64 := fun h0 => by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, show (112#64 : BitVec 64).toNat = 112 from rfl,
        Nat.mod_eq_of_lt (by omega)] at this; simp at this
    have hGbPtrNe : pOut + 208#64 ≠ 0#64 := fun h0 => by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, show (208#64 : BitVec 64).toNat = 208 from rfl,
        Nat.mod_eq_of_lt (by omega)] at this; simp at this
    have hMergeSlots : ∀ m',
        (VkstWord64Slots pOut 14 ⋆ VkstWord64Slots (pOut + 112#64) 12 ⋆
         VkstWord64Slots (pOut + 208#64) 12 ⋆ R) m' → (VkstWord64Slots pOut 38 ⋆ R) m' := by
      intro m' hm'
      have a1 := vkst_word64Slots_append pOut 14 24
      have a2 := vkst_word64Slots_append (pOut + 112#64) 12 12
      simp only [BitVec.add_assoc] at a2; rw [a1, a2]; fperm hm'
    have hOutSplit : (VkstWord64Slots (pOut + 112#64) 12 ⋆
        (VkstWord64Slots pOut 14 ⋆ VkstWord64Slots (pOut + 208#64) 12 ⋆ Eq mR)) m := by
      have a1 := vkst_word64Slots_append pOut 14 24
      have a2 := vkst_word64Slots_append (pOut + 112#64) 12 12
      simp only [BitVec.add_assoc] at a2; rw [a1, a2] at hMem; fperm hMem
    obtain ⟨mA0, mRest0, hu0, hdj0, hSA0, hRest0⟩ := sep_iff.mp hOutSplit
    unfold Func.wp brep_vkst_ssi_tangent_q_body
    apply vkst_wp_ne0_jnz hSaNe
    apply vkst_wp_ne0_jnz hSbNe
    apply vkst_wp_ne0_jnz hPtNe
    apply vkst_wp_ne0_jnz hOutNe
    vkst_lets
    apply wp_call_of_spec; apply hEval
    dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
    have hNotNullA : ¬(pSa = 0#64 ∨ pPt = 0#64 ∨ pOut + 112 = 0#64) := by
      rintro (h | h | h); · exact hSaNe h
      · exact hPtNe h
      · exact hGaPtrNe h
    rw [ite_eq_right hNotNullA]
    refine ⟨sa, pt, (VkstWord64Slots pOut 14 ⋆ VkstWord64Slots (pOut + 208#64) 12 ⋆ Eq mR),
      mRest0, hRest0,
      vkst_surfRoAt_frame (fperm% hRest0 : (Eq mR ⋆ _) mRest0) hSaRo,
      vkst_ratPt3RoAt_frame (fperm% hRest0 : (Eq mR ⋆ _) mRest0) hPtRo,
      sep_iff.mpr ⟨mA0, mRest0, hu0, hdj0, hSA0, rfl⟩, ?_⟩
    by_cases hVa : VkstSurfEvalQValid sa pt
    · left; refine ⟨hVa, fun m1 hm1 => ?_⟩
      let outA := vkstEvalSurfGradOut sa pt
      apply vkst_wp_rc_eq1
      vkst_lets
      have hM1Split : (VkstWord64Slots (pOut + 208#64) 12 ⋆
          (VkstWord64Slots pOut 14 ⋆ VkstSurfGradOutAt (pOut + 112#64) outA ⋆ Eq mR)) m1 := by
        fperm hm1
      obtain ⟨mB0, mRest1, huB, hdjB, hSB0, hRest1⟩ := sep_iff.mp hM1Split
      apply wp_call_of_spec; apply hEval
      dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
      have hNotNullB : ¬(pSb = 0#64 ∨ pPt = 0#64 ∨ pOut + 208 = 0#64) := by
        rintro (h | h | h); · exact hSbNe h
        · exact hPtNe h
        · exact hGbPtrNe h
      rw [ite_eq_right hNotNullB]
      refine ⟨sb, pt,
        (VkstWord64Slots pOut 14 ⋆ VkstSurfGradOutAt (pOut + 112#64) outA ⋆ Eq mR),
        mRest1, hRest1,
        vkst_surfRoAt_frame (fperm% hRest1 : (Eq mR ⋆ _) mRest1) hSbRo,
        vkst_ratPt3RoAt_frame (fperm% hRest1 : (Eq mR ⋆ _) mRest1) hPtRo,
        sep_iff.mpr ⟨mB0, mRest1, huB, hdjB, hSB0, rfl⟩, ?_⟩
      by_cases hVb : VkstSurfEvalQValid sb pt
      · left; refine ⟨hVb, fun m2 hm2 => ?_⟩
        let outB := vkstEvalSurfGradOut sb pt
        have hm2R : (VkstWord64Slots pOut 14 ⋆ VkstSurfGradOutAt (pOut + 112#64) outA ⋆
            VkstSurfGradOutAt (pOut + 208#64) outB ⋆ R) m2 := by
          have h0 : (Eq mR ⋆ (VkstWord64Slots pOut 14 ⋆
              VkstSurfGradOutAt (pOut + 112#64) outA ⋆
              VkstSurfGradOutAt (pOut + 208#64) outB)) m2 := by fperm hm2
          obtain ⟨mR', mRest', hu', hdj', rfl, hR'⟩ := sep_iff.mp h0
          have h1 := sep_iff.mpr ⟨mR, mRest', hu', hdj', hRmR, hR'⟩; fperm h1
        have hSlots2 : (VkstWord64Slots pOut 38 ⋆ R) m2 := by
          have h1 := vkst_word64Slots_of_surfGradOutAt (fperm% hm2R : (VkstSurfGradOutAt (pOut +
            112#64) outA ⋆ _) m2)
          have h2 := vkst_word64Slots_of_surfGradOutAt (fperm% h1 : (VkstSurfGradOutAt (pOut +
            208#64) outB ⋆ _) m2)
          exact hMergeSlots m2 (by fperm h2)
        have hBoth := hHold.val.elim (fun h => h.2.2) (fun h => absurd ⟨hVa, hVb⟩ h.1)
        clear hHold hFail3
        obtain ⟨_, _, hBaGx1, hBaGx2, hBaGy1, hBaGy2, hBaGz1, hBaGz2⟩ :=
          vkst_eval_surf_grad_bounds hVa
        obtain ⟨_, _, hBbGx1, hBbGx2, hBbGy1, hBbGy2, hBbGz1, hBbGz2⟩ :=
          vkst_eval_surf_grad_bounds hVb
        have hGaXVal : vkabI128Val outA.gx = (vkstSurfGradRawQ sa pt).1 :=
          vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sa pt).1) ⟨by omega, by omega⟩
        have hGaYVal : vkabI128Val outA.gy = (vkstSurfGradRawQ sa pt).2.1 :=
          vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sa pt).2.1) ⟨by omega, by omega⟩
        have hGaZVal : vkabI128Val outA.gz = (vkstSurfGradRawQ sa pt).2.2 :=
          vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sa pt).2.2) ⟨by omega, by omega⟩
        have hGbXVal : vkabI128Val outB.gx = (vkstSurfGradRawQ sb pt).1 :=
          vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sb pt).1) ⟨by omega, by omega⟩
        have hGbYVal : vkabI128Val outB.gy = (vkstSurfGradRawQ sb pt).2.1 :=
          vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sb pt).2.1) ⟨by omega, by omega⟩
        have hGbZVal : vkabI128Val outB.gz = (vkstSurfGradRawQ sb pt).2.2 :=
          vkst_i128_val_ofInt (v := (vkstSurfGradRawQ sb pt).2.2) ⟨by omega, by omega⟩
        have hOutAGs : outA.gScale = vkstSurfGScale sa.kind pt.q := rfl
        have hOutBGs : outB.gScale = vkstSurfGScale sb.kind pt.q := rfl
        clear_value outA outB
        generalize hGaxE : (vkstSurfGradRawQ sa pt).1 = gaxV at hGaXVal
        generalize hGayE : (vkstSurfGradRawQ sa pt).2.1 = gayV at hGaYVal
        generalize hGazE : (vkstSurfGradRawQ sa pt).2.2 = gazV at hGaZVal
        generalize hGbxE : (vkstSurfGradRawQ sb pt).1 = gbxV at hGbXVal
        generalize hGbyE : (vkstSurfGradRawQ sb pt).2.1 = gbyV at hGbYVal
        generalize hGbzE : (vkstSurfGradRawQ sb pt).2.2 = gbzV at hGbZVal
        have hReadGrad : ∀ {p : BitVec 64} {o : VkstSurfGradOutModel} {Q' : Mem 64 → Prop}
            {mx : Mem 64}, (VkstSurfGradOutAt p o ⋆ Q') mx →
            VkstI128RoAt (p + 16#64) o.gx mx ∧ VkstI128RoAt (p + 32#64) o.gy mx ∧
            VkstI128RoAt (p + 48#64) o.gz mx ∧
            loadVal mx i64 (p + 80#64) = some (BitVec.ofNat 64 o.gScale) := by
          intro p o Q' mx hmx
          obtain ⟨m1', m2', hu', hdj', ⟨_, _, _, _, hC⟩, hQ'⟩ := sep_iff.mp hmx
          have h0 := sep_iff.mpr ⟨m1', m2', hu', hdj', hC, hQ'⟩
          exact ⟨vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (p + 16#64) o.gx ⋆ _) mx),
            vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (p + 32#64) o.gy ⋆ _) mx),
            vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (p + 48#64) o.gz ⋆ _) mx),
            loadVal_cell64 (fperm% h0 : (cell64 (p + 80#64) _ ⋆ _) mx)⟩
        obtain ⟨hAxRo, hAyRo, hAzRo, _⟩ := hReadGrad (fperm% hm2R : (VkstSurfGradOutAt (pOut +
          112#64) outA ⋆ _) m2)
        obtain ⟨hBxRo, hByRo, hBzRo, _⟩ := hReadGrad (fperm% hm2R : (VkstSurfGradOutAt (pOut +
          208#64) outB ⋆ _) m2)
        have hFail6 : VkstHold (¬ (vkstInGrad gaxV ∧ vkstInGrad gayV ∧ vkstInGrad gazV ∧
            vkstInGrad gbxV ∧ vkstInGrad gbyV ∧ vkstInGrad gbzV) → Q (6#64, ()) m2) := by
          refine ⟨fun hNg => ?_⟩
          have hEq6 : vkstSsiTangentEval sa sb pt = (vkstErrCertFail, default) := by
            unfold vkstSsiTangentEval; dsimp only
            rw [hGaxE, hGayE, hGazE, hGbxE, hGbyE, hGbzE]
            rw [ite_eq_left]; simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not]; grind
          rw [hEq6] at hBoth; dsimp only at hBoth
          rw [ite_eq_right (by decide)] at hBoth; exact hBoth m2 hSlots2
        have hBothHold : VkstHold (let (rc, res) := vkstSsiTangentEval sa sb pt
            if rc = vkstOk then ∀ m', (VkstTangentOutAt pOut res ⋆ R) m' → Q (1#64, ()) m'
            else ∀ m', (VkstWord64Slots pOut 38 ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m') := ⟨hBoth⟩
        clear hBoth
        have hExtAx := vkst_i128_hi_sext_iff hAxRo.1 hAxRo.2.1
        have hExtAy := vkst_i128_hi_sext_iff hAyRo.1 hAyRo.2.1
        have hExtAz := vkst_i128_hi_sext_iff hAzRo.1 hAzRo.2.1
        have hExtBx := vkst_i128_hi_sext_iff hBxRo.1 hBxRo.2.1
        have hExtBy := vkst_i128_hi_sext_iff hByRo.1 hByRo.2.1
        have hExtBz := vkst_i128_hi_sext_iff hBzRo.1 hBzRo.2.1
        have hGradTo64 : ∀ v : Int, vkstInGrad v → vkstInI64 v := fun v h => by
          unfold vkstInGrad vkstGradBound at h; constructor <;> omega
        have hA : ∀ a b : BitVec 64, pOut + a + b = pOut + (a + b) := fun a b => BitVec.add_assoc ..
        apply vkst_wp_rc_eq1
        apply vkst_wp_ld64_off (by have h := hAxRo.2.2.1; rw [hA] at h; exact h)
        apply vkst_wp_ld64_off (by have h := hAyRo.2.2.1; rw [hA] at h; exact h)
        apply vkst_wp_ld64_off (by have h := hAzRo.2.2.1; rw [hA] at h; exact h)
        apply vkst_wp_ld64_off (by have h := hBxRo.2.2.1; rw [hA] at h; exact h)
        apply vkst_wp_ld64_off (by have h := hByRo.2.2.1; rw [hA] at h; exact h)
        apply vkst_wp_ld64_off (by have h := hBzRo.2.2.1; rw [hA] at h; exact h)
        apply vkst_wp_sext_ne_ret (by have h := hAxRo.2.2.2; rw [hA, hA] at h; exact h)
          (fun hc => hFail6.val fun h => hc (hExtAx.1.mpr (hGaXVal ▸ hGradTo64 _ h.1)))
        intro hAxS
        apply vkst_wp_sext_ne_ret (by have h := hAyRo.2.2.2; rw [hA, hA] at h; exact h)
          (fun hc => hFail6.val fun h => hc (hExtAy.1.mpr (hGaYVal ▸ hGradTo64 _ h.2.1)))
        intro hAyS
        apply vkst_wp_sext_ne_ret (by have h := hAzRo.2.2.2; rw [hA, hA] at h; exact h)
          (fun hc => hFail6.val fun h => hc (hExtAz.1.mpr (hGaZVal ▸ hGradTo64 _ h.2.2.1)))
        intro hAzS
        apply vkst_wp_sext_ne_ret (by have h := hBxRo.2.2.2; rw [hA, hA] at h; exact h)
          (fun hc => hFail6.val fun h => hc (hExtBx.1.mpr (hGbXVal ▸ hGradTo64 _ h.2.2.2.1)))
        intro hBxS
        apply vkst_wp_sext_ne_ret (by have h := hByRo.2.2.2; rw [hA, hA] at h; exact h)
          (fun hc => hFail6.val fun h => hc (hExtBy.1.mpr (hGbYVal ▸ hGradTo64 _ h.2.2.2.2.1)))
        intro hByS
        apply vkst_wp_sext_ne_ret (by have h := hBzRo.2.2.2; rw [hA, hA] at h; exact h)
          (fun hc => hFail6.val fun h => hc (hExtBz.1.mpr (hGbZVal ▸ hGradTo64 _ h.2.2.2.2.2)))
        intro hBzS
        have hAx64 : vkstInI64 gaxV := hGaXVal ▸ hExtAx.1.mp hAxS
        have hAy64 : vkstInI64 gayV := hGaYVal ▸ hExtAy.1.mp hAyS
        have hAz64 : vkstInI64 gazV := hGaZVal ▸ hExtAz.1.mp hAzS
        have hBx64 : vkstInI64 gbxV := hGbXVal ▸ hExtBx.1.mp hBxS
        have hBy64 : vkstInI64 gbyV := hGbYVal ▸ hExtBy.1.mp hByS
        have hBz64 : vkstInI64 gbzV := hGbZVal ▸ hExtBz.1.mp hBzS
        have hAxEq : BitVec.ofNat 64 outA.gx.lo = BitVec.ofInt 64 gaxV := hGaXVal ▸ hExtAx.2 hAxS
        have hAyEq : BitVec.ofNat 64 outA.gy.lo = BitVec.ofInt 64 gayV := hGaYVal ▸ hExtAy.2 hAyS
        have hAzEq : BitVec.ofNat 64 outA.gz.lo = BitVec.ofInt 64 gazV := hGaZVal ▸ hExtAz.2 hAzS
        have hBxEq : BitVec.ofNat 64 outB.gx.lo = BitVec.ofInt 64 gbxV := hGbXVal ▸ hExtBx.2 hBxS
        have hByEq : BitVec.ofNat 64 outB.gy.lo = BitVec.ofInt 64 gbyV := hGbYVal ▸ hExtBy.2 hByS
        have hBzEq : BitVec.ofNat 64 outB.gz.lo = BitVec.ofInt 64 gbzV := hGbZVal ▸ hExtBz.2 hBzS
        rw [hAxEq, hAyEq, hAzEq, hBxEq, hByEq, hBzEq]
        apply vkst_wp_shift_gt_ret (fun hc => hFail6.val fun h => vkst_grad_shift_fail hAx64 hc h.1)
        intro hAxG
        apply vkst_wp_shift_gt_ret (fun hc => hFail6.val fun h => vkst_grad_shift_fail hAy64 hc
          h.2.1)
        intro hAyG
        apply vkst_wp_shift_gt_ret (fun hc => hFail6.val fun h => vkst_grad_shift_fail hAz64 hc
          h.2.2.1)
        intro hAzG
        apply vkst_wp_shift_gt_ret (fun hc => hFail6.val fun h => vkst_grad_shift_fail hBx64 hc
          h.2.2.2.1)
        intro hBxG
        apply vkst_wp_shift_gt_ret (fun hc => hFail6.val fun h => vkst_grad_shift_fail hBy64 hc
          h.2.2.2.2.1)
        intro hByG
        apply vkst_wp_shift_gt_ret (fun hc => hFail6.val fun h => vkst_grad_shift_fail hBz64 hc
          h.2.2.2.2.2)
        intro hBzG
        have hAxB : vkstInGrad gaxV := vkst_grad_shift_ok hAx64 hAxG
        have hAyB : vkstInGrad gayV := vkst_grad_shift_ok hAy64 hAyG
        have hAzB : vkstInGrad gazV := vkst_grad_shift_ok hAz64 hAzG
        have hBxB : vkstInGrad gbxV := vkst_grad_shift_ok hBx64 hBxG
        have hByB : vkstInGrad gbyV := vkst_grad_shift_ok hBy64 hByG
        have hBzB : vkstInGrad gbzV := vkst_grad_shift_ok hBz64 hBzG
        with_reducible exact (vkst_ssi_tangent_tail_wp hMulHi hAdd128 hVa hVb hOutAGs hOutBGs
          hm2R hGaxE hGayE hGazE hGbxE hGbyE hGbzE
          hAxB hAyB hAzB hBxB hByB hBzB hBothHold)
      · right; refine ⟨hVb, ?_⟩
        apply vkst_wp_rc_ne1_ret (by decide)
        apply hFail3.val (fun h => hVb h.2)
        have hm1R : (VkstWord64Slots pOut 14 ⋆ VkstSurfGradOutAt (pOut + 112#64) outA ⋆
            VkstWord64Slots (pOut + 208#64) 12 ⋆ R) m1 := by
          have h0 : (Eq mR ⋆ (VkstWord64Slots pOut 14 ⋆
              VkstSurfGradOutAt (pOut + 112#64) outA ⋆
              VkstWord64Slots (pOut + 208#64) 12)) m1 := by fperm hm1
          obtain ⟨mR', mRest', hu', hdj', rfl, hR'⟩ := sep_iff.mp h0
          have h1 := sep_iff.mpr ⟨mR, mRest', hu', hdj', hRmR, hR'⟩; fperm h1
        have hsA := vkst_word64Slots_of_surfGradOutAt
          (fperm% hm1R : (VkstSurfGradOutAt (pOut + 112#64) outA ⋆ _) m1)
        exact hMergeSlots m1 (by fperm hsA)
    · right; refine ⟨hVa, ?_⟩
      apply vkst_wp_rc_ne1_ret (by decide)
      apply hFail3.val (fun h => hVa h.1)
      obtain ⟨m1', m2', hu', hdj', hS, rfl⟩ := sep_iff.mp hMem
      exact sep_iff.mpr ⟨m1', mR, hu', hdj', hS, hRmR⟩

#assert_std3 vkst_ssi_tangent_q_wp

end LeanQbe.T.Examples.BRep.Proofs
